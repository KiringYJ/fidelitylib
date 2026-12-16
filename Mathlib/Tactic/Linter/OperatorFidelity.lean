/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Qq
public meta import Lean.Compiler.ExternAttr
public meta import Lean.Compiler.ImplementedByAttr
public meta import Lean.Elab.App
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Server.CodeActions.Basic
public meta import Mathlib.Tactic.Linter.Lint
public meta import Mathlib.Data.Nat.Monus.Defs

/-!
# Operator-fidelity linter

This file provides a declaration-aware audit for dependencies on retired operators.  The audit
normalizes aliases and projection-selected instance operations, but does not reject an imported
constant merely because its implementation graph contains a forbidden operator.

Statement and non-proof data dependencies are actionable.  Proof dependencies are collected
separately, together with the ownership of the declaration containing the proof, so a migration can
distinguish removable project proofs from unavoidable official-toolchain internals.  A theorem that
Lean generates to abstract a nested proof states a proof obligation, so its signature is a proof
dependency as well.
-/

public meta section

open Lean Meta Batteries.Tactic.Lint
open Lean Elab Command

namespace Mathlib.Linter.OperatorFidelity

universe u

/-- The part of a declaration in which an operator dependency occurs. -/
public inductive DependencyKind
  | statement
  | data
  | proof
  deriving BEq, DecidableEq, Inhabited, Repr

/-- Source ownership used when reporting proof dependencies. -/
public inductive SourceOwnership
  | project
  | generatedProject
  | officialToolchain
  | external
  deriving BEq, DecidableEq, Inhabited, Repr

/-- A forbidden root reached from a proof, with the ownership of the declaration being audited. -/
public structure ProofUse where
  /-- The name of the retired operator reached from the proof. -/
  root : Name
  /-- The declaration whose proof or signature supplied this use, or anonymous for a bare term. -/
  sourceDeclaration : Name
  /-- The source ownership associated with this proof dependency. -/
  ownership : SourceOwnership
  deriving BEq, DecidableEq, Inhabited, Repr

/-- Syntactic reachability in a fixed environment and proof coverage scope. -/
public structure DependencyCache where
  /-- Constants with a path to a retired root. -/
  reachable : NameSet := {}
  /-- Constants whose transitive dependencies were checked without finding a path. -/
  unreachable : NameSet := {}
  /-- Direct edges already read in the semantic search. -/
  dependencies : NameMap (Array Name) := {}
  /-- Dependencies already inspected by the package's proof-source report. -/
  proofSourcesChecked : NameSet := {}
  deriving Inhabited

/-- Semantic operator dependencies found in one declaration. -/
public structure AuditResult where
  /-- Retired operators reached in the declaration statement or a predicate body. -/
  statementRoots : Array Name := #[]
  /-- Retired operators reached in non-proof declaration values. -/
  dataRoots : Array Name := #[]
  /-- Retired operators reached from proofs, with their source ownership. -/
  proofUses : Array ProofUse := #[]
  /-- Whether exhausted resources, failed reduction, or unavailable declarations prevented a full
  traversal. -/
  incomplete : Bool := false
  /-- The first recorded reason for an incomplete traversal, if available. -/
  incompleteReason : Option String := none
  /-- Callees already visited during the proof-dependency traversal. -/
  visitedConstants : NameSet := {}
  /-- Cached graph search results, used only to decide which expressions to inspect. -/
  dependencyCache : DependencyCache := {}
  /-- Theorems whose signatures and bodies are checked separately in this audit. -/
  coveredProofs : NameSet := {}
  /-- Definitions whose mathematical signatures and bodies are checked elsewhere in this audit. -/
  coveredDefinitions : NameSet := {}
  /-- Whether proof dependencies contribute to a shared package report. -/
  shareProofSources : Bool := false
  /-- Whether the current expression is part of an elaborator's signature. -/
  inElaborationSignature : Bool := false
  /-- Proof bodies deferred by the semantic search and visited by the proof-source report. -/
  deferredProofs : NameSet := {}
  /-- Constant names reached by the scan whose declarations were unavailable. -/
  unavailableConstants : NameSet := {}
  deriving Inhabited

/-- Whether the declaration has a statement or non-proof data dependency on a retired operator. -/
public def AuditResult.hasActionableFinding (result : AuditResult) : Bool :=
  result.incomplete || !result.statementRoots.isEmpty || !result.dataRoots.isEmpty

/-- Core and external operators or instances whose unrestricted mathematical semantics have been
retired. -/
public def forbiddenRoots : Array Name := #[
  ``Rat.inv,
  ``Rat.div,
  ``Rat.zpow,
  ``mkRat,
  ``Rat.divInt,
  ``Nat.sub,
  ``Nat.pred,
  ``Nat.div,
  ``Int.ediv,
  `List.instUnionOfBEq_batteries,
  `List.instInterOfBEq_batteries
]

/--
Verified semantic boundaries that must not be unfolded while normalizing operator applications.

The list is intentionally narrow.  In particular, generic `Inv.inv` is absent because inversion of
groups and units is lawful; projection reduction determines whether a concrete use selects a
retired rational inverse. `Rat.le_floor_iff` and `Rat.ceil_le_iff` specify floor and ceiling.
Their native quotient uses the positive denominator carried by `Rat`. `Nat.lcm` is
characterized on *all* inputs by `Nat.lcm_dvd_iff`
and divisibility antisymmetry, including at `(0, 0)`. Its core implementation uses division
by the gcd. `Nat.eq_sqrt'` characterizes the integer square root on every input, including
`Nat.sqrt_zero`. `Nat.bitwise` recurses on low bits until an input is zero, when it either
returns the other input or clears its remaining bits. `Nat.testBit_bitwise` gives the pointwise
specification for zero-preserving Boolean functions. `Nat.testBit_shiftRight` specifies right
shift. Both implementations halve with divisor `2`.
`Int.shiftLeft_eq` specifies left shift by a natural count as multiplication by a power of two.
The subtraction in the negative case encodes the result as `Int.negSucc`.
`Nat.log2` gives the binary length minus one with natural subtraction, as follows from
`Nat.log2_eq_iff`, `Nat.log2_zero`, `Nat.lt_size`, and `Nat.size_le`. It halves with divisor `2`.
`Nat.repr` renders decimal numerals using the fixed base `10`.
`List.mergeSort` preserves the input permutation and is stable by
`List.mergeSort_perm` and `List.mergeSort_zipIdx`. `List.pairwise_mergeSort` specifies sortedness
with a total transitive comparator. Its recursive split always halves a length with divisor `2`.
`List.get_cons_zero` and `List.get_cons_succ` specify selection of the element at an index
below the length. Only the proof of that bound uses the predecessor.
`Lean.SubExpr.Pos.typeCoord` is the fixed expression-type coordinate `3`.
`Array.binSearchAux` narrows a nonempty inclusive interval using its midpoint.
`Array.qsort` swaps and partitions elements within the selected interval by the comparator.
The only quotient in either algorithm selects an index by halving the sum of bounds.
Lean's diagnostic counter and trace producers and Plausible's finite-table formatter use the
predecessor of their local array size as the upper index. The audit expresses this bound with monus.
`Lean.Expr.getSorry?` recognizes a sorry application and keeps its label, dropping only the
additional function arguments from the returned syntax. The input expression is audited.
A canonical natural or scientific `Float` literal uses binary64 conversion, including
rounding and overflow to infinity. `Lean.TraceData` uses zero for unknown times, and the heartbeat
variance uses two as an exponent. Binary64 arithmetic and word conversions retain every operand.
Aesop compares probabilities by reading their sole floating-point field. `HeapNode.toHeap`
reverses the siblings, pairing each node's value and child with the rank of the remaining siblings.
`ByteArray.extract` copies the supplied half-open range. `ByteArray.findIdx?` searches from the
supplied start and returns the first index accepted by its predicate.
`ByteArray.copySlice` copies a range to the requested destination offset.
`Lean.PersistentArray.append` folds the second array into the first by appending its entries.
`Lean.PersistentArray.get!` selects the indexed entry from the root or tail.
`Substring.Raw.isEmpty` tests whether the raw byte range has size zero.
`Lean.Core.wrapAsync` prepares the supplied action with the captured state, child name
generators, cancellation token, and elapsed heartbeat count.
`String.toUpper` applies `Char.toUpper` to each character, by `String.toList_map`.
Its UTF-8 byte-distance measure only proves termination.
`String.utf8EncodeChar_eq_utf8EncodeCharFast` specifies the UTF-8 bytes by bit operations.
`Char.quoteCore` escapes control characters by rendering their two hexadecimal digits,
using the fixed radix `16` when the code point is at most `31` or equals `127`.
`Int.trailingZeros_zero` gives the zero convention. `Int.two_pow_trailingZeros_dvd` and
`Int.shiftRight_trailingZeros_mod_two` specify the extracted power of two on nonzero inputs.
The auxiliary loop halves only even integers, using divisor `2`.
The standard generator's seed conversion `mkStdGen` divides by `2147483562`.
Its state update `stdNext` uses fixed divisors `53668` and `52774`.
`stdSplit` combines the next generator state with the two adjusted seed coordinates.
Each coordinate wraps at its fixed endpoint. The second uses monus by one in the other case.
`randNat` samples between its ordered endpoints using a positive generator-range size
`genHi - genLo + 1`. Its remainder also has a positive modulus `hi' - lo' + 1`.
For Plausible's standard bounded natural generator, a zero lower bound makes the width equal
to the upper bound. The audit checks the specialized draw against its original implementation.
The hash-table bucket calculation chooses the greatest `k` with `3 * k ≤ 4 * capacity`.
`Lean.Meta.isLevelDefEq` checks definitional equality of the supplied universe levels.
`Lean.PersistentArray.push` appends a supplied trace entry, moving a full tail into the tree.
When `push` creates a new tail, `size` has already increased. The index `size ∸ 1` recovers the
prior size. Aesop reads the clock before and after the supplied action and returns `stop ∸ start`
alongside its result. The `Std.HashMap.inner` projection retains the map, key and value types,
equality and hash dictionary.
`Lean.PersistentArray.tooBig` is the addressable-size threshold in groups of eight,
and `Lean.Core.throwMaxHeartbeat` displays the budget in thousands of heartbeats.
The floating model's `ExtendedMantissa.shiftRightOne` shifts a bit into the rounding position
and combines the previous residual bits. `UnpackedFloat.div` handles zero and nonfinite
arguments explicitly. Only its finite branch divides the mantissas, whose denominator is nonzero.
`UnpackedFloat.sqrtCore` halves signed exponents with fixed divisor `2` before the mantissa square
root and rounding-accuracy calculation.
`WellFounded.Nat.fix_eq` specifies the fixpoint, and
`WellFounded.Nat.fix.go_congr` proves independence of the internal fuel. The fixpoint's motive,
measure, recursive body, and input are still audited. `Nat.euclideanDiv_mul_add_mod` and
`Nat.euclideanDiv_eq_of_remainder` characterize the guarded natural quotient. The maximum-power
decomposition is specified by `Nat.maxPowDvdDiv_spec` and `Nat.maxPowDvdDiv_of_pow_mul_eq`.
These fork definitions' bodies are checked at their own declarations.
`Nat.div.go` and `Nat.modCore.go` require a positive divisor and fuel above the dividend.
They subtract only in the branch where the divisor fits, independently of that fuel.
`Nat.modCore_eq_mod`, `Nat.mod_zero`, `Nat.mod_lt` and `Nat.mod_add_div` characterize
the remainder. `Int.subNatNat_eq_coe` identifies the signed difference across both orders.
`Fin.val_sub` and `Fin.val_neg` identify modular subtraction and negation with bounded operands.
`Fin.val_rev` gives the reflected index, and `Fin.succ_pred` and `Fin.addNat_subNat` recover
the original index after each checked shift. `BitVec.sub_add_cancel` specifies modular subtraction
at every width, and `BitVec.toNat_neg` specifies the additive inverse modulo the word size.
`Array.size_extract` and `Array.getElem_extract` specify every extracted slice,
including an empty one when the inclusive start exceeds the exclusive stop.
`Array.eraseIdx_eq_take_drop_succ` specifies erasing a valid index by joining the prefix and suffix.
`Array.any_iff_exists` specifies every start/stop range. `Array.toList_filterMap` and
`Array.foldlM_start_stop` specify the retained results of filtering and mapping a range.
`String.Slice.toByteArray_copy`, `ByteArray.data_extract`, `Array.toList_extract` and
`List.extract_eq_drop_take'` specify copying the UTF-8 bytes between the slice's endpoints.
`String.Slice.Pos.prev_eq_iff` characterizes the greatest valid position below a noninitial position.
`String.toNat?` delegates to `String.Slice.toNat?`, which validates decimal input and then
accumulates in base ten, skipping separators and taking each digit's distance from `'0'`.
`String.crlfToLf` replaces CRLF pairs with LF and preserves other characters.
`System.FilePath.normalize` standardizes drive letters and separators for the host platform.
`System.FilePath.components` splits the normalized path at separators. The `toString` field
determines the entire path.
A natural number belongs to `Std.Legacy.Range` when it is below the stop
and equals the start plus a multiple of the step.
`Nat.foldM` applies its action to the accumulator at each index below the bound,
in increasing order.
`Nat.forM` visits the same indices in order, passing the bound proof to its action.
`Lean.LocalContext.foldlM` traverses the declaration slots from the supplied start index,
calling its action for each occupied slot.
`Nat.allM` tests the supplied predicate in increasing index order below the bound,
stopping after the first false result.
`Fin.findSome?_eq_findSome?_finRange` specifies finite search by the first successful
callback in index order.
`String.Slice.drop_eq_sliceFrom` specifies the backing slice and updated position;
`String.Slice.toList_copy_drop` specifies its Unicode code points for every drop count.
Batteries’ `String.toList_drop` gives the same code-point law for `String.Legacy.drop`.
`String.dropSuffix` and `String.Slice.dropSuffix` remove the suffix matched by the standard
backward pattern. `String.Slice.dropSuffix?` returns `none` when the match fails.
`String.Slice.endsWith` tests the same pattern on the supplied slice.
`String.toList_ofList` and `String.ofList_toList` specify decoding as the inverse of encoding.
`String.Slice.utf8ByteSize_eq_size_toByteArray_copy` specifies the slice length in bytes.
`String.Slice.Pattern.Internal.memcmpStr_eq_true_iff` gives bounded byte-sequence equality.
`Array.filter` preserves the matching elements of the selected range in order, by
`Array.toList_filter` and `Array.foldlM_start_stop`. Its predicate and bounds remain visible.
`Array.foldlM_start_stop` and `Array.foldlM_toList` specify the monadic fold on every range.
`Array.foldl_eq_foldl_extract` and `Array.foldl_toList` specify pure folding over the selected range.
`Array.find?_toList` specifies the first entry accepted by the supplied predicate.
`Array.firstM` combines the callback results from left to right with the supplied `Alternative`,
ending with `failure`, as in `List.firstM` on the array's elements.
`Array.finIdxOf?` returns the first index matching the supplied key under its equality test.
`Array.toList_insertIdx` gives insertion at every position up to and including the array's size.
`Array.isPrefixOf_toList` compares the selected arrays as lists.
`Lean.Meta.Simp.getSimprocDeclKeys?` reads registered pattern keys by name.
`Lean.MapDeclarationExtension.find?` looks up a name in the supplied extension and environment.
It uses the requested visibility for imported entries and the async mode for local entries.
`Lean.TagAttribute.hasTag` tests whether the given declaration bears the attribute in the environment.
`Lean.NameSet.insert` inserts the supplied name into the supplied set.
`Std.HashSet.mem_union_iff` describes membership in the union of both supplied sets.
`Std.HashSet.containsThenInsert` reports previous membership and inserts the supplied key.
`Array.forIn'_toList` identifies the dependent array loop with the list loop, including early
returns. `Array.getLast?_toList` specifies the last entry, including the empty case.
`Lean.Expr.toCtorIfLit` exposes the constructors of raw natural and string literals.
`Lean.Meta.litToCtor` represents recognized natural, integer, and finite literals as
constructor applications. The audit still traverses the supplied expression.
`Lean.Name.escapePart` escapes a single name component for printing, `ByteArray.validateUTF8`
tests UTF-8 validity, and `Lean.parseImports'` reads import declarations from the source string.
`Lean.withImportModules` imports the supplied modules with the supplied options and trust level,
without loading environment extensions. It returns the result of the supplied action on the
imported environment and then frees the imported regions. The audit checks the modules, options,
action and trust level.
`Std.HashMap.erase` removes the supplied key by `Std.HashMap.contains_erase`. Its map, key
and hashing and equality dictionaries remain inputs.
`Std.HashMap.ofArray_eq_ofList` and `Std.HashMap.ofList_equiv_foldl` describe construction by
successive insertion. `Std.TreeMap.insertMany_list_equiv_foldl` gives the corresponding list
rule for `Std.TreeMap.insertMany`. The iterator, comparator, map, and entries are audited.
`Array.toList_reverse` specifies reversal. `Std.HashMap.all_toList` identifies
`Std.HashSet.all` with testing each key of the underlying table, with arbitrary dictionaries.
`Nat.nextPowerOfTwo_eq_iff` specifies the least power of two above or equal to its input.
The subtraction in its recursive implementation measures termination.
`Expr.getAppArgs` returns the application spine's arguments in left-to-right order.
`Expr.withApp` passes the head and those arguments to the supplied continuation.
`Expr.looseBVarRange` is the exclusive upper bound of loose de Bruijn indices. In the lambda,
forall and let branches of `Expr.data`, a body with range `n` contributes `n ∸ 1` under its binder.
The audit also follows the domain and value ranges, hash inputs and native packing.
`Expr.hasLevelParam` reads the cached universe-parameter flag of the supplied expression.
`Expr.hasFVar` reads its cached free-variable flag.
`Expr.isSyntheticSorry` recognizes the literal synthetic flag of a `sorryAx` application.
`Array.contains_toList` specifies membership by the supplied comparator on the list of entries.
`Array.toList_flatten` specifies concatenation. `Array.size_ofFn` and `Array.getElem_ofFn`
specify every element and the size of an array built from a finite function.
`Array.zipWithM_eq_mapM_id_zipWith` specifies pairing to the shorter size and running the
supplied action in array order.
`Vector.toArray_mapM` gives the corresponding vector traversal for lawful monads.
`Array.mapM` binds the actions in array order,
and `Array.forIn_toList` specifies the early-return loop used by `Array.findSomeM?`.
`Lean.addTrace`, `Lean.logAt`, and `Lean.Elab.logException` record elaborator diagnostics.
`Lean.MessageLog.add` stores a supplied diagnostic alongside the existing messages.
The editor completion routines record supplied syntax and option metadata.
The tagged formatter records the input tags and their columns at the supplied width and indentation.
The type-mismatch diagnostic renders the given and expected types with its trailing message and expressions.
`Lean.getReducibilityStatusCore` looks up the declaration's reducibility status.
`Lean.StructureInfo.getProjFn?` finds the projection at the supplied index.
`Lean.Meta.ppExpr` formats the supplied expression in its elaboration context.
`Lean.Expr.getArg!` selects an application argument by position.
`Lean.NameSet.append` merges both supplied sets with the fixed name comparator and unit-valued
collision function. Equal name keys carry no separate payload.
`Std.TreeSet.ofArray` inserts the supplied entries using the supplied comparator.
`Std.TreeSet.ofList_equiv_foldl` describes list construction by insertion. The
`Std.TreeSet` membership laws describe insertion, filtering, union and difference.
`Std.TreeMap.foldr_eq_foldr_toList` preserves the order and callback of the map fold.
`Std.TreeMap.toList_filter` and `Std.TreeMap.toList_map` describe the corresponding
ordered lists of entries. The audit visits each supplied map, comparator and callback.
For `Std.HashMap.insertMany` over an array, the canonical array iterator supplies
the entries in order to the existing insertion loop.
`Lean.Meta.trySynthInstance` searches for an instance of the supplied type within its bound.
`Lean.Meta.synthInstance` uses the same search and requires a result.
`Lean.withTraceNode` and `Lean.withTraceNodeBefore` return the supplied action's result and record
diagnostics and timing.
The delaborator routines select the current pretty-printing options or display the subexpression's
type with the supplied action.
`Lean.PrettyPrinter.ppCategory` sanitizes the supplied syntax and uses the selected category's
parenthesizer and formatter.
`Lean.FileMap.utf8PosToLspPos` converts a source byte position to an LSP line and UTF-16 column.
`Lean.FileMap.toPosition` gives a one-based line and code-point column at valid source boundaries.
Beyond the last recorded byte position it uses the last line and the excess byte distance.
An empty positions array gives position `(0, 0)`.
`Lean.addMessageContextFull` attaches elaboration context to the supplied diagnostic.
`Lean.Meta.check` type-checks its supplied expression. `Lean.Meta.mkEqTrans` composes equality
proofs, and `Lean.Meta.mkEqRec` builds an equality eliminator from its supplied inputs.
`Lean.Meta.lambdaBoundedTelescope` passes a bounded prefix of lambda binders to its continuation.
`Lean.Expr.hasAnyFVar` applies the supplied test to the expression's free variables.
`MessageData.ofExpr` and `MessageData.ofConstName` construct diagnostics.
`Lean.Meta.getSimpExtension?` looks up a simplifier extension by name.
`Lean.Meta.Simp.mkMethods` assembles simplification methods from the supplied callbacks.
`Lean.Meta.Simp.SimpM.run` executes its action with the supplied methods, context, and state.
The simplifier's cache and theorem-set combinators scope their supplied actions.
The application elaborator accepts a supplied function, arguments, and expected type.
The elaborator's eliminator lookup and coercion query work on these inputs.
`Lean.Meta.withLocalDeclD` supplies a fresh local declaration to the caller's continuation.
`Lean.Meta.mkLambdaFVars` and `Lean.Meta.mkForallFVars` build binders over their supplied local variables.
The definitional-equality and function-info queries examine the supplied expressions.
`Lean.Elab.Term.mkCoe` constructs a coercion of the supplied expression to the supplied type.
`Lean.Elab.Term.resolveId?` resolves the supplied syntax identifier in the local context.
`Array.back!_eq_back?` gives the last element or the default on an empty array.
`Array.back` selects the final element under its nonempty bound, by `List.getLast_eq_getElem`.
`List.idxOf?_toArray` gives the first matching position for the supplied comparator.
`Array.findIdx?` gives the first position satisfying the supplied predicate.
`Std.Legacy.Range.forIn'_eq_forIn'_range'` specifies the loop by the list of visited indices.
`Array.anyM_eq_anyM_loop` specifies the monadic search over the selected range.
`Lean.MVarId.apply` applies a supplied term to the supplied proof goal.
`Lean.MVarId.byCases` asserts excluded middle for the supplied proposition and creates two
proof goals with the named hypothesis in positive and negated form, respectively.
The authenticated `rintro` implementation introduces the supplied patterns at that goal.
Lean's structure and field registries look up their records by name. Imported tags and
declaration-map membership use sorted name tables. Local entries use their registered maps.
The matcher registry returns the information registered for the specified matcher name.
The audit checks the arguments of these named lookups, including indices in names.
-/
public def lawfulBoundaries : Array Name := #[
  ``Rat.normalize,
  ``Rat.ofInt,
  ``Rat.add,
  ``Rat.sub,
  ``Rat.neg,
  ``Rat.mul,
  ``Rat.pow,
  ``Rat.floor,
  ``Rat.ceil,
  ``Int.subNatNat,
  ``Int.shiftLeft,
  ``Nat.div.go,
  ``Nat.modCore.go,
  ``Fin.sub,
  ``Fin.neg,
  ``Fin.rev,
  ``Fin.pred,
  ``Fin.subNat,
  ``BitVec.sub,
  ``BitVec.neg,
  ``Array.extract,
  ``Array.eraseIdx,
  ``String.toList,
  ``String.toNat?,
  ``String.Slice.toNat?,
  ``Std.Legacy.instMembershipNatRange,
  ``Nat.foldM,
  ``String.Slice.copy,
  ``String.Slice.Pos.prev,
  ``String.Slice.utf8ByteSize,
  ``String.Slice.Pattern.Internal.memcmpStr,
  ``Array.any,
  ``Array.anyM,
  ``Array.filterMap,
  ``Array.foldlM,
  ``Array.foldl,
  ``Array.forIn',
  ``Array.back?,
  ``Array.back,
  ``Array.idxOf?,
  ``Array.find?,
  ``Lean.Name.escapePart,
  ``Lean.addTrace,
  ``Lean.Meta.ppExpr,
  ``Lean.Expr.getArg!,
  ``Std.TreeSet.ofArray,
  ``Lean.Meta.trySynthInstance,
  ``Lean.logAt,
  ``Lean.Elab.logException,
  ``Lean.MessageLog.add,
  ``Lean.Elab.addCompletionInfo,
  `Lean.Elab.ConfigEval.ConfigItem.addCompletionInfo,
  ``Lean.getReducibilityStatusCore,
  ``Lean.StructureInfo.getProjFn?,
  ``Lean.withTraceNode,
  ``Lean.withTraceNodeBefore,
  `Lean.FileMap.utf8PosToLspPos,
  `Lean.PrettyPrinter.Delaborator.getOptionsAtCurrPos,
  `Lean.PrettyPrinter.Delaborator.SubExpr.withType,
  ``Lean.addMessageContextFull,
  ``Lean.Meta.check,
  ``Lean.Meta.mkEqTrans,
  ``Lean.Meta.mkEqRec,
  ``Lean.Meta.lambdaBoundedTelescope,
  ``Lean.Expr.hasAnyFVar,
  ``Lean.MessageData.ofExpr,
  ``Lean.MessageData.ofConstName,
  ``Lean.Meta.getSimpExtension?,
  ``Lean.Meta.Simp.mkMethods,
  ``Lean.Meta.Simp.SimpM.run,
  ``Lean.Meta.Simp.withPreservedCache,
  ``Lean.Meta.Simp.withSimpTheorems,
  ``Lean.Elab.Term.getElabElimInfo,
  ``Lean.Elab.Term.elabAppArgs,
  ``Lean.Meta.coerceSimple?,
  ``Lean.Meta.isDefEq,
  ``Lean.Elab.Term.mkCoe,
  ``Lean.Elab.Term.resolveId?,
  ``Lean.MVarId.apply,
  ``Array.back!,
  ``Std.Legacy.Range.forIn',
  ``Lean.Meta.isDefEqGuarded,
  ``Lean.Meta.getFunInfoNArgs,
  ``Lean.Meta.mkLambdaFVars,
  ``Lean.Meta.mkForallFVars,
  ``Lean.Meta.withLocalDeclD,
  ``ByteArray.validateUTF8,
  ``Lean.parseImports',
  ``Lean.withImportModules,
  ``Array.reverse,
  ``Lean.Expr.getAppArgs,
  `Lean.SubExpr.Pos.typeCoord,
  ``Lean.Expr.withApp,
  ``Lean.Expr.isSyntheticSorry,
  ``Std.HashSet.all,
  ``Nat.nextPowerOfTwo,
  ``Array.filter,
  ``Array.contains,
  ``Array.ofFn,
  ``Array.mapM,
  ``Vector.mapM,
  ``Array.flatten,
  ``Array.findSomeM?,
  ``Lean.TagDeclarationExtension.isTagged,
  ``Lean.MapDeclarationExtension.contains,
  ``Lean.Meta.getMatcherInfoCore?,
  ``Lean.getStructureInfo?,
  ``Lean.getFieldInfo?,
  ``String.Slice.drop,
  ``Nat.lcm,
  ``Nat.sqrt,
  ``Nat.log2,
  ``Nat.bitwise,
  ``Nat.shiftRight,
  ``Nat.repr,
  ``List.mergeSort,
  ``List.get,
  ``Array.binSearchAux,
  ``Array.qsort,
  ``String.toUpper,
  ``String.utf8EncodeChar,
  ``Char.quoteCore,
  `Int.trailingZeros,
  `mkStdGen,
  `stdNext,
  `stdSplit,
  `randNat,
  mkPrivateNameCore `Std.Data.DHashMap.Internal.Defs `Std.DHashMap.Internal.numBucketsForCapacity,
  `Lean.PersistentArray.tooBig,
  `Lean.Core.throwMaxHeartbeat,
  `Float.Model.UnpackedFloat.ExtendedMantissa.shiftRightOne,
  `Float.Model.UnpackedFloat.div,
  `Float.Model.UnpackedFloat.sqrtCore,
  ``WellFounded.Nat.fix,
  `Nat.euclideanDiv,
  `Nat.maxPowDvdDiv
]

/-- Only the defining declaration of natural monus may implement it with the official
primitive. Inspect the exact kernel body, without reducing aliases or unused expressions. -/
private def isNatMonusPrimitive (env : Environment) (name : Name) : Bool := Id.run do
  unless name == ``Nat.monus do return false
  let moduleName := (env.getModuleIdxFor? name).elim env.mainModule (env.header.moduleNames[·]!)
  unless moduleName == `Mathlib.Data.Nat.Monus.Defs do return false
  let some (.defnInfo info) := env.find? name | return false
  let .lam _ a (.lam _ b body _) _ := info.value | return false
  return a.isConstOf ``Nat && b.isConstOf ``Nat &&
    body == mkApp2 (mkConst ``Nat.sub) (mkBVar 1) (mkBVar 0)

private def lawfulBoundarySet : NameHashSet := lawfulBoundaries.foldl (·.insert ·) {}

open Qq in
private def isLawfulBoundary (env : Environment) (name : Name) : Bool :=
  lawfulBoundarySet.contains name || isNatMonusPrimitive env name ||
    (name == `Fin.findSome? &&
      (env.getModuleIdxFor? name).any (env.header.moduleNames[·]! == `Batteries.Data.Fin.Basic)) ||
    (name == `Lean.Elab.Tactic.RCases.rintro &&
      (env.getModuleIdxFor? name).map (env.header.moduleNames[·]!) == some `Lean.Elab.Tactic.RCases &&
      (env.find? name).any fun info => info.type ==
        q(TSyntaxArray `rintroPat → Option Term → MVarId → Elab.Term.TermElabM (List MVarId)))

private def pushNew {α : Type u} [BEq α] (xs : Array α) (x : α) : Array α :=
  if xs.contains x then xs else xs.push x

private def moduleOwnership (env : Environment) (declName : Name) : SourceOwnership :=
  let isGenerated := env.isAutoDecl declName
  match env.getModuleIdxFor? declName with
  | none => if isGenerated then .generatedProject else .project
  | some moduleIdx =>
      let moduleName := env.header.moduleNames[moduleIdx]!
      if #[`Init, `Lean, `Std].any (·.isPrefixOf moduleName) then
        .officialToolchain
      else if #[`Mathlib, `MathlibTest, `FidelityTest, `Archive, `Counterexamples, `Wanted].any
          (·.isPrefixOf moduleName) then
        if isGenerated then .generatedProject else .project
      else
        .external

private def addRoot (kind : DependencyKind) (root sourceDeclaration : Name)
    (ownership : SourceOwnership) : StateT AuditResult MetaM Unit :=
  modify fun result => match kind with
    | .statement => { result with statementRoots := pushNew result.statementRoots root }
    | .data => { result with dataRoots := pushNew result.dataRoots root }
    | .proof =>
        { result with proofUses := pushNew result.proofUses { root, sourceDeclaration, ownership } }

private def isPredicateType (type : Expr) : MetaM Bool :=
  forallTelescope type fun _ body => do
    -- The codomain of a proposition or predicate *definition* is `Prop` itself.  Do not WHNF an
    -- arbitrary proposition here: unfolding `True`, for example, would misclassify a definition
    -- whose value is a proof of `True` as the definition of a proposition.
    return body.consumeMData == .sort .zero

private def isProofType (type : Expr) : MetaM Bool := do
  return (← whnf (← inferType type)).consumeMData == .sort .zero

private def elaborationCallbacks : Array Name := #[
  `Lean.Elab.Tactic.Tactic, `Lean.Elab.Term.TermElab, `Lean.Elab.Command.CommandElab,
  `Lean.Elab.Command.Linter, `Batteries.Tactic.Lint.Linter,
  `Lean.Elab.ConfigEval.EvalConfigItem, `Lean.Elab.ConfigEval.EvalExpr,
  `Lean.Elab.ConfigEval.EvalTerm, ``Lean.Macro, `Lean.PrettyPrinter.Delaborator.Delab,
  `Lean.PrettyPrinter.Parenthesizer, `Lean.PrettyPrinter.Formatter, `Lean.Meta.Simp.Simproc,
  `Lean.Meta.Simp.DSimproc,
  `Lean.Meta.Simp.Methods, `Lean.Parser.Parser, `Lean.Parser.ParserFn, `Lean.Elab.DerivingHandler,
  `Aesop.RuleTac, `Lean.Server.RpcProcedure, `Mathlib.TacticAnalysis.Config,
  `Mathlib.Tactic.Linarith.Preprocessor, `Mathlib.Tactic.Linarith.GlobalBranchingPreprocessor]

private def elaborationEffects : Array Name := #[
  ``Lean.Elab.Tactic.TacticM, ``Lean.Elab.Term.TermElabM, ``Lean.Elab.Command.CommandElabM,
  ``Lean.Core.CoreM, ``Lean.Meta.MetaM, ``Lean.PrettyPrinter.Delaborator.DelabM,
  `Lean.PrettyPrinter.ParenthesizerM, `Lean.PrettyPrinter.FormatterM, `Lean.Meta.Simp.SimpM,
  `Lean.Server.RequestM, `Mathlib.Tactic.AtomM, `Mathlib.Tactic.AtomM.RecurseM]

private def elaborationStateTypes : Array Name := #[
  ``Syntax, ``TSyntax, ``Expr, ``Level, ``MVarId, ``FVarId, ``Name, ``MessageData,
  ``Lean.Meta.Simp.Result, `Lean.Meta.Simp.Stats, `Lean.Meta.SimpExtension,
  `Lean.Meta.Simp.SimprocExtension,
  `Lean.LocalContext, `Lean.Meta.Grind.Extension,
  `Qq.Quoted, `Lean.Environment, `Lean.AttributeImpl, `Lean.TagAttribute, `Lean.ParametricAttribute,
  `Lean.Syntax.Term, `Lean.Syntax.Ident, `Lean.Syntax.Range, `Lean.SyntaxNodeKind,
  `Lean.Elab.InfoTree, `Lean.Elab.Info, `Lean.Elab.ContextInfo,
  `Lean.Meta.Tactic.TryThis.Suggestion,
  `Mathlib.TacticAnalysis.TacticNode,
  mkPrivateNameCore `Mathlib.Tactic.Linter.FlexibleLinter `Mathlib.Linter.Flexible.Stained,
  `Lean.NameSet, ``Lean.FVarIdSet, ``Lean.NameHashSet, `Std.Format,
  `Lean.Exception, `IO.Error, `Lean.Server.RequestError, `ProofWidgets.Html,
  `Mathlib.Tactic.AtomM.Context, `Mathlib.Tactic.AtomM.Recurse.Context,
  `Mathlib.Tactic.Linarith.LinarithConfig, `Mathlib.Tactic.Order.AtomicFact,
  `Mathlib.Tactic.CancelDenoms.CancelResult,
  `Mathlib.Linter.OperatorFidelity.AuditResult,
  `Mathlib.Linter.OperatorFidelity.SourceOwnership,
  `Mathlib.Linter.OperatorFidelity.DeclarationProofUse,
  ``Lean.ExprSet,
  mkPrivateNameCore `Mathlib.Tactic.Linter.OperatorFidelity
    `Mathlib.Linter.OperatorFidelity.ScopeAuditReport,
  mkPrivateNameCore `Mathlib.Tactic.Linter.DirectoryDependency
    `Mathlib.Linter.DirectoryDependency.NamePrefixRel,
  mkPrivateNameCore `Mathlib.Lean.Elab.OperatorTree `Mathlib.Elab.OperatorTree.AnalyzeResult,
  mkPrivateNameCore `Mathlib.Lean.Elab.OperatorTree `Mathlib.Elab.OperatorTree.Tree,
  mkPrivateNameCore `Mathlib.Tactic.FieldSimp `Mathlib.Tactic.FieldSimp.Factors]

/-- Peel exactly the requested number of binders, checking each domain before continuing. -/
private def checkedForallBody (accept : Expr → Bool) : Nat → Expr → Option Expr
  | 0, t => some t
  | n + 1, t => do
    let .forallE _ domain body _ := t.consumeMData | none
    guard (accept domain)
    checkedForallBody accept n body

/-- Recognize elaboration state in containers and internal records. A product or record must
carry elaboration state in every field. -/
private def hasElaborationPayload (env : Environment) (origin : Option ModuleIdx)
    (allowPrivateRecords : Bool) (payload : Expr) : Nat → Bool
  | 0 => false
  | fuel + 1 => Id.run do
    let payload := payload.consumeMData.headBeta.getForallBody.consumeMData
    let hasState (field : Expr) :=
      hasElaborationPayload env origin allowPrivateRecords field fuel
    if let .letE _ _ value body _ := payload then
      return hasState (body.instantiate1 value)
    let some name := payload.getAppFn.constName? | return false
    if elaborationStateTypes.contains name || name == ``Unit || name == ``PUnit then return true
    let args := payload.getAppArgs
    if name == ``Prod && args.size == 2 then
      let left := args[0]!
      let right := args[1]!
      if left.isConstOf ``String.Pos.Raw && right.isAppOfArity ``Prod 2 &&
          right.appFn!.appArg!.isConstOf ``Lean.Parser.SyntaxStack &&
          right.appArg!.isConstOf ``Lean.Parser.Error then return true
    if name == `Std.HashSet then
      let #[key, _, _] := args | return false
      return hasState key
    if #[``Lean.ExprMap, ``Option, ``Array, ``List, ``Lean.PersistentArray, ``IO.Ref, ``Lean.Option,
        `Lean.Server.RequestTask].contains name ||
        elaborationEffects.contains name then
      return args.size == 1 && hasState payload.appArg!
    if name == `Mathlib.Tactic.ClickSuggestions.Result ||
        name == `Mathlib.Tactic.ClickSuggestions.SectionState then
      return args.size == 1 && hasState payload.appArg!
    if name == `Std.HashMap then
      let #[key, value, _, _] := args | return false
      return hasState key && hasState value
    if #[``Prod, ``PProd, ``Except].contains name then
      let #[left, right] := args | return false
      return hasState left && hasState right
    if #[``Sigma, ``PSigma].contains name then
      let #[first, .lam _ _ second _] := args | return false
      return hasState first && hasState second
    if #[`Mathlib.Tactic.Ring.Common.ExSum,
        `Mathlib.Tactic.Ring.Common.RingCompute].contains name then
      return args[2]?.any fun base => base.isAppOf `Mathlib.Tactic.Algebra.BaseType
    unless allowPrivateRecords && payload.isConst && isPrivateName name &&
        env.getModuleIdxFor? name == origin do
      return false
    let some (.inductInfo info) := env.find? name | return false
    unless !info.isRec && info.numParams == 0 && info.numIndices == 0 do return false
    let mut hasField := false
    for ctor in info.ctors do
      let some (.ctorInfo ctorInfo) := env.find? ctor | return false
      unless (checkedForallBody hasState ctorInfo.numFields ctorInfo.type).isSome do return false
      hasField := hasField || ctorInfo.numFields != 0
    return hasField

/-- Check that a metadata type contains neither a forall nor a free de Bruijn index.
Lambda and let bodies bind one variable; their domains and let values do not. -/
private def closedWithoutForall : Expr → Nat → Bool
  | .forallE .., _ => false
  | .bvar i, depth => i < depth
  | .app f a, depth => closedWithoutForall f depth && closedWithoutForall a depth
  | .lam _ t b _, depth => closedWithoutForall t depth && closedWithoutForall b (depth + 1)
  | .letE _ t v b _, depth =>
    closedWithoutForall t depth && closedWithoutForall v depth && closedWithoutForall b (depth + 1)
  | .mdata _ e, depth | .proj _ _ e, depth => closedWithoutForall e depth
  | _, _ => true

/-- Instantiate an elaborator alias's universe parameters directly at sort and constant nodes.
Unmatched parameters remain in place, and the first match takes precedence. -/
private def instantiateActionLevels (e : Expr) (parameters : List Name) (levels : List Level) :
    Expr := Id.run do
  if parameters.isEmpty || levels.isEmpty then return e
  let pairs := parameters.zip levels
  let substitution := fun name => List.lookup name pairs
  return e.replaceNoCache fun term =>
    match term with
    | .sort level => some (term.updateSort! (level.substParams substitution))
    | .const _ us => some (term.updateConst! (us.map (·.substParams substitution)))
    | _ => none

/-- Match the result after instantiating aliases. An alias may change its apparent result type or
introduce an additional result field, as `StateT` does. -/
private def elaborationActionResult? (env : Environment) (isMeta : Bool) (type : Expr) :
    Nat → Option Expr
  | 0 => none
  | fuel + 1 => do
    let result := type.getForallBody.consumeMData
    let .const name levels := result.getAppFn | none
    let args := result.getAppArgs
    if args.size == 1 &&
        (elaborationEffects.contains name || (isMeta && #[``IO, ``BaseIO].contains name)) then
      return result.appArg!
    if isMeta && name == ``StateRefT' then
      let #[world, state, base, value] := args | none
      guard (world.isConstOf ``IO.RealWorld && base.isConst &&
        #[``IO, ``MetaM, ``Lean.Elab.Term.TermElabM].contains base.constName!)
      let metadata (t : Expr) := closedWithoutForall t 0 &&
        hasElaborationPayload env none false t 8
      guard (metadata state && metadata value)
      return value
    if isMeta && name == ``EIO && args.size == 2 &&
        args[0]!.getAppFn.constName?.any elaborationStateTypes.contains then
      return result.appArg!
    let some (.defnInfo info) := env.find? name | none
    if info.hints.isAbbrev || #[``ReaderT, ``StateT, ``ExceptT, ``OptionT].contains name then
      let unfolded := (instantiateActionLevels info.value info.levelParams levels).beta args
      elaborationActionResult? env isMeta unfolded fuel
    else none

private def liftsCoreDiagnostics (type result : Expr) : Bool := Id.run do
  let .bvar index := result.getAppFn | return false
  unless result.isApp && result.appArg!.isConstOf ``Unit &&
      type.getUsedConstants.any elaborationStateTypes.contains do return false
  let mut domains := #[]
  let mut remaining := type
  while let .forallE _ domain body _ := remaining.consumeMData do
    domains := domains.push domain
    remaining := body
  let monadBinder := domains.size ∸ (index + 1)
  return domains.toList.zipIdx.any fun (domain, i) =>
    monadBinder < i && domain.isAppOfArity ``MonadLiftT 2 &&
      domain.appFn!.appArg!.isConstOf ``CoreM &&
      domain.appArg! == mkBVar (i ∸ monadBinder ∸ 1)

/-- A named environment-extension registration carries only elaboration state when both
its entry and its accumulated state are recognized elaboration payloads. -/
private def isMetadataExtensionInit (env : Environment) (fn : Name) (type : Expr) :
    Bool := Id.run do
  unless type.isAppOfArity ``IO 1 && type.appArg!.isAppOfArity ``SimplePersistentEnvExtension 2 do
    return false
  unless env.isAutoDecl fn && isMarkedMeta env fn do return false
  let some (.defnInfo info) := env.find? fn | return false
  unless info.value.isAppOfArity ``registerSimplePersistentEnvExtension 4 do return false
  let #[entry, state, _, descr] := info.value.getAppArgs | return false
  unless type.appArg!.getAppArgs == #[entry, state] &&
      descr.isAppOfArity ``SimplePersistentEnvExtensionDescr.mk 9 do return false
  let args := descr.getAppArgs
  let key := args[2]!
  let some owner := key.name? | return false
  unless args[0]! == entry && args[1]! == state && key == toExpr owner &&
      getInitFnNameFor? env owner == some fn &&
      env.getModuleIdxFor? owner == env.getModuleIdxFor? fn do
    return false
  let metadata (t : Expr) := hasElaborationPayload env (env.getModuleIdxFor? fn) false t 8
  return metadata entry && metadata state

/-- Pure inspectors of an elaboration information tree have no mathematical result when
all inputs and the result are concrete elaboration metadata. -/
private def isInfoTreeInspector (env : Environment) (name : Name) (type : Expr) : Bool := Id.run do
  let origin := (env.getModuleIdxFor? name).elim env.mainModule (env.header.moduleNames[·]!)
  unless origin == `Mathlib.Lean.Elab.InfoTree do return false
  let metadata (t : Expr) := closedWithoutForall t 0 &&
    hasElaborationPayload env none false t 8
  let mut body := type.consumeMData
  let mut hasTree := false
  while let .forallE _ input rest _ := body do
    unless metadata input do return false
    hasTree := hasTree || input.isConstOf ``Lean.Elab.InfoTree ||
      (input.isAppOfArity ``Lean.PersistentArray 1 && input.appArg!.isConstOf ``Lean.Elab.InfoTree)
    body := rest.consumeMData
  return hasTree && metadata body

/-- Recognize the source lookups, logger and syntax registry by their specific monadic capabilities. -/
private def isNamedElaborationAction (env : Environment) (n : Name) (type result : Expr) :
    Bool := Id.run do
  let resolve := n == `Mathlib.Linter.getAliasSyntax
  let add := n == mkPrivateNameCore `Mathlib.Tactic.Linter.UnusedTacticExtension
    `Mathlib.Linter.UnusedTactic.addAllowedUnusedTactic
  let log := n == `Mathlib.Linter.logLint0Disable
  unless isMarkedMeta env n && (resolve || n == `Mathlib.Linter.getNamesFrom || add || log) do
    return false
  let .bvar index := result.getAppFn | return false
  let #[out] := result.getAppArgs | return false
  if add || log then
    unless out.isConstOf ``Unit do return false
  else
    unless out.isAppOfArity ``Array 1 && out.appArg!.isConstOf ``Syntax do return false
  let mut domains := #[]
  let mut t := type
  while let .forallE _ dom body _ := t.consumeMData do
    domains := domains.push dom
    t := body
  let arity := if add || resolve then 4 else if log then 8 else 5
  unless domains.size == arity && index + 1 == arity do return false
  let cap := fun (i : Nat) name =>
    domains[i]!.isAppOfArity name 1 && domains[i]!.appArg! == mkBVar (i ∸ 1)
  if add then
    let nodes := domains[3]!
    return cap 1 ``Monad && cap 2 ``MonadEnv && nodes.isAppOfArity ``Std.HashSet 3 &&
      nodes.getAppArgs[0]!.isConstOf ``Lean.SyntaxNodeKind
  if log then
    return cap 1 ``Monad && cap 2 ``MonadLog && cap 3 ``AddMessageContext &&
      cap 4 ``MonadOptions && domains[5]!.isAppOfArity ``Lean.Option 1 &&
      domains[5]!.appArg!.isConstOf ``Nat && domains[6]!.isConstOf ``Syntax &&
      domains[7]!.isConstOf ``MessageData
  return cap 1 ``Monad &&
    (if resolve then cap 2 ``MonadResolveName && domains[3]!.isConstOf ``Syntax
     else cap 2 ``MonadEnv && cap 3 ``MonadFileMap && domains[4]!.isConstOf ``String.Pos.Raw)

/-- The two upstream coercion predicates are elaboration queries. Compare their unreduced types,
bodies, and private matchers before treating the corresponding project code as such. -/
private def pinnedOperatorReference? (env : Environment) (n : Name) : Option Name := do
  let .str _ short := n | none
  guard (short == "hasCoe" || short == "hasHeterogeneousDefaultInstances")
  let owner := `Mathlib.Lean.Elab.OperatorTree
  let model := `Lean.Elab.Extra
  let key := mkPrivateNameCore owner (.str `Mathlib.Elab.OperatorTree short)
  guard (key == n && isMarkedMeta env n)
  let ref := mkPrivateNameCore model (.str `Lean.Elab.Term.Op short)
  let fromModule := fun name modName =>
    (env.getModuleIdxFor? name).map (env.header.moduleNames[·]!) == some modName
  let rename := fun (e : Expr) => e.replace fun
    | .const dep levels =>
      if ref.isPrefixOf dep then some (.const (dep.replacePrefix ref key) levels) else none
    | _ => none
  let mut pending := #[ref]
  let mut seen : Array Name := #[]
  while let some std := pending.back? do
    pending := pending.pop
    unless seen.contains std do
      seen := seen.push std
      let localName := std.replacePrefix ref key
      guard (fromModule localName owner && fromModule std model)
      let some (.defnInfo a) := env.find? localName | none
      let some (.defnInfo b) := env.find? std | none
      guard (a.levelParams == b.levelParams && a.safety == .safe && b.safety == .safe &&
        (Compiler.getImplementedBy? env localName).isNone &&
        (getExternAttrData? env localName).isNone &&
        rename b.type == a.type && rename b.value == a.value)
      for e in #[b.type, b.value] do
        for dep in e.getUsedConstants do
          if ref.isPrefixOf dep then pending := pending.push dep
  return ref

open Qq in
/-- Congruence construction returns two pieces of syntax and an optional syntax-producing proof
builder. Check the record and the cache alias before classifying the owning module's action. -/
private def isTermCongrProofBuilder (env : Environment) (declName : Name) (result : Expr) : Bool :=
  Id.run do
    let action := `Mathlib.Tactic.TermCongr.M
    let output := `Mathlib.Tactic.TermCongr.CongrResult
    let worker := Compiler.isUnsafeRecName? declName
    let owner := worker.getD declName
    let go := mkPrivateNameCore `Mathlib.Tactic.TermCongr `Mathlib.Tactic.TermCongr.mkCongrOfApp.go
    let cached := result.isAppOfArity action 1 && result.appArg!.isConstOf output &&
      #[`Mathlib.Tactic.TermCongr.mkCongrOfAux, `Mathlib.Tactic.TermCongr.mkCongrOfApp, go].contains owner
    let plain := result.isConstOf output && owner == `Mathlib.Tactic.TermCongr.CongrResult.mk'
    let lifted := result.isAppOfArity ``MetaM 1 &&
      ((result.appArg!.isConstOf output &&
          #[`Mathlib.Tactic.TermCongr.CongrResult.mkDefault,
            `Mathlib.Tactic.TermCongr.CongrResult.mkDefault'].contains owner) ||
        (result.appArg!.isAppOfArity ``Option 1 && result.appArg!.appArg!.isConstOf output &&
          owner == `Mathlib.Tactic.TermCongr.mkCongrOfCHole?))
    unless (cached || plain || lifted) && isMarkedMeta env owner do return false
    if worker.isSome then
      let some impl := env.find? declName | return false
      unless env.isAutoDecl declName && impl.isPartial &&
          (env.find? owner).any (·.type == impl.type) do return false
    let tag := `Mathlib.Tactic.TermCongr.CongrType
    let owned := fun n =>
      (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!) == some `Mathlib.Tactic.TermCongr
    unless #[declName, action, output, tag].all owned do return false
    let some (.inductInfo record) := env.find? output | return false
    let some (.ctorInfo ctor) := env.find? (.str output "mk") | return false
    let some (.defnInfo actionDef) := env.find? action | return false
    unless record.ctors == [ctor.name] && ctor.type.getForallArity == 3 &&
        ctor.type.bindingDomain!.isConstOf ``Expr && ctor.type.bindingBody!.bindingDomain!.isConstOf ``Expr &&
        ctor.type.getForallBody.isConstOf output do return false
    let hook := ctor.type.bindingBody!.bindingBody!.bindingDomain!
    unless hook.isAppOfArity ``Option 1 && hook.appArg!.isForall &&
        hook.appArg!.bindingDomain!.isConstOf tag &&
        hook.appArg!.bindingBody! == q(MetaM Expr) do return false
    unless cached do return true
    let prototype : Expr := q(Lean.MonadCacheT (Expr × Expr) Expr MetaM)
    let args := prototype.getAppArgs.set! 2 (mkConst output)
    return actionDef.value == mkAppN prototype.getAppFn args

open Qq in
/-- The dependent-rewrite traversal returns syntax; its state and the two cache counters
record visited occurrences. Verify the recursive helper, its owning declaration, and the
concrete state and cache types. -/
private def isDepRewriteTraversal (env : Environment) (declName : Name)
    (type : Expr) : Bool := Id.run do
  let origin := `Mathlib.Tactic.DepRewrite
  let some owner := Compiler.isUnsafeRecName? declName | return false
  unless #[`Mathlib.Tactic.DepRewrite.visit, `Mathlib.Tactic.DepRewrite.visitAndCast,
      `Mathlib.Tactic.DepRewrite.visitInner].contains owner && isMarkedMeta env owner do
    return false
  let owned (name : Name) :=
    (env.getModuleIdxFor? name).elim env.mainModule (env.header.moduleNames[·]!) == origin
  unless owned declName && owned owner do return false
  unless env.isAutoDecl declName && (env.find? declName).any (·.isPartial) &&
      (env.find? owner).any (·.type == type) do return false
  let cacheAlias := `Mathlib.Tactic.DepRewrite.M
  let cfg := mkConst `Mathlib.Tactic.DepRewrite.Config
  let ctx := mkConst `Mathlib.Tactic.DepRewrite.Context
  let mode := mkConst `Mathlib.Tactic.DepRewrite.CastMode
  unless owned cacheAlias && owned ctx.constName! &&
      owned cfg.constName! && owned mode.constName! do
    return false
  let some (.inductInfo cm) := env.find? mode.constName! | return false
  let modes := [`Mathlib.Tactic.DepRewrite.CastMode.proofs, `Mathlib.Tactic.DepRewrite.CastMode.all]
  unless !cm.isRec && cm.numParams == 0 && cm.numIndices == 0 && cm.ctors == modes &&
      cm.ctors.all (fun ctor => owned ctor && (env.find? ctor).any fun ci =>
        match ci with
        | .ctorInfo c => c.type == mode && c.induct == mode.constName! && c.numFields == 0
        | _ => false) do
    return false
  let m := mkConst cacheAlias
  unless type == (q(fun m : Type → Type => Expr → Option Expr → m Expr) : Expr).beta #[m] do
    return false
  let ctor? (ind : Expr) (fields : Nat) := do
    let name := ind.constName!
    let some (.inductInfo info) := env.find? name | none
    let [ctor] := info.ctors | none
    let some (.ctorInfo c) := env.find? ctor | none
    guard (!info.isRec && info.numParams == 0 && info.numIndices == 0 &&
      c.induct == name && c.numFields == fields && owned ctor)
    return c.type
  unless ctor? cfg 4 == some ((q(fun mode cfg : Type =>
      TransparencyMode → Occurrences → mode → TransparencyMode → cfg) : Expr).beta #[mode, cfg]) do
    return false
  unless ctor? ctx 8 == some ((q(fun cfg ctx : Type =>
      cfg → Expr → Expr → Expr → Array (FVarId × Expr) → Std.HashSet FVarId →
      HeadIndex → Nat → ctx) : Expr).beta #[cfg, ctx]) do return false
  let some (.defnInfo a) := env.find? cacheAlias | return false
  return a.hints.isAbbrev && a.value ==
    (q(fun ctx : Type => ReaderT ctx (MonadCacheT ExprStructEq (Expr × Nat × Nat)
      (StateRefT Nat MetaM))) : Expr).beta #[ctx]

open Qq in
/-- The congruence theorem generators produce a type, its proof, and kinds of arguments. -/
private def isCongrTheoremBuilder (env : Environment) (declName : Name) (result : Expr)
    (generatedBody : Bool) : Bool := Id.run do
  unless result == q(MetaM CongrTheorem) do return false
  let origin := `Mathlib.Lean.Meta.CongrTheorems
  let process := mkPrivateNameCore origin `Lean.Meta.mkHCongrWithArity'.process
  let worker := Compiler.isUnsafeRecName? declName
  let owner := worker.getD (if generatedBody then declName.getPrefix else declName)
  unless #[`Lean.Meta.mkHCongrWithArity', `Lean.Meta.mkRichHCongr, process].contains owner &&
      isMarkedMeta env owner do return false
  unless #[declName, owner].all (fun n =>
    (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!) == some origin) do return false
  if worker.isSome then
    let some impl := env.find? declName | return false
    unless env.isAutoDecl declName && impl.isPartial &&
        (env.find? owner).any (·.type == impl.type) do return false
  let some (.inductInfo record) := env.find? ``CongrTheorem | return false
  return record.ctors == [``CongrTheorem.mk] &&
      (env.find? ``CongrTheorem.mk).any (·.type == q(Expr → Expr → Array CongrArgKind → CongrTheorem))

/-- The generated evaluators read the two known proof-tactic configuration records. -/
private def isProofConfigEvaluator (env : Environment) (declName : Name) (type : Expr) : Bool :=
  Id.run do
    let congr := `Mathlib.Tactic.CongrExclamation
    let dep := `Mathlib.Tactic.DepRewrite
    let owner := declName.getPrefix
    let (origin, config, term) ←
      if owner == mkPrivateNameCore congr `Congr!.instEvalExprConfig then
        pure (congr, `Congr!.Config, false)
      else if owner == mkPrivateNameCore dep `Mathlib.Tactic.DepRewrite.instEvalExprConfig then
        pure (dep, `Mathlib.Tactic.DepRewrite.Config, false)
      else if owner == mkPrivateNameCore dep `Mathlib.Tactic.DepRewrite.instEvalExprCastMode then
        pure (dep, `Mathlib.Tactic.DepRewrite.CastMode, false)
      else if owner == mkPrivateNameCore dep `Mathlib.Tactic.DepRewrite.instEvalTermCastMode then
        pure (dep, `Mathlib.Tactic.DepRewrite.CastMode, true)
      else return false
    unless declName == Name.str owner (if term then "evalTerm" else "evalExpr") &&
        #[owner, declName].all (fun n =>
          (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!) == some origin) do return false
    let some info := env.find? owner | return false
    let className := if term then `Lean.Elab.ConfigEval.EvalTerm else `Lean.Elab.ConfigEval.EvalExpr
    unless info.type.isAppOfArity className 1 && info.type.appArg!.isConstOf config &&
        (info.value? (allowOpaque := true)).any
          (fun value => value.getUsedConstants.contains declName) do return false
    unless type.getForallArity == 1 do return false
    let out := type.bindingBody!
    if !term then
      return type.bindingDomain!.isConstOf ``Expr && out.isAppOfArity ``MetaM 1 &&
        out.appArg!.isConstOf config
    return out.isAppOfArity ``TermElabM 1 && out.appArg!.isAppOfArity ``Prod 2 &&
      out.appArg!.appFn!.appArg!.isConstOf config && out.appArg!.appArg!.isConstOf ``Expr

private def proofTacticConfig? : Name → Option (Name × Name)
  | `Congr!.elabConfig => some (`Mathlib.Tactic.CongrExclamation, `Congr!.Config)
  | `Convert.elabCheapConfig => some (`Mathlib.Tactic.Convert, `Convert.CheapConfig)
  | `Convert.elabExpensiveConfig => some (`Mathlib.Tactic.Convert, `Convert.ExpensiveConfig)
  | `Mathlib.Tactic.DepRewrite.elabDepRewriteConfig =>
      some (`Mathlib.Tactic.DepRewrite, `Mathlib.Tactic.DepRewrite.Config)
  | `Mathlib.Tactic.elabApplyConfig => some (`Mathlib.Tactic.ApplyWith, `Lean.Meta.ApplyConfig)
  | `Mathlib.Tactic.Abel.elabAbelNFConfig =>
      some (`Mathlib.Tactic.Abel, `Mathlib.Tactic.Abel.AbelNF.Config)
  | `Mathlib.Meta.FunProp.elabFunPropConfig =>
      some (`Mathlib.Tactic.FunProp.Elab, `Mathlib.Meta.FunProp.Config)
  | _ => none

/-- The generated tactic entry points read their respective proof-tactic configurations. -/
private def isProofTacticConfigElab (env : Environment) (declName : Name) (type result : Expr) :
    Bool := Id.run do
  let some (origin, config) := proofTacticConfig? declName | return false
  let configOrigin := if config == `Lean.Meta.ApplyConfig then `Init.Meta.Defs
    else if config == `Mathlib.Meta.FunProp.Config then `Mathlib.Tactic.FunProp.Types
    else origin
  let owner (name : Name) := (env.getModuleIdxFor? name).map (env.header.moduleNames[·]!)
  unless owner declName == some origin && owner config == some configOrigin do return false
  unless type.getForallArity == 3 && type.bindingDomain!.isConstOf ``Syntax &&
      result.isAppOfArity ``Elab.Tactic.TacticM 1 && result.appArg!.isConstOf config do
    return false
  let initial := type.bindingBody!.bindingDomain!
  let recover := type.bindingBody!.bindingBody!.bindingDomain!
  return initial.isAppOfArity ``optParam 2 && initial.appFn!.appArg!.isConstOf config &&
    recover.isAppOfArity ``optParam 2 && recover.appFn!.appArg!.isConstOf ``Bool &&
    recover.appArg!.isConstOf ``Bool.true

/-- Recognize compiler callbacks and meta code that returns elaboration or presentation state. -/
private def isElaborationImplementation (env : Environment) (declName : Name) (type : Expr) :
    Bool := Id.run do
  if (pinnedOperatorReference? env declName).isSome then return true
  let result := type.getForallBody.consumeMData
  let head := result.getAppFn.constName?.getD .anonymous
  if type.isConstOf ``Lean.Server.CodeActionProvider && isMarkedMeta env declName &&
      (Lean.Server.codeActionProviderExt.getState env).contains declName then return true
  -- The parser harness returns either the parsed syntax or its host diagnostic.
  if isMarkedMeta env declName && type.getForallArity == 3 &&
      type.bindingDomain!.isConstOf ``Environment && result.isAppOfArity ``Except 2 &&
      result.appFn!.appArg!.isConstOf ``String then
    let middle := type.bindingBody!.bindingDomain!
    let last := type.bindingBody!.bindingBody!.bindingDomain!
    if declName == `Mathlib.GuardExceptions.captureException &&
        middle.isConstOf ``Lean.Parser.ParserFn && last.isConstOf ``String &&
        result.appArg!.isConstOf ``Syntax then return true
    if declName == `Mathlib.GuardExceptions.parseAsTacticSeq &&
        middle.isConstOf ``String && last.isAppOfArity ``optParam 2 &&
        last.appFn!.appArg!.isConstOf ``String && last.appArg! == mkStrLit "<input>" &&
        result.appArg!.isAppOfArity ``TSyntax 1 then return true
  if isNamedElaborationAction env declName type result then return true
  if elaborationCallbacks.contains head || isIOUnitInitFn env declName then return true
  if isInfoTreeInspector env declName type then return true
  if isMetadataExtensionInit env declName type then return true
  if result.isAppOfArity ``List 1 &&
      result.appArg!.getAppFn.constName?.any elaborationCallbacks.contains then return true
  if liftsCoreDiagnostics type result then return true
  -- Recover the meta phase for compiler-generated helpers with an exact marked owner.
  let owner := declName.getPrefix
  let markedOwner := env.isAutoDecl declName && isMarkedMeta env owner &&
    env.getModuleIdxFor? declName == env.getModuleIdxFor? owner
  let smartMeta := markedOwner && declName == mkSmartUnfoldingNameFor owner &&
    (env.find? owner).any (·.type == type)
  let stepMeta := markedOwner && (env.find? owner).any fun info =>
    (info.value? (allowOpaque := true)).any fun value =>
      let app := value.getLambdaBody.consumeMData
      let args := app.getAppArgs
      let recursor := app.getAppFn.constName?.getD .anonymous
      isBRecOnRecursor env recursor && (env.find? recursor).any fun recInfo =>
        let arity := recInfo.type.getForallArity
        (args[arity ∸ 1]?).any fun step =>
          let parameters := info.type.getForallArity
          step.isConstOf declName ||
            -- These recursors can return a function. The step precedes the result arguments
            -- and captures the unchanged leading parameters of the marked definition.
            (#[``Nat.brecOn, ``List.brecOn].contains recursor && step.getAppFn.isConstOf declName &&
              step.getAppArgs.toList.zipIdx.all fun (arg, i) =>
                i < parameters && arg == mkBVar (parameters ∸ (i + 1)))
  let generatedBody := stepMeta || smartMeta
  let isMeta := generatedBody || isMarkedMeta env declName ||
    (env.isAutoDecl declName && (env.find? declName).any (·.isPartial) &&
      (Compiler.isUnsafeRecName? declName).any fun owner =>
        isMarkedMeta env owner && (env.find? owner).any (·.type == type))
  if isMeta && isTermCongrProofBuilder env declName result then return true
  if isMeta && isCongrTheoremBuilder env declName result generatedBody then return true
  -- These entry points parse the options for their respective proof tactics.
  if declName == `Lean.Meta.Simp.Context.ofArgs &&
      (env.getModuleIdxFor? declName).map (env.header.moduleNames[·]!) == some `Mathlib.Lean.Meta.Simp &&
      result.isAppOfArity ``Lean.Elab.Tactic.TacticM 1 &&
      result.appArg!.isConstOf ``Lean.Meta.Simp.Context &&
      type.getForallArity == 2 && type.bindingDomain!.isAppOfArity ``TSyntax 1 &&
      type.bindingBody!.bindingDomain!.isAppOfArity ``optParam 2 &&
      type.bindingBody!.bindingDomain!.getAppArgs[0]!.isConstOf ``Lean.Meta.Simp.Config then
    let kinds := type.bindingDomain!.appArg!
    if kinds.isAppOfArity ``List.cons 3 &&
        kinds.getAppArgs[1]!.name? == some `Lean.Parser.Tactic.simpArgs &&
        kinds.getAppArgs[2]!.isAppOfArity ``List.nil 1 then return true
  if isMeta && isProofTacticConfigElab env declName type result then return true
  -- An owning module's registered renderer for a known private metadata type produces
  -- diagnostics for that type.
  if isMeta && type.isAppOfArity ``ToString 1 && Meta.isInstanceCore env declName then
    if let some rendered := type.appArg!.constName? then
      if isPrivateName rendered && elaborationStateTypes.contains rendered &&
          env.getModuleIdxFor? rendered == env.getModuleIdxFor? declName then return true
  -- This owning module's registered renderer formats an index and optional expression
  -- for a diagnostic. A producer returning the parameter record still exposes its natural index.
  if isMeta && type.isAppOfArity ``ToMessageData 1 && Meta.isInstanceCore env declName then
    let param := mkPrivateNameCore `Mathlib.Tactic.Linter.UnusedInstancesInType
      `Mathlib.Linter.UnusedInstancesInType.Parameter
    if type.appArg!.isConstOf param &&
        env.getModuleIdxFor? param == env.getModuleIdxFor? declName then return true
  if isMeta && isDepRewriteTraversal env declName type then return true
  if isMeta && isProofConfigEvaluator env declName type then return true
  let actionResult := elaborationActionResult? env isMeta result 8
  let effect := actionResult.isSome
  let payload := actionResult.getD result
  -- These Boolean results control traversal of kernel expressions and declaration metadata.
  let auditor := mkPrivateNameCore `Mathlib.Tactic.Linter.OperatorFidelity
  if isMeta && declName == auditor `Mathlib.Linter.OperatorFidelity.canExposeOperatorData &&
      type.getForallArity == 2 && type.bindingDomain!.isConstOf ``Lean.Meta.Config &&
      type.bindingBody!.bindingDomain!.isConstOf ``ConstantInfo &&
      result.isAppOfArity ``CoreM 1 && result.appArg!.isConstOf ``Bool then return true
  if isMeta && type.getForallArity == 1 && result.isAppOfArity ``StateT 3 then
    let args := result.getAppArgs
    let dom := type.bindingDomain!
    if args[0]!.isConstOf ``AuditResult && args[1]!.isConstOf ``MetaM && args[2]!.isConstOf ``Bool then
      if declName == auditor `Mathlib.Linter.OperatorFidelity.expressionMayReachForbidden &&
          dom.isConstOf ``Expr then return true
      if declName == auditor `Mathlib.Linter.OperatorFidelity.rootFree &&
          dom.isAppOfArity ``Array 1 && dom.appArg!.isConstOf ``Expr then return true
  -- The last field of `goalSignature` records whether to render the goal with named binders.
  if declName == `Mathlib.Tactic.ExtractGoal.goalSignature && isMarkedMeta env declName &&
      result.isAppOfArity ``Lean.Elab.Term.TermElabM 1 then
    let pair := fun x y => mkApp2 (mkConst ``Prod [.zero, .zero]) x y
    let names := mkApp (mkConst ``Array [.zero]) (mkConst ``Name)
    let expected := pair (mkConst ``MessageData)
      (pair (mkConst ``Expr) (pair names (mkConst ``Bool)))
    if payload == expected then return true
  -- `derive` returns the scale from `findCancelFactor` together with its proof term.
  -- The factor computation is also audited at `findCancelFactor`'s own declaration.
  if isMeta && declName == `Mathlib.Tactic.CancelDenoms.derive && effect &&
      payload.isAppOfArity ``Prod 2 && payload.appFn!.appArg!.isConstOf ``Nat &&
      payload.appArg!.isConstOf ``Expr then return true
  -- The Boolean in the proof report records whether its dependency traversal was incomplete.
  if isMeta && declName == mkPrivateNameCore `Mathlib.Tactic.Linter.OperatorFidelity
        `Mathlib.Linter.OperatorFidelity.collectProofAudit &&
      result.isAppOfArity ``Lean.Meta.MetaM 1 &&
      payload.isAppOfArity ``Prod 2 && payload.appArg!.isConstOf ``Bool then
    let records := payload.appFn!.appArg!
    if records.isAppOfArity ``Array 1 &&
        records.appArg!.isConstOf `Mathlib.Linter.OperatorFidelity.DeclarationProofUse then
      return true
  if effect && payload.isConstOf ``Unit then return true
  return (effect || isMeta) &&
    hasElaborationPayload env (env.getModuleIdxFor? declName) (isMeta && effect) payload 8

private def isElaborationEquation (env : Environment) (declName : Name) : Bool :=
  env.isAutoDecl declName && (env.find? declName.getPrefix).any fun parent =>
    isElaborationImplementation env parent.name parent.type

/-- Imported equation theorems are numbered consecutively. This is the existing-declaration
test in Lean’s equation registry. It stops at the first missing name. -/
private partial def hasGeneratedEquation (env : Environment) (owner target : Name) (i : Nat) :
    Bool := Id.run do
  let candidate := mkEqLikeNameFor env owner s!"{eqnThmSuffixBasePrefix}{i + 1}"
  unless env.containsOnBranch candidate do return false
  return candidate == target || hasGeneratedEquation env owner target (i + 1)

/-- Equations generated from a verified toolchain implementation expose the implementation
to proofs. The mathematical operation itself has its own independent specification. -/
private def isToolchainBoundaryEquation (declName : Name) : MetaM Bool := do
  let env ← getEnv
  let isBoundary (name : Name) :=
    isNatMonusPrimitive env name ||
      (lawfulBoundaries.contains name && moduleOwnership env name == .officialToolchain)
  if let some owner ← isEqnThm? declName then return isBoundary owner
  -- Imported equations can predate the reverse lookup in the current environment.
  let some (owner, suffix) := declFromEqLikeName env declName | return false
  unless isBoundary owner do return false
  let origin := (env.getModuleIdxFor? declName).map fun index => env.header.moduleNames[index]!
  if isPrivateName declName then
    -- A legacy import exposes definition bodies, even when a module importer generated a
    -- private equation. Compare the canonical private name and the existing toolchain equation.
    let some origin := origin | return false
    let canonical := Name.str owner suffix
    unless declName == mkPrivateNameCore origin canonical do return false
    unless suffix == unfoldThmSuffix || isEqnReservedNameSuffix suffix do return false
    let some (.thmInfo info) := env.find? declName | return false
    let matchesReference (name : Name) := match env.find? name with
      | some (.thmInfo reference) =>
        moduleOwnership env name == .officialToolchain &&
          info.levelParams == reference.levelParams && info.type == reference.type
      | _ => false
    return matchesReference canonical || env.header.moduleNames.any fun moduleName =>
      matchesReference (mkPrivateNameCore moduleName canonical)
  let equationEnv := env.setMainModule (origin.getD env.mainModule)
  unless mkEqLikeNameFor equationEnv owner suffix == declName do
    return false
  -- The official unfolding-equation lookup returns this canonical name immediately when it
  -- already exists. No equation needs to be generated to verify that branch.
  if suffix == unfoldThmSuffix then return equationEnv.contains declName
  unless isEqnReservedNameSuffix suffix do return false
  let first := mkEqLikeNameFor equationEnv owner eqn1ThmSuffix
  unless equationEnv.contains first do return false
  let some (.defnInfo info) := equationEnv.find? owner | return false
  if isMatcherCore equationEnv owner || (← withEnv equationEnv <| isProp info.type) then
    return false
  return declName == first || hasGeneratedEquation equationEnv owner declName 1

private def isTheorem (env : Environment) (name : Name) : Bool :=
  env.find? name |>.any fun
    | .thmInfo _ => true
    | _ => false

/-- With its default kind, `Lean.Meta.mkAuxLemma` declares a theorem that abstracts a nested proof
under a name ending in the component `_proof_<i>`, extended by an index `_<j>` for each enclosing
elaboration branch. The name extends the current auxiliary naming prefix, usually the declaration
being elaborated, and is private in a non-exporting module context; the macro scopes of a hygienic
prefix follow the indices. The theorem proves the obligation of a proof argument in the elaborated
term, whose own statement and data are audited at its declaration. Its signature is therefore a
proof dependency, also when a command such as `#grind_lint` leaves the theorem without an owner.
Lemmas of other kinds, such as `_simp`, and unsafe helpers, which `mkAuxLemma` declares as
definitions, are audited as ordinary declarations. -/
private def isGeneratedProofHelper (env : Environment) (declName : Name) : Bool :=
  isTheorem env declName && match declName.eraseMacroScopes with
    | .str _ s => match s.splitOn "_" with
      | "" :: "proof" :: indices@(_ :: _) =>
        indices.all fun index => !index.isEmpty && index.all Char.isDigit
      | _ => false
    | _ => false

/-- Recognize declarations with a proposition as their codomain using their kernel types.
An unknown codomain still requires type inference at the use site. -/
private def isKnownProof (env : Environment) (info : ConstantInfo) : Bool := Id.run do
  if let .thmInfo _ := info then return true
  let result := info.type.getForallBody.consumeMData
  let some head := result.getAppFn.constName? | return false
  let some family := env.find? head | return false
  return (checkedForallBody (fun _ => true) result.getAppNumArgs family.type).any fun body =>
    body.consumeMData == .sort .zero

private def reduceProjectionCore? (expr : Expr) : MetaM (Option Expr) := do
  let .const name _ := expr.getAppFn | return none
  let some info ← getProjectionFnInfo? name | return none
  let args := expr.getAppArgs
  let some structureArg := args[info.numParams]? | return none
  unless structureArg.getAppFn.isConstOf info.ctorName do return none
  let fields := structureArg.getAppArgs
  let index := info.numParams + info.i
  let some selected := fields[index]? | return none
  return some selected

/-- Distribute a stuck projection over the alternatives of a conditional structure. Keep the
condition and its decision procedure, since changing the selected branch may change the result. -/
private def conditionalProjection? (fn : Expr) (args : Array Expr) (index : Nat) (choice : Expr) :
    MetaM (Option (Array Expr)) := do
  unless choice.isAppOfArity ``ite 5 || choice.isAppOfArity ``dite 5 do return none
  let project (branch : Expr) := mkAppN fn <| args.set! index branch
  let #[_, condition, decision, yes, no] := choice.getAppArgs | return none
  if choice.isAppOf ``ite then return some #[condition, decision, project yes, project no]
  let projectBranch (branch : Expr) (hypothesis : Expr) :=
    withLocalDeclD `h hypothesis fun h => mkLambdaFVars #[h] (project (mkApp branch h))
  return some #[condition, decision, ← projectBranch yes condition,
    ← projectBranch no (mkNot condition)]

private def canExposeOperatorData (config : Config) (info : ConstantInfo) : CoreM Bool := do
  if forbiddenRoots.contains info.name || isLawfulBoundary (← getEnv) info.name ||
      info.name == ``ite || info.name == ``dite then return false
  canUnfoldDefault config info

/-- Expose a constructor or conditional without evaluating a choice before auditing it. -/
private def exposeProjectionPayload (payload : Expr) : MetaM Expr := do
  let env ← getEnv
  let stop (expr : Expr) := expr.isAppOf ``ite || expr.isAppOf ``dite ||
    expr.getAppFn.constName?.any fun name =>
      forbiddenRoots.contains name || isLawfulBoundary env name
  let head := payload.getAppFn
  let payload ← if !stop payload then
    if let some (.opaqueInfo info) := head.constName?.bind env.find? then
      let value ← instantiateValueLevelParams (.opaqueInfo info) head.constLevels!
        (allowOpaque := true)
      pure <| mkAppN value payload.getAppArgs
    else pure payload
  else pure payload
  withOptions (fun opts => smartUnfolding.set opts false) <|
    withConfig (fun config => { config with iota := false }) <|
      withCanUnfoldPred canExposeOperatorData <|
        withTransparency .all <| whnfHeadPred payload fun expr => pure (!stop expr)

/-- The long name quotation uses literal components and the standard dictionary for numerals. -/
private def quotedOwnerName? : Expr → Option Name
  | .app (.app (.const ``Name.mkStr _) p) (.lit (.strVal s)) => (quotedOwnerName? p).map (·.str s)
  | .app (.app (.const ``Name.mkNum _) p) e => do
    let i ← e.nat?
    guard (e == mkNatLit i)
    return (← quotedOwnerName? p).num i
  | e => do
    let name ← e.name?
    guard (e == toExpr name)
    return name

private def expressionConstants (env : Environment) (expr : Expr) : NameSet :=
  let constants := expr.getUsedConstantsAsSet
  let addsSimpEntry := constants.contains ``Lean.Meta.SimpTheorems.addConst
  if !addsSimpEntry && (expr.find? (·.isProj)).isNone then constants else runST fun world => do
    let names ← (ST.mkRef constants : ST world (ST.Ref world NameSet))
    expr.forEach (m := ST world) (ω := world) fun e => do
      if addsSimpEntry && e.isAppOfArity ``Lean.Meta.SimpTheorems.addConst 5 then
        if let some name := quotedOwnerName? e.getAppArgs[1]! then
          if (env.find? name).isSome then names.modify (·.insert name)
      if let .proj typeName index _ := e then
        -- Field types can carry dependencies through a kernel projection.
        let projection := do
          let info ← getStructureInfo? env typeName
          let field ← info.fieldNames[index]?
          getProjFnForField? env typeName field
        names.modify fun names =>
          match projection, env.find? typeName with
          | some field, _ => names.insert field
          | none, some (.inductInfo info) => info.ctors.foldl (·.insert ·) names
          | none, _ => names
    names.get

private def declarationTypesAndRules (info : ConstantInfo) : List Expr :=
  info.type :: match info with
    | .recInfo recursor => recursor.rules.map (·.rhs)
    | _ => []

private def constantDependencies (env : Environment) (info : ConstantInfo)
    (includeValue := true) : Array Name := Id.run do
  let mut expressions := declarationTypesAndRules info
  let checkValue : Bool := match info with
    | .thmInfo _ =>
      let owner := moduleOwnership env info.name
      owner == .project || owner == .generatedProject
    | _ => true
  if includeValue && checkValue then
    if let some value := info.value? (allowOpaque := true) then
      expressions := expressions ++ [value]
  let mut names := #[]
  for expr in expressions do
    for name in expressionConstants env expr do names := names.push name
  return names

private def semanticEdges (env : Environment) (name : Name) :
    StateT AuditResult MetaM (Option (Array Name)) := do
  let state ← get
  if let some edges := state.dependencyCache.dependencies.find? name then return some edges
  let some info := env.find? name | return none
  -- An imported proof's type is still examined. Its value contributes proof-source edges.
  let deferred := state.shareProofSources && isKnownProof env info
  let edges := constantDependencies env info (includeValue := !deferred)
  set { state with
    dependencyCache := { state.dependencyCache with
      dependencies := state.dependencyCache.dependencies.insert name edges }
    deferredProofs := if deferred then state.deferredProofs.insert name else state.deferredProofs }
  return some edges

private inductive ReachClass where
  | root | boundary | expand
  deriving BEq

private def expressionMayReachForbidden (expr : Expr) : StateT AuditResult MetaM Bool := do
  let env ← getEnv
  let state ← get
  let reachable := state.dependencyCache.reachable
  let unreachable := state.dependencyCache.unreachable
  let classify := fun name =>
    if forbiddenRoots.contains name || reachable.contains name then ReachClass.root
    else if unreachable.contains name || state.coveredProofs.contains name ||
        state.coveredDefinitions.contains name || isLawfulBoundary env name ||
        elaborationCallbacks.contains name || elaborationEffects.contains name
    then ReachClass.boundary
    else ReachClass.expand
  -- Classification is stable throughout this search. Schedule each non-boundary node once,
  -- retaining every incoming edge for the backward reachability pass.
  let mut classes : Std.HashMap Name ReachClass := {}
  let mut pending : Array (Name × ReachClass) := #[]
  let mut seen : NameSet := {}
  for name in expressionConstants env expr do
    let cls := classify name
    if cls == .root then return true
    classes := classes.insert name cls
    if cls == .expand then
      seen := seen.insert name
      pending := pending.push (name, cls)
  let mut parents : Std.HashMap Name (List Name) := {}
  let mut sources : Array Name := #[]
  let mut processed := 0
  let mut complete : Bool := true
  while let some (name, cls) := pending.back? do
    pending := pending.pop
    if cls == .root then
      sources := sources.push name
      continue
    processed := processed + 1
    if processed % 1024 == 0 then
      Core.checkSystem "operator fidelity dependency search"
    let some edges ← semanticEdges env name | do
      complete := false
      modify fun result => { result with
        incomplete := true
        unavailableConstants := result.unavailableConstants.insert name }
      continue
    for dependency in edges do
      let (cls, cached) := match classes[dependency]? with
        | some cls => (cls, true)
        | none => (classify dependency, false)
      if !cached then classes := classes.insert dependency cls
      if cls == .boundary then continue
      parents := parents.insert dependency (name :: (parents[dependency]?.getD []))
      if seen.contains dependency then continue
      seen := seen.insert dependency
      pending := pending.push (dependency, cls)
  -- Negative results are valid in cyclic components only after visiting every outgoing edge.
  let found := !sources.isEmpty
  let mut live : NameSet := {}
  while let some name := sources.back? do
    sources := sources.pop
    if live.contains name then continue
    live := live.insert name
    for parent in (parents[name]?.getD []) do sources := sources.push parent
  let mut absent := unreachable
  if complete then
    for name in seen do
      unless live.contains name do absent := absent.insert name
  modify fun result => { result with dependencyCache := {
    result.dependencyCache with reachable := reachable ++ live, unreachable := absent } }
  return found

private def rootFree (expressions : Array Expr) : StateT AuditResult MetaM Bool := do
  let state ← get
  if state.incomplete then return false
  let check := expressions.anyM fun e =>
    if e.hasMVar then pure true else expressionMayReachForbidden e
  let (mayReach, updated) ← liftM <| check.run state
  if updated.incomplete then return false
  set updated
  return !mayReach

/-- Record proof dependencies conservatively by following the constants in the expression.
Mathematical statements and data, including emitted declarations, undergo the semantic audit. -/
private def auditProofNames (source : Name) (names : NameSet) (shareSources : Bool) :
    StateT AuditResult MetaM Unit := do
  let env ← getEnv
  let state ← get
  let mut pending := #[]
  for name in names do pending := pending.push (name, source)
  -- The package report is a union of sources. A declaration-indexed query starts with a
  -- fresh visitation set so it can attribute a shared dependency to each caller.
  let mut checked := if shareSources then state.dependencyCache.proofSourcesChecked else {}
  let mut complete := true
  let mut budget := 100000
  while let some (name, origin) := pending.back? do
    pending := pending.pop
    if forbiddenRoots.contains name then
      addRoot .proof name origin (moduleOwnership env origin)
      continue
    if checked.contains name || isLawfulBoundary env name || state.coveredProofs.contains name then
      continue
    if budget == 0 then
      modify fun result => { result with
        incomplete := true
        incompleteReason := result.incompleteReason <|> some "proof dependency budget exhausted" }
      return
    if budget % 1024 == 0 then
      Core.checkSystem "operator fidelity proof dependencies"
    budget := budget ∸ 1
    checked := checked.insert name
    let some info := env.find? name | do
      complete := false
      modify fun result => { result with
        incomplete := true
        unavailableConstants := result.unavailableConstants.insert name }
      continue
    let cached := if state.shareProofSources && isKnownProof env info then none
      else state.dependencyCache.dependencies.find? name
    let edges := match cached with
      | some edges => edges
      | none => constantDependencies env info
    for dependency in edges do pending := pending.push (dependency, name)
  if complete && shareSources then
    modify fun result => { result with
      dependencyCache := { result.dependencyCache with proofSourcesChecked := checked } }

private def auditProofDependencies (source : Name) (expr : Expr) (shareSources : Bool) :
    StateT AuditResult MetaM Unit := do
  auditProofNames source (expressionConstants (← getEnv) expr) shareSources

/-- A persistent-array fold starting at zero traverses the root and tail. Select this branch
only when its actual decision reduces to true. The nonzero branch computes an offset. -/
private def zeroStartPersistentFold? (expr : Expr) : MetaM (Option Expr) := do
  unless expr.appArg! == mkNatLit 0 || expr.appArg! == mkRawNatLit 0 do return none
  let some (.defnInfo decl) := (← getEnv).find? ``Lean.PersistentArray.foldlM | return none
  let value := decl.value.instantiateLevelParamsNoCache decl.levelParams expr.getAppFn.constLevels!
  let body := value.beta expr.getAppArgs
  unless body.isAppOfArity ``ite 5 do return none
  let branches := body.getAppArgs
  unless (← whnf branches[2]!).isAppOf ``Decidable.isTrue do return none
  return some branches[3]!

/-- The concrete string searcher's steps satisfy `lawfulToForwardSearcherModel` for a nonempty
pattern. For an empty pattern they follow `toList_emptyBefore_eq` and `toList_emptyAt_eq`.
`Std.Iter.foldl_toList` specifies how replacement renders these steps. -/
private def standardStringReplaceInputs? (expr : Expr) : Option (Array Expr) := do
  guard (expr.isAppOfArity ``String.replace 9 || expr.isAppOfArity ``String.replace 10)
  let args := expr.getAppArgs
  let #[patTy, searcher, iter, loop, replTy, slice, subject, pattern, matching] :=
    args.extract 0 9 | none
  guard <| patTy.isConstOf ``String && replTy.isConstOf ``String &&
    searcher.isConstOf ``String.Slice.Pattern.ForwardSliceSearcher &&
    iter.isConstOf ``String.Slice.Pattern.ForwardSliceSearcher.instIteratorIdSearchStep &&
    loop.isConstOf ``String.Slice.Pattern.ForwardSliceSearcher.instIteratorLoopIdSearchStep &&
    slice.isConstOf ``String.instToSlice &&
    matching.isAppOfArity ``String.Slice.Pattern.ForwardSliceSearcher.instToForwardSearcher_1 1 &&
    matching.appArg! == pattern
  return #[subject, pattern] ++ args.extract 9 10

/-- These operations pass arbitrary client results through elaboration monads. Check their
data bodies individually before using the package's existing definition coverage. -/
private def isContextTransport (env : Environment) (n : Name) : Bool :=
  #[`Lean.Elab.ContextInfo.runCoreMWithMessages, `Lean.Elab.ContextInfo.runMetaMWithMessages,
    `Lean.Elab.ContextInfo.runTactic, `Lean.Elab.ContextInfo.runTacticCode,
    `Lean.Elab.ContextInfo.runCoreMCapturingInfoTree,
    `Lean.Elab.ContextInfo.runMetaMCapturingInfoTree,
    `Lean.Elab.ContextInfo.runTacticCapturingInfoTree].contains n &&
    (env.getModuleIdxFor? n).any (env.header.moduleNames[·]! == `Mathlib.Lean.ContextInfo)

private def goalEvaluatorReference (mvarId : MVarId) (tacticCode : Syntax)
    (ctx : Elab.Term.Context := {}) (s : Elab.Term.State := {}) : MetaM (List MVarId) := do
  instantiateMVarDeclMVars mvarId
  let go : Elab.Term.TermElabM (List MVarId) :=
    Elab.Term.withSynthesize (Elab.Tactic.run mvarId
      (Elab.Tactic.evalTactic tacticCode *> Elab.Tactic.pruneSolvedGoals))
  go.run' ctx s

/-- Authenticate the goal evaluator against the tactic computation that returns the surviving
metavariables. The type and value must match, including the concrete monad dictionaries. -/
private def isGoalEvaluator (env : Environment) (n : Name) : Bool := Id.run do
  unless n == `Lean.Elab.runTactic' &&
      (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!) ==
        some `Mathlib.Lean.Elab.Tactic.Meta do return false
  let some (.defnInfo actual) := env.find? n | return false
  let some (.defnInfo reference) := env.find? ``goalEvaluatorReference | return false
  return actual.safety == .safe && (Compiler.getImplementedBy? env n).isNone &&
    (getExternAttrData? env n).isNone && actual.type == reference.type &&
    actual.value == reference.value

private def termContextReader : Elab.Term.TermElabM Elab.Term.Context := read
private def termStateGetter : Elab.Term.TermElabM Elab.Term.State := get

/-- Both reads are closed host operations. A different action, including a user-supplied
reader or state dictionary, retains its ordinary dependency audit. -/
private def isLiftedTermRead (env : Environment) (e : Expr) : Bool := Id.run do
  unless e.isAppOfArity ``Elab.Command.liftTermElabM 2 do return false
  let #[out, action] := e.getAppArgs | return false
  let getter? := if out.isConstOf ``Elab.Term.Context then some ``termContextReader
    else if out.isConstOf ``Elab.Term.State then some ``termStateGetter else none
  let some getter := getter? | return false
  return (env.find? getter).any fun info => info.value? (allowOpaque := true) == some action

private def isCanonicalAtomMonad (effect monad : Expr) : Bool := Id.run do
  unless effect.isConstOf `Mathlib.Tactic.AtomM && monad.isAppOfArity ``ReaderT.instMonad 3 do
    return false
  let #[context, carrier, stateMonad] := monad.getAppArgs | return false
  unless context.isConstOf `Mathlib.Tactic.AtomM.Context && carrier.isAppOfArity ``StateRefT' 3 &&
      stateMonad.isAppOfArity ``StateRefT'.instMonad 4 do return false
  let #[world, state, base] := carrier.getAppArgs | return false
  let #[dWorld, dState, dBase, dMonad] := stateMonad.getAppArgs | return false
  return world.isConstOf ``IO.RealWorld && state.isConstOf `Mathlib.Tactic.AtomM.State &&
    base.isConstOf ``MetaM && dWorld == world && dState == state && dBase == base &&
    dMonad.isConstOf ``Lean.Meta.instMonadMetaM

open Qq in
/-- The translation reader runs over the standard expression cache, free-variable state and MetaM. -/
private def isReplacementBind (env : Environment) (expr : Expr) : Bool := Id.run do
  unless expr.isAppOf ``Bind.bind && expr.getAppNumArgs ≥ 6 do return false
  let args := expr.getAppArgs
  let effect := args[0]!
  let name := `Mathlib.Tactic.Translate.ReplacementM
  unless effect.isConstOf name &&
      (env.getModuleIdxFor? name).map (env.header.moduleNames[·]!) ==
        some `Mathlib.Tactic.Translate.Core do return false
  let some (.defnInfo info) := env.find? name | return false
  unless info.hints.isAbbrev && info.value ==
      (q(ReaderT (Array FVarId) (MonadCacheT ExprStructEq Expr
        (StateRefT (Std.HashSet FVarId) MetaM))) : Expr) do
    return false
  let inst := args[1]!
  return inst.isAppOfArity ``Monad.toBind 2 && inst.appFn!.appArg! == effect &&
    inst.appArg! == (q((ReaderT.instMonad : Monad (ReaderT (Array FVarId)
      (MonadCacheT ExprStructEq Expr (StateRefT (Std.HashSet FVarId) MetaM))))) : Expr)

/-- The canonical host bind executes the supplied action and continuation. -/
private def isHostBind (e : Expr) : Bool := Id.run do
  unless e.isAppOfArity ``Bind.bind 6 do return false
  let args := e.getAppArgs
  let effect := args[0]!
  let inst := args[1]!
  unless inst.isAppOfArity ``Monad.toBind 2 && inst.appFn!.appArg! == effect do return false
  let monad := inst.appArg!
  return (effect.isConstOf ``Elab.Command.CommandElabM &&
      monad.isConstOf ``Elab.Command.instMonadCommandElabM) ||
    (effect.isConstOf ``MetaM && monad.isConstOf ``Lean.Meta.instMonadMetaM) ||
    (effect.isConstOf ``CoreM && monad.isConstOf ``Lean.Core.instMonadCoreM) ||
    (effect.isConstOf ``Elab.Term.TermElabM && monad.isConstOf ``Elab.Term.instMonadTermElabM) ||
    isCanonicalAtomMonad effect monad

/-- ContextInfo's state update appends the messages and traces of the inner CoreM action
to those of the surrounding command. InfoTree buffers also contain elaboration metadata. -/
private def isContextDiagnosticAppend (env : Environment) (source : Name) (e : Expr) : Bool :=
  Id.run do
    if e.isAppOfArity ``Lean.MessageLog.append 2 then
      let #[left, right] := e.getAppArgs | return false
      return isContextTransport env source &&
        left.isAppOfArity ``Elab.Command.State.messages 1 &&
        right.isAppOfArity ``Core.State.messages 1
    unless e.isAppOfArity ``Lean.PersistentArray.append 3 do return false
    let #[type, left, right] := e.getAppArgs | return false
    if type.isConstOf ``InfoTree then return true
    return type.isConstOf ``TraceElem && isContextTransport env source &&
      left.isAppOfArity ``TraceState.traces 1 && right.isAppOfArity ``TraceState.traces 1 &&
      left.appArg!.isAppOfArity ``Elab.Command.State.traceState 1 &&
      right.appArg!.isAppOfArity ``Core.State.traceState 1

/-- Check the owning modules of the binomial-heap conversion and Aesop probability projection. -/
private def isPercentOrHeapOperation (env : Environment) (name : Name) : Bool := Id.run do
  if name == `Batteries.BinomialHeap.Imp.HeapNode.toHeap then
    return (env.getModuleIdxFor? name).any
      (env.header.moduleNames[·]! == `Batteries.Data.BinomialHeap.Basic)
  unless name == `Aesop.Percent.toFloat &&
      (env.getModuleIdxFor? name).any (env.header.moduleNames[·]! == `Aesop.Percent) do return false
  let some (.ctorInfo ctor) := env.find? `Aesop.Percent.mk | return false
  let some (.defnInfo getter) := env.find? name | return false
  let .lam _ ty (.proj `Aesop.Percent 0 (.bvar 0)) _ := getter.value | return false
  return ty.isConstOf `Aesop.Percent && ctor.numParams == 0 && ctor.numFields == 1

/-- Recognize standard natural and scientific Float literals without evaluating their inputs. -/
private def isFloatLiteral (e : Expr) : Bool := Id.run do
  if e.isAppOfArity ``Float.ofScientific 3 then
    let #[m, sign, exponent] := e.getAppArgs | return false
    return natLiteral m && boolLiteral sign && natLiteral exponent
  if e.isAppOfArity ``OfScientific.ofScientific 5 then
    let #[ty, inst, m, sign, exponent] := e.getAppArgs | return false
    return ty.isConstOf ``Float && inst.isConstOf ``instOfScientificFloat &&
      m.rawNatLit?.isSome && boolLiteral sign && exponent.rawNatLit?.isSome
  unless e.isAppOfArity ``OfNat.ofNat 3 do return false
  let #[ty, n, inst] := e.getAppArgs | return false
  return ty.isConstOf ``Float && n.rawNatLit?.isSome && inst == mkApp (mkConst ``instOfNatFloat) n
where
  natLiteral (n : Expr) := n.rawNatLit?.isSome || n.nat?.any fun i => n == mkNatLit i
  boolLiteral (b : Expr) := b.isConstOf ``Bool.true || b.isConstOf ``Bool.false

/-- Unfold a saturated application of a particular external declaration in its owning module. -/
private def plausibleBody? (env : Environment) (e : Expr) (name mod : Name) (arity : Nat) :
    Option Expr := do
  guard (e.isAppOfArity name arity &&
    (env.getModuleIdxFor? name).map (env.header.moduleNames[·]!) == some mod)
  let some (.defnInfo i) := env.find? name | none
  let body := i.value.instantiateLevelParamsNoCache i.levelParams e.getAppFn.constLevels!
  return body.beta e.getAppArgs

open Qq in
/-- Specialize the standard bounded sampler at an actual zero lower bound. Keep its
original lift, random generator, state transition, proof and result constructor. -/
private def zeroBasedPlausibleDraw? (env : Environment) (e : Expr) : Option Expr := do
  let lifted ← plausibleBody? env e `Plausible.Gen.choose `Plausible.Gen 6
  let #[t, ord, dict, lo, hi, _] := e.getAppArgs | none
  guard (t.isConstOf ``Nat && ord.isConstOf ``instLENat && lo == q(0 : Nat) &&
    dict.isAppOfArity `Plausible.Random.instBoundedRandomNat 2 &&
    dict.appFn!.appArg!.isConstOf ``Id && dict.appArg!.isConstOf ``Id.instMonad &&
    lifted.isAppOfArity ``liftM 5)
  let field ← plausibleBody? env lifted.appArg! `Plausible.Random.randBound `Plausible.Random 9
  let args := field.getAppArgs
  guard (field.isAppOfArity `Plausible.BoundedRandom.randomR 9 && args[3]! == dict &&
    args[5]! == lo && args[6]! == hi)
  let record ← plausibleBody? env dict `Plausible.Random.instBoundedRandomNat `Plausible.Random 2
  guard (record.isAppOfArity `Plausible.BoundedRandom.mk 4)
  let draw := record.appArg!.beta (args.extract 4 9)
  let subZero := q(fun n : Nat => @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) n 0)
  let width := subZero.beta #[hi]
  let reduced := draw.replace fun x => if x == width then some hi else none
  guard (reduced != draw)
  return lifted.appFn!.app reduced

open Qq in
private def canonicalQsortEnd? (e : Expr) : Option Expr := do
  let .const name levels := e.getAppFn | none
  guard (name == ``Array.qsort)
  let #[elem, xs, _, _, hi] := e.getAppArgs | none
  let size := mkApp2 (mkConst ``Array.size levels) elem xs
  let oldEnd := q(fun n : Nat => @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) n 1)
  guard (hi.consumeMData == oldEnd.beta #[size])
  return mkApp e.appFn! (mkApp2 (mkConst ``Nat.monus) size (mkNatLit 1))

open Qq in
private def elapsedAesopNanos? (e : Expr) : Option Expr := do
  guard (e.isAppOfArity `Aesop.Nanos.mk 1)
  let stop := mkBVar 0
  let start := mkBVar 2
  let difference := q(fun a b : Nat => @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) a b)
  guard (e.appArg! == difference.beta #[stop, start])
  return mkApp e.appFn! (mkApp2 (mkConst ``Nat.monus) stop start)

open Qq in
private def persistentTailIndex? (e : Expr) : Option Expr := do
  guard (e.isAppOfArity ``USize.ofNat 1)
  let old := e.appArg!
  guard (old.isAppOfArity ``HSub.hSub 6)
  let size := old.appFn!.appArg!
  guard (size.isAppOfArity ``Lean.PersistentArray.size 2 && size.appArg!.isBVar)
  let predecessor := q(fun n : Nat => @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) n 1)
  guard (old == predecessor.beta #[size])
  return mkApp e.appFn! (mkApp2 (mkConst ``Nat.monus) size (mkNatLit 1))

open Qq in
private def canonicalUnfoldPriority? (e : Expr) : Option Expr := do
  guard (e.isAppOfArity ``HSub.hSub 6)
  let index := e.appArg!
  let oldPriority := q(fun i : Nat => @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) 100 i)
  guard (e == oldPriority.beta #[index])
  return mkApp2 (mkConst ``Nat.monus) (mkNatLit 100) index

/-- Transform a terminal expression, preserving every preceding binder, type, and let value. -/
private def mapTerminalBody? (e : Expr) (f : Expr → Option Expr) : Option Expr := do
  match e with
  | .lam _ t b _ => return e.updateLambdaE! t (← mapTerminalBody? b f)
  | .letE _ t v b _ => return e.updateLetE! t v (← mapTerminalBody? b f)
  | _ => f e

open Qq in
private def binderRangeBranch? (branch : Expr) (isLet : Bool) : Option Expr :=
  mapTerminalBody? branch fun pack => do
    let packer := if isLet then ``Expr.mkDataForLet else ``Expr.mkDataForBinder
    guard (pack.isAppOfArity packer 7)
    let fields := pack.getAppArgs
    let bound := fields[1]!
    guard (bound.isAppOfArity ``Max.max 4)
    -- The recursive body is the second child of a binder and the third child of a let.
    let rest := Expr.proj ``PProd 1 (mkBVar 1)
    let body := Expr.proj ``PProd 0 (if isLet then Expr.proj ``PProd 1 rest else rest)
    let range := mkApp (mkConst ``UInt32.toNat) (mkApp (mkConst ``Expr.Data.looseBVarRange) body)
    let old := q(fun left n : Nat =>
      max left (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) n 1))
    guard (bound == old.beta #[bound.appFn!.appArg!, range])
    let newBound := mkApp bound.appFn! (mkApp2 (mkConst ``Nat.monus) range (mkNatLit 1))
    return mkAppN pack.getAppFn (fields.set! 1 newBound)

/-- Rebuild only the three loose-bound-variable ranges in the pinned `Expr.data` recursion. -/
private def exprDataWorkerBody? (env : Environment) (e : Expr) : Option Expr := do
  let worker := `Lean.Expr.data._f
  guard (e.getAppFn.isConstOf worker)
  guard ((env.getModuleIdxFor? worker).any (env.header.moduleNames[·]! == `Lean.Expr))
  let info ← env.find? ``Expr.data
  let owner := (← info.value?).getLambdaBody
  guard (owner.isAppOfArity ``Expr.brecOn 3 && owner.appArg!.isConstOf worker)
  let info ← env.find? worker
  let body ← mapTerminalBody? (← info.value?) fun matcher => do
    let matcherName := mkPrivateNameCore `Lean.Expr `Lean.Expr.data.match_1
    guard (matcher.isAppOfArity matcherName 15)
    let args := matcher.getAppArgs
    let lam ← binderRangeBranch? args[10]! false
    let forallE ← binderRangeBranch? args[11]! false
    let letE ← binderRangeBranch? args[12]! true
    return mkAppN matcher.getAppFn (((args.set! 10 lam).set! 11 forallE).set! 12 letE)
  return body.beta e.getAppArgs

/-- Recover the original metadata computation with monus at its checked subtraction sites,
then apply the caller's arguments. -/
private def knownMetadataBody? (env : Environment) (e : Expr) : Option Expr := do
  let .const name levels := e.getAppFn | none
  if name == `Lean.Expr.data._f then return ← exprDataWorkerBody? env e
  let expectedModule ← match name with
    | `Lean.PersistentArray.mkNewTail => some `Lean.Data.PersistentArray
    | `Aesop.time => some `Aesop.Util.Basic
    | `Lean.addTraceAsMessages => some `Lean.Util.Trace
    | `Lean.Meta.collectAboveThreshold => some `Lean.Meta.Diagnostics
    | `Plausible.TotalFunction.reprAux => some `Plausible.Functions
    | `Lean.Meta.mkSimpEntryOfDeclToUnfold =>
        some `Lean.Meta.Tactic.Simp.SimpTheorems
    | _ => none
  let mod ← env.getModuleIdxFor? name
  guard (env.header.moduleNames[mod]! == expectedModule)
  let some (.defnInfo info) := env.find? name | none
  guard (info.type.getForallArity == e.getAppNumArgs)
  let value := info.value.instantiateLevelParamsNoCache info.levelParams levels
  let rewrite := match name with
    | `Lean.PersistentArray.mkNewTail => persistentTailIndex?
    | `Aesop.time => elapsedAesopNanos?
    | `Lean.Meta.mkSimpEntryOfDeclToUnfold => canonicalUnfoldPriority?
    | _ => canonicalQsortEnd?
  let rewritten := value.replace rewrite
  guard (rewritten != value)
  return rewritten.beta e.getAppArgs

/-- Match the first-order application pattern in a closed reference function. Its lambda
parameters are the caller's data; other nodes, including dictionaries and locally bound lambdas,
must occur literally. Repeated parameters must agree. -/
private def referenceInputs? (reference application : Expr) : Option (Array Expr) := do
  let rec matchArgs (p actual : Expr) (seen : Array (Option Expr)) (inputs : Array Expr) :
      Option (Array (Option Expr) × Array Expr) := do
    match p with
    | .bvar i =>
      let old ← seen[i]?
      if let some prior := old then guard (prior.equal actual)
      return (seen.set! i (some actual), inputs.push actual)
    | .app f arg =>
      let .app g val := actual | none
      let (seen, inputs) ← matchArgs f g seen inputs
      matchArgs arg val seen inputs
    | _ =>
      guard (!p.hasLooseBVars && p.equal actual)
      return (seen, inputs)
  let (seen, inputs) ← matchArgs reference.getLambdaBody application
    (Array.replicate reference.getNumHeadLambdas none) #[]
  guard (seen.all Option.isSome)
  return inputs

open Qq in
/-- The rewrite widget synthesizes arguments for each lemma it presents. Its displayed length
and ranking remain part of the ordinary data audit. -/
private def widgetRewriteReference? (env : Environment) (source : Name) (app : Expr) :
    Option Expr := do
  guard (app.getAppFn.isConstOf ``Lean.Meta.synthAppInstances)
  guard (isMarkedMeta env source && #[`Mathlib.Tactic.LibraryRewrite.checkRewrite,
    `Mathlib.Tactic.LibraryRewrite.checkAndSortRewriteLemmas,
    `Mathlib.Tactic.LibraryRewrite.getImportRewrites].contains source)
  guard ((env.getModuleIdxFor? source).map (env.header.moduleNames[·]!) ==
    some `Mathlib.Tactic.Widget.LibraryRewrite)
  return q(fun (mvars : Array Expr) (binders : Array BinderInfo) =>
    Lean.Meta.synthAppInstances `rw?? default mvars binders false false)

open Qq in
/-- The existential-equality simproc substitutes the selected hypothesis in its proof goal. -/
private def existsAndEqSubstReference? (env : Environment) (source : Name) (app : Expr) :
    Option Expr := do
  guard (#[`ExistsAndEq.existsAndEqCore, `ExistsAndEq.mkBeforeToAfter].contains source &&
    (env.getModuleIdxFor? source).map (env.header.moduleNames[·]!) ==
      some `Mathlib.Tactic.Simproc.ExistsAndEq && app.isAppOfArity ``Lean.Meta.substCore 6)
  return q(fun (g : MVarId) (h : FVarId) (symm : Bool) => Lean.Meta.substCore g h (symm := symm))

open Qq in
/-- The operator elaborator's applicability tests use these concrete operations on carriers,
implicit instances, and proof syntax. Inspect their supplied operands and callbacks. -/
private def operatorPolicyReference? (env : Environment) (source : Name) (app : Expr) :
    Option Expr := do
  let head ← app.getAppFn.constName?
  guard <| #[``Lean.Meta.whnf, ``Lean.Meta.unfoldDefinition?, ``Lean.Expr.hasExprMVar,
    ``getConstInfo, ``Lean.Meta.isDefEqGuarded,
    ``Lean.Meta.mkAppM, ``Lean.Meta.trySynthInstance, ``Lean.Meta.withLocalDecl,
    ``Lean.Expr.hasMVar, ``Elab.Term.elabAppArgs, ``Lean.instantiateMVars,
    ``Elab.Term.synthesizeSyntheticMVarsNoPostponing, ``Lean.withoutModifyingState,
    ``Lean.MonadWithOptions.withOptions].contains head
  let moduleName := `Mathlib.Lean.Elab.OperatorTree
  guard <| (env.getModuleIdxFor? source).map (env.header.moduleNames[·]!) == some moduleName
  let decl := (Compiler.isUnsafeRecName? source).getD source
  guard (isMarkedMeta env decl)
  if source != decl then
    let info ← env.find? source
    guard <| env.isAutoDecl source && info.isPartial &&
      (env.find? decl).any (·.type == info.type) &&
      env.getModuleIdxFor? decl == env.getModuleIdxFor? source
  let .str _ short := decl | none
  guard (decl == mkPrivateNameCore moduleName (.str `Mathlib.Elab.OperatorTree short))
  match short, head with
  | "divisionCarrierStuck", `Lean.Expr.hasExprMVar => return q(fun (e : Expr) => e.hasExprMVar)
  | "divisionCarrierStuck", `Lean.Meta.whnf
  | "hasSubCarrierHead", `Lean.Meta.whnf => return q(fun (e : Expr) => whnf e)
  | "hasSubCarrierHead", `Lean.Meta.unfoldDefinition? =>
    return q(fun (e : Expr) => unfoldDefinition? e (ignoreTransparency := false))
  | "divisionCarrierStuck", `Lean.getConstInfo =>
    return q(fun (n : Name) => (getConstInfo n : MetaM ConstantInfo))
  | "isSubCarrier", `Lean.Meta.isDefEqGuarded =>
    return q(fun (e : Expr) (n : Name) => isDefEqGuarded e (mkConst n))
  | "usesCheckedExactDivision", `Lean.Meta.mkAppM =>
    return q(fun (n : Name) (e : Expr) => mkAppM n #[e])
  | "hasHomogeneousInstance", `Lean.Meta.mkAppM =>
    return q(fun (n : Name) (e : Expr) => mkAppM n #[e, e, e])
  | "usesCheckedExactDivision", `Lean.Meta.trySynthInstance
  | "hasHomogeneousInstance", `Lean.Meta.trySynthInstance =>
    return q(fun (e : Expr) => trySynthInstance e none)
  | "usesCheckedExactDivision", `Lean.Meta.withLocalDecl =>
    return q(fun (n : Name) (b : BinderInfo) (e : Expr) (k : Expr → MetaM Bool) =>
      withLocalDecl n b e k)
  | "divisionProofAvailable", `Lean.Expr.hasMVar => return q(fun (e : Expr) => e.hasMVar)
  | "divisionProofAvailable", `Lean.Elab.Term.elabAppArgs =>
    return q(fun (op lhs rhs : Expr) =>
      Elab.Term.elabAppArgs op #[] #[Elab.Term.Arg.expr lhs, Elab.Term.Arg.expr rhs]
        none false false false)
  | "divisionProofAvailable", `Lean.instantiateMVars =>
    return q(fun (e : Expr) => (instantiateMVars e : Elab.Term.TermElabM Expr))
  | "divisionProofAvailable", `Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing =>
    return q(Elab.Term.synthesizeSyntheticMVarsNoPostponing (ignoreStuckTC := false))
  | "divisionProofAvailable", `Lean.withoutModifyingState =>
    return q(fun (act : MetaM Bool) => withoutModifyingState act)
  | "divisionProofAvailable", `Lean.MonadWithOptions.withOptions =>
    return q(fun (act : MetaM Bool) => withOptions (fun opts => pp.notation.set opts false) act)
  | _, _ => none

open Qq in
private def isLocalClearApplication (env : Environment) (e : Expr) : Bool := Id.run do
  unless e.getAppNumArgs == 2 do return false
  let name := e.getAppFn.constName?.getD .anonymous
  unless name == `Lean.MVarId.clear || name == `Lean.MVarId.tryClear do return false
  return (env.getModuleIdxFor? name).map (env.header.moduleNames[·]!) == some `Lean.Meta.Tactic.Clear &&
    (env.find? name).any (fun info => info.type == q(MVarId → FVarId → MetaM MVarId))

open Qq in
/-- In the congruence strategy table, the named callbacks are proof tactics. Check the
defining module, meta marker, and exact goal-state signature before auditing their arguments. -/
private def isCongrStrategyReference (env : Environment) (source : Name) (e : Expr) : Bool := Id.run do
  unless source == `Lean.MVarId.congrPasses! do return false
  let some n := e.getAppFn.constName? | return false
  let withConfig :=
    #[`Lean.MVarId.userCongr?, `Lean.MVarId.smartHCongr?, `Lean.MVarId.congrSimp?].contains n
  unless withConfig || #[`Lean.MVarId.subsingletonHelim?, `Lean.MVarId.beqInst?,
      `Lean.MVarId.obviousFunext?, `Lean.MVarId.obviousHfunext?, `Lean.MVarId.congrImplies?',
      `Lean.MVarId.congrPi?].contains n do return false
  let owned (name : Name) := (env.getModuleIdxFor? name).map (env.header.moduleNames[·]!) ==
    some `Mathlib.Tactic.CongrExclamation
  unless owned source && owned n && owned `Congr!.Config && isMarkedMeta env source &&
      isMarkedMeta env n do return false
  let cfg := mkConst `Congr!.Config
  let strategyType := q(MVarId → MetaM (Option (List MVarId)))
  let configured :=
    (q(fun cfg : Type => cfg → MVarId → MetaM (Option (List MVarId))) : Expr).beta #[cfg]
  let table := (q(fun callback : Type => List (String × callback)) : Expr).beta #[configured]
  unless (env.find? source).any (·.type == table) do return false
  let some info := env.find? n | return false
  return info.type == (if withConfig then configured else strategyType) &&
    e.getAppNumArgs ≤ info.type.getForallArity

open Qq in
private def isCongrGoalApplication (env : Environment) (e : Expr) : Bool := Id.run do
  unless e.getAppNumArgs == 2 do return false
  let n := e.getAppFn.constName?.getD .anonymous
  unless #[`Lean.MVarId.preCongr!, `Lean.MVarId.congrCore!, `Lean.MVarId.postCongr!].contains n do
    return false
  let owned (name : Name) := (env.getModuleIdxFor? name).map (env.header.moduleNames[·]!) ==
    some `Mathlib.Tactic.CongrExclamation
  unless owned n do return false
  let some info := env.find? n | return false
  unless isMarkedMeta env n do return false
  if n == `Lean.MVarId.preCongr! then
    return info.type == q(MVarId → Bool → MetaM (Option MVarId))
  unless owned `Congr!.Config do return false
  let cfg := mkConst `Congr!.Config
  let mkType := if n == `Lean.MVarId.congrCore! then
      (q(fun cfg : Type => cfg → MVarId → MetaM (Option (List MVarId))) : Expr)
    else (q(fun cfg : Type => cfg → MVarId → MetaM (Option MVarId)) : Expr)
  return info.type == mkType.beta #[cfg]

/-- The congruence theorem generators return a proof, its type, and argument kinds.
The source proof dependencies and the caller's expression and arity remain visible. -/
private def isCongrTheoremApplication (env : Environment) (e : Expr) : Bool := Id.run do
  let some name := e.getAppFn.constName? | return false
  unless name == `Lean.Meta.mkRichHCongr || name == `Lean.Meta.mkHCongrWithArity' do return false
  return (env.find? name).any fun info =>
    info.type.getForallArity == e.getAppNumArgs &&
      isCongrTheoremBuilder env name info.type.getForallBody false

/-- These updates store editor information, optional local declarations, or trace entries in a
persistent array.
The data audit visits the original array, index, and inserted value. -/
private def isElaborationArrayUpdate (e : Expr) : Bool := Id.run do
  unless e.isAppOfArity ``Lean.PersistentArray.push 3 ||
      e.isAppOfArity ``Lean.PersistentArray.set 4 do return false
  let elementType := e.getAppArgs[0]!.consumeMData
  return elementType.isConstOf ``InfoTree ||
    (elementType.isAppOfArity ``Option 1 && elementType.appArg!.isConstOf ``LocalDecl) ||
    (e.isAppOfArity ``Lean.PersistentArray.push 3 && elementType.isConstOf ``Lean.TraceElem)

/-- At a generated proof-tactic configuration call, audit the syntax and caller's defaults. -/
private def isProofTacticConfigApplication (env : Environment) (e : Expr) : Bool := Id.run do
  let some name := e.getAppFn.constName? | return false
  unless e.getAppNumArgs == 3 && (proofTacticConfig? name).isSome && isMarkedMeta env name do
    return false
  return (env.find? name).any fun info =>
    isProofTacticConfigElab env name info.type info.type.getForallBody

/-- The order tactic builds a quoted function over the supplied finite set of atoms.
Its internal array-to-tree construction is observed only at the corresponding `Fin` indices,
as specified by `Lean.RArray.get_ofFn`. Continue auditing the actual atoms and type. -/
private def isToIntFinLookup (env : Environment) (e : Expr) : Bool := Id.run do
  let builder := `Mathlib.Tactic.Order.ToInt.mkFinFun
  unless e.isAppOfArity builder 3 && isMarkedMeta env builder &&
      (env.getModuleIdxFor? builder).map (env.header.moduleNames[·]!) ==
        some `Mathlib.Tactic.Order.ToInt do return false
  let some info := env.find? builder | return false
  let result := info.type.getForallBody
  return info.type.getForallArity == 3 && result.isAppOfArity ``MetaM 1 &&
    result.appArg!.isConstOf ``Expr

/-- These exact applications run the supplied actions, read the indicated metavariable, change
an environment export flag, read compiler attributes, or append host diagnostics.
Their inputs remain semantic. -/
private def isHostApplication (env : Environment) (source : Name) (e : Expr) : Bool :=
  e.isAppOfArity ``Compiler.getImplementedBy? 2 || e.isAppOfArity ``getExternAttrData? 2 ||
  e.isAppOfArity ``Lean.getInitFnNameFor? 2 || e.isAppOfArity ``Lean.isIOUnitInitFn 2 ||
  e.isAppOfArity ``Lean.Core.CoreM.toIO 4 || e.isAppOfArity ``Lean.Meta.MetaM.run 4 ||
  e.isAppOfArity ``Lean.Environment.setExporting 2 ||
  e.isAppOfArity ``Lean.MVarId.getType 1 || e.isAppOfArity ``Lean.MVarId.getDecl 1 ||
  e.isAppOfArity ``Lean.Core.instantiateTypeLevelParams 2 || isLocalClearApplication env e ||
  isCongrStrategyReference env source e || isCongrGoalApplication env e ||
  e.isAppOfArity ``Lean.Meta.postprocessAppMVars 6 || isCongrTheoremApplication env e ||
  isElaborationArrayUpdate e || isProofTacticConfigApplication env e || isToIntFinLookup env e ||
  isContextDiagnosticAppend env source e ||
  (e.isAppOfArity `Lean.Elab.runTactic' 4 && isGoalEvaluator env `Lean.Elab.runTactic')

/-- The root is the entire data field of a persistent hash map. For these canonically empty
elaboration caches, the unused typeclass parameters are the pinned official dictionaries. -/
private def isEmptyElaborationCache (e : Expr) : Bool := Id.run do
  unless e.isAppOfArity ``Lean.PersistentHashMap.mk 5 do return false
  let #[key, value, beq, hash, root] := e.getAppArgs | return false
  unless root.isAppOfArity ``Lean.PersistentHashMap.Node.entries 3 do return false
  let #[k, v, entries] := root.getAppArgs | return false
  unless k == key && v == value &&
      entries.isAppOfArity ``Lean.PersistentHashMap.mkEmptyEntriesArray 2 &&
      entries.appFn!.appArg! == key && entries.appArg! == value do return false
  let hasCacheType := fun keyName valueMatches beqName hashName =>
    key.isConstOf keyName && valueMatches && beq.isConstOf beqName && hash.isConstOf hashName
  return hasCacheType ``Expr (value.isConstOf ``MessageData) ``Expr.instBEq ``Expr.instHashable ||
    hasCacheType ``ExprConfigCacheKey (value.isConstOf ``Expr)
      ``Lean.Meta.instBEqExprConfigCacheKey ``Lean.Meta.instHashableExprConfigCacheKey ||
    hasCacheType ``DefEqCacheKey (value.isConstOf ``Bool)
      ``Lean.Meta.instBEqDefEqCacheKey ``Lean.Meta.instHashableDefEqCacheKey ||
    hasCacheType ``InfoCacheKey (value.isConstOf ``FunInfo)
      ``Lean.Meta.instBEqInfoCacheKey ``Lean.Meta.instHashableInfoCacheKey ||
    hasCacheType ``SynthInstanceCacheKey
      (value.isAppOfArity ``Option 1 && value.appArg!.isConstOf ``AbstractMVarsResult)
      ``Lean.Meta.instBEqSynthInstanceCacheKey ``Lean.Meta.instHashableSynthInstanceCacheKey

/-- The standard pattern dictionaries implement substring, prefix, and suffix comparison. -/
private def standardStringPredicateParts? (expr : Expr) : Option (Array Expr × NameSet) := do
  let some head := expr.getAppFn.constName? | none
  let args := expr.getAppArgs
  if head == ``String.contains then
    let #[patTy, searcher, iter, loop, subject, pattern, matching] := args | none
    guard <| patTy.isConstOf ``String &&
      searcher.isConstOf ``String.Slice.Pattern.ForwardSliceSearcher &&
      iter.isConstOf ``String.Slice.Pattern.ForwardSliceSearcher.instIteratorIdSearchStep &&
      loop.isConstOf ``String.Slice.Pattern.ForwardSliceSearcher.instIteratorLoopIdSearchStep &&
      matching.isAppOfArity ``String.Slice.Pattern.ForwardSliceSearcher.instToForwardSearcher_1 1 &&
      matching.appArg! == pattern
    let fixed := #[expr.getAppFn, patTy, searcher, iter, loop, matching.getAppFn]
    return (#[subject, pattern], fixed.foldl (fun acc part => acc.insert part.constName!) {})
  -- These core traversals use byte positions and a termination measure.
  -- Keep the receiver and caller-supplied predicate in the semantic audit.
  if #[``String.splitToList, ``String.splitOn, ``Substring.Raw.takeWhile, ``Substring.Raw.dropWhile].contains head then
    let #[subject, predicate] := args | none
    return (#[subject, predicate], ({} : NameSet).insert head)
  guard (#[``String.startsWith, ``String.endsWith, ``String.dropSuffix,
    ``String.Slice.endsWith, ``String.Slice.dropSuffix, ``String.Slice.dropSuffix?].contains head)
  let #[patTy, subject, pattern, matching] := args | none
  let m := if patTy.isConstOf ``String then
      if head == ``String.startsWith then
        ``String.Slice.Pattern.ForwardSliceSearcher.instForwardPattern_1
      else ``String.Slice.Pattern.BackwardSliceSearcher.instBackwardPattern_1
    else if patTy.isConstOf ``Char then
      if head == ``String.startsWith then ``String.Slice.Pattern.Char.instForwardPatternChar
      else ``String.Slice.Pattern.Char.instBackwardPatternChar
    else .anonymous
  guard <| !m.isAnonymous && matching.isAppOfArity m 1 && matching.appArg! == pattern
  return (#[subject, pattern], ({} : NameSet).insert head |>.insert patTy.constName! |>.insert m)

open Qq in
private def logErrorReference : Expr := q(fun (msg : MessageData) => (Lean.logError msg : CoreM Unit))

open Qq in
private def commandLogInfoReference : Expr := q(fun (msg : MessageData) => (Lean.logInfo msg : CommandElabM Unit))

open Qq in
private def deprecatedParamReference : Expr :=
  q(fun (env : Environment) (n : Name) => Lean.Linter.deprecatedAttr.getParam? env n)

open Qq in
private def regularInitParamReference : Expr :=
  q(fun (env : Environment) (n : Name) => Lean.regularInitAttr.getParam? env n)

open Qq in
private def commandDeclRangesReference : Expr :=
  q(fun (n : Name) => (Lean.findDeclarationRanges? n : CommandElabM (Option DeclarationRanges)))

open Qq in
private def positionPairReference : Expr :=
  q(fun (fm : FileMap) (a b : String.Pos.Raw) =>
    toMessageData (fm.toPosition a, fm.toPosition b))

/-- Specialize the standard replay adapter only when the caller supplies a descriptor
with no replay callback. Audit the other registration fields and all caller inputs. -/
private def registrationWithoutReplay? (expr : Expr) : MetaM (Option Expr) := do
  unless expr.isAppOfArity ``Lean.registerSimplePersistentEnvExtension 4 do return none
  let descriptor := expr.appArg!
  unless descriptor.isAppOfArity ``Lean.SimplePersistentEnvExtensionDescr.mk 9 &&
      descriptor.appArg!.isAppOfArity ``Option.none 1 do return none
  let some (.defnInfo info) := (← getEnv).find? ``Lean.registerSimplePersistentEnvExtension
    | return none
  let expanded := info.value.beta expr.getAppArgs
  unless expanded.isAppOfArity ``Lean.registerPersistentEnvExtension 5 do return none
  let descr := expanded.appArg!
  unless descr.isAppOfArity ``Lean.PersistentEnvExtensionDescr.mk 5 do return none
  let core := descr.getAppArgs[3]!
  unless core.isAppOfArity ``Lean.PersistentEnvExtensionDescrCore.mk 11 do return none
  let replay := core.appArg!
  unless replay.isAppOfArity ``Option.map 4 &&
      replay.appArg!.isAppOfArity ``Lean.SimplePersistentEnvExtensionDescr.replay? 3 &&
      replay.appArg!.appArg! == descriptor do return none
  let absent ← withTransparency .all <| whnf replay
  unless absent.isAppOfArity ``Option.none 1 do return none
  let core := mkApp core.appFn! absent
  let descr := mkAppN descr.getAppFn (descr.getAppArgs.set! 3 core)
  return some (mkApp expanded.appFn! descr)

open Qq in
/-- Check the instantiated expression for a synthetic sorry, preserving both caller inputs. -/
private def instantiatedSyntheticSorryReference : Expr :=
  q(fun (mctx : MetavarContext) (e : Expr) => (instantiateMVarsCore mctx e).1.hasSyntheticSorry)

open Qq in
/-- Universe parameter names collected from an expression with empty visitation sets. -/
private def collectedLevelParamsReference : Expr :=
  q(fun (e : Expr) => (collectLevelParams {} e).params)

open Qq in
/-- Free-variable collection starting from Lean's empty traversal state. -/
private def collectedFVarIdsReference : Expr :=
  q(fun (e : Expr) => (collectFVars {} e).fvarIds)

open Qq in
/-- Insert the members of a natural array using the standard iterator, equality and hash. -/
private def insertNatArrayReference : Expr :=
  q(fun (set : Std.HashSet Nat) (keys : Array Nat) => set.insertMany keys)

open Qq in
/-- Insert free-variable IDs using the standard array iterator, equality and hash. -/
private def insertFVarIdArrayReference : Expr :=
  q(fun (set : Std.HashSet FVarId) (keys : Array FVarId) => set.insertMany keys)

open Qq in
private def insertNatPairArrayReference : Expr :=
  q(fun (m : Std.HashMap Nat Nat) (entries : Array (Nat × Nat)) => m.insertMany entries)

open Qq in
private def insertNameListReference : Expr :=
  q(fun (cmp : Name → Name → Ordering) (s : Std.TreeSet Name cmp) (keys : List Name) =>
    s.insertMany keys)

/-- Authenticate the callback installed by the translate preprocessor's fixed simp runner. -/
private def unfoldBoundaryPre? (env : Environment) : Option ConstantInfo := do
  let mod := `Mathlib.Tactic.Translate.UnfoldBoundary
  let runner := mkPrivateNameCore mod `Mathlib.Tactic.UnfoldBoundary.run
  let pre := mkPrivateNameCore mod `Mathlib.Tactic.UnfoldBoundary.run.pre
  guard (isMarkedMeta env pre &&
    (env.getModuleIdxFor? pre).map (env.header.moduleNames[·]!) == some mod)
  let callback ← env.find? pre
  let action ← env.find? runner
  let type := callback.type
  guard (type.getForallArity == 2 &&
    type.bindingDomain!.isConstOf `Mathlib.Tactic.UnfoldBoundary.UnfoldBoundaries &&
    type.bindingBody!.bindingDomain!.isConstOf ``Lean.Expr &&
    type.getForallBody.isAppOfArity ``Lean.Meta.Simp.SimpM 1 &&
    type.getForallBody.appArg!.isConstOf ``Lean.Meta.Simp.Step &&
    (action.value? (allowOpaque := true)).any fun value => value.getUsedConstants.contains pre)
  return callback

/-- The translate preprocessor tries a stored simp proof on its input expression. -/
private def isUnfoldBoundaryProofQuery (env : Environment) (source : Name) (expr : Expr) : Bool :=
  Id.run do
    unless expr.isAppOfArity ``Lean.Meta.Simp.tryTheorem? 2 do return false
    let mod := `Mathlib.Tactic.Translate.UnfoldBoundary
    let runner := mkPrivateNameCore mod `Mathlib.Tactic.UnfoldBoundary.run
    let pre := mkPrivateNameCore mod `Mathlib.Tactic.UnfoldBoundary.run.pre
    unless (source == pre || source == runner) && isMarkedMeta env source &&
        (env.getModuleIdxFor? source).map (env.header.moduleNames[·]!) == some mod do return false
    return (unfoldBoundaryPre? env).isSome

open Qq in
private def unfoldBoundaryMethodsReference : Expr :=
  q(fun pre : Lean.Meta.Simp.Simproc => ({ pre } : Lean.Meta.Simp.Methods))

/-- The runner's exact methods record has a fixed discharger and stores the authenticated
preprocessor. Its emitted lambdas differ from the quoted defaults only in binder names.
Return its actual body together with every supplied field to be audited. -/
private def unfoldBoundaryMethodsInputs? (env : Environment) (expr : Expr) :
    Option (Name × Expr × Array Expr) := do
  guard (expr.isAppOfArity ``Lean.Meta.Simp.Methods.mk 6)
  let args := expr.getAppArgs
  let defaults := unfoldBoundaryMethodsReference.getLambdaBody.getAppArgs
  let remaining := args.extract 1 6
  guard (remaining == defaults.extract 1 6)
  let callback := args[0]!
  let pre ← unfoldBoundaryPre? env
  guard (callback.isAppOfArity pre.name 1)
  let body ← pre.value? (allowOpaque := true)
  return (pre.name, body, #[callback.appArg!] ++ remaining)

/-- Audit information that must match before reusing a visit to the same expression. -/
private structure AuditVisit where
  source : Name
  owner : SourceOwnership
  kind : DependencyKind
  proofOnly : Bool
  deriving BEq

/-- Each binder gets a fresh table. The depth counter is shared with its parent. -/
private structure AuditMemo where
  visits : IO.Ref (Std.HashMap ExprStructEq (AuditVisit × Nat))
  /-- Minimum remaining fuel, or `none` if any descendant depended on unstable state. -/
  minFuel : IO.Ref (Option Nat)
  stableLocals : Bool

private def auditExprBody
    (visit : Name → SourceOwnership → DependencyKind → Expr → Nat → Bool → Option Bool →
      StateT AuditResult MetaM Unit)
    (sourceDeclaration : Name) (ownership : SourceOwnership)
    (kind : DependencyKind) (expr : Expr) (fuel : Nat := 128) (proofOnly := false) :
    StateT AuditResult MetaM Unit := do
  let auditExpr (src : Name) (own : SourceOwnership) (k : DependencyKind) (e : Expr)
      (n : Nat) (proofOnly := false) (binderHasMVars : Option Bool := none) :=
    visit src own k e n proofOnly binderHasMVars
  -- Binder types and local let values are audited where they are introduced.
  if !expr.hasMVar then
    unless ← expressionMayReachForbidden expr do return
  if fuel == 0 then
    modify fun result => { result with
      incomplete := true
      incompleteReason := result.incompleteReason <|> some "expression depth exhausted" }
    return
  if !proofOnly && kind != .proof &&
      expr.isAppOfArity ``Lean.registerSimplePersistentEnvExtension 4 then
    if let some specialized ← liftM <| registrationWithoutReplay? expr then
      auditProofDependencies sourceDeclaration expr.getAppFn (← get).shareProofSources
      for input in expr.getAppArgs do auditExpr sourceDeclaration ownership kind input (fuel ∸ 1)
      auditExpr sourceDeclaration ownership kind specialized (fuel ∸ 1)
      return
  -- The standard expression dictionaries and auxiliary lemma cache key use binder-depth metadata.
  -- The audit still traverses the supplied key, including the type of the lemma.
  if expr.isConstOf ``Lean.Expr.instHashable || expr.isConstOf ``Lean.ExprStructEq.instHashable ||
      expr.isConstOf ``Lean.Meta.instHashableAuxLemmaKey ||
      expr.getAppFn.isConstOf ``Lean.Meta.instHashableAuxLemmaKey.hash then
    auditProofDependencies sourceDeclaration expr.getAppFn (← get).shareProofSources
    for input in expr.getAppArgs do
      auditExpr sourceDeclaration ownership kind input (fuel ∸ 1) proofOnly
    return
  if expr.isAppOfArity `String.Legacy.drop 2 then
    let env ← getEnv
    if (env.getModuleIdxFor? `String.Legacy.drop).map (env.header.moduleNames[·]!) ==
        some `Batteries.Data.String.Legacy then
      auditProofDependencies sourceDeclaration expr.getAppFn (← get).shareProofSources
      for input in expr.getAppArgs do
        auditExpr sourceDeclaration ownership kind input (fuel ∸ 1) proofOnly
      return
  if isFloatLiteral expr then
    auditProofDependencies sourceDeclaration expr (← get).shareProofSources
    return
  if !proofOnly && kind != .proof && expr.isAppOfArity `Plausible.Gen.choose 6 then
    if let some draw := zeroBasedPlausibleDraw? (← getEnv) expr then
      if ← liftM <| withoutModifyingState <| withTransparency .all <| isDefEq expr draw then
        let args := expr.getAppArgs
        auditProofDependencies sourceDeclaration expr.getAppFn (← get).shareProofSources
        auditProofDependencies sourceDeclaration args[2]! (← get).shareProofSources
        for arg in args.extract 0 2 ++ args.extract 3 6 do
          auditExpr sourceDeclaration ownership kind arg (fuel ∸ 1)
        auditExpr sourceDeclaration ownership kind draw (fuel ∸ 1)
        return
  if let some body := knownMetadataBody? (← getEnv) expr then
    auditProofDependencies sourceDeclaration expr.getAppFn (← get).shareProofSources
    for input in expr.getAppArgs do
      auditExpr sourceDeclaration ownership kind input (fuel ∸ 1) proofOnly
    auditExpr sourceDeclaration ownership kind body (fuel ∸ 1) proofOnly
    return
  -- These toolchain operations update containers, query syntax, or run supplied actions.
  -- Audit each input, including the caller's comparison and configuration data.
  if let some name := expr.getAppFn.constName? then
    let env ← getEnv
    if #[``Lean.Meta.synthInstance, ``Lean.Meta.isLevelDefEq,
        ``Std.TreeMap.mergeWith, ``Std.TreeMap.ofList,
        ``Lean.NameSet.append, ``Lean.Json.mkObj, ``String.toLower,
        ``Lean.Widget.TaggedText.prettyTagged, ``Lean.Meta.mkHasTypeButIsExpectedMsg,
        ``Lean.Expr.getSorry?, ``ByteArray.extract, ``ByteArray.findIdx?,
        ``ByteArray.copySlice,
        ``Lean.PersistentArray.append, ``Lean.PersistentArray.get!, ``Substring.Raw.isEmpty,
        ``Lean.Core.wrapAsync,
        ``Lean.MVarId.byCases, ``Nat.allM, ``Lean.Expr.hasLevelParam,
        ``Std.HashSet.insert, ``Std.HashSet.containsThenInsert, ``Array.zipWith, ``Array.zipWithM,
        ``Array.findIdx?, ``Array.finIdxOf?, ``Array.firstM, ``Lean.TagAttribute.hasTag,
        ``Lean.Expr.hasFVar, ``Array.isPrefixOf,
        ``Lean.Meta.Simp.getSimprocDeclKeys?,
        ``Lean.MapDeclarationExtension.find?, ``Std.HashSet.union,
        ``Std.HashMap.ofList, ``Std.HashMap.ofArray, ``Std.TreeMap.insertMany,
        ``Lean.Core.checkMaxHeartbeatsCore,
        ``Nat.forM, ``Lean.LocalContext.foldlM,
        ``System.FilePath.components, ``System.FilePath.normalize, ``System.FilePath.toString,
        ``String.crlfToLf,
        ``Float.lt, ``Float.ofNat, ``Float.mul,
        ``UInt64.toFloat, ``Float.toUInt64, ``Float.add, ``Float.sub, ``Float.div, ``Float.sqrt,
        ``Std.HashMap.inner, ``Std.HashMap.insert, ``Std.HashMap.alter, ``Std.HashMap.erase,
        ``Std.TreeMap.insert, ``Std.TreeMap.erase, ``Std.TreeMap.alter,
        ``Std.TreeMap.filter, ``Std.TreeMap.foldr, ``Std.TreeMap.map,
        ``Std.TreeSet.filter, ``Std.TreeSet.union, ``Std.TreeSet.diff,
        ``Std.TreeSet.ofList, ``Std.TreeSet.insert,
        ``Array.erase, ``Array.binInsert, ``Array.insertIdx,
        ``StateRefT'.run', ``Lean.MonadCacheT.run, ``ReaderT.run, ``Lean.Meta.withConfig,
        ``Lean.Meta.Simp.mkContext, ``Lean.Meta.synthInstance?, ``Lean.Linter.isDeprecated,
        ``Lean.Expr.hasMVar,
        ``Lean.Expr.toCtorIfLit, ``Lean.Meta.litToCtor,
        ``Lean.Expr.isArrow, ``Lean.Expr.hasExprMVar, ``Lean.Expr.hasLooseBVars,
        ``Lean.Expr.looseBVarRange].contains name || isPercentOrHeapOperation env name then
      -- A partial map merge can store the supplied collision function before receiving
      -- either map. Its comparator and every supplied map remain semantic inputs.
      let mapMerger := name == ``Std.TreeMap.mergeWith && #[4, 5].contains expr.getAppNumArgs
      -- A fold can take set insertion with just its element type and comparator supplied.
      let setInserter := name == ``Std.TreeSet.insert && expr.getAppNumArgs == 2
      if mapMerger || setInserter ||
          (env.find? name).any (·.type.getForallArity == expr.getAppNumArgs) then
        auditProofDependencies sourceDeclaration expr.getAppFn (← get).shareProofSources
        for input in expr.getAppArgs do
          auditExpr sourceDeclaration ownership kind input (fuel ∸ 1) proofOnly
        return
  -- Registering a simp theorem uses its proof; a named definition can also be unfolded.
  -- Its simp-table options and each other input remain part of the audit.
  if !proofOnly && kind != .proof && expr.isAppOfArity ``Lean.Meta.SimpTheorems.addConst 5 then
    let env ← getEnv
    let args := expr.getAppArgs
    let mut proofs := ({} : NameSet).insert ``Lean.Meta.SimpTheorems.addConst
    if let some name := quotedOwnerName? args[1]! then
      if let some info := env.find? name then
        if isKnownProof env info || (← liftM <| isProofType info.type) then
          proofs := proofs.insert name
        else
          auditExpr sourceDeclaration ownership kind
            (.const name (info.levelParams.map Level.param)) (fuel ∸ 1)
    auditProofNames sourceDeclaration proofs (← get).shareProofSources
    for arg in args do auditExpr sourceDeclaration ownership kind arg (fuel ∸ 1)
    return
  if !proofOnly && kind != .proof && expr.getAppFn.isConstOf ``Lean.logError then
    if let some inputs := referenceInputs? logErrorReference expr then
      auditProofDependencies sourceDeclaration logErrorReference (← get).shareProofSources
      for input in inputs do auditExpr sourceDeclaration ownership kind input (fuel ∸ 1)
      return
  if !proofOnly && kind != .proof && expr.getAppFn.isConstOf ``Lean.findDeclarationRanges? then
    if let some inputs := referenceInputs? commandDeclRangesReference expr then
      auditProofDependencies sourceDeclaration commandDeclRangesReference (← get).shareProofSources
      for input in inputs do auditExpr sourceDeclaration ownership kind input (fuel ∸ 1)
      return
  if !proofOnly && kind != .proof && expr.getAppFn.isConstOf ``Lean.ParametricAttribute.getParam? then
    for reference in #[deprecatedParamReference, regularInitParamReference] do
      if let some inputs := referenceInputs? reference expr then
        auditProofDependencies sourceDeclaration reference (← get).shareProofSources
        for input in inputs do auditExpr sourceDeclaration ownership kind input (fuel ∸ 1)
        return
  if !proofOnly && kind != .proof && expr.getAppFn.isConstOf ``Lean.logInfo then
    if let some inputs := referenceInputs? commandLogInfoReference expr then
      auditProofDependencies sourceDeclaration commandLogInfoReference (← get).shareProofSources
      for input in inputs do auditExpr sourceDeclaration ownership kind input (fuel ∸ 1)
      return
  if !proofOnly && kind != .proof &&
      (expr.isAppOfArity ``Lean.NameSet.ofArray 1 || expr.isAppOfArity ``Lean.NameSet.insert 2 ||
       expr.isAppOfArity ``Lean.Elab.parseImports 2 ||
       expr.isAppOfArity ``Lean.PrettyPrinter.ppCategory 2 ||
       expr.isAppOfArity ``Lean.FileMap.ofPosition 2 ||
       expr.isAppOfArity ``Lean.FileMap.toPosition 2) then
    auditProofDependencies sourceDeclaration expr.getAppFn (← get).shareProofSources
    for input in expr.getAppArgs do auditExpr sourceDeclaration ownership kind input (fuel ∸ 1)
    return
  if !proofOnly && kind != .proof && expr.getAppFn.isConstOf ``ToMessageData.toMessageData then
    if let some inputs := referenceInputs? positionPairReference expr then
      auditProofDependencies sourceDeclaration positionPairReference (← get).shareProofSources
      for input in inputs do auditExpr sourceDeclaration ownership kind input (fuel ∸ 1)
      return
  if !proofOnly && kind != .proof then
    let reference? := match expr.getAppFn.constName? with
      | some ``Lean.Expr.hasSyntheticSorry => some instantiatedSyntheticSorryReference
      | some ``Lean.CollectFVars.State.fvarIds => some collectedFVarIdsReference
      | some ``Lean.CollectLevelParams.State.params => some collectedLevelParamsReference
      | some ``Std.HashSet.insertMany =>
        if expr.getAppArgs[0]?.any (·.isConstOf ``FVarId) then some insertFVarIdArrayReference
        else some insertNatArrayReference
      | _ => none
    if let some reference := reference? then
      if let some inputs := referenceInputs? reference expr then
        auditProofDependencies sourceDeclaration reference (← get).shareProofSources
        for input in inputs do auditExpr sourceDeclaration ownership kind input (fuel ∸ 1)
        return
  if !proofOnly && kind != .proof && expr.getAppFn.isConstOf ``Std.HashMap.insertMany then
    if let some inputs := referenceInputs? insertNatPairArrayReference expr then
      auditProofDependencies sourceDeclaration insertNatPairArrayReference (← get).shareProofSources
      for input in inputs do auditExpr sourceDeclaration ownership kind input (fuel ∸ 1)
      return
  if !proofOnly && kind != .proof && expr.getAppFn.isConstOf ``Std.TreeSet.insertMany then
    if let some inputs := referenceInputs? insertNameListReference expr then
      auditProofDependencies sourceDeclaration insertNameListReference (← get).shareProofSources
      for input in inputs do auditExpr sourceDeclaration ownership kind input (fuel ∸ 1)
      return
  if !proofOnly && kind != .proof && expr.isAppOfArity ``Lean.Meta.Simp.Methods.mk 6 then
    let env ← getEnv
    if let some (pre, body, inputs) := unfoldBoundaryMethodsInputs? env expr then
      auditProofDependencies sourceDeclaration expr (← get).shareProofSources
      -- Use the callback's origin only for its body, which contains the authenticated proof query.
      auditExpr pre (moduleOwnership env pre) kind body (fuel ∸ 1)
      for input in inputs do auditExpr sourceDeclaration ownership kind input (fuel ∸ 1)
      return
  if !proofOnly && kind != .proof &&
      isUnfoldBoundaryProofQuery (← getEnv) sourceDeclaration expr then
    auditProofDependencies sourceDeclaration expr.getAppFn (← get).shareProofSources
    for x in expr.getAppArgs do auditExpr sourceDeclaration ownership kind x (fuel ∸ 1)
    return
  if !proofOnly && kind != .proof && isEmptyElaborationCache expr then
    let args := expr.getAppArgs
    for dictionary in #[args[2]!, args[3]!] do
      auditProofDependencies sourceDeclaration dictionary (← get).shareProofSources
    for input in #[args[0]!, args[1]!, args[4]!] do
      auditExpr sourceDeclaration ownership kind input (fuel ∸ 1)
    return
  -- Tactic-analysis configurations contain a single command-elaboration callback. The
  -- checked loader validates its declared type and formats diagnostics for lookup failures.
  if expr.isAppOfArity ``Lean.Environment.evalConstCheck 5 then
    let args := expr.getAppArgs
    let config := `Mathlib.TacticAnalysis.Config
    let env ← getEnv
    let origin := (env.getModuleIdxFor? config).map (env.header.moduleNames[·]!)
    if args[0]!.isConstOf config && args[3]! == toExpr config &&
        origin == some `Mathlib.Tactic.TacticAnalysis then
      auditProofDependencies sourceDeclaration expr.getAppFn (← get).shareProofSources
      for arg in args do auditExpr sourceDeclaration ownership kind arg (fuel ∸ 1) proofOnly
      return
  if !proofOnly && kind != .proof && expr.isAppOfArity ``Lean.PersistentArray.foldlM 8 then
    if let some branch ← liftM <| zeroStartPersistentFold? expr then
      auditProofDependencies sourceDeclaration expr.getAppFn (← get).shareProofSources
      for arg in expr.getAppArgs do
        auditExpr sourceDeclaration ownership kind arg (fuel ∸ 1)
      auditExpr sourceDeclaration ownership kind branch (fuel ∸ 1)
      return
  if let some n := expr.getAppFn.constName? then
    let env ← getEnv
    if let some ref := pinnedOperatorReference? env n then
      if (env.find? ref).any (·.type.getForallArity == expr.getAppNumArgs) then
        auditProofDependencies sourceDeclaration expr.getAppFn (← get).shareProofSources
        for arg in expr.getAppArgs do
          auditExpr sourceDeclaration ownership kind arg (fuel ∸ 1) proofOnly
        return
  if let some (inputs, proofNames) := standardStringPredicateParts? expr then
    auditProofNames sourceDeclaration proofNames (← get).shareProofSources
    for input in inputs do
      auditExpr sourceDeclaration ownership kind input (fuel ∸ 1) proofOnly
    return
  if let some inputs := standardStringReplaceInputs? expr then
    let args := expr.getAppArgs
    let fixed := (args.extract 0 6).push expr.getAppFn |>.push args[8]!.getAppFn
    let names := fixed.foldl (fun acc part => acc.insert part.constName!) ({} : NameSet)
    auditProofNames sourceDeclaration names (← get).shareProofSources
    for input in inputs do
      auditExpr sourceDeclaration ownership kind input (fuel ∸ 1) proofOnly
    return
  -- The canonical hasher for syntax collections belongs to the elaboration state.
  -- The payload type still participates in the signature audit.
  let metadataSignature := kind == .statement && (← get).inElaborationSignature
  if metadataSignature && expr.isConstOf ``Lean.ExprSet then
    let env ← getEnv
    if let some (.defnInfo decl) := env.find? ``Lean.ExprSet then
      let body := decl.value
      if let #[key, beq, hasher] := body.getAppArgs then
        if body.getAppFn.isConstOf ``Std.HashSet && key.isConstOf ``Lean.Expr &&
            beq.isConstOf ``Lean.Expr.instBEq && hasher.isConstOf ``Lean.Expr.instHashable then
          auditProofDependencies sourceDeclaration hasher (← get).shareProofSources
          for part in #[body.getAppFn, key, beq] do
            auditExpr sourceDeclaration ownership kind part (fuel ∸ 1) proofOnly
          return
  if metadataSignature && expr.isAppOfArity ``Lean.ExprMap 1 then
    let env ← getEnv
    let item := expr.appArg!
    if hasElaborationPayload env none false item 8 then
      if let some (.defnInfo decl) := env.find? ``Lean.ExprMap then
        let body := (decl.value.instantiateLevelParamsNoCache decl.levelParams
          expr.getAppFn.constLevels!).beta #[item]
        if let #[key, value, beq, hasher] := body.getAppArgs then
          if body.getAppFn.isConstOf ``Std.HashMap && key.isConstOf ``Lean.Expr && value == item &&
              beq.isConstOf ``Lean.Expr.instBEq && hasher.isConstOf ``Lean.Expr.instHashable then
            auditProofDependencies sourceDeclaration hasher (← get).shareProofSources
            for part in #[body.getAppFn, key, value, beq] do
              auditExpr sourceDeclaration ownership kind part (fuel ∸ 1) proofOnly
            return
  -- The declared type and supplied arguments already give the proof dependencies of a
  -- known proof application. This also covers proof-valued instances stored as definitions.
  if (← get).shareProofSources && !expr.hasMVar then
    let env ← getEnv
    let proofHead := expr.getAppFn.constName?.any fun name =>
      (env.find? name).any (isKnownProof env)
    if kind == .proof || proofHead then
      auditProofDependencies sourceDeclaration expr true
      return
  let proofType? ← if kind == .proof then pure none else
    try
      if ← liftM <| isProof expr then some <$> liftM (inferType expr) else pure none
    catch ex =>
      if ex.isInterrupt then throw ex
      modify fun result => { result with
        incomplete := true
        incompleteReason := result.incompleteReason <|> some "failed to classify a proof subterm" }
      pure none
  let kind ← match proofType? with
    | some type =>
        auditExpr sourceDeclaration ownership .proof type (fuel ∸ 1)
        pure .proof
    | none => pure kind
  let proofOnly := proofOnly && kind != .proof
  let typeKind := if kind == .proof then DependencyKind.proof else .statement
  match expr with
  | .mvar _ =>
      modify fun result => { result with
        incomplete := true
        incompleteReason := result.incompleteReason <|> some "unassigned metavariable" }
  | .forallE name domain body binderInfo =>
      auditExpr sourceDeclaration ownership typeKind domain (fuel ∸ 1) proofOnly
      let state ← get
      let (_, state) ← liftM <| withLocalDecl name binderInfo domain fun localVar =>
        let body := body.instantiate1 localVar
        (auditExpr sourceDeclaration ownership kind body (fuel ∸ 1) proofOnly
          (some domain.hasMVar)).run state
      set state
  | .lam name domain body binderInfo =>
      auditExpr sourceDeclaration ownership typeKind domain (fuel ∸ 1) proofOnly
      let state ← get
      let (_, state) ← liftM <| withLocalDecl name binderInfo domain fun localVar =>
        let body := body.instantiate1 localVar
        (auditExpr sourceDeclaration ownership kind body (fuel ∸ 1) proofOnly
          (some domain.hasMVar)).run state
      set state
  | .letE name type value body nonDep =>
      auditExpr sourceDeclaration ownership typeKind type (fuel ∸ 1) proofOnly
      auditExpr sourceDeclaration ownership kind value (fuel ∸ 1) proofOnly
      let state ← get
      let (_, state) ← liftM <| withLetDecl name type value (nondep := nonDep) fun localVar =>
        let body := body.instantiate1 localVar
        (auditExpr sourceDeclaration ownership kind body (fuel ∸ 1) proofOnly
          (some (type.hasMVar || value.hasMVar))).run state
      set state
  | _ =>
      let function := expr.getAppFn
      let arguments := expr.getAppArgs
      if !proofOnly && kind != .proof then
        let env ← getEnv
        if let some reference := existsAndEqSubstReference? env sourceDeclaration expr <|>
            operatorPolicyReference? env sourceDeclaration expr <|>
            widgetRewriteReference? env sourceDeclaration expr then
          if let some inputs := referenceInputs? reference expr then
            auditProofDependencies sourceDeclaration reference (← get).shareProofSources
            for input in inputs do auditExpr sourceDeclaration ownership kind input (fuel ∸ 1)
            return
        if isLiftedTermRead env expr then
          auditProofDependencies sourceDeclaration expr (← get).shareProofSources
          return
        if isHostBind expr || isReplacementBind env expr then
          auditProofDependencies sourceDeclaration arguments[1]! (← get).shareProofSources
          for argument in arguments.extract 0 1 ++ arguments.extract 2 arguments.size do
            auditExpr sourceDeclaration ownership kind argument (fuel ∸ 1)
          return
        if isHostApplication env sourceDeclaration expr then
          auditProofDependencies sourceDeclaration function (← get).shareProofSources
          for argument in arguments do
            auditExpr sourceDeclaration ownership kind argument (fuel ∸ 1)
          return
      if proofOnly then
        -- Inspect proofs in the original syntax of discarded fields without evaluating their data.
        for argument in arguments do
          auditExpr sourceDeclaration ownership kind argument (fuel ∸ 1) true
        match function with
        | .proj _ _ payload => auditExpr sourceDeclaration ownership kind payload (fuel ∸ 1) true
        | _ =>
          if function != expr then
            auditExpr sourceDeclaration ownership kind function (fuel ∸ 1) true
        return
      let env ← getEnv
      -- Kernel projections and named projections select the same field.
      if let .proj structureName idx payload := function then
        let field? := (getStructureInfo? env structureName).bind fun info => info.fieldNames[idx]?
        if let some field := field? then
          let projected ← liftM <| mkProjection payload field
          auditExpr sourceDeclaration ownership kind (mkAppN projected arguments) (fuel ∸ 1)
          return
      let projectionInfo? := function.constName?.bind env.getProjectionFnInfo?
      let visibleArguments := match projectionInfo? with
        | none => arguments
        | some info =>
            -- Do not audit the bundled structure argument. Reducing the projection below exposes
            -- only the selected field, while later arguments remain genuine inputs to that field.
            arguments.extract 0 info.numParams ++
              arguments.extract (info.numParams + 1) arguments.size
      -- A projection out of a proof can be audited by examining that proof and its type.
      if kind == .proof then
        if let some info := projectionInfo? then
          if let some payload := arguments[info.numParams]? then
            if ← liftM <| isProof payload then
              auditExpr sourceDeclaration ownership .proof (← liftM <| inferType payload) (fuel ∸ 1)
              auditExpr sourceDeclaration ownership .proof payload (fuel ∸ 1)
              for argument in visibleArguments do
                auditExpr sourceDeclaration ownership .proof argument (fuel ∸ 1)
              return
      if let some name := function.constName? then
        if forbiddenRoots.contains name then
          addRoot kind name sourceDeclaration ownership
          for argument in visibleArguments do
            auditExpr sourceDeclaration ownership kind argument (fuel ∸ 1)
          return
        if isLawfulBoundary env name || elaborationCallbacks.contains name ||
            elaborationEffects.contains name || (kind != .proof && projectionInfo?.isNone &&
            (← get).coveredDefinitions.contains name) then
          for argument in visibleArguments do
            auditExpr sourceDeclaration ownership kind argument (fuel ∸ 1)
          return
        -- Projection heads must first reduce against the selected instance.  Treating `Inv.inv`
        -- itself as an ordinary proof callee would skip that reduction and hide `Rat.inv`.
        if projectionInfo?.isNone && (kind == .proof || isTheorem env name) then
          let state ← get
          let seen := state.visitedConstants.contains name || state.coveredProofs.contains name ||
            state.dependencyCache.unreachable.contains name
          unless seen do
            modify fun result =>
              { result with visitedConstants := result.visitedConstants.insert name }
          if !seen then
            if let some info := env.find? name then
              let calleeOwnership := moduleOwnership env name
              if ← expressionMayReachForbidden info.type then
                auditExpr name calleeOwnership .proof info.type (fuel ∸ 1)
              let projectOwned :=
                calleeOwnership == .project || calleeOwnership == .generatedProject
              if projectOwned || !(← liftM <| isProofType info.type) then
                if let some value := info.value? (allowOpaque := true) then
                  if ← expressionMayReachForbidden value then
                    auditExpr name calleeOwnership .proof value (fuel ∸ 1)
          for argument in visibleArguments do
            auditExpr sourceDeclaration ownership kind argument (fuel ∸ 1)
          return
      -- Inspect arguments before reduction: beta/iota reduction may erase proof arguments whose
      -- dependencies still belong in the ownership report.
      for argument in visibleArguments do
        auditExpr sourceDeclaration ownership kind argument (fuel ∸ 1)
      if let some info := projectionInfo? then
        if let some payload := arguments[info.numParams]? then
          -- Proof arguments contribute audit evidence even if the producer or projection
          -- discards them. The selected-field audit handles the data fields.
          for argument in payload.getAppArgs do
            auditExpr sourceDeclaration ownership kind argument (fuel ∸ 1) (proofOnly := true)
      -- The arguments above account for dependencies passed to a root-free constant.
      if projectionInfo?.isNone && function.isConst then
        unless ← expressionMayReachForbidden function do return
      if kind != .proof then
        if let some info := projectionInfo? then
          if let some payload := arguments[info.numParams]? then
            if (function.isConstOf `Lean.Position.line ||
                function.isConstOf `Lean.Position.column) &&
                payload.consumeMData.isAppOfArity ``Lean.FileMap.toPosition 2 then
              -- A selected source coordinate still uses the supplied map and byte offset.
              auditExpr sourceDeclaration ownership kind payload (fuel ∸ 1)
              return
            -- Selection can expose a dependency in the receiver or projected field's type.
            if let some declaration := function.constName?.bind env.find? then
              if ← rootFree #[payload, declaration.type] then return
      let (normalized, projectionPayload?) ← try
          match projectionInfo? with
            | some info => do
                match arguments[info.numParams]? with
                | none => pure (expr, none)
                | some structureArg =>
                  let structureValue ← liftM <| exposeProjectionPayload structureArg
                  let projectionCore := mkAppN function <|
                    (arguments.extract 0 info.numParams).push structureValue
                  let selected? ← liftM <| reduceProjectionCore? projectionCore
                  let selected := selected?.map fun field =>
                    mkAppN field (arguments.extract (info.numParams + 1) arguments.size)
                  pure (selected.getD expr, some structureValue)
            | none =>
                if let some name := function.constName? then
                  if let some info := env.find? name then
                    if info.hasValue (allowOpaque := true) then do
                      let value ← liftM <| instantiateValueLevelParams info function.constLevels!
                        (allowOpaque := true)
                      pure (mkAppN value arguments, none)
                    else
                      pure (expr, none)
                  else
                    pure (expr, none)
                else if function.isLambda then
                  pure (function.beta arguments, none)
                else do
                  let value ← liftM <| withCanUnfoldPred canExposeOperatorData <|
                    withTransparency .reducible <| whnf expr
                  pure (value, none)
        catch ex =>
          if ex.isInterrupt then throw ex
          modify fun result => { result with
            incomplete := true
            incompleteReason := result.incompleteReason <|> some "operator reduction failed" }
          pure (expr, none)
      if normalized != expr then
        auditExpr sourceDeclaration ownership kind normalized (fuel ∸ 1)
      else
        if let some info := projectionInfo? then
          if let some payload := arguments[info.numParams]? then
            let exposed := projectionPayload?.getD payload
            let parts? ← liftM <| conditionalProjection? function arguments info.numParams exposed
            if let some parts := parts? then
              for part in parts do
                auditExpr sourceDeclaration ownership kind part (fuel ∸ 1)
            else if kind == .proof then
              -- The unresolved bundle is an input to a proof. Its dependencies are
              -- proof uses even if a data field would require reduction to select.
              auditExpr sourceDeclaration ownership .proof payload (fuel ∸ 1)
            else if function.isConstOf ``Prod.snd && exposed.isAppOfArity ``Array.foldl 7 then
              -- A later fold step can use every accumulator field to produce the selected result.
              -- Audit the entire fold rather than trying to expose its final constructor.
              auditExpr sourceDeclaration ownership kind payload (fuel ∸ 1)
            else if function.isConstOf ``Array.toList || function.isConstOf ``String.Pos.Raw.byteIdx then
              -- An array's list and a raw string position's byte index each determine their
              -- entire receiver, including when its producer is unknown.
              auditExpr sourceDeclaration ownership kind payload (fuel ∸ 1)
            else if ← expressionMayReachForbidden exposed then
              if exposed.getAppFn.constName?.any (isLawfulBoundary env) then
                -- A lawful operation determines its result, and so every field of it, from its
                -- arguments. Auditing the receiver checks them, together with the arguments of a
                -- definition that unfolds to the operation.
                auditExpr sourceDeclaration ownership kind payload (fuel ∸ 1)
              else if exposed.getAppFn.constName?.any forbiddenRoots.contains then
                -- A projection out of a retired typeclass instance exposes that retired instance
                -- directly rather than reducing through its underlying named operation.
                auditExpr sourceDeclaration ownership kind exposed (fuel ∸ 1)
              else
                modify fun result => { result with
                  incomplete := true
                  incompleteReason := result.incompleteReason <|>
                    some s!"cannot select a field of the argument to {function.constName!}" }
            return
        match expr with
        | .app .. => auditExpr sourceDeclaration ownership kind function (fuel ∸ 1)
        | .proj _ _ payload => auditExpr sourceDeclaration ownership kind payload (fuel ∸ 1)
        | .mdata _ body => auditExpr sourceDeclaration ownership kind body (fuel ∸ 1)
        | _ => pure ()

/-- A cached traversal must remain stable all the way to its deepest recursive call. -/
private def withCachedAuditVisit (memo : AuditMemo) (expr : ExprStructEq) (visit : AuditVisit)
    (fuel : Nat) (run : StateT AuditResult MetaM Unit) : StateT AuditResult MetaM Unit := do
  if let some (previous, required) := (← memo.visits.get)[expr]? then
    if previous == visit && required ≤ fuel then
      memo.minFuel.modify (·.map (min (fuel ∸ (required ∸ 1))))
      return
  let parentMin ← memo.minFuel.swap (some fuel)
  run
  let subtreeMin ← memo.minFuel.get
  memo.minFuel.set (min <$> parentMin <*> subtreeMin)
  let some subtreeMin := subtreeMin | return
  -- A complete visit accounted for its roots and proof sources in this audit. A smaller
  -- budget can reuse it only if all recursive calls still have enough depth.
  unless (← get).incomplete do
    memo.visits.modify (·.insert expr (visit, (fuel ∸ subtreeMin) + 1))

private partial def auditExprMemo (memo : AuditMemo) (sourceDeclaration : Name)
    (ownership : SourceOwnership) (kind : DependencyKind) (expr : Expr) (fuel : Nat := 128)
    (proofOnly := false) :
    StateT AuditResult MetaM Unit := do
  let inputHasMVars := expr.hasMVar
  let expr := (← instantiateMVars expr).consumeMData
  let visit := fun src own k e n po binderHasMVars => do
    let child ← match binderHasMVars with
      | none => pure memo
      | some hasMVars => pure { memo with
        visits := ← IO.mkRef {}
        stableLocals := memo.stableLocals && !hasMVars }
    auditExprMemo child src own k e n po
  let run := auditExprBody visit sourceDeclaration ownership kind expr fuel proofOnly
  unless memo.stableLocals && !inputHasMVars && !expr.hasMVar && !expr.hasLooseBVars do
    memo.minFuel.set none
    return ← run
  let tag : AuditVisit := ⟨sourceDeclaration, ownership, kind, proofOnly⟩
  withCachedAuditVisit memo expr tag fuel run

private def auditExpr (sourceDeclaration : Name) (ownership : SourceOwnership)
    (kind : DependencyKind) (expr : Expr) (fuel : Nat := 128) (proofOnly := false) :
    StateT AuditResult MetaM Unit := do
  let stableLocals := (← getLCtx).foldl (fun ok d =>
    ok && !d.type.hasMVar && !(d.value? true).any (·.hasMVar)) true
  let memo : AuditMemo := ⟨← IO.mkRef {}, ← IO.mkRef (some fuel), stableLocals⟩
  auditExprMemo memo sourceDeclaration ownership kind expr fuel proofOnly

/-- Separate a registered option's caller-supplied configuration from the fixed registration
arguments after authenticating its owner and initializer. -/
private def registeredOptionParts? (env : Environment) (fn : Name) (type value : Expr) :
    Option (Expr × Array Expr) := do
  guard (type.isAppOfArity ``IO 1 && type.appArg!.isAppOfArity ``Lean.Option 1)
  guard (env.isAutoDecl fn && isMarkedMeta env fn)
  if value.isAppOfArity `Lean.Linter.registerSet 2 then
    let some registerModule := env.getModuleIdxFor? `Lean.Linter.registerSet | none
    guard (env.header.moduleNames[registerModule]! == `Lean.Linter.Sets)
    let #[key, ref] := value.getAppArgs | none
    let optionName ← key.name?
    let owner ← ref.name?
    guard (type.appArg!.appArg!.isConstOf ``Bool && key == toExpr optionName &&
      ref == toExpr owner && optionName == owner && getInitFnNameFor? env owner == some fn)
    guard (env.getModuleIdxFor? owner == env.getModuleIdxFor? fn &&
      (env.find? owner).any (·.type == type.appArg!))
    return (mkConst ``Bool.false, #[value.getAppFn, key, ref])
  guard (value.isAppOfArity ``Lean.Option.register 5)
  let #[α, inst, key, cfg, ref] := value.getAppArgs | none
  guard (type.appArg!.appArg! == α &&
    ((α.isConstOf ``Bool && inst.isConstOf ``Lean.KVMap.instValueBool) ||
      (α.isConstOf ``Nat && inst.isConstOf ``Lean.KVMap.instValueNat) ||
      (α.isConstOf ``String && inst.isConstOf ``Lean.KVMap.instValueString)))
  let optionName ← key.name?
  let owner ← quotedOwnerName? ref
  guard (key == toExpr optionName && getInitFnNameFor? env owner == some fn)
  guard (env.getModuleIdxFor? owner == env.getModuleIdxFor? fn &&
    (env.find? owner).any (·.type == type.appArg!))
  return (cfg, #[value.getAppFn, α, inst, key, ref])

private def auditDeclarationWith (declName : Name) (dependencyCache : DependencyCache)
    (coveredProofs : NameSet) (shareProofSources := false) (coveredDefinitions : NameSet := {}) :
    MetaM AuditResult := do
  let env ← getEnv
  let some info := env.find? declName |
    return { dependencyCache, coveredProofs, incomplete := true }
  let ownership := moduleOwnership env declName
  let fuel := 512
  let elaboration := isElaborationImplementation env declName info.type
  let implementationEquation ← if isTheorem env declName then
      if isElaborationEquation env declName then pure true else isToolchainBoundaryEquation declName
    else pure false
  let proofSignature := implementationEquation || isGeneratedProofHelper env declName
  -- A callback's defaults are elaboration code. Its parameter and result types are still checked.
  let signature := if elaboration then info.type.replace fun e =>
      if e.isAppOfArity ``optParam 2 || e.isAppOfArity ``autoParam 2 then some e.appFn!.appArg!
      else none
    else info.type
  let action : StateT AuditResult MetaM Unit := do
    unless proofSignature do
      modify fun r => { r with inElaborationSignature := elaboration }
      auditExpr declName ownership .statement signature fuel
      modify fun r => { r with inElaborationSignature := false }
    -- Proof dependencies in a signature include the proof arguments and binder types that
    -- can be erased while reducing that signature to its mathematical statement.
    if proofSignature || coveredProofs.contains declName || signature != info.type then
      auditProofDependencies declName info.type shareProofSources
    if isNatMonusPrimitive env declName then return
    if let some value := info.value? (allowOpaque := true) then
      if let some (configuration, registration) :=
          registeredOptionParts? env declName info.type value then
        auditExpr declName ownership .data configuration fuel
        let sources := registration.foldl (fun ns e => ns ++ expressionConstants env e) {}
        auditProofNames declName sources shareProofSources
        return
      let hostImplementation := if declName == `Lean.Elab.runTactic' then
        isGoalEvaluator env declName else elaboration && !isContextTransport env declName
      if hostImplementation || (shareProofSources && isKnownProof env info) then
        auditProofDependencies declName value shareProofSources
        return
      unless ← expressionMayReachForbidden value do return
      let valueKind ← if ← liftM <| isProofType info.type then
          pure .proof
        else
          match info with
          | .thmInfo _ => pure .proof
          | .defnInfo _ | .opaqueInfo _ =>
              if ← liftM <| isPredicateType info.type then pure .statement else pure .data
          | _ => pure .data
      auditExpr declName ownership valueKind value fuel
  let (_, result) ← action.run
    { dependencyCache, coveredProofs, coveredDefinitions, shareProofSources }
  if result.deferredProofs.isEmpty then return result
  return (← (auditProofNames declName result.deferredProofs true).run result).2

/-- Audit one declaration for semantic and proof dependencies on retired operators. -/
public def auditDeclaration (declName : Name) : MetaM AuditResult :=
  auditDeclarationWith declName {} {}

/-- Audit a standalone elaborated expression. Primarily useful for regression tests and tooling. -/
public def auditExpression (expr : Expr) (kind := DependencyKind.data) : MetaM AuditResult := do
  -- A standalone query can refer to lets introduced by its caller.
  let lets ← (← getLCtx).getFVarIds.filterM fun id => return (← id.getDecl).isLet
  let expr ← mkLetFVars (lets.map mkFVar) expr (generalizeNondepLet := false)
  return (← (auditExpr .anonymous .project kind expr).run {}).2

private def rootsMessage (label : String) (roots : Array Name) : MessageData :=
  m!"{label}: {", ".intercalate (roots.map toString).toList}"

/-- Actionable linter for statement and non-proof data dependencies on retired operators. -/
@[env_linter disabled]
public def operatorFidelity : Batteries.Tactic.Lint.Linter where
  noErrorsFound := "No maintained declarations depend semantically on retired operators."
  errorsFound := "DECLARATIONS DEPEND SEMANTICALLY ON RETIRED OPERATORS:"
  test declName := do
    let env ← getEnv
    if moduleOwnership env declName matches .officialToolchain | .external then
      return none
    let result ← auditDeclaration declName
    unless result.hasActionableFinding do
      return none
    let mut parts : Array MessageData := #[]
    if result.incomplete then
      parts := parts.push "audit traversal was incomplete; refusing to report a clean declaration"
    unless result.statementRoots.isEmpty do
      parts := parts.push (rootsMessage "statement dependencies" result.statementRoots)
    unless result.dataRoots.isEmpty do
      parts := parts.push (rootsMessage "non-proof data dependencies" result.dataRoots)
    return MessageData.joinSep parts.toList Format.line

/-- Companion linter for proof dependencies, separated by source ownership. -/
@[env_linter disabled]
public def operatorFidelityProof : Batteries.Tactic.Lint.Linter where
  noErrorsFound := "No proof dependencies on retired operators were found."
  errorsFound := "PROOF DEPENDENCIES ON RETIRED OPERATORS REQUIRE OWNERSHIP REVIEW:"
  test declName := do
    let result ← auditDeclaration declName
    if result.incomplete then
      return "proof audit traversal was incomplete; refusing to report a clean declaration"
    if result.proofUses.isEmpty then
      return none
    let lines := result.proofUses.map fun use =>
      m!"{.ofConstName use.root} from {.ofConstName use.sourceDeclaration} ({repr use.ownership})"
    return MessageData.joinSep lines.toList Format.line

/-- A proof dependency together with the declaration that contains it. -/
public structure DeclarationProofUse extends ProofUse where
  /-- The declaration whose audit produced this proof dependency. -/
  declaration : Name
  deriving BEq, DecidableEq, Inhabited, Repr

-- A package audit checks selected theorem signatures and bodies at their own declarations.
-- Calls still contribute their actual arguments, including proofs supplied at the use site.
private def coverProofs (env : Environment) (declarations : Array Name) : NameSet :=
  declarations.foldl (init := {}) fun names name =>
    if (env.find? name).any (isKnownProof env) then names.insert name else names

private def coverDefinitions (env : Environment) (declarations : Array Name) : NameSet :=
  declarations.foldl (init := {}) fun names name =>
    match env.find? name with
    | some info =>
      if !isKnownProof env info && info.hasValue (allowOpaque := true) &&
          (isContextTransport env name ||
            (!isMarkedMeta env name && !isElaborationImplementation env name info.type)) then
        names.insert name
      else names
    | none => names

private def collectProofAudit (declarations : Array Name) (coveredProofs : NameSet := {})
    (shareProofSources := false) :
    MetaM (Array DeclarationProofUse × Bool) := do
  let mut uses := #[]
  let mut incomplete := false
  let mut dependencyCache : DependencyCache := {}
  for declaration in declarations do
    let result ← withFreshCache <|
      auditDeclarationWith declaration dependencyCache coveredProofs shareProofSources
    dependencyCache := result.dependencyCache
    incomplete := incomplete || result.incomplete
    for use in result.proofUses do
      uses := uses.push { use with declaration }
  return (uses, incomplete)

/-- Collect proof-only findings. Incomplete traversal prevents returning a complete report. -/
public def collectProofUses (declarations : Array Name) : MetaM (Array DeclarationProofUse) := do
  let (uses, incomplete) ← collectProofAudit declarations
  if incomplete then throwError "Proof dependency report is incomplete."
  return uses

private def logProofUses (uses : Array DeclarationProofUse) (incomplete : Bool) :
    CommandElabM Unit := do
  unless uses.isEmpty do
    let lines := uses.map fun use =>
      m!"{.ofConstName use.declaration}: {.ofConstName use.root} from \
        {.ofConstName use.sourceDeclaration} ({repr use.ownership})"
    logInfo <| MessageData.joinSep lines.toList Format.line
  if !incomplete && uses.isEmpty then
    logInfo "No proof dependencies on retired operators were found."

private def reportProofUses (declarations : Array Name) (coveredProofs : NameSet := {}) :
    CommandElabM Unit := do
  let (uses, incomplete) ← liftTermElabM <| collectProofAudit declarations coveredProofs true
  logProofUses uses incomplete
  if incomplete then
    throwError "Proof dependency report is incomplete."

private structure ScopeAuditReport where
  failures : Array MessageData
  uses : Array DeclarationProofUse
  incomplete : Bool
  /-- Only incomplete support declarations can benefit from a larger joint audit. -/
  expandable : Bool

private def auditBlock (declarations : Array Name) (coveredProofs coveredDefinitions : NameSet)
    (reportProofs : Bool) (support : NameSet) : MetaM ScopeAuditReport := do
  let mut failures : Array MessageData := #[]
  let mut uses : Array DeclarationProofUse := #[]
  let mut incomplete := false
  let mut expandable := true
  let mut dependencyCache : DependencyCache := {}
  for declaration in declarations do
    let result ← withFreshCache <|
      auditDeclarationWith declaration dependencyCache coveredProofs true coveredDefinitions
    dependencyCache := result.dependencyCache
    if reportProofs then
      incomplete := incomplete || result.incomplete
      for use in result.proofUses do
        uses := uses.push { use with declaration }
    if result.hasActionableFinding then
      expandable := expandable && support.contains declaration && result.incomplete &&
        result.statementRoots.isEmpty && result.dataRoots.isEmpty && result.unavailableConstants.isEmpty
      let mut parts : Array MessageData := #[m!"{.ofConstName declaration}"]
      if result.incomplete then
        parts := parts.push (match result.incompleteReason with
          | some reason => m!"incomplete traversal ({reason})"
          | none => "incomplete traversal")
      let mut unavailable : Array Name := #[]
      for name in result.unavailableConstants do
        unavailable := unavailable.push name
        if unavailable.size == 5 then break
      unless unavailable.isEmpty do
        parts := parts.push (rootsMessage "unavailable declarations" unavailable)
      unless result.statementRoots.isEmpty do
        parts := parts.push (rootsMessage "statement" result.statementRoots)
      unless result.dataRoots.isEmpty do
        parts := parts.push (rootsMessage "data" result.dataRoots)
      failures := failures.push <| MessageData.joinSep parts.toList ": "
  return { failures, uses, incomplete, expandable }

private def runSemanticAudit (declarations : Array Name) (reportProofs : Bool)
    (support : NameSet := {}) : CommandElabM (Array ScopeAuditReport) := do
  let env ← getEnv
  let coveredProofs := coverProofs env declarations
  let coveredDefinitions := coverDefinitions env declarations
  -- Each block gets its own Meta state and dependency cache. All blocks share the
  -- full coverage sets so that auditing a definition never depends on partition order.
  if declarations.size < 2048 then
    let result ← liftTermElabM <|
      auditBlock declarations coveredProofs coveredDefinitions reportProofs support
    pure #[result]
  else
    let blockSize := Nat.shiftRight (declarations.size + 7) 3
    let tasks ← (Array.range 8).mapM fun index => do
      let start := index * blockSize
      let declarations := declarations.extract start (start + blockSize)
      let run ← Command.wrapAsync (fun () =>
        liftTermElabM <| auditBlock declarations coveredProofs coveredDefinitions reportProofs support)
          (← read).cancelTk?
      EIO.asTask (run ())
    tasks.mapM fun task => MonadExcept.ofExcept task.get

private def checkReports (reports : Array ScopeAuditReport) (reportProofs : Bool) :
    CommandElabM Unit := do
  if reportProofs then
    logProofUses (reports.flatMap (·.uses)) (reports.any (·.incomplete))
  let failures := reports.flatMap (·.failures)
  unless failures.isEmpty do
    throwError m!"Operator-fidelity semantic audit failed:{Format.line}
      {MessageData.joinSep failures.toList Format.line}"

private def enforceSemanticAudit (declarations : Array Name) (reportProofs : Bool := false) :
    CommandElabM Unit := do
  checkReports (← runSemanticAudit declarations reportProofs) reportProofs

/-- Report proof-only operator dependencies in the current module. -/
syntax (name := operatorFidelityProofReport) "#operator_fidelity_proofs" : command

/-- Report proof-only operator dependencies in a package, or in the full environment with `all`.
The report checks each selected theorem body at its own declaration. -/
syntax (name := operatorFidelityProofReportIn)
  "#operator_fidelity_proofs" " in " ident : command

/-- Run the failing semantic gate over a package, or the full environment with `all`. -/
syntax (name := operatorFidelitySemanticReportIn)
  "#operator_fidelity" " in " ident : command

/-- Check semantic dependencies and report proof dependencies in one traversal of a package. -/
syntax (name := operatorFidelityWithProofsIn)
  "#operator_fidelity" " with_proofs " "in " ident : command

/-- Audit a companion and two layers of imported Mathlib dependencies together. -/
syntax (name := operatorFidelityWithMathlibSupport)
  "#operator_fidelity" " with_proofs " "in " ident " with_mathlib_support" : command

/-- Select support declarations for the joint audit. The usual traversal checks dependencies
outside the selected set. -/
private def addPackageSupport (env : Environment) (owners : Array Name) (support : Name) :
    CoreM (Array Name) := do
  let mut result := owners
  let mut seen := owners.foldl (init := ({} : NameSet)) fun names n => names.insert n
  let mut frontier := owners
  for _ in [:2] do
    let mut next := #[]
    for name in frontier do
      let info ← getConstInfo name
      let mut refs := info.type.getUsedConstantsAsSet
      if let some value := info.value? (allowOpaque := true) then
        refs := refs ++ value.getUsedConstantsAsSet
      for ref in refs do
        if seen.contains ref then continue
        unless env.contains ref do
          throwError "Missing dependency {ref} while collecting support for {name}"
        let module := (env.getModuleIdxFor? ref).elim env.mainModule (env.header.moduleNames[·]!)
        if support.isPrefixOf module then
          seen := seen.insert ref
          next := next.push ref
          result := result.push ref
    frontier := next
  return result

/-- Audit the kernel declarations of exactly one imported module with Mathlib support.
The caller must load private data. Return the owner and total counts only
after a complete traversal, including the proof dependency report. -/
public def auditImportedModule (target : Name) : CommandElabM (Nat × Nat) := do
  let env ← getEnv
  if env.header.isModule then
    throwError "The module audit requires a private import environment"
  let some idx := env.getModuleIdx? target | throwError "Missing audit target {target}"
  let owners := env.header.moduleData[idx]!.constNames
  let declarations ← liftCoreM (addPackageSupport env owners `Mathlib)
  let support := (declarations.extract owners.size declarations.size).foldl
    (init := ({} : NameSet)) fun names n => names.insert n
  let reports ← runSemanticAudit declarations true support
  if reports.any (·.incomplete) && reports.all (·.expandable) then
    -- A projection such as divByMonic can reach a recursive producer just beyond the
    -- frontier. Check that producer in its own right, together with every original root.
    -- No failed owner or concrete violation can take this branch.
    let expanded ← liftCoreM (addPackageSupport env declarations `Mathlib)
    if expanded.size > declarations.size then
      enforceSemanticAudit expanded true
      return (owners.size, expanded.size)
  checkReports reports true
  return (owners.size, declarations.size)

private def getScopeDeclarations (project : Name) : CoreM (Array Name) :=
  if project == `all then Batteries.Tactic.Lint.getAllDecls
  else Batteries.Tactic.Lint.getDeclsInPackage project

elab_rules : command
  | `(#operator_fidelity_proofs) => do
      let declarations ← liftCoreM Batteries.Tactic.Lint.getDeclsInCurrModule
      reportProofUses declarations (coverProofs (← getEnv) declarations)
  | `(#operator_fidelity_proofs in $project) => do
      let declarations ← liftCoreM <| getScopeDeclarations project.getId.eraseMacroScopes
      reportProofUses declarations (coverProofs (← getEnv) declarations)
  | `(#operator_fidelity in $project) => do
      let declarations ← liftCoreM <| getScopeDeclarations project.getId.eraseMacroScopes
      enforceSemanticAudit declarations
  | `(#operator_fidelity with_proofs in $project) => do
      let declarations ← liftCoreM <| getScopeDeclarations project.getId.eraseMacroScopes
      enforceSemanticAudit declarations (reportProofs := true)
  | `(#operator_fidelity with_proofs in $project with_mathlib_support) => do
      let pkg := project.getId.eraseMacroScopes
      let env ← getEnv
      unless pkg.isPrefixOf env.mainModule || env.header.moduleNames.any (pkg.isPrefixOf ·) do
        throwErrorAt project "No module from {pkg} was imported"
      let owners ← liftCoreM <| getScopeDeclarations pkg
      let declarations ← liftCoreM <| addPackageSupport env owners `Mathlib
      logInfo m!"Auditing {owners.size} declarations from {pkg} and \
        {declarations.size ∸ owners.size} Mathlib support declarations."
      enforceSemanticAudit declarations (reportProofs := true)

end Mathlib.Linter.OperatorFidelity
