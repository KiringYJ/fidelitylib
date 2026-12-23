/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Init

/-! # Imported declarations for the unresolved dependency tests -/

namespace DependencyFixture

-- The query takes the open set as input, so the test needs no proof gaps.
public theorem a : True := True.intro
public theorem b : True := True.intro

private theorem helper : True := a

/-- Reach `a` through a private theorem hidden by an ordinary module import. -/
public opaque viaHelper : True := helper

end DependencyFixture
