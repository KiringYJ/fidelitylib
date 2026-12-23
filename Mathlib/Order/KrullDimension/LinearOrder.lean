/-
Copyright (c) 2024 Joachim Breitner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner, Yi-Jing Tseng
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.KrullDimension

/-! # Heights in a linear order -/

public section

namespace Order

/-- The height counts all strict predecessors, with infinite sets counted as infinity. -/
theorem height_of_linearOrder {α : Type*} [LinearOrder α] (a : α) :
    height a = (Set.Iio a).encard := by
  apply le_antisymm
  · apply height_le
    rintro p rfl
    let f : Fin p.length → α := fun i => p i.castSucc
    have hinj : Function.Injective f := p.strictMono.injective.comp (Fin.castSucc_injective _)
    have hsub : Set.range f ⊆ Set.Iio p.last := by
      rintro _ ⟨i, rfl⟩
      exact p.strictMono (Fin.castSucc_lt_last i)
    simpa [hinj.encard_range] using Set.encard_le_encard hsub
  · by_cases ha : height a = ⊤
    · simp [ha]
    have hfin {x : α} (hx : x ∈ Set.Iio a) : height x < ⊤ :=
      (height_mono (Set.mem_Iio.mp hx).le).trans_lt (lt_top_iff_ne_top.mpr ha)
    have hmono : StrictMonoOn height (Set.Iio a) :=
      fun _ hx _ _ hxy => height_strictMono hxy (hfin hx)
    have hsub : height '' Set.Iio a ⊆ (Nat.cast : ℕ → ℕ∞) '' {i | i < (height a).toNat} := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨(height x).toNat, ?_, ENat.natCast_toNat (hfin hx).ne⟩
      apply ENat.natCast_lt_natCast.mp
      rw [ENat.natCast_toNat (hfin hx).ne, ENat.natCast_toNat ha]
      exact height_strictMono hx (hfin hx)
    have h := Set.encard_le_encard hsub
    rwa [hmono.injOn.encard_image, (Nat.cast_injective (R := ℕ∞)).encard_image,
      Set.Nat.encard_range, ENat.natCast_toNat ha] at h

/-- The coheight counts strict successors in a linear order. -/
theorem coheight_of_linearOrder {α : Type*} [LinearOrder α] (a : α) :
    coheight a = (Set.Ioi a).encard := by
  rw [coheight, height_of_linearOrder, Set.Iio_toDual,
    Set.encard_preimage_of_bijective OrderDual.ofDual.bijective]

end Order
