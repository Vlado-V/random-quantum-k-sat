/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QPivotTransfer

/-!
# A uniform pivot estimate for a fresh support

Choose the pivot set before seeing the support. For each support, truncate its
exterior fibers, obtain the required product rows from the coordinate limit,
and apply rank-nullity to the resulting contraction.
-/

@[expose] public section
open QubitThreshold Finset Module
namespace RandomQSAT

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

/-- One pivot set works simultaneously for all supports and all row counts. -/
theorem exists_pivots (hq : 2 ≤ q) {W : Plane q V} {A : Finset (Word q V)}
    (hW : W ≤ coordPlane A) :
    ∃ F ⊆ A, F.card = finrank ℂ W ∧
      ∀ (E : Finset V) (r : ℕ), 0 < r → ∃ f : Fin r → V → Fin q → ℂ,
        (∑ x ∈ F, min (scale q r E.card)
          ((q : ℝ)^E.card / ((F.filter fun y => Agrees Eᶜ y x).card : ℝ))) ≤
        scale q r E.card * ((finrank ℂ W : ℝ) -
          finrank ℂ ↥(W ⊓ solution (fun _ : Unit => E) (fun _ i => prodRow E (f i)))) := by
  obtain ⟨F, hF, hdim, hlead⟩ := Pivot.exists_leading hW
  refine ⟨F, hF, hdim, ?_⟩
  intro E r hr
  obtain ⟨B, hB, hcap, hm⟩ := Pivot.exists_capped F E hr
  obtain ⟨f, hf⟩ := Pivot.transfer hq (fun x hx => hlead x (hB hx)) hcap
  refine ⟨f, hm.trans (mul_le_mul_of_nonneg_left ?_ (by unfold scale; positivity))⟩
  rw [le_sub_iff_add_le]
  exact_mod_cast (Nat.add_le_add_right hf _).trans (Pivot.rank_rows W E f).le

/-- The same bound in entropy coordinates. -/
theorem exists_pivots_exp (hq : 2 ≤ q) {W : Plane q V} {A : Finset (Word q V)}
    (hW : W ≤ coordPlane A) :
    ∃ F ⊆ A, F.card = finrank ℂ W ∧
      ∀ (E : Finset V) (r : ℕ), 0 < r → ∃ f : Fin r → V → Fin q → ℂ,
        (∑ x ∈ F, min (scale q r E.card) (Real.exp (fiberV F E x))) ≤
        scale q r E.card * ((finrank ℂ W : ℝ) -
          finrank ℂ ↥(W ⊓ solution (fun _ : Unit => E) (fun _ i => prodRow E (f i)))) := by
  obtain ⟨F, hF, hdim, h⟩ := exists_pivots hq hW
  refine ⟨F, hF, hdim, ?_⟩
  intro E r hr
  obtain ⟨f, hf⟩ := h E r hr
  refine ⟨f, le_trans (sum_congr rfl ?_).le hf⟩
  intro x hx
  rw [exp_fiberV (by omega) E hx]
  rfl

end RandomQSAT
