/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.Model

/-! # Number of masks supported by a clause -/

@[expose] public section

open QubitThreshold Finset
namespace RandomQSAT

variable {n k : ℕ}

/-- Count the admissible masks in a given support. -/
noncomputable def maskCount (A : Finset (Finset (Fin n))) (f : Edge n k) : ℝ :=
  ((A.filter fun W => W ⊆ f.1).card : ℝ)

theorem maskCount_nonneg (A : Finset (Finset (Fin n))) (f : Edge n k) :
    0 ≤ maskCount A f := Nat.cast_nonneg _

theorem maskCount_eq_sum (A : Finset (Finset (Fin n))) (f : Edge n k) :
    maskCount A f = ∑ W ∈ A, if W ⊆ f.1 then (1 : ℝ) else 0 := by
  rw [← sum_filter]
  simp [maskCount]

end RandomQSAT
