/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSeparationDecay

/-! # Total conditional weight of other test words sharing a row -/

@[expose] public section

open QubitThreshold Finset
open scoped BigOperators

namespace RandomQSAT

variable {q n k p : ℕ} {x : Fin p → Word q (Fin n)} {W : Finset (Fin n)}

/-- For a fixed eligible mask, the total conditional expected ratio of all
competing words is at most one eighth. Both sides include the conditioning mass. -/
theorem overlapRatio_sum_le (hk : 0 < k) (hkn : k ≤ n) (hcut : 2 * cutoff k ≤ k)
    (hx : SeparatedWords k x) (i : Fin p) (he : W ⊆ eligible k x i) (hw : W.card ≤ cutoff k) :
    (∑ j ∈ univ.erase i, 𝔼 f : Edge n k,
      if W ⊆ f.val then overlapRatio (x i) (x j) W f.val else 0) ≤
      (1 / 8 : ℝ) * (𝔼 f : Edge n k, if W ⊆ f.val then (1 : ℝ) else 0) := by
  have hprob : (𝔼 f : Edge n k, if W ⊆ f.val then (1 : ℝ) else 0) =
      qprob (fun f : Edge n k => W ⊆ f.val) := by
    rw [Fintype.expect_eq_sum_div_card, qprob_eq_sum]
  rw [hprob]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_dist_sum_le i) (qprob_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun _ hj =>
    overlapRatio_mean_le hk hkn hcut hx (mem_erase.mp hj).1.symm he hw

/-- The same estimate expressed as an average over supports containing `W`. -/
theorem overlapRatio_conditional (hk : 0 < k) (hkn : k ≤ n) (hcut : 2 * cutoff k ≤ k)
    (hx : SeparatedWords k x) (i : Fin p) (he : W ⊆ eligible k x i) (hw : W.card ≤ cutoff k) :
    (∑ j ∈ univ.erase i, 𝔼 f ∈ univ.filter (fun f : Edge n k => W ⊆ f.val),
      overlapRatio (x i) (x j) W f.val) ≤ 1 / 8 := by
  have hp : (0 : ℝ) < Fintype.card (Edge n k) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (edge_nonempty hkn))
  have h := overlapRatio_sum_le hk hkn hcut hx i he hw
  simp only [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  rw [← sum_div, ← mul_div_assoc] at h
  simp only [expect_eq_sum_div_card, ← sum_div]
  let A := univ.filter (fun f : Edge n k => W ⊆ f.val)
  rcases Nat.eq_zero_or_pos A.card with hA | hA
  · simp only [A] at hA
    rw [hA, Nat.cast_zero, div_zero]
    norm_num
  · exact (div_le_iff₀ (Nat.cast_pos.mpr hA)).mpr ((div_le_div_iff_of_pos_right hp).mp h)

end RandomQSAT
