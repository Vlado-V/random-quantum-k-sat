/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QMaskMomentDefs
public import QubitThreshold.QMaskMomentCount
public import QubitThreshold.QWindowLimitsDefs
public import QubitThreshold.QCondEdge

/-!
# Mixed moments of the number of supported masks

Fix a mask from one family. Conditional on its presence, use a weighted
bound on the count from the second family. Summing over the first mask
gives a mixed-moment estimate, including the case of identical families.
-/

@[expose] public section

open QubitThreshold Finset
namespace RandomQSAT

variable {n k : ℕ}

private theorem moment_of_per_mask (A B : Masks n) (K : ℝ)
    (h : ∀ W ∈ A, (∑ f : Edge n k, if W ⊆ f.1 then maskCount B f else 0) ≤
      K * ∑ f : Edge n k, if W ⊆ f.1 then (1 : ℝ) else 0) :
    (∑ f : Edge n k, maskCount A f * maskCount B f) ≤
      K * ∑ f : Edge n k, maskCount A f := by
  calc
    _ = ∑ W ∈ A, ∑ f : Edge n k, if W ⊆ f.1 then maskCount B f else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [maskCount_eq_sum, sum_mul]
      refine sum_congr rfl fun W _ => ?_
      split <;> simp
    _ ≤ ∑ W ∈ A, K * ∑ f : Edge n k, if W ⊆ f.1 then (1 : ℝ) else 0 := sum_le_sum h
    _ = _ := by
      rw [← mul_sum, sum_comm]
      simp only [maskCount_eq_sum]

private theorem weighted_moment (hk : k ≤ n) (hH : cutoff k < n)
    (A B : Masks n) (S : Finset (Fin n)) (hs : S.card ≤ goalSize n k)
    {h : ℕ} (hh : h ≤ cutoff k) (hA : ∀ W ∈ A, W.card ≤ h)
    {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hB : ∀ f : Edge n k, maskCount B f ≤ C * (1 + a) ^ (f.1 ∩ S).card) :
    (∑ f : Edge n k, maskCount A f * maskCount B f) ≤
      C * (1 + a) ^ h * Real.exp (a * goalSize n k * k / ((n : ℝ) - cutoff k)) *
        ∑ f : Edge n k, maskCount A f := by
  refine moment_of_per_mask A B _ ?_
  intro W hW
  have hm := edge_contains_pow_le hk S W (hA W hW) hh hH hs ha
  rw [qprob_eq_sum, div_mul_eq_mul_div] at hm
  have hc : 0 < (Fintype.card (Edge n k) : ℝ) := by
    rw [edge_card]
    exact_mod_cast Nat.choose_pos hk
  have hn := (div_le_div_iff_of_pos_right hc).mp hm
  calc
    _ ≤ ∑ f : Edge n k, C * (if W ⊆ f.1 then (1 + a) ^ (f.1 ∩ S).card else 0) := by
      refine sum_le_sum fun f _ => ?_
      split
      · exact hB f
      · simp
    _ = C * ∑ f : Edge n k, if W ⊆ f.1 then (1 + a) ^ (f.1 ∩ S).card else 0 :=
      (mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hn hC).trans_eq (by ring)

/-- An early mask has at most one site outside its marked set. The two
families may coincide, or come from independent realizations. -/
theorem maskCount_early_moment (hk : k ≤ n) (hH : cutoff k < n)
    (A B : Masks n) (S : Finset (Fin n)) (hs : S.card ≤ goalSize n k)
    (hA : ∀ W ∈ A, W.card ≤ earlyCut k)
    (hB : ∀ W ∈ B, W.card ≤ earlyCut k ∧ (W \ S).card ≤ 1) :
    (∑ f : Edge n k, maskCount A f * maskCount B f) ≤
      earlyK n k * ∑ f : Edge n k, maskCount A f := by
  have hcount : ∀ f : Edge n k, maskCount B f ≤
      ((k : ℝ) + 1) * 10 ^ earlyCut k * (1 + 1 / 10 : ℝ) ^ (f.1 ∩ S).card := by
    intro f
    simpa only [maskCount, f.2] using MaskMoment.early_count_le B f.1 S (earlyCut k) hB
  refine (weighted_moment hk hH A B S hs (earlyCut_le_cutoff k) hA
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by positivity) hcount).trans ?_
  unfold earlyK
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun f _ => maskCount_nonneg A f)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)

/-- For closing masks, all sites belong to the marked set. -/
theorem maskCount_late_moment (hk : k ≤ n) (hH : cutoff k < n)
    (A B : Masks n) (S : Finset (Fin n)) (hs : S.card ≤ goalSize n k)
    (hA : ∀ W ∈ A, W.card ≤ cutoff k) (hB : ∀ W ∈ B, W ⊆ S) :
    (∑ f : Edge n k, maskCount A f * maskCount B f) ≤
      lateK n k * ∑ f : Edge n k, maskCount A f := by
  have hcount : ∀ f : Edge n k, maskCount B f ≤
      (1 : ℝ) * (1 + 1) ^ (f.1 ∩ S).card := by
    intro f
    rw [one_mul, one_add_one_eq_two]
    exact MaskMoment.late_count_le B f.1 S hB
  simpa only [one_mul, one_add_one_eq_two, lateK] using
    weighted_moment hk hH A B S hs le_rfl hA zero_le_one zero_le_one hcount

end RandomQSAT
