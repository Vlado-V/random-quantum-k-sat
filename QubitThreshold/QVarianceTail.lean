/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QVarianceMoments

/-!
# Uniform positive probability of a large fiber deficit

The one-sided second-moment inequality is applied in a pointwise form. The
exponential comparison then controls the probability of losing more than
`log k` when passing from sampled prediction gain to fiber deficit.
-/

@[expose] public section

open QubitThreshold Finset
open scoped BigOperators

namespace RandomQSAT.Predictor

variable {q n k : ℕ} {F : Finset (Word q (Fin n))}

private theorem log_lower (hk : 2 ≤ k) : 1 / 2 ≤ Real.log k := by
  have h₂ : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h₀ : (0 : ℝ) < k := by linarith
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h₂
  rw [one_div] at h
  linarith [Real.one_sub_inv_le_log_of_pos h₀]

/-- Completing the square gives a lower bound on the indicator of the upper tail. -/
private theorem tail_pointwise {z l : ℝ} (hz : 0 < z) (hl : 0 ≤ l) (x : ℝ) :
    100 * z * (x - 4 * l) ≤ x ^ 2 + 2500 * z ^ 2 * (if 4 * l ≤ x then 1 else 0) := by
  split
  · nlinarith [sq_nonneg (x - 50 * z), mul_nonneg hz.le hl]
  · rw [mul_zero, add_zero]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (sq_nonneg _)

/-- The sampled predictor gains at least `4 log k` with absolute positive probability. -/
theorem sample_tail (hq : 0 < q) (hk : 2 ≤ k) (hkn : k ≤ n) (hF : F.Nonempty)
    (hlog : Real.log q ≤ 6 * Real.log k) (hz : 5 * Real.log k ≤ deficitZ q n k F.card) :
    (1 / 250 : ℝ) ≤ fiberMean F k
      (fun T x => if 4 * Real.log k ≤ sample F T x then 1 else 0) := by
  let : Nonempty (Edge n k) := edge_nonempty hkn
  let z := deficitZ q n k F.card
  have hl := log_lower hk
  have hz₀ : 0 < z := by unfold z; linarith
  have hsq : (𝔼 T : Edge n k, 𝔼 x ∈ F, (sample F T.val x)^2) ≤ 8 * z ^ 2 := by
    refine (sample_sq_expect hq hk hkn hF).trans ?_
    have hh : 4 * (1 + Real.log q) ≤ 7 * z := by unfold z; linarith
    change z ^ 2 + 4 * (1 + Real.log q) * z ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hh hz₀.le]
  have h := expect_le_expect (s := univ) fun (T : Edge n k) _ =>
    expect_le_expect (s := F) fun x _ =>
      tail_pointwise hz₀ (Real.log_natCast_nonneg k) (sample F T.val x)
  simp only [expect_sub_distrib, expect_add_distrib, ← mul_expect,
    expect_const hF, Fintype.expect_const, sample_expect hq hkn hF] at h
  rw [fiberMean_expect]
  refine (mul_le_mul_iff_right₀ (by positivity : 0 < 2500 * z ^ 2)).mp ?_
  change 5 * Real.log k ≤ z at hz
  change 100 * z * (z - 4 * Real.log k) ≤ _ at h
  linarith [mul_le_mul_of_nonneg_left hz hz₀.le, sq_nonneg z]

private theorem transfer_pointwise (hk : 0 < k) (b v : ℝ) :
    (if 4 * Real.log k ≤ b then (1 : ℝ) else 0) ≤
    (if 3 * Real.log k ≤ v then 1 else 0) + Real.exp (b - v) / k := by
  have hk₀ : (0 : ℝ) < k := by positivity
  split_ifs with hb hv
  · exact le_add_of_nonneg_right (by positivity)
  · rw [zero_add, le_div_iff₀ hk₀, one_mul]
    exact (Real.log_le_iff_le_exp hk₀).mp (by linarith)
  · positivity
  · positivity

/-- The probability of a large fiber deficit loses at most `1 / k` in transfer. -/
theorem fiber_tail (hq : 0 < q) (hk : 2 ≤ k) (hkn : k ≤ n) (hF : F.Nonempty)
    (hlog : Real.log q ≤ 6 * Real.log k) (hz : 5 * Real.log k ≤ deficitZ q n k F.card) :
    1 / 250 - 1 / (k : ℝ) ≤
      fiberMean F k (fun T x => if 3 * Real.log k ≤ fiberV F T x then 1 else 0) := by
  have h := expect_le_expect (s := univ) fun (T : Edge n k) _ =>
    expect_le_expect (s := F) fun x _ =>
      transfer_pointwise (by omega : 0 < k) (sample F T.val x) (fiberV F T.val x)
  simp only [expect_add_distrib, ← expect_div] at h
  have hprob := sample_tail hq hk hkn hF hlog hz
  rw [fiberMean_expect] at hprob ⊢
  exact sub_le_iff_le_add.mpr <| (hprob.trans h).trans <|
    add_le_add le_rfl (div_le_div_of_nonneg_right (sample_exp_expect hq hkn hF) (by positivity))

end RandomQSAT.Predictor
