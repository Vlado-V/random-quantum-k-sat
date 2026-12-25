/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QVarianceGain
public import QubitThreshold.QVarianceProduct
public import QubitThreshold.QVarianceSampling

/-! # Mean, variance and the exponential comparison with fiber deficit -/

@[expose] public section

open QubitThreshold Finset
open scoped BigOperators

namespace RandomQSAT.Predictor

variable {q n k : ℕ} {F : Finset (Word q (Fin n))}

theorem fiberMean_expect (F : Finset (Word q (Fin n))) (k : ℕ)
    (g : Finset (Fin n) → Word q (Fin n) → ℝ) :
    fiberMean F k g = 𝔼 T : Edge n k, 𝔼 x ∈ F, g T.val x := by
  simp only [fiberMean, expect_eq_sum_div_card, card_univ]

theorem sample_expect (hq : 0 < q) (hkn : k ≤ n) (hF : F.Nonempty) :
    (𝔼 T : Edge n k, 𝔼 x ∈ F, sample F T.val x) = deficitZ q n k F.card := by
  rw [expect_comm, ← expect_const hF (deficitZ q n k F.card)]
  refine expect_congr rfl fun x hx => ?_
  rw [deficitZ, ← gain_sum hq hx]
  exact sample_mean hkn (fun i => gain F i x)

theorem sample_exp_expect (hq : 0 < q) (hkn : k ≤ n) (hF : F.Nonempty) :
    (𝔼 T : Edge n k, 𝔼 x ∈ F, Real.exp (sample F T.val x - fiberV F T.val x)) ≤ 1 := by
  let : Nonempty (Edge n k) := edge_nonempty hkn
  refine le_trans (b := 𝔼 _T : Edge n k, (1 : ℝ)) (expect_le_expect fun T _ => ?_)
    (Fintype.expect_const _).le
  rw [expect_eq_sum_div_card, div_le_one (Nat.cast_pos.mpr (card_pos.mpr hF))]
  exact exp_sample_sub_mean_le hq T.val

theorem sample_sq_expect (hq : 0 < q) (hk : 2 ≤ k) (hkn : k ≤ n) (hF : F.Nonempty) :
    (𝔼 T : Edge n k, 𝔼 x ∈ F, (sample F T.val x)^2) ≤
      (deficitZ q n k F.card)^2 + 4 * (1 + Real.log q) * deficitZ q n k F.card := by
  rw [expect_comm]
  calc
    _ ≤ 𝔼 x ∈ F, ((deficitZ q n k F.card)^2 +
        (k : ℝ) / n * ∑ i, (gain F i x)^2) := by
      refine expect_le_expect fun x hx => ?_
      rw [deficitZ, ← gain_sum hq hx]
      exact sample_second hk hkn (fun i => gain F i x)
    _ ≤ _ := by
      rw [expect_add_distrib, expect_const hF, ← mul_expect, expect_eq_sum_div_card]
      refine add_le_add le_rfl ?_
      have h := (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hF))).mpr
        ((gain_sq_total hq F).trans_eq (mul_comm _ _))
      refine (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ k / (n : ℝ))).trans_eq ?_
      unfold deficitZ
      ring

/-- Sampling without replacement introduces no more variance than independent
sampling. The full gain sum is constant on the family. -/
theorem sample_variance (hq : 0 < q) (hk : 2 ≤ k) (hkn : k ≤ n) (hF : F.Nonempty) :
    fiberMean F k (fun T x => (sample F T x - deficitZ q n k F.card)^2) ≤
      4 * (1 + Real.log q) * deficitZ q n k F.card := by
  let : Nonempty (Edge n k) := edge_nonempty hkn
  rw [fiberMean_expect]
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul, ← mul_expect,
    expect_const hF, Fintype.expect_const, sample_expect hq hkn hF]
  linarith [sample_sq_expect hq hk hkn hF]

end RandomQSAT.Predictor
