/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWordDefs
public import QubitThreshold.QSamplingWindow

/-! # From a discounted one-word estimate to generic dimension

First average over the test word. Markov's inequality loses an arbitrarily
small amount in the exponent. With high probability the bad-root discount
can be removed at an arbitrarily small additional loss. The resulting
dimension bound depends only on supports, so we can forget the marks.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped Classical BigOperators
namespace RandomQSAT

variable {n m k q r : ℕ} [NeZero q] {L X u v y : ℝ}

namespace WordProjection

/-- Average discounted surviving fraction for one marked sample. -/
noncomputable def fraction (L : ℝ) (w : Fin m → Clause n k q r) : ℝ :=
  𝔼 σ, wordWeight L σ w

theorem fraction_nonneg (L : ℝ) (w : Fin m → Clause n k q r) : 0 ≤ fraction L w :=
  expect_nonneg fun σ _ => (wordWeight_mem L σ w).1

theorem discounted_dim_le (L : ℝ) (w : Fin m → Clause n k q r) :
    (pDim q r (fun i => (w i).1.val) : ℝ) *
      Real.exp (-((k : ℝ) *
        (badRoots (fun i => (w i).1.val) k ((k + 1) ^ (rounds k L + 1))).card)) /
      (q : ℝ)^n ≤ fraction L w := by
  let e := fun i => (w i).1.val
  let a := fun i => (w i).2
  let R := residualWords e a
  let d := Real.exp (-((k : ℝ) * (badRoots e k ((k + 1) ^ (rounds k L + 1))).card))
  have hcard : (Fintype.card (Word q (Fin n)) : ℝ) = (q : ℝ)^n := by
    simp [Word]
  rw [fraction, Fintype.expect_eq_sum_div_card, hcard]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ (R.card : ℝ) * d := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (pDim_le_residualWords e a)) (Real.exp_pos _).le
    _ = ∑ σ ∈ R, wordWeight L σ w := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun σ hσ => ?_
      exact (ite_eq_right (mem_residualWords.mp hσ)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun σ _ _ => (wordWeight_mem L σ w).1

theorem fraction_tail (h : ∀ σ : Word q (Fin n),
    wordMean k r L σ m ≤ Real.exp (-(u * n / (k : ℝ)^2))) (y : ℝ) :
    qprob (fun w : Fin m → Clause n k q r =>
      Real.exp (-(y * n / (k : ℝ)^2)) ≤ fraction L w) ≤
      Real.exp (-((u - y) * n / (k : ℝ)^2)) := by
  have he : (𝔼 w : Fin m → Clause n k q r, fraction L w) ≤
      Real.exp (-(u * n / (k : ℝ)^2)) := by
    unfold fraction
    rw [expect_comm]
    exact (expect_le_expect fun σ _ => h σ).trans_eq (Fintype.expect_const _)
  rw [Fintype.expect_eq_sum_div_card] at he
  refine (qprob_markov _ (fraction_nonneg L) (Real.exp_pos _)).trans ?_
  refine (div_le_div_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  ring

private theorem dimension_deficit {D C : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hcost : (k : ℝ) * C ≤ (y - v) * n / (k : ℝ)^2)
    (hD : (D : ℝ) * Real.exp (-((k : ℝ) * C)) / (q : ℝ)^n ≤
      Real.exp (-(y * n / (k : ℝ)^2))) :
    D = 0 ∨ v ≤ (k : ℝ)^2 * Real.log ((q : ℝ)^n / D) / n := by
  rcases D.eq_zero_or_pos with h | h
  · exact Or.inl h
  right
  have hq : 0 < (q : ℝ)^n := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) _
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr h
  have hk' : 0 < (k : ℝ)^2 := pow_pos (Nat.cast_pos.mpr hk) _
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm ((k : ℝ)^2), ← div_le_iff₀ hk',
    Real.le_log_iff_exp_le (div_pos hq hD'), le_div_iff₀ hD']
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-(y * n / (k : ℝ)^2)))
  refine le_trans ?_ ((div_le_iff₀ hq).mp hD)
  rw [← mul_assoc, ← Real.exp_add, mul_comm (D : ℝ)]
  rw [sub_mul, sub_div] at hcost
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hcost])) hD'.le

theorem project (hk : 1 ≤ k) (hn : 0 < n) (w : Fin m → Clause n k q r)
    (hbad : ((badRoots (fun i => (w i).1.1) k ((k + 1) ^ (rounds k L + 1))).card : ℝ) <
      (y - v) / (k : ℝ)^3 * n)
    (hf : fraction L w ≤ Real.exp (-(y * n / (k : ℝ)^2))) :
    pDim q r (fun i => (w i).1.val) = 0 ∨
      v ≤ (k : ℝ)^2 * Real.log ((q : ℝ)^n / pDim q r (fun i => (w i).1.val)) / n := by
  refine dimension_deficit hn hk ?_ ((discounted_dim_le L w).trans hf)
  refine (mul_le_mul_of_nonneg_left hbad.le (Nat.cast_nonneg k)).trans_eq ?_
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  field_simp

end WordProjection

open WordProjection

/-- Project the one-word estimate onto the independent support sequence.
The exponent can be any strict lower bound on the supplied exponent. -/
theorem qprob_word_project (hk : 1 ≤ k) (hvu : v < u)
    (h : ∀ᶠ n : ℕ in atTop, ∀ σ : Word q (Fin n),
      wordMean k r L σ (count n k L X) ≤ Real.exp (-(u * n / (k : ℝ)^2))) :
    Tendsto (fun n => qprob (fun w : Fin (count n k L X) → Edge n k =>
      pDim q r (supports w) = 0 ∨
      v ≤ (k : ℝ)^2 * Real.log ((q : ℝ)^n / pDim q r (supports w)) / n)) atTop (𝓝 1) := by
  obtain ⟨y, hvy, hyu⟩ := exists_between hvu
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb := qprob_few_badRoots_clause (q := q) hk ((k + 1) ^ (rounds k L + 1)) r L X
    (div_pos (sub_pos.mpr hvy) (pow_pos hk' 3))
  have hz : Tendsto (fun n : ℕ => Real.exp (-((u - y) * n / (k : ℝ)^2))) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (u - y) / (k : ℝ)^2 * n) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos (sub_pos.mpr hyu) (pow_pos hk' 2))
    simpa only [Function.comp_def, div_mul_eq_mul_div] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  have hf : Tendsto (fun n => qprob (fun w : Fin (count n k L X) → Clause n k q r =>
      Real.exp (-(y * n / (k : ℝ)^2)) ≤ fraction L w)) atTop (𝓝 0) := by
    refine qprob_tendsto_zero ?_ hz
    filter_upwards [h] with n hn
    exact fraction_tail hn y
  have hgood := qprob_tendsto_and hb (qprob_tendsto_not (qprob_eventually_nonempty hb) hf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hgood tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => qprob_le_one _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  conv_rhs => rw [← qprob_forget_marks (M := Fin r → Word q (Fin n))]
  exact qprob_mono fun w hw => project hk hn w hw.1 (not_le.mp hw.2).le

end RandomQSAT
