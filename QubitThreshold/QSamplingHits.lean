/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QProbProduct
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A lower-tail estimate for the number of independently sampled hits
-/

@[expose] public section
open QubitThreshold Finset
namespace RandomQSAT

variable {A : Type} {m : ℕ}

noncomputable def hitLabels (H : A → Prop) (w : Fin m → A) : Finset (Fin m) := by
  classical
  exact univ.filter fun i => H (w i)

@[simp] theorem mem_hitLabels {H : A → Prop} {w : Fin m → A} {i : Fin m} :
    i ∈ hitLabels H w ↔ H (w i) := by
  classical
  simp [hitLabels]

variable [Fintype A] [Nonempty A]

/-- Exponential Markov bound at parameter one. -/
theorem qprob_hitLabels_le (H : A → Prop) (m : ℕ) (z : ℝ) :
    qprob (fun w : Fin m → A => ((hitLabels H w).card : ℝ) ≤ z) ≤
      Real.exp (z - m * qprob H / 2) := by
  classical
  let f (a : A) : ℝ := if H a then Real.exp (-1) else 1
  have hf (a : A) : 0 ≤ f a := by unfold f; split <;> positivity
  have hcard : (Fintype.card A : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hmean : (∑ a : A, f a) / Fintype.card A =
      1 - (1 - Real.exp (-1)) * qprob H := by
    have hs (a : A) : f a = 1 - (1 - Real.exp (-1)) * (if H a then (1:ℝ) else 0) := by
      by_cases ha : H a <;> simp [f, ha]
    simp only [hs, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum,
      sub_div, div_self hcard, mul_div_assoc, qprob_eq_sum]
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
  have he' : (∑ a : A, f a) / Fintype.card A ≤ Real.exp (-qprob H / 2) := by
    rw [hmean]
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [qprob_nonneg H]
  have hprod (w : Fin m → A) : (∏ i, f (w i)) = Real.exp (-((hitLabels H w).card : ℝ)) := by
    unfold f hitLabels
    rw [← prod_filter, prod_const, ← Real.exp_nat_mul, mul_neg_one]
  have hmark := qprob_markov (fun w : Fin m → A => ∏ i, f (w i))
    (fun w => prod_nonneg fun _ _ => hf _) (Real.exp_pos (-z))
  refine le_trans (qprob_mono ?_) (hmark.trans ?_)
  · intro w hw
    rw [hprod, Real.exp_le_exp]
    exact neg_le_neg hw
  rw [qprob_fin_prod]
  refine le_trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (sum_nonneg fun _ _ => hf _) (by positivity)) he' m)
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_nat_mul, ← Real.exp_sub]
  exact le_of_eq (congrArg Real.exp (by ring))

/-- With at least `δ L n / k²` fresh clauses and hit probability at least
`p k / (4 L)`, fewer than `δ n / (10 k)` hits are exponentially unlikely. -/
theorem qprob_closing_tail (H : A → Prop) {n k p : ℕ} {δ L : ℝ}
    (hp : 1 ≤ p) (hk : 0 < k) (hd : 0 ≤ δ) (hL : 0 < L)
    (hm : δ * L * n / (k : ℝ)^2 ≤ m)
    (hH : (p : ℝ) * k / (4 * L) ≤ qprob H) :
    qprob (fun w : Fin m → A => ((hitLabels H w).card : ℝ) ≤ δ * n / (10 * k)) ≤
      Real.exp (-(p : ℝ) * δ * n / (50 * k)) := by
  refine (qprob_hitLabels_le H m _).trans (Real.exp_le_exp.mpr ?_)
  have hk' : 0 < (k : ℝ) := by positivity
  have hmean : (p : ℝ) * δ * n / (4 * k) ≤ (m : ℝ) * qprob H := by
    calc
      _ = (δ * L * n / (k : ℝ)^2) * ((p : ℝ) * k / (4 * L)) := by field_simp
      _ ≤ _ := mul_le_mul hm hH (by positivity) (by positivity)
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hcost : δ * n / (10 * k) ≤ (p : ℝ) * δ * n / (10 * k) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hd hp') (by positivity)) (by positivity)
  refine le_trans (sub_le_sub hcost (div_le_div_of_nonneg_right hmean (by positivity : (0:ℝ) ≤ 2))) ?_
  field_simp
  linarith [show (0 : ℝ) ≤ δ * n from by positivity]

end RandomQSAT
