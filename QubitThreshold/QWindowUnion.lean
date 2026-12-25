/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowEvents

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Early failure on a sublist of at least half the words -/

@[expose] public section
open QubitThreshold Finset
namespace RandomQSAT.Window

variable {k n p : ℕ} {δ L : ℝ}

/-- Fewer than half successes implies a particular sublist of at least
half failures. There are at most `2 ^ p` possible sublists. -/
theorem qprob_half_le {Ω : Type} [Fintype Ω] (F : Fin p → Ω → Prop)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ A : Finset (Fin p), p ≤ 2 * A.card → qprob (fun w => ∀ i ∈ A, F i w) ≤ C) :
    qprob (fun w => ¬ ∃ A : Finset (Fin p), p ≤ 2 * A.card ∧ ∀ i ∈ A, ¬ F i w) ≤
      2 ^ p * C := by
  classical
  let bad : Finset (Fin p) → Ω → Prop := fun A w => p ≤ 2 * A.card ∧ ∀ i ∈ A, F i w
  have hs (w : Ω) (hw : ¬ ∃ A : Finset (Fin p), p ≤ 2 * A.card ∧ ∀ i ∈ A, ¬ F i w) :
      ∃ A, bad A w := by
    let S := univ.filter fun i => F i w
    refine ⟨S, ?_, fun i hi => (mem_filter.mp hi).2⟩
    have hd : S.card + Sᶜ.card = p := by simp
    by_contra! hsmall
    apply hw
    exact ⟨Sᶜ, by omega, fun i hi hf => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, hf⟩)⟩
  refine (qprob_mono hs).trans ((qprob_exists_le bad).trans ?_)
  calc
    _ ≤ ∑ _ : Finset (Fin p), C := by
      refine sum_le_sum fun A _ => ?_
      by_cases ha : p ≤ 2 * A.card
      · exact (qprob_mono (fun _ hw => hw.2)).trans (h A ha)
      · simpa [bad, ha] using hC
    _ = _ := by simp [Fintype.card_finset, nsmul_eq_mul]

/-- Taking square roots and retaining half the indices costs a factor of
four in the exponential rate. -/
theorem sqrt_prod_le {B : Fin p → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ i, B i ≤ Real.exp (-z)) (A : Finset (Fin p)) (ha : p ≤ 2 * A.card) :
    ∏ i ∈ A, Real.sqrt (B i) ≤ Real.exp (-(p : ℝ) * z / 4) := by
  calc
    _ ≤ ∏ _i ∈ A, Real.exp (-z / 2) := by
      refine prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun i _ => ?_)
      rw [Real.sqrt_le_iff]
      refine ⟨(Real.exp_pos _).le, (h i).trans_eq ?_⟩
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    _ = Real.exp (A.card * (-z / 2)) := by rw [prod_const, Real.exp_nat_mul]
    _ ≤ _ := by
      rw [Real.exp_le_exp]
      have hreal : (p : ℝ) ≤ 2 * A.card := by exact_mod_cast ha
      linarith only [mul_le_mul_of_nonneg_right hreal hz]

/-- The gap between the number of physical trials and the interpolation
parameter is at least a fixed positive fraction for fixed arity. -/
theorem interpolation_factor (hk : 0 < k) (hn : 0 < n) (hd : 0 < δ) (hL : 0 < L) :
    let M := count n k L (1 / Real.exp 1 + 4 * δ)
    let τ := (1 / Real.exp 1 + 3 * δ) * L * n / (k : ℝ)^2
    1 ≤ ((1 / Real.exp 1 + 4 * δ) / δ) * (1 - τ / M) := by
  let a := 1 / Real.exp 1 + 3 * δ
  let b := 1 / Real.exp 1 + 4 * δ
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hm : b * L * n / (k : ℝ)^2 ≤ count n k L b := Nat.le_ceil _
  have hm₀ := lt_of_lt_of_le (by positivity) hm
  have hτ : a * L * n / (k : ℝ)^2 / count n k L b ≤ a / b := by
    rw [div_le_div_iff₀ hm₀ hb]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm ha.le)
    exact le_of_eq (by ring)
  have hdiff : b - a = δ := by dsimp [a, b]; ring
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left hτ 1)
    (show 0 ≤ b / δ by positivity))
  field_simp
  linarith

end RandomQSAT.Window
