/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowLimitsMoment
public import QubitThreshold.QWindowLimitsClosing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison errors for the early and closing clauses

The second term of the width limits the number of simultaneous test words
relative to the scale. It offsets the cost of the conditional mask counts
in both batches.
-/

@[expose] public section
noncomputable section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT

variable {q n k p : ℕ} {L : ℝ}

namespace WindowSize

theorem count_ratio (h : WindowSize k) (hL : (k : ℝ)^2 ≤ L) :
    ((refreshCount k L : ℝ) + 1) / L ≤ 3 / (k : ℝ)^2 := by
  have hk := h.pos
  have hd := h.width_pos L
  have hl := Real.log_natCast_nonneg k
  have hL₀ := lt_of_lt_of_le (by positivity : 0 < (k : ℝ)^2) hL
  have h₁ : 10^6 * (k * Real.sqrt (Real.log k / L)) ≤ width k L := by
    unfold width
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ 2) hL₀.le
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc, mul_assoc _ (_ / L),
    div_mul_cancel₀ _ hL₀.ne'] at h₂
  have h₃ : 10^6 * Real.log k / width k L ^ 2 ≤ L / (k : ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_nonneg (sq_nonneg (k : ℝ)) hl]
  have h₄ : (refreshCount k L : ℝ) ≤ 10^6 * Real.log k / width k L ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h₅ : 1 ≤ L / (k : ℝ)^2 := (one_le_div (by positivity)).mpr hL
  rw [div_le_iff₀ hL₀, div_mul_eq_mul_div, mul_div_assoc]
  linarith

private theorem loss_rate (h : WindowSize k) (hL : (k : ℝ)^2 ≤ L)
    {K a : ℝ} (hK : 0 ≤ K) (hb : K ≤ Real.exp (a * Real.log k)) :
    ((refreshCount k L : ℝ) + 1) * K / L ≤ 3 * Real.exp ((a - 2) * Real.log k) := by
  rw [← div_mul_eq_mul_div]
  apply (mul_le_mul (h.count_ratio hL) hb hK (by positivity)).trans
  rw [sub_mul, Real.exp_sub, two_mul, Real.exp_add, Real.exp_log h.pos]
  exact le_of_eq (by ring)

private theorem width_lower (h : WindowSize k) (L : ℝ) :
    10^6 * Real.exp (-(1 / 2) * Real.log k) ≤ width k L := by
  have hk := h.pos
  have hl := h.log_large
  unfold width
  refine mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg ?_ (by positivity)) (by positivity)
  apply Real.le_sqrt_of_sq_le
  rw [sq, ← Real.exp_add, show -(1 / 2) * Real.log k + -(1 / 2) * Real.log k =
    -Real.log k by ring, Real.exp_neg, Real.exp_log hk, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith) hk.le

/-- The cost of distinct rows fits inside the early comparison slack. -/
theorem early_loss (h : WindowSize k) (hn : 1000 * k ≤ n) (hL : (k : ℝ)^2 ≤ L) :
    ((refreshCount k L : ℝ) + 1) * earlyK n k / L ≤ width k L / 100 := by
  apply (h.loss_rate hL (by unfold earlyK; positivity) (h.earlyK_le (by omega : k ≤ n))).trans
  have he : Real.exp ((5 / 4 - 2) * Real.log k) ≤ Real.exp (-(1 / 2) * Real.log k) :=
    Real.exp_le_exp.mpr (by linarith [h.log_large])
  linarith [h.width_lower L, Real.exp_pos (-(1 / 2) * Real.log k)]

/-- The cost of distinct rows in closing clauses is uniformly small. -/
theorem late_loss (h : WindowSize k) (hn : 1000 * k ≤ n) (hL : (k : ℝ)^2 ≤ L) :
    ((refreshCount k L : ℝ) + 1) * lateK n k / L ≤ 1 / 100 := by
  apply (h.loss_rate hL (by unfold lateK; positivity) (h.lateK_le (by omega : k ≤ n))).trans
  have he : 300 ≤ Real.exp (1 / 10 * Real.log k) := by
    calc
      (300 : ℝ) ≤ (1 + 1 : ℝ)^10 := by norm_num
      _ ≤ (Real.exp 1)^10 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
      _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; linarith [h.log_large]
  rw [show (19 / 10 - 2) * Real.log k = -(1 / 10 * Real.log k) by ring,
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

end WindowSize

end RandomQSAT
end
