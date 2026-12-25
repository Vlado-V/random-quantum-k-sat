/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowLimitsSize

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth rates of the conditional mask counts

On a large enough population the finite-population correction changes the
coefficient of the logarithm from `11/10` to at most `9/8`. The exponential
cost is then estimated separately at the two cutoffs.
-/

@[expose] public section
noncomputable section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT

variable {q n k p : ℕ} {L : ℝ}

namespace WindowSize

private theorem log_fraction (h : WindowSize k) (hn : k ≤ n) :
    (goalSize n k : ℝ) * k / ((n : ℝ) - cutoff k) ≤ 9 / 8 * Real.log k := by
  have hk := h.pos
  have hl := Real.log_natCast_nonneg k
  have hN : 0 < (n : ℝ) - cutoff k := sub_pos.mpr (by exact_mod_cast h.cutoff_lt hn)
  have hm : (goalSize n k : ℝ) * k ≤ reach k * n :=
    (le_div_iff₀ hk).mp (Nat.floor_le (by unfold reach; positivity))
  have hc : 100 * (cutoff k : ℝ) ≤ n := by exact_mod_cast h.small.trans hn
  rw [div_le_iff₀ hN]
  unfold reach at hm
  linarith [mul_le_mul_of_nonneg_right hc hl, mul_nonneg (Nat.cast_nonneg n) hl]

private theorem exp_eighth {x : ℝ} (hx : 0 ≤ x) :
    (x / 8 + 1) ^ 8 ≤ Real.exp x := by
  apply (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (x / 8)) 8).trans
  rw [← Real.exp_nat_mul]
  exact le_of_eq (congrArg Real.exp (by push_cast; ring))

theorem earlyK_le (h : WindowSize k) (hn : k ≤ n) :
    earlyK n k ≤ Real.exp (5 / 4 * Real.log k) := by
  have hk := h.pos
  have hl := h.log_large
  have h₁ : (k : ℝ) + 1 ≤ Real.exp (21 / 20 * Real.log k) := by
    have h₂ : 2 ≤ Real.exp (1 / 20 * Real.log k) := by
      linarith [Real.add_one_le_exp (1 / 20 * Real.log k)]
    rw [show 21 / 20 * Real.log k = 1 / 20 * Real.log k + Real.log k by ring,
      Real.exp_add, Real.exp_log hk]
    linarith [mul_le_mul_of_nonneg_right h₂ hk.le, show (2 : ℝ) ≤ k by exact_mod_cast h.large]
  have h₂ : (20 : ℝ) ^ earlyCut k ≤ Real.exp (earlyCut k * 4) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (exp_eighth (x := 4) (by norm_num))) _
  unfold earlyK
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  rw [mul_assoc (1 / 10 : ℝ), mul_div_assoc (1 / 10 : ℝ)]
  linarith [h.early_bound, h.log_fraction hn]

theorem lateK_le (h : WindowSize k) (hn : k ≤ n) :
    lateK n k ≤ Real.exp (19 / 10 * Real.log k) := by
  have h₂ : (2 : ℝ) ^ cutoff k ≤ Real.exp (cutoff k * (3 / 4)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (exp_eighth (x := 3 / 4) (by norm_num))) _
  unfold lateK
  apply (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [h.cutoff_bound, h.log_fraction hn, h.log_large]

end WindowSize

end RandomQSAT
end
