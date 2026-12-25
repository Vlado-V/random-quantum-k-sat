/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QRefreshDefs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential margins in the path estimate -/

@[expose] public section
noncomputable section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT

variable {q n k P : ℕ}

variable {L : ℝ}

theorem refreshCount_budget (hd : 0 < width k L) :
    10^6 * Real.log k ≤ (refreshCount k L : ℝ) * width k L ^ 2 :=
  (div_le_iff₀ (by positivity : 0 < width k L ^ 2)).mp (Nat.le_ceil _)

theorem refresh_budget (hk : 2 ≤ k) (hd : 0 < width k L) (hd' : width k L ≤ 1) (n : ℕ) :
    Real.exp (-(refreshCount k L : ℝ) * (n / (k : ℝ)) / 10) ≤
        Real.exp (-101 * n * Real.log k / k) ∧
    ∀ p : ℕ, 31 / 100 * (refreshCount k L : ℝ) ≤ p → 1 ≤ p ∧
      Real.exp (-(p : ℝ) * width k L ^ 2 * n / (3000 * k)) ≤
        Real.exp (-101 * n * Real.log k / k) := by
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog := Real.log_pos (show 1 < (k : ℝ) by exact_mod_cast (show 1 < k by omega))
  have h₀ := refreshCount_budget hd
  have h₁ := h₀.trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ hd.le hd'))
  constructor
  · rw [Real.exp_le_exp]
    field_simp
    linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n), mul_nonneg (Nat.cast_nonneg n)
      hlog.le]
  intro p hp
  have h₂ : 303000 * Real.log k ≤ p * width k L ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (width k L))]
  constructor
  · have hp₀ : 0 < (p : ℝ) := by
      have hh : 0 < (refreshCount k L : ℝ) := by linarith
      exact lt_of_lt_of_le (by positivity) hp
    exact Nat.cast_pos.mp hp₀
  · rw [Real.exp_le_exp]
    field_simp
    linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n)]

theorem refresh_double (hk : 2 ≤ k) (hn : k ≤ n) :
    Real.exp (-101 * n * Real.log k / k) + Real.exp (-101 * n * Real.log k / k) ≤
      Real.exp (-100 * n * Real.log k / k) := by
  have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ (k : ℝ) by linarith)
  have h : 2 ≤ Real.exp (n * Real.log k / k) := by
    refine hk₂.trans ((Real.exp_log hk₀).symm.le.trans ?_)
    rw [Real.exp_le_exp, le_div_iff₀ hk₀, mul_comm (Real.log k)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hlog
  rw [← two_mul]
  apply le_trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem tendsto_refresh_error (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => Real.exp (-50 * n * Real.log k / k)) atTop (𝓝 0) := by
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog := Real.log_pos (show 1 < (k : ℝ) by exact_mod_cast (show 1 < k by omega))
  have ht := Tendsto.const_mul_atTop_of_neg
    (show -50 * Real.log k / k < 0 by exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hlog) hk₀)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (Real.tendsto_exp_atBot.comp ht).congr fun n => ?_
  simp only [Function.comp_apply]
  congr 1
  ring

end RandomQSAT
end
