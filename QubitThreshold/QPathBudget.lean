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

/-! # Rounding estimates for the refresh blocks -/

@[expose] public section
namespace RandomQSAT
variable {n k s P : ℕ} {L : ℝ}

private theorem path_log_lower (hk : 2 ≤ k) : 1 / 2 ≤ Real.log k := by
  have h : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, ← one_div] at hl
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h]

/-- Allow for the ceiling in the number of steps. -/
theorem refreshCount_upper (hk : 2 ≤ k) (hd : 0 < width k L) (hd' : width k L ≤ 1) :
    (refreshCount k L : ℝ) * width k L ^ 2 ≤ 2 * 10^6 * Real.log k := by
  have hl := path_log_lower hk
  have hl' : 0 < Real.log k := by linarith
  have hceil : (refreshCount k L : ℝ) ≤ 10^6 * Real.log k / width k L ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h := mul_le_mul_of_nonneg_right hceil (sq_nonneg (width k L))
  rw [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at h
  linarith [pow_le_one₀ hd.le hd' (n := 2)]

theorem refreshCount_pos (hk : 2 ≤ k) (hd : 0 < width k L) :
    0 < refreshCount k L := by
  have hl : 0 < Real.log k := by linarith [path_log_lower hk]
  exact Nat.ceil_pos.mpr (by positivity)

private theorem path_width_sq (hk : 2 ≤ k) (L : ℝ) :
    10^12 * Real.log k ≤ width k L ^ 2 * k := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 0 < Real.log k := by linarith [path_log_lower hk]
  have h : 10^6 * Real.sqrt (Real.log k / k) ≤ width k L := by
    unfold width
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  calc
    _ = (10^6 * Real.sqrt (Real.log k / k))^2 * k := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) hk'.le

/-- The required disjoint blocks fit in the ambient cube. -/
theorem refreshCount_fit (hk : 2 ≤ k) (hd : 0 < width k L) (hd' : width k L ≤ 1) (n : ℕ) :
    refreshCount k L * ⌊1000 * (n : ℝ) / k⌋₊ ≤ n := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsmall : (refreshCount k L : ℝ) * 1000 ≤ k := by
    refine (mul_le_mul_iff_right₀ (sq_pos_of_pos hd)).mp ?_
    linarith only [refreshCount_upper hk hd hd', path_width_sq hk L, path_log_lower hk]
  have hf := Nat.floor_le (by positivity : 0 ≤ 1000 * (n : ℝ) / k)
  have h : (refreshCount k L : ℝ) * ⌊1000 * (n : ℝ) / k⌋₊ ≤ n := by
    refine le_trans (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)) ?_
    rw [← mul_div_assoc, div_le_iff₀ hk', ← mul_assoc, mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)
  exact_mod_cast h

theorem refresh_block_large (hk : 2 ≤ k) (hn : k * k ≤ n) :
    k ≤ ⌊1000 * (n : ℝ) / k⌋₊ := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  apply Nat.le_floor
  rw [le_div_iff₀ hk']
  linarith only [show (k : ℝ) * k ≤ n by exact_mod_cast hn, Nat.cast_nonneg (α := ℝ) n]

/-- Scale the entropy deficit of one large block down to a block of size
`k`. The factor of 45 comes from the difference of exponential rates. -/
theorem refresh_cost_le (hk : 0 < k) (hs : 0 < s) (hp : 0 < P)
    (hs' : (s : ℝ) * k ≤ 1000 * n)
    (hp' : (P : ℝ) * width k L ^ 2 ≤ 2 * 10^6 * Real.log k)
    {X : ℝ} (h : 45 * n * Real.log k / k ≤ P * X) :
    width k L ^ 2 * k / 10^8 ≤ (k : ℝ) / s * X := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hp₀ : 0 < (P : ℝ) := Nat.cast_pos.mpr hp
  have hs₀ : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hlog := Real.log_natCast_nonneg k
  have h₁ := mul_le_mul_of_nonneg_right hp' (show 0 ≤ (s : ℝ) * k by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hs' hlog
  have h₃ := (div_le_iff₀ hk').mp h
  rw [mul_comm _ (k : ℝ), mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc]
  refine (mul_le_mul_iff_right₀ hk').mpr ?_
  rw [div_le_div_iff₀ (by positivity) hs₀]
  refine (mul_le_mul_iff_right₀ (mul_pos hp₀ hk')).mp ?_
  linarith only [h₁, h₂, h₃, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hlog]

end RandomQSAT
