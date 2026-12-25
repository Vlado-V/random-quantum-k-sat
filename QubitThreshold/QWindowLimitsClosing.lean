/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowLimitsSize

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closing masks at logarithmic order

The mean count before the row probability is a ratio of three binomial
coefficients. A lower bound from falling factorials leaves the diagonal
exponential-series coefficient multiplied by `exp H`, where `H` is the
rounded logarithm of the clause size.
-/

@[expose] public section
noncomputable section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT

variable {q n k p : ℕ} {L : ℝ}

namespace WindowSize

private theorem closing_choose {m d : ℕ} (h : d ≤ n) (hn : 0 < n) :
    (((k + 1 - d : ℕ) : ℝ) * ((m + 1 - d : ℕ) : ℝ) / n)^d / d.factorial ≤
      (k.choose d : ℝ) * m.choose d / n.choose d := by
  have hn' : 0 < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  have hd : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc
    _ = ((((k + 1 - d : ℕ) : ℝ)^d / d.factorial) *
          (((m + 1 - d : ℕ) : ℝ)^d / d.factorial)) /
          ((n : ℝ)^d / d.factorial) := by
      rw [div_pow, mul_pow]
      field_simp
    _ ≤ _ := div_le_div₀ (by positivity)
      (mul_le_mul (Nat.pow_le_choose d k) (Nat.pow_le_choose d m) (by positivity) (by positivity))
      hn' (Nat.choose_le_pow_div d n)

private theorem closing_diagonal (h : WindowSize k) :
    (k : ℝ) ≤ (101 / 100 * (cutoff k : ℝ)) ^ cutoff k / (cutoff k).factorial := by
  have hk : (k : ℝ) ≤ Real.exp (cutoff k) :=
    (Real.log_le_iff_le_exp h.pos).mp (Nat.le_ceil _)
  apply hk.trans
  apply (le_mul_of_one_le_right (Real.exp_pos _).le h.diagonal).trans
  unfold blockWeight
  rw [← Real.exp_one_pow, ← mul_div_assoc, ← mul_pow]
  have he : Real.exp 1 * (cutoff k * (101 / 100 / Real.exp 1)) =
      101 / 100 * cutoff k := by field_simp
  rw [he]

private theorem closing_goal (h : WindowSize k) (hn : 1000 * k ≤ n) :
    105 / 100 * (cutoff k : ℝ) * n ≤
      k * ((goalSize n k + 1 - cutoff k : ℕ) : ℝ) := by
  have hk := h.pos
  have hm : reach k * n < ((goalSize n k : ℝ) + 1) * k :=
    (div_lt_iff₀ hk).mp (Nat.lt_floor_add_one _)
  have hround : (goalSize n k : ℝ) + 1 ≤
      ((goalSize n k + 1 - cutoff k : ℕ) : ℝ) + cutoff k := by
    exact_mod_cast (show goalSize n k + 1 ≤ goalSize n k + 1 - cutoff k + cutoff k by omega)
  have hreach : 107 / 100 * (cutoff k : ℝ) ≤ reach k := by
    unfold reach
    linarith [h.cutoff_bound, h.log_large]
  have hn' : 1000 * (k : ℝ) ≤ n := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right hround hk.le, mul_le_mul_of_nonneg_right hreach
    (Nat.cast_nonneg n), mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (cutoff k)),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (cutoff k)) hk.le]

/-- Conditional first moment for masks supported on an arbitrary set
of `goalSize n k` marked sites. -/
theorem closing (h : WindowSize k) (hn : 1000 * k ≤ n) :
    (k : ℝ) ≤ (k.choose (cutoff k) : ℝ) * (goalSize n k).choose (cutoff k) /
      n.choose (cutoff k) := by
  have hk := h.large
  have hkn : k ≤ n := by omega
  have hn₀ : 0 < n := by omega
  have hb : 99 / 100 * (k : ℝ) ≤ ((k + 1 - cutoff k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by have := h.cutoff_le; omega), Nat.cast_add_one]
    have hs : 100 * (cutoff k : ℝ) ≤ k := by exact_mod_cast h.small
    linarith
  refine h.closing_diagonal.trans (le_trans ?_ (closing_choose (h.cutoff_le.trans hkn) hn₀))
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  rw [le_div_iff₀ (by positivity : 0 < (n : ℝ))]
  linarith [h.closing_goal hn, mul_le_mul_of_nonneg_right hb
    (Nat.cast_nonneg (goalSize n k + 1 - cutoff k)),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (cutoff k)) (Nat.cast_nonneg n)]

end WindowSize

end RandomQSAT
end
