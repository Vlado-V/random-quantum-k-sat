/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QVarianceTail

/-!
# A deterministic estimate for large ranks

For an arbitrary family of words of sufficiently large deficit the exponential
of the fiber deficit remains large on average, even after truncation.
-/

@[expose] public section

open QubitThreshold Finset
open scoped BigOperators

namespace RandomQSAT

variable {q n k : ℕ} {F : Finset (Word q (Fin n))}

/-- Explicit finite form of the large-rank estimate. -/
theorem avgMin_of_fiber_tail {L : ℝ} (hq : 0 < q) (hk : 2 ≤ k)
    (hkn : k ≤ n) (hF : F.Nonempty) (hL : 0 ≤ L)
    (hlog : Real.log q ≤ 6 * Real.log k)
    (hz : 5 * Real.log k ≤ deficitZ q n k F.card) :
    (1 / 250 - 1 / (k : ℝ)) * min L ((k : ℝ) ^ 3) ≤ avgMin F k L := by
  have hk₀ : (0 : ℝ) < k := by positivity
  refine (mul_le_mul_of_nonneg_right (Predictor.fiber_tail hq hk hkn hF hlog hz)
    (by positivity : 0 ≤ min L ((k : ℝ)^3))).trans ?_
  rw [avgMin, Predictor.fiberMean_expect, Predictor.fiberMean_expect, expect_mul]
  refine expect_le_expect fun T _ => ?_
  rw [expect_mul]
  refine expect_le_expect fun x _ => ?_
  split
  next h =>
    rw [one_mul]
    refine min_le_min le_rfl ?_
    have hlog₃ : Real.log ((k : ℝ)^3) ≤ fiberV F T.val x := by
      rw [Real.log_pow]
      simpa only [Nat.cast_ofNat] using h
    exact (Real.log_le_iff_le_exp (by positivity)).mp hlog₃
  next =>
    rw [zero_mul]
    exact le_min hL (Real.exp_pos _).le

/-- A uniform lower bound for the truncated exponential at large deficit. -/
theorem avgMin_large_rank {L : ℝ} (hq : 2 ≤ q) (hk : 100000 ≤ k)
    (hkn : k ≤ n) (hF : F.Nonempty) (hqL : (q : ℝ) < L) (hL : L ≤ (k : ℝ) ^ 6)
    (hz : 5 * Real.log k ≤ deficitZ q n k F.card) :
    (1 / 100000 : ℝ) * min L ((k : ℝ) ^ 3) ≤ avgMin F k L := by
  have hL₀ := (Nat.cast_nonneg (α := ℝ) q).trans hqL.le
  have hlog : Real.log q ≤ 6 * Real.log k := by
    have h := Real.log_le_log (by positivity) (hqL.le.trans hL)
    rw [Real.log_pow] at h
    simpa only [Nat.cast_ofNat] using h
  refine le_trans ?_ (avgMin_of_fiber_tail (by omega) (by omega) hkn hF hL₀ hlog hz)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100000)
    (by exact_mod_cast hk : (100000 : ℝ) ≤ k)
  linarith

end RandomQSAT
