/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QInterpolateAt
public import QubitThreshold.QCompare
public import QubitThreshold.QLimitGrowth

import Mathlib.Tactic.Linarith

/-! # Interpolation at the upper transition window -/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
namespace RandomQSAT

/-- The three densities in the transition window give the slack required
by the single-clause comparison. -/
theorem EarlyComparison.interpolation {n k : ℕ} {L : ℝ}
    (HC : EarlyComparison n k L) (hk : 0 < k) (hn : k ≤ n) (hL : 0 < L)
    (hd : 0 < width k L) (hd' : width k L ≤ 1) :
    Interpolation n k L := by
  have hx : 1 / Real.exp 1 ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (by simp) |>.trans (by norm_num)
  intro q r p _ x I
  refine HC.interpolationAt (a := 1 / Real.exp 1 + 2 * width k L)
    (b := 1 / Real.exp 1 + 3 * width k L) (y := 1 / Real.exp 1 + 4 * width k L)
    (h := rounds k L) (m := goalSize n k) hk hn hL (by positivity)
    (by linarith) (by linarith) ?_ le_rfl (r := r) x I
  nlinarith [mul_nonneg hd.le (by linarith : 0 ≤ 5 - 1 / Real.exp 1 - 3 * width k L)]

/-- Joint early failure is controlled by independent completions uniformly
over the separated test lists, for large arity and then large site count. -/
theorem Growth.eventually_interpolation {L : ℕ → ℝ} (hL : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Interpolation n k (L k) := by
  filter_upwards [hL.eventually_earlyComparison, eventually_windowSize,
    hL.tendsto.eventually (eventually_gt_atTop 0),
    hL.tendsto_width.eventually_lt_const zero_lt_one] with k hcomp hk hpos hd
  filter_upwards [hcomp, eventually_ge_atTop k] with n hC hn
  exact hC.interpolation (lt_of_lt_of_le (by decide) hk.large)
    hn hpos (hk.width_pos _) hd.le

end RandomQSAT
end
