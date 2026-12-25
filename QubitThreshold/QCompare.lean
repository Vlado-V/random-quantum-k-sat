/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QCompareEarly
public import QubitThreshold.QCompareClosing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Final one-clause estimates for the two batches -/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace RandomQSAT

open Compare

theorem WindowSize.closingComparison {n k : ℕ} {L : ℝ} (h : WindowSize k)
    (hn : 1000 * k ≤ n) (hL : (k : ℝ)^2 ≤ L) : ClosingComparison n k L := by
  intro q r p _ x A s hq hr heq hp hx hs
  subst L
  have hk : 0 < k := lt_of_lt_of_le (by decide) h.large
  have hkn : k ≤ n := by omega
  have hπ := closing_isLaw k A s
  have hsame := same_row_bound (π := closingLaw k A s) r hq hk hkn h.twice_le hx
    (fun i S hS => (closing_support hs i S hS).1)
  have hdiff := different_late hq hr hk h hn hL hp x (closingLaw k A s) hπ
    (fun i S hS => (closing_support hs i S hS).2)
  have hcmp := expect_bound hkn
    (fun B i => linear_factor (hπ i) B (x i)) hsame hdiff
  rw [closing_expect hkn x A s] at hcmp
  have he := closing_linear h hn hq hr hs
  have hm := lin_sum_nonneg k r x (closingLaw k A s) hπ
  rw [mul_comm 2, ← div_div]
  linarith only [hcmp, he, hm]

theorem Growth.eventually_closingComparison {L : ℕ → ℝ} (h : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ClosingComparison n k (L k) := by
  filter_upwards [eventually_windowSize, h.eventually_sq] with k hk hL
  filter_upwards [eventually_ge_atTop (1000*k)] with n hn using hk.closingComparison hn hL

end RandomQSAT
end
