/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QCompareProduct
public import QubitThreshold.QDifferent
public import QubitThreshold.QSame
public import QubitThreshold.QLimitGrowth

import Mathlib.Tactic.Linarith

/-! # One-clause comparison for the first batch -/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace RandomQSAT

variable {k n : ℕ} {L : ℝ}

theorem WindowSize.earlyComparison (h : WindowSize k) (hn : 1000 * k ≤ n)
    (hL : (k : ℝ)^2 ≤ L) : EarlyComparison n k L := by
  intro q r p _ x π hq hr heq hp hx hπ hs
  subst L
  have hk : 0 < k := lt_of_lt_of_le (by decide) h.large
  have hkn : k ≤ n := by omega
  have hpos (i S) (hi : π i S ≠ 0) : 0 < π i S := ((hπ i).1 S).lt_of_ne hi.symm
  have hsame := same_row_bound (π := π) r hq hk hkn h.twice_le hx (by
    intro i S hi W hw
    have hh := (hs i S (hpos i S hi)).1 W hw
    exact ⟨hh.1, hh.2.2.trans (earlyCut_le_cutoff k)⟩)
  have hdiff := different_early hq hr hk h hn hL hp x π hπ (by
    intro i S hi
    obtain ⟨hw, M, hm, him⟩ := hs i S (hpos i S hi)
    exact ⟨M, hm, fun W hW => ⟨(hw W hW).2.2, him W hW⟩⟩)
  have hcmp := Compare.expect_bound hkn
    (fun B i => Compare.sqrt_factor (hπ i) B (x i)) hsame hdiff
  apply hcmp.trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right (by linarith [h.width_pos (scale q r k)])
    (Compare.lin_sum_nonneg k r x π hπ)

theorem Growth.eventually_earlyComparison {L : ℕ → ℝ} (h : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, EarlyComparison n k (L k) := by
  filter_upwards [eventually_windowSize, h.eventually_sq] with k hk hL
  filter_upwards [eventually_ge_atTop (1000*k)] with n hn using hk.earlyComparison hn hL

end RandomQSAT
end
