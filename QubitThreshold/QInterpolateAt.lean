/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QInterpolateBatch

/-!
# Comparison at three arbitrary densities

The independent process uses density `a`. The physical trial budget is
computed at `b`, and the history has length rounded up at `y`. Only the
displayed slack in the one-clause coefficient is required.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
namespace RandomQSAT

open Interpolation

/-- The interpolation inequality for any common height and any target
at most the maximal admissible size. -/
theorem EarlyComparison.interpolationAt {n k h m : ℕ} {L a b y : ℝ}
    (HC : EarlyComparison n k L) (hk : 0 < k) (hn : k ≤ n) (hL : 0 < L)
    (ha : 0 < a) (hb : a < b) (hy : b < y)
    (hc : a / 2 ≤ b * (1 / 2 - width k L / 10)) (hm : m ≤ goalSize n k) :
    InterpolationAt n k L a b y h m := by
  intro q r p _ x I hq hr hscale hp hx
  let M := count n k L y
  let τ := b * L * n / (k : ℝ)^2
  let T := a * n / (k : ℝ)^2
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hk.trans_le hn
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hb' := ha.trans hb
  have hT : 0 ≤ T := by unfold T; positivity
  have hτ : 0 < τ := by unfold τ; positivity
  have hM : τ < (M : ℝ) := by
    refine lt_of_lt_of_le ?_ (Nat.le_ceil (y * L * n / (k : ℝ)^2))
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right hy hL) hnr) (sq_pos_of_pos hkr)
  have hbudget : T * L / 2 ≤ τ * -(-1 / 2 + width k L / 10) := by
    have he := mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ L * n / (k : ℝ)^2)
    unfold T τ
    convert he using 1 <;> ring
  let _ : Nonempty (Edge n k) := edge_nonempty hn
  have hchain := chain_comparison_expect (profile k r h m x I T) hτ hM
    (profile_nonneg x I) (profile_snoc_le x I)
    (fun j w => (profile_continuous x I j w).continuousOn)
    (profile_step x I HC hn hL hT hτ.le hbudget hm hq hr hscale hp hx)
  rw [profile_one, profile_zero x I hT] at hchain
  exact hchain

end RandomQSAT
end
