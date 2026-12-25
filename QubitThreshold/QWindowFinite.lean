/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowEarly
public import QubitThreshold.QWindowClosing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-batch survival estimate

The closing estimate has the stronger exponent. We reserve a third of the
single-sublist rate for the union over sublists and the interpolation loss.
-/

@[expose] public section
open QubitThreshold Finset Filter
namespace RandomQSAT.Window

variable {n k q r p : ℕ} {L δ C : ℝ}

theorem eventually_overhead (hk : 0 < k) (hd : 0 < width k L) :
    ∀ᶠ n : ℕ in atTop, overhead k L ≤ width k L ^ 2 * n / (6000 * k) := by
  have ht := Tendsto.const_mul_atTop (pow_pos hd 2)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (overhead k L * (6000 * k)))]
    with n hn
  exact (le_div_iff₀ (by positivity)).mpr hn

private lemma absorb (hk : 0 < k) (hp : 1 ≤ p) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : C ≤ δ ^ 2 * n / (6000 * k)) :
    C * Real.exp (-(p : ℝ) * δ ^ 2 * n / (2000 * k)) +
        Real.exp (-(p : ℝ) * δ * n / (50 * k)) ≤
      Real.exp (-(p : ℝ) * δ ^ 2 * n / (3000 * k)) := by
  have hδ : δ ^ 2 ≤ 40 * δ := by nlinarith
  have htail : -(p : ℝ) * δ * n / (50 * k) ≤ -(p : ℝ) * δ ^ 2 * n / (2000 * k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hδ (show 0 ≤ (p : ℝ) * n * k by positivity)]
  have hc' : C ≤ p * δ ^ 2 * n / (6000 * k) := by
    refine hc.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hp)
  calc
    _ ≤ (C + 1) * Real.exp (-(p : ℝ) * δ ^ 2 * n / (2000 * k)) := by
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (Real.exp_le_exp.mpr htail)
    _ ≤ Real.exp (p * δ ^ 2 * n / (6000 * k)) *
        Real.exp (-(p : ℝ) * δ ^ 2 * n / (2000 * k)) :=
      mul_le_mul_of_nonneg_right
        ((add_le_add hc' le_rfl).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- A finite, uniform survival bound for all admissible lists. -/
theorem many [NeZero q] (hk : 0 < k) (hkn : k ≤ n)
    (hL : 0 < L) (hd : 0 < width k L) (hd' : width k L ≤ 1)
    (hn : (k : ℝ)^2 ≤ width k L * L * n)
    (hc : overhead k L ≤ width k L ^ 2 * n / (6000 * k))
    (hi : Interpolation n k L) (hs : SingleBound n k L) (hcomp : ClosingComparison n k L)
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hscale : L = scale q r k) :
    WindowMany k L (WindowGood (n := n) (k := k) (q := q) (r := r)
      (m := count n k L (1 / Real.exp 1 + 6 * width k L)) L) windowResidual := by
  intro p hp hp' x hx
  refine (qprob_joint_le hk hkn hL hd hn hcomp hq hr hscale hp hp' hx).trans ?_
  exact (add_le_add (qprob_not_enough hk (hk.trans_le hkn) hL hd hi hs hq hr hscale hp' hx)
    le_rfl).trans (absorb hk hp hd hd' hc)

end RandomQSAT.Window
