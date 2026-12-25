/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowFinite
public import QubitThreshold.QPath
public import QubitThreshold.QWindowLimitsSize
public import QubitThreshold.QLimitGrowth

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the joint estimate to an entropy deficit

First fix the arity. As the number of sites grows, the common support event
has probability tending to one. The path argument converts the joint estimate
on that event into a simultaneous entropy bound for all large subfamilies
of surviving words.
-/

@[expose] public section
open QubitThreshold Finset Filter Topology
namespace RandomQSAT

variable {L : ℕ → ℝ}

theorem Growth.eventually_windowMany_of (hg : Growth L)
    (hi : ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Interpolation n k (L k))
    (hs : ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Window.SingleBound n k (L k))
    (hc : ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ClosingComparison n k (L k)) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ {q r : ℕ} [NeZero q], 2 ≤ q → 1 ≤ r → L k = scale q r k →
        WindowMany k (L k) (WindowGood (n := n) (k := k) (q := q) (r := r)
          (m := count n k (L k) (1 / Real.exp 1 + 6 * width k (L k))) (L k)) windowResidual := by
  filter_upwards [hi, hs, hc, eventually_windowSize,
    hg.tendsto.eventually (eventually_gt_atTop 0),
    hg.tendsto_width.eventually (ge_mem_nhds zero_lt_one)] with k hi' hs' hc' hk hL hd'
  have hk₀ : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk.large
  have hd := hk.width_pos (L k)
  filter_upwards [hi', hs', hc', eventually_ge_atTop k,
    eventually_closing_batch_size k hd hL, Window.eventually_overhead hk₀ hd]
    with n he hu hcomp hkn hn hcost
  intro q r _ hq hr hscale
  exact Window.many hk₀ hkn hL hd hd' hn hcost he hu hcomp hq hr hscale

theorem Growth.windowGood_whp (_hg : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ (q r : ℕ) [NeZero q], Tendsto
      (fun n => qprob (WindowGood (n := n) (k := k) (q := q) (r := r)
        (m := count n k (L k) (1 / Real.exp 1 + 6 * width k (L k))) (L k))) atTop (𝓝 1) := by
  filter_upwards [eventually_windowSize] with k hk
  intro q r _
  exact qprob_few_badRoots_window (q := q) (by have := hk.large; omega : 1 ≤ k)
    ((k + 1) ^ (rounds k (L k) + 1)) r (L k) (hk.width_pos _)

private theorem path_error_tendsto {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => Real.exp (-50 * n * Real.log k / k)) atTop (𝓝 0) := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hlog := Real.log_pos hk'
  have hpos : 0 < 50 * Real.log k / k := by positivity
  have ht := Tendsto.const_mul_atTop hpos (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).congr fun n => ?_
  simp only [Function.comp_apply]
  congr 1
  ring

theorem Growth.windowEntropy_whp_of (hg : Growth L)
    (hm : ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ {q r : ℕ} [NeZero q], 2 ≤ q → 1 ≤ r → L k = scale q r k →
        WindowMany k (L k) (WindowGood (n := n) (k := k) (q := q) (r := r)
          (m := count n k (L k) (1 / Real.exp 1 + 6 * width k (L k))) (L k)) windowResidual) :
    ∀ᶠ k : ℕ in atTop, ∀ (q r : ℕ) [NeZero q], 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Tendsto (fun n => qprob (fun w : Fin (count n k (L k) (1 / Real.exp 1 + 6 * width k (L k)))
          → Clause n k q r =>
        WindowEntropy (residualWords (fun j => (w j).1.val) (fun j => (w j).2)) k (L k)))
        atTop (𝓝 1) := by
  filter_upwards [hm, hg.windowGood_whp, eventually_windowSize,
    hg.tendsto_width.eventually (ge_mem_nhds zero_lt_one)] with k hm' hg' hk hd'
  intro q r _ hq hr hscale
  have ht := (hg' q r).sub (path_error_tendsto hk.large)
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => qprob_le_one _)
  filter_upwards [hm', eventually_ge_atTop (k * k)] with n hmany hn
  exact (windowEntropy_whp hq hk.large hn (hk.width_pos _) hd' _ _ (hmany hq hr hscale)).trans
    (qprob_mono fun _ h => h.2)

end RandomQSAT
