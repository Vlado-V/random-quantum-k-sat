/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSubMarkBase
public import QubitThreshold.QCompareEarly
public import QubitThreshold.QInterpolateAt
public import QubitThreshold.QSingleSub

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exponential lower tails for the number of marked sites -/

@[expose] public section

open QubitThreshold Filter Topology Finset
namespace RandomQSAT

/-- A fixed word has at least `⌊v n / k⌋` marked sites except with exponentially
small probability when `v` is strictly below the subcritical branch. -/
theorem Growth.eventually_subMark {L : ℕ → ℝ} (hL : Growth L) {y v : ℝ}
    (hy : y ∈ Set.Ioc 0 (1 / Real.exp 1)) (hv : v ∈ Set.Ioo 0 (entropyU y)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ {q r : ℕ} [NeZero q], 2 ≤ q → 1 ≤ r → L k = scale q r k →
      ∀ x : Word q (Fin n), qprob (fun w : Fin (count n k (L k) y) → Clause n k q r =>
        certFail (earlyRules w x univ) (rounds k (L k)) ⌊v * n / k⌋₊) ≤
        Real.exp (-(c * n / k)) := by
  obtain ⟨hv₁, a, b, ha, hab, hby⟩ := subMark_densities hy hv
  have ha₀ := (mul_pos hv.1 (Real.exp_pos (-v))).trans ha
  have hb₀ := ha₀.trans hab
  obtain ⟨c, hc, hs⟩ := hL.eventually_subSingle hv.1 hv₁ ha
  refine ⟨c / 4, by positivity, ?_⟩
  have hlim : Tendsto (fun k => b * (1 / 2 - width k (L k) / 10)) atTop (𝓝 (b / 2)) := by
    simpa only [zero_div, sub_zero, ← mul_div_assoc, mul_one] using
      ((hL.tendsto_width.div_const 10).const_sub (1 / 2 : ℝ)).const_mul b
  have hab₂ : a / 2 < b / 2 := by linarith
  filter_upwards [eventually_windowSize, hL.tendsto.eventually (eventually_gt_atTop 0),
      hlim.eventually (le_mem_nhds hab₂), hs, hL.eventually_earlyComparison]
    with k hk hL₀ hgap hsingle hcompare
  have hk₀ : 0 < k := (by decide : 0 < 2).trans_le hk.large
  have hreach : v ≤ reach k := by unfold reach; linarith [hk.log_large]
  filter_upwards [eventually_ge_atTop k, hsingle, hcompare,
      eventually_subMark_gap hk₀ hc hb₀ hby] with n hn hs' hC hg
  have hm : ⌊v * n / k⌋₊ ≤ goalSize n k :=
    Nat.floor_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hreach
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hi : InterpolationAt n k (L k) a b y (rounds k (L k)) ⌊v * n / k⌋₊ :=
    hC.interpolationAt (h := rounds k (L k)) hk₀ hn hL₀ ha₀ hab hby hgap hm
  intro q r _ hq hr he x
  exact hi.subMark hk₀ (hk₀.trans_le hn) hL₀ hb₀ hby
    (refreshCount_pos hk.large (hk.width_pos _)) hg hs' hq hr he x

/-- The same estimate holds at every later sample size. -/
theorem Growth.eventually_subMark_le {L : ℕ → ℝ} (hL : Growth L) {y v : ℝ}
    (hy : y ∈ Set.Ioc 0 (1 / Real.exp 1)) (hv : v ∈ Set.Ioo 0 (entropyU y)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ {q r : ℕ} [NeZero q], 2 ≤ q → 1 ≤ r → L k = scale q r k →
      ∀ x : Word q (Fin n), ∀ m : ℕ, count n k (L k) y ≤ m →
      qprob (fun w : Fin m → Clause n k q r =>
        certFail (earlyRules w x univ) (rounds k (L k)) ⌊v * n / k⌋₊) ≤
        Real.exp (-(c * n / k)) := by
  obtain ⟨c, hc, h⟩ := hL.eventually_subMark hy hv
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with k hk
  filter_upwards [hk, eventually_ge_atTop k] with n hmark hn
  intro q r _ hq hr he x m hm
  exact (qprob_certFail_antitone hn r _ _ x univ hm).trans (hmark hq hr he x)

end RandomQSAT
