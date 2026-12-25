/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSingleLimitsArrival
public import QubitThreshold.QLimitGrowth

/-! # The single-word growth estimates throughout the transition window -/

@[expose] public section
open Finset Filter Topology
namespace RandomQSAT

/-- A single lower bound on the number of sites is enough for all rounds. -/
theorem eventually_size_min (k : ℕ) {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 < v) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      min (j * ρ) v = 0 ∨ (k : ℝ)^2 ≤ min (j * ρ) v * n := by
  have hm := lt_min hρ hv
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((k : ℝ)^2 / min ρ v))] with n hn
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · left
    simp [min_eq_left hv.le]
  right
  have h₁ : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have h₂ : ρ ≤ j * ρ := le_mul_of_one_le_left hρ.le h₁
  exact ((div_le_iff₀' hm).mp hn).trans
    (mul_le_mul_of_nonneg_right (min_le_min h₂ le_rfl) (Nat.cast_nonneg _))

/-- At depths up to three, keep a gap of half an increment. At greater
depths the number of marks in expectation is at least twice the target
at the start of the round. -/
theorem Growth.waveMean_lower {L : ℕ → ℝ} (h : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ j < rounds k (L k),
      ∀ U : Finset (Fin n), (1 - 8000 * (cutoff k : ℝ)^2 / k) * n ≤ (U.card : ℝ) →
        (waveDepth k (L k) j ≤ 3 →
          (waveDepth k (L k) j + 3 * width k (L k) / 2) * n / k ≤
            (U.card : ℝ) * (1 - Real.exp (-waveMean n k (L k) j))) ∧
        (3 ≤ waveDepth k (L k) j →
          2 * waveDepth k (L k) j * n / k ≤
            (U.card : ℝ) * (1 - Real.exp (-waveMean n k (L k) j))) := by
  filter_upwards [eventually_windowSize, h.earlyCut_exp,
    h.tendsto_width.eventually_le_const (by norm_num : (0 : ℝ) < 1/2)]
    with k hk hsum hw
  have hd := hk.width_pos (L k)
  have hr : 0 < reach k := by rw [reach]; linarith only [hk.log_large]
  filter_upwards [eventually_ge_atTop k, eventually_size_min k hd hr] with n hn hs
  intro j _ U hU
  have hu := waveDepth_nonneg k hd j
  have hbase : waveDepth k (L k) j ≤ 1 / Real.exp 1 * Real.exp (waveDepth k (L k) j) := by
    have he := Real.add_one_le_exp (waveDepth k (L k) j - 1)
    rw [sub_add_cancel, Real.exp_sub] at he
    simpa only [div_mul_eq_mul_div, one_mul] using he
  constructor
  · intro hu'
    exact hk.singleMeanAt_small hn (le_refl (width k (L k))) hw hu hu' (hs j)
      (by positivity) ((div_le_one (Real.exp_pos _)).mpr (Real.one_le_exp zero_le_one))
      hbase le_rfl (hsum _ hu hu') hU
  · intro hu'
    exact hk.singleMeanAt_large hn hw hu' (min_le_right _ _) (hs j)
      (le_add_of_nonneg_right (by positivity)) hU

end RandomQSAT
