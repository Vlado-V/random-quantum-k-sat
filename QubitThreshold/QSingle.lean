/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSingleAt
public import QubitThreshold.QSingleLimits
public import QubitThreshold.QWindowLimitsSize
public import QubitThreshold.QLimitGrowth

/-! # A single eligible word reaches the logarithmic target -/

@[expose] public section
open QubitThreshold Finset Filter Topology
namespace RandomQSAT

/-- Uniform probability of failing to find the required number of
certificates in the independent comparison process for one word. -/
theorem Growth.eventually_single {L : ℕ → ℝ} (h : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ U : Finset (Fin n),
      (1 - 8000 * (cutoff k : ℝ)^2 / k) * n ≤ (U.card : ℝ) →
      mass (bits (maskRate k U) ((1 / Real.exp 1 + 2 * width k (L k)) * n / (k : ℝ)^2))
        (fun S => certFail (absRules S) (rounds k (L k)) (goalSize n k)) ≤
        Real.exp (-(width k (L k)^2 * n / (500 * k))) := by
  filter_upwards [eventually_windowSize, h.waveMean_lower, h.tendsto_width.eventually
    (ge_mem_nhds zero_lt_one)] with k hk hw hd'
  have hd := hk.width_pos (L k)
  have hk' : 0 < k := lt_of_lt_of_le (by decide) hk.large
  filter_upwards [hw, eventually_shortfall_rounds hk' hd] with n hn herr
  intro U hU
  exact (Single.window U hd hd' (fun j hj => hn j hj U hU)).trans herr

end RandomQSAT
