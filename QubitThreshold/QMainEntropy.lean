/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWordProgress
public import QubitThreshold.QSamplingFixed
public import QubitThreshold.QLimit

/-!
# Joint entropy of the general and product models

A lower bound on the general dimension prevents either kernel from
vanishing. A bound in the opposite direction on the product dimension
then places both entropy deficits in the same interval. The support
sample is shared by the two row models throughout.
-/

@[expose] public section
open QubitThreshold Filter Topology
namespace RandomQSAT

private theorem entropy_interval {q k n g p : ℕ} {z ε : ℝ}
    (hq : 2 ≤ q) (hgp : g ≤ p)
    (hg : 0 < g ∧ (k : ℝ)^2 * Real.log ((q : ℝ)^n / g) / n ≤ z + ε)
    (hp : p = 0 ∨ z - ε ≤ (k : ℝ)^2 * Real.log ((q : ℝ)^n / p) / n) :
    0 < g ∧ 0 < p ∧
      |(k : ℝ)^2 * Real.log ((q : ℝ)^n / g) / n - z| ≤ ε ∧
      |(k : ℝ)^2 * Real.log ((q : ℝ)^n / p) / n - z| ≤ ε := by
  have hq' : 0 < q := by omega
  have hp' := hg.1.trans_le hgp
  have hlo := hp.resolve_left hp'.ne'
  have hlog : Real.log ((q : ℝ)^n / p) ≤ Real.log ((q : ℝ)^n / g) :=
    Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hg.1) (Nat.cast_le.mpr hgp))
  have horder := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog (sq_nonneg (k : ℝ))) (Nat.cast_nonneg n)
  refine ⟨hg.1, hp', abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hlo.trans horder]
  · linarith only [hg.2]
  · linarith only [hlo]
  · linarith only [horder.trans hg.2]

/-- The two deficits converge jointly to the same value for any admissible
sequence of scaled densities. The arity cutoff is uniform in the choice
of local dimension and rank at the stated scale. -/
theorem entropy_both {L X : ℕ → ℝ} {x ε : ℝ} (h : Growth L)
    (hx : x ∈ Set.Icc 0 (1 / Real.exp 1)) (hX : Tendsto X atTop (𝓝 x))
    (hm : ∀ᶠ k in atTop, X k ∈ Set.Icc 0 (xi k - 2 * margin k (L k)))
    (hε : 0 < ε) (s : Sampling) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Real.exp 1 * (q : ℝ)^2 ≤ L k →
      Tendsto (fun n => jointProb s q r k n (count n k (L k) (X k))
        (fun g p => 0 < g ∧ 0 < p ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / g) / n - entropyPhi x| ≤ ε ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / p) / n - entropyPhi x| ≤ ε)) atTop (𝓝 1) := by
  filter_upwards [eventually_ge_atTop 3, h.eventually_entropy_le hx hX hm hε,
    h.eventually_entropy_ge hx hX (sub_lt_self _ hε)] with k hk hupper hlower q r hq hr he hL
  refine (jointProb_tendsto_iff hk s q r (L k) (X k) _).mpr ?_
  refine qprob_tendsto_mono ?_ (qprob_tendsto_and
    (hupper q r hq hr he hL) (hlower q r hq hr he))
  filter_upwards with n w hw
  exact entropy_interval hq (gDim_le_pDim q r (supports w)) hw.1 hw.2

/-- At fixed local dimension and rank the full closed subcritical interval
is covered, including its right endpoint. -/
theorem entropy_fixed {q r : ℕ} {x ε : ℝ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hx : x ∈ Set.Icc 0 (1 / Real.exp 1)) (hε : 0 < ε) (s : Sampling) :
    ∀ᶠ k : ℕ in atTop,
      Tendsto (fun n => jointProb s q r k n (count n k (scale q r k) x)
        (fun g p => 0 < g ∧ 0 < p ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / g) / n - entropyPhi x| ≤ ε ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / p) / n - entropyPhi x| ≤ ε)) atTop (𝓝 1) := by
  have hm : ∀ᶠ k in atTop, x ∈ Set.Icc 0 (xi k - 2 * margin k (scale q r k)) :=
    (eventually_lower_scale hq hr).mono fun _ hk => ⟨hx.1, hx.2.trans hk⟩
  filter_upwards [entropy_both (growth_scale hq hr) hx (X := fun _ => x)
    tendsto_const_nhds hm hε s, eventually_scale_ge hq hr] with k h hL
  exact h q r hq hr rfl hL

/-- The entropy profile in the parameter `u` satisfying `x = u exp(-u)`. -/
theorem entropy_parametric {q r : ℕ} {u ε : ℝ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε) (s : Sampling) :
    ∀ᶠ k : ℕ in atTop,
      Tendsto (fun n => jointProb s q r k n (count n k (scale q r k) (u * Real.exp (-u)))
        (fun g p => 0 < g ∧ 0 < p ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / g) / n - (u - u^2 / 2)| ≤ ε ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / p) / n - (u - u^2 / 2)| ≤ ε)) atTop (𝓝 1) := by
  have hx : u * Real.exp (-u) ∈ Set.Icc 0 (1 / Real.exp 1) := EntropyTools.branch_maps hu
  have hz : entropyPhi (u * Real.exp (-u)) = u - u^2 / 2 := by
    rw [entropyPhi, ← entropyU_unique hu rfl]
  simpa only [hz] using entropy_fixed hq hr hx hε s

/-- At scaled density `1/e` both kernels are nonzero and the normalized
entropy deficit in each model converges to `1/2`. -/
theorem entropy_critical {q r : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hε : 0 < ε) (s : Sampling) :
    ∀ᶠ k : ℕ in atTop,
      Tendsto (fun n => jointProb s q r k n (count n k (scale q r k) (1 / Real.exp 1))
        (fun g p => 0 < g ∧ 0 < p ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / g) / n - 1 / 2| ≤ ε ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / p) / n - 1 / 2| ≤ ε)) atTop (𝓝 1) := by
  have hx : 1 / Real.exp 1 ∈ Set.Icc 0 (1 / Real.exp 1) := ⟨by positivity, le_rfl⟩
  simpa only [entropyPhi_critical] using entropy_fixed hq hr hx hε s

end RandomQSAT
