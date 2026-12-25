/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QUnsat
public import QubitThreshold.QSamplingFixed
public import QubitThreshold.QLimit

/-!
# The explicit satisfiability window

At the lower endpoint every choice of local rows admits a common
nonzero state. At the upper endpoint even the generic product model
has a zero kernel. Both statements hold for independent supports and
for uniformly sampled sets of distinct supports.
-/

@[expose] public section
open QubitThreshold Filter Topology
namespace RandomQSAT

/-- At the lower endpoint the two generic kernels are simultaneously
nonzero on the same support sample. -/
theorem sat_both {L : ℕ → ℝ} (h : Growth L) (s : Sampling) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Real.exp 1 * (q : ℝ)^2 ≤ L k →
      Tendsto (fun n => jointProb s q r k n (count n k (L k) (xi k - 2 * margin k (L k)))
        (fun g p => 0 < g ∧ 0 < p)) atTop (𝓝 1) := by
  filter_upwards [eventually_ge_atTop 3, h.eventually_sat_lower]
    with k hk hs q r hq hr he hL
  refine (jointProb_tendsto_iff hk s q r _ _ (fun _ g p => 0 < g ∧ 0 < p)).mpr ?_
  refine qprob_tendsto_mono ?_ (hs q r hq hr he hL)
  filter_upwards with n w hw
  exact ⟨hw, hw.trans_le (gDim_le_pDim q r (supports w))⟩

/-- The lower endpoint actually works for all choices of local rows on
the sampled supports. The first law samples independently and the second
samples uniformly among sets of the given cardinality. -/
theorem sat_all_rows {L : ℕ → ℝ} (h : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Real.exp 1 * (q : ℝ)^2 ≤ L k →
      (Tendsto (fun n => qprob (fun w :
          Fin (count n k (L k) (xi k - 2 * margin k (L k))) → Edge n k =>
        ∀ c : Fin (count n k (L k) (xi k - 2 * margin k (L k))) → Fin r → Vec q (Fin n),
          (∀ i a, LocalOn (supports w i) (c i a)) →
          ∃ ψ : Vec q (Fin n), ψ ≠ 0 ∧ ∀ i a, contraction (supports w i) (c i a) ψ = 0))
        atTop (𝓝 1)) ∧
      (Tendsto (fun n => qprob (fun S : {S : Finset (Edge n k) //
          S.card = count n k (L k) (xi k - 2 * margin k (L k))} =>
        ∀ c : S.1 → Fin r → Vec q (Fin n), (∀ i : S.1, ∀ a, LocalOn i.1.1 (c i a)) →
          ∃ ψ : Vec q (Fin n), ψ ≠ 0 ∧ ∀ i : S.1, ∀ a, contraction i.1.1 (c i a) ψ = 0))
        atTop (𝓝 1)) := by
  filter_upwards [eventually_ge_atTop 3, h.eventually_sat_lower]
    with k hk hs q r hq hr he hL
  have ha (s : Sampling) := (jointProb_tendsto_iff hk s q r (L k)
    (xi k - 2 * margin k (L k)) (fun _ g _ => 0 < g)).mpr (hs q r hq hr he hL)
  constructor
  · simpa only [jointProb, gDim_pos_iff_all_rows] using ha .independent
  · simpa only [jointProb, gDim_pos_iff_all_rows] using ha .distinct

/-- Above the transition both generic kernels vanish on the same supports.
This direction needs no extra bound relating the scale to the alphabet. -/
theorem unsat_both {L : ℕ → ℝ} (h : Growth L) (s : Sampling) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Tendsto (fun n => jointProb s q r k n
        (count n k (L k) (1 / Real.exp 1 + 8 * width k (L k)))
        (fun g p => g = 0 ∧ p = 0)) atTop (𝓝 1) := by
  filter_upwards [eventually_ge_atTop 3, h.eventually_unsat]
    with k hk hu q r hq hr he
  refine (jointProb_tendsto_iff hk s q r _ _ (fun _ g p => g = 0 ∧ p = 0)).mpr ?_
  refine qprob_tendsto_mono ?_ (hu q r hq hr he)
  filter_upwards with n w hw
  exact ⟨Nat.eq_zero_of_le_zero ((gDim_le_pDim q r (supports w)).trans_eq hw), hw⟩

end RandomQSAT
