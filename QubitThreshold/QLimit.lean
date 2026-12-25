/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QLimitCost
public import QubitThreshold.QLimitFixed
public import QubitThreshold.QBoundary
public import QubitThreshold.QMark
public import QubitThreshold.QProbTendsto
public import QubitThreshold.QDim

/-!
# The satisfiable interval and upper bound on the entropy deficit

A single marked set works for every choice of rows on the sampled supports.
Its dimension estimate is uniform in the local dimension and rank, expressed
through their common scale.
-/

@[expose] public section

open QubitThreshold Filter Topology Module
namespace RandomQSAT

variable {L : ℕ → ℝ}

/-- High probability relative to the supports, uniformly in the admissible
density parameter in the sense that the arity cutoff is independent of it. -/
theorem Growth.eventually_envelope (h : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Real.exp 1 * (q : ℝ)^2 ≤ L k → ∀ x ∈ Set.Icc 0 (xi k - 2 * margin k (L k)),
      Tendsto (fun n : ℕ => qprob (fun w : Fin (count n k (L k) x) → Edge n k =>
        0 < gDim q r (supports w) ∧
        (k : ℝ)^2 * Real.log ((q : ℝ)^n / gDim q r (supports w)) / n ≤
          LowerCost.envelope k (L k) x)) atTop (𝓝 1) := by
  filter_upwards [eventually_ge_atTop 4, h.eventually_sq, tendsto_marked h] with k hk hs hm
  intro q r hq hr hL hqL x hx
  have hk' : 2 ≤ k := by omega
  refine qprob_tendsto_mono ?_ (hm x (subcritical_mem hk' hx))
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro w hw
  obtain ⟨hpos, hbound⟩ := gDim_lower_sample hk hq hr hL hs hqL hx w hw
  exact ⟨hpos, LowerCost.scaled_le hk' hn hq hqL hx hbound⟩

/-- Satisfiability throughout the lower interval. -/
theorem Growth.eventually_sat (h : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Real.exp 1 * (q : ℝ)^2 ≤ L k → ∀ x ∈ Set.Icc 0 (xi k - 2 * margin k (L k)),
      Tendsto (fun n : ℕ => qprob (fun w : Fin (count n k (L k) x) → Edge n k =>
        0 < gDim q r (supports w))) atTop (𝓝 1) := by
  filter_upwards [h.eventually_envelope] with k henv
  intro q r hq hr hL hqL x hx
  exact qprob_tendsto_mono (Eventually.of_forall fun _ _ hw => hw.1)
    (henv q r hq hr hL hqL x hx)

/-- Positivity of the minimum dimension is exactly simultaneous
satisfiability for every system of local rows on the given supports. -/
theorem gDim_pos_iff_all_rows {V I : Type} [Fintype V] [DecidableEq V]
    {q r : ℕ} {e : I → Finset V} :
    0 < gDim q r e ↔
      ∀ c : I → Fin r → Vec q V, (∀ i a, LocalOn (e i) (c i a)) →
        ∃ ψ : Vec q V, ψ ≠ 0 ∧ ∀ i a, contraction (e i) (c i a) ψ = 0 := by
  constructor
  · intro h c hc
    obtain ⟨ψ, hψ⟩ := finrank_pos_iff_exists_ne_zero.mp (h.trans_le (gDim_le e c hc))
    exact ⟨ψ, fun he => hψ (Subtype.ext he), mem_solution.mp ψ.property⟩
  intro h
  obtain ⟨c, hc, he⟩ := exists_gDim q r e
  obtain ⟨ψ, hψ, hker⟩ := h c hc
  rw [← he]
  exact finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨ψ, mem_solution.mpr hker⟩, fun hz => hψ (congrArg Subtype.val hz)⟩

/-- The sampled supports admit a nonzero satisfying state for every
choice of local rows, even when the rows depend on those supports. -/
theorem Growth.eventually_sat_arbitrary (h : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Real.exp 1 * (q : ℝ)^2 ≤ L k → ∀ x ∈ Set.Icc 0 (xi k - 2 * margin k (L k)),
      Tendsto (fun n : ℕ => qprob (fun w : Fin (count n k (L k) x) → Edge n k =>
        ∀ c : Fin (count n k (L k) x) → Fin r → Vec q (Fin n),
          (∀ i a, LocalOn (supports w i) (c i a)) →
          ∃ ψ : Vec q (Fin n), ψ ≠ 0 ∧ ∀ i a, contraction (supports w i) (c i a) ψ = 0))
            atTop (𝓝 1) := by
  filter_upwards [h.eventually_sat] with k hs
  intro q r hq hr hL hqL x hx
  refine qprob_tendsto_mono ?_ (hs q r hq hr hL hqL x hx)
  exact Eventually.of_forall fun _ _ hw => gDim_pos_iff_all_rows.mp hw

/-- In particular the lower endpoint itself is included. -/
theorem Growth.eventually_sat_lower (h : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Real.exp 1 * (q : ℝ)^2 ≤ L k →
      Tendsto (fun n : ℕ => qprob (fun w :
        Fin (count n k (L k) (xi k - 2 * margin k (L k))) → Edge n k =>
        0 < gDim q r (supports w))) atTop (𝓝 1) := by
  have hpos := h.tendsto_lower.eventually (lt_mem_nhds (by positivity : 0 < 1 / Real.exp 1))
  filter_upwards [h.eventually_sat, hpos] with k hs hk
  intro q r hq hr hL hqL
  exact hs q r hq hr hL hqL _ ⟨le_of_lt hk, le_rfl⟩

/-- The entropy bound allows the density to approach its critical value
from either side within the finite-arity admissible interval. -/
theorem Growth.eventually_entropy_le (h : Growth L) {X : ℕ → ℝ} {x ε : ℝ}
    (hx : x ∈ Set.Icc 0 (1 / Real.exp 1)) (hX : Tendsto X atTop (𝓝 x))
    (hm : ∀ᶠ k : ℕ in atTop, X k ∈ Set.Icc 0 (xi k - 2 * margin k (L k))) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Real.exp 1 * (q : ℝ)^2 ≤ L k →
      Tendsto (fun n : ℕ => qprob (fun w : Fin (count n k (L k) (X k)) → Edge n k =>
        0 < gDim q r (supports w) ∧
        (k : ℝ)^2 * Real.log ((q : ℝ)^n / gDim q r (supports w)) / n ≤ entropyPhi x + ε))
          atTop (𝓝 1) := by
  have hb := (h.tendsto_envelope hx hX hm).eventually_lt_const (lt_add_of_pos_right _ hε)
  filter_upwards [h.eventually_envelope, hm, hb] with k henv hmem hbound
  intro q r hq hr hL hqL
  refine qprob_tendsto_mono ?_ (henv q r hq hr hL hqL (X k) hmem)
  exact Eventually.of_forall fun _ _ hw => ⟨hw.1, hw.2.trans hbound.le⟩

/-- The upper bound for the deficit holds simultaneously for all choices
of local rows on the sampled supports. -/
theorem Growth.eventually_all_rows (h : Growth L) {X : ℕ → ℝ} {x ε : ℝ}
    (hx : x ∈ Set.Icc 0 (1 / Real.exp 1)) (hX : Tendsto X atTop (𝓝 x))
    (hm : ∀ᶠ k : ℕ in atTop, X k ∈ Set.Icc 0 (xi k - 2 * margin k (L k))) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Real.exp 1 * (q : ℝ)^2 ≤ L k →
      Tendsto (fun n : ℕ => qprob (fun w : Fin (count n k (L k) (X k)) → Edge n k =>
        ∀ c : Fin (count n k (L k) (X k)) → Fin r → Vec q (Fin n),
          (∀ i a, LocalOn (supports w i) (c i a)) →
          0 < finrank ℂ (solution (supports w) c) ∧
          (k : ℝ)^2 * Real.log ((q : ℝ)^n / finrank ℂ (solution (supports w) c)) / n ≤
            entropyPhi x + ε)) atTop (𝓝 1) := by
  filter_upwards [h.eventually_entropy_le hx hX hm hε] with k hcost
  intro q r hq hr hL hqL
  refine qprob_tendsto_mono ?_ (hcost q r hq hr hL hqL)
  filter_upwards with n
  intro w hw c hc
  have hd := gDim_le (supports w) c hc
  have hp := hw.1.trans_le hd
  refine ⟨hp, le_trans ?_ hw.2⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.log_le_log (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hw.1) (by exact_mod_cast hd)

end RandomQSAT
