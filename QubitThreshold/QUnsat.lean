/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindow
public import QubitThreshold.QHighRank
public import QubitThreshold.QDrift
public import QubitThreshold.QSamplingSplit
public import QubitThreshold.QWitness

/-! # The upper threshold, including large ranks -/
@[expose] public section

open QubitThreshold Filter Topology Finset Module
namespace RandomQSAT

theorem tendsto_pDim_of_entropy {q r k : ℕ} [NeZero q] {m b : ℕ → ℕ} {L : ℝ}
    {δ : ℕ → ℝ} (hmb : ∀ᶠ n : ℕ in atTop, m n ≤ b n)
    (hent : Tendsto (fun n => qprob (fun w : Fin (m n) → Edge n k × (Fin r → Word q (Fin n)) =>
      WindowEntropy (residualWords (fun i => (w i).1.1) (fun i => (w i).2)) k L)) atTop (𝓝 1))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hd : ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Word q (Fin n)), WindowEntropy A k L →
      1 - δ n ≤ qprob (fun w : Fin (b n - m n) → Edge n k =>
        ∃ f : Fin _ → Fin r → Fin n → Fin q → ℂ,
          finrank ℂ ↥(coordPlane A ⊓ solution (supports w) (prodRows (supports w) f)) = 0)) :
    Tendsto (fun n : ℕ => qprob (fun w : Fin (b n) → Edge n k =>
      pDim q r (supports w) = 0)) atTop (𝓝 1) := by
  refine tendsto_pDim_of_marked_split (M := fun n => Fin r → Word q (Fin n)) hmb q r
    (fun _ w => WindowEntropy (residualWords (fun i => (w i).1.1) (fun i => (w i).2)) k L)
    hent hδ ?_
  filter_upwards [hd] with n hn w hw
  refine (hn _ hw).trans (qprob_mono fun v hv => ?_)
  obtain ⟨f, hf⟩ := hv
  have hA : ∀ x ∉ residualWords (fun i => (w i).1.1) (fun i => (w i).2),
      Witness (fun i => (w i).1.1) (fun i => (w i).2) x :=
    fun _ hx => Classical.byContradiction fun h => hx (mem_residualWords.mpr h)
  exact Nat.eq_zero_of_le_zero ((pDim_sum_le_residual _ _ _ hA (supports v) f).trans_eq hf)

/-- The uniform upper window has no restriction on the ratio of the local
dimension to the inverse relative clause rank. -/
theorem Growth.eventually_unsat {L : ℕ → ℝ} (h : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Tendsto (fun n => qprob (fun w :
        Fin (count n k (L k) (1 / Real.exp 1 + 8 * width k (L k))) → Edge n k =>
        pDim q r (supports w) = 0)) atTop (𝓝 1) := by
  filter_upwards [h.eventually_high_rank, h.windowEntropy_whp, h.window_drift]
    with k hlarge hent hd q r hq hr hscale
  rcases le_or_gt (L k) (q:ℝ) with hl | hl
  · exact hlarge q r hq hr hscale hl
  have : NeZero q := ⟨by omega⟩
  obtain ⟨δ, hδ, hd'⟩ := hd q r hq hr hscale hl
  refine tendsto_pDim_of_entropy ?_ (hent q r hq hr hscale) hδ hd'
  have hpos : 0 ≤ L k := (Nat.cast_nonneg _).trans hl.le
  have hwidth : 0 ≤ width k (L k) := by unfold width; positivity
  exact Eventually.of_forall fun n => FinalDrift.count_mono n k hpos (by linarith)

end RandomQSAT
