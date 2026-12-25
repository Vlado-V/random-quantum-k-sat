/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QPencilMeasure
public import QubitThreshold.QSamplingDefs

/-!
# From sampled coefficients to finite support probabilities

For each realization of the supports the parameter laws may depend on those
supports. Even dependence between the general and product draws is allowed,
provided each marginal is absolutely continuous in its active coordinates.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology Module MeasureTheory

namespace RandomQSAT

variable {V I : Type} {q r n k m : ℕ}

/-- A simultaneous draw of general covectors and one-site factors. -/
abbrev JointArray (q r : ℕ) (e : I → Finset V) := LocalArray q r e × FactorArray q r e

variable [Fintype V] [DecidableEq V]

/-- The event defined by testing the two actual solution dimensions. -/
def dimensionEvent (q r : ℕ) (e : I → Finset V) (P : ℕ → ℕ → Prop) :
    Set (JointArray q r e) :=
  {c | P (finrank ℂ (solution e (localRows e c.1)))
    (finrank ℂ (solution e (factorRows e c.2)))}

/-- Both dimensions take their generic values for the same draw. -/
theorem ae_jointDim [Fintype I] (q r : ℕ) (e : I → Finset V) (μ : Measure (JointArray q r e))
    (hg : μ.fst ≪ volume) (hp : μ.snd ≪ volume) :
    ∀ᵐ c ∂μ, finrank ℂ (solution e (localRows e c.1)) = gDim q r e ∧
      finrank ℂ (solution e (factorRows e c.2)) = pDim q r e := by
  refine Eventually.and ?_ ?_
  · exact ae_of_ae_map measurable_fst.aemeasurable (ae_gDim q r e μ.fst hg)
  · exact ae_of_ae_map measurable_snd.aemeasurable (ae_pDim q r e μ.snd hp)

/-- Conditional on the supports, the event has probability zero or one. -/
theorem dimensionEvent_prob [Fintype I] (q r : ℕ) (e : I → Finset V)
    (μ : Measure (JointArray q r e)) [IsProbabilityMeasure μ]
    (hg : μ.fst ≪ volume) (hp : μ.snd ≪ volume) (P : ℕ → ℕ → Prop)
    [Decidable (P (gDim q r e) (pDim q r e))] :
    μ.real (dimensionEvent q r e P) = if P (gDim q r e) (pDim q r e) then 1 else 0 := by
  have hs : dimensionEvent q r e P =ᵐ[μ]
      (if P (gDim q r e) (pDim q r e) then Set.univ else ∅) := by
    filter_upwards [ae_jointDim q r e μ hg hp] with c hc
    obtain ⟨hc₁, hc₂⟩ := hc
    change P (finrank ℂ (solution e (localRows e c.1)))
      (finrank ℂ (solution e (factorRows e c.2))) ↔ _
    rw [hc₁, hc₂]
    by_cases h : P (gDim q r e) (pDim q r e) <;> simp [h]
  rw [measureReal_congr hs]
  split <;> simp

/-- Uniform ordered supports, sampled independently with replacement. -/
theorem jointProb_independent_coefficients (q r : ℕ)
    (μ : ∀ w : Fin m → Edge n k, Measure (JointArray q r (supports w)))
    [∀ w, IsProbabilityMeasure (μ w)]
    (hg : ∀ w, (μ w).fst ≪ volume) (hp : ∀ w, (μ w).snd ≪ volume) (P : ℕ → ℕ → Prop) :
    (∑ w, (μ w).real (dimensionEvent q r (supports w) P)) / Fintype.card (Fin m → Edge n k) =
      jointProb .independent q r k n m P := by
  classical
  unfold jointProb qprob
  congr 1
  refine sum_congr rfl fun w _ => ?_
  exact dimensionEvent_prob q r (supports w) (μ w) (hg w) (hp w) P

/-- Uniform sets of distinct supports. -/
theorem jointProb_distinct_coefficients (q r : ℕ)
    (μ : ∀ S : {S : Finset (Edge n k) // S.card = m},
      Measure (JointArray q r (fun i : S.1 => i.1.1)))
    [∀ S, IsProbabilityMeasure (μ S)]
    (hg : ∀ S, (μ S).fst ≪ volume) (hp : ∀ S, (μ S).snd ≪ volume) (P : ℕ → ℕ → Prop) :
    (∑ S, (μ S).real (dimensionEvent q r (fun i : S.1 => i.1.1) P)) /
      Fintype.card {S : Finset (Edge n k) // S.card = m} =
      jointProb .distinct q r k n m P := by
  classical
  unfold jointProb qprob
  congr 1
  refine sum_congr rfl fun S _ => ?_
  exact dimensionEvent_prob q r (fun i : S.1 => i.1.1) (μ S) (hg S) (hp S) P

end RandomQSAT
