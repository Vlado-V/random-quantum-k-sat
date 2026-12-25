/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QPencilSampling
public import QubitThreshold.PencilMeasure

/-!
# Independent local draws

In the general model an entire row vector is sampled at once. In the
product model each one-site factor has its own law. The laws need not be
identical across rows or sites.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology Module MeasureTheory

namespace RandomQSAT

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/-- A product of absolutely continuous local row laws is absolutely
continuous in the full local parameter space. -/
theorem localArray_ac (q r : ℕ) (e : I → Finset V)
    (μ : ∀ i, Fin r → Measure (Word q ↥(e i) → ℂ))
    [∀ i a, IsProbabilityMeasure (μ i a)] (hμ : ∀ i a, μ i a ≪ volume) :
    Measure.pi (fun i => Measure.pi (μ i)) ≪ (volume : Measure (LocalArray q r e)) := by
  refine absolutelyContinuous_pi _ (fun i => (volume : Measure (Fin r → Word q ↥(e i) → ℂ)))
    (fun i => ?_)
  exact absolutelyContinuous_pi _ (fun _ => volume) (hμ i)

omit [Fintype V] [DecidableEq V] in
/-- A product of absolutely continuous one-site laws is absolutely
continuous in the full product parameter space. -/
theorem factorArray_ac (q r : ℕ) (e : I → Finset V)
    (μ : ∀ i, Fin r → ↥(e i) → Measure (Fin q → ℂ))
    [∀ i a v, IsProbabilityMeasure (μ i a v)] (hμ : ∀ i a v, μ i a v ≪ volume) :
    Measure.pi (fun i => Measure.pi (fun a => Measure.pi (μ i a))) ≪
      (volume : Measure (FactorArray q r e)) := by
  have (i : I) : SigmaFinite (volume : Measure (Fin r → ↥(e i) → Fin q → ℂ)) :=
    Measure.pi.sigmaFinite (fun _ : Fin r => (volume : Measure (↥(e i) → Fin q → ℂ)))
  refine absolutelyContinuous_pi _ (fun i => (volume : Measure (Fin r → ↥(e i) → Fin q → ℂ)))
    (fun i => ?_)
  refine absolutelyContinuous_pi _ (fun _ => (volume : Measure (↥(e i) → Fin q → ℂ)))
    (fun a => ?_)
  exact absolutelyContinuous_pi _ (fun _ => volume) (hμ i a)

theorem ae_gDim_independent (q r : ℕ) (e : I → Finset V)
    (μ : ∀ i, Fin r → Measure (Word q ↥(e i) → ℂ))
    [∀ i a, IsProbabilityMeasure (μ i a)] (hμ : ∀ i a, μ i a ≪ volume) :
    ∀ᵐ c ∂Measure.pi (fun i => Measure.pi (μ i)),
      finrank ℂ (solution e (localRows e c)) = gDim q r e :=
  ae_gDim q r e _ (localArray_ac q r e μ hμ)

theorem ae_pDim_independent (q r : ℕ) (e : I → Finset V)
    (μ : ∀ i, Fin r → ↥(e i) → Measure (Fin q → ℂ))
    [∀ i a v, IsProbabilityMeasure (μ i a v)] (hμ : ∀ i a v, μ i a v ≪ volume) :
    ∀ᵐ c ∂Measure.pi (fun i => Measure.pi (fun a => Measure.pi (μ i a))),
      finrank ℂ (solution e (factorRows e c)) = pDim q r e :=
  ae_pDim q r e _ (factorArray_ac q r e μ hμ)

/-- Independent families sampled together satisfy the hypotheses of both
support sampling theorems. -/
theorem independent_marginals (q r : ℕ) (e : I → Finset V)
    (μ : ∀ i, Fin r → Measure (Word q ↥(e i) → ℂ))
    (ν : ∀ i, Fin r → ↥(e i) → Measure (Fin q → ℂ))
    [∀ i a, IsProbabilityMeasure (μ i a)] [∀ i a v, IsProbabilityMeasure (ν i a v)]
    (hμ : ∀ i a, μ i a ≪ volume) (hν : ∀ i a v, ν i a v ≪ volume) :
    let ρ : Measure (JointArray q r e) := (Measure.pi (fun i => Measure.pi (μ i))).prod
      (Measure.pi (fun i => Measure.pi (fun a => Measure.pi (ν i a))))
    ρ.fst ≪ volume ∧ ρ.snd ≪ volume := by
  dsimp only
  rw [Measure.fst_prod, Measure.snd_prod]
  exact ⟨localArray_ac q r e μ hμ, factorArray_ac q r e ν hν⟩

end RandomQSAT
