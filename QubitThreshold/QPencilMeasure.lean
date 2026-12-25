/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QPencilModel
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Almost sure dimensions in both coefficient models

A nonvanishing polynomial at one parameter has only finitely many zeros
along every real line through that parameter. Fubini and a nonzero dilation
then give a null exceptional set. The law of the coefficients can be chosen
separately for every support list.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology Module MeasureTheory

namespace RandomQSAT

/-- The exceptional set of a polynomial is Haar null whenever the polynomial
is nonzero at one point of the parameter space. -/
theorem ae_polynomial_ne_zero {X σ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsAddHaarMeasure] (read : X →ₗ[ℝ] (σ → ℂ)) (p : MvPolynomial σ ℂ)
    (y : X) (hy : MvPolynomial.eval (read y) p ≠ 0) :
    ∀ᵐ x ∂μ, MvPolynomial.eval (read x) p ≠ 0 := by
  let P := fun x => MvPolynomial.eval (read x) p ≠ 0
  have ho : IsOpen {x | P x} :=
    isOpen_ne_fun (p.continuous_eval.comp read.continuous_of_finiteDimensional)
      (continuous_const (y := 0))
  have hs : MeasurableSet {z : X × ℝ | P (z.2 • z.1 + y)} :=
    ho.measurableSet.preimage (f := fun z : X × ℝ => z.2 • z.1 + y)
      (show Continuous (fun z : X × ℝ => z.2 • z.1 + y) by fun_prop).measurable
  have hcof : ae (volume : Measure ℝ) ≤ cofinite := by
    refine le_cofinite_iff_eventually_ne.mpr fun t => ?_
    simp [ae_iff]
  have hline : ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, P (t • x + y) :=
    Eventually.of_forall fun x => (cofinite_polynomial_ne_zero read p y hy x).filter_mono hcof
  have hswap : ∀ᵐ t : ℝ, ∀ᵐ x ∂μ, P (t • x + y) :=
    (Measure.ae_ae_comm (p := fun x t => P (t • x + y)) hs).mp hline
  obtain ⟨t, ht, ht₀⟩ := (hswap.and (le_cofinite_iff_eventually_ne.mp hcof 0)).exists
  have hshift := (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero ht₀)).ae ht
  have h := (measurePreserving_add_right μ (-y)).quasiMeasurePreserving.ae hshift
  simpa [smul_inv_smul₀ ht₀, P] using h

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/-- Absolutely continuous laws on local covectors attain `gDim` almost surely. -/
theorem ae_gDim (q r : ℕ) (e : I → Finset V) (μ : Measure (LocalArray q r e))
    (hμ : μ ≪ volume) :
    ∀ᵐ c ∂μ, finrank ℂ (solution e (localRows e c)) = gDim q r e := by
  have (i : I) : (volume : Measure (Fin r → Word q ↥(e i) → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin r => (volume : Measure (Word q ↥(e i) → ℂ)))
  have : (volume : Measure (LocalArray q r e)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun i => (volume : Measure (Fin r → Word q ↥(e i) → ℂ)))
  obtain ⟨p, y, hy, hp⟩ := gDim_polynomial q r e
  exact ((ae_polynomial_ne_zero volume (localVars q r e) p y hy).mono hp).filter_mono hμ.ae_le

/-- Absolutely continuous laws on the active one-site factors attain
`pDim` almost surely. -/
theorem ae_pDim (q r : ℕ) (e : I → Finset V) (μ : Measure (FactorArray q r e))
    (hμ : μ ≪ volume) :
    ∀ᵐ c ∂μ, finrank ℂ (solution e (factorRows e c)) = pDim q r e := by
  have (i : I) : (volume : Measure (↥(e i) → Fin q → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : ↥(e i) => (volume : Measure (Fin q → ℂ)))
  have (i : I) : (volume : Measure (Fin r → ↥(e i) → Fin q → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin r => (volume : Measure (↥(e i) → Fin q → ℂ)))
  have : (volume : Measure (FactorArray q r e)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun i => (volume : Measure (Fin r → ↥(e i) → Fin q → ℂ)))
  obtain ⟨p, y, hy, hp⟩ := pDim_polynomial q r e
  exact ((ae_polynomial_ne_zero volume (factorVars q r e) p y hy).mono hp).filter_mono hμ.ae_le

end RandomQSAT
