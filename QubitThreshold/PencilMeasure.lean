/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.PencilModel
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Almost sure genericity of clause coefficients

The bad parameters of a linear pencil are finite on each line parallel to a
fixed maximal-rank direction. Fubini's theorem and translation invariance give
a null exceptional set in the parameter space. The application uses only the
coordinates of each covector on its own support.
-/

@[expose] public section

open Filter Topology Module MeasureTheory

namespace QubitThreshold

section Linear

variable {X V Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [FiniteDimensional ℂ X] [MeasurableSpace X] [BorelSpace X]
  [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]

/-- Almost every parameter achieves at least the rank of any given parameter.
The order of the quantifiers will be strengthened below. -/
theorem ae_finrank_range_ge (H : X →ₗ[ℂ] V →ₗ[ℂ] Z)
    (μ : Measure X) [SFinite μ] [μ.IsAddRightInvariant] (y : X) :
    ∀ᵐ x ∂μ, finrank ℂ (LinearMap.range (H y)) ≤ finrank ℂ (LinearMap.range (H x)) := by
  let P := fun x => finrank ℂ (LinearMap.range (H y)) ≤ finrank ℂ (LinearMap.range (H x))
  have ho : IsOpen {x | P x} := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    filter_upwards [eventually_finrank_range_ge (x := x) H
      (fun v => (H.flip v).continuous_of_finiteDimensional.continuousAt)] with a ha
    exact (show P x from hx).trans ha
  have hs : MeasurableSet {z : X × ℂ | P (z.1 + z.2 • y)} :=
    ho.measurableSet.preimage (f := fun z : X × ℂ => z.1 + z.2 • y)
      (show Continuous (fun z : X × ℂ => z.1 + z.2 • y) by fun_prop).measurable
  have hcof : ae (volume : Measure ℂ) ≤ cofinite := by
    refine le_cofinite_iff_eventually_ne.mpr fun z => ?_
    simp [ae_iff]
  have hslices : ∀ᵐ x ∂μ, ∀ᵐ t : ℂ, P (x + t • y) := by
    refine Eventually.of_forall fun x => ?_
    filter_upwards [(eventually_finrank_range_add_smul (H x) (H y)).filter_mono hcof] with t ht
    unfold P
    rw [map_add, map_smul]
    exact ht
  have hswap : ∀ᵐ t : ℂ, ∀ᵐ x ∂μ, P (x + t • y) :=
    (Measure.ae_ae_comm (p := fun x t => P (x + t • y)) hs).mp hslices
  obtain ⟨t, ht⟩ := hswap.exists
  have h := (measurePreserving_add_right μ (-(t • y))).quasiMeasurePreserving.ae ht
  simpa using h

/-- Almost every parameter simultaneously dominates every other choice. -/
theorem ae_maxRank (H : X →ₗ[ℂ] V →ₗ[ℂ] Z) (μ : Measure X)
    [SFinite μ] [μ.IsAddRightInvariant] :
    ∀ᵐ x ∂μ, ∀ y, finrank ℂ (LinearMap.range (H y)) ≤ finrank ℂ (LinearMap.range (H x)) := by
  obtain ⟨y, hy⟩ := (eventually_maxRank H).exists
  filter_upwards [ae_finrank_range_ge H μ y] with x hx
  exact fun z => (hy z).trans hx

end Linear

private theorem ac_fin {n : ℕ} {A : Fin n → Type} [∀ i, MeasurableSpace (A i)]
    (μ ν : ∀ i, Measure (A i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≪ ν i) : Measure.pi μ ≪ Measure.pi ν := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | succ n ih =>
    let i : Fin (n + 1) := 0
    have hm := (measurePreserving_piFinSuccAbove μ i).symm
    have hn := (measurePreserving_piFinSuccAbove ν i).symm
    rw [← hm.map_eq, ← hn.map_eq]
    have hp := ih (fun j => μ (i.succAbove j)) (fun j => ν (i.succAbove j))
      (fun j => h (i.succAbove j))
    exact ((h i).prod hp).map hm.measurable

/-- Finite products of absolutely continuous measures are absolutely continuous
with respect to the corresponding product of reference measures. -/
theorem absolutelyContinuous_pi {I : Type} [Fintype I]
    {A : I → Type} [∀ i, MeasurableSpace (A i)]
    (μ ν : ∀ i, Measure (A i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≪ ν i) : Measure.pi μ ≪ Measure.pi ν := by
  let e := (Fintype.equivFin I).symm
  have hm := measurePreserving_piCongrLeft μ e
  have hn := measurePreserving_piCongrLeft ν e
  rw [← hm.map_eq, ← hn.map_eq]
  exact (ac_fin (fun i => μ (e i)) (fun i => ν (e i)) (fun i => h (e i))).map hm.measurable

section Clauses

variable {V I : Type}

/-- Each coefficient array includes exactly one complex coordinate for each
bit string on each clause, with no extraneous off-support coordinates. -/
abbrev ClauseArray (e : I → Finset V) := ∀ i, ↥(e i).powerset → ℂ

variable [DecidableEq V]

/-- Extend each clause by zero outside its support to use `contract`. -/
noncomputable def fillClauses (e : I → Finset V) :
    ClauseArray e →ₗ[ℂ] (I → Ket V) where
  toFun c i b := if hb : b ∈ (e i).powerset then c i ⟨b, hb⟩ else 0
  map_add' c d := by
    funext i b
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' z c := by
    funext i b
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp

theorem fillClauses_apply {e : I → Finset V} (c : ClauseArray e) (i : I) (b : Finset V)
    (hb : b ∈ (e i).powerset) : fillClauses e c i b = c i ⟨b, hb⟩ :=
  dite_eq_left hb

/-- Storing coefficients only on their own support leaves the equation
system unchanged. -/
theorem stack_fillClauses (e : I → Finset V) (c : I → Ket V) :
    stack e (fillClauses e (fun i b => c i b)) = stack e c := by
  apply LinearMap.ext
  intro ψ
  funext i
  simp only [stack, LinearMap.pi_apply, contract_eq_sum]
  exact Finset.sum_congr rfl fun b hb => by rw [fillClauses_apply _ i b hb]

/-- Scaling each equation by a nonzero scalar preserves its kernel. -/
theorem ground_scale (e : I → Finset V) (c : I → Ket V) (a : I → ℂ) (ha : ∀ i, a i ≠ 0) :
    ground e (fun i => a i • c i) = ground e c := by
  apply Submodule.ext
  intro ψ
  simp only [mem_ground_iff_contract, contract_smul_coeff, LinearMap.smul_apply,
    smul_eq_zero, ha, false_or]

variable [Fintype V] [Fintype I]

/-- A linear parametrization of the clauses yields generic dimension almost
surely as long as it realizes every contraction system. -/
theorem ae_genericDim_param {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] [MeasurableSpace X] [BorelSpace X]
    (e : I → Finset V) (T : X →ₗ[ℂ] (I → Ket V))
    (hT : ∀ c : I → Ket V, ∃ x, stack e (T x) = stack e c)
    (μ : Measure X) [SFinite μ] [μ.IsAddRightInvariant] :
    ∀ᵐ x ∂μ, finrank ℂ (ground e (T x)) = genericDim e := by
  obtain ⟨c, hc⟩ := exists_genericDim e
  obtain ⟨y, hy⟩ := hT c
  let H := (stackFamilyOn e id).comp T
  filter_upwards [ae_finrank_range_ge H μ y] with x hx
  change finrank ℂ (LinearMap.range (stack e (T y))) ≤
    finrank ℂ (LinearMap.range (stack e (T x))) at hx
  rw [hy] at hx
  refine le_antisymm ?_ (genericDim_le e _)
  rw [← hc]
  have h₁ := (stack e c).finrank_range_add_finrank_ker
  have h₂ := (stack e (T x)).finrank_range_add_finrank_ker
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right hx _).trans (h₂.trans h₁.symm).le)

/-- Absolutely continuous laws on full arrays attain the generic dimension. -/
theorem ae_genericDim (e : I → Finset V) (μ : Measure (I → Ket V)) (hμ : μ ≪ volume) :
    ∀ᵐ c ∂μ, finrank ℂ (ground e c) = genericDim e :=
  (ae_genericDim_param e LinearMap.id (fun c => ⟨c, rfl⟩) volume).filter_mono hμ.ae_le

/-- For the actual clause coordinates any jointly absolutely continuous law
gives the generic dimension with probability one. -/
theorem ae_genericDim_clauseArray (e : I → Finset V)
    (μ : Measure (ClauseArray e)) (hμ : μ ≪ volume) :
    ∀ᵐ c ∂μ, finrank ℂ (ground e (fillClauses e c)) = genericDim e := by
  refine (ae_genericDim_param e (fillClauses e) ?_ volume).filter_mono hμ.ae_le
  exact fun c => ⟨fun i b => c i b, stack_fillClauses e c⟩

/-- Independent clause laws may differ from one clause to the next. -/
theorem ae_genericDim_independent (e : I → Finset V)
    (μ : ∀ i, Measure (↥(e i).powerset → ℂ)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i ≪ volume) :
    ∀ᵐ c ∂Measure.pi μ, finrank ℂ (ground e (fillClauses e c)) = genericDim e :=
  ae_genericDim_clauseArray e _ (absolutelyContinuous_pi μ (fun _ => volume) hμ)

omit [DecidableEq V] [Fintype V] in
/-- The zero covector appears with probability zero. -/
theorem ae_clauseArray_ne_zero (e : I → Finset V)
    (μ : Measure (ClauseArray e)) (hμ : μ ≪ volume) :
    ∀ᵐ c ∂μ, ∀ i, c i ≠ 0 := by
  refine Eventually.filter_mono hμ.ae_le (eventually_all.mpr fun i => ?_)
  have h₁ : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
  let b : ↥(e i).powerset := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have h₂ : ∀ᵐ u : ↥(e i).powerset → ℂ, u b ≠ 0 :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : ↥(e i).powerset => (volume : Measure ℂ))
      (i := b)).eventually h₁
  have h₃ : ∀ᵐ c : ClauseArray e, c i b ≠ 0 :=
    (Measure.tendsto_eval_ae_ae (μ := fun j => (volume : Measure (↥(e j).powerset → ℂ)))
      (i := i)).eventually h₂
  filter_upwards [h₃] with c hc h
  exact hc (by rw [h]; rfl)

/-- Normalize each clause with the Euclidean norm on its own coordinates. -/
noncomputable def normalizeClauses (e : I → Finset V) (c : ClauseArray e) : ClauseArray e :=
  fun i => (‖WithLp.toLp 2 (c i)‖ : ℂ)⁻¹ • c i

/-- Euclidean normalization after sampling an absolutely continuous array
gives unit covectors and leaves the generic dimension unchanged. -/
theorem ae_genericDim_normalized (e : I → Finset V)
    (μ : Measure (ClauseArray e)) (hμ : μ ≪ volume) :
    ∀ᵐ c ∂μ, (∀ i, ‖WithLp.toLp 2 (normalizeClauses e c i)‖ = 1) ∧
      finrank ℂ (ground e (fillClauses e (normalizeClauses e c))) = genericDim e := by
  filter_upwards [ae_genericDim_clauseArray e μ hμ, ae_clauseArray_ne_zero e μ hμ] with c hd hc
  have hnorm (i : I) : ‖WithLp.toLp 2 (c i)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr (hc i))
  constructor
  · intro i
    rw [normalizeClauses, WithLp.toLp_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ (hnorm i)
  · let a := fun i => (‖WithLp.toLp 2 (c i)‖ : ℂ)⁻¹
    have ha (i : I) : a i ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (hnorm i))
    have hfill : fillClauses e (normalizeClauses e c) = fun i => a i • fillClauses e c i := by
      funext i b
      simp only [fillClauses, LinearMap.coe_mk, AddHom.coe_mk, normalizeClauses, Pi.smul_apply]
      split <;> simp [a]
    rw [hfill, ground_scale e _ a ha, hd]

end Clauses

/-- The probability of any event depending on the support list and the
satisfying dimension is exactly its probability in the finite model. Here
the first draw is uniform on ordered lists of supports, with repetitions.
The conditional coefficient law may depend on the whole support list. -/
theorem probability_dimAt {n k m : ℕ}
    (μ : ∀ ω : Fin m → Edge n k, Measure (ClauseArray (fun i => (ω i).1)))
    [∀ ω, IsProbabilityMeasure (μ ω)] (hμ : ∀ ω, μ ω ≪ volume)
    (P : (Fin m → Edge n k) → ℕ → Prop) :
    (∑ ω, (μ ω).real {c | P ω (finrank ℂ
      (ground (fun i => (ω i).1) (fillClauses (fun i => (ω i).1) c)))}) /
      Fintype.card (Fin m → Edge n k) = qprob (fun ω => P ω (dimAt ω)) := by
  classical
  unfold qprob
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  let e := fun i => (ω i).1
  have hs : {c | P ω (finrank ℂ (ground e (fillClauses e c)))} =ᵐ[μ ω]
      (if P ω (dimAt ω) then Set.univ else ∅) := by
    filter_upwards [ae_genericDim_clauseArray e (μ ω) (hμ ω)] with c hc
    change finrank ℂ (ground e (fillClauses e c)) = dimAt ω at hc
    by_cases h : P ω (dimAt ω) <;> simp [h]
    · exact (congrArg (P ω) hc).mpr h
    · exact fun hz => h ((congrArg (P ω) hc).mp hz)
  rw [measureReal_congr hs]
  by_cases h : P ω (dimAt ω) <;> simp [h]

end QubitThreshold
