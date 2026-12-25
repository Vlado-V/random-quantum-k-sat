/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWitnessFactors
public import QubitThreshold.QPencilLimit
public import QubitThreshold.QWitnessMap
public import QubitThreshold.QDim

/-! # One product specialization for all test words

Attach coordinate covectors outside each witness. The resulting product
varies continuously with the shared real parameter and converges to the
target coordinate. The rank comparison also accommodates any further
product clauses on the surviving coordinates.
-/

@[expose] public section

open Finset Module
namespace RandomQSAT
namespace Elimination

variable {V I : Type} [Fintype V] [DecidableEq V] {q r : ℕ} [NeZero q]
  {e : I → Finset V} {a : I → Fin r → Word q V} {σ : Word q V}
  {W : ℝ → Plane q V} {u : ℝ → V → Fin q → ℂ} {E : Finset V} {c : ℂ}

omit [NeZero q] [DecidableEq V] in
theorem unitAt_prod (σ : Word q V) :
    (fun x : Word q V => ∏ i, unitAt (σ i) (x i)) = Pi.single σ 1 := by
  funext x
  by_cases hx : x = σ
  · subst x
    simp [unitAt]
  · rw [Pi.single_eq_of_ne hx]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ σ i := Function.ne_iff.mp hx
    exact prod_eq_zero (mem_univ i) (Pi.single_eq_of_ne hi _)

/-- Extend a completed branch to the whole cube. -/
theorem Branch.complete (h : Branch W σ c E ∅ u) :
    ∃ f : ℝ → Vec q V, ContinuousAt f 0 ∧ f 0 = Pi.single σ 1 ∧
      ∀ t, t ≠ 0 → ∀ ψ ∈ W t, ∑ y, f t y * ψ y = 0 := by
  let g : ℝ → V → Fin q → ℂ :=
    fun t i => if i ∈ E then u t i else unitAt (σ i)
  refine ⟨fun t y => ∏ i, g t i (y i), ?_, ?_, ?_⟩
  · apply Continuous.continuousAt
    apply continuous_pi
    intro y
    apply continuous_finsetProd
    intro i _
    by_cases hi : i ∈ E
    · simp only [g, ite_eq_left hi]
      exact h.cont i hi _
    · simp only [g, ite_eq_right hi]
      exact continuous_const
  · have hzero : g 0 = fun i => unitAt (σ i) := by
      funext i
      by_cases hi : i ∈ E
      · simp only [g, ite_eq_left hi, h.resolved i hi (notMem_empty _)]
      · simp only [g, ite_eq_right hi]
    simp only [hzero]
    exact unitAt_prod σ
  · intro t ht
    exact h.lifts t ht (g t) fun _ hi => ite_eq_left hi

/-- Distinct weights for consecutive rows suffice. We choose a single
injective labelling and use it throughout. -/
noncomputable def weights (I : Type) [Fintype I] (r : ℕ) (f : I × Fin r) : ℂ :=
  ((Fintype.equivFin (I × Fin r) f).val : ℂ) + 1

theorem weights_injective (I : Type) [Fintype I] (r : ℕ) :
    Function.Injective (weights I r) := by
  intro f g h
  exact (Fintype.equivFin _).injective
    (Fin.val_injective (Nat.cast_injective (R := ℂ) (add_right_cancel h)))

end Elimination

open Elimination

variable {V I J : Type} [Fintype V] [DecidableEq V] [Fintype I] {q r : ℕ} [NeZero q]
  {e : I → Finset V} {a : I → Fin r → Word q V} {σ : Word q V}

/-- The specialization depends on the local letters alone. Each eliminated
word has its own continuous family of vanishing covectors. -/
theorem Witness.eliminate (h : Witness e a σ) :
    ∃ f : ℝ → Vec q V, ContinuousAt f 0 ∧ f 0 = Pi.single σ 1 ∧
      ∀ t, t ≠ 0 → ∀ ψ ∈ solution e (prodRows e (factors a (weights I r) t)),
        ∑ y, f t y * ψ y = 0 := by
  obtain ⟨_, _, hr⟩ := h
  obtain ⟨_, hu⟩ := exists_branch _ (weights_injective I r) hr
  exact hu.complete

/-- Count any set containing the words left over after elimination. -/
theorem pDim_le_residual (e : I → Finset V) (a : I → Fin r → Word q V)
    (A : Finset (Word q V)) (hA : ∀ x ∉ A, Witness e a x) :
    pDim q r e ≤ A.card :=
  pDim_le_of_excluded A e _ fun x hx => (hA x hx).eliminate

/-- After elimination, bound the generic dimension by the common kernel
of arbitrary additional product rows on the remaining coordinates. -/
theorem pDim_sum_le_residual (e : I → Finset V) (a : I → Fin r → Word q V)
    (A : Finset (Word q V)) (hA : ∀ x ∉ A, Witness e a x)
    (d : J → Finset V) (f : J → Fin r → V → Fin q → ℂ) :
    pDim q r (Sum.elim e d) ≤ finrank ℂ ↥(coordPlane A ⊓ solution d (prodRows d f)) :=
  pDim_sum_le_of_excluded A e _ (fun x hx => (hA x hx).eliminate) d f

theorem pDim_le_residualWords (e : I → Finset V) (a : I → Fin r → Word q V) :
    pDim q r e ≤ (residualWords e a).card :=
  pDim_le_residual e a _ fun _ hx => Classical.byContradiction fun h =>
    hx (mem_residualWords.mpr h)

/-- Killing the residual subspace with extra rows gives zero dimension
for the full system in both generic models. -/
theorem dims_zero_of_residual (e : I → Finset V) (a : I → Fin r → Word q V)
    (A : Finset (Word q V)) (hA : ∀ x ∉ A, Witness e a x)
    (d : J → Finset V) (f : J → Fin r → V → Fin q → ℂ)
    (hzero : coordPlane A ⊓ solution d (prodRows d f) = ⊥) :
    pDim q r (Sum.elim e d) = 0 ∧ gDim q r (Sum.elim e d) = 0 := by
  have h := pDim_sum_le_residual e a A hA d f
  rw [hzero, finrank_bot] at h
  exact ⟨Nat.eq_zero_of_le_zero h, Nat.eq_zero_of_le_zero ((gDim_le_pDim _ _ _).trans h)⟩

end RandomQSAT
