/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWitnessLift

/-! # Extending every branch of an elimination certificate

The one-site perturbation is fixed before choosing a test word. At a shared
mismatch, the two labels have the same preferred letter and distinct weights,
so their difference is a nonzero multiple of the desired coordinate.
-/

@[expose] public section

open Finset
namespace RandomQSAT.Elimination

variable {V I : Type} {q r : ℕ} [NeZero q]

/-- The coordinate covector for a single letter. -/
noncomputable def unitAt (a : Fin q) : Fin q → ℂ := Pi.single a 1

/-- A two-term perturbation, directed towards the next letter. -/
noncomputable def tilt (a : Fin q) (c : ℂ) (t : ℝ) (b : Fin q) : ℂ :=
  unitAt a b + (t : ℂ) * c * unitAt (a + 1) b

theorem tilt_zero (a : Fin q) (c : ℂ) : tilt a c 0 = unitAt a := by
  funext b
  simp [tilt]

theorem tilt_sub (a : Fin q) (c d : ℂ) (t : ℝ) (b : Fin q) :
    tilt (a - 1) c t b - tilt (a - 1) d t b = (t : ℂ) * (c - d) * unitAt a b := by
  simp only [tilt, sub_add_cancel]
  ring

/-- The row weights are fixed over the entire instance. No compatibility
between the test words used for different certificates is required. -/
noncomputable def factors (a : I → Fin r → Word q V) (c : I × Fin r → ℂ)
    (t : ℝ) (i : I) (l : Fin r) (j : V) : Fin q → ℂ :=
  tilt (a i l j) (c (i, l)) t

variable [Fintype V] [DecidableEq V] {e : I → Finset V} {a : I → Fin r → Word q V}
  {σ : Word q V} {W : ℝ → Plane q V} {u v : ℝ → V → Fin q → ℂ}
  {E M D : Finset V} {j : V} {c d : ℂ}

/-- The effective product of a branch, with exact factors at its unresolved
sites and continuous factors tending to the target at every other site. -/
structure Branch (W : ℝ → Plane q V) (σ : Word q V) (c : ℂ) (E M : Finset V)
    (u : ℝ → V → Fin q → ℂ) : Prop where
  lifts : ∀ t, t ≠ 0 → Lifts (W t) E (u t)
  cont : ∀ i ∈ E, ∀ b, Continuous (fun t => u t i b)
  resolved : ∀ i ∈ E, i ∉ M → u 0 i = unitAt (σ i)
  pending : ∀ i ∈ M, ∀ t, u t i = tilt (σ i - 1) c t

theorem branch_row (w : I × Fin r → ℂ) (f : I × Fin r)
    (ha : ∀ i ∈ e f.1, a f.1 f.2 i = if i ∈ M then σ i - 1 else σ i)
    (hM : M ⊆ e f.1) :
    Branch (fun t => solution e (prodRows e (factors a w t))) σ (w f) (e f.1) M
      (fun t => factors a w t f.1 f.2) := by
  constructor
  · intro t _
    exact lifts_of_contraction fun _ hψ => mem_solution.mp hψ f.1 f.2
  · intro i _ b
    unfold factors tilt
    fun_prop
  · intro i hi hm
    simp only [factors, ha i hi, ite_eq_right hm, tilt_zero]
  · intro i hi t
    simp only [factors, ha i (hM hi), ite_eq_left hi, Prod.mk.eta]

/-- Join two products at one site. Left factors have priority outside
the attachment, which is explicitly replaced by its target covector. -/
noncomputable def splice (j : V) (σ : Word q V) (E : Finset V)
    (u v : ℝ → V → Fin q → ℂ) (t : ℝ) (i : V) : Fin q → ℂ :=
  if i = j then unitAt (σ i) else if i ∈ E then u t i else v t i

theorem Branch.graft (hu : Branch W σ c E M u) (hv : Branch W σ d D {j} v)
    (hj : j ∈ M) (hsub : M ⊆ E) (hd : c ≠ d) (hi : E ∩ D ⊆ {j}) :
    Branch W σ c (E ∪ D) (M.erase j) (splice j σ E u v) := by
  constructor
  · intro t ht
    refine (hu.lifts t ht).cancel (hv.lifts t ht) (hsub hj) ?_ ?_
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) (sub_ne_zero.mpr hd)) ?_
    · intro i hi hij
      simp only [splice, ite_eq_right hij, ite_eq_left hi]
    · intro i hD hij
      have hE : i ∉ E := fun h => hij (mem_singleton.mp (hi (mem_inter.mpr ⟨h, hD⟩)))
      simp only [splice, ite_eq_right hij, ite_eq_right hE]
    · intro b
      rw [hu.pending j hj, hv.pending j (mem_singleton_self _)]
      simpa only [splice, ite_true] using tilt_sub (σ j) c d t b
  · intro i h b
    by_cases hij : i = j
    · simp only [splice, ite_eq_left hij]
      exact continuous_const
    by_cases hE : i ∈ E
    · simp only [splice, ite_eq_right hij, ite_eq_left hE]
      exact hu.cont i hE b
    · simp only [splice, ite_eq_right hij, ite_eq_right hE]
      exact hv.cont i ((mem_union.mp h).resolve_left hE) b
  · intro i h hm
    by_cases hij : i = j
    · simp only [splice, ite_eq_left hij]
    by_cases hE : i ∈ E
    · have hM : i ∉ M := fun h => hm (mem_erase.mpr ⟨hij, h⟩)
      simp only [splice, ite_eq_right hij, ite_eq_left hE, hu.resolved i hE hM]
    · have hD := (mem_union.mp h).resolve_left hE
      have hn : i ∉ ({j} : Finset V) := fun h => hij (mem_singleton.mp h)
      simp only [splice, ite_eq_right hij, ite_eq_right hE, hv.resolved i hD hn]
  · intro i h t
    obtain ⟨hij, hm⟩ := mem_erase.mp h
    have hE := hsub hm
    simp only [splice, ite_eq_right hij, ite_eq_left hE, hu.pending i hm]

/-- The realization is simultaneous in the word. Only the products
constructed from the rows depend on the chosen certificate. -/
theorem exists_branch (w : I × Fin r → ℂ) (hw : Function.Injective w)
    {f : I × Fin r} (h : Resolves e a σ f E M) :
    ∃ u : ℝ → V → Fin q → ℂ,
      Branch (fun t => solution e (prodRows e (factors a w t))) σ (w f) E M u := by
  induction h with
  | row hM ha => exact ⟨_, branch_row w _ ha hM⟩
  | graft left _ hj hd hi ih ih' =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := ih'
    exact ⟨_, hu.graft hv hj left.subset (hw.ne hd) hi⟩

end RandomQSAT.Elimination
