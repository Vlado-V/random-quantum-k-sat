/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QDim
public import QubitThreshold.QPencilPolynomial
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Generic dimension for general and product constraints

Both parameter spaces have exactly the active coefficients, one for each
local word in the general model and one for each incidence and letter in
the product model. For each model a nonempty principal Zariski open set
witnesses attainment of the minimum kernel dimension.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology Module

namespace RandomQSAT

variable {V I : Type} {q r : ℕ}

/-- Coordinates of arbitrary local covectors. -/
abbrev LocalArray (q r : ℕ) (e : I → Finset V) := ∀ i, Fin r → Word q ↥(e i) → ℂ

/-- One-site factors only on the sites belonging to each support. -/
abbrev FactorArray (q r : ℕ) (e : I → Finset V) := ∀ i, Fin r → ↥(e i) → Fin q → ℂ

abbrev LocalIndex (q r : ℕ) (e : I → Finset V) := Σ i, Fin r × Word q ↥(e i)

abbrev FactorIndex (q r : ℕ) (e : I → Finset V) := Σ i, Fin r × ↥(e i) × Fin q

/-- Flatten the local coordinates to index the polynomial indeterminates. -/
noncomputable def localVars (q r : ℕ) (e : I → Finset V) :
    LocalArray q r e →ₗ[ℝ] (LocalIndex q r e → ℂ) where
  toFun c j := c j.1 j.2.1 j.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Flatten the product coordinates to index the polynomial indeterminates. -/
noncomputable def factorVars (q r : ℕ) (e : I → Finset V) :
    FactorArray q r e →ₗ[ℝ] (FactorIndex q r e → ℂ) where
  toFun c j := c j.1 j.2.1 j.2.2.1 j.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The full array of rows with the given local coordinates. -/
def localRows (e : I → Finset V) (c : LocalArray q r e) : I → Fin r → Vec q V :=
  fun i a w => c i a (fun v => w v.val)

theorem localRows_local (e : I → Finset V) (c : LocalArray q r e) (i : I) (a : Fin r) :
    LocalOn (e i) (localRows e c i a) :=
  fun _ _ h => congrArg (c i a) (funext fun v => h v.val v.property)

theorem exists_localRows (e : I → Finset V) (c : I → Fin r → Vec q V)
    (hc : ∀ i a, LocalOn (e i) (c i a)) :
    ∃ d : LocalArray q r e, localRows e d = c := by
  let π := fun (i : I) (w : Word q V) (v : ↥(e i)) => w v.val
  have hf (i : I) (a : Fin r) : Function.FactorsThrough (c i a) (π i) := by
    intro w z h
    exact hc i a w z fun v hv => congrFun h ⟨v, hv⟩
  refine ⟨fun i a => Function.extend (π i) (c i a) 0, ?_⟩
  funext i a w
  exact (hf i a).extend_apply 0 w

/-- Product rows formed directly from their incidence parameters. -/
noncomputable def factorRows (e : I → Finset V) (c : FactorArray q r e) :
    I → Fin r → Vec q V := fun i a w => ∏ v : ↥(e i), c i a v (w v.val)

theorem factorRows_eq_prodRows (e : I → Finset V) (c : FactorArray q r e) :
    ∃ f : I → Fin r → V → Fin q → ℂ, factorRows e c = prodRows e f := by
  classical
  let f := fun (i : I) (a : Fin r) (v : V) =>
    if h : v ∈ e i then c i a ⟨v, h⟩ else 0
  refine ⟨f, ?_⟩
  funext i a w
  rw [factorRows, prodRows, prodRow, ← Finset.prod_attach (e i)]
  exact Finset.prod_congr rfl fun v _ => by simp [f, v.property]

theorem prodRows_eq_factorRows (e : I → Finset V) (f : I → Fin r → V → Fin q → ℂ) :
    prodRows e f = factorRows e (fun i a v => f i a v.val) := by
  funext i a w
  rw [prodRows, prodRow, ← Finset.prod_attach (e i)]
  rfl

variable [Fintype V] [DecidableEq V]

/-- Stack all rows with their output coordinates in one finite family. -/
noncomputable def constraintMap (e : I → Finset V) (c : I → Fin r → Vec q V) :
    Vec q V →ₗ[ℂ] (I × Fin r × Word q V → ℂ) where
  toFun ψ j := contraction (e j.1) (c j.1 j.2.1) ψ j.2.2
  map_add' ψ φ := by funext j; rw [map_add]; rfl
  map_smul' z ψ := by funext j; rw [map_smul]; rfl

theorem ker_constraintMap (e : I → Finset V) (c : I → Fin r → Vec q V) :
    LinearMap.ker (constraintMap e c) = solution e c := by
  apply Submodule.ext
  intro ψ
  rw [LinearMap.mem_ker, mem_solution, funext_iff]
  exact ⟨fun h i a => funext fun w => h (i, a, w),
    fun h j => congrFun (h j.1 j.2.1) j.2.2⟩

variable [Fintype I]

/-- Every polynomial family of local row entries admits one polynomial
certifying a given upper bound for the solution dimension. -/
theorem exists_solution_polynomial {X σ : Type} (read : X → σ → ℂ) (e : I → Finset V)
    (c : X → I → Fin r → Vec q V)
    (h : ∀ i a w, ∃ p : MvPolynomial σ ℂ, ∀ x, MvPolynomial.eval (read x) p = c x i a w)
    (y : X) :
    ∃ p : MvPolynomial σ ℂ, MvPolynomial.eval (read y) p ≠ 0 ∧
      ∀ x, MvPolynomial.eval (read x) p ≠ 0 →
        finrank ℂ (solution e (c x)) ≤ finrank ℂ (solution e (c y)) := by
  let H := fun x => constraintMap e (c x)
  have hH (ψ : Vec q V) (j : I × Fin r × Word q V) :
      ∃ p : MvPolynomial σ ℂ, ∀ x, MvPolynomial.eval (read x) p = H x ψ j := by
    choose P hP using h j.1 j.2.1
    refine ⟨∑ w ∈ univ.filter (fun w => Agrees (e j.1)ᶜ w j.2.2),
      P w * MvPolynomial.C (ψ w), ?_⟩
    intro x
    simp only [map_sum, map_mul, MvPolynomial.eval_C, hP]
    rfl
  obtain ⟨p, hp, hp'⟩ := exists_kernel_polynomial read H hH y
  refine ⟨p, hp, ?_⟩
  intro x hx
  rw [← ker_constraintMap, ← ker_constraintMap]
  exact hp' x hx

/-- The general dimension holds throughout a nonempty principal open set. -/
theorem gDim_polynomial (q r : ℕ) (e : I → Finset V) :
    ∃ (p : MvPolynomial (LocalIndex q r e) ℂ) (y : LocalArray q r e),
      MvPolynomial.eval (localVars q r e y) p ≠ 0 ∧
      ∀ c, MvPolynomial.eval (localVars q r e c) p ≠ 0 →
        finrank ℂ (solution e (localRows e c)) = gDim q r e := by
  obtain ⟨b, hb, he⟩ := exists_gDim q r e
  obtain ⟨y, rfl⟩ := exists_localRows e b hb
  obtain ⟨p, hp, hp'⟩ := exists_solution_polynomial (localVars q r e) e (localRows e)
    (fun i a w => ⟨MvPolynomial.X ⟨i, a, fun v => w v.val⟩, fun c => MvPolynomial.eval_X _⟩) y
  exact ⟨p, y, hp, fun c hc => le_antisymm ((hp' c hc).trans_eq he)
    (gDim_le e _ (localRows_local e c))⟩

/-- The product dimension holds throughout a nonempty principal open set
in the independent one-site factors. -/
theorem pDim_polynomial (q r : ℕ) (e : I → Finset V) :
    ∃ (p : MvPolynomial (FactorIndex q r e) ℂ) (y : FactorArray q r e),
      MvPolynomial.eval (factorVars q r e y) p ≠ 0 ∧
      ∀ c, MvPolynomial.eval (factorVars q r e c) p ≠ 0 →
        finrank ℂ (solution e (factorRows e c)) = pDim q r e := by
  obtain ⟨f, hf⟩ := exists_pDim q r e
  rw [prodRows_eq_factorRows] at hf
  let y : FactorArray q r e := fun i a v => f i a v.val
  have h (i : I) (a : Fin r) (w : Word q V) :
      ∃ p : MvPolynomial (FactorIndex q r e) ℂ, ∀ x,
        MvPolynomial.eval (factorVars q r e x) p = factorRows e x i a w := by
    refine ⟨∏ v : ↥(e i), MvPolynomial.X ⟨i, a, v, w v.val⟩, ?_⟩
    intro x
    rw [map_prod]
    exact prod_congr rfl fun _ _ => MvPolynomial.eval_X _
  obtain ⟨p, hp, hp'⟩ := exists_solution_polynomial (factorVars q r e) e (factorRows e) h y
  refine ⟨p, y, hp, fun c hc => le_antisymm ((hp' c hc).trans_eq hf) ?_⟩
  obtain ⟨g, hg⟩ := factorRows_eq_prodRows e c
  rw [hg]
  exact pDim_le e g

theorem eventually_gDim (q r : ℕ) (e : I → Finset V) :
    ∀ᶠ c : LocalArray q r e in denseOpen _, finrank ℂ (solution e (localRows e c)) = gDim q r e := by
  obtain ⟨p, y, hy, hp⟩ := gDim_polynomial q r e
  exact (eventually_polynomial_ne_zero (localVars q r e) p y hy).mono hp

theorem eventually_pDim (q r : ℕ) (e : I → Finset V) :
    ∀ᶠ c : FactorArray q r e in denseOpen _, finrank ℂ (solution e (factorRows e c)) = pDim q r e := by
  obtain ⟨p, y, hy, hp⟩ := pDim_polynomial q r e
  exact (eventually_polynomial_ne_zero (factorVars q r e) p y hy).mono hp

end RandomQSAT
