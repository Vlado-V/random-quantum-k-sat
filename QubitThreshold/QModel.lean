/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.Model
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.LinearAlgebra.Dimension.Finite

/-! # The finite local model for random quantum satisfiability

A word assigns one basis label to each site. Clause coefficients are extended
to all words, with values constant under changes outside the support. Contractions
are recorded on the same cube, constant in the replaced coordinates.
-/

@[expose] public section
open QubitThreshold Finset Filter Module
namespace RandomQSAT

abbrev Word (q : ℕ) (V : Type) := V → Fin q
abbrev Vec (q : ℕ) (V : Type) := Word q V → ℂ
abbrev Plane (q : ℕ) (V : Type) := Submodule ℂ (Vec q V)

variable {V I : Type} {q r k n m : ℕ}

def Agrees (E : Finset V) (x y : Word q V) : Prop := ∀ v ∈ E, x v = y v

instance (E : Finset V) (x y : Word q V) : Decidable (Agrees E x y) := by
  unfold Agrees
  infer_instance

def LocalOn (E : Finset V) (c : Vec q V) : Prop := ∀ x y, Agrees E x y → c x = c y

noncomputable def prodRow (E : Finset V) (f : V → Fin q → ℂ) : Vec q V :=
  fun x => ∏ v ∈ E, f v (x v)

noncomputable def prodRows (e : I → Finset V) (f : I → Fin r → V → Fin q → ℂ) :
    I → Fin r → Vec q V := fun i a => prodRow (e i) (f i a)

theorem prodRow_local (E : Finset V) (f : V → Fin q → ℂ) : LocalOn E (prodRow E f) := by
  intro x y hxy
  exact Finset.prod_congr rfl fun v hv => congrArg (f v) (hxy v hv)

section Linear
variable [Fintype V] [DecidableEq V]

noncomputable def contraction (E : Finset V) (c : Vec q V) : Vec q V →ₗ[ℂ] Vec q V where
  toFun ψ y := ∑ x ∈ univ.filter (fun x => Agrees Eᶜ x y), c x * ψ x
  map_add' ψ φ := by
    funext y
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' z ψ := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem contraction_apply (E : Finset V) (c ψ : Vec q V) (y : Word q V) :
    contraction E c ψ y = ∑ x ∈ univ.filter (fun x => Agrees Eᶜ x y), c x * ψ x := rfl

noncomputable def solution (e : I → Finset V) (c : I → Fin r → Vec q V) : Plane q V :=
  ⨅ i, ⨅ a, LinearMap.ker (contraction (e i) (c i a))

theorem mem_solution {e : I → Finset V} {c : I → Fin r → Vec q V} {ψ : Vec q V} :
    ψ ∈ solution e c ↔ ∀ i a, contraction (e i) (c i a) ψ = 0 := by
  simp only [solution, Submodule.mem_iInf, LinearMap.mem_ker]

noncomputable def pDim (q r : ℕ) (e : I → Finset V) : ℕ :=
  sInf (Set.range fun f : I → Fin r → V → Fin q → ℂ => finrank ℂ (solution e (prodRows e f)))

noncomputable def gDim (q r : ℕ) (e : I → Finset V) : ℕ :=
  sInf (Set.range fun c : {c : I → Fin r → Vec q V // ∀ i a, LocalOn (e i) (c i a)} =>
    finrank ℂ (solution e c.1))

end Linear

noncomputable def scale (q r k : ℕ) : ℝ := (q : ℝ)^k / r

noncomputable def count (n k : ℕ) (L x : ℝ) : ℕ := ⌈x * L * n / (k : ℝ)^2⌉₊

abbrev supports (w : Fin m → Edge n k) := fun i => (w i).1

noncomputable def margin (k : ℕ) (L : ℝ) : ℝ := 10 * k * Real.sqrt (Real.log L / L)

noncomputable def width (k : ℕ) (L : ℝ) : ℝ :=
  10^6 * (Real.sqrt (Real.log k / k) + k * Real.sqrt (Real.log k / L))

def Growth (L : ℕ → ℝ) : Prop := Tendsto (fun k => L k / ((k:ℝ)^2 * Real.log k)) atTop atTop

noncomputable def rare (k : ℕ) (L : ℝ) : ℝ := 1 / L^(10*k)

noncomputable def boundary (k : ℕ) (L : ℝ) : ℝ := 1 / L^(5*k)

/-- Coordinate subspace on the indicated family of words. -/
def coordPlane (A : Finset (Word q V)) : Plane q V where
  carrier := {ψ | ∀ x ∉ A, ψ x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro ψ φ hψ hφ x hx
    simp only [Pi.add_apply, hψ x hx, hφ x hx, add_zero]
  smul_mem' := by
    intro z ψ hψ x hx
    simp only [Pi.smul_apply, smul_eq_mul, hψ x hx, mul_zero]

theorem mem_coordPlane {A : Finset (Word q V)} {ψ : Vec q V} :
    ψ ∈ coordPlane A ↔ ∀ x ∉ A, ψ x = 0 := Iff.rfl

end RandomQSAT
