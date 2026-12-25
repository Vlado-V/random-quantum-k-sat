/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi

/-! # The finite qubit model

A bit string is the set of its occupied sites. A contraction is recorded
as a function on the same cube, constant in the contracted bits.
-/
@[expose] public section

open Finset Module
namespace QubitThreshold

abbrev Ket (V : Type) := Finset V → ℂ
abbrev Sub (V : Type) := Submodule ℂ (Ket V)

variable {V I : Type} [DecidableEq V]

/-- Contract a state by the coefficients indexed by the subsets of `e`. -/
noncomputable def contract (e : Finset V) (c : Ket V) : Ket V →ₗ[ℂ] Ket V where
  toFun ψ x := ∑ b ∈ e.powerset, c b * ψ ((x \ e) ∪ b)
  map_add' ψ φ := by
    funext x
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' z ψ := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Simultaneous contraction by all clauses with distinct output coordinates. -/
noncomputable def stack (e : I → Finset V) (c : I → Ket V) : Ket V →ₗ[ℂ] (I → Ket V) :=
  LinearMap.pi (fun i => contract (e i) (c i))

/-- The space satisfying every equation in the instance. -/
noncomputable def ground (e : I → Finset V) (c : I → Ket V) : Sub V :=
  LinearMap.ker (stack e c)

/-- Minimum kernel dimension over all choices of complex clause coefficients. -/
noncomputable def genericDim (e : I → Finset V) : ℕ :=
  sInf (Set.range fun c : I → Ket V => finrank ℂ (ground e c))

/-- A support of size `k` on `n` qubits. -/
abbrev Edge (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

noncomputable def qprob {Ω : Type} [Fintype Ω] (P : Ω → Prop) : ℝ := by
  classical
  exact (∑ ω : Ω, if P ω then (1 : ℝ) else 0) / Fintype.card Ω

noncomputable def steps (n k : ℕ) (x : ℝ) : ℕ :=
  ⌈x * (2:ℝ)^k * n / (k:ℝ)^2⌉₊

noncomputable def dimAt {n k m : ℕ} (ω : Fin m → Edge n k) : ℕ :=
  genericDim (fun i => (ω i).1)

end QubitThreshold
