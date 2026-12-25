/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Local coordinates and systems of clauses

Each clause can have its own row type. In particular, fixing the values on
the marked part of a clause produces a separate row for each local word.
-/

@[expose] public section

open Finset Module

namespace RandomQSAT

variable {V I : Type} {q : ℕ}

/-- Read the letters on a set of sites. -/
def restrictTo (E : Finset V) (x : Word q V) : ↥E → Fin q := fun v => x v.val

variable [DecidableEq V]

/-- Set the letters on `E` while keeping all exterior letters. -/
def overwrite (E : Finset V) (b : ↥E → Fin q) (x : Word q V) : Word q V :=
  fun v => if h : v ∈ E then b ⟨v, h⟩ else x v

@[simp] theorem overwrite_mem {E : Finset V} (b : ↥E → Fin q) (x : Word q V)
    {v : V} (hv : v ∈ E) : overwrite E b x v = b ⟨v, hv⟩ := dite_eq_left hv

@[simp] theorem overwrite_notMem {E : Finset V} (b : ↥E → Fin q) (x : Word q V)
    {v : V} (hv : v ∉ E) : overwrite E b x v = x v := dite_eq_right hv

@[simp] theorem restrictTo_overwrite (E : Finset V) (b : ↥E → Fin q) (x : Word q V) :
    restrictTo E (overwrite E b x) = b := by
  funext v
  exact overwrite_mem b x v.property

@[simp] theorem overwrite_restrictTo (E : Finset V) (x : Word q V) :
    overwrite E (restrictTo E x) x = x := by
  funext v
  by_cases hv : v ∈ E <;> simp [hv, restrictTo]

@[simp] theorem overwrite_overwrite (E : Finset V) (a b : ↥E → Fin q) (x : Word q V) :
    overwrite E a (overwrite E b x) = overwrite E a x := by
  funext v
  by_cases hv : v ∈ E <;> simp [hv]

theorem overwrite_comm {E F : Finset V} (h : Disjoint E F)
    (a : ↥E → Fin q) (b : ↥F → Fin q) (x : Word q V) :
    overwrite E a (overwrite F b x) = overwrite F b (overwrite E a x) := by
  funext v
  by_cases he : v ∈ E
  · simp [he, Finset.disjoint_left.mp h he]
  · by_cases hf : v ∈ F <;> simp [he, hf]

theorem restrictTo_overwrite_disjoint {E F : Finset V} (h : Disjoint E F)
    (b : ↥F → Fin q) (x : Word q V) :
    restrictTo E (overwrite F b x) = restrictTo E x := by
  funext v
  exact overwrite_notMem b x (Finset.disjoint_left.mp h v.property)

/-- A local matrix unit reads the block indexed by `b` and writes it at `a`. -/
noncomputable def localUnit (E : Finset V) (a b : ↥E → Fin q) : Vec q V →ₗ[ℂ] Vec q V where
  toFun ψ x := if restrictTo E x = a then ψ (overwrite E b x) else 0
  map_add' ψ φ := by
    funext x
    by_cases h : restrictTo E x = a <;> simp [h]
  map_smul' z ψ := by
    funext x
    by_cases h : restrictTo E x = a <;> simp [h]

theorem localUnit_apply (E : Finset V) (a b : ↥E → Fin q) (ψ : Vec q V) (x : Word q V) :
    localUnit E a b ψ x = if restrictTo E x = a then ψ (overwrite E b x) else 0 := rfl

/-- On the specified sites one can act by all local matrix units. -/
def StableOn (E : Finset V) (W : Plane q V) : Prop :=
  ∀ a b : ↥E → Fin q, ∀ ψ ∈ W, localUnit E a b ψ ∈ W

theorem stableOn_top (E : Finset V) : StableOn E (⊤ : Plane q V) :=
  fun _ _ _ _ => Submodule.mem_top

variable [Fintype V]

theorem finrank_top (q : ℕ) (V : Type) [Fintype V] [DecidableEq V] :
    finrank ℂ (⊤ : Plane q V) = q ^ Fintype.card V := by
  rw [_root_.finrank_top, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin]

theorem overwrite_of_agrees_compl {E : Finset V} {x y : Word q V} (h : Agrees Eᶜ y x) :
    overwrite E (restrictTo E y) x = y := by
  funext v
  by_cases hv : v ∈ E
  · exact overwrite_mem _ _ hv
  · exact (overwrite_notMem _ _ hv).trans (h v (mem_compl.mpr hv)).symm

/-- The full contraction sum is a sum over the local word alone. -/
theorem contraction_eq_sum_overwrite (E : Finset V) (c ψ : Vec q V) (x : Word q V) :
    contraction E c ψ x = ∑ a : (↥E → Fin q), c (overwrite E a x) * ψ (overwrite E a x) := by
  rw [contraction_apply]
  refine sum_bij (fun y _ => restrictTo E y) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro y hy z hz hyz
    have h₁ := overwrite_of_agrees_compl (mem_filter.mp hy).2
    have h₂ := overwrite_of_agrees_compl (mem_filter.mp hz).2
    exact h₁.symm.trans ((congrArg (fun a => overwrite E a x) hyz).trans h₂)
  · intro a _
    exact ⟨overwrite E a x, mem_filter.mpr ⟨mem_univ _, fun _ hv =>
      overwrite_notMem a x (mem_compl.mp hv)⟩, restrictTo_overwrite E a x⟩
  · intro y hy
    rw [overwrite_of_agrees_compl (mem_filter.mp hy).2]

variable {R : I → Type} {W : Plane q V} {e : I → Finset V}
  {c : (i : I) → R i → Vec q V} {S : Finset I} {ψ : Vec q V}

/-- Impose all rows of all clauses in `S`, starting from the plane `W`. -/
noncomputable def clauseSpace (W : Plane q V) (e : I → Finset V) {R : I → Type}
    (c : (i : I) → R i → Vec q V) (S : Finset I) : Plane q V :=
  W ⊓ ⨅ i ∈ S, ⨅ a, LinearMap.ker (contraction (e i) (c i a))

theorem mem_clauseSpace : ψ ∈ clauseSpace W e c S ↔
    ψ ∈ W ∧ ∀ i ∈ S, ∀ a, contraction (e i) (c i a) ψ = 0 := by
  simp only [clauseSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]

@[simp] theorem clauseSpace_empty (W : Plane q V) (e : I → Finset V)
    (c : (i : I) → R i → Vec q V) : clauseSpace W e c ∅ = W := by
  ext ψ
  simp [mem_clauseSpace]

theorem clauseSpace_anti {T : Finset I} (h : S ⊆ T) :
    clauseSpace W e c T ≤ clauseSpace W e c S := by
  intro ψ hψ
  obtain ⟨hw, hg⟩ := mem_clauseSpace.mp hψ
  exact mem_clauseSpace.mpr ⟨hw, fun i hi => hg i (h hi)⟩

theorem clauseSpace_univ [Fintype I] {r : ℕ} (e : I → Finset V)
    (c : I → Fin r → Vec q V) :
    clauseSpace ⊤ e (R := fun _ => Fin r) c univ = solution e c := by
  ext ψ
  simp [mem_clauseSpace, mem_solution]

/-- Relative dimension of the simultaneous kernel in the initial plane. -/
noncomputable def relDim (W : Plane q V) (e : I → Finset V) {R : I → Type}
    (c : (i : I) → R i → Vec q V) (S : Finset I) : ℝ :=
  (finrank ℂ (clauseSpace W e c S) : ℝ) / finrank ℂ W

theorem relDim_empty (e : I → Finset V) (c : (i : I) → R i → Vec q V)
    (hW : 0 < finrank ℂ W) : relDim W e c ∅ = 1 := by
  rw [relDim, clauseSpace_empty, div_self (by exact_mod_cast hW.ne')]

end RandomQSAT
