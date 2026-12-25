/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.Model

@[expose] public section

open Finset Module
namespace QubitThreshold

variable {V : Type} [DecidableEq V]

noncomputable def fiberRead (E b : Finset V) : Ket V →ₗ[ℂ] Ket V where
  toFun ψ x := ψ ((x \ E) ∪ b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def fiberMask (E a : Finset V) : Ket V →ₗ[ℂ] Ket V where
  toFun ψ x := if x ∩ E = a then ψ x else 0
  map_add' ψ φ := by
    funext x
    simp only [Pi.add_apply]; split <;> simp
  map_smul' z ψ := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

noncomputable def matrixUnit (E a b : Finset V) : Ket V →ₗ[ℂ] Ket V :=
  (fiberMask E a).comp (fiberRead E b)

noncomputable def shadow (E : Finset V) (W : Sub V) : Sub V :=
  ⨆ b ∈ E.powerset, W.map (fiberRead E b)

noncomputable def orbit (E : Finset V) (W : Sub V) : Sub V :=
  ⨆ a ∈ E.powerset, ⨆ b ∈ E.powerset, W.map (matrixUnit E a b)

noncomputable def freed (E : Finset V) (W : Sub V) : Sub V :=
  ⨅ a ∈ E.powerset, ⨅ b ∈ E.powerset, W.comap (matrixUnit E a b)

noncomputable def rankOn (f : Ket V →ₗ[ℂ] Ket V) (W : Sub V) : ℕ :=
  finrank ℂ (W.map f)

noncomputable def maxRank (E : Finset V) (W : Sub V) : ℕ :=
  sSup (Set.range fun c : Ket V => rankOn (contract E c) W)

end QubitThreshold
