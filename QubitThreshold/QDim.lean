/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel
public import Mathlib.Order.Lattice.Nat

/-! # Generic solution dimensions -/

@[expose] public section
open Finset Module
namespace RandomQSAT

variable {V I : Type} [Fintype V] [DecidableEq V] {q r : ℕ}

theorem pDim_le (e : I → Finset V) (f : I → Fin r → V → Fin q → ℂ) :
    pDim q r e ≤ finrank ℂ (solution e (prodRows e f)) :=
  Nat.sInf_le ⟨f, rfl⟩

theorem gDim_le (e : I → Finset V) (c : I → Fin r → Vec q V)
    (hc : ∀ i a, LocalOn (e i) (c i a)) :
    gDim q r e ≤ finrank ℂ (solution e c) :=
  Nat.sInf_le ⟨⟨c, hc⟩, rfl⟩

theorem exists_pDim (q r : ℕ) (e : I → Finset V) :
    ∃ f : I → Fin r → V → Fin q → ℂ, finrank ℂ (solution e (prodRows e f)) = pDim q r e :=
  Nat.sInf_mem (Set.range_nonempty _)

theorem exists_gDim (q r : ℕ) (e : I → Finset V) :
    ∃ c : I → Fin r → Vec q V, (∀ i a, LocalOn (e i) (c i a)) ∧
      finrank ℂ (solution e c) = gDim q r e := by
  let C := {c : I → Fin r → Vec q V // ∀ i a, LocalOn (e i) (c i a)}
  have : Nonempty C := ⟨⟨0, fun _ _ _ _ _ => rfl⟩⟩
  obtain ⟨c, hc⟩ := Nat.sInf_mem
    (Set.range_nonempty (fun c : C => finrank ℂ (solution e c.1)))
  exact ⟨c.1, c.2, hc⟩

theorem gDim_le_pDim (q r : ℕ) (e : I → Finset V) :
    gDim q r e ≤ pDim q r e := by
  obtain ⟨f, hf⟩ := exists_pDim q r e
  exact (gDim_le e (prodRows e f) (fun _ _ => prodRow_local _ _)).trans hf.le

end RandomQSAT
