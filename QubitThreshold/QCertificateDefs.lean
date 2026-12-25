/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWitnessDefs

/-!
# Nonbacktracking site certificates

A relation `A i W` records that clause `i` offers a permitted row with
mismatch set `W`. Identities may label concrete clauses, artificial clauses
or both at once. Only two consecutive clause labels must be distinct.
-/

@[expose] public section

open Finset
namespace RandomQSAT

variable {V I : Type} {q r : ℕ}

/-- A certificate of height at most `h` for site `v`, starting with clause `i`.
The remaining mismatches each require a shorter certificate. -/
def Cert (A : I → Finset V → Prop) : ℕ → V → I → Prop
  | 0, _, _ => False
  | h+1, v, i => ∃ W, A i W ∧ v ∈ W ∧
      ∀ w ∈ W, w ≠ v → ∃ j, j ≠ i ∧ Cert A h w j

/-- Adjoin one new clause, whose possible mismatch sets form the family `C`. -/
def withClause (A : I → Finset V → Prop) (C : Finset V → Prop) :
    Option I → Finset V → Prop
  | none => C
  | some i => A i

/-- Adjoin one artificial clause with a single mismatch set. -/
def withPattern (A : I → Finset V → Prop) (W : Finset V) :
    Option I → Finset V → Prop := withClause A (fun U => U = W)

/-- Sites with a certificate, ignoring the identity of its initial clause. -/
noncomputable def certSites [Fintype V] (A : I → Finset V → Prop) (h : ℕ) : Finset V := by
  classical
  exact univ.filter fun v => ∃ i, Cert A h v i

@[simp] theorem mem_certSites [Fintype V] {A : I → Finset V → Prop} {h : ℕ} {v : V} :
    v ∈ certSites A h ↔ ∃ i, Cert A h v i := by
  classical
  simp [certSites]

/-- The number of certified sites falls short of the target. -/
def certFail [Fintype V] (A : I → Finset V → Prop) (h m : ℕ) : Prop :=
  (certSites A h).card < m

/-- A physical clause contains a row with a prescribed mismatch set. -/
def realMask [DecidableEq V] [NeZero q] (e : I → Finset V)
    (a : I → Fin r → Word q V) (σ : Word q V) (i : I) (W : Finset V) : Prop :=
  W ⊆ e i ∧ ∃ ℓ, ∀ v ∈ e i, a i ℓ v = if v ∈ W then σ v - 1 else σ v

end RandomQSAT
