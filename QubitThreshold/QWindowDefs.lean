/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QRefreshDefs
public import QubitThreshold.QCertificateDefs

/-! # Clause types, test words and finite comparison laws -/

@[expose] public section
open QubitThreshold Finset Filter Topology
open scoped Classical
noncomputable section
namespace RandomQSAT

abbrev Clause (n k q r : ℕ) := Edge n k × (Fin r → Word q (Fin n))
abbrev Masks (n : ℕ) := Finset (Finset (Fin n))

def mass {α : Type} [Fintype α] (p : α → ℝ) (P : α → Prop) : ℝ :=
  ∑ a, if P a then p a else 0

def IsLaw {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def bits {α : Type} [Fintype α] [DecidableEq α] (b : α → ℝ) (t : ℝ) (S : Finset α) : ℝ :=
  ∏ a, if a ∈ S then 1 - Real.exp (-(t * b a)) else Real.exp (-(t * b a))

def cutoff (k : ℕ) := ⌈Real.log k⌉₊

def earlyCut (k : ℕ) := ⌈Real.log k / 100⌉₊

def reach (k : ℕ) := (11/10:ℝ) * Real.log k

def goalSize (n k : ℕ) := ⌊reach k * n / k⌋₊

def rounds (k : ℕ) (L : ℝ) := ⌈reach k / width k L⌉₊

def eligible {n p q : ℕ} (k : ℕ) (x : Fin p → Word q (Fin n)) (i : Fin p) : Finset (Fin n) :=
  univ.filter fun v => ∀ j, (((univ.filter fun w => x i w ≠ x j w).card : ℝ) ≤ 1000 * cutoff k * n / k) → x i v = x j v

def early {n : ℕ} (k : ℕ) (U W : Finset (Fin n)) : Prop :=
  W ⊆ U ∧ 1 ≤ W.card ∧ W.card ≤ earlyCut k

def maskRate {n : ℕ} (k : ℕ) (U W : Finset (Fin n)) : ℝ :=
  if early k U W then (k.choose W.card:ℝ)/n.choose W.card else 0

def matchMask {n k q r : ℕ} [NeZero q] (B : Clause n k q r) (x : Word q (Fin n)) (l : Fin r) (W : Finset (Fin n)) : Prop :=
  W ⊆ B.1.val ∧ ∀ v ∈ B.1.val, B.2 l v = if v ∈ W then x v - 1 else x v
variable {n k q r m : ℕ} [NeZero q]

def absRules (S : Masks n) (W W' : Finset (Fin n)) : Prop := W ∈ S ∧ W = W'

def hits (B : Clause n k q r) (x : Word q (Fin n)) (S : Masks n) : Prop :=
  ∃ l, ∃ W ∈ S, matchMask B x l W

def earlyRules (w : Fin m → Clause n k q r) (x : Word q (Fin n)) (U : Finset (Fin n)) (i : Fin m) (W : Finset (Fin n)) : Prop :=
  early k U W ∧ ∃ l, matchMask (w i) x l W

def HitRow (B : Clause n k q r) (x : Word q (Fin n)) (l : Fin r) (S : Masks n) : Prop := ∃ W ∈ S, matchMask B x l W

def rowB (B : Clause n k q r) (x : Word q (Fin n)) (π : Masks n → ℝ) (l : Fin r) := mass π (HitRow B x l)

def linB (B : Clause n k q r) (x : Word q (Fin n)) (π : Masks n → ℝ) := ∑ l, rowB B x π l

def sqB (B : Clause n k q r) (x : Word q (Fin n)) (π : Masks n → ℝ) := ∑ l, rowB B x π l ^ 2

def dupB (B : Clause n k q r) (x : Word q (Fin n)) (π : Masks n → ℝ) :=
  ∑ l, ∑ j ∈ univ.erase l, mass π (fun S => HitRow B x l S ∧ HitRow B x j S)

end RandomQSAT
end
