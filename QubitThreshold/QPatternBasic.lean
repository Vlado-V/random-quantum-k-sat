/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QMass
public import Mathlib.Algebra.BigOperators.Expect

/-!
# The mismatch set of one row

For a fixed test word and row there is at most one matching mismatch
set. Thus a sum over all masks can encode the weight of the matching
one, with value zero if there is no match.
-/

@[expose] public section

open QubitThreshold Finset
open scoped Classical BigOperators

namespace RandomQSAT

variable {n k q r : ℕ} [NeZero q] {B : Clause n k q r} {x : Word q (Fin n)}
    {l : Fin r} {W W' : Finset (Fin n)}

/-- The weight contributed by a single preferred row. -/
noncomputable def rowWeight (B : Clause n k q r) (x : Word q (Fin n)) (l : Fin r)
    (b : Finset (Fin n) → ℝ) : ℝ := ∑ W, if matchMask B x l W then b W else 0

theorem mem_of_matchMask_iff (hq : 2 ≤ q) (h : matchMask B x l W) (v : Fin n) :
    v ∈ W ↔ v ∈ B.1.val ∧ B.2 l v ≠ x v := by
  constructor
  · intro hv
    refine ⟨h.1 hv, ?_⟩
    rw [h.2 _ (h.1 hv), ite_eq_left hv]
    intro he
    have hm : 1 % q = 0 := congrArg Fin.val (sub_eq_self.mp he)
    rw [Nat.mod_eq_of_lt hq] at hm
    exact Nat.one_ne_zero hm
  · rintro ⟨hv, hne⟩
    by_contra hn
    exact hne ((h.2 _ hv).trans (ite_eq_right hn))

theorem matchMask_unique (hq : 2 ≤ q) (h : matchMask B x l W) (h' : matchMask B x l W') :
    W = W' := by
  ext v
  rw [mem_of_matchMask_iff hq h, mem_of_matchMask_iff hq h']

theorem hitRow_iff_of_matchMask (hq : 2 ≤ q) (h : matchMask B x l W) (S : Masks n) :
    HitRow B x l S ↔ W ∈ S := by
  constructor
  · rintro ⟨W', hS, h'⟩
    exact matchMask_unique hq h' h ▸ hS
  · exact fun hS => ⟨W, hS, h⟩

theorem rowWeight_of_matchMask (hq : 2 ≤ q) (h : matchMask B x l W)
    (b : Finset (Fin n) → ℝ) : rowWeight B x l b = b W := by
  rw [rowWeight, Fintype.sum_eq_single W, ite_eq_left h]
  intro W' hne
  exact ite_eq_right fun h' => hne (matchMask_unique hq h' h)

theorem rowWeight_of_no_matchMask (h : ¬∃ W, matchMask B x l W)
    (b : Finset (Fin n) → ℝ) : rowWeight B x l b = 0 :=
  sum_eq_zero fun W _ => ite_eq_right fun hw => h ⟨W, hw⟩

theorem rowWeight_sq (hq : 2 ≤ q) (B : Clause n k q r) (x : Word q (Fin n))
    (l : Fin r) (b : Finset (Fin n) → ℝ) :
    rowWeight B x l b ^ 2 = rowWeight B x l (fun W => b W ^ 2) := by
  by_cases h : ∃ W, matchMask B x l W
  · obtain ⟨W, hW⟩ := h
    rw [rowWeight_of_matchMask hq hW, rowWeight_of_matchMask hq hW]
  · simp [rowWeight_of_no_matchMask h]

theorem rowWeight_indicator (hq : 2 ≤ q) (B : Clause n k q r) (x : Word q (Fin n))
    (l : Fin r) (S : Masks n) :
    rowWeight B x l (fun W => if W ∈ S then 1 else 0) = if HitRow B x l S then 1 else 0 := by
  by_cases h : ∃ W, matchMask B x l W
  · obtain ⟨W, hW⟩ := h
    rw [rowWeight_of_matchMask hq hW]
    simp [hitRow_iff_of_matchMask hq hW]
  · have hn : ¬HitRow B x l S := fun ⟨W, _, hw⟩ => h ⟨W, hw⟩
    rw [rowWeight_of_no_matchMask h, ite_eq_right hn]

theorem rowB_eq_rowWeight (hq : 2 ≤ q) (B : Clause n k q r) (x : Word q (Fin n))
    (π : Masks n → ℝ) (l : Fin r) :
    rowB B x π l = rowWeight B x l (fun W => mass π (fun S => W ∈ S)) := by
  by_cases h : ∃ W, matchMask B x l W
  · obtain ⟨W, hW⟩ := h
    rw [rowWeight_of_matchMask hq hW]
    exact mass_congr π (hitRow_iff_of_matchMask hq hW)
  · rw [rowWeight_of_no_matchMask h]
    exact mass_eq_zero fun S ⟨W, _, hw⟩ => (h ⟨W, hw⟩).elim

end RandomQSAT
