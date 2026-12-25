/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowDefs

/-! # Masses of events for a finite law -/

@[expose] public section
open Finset
open scoped Classical

namespace RandomQSAT

variable {α : Type} [Fintype α] {p : α → ℝ} {P Q : α → Prop}

theorem mass_eq_sum (p : α → ℝ) (P : α → Prop) [DecidablePred P] :
    mass p P = ∑ a, if P a then p a else 0 := by
  unfold mass
  exact sum_congr rfl fun _ _ => by congr

theorem mass_nonneg (hp : IsLaw p) (P : α → Prop) : 0 ≤ mass p P := by
  unfold mass
  exact sum_nonneg fun a _ => ite_nonneg (hp.1 a) le_rfl

theorem mass_le_one (hp : IsLaw p) (P : α → Prop) : mass p P ≤ 1 := by
  unfold mass
  rw [← hp.2]
  apply sum_le_sum
  intro a _
  split
  · exact le_rfl
  · exact hp.1 a

theorem mass_mono (hp : IsLaw p) (h : ∀ a, P a → Q a) : mass p P ≤ mass p Q := by
  unfold mass
  apply sum_le_sum
  intro a _
  by_cases ha : P a
  · simp [ha, h a ha]
  · rw [ite_eq_right ha]
    exact ite_nonneg (hp.1 a) le_rfl

theorem mass_congr (p : α → ℝ) (h : ∀ a, P a ↔ Q a) : mass p P = mass p Q := by
  rw [show P = Q from funext fun a => propext (h a)]

theorem mass_eq_zero (h : ∀ a, P a → p a = 0) : mass p P = 0 := by
  unfold mass
  exact sum_eq_zero fun a _ => by split <;> first | rfl | exact h _ ‹_›

@[simp] theorem mass_false (p : α → ℝ) : mass p (fun _ => False) = 0 := by
  simp [mass]

theorem mass_true (hp : IsLaw p) : mass p (fun _ => True) = 1 := by
  simpa [mass] using hp.2

theorem mass_compl (hp : IsLaw p) (P : α → Prop) :
    mass p (fun a => ¬ P a) = 1 - mass p P := by
  rw [eq_sub_iff_add_eq, ← hp.2, mass, mass, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by by_cases h : P a <;> simp [h]

/-- A deterministic finite law. -/
noncomputable def pointLaw (a : α) (b : α) : ℝ := if b = a then 1 else 0

theorem isLaw_pointLaw (a : α) : IsLaw (pointLaw a) := by
  refine ⟨fun b => ite_nonneg zero_le_one le_rfl, ?_⟩
  simp [pointLaw]

theorem mass_pointLaw (a : α) (P : α → Prop) [DecidablePred P] :
    mass (pointLaw a) P = if P a then 1 else 0 := by
  rw [mass_eq_sum, Fintype.sum_eq_single a]
  · simp [pointLaw]
  · intro b h
    simp [pointLaw, h]

end RandomQSAT
