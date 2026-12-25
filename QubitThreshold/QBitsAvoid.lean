/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QBitsPair

/-!
# Avoidance probabilities for unexposed coordinates

An event determined by coordinates outside a prescribed set can be
intersected with absence of all the coordinates in the set at a cost
given by the exponential of their total intensity.
-/

@[expose] public section

open Finset Filter Topology
open scoped Classical

namespace RandomQSAT

variable {α : Type} [Fintype α] [DecidableEq α]

theorem mass_bits_avoid_one (b : α → ℝ) (t : ℝ) (P : Finset α → Prop) (a : α)
    (hP : ∀ S, P (insert a S) ↔ P S) :
    mass (bits b t) (fun S => P S ∧ a ∉ S) = Real.exp (-(t * b a)) * mass (bits b t) P := by
  unfold mass
  rw [sum_finset_pairs a, sum_finset_pairs a (fun S => if P S then bits b t S else 0), mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have ha := (mem_filter.mp hS).2
  by_cases h : P S
  · simpa [hP, h, ha] using bits_pair b t a S ha
  · simp [hP, h]

theorem mass_bits_avoid (b : α → ℝ) (t : ℝ) (P : Finset α → Prop) (Q : Finset α)
    (hP : ∀ S S' : Finset α, (∀ a ∉ Q, a ∈ S ↔ a ∈ S') → (P S ↔ P S')) :
    mass (bits b t) (fun S => P S ∧ Disjoint S Q) =
      Real.exp (-(t * ∑ a ∈ Q, b a)) * mass (bits b t) P := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert a Q ha ih =>
    have hi : ∀ S S' : Finset α, (∀ j ∉ Q, j ∈ S ↔ j ∈ S') → (P S ↔ P S') :=
      fun S S' h => hP S S' fun j hj => h j (fun h' => hj (mem_insert_of_mem h'))
    have he (S : Finset α) : (P (insert a S) ∧ Disjoint (insert a S) Q) ↔ P S ∧ Disjoint S Q := by
      have h : P (insert a S) ↔ P S := hP _ _ fun j hj => by
        have hj' : j ≠ a := fun h => hj (h ▸ mem_insert_self _ _)
        simp [hj']
      simp [h, ha]
    rw [mass_congr (Q := fun S => (P S ∧ Disjoint S Q) ∧ a ∉ S) _
      (fun S => by simp [and_assoc, and_comm]),
      mass_bits_avoid_one b t _ a he, ih hi, sum_insert ha, mul_add, neg_add,
      Real.exp_add, mul_assoc]

theorem mass_bits_disjoint (b : α → ℝ) (t : ℝ) (Q : Finset α) :
    mass (bits b t) (fun S => Disjoint S Q) = Real.exp (-(t * ∑ a ∈ Q, b a)) := by
  have h := mass_bits_avoid b t (fun _ => True) Q (fun _ _ _ => Iff.rfl)
  have ht : mass (bits b t) (fun _ => True) = 1 := by simp [mass, sum_bits]
  simpa only [true_and, ht, mul_one] using h

end RandomQSAT
