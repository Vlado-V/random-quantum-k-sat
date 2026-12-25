/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QBitsBasic
public import Mathlib.Tactic.Ring

/-! # Splitting a finite configuration at a single coordinate -/

@[expose] public section

open Finset Filter Topology
open scoped Classical

namespace RandomQSAT

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Pair each configuration missing `a` with the one obtained by switching it on. -/
theorem sum_finset_pairs (a : α) (f : Finset α → ℝ) :
    ∑ S, f S = ∑ S : Finset α with a ∉ S, (f S + f (insert a S)) := by
  rw [sum_add_distrib,
    ← sum_filter_add_sum_filter_not univ (fun S : Finset α => a ∈ S) f, add_comm]
  congr 1
  refine sum_bij' (fun S _ => S.erase a) (fun S _ => insert a S)
    (fun S _ => by simp) (fun S _ => by simp) ?_ ?_ ?_
  · exact fun _ h => insert_erase (mem_filter.mp h).2
  · exact fun _ h => erase_insert (mem_filter.mp h).2
  · intro S h
    rw [insert_erase (mem_filter.mp h).2]

/-- Changing the coordinate `a` leaves all the other factors unchanged. -/
theorem bits_erase (b : α → ℝ) (t : ℝ) (a : α) (S : Finset α) :
    bits b t (S.erase a) =
      (∏ j ∈ univ.erase a,
        if j ∈ S then 1 - Real.exp (-(t * b j)) else Real.exp (-(t * b j))) *
      Real.exp (-(t * b a)) := by
  rw [bits, ← prod_erase_mul _ _ (mem_univ a)]
  simp only [notMem_erase, ite_false]
  congr 1
  exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]

theorem bits_pair (b : α → ℝ) (t : ℝ) (a : α) (S : Finset α) (ha : a ∉ S) :
    bits b t S = Real.exp (-(t * b a)) * (bits b t S + bits b t (insert a S)) := by
  let p := ∏ j ∈ univ.erase a,
    if j ∈ S then 1 - Real.exp (-(t * b j)) else Real.exp (-(t * b j))
  have h₀ : bits b t S = p * Real.exp (-(t * b a)) := by
    simpa only [erase_eq_of_notMem ha] using bits_erase b t a S
  have h₁ : bits b t (insert a S) = p * (1 - Real.exp (-(t * b a))) := by
    rw [bits, ← prod_erase_mul _ _ (mem_univ a)]
    simp only [mem_insert_self, ite_true]
    congr 1
    exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
  rw [h₀, h₁]
  ring

end RandomQSAT
