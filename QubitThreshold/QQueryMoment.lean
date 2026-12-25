/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QMass
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower tails from joint avoidance probabilities

For a fixed history event it suffices to bound, for each set of sites,
the probability that none is marked. Expanding the exponential of the
number of unmarked sites uses only these joint avoidance probabilities,
each with a nonnegative coefficient.
-/

@[expose] public section

open Finset
open scoped Classical
namespace RandomQSAT

variable {Ω V : Type} [Fintype Ω] [DecidableEq V]

omit [DecidableEq V] in
private theorem sum_powerset_weight (U : Finset V) (a : ℝ) :
    (∑ T ∈ U.powerset, a ^ T.card) = (1 + a) ^ U.card := by
  simpa only [prod_const] using
    (prod_one_add (f := fun _ : V => a) U).symm

private theorem powerset_avoid (U M : Finset V) :
    U.powerset.filter (fun T => Disjoint T M) = (U \ M).powerset := by
  ext T
  rw [mem_filter, mem_powerset, mem_powerset, subset_sdiff]

private theorem mass_shortfall_le_moment {p : Ω → ℝ} (hp : IsLaw p) (P : Ω → Prop)
    (U : Finset V) (M : Ω → Finset V) (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (s * (U.card - (m : ℝ))) * mass p (fun w => P w ∧ (M w).card < m) ≤
      ∑ T ∈ U.powerset, (Real.exp s - 1)^T.card *
        mass p (fun w => P w ∧ Disjoint T (M w)) := by
  have hs' : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs)
  simp_rw [mass_eq_sum, mul_sum]
  rw [sum_comm (s := U.powerset)]
  refine sum_le_sum fun w _ => ?_
  by_cases h : P w ∧ (M w).card < m
  · simp only [h, true_and, ↓reduceIte, mul_ite, mul_zero, ← sum_filter,
      powerset_avoid, ← sum_mul, sum_powerset_weight]
    rw [add_sub_cancel, ← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_right _ (hp.1 w)
    apply Real.exp_le_exp.mpr
    rw [mul_comm _ s]
    refine mul_le_mul_of_nonneg_left ?_ hs
    have hcard : U.card ≤ (U \ M w).card + m := by
      have hh := card_le_card (show U ⊆ (U \ M w) ∪ M w from by
        intro v hv
        by_cases hv' : v ∈ M w
        · exact mem_union_right _ hv'
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hv, hv'⟩))
      exact hh.trans ((card_union_le _ _).trans (Nat.add_le_add_left h.2.le _))
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hcard)
  · rw [ite_eq_right h, mul_zero]
    exact sum_nonneg fun T _ => mul_nonneg (pow_nonneg hs' _) (ite_nonneg (hp.1 w) le_rfl)

omit [DecidableEq V] in
private theorem query_moment_le {p : Ω → ℝ} (P : Ω → Prop)
    (U : Finset V) (M : Ω → Finset V) {B s : ℝ} (hs : 0 ≤ s)
    (havoid : ∀ T ⊆ U, mass p (fun w => P w ∧ Disjoint T (M w)) ≤
      Real.exp (-((T.card : ℝ) * B))) :
    (∑ T ∈ U.powerset, (Real.exp s - 1)^T.card *
      mass p (fun w => P w ∧ Disjoint T (M w))) ≤
      (1 + (Real.exp s - 1) * Real.exp (-B)) ^ U.card := by
  have hs' : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs)
  rw [← sum_powerset_weight]
  refine sum_le_sum fun T hT => ?_
  rw [mul_pow, ← Real.exp_nat_mul, mul_neg]
  exact mul_le_mul_of_nonneg_left (havoid T (mem_powerset.mp hT)) (pow_nonneg hs' _)

private theorem query_single_factor (s B : ℝ) :
    1 + (Real.exp s - 1) * Real.exp (-B) ≤
      Real.exp (s - (1 - Real.exp (-s)) * (1 - Real.exp (-B))) := by
  have he : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [sub_eq_add_neg s, Real.exp_add]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos s).le)
  linear_combination (Real.exp (-B) - 1) * he

/-- A Chernoff lower-tail estimate under a history event. Joint avoidance
bounds suffice even when the final marks are dependent. -/
theorem mass_query_shortfall {p : Ω → ℝ} (hp : IsLaw p) (P : Ω → Prop)
    (U : Finset V) (M : Ω → Finset V) (m : ℕ) {B s : ℝ} (hs : 0 ≤ s)
    (havoid : ∀ T ⊆ U, mass p (fun w => P w ∧ Disjoint T (M w)) ≤
      Real.exp (-((T.card : ℝ) * B))) :
    mass p (fun w => P w ∧ (M w).card < m) ≤
      Real.exp (s * m - (1 - Real.exp (-s)) * ((U.card : ℝ) * (1 - Real.exp (-B)))) := by
  have hs' : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (s * (U.card - (m : ℝ))))
  refine (mass_shortfall_le_moment hp P U M m hs).trans <|
    (query_moment_le P U M hs havoid).trans ?_
  refine (pow_le_pow_left₀ (by positivity) (query_single_factor s B) U.card).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

end RandomQSAT
