/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowDefs
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Counting neighboring indices in a list of test words -/

@[expose] public section

open Finset
namespace RandomQSAT

variable {p : ℕ}

/-- At most two indices lie at a given positive distance from an index. -/
theorem sum_dist_le (i : Fin p) (S : Finset (Fin p)) (m : ℕ)
    (hne : ∀ j ∈ S, i ≠ j) (hd : ∀ j ∈ S, Nat.dist i.val j.val ≤ m)
    (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) :
    (∑ j ∈ S, w (Nat.dist i.val j.val)) ≤ 2 * ∑ t ∈ range m, w (t+1) := by
  let d (j : Fin p) := Nat.dist i.val j.val - 1
  have hp (j : Fin p) (hj : j ∈ S) : 0 < Nat.dist i.val j.val :=
    Nat.dist_pos_of_ne (fun he => hne j hj (Fin.ext he))
  have hm (j : Fin p) (hj : j ∈ S) : d j ∈ range m := by
    rw [mem_range]
    have := hd j hj
    have := hp j hj
    unfold d
    omega
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_le_sum fun t _ => ?_
  let A := S.filter fun j => d j = t
  have he (j : Fin p) (hj : j ∈ A) : Nat.dist i.val j.val = t + 1 := by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hj
    unfold d at h₂
    have := hp j h₁
    omega
  have hc : A.card ≤ 2 := by
    have hinj : Set.InjOn (fun j : Fin p => decide (j < i)) (A : Set (Fin p)) := by
      intro a ha b hb hab
      have ha' := he a ha
      have hb' := he b hb
      unfold Nat.dist at ha' hb'
      have hs : a < i ↔ b < i := by simpa using hab
      omega
    simpa using (card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj)
  calc
    _ = ∑ _ ∈ A, w (t+1) := sum_congr rfl fun j hj => congrArg w (he j hj)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw _)

private theorem exp_sum (m : ℕ) :
    25 * (∑ t ∈ range m, Real.exp (-25 * ((t+1 : ℕ) : ℝ))) +
      Real.exp (-25 * (m : ℝ)) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 25)
      (Real.exp_pos (-25 * ((m+1 : ℕ) : ℝ))).le
    rw [← Real.exp_add,
      show (25 : ℝ) + -25 * ((m+1 : ℕ) : ℝ) = -25 * m by push_cast; ring] at ht
    linarith

/-- The geometric tail needed after conditioning on a fixed mismatch set. -/
theorem exp_dist_sum_le (i : Fin p) :
    (∑ j ∈ univ.erase i, Real.exp (-25 * (Nat.dist i.val j.val : ℝ))) ≤ 1 / 8 := by
  have hd (j : Fin p) (_ : j ∈ univ.erase i) : Nat.dist i.val j.val ≤ p := by
    unfold Nat.dist
    omega
  refine (sum_dist_le i (univ.erase i) p (fun _ hj => (mem_erase.mp hj).1.symm) hd
    (fun t => Real.exp (-25 * (t : ℝ))) (fun _ => (Real.exp_pos _).le)).trans ?_
  linarith [exp_sum p, Real.exp_pos (-25 * (p : ℝ))]

end RandomQSAT
