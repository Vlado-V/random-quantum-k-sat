/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QRefreshMoment

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower tail for the number of good steps

Suppose fewer than 31 percent of the blocks are good. Then the changes
total at most `483 P n / k`, while their expected number is at least
`P ⌊1000 n / k⌋ / 2`. This choice of constants leaves enough slack to
absorb both rounding and the final sum of error probabilities.
-/

@[expose] public section
noncomputable section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT

variable {q n k P : ℕ}

private theorem refresh_few_changes (S : Fin P → Finset (Fin n))
    (hs : ∀ i, (S i).card = ⌊1000 * (n : ℝ) / k⌋₊)
    (x : Word q (Fin n)) (y : Fin P → Word q (Fin n))
    (h : ((refreshGood k S x y).card : ℝ) < 31 / 100 * P) :
    (∑ i, ((refreshChanges (S i) x (y i)).card : ℝ)) ≤ 483 * P * (n / (k : ℝ)) := by
  let t : ℝ := n / (k : ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have h₁ (i : Fin P) : ((refreshChanges (S i) x (y i)).card : ℝ) ≤
      250 * t + if i ∈ refreshGood k S x y then 750 * t else 0 := by
    by_cases hi : i ∈ refreshGood k S x y
    · rw [ite_eq_left hi]
      have hle : ((refreshChanges (S i) x (y i)).card : ℝ) ≤ (S i).card :=
        Nat.cast_le.mpr (card_filter_le _ _)
      rw [hs] at hle
      apply (hle.trans (Nat.floor_le (by positivity))).trans
      unfold t
      exact le_of_eq (by ring)
    · rw [ite_eq_right hi, add_zero]
      unfold t
      rw [← mul_div_assoc]
      exact le_of_not_ge (fun h' => hi (mem_filter.mpr ⟨mem_univ _, h'⟩))
  have hh := sum_le_sum (s := univ) (fun i _ => h₁ i)
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hh
  refine hh.trans ?_
  change _ ≤ 483 * P * t
  linarith [mul_le_mul_of_nonneg_right h.le ht, mul_nonneg (Nat.cast_nonneg P) ht]

private theorem refresh_cost (hk : 0 < k) (hn : k ≤ n) (P : ℕ) :
    (P : ℝ) * ((⌊1000 * (n : ℝ) / k⌋₊ : ℝ) * (-1 / 102)) -
      (483 * P * (n / (k : ℝ))) * (-1 / 50) ≤ -(P : ℝ) * (n / (k : ℝ)) / 10 := by
  have ht : 1 ≤ (n : ℝ) / k :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast hn)
  have hf : 999 * ((n : ℝ) / k) ≤ (⌊1000 * (n : ℝ) / k⌋₊ : ℝ) := by
    have hh := Nat.lt_floor_add_one (1000 * (n : ℝ) / k)
    rw [mul_div_assoc] at hh ⊢
    linarith
  have ht' : 0 ≤ (n : ℝ) / k := by positivity
  linarith [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg P), mul_nonneg (Nat.cast_nonneg P) ht']

theorem qprob_few_refreshGood (hq : 2 ≤ q) (hk : 0 < k) (hn : k ≤ n)
    (S : Fin P → Finset (Fin n)) (hs : ∀ i, (S i).card = ⌊1000 * (n : ℝ) / k⌋₊)
    (x : Word q (Fin n)) :
    qprob (fun y : Fin P → Word q (Fin n) =>
      ((refreshGood k S x y).card : ℝ) < 31 / 100 * P) ≤
        Real.exp (-(P : ℝ) * (n / (k : ℝ)) / 10) := by
  let f (y : Fin P → Word q (Fin n)) : ℝ :=
    ∏ i, Real.exp (((refreshChanges (S i) x (y i)).card : ℝ) * (-1 / 50))
  let a : ℝ := 483 * P * (n / (k : ℝ)) * (-1 / 50)
  have hpos (y) : 0 ≤ f y := prod_nonneg fun _ _ => (Real.exp_pos _).le
  refine le_trans (qprob_mono (Q := fun y => Real.exp a ≤ f y) ?_) ?_
  · intro y hy
    unfold f a
    rw [← Real.exp_sum, ← sum_mul, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_right (refresh_few_changes S hs x y hy) (by norm_num)
  · refine (qprob_markov f hpos (Real.exp_pos a)).trans ?_
    refine (div_le_div_of_nonneg_right (refresh_total_moment hq S hs x)
      (Real.exp_pos a).le).trans ?_
    rw [← Real.exp_sub, Real.exp_le_exp]
    exact refresh_cost hk hn P

end RandomQSAT
end
