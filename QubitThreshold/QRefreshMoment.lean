/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QRefreshSeparated

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration of changes on refreshed sites

The exponential moment of the total number of changes factors over the
steps, then over sites inside a step. With too few good steps even changing
every letter of every good block cannot bring the total near its mean.
-/

@[expose] public section
noncomputable section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT

variable {q n k P : ℕ}

private theorem refresh_letter_moment (hq : 2 ≤ q) (a : Fin q) :
    (∑ b : Fin q, if a ≠ b then Real.exp (-1 / 50) else 1) / (Fintype.card (Fin q) : ℝ) ≤
      Real.exp (-1 / 102) := by
  have he : Real.exp (-1 / 50) ≤ 50 / 51 := by
    rw [neg_div, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1 / 50)]
  have hc : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [Fintype.card_fin]
  calc
    _ ≤ (∑ b : Fin q, (50 / 51 + if a = b then 1 / 51 else (0 : ℝ))) / q := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun b _ => ?_) (by positivity)
      by_cases h : a = b
      · norm_num [h]
      · simpa only [h, not_false_eq_true, ite_true, ite_false, add_zero, ne_eq] using he
    _ ≤ 101 / 102 := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
        Fintype.sum_ite_eq, div_le_iff₀ (by linarith : (0 : ℝ) < q)]
      linarith
    _ ≤ _ := by linarith [Real.add_one_le_exp (-1 / 102)]

private theorem refresh_block_moment (hq : 2 ≤ q) (S : Finset (Fin n))
    (x : Word q (Fin n)) :
    (∑ y : Word q (Fin n), Real.exp (((refreshChanges S x y).card : ℝ) * (-1 / 50))) /
      (Fintype.card (Word q (Fin n)) : ℝ) ≤ Real.exp (S.card * (-1 / 102)) := by
  let f (v : Fin n) (a : Fin q) : ℝ :=
    if v ∈ S then if x v ≠ a then Real.exp (-1 / 50) else 1 else 1
  have hf (y : Word q (Fin n)) :
      Real.exp (((refreshChanges S x y).card : ℝ) * (-1 / 50)) = ∏ v, f v (y v) := by
    simp only [f, ← prod_filter, filter_mem_eq_inter, univ_inter, prod_const, refreshChanges, Real.exp_nat_mul]
  simp_rw [hf]
  rw [qprob_pi_product f]
  calc
    _ ≤ ∏ v : Fin n, if v ∈ S then Real.exp (-1 / 102) else 1 := by
      refine prod_le_prod₀ (fun v _ => div_nonneg (sum_nonneg fun a _ => ?_) (by positivity))
        (fun v _ => ?_)
      · unfold f
        split_ifs <;> positivity
      · by_cases hv : v ∈ S
        · simpa only [f, ite_eq_left hv] using refresh_letter_moment hq (x v)
        · simp only [f, ite_eq_right hv, sum_const, card_univ, nsmul_eq_mul, mul_one]
          exact div_le_one_of_le₀ le_rfl (by positivity)
    _ = _ := by rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const, Real.exp_nat_mul]

theorem refresh_total_moment (hq : 2 ≤ q) (S : Fin P → Finset (Fin n))
    {s : ℕ} (hs : ∀ i, (S i).card = s) (x : Word q (Fin n)) :
    (∑ y : Fin P → Word q (Fin n), ∏ i,
        Real.exp (((refreshChanges (S i) x (y i)).card : ℝ) * (-1 / 50))) /
      (Fintype.card (Fin P → Word q (Fin n)) : ℝ) ≤
        Real.exp (P * (s * (-1 / 102))) := by
  rw [qprob_pi_product (fun i y =>
    Real.exp (((refreshChanges (S i) x y).card : ℝ) * (-1 / 50)))]
  have hi (i : Fin P) := refresh_block_moment hq (S i) x
  simp_rw [hs] at hi
  refine (prod_le_prod₀ (fun i _ => div_nonneg
    (sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)) (fun i _ => hi i)).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin, Real.exp_nat_mul _ P]

end RandomQSAT
end
