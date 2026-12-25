/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QPatternRows
public import QubitThreshold.QProbProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closing a fixed word on a fresh support

A support meeting the marked sites in `j` places admits exactly `2 ^ j`
different rows on those sites, including the row without mismatches. The
probability that at least one of the independent rows works is estimated
to second order in their expected number.
-/

@[expose] public section

open QubitThreshold Finset
open scoped Classical BigOperators

namespace RandomQSAT.SubHit

variable {n k q r : ℕ} [NeZero q]

private def acceptable (f : Edge n k) (x : Word q (Fin n)) (S : Finset (Fin n))
    (a : Word q (Fin n)) : Prop :=
  ∃ W ∈ S.powerset, W ⊆ f.1 ∧ ∀ v ∈ f.1, a v = if v ∈ W then x v - 1 else x v

private theorem qprob_acceptable (hq : 2 ≤ q) (f : Edge n k) (x : Word q (Fin n))
    (S : Finset (Fin n)) :
    qprob (acceptable f x S) = (2 : ℝ) ^ (f.1 ∩ S).card / (q : ℝ) ^ k := by
  have he : (f.1.powerset.filter fun W => W ∈ S.powerset) = (f.1 ∩ S).powerset := by
    ext W
    simp only [mem_filter, mem_powerset, subset_inter_iff]
  calc
    _ = qprob (fun a : Fin 1 → Word q (Fin n) => HitRow (f, a) x 0 S.powerset) :=
      (qprob_coord (0 : Fin 1) (acceptable f x S)).symm
    _ = 𝔼 a : Fin 1 → Word q (Fin n),
        rowWeight (f, a) x 0 (fun W => if W ∈ S.powerset then 1 else 0) := by
      simp only [rowWeight_indicator hq, Fintype.expect_eq_sum_div_card, qprob_eq_sum]
    _ = _ := by
      rw [expect_rowWeight, ← sum_filter, he, sum_const, nsmul_eq_mul, mul_one,
        card_powerset, Nat.cast_pow, Nat.cast_ofNat]

private theorem qprob_hit_eq (f : Edge n k) (x : Word q (Fin n)) (S : Finset (Fin n)) :
    qprob (fun a : Fin r → Word q (Fin n) => hits (f, a) x S.powerset) =
      1 - (1 - qprob (acceptable f x S)) ^ r := by
  have he : qprob (fun a : Fin r → Word q (Fin n) => ¬hits (f, a) x S.powerset) =
      (1 - qprob (acceptable f x S)) ^ r := by
    calc
      _ = qprob (fun a : Fin r → Word q (Fin n) => ∀ l, ¬ acceptable f x S (a l)) :=
        qprob_congr fun a => not_exists
      _ = _ := by
        rw [qprob_pi (fun _ a => ¬acceptable f x S a)]
        simp only [qprob_not, prod_const, card_univ, Fintype.card_fin]
  rw [qprob_not] at he
  rw [← he, sub_sub_cancel]

private theorem quadratic_le_hit (r : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    r * p - (r * p) ^ 2 ≤ 1 - (1 - p) ^ r := by
  have he : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hb : (1 - p) ^ r ≤ 1 / (r * p + 1) := by
    calc
      _ ≤ Real.exp (-p) ^ r := pow_le_pow_left₀ (by linarith) he _
      _ = 1 / Real.exp (r * p) := by rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)
  apply le_trans _ (sub_le_sub_left hb 1)
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith [show 0 ≤ ((r : ℝ) * p) ^ 3 by positivity]

/-- Second-order lower bound for a fresh list of preferred rows. -/
theorem hit_given_support (hq : 2 ≤ q) (r : ℕ) (f : Edge n k)
    (x : Word q (Fin n)) (S : Finset (Fin n)) :
    (2 : ℝ) ^ (f.1 ∩ S).card / scale q r k -
        (4 : ℝ) ^ (f.1 ∩ S).card / (scale q r k) ^ 2 ≤
      qprob (fun a : Fin r → Word q (Fin n) => hits (f, a) x S.powerset) := by
  rw [qprob_hit_eq]
  refine le_trans (le_of_eq ?_) (quadratic_le_hit r (qprob_nonneg _) (qprob_le_one _))
  rw [qprob_acceptable hq, scale, ← show (2 : ℝ) ^ 2 = 4 by norm_num, ← pow_mul, mul_comm 2,
    pow_mul]
  simp only [div_eq_mul_inv, mul_inv, inv_inv, ← inv_pow]
  ring

end RandomQSAT.SubHit
