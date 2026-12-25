/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QPatternRows
public import QubitThreshold.QCondEdge

/-!
# The first moment of the number of matching rows

Average over the support after evaluating each row. Its probability of
matching a fixed mask is the probability that the support contains the
mask, divided by the number of local words. Summing over all rows gives
the reciprocal of the density scale as the common factor.
-/

@[expose] public section

open QubitThreshold Finset
open scoped Classical BigOperators

namespace RandomQSAT

variable {n k q r : ℕ} [NeZero q]

theorem expect_rowWeight_clause (hk : k ≤ n) (x : Word q (Fin n)) (l : Fin r)
    (b : Finset (Fin n) → ℝ) :
    (𝔼 B : Clause n k q r, rowWeight B x l b) =
      (∑ W : Finset (Fin n), ((k.choose W.card : ℝ) / n.choose W.card) * b W) / (q:ℝ)^k := by
  unfold rowWeight
  rw [expect_sum_comm, sum_div]
  apply sum_congr rfl
  intro W _
  rw [expect_ite_matchMask x l W (fun _ => b W), ← qprob_edge_contains hk W,
    Fintype.expect_eq_sum_div_card, qprob_eq_sum, div_mul_eq_mul_div, sum_mul]
  simp only [ite_mul, one_mul, zero_mul]

theorem expect_sum_rowWeight (hk : k ≤ n) (x : Word q (Fin n)) (b : Finset (Fin n) → ℝ) :
    (𝔼 B : Clause n k q r, ∑ l, rowWeight B x l b) =
      1 / scale q r k * ∑ W, ((k.choose W.card:ℝ) / n.choose W.card) * b W := by
  simp only [expect_sum_comm, expect_rowWeight_clause hk, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, scale, one_div_div, div_mul_eq_mul_div, mul_div_assoc]

theorem expect_linB (hq : 2 ≤ q) (hk : k ≤ n) (x : Word q (Fin n)) (π : Masks n → ℝ) :
    (𝔼 B : Clause n k q r, linB B x π) =
      1 / scale q r k * ∑ W : Finset (Fin n),
        ((k.choose W.card:ℝ) / n.choose W.card) * mass π (fun S => W ∈ S) := by
  simp only [linB, rowB_eq_rowWeight hq, expect_sum_rowWeight hk]

/-- If only early masks occur then the exact coefficient is the early mask rate. -/
theorem expect_linB_early (hq : 2 ≤ q) (hk : k ≤ n) (x : Word q (Fin n))
    (π : Masks n → ℝ) (U : Finset (Fin n))
    (hs : ∀ S, π S ≠ 0 → ∀ W ∈ S, early k U W) :
    (𝔼 B : Clause n k q r, linB B x π) =
      1 / scale q r k * ∑ W, maskRate k U W * mass π (fun S => W ∈ S) := by
  rw [expect_linB hq hk]
  congr 1
  apply sum_congr rfl
  intro W _
  by_cases hw : early k U W
  · rw [maskRate, ite_eq_left hw]
  · have hz : mass π (fun S => W ∈ S) = 0 := by
      apply mass_eq_zero
      intro S hS
      by_contra hne
      exact hw (hs S hne W hS)
    rw [hz, mul_zero, mul_zero]

theorem expect_linB_pointLaw (hq : 2 ≤ q) (hk : k ≤ n) (x : Word q (Fin n)) (S : Masks n) :
    (𝔼 B : Clause n k q r, linB B x (pointLaw S)) =
      1 / scale q r k * ∑ W ∈ S, ((k.choose W.card:ℝ) / n.choose W.card) := by
  rw [expect_linB hq hk]
  simp only [mass_pointLaw, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]

end RandomQSAT
