/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QCompareUnion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combining the words tested against a fresh clause

A two-term union estimate bounds the product of the single-word factors.
Write its error as an ordered sum over different words. Splitting row
pairs into equal and different rows then allows the two overlap estimates
to be used independently.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace RandomQSAT

namespace Compare

section Product

variable {I : Type} [DecidableEq I] {g L : I → ℝ}

private theorem one_sub_prod_le (h₀ : ∀ i, 0 ≤ g i) (h₁ : ∀ i, g i ≤ 1)
    (hL : ∀ i, 1 - g i ≤ L i) (S : Finset I) :
    1 - ∏ i ∈ S, g i ≤ ∑ i ∈ S, L i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have hs := sum_nonneg (s := S) (fun i _ => (sub_nonneg.mpr (h₁ i)).trans (hL i))
    have hu := (mul_le_mul_of_nonneg_left ih (h₀ i)).trans (mul_le_of_le_one_left hs (h₁ i))
    linarith only [hu, hL i]

theorem product_lower [Fintype I] (h₀ : ∀ i, 0 ≤ g i) (h₁ : ∀ i, g i ≤ 1)
    (hL : ∀ i, 1 - g i ≤ L i) (S : Finset I) :
    ∑ i ∈ S, (1 - g i - ∑ j ∈ univ.erase i, L i * L j) ≤ 1 - ∏ i ∈ S, g i := by
  have hn (i) := (sub_nonneg.mpr (h₁ i)).trans (hL i)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi, ← mul_sum]
    have hsub : S ⊆ univ.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hj hi, mem_univ _⟩
    have hh := (one_sub_prod_le h₀ h₁ hL S).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hn j)
    have hm := (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (h₁ i))).trans
      (mul_le_mul_of_nonneg_right (hL i) (sum_nonneg fun j _ => hn j))
    linarith only [hm, ih]

end Product

variable {n k q r p : ℕ} [NeZero q]
    {x : Fin p → Word q (Fin n)} {π : Fin p → Masks n → ℝ} {a : ℝ}

theorem product_bound (B : Clause n k q r) {g : Fin p → ℝ}
    (hg : ∀ i, Factor B (x i) (π i) a (g i)) :
    ∏ i, g i ≤ 1 - a * (∑ i, linB B (x i) (π i)) -
      (1/8) * (∑ i, sqB B (x i) (π i)) + (∑ i, dupB B (x i) (π i)) +
        ∑ i, ∑ j ∈ univ.erase i, linB B (x i) (π i) * linB B (x j) (π j) := by
  have hu := product_lower (fun i => (hg i).nonneg) (fun i => (hg i).le_one)
    (fun i => (hg i).lin) univ
  have hl := sum_le_sum (s := univ) fun i _ => (hg i).gain
  rw [sum_sub_distrib] at hu
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hl
  linarith only [hu, hl]

/-- Split the mixed term by whether the words use the same physical row. -/
theorem mixed_rows (x y : Word q (Fin n)) (π σ : Masks n → ℝ) (B : Clause n k q r) :
    linB B x π * linB B y σ =
      (∑ l, rowB B x π l * rowB B y σ l) +
      ∑ l, ∑ m ∈ univ.erase l, rowB B x π l * rowB B y σ m := by
  rw [linB, linB, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum, add_sum_erase _ (fun m => rowB B x π l * rowB B y σ m) (mem_univ l)]

theorem mixed_expect (x : Fin p → Word q (Fin n)) (π : Fin p → Masks n → ℝ) :
    (𝔼 B : Clause n k q r, ∑ i, ∑ j ∈ univ.erase i,
      linB B (x i) (π i) * linB B (x j) (π j)) =
      (∑ i, ∑ j ∈ univ.erase i, ∑ l, 𝔼 B : Clause n k q r,
        rowB B (x i) (π i) l * rowB B (x j) (π j) l) +
      (∑ i, ∑ j ∈ univ.erase i, ∑ l, ∑ m ∈ univ.erase l,
        𝔼 B : Clause n k q r, rowB B (x i) (π i) l * rowB B (x j) (π j) m) := by
  simp only [mixed_rows, sum_add_distrib, expect_add_distrib, expect_sum_comm]

theorem expect_bound {c : ℝ} {g : Clause n k q r → Fin p → ℝ}
    (hk : k ≤ n)
    (hg : ∀ B i, Factor B (x i) (π i) a (g B i))
    (hsame : (∑ i, ∑ j ∈ univ.erase i, ∑ l, 𝔼 B : Clause n k q r,
      rowB B (x i) (π i) l * rowB B (x j) (π j) l) ≤
        (1 / 8 : ℝ) * ∑ i, 𝔼 B : Clause n k q r, sqB B (x i) (π i))
    (hdiff : (∑ i, 𝔼 B : Clause n k q r, dupB B (x i) (π i)) +
      (∑ i, ∑ j ∈ univ.erase i, ∑ l, ∑ m ∈ univ.erase l,
        𝔼 B : Clause n k q r, rowB B (x i) (π i) l * rowB B (x j) (π j) m) ≤
      c * ∑ i, 𝔼 B : Clause n k q r, linB B (x i) (π i)) :
    (𝔼 B : Clause n k q r, ∏ i, g B i) ≤
      1 + (-a + c) * ∑ i, 𝔼 B : Clause n k q r, linB B (x i) (π i) := by
  have : Nonempty (Edge n k) := edge_nonempty hk
  have h := expect_le_expect (s := univ) fun B _ => product_bound B (hg B)
  rw [expect_add_distrib, mixed_expect, expect_add_distrib, expect_sub_distrib,
    expect_sub_distrib, Fintype.expect_const, ← mul_expect, ← mul_expect,
    expect_sum_comm, expect_sum_comm, expect_sum_comm] at h
  linarith only [h, hsame, hdiff]

theorem lin_sum_nonneg (k r : ℕ) (x : Fin p → Word q (Fin n))
    (π : Fin p → Masks n → ℝ) (hπ : ∀ i, IsLaw (π i)) :
    0 ≤ ∑ i, 𝔼 B : Clause n k q r, linB B (x i) (π i) :=
  sum_nonneg fun i _ => expect_nonneg fun B _ => lin_nonneg (hπ i) B (x i)

end Compare

end RandomQSAT
end
