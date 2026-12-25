/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QDifferentLaw
public import QubitThreshold.QMass

/-! # Summing over distinct rows and test words -/

@[expose] public section

open Finset
open scoped BigOperators
namespace RandomQSAT.Different

variable {n k q r p P : ℕ} [NeZero q] {c : ℝ}

private theorem erase_sum_le {d : ℕ} (i : Fin d) {f : Fin d → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ j, i ≠ j → f j ≤ b) :
    (∑ j ∈ univ.erase i, f j) ≤ d * b := by
  calc
    _ ≤ ∑ _j ∈ univ.erase i, b :=
      sum_le_sum fun j hj => h j (mem_erase.mp hj).1.symm
    _ ≤ ∑ _j : Fin d, b :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => hb)
    _ = d * b := by simp

theorem lin_nonneg {π : Masks n → ℝ} (hπ : IsLaw π) (x : Word q (Fin n)) :
    0 ≤ 𝔼 B : Clause n k q r, linB B x π :=
  expect_nonneg fun _ _ => sum_nonneg fun _ _ => mass_nonneg hπ _

private theorem rows_le (hc : 0 ≤ c)
    (x : Word q (Fin n)) {π : Masks n → ℝ} (hπ : IsLaw π)
    (A : Fin r → Fin r → ℝ)
    (hA : ∀ l m, l ≠ m → A l m ≤ c * 𝔼 B : Clause n k q r, rowB B x π l) :
    (∑ l, ∑ m ∈ univ.erase l, A l m) ≤
      r * c * 𝔼 B : Clause n k q r, linB B x π := by
  simp_rw [linB, expect_sum_comm, mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [mul_assoc]
  exact erase_sum_le l (mul_nonneg hc
    (expect_nonneg fun _ _ => mass_nonneg hπ _)) (hA l)

/-- Summing a fixed-family estimate over all ordered pairs costs one factor
of the row count and at most the number of test words plus one. -/
theorem aggregate (hc : 0 ≤ c) (hp : p ≤ P)
    (x : Fin p → Word q (Fin n)) (π : Fin p → Masks n → ℝ)
    (hπ : ∀ i, IsLaw (π i))
    (h : ∀ i j S T, 0 < π i S → 0 < π j T → ∀ l m : Fin r, l ≠ m →
      (𝔼 B : Clause n k q r,
        flag (HitRow B (x i) l S) * flag (HitRow B (x j) m T)) ≤
      c * 𝔼 B : Clause n k q r, flag (HitRow B (x i) l S)) :
    (∑ i, 𝔼 B : Clause n k q r, dupB B (x i) (π i)) +
    (∑ i, ∑ j ∈ univ.erase i, ∑ l, ∑ m ∈ univ.erase l,
      𝔼 B : Clause n k q r, rowB B (x i) (π i) l * rowB B (x j) (π j) m) ≤
    (((P : ℝ) + 1) * (r * c)) * ∑ i, 𝔼 B : Clause n k q r, linB B (x i) (π i) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  let U := (r : ℝ) * c * 𝔼 B : Clause n k q r, linB B (x i) (π i)
  have hU : 0 ≤ U :=
    mul_nonneg (by positivity) (lin_nonneg (hπ i) (x i))
  have hd : (𝔼 B : Clause n k q r, dupB B (x i) (π i)) ≤ U := by
    simp_rw [dupB, expect_sum_comm]
    apply rows_le hc (x i) (hπ i)
    intro l m hl
    exact shared (hπ i) (fun B : Clause n k q r => HitRow B (x i) l)
      (fun B => HitRow B (x i) m) (fun S hs => h i i S S hs hs l m hl)
  have hx (j : Fin p) : (∑ l, ∑ m ∈ univ.erase l,
      𝔼 B : Clause n k q r, rowB B (x i) (π i) l * rowB B (x j) (π j) m) ≤ U := by
    apply rows_le hc (x i) (hπ i)
    intro l m hl
    exact separate (hπ i) (hπ j) (fun B : Clause n k q r => HitRow B (x i) l)
      (fun B => HitRow B (x j) m) (fun S T hs ht => h i j S T hs ht l m hl)
  refine (add_le_add hd (erase_sum_le i hU (fun j _ => hx j))).trans ?_
  calc
    U + p * U ≤ U + P * U := by gcongr
    _ = _ := by unfold U; ring

end RandomQSAT.Different
