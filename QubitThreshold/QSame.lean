/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSameBasic
public import QubitThreshold.QPatternRows
public import QubitThreshold.QSeparation

/-!
# Interactions from a common physical row

A shared row can realize different masks for two test words. We bound the
product by two directed contributions, using mask weight `(1/2)^|W|`.
For each first mask, the row probability is constant over supports
containing that mask, so the separation estimate applies after conditioning.
-/

@[expose] public section

open QubitThreshold Finset
open scoped Classical BigOperators

namespace RandomQSAT

variable {n k q r p : ℕ} [NeZero q]

namespace SameRow

/-- The directed term from a fixed first word, with the support ratio
in place of the ratio of mask weights. -/
noncomputable def charge (B : Clause n k q r) (a d : Word q (Fin n)) (l : Fin r)
    (b : Finset (Fin n) → ℝ) : ℝ :=
  ∑ W, b W ^ 2 * (if matchMask B a l W then overlapRatio a d W B.1.val else 0)

theorem charge_nonneg (B : Clause n k q r) (a d : Word q (Fin n)) (l : Fin r)
    (b : Finset (Fin n) → ℝ) : 0 ≤ charge B a d l b := by
  refine sum_nonneg fun W _ => mul_nonneg (sq_nonneg _) ?_
  split
  · exact overlapRatio_nonneg _ _ _ _
  · exact le_rfl

theorem charge_of_matchMask {B : Clause n k q r} {a : Word q (Fin n)}
    {l : Fin r} {W : Finset (Fin n)} (hq : 2 ≤ q) (ha : matchMask B a l W)
    (d : Word q (Fin n)) (b : Finset (Fin n) → ℝ) :
    charge B a d l b = b W ^ 2 * overlapRatio a d W B.1.val := by
  have h := rowWeight_of_matchMask hq ha (fun Y => b Y ^ 2 * overlapRatio a d Y B.1.val)
  simpa only [charge, rowWeight, mul_ite, mul_zero] using h

/-- The pointwise estimate allows arbitrary real mask weights. -/
theorem pair (hq : 2 ≤ q) (B : Clause n k q r) (a d : Word q (Fin n)) (l : Fin r)
    (b c : Finset (Fin n) → ℝ) :
    2 * (rowWeight B a l b * rowWeight B d l c) ≤ charge B a d l b + charge B d a l c := by
  have hz := add_nonneg (charge_nonneg B a d l b) (charge_nonneg B d a l c)
  by_cases ha : ∃ W, matchMask B a l W
  · obtain ⟨W, ha⟩ := ha
    by_cases hd : ∃ Y, matchMask B d l Y
    · obtain ⟨Y, hd⟩ := hd
      rw [rowWeight_of_matchMask hq ha, rowWeight_of_matchMask hq hd,
        charge_of_matchMask hq ha, charge_of_matchMask hq hd]
      exact (weighted_pair (by positivity : 0 < (1/2 : ℝ)^W.card)
        (by positivity : 0 < (1/2 : ℝ)^Y.card) (b W) (c Y)).trans
          (add_le_add (mul_le_mul_of_nonneg_left (matchMask_ratio_le hq ha hd) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (matchMask_ratio_le hq hd ha) (sq_nonneg _)))
    · rw [rowWeight_of_no_matchMask hd, mul_zero, mul_zero]
      exact hz
  · rw [rowWeight_of_no_matchMask ha, zero_mul, mul_zero]
    exact hz

variable {x : Fin p → Word q (Fin n)}

/-- For a specified mask, the row costs the same factor `q^(-k)` on
every support which contains the mask. -/
theorem match_average (hk : 0 < k) (hkn : k ≤ n) (hcut : 2 * cutoff k ≤ k)
    (hx : SeparatedWords k x) (i : Fin p) (l : Fin r) {W : Finset (Fin n)}
    (he : W ⊆ eligible k x i) (hw : W.card ≤ cutoff k) :
    (∑ j ∈ univ.erase i, 𝔼 B : Clause n k q r,
      if matchMask B (x i) l W then overlapRatio (x i) (x j) W B.1.val else 0) ≤
      (1 / 8 : ℝ) * (𝔼 B : Clause n k q r, if matchMask B (x i) l W then (1 : ℝ) else 0) := by
  calc
    _ = (∑ j ∈ univ.erase i, 𝔼 f : Edge n k,
          if W ⊆ f.val then overlapRatio (x i) (x j) W f.val else 0) / (q : ℝ)^k := by
        rw [sum_div]
        exact sum_congr rfl fun j _ =>
          expect_ite_matchMask (x i) l W (fun f => overlapRatio (x i) (x j) W f.val)
    _ ≤ ((1 / 8 : ℝ) * (𝔼 f : Edge n k, if W ⊆ f.val then (1 : ℝ) else 0)) / (q : ℝ)^k :=
        div_le_div_of_nonneg_right (overlapRatio_sum_le hk hkn hcut hx i he hw) (by positivity)
    _ = _ := by
        rw [mul_div_assoc, expect_ite_matchMask (x i) l W (fun _ => 1)]

theorem average (hq : 2 ≤ q) (hk : 0 < k) (hkn : k ≤ n) (hcut : 2 * cutoff k ≤ k)
    (hx : SeparatedWords k x) (i : Fin p) (l : Fin r) (b : Finset (Fin n) → ℝ)
    (hb : ∀ W, b W ≠ 0 → W ⊆ eligible k x i ∧ W.card ≤ cutoff k) :
    (∑ j ∈ univ.erase i, 𝔼 B : Clause n k q r, charge B (x i) (x j) l b) ≤
      (1 / 8 : ℝ) * (𝔼 B : Clause n k q r, rowWeight B (x i) l b ^ 2) := by
  have hs (B : Clause n k q r) :
      rowWeight B (x i) l b ^ 2 =
        ∑ W, b W ^ 2 * (if matchMask B (x i) l W then (1 : ℝ) else 0) := by
    rw [rowWeight_sq hq]
    simp only [rowWeight, mul_ite, mul_one, mul_zero]
  simp only [charge, hs, expect_sum_comm, ← mul_expect]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun W _ => ?_
  rw [← mul_sum, mul_left_comm (1 / 8 : ℝ)]
  by_cases h : b W = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (match_average hk hkn hcut hx i l (hb W h).1
      (hb W h).2) (sq_nonneg _)

end SameRow

/-- The ordered sum of overlaps from the same physical row costs at most
one eighth of the expected sum of squared row masses. -/
theorem same_row_bound {x : Fin p → Word q (Fin n)} {π : Fin p → Masks n → ℝ}
    (r : ℕ) (hq : 2 ≤ q) (hk : 0 < k) (hkn : k ≤ n)
    (hcut : 2 * cutoff k ≤ k) (hx : SeparatedWords k x)
    (hπ : ∀ i S, π i S ≠ 0 → ∀ W ∈ S, W ⊆ eligible k x i ∧ W.card ≤ cutoff k) :
    (∑ i, ∑ j ∈ univ.erase i, ∑ l, 𝔼 B : Clause n k q r,
      rowB B (x i) (π i) l * rowB B (x j) (π j) l) ≤
      (1 / 8 : ℝ) * ∑ i, 𝔼 B : Clause n k q r, sqB B (x i) (π i) := by
  let b (i : Fin p) (W : Finset (Fin n)) := mass (π i) fun S => W ∈ S
  have hb (i : Fin p) (W : Finset (Fin n)) (h : b i W ≠ 0) :
      W ⊆ eligible k x i ∧ W.card ≤ cutoff k := by
    by_contra hn
    apply h
    refine mass_eq_zero fun S hw => ?_
    by_contra hne
    exact hn (hπ i S hne W hw)
  simp only [sqB, rowB_eq_rowWeight hq]
  exact SameRow.sum_rows (fun B i l => rowWeight B (x i) l (b i))
    (fun B i j l => SameRow.charge B (x i) (x j) l (b i)) (1 / 8)
    (fun B i j l => SameRow.pair hq B (x i) (x j) l (b i) (b j))
    (fun i l => SameRow.average hq hk hkn hcut hx i l (b i) (hb i))

end RandomQSAT
