/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFiberDefs
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Prediction from a prefix

The words are uniform on a fixed nonempty family. At a word in that family
every prefix has positive mass. The logarithms of the conditional probabilities
therefore telescope, including when we only have a single word.
-/

@[expose] public section

open QubitThreshold Finset

namespace RandomQSAT.Predictor

variable {q n : ℕ} {F : Finset (Word q (Fin n))} {x y : Word q (Fin n)}

/-- The words in the family whose first `j` letters agree with `x`. -/
def past (F : Finset (Word q (Fin n))) (j : ℕ) (x : Word q (Fin n)) :=
  F.filter fun y => ∀ i : Fin n, i.val < j → y i = x i

theorem mem_past {j : ℕ} :
    y ∈ past F j x ↔ y ∈ F ∧ ∀ i : Fin n, i.val < j → y i = x i :=
  mem_filter

theorem past_pos (j : ℕ) (hx : x ∈ F) : 0 < ((past F j x).card : ℝ) := by
  exact_mod_cast card_pos.mpr ⟨x, mem_past.mpr ⟨hx, fun _ _ => rfl⟩⟩

theorem past_eq {j : ℕ} (h : ∀ i : Fin n, i.val < j → x i = y i) :
    past F j x = past F j y := by
  ext z
  rw [mem_past, mem_past]
  exact and_congr_right fun _ => ⟨fun hz i hi => (hz i hi).trans (h i hi),
    fun hz i hi => (hz i hi).trans (h i hi).symm⟩

theorem past_succ (F : Finset (Word q (Fin n))) (i : Fin n) (x : Word q (Fin n)) :
    past F (i.val + 1) x = (past F i.val x).filter fun y => y i = x i := by
  ext y
  rw [mem_filter, mem_past, mem_past]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨⟨hy, fun j hj => h j (Nat.lt_succ_of_lt hj)⟩, h i (Nat.lt_succ_self _)⟩
  · rintro ⟨⟨hy, h⟩, he⟩
    refine ⟨hy, fun j hj => ?_⟩
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with heq | hlt
    · exact Fin.ext heq ▸ he
    · exact h j hlt

theorem past_all (hx : x ∈ F) : past F n x = {x} := by
  ext y
  rw [mem_past, mem_singleton]
  exact ⟨fun h => funext fun i => h.2 i i.isLt, by rintro rfl; exact ⟨hx, fun _ _ => rfl⟩⟩

/-- Conditional probability of the observed next letter. -/
noncomputable def nextProb (F : Finset (Word q (Fin n))) (i : Fin n) (x : Word q (Fin n)) :
    ℝ := (past F (i.val + 1) x).card / ((past F i.val x).card : ℝ)

theorem nextProb_pos (i : Fin n) (hx : x ∈ F) : 0 < nextProb F i x :=
  div_pos (past_pos _ hx) (past_pos _ hx)

theorem nextProb_le (i : Fin n) (hx : x ∈ F) : nextProb F i x ≤ 1 := by
  rw [nextProb, div_le_one (past_pos _ hx), past_succ]
  exact_mod_cast card_le_card (filter_subset _ _)

/-- Log likelihood gain against a uniform letter. -/
noncomputable def gain (F : Finset (Word q (Fin n))) (i : Fin n) (x : Word q (Fin n)) : ℝ :=
  Real.log (q * nextProb F i x)

/-- Gain accumulated on a subset of sites. -/
noncomputable def sample (F : Finset (Word q (Fin n))) (T : Finset (Fin n))
    (x : Word q (Fin n)) : ℝ :=
  ∑ i ∈ T, gain F i x

theorem gain_le (hq : 0 < q) (i : Fin n) (hx : x ∈ F) : gain F i x ≤ Real.log q :=
  Real.log_le_log (mul_pos (by positivity) (nextProb_pos i hx))
    (mul_le_of_le_one_right (by positivity) (nextProb_le i hx))

theorem gain_sum (hq : 0 < q) (hx : x ∈ F) :
    ∑ i, gain F i x = Real.log ((q : ℝ) ^ n / F.card) := by
  let f := fun j => Real.log (past F j x).card
  have hg (i : Fin n) : gain F i x = Real.log q + (f (i.val + 1) - f i.val) := by
    rw [gain, Real.log_mul (by positivity) (nextProb_pos i hx).ne', nextProb,
      Real.log_div (past_pos _ hx).ne' (past_pos _ hx).ne']
  have h₀ : past F 0 x = F := by simp [past]
  have h₁ : f n = 0 := by simp [f, past_all hx]
  have hf : 0 < F.card := card_pos.mpr ⟨x, hx⟩
  simp_rw [hg]
  rw [sum_add_distrib, Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j) n,
    sum_range_sub, h₁, Real.log_div (by positivity) (by positivity), Real.log_pow]
  simp [f, h₀, sub_eq_add_neg]

/-- Exchange the distinguished word and a word in its equivalence class. -/
theorem sum_swap_class {α : Type} [DecidableEq α] {A : Finset α} (s : α → Finset α)
    (hs : ∀ x ∈ A, s x ⊆ A) (hr : ∀ x ∈ A, ∀ y ∈ A, y ∈ s x ↔ x ∈ s y)
    (g : α → ℝ) :
    ∑ x ∈ A, ((s x).card : ℝ) * g x = ∑ y ∈ A, ∑ x ∈ s y, g x := by
  have hf (x : α) (hx : x ∈ A) : A.filter (· ∈ s x) = s x := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr (hs x hx)]
  calc
    _ = ∑ x ∈ A, ∑ y ∈ A, if y ∈ s x then g x else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter, hf x hx, sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      have h : A.filter (fun x => y ∈ s x) = s y := by
        exact (filter_congr fun x hx => hr x hx y hy).trans (hf y hy)
      rw [← sum_filter, h]

end RandomQSAT.Predictor
