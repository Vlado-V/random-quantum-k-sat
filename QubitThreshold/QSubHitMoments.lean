/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QCondEdge
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Moments of all masks confined to a marked set

For a support `f` the number of masks lying in `S` is `2 ^ |f ∩ S|`.
The first moment has a binomial lower bound obtained by counting subsets
of each size. The second moment is bounded by a constant when `k |S| ≤ n`.
-/

@[expose] public section

open Finset QubitThreshold
namespace RandomQSAT.SubHit

variable {k n j m : ℕ}

private theorem choose_ratio_ge (hj : j ≤ n) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a)
    (hs : a * n + j ≤ (m : ℝ) + 1) :
    a ^ j ≤ (m.choose j : ℝ) / n.choose j := by
  have he : (m : ℝ) + 1 ≤ ((m + 1 - j : ℕ) : ℝ) + j := by
    exact_mod_cast (show m + 1 ≤ m + 1 - j + j by omega)
  have hv : 0 < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc
    _ ≤ (((m + 1 - j : ℕ) : ℝ) / n) ^ j := by
      apply pow_le_pow_left₀ ha
      exact (le_div_iff₀ (by positivity)).2 (by linarith)
    _ = ((((m + 1 - j : ℕ) : ℝ) ^ j / j.factorial) /
        ((n : ℝ) ^ j / j.factorial)) := by rw [div_pow]; field_simp
    _ ≤ _ := div_le_div₀ (by positivity) (Nat.pow_le_choose j m)
      (Nat.cast_pos.mpr (Nat.choose_pos hj)) (Nat.choose_le_pow_div j n)

private theorem count_subsets (hj : j ≤ k) :
    (2 : ℝ) ^ j = ∑ l ∈ range (k + 1), (j.choose l : ℝ) := by
  rw [← one_add_one_eq_two, add_pow]
  simp only [one_pow, one_mul]
  refine sum_subset (range_mono (Nat.succ_le_succ hj)) ?_
  intro l _ h
  rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at h; omega), Nat.cast_zero]

/-- A uniform binomial lower bound allowing up to `k` previously selected sites. -/
theorem first_moment_ge (hk : k ≤ n) (hn : 0 < n) (S : Finset (Fin n))
    {a : ℝ} (ha : 0 ≤ a) (hs : a * n + k ≤ (S.card : ℝ) + 1) :
    (1 + a) ^ k ≤ (∑ f : Edge n k, (2 : ℝ) ^ (f.1 ∩ S).card) /
      Fintype.card (Edge n k) := by
  have he (f : Edge n k) :
      (2 : ℝ) ^ (f.1 ∩ S).card = ∑ j ∈ range (k + 1), ((f.1 ∩ S).card.choose j : ℝ) :=
    count_subsets ((card_le_card inter_subset_left).trans f.property.le)
  simp_rw [he]
  rw [sum_comm, Finset.sum_div, add_comm 1, add_pow]
  simp only [one_pow, mul_one]
  refine sum_le_sum fun j hj => ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [hypergeom_choose_mean hk S hjk]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact choose_ratio_ge (hjk.trans hk) hn ha
    ((add_le_add_right (Nat.cast_le.mpr hjk) _).trans hs)

/-- A constant loss per pair of rows, independent of `k` and `n`. -/
theorem second_moment_le (hk : k ≤ n) (hn : 0 < n) (S : Finset (Fin n))
    (hs : (S.card : ℝ) * k ≤ n) :
    (∑ f : Edge n k, (4 : ℝ) ^ (f.1 ∩ S).card) / Fintype.card (Edge n k) ≤
      Real.exp 3 := by
  let _ : Nonempty (Edge n k) := edge_nonempty hk
  have h := edge_contains_pow_le hk S ∅ (by simp : (∅ : Finset (Fin n)).card ≤ 0)
    le_rfl hn le_rfl (by norm_num : (0 : ℝ) ≤ 3)
  have he : (3 : ℝ) * S.card * k / n ≤ 3 :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  simpa [show (1 : ℝ) + 3 = 4 by norm_num] using h.trans
    (by simpa using Real.exp_le_exp.mpr he :
      _ ≤ Real.exp 3)

end RandomQSAT.SubHit
