/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSeparationDistance

/-! # A lower bound on the number of eligible sites -/

@[expose] public section

open Finset
namespace RandomQSAT

variable {q n k p : ℕ} {x : Fin p → Word q (Fin n)}

/-- Sites at which two words differ. -/
def differences (x y : Word q (Fin n)) : Finset (Fin n) :=
  univ.filter fun v => x v ≠ y v

@[simp] theorem mem_differences {a b : Word q (Fin n)} {v : Fin n} :
    v ∈ differences a b ↔ a v ≠ b v := by simp [differences]

theorem mem_eligible_iff {i : Fin p} {v : Fin n} :
    v ∈ eligible k x i ↔ ∀ j : Fin p,
      ((differences (x i) (x j)).card : ℝ) ≤ 1000 * cutoff k * n / k → x i v = x j v := by
  simp [eligible, differences]

/-- Only indices within distance `4H` remove sites from the eligible set. -/
theorem close_dist_le (hk : 0 < k) (hn : 0 < n) (hx : SeparatedWords k x) {i j : Fin p}
    (hij : i ≠ j) (h : ((differences (x i) (x j)).card : ℝ) ≤ 1000 * cutoff k * n / k) :
    Nat.dist i.val j.val ≤ 4 * cutoff k := by
  have h₀ := (div_le_div_iff_of_pos_right (by positivity : 0 < (k : ℝ))).mp
    ((hx i j hij).trans h)
  have h₁ := (mul_le_mul_iff_left₀ (by positivity : 0 < (n : ℝ))).mp h₀
  exact_mod_cast (by linarith : (Nat.dist i.val j.val : ℝ) ≤ 4 * (cutoff k : ℝ))

/-- Eligibility removes at most `8H` sets of at most `1000 H n / k` sites each. -/
theorem eligible_card (hk : 0 < k) (hn : 0 < n) (hx : SeparatedWords k x) (i : Fin p) :
    (1 - 8000 * (cutoff k : ℝ)^2 / k) * n ≤ ((eligible k x i).card : ℝ) := by
  classical
  let D := fun j => differences (x i) (x j)
  let b := (1000 : ℝ) * cutoff k * n / k
  let J := (univ.erase i).filter fun j => ((D j).card : ℝ) ≤ b
  have hne (j : Fin p) (hj : j ∈ J) : i ≠ j :=
    (mem_erase.mp (mem_filter.mp hj).1).1.symm
  have hd (j : Fin p) (hj : j ∈ J) : Nat.dist i.val j.val ≤ 4 * cutoff k :=
    close_dist_le hk hn hx (hne j hj) (mem_filter.mp hj).2
  have hc : (J.card : ℝ) ≤ 2 * (4 * (cutoff k : ℝ)) := by
    simpa using sum_dist_le i J (4 * cutoff k) hne hd (fun _ => 1) (fun _ => zero_le_one)
  have hs : (eligible k x i)ᶜ ⊆ J.biUnion D := by
    intro v hv
    have h := mem_compl.mp hv
    rw [mem_eligible_iff] at h
    push Not at h
    obtain ⟨j, hj, hneq⟩ := h
    have hji : j ≠ i := fun he => hneq (by rw [he])
    exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_erase.mpr ⟨hji, mem_univ _⟩, hj⟩,
      mem_differences.mpr hneq⟩
  have hb : (((eligible k x i)ᶜ).card : ℝ) ≤ (2 * (4 * cutoff k)) * b := by
    calc
      _ ≤ ∑ j ∈ J, ((D j).card : ℝ) := by
        exact_mod_cast (card_le_card hs).trans card_biUnion_le
      _ ≤ ∑ _ ∈ J, b := sum_le_sum fun _ hj => (mem_filter.mp hj).2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (by unfold b; positivity)
  have htotal : (((eligible k x i)ᶜ).card : ℝ) + (eligible k x i).card = n := by
    exact_mod_cast (card_compl_add_card (eligible k x i)).trans (Fintype.card_fin n)
  unfold b at hb
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb, htotal]

theorem eligible_card_lower (hk : 0 < k) (hn : k ≤ n) (hsep : SeparatedWords k x) (i : Fin p) :
    (1 - 8000 * (cutoff k : ℝ)^2 / k) * n ≤ ((eligible k x i).card : ℝ) :=
  eligible_card hk (hk.trans_le hn) hsep i

end RandomQSAT
