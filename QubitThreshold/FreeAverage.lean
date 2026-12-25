/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.Local

/-! # Averaging the cost of freeing the selected sites

Each site occurs in the same number of subsets of the prescribed size.
This gives a lower bound on the sum of the freed dimensions, truncated
at zero before use in the mixed variation estimate.
-/

@[expose] public section

open Finset Module

namespace QubitThreshold
variable {V : Type} [DecidableEq V]

/-- Double counting incidences of a site with a subset of fixed size. -/
theorem sum_site_cost (E : Finset V) (z : V → ℝ) {r : ℕ}
    (hE : 0 < E.card) (hr : 1 ≤ r) :
    (∑ J ∈ E.powersetCard r, ∑ j ∈ J, z j) =
      ((E.card.choose r : ℝ) * (r / (E.card : ℝ))) * ∑ j ∈ E, z j := by
  have hcast : (0 : ℝ) < E.card := by exact_mod_cast hE
  have hc : ((E.card - 1).choose (r - 1) : ℝ) =
      (E.card.choose r : ℝ) * (r / (E.card : ℝ)) := by
    rw [← mul_div_assoc, eq_div_iff hcast.ne', mul_comm]
    have heq := Nat.add_one_mul_choose_eq (E.card - 1) (r - 1)
    rw [Nat.sub_add_cancel hE, Nat.sub_add_cancel hr] at heq
    exact_mod_cast heq
  calc
    _ = ∑ J ∈ E.powersetCard r, ∑ j ∈ E, if j ∈ J then z j else 0 := by
      refine sum_congr rfl fun J hJ => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hJ).1]
    _ = _ := by
      rw [sum_comm, Finset.mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' : ((E.powersetCard r).filter fun J => j ∈ J).card =
          (E.card - 1).choose (r - 1) := by
        simpa only [card_singleton, singleton_subset_iff] using
          card_filter_powersetCard_subset {j} E r (singleton_subset_iff.mpr hj)
            (by simpa only [card_singleton] using hr)
      rw [← sum_filter, sum_const, nsmul_eq_mul, hj', hc]

/-- Average the dimension cost over `r`-subsets, using nonnegativity to
retain the larger of the trivial and the linear lower bounds. -/
private theorem freed_average_dim (E : Finset V) (z : V → ℝ)
    (τ D M : ℝ) (r : ℕ) (f : Finset V → ℝ)
    (hE : 0 < E.card) (hD : 0 < D) (hr : 1 ≤ r)
    (hz : (∑ j ∈ E, z j) ≤ M - D + E.card * τ * M)
    (hn : ∀ J, 0 ≤ f J)
    (hf : ∀ J ⊆ E, D - 3 * (∑ j ∈ J, z j) - (4 : ℝ) ^ J.card * τ * M ≤ f J) :
    (E.card.choose r : ℝ) *
      max 0 (1 - 3 * (r : ℝ) / E.card * (M / D - 1) -
        (3 * (r : ℝ) + (4 : ℝ) ^ r) * τ * (M / D)) * D ≤
      ∑ J ∈ E.powersetCard r, f J := by
  have hc : (0 : ℝ) ≤ E.card.choose r := by positivity
  have he : (0 : ℝ) < E.card := by exact_mod_cast hE
  rw [mul_max_of_nonneg _ _ hc, mul_zero, max_mul_of_nonneg _ _ hD.le, zero_mul]
  refine max_le (sum_nonneg (fun J _ => hn J)) ?_
  calc
    _ = (E.card.choose r : ℝ) * D -
        3 * ((E.card.choose r : ℝ) * (r / (E.card : ℝ)) * (M - D + E.card * τ * M)) -
        (E.card.choose r : ℝ) * (4 ^ r * τ * M) := by field_simp; ring
    _ ≤ (E.card.choose r : ℝ) * D -
        3 * (∑ J ∈ E.powersetCard r, ∑ j ∈ J, z j) -
        (E.card.choose r : ℝ) * (4 ^ r * τ * M) := by
      rw [sum_site_cost E z hE hr]
      refine sub_le_sub (sub_le_sub_left ?_ _) le_rfl
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (by positivity))
        (by norm_num)
    _ = ∑ J ∈ E.powersetCard r, (D - 3 * (∑ j ∈ J, z j) - 4 ^ r * τ * M) := by
      simp only [sum_sub_distrib, sum_const, card_powersetCard, nsmul_eq_mul,
        ← Finset.mul_sum]
    _ ≤ _ := by
      refine sum_le_sum fun J hJ => ?_
      obtain ⟨hj, hcard⟩ := mem_powersetCard.mp hJ
      simpa only [hcard] using hf J hj

/-- The scalar recurrence obtained by averaging the free-site bounds
in the mixed variation sum. -/
theorem free_average (W : Sub V) (E : Finset V) (z : V → ℝ) (τ : ℝ)
    (Q k d : ℕ) (B : ℕ → ℝ)
    (hE : 0 < E.card) (hD : 0 < (finrank ℂ W : ℝ))
    (hB : ∀ r ∈ Icc 1 Q, 0 ≤ B r)
    (hcost :
      let D : ℝ := finrank ℂ W
      let M : ℝ := finrank ℂ (orbit E W)
      (∑ j ∈ E, z j) ≤ M - D + E.card * τ * M ∧
      ∀ J ⊆ E, D - 3 * (∑ j ∈ J, z j) - (4 : ℝ) ^ J.card * τ * M ≤
        (finrank ℂ (freed J W) : ℝ))
    (hgrowth : (finrank ℂ W : ℝ) + (∑ r ∈ Icc 1 Q, ((d : ℝ) / 2 ^ k) ^ r * B r *
      ∑ J ∈ E.powersetCard r, (finrank ℂ (freed J W) : ℝ)) ≤
        (finrank ℂ (orbit E W) : ℝ)) :
    let R := (finrank ℂ (orbit E W) : ℝ) / finrank ℂ W
    1 + ∑ r ∈ Icc 1 Q, ((E.card.choose r : ℝ) * ((d : ℝ) / 2 ^ k) ^ r) *
      max 0 (1 - 3 * (r : ℝ) / E.card * (R - 1) - (3 * (r : ℝ) + (4 : ℝ) ^ r) * τ * R) *
      B r ≤ R := by
  dsimp only at hcost ⊢
  apply (le_div_iff₀ hD).mpr
  rw [add_mul, one_mul, Finset.sum_mul]
  refine le_trans (add_le_add le_rfl ?_) hgrowth
  apply sum_le_sum
  intro r hr
  have h := freed_average_dim E z τ _ _ r
    (fun J => (finrank ℂ (freed J W) : ℝ)) hE hD (mem_Icc.mp hr).1 hcost.1
    (fun _ => Nat.cast_nonneg _) hcost.2
  have hbr := hB r hr
  have hfac : 0 ≤ ((d : ℝ) / 2 ^ k) ^ r * B r := by positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hfac)
  ring

end QubitThreshold
