/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFiniteQubitProjection

/-!
# Binary projections sampled without replacement

Expose the coordinates of a support in order. A projection only decreases
the logarithm of the size, and the bound on the number of remaining sites
is uniform in the preceding choices.
-/

@[expose] public section
open QubitThreshold Finset
namespace RandomQSAT.BinaryProjection

variable {V : Type} [DecidableEq V]

private theorem split_one (U : Finset V) (m : ℕ) (f : Finset V → ℝ) :
    (∑ i ∈ U, ∑ B ∈ (U.erase i).powersetCard m, f (insert i B)) =
      ((m : ℝ) + 1) * ∑ C ∈ U.powersetCard (m + 1), f C := by
  calc
    _ = ∑ C ∈ U.powersetCard (m + 1), ∑ _ ∈ C, f C := by
      rw [sum_sigma' (σ := fun _ => Finset V), sum_sigma' (σ := fun _ => V)]
      refine sum_nbij' (fun x => ⟨insert x.fst x.snd, x.fst⟩)
        (fun x => ⟨x.snd, x.fst.erase x.snd⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨i, B⟩ h
        simp only [mem_sigma, mem_powersetCard, subset_erase] at h ⊢
        exact ⟨⟨insert_subset h.1 h.2.1.1, by rw [card_insert_of_notMem h.2.1.2, h.2.2]⟩,
          mem_insert_self _ _⟩
      · rintro ⟨C, i⟩ h
        simp only [mem_sigma, mem_powersetCard] at h ⊢
        exact ⟨h.1.1 h.2, erase_subset_erase i h.1.1,
          by rw [card_erase_of_mem h.2, h.1.2, Nat.add_sub_cancel]⟩
      · rintro ⟨i, B⟩ h
        simp only [mem_sigma, mem_powersetCard, subset_erase] at h
        simp only [erase_insert h.2.1.2]
      · rintro ⟨C, i⟩ h
        simp only [mem_sigma] at h
        simp only [insert_erase h.2]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun C hC => ?_
      rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hC).2, Nat.cast_add_one]

private theorem choose_step {n m : ℕ} (hn : 1 ≤ n) :
    ((n - 1).choose m : ℝ) * n = (n.choose (m + 1) : ℝ) * ((m : ℝ) + 1) := by
  have h := Nat.add_one_mul_choose_eq (n - 1) m
  rw [Nat.sub_add_cancel hn, mul_comm n] at h
  exact_mod_cast h

variable [Fintype V]

/-- Iterating the one-site bound on a uniformly chosen set of sites. -/
theorem sum_proj_subsets (U : Finset V) {F : Finset (Word 2 V)} {m : ℕ} {t : ℝ}
    (hF : F.Nonempty) (hm : m ≤ U.card) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : Real.log F.card ≤ 2 * Real.log 2 * ((U.card : ℝ) - m) * t) :
    (U.card.choose m : ℝ) * (1 - t)^m * F.card ≤
      ∑ B ∈ U.powersetCard m, ((proj F B).card : ℝ) := by
  induction m generalizing U F with
  | zero => simp [powersetCard_zero, proj_empty]
  | succ m ih =>
    have hn : 1 ≤ U.card := by omega
    have hlog : Real.log F.card ≤ 2 * Real.log 2 * U.card * t :=
      hd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _))
          (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))) ht)
    have hsite := sum_proj_ge U hF hlog
    have hi (i : V) (hiU : i ∈ U) :
        ((U.card - 1).choose m : ℝ) * (1 - t)^m * (proj F {i}).card ≤
          ∑ B ∈ (U.erase i).powersetCard m, ((proj F (insert i B)).card : ℝ) := by
      have hp : (proj F {i}).Nonempty := hF.image _
      have hs : m ≤ (U.erase i).card := by rw [card_erase_of_mem hiU]; omega
      have he : Real.log (proj F {i}).card ≤ Real.log F.card :=
        Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr hp)) (Nat.cast_le.mpr card_image_le)
      have hbound : Real.log (proj F {i}).card ≤
          2 * Real.log 2 * (((U.erase i).card : ℝ) - m) * t := by
        rw [card_erase_of_mem hiU, Nat.cast_sub hn, Nat.cast_one, sub_sub,
          add_comm (1 : ℝ), ← Nat.cast_add_one]
        exact he.trans hd
      simpa only [proj_union, singleton_union, card_erase_of_mem hiU] using
        ih (U.erase i) hp hs hbound
    have hsum := sum_le_sum hi
    rw [← mul_sum, split_one U m (fun B => ((proj F B).card : ℝ))] at hsum
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) + 1 by positivity)
    have hnonneg : 0 ≤ ((U.card - 1).choose m : ℝ) * (1 - t)^m :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr ht') _)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsite hnonneg).trans hsum)
    have hchoose := choose_step (m := m) hn
    rw [pow_succ]
    apply le_of_eq
    linear_combination -(1 - t)^m * (1 - t) * (F.card : ℝ) * hchoose

/-- Uniform supports on the full set of sites. -/
theorem sum_proj_edges {k n : ℕ} {F : Finset (Word 2 (Fin n))} {t : ℝ}
    (hF : F.Nonempty) (hk : k ≤ n) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : Real.log F.card ≤ 2 * Real.log 2 * ((n : ℝ) - k) * t) :
    (Fintype.card (Edge n k) : ℝ) * (1 - t)^k * F.card ≤
      ∑ T : Edge n k, ((proj F T.1).card : ℝ) := by
  rw [edge_card]
  have h := sum_proj_subsets univ hF (m := k) (by simpa using hk) ht ht' (by simpa using hd)
  simp only [card_univ, Fintype.card_fin] at h
  exact h.trans_eq (sum_subtype ((univ : Finset (Fin n)).powersetCard k)
    (fun _ => by simp [mem_powersetCard]) (fun T => ((proj F T).card : ℝ)))

end RandomQSAT.BinaryProjection
