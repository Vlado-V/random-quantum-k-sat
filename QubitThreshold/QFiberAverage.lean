/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFiberSubmodular
public import QubitThreshold.FreeAverage

/-! # Averages of submodular functions over random sets

For a nested sequence of sets, the successive increments of a normalized
submodular function give additive weights that minorize its value on
every subset. Counting the occurrences of each site gives the required
bound for a uniform subset of fixed size.
-/

@[expose] public section
namespace RandomQSAT
open QubitThreshold Finset

variable {V : Type} [DecidableEq V] {k s n q : ℕ}

private theorem exists_minorant (f : Finset V → ℝ) (h0 : f ∅ = 0)
    (h : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) (S : Finset V) :
    ∃ w : V → ℝ, (∑ v ∈ S, w v) = f S ∧ ∀ T ⊆ S, (∑ v ∈ T, w v) ≤ f T := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, by simp [h0], fun T hT => ?_⟩
    simp [subset_empty.mp hT, h0]
  | @insert a S ha ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    let w' : V → ℝ := fun v => if v = a then f (insert a S) - f S else w v
    have hw'a : w' a = f (insert a S) - f S := ite_eq_left rfl
    have hs (T : Finset V) (hT : T ⊆ S) : (∑ v ∈ T, w' v) = ∑ v ∈ T, w v := by
      exact sum_congr rfl fun v hv => ite_eq_right (fun he : v = a => ha (he ▸ hT hv))
    refine ⟨w', by rw [sum_insert ha, hw'a, hs S (Subset.refl _), hw, sub_add_cancel], ?_⟩
    intro T hT
    by_cases hat : a ∈ T
    · have ht : T.erase a ⊆ S := by
        intro v hv
        exact (mem_insert.mp (hT (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
      have hcup : T ∪ S = insert a S := by
        refine Subset.antisymm (union_subset hT (subset_insert _ _)) ?_
        exact insert_subset (mem_union_left _ hat) subset_union_right
      have hcap : T ∩ S = T.erase a := by
        ext v
        rw [mem_inter, mem_erase]
        exact ⟨fun hv => ⟨fun h => ha (h ▸ hv.2), hv.1⟩,
          fun hv => ⟨hv.2, ht (mem_erase.mpr hv)⟩⟩
      have hstep := h T S
      rw [hcup, hcap] at hstep
      rw [← sum_erase_add _ _ hat, hw'a, hs _ ht]
      linarith only [hstep, hw' _ ht]
    · have ht : T ⊆ S := fun v hv =>
        (mem_insert.mp (hT hv)).resolve_left (fun he => hat (he ▸ hv))
      rw [hs _ ht]
      exact hw' _ ht

theorem submodular_subset_bound (f : Finset V → ℝ) (h0 : f ∅ = 0)
    (h : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) (S : Finset V) (hk : k ≤ S.card) :
    (S.card.choose k : ℝ) * (k / (S.card : ℝ)) * f S ≤ ∑ T ∈ S.powersetCard k, f T := by
  obtain ⟨w, hw, hw'⟩ := exists_minorant f h0 h S
  rcases eq_or_ne k 0 with rfl | hk'
  · simp [powersetCard_zero, h0]
  have hk0 := Nat.pos_of_ne_zero hk'
  rw [← hw, ← sum_site_cost S w (hk0.trans_le hk) hk0]
  exact sum_le_sum fun T hT => hw' T (mem_powersetCard.mp hT).1

private theorem sum_nested_subsets (U : Finset V) (hks : k ≤ s) (f : Finset V → ℝ) :
    (∑ S ∈ U.powersetCard s, ∑ T ∈ S.powersetCard k, f T) =
      ((U.card - k).choose (s - k) : ℝ) * ∑ T ∈ U.powersetCard k, f T := by
  calc
    _ = ∑ S ∈ U.powersetCard s, ∑ T ∈ U.powersetCard k, if T ⊆ S then f T else 0 := by
      refine sum_congr rfl fun S hS => ?_
      have hsub := (mem_powersetCard.mp hS).1
      have he : (U.powersetCard k).filter (fun T => T ⊆ S) = S.powersetCard k := by
        ext T
        rw [mem_filter, mem_powersetCard, mem_powersetCard]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hsub, h.2⟩, h.1⟩⟩
      rw [← sum_filter, he]
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun T hT => ?_
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
      rw [← sum_filter, sum_const, nsmul_eq_mul,
        card_filter_powersetCard_subset T U s hsub (hcard.trans_le hks), hcard]

/-- Averaging first over a larger set and then over a uniform subset
produces the same average as sampling the smaller set directly. -/
theorem submodular_average_bound (f : Finset V → ℝ) (h0 : f ∅ = 0)
    (h : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) (U : Finset V)
    (hks : k ≤ s) (hs : s ≤ U.card) :
    (k : ℝ) / s * ((∑ S ∈ U.powersetCard s, f S) / U.card.choose s) ≤
      (∑ T ∈ U.powersetCard k, f T) / U.card.choose k := by
  have hsub (S : Finset V) (hS : S ∈ U.powersetCard s) :
      (s.choose k : ℝ) * (k / (s : ℝ)) * f S ≤ ∑ T ∈ S.powersetCard k, f T := by
    have hcard := (mem_powersetCard.mp hS).2
    simpa only [hcard] using submodular_subset_bound f h0 h S (hks.trans_eq hcard.symm)
  have hsum := sum_le_sum hsub
  rw [← mul_sum, sum_nested_subsets U hks] at hsum
  have hc : (U.card.choose s : ℝ) * s.choose k =
      U.card.choose k * ((U.card - k).choose (s - k) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := U.card) hks
  have hn : (0 : ℝ) < U.card.choose s := Nat.cast_pos.mpr (Nat.choose_pos hs)
  have hm : (0 : ℝ) < U.card.choose k := Nat.cast_pos.mpr (Nat.choose_pos (hks.trans hs))
  have ht : (0 : ℝ) < (U.card - k).choose (s - k) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hs _))
  rw [← mul_div_assoc, div_le_div_iff₀ hn hm]
  apply le_of_mul_le_mul_left _ ht
  have hp := mul_le_mul_of_nonneg_left hsum hn.le
  linear_combination hp - ((k : ℝ) / s * (∑ S ∈ U.powersetCard s, f S)) * hc

end RandomQSAT
