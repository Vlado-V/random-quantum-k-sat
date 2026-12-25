/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QBoundaryActivity

/-!
# Total logarithmic cost at the boundary

When a clause meets a near site, take it first in the Shearer estimate.
This leaves the ordinary factor at every other site. There are few such
clauses, so their total cost is negligible on the entropy scale.
-/

@[expose] public section

open QubitThreshold Finset
noncomputable section
namespace RandomQSAT.Boundary

variable {V I : Type} [DecidableEq V] [Fintype I]
    {e : I → Finset V} {H : Finset V} {i j : I} {v : V} {q k : ℕ} {L x t a : ℝ}

/-- Clause factor used to control the logarithmic derivative. -/
def charge (e : I → Finset V) (H : Finset V) (k : ℕ) (a : ℝ) (i : I) : ℝ :=
  if (e i ∩ nearSites e H).Nonempty then 4 * (4 * k) else a^k

variable [Fintype V]

omit [Fintype V] in
theorem near_size (hu : ∀ i, (e i).card = k) (eH : Finset V) :
    (nearSites e eH).card ≤ k * (boundaryClause e eH).card := by
  calc
    _ ≤ ∑ i ∈ boundaryClause e eH, (e i \ eH).card := card_biUnion_le
    _ ≤ ∑ _i ∈ boundaryClause e eH, k :=
      sum_le_sum fun i _ => (card_le_card sdiff_subset).trans_eq (hu i)
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

theorem small_degree (hm : Marked e k L x H) (h : Budget q k L x t a)
    (hv : v ∈ nearSites e H) : (degree e v : ℝ) ≤ L := by
  apply (hm.degree_le v (near_unmarked hv)).trans
  have hL := h.pos
  rw [div_le_iff₀ h.kpos, mul_comm L]
  exact mul_le_mul_of_nonneg_right
    (h.low.trans (by linarith [EntropyTools.cast_ge_two h.hk])) hL.le

theorem near_clause_count [DecidableEq I] (hm : Marked e k L x H)
    (hu : ∀ i, (e i).card = k) (h : Budget q k L x t a) :
    ((univ.filter fun i => (e i ∩ nearSites e H).Nonempty).card : ℝ) ≤
      (k : ℝ) * (boundaryClause e H).card * L := by
  let P := nearSites e H
  let J := fun v : V => univ.filter fun i => v ∈ e i
  have hs : (univ.filter fun i => (e i ∩ P).Nonempty) ⊆ P.biUnion J := by
    intro i hi
    obtain ⟨_, v, hv⟩ := mem_filter.mp hi
    obtain ⟨hvi, hvP⟩ := mem_inter.mp hv
    exact mem_biUnion.mpr ⟨v, hvP, mem_filter.mpr ⟨mem_univ _, hvi⟩⟩
  calc
    _ ≤ ((∑ v ∈ P, degree e v : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)
    _ = ∑ v ∈ P, (degree e v : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _v ∈ P, L := sum_le_sum fun _ hv => small_degree hm h hv
    _ = (P.card : ℝ) * L := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast near_size hu H) h.pos.le

variable [DecidableEq I]

theorem first_site (hm : Marked e k L x H) (hu : ∀ i, (e i).card = k)
    (h : Budget q k L x t a) (i : I) (hi : i ∈ (internal e H)ᶜ) :
    ∃ v ∈ e i \ H, site (nearSites e H) k a v *
      (∏ w ∈ (e i \ H).erase v, factor e H k a w i) ≤ charge e H k a i := by
  by_cases hb : i ∈ boundaryClause e H
  · obtain ⟨v, hv⟩ := retained hi
    have hn := near_of_short hb hv
    have hP : (e i ∩ nearSites e H).Nonempty :=
      ⟨v, mem_inter.mpr ⟨(mem_sdiff.mp hv).1, hn⟩⟩
    refine ⟨v, hv, ?_⟩
    rw [site, ite_eq_left hn, charge, ite_eq_left hP, short_prod hm hu hb hv, mul_comm 4 (4 * _)]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ h.lower (show k-2 ≤ k-1 by omega)).trans h.power) (by positivity)
  have hd := ordinary_disjoint hi hb
  rw [sdiff_eq_self_of_disjoint hd]
  by_cases hn : (e i ∩ nearSites e H).Nonempty
  · obtain ⟨v, hv⟩ := hn
    obtain ⟨hvi, hnv⟩ := mem_inter.mp hv
    refine ⟨v, hvi, ?_⟩
    rw [charge, ite_eq_left (show (e i ∩ nearSites e H).Nonempty from ⟨v, hv⟩),
      site, ite_eq_left hnv, ordinary_prod hb, site_prod_of_empty k a
        (no_second (hm.near i hd) hv), card_erase_of_mem hvi, hu, mul_comm 4 (4 * _)]
    exact mul_le_mul_of_nonneg_left h.power (by positivity)
  · obtain ⟨v, hv⟩ := retained hi
    have hvi := (mem_sdiff.mp hv).1
    refine ⟨v, hvi, ?_⟩
    rw [charge, ite_eq_right hn, ordinary_prod hb, mul_prod_erase _ _ hvi,
      site_prod_of_empty k a hn, hu]

omit [Fintype V] in
theorem charge_bound (h : Budget q k L x t a) (e : I → Finset V) (H : Finset V)
    (i : I) :
    weight e H q L i * charge e H k a i ≤
      1 / L * a^k +
        (if i ∈ boundaryClause e H then 4 * (4 * (k : ℝ)) else 0) +
        (if (e i ∩ nearSites e H).Nonempty then 1 / L * (4 * (4 * (k : ℝ))) else 0) := by
  have hL := h.pos
  have ha := h.apos
  by_cases hb : i ∈ boundaryClause e H
  · obtain ⟨v, hv⟩ := sdiff_nonempty.mpr (mem_filter.mp hb).2.1
    have hn : (e i ∩ nearSites e H).Nonempty :=
      ⟨v, mem_inter.mpr ⟨(mem_sdiff.mp hv).1, near_of_short hb hv⟩⟩
    rw [weight, charge, ite_eq_left hb, ite_eq_left hb, ite_eq_left hn, ite_eq_left hn]
    refine le_trans (mul_le_of_le_one_left (by positivity) h.small) ?_
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  rw [weight, ite_eq_right hb, ite_eq_right hb, add_zero, charge]
  split
  · exact le_add_of_nonneg_left (by positivity)
  · exact le_add_of_nonneg_right le_rfl

omit [Fintype V] [DecidableEq I] in
theorem base_cost {n : ℕ} (h : Budget q k L x t a)
    (hc : Fintype.card I = count n k L x) :
    Fintype.card I * (1 / L * a^k) ≤ (x * n / (k : ℝ)^2 + 1 / L) * a^k := by
  have hL := h.pos
  have ha := h.apos
  have hx := h.xnonneg
  have hm : (Fintype.card I : ℝ) ≤ x * L * n / (k : ℝ)^2 + 1 := by
    rw [hc, count]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  apply (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 1 / L * a^k)).trans
  rw [← mul_assoc, ← mul_div_assoc, mul_one, add_div, mul_right_comm x,
    ← div_mul_eq_mul_div, mul_div_cancel_right₀ _ hL.ne']

theorem total_cost (hm : Marked e k L x H) (hu : ∀ i, (e i).card = k)
    (hc : Fintype.card I = count (Fintype.card V) k L x) (h : Budget q k L x t a) :
    ∑ i ∈ (internal e H)ᶜ, weight e H q L i * charge e H k a i ≤
      (x * Fintype.card V / (k : ℝ)^2 + 1 / L) * a^k +
      4 * (4 * (k : ℝ)) * (1 + k) * boundary k L * Fintype.card V := by
  have hL := h.pos
  have ha := h.apos
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_).trans
    ((sum_le_sum (fun i _ => charge_bound h e H i)).trans ?_)
  · intro i _ _
    apply mul_nonneg (weight_nonneg _ _ _ hL _)
    unfold charge
    split <;> positivity
  simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, card_univ,
    filter_mem_eq_inter, univ_inter]
  rw [add_assoc]
  apply add_le_add (base_cost h hc)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (near_clause_count hm hu h)
    (by positivity))).trans ?_
  calc
    _ = 4 * (4 * (k : ℝ)) * (1 + k) * (boundaryClause e H).card := by
      field_simp
    _ ≤ _ := by
      rw [mul_assoc _ (boundary k L)]
      exact mul_le_mul_of_nonneg_left hm.few (by positivity)

end RandomQSAT.Boundary
end
