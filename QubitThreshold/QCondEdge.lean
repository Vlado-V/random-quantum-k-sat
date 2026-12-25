/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QProb
public import QubitThreshold.Hypergeom

/-!
# Uniform supports containing prescribed sites

Conditioning a support to contain a fixed set leaves a uniform subset of
its complement. We keep the probability of the conditioning event as a
factor in each estimate.
-/

@[expose] public section

open QubitThreshold Finset
namespace RandomQSAT

variable {n k h H m : ℕ}

private theorem sum_on_edges (n k : ℕ) (g : Finset (Fin n) → ℝ) :
    (∑ f : Edge n k, g f.1) = ∑ f ∈ univ.powersetCard k, g f :=
  (sum_subtype _ (fun _ => by simp [mem_powersetCard]) g).symm

/-- The remaining sites after imposing `W` form a uniform subset of its complement. -/
theorem sum_edge_contains (W : Finset (Fin n)) (hw : W.card ≤ k)
    (g : Finset (Fin n) → ℝ) :
    (∑ f : Edge n k, if W ⊆ f.1 then g f.1 else 0) =
      ∑ B ∈ (univ \ W).powersetCard (k - W.card), g (B ∪ W) := by
  rw [sum_on_edges n k (fun f => if W ⊆ f then g f else 0), ← sum_filter,
    filter_powersetCard_subset W univ k (subset_univ _) hw, sum_image]
  intro B hB C hC he
  have hb := disjoint_of_subset_left (mem_powersetCard.mp hB).1 disjoint_sdiff_self_left
  have hc := disjoint_of_subset_left (mem_powersetCard.mp hC).1 disjoint_sdiff_self_left
  exact (union_sdiff_cancel_right hb).symm.trans
    ((congrArg (· \ W) he).trans (union_sdiff_cancel_right hc))

/-- Exact inclusion probability, also valid when `W` has more than `k` sites. -/
theorem qprob_edge_contains (hk : k ≤ n) (W : Finset (Fin n)) :
    qprob (fun f : Edge n k => W ⊆ f.1) = (k.choose W.card : ℝ) / n.choose W.card := by
  by_cases hw : W.card ≤ k
  · rw [qprob_eq_sum, sum_edge_contains W hw (fun _ => 1), sum_const,
      nsmul_eq_mul, mul_one, card_powersetCard, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin, edge_card,
      div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hk).ne')
        (by exact_mod_cast (Nat.choose_pos (hw.trans hk)).ne'),
      mul_comm _ (n.choose W.card : ℝ), mul_comm (k.choose W.card : ℝ)]
    exact_mod_cast (Nat.choose_mul (n := n) hw).symm
  · have h (f : Edge n k) : ¬ W ⊆ f.1 :=
      fun hsub => hw ((card_le_card hsub).trans f.2.le)
    simp only [qprob_eq_sum, ite_eq_right (h _), sum_const_zero, zero_div,
      Nat.choose_eq_zero_of_lt (lt_of_not_ge hw), Nat.cast_zero]

/-- A uniform subset of any fixed population satisfies the same exponential
bound as independent draws with replacement. -/
theorem powersetCard_pow_sum_le {V : Type} [DecidableEq V] {S T : Finset V}
    (hs : S ⊆ T) (hk : k ≤ T.card) (ht : 0 < T.card) {a : ℝ} (ha : 0 < a) :
    (∑ B ∈ T.powersetCard k, a^(B ∩ S).card) ≤
      (T.card.choose k : ℝ) * Real.exp ((a - 1) * S.card * k / T.card) := by
  let u : Fin T.card ↪ V :=
    T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hu : univ.map u = T := by
    rw [show u = T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _) from rfl,
      ← Finset.map_map, map_univ_equiv, univ_eq_attach, attach_map_val]
  let R := univ.filter ((· ∈ S) ∘ u)
  have hr : R.map u = S := by
    dsimp only [R]
    rw [← filter_map, hu, filter_mem_eq_inter, inter_eq_right.mpr hs]
  have hrc : R.card = S.card := hr ▸ (card_map u).symm
  have hsum : (∑ B ∈ T.powersetCard k, a^(B ∩ S).card) =
      ∑ f : Edge T.card k, a^(f.1 ∩ R).card := by
    calc
      _ = ∑ B ∈ (univ.map u).powersetCard k, a^(B ∩ R.map u).card := by rw [hu, hr]
      _ = _ := by
        rw [powersetCard_map, sum_map, sum_on_edges _ _ (fun f => a^(f ∩ R).card)]
        refine sum_congr rfl fun B _ => ?_
        change a^(B.map u ∩ R.map u).card = _
        rw [← map_inter, card_map]
  have hp := hypergeom_mgf hk ht R (Real.log a)
  have hexp (f : Edge T.card k) :
      Real.exp (Real.log a * ((f.1 ∩ R).card : ℝ)) = a^(f.1 ∩ R).card := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log ha]
  simp_rw [hexp, edge_card, Real.exp_log ha, hrc] at hp
  have h₁ : (S.card : ℝ) / T.card ≤ 1 :=
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (card_le_card hs))
  have h₀ : 0 ≤ 1 + (S.card : ℝ) / T.card * (a - 1) := by
    have : 0 ≤ (S.card : ℝ) / T.card * a := by positivity
    linarith
  rw [hsum, mul_comm (T.card.choose k : ℝ)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hk))).mp
  refine hp.trans ((pow_le_pow_left₀ h₀ ((add_comm _ _).le.trans (Real.add_one_le_exp _))
    k).trans_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- General conditional moment estimate for arbitrary positive bases.
The sites in `W` contribute deterministically to the exponent. -/
theorem edge_contains_mgf_le (hk : k ≤ n) (S W : Finset (Fin n))
    (hw : W.card ≤ k) (hwn : W.card < n) {a : ℝ} (ha : 0 < a) :
    (∑ f : Edge n k, if W ⊆ f.1 then a^(f.1 ∩ S).card else 0) /
        Fintype.card (Edge n k) ≤
      qprob (fun f : Edge n k => W ⊆ f.1) *
        (a^(W ∩ S).card * Real.exp ((a - 1) * (S \ W).card *
          ((k : ℝ) - W.card) / ((n : ℝ) - W.card))) := by
  have hcard : (univ \ W).card = n - W.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hpop : 0 < (univ \ W).card := hcard ▸ Nat.sub_pos_of_lt hwn
  have hsize : k - W.card ≤ (univ \ W).card := hcard ▸ Nat.sub_le_sub_right hk _
  have hsub : S \ W ⊆ univ \ W := sdiff_subset_sdiff (subset_univ S) (Subset.refl _)
  have hp := powersetCard_pow_sum_le hsub hsize hpop ha
  have hterm (B : Finset (Fin n)) (hb : B ∈ (univ \ W).powersetCard (k - W.card)) :
      a^((B ∪ W) ∩ S).card = a^(W ∩ S).card * a^(B ∩ (S \ W)).card := by
    have hd := disjoint_of_subset_left (mem_powersetCard.mp hb).1 disjoint_sdiff_self_left
    have he : B ∩ S = B ∩ (S \ W) := by
      ext v
      simp only [mem_inter, mem_sdiff]
      exact ⟨fun h => ⟨h.1, h.2, disjoint_left.mp hd h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rw [union_inter_distrib_right, card_union_of_disjoint
      (hd.mono inter_subset_left inter_subset_left), he, add_comm, pow_add]
  rw [sum_edge_contains W hw (fun f => a^(f ∩ S).card), sum_congr rfl hterm,
    ← mul_sum, qprob_eq_sum, sum_edge_contains W hw (fun _ => 1), sum_const,
    nsmul_eq_mul, mul_one, card_powersetCard, div_mul_eq_mul_div, mul_left_comm]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (by positivity)
  simpa only [hcard, Nat.cast_sub hw, Nat.cast_sub hwn.le] using hp

/-- A single bound for the increasing moments used at both cutoffs. -/
theorem edge_contains_pow_le (hk : k ≤ n) (S W : Finset (Fin n))
    (hw : W.card ≤ h) (hh : h ≤ H) (hH : H < n) (hs : S.card ≤ m)
    {a : ℝ} (ha : 0 ≤ a) :
    (∑ f : Edge n k, if W ⊆ f.1 then (1 + a)^(f.1 ∩ S).card else 0) /
        Fintype.card (Edge n k) ≤
      qprob (fun f : Edge n k => W ⊆ f.1) *
        ((1 + a)^h * Real.exp (a * m * k / ((n : ℝ) - H))) := by
  by_cases hwk : W.card ≤ k
  · have hwH := hw.trans hh
    have h₁ : 1 ≤ 1 + a := le_add_of_nonneg_right ha
    have h₂ : 0 < (n : ℝ) - H := sub_pos.mpr (Nat.cast_lt.mpr hH)
    have h₃ : 0 ≤ (k : ℝ) - W.card := sub_nonneg.mpr (Nat.cast_le.mpr hwk)
    refine (edge_contains_mgf_le hk S W hwk (hwH.trans_lt hH) (zero_lt_one.trans_le h₁)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (qprob_nonneg _)
    apply mul_le_mul (pow_le_pow_right₀ h₁ ((card_le_card inter_subset_left).trans hw)) _
      (Real.exp_pos _).le (by positivity)
    rw [Real.exp_le_exp, add_sub_cancel_left]
    refine div_le_div₀ (by positivity) ?_ h₂ (sub_le_sub_left (Nat.cast_le.mpr hwH) _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      ((card_le_card sdiff_subset).trans hs)) ha) (sub_le_self _ (by positivity))
      h₃ (by positivity)
  · have hfalse (f : Edge n k) : ¬ W ⊆ f.1 :=
      fun hsub => hwk ((card_le_card hsub).trans f.2.le)
    simp only [qprob_eq_sum, ite_eq_right (hfalse _), sum_const_zero, zero_div, zero_mul,
      le_refl]

/-- Decay from hits in a disagreement set outside the prescribed sites. -/
theorem edge_contains_half_le (hk : k ≤ n) (D W : Finset (Fin n))
    (hw : W.card ≤ k) (hwn : W.card < n) :
    (∑ f : Edge n k, if W ⊆ f.1 then (1/2 : ℝ)^(f.1 ∩ (D \ W)).card else 0) /
        Fintype.card (Edge n k) ≤
      qprob (fun f : Edge n k => W ⊆ f.1) *
        Real.exp (-((k : ℝ) - W.card) * (D \ W).card / (2 * ((n : ℝ) - W.card))) := by
  refine (edge_contains_mgf_le hk (D \ W) W hw hwn (by norm_num : (0 : ℝ) < 1/2)).trans_eq ?_
  have he : W ∩ (D \ W) = ∅ := disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_right
  rw [he, card_empty, pow_zero, one_mul, Finset.sdiff_idem]
  congr 2
  simp only [div_eq_mul_inv, mul_inv]
  ring

end RandomQSAT
