/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.Model
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Uniform supports

The factorial moments of the number of sites sampled from a fixed set give
the binomial moment bound without any independence assumption on the sites.
-/

@[expose] public section
open Finset
namespace QubitThreshold

variable {n k j s : ℕ}

private theorem hyperCard (n k : ℕ) : Fintype.card (Edge n k) = n.choose k := by
  simp [Edge]

private theorem prob_eq {Ω : Type} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    qprob P = (∑ x, if P x then (1 : ℝ) else 0) / Fintype.card Ω := by
  unfold qprob
  congr 1
  exact sum_congr rfl fun x _ => by split <;> simp_all

private theorem edge_sum_eq (f : Finset (Fin n) → ℝ) :
    (∑ e : Edge n k, f e.1) = ∑ e ∈ (univ : Finset (Fin n)).powersetCard k, f e := by
  apply sum_bij (fun e _ => e.val)
  · exact fun e _ => mem_powersetCard_univ.mpr e.property
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun e he => ⟨⟨e, mem_powersetCard_univ.mp he⟩, mem_univ _, rfl⟩
  · exact fun _ _ => rfl

private theorem choose_pow_cross (hs : s ≤ n) (j : ℕ) :
    s.choose j * n^j ≤ n.choose j * s^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (s-j) * n ≤ (n-j) * s := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm s n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left j hs) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    rw [pow_succ, pow_succ, mul_right_comm (s.choose (j+1)),
      mul_right_comm (n.choose (j+1)), Nat.choose_succ_right_eq,
      Nat.choose_succ_right_eq]
    exact (show _ = (s.choose j * n^j) * ((s-j) * n) by ring).trans_le
      ((Nat.mul_le_mul ih h).trans_eq (by ring))

/-- The probability that a uniform `j`-subset lies in an `s`-subset of `n` sites
is at most the probability for independent sampling with replacement. -/
theorem choose_ratio_le_pow (hs : s ≤ n) (hj : j ≤ n) (hn : 0 < n) :
    (s.choose j : ℝ) / n.choose j ≤ ((s : ℝ) / n) ^ j := by
  rw [div_pow, div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos hj)
    (by positivity), mul_comm ((s : ℝ) ^ j)]
  exact_mod_cast choose_pow_cross hs j

theorem qprob_edge_subset_le (hk : k ≤ n) (hn : 0 < n) (S : Finset (Fin n)) :
    qprob (fun e : Edge n k => e.1 ⊆ S) ≤ ((S.card : ℝ) / n)^k := by
  have hs : S.card ≤ n := by simpa using S.card_le_univ
  have he : ((univ : Finset (Fin n)).powersetCard k).filter (· ⊆ S) =
      S.powersetCard k := by
    ext e
    simp [and_comm]
  simp only [prob_eq, hyperCard]
  rw [edge_sum_eq (k := k) (fun e => if e ⊆ S then 1 else 0), ← sum_filter, he,
    sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
  exact choose_ratio_le_pow hs hk hn

theorem qprob_mem_edge (hk : k ≤ n) (v : Fin n) :
    qprob (fun e : Edge n k => v ∈ e.1) = (k : ℝ) / n := by
  have hn : 0 < n := Fin.pos v
  by_cases h : 1 ≤ k
  · have he : (univ.powersetCard k).filter (fun e : Finset (Fin n) => v ∈ e) =
        (univ.powersetCard k).filter ({v} ⊆ ·) := by ext; simp
    simp only [prob_eq, hyperCard]
    rw [edge_sum_eq (k := k) (fun e => if v ∈ e then 1 else 0), ← sum_filter, he,
      sum_const, nsmul_eq_mul, mul_one, card_filter_powersetCard_subset
        _ _ _ (subset_univ _) (by simpa using h), card_univ, Fintype.card_fin, card_singleton,
      div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hk).ne') (by positivity),
      mul_comm _ (n : ℝ), mul_comm (k : ℝ)]
    exact_mod_cast (show n * (n-1).choose (k-1) = n.choose k * k by
      simpa only [Nat.choose_one_right] using (Nat.choose_mul (n := n) h).symm)
  · have hz : ∀ e : Edge n k, v ∉ e.1 := by
      intro e
      have hzero : e.1.card = 0 := by rw [e.property]; omega
      simp [card_eq_zero.mp hzero]
    have hk0 : k = 0 := by omega
    simp only [qprob, ite_eq_right (hz _), sum_const_zero, zero_div, hk0, Nat.cast_zero]

/-- Count pairs `(e,R)` with `R` a subset of `e ∩ S` of prescribed cardinality. -/
private theorem subset_moment_sum (S : Finset (Fin n)) (hj : j ≤ k) :
    (∑ e : Edge n k, ((e.1 ∩ S).card.choose j : ℝ)) =
      (S.card.choose j : ℝ) * (n-j).choose (k-j) := by
  have inner (e : Finset (Fin n)) :
      ((e ∩ S).card.choose j : ℝ) =
        ∑ R ∈ S.powersetCard j, if R ⊆ e then 1 else 0 := by
    have filter_eq : ((S.powersetCard j).filter (· ⊆ e)) =
        (e ∩ S).powersetCard j := by
      ext R
      rw [mem_filter, mem_powersetCard, mem_powersetCard, subset_inter_iff]
      tauto
    rw [← sum_filter, filter_eq, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
  have outer (R : Finset (Fin n)) (hr : R ∈ S.powersetCard j) :
      (∑ e : Edge n k, if R ⊆ e.1 then (1 : ℝ) else 0) =
        ((n-j).choose (k-j) : ℝ) := by
    have hR := (mem_powersetCard.mp hr).2
    rw [edge_sum_eq (k := k) (fun e => if R ⊆ e then 1 else 0), ← sum_filter,
      sum_const, nsmul_eq_mul, mul_one, card_filter_powersetCard_subset _ _ _
        (subset_univ _) (hR.le.trans hj), card_univ, Fintype.card_fin, hR]
  simp_rw [inner]
  rw [sum_comm, sum_congr rfl outer, sum_const, nsmul_eq_mul, card_powersetCard]

theorem hypergeom_choose_mean (hk : k ≤ n) (S : Finset (Fin n)) (hj : j ≤ k) :
    (∑ e : Edge n k, ((e.1 ∩ S).card.choose j : ℝ)) / Fintype.card (Edge n k) =
      (S.card.choose j : ℝ) / n.choose j * k.choose j := by
  have h : (n.choose k : ℝ) * k.choose j =
      (n.choose j : ℝ) * (n-j).choose (k-j) := by
    exact_mod_cast Nat.choose_mul hj
  rw [subset_moment_sum S hj, hyperCard, div_mul_eq_mul_div,
    div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hk).ne')
      (by exact_mod_cast (Nat.choose_pos (hj.trans hk)).ne')]
  rw [mul_assoc, mul_comm _ (n.choose j : ℝ), ← h]
  ring

private theorem binomial_truncated (a : ℝ) (hj : j ≤ k) :
    (1 + a)^j = ∑ l ∈ range (k+1), a^l * j.choose l := by
  rw [add_comm 1, add_pow]
  simp only [one_pow, mul_one]
  refine sum_subset (range_mono (Nat.succ_le_succ hj)) ?_
  intro l _ h
  rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at h; omega), Nat.cast_zero, mul_zero]

private theorem mgf_of_nonneg (hk : k ≤ n) (hn : 0 < n) (S : Finset (Fin n))
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ e : Edge n k, Real.exp (t * ((e.1 ∩ S).card : ℝ))) / Fintype.card (Edge n k) ≤
      (1 + (S.card : ℝ) / n * (Real.exp t - 1)) ^ k := by
  let a := Real.exp t - 1
  have ha : 0 ≤ a := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
  have hs : S.card ≤ n := by simpa using S.card_le_univ
  have exp_sum (e : Edge n k) :
      Real.exp (t * ((e.1 ∩ S).card : ℝ)) =
        ∑ j ∈ range (k+1), a^j * (e.1 ∩ S).card.choose j := by
    have h := (Finset.card_le_card (inter_subset_left (s₁ := e.1) (s₂ := S))).trans e.property.le
    rw [mul_comm, Real.exp_nat_mul, ← binomial_truncated a h]
    simp [a]
  simp_rw [exp_sum]
  rw [sum_comm, div_eq_mul_inv, sum_mul, binomial_truncated _ (le_refl k)]
  refine sum_le_sum fun j hj => ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← mul_sum, mul_assoc, ← div_eq_mul_inv, hypergeom_choose_mean hk S hjk]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (choose_ratio_le_pow hs (hjk.trans hk) hn) (by positivity)) (pow_nonneg ha j)).trans_eq ?_
  change _ = ((S.card : ℝ) / n * a) ^ j * k.choose j
  rw [mul_pow]
  ring

/-- Hypergeometric exponential moments are bounded by the corresponding
binomial moments. Complementing `S` reduces negative parameters to positive ones. -/
theorem hypergeom_mgf (hk : k ≤ n) (hn : 0 < n) (S : Finset (Fin n)) (t : ℝ) :
    (∑ e : Edge n k, Real.exp (t * ((e.1 ∩ S).card : ℝ))) / Fintype.card (Edge n k) ≤
      (1 + (S.card : ℝ) / n * (Real.exp t - 1)) ^ k := by
  rcases le_total 0 t with ht | ht
  · exact mgf_of_nonneg hk hn S t ht
  have hterm (e : Edge n k) :
      Real.exp (t * ((e.1 ∩ S).card : ℝ)) =
        Real.exp t ^ k * Real.exp (-t * ((e.1 ∩ Sᶜ).card : ℝ)) := by
    have he : ((e.1 ∩ Sᶜ).card : ℝ) + ((e.1 ∩ S).card : ℝ) = (k : ℝ) := by
      have h := card_sdiff_add_card_inter e.1 S
      rw [sdiff_eq_inter_compl, e.property] at h
      exact_mod_cast h
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← he]
    congr 1
    ring
  simp_rw [hterm]
  rw [← mul_sum, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (mgf_of_nonneg hk hn Sᶜ (-t) (neg_nonneg.mpr ht))
    (pow_nonneg (Real.exp_pos _).le k)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  have hs : S.card ≤ n := by simpa using S.card_le_univ
  rw [card_compl, Fintype.card_fin, Nat.cast_sub hs, Real.exp_neg]
  have ht' := Real.exp_pos t
  field_simp
  ring

end QubitThreshold
