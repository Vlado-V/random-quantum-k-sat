/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSingleCert
public import QubitThreshold.QQuery
public import Mathlib.Tactic.Positivity.Finset

/-!
# A factorial-moment bound for one word

For a fixed set T of eligible sites, the event that T is still unmarked
after one more step requires the absence of a family of masks whose
conditional intensity is at least the current wave mean times |T|.
-/

@[expose] public section
noncomputable section
open QubitThreshold Finset
namespace RandomQSAT.Single

variable {n k j m : ℕ} {U T R W : Finset (Fin n)} {v : Fin n} {t : ℝ}

/-- Intensity supplied by a set of m certified sites to one other site. -/
def intensity (n k m : ℕ) (t : ℝ) : ℝ :=
  t * ∑ s ∈ range (earlyCut k), ((k.choose (s+1) : ℝ) / n.choose (s+1)) * (m.choose s : ℝ)

theorem rate_nonneg (k : ℕ) (U W : Finset (Fin n)) : 0 ≤ maskRate k U W := by
  unfold maskRate
  split <;> positivity

theorem intensity_nonneg (n k m : ℕ) (ht : 0 ≤ t) : 0 ≤ intensity n k m t := by
  unfold intensity
  positivity

private theorem weight (k : ℕ) (hv : v ∈ U) (hw : W ⊆ U) (hout : v ∉ W) :
    maskRate k U (insert v W) =
      ∑ s ∈ range (earlyCut k),
        if W.card = s then ((k.choose (s+1) : ℝ) / n.choose (s+1)) else 0 := by
  have hsub : insert v W ⊆ U := insert_subset_iff.mpr ⟨hv, hw⟩
  by_cases hc : W.card < earlyCut k
  · have h : early k U (insert v W) := by
      refine ⟨hsub, ?_⟩
      rw [card_insert_of_notMem hout]
      omega
    rw [maskRate, ite_eq_left h, card_insert_of_notMem hout,
      sum_eq_single_of_mem W.card (mem_range.mpr hc), ite_eq_left rfl]
    exact fun s _ hne => ite_eq_right (Ne.symm hne)
  · have h : ¬ early k U (insert v W) := by
      intro h
      have hle := h.2.2
      rw [card_insert_of_notMem hout] at hle
      omega
    rw [maskRate, ite_eq_right h]
    symm
    exact sum_eq_zero fun s hs => ite_eq_right (fun he : W.card = s => hc (he.symm ▸ mem_range.mp hs))

private theorem sum_one_site (k : ℕ) (hv : v ∈ U) (hr : R ⊆ U) (hout : v ∉ R) :
    (∑ W ∈ R.powerset.image (insert v), maskRate k U W) =
      ∑ s ∈ range (earlyCut k),
        ((k.choose (s+1) : ℝ) / n.choose (s+1)) * (R.card.choose s : ℝ) := by
  have hv' (W : Finset (Fin n)) (h : W ∈ R.powerset) : v ∉ W :=
    fun hw => hout (mem_powerset.mp h hw)
  have hinj : Set.InjOn (insert v) (↑R.powerset : Set (Finset (Fin n))) := by
    intro W hW Z hZ he
    have hh := congrArg (fun A : Finset (Fin n) => A.erase v) he
    exact (erase_insert (hv' W hW)).symm.trans (hh.trans (erase_insert (hv' Z hZ)))
  rw [sum_image hinj]
  refine (sum_congr rfl (fun W hW => weight k hv ((mem_powerset.mp hW).trans hr)
    (hv' W hW))).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_filter, ← powersetCard_eq_filter, sum_const, card_powersetCard,
    nsmul_eq_mul, mul_comm]

private theorem pairwise_queries (hd : Disjoint T R) :
    (↑T : Set (Fin n)).PairwiseDisjoint (fun v => R.powerset.image (insert v)) := by
  intro v hv w _ hne
  apply disjoint_left.mpr
  intro W h₁ h₂
  obtain ⟨Z, _, rfl⟩ := mem_image.mp h₁
  obtain ⟨Y, hY, he⟩ := mem_image.mp h₂
  have hy : v ∈ insert w Y := he.symm ▸ mem_insert_self _ _
  exact disjoint_left.mp hd hv (mem_powerset.mp hY ((mem_insert.mp hy).resolve_left hne))

/-- The masks associated to different test sites are distinct. Each
eligible test site has the full intensity on the retained certificates. -/
theorem query_intensity (k : ℕ) (ht : 0 ≤ t) (hT : T ⊆ U)
    (hr : R ⊆ U) (hd : Disjoint T R) (hm : m ≤ R.card) :
    intensity n k m t * T.card ≤ t * ∑ W ∈ queries T R, maskRate k U W := by
  rw [queries, sum_biUnion (pairwise_queries hd), intensity, mul_assoc, mul_comm _ (T.card : ℝ)]
  apply mul_le_mul_of_nonneg_left _ ht
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro v hv
  rw [sum_one_site k (hT hv) hr (disjoint_left.mp hd hv)]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.choose_le_choose s hm)) (by positivity)

/-- A simultaneous avoidance bound with the previous target imposed in
the event. The law of the reduced configuration requires no conditioning
on a particular adaptive history. -/
theorem avoid (k m j : ℕ) (ht : 0 ≤ t) (T : Finset (Fin n)) (hT : T ⊆ U) :
    mass (bits (maskRate k U) t)
      (fun S => m ≤ (marks U j S).card ∧ Disjoint T (marks U (j+1) S)) ≤
        Real.exp (-(intensity n k m t * T.card)) := by
  refine le_trans (mass_mono (isLaw_bits _ (rate_nonneg k U) ht) ?_)
    (mass_bits_slice _ (rate_nonneg k U) ht (intensity n k m t * T.card) (touching T)
      (fun S => queries T (marks U j S)) (fun _ => queries_subset _ _))
  intro S h
  refine ⟨?_, queries_absent hT h.2⟩
  exact query_intensity k ht hT inter_subset_right (marks_disjoint U T j S)
    (h.1.trans (card_le_card (marks_subset hT h.2)))

end RandomQSAT.Single
end
