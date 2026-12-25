/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QTailJoint
public import QubitThreshold.QTailCounts

/-!
# Joint sparsity on all sets rich in high sites

We sum the conditional degree estimate over the set of sites, the minimum
number of witnessing internal labels, and the possible high sites. The
result holds even without a size cutoff on the set of sites.
-/

@[expose] public section

noncomputable section
open Finset Real QubitThreshold
namespace RandomQSAT.QTail

variable {n k m s : ℕ} {L x : ℝ}

private def failure (L x : ℝ) (S : Finset (Fin n)) (w : Fin m → Edge n k) : Prop :=
  demand k S.card ≤ (internal (supports w) S).card ∧
    S.card ≤ 8 * k * (highSites (supports w) k L x ∩ S).card

private theorem set_bound (hk : 4 ≤ k) (hn : k ≤ n) (hL : 1 ≤ L) (hl : 20 ≤ log L)
    (hη : margin k L ≤ 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset (Fin n)) (hs : 0 < S.card) :
    qprob (failure (k := k) (m := count n k L x) L x S) ≤
      ((count n k L x).choose (demand k S.card) : ℝ) * (2 : ℝ)^S.card *
        ((S.card : ℝ) / n) ^ (k * demand k S.card) *
          exp (k + 2 * S.card - 3 * S.card * log L) := by
  let A := (univ : Finset (Fin (count n k L x))).powersetCard (demand k S.card) ×ˢ S.powerset
  let P (a : Finset (Fin (count n k L x)) × Finset (Fin n))
      (w : Fin (count n k L x) → Edge n k) :=
    S.card ≤ 8 * k * a.2.card ∧
      a.1 ⊆ internal (supports w) S ∧ a.2 ⊆ highSites (supports w) k L x
  let C := ((S.card : ℝ) / n) ^ (k * demand k S.card) *
    exp (k + 2 * S.card - 3 * S.card * log L)
  calc
    _ ≤ qprob (fun w => ∃ a ∈ A, P a w) := by
      apply qprob_mono
      intro w hw
      obtain ⟨B, hB, hcard⟩ := Finset.exists_subset_card_eq hw.1
      exact ⟨(B, highSites (supports w) k L x ∩ S),
        mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard⟩,
          mem_powerset.mpr inter_subset_right⟩, hw.2, hB, inter_subset_left⟩
    _ ≤ ∑ a ∈ A, qprob (P a) := qprob_exists_mem_le A P
    _ ≤ ∑ _a ∈ A, C := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hB := (mem_powersetCard.mp (mem_product.mp ha).1).2
      by_cases hr : S.card ≤ 8 * k * a.2.card
      · refine (qprob_mono (fun _ hw => hw.2)).trans
          ((joint_bound hk hn hL hl hη hx a.1 S a.2).trans ?_)
        rw [hB]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (joint_cost hk hs hr hl)) (by positivity)
      · rw [(qprob_eq_zero_iff (P a)).mpr (fun _ hw => hr hw.1)]
        unfold C
        positivity
    _ = _ := by simp [A, C, card_powersetCard, mul_assoc]

private def failsAt (L x : ℝ) (s : ℕ) (w : Fin m → Edge n k) : Prop :=
  ∃ S ∈ (univ : Finset (Fin n)).powersetCard s, failure L x S w

private theorem size_bound (hk : 4 ≤ k) (hn : k ≤ n) (hL : 1 ≤ L) (hl : 20 ≤ log L)
    (hη : margin k L ≤ 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hs : 0 < s) (hsn : s ≤ n) :
    qprob (failsAt (n := n) (k := k) (m := count n k L x) L x s) ≤
      exp k * ((s : ℝ) * exp (-(s : ℝ))) / n := by
  let A := (univ : Finset (Fin n)).powersetCard s
  let P := failure (k := k) (m := count n k L x) (n := n) L x
  calc
    _ ≤ ∑ S ∈ A, qprob (P S) := qprob_exists_mem_le A P
    _ ≤ ∑ _S ∈ A, ((count n k L x).choose (demand k s) : ℝ) * (2 : ℝ)^s *
        ((s : ℝ) / n) ^ (k * demand k s) * exp (k + 2 * s - 3 * s * log L) := by
      refine Finset.sum_le_sum fun S hS => ?_
      have heq := (mem_powersetCard.mp hS).2
      exact (set_bound hk hn hL hl hη hx S (by rwa [heq])).trans_eq (by rw [heq])
    _ ≤ _ := by
      simpa only [sum_const, nsmul_eq_mul, A, card_powersetCard, card_univ,
        Fintype.card_fin, mul_assoc] using
        witness_bound hk hL hl (labels_le hk hn hL hx) hs hsn

/-- The constant in the finite-size bound depends only on the arity. -/
def sparsityCost (k : ℕ) : ℝ := exp k * ∑' s : ℕ, (s : ℝ) * exp (-(s : ℝ))

theorem sparsity_bound (hk : 4 ≤ k) (hn : k ≤ n) (hL : 1 ≤ L) (hl : 20 ≤ log L)
    (hη : margin k L ≤ 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    qprob (fun w : Fin (count n k L x) → Edge n k =>
      ¬ highSparsity (supports w) k L x) ≤ sparsityCost k / n := by
  have hsummable : Summable (fun s : ℕ => (s : ℝ) * exp (-(s : ℝ))) := by
    simpa using summable_pow_mul_exp_neg_nat_mul 1 (r := 1) zero_lt_one
  let P := failsAt (n := n) (k := k) (m := count n k L x) L x
  calc
    _ ≤ qprob (fun w => ∃ s ∈ Icc 1 n, P s w) := by
      apply qprob_mono
      intro w hw
      unfold highSparsity at hw
      push Not at hw
      obtain ⟨S, hS, _, hr, hdense⟩ := hw
      have hsn : S.card ≤ n := by simpa using S.card_le_univ
      exact ⟨S.card, mem_Icc.mpr ⟨card_pos.mpr hS, hsn⟩,
        S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, (demand_le_iff hk).mpr hdense, hr⟩
    _ ≤ ∑ s ∈ Icc 1 n, qprob (P s) := qprob_exists_mem_le (Icc 1 n) P
    _ ≤ ∑ s ∈ Icc 1 n, exp k * ((s : ℝ) * exp (-(s : ℝ))) / n := by
      exact sum_le_sum fun s hs =>
        size_bound hk hn hL hl hη hx (mem_Icc.mp hs).1 (mem_Icc.mp hs).2
    _ ≤ _ := by
      rw [← Finset.sum_div, ← Finset.mul_sum, sparsityCost]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hsummable.sum_le_tsum _ (by intros; positivity)) (exp_pos _).le) (by positivity)

end RandomQSAT.QTail
end
