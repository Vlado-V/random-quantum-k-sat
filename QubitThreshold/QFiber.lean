/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFiberAverage
public import QubitThreshold.QFiberTangent

/-! # Entropy transfer from larger blocks to smaller supports -/

@[expose] public section
namespace RandomQSAT
open QubitThreshold Finset

variable {q n k s : ℕ} {F : Finset (Word q (Fin n))}

theorem avgV_eq (F : Finset (Word q (Fin n))) (k : ℕ) :
    avgV F k = (∑ T ∈ (univ : Finset (Fin n)).powersetCard k, blockDeficit F T) / n.choose k := by
  rw [avgV, fiberMean, edge_card]
  congr 1
  exact (sum_subtype _ (fun _ => by simp [mem_powersetCard]) (blockDeficit F)).symm

/-- A uniform subset of a prescribed block retains at least its
proportional share of that block's entropy deficit, on average. -/
theorem subset_deficit_bound (F : Finset (Word q (Fin n))) (S : Finset (Fin n)) (hk : k ≤ S.card) :
    (k : ℝ) / S.card * blockDeficit F S ≤
      (∑ T ∈ S.powersetCard k, blockDeficit F T) / S.card.choose k := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hk))).mpr
  rw [mul_comm, ← mul_assoc]
  exact submodular_subset_bound (blockDeficit F) (blockDeficit_empty F)
    (blockDeficit_submodular F) S hk

/-- The expected deficit per site is nonincreasing in the sample size. -/
theorem fiberMean_mono (_hF : F.Nonempty) (hks : k ≤ s) (hs : s ≤ n) :
    (k : ℝ) / s * avgV F s ≤ avgV F k := by
  rw [avgV_eq, avgV_eq]
  simpa only [card_univ, Fintype.card_fin] using
    submodular_average_bound (blockDeficit F) (blockDeficit_empty F)
      (blockDeficit_submodular F) univ hks (by simpa only [card_univ, Fintype.card_fin] using hs)

theorem blockDeficit_univ (hq : 0 < q) (hF : F.Nonempty) :
    blockDeficit F univ = Real.log ((q : ℝ)^n / F.card) := by
  have hp : (0 : ℝ) < F.card := Nat.cast_pos.mpr (card_pos.mpr hF)
  rw [Real.log_div (pow_pos (Nat.cast_pos.mpr hq) _).ne' hp.ne', Real.log_pow]
  simp only [blockDeficit, fiberV, wordFiber_univ, card_univ, Fintype.card_fin,
    sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hp.ne']

/-- Applying the transfer bound to the entire family gives the
dimension-only entropy estimate. -/
theorem fiberMean_whole (hq : 0 < q) (hF : F.Nonempty) (hk : k ≤ n) :
    deficitZ q n k F.card ≤ avgV F k := by
  rw [deficitZ, ← blockDeficit_univ hq hF, avgV_eq]
  simpa only [card_univ, Fintype.card_fin] using
    subset_deficit_bound F univ (k := k) (by simpa using hk)

end RandomQSAT
