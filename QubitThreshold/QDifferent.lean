/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QDifferentBound
public import QubitThreshold.QMaskMoment
public import QubitThreshold.QWindowLimits

/-!
# Distinct rows in the two phases of the transition window

For early masks each member may extend one site beyond the marked set.
For the closing phase the entire family lies inside the marked set. The
common mixed-moment argument gives the required error in both regimes.
-/

@[expose] public section

open Finset QubitThreshold
open scoped BigOperators
namespace RandomQSAT

/-- Distinct-row error in the early phase. -/
theorem different_early {n k q r p : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hr : 0 < r) (hk : 0 < k) (hsize : WindowSize k)
    (hn : 1000 * k ≤ n) (hL : (k : ℝ) ^ 2 ≤ scale q r k)
    (hp : p ≤ refreshCount k (scale q r k))
    (x : Fin p → Word q (Fin n)) (π : Fin p → Masks n → ℝ)
    (hπ : ∀ i, IsLaw (π i))
    (hA : ∀ i S, π i S ≠ 0 → ∃ M : Finset (Fin n), M.card ≤ goalSize n k ∧
      ∀ W ∈ S, W.card ≤ earlyCut k ∧ (W \ M).card ≤ 1) :
    (∑ i, 𝔼 B : Clause n k q r, dupB B (x i) (π i)) +
    (∑ i, ∑ j ∈ univ.erase i, ∑ l, ∑ m ∈ univ.erase l,
      𝔼 B : Clause n k q r, rowB B (x i) (π i) l * rowB B (x j) (π j) m) ≤
    (width k (scale q r k) / 100) * ∑ i, 𝔼 B : Clause n k q r, linB B (x i) (π i) := by
  have hmom (i j : Fin p) (S T : Masks n) (hS : 0 < π i S) (hT : 0 < π j T) :
      (∑ f : Edge n k, maskCount S f * maskCount T f) ≤
        earlyK n k * ∑ f : Edge n k, maskCount S f := by
    obtain ⟨_, _, hs⟩ := hA i S hS.ne'
    obtain ⟨M, hM, ht⟩ := hA j T hT.ne'
    have hcut := hsize.cutoff_le
    exact maskCount_early_moment (by omega) (by omega) S T M hM
      (fun W hw => (hs W hw).1) ht
  have hK : 0 ≤ earlyK n k := by unfold earlyK; positivity
  exact (different_bound hq hr hp hK x π hπ hmom).trans
    (mul_le_mul_of_nonneg_right (hsize.early_loss hn hL)
      (sum_nonneg fun i _ => Different.lin_nonneg (hπ i) (x i)))

/-- Distinct-row error in the closing phase. -/
theorem different_late {n k q r p : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hr : 0 < r) (hk : 0 < k) (hsize : WindowSize k)
    (hn : 1000 * k ≤ n) (hL : (k : ℝ) ^ 2 ≤ scale q r k)
    (hp : p ≤ refreshCount k (scale q r k))
    (x : Fin p → Word q (Fin n)) (π : Fin p → Masks n → ℝ)
    (hπ : ∀ i, IsLaw (π i))
    (hA : ∀ i S, π i S ≠ 0 → ∃ M : Finset (Fin n), M.card ≤ goalSize n k ∧
      ∀ W ∈ S, W.card ≤ cutoff k ∧ W ⊆ M) :
    (∑ i, 𝔼 B : Clause n k q r, dupB B (x i) (π i)) +
    (∑ i, ∑ j ∈ univ.erase i, ∑ l, ∑ m ∈ univ.erase l,
      𝔼 B : Clause n k q r, rowB B (x i) (π i) l * rowB B (x j) (π j) m) ≤
    (1 / 100 : ℝ) * ∑ i, 𝔼 B : Clause n k q r, linB B (x i) (π i) := by
  have hmom (i j : Fin p) (S T : Masks n) (hS : 0 < π i S) (hT : 0 < π j T) :
      (∑ f : Edge n k, maskCount S f * maskCount T f) ≤
        lateK n k * ∑ f : Edge n k, maskCount S f := by
    obtain ⟨_, _, hs⟩ := hA i S hS.ne'
    obtain ⟨M, hM, ht⟩ := hA j T hT.ne'
    have hcut := hsize.cutoff_le
    exact maskCount_late_moment (by omega) (by omega) S T M hM
      (fun W hw => (hs W hw).1) (fun W hw => (ht W hw).2)
  have hK : 0 ≤ lateK n k := by unfold lateK; positivity
  exact (different_bound hq hr hp hK x π hπ hmom).trans
    (mul_le_mul_of_nonneg_right (hsize.late_loss hn hL)
      (sum_nonneg fun i _ => Different.lin_nonneg (hπ i) (x i)))

end RandomQSAT
