/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.SparseBounds
public import QubitThreshold.Hypergeom
public import QubitThreshold.QProbProduct

/-! # Sparsity of the random support family

All sets of up to `exp (-k²) n` sites are sparse simultaneously, except
with probability at most a constant depending on `k` divided by `n`. The
estimate includes repeated supports, since labels are sampled independently.
-/

@[expose] public section

open Finset Filter Topology
namespace QubitThreshold
open Sparsity

variable {n k m : ℕ}

/-- For a fixed set of sites, take the union over sets of distinct labels
which could witness the requested number of internal clauses. -/
theorem qprob_internal_ge_le (hn : 0 < n) (hkn : k ≤ n) (H : Finset (Fin n)) (r : ℕ) :
    qprob (fun w : Fin m → Edge n k => r ≤ (internal (fun i => (w i).1) H).card)
      ≤ (m.choose r : ℝ) * ((H.card : ℝ) / n) ^ (k * r) := by
  let _ : Nonempty (Edge n k) := edge_nonempty hkn
  let B := (univ : Finset (Fin m)).powersetCard r
  let P := fun (b : Finset (Fin m)) (w : Fin m → Edge n k) => ∀ i ∈ b, (w i).1 ⊆ H
  calc
    _ ≤ qprob (fun w => ∃ b ∈ B, P b w) := by
      refine qprob_mono fun w hw => ?_
      obtain ⟨b, hb, hbr⟩ := exists_subset_card_eq hw
      exact ⟨b, mem_powersetCard.mpr ⟨subset_univ _, hbr⟩,
        fun i hi => (mem_filter.mp (hb hi)).2⟩
    _ ≤ ∑ b ∈ B, qprob (P b) := qprob_exists_mem_le B P
    _ ≤ ∑ _b ∈ B, ((H.card : ℝ) / n) ^ (k * r) := by
      refine sum_le_sum fun b hb => ?_
      dsimp only [P]
      rw [qprob_forall_mem b (fun e : Edge n k => e.1 ⊆ H),
        (mem_powersetCard.mp hb).2, pow_mul]
      exact pow_le_pow_left₀ (qprob_nonneg _) (qprob_edge_subset_le hkn hn H) _
    _ = _ := by simp [B, card_powersetCard]

private def failsAt (s : ℕ) (w : Fin m → Edge n k) : Prop :=
  ∃ H ∈ (univ : Finset (Fin n)).powersetCard s,
    demand k s ≤ (internal (fun i => (w i).1) H).card

private theorem qprob_failsAt_le (hn : 0 < n) (hkn : k ≤ n) (s : ℕ) :
    qprob (failsAt (n := n) (k := k) (m := m) s) ≤
      (n.choose s : ℝ) * (m.choose (demand k s) : ℝ) * ((s : ℝ) / n) ^ (k * demand k s) := by
  let Hs := (univ : Finset (Fin n)).powersetCard s
  let P := fun (H : Finset (Fin n)) (w : Fin m → Edge n k) =>
    demand k s ≤ (internal (fun i => (w i).1) H).card
  calc
    _ ≤ ∑ H ∈ Hs, qprob (P H) := qprob_exists_mem_le Hs P
    _ ≤ ∑ _H ∈ Hs, (m.choose (demand k s) : ℝ) * ((s : ℝ) / n) ^ (k * demand k s) := by
      refine sum_le_sum fun H hH => ?_
      exact (qprob_internal_ge_le hn hkn H (demand k s)).trans_eq <| by
        rw [(mem_powersetCard.mp hH).2]
    _ = _ := by simp [Hs, card_powersetCard, mul_assoc]

/-- Quantitative form of local sparsity for independent uniform supports. -/
theorem qprob_not_sparseOn_le (hk : 16 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n) :
    qprob (fun w : Fin m → Edge n k =>
      ¬ sparseOn (fun i => (w i).1) k (smallFrac k * n)) ≤ sparsityCost k / n := by
  classical
  have hn : 0 < n := by omega
  let sizes := (range (n + 1)).filter fun s : ℕ => 0 < s ∧ (s : ℝ) ≤ smallFrac k * n
  calc
    _ ≤ qprob (fun w : Fin m → Edge n k => ∃ s ∈ sizes, failsAt s w) := by
      refine qprob_mono fun w hw => ?_
      unfold sparseOn at hw
      push Not at hw
      obtain ⟨H, hH, hsize, hdense⟩ := hw
      have hcard : H.card ≤ n := by simpa using H.card_le_univ
      exact ⟨H.card, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hcard),
        card_pos.mpr hH, hsize⟩, H, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
        (demand_le_iff (by omega)).mpr hdense⟩
    _ ≤ ∑ s ∈ sizes, qprob (failsAt (n := n) (k := k) (m := m) s) :=
      qprob_exists_mem_le sizes failsAt
    _ ≤ _ := (sum_le_sum fun s _ => qprob_failsAt_le (m := m) hn hkn s).trans
      (sum_witness_bound hk hn hm sizes (fun _ hs => (mem_filter.mp hs).2))

/-- For fixed `k ≥ 16`, all small sets are sparse with high probability.
The bound is uniform over the given range of clause counts. -/
theorem tendsto_sparseOn (hk : 16 ≤ k) (m : ℕ → ℕ)
    (hm : ∀ᶠ n : ℕ in atTop, m n ≤ 2 ^ k * n) :
    Tendsto (fun n : ℕ => qprob (fun w : Fin (m n) → Edge n k =>
      sparseOn (fun i => (w i).1) k (smallFrac k * n))) atTop (𝓝 1) := by
  have hl : Tendsto (fun n : ℕ => 1 - sparsityCost k / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (sparsityCost k)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => qprob_le_one _)
  filter_upwards [eventually_ge_atTop k, hm] with n hn h
  let _ : Nonempty (Edge n k) := edge_nonempty hn
  have hb := qprob_not_sparseOn_le hk hn h
  rw [qprob_not] at hb
  exact sub_le_comm.mp hb

/-- Uniform version of the sparsity estimate in the order of limits used in the paper. -/
theorem eventually_sparseOn :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, m n ≤ 2 ^ k * n) →
    Tendsto (fun n : ℕ => qprob (fun w : Fin (m n) → Edge n k =>
      sparseOn (fun i => (w i).1) k (smallFrac k * n))) atTop (𝓝 1) := by
  filter_upwards [eventually_ge_atTop 16] with k hk
  exact tendsto_sparseOn hk

end QubitThreshold
