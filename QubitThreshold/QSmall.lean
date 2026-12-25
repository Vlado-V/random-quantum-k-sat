/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QMarkDefs
public import QubitThreshold.QSmallIncidence

/-!
# Two simultaneous estimates on small site sets

Uniformly over all sets of at most `rare k L * n` sites, we control both
the number of internal clauses and the total number of incident clauses.
The first failure probability is of order `1 / n`, the second decays
exponentially. Clause labels are sampled independently, with repeated
supports allowed.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology

namespace RandomQSAT
open SmallSets

variable {n m k : ℕ} {L : ℝ}

/-- A union over site sets of a fixed cardinality. -/
private theorem sum_site_sets {Ω : Type} [Fintype Ω] {s : ℕ} {B : ℝ}
    (P : Finset (Fin n) → Ω → Prop)
    (h : ∀ H, H.card = s → qprob (P H) ≤ B) :
    qprob (fun w => ∃ H ∈ (univ : Finset (Fin n)).powersetCard s, P H w) ≤
      (n.choose s : ℝ) * B := by
  let sets := (univ : Finset (Fin n)).powersetCard s
  calc
    _ ≤ ∑ H ∈ sets, qprob (P H) := qprob_exists_mem_le sets P
    _ ≤ ∑ _H ∈ sets, B := sum_le_sum fun H hH => h H (mem_powersetCard.mp hH).2
    _ = _ := by simp [sets, card_powersetCard]

private def denseAt (s : ℕ) (w : Fin m → Edge n k) : Prop :=
  ∃ H ∈ (univ : Finset (Fin n)).powersetCard s, demand k s ≤ (internal (supports w) H).card

private theorem qprob_denseAt_le (hn : 0 < n) (hkn : k ≤ n) (s : ℕ) :
    qprob (denseAt (n := n) (k := k) (m := m) s) ≤
      (n.choose s : ℝ) * (m.choose (demand k s) : ℝ) * ((s : ℝ) / n) ^ (k * demand k s) := by
  rw [mul_assoc]
  refine sum_site_sets (fun H (w : Fin m → Edge n k) =>
    demand k s ≤ (internal (supports w) H).card) ?_
  intro H hH
  exact (qprob_internal_ge_le hn hkn H (demand k s)).trans_eq (by rw [hH])

/-- Finite-size form of the internal sparsity estimate. -/
theorem qprob_not_siteSparse_le (hk : 16 ≤ k) (hL : (k : ℝ) ^ 2 ≤ L)
    (hkn : k ≤ n) (hm : (m : ℝ) ≤ L * n) :
    qprob (fun w : Fin m → Edge n k => ¬ siteSparse (supports w) k L) ≤ cost k L / n := by
  classical
  have hn : 0 < n := by omega
  let sizes := (range (n + 1)).filter fun s : ℕ => 0 < s ∧ (s : ℝ) ≤ rare k L * n
  calc
    _ ≤ qprob (fun w : Fin m → Edge n k => ∃ s ∈ sizes, denseAt s w) := by
      refine qprob_mono fun w hw => ?_
      simp only [siteSparse, Fintype.card_fin] at hw
      push Not at hw
      obtain ⟨H, hH, hsize, hdense⟩ := hw
      have hcard : H.card ≤ n := by simpa using H.card_le_univ
      exact ⟨H.card, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hcard),
        card_pos.mpr hH, hsize⟩, H, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
        (demand_le_iff (by omega)).mpr hdense⟩
    _ ≤ ∑ s ∈ sizes, qprob (denseAt (n := n) (k := k) (m := m) s) :=
      qprob_exists_mem_le sizes denseAt
    _ ≤ _ := (sum_le_sum fun s _ => qprob_denseAt_le (m := m) hn hkn s).trans
      (sum_witness_bound hk hL hn hm sizes (fun _ hs => (mem_filter.mp hs).2))

/-- The internal sparsity estimate holds with high probability. -/
theorem tendsto_siteSparse (hk : 16 ≤ k) (hL : (k : ℝ) ^ 2 ≤ L) (m : ℕ → ℕ)
    (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ L * n) :
    Tendsto (fun n : ℕ => qprob (fun w : Fin (m n) → Edge n k =>
      siteSparse (supports w) k L)) atTop (𝓝 1) := by
  have hl : Tendsto (fun n : ℕ => 1 - cost k L / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (cost k L)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => qprob_le_one _)
  filter_upwards [eventually_ge_atTop k, hm] with n hn h
  let _ : Nonempty (Edge n k) := edge_nonempty hn
  have hb := qprob_not_siteSparse_le hk hL hn h
  rw [qprob_not] at hb
  exact sub_le_comm.mp hb

private theorem qprob_hit_le (hn : 0 < n) (hkn : k ≤ n)
    (H : Finset (Fin n)) (hH : (H.card : ℝ) ≤ rare k L * n) :
    qprob (fun e : Edge n k => (e.1 ∩ H).Nonempty) ≤ k * rare k L := by
  calc
    _ ≤ qprob (fun e : Edge n k => ∃ v ∈ H, v ∈ e.1) := by
      refine qprob_mono fun e he => ?_
      obtain ⟨v, hv⟩ := he
      exact ⟨v, (mem_inter.mp hv).2, (mem_inter.mp hv).1⟩
    _ ≤ ∑ v ∈ H, qprob (fun e : Edge n k => v ∈ e.1) :=
      qprob_exists_mem_le H (fun v (e : Edge n k) => v ∈ e.1)
    _ = H.card * ((k : ℝ) / n) := by simp [qprob_mem_edge hkn]
    _ ≤ rare k L * n * ((k : ℝ) / n) := by gcongr
    _ = _ := by field_simp

private def manyHits (t : ℕ) (H : Finset (Fin n)) (w : Fin m → Edge n k) : Prop :=
  t ≤ (univ.filter fun i => ((w i).1 ∩ H).Nonempty).card

private theorem qprob_manyHits_le (hk : 16 ≤ k)
    (hkn : k ≤ n) (H : Finset (Fin n)) (hH : (H.card : ℝ) ≤ rare k L * n) (t : ℕ) :
    qprob (manyHits (m := m) (k := k) t H) ≤ (m.choose t : ℝ) * (k * rare k L) ^ t := by
  let _ : Nonempty (Edge n k) := edge_nonempty hkn
  let B := (univ : Finset (Fin m)).powersetCard t
  let P := fun (b : Finset (Fin m)) (w : Fin m → Edge n k) => ∀ i ∈ b, ((w i).1 ∩ H).Nonempty
  calc
    _ ≤ qprob (fun w => ∃ b ∈ B, P b w) := by
      refine qprob_mono fun w hw => ?_
      obtain ⟨b, hb, hbt⟩ := exists_subset_card_eq hw
      exact ⟨b, mem_powersetCard.mpr ⟨subset_univ _, hbt⟩, fun i hi => (mem_filter.mp (hb hi)).2⟩
    _ ≤ ∑ b ∈ B, qprob (P b) := qprob_exists_mem_le B P
    _ ≤ ∑ _b ∈ B, (k * rare k L) ^ t := by
      refine sum_le_sum fun b hb => ?_
      dsimp only [P]
      rw [qprob_forall_mem b (fun e : Edge n k => (e.1 ∩ H).Nonempty),
        (mem_powersetCard.mp hb).2]
      exact pow_le_pow_left₀ (qprob_nonneg _) (qprob_hit_le (by omega) hkn H hH) _
    _ = _ := by simp [B, card_powersetCard]

/-- The event of too many incidences is increasing in the set of sites.
It suffices to rule it out at the largest allowed size. -/
private theorem pad_sites (hk : 16 ≤ k) (hL : (k : ℝ) ^ 2 ≤ L)
    (w : Fin m → Edge n k) (hw : ¬ siteIncident (supports w) k L) :
    ∃ S ∈ (univ : Finset (Fin n)).powersetCard ⌊rare k L * n⌋₊,
      manyHits ⌈boundary k L * n⌉₊ S w := by
  simp only [siteIncident, Fintype.card_fin] at hw
  push Not at hw
  obtain ⟨H, hH, hh⟩ := hw
  have hbound : ⌊rare k L * n⌋₊ ≤ (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    exact Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) (rare_le_one hk hL))
  obtain ⟨S, hHS, hS, hsize⟩ :=
    exists_subsuperset_card_eq (subset_univ H) (Nat.le_floor hH) hbound
  refine ⟨S, mem_powersetCard.mpr ⟨hS, hsize⟩, (Nat.ceil_le.mpr hh.le).trans ?_⟩
  refine card_le_card fun i hi => ?_
  obtain ⟨hi', v, hv⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi', v, mem_inter.mpr ⟨(mem_inter.mp hv).1, hHS (mem_inter.mp hv).2⟩⟩

/-- Finite-size form of the incidence estimate. -/
theorem qprob_not_siteIncident_le (hk : 16 ≤ k) (hL : (k : ℝ) ^ 2 ≤ L)
    (hkn : k ≤ n) (hm : (m : ℝ) ≤ L * n) :
    qprob (fun w : Fin m → Edge n k => ¬ siteIncident (supports w) k L) ≤
      Real.exp (-(boundary k L * n)) := by
  let s := ⌊rare k L * n⌋₊
  let t := ⌈boundary k L * n⌉₊
  have hL' : 0 < L := lt_of_lt_of_le (by norm_num) (scale_bounds hk hL).1
  have hs : (s : ℝ) ≤ rare k L * n := Nat.floor_le (by unfold rare; positivity)
  have ht : boundary k L * n ≤ t := Nat.le_ceil _
  calc
    _ ≤ qprob (fun w : Fin m → Edge n k =>
          ∃ S ∈ (univ : Finset (Fin n)).powersetCard s, manyHits t S w) :=
      qprob_mono (pad_sites hk hL)
    _ ≤ (n.choose s : ℝ) * ((m.choose t : ℝ) * (k * rare k L) ^ t) := by
      refine sum_site_sets (manyHits t) ?_
      intro H hH
      exact qprob_manyHits_le hk hkn H (hH.symm ▸ hs) t
    _ ≤ _ := by rw [← mul_assoc]; exact incidence_bound hk hL hm hs ht

/-- Uniformly over all small sets, their incident labels are few with high probability. -/
theorem tendsto_siteIncident (hk : 16 ≤ k) (hL : (k : ℝ) ^ 2 ≤ L) (m : ℕ → ℕ)
    (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ L * n) :
    Tendsto (fun n : ℕ => qprob (fun w : Fin (m n) → Edge n k =>
      siteIncident (supports w) k L)) atTop (𝓝 1) := by
  have hL' : 0 < L := lt_of_lt_of_le (by norm_num) (scale_bounds hk hL).1
  have hb : 0 < boundary k L := by unfold boundary; positivity
  have ht : Tendsto (fun n : ℕ => boundary k L * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hb
  have hl : Tendsto (fun n : ℕ => 1 - Real.exp (-(boundary k L * n))) atTop (𝓝 1) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => qprob_le_one _)
  filter_upwards [eventually_ge_atTop k, hm] with n hn h
  let _ : Nonempty (Edge n k) := edge_nonempty hn
  have hp := qprob_not_siteIncident_le hk hL hn h
  rw [qprob_not] at hp
  exact sub_le_comm.mp hp

end RandomQSAT
