/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSamplingMonotone

/-!
# Closure bounds for satisfiable and unsatisfiable densities

The two threshold definitions involve a supremum and an infimum. We first
exhibit members of the two regions and verify the required boundedness.
The bounds leave the behavior at the individual endpoints open.
-/

@[expose] public section
open QubitThreshold Filter Topology
namespace RandomQSAT

variable {q r k : ℕ} {s : Sampling} {d : RowModel} {a b x L : ℝ}

/-- Satisfiability for arbitrary rows implies satisfiability in either generic model. -/
theorem satRegion_of_general (hk : 3 ≤ k) (s : Sampling) (d : RowModel)
    (hL : 0 ≤ L) (hx : 0 ≤ x)
    (h : Tendsto (fun n => qprob (fun w : Fin (count n k L x) → Edge n k =>
      0 < gDim q r (supports w))) atTop (𝓝 1)) :
    x * L / (k : ℝ)^2 ∈ satRegion s d q r k := by
  refine ⟨by positivity, ?_⟩
  have hs := (jointProb_tendsto_iff hk s q r L x (fun _ g p => 0 < d.select g p)).mpr
    (qprob_tendsto_mono (Eventually.of_forall fun _ w ht =>
      lt_of_lt_of_le ht (d.bounds q r (supports w)).1) h)
  simpa only [count_eq_density] using hs

/-- Vanishing for product rows implies vanishing in either generic model. -/
theorem unsatRegion_of_product (hk : 3 ≤ k) (s : Sampling) (d : RowModel)
    (hL : 0 ≤ L) (hx : 0 ≤ x)
    (h : Tendsto (fun n => qprob (fun w : Fin (count n k L x) → Edge n k =>
      pDim q r (supports w) = 0)) atTop (𝓝 1)) :
    x * L / (k : ℝ)^2 ∈ unsatRegion s d q r k := by
  refine ⟨by positivity, ?_⟩
  have hu := (jointProb_tendsto_iff hk s q r L x (fun _ g p => d.select g p = 0)).mpr
    (qprob_tendsto_mono (Eventually.of_forall fun _ w ht =>
      Nat.eq_zero_of_le_zero ((d.bounds q r (supports w)).2.trans_eq ht)) h)
  simpa only [count_eq_density] using hu

theorem satRegion_bddAbove (hk : 3 ≤ k) (hu : (unsatRegion s d q r k).Nonempty) :
    BddAbove (satRegion s d q r k) := by
  obtain ⟨b, hb⟩ := hu
  exact ⟨b, fun _ ha => (satRegion_lt_unsatRegion hk ha hb).le⟩

theorem unsatRegion_bddBelow (s : Sampling) (d : RowModel) (q r k : ℕ) :
    BddBelow (unsatRegion s d q r k) := ⟨0, fun _ h => h.1⟩

theorem alphaSat_le_alphaUnsat (hk : 3 ≤ k) (hs : (satRegion s d q r k).Nonempty)
    (hu : (unsatRegion s d q r k).Nonempty) : alphaSat s d q r k ≤ alphaUnsat s d q r k :=
  csSup_le hs fun _ ha => le_csInf hu fun _ hb => (satRegion_lt_unsatRegion hk ha hb).le

theorem threshold_density_bounds (hk : 3 ≤ k) (ha : a ∈ satRegion s d q r k)
    (hb : b ∈ unsatRegion s d q r k) :
    a ≤ alphaSat s d q r k ∧ alphaSat s d q r k ≤ alphaUnsat s d q r k ∧
      alphaUnsat s d q r k ≤ b :=
  ⟨le_csSup (satRegion_bddAbove hk ⟨b, hb⟩) ha,
    alphaSat_le_alphaUnsat hk ⟨a, ha⟩ ⟨b, hb⟩, csInf_le (unsatRegion_bddBelow s d q r k) hb⟩

/-- Away from its endpoint, each region is an interval determined by its threshold. -/
theorem threshold_regions (hk : 3 ≤ k) (hs : (satRegion s d q r k).Nonempty)
    (hu : (unsatRegion s d q r k).Nonempty) :
    Set.Ico 0 (alphaSat s d q r k) ⊆ satRegion s d q r k ∧
    satRegion s d q r k ⊆ Set.Icc 0 (alphaSat s d q r k) ∧
    Set.Ioi (alphaUnsat s d q r k) ⊆ unsatRegion s d q r k ∧
    unsatRegion s d q r k ⊆ Set.Ici (alphaUnsat s d q r k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, hab⟩ := exists_lt_of_lt_csSup hs ha.2
    exact satRegion_down hk ha.1 hab.le hb
  · exact fun _ ha => ⟨ha.1, le_csSup (satRegion_bddAbove hk hu) ha⟩
  · intro b hb
    obtain ⟨a, ha, hab⟩ := exists_lt_of_csInf_lt hu hb
    exact unsatRegion_up hk ha hab.le
  · exact fun _ hb => csInf_le (unsatRegion_bddBelow s d q r k) hb

/-- The two endpoints trap both normalized thresholds. -/
theorem scaled_threshold_bounds (hk : 3 ≤ k) (hL : 0 < L) {lo hi : ℝ}
    (ha : lo * L / (k : ℝ)^2 ∈ satRegion s d q r k)
    (hb : hi * L / (k : ℝ)^2 ∈ unsatRegion s d q r k) :
    lo ≤ (k : ℝ)^2 * alphaSat s d q r k / L ∧
    (k : ℝ)^2 * alphaSat s d q r k / L ≤ (k : ℝ)^2 * alphaUnsat s d q r k / L ∧
    (k : ℝ)^2 * alphaUnsat s d q r k / L ≤ hi := by
  obtain ⟨hs, hm, hu⟩ := threshold_density_bounds hk ha hb
  have hk' : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < k)).ne'
  refine ⟨?_, by gcongr, ?_⟩
  · calc
      lo = (k : ℝ)^2 * (lo * L / (k : ℝ)^2) / L := by field_simp
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (k : ℝ)^2 * (hi * L / (k : ℝ)^2) / L := by gcongr
      _ = hi := by field_simp

end RandomQSAT
