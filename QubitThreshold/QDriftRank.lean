/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QDriftFinite
public import QubitThreshold.QPivot

/-!
# One-step rank bound for a residual coordinate family

Use the pivots of a minimizing subspace of the residual plane. For each
fresh support, an extension by product rows loses at least the rank supplied
by that pivot set. Averaging over supports then gives a multiplicative bound.
-/

@[expose] public section
open QubitThreshold Finset Module
namespace RandomQSAT.FinalDrift

variable {q n k r : ℕ} {L R u v : ℝ} {A F : Finset (Word q (Fin n))}

theorem sum_le_of_avgMin (hkn : k ≤ n) (hL : 0 < L) (hF : F.Nonempty)
    (hR : R ≤ avgMin F k L) (d : Edge n k → ℝ)
    (hd : ∀ T : Edge n k, (∑ x ∈ F, min L (Real.exp (fiberV F T.1 x))) ≤
      L * ((F.card : ℝ) - d T)) :
    (∑ T, d T) ≤ Fintype.card (Edge n k) * Real.exp (-(R / L)) * F.card := by
  have := edge_nonempty hkn
  have hp : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  have hT : (0 : ℝ) < Fintype.card (Edge n k) := by
    exact_mod_cast Fintype.card_pos (α := Edge n k)
  rw [avgMin, fiberMean_eq, le_div_iff₀ hT, le_div_iff₀ hp] at hR
  have hsum := hR.trans (sum_le_sum (s := univ) fun T _ => hd T)
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hdiv := (div_le_iff₀ hL).mpr (hsum.trans_eq (mul_comm _ _))
  have hexp : 1 - R/L ≤ Real.exp (-(R/L)) := by
    rw [sub_eq_add_neg, add_comm]
    exact Real.add_one_le_exp _
  calc
    _ ≤ (Fintype.card (Edge n k) : ℝ) * F.card -
        R * Fintype.card (Edge n k) * F.card / L := le_sub_comm.mp hdiv
    _ = Fintype.card (Edge n k) * (1 - R/L) * F.card := by ring
    _ ≤ _ := by gcongr

/-- A bound valid for all large enough pivot families is inherited by the
minimum satisfying dimension of each fresh prefix. -/
theorem oneStep_of_avgMin (hq : 2 ≤ q) (hr : 0 < r) (hkn : k ≤ n)
    (hL : L = scale q r k)
    (hm : ∀ F ⊆ A, (F.card : ℝ) ≤ cut q n k u → cut q n k v ≤ (F.card : ℝ) →
      R ≤ avgMin F k L) :
    OneStep r k A u v (R / L) := by
  intro m w hu hv
  obtain ⟨f, hf⟩ := attained r A w
  let W := coordPlane A ⊓ solution (supports w) (prodRows (supports w) f)
  have hW : W ≤ coordPlane A := inf_le_left
  obtain ⟨F, hFA, hcard, hpivot⟩ := exists_pivots_exp hq hW
  have hD : F.card = residual r A w := hcard.trans hf
  rw [← hD] at hu hv ⊢
  have hq' : 0 < q := by omega
  have hpos : 0 < L := by rw [hL, scale]; positivity
  have hF : F.Nonempty := card_pos.mp (by exact_mod_cast (cut_pos hq' n k v).trans_le hv)
  refine sum_le_of_avgMin hkn hpos hF (hm F hFA hu hv)
    (fun T => residual r A (Fin.snoc w T)) ?_
  intro T
  obtain ⟨g, hg⟩ := hpivot T.1 r hr
  rw [T.property, ← hL, ← hcard] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
    (Nat.cast_le.mpr (residual_snoc_le_trial A w f T g))) hpos.le)

end RandomQSAT.FinalDrift
