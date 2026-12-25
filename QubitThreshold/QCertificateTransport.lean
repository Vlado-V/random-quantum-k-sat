/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QCertificateCopies

/-! # Transport from a first batch to a larger sample -/

@[expose] public section

open Finset
namespace RandomQSAT
variable {V I J : Type} [Fintype V] {A : I → Finset V → Prop} {B : J → Finset V → Prop}
    {U : Finset V} {h m : ℕ}

/-- Extra labels without any offered rows are immaterial. -/
theorem certSites_map_eq (f : I ↪ J) (hmap : ∀ i W, A i W ↔ B (f i) W)
    (hall : ∀ j W, B j W → ∃ i, j = f i) :
    certSites A h = certSites B h := by
  refine Subset.antisymm (certSites_map f (fun i W => (hmap i W).mp)) ?_
  intro v hv
  obtain ⟨j, hC⟩ := mem_certSites.mp hv
  obtain ⟨W, hj, _⟩ := hC.used
  obtain ⟨i, hi⟩ := hall j W hj
  refine mem_certSites.mpr ⟨i, hC.relabel (fun j i => j = f i) hi ?_ ?_⟩
  · rintro j i U rfl hU
    exact (hmap i U).mpr hU
  · rintro j i l W U rfl _ hl hne
    obtain ⟨y, hy⟩ := hall l U hl
    exact ⟨y, hy, fun he => hne (hy.trans (congrArg f he))⟩

theorem certSites_allowed (hA : ∀ i W, A i W → W ⊆ U) : certSites A h ⊆ U := by
  intro v hv
  obtain ⟨i, hi⟩ := mem_certSites.mp hv
  obtain ⟨W, hW, hvW⟩ := hi.used
  exact hA i W hW hvW

theorem exists_certified_subset (hA : ∀ i W, A i W → W ⊆ U) (hf : ¬ certFail A h m) :
    ∃ S ⊆ U, S.card = m ∧ S ⊆ certSites A h := by
  obtain ⟨S, hs, hcard⟩ := exists_subset_card_eq (show m ≤ (certSites A h).card from not_lt.mp hf)
  exact ⟨S, hs.trans (certSites_allowed hA), hcard, hs⟩

/-- Count closing clauses, even when different clauses close different words. -/
theorem card_closing_le_badRoots {F P : Type} [Fintype J] [DecidableEq V]
    {q r k K : ℕ} [NeZero q] {e : J → Finset V} {a : J → Fin r → Word q V}
    {x : P → Word q V} {R : P → I → Finset V → Prop}
    (hu : ∀ j, (e j).card = k) (hk : (k + 1) ^ (h + 1) ≤ K)
    (f : I ↪ J) (g : F ↪ J) (hsep : ∀ i j, f i ≠ g j)
    (hreal : ∀ p i W, R p i W → realMask e a (x p) (f i) W)
    (T : Finset F)
    (hclose : ∀ j ∈ T, ∃ p W, realMask e a (x p) (g j) W ∧ W ⊆ certSites (R p) h)
    (hs : ∀ p, ¬ Witness e a (x p)) :
    T.card ≤ (badRoots e k K).card := by
  classical
  rw [← card_image_of_injective T g.injective]
  apply card_le_card
  intro j hj
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
  obtain ⟨p, W, hW, hcert⟩ := hclose l hl
  rw [mem_badRoots]
  intro ht
  apply hs p
  refine witness_of_closing hu ht hk (A := realMask e a (x p)) (fun _ _ h => h) hW ?_
  intro v hv
  obtain ⟨i, hi⟩ := mem_certSites.mp (hcert hv)
  exact ⟨f i, hsep i l, hi.map f (hreal p)⟩

end RandomQSAT
