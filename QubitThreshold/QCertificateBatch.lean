/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QCertificate

/-!
# Successive batches of clauses

Previously marked sites may be reused in the next round. The embedding of
the active labels into physical clauses also transports certificates when
the ambient label set is infinite.
-/

@[expose] public section

open Finset
namespace RandomQSAT

variable {V I J : Type} [Fintype V] {h m : ℕ}
    {A B : I → Finset V → Prop} {i : I} {W : Finset V}

theorem certFail.mono (hB : certFail B h m)
    (hAB : ∀ j U, A j U → B j U) : certFail A h m :=
  lt_of_le_of_lt (card_le_card (certSites_mono hAB le_rfl)) hB

/-- A new clause offering a pivotal pattern prevents failure. -/
theorem not_certFail_of_pattern
    (hAB : ∀ j U, A j U → B j U) (hi : ∀ U, ¬ A i U)
    (hiW : B i W) (hp : ¬ certFail (withPattern A W) h m) : ¬ certFail B h m :=
  fun hB => hp (lt_of_le_of_lt (card_le_card (certSites_fresh hAB hi hiW)) hB)

variable [DecidableEq V]

/-- One fresh row extends the previous certificates by one level. -/
theorem Cert.of_fresh {v : V} (hAB : ∀ j U, A j U → B j U) (hi : ∀ U, ¬ A i U)
    (hiW : B i W) (hv : v ∈ W) (hprev : W.erase v ⊆ certSites A h) :
    Cert B (h + 1) v i := by
  rw [Cert]
  refine ⟨W, hiW, hv, fun w hw hne => ?_⟩
  obtain ⟨j, hj⟩ := mem_certSites.mp (hprev (mem_erase.mpr ⟨hne, hw⟩))
  obtain ⟨U, hU, _⟩ := hj.used
  exact ⟨j, fun heq => hi U (heq ▸ hU), hj.mono hAB⟩

/-- All updates can be made simultaneously from the same earlier collection.
No distinctness across different new sites is necessary. -/
theorem certSites_round {S T : Finset V} (hAB : ∀ j U, A j U → B j U)
    (hS : S ⊆ certSites A h)
    (hnew : ∀ v ∈ T, v ∉ S → ∃ i W, (∀ U, ¬ A i U) ∧ B i W ∧ v ∈ W ∧ W.erase v ⊆ S) :
    T ⊆ certSites B (h + 1) := by
  intro v hv
  by_cases hvS : v ∈ S
  · exact certSites_mono hAB (Nat.le_succ h) (hS hvS)
  obtain ⟨i, W, hi, hiW, hvW, hWS⟩ := hnew v hv hvS
  exact mem_certSites.mpr ⟨i, .of_fresh hAB hi hiW hvW (hWS.trans hS)⟩

variable {q r k K : ℕ} [NeZero q]
    {e : J → Finset V} {a : J → Fin r → Word q V} {σ : Word q V}

/-- If the word survives, every fresh closing clause fails the tree test.
The map from the process labels to the physical labels need only be injective
on active labels. -/
theorem closing_subset_badRoots [Fintype J] {S : Finset J}
    (hu : ∀ j, (e j).card = k) (hk : (k + 1) ^ (h + 1) ≤ K)
    (f : I → J) (hreal : ∀ j U, A j U → realMask e a σ (f j) U)
    (hsep : ∀ i W j U, A i W → A j U → j ≠ i → f j ≠ f i)
    (hfresh : ∀ j U, A j U → f j ∉ S)
    (hclose : ∀ j ∈ S, ∃ W, realMask e a σ j W ∧ W ⊆ certSites A h)
    (hs : ¬ Witness e a σ) : S ⊆ badRoots e k K := by
  intro j hj
  rw [mem_badRoots]
  intro ht
  obtain ⟨W, hW, hcert⟩ := hclose j hj
  apply hs
  refine witness_of_closing hu ht hk (A := realMask e a σ) (fun _ _ h => h) hW ?_
  intro v hv
  obtain ⟨i, hi⟩ := mem_certSites.mp (hcert hv)
  obtain ⟨U, hU, _⟩ := hi.used
  exact ⟨f i, fun he => hfresh i U hU (he.symm ▸ hj), hi.map_active f hreal hsep⟩

end RandomQSAT
