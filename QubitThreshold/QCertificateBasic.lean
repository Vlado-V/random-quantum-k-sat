/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QCertificateDefs

/-!
# Changing a collection of certificates

Increasing the allowed height and adding rows both preserve marks.
If adjoining a single pattern changes the failure event, all but at most
one site of that pattern were already marked.
-/

@[expose] public section

open Finset
namespace RandomQSAT

variable {V I J : Type} {A : I → Finset V → Prop} {B : J → Finset V → Prop}
    {i : I} {v : V} {W : Finset V} {h h' m : ℕ}

theorem Cert.used (hC : Cert A h v i) : ∃ W, A i W ∧ v ∈ W := by
  cases h with
  | zero => simp [Cert] at hC
  | succ h =>
    rw [Cert] at hC
    obtain ⟨W, hW, hv, _⟩ := hC
    exact ⟨W, hW, hv⟩

theorem Cert.height (hC : Cert A h v i) (hh : h ≤ h') : Cert A h' v i := by
  induction h generalizing h' v i with
  | zero => simp [Cert] at hC
  | succ h ih =>
    cases h' with
    | zero => exact absurd hh (Nat.not_succ_le_zero _)
    | succ h' =>
      rw [Cert] at hC ⊢
      obtain ⟨W, hW, hv, hw⟩ := hC
      refine ⟨W, hW, hv, fun w hmem hne => ?_⟩
      obtain ⟨j, hj, hj'⟩ := hw w hmem hne
      exact ⟨j, hj, ih hj' (Nat.le_of_succ_le_succ hh)⟩

/-- A relabeling need only preserve distinctness between labels in use.
This permits unused identities in a fixed ambient space of clauses. -/
theorem Cert.map_active (hC : Cert A h v i) (f : I → J)
    (hmap : ∀ i W, A i W → B (f i) W)
    (hsep : ∀ i W j U, A i W → A j U → j ≠ i → f j ≠ f i) :
    Cert B h v (f i) := by
  induction h generalizing v i with
  | zero => simp [Cert] at hC
  | succ h ih =>
    rw [Cert] at hC ⊢
    obtain ⟨W, hW, hv, hw⟩ := hC
    refine ⟨W, hmap i W hW, hv, fun w hmem hne => ?_⟩
    obtain ⟨j, hj, hj'⟩ := hw w hmem hne
    obtain ⟨U, hU, _⟩ := hj'.used
    exact ⟨f j, hsep i W j U hW hU hj, ih hj'⟩

theorem Cert.map (hC : Cert A h v i) (f : I ↪ J)
    (hmap : ∀ i W, A i W → B (f i) W) : Cert B h v (f i) :=
  hC.map_active f hmap fun _ _ _ _ _ _ h => f.injective.ne h

theorem Cert.mono {B : I → Finset V → Prop} (hC : Cert A h v i)
    (hAB : ∀ i W, A i W → B i W) : Cert B h v i :=
  hC.map_active id hAB fun _ _ _ _ _ _ h => h

variable [Fintype V]

theorem certSites_mono {B : I → Finset V → Prop}
    (hAB : ∀ i W, A i W → B i W) (hh : h ≤ h') : certSites A h ⊆ certSites B h' := by
  intro v hv
  obtain ⟨i, hi⟩ := mem_certSites.mp hv
  exact mem_certSites.mpr ⟨i, (hi.mono hAB).height hh⟩

theorem certSites_map (f : I ↪ J) (hmap : ∀ i W, A i W → B (f i) W) :
    certSites A h ⊆ certSites B h := by
  intro v hv
  obtain ⟨i, hi⟩ := mem_certSites.mp hv
  exact mem_certSites.mpr ⟨f i, hi.map f hmap⟩

theorem certSites_withClause (C : Finset V → Prop) :
    certSites A h ⊆ certSites (withClause A C) h :=
  certSites_map ⟨some, Option.some_injective _⟩ fun _ _ h => h

theorem certSites_withPattern {C : Finset V → Prop} (hC : C W) :
    certSites (withPattern A W) h ⊆ certSites (withClause A C) h := by
  refine certSites_mono ?_ le_rfl
  rintro (_|i) U hU
  · change U = W at hU
    exact hU.symm ▸ hC
  · exact hU

/-- Embed an additional clause at an unused physical label. -/
theorem certSites_withClause_of_fresh {B : I → Finset V → Prop} {C : Finset V → Prop}
    (hAB : ∀ i U, A i U → B i U) (hi : ∀ U, ¬ A i U) (hCB : ∀ U, C U → B i U) :
    certSites (withClause A C) h ⊆ certSites B h := by
  let f : Option I → I := fun j => j.getD i
  have hmap : ∀ j U, withClause A C j U → B (f j) U := by
    rintro (_|j) U hU
    · exact hCB U hU
    · exact hAB j U hU
  have hsep : ∀ j U l T, withClause A C j U → withClause A C l T → l ≠ j → f l ≠ f j := by
    rintro (_|j) U (_|l) T hU hT hl
    · exact (hl rfl).elim
    · exact fun he => hi T ((show l = i from he) ▸ (show A l T from hT))
    · exact fun he => hi U ((show i = j from he).symm ▸ (show A j U from hU))
    · exact fun he => hl (congrArg some he)
  intro v hv
  obtain ⟨j, hj⟩ := mem_certSites.mp hv
  exact mem_certSites.mpr ⟨f j, hj.map_active f hmap hsep⟩

theorem certSites_fresh {B : I → Finset V → Prop}
    (hAB : ∀ i U, A i U → B i U) (hi : ∀ U, ¬ A i U) (hiW : B i W) :
    certSites (withPattern A W) h ⊆ certSites B h :=
  certSites_withClause_of_fresh hAB hi (fun _ h => h.symm ▸ hiW)

variable [DecidableEq V]

private lemma old_cert_of_many_unmarked (hw : ¬ (W \ certSites A h).card ≤ 1)
    {l : Option I} (hh : h' ≤ h) (hC : Cert (withPattern A W) h' v l) :
    ∃ i, l = some i ∧ Cert A h' v i := by
  induction h' generalizing v l with
  | zero => simp [Cert] at hC
  | succ h' ih =>
    rw [Cert] at hC
    obtain ⟨U, hU, hv, hchild⟩ := hC
    have hh' := Nat.le_of_succ_le hh
    cases l with
    | none =>
      change U = W at hU
      subst U
      have hsub : W \ certSites A h ⊆ {v} := by
        intro w hmem
        obtain ⟨hw', hnew⟩ := mem_sdiff.mp hmem
        rw [mem_singleton]
        by_contra hne
        obtain ⟨j, _, h⟩ := hchild w hw' hne
        obtain ⟨i, _, hi⟩ := ih hh' h
        exact hnew (mem_certSites.mpr ⟨i, hi.height hh'⟩)
      exact (hw ((card_le_card hsub).trans_eq (card_singleton v))).elim
    | some i =>
      refine ⟨i, rfl, ?_⟩
      rw [Cert]
      refine ⟨U, hU, hv, fun w hw' hne => ?_⟩
      obtain ⟨j, hj, h⟩ := hchild w hw' hne
      obtain ⟨i', hi', hi⟩ := ih hh' h
      exact ⟨i', fun h => hj (hi'.trans (congrArg some h)), hi⟩

/-- A pattern capable of changing the failure event has at most one site
outside the previously marked set. -/
theorem pivotal_mask (hf : certFail A h m) (hs : ¬ certFail (withPattern A W) h m) :
    (W \ certSites A h).card ≤ 1 := by
  by_contra hw
  apply hs
  refine lt_of_le_of_lt (card_le_card ?_) hf
  intro v hv
  obtain ⟨l, hl⟩ := mem_certSites.mp hv
  obtain ⟨i, _, hi⟩ := old_cert_of_many_unmarked hw le_rfl hl
  exact mem_certSites.mpr ⟨i, hi⟩

end RandomQSAT
