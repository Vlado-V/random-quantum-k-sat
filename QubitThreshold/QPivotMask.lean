/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QPivotMaskDefs
public import QubitThreshold.QCertificateTransport
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Pivotal insertions in a mixed history

One abstract mask is offered at each active abstract label. If its insertion
changes the event, the label was unused. The new mask can then be viewed as
a single fresh clause, and any additional sampled clause offering that mask
also changes the event.
-/

@[expose] public section
open Finset
namespace RandomQSAT

variable {n k q r j h m : ℕ} [NeZero q]
  {active : Prop} {w : Fin j → Clause n k q r} {B : Clause n k q r}
  {x : Word q (Fin n)} {U W : Finset (Fin n)} {S T : Masks n}

/-- At physical length zero only the independent masks contribute. -/
theorem mixedFail_zero {w₀ : Fin 0 → Clause n k q r} :
    mixedFail active h m w₀ x U S ↔ (active → certFail (absRules S) h m) := by
  have he : certSites (absRules S) h = certSites (mixedRules w₀ x U S) h := by
    refine certSites_map_eq ⟨Sum.inr, fun _ _ he => Sum.inr.inj he⟩
      (fun _ _ => Iff.rfl) ?_
    rintro (i | W) _ _
    · exact Fin.elim0 i
    · exact ⟨W, rfl⟩
  unfold mixedFail certFail
  rw [he]

/-- With no abstract bits we recover the sampled process. -/
theorem mixedFail_empty :
    mixedFail active h m w x U ∅ ↔ (active → certFail (earlyRules w x U) h m) := by
  have he : certSites (earlyRules w x U) h = certSites (mixedRules w x U ∅) h := by
    refine certSites_map_eq ⟨Sum.inl, fun _ _ he => Sum.inl.inj he⟩
      (fun _ _ => Iff.rfl) ?_
    rintro (i | W) _ hW
    · exact ⟨i, rfl⟩
    · exact (notMem_empty W hW.1).elim
  unfold mixedFail certFail
  rw [he]

theorem mixedFail.mono (hT : mixedFail active h m w x U T) (hst : S ⊆ T) :
    mixedFail active h m w x U S := by
  have he : certSites (mixedRules w x U S) h ⊆ certSites (mixedRules w x U T) h := by
    refine certSites_mono ?_ le_rfl
    rintro (i | V) _ hV
    · exact hV
    · exact ⟨hst hV.1, hV.2⟩
  exact fun ha => lt_of_le_of_lt (card_le_card he) (hT ha)

/-- The abstract bit of a fresh mask plays the role of a new label
offering that mask alone. -/
theorem certSites_mixed_insert (hf : W ∉ S) :
    certSites (mixedRules w x U (insert W S)) h =
      certSites (withPattern (mixedRules w x U S) W) h := by
  refine certSites_eq_withClause (i := Sum.inr W) (fun _ h => hf h.1) ?_
  rintro (i | V) T
  · simp [mixedRules]
  · simp only [mixedRules, Sum.elim_inr, absRules, mem_insert, Sum.inr.injEq]
    grind

/-- Map a new physical label to the final entry of an extended sample.
The abstract labels and the earlier physical entries keep their identities. -/
private def snocClause (n j : ℕ) :
    Option (Fin j ⊕ Finset (Fin n)) ↪ Fin (j + 1) ⊕ Finset (Fin n) where
  toFun
    | none => Sum.inl (Fin.last j)
    | some (.inl i) => Sum.inl i.castSucc
    | some (.inr W) => Sum.inr W
  inj' := by
    rintro (_ | (i | V)) (_ | (l | T)) he <;> simp_all [Fin.castSucc_ne_last, Ne.symm]

theorem certSites_mixed_snoc :
    certSites (mixedRules (Fin.snoc w B) x U S) h =
      certSites (withClause (mixedRules w x U S)
        (fun W => early k U W ∧ ∃ l, matchMask B x l W)) h := by
  symm
  refine certSites_map_eq (snocClause n j) ?_ ?_
  · rintro (_ | (i | V)) T
    · change _ ↔ early k U T ∧ ∃ l, matchMask
        (Fin.snoc (α := fun _ => Clause n k q r) w B (Fin.last j)) x l T
      rw [Fin.snoc_last]
      rfl
    · change _ ↔ early k U T ∧ ∃ l, matchMask
        (Fin.snoc (α := fun _ => Clause n k q r) w B i.castSucc) x l T
      rw [Fin.snoc_castSucc]
      rfl
    · exact Iff.rfl
  · rintro (i | V) _ _
    · induction i using Fin.lastCases with
      | last => exact ⟨none, rfl⟩
      | cast i => exact ⟨some (.inl i), rfl⟩
    · exact ⟨some (.inr V), rfl⟩

theorem mixedFail.snoc (hs : mixedFail active h m (Fin.snoc w B) x U S) :
    mixedFail active h m w x U S := by
  intro ha
  have hf := hs ha
  unfold certFail at hf ⊢
  rw [certSites_mixed_snoc] at hf
  exact lt_of_le_of_lt (card_le_card (certSites_withClause _)) hf

/-- A pivotal insertion is fresh and the active process changes status
when a single fresh label offers the specified mask. -/
theorem pivotMasks_transition (hp : W ∈ pivotMasks active h m w x U S) :
    active ∧ W ∉ S ∧ certFail (mixedRules w x U S) h m ∧
      ¬ certFail (withPattern (mixedRules w x U S) W) h m := by
  obtain ⟨_, hf, hs⟩ := mem_pivotMasks.mp hp
  have ha : active := Classical.byContradiction fun h => hs (.inactive h)
  have hn : W ∉ S := fun hw => hs (by rwa [insert_eq_of_mem hw])
  refine ⟨ha, hn, hf ha, fun h' => hs (fun _ => ?_)⟩
  unfold certFail
  rw [certSites_mixed_insert hn]
  exact h'

/-- A single marked set controls all possible pivots of one history.
If the label is inactive or has no pivotal masks, take the empty set. -/
theorem pivotMasks_geometry (active : Prop) (h m : ℕ) (w : Fin j → Clause n k q r)
    (x : Word q (Fin n)) (U : Finset (Fin n)) (S : Masks n) :
    ∃ M : Finset (Fin n), M.card ≤ m ∧
      ∀ W ∈ pivotMasks active h m w x U S, early k U W ∧ (W \ M).card ≤ 1 := by
  by_cases hp : (pivotMasks active h m w x U S).Nonempty
  · obtain ⟨W, hW⟩ := hp
    have hf := (pivotMasks_transition hW).2.2.1
    refine ⟨certSites (mixedRules w x U S) h, Nat.le_of_lt hf, ?_⟩
    intro T hT
    exact ⟨(mem_pivotMasks.mp hT).1, pivotal_mask hf (pivotMasks_transition hT).2.2.2⟩
  · refine ⟨∅, Nat.zero_le m, fun W hW => ?_⟩
    exact (hp ⟨W, hW⟩).elim

/-- One matching row of a fresh physical clause is enough to realize
the corresponding improvement of the abstract process. -/
theorem not_mixedFail_snoc_of_hits (hh : hits B x (pivotMasks active h m w x U S)) :
    ¬ mixedFail active h m (Fin.snoc w B) x U S := by
  obtain ⟨l, W, hW, hl⟩ := hh
  obtain ⟨ha, _, _, hn⟩ := pivotMasks_transition hW
  intro hu
  have hf := hu ha
  unfold certFail at hf
  rw [certSites_mixed_snoc] at hf
  apply hn
  refine lt_of_le_of_lt (card_le_card (certSites_withPattern ?_)) hf
  exact ⟨(mem_pivotMasks.mp hW).1, l, hl⟩

end RandomQSAT
