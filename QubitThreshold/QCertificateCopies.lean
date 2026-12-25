/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QCertificateBatch

/-!
# Certificates in a process with clause counts

A type may occur repeatedly. Two copies of each type suffice for all
certificates because only consecutive identities must differ. Increasing
a count by one is equivalent to adjoining one clause of the given type.
-/

@[expose] public section

open Finset
namespace RandomQSAT

variable {V I J : Type} {A : I → Finset V → Prop} {B : J → Finset V → Prop}
    {i : I} {j : J} {v : V} {W : Finset V} {h : ℕ}

/-- Relabeling along a relation can depend on the parent label. -/
theorem Cert.relabel (hC : Cert A h v i) (R : I → J → Prop) (hij : R i j)
    (hmap : ∀ i j W, R i j → A i W → B j W)
    (hstep : ∀ i j l W U, R i j → A i W → A l U → l ≠ i → ∃ y, R l y ∧ y ≠ j) :
    Cert B h v j := by
  induction h generalizing v i j with
  | zero => simp [Cert] at hC
  | succ h ih =>
    rw [Cert] at hC ⊢
    obtain ⟨W, hW, hv, hchild⟩ := hC
    refine ⟨W, hmap i j W hij hW, hv, fun w hw hne => ?_⟩
    obtain ⟨l, hl, hch⟩ := hchild w hw hne
    obtain ⟨U, hU, _⟩ := hch.used
    obtain ⟨y, hy, hy'⟩ := hstep i j l W U hij hW hU hl
    exact ⟨y, hy', ih hch hy⟩

/-- Each occurrence has a separate label, even for a repeated clause. -/
def certCopies (A : I → Finset V → Prop) (n : I → ℕ) (p : I × ℕ) (W : Finset V) : Prop :=
  p.2 < n p.1 ∧ A p.1 W

variable [Fintype V]

theorem certSites_cap_two (A : I → Finset V → Prop) (n : I → ℕ) (h : ℕ) :
    certSites (certCopies A (fun i => min (n i) 2)) h = certSites (certCopies A n) h := by
  apply Subset.antisymm
  · exact certSites_mono (fun i W h => ⟨lt_of_lt_of_le h.1 (min_le_left ..), h.2⟩) le_rfl
  let R := fun p y : I × ℕ => p.1 = y.1 ∧ y.2 < min (n p.1) 2
  intro v hv
  obtain ⟨p, hC⟩ := mem_certSites.mp hv
  obtain ⟨W, hp, _⟩ := hC.used
  have hnp : 0 < n p.1 := Nat.zero_lt_of_lt hp.1
  refine mem_certSites.mpr ⟨(p.1, 0), hC.relabel R ⟨rfl, lt_min hnp (show 0 < 2 by decide)⟩ ?_ ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ U ⟨hij, hb⟩ ⟨_, hU⟩
    change i = j at hij
    subst j
    exact ⟨hb, hU⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨l, c⟩ T U ⟨hij, hb⟩ ⟨ha, _⟩ ⟨hc, _⟩ hne
    change i = j at hij
    subst j
    change a < n i at ha
    change c < n l at hc
    by_cases hli : l = i
    · subst l
      have hac : c ≠ a := fun h => hne (by rw [h])
      by_cases hzero : b = 0
      · exact ⟨(i, 1), ⟨rfl, show 1 < min (n i) 2 by omega⟩, by simp [hzero]⟩
      · exact ⟨(i, 0), ⟨rfl, show 0 < min (n i) 2 by omega⟩, by simp [Ne.symm hzero]⟩
    · exact ⟨(l, 0), ⟨rfl, show 0 < min (n l) 2 by omega⟩, by simp [hli]⟩

theorem certSites_eq_withClause {B : I → Finset V → Prop} {C : Finset V → Prop}
    (hi : ∀ U, ¬ A i U) (hB : ∀ j U, B j U ↔ A j U ∨ j = i ∧ C U) :
    certSites B h = certSites (withClause A C) h := by
  classical
  apply Subset.antisymm
  · let f : I → Option I := fun j => if j = i then none else some j
    have hf : Function.Injective f := by
      intro j l he
      unfold f at he
      split_ifs at he with hj hl hl <;> simp_all
    refine certSites_map ⟨f, hf⟩ ?_
    intro j U hU
    change withClause A C (f j) U
    by_cases hj : j = i
    · rw [show f j = none by simp [f, hj]]
      exact ((hB j U).mp hU |>.resolve_left (hj.symm ▸ hi U)).2
    · rw [show f j = some j by simp [f, hj]]
      exact ((hB j U).mp hU |>.resolve_right (fun h => hj h.1))
  · exact certSites_withClause_of_fresh (fun j U h => (hB j U).mpr (Or.inl h)) hi
      (fun U h => (hB i U).mpr (Or.inr ⟨rfl, h⟩))

theorem certSites_copies_succ [DecidableEq I] (A : I → Finset V → Prop)
    (n : I → ℕ) (i : I) (h : ℕ) :
    certSites (certCopies A (Function.update n i (n i + 1))) h =
      certSites (withClause (certCopies A n) (A i)) h := by
  apply certSites_eq_withClause (i := (i,n i))
  · exact fun U h => (Nat.lt_irrefl _) h.1
  rintro ⟨j,b⟩ U
  by_cases hji : j = i
  · subst j
    simp only [certCopies, Function.update_self, Prod.mk.injEq, true_and]
    rw [show b < n i + 1 ↔ b < n i ∨ b = n i by omega, or_and_right]
  · simp [certCopies, hji]

end RandomQSAT
