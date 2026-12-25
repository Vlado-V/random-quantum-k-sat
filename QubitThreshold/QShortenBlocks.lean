/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QShortenDefs

/-!
# An internal solution on disjoint assigned blocks

For each clause we reserve all but one of its sites. A nonzero vector
on that block solves the equations obtained by fixing the last letter
in all possible ways. Taking the product over disjoint blocks works
even when the last letter belongs to a block of another clause.
-/

@[expose] public section

open Finset

namespace RandomQSAT.Blocks

variable {I V : Type} [DecidableEq V] {q r k : ℕ}

theorem exists_block {E P : Finset V} (x₀ : Word q V) (hk : 1 ≤ k)
    (hr : r * q < q ^ (k - 1)) (hu : E.card = k)
    (hp : P ⊆ E) (hs : P.card = k - 1)
    (c : Fin r → Vec q V) (hc : ∀ a, LocalOn E (c a)) :
    ∃ g : (↥P → Fin q) → ℂ, g ≠ 0 ∧ ∀ a x, ∑ z : (↥P → Fin q),
      c a (overwrite P z x) * g z = 0 := by
  let rows := fun (b : Fin r × (↥(E \ P) → Fin q)) (z : ↥P → Fin q) =>
    c b.1 (overwrite P z (overwrite (E \ P) b.2 x₀))
  have hlt : Fintype.card (Fin r × (↥(E \ P) → Fin q)) < Fintype.card (↥P → Fin q) := by
    have he : (E \ P).card = 1 := by rw [card_sdiff_of_subset hp, hu, hs]; omega
    simpa [he, hs] using hr
  obtain ⟨g, hg, hrows⟩ := exists_local_kernel rows hlt
  refine ⟨g, hg, fun a x => ?_⟩
  refine Eq.trans ?_ (hrows (a, restrictTo (E \ P) x))
  apply sum_congr rfl
  intro z _
  apply congrArg (· * g z)
  apply hc a
  intro v hv
  by_cases h : v ∈ P
  · simp only [overwrite_mem _ _ h]
  · rw [overwrite_notMem _ _ h, overwrite_notMem _ _ h,
        overwrite_mem _ _ (mem_sdiff.mpr ⟨hv, h⟩)]
    rfl

variable {A : Finset I} {P : I → Finset V}
  {g : (i : I) → (↥(P i) → Fin q) → ℂ}

/-- The product vector depends only on the letters in the assigned blocks. -/
noncomputable def blockState (A : Finset I) (P : I → Finset V)
    (g : (i : I) → (↥(P i) → Fin q) → ℂ) : Vec q V :=
  fun x => ∏ i ∈ A, g i (restrictTo (P i) x)

omit [DecidableEq V] in
theorem blockState_local {H : Finset V} (hp : ∀ i ∈ A, P i ⊆ H) :
    LocalOn H (blockState A P g) := by
  intro x y h
  exact prod_congr rfl fun i hi => congrArg (g i) (funext fun v => h v (hp i hi v.property))

theorem exists_word (x₀ : Word q V) (hd : (A : Set I).PairwiseDisjoint P)
    (hg : ∀ i ∈ A, g i ≠ 0) :
    ∃ x : Word q V, ∀ i ∈ A, g i (restrictTo (P i) x) ≠ 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨x₀, by simp⟩
  | @insert i A hi ih =>
    have hsub : A ⊆ insert i A := subset_insert i A
    obtain ⟨x, hx⟩ := ih (fun _ hj _ hk => hd (hsub hj) (hsub hk))
      (fun j hj => hg j (hsub hj))
    obtain ⟨z, hz⟩ := Function.ne_iff.mp (hg i (mem_insert_self i A))
    refine ⟨overwrite (P i) z x, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | h
    · rw [restrictTo_overwrite]
      exact hz
    · have hji : j ≠ i := fun heq => hi (heq ▸ h)
      rw [restrictTo_overwrite_disjoint (hd (hsub h) (mem_insert_self i A) hji)]
      exact hx j h

variable [DecidableEq I]

theorem blockState_overwrite (hd : (A : Set I).PairwiseDisjoint P)
    {i : I} (hi : i ∈ A) (z : ↥(P i) → Fin q) (x : Word q V) :
    blockState A P g (overwrite (P i) z x) = g i z * blockState (A.erase i) P g x := by
  unfold blockState
  rw [← mul_prod_erase _ _ hi, restrictTo_overwrite]
  congr 1
  apply prod_congr rfl
  intro j hj
  obtain ⟨hne, hj'⟩ := mem_erase.mp hj
  rw [restrictTo_overwrite_disjoint (hd hj' hi hne)]

variable [Fintype V]

theorem blockState_contraction (hd : (A : Set I).PairwiseDisjoint P)
    {i : I} (hi : i ∈ A) {E : Finset V} (hp : P i ⊆ E) {c : Vec q V}
    (h : ∀ x, ∑ z : (↥(P i) → Fin q), c (overwrite (P i) z x) * g i z = 0) :
    contraction E c (blockState A P g) = 0 := by
  apply contraction_zero_of_subset hp
  funext x
  rw [contraction_eq_sum_overwrite]
  simp only [blockState_overwrite hd hi, ← mul_assoc, ← sum_mul, h, zero_mul, Pi.zero_apply]

/-- A disjoint assignment of blocks of size `k - 1` gives a nonzero state
depending only on the marked sites and solving all internal equations. -/
theorem exists_internal_state {e : I → Finset V} {H : Finset V}
    (x₀ : Word q V) (hk : 1 ≤ k) (hr : r * q < q ^ (k - 1)) (hu : ∀ i, (e i).card = k)
    (hA : ∀ i ∈ A, e i ⊆ H) (hp : ∀ i ∈ A, P i ⊆ e i)
    (hs : ∀ i ∈ A, (P i).card = k - 1) (hd : (A : Set I).PairwiseDisjoint P)
    (c : I → Fin r → Vec q V) (hc : ∀ i a, LocalOn (e i) (c i a)) :
    ∃ φ : Vec q V, LocalOn H φ ∧ (∃ x, φ x ≠ 0) ∧
      ∀ i ∈ A, ∀ a, contraction (e i) (c i a) φ = 0 := by
  have h : ∀ i, ∃ g : (↥(P i) → Fin q) → ℂ, i ∈ A →
      g ≠ 0 ∧ ∀ a x, ∑ z : (↥(P i) → Fin q), c i a (overwrite (P i) z x) * g z = 0 := by
    intro i
    by_cases hi : i ∈ A
    · obtain ⟨g, hg⟩ := exists_block x₀ hk hr (hu i) (hp i hi) (hs i hi) (c i) (hc i)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun ha => (hi ha).elim⟩
  choose g hg using h
  refine ⟨blockState A P g, blockState_local (fun i hi => (hp i hi).trans (hA i hi)), ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_word x₀ hd (g := g) fun i hi => (hg i hi).1
    exact ⟨x, prod_ne_zero_iff.mpr hx⟩
  · intro i hi a
    exact blockState_contraction hd hi (hp i hi) ((hg i hi).2 a)

end RandomQSAT.Blocks
