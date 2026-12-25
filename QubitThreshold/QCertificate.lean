/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QCertificateBasic
public import QubitThreshold.QCyclesDefs

/-!
# Closing a certificate on a tree neighborhood

Collect the clauses of the unfolding in a set containing the closing row.
Each additional clause meets the old supports at its attachment. The
`TreeLike` inequality rules out a second shared site. Induction on height
then produces a partial resolution that retains just its parent site.
-/

@[expose] public section

open Finset
namespace RandomQSAT
namespace Certificate

variable {V I : Type} [DecidableEq V] [DecidableEq I] {q r : ℕ} [NeZero q]
    {e : I → Finset V} {a : I → Fin r → Word q V} {σ : Word q V}
    {A : I → Finset V → Prop} {i : I} {k K h : ℕ}

/-- The upper bound on a connected collection of supports. -/
private def Patch (e : I → Finset V) (k : ℕ) (i : I) (B : Finset I) : Prop :=
  i ∈ B ∧ (B.biUnion e).card ≤ (k - 1) * B.card + 1

private lemma patch_insert (hu : ∀ j, (e j).card = k) (ht : TreeLike e k K i)
    {B : Finset I} (hB : Patch e k i B) {j : I} (hj : j ∉ B) (hk : B.card + 1 ≤ K)
    {v : V} (hv : v ∈ B.biUnion e) (hvj : v ∈ e j) :
    Patch e k i (insert j B) ∧ e j ∩ B.biUnion e ⊆ {v} := by
  have hi : i ∈ insert j B := mem_insert_of_mem hB.1
  have hlo := ht (insert j B) hi (by rwa [card_insert_of_notMem hj])
  rw [biUnion_insert, card_insert_of_notMem hj, Nat.mul_succ] at hlo
  have hsum := card_union_add_card_inter (e j) (B.biUnion e)
  rw [hu j] at hsum
  have hmem := mem_inter.mpr ⟨hvj, hv⟩
  have hpos := card_pos.mpr ⟨v, hmem⟩
  have hsize := hB.2
  refine ⟨⟨hi, ?_⟩, ?_⟩
  · rw [biUnion_insert, card_insert_of_notMem hj, Nat.mul_succ]
    omega
  · have hone : (e j ∩ B.biUnion e).card ≤ 1 := by omega
    exact fun _ hx => mem_singleton.mpr (card_le_one_iff.mp hone hx hmem)

/-- Given an old collection containing the root, realize a new certificate
at an exposed site. Its newly constructed support meets the old one only
at that attachment, leaving all other exposed sites available. -/
private def Branch (e : I → Finset V) (a : I → Fin r → Word q V) (σ : Word q V)
    (A : I → Finset V → Prop) (i : I) (k K h : ℕ) : Prop :=
  ∀ (B : Finset I) (v : V) (j : I), Patch e k i B → B.card + (k + 1) ^ h ≤ K →
    v ∈ B.biUnion e → j ∉ B → Cert A h v j →
    ∃ (U : Finset I) (ℓ : Fin r), U.card ≤ (k + 1) ^ h ∧ Patch e k i (B ∪ U) ∧
      U.biUnion e ∩ B.biUnion e ⊆ {v} ∧ Resolves e a σ (j, ℓ) (U.biUnion e) {v}

/-- Attach a collection of independent children to one row. The induction
maintains disjointness with the still unused attachment sites. -/
private lemma graft_all (hmask : ∀ j U, A j U → U ⊆ e j)
    (hb : Branch e a σ A i k K h)
    {B : Finset I} (hB : Patch e k i B) {f : I × Fin r} (hf : f.1 ∈ B)
    {M : Finset V} (hrow : Resolves e a σ f (e f.1) M)
    (X : Finset V) (hXM : X ⊆ M)
    (hsize : B.card + X.card * (k + 1) ^ h ≤ K)
    (huniq : ∀ v ∈ X, ∀ j ∈ B, v ∈ e j → j = f.1)
    (hcert : ∀ v ∈ X, ∃ j, j ≠ f.1 ∧ Cert A h v j) :
    ∃ U : Finset I, U.card ≤ X.card * (k + 1) ^ h ∧ Patch e k i (B ∪ U) ∧
      U.biUnion e ∩ B.biUnion e ⊆ X ∧
      Resolves e a σ f (e f.1 ∪ U.biUnion e) (M \ X) := by
  induction X using Finset.induction_on with
  | empty =>
    refine ⟨∅, ?_, ?_, ?_, ?_⟩
    · simp
    · simpa using hB
    · simp
    · simpa using hrow
  | @insert v X hv ih =>
    rw [card_insert_of_notMem hv, Nat.succ_mul] at hsize ⊢
    obtain ⟨U, hU, hBU, hUX, hres⟩ := ih
      (fun _ hx => hXM (mem_insert_of_mem hx)) (by omega)
      (fun w hw => huniq w (mem_insert_of_mem hw))
      (fun w hw => hcert w (mem_insert_of_mem hw))
    have hvM := hXM (mem_insert_self v X)
    have hvB := subset_biUnion_of_mem e hf (hrow.subset hvM)
    obtain ⟨j, hj, hjc⟩ := hcert v (mem_insert_self v X)
    obtain ⟨W, hW, hvW⟩ := hjc.used
    have hsize' : (B ∪ U).card + (k + 1) ^ h ≤ K := by
      have := card_union_le B U
      omega
    have hvBU : v ∈ (B ∪ U).biUnion e := by
      rw [union_biUnion]
      exact mem_union_left _ hvB
    have hjBU : j ∉ B ∪ U := by
      intro hmem
      have hvj := hmask j W hW hvW
      rcases mem_union.mp hmem with hjB | hjU
      · exact hj (huniq v (mem_insert_self v X) j hjB hvj)
      · exact hv (hUX (mem_inter.mpr ⟨subset_biUnion_of_mem e hjU hvj, hvB⟩))
    obtain ⟨D, ℓ, hD, hBUD, hDv, hchild⟩ := hb (B ∪ U) v j hBU hsize' hvBU hjBU hjc
    refine ⟨U ∪ D, (card_union_le U D).trans (Nat.add_le_add hU hD), ?_, ?_, ?_⟩
    · rwa [← union_assoc]
    · rw [union_biUnion] at hDv ⊢
      intro x hx
      obtain ⟨hx', hxb⟩ := mem_inter.mp hx
      rcases mem_union.mp hx' with hxu | hxd
      · exact mem_insert_of_mem (hUX (mem_inter.mpr ⟨hxu, hxb⟩))
      · have hxv := hDv (mem_inter.mpr ⟨hxd, mem_union_left _ hxb⟩)
        exact mem_insert.mpr (Or.inl (mem_singleton.mp hxv))
    · rw [union_biUnion, ← union_assoc, sdiff_insert]
      refine hres.graft hchild (mem_sdiff.mpr ⟨hvM, hv⟩) (fun he => hj
        (congrArg Prod.fst he.symm)) ?_
      rw [union_biUnion] at hDv
      intro x hx
      obtain ⟨hx', hxd⟩ := mem_inter.mp hx
      exact hDv (mem_inter.mpr ⟨hxd, mem_union.mpr
        ((mem_union.mp hx').imp_left (fun hxf => subset_biUnion_of_mem e hf hxf))⟩)

private lemma branch_size {n k h : ℕ} (hn : n ≤ k) :
    1 + n * (k + 1) ^ h ≤ (k + 1) ^ (h + 1) := by
  have h₁ := Nat.one_le_pow h (k + 1) (Nat.succ_pos k)
  have h₂ := Nat.mul_le_mul_right ((k + 1) ^ h) hn
  rw [pow_succ', Nat.succ_mul]
  omega

private lemma branches (hu : ∀ j, (e j).card = k) (ht : TreeLike e k K i)
    (hreal : ∀ j U, A j U → realMask e a σ j U) (h : ℕ) :
    Branch e a σ A i k K h := by
  induction h with
  | zero =>
    intro B v j _ _ _ _ hc
    simp [Cert] at hc
  | succ h ih =>
    intro B v j hB hsize hv hj hc
    rw [Cert] at hc
    obtain ⟨W, hW, hvW, hchild⟩ := hc
    obtain ⟨hWe, ℓ, hℓ⟩ := hreal j W hW
    have hbound : 1 + (W.erase v).card * (k + 1) ^ h ≤ (k + 1) ^ (h + 1) :=
      branch_size ((card_le_card ((erase_subset v W).trans hWe)).trans_eq (hu j))
    obtain ⟨hBj, hsep⟩ := patch_insert hu ht hB hj (by omega) hv (hWe hvW)
    have hrow : Resolves e a σ (j, ℓ) (e j) W := .row hWe hℓ
    have hs : (insert j B).card + (W.erase v).card * (k + 1) ^ h ≤ K := by
      rw [card_insert_of_notMem hj]
      omega
    have huniq : ∀ w ∈ W.erase v, ∀ y ∈ insert j B, w ∈ e y → y = j := by
      intro w hw y hy hwy
      rcases mem_insert.mp hy with rfl | hyB
      · rfl
      · obtain ⟨hneq, hwW⟩ := mem_erase.mp hw
        exact (hneq (mem_singleton.mp (hsep (mem_inter.mpr
          ⟨hWe hwW, subset_biUnion_of_mem e hyB hwy⟩)))).elim
    obtain ⟨U, hU, hpatch, hUX, hres⟩ := graft_all (fun j U h => (hreal j U h).1) ih
      hBj (mem_insert_self j B) hrow (W.erase v) (erase_subset v W) hs huniq
      (fun w hw => hchild w (mem_erase.mp hw).2 (mem_erase.mp hw).1)
    refine ⟨insert j U, ℓ, ?_, ?_, ?_, ?_⟩
    · have := card_insert_le j U
      omega
    · rw [union_insert]
      rwa [insert_union] at hpatch
    · rw [biUnion_insert] at hUX ⊢
      intro x hx
      obtain ⟨hx', hxb⟩ := mem_inter.mp hx
      apply hsep
      refine mem_inter.mpr ⟨?_, hxb⟩
      rcases mem_union.mp hx' with hxj | hxu
      · exact hxj
      · exact hWe (mem_of_mem_erase (hUX (mem_inter.mpr ⟨hxu, mem_union_right _ hxb⟩)))
    · rw [biUnion_insert]
      rwa [sdiff_erase_self hvW] at hres

end Certificate

open Certificate

variable {V I : Type} [DecidableEq V] {q r : ℕ} [NeZero q]
    {e : I → Finset V} {a : I → Fin r → Word q V} {σ : Word q V}
    {A : I → Finset V → Prop} {i : I} {W : Finset V} {k K h : ℕ}

/-- Closing a nonbacktracking family of site certificates at a root
satisfying the small-union test produces a product elimination witness. -/
theorem witness_of_closing (hu : ∀ j, (e j).card = k)
    (ht : TreeLike e k K i) (hk : (k + 1) ^ (h + 1) ≤ K)
    (hreal : ∀ j U, A j U → realMask e a σ j U)
    (hroot : realMask e a σ i W)
    (hcert : ∀ v ∈ W, ∃ j, j ≠ i ∧ Cert A h v j) :
    Witness e a σ := by
  classical
  obtain ⟨hWe, ℓ, hℓ⟩ := hroot
  have hrow : Resolves e a σ (i, ℓ) (e i) W := .row hWe hℓ
  have hB : Patch e k i {i} := by
    refine ⟨mem_singleton_self _, ?_⟩
    rw [singleton_biUnion, hu i, card_singleton, Nat.mul_one]
    omega
  have hs : ({i} : Finset I).card + W.card * (k + 1) ^ h ≤ K := by
    rw [card_singleton]
    exact (branch_size ((card_le_card hWe).trans_eq (hu i))).trans hk
  obtain ⟨U, _, _, _, hres⟩ := graft_all (fun j U h => (hreal j U h).1)
    (branches hu ht hreal h) hB (mem_singleton_self _) hrow W (Subset.refl _) hs
    (fun _ _ _ hj _ => mem_singleton.mp hj) hcert
  rw [sdiff_self] at hres
  exact ⟨_, _, hres⟩

/-- If the closing label was unavailable in the earlier process, any
certificates for its mismatch sites meet the nonbacktracking condition. -/
theorem witness_of_fresh [Fintype V] (hu : ∀ j, (e j).card = k)
    (ht : TreeLike e k K i) (hk : (k + 1) ^ (h + 1) ≤ K)
    (hreal : ∀ j U, A j U → realMask e a σ j U)
    (hi : ∀ U, ¬ A i U) (hroot : realMask e a σ i W)
    (hcert : W ⊆ certSites A h) : Witness e a σ := by
  refine witness_of_closing hu ht hk hreal hroot fun v hv => ?_
  obtain ⟨j, hj⟩ := mem_certSites.mp (hcert hv)
  obtain ⟨U, hU, _⟩ := hj.used
  exact ⟨j, fun h => hi U (h ▸ hU), hj⟩

end RandomQSAT
