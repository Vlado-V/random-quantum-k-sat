/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QMarkHall

/-!
# Exceptional-set closure

A batch of up to four noninternal clauses is deficient if adding the union
would cost fewer than k − 1 sites per clause. We choose an inclusion-minimal
deficient batch. On restricting to a sealed subset, the clauses outside it
cannot be deficient, so all the saving is retained on the inside. This keeps
the stage invariant without requiring an explicit decomposition into connected
components.
-/

@[expose] public section

open QubitThreshold Finset
namespace RandomQSAT.Marking

variable {V I : Type} [DecidableEq V] {e : I → Finset V} {k : ℕ} {L x R : ℝ}
  {H S H₀ : Finset V} {A : Finset I}

/-- A small batch which should be added at the current stage. -/
def Deficient (e : I → Finset V) (k : ℕ) (H : Finset V) (A : Finset I) : Prop :=
  A.card ≤ 4 ∧ (∀ i ∈ A, ¬ e i ⊆ H) ∧
    (H ∪ A.biUnion e).card < H.card + (k - 1) * A.card

/-- No small batch requires closure. -/
def Stable (e : I → Finset V) (k : ℕ) (H : Finset V) : Prop :=
  ∀ A : Finset I, A.card ≤ 4 → (∀ i ∈ A, ¬ e i ⊆ H) →
    H.card + (k - 1) * A.card ≤ (H ∪ A.biUnion e).card

variable [Fintype I] [DecidableEq I]

/-- The part of a deficient batch inside a sealed set pays for the growth of
that set. Minimality is only needed for the complementary part of the batch. -/
private theorem restrict_growth (hk : 16 ≤ k)
    (ha : Deficient e k H A) (hmin : ∀ B, Deficient e k H B → A.card ≤ B.card)
    (hs : S ⊆ H ∪ A.biUnion e) (hc : Sealed e (H ∪ A.biUnion e) S) :
    4 * S.card ≤ 4 * (S ∩ H).card + (4 * k - 5) * (A ∩ internal e S).card := by
  let B := A ∩ internal e S
  let C := A \ internal e S
  have hC : C ⊆ A := sdiff_subset
  have hB : B ⊆ A := inter_subset_left
  have hcard : C.card + B.card = A.card := by
    dsimp only [C, B]
    rw [card_sdiff, inter_comm (internal e S), Nat.sub_add_cancel (card_le_card hB)]
  have hcut : S ∩ (H ∪ C.biUnion e) = S ∩ H := by
    apply Subset.antisymm _ (inter_subset_inter_left Finset.subset_union_left)
    intro v hv
    obtain ⟨hvs, hw⟩ := mem_inter.mp hv
    refine mem_inter.mpr ⟨hvs, ?_⟩
    rcases mem_union.mp hw with h | h
    · exact h
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp h
    have hi' : i ∈ internal e (H ∪ A.biUnion e) := mem_filter.mpr
      ⟨mem_univ _, (subset_biUnion_of_mem e (hC hi)).trans Finset.subset_union_right⟩
    exact False.elim ((mem_sdiff.mp hi).2 (mem_filter.mpr
      ⟨mem_univ _, hc i hi' ⟨v, mem_inter.mpr ⟨hvi, hvs⟩⟩⟩))
  by_cases hb : B.card = 0
  · have heq : C = A := eq_of_subset_of_card_le hC (by omega)
    rw [heq, inter_eq_left.mpr hs] at hcut
    rw [← hcut]
    exact Nat.le_add_right _ _
  have hsmall : C.card ≤ 4 := (card_le_card hC).trans ha.1
  have hgood : H.card + (k - 1) * C.card ≤ (H ∪ C.biUnion e).card := by
    by_contra! hbad
    have hle := hmin C ⟨hsmall, fun i hi => ha.2.1 i (hC hi), hbad⟩
    omega
  have hU : S ∪ (H ∪ C.biUnion e) ⊆ H ∪ A.biUnion e := by
    refine union_subset hs (union_subset Finset.subset_union_left ?_)
    intro v hv
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, hC hi, hvi⟩)
  have hlt := (card_le_card hU).trans_lt ha.2.2
  have hcount := card_union_add_card_inter S (H ∪ C.biUnion e)
  rw [hcut] at hcount
  rw [← hcard, Nat.mul_add] at hlt
  have hcap : B.card ≤ 4 := (card_le_card hB).trans ha.1
  have heq : (4 * k - 5) * B.card + B.card = 4 * ((k - 1) * B.card) := by
    rw [← Nat.succ_mul, show (4 * k - 5).succ = 4 * (k - 1) by omega, Nat.mul_assoc]
  change 4 * S.card ≤ 4 * (S ∩ H).card + (4 * k - 5) * B.card
  omega

private theorem step (hk : 16 ≤ k) (hm : Stage e k R H₀ H)
    (ha : Deficient e k H A) (hmin : ∀ B, Deficient e k H B → A.card ≤ B.card)
    (hsize : ((H ∪ A.biUnion e).card : ℝ) ≤ R) : Stage e k R H₀ (H ∪ A.biUnion e) := by
  refine ⟨hm.1.trans Finset.subset_union_left, hsize, ?_⟩
  intro S hS hc
  have hseal : Sealed e H (S ∩ H) := by
    intro i hi hmeet
    have hiH := (mem_filter.mp hi).2
    have hi' : i ∈ internal e (H ∪ A.biUnion e) :=
      mem_filter.mpr ⟨mem_univ _, hiH.trans Finset.subset_union_left⟩
    exact subset_inter (hc i hi' (hmeet.mono (inter_subset_inter_left inter_subset_left))) hiH
  have hprev := hm.2.2 (S ∩ H) inter_subset_right hseal
  have hstart := card_le_card (show H₀ ∩ (S ∩ H) ⊆ H₀ ∩ S from
    inter_subset_inter_left inter_subset_left)
  have hd : Disjoint (internal e (S ∩ H)) (A ∩ internal e S) := by
    apply disjoint_right.mpr
    intro i hi hin
    exact ha.2.1 i (mem_inter.mp hi).1 ((mem_filter.mp hin).2.trans inter_subset_right)
  have hsub : internal e (S ∩ H) ∪ (A ∩ internal e S) ⊆ internal e S := by
    refine union_subset ?_ inter_subset_right
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans inter_subset_left⟩
  have hmore := Nat.mul_le_mul_left (4 * k - 5) (card_le_card hsub)
  rw [card_union_of_disjoint hd, Nat.mul_add] at hmore
  have hg := restrict_growth hk ha hmin hS hc
  omega

variable [Fintype V]

omit [DecidableEq I] in
private theorem room (hk : 16 ≤ k) (hL : (k : ℝ)^2 ≤ L)
    (hm : highSmall e k L x) :
    (16 : ℝ) * k * (highSites e k L x).card ≤ rare k L * Fintype.card V := by
  have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 1 ≤ L := by nlinarith
  have hp : (16 : ℝ) * k ≤ L ^ (10 * k) := by
    apply le_trans (b := L)
    · nlinarith
    · simpa using pow_le_pow_right₀ hl (show 1 ≤ 10 * k by omega)
  have hpos : 0 < L := by linarith
  calc
    _ ≤ L ^ (10 * k) * (1 / L ^ (20 * k) * Fintype.card V) :=
      mul_le_mul hp hm (by positivity) (by positivity)
    _ = _ := by
      unfold rare
      rw [show 20 * k = 10 * k + 10 * k by omega, pow_add]
      field_simp

omit [DecidableEq I] in
private theorem stage_bound (hk : 16 ≤ k) (hL : (k : ℝ)^2 ≤ L)
    (hb : (8 : ℝ) * k ≤ rare k L * Fintype.card V)
    (hs : siteSparse e k L) (hm : highSmall e k L x)
    (h : Stage e k (rare k L * Fintype.card V) (highSites e k L x) H)
    (ha : Deficient e k H A) :
    ((H ∪ A.biUnion e).card : ℝ) ≤ rare k L * Fintype.card V := by
  have hall : Sealed e H H := fun i hi _ => (mem_filter.mp hi).2
  have hsmall := h.small hk hs (Finset.Subset.refl H) hall
  rw [inter_eq_left.mpr h.1] at hsmall
  have hmul := Nat.mul_le_mul_left (k - 1) ha.1
  have hlt := ha.2.2
  have hcount : (H ∪ A.biUnion e).card ≤ 8 * k * (highSites e k L x).card + 4 * k := by
    omega
  have hreal : ((H ∪ A.biUnion e).card : ℝ) ≤
      8 * k * (highSites e k L x).card + 4 * k := by exact_mod_cast hcount
  linarith only [hreal, room hk hL hm, hb]

/-- A maximal stage has no deficient batch of at most four clauses. -/
theorem exists_stable (hk : 16 ≤ k) (hL : (k : ℝ)^2 ≤ L)
    (hb : (8 : ℝ) * k ≤ rare k L * Fintype.card V)
    (hs : siteSparse e k L) (hm : highSmall e k L x) :
    ∃ H, Stage e k (rare k L * Fintype.card V) (highSites e k L x) H ∧ Stable e k H := by
  classical
  let H₀ := highSites e k L x
  let R := rare k L * Fintype.card V
  let F := (univ : Finset (Finset V)).filter (Stage e k R H₀)
  have hne : F.Nonempty := by
    have hone : (1 : ℝ) ≤ 16 * k := by
      exact_mod_cast (show 1 ≤ 16 * k by omega)
    have hsize : (H₀.card : ℝ) ≤ R :=
      (le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ H₀.card) hone).trans (room hk hL hm)
    refine ⟨H₀, mem_filter.mpr ⟨mem_univ _, Finset.Subset.refl _, hsize, ?_⟩⟩
    intro S hsub _
    rw [inter_eq_right.mpr hsub]
    exact Nat.le_add_right _ _
  obtain ⟨H, hH, hmax⟩ := F.exists_max_image Finset.card hne
  have h := (mem_filter.mp hH).2
  refine ⟨H, h, ?_⟩
  intro A ha hfresh
  by_contra! hbad
  let G := (univ : Finset (Finset I)).filter (Deficient e k H)
  have hg : G.Nonempty := ⟨A, mem_filter.mpr ⟨mem_univ _, ha, hfresh, hbad⟩⟩
  obtain ⟨B, hB, hmin⟩ := G.exists_min_image Finset.card hg
  have hd := (mem_filter.mp hB).2
  have hnew := step hk h hd
    (fun C hc => hmin C (mem_filter.mpr ⟨mem_univ _, hc⟩)) (stage_bound hk hL hb hs hm h hd)
  have hle := hmax _ (mem_filter.mpr ⟨mem_univ _, hnew⟩)
  have heq := eq_of_subset_of_card_le Finset.subset_union_left hle
  rcases B.eq_empty_or_nonempty with he | ⟨i, hi⟩
  · simpa [he] using hd.2.2
  exact hd.2.1 i hi ((subset_biUnion_of_mem e hi).trans
    (show B.biUnion e ⊆ H from heq.symm ▸ Finset.subset_union_right))

end RandomQSAT.Marking
