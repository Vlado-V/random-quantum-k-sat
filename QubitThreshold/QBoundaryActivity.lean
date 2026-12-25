/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QBoundaryScalar
public import QubitThreshold.QMarkDefs

/-!
# The two types of incidence

A clause meeting the marked set once is shortened. All of its surviving
sites belong to the near set. A clause disjoint from the marked set has
at most one near site, which can be removed first in the cost estimate.
-/

@[expose] public section

open QubitThreshold Finset
noncomputable section
namespace RandomQSAT.Boundary

variable {V I : Type} [DecidableEq V] [Fintype I]
    {e : I → Finset V} {H : Finset V} {i j : I} {v : V} {q k : ℕ} {L x t a : ℝ}

/-- Activity at a site with every adjacent clause present. -/
def site (P : Finset V) (k : ℕ) (a : ℝ) (v : V) : ℝ :=
  if v ∈ P then 4 * k else a

theorem retained [DecidableEq I] (hi : i ∈ (internal e H)ᶜ) : (e i \ H).Nonempty := by
  simpa [internal, sdiff_nonempty] using hi

theorem near_of_short (hi : i ∈ boundaryClause e H) (hv : v ∈ e i \ H) :
    v ∈ nearSites e H := mem_biUnion.mpr ⟨i, hi, hv⟩

theorem near_unmarked (hv : v ∈ nearSites e H) : v ∉ H := by
  obtain ⟨_, _, hw⟩ := mem_biUnion.mp hv
  exact (mem_sdiff.mp hw).2

theorem ordinary_disjoint [DecidableEq I] (hi : i ∈ (internal e H)ᶜ)
    (hb : i ∉ boundaryClause e H) : Disjoint (e i) H := by
  apply disjoint_iff_inter_eq_empty.mpr
  apply not_nonempty_iff_eq_empty.mp
  exact fun h => hb (mem_filter.mpr ⟨mem_univ _, sdiff_nonempty.mp (retained hi), h⟩)

theorem short_size [Fintype V] (hm : Marked e k L x H) (hu : ∀ i, (e i).card = k)
    (hi : i ∈ boundaryClause e H) :
    (e i ∩ H).card = 1 ∧ (e i \ H).card = k-1 := by
  obtain ⟨_, hs, hn⟩ := mem_filter.mp hi
  have h1 := hm.single _ hs
  have h2 := card_pos.mpr hn
  have h3 := card_sdiff_add_card_inter (e i) H
  rw [hu] at h3
  omega

theorem short_unique [Fintype V] (hm : Marked e k L x H)
    (hi : i ∈ boundaryClause e H) (hj : j ∈ boundaryClause e H)
    (hvi : v ∈ e i \ H) (hvj : v ∈ e j \ H) : i = j := by
  by_contra h
  exact disjoint_left.mp (hm.separate hi hj h) hvi hvj

theorem no_second {R P : Finset V} (hc : (R ∩ P).card ≤ 1) (hv : v ∈ R ∩ P) :
    ¬ ((R.erase v) ∩ P).Nonempty := by
  rintro ⟨w, hw⟩
  obtain ⟨he, hp⟩ := mem_inter.mp hw
  exact (mem_erase.mp he).1 (card_le_one.mp hc _ (mem_inter.mpr
    ⟨(mem_erase.mp he).2, hp⟩) _ hv)

/-- The site product for a set containing no near site. -/
theorem site_prod_of_empty {R P : Finset V} (k : ℕ) (a : ℝ) (h : ¬ (R ∩ P).Nonempty) :
    ∏ w ∈ R, site P k a w = a^R.card :=
  prod_eq_pow_card fun w hw => ite_eq_right (fun hp => h ⟨w, mem_inter.mpr ⟨hw, hp⟩⟩)

/-- An unchanged incidence incurs at most one factor of `4k`. -/
theorem site_prod_le {R P : Finset V} (h : Budget q k L x t a)
    (hc : (R ∩ P).card ≤ 1) :
    ∏ w ∈ R, site P k a w ≤ 4 * k * a^R.card := by
  by_cases hn : (R ∩ P).Nonempty
  · obtain ⟨w, hw⟩ := hn
    obtain ⟨hwR, hwP⟩ := mem_inter.mp hw
    rw [← mul_prod_erase R _ hwR, site_prod_of_empty k a (no_second hc hw),
      show site P k a w = 4 * k from ite_eq_left hwP]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.lower
      (card_le_card (erase_subset _ _))) (by positivity)
  · rw [site_prod_of_empty k a hn]
    exact le_mul_of_one_le_left (pow_nonneg h.apos.le _) (h.lower.trans h.upper)

variable [DecidableEq I]

/-- Relative codimension after imposing all marked-coordinate slices. -/
def weight (e : I → Finset V) (H : Finset V) (q : ℕ) (L : ℝ) (i : I) : ℝ :=
  if i ∈ boundaryClause e H then (q : ℝ)^2 / L else 1 / L

/-- The site estimate while the indicated clause is absent. -/
def factor (e : I → Finset V) (H : Finset V) (k : ℕ) (a : ℝ) (v : V) (i : I) : ℝ :=
  if i ∈ boundaryClause e H then a else site (nearSites e H) k a v

theorem weight_nonneg (e : I → Finset V) (H : Finset V) (q : ℕ) (hL : 0 < L) (i : I) :
    0 ≤ weight e H q L i := by
  unfold weight
  split <;> positivity

theorem short_prod [Fintype V] (hm : Marked e k L x H) (hu : ∀ i, (e i).card = k)
    (hb : i ∈ boundaryClause e H) (hv : v ∈ e i \ H) (a : ℝ) :
    ∏ w ∈ (e i \ H).erase v, factor e H k a w i = a^(k-2) := by
  simp only [factor, ite_eq_left hb, prod_const, card_erase_of_mem hv,
    (short_size hm hu hb).2, Nat.sub_sub]

theorem ordinary_prod (hb : i ∉ boundaryClause e H) (k : ℕ) (a : ℝ) (R : Finset V) :
    ∏ w ∈ R, factor e H k a w i = ∏ w ∈ R, site (nearSites e H) k a w :=
  prod_congr rfl fun _ _ => ite_eq_right hb

end RandomQSAT.Boundary
end
