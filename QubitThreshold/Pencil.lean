/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Generic ranks and a range criterion for varying linear maps

A continuous family of maps with finite-dimensional target has locally maximal
rank on a dense open set. For a linear family every local maximum is global.
The latter fact follows by excluding the finite spectrum of an endomorphism.

The pencil lemma treats an arbitrary continuous curve of maps. It applies to
simultaneous variations of several clause coefficients, even when their tensor
product has high degree in the parameter.
-/

@[expose] public section

open Filter Topology Module

namespace QubitThreshold

section DenseOpen

variable {X : Type} [TopologicalSpace X]

/-- A property holds generically if it holds throughout some dense open set.
This filter permits a finite family of generic choices to be made at once. -/
def denseOpen (X : Type) [TopologicalSpace X] : Filter X where
  sets := {s | ∃ u : Set X, IsOpen u ∧ Dense u ∧ u ⊆ s}
  univ_sets := ⟨Set.univ, isOpen_univ, dense_univ, Set.Subset.rfl⟩
  sets_of_superset := by
    rintro s t ⟨u, hu, hd, h⟩ hst
    exact ⟨u, hu, hd, h.trans hst⟩
  inter_sets := by
    rintro s t ⟨u, hu, hd, h⟩ ⟨v, hv, he, g⟩
    exact ⟨u ∩ v, hu.inter hv, hd.inter_of_isOpen_left he hu, Set.inter_subset_inter h g⟩

theorem denseOpen_exists {p : X → Prop} (hp : ∀ᶠ x in denseOpen X, p x)
    {s : Set X} (hs : IsOpen s) (hne : s.Nonempty) : ∃ x ∈ s, p x := by
  obtain ⟨u, _, hd, h⟩ := hp
  obtain ⟨x, hx, hux⟩ := hd.inter_open_nonempty s hs hne
  exact ⟨x, hx, h hux⟩

instance [Nonempty X] : (denseOpen X).NeBot := by
  refine ⟨fun he => ?_⟩
  have hp : ∀ᶠ _ in denseOpen X, False := by rw [he]; simp
  exact (denseOpen_exists hp isOpen_univ Set.univ_nonempty).elim fun _ h => h.2

end DenseOpen

variable {V Z : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [FiniteDimensional ℂ Z]

section Local

variable {X : Type} [TopologicalSpace X]

/-- Lower semicontinuity of the dimension of the range follows by keeping a
finite family of independent columns independent. -/
theorem eventually_finrank_range_ge {x : X} (H : X → V →ₗ[ℂ] Z)
    (hc : ∀ v, ContinuousAt (fun t => H t v) x) :
    ∀ᶠ y in 𝓝 x, finrank ℂ (LinearMap.range (H x)) ≤ finrank ℂ (LinearMap.range (H y)) := by
  let n := finrank ℂ (LinearMap.range (H x))
  have hx : (n : Cardinal) ≤ (H x).rank := by
    exact le_of_eq (Module.finrank_eq_rank ℂ (LinearMap.range (H x)))
  obtain ⟨s, hs, hi⟩ := LinearMap.le_rank_iff_exists_linearIndependent_finset.mp hx
  have ht : ContinuousAt (fun y (v : (s : Set V)) => H y v) x :=
    continuousAt_pi.mpr fun v => hc v
  filter_upwards [ht.eventually hi.eventually] with y hy
  have hg : (n : Cardinal) ≤ (H y).rank :=
    LinearMap.le_rank_iff_exists_linearIndependent_finset.mpr ⟨s, hs, hy⟩
  change (n : Cardinal) ≤ Module.rank ℂ (LinearMap.range (H y)) at hg
  rw [← Module.finrank_eq_rank, Nat.cast_le] at hg
  exact hg

/-- In each nonempty open set the rank attains a maximum, and a neighborhood
of any such point still attains it. -/
theorem eventually_localMaxRank (H : X → V →ₗ[ℂ] Z)
    (hc : ∀ v, Continuous (fun t => H t v)) :
    ∀ᶠ x in denseOpen X, ∀ᶠ y in 𝓝 x,
      finrank ℂ (LinearMap.range (H y)) ≤ finrank ℂ (LinearMap.range (H x)) := by
  let r := fun x => finrank ℂ (LinearMap.range (H x))
  let S := {x | ∀ᶠ y in 𝓝 x, r y ≤ r x}
  refine ⟨interior S, isOpen_interior, ?_, interior_subset⟩
  rw [dense_iff_inter_open]
  intro u hu hne
  have hb : BddAbove (r '' u) := by
    refine ⟨finrank ℂ Z, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact (LinearMap.range (H z)).finrank_le
  obtain ⟨x, hx, hmax⟩ := Nat.sSup_mem (hne.image r) hb
  have hupper : ∀ᶠ y in 𝓝 x, r y ≤ r x := by
    filter_upwards [hu.mem_nhds hx] with y hy
    rw [hmax]
    exact le_csSup hb (Set.mem_image_of_mem r hy)
  have hlower : ∀ᶠ y in 𝓝 x, r x ≤ r y :=
    eventually_finrank_range_ge H fun v => (hc v).continuousAt
  refine ⟨x, hx, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hlower, hupper.eventually_nhds] with y hy h
  exact h.mono fun z hz => hz.trans hy

end Local

/-- A vector lying in the range along a punctured curve lies in the limiting
range if the rank at zero is a local maximum. Augment the map by the vector
as a last column, and use lower semicontinuity on the augmented family. -/
theorem pencil (H : ℝ → V →ₗ[ℂ] Z)
    (hc : ∀ v, ContinuousAt (fun t => H t v) 0)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ),
      finrank ℂ (LinearMap.range (H t)) ≤ finrank ℂ (LinearMap.range (H 0)))
    (y : Z) (hy : ∀ t, t ≠ 0 → y ∈ LinearMap.range (H t)) :
    y ∈ LinearMap.range (H 0) := by
  let g : ℂ →ₗ[ℂ] Z := LinearMap.smulRight LinearMap.id y
  let A := fun t => (H t).coprod g
  have hA (z : V × ℂ) : ContinuousAt (fun t => A t z) 0 :=
    (hc z.1).add (continuousAt_const (y := g z.2))
  have h := ((eventually_finrank_range_ge A hA).and hm).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := (h.and self_mem_nhdsWithin).exists
  have he : LinearMap.range (A t) = LinearMap.range (H t) := by
    rw [show A t = (H t).coprod g from rfl, LinearMap.range_coprod, sup_eq_left]
    rintro _ ⟨a, rfl⟩
    exact (LinearMap.range (H t)).smul_mem a (hy t ht)
  rw [he] at h₁
  have he₀ : LinearMap.range (H 0) = LinearMap.range (A 0) := by
    refine Submodule.eq_of_le_of_finrank_le ?_ (h₁.trans h₂)
    rw [show A 0 = (H 0).coprod g from rfl, LinearMap.range_coprod]
    exact le_sup_left
  rw [he₀]
  exact ⟨(0, 1), by simp [A, g]⟩

/-- Along the pencil `A + t • B`, all but finitely many parameter values give
rank at least that of `B`. To see this, split `B` onto its range and project
back to that range. The exceptional parameters are among the eigenvalues of
the resulting negative compression of `A`. -/
theorem eventually_finrank_range_add_smul (A B : V →ₗ[ℂ] Z) :
    ∀ᶠ t in (cofinite : Filter ℂ),
      finrank ℂ (LinearMap.range B) ≤ finrank ℂ (LinearMap.range (A + t • B)) := by
  let W := LinearMap.range B
  obtain ⟨s, hs⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  have hBs (w : W) : B (s w) = (w : Z) :=
    congrArg Subtype.val (LinearMap.congr_fun hs w)
  let π := W.subtype.leftInverse
  let f : Module.End ℂ W := -(π.comp (A.comp s))
  filter_upwards [f.finite_hasEigenvalue.compl_mem_cofinite] with t ht
  have hi : Function.Injective ((A + t • B).comp s) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra hne
    apply ht
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := w) ?_
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, hne⟩
    change A (s w) + t • B (s w) = 0 at hw
    rw [hBs] at hw
    have hw' : A (s w) = -(t • (w : Z)) := eq_neg_of_add_eq_zero_left hw
    change -(π (A (s w))) = t • w
    rw [hw', map_neg, neg_neg, map_smul]
    exact congrArg (t • ·) (LinearMap.leftInverse_apply_of_inj W.ker_subtype w)
  exact (LinearMap.finrank_range_of_inj hi).ge.trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range s (A + t • B)))

section Linear

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- For linear dependence on the parameters, local maximality of the rank
implies global maximality. -/
theorem maxRank_of_localMaxRank (H : X →ₗ[ℂ] V →ₗ[ℂ] Z) {x : X}
    (hm : ∀ᶠ z in 𝓝 x, finrank ℂ (LinearMap.range (H z)) ≤ finrank ℂ (LinearMap.range (H x)))
    (y : X) : finrank ℂ (LinearMap.range (H y)) ≤ finrank ℂ (LinearMap.range (H x)) := by
  have ht : Tendsto (fun t : ℂ => x + t • y) (𝓝[≠] (0 : ℂ)) (𝓝 x) := by
    have h : Continuous (fun t : ℂ => x + t • y) := by fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := ({0} : Set ℂ)ᶜ)).tendsto
  have hg := (eventually_finrank_range_add_smul (H x) (H y)).filter_mono
    (nhdsNE_le_cofinite (0 : ℂ))
  obtain ⟨t, hlo, hhi⟩ := (hg.and (ht.eventually hm)).exists
  rw [map_add, map_smul] at hhi
  exact hlo.trans hhi

/-- A linear family has its maximum rank on a dense open set. Intersect these
filter statements to choose common maximizers of finitely many families. -/
theorem eventually_maxRank [FiniteDimensional ℂ X] (H : X →ₗ[ℂ] V →ₗ[ℂ] Z) :
    ∀ᶠ x in denseOpen X, ∀ y,
      finrank ℂ (LinearMap.range (H y)) ≤ finrank ℂ (LinearMap.range (H x)) := by
  filter_upwards [eventually_localMaxRank H
    (fun v => (H.flip v).continuous_of_finiteDimensional)] with x hx
  exact maxRank_of_localMaxRank H hx

end Linear

end QubitThreshold
