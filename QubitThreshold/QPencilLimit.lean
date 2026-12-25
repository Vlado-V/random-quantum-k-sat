/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel
public import QubitThreshold.Pencil

/-!
# Exclusion by a simultaneous perturbation

For each excluded word a row converges to the corresponding coordinate
functional. Restricting all these rows to any fixed additional subspace and
applying rank semicontinuity proves the dimension bound for one common
choice of the perturbation parameter.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology Module

namespace RandomQSAT

variable {V I J : Type} {q r : ℕ}

/-- Restriction to the allowed words gives coordinates on their span. -/
theorem finrank_coordPlane (A : Finset (Word q V)) : finrank ℂ ↥(coordPlane A) = A.card := by
  classical
  let L : ↥(coordPlane A) →ₗ[ℂ] (↥A → ℂ) :=
    { toFun := fun ψ x => ψ.val x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    intro ψ φ h
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ A
    · exact congrFun h ⟨x, hx⟩
    · exact ((mem_coordPlane.mp ψ.property) x hx).trans
        ((mem_coordPlane.mp φ.property) x hx).symm
  have hs : Function.Surjective L := by
    intro f
    let ψ : Vec q V := fun x => if hx : x ∈ A then f ⟨x, hx⟩ else 0
    have hψ : ψ ∈ coordPlane A := mem_coordPlane.mpr fun x hx => by simp [ψ, hx]
    refine ⟨⟨ψ, hψ⟩, ?_⟩
    funext x
    change ψ x.val = f x
    simp [ψ, x.property]
  rw [(LinearEquiv.ofBijective L ⟨hi, hs⟩).finrank_eq, finrank_pi, Fintype.card_coe]

variable [Fintype V] [DecidableEq V]

theorem solution_sum (e : I → Finset V) (e' : J → Finset V)
    (c : I → Fin r → Vec q V) (c' : J → Fin r → Vec q V) :
    solution (Sum.elim e e') (Sum.elim c c') = solution e c ⊓ solution e' c' := by
  apply Submodule.ext
  intro ψ
  rw [mem_solution, Submodule.mem_inf, mem_solution, mem_solution]
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩
  · rintro ⟨hl, hr⟩ (i | j)
    · exact hl i
    · exact hr j

private noncomputable def wordPairing (w : Vec q V) : Vec q V →ₗ[ℂ] ℂ where
  toFun ψ := ∑ y, w y * ψ y
  map_add' ψ φ := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' z ψ := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The limiting equations still bound the dimension after imposing any
additional fixed system of equations with kernel `U`. -/
theorem eventually_excluded_dim_le (A : Finset (Word q V)) (W : ℝ → Plane q V) (U : Plane q V)
    (h : ∀ x ∉ A, ∃ f : ℝ → Vec q V, ContinuousAt f 0 ∧ f 0 = Pi.single x 1 ∧
      ∀ t, t ≠ 0 → ∀ ψ ∈ W t, ∑ y, f t y * ψ y = 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), finrank ℂ ↥(W t ⊓ U) ≤ finrank ℂ ↥(coordPlane A ⊓ U) := by
  let B := {x : Word q V // x ∉ A}
  choose f hf using fun x : B => h x.val x.property
  let H := fun t => LinearMap.pi fun x : B => wordPairing (f x t)
  have hc (ψ : Vec q V) : ContinuousAt (fun t => H t ψ) 0 := by
    refine continuousAt_pi.mpr fun x => ?_
    exact (show Continuous (fun w : Vec q V => ∑ y, w y * ψ y) by fun_prop).continuousAt.comp
      (hf x).1
  have h₀ : LinearMap.ker (H 0) = coordPlane A := by
    apply Submodule.ext
    intro ψ
    rw [LinearMap.mem_ker, funext_iff, mem_coordPlane]
    have he (x : B) : H 0 ψ x = ψ x.val := by
      change (∑ y, f x 0 y * ψ y) = _
      rw [(hf x).2.1]
      simp [Pi.single_apply, ite_mul]
    simp only [he, Pi.zero_apply]
    exact ⟨fun g x hx => g ⟨x, hx⟩, fun g x => g x.val x.property⟩
  have hd (t : ℝ) : finrank ℂ (LinearMap.range ((H t).domRestrict U)) +
      finrank ℂ ↥(LinearMap.ker (H t) ⊓ U) = finrank ℂ U := by
    rw [inf_comm, ← Submodule.map_comap_subtype U (LinearMap.ker (H t)),
      Submodule.finrank_map_subtype_eq, ← LinearMap.ker_domRestrict]
    exact LinearMap.finrank_range_add_finrank_ker _
  have hr := eventually_finrank_range_ge (fun t => (H t).domRestrict U) (fun ψ => hc ψ.val)
  filter_upwards [hr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne
  have hw : W t ≤ LinearMap.ker (H t) := by
    intro ψ hψ
    apply LinearMap.mem_ker.mpr
    funext x
    exact (hf x).2.2 t hne ψ hψ
  rw [← h₀]
  refine (Submodule.finrank_mono (inf_le_inf hw (le_refl U))).trans ?_
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right ht _).trans
    ((hd t).trans (hd 0).symm).le)

/-- The excluded coordinates give a bound on the generic product dimension. -/
theorem pDim_le_of_excluded (A : Finset (Word q V)) (e : I → Finset V)
    (F : ℝ → I → Fin r → V → Fin q → ℂ)
    (h : ∀ x ∉ A, ∃ f : ℝ → Vec q V, ContinuousAt f 0 ∧ f 0 = Pi.single x 1 ∧
      ∀ t, t ≠ 0 → ∀ ψ ∈ solution e (prodRows e (F t)), ∑ y, f t y * ψ y = 0) :
    pDim q r e ≤ A.card := by
  obtain ⟨t, ht⟩ := (eventually_excluded_dim_le A
    (fun t => solution e (prodRows e (F t))) ⊤ h).exists
  rw [inf_top_eq, inf_top_eq, finrank_coordPlane] at ht
  exact le_trans (Nat.sInf_le (Set.mem_range_self (F t))) ht

/-- Extra product rows impose exactly the corresponding fixed additional
kernel in the limiting coordinate plane. -/
theorem pDim_sum_le_of_excluded (A : Finset (Word q V)) (e : I → Finset V)
    (F : ℝ → I → Fin r → V → Fin q → ℂ)
    (h : ∀ x ∉ A, ∃ f : ℝ → Vec q V, ContinuousAt f 0 ∧ f 0 = Pi.single x 1 ∧
      ∀ t, t ≠ 0 → ∀ ψ ∈ solution e (prodRows e (F t)), ∑ y, f t y * ψ y = 0)
    (e' : J → Finset V) (g : J → Fin r → V → Fin q → ℂ) :
    pDim q r (Sum.elim e e') ≤ finrank ℂ ↥(coordPlane A ⊓ solution e' (prodRows e' g)) := by
  obtain ⟨t, ht⟩ := (eventually_excluded_dim_le A
    (fun t => solution e (prodRows e (F t))) (solution e' (prodRows e' g)) h).exists
  have he : prodRows (Sum.elim e e') (Sum.elim (F t) g) =
      Sum.elim (prodRows e (F t)) (prodRows e' g) := by
    funext i
    cases i <;> rfl
  refine le_trans (Nat.sInf_le (Set.mem_range_self (Sum.elim (F t) g))) ?_
  rw [he, solution_sum]
  exact ht

end RandomQSAT
