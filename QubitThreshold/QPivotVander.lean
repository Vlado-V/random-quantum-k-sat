/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QPivotWords
public import QubitThreshold.QPivotCap
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Product rows with full rank on each truncated fiber

The local factors use powers of two with exponents given by the site digits.
On a fixed exterior fiber the resulting product rows form a rectangular
Vandermonde matrix with distinct nodes. Its first square block suffices.
-/

@[expose] public section
open QubitThreshold Finset Module
namespace RandomQSAT.Pivot

variable {V : Type} [Fintype V] [DecidableEq V] {q r : ℕ}

/-- The simultaneous contraction by all the product rows on a given edge. -/
noncomputable def rowsMap (E : Finset V) (f : Fin r → V → Fin q → ℂ) :
    Vec q V →ₗ[ℂ] (Fin r → Vec q V) :=
  LinearMap.pi fun i => contraction E (prodRow E (f i))

theorem rowsMap_apply (E : Finset V) (f : Fin r → V → Fin q → ℂ)
    (ψ : Vec q V) (i : Fin r) : rowsMap E f ψ i = contraction E (prodRow E (f i)) ψ := rfl

theorem ker_rowsMap (E : Finset V) (f : Fin r → V → Fin q → ℂ) :
    LinearMap.ker (rowsMap E f) =
      solution (fun _ : Unit => E) (fun _ i => prodRow E (f i)) := by
  apply Submodule.ext
  intro ψ
  rw [LinearMap.mem_ker, funext_iff, mem_solution]
  exact ⟨fun h _ => h, fun h => h ()⟩

theorem rank_rows (W : Plane q V) (E : Finset V) (f : Fin r → V → Fin q → ℂ) :
    finrank ℂ (W.map (rowsMap E f)) +
      finrank ℂ ↥(W ⊓ solution (fun _ : Unit => E) (fun _ i => prodRow E (f i))) =
        finrank ℂ W := by
  rw [← ker_rowsMap, ← Submodule.map_comap_subtype W (LinearMap.ker (rowsMap E f)),
    Submodule.finrank_map_subtype_eq, ← LinearMap.ker_domRestrict,
    ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_add_finrank_ker _

private theorem vanish_moments {α : Type} (s : Finset α) (f g : α → ℂ)
    (hn : s.card ≤ r) (hin : Set.InjOn f s)
    (h : ∀ i : Fin r, ∑ x ∈ s, f x ^ (i : ℕ) * g x = 0) : ∀ x ∈ s, g x = 0 := by
  let e := s.equivFin.symm
  have hf : Function.Injective (fun j => f (e j).val) :=
    fun i j he => e.injective (Subtype.ext (hin (e i).property (e j).property he))
  have hm (i : Fin s.card) : ∑ j : Fin s.card, g (e j).val * f (e j).val ^ (i : ℕ) = 0 := by
    calc
      _ = ∑ j : ↥s, g j.val * f j.val ^ (i : ℕ) :=
        e.sum_comp (fun j => g j.val * f j.val ^ (i : ℕ))
      _ = ∑ j ∈ s, g j * f j ^ (i : ℕ) := s.sum_attach (fun j => g j * f j ^ (i : ℕ))
      _ = 0 := by
        rw [← h (Fin.castLE hn i)]
        exact sum_congr rfl fun j _ => mul_comm _ _
  have hz := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun j => g (e j).val) hf hm
  intro x hx
  have hv := congrFun hz (e.symm ⟨x, hx⟩)
  simpa using hv

noncomputable def vRows (q r : ℕ) (a : Fin r) (v : V) (i : Fin q) : ℂ :=
  ((2 : ℂ) ^ digit v i) ^ (a : ℕ)

omit [DecidableEq V] in
private theorem prodRow_vRows (E : Finset V) (a : Fin r) (x : Word q V) :
    prodRow E (vRows q r a) x = ((2 : ℂ) ^ code E x) ^ (a : ℕ) := by
  unfold prodRow vRows code
  rw [Finset.prod_pow, Finset.prod_pow_eq_pow_sum]

private theorem nodes_injective (hq : 2 ≤ q) (B : Finset (Word q V))
    (E : Finset V) (x : Word q V) :
    Set.InjOn (fun y : Word q V => (2 : ℂ) ^ code E y) (wordFiber B E x) := by
  intro y hy z hz he
  change (2 : ℂ) ^ code E y = 2 ^ code E z at he
  have he' : (2 : ℕ) ^ code E y = 2 ^ code E z := by exact_mod_cast he
  have hu := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective he'
  apply code_injective hq
  rw [← code_add_compl E y, ← code_add_compl E z, hu,
    code_agrees (mem_wordFiber.mp hy).2, code_agrees (mem_wordFiber.mp hz).2]

theorem ker_vRows (hq : 2 ≤ q) {B : Finset (Word q V)} {E : Finset V}
    (hcap : ∀ x, (wordFiber B E x).card ≤ r) :
    LinearMap.ker ((rowsMap E (vRows q r)).domRestrict (coordPlane B)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro ψ hψ
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ B
  · refine vanish_moments _ _ ψ.val (hcap x) (nodes_injective hq B E x) ?_ x
      (self_mem_wordFiber E hx)
    intro i
    have hz : contraction E (prodRow E (vRows q r i)) ψ.val x = 0 :=
      congrFun (congrFun hψ i) x
    rw [contraction_apply] at hz
    simp_rw [prodRow_vRows] at hz
    refine Eq.trans (sum_subset ?_ ?_) hz
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_wordFiber.mp hy).2⟩
    · intro y hy hn
      have ny : y ∉ B := fun h => hn (mem_wordFiber.mpr ⟨h, (mem_filter.mp hy).2⟩)
      rw [mem_coordPlane.mp ψ.property y ny, mul_zero]
  · exact mem_coordPlane.mp ψ.property x hx

end RandomQSAT.Pivot
