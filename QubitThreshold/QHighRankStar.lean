/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSamplingDim

/-!
# Vanishing at one high-degree site

Assign one incident clause to each letter at the center. For that letter
the rows run through all assignments on the remaining sites of the clause.
Every global coordinate can then be read off from one contraction.
-/

@[expose] public section
open QubitThreshold Finset Module
namespace RandomQSAT.HighRank

variable {V I : Type} [DecidableEq V] {q r k : ℕ}

private theorem exists_rows (E : Finset V) {v : V} (hv : v ∈ E) (i : Fin q)
    (hr : q ^ (E.card - 1) ≤ r) :
    ∃ f : Fin r → V → Fin q → ℂ, ∀ x : Word q V, x v = i → ∃ a : Fin r,
      ∀ u ∈ E, ∀ b, f a u b = if b = x u then 1 else 0 := by
  let S := E.erase v
  have hc : Fintype.card (↥S → Fin q) ≤ Fintype.card (Fin r) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin,
      card_erase_of_mem hv]
    exact hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let F (z : ↥S → Fin q) (u : V) (b : Fin q) : ℂ :=
    if b = (if h : u ∈ S then z ⟨u, h⟩ else i) then 1 else 0
  refine ⟨Function.extend e F 0, ?_⟩
  intro x hx
  refine ⟨e (fun u => x u.val), ?_⟩
  rw [e.injective.extend_apply]
  intro u hu b
  by_cases he : u = v
  · subst u
    simp [F, S, hx]
  · have h : u ∈ S := mem_erase.mpr ⟨he, hu⟩
    simp [F, h]

variable [Fintype V]

private theorem read_coordinate (E : Finset V) (f : V → Fin q → ℂ) (ψ : Vec q V)
    (x : Word q V) (hf : ∀ u ∈ E, ∀ b, f u b = if b = x u then 1 else 0) :
    contraction E (prodRow E f) ψ x = ψ x := by
  have he (y : Word q V) : prodRow E f y = if Agrees E y x then 1 else 0 := by
    unfold prodRow
    rw [prod_congr rfl (fun u hu => hf u hu (y u)), prod_boole]
    rfl
  rw [contraction_apply, sum_eq_single x]
  · have h : Agrees E x x := fun _ _ => rfl
    rw [he, ite_eq_left h, one_mul]
  · intro y hy hn
    have h : ¬Agrees E y x := by
      intro he'
      refine hn (funext fun u => ?_)
      by_cases hu : u ∈ E
      · exact he' u hu
      · exact (mem_filter.mp hy).2 u (mem_compl.mpr hu)
    rw [he, ite_eq_right h, zero_mul]
  · exact fun hn => (hn (mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩)).elim

/-- The supports may overlap arbitrarily outside the distinguished site. -/
theorem pDim_zero_of_star (e : I → Finset V) (g : Fin q ↪ I) (v : V)
    (hv : ∀ i, v ∈ e (g i)) (hk : ∀ i, (e (g i)).card = k) (hr : q ^ (k - 1) ≤ r) :
    pDim q r e = 0 := by
  choose f hf using fun i : Fin q =>
    exists_rows (e (g i)) (hv i) i (r := r) (by rw [hk]; exact hr)
  refine Nat.eq_zero_of_le_zero ((pDim_le_comp q r e g).trans ((pDim_le _ f).trans ?_))
  have he : solution (e ∘ g) (prodRows (e ∘ g) f) = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro ψ hψ
    funext x
    obtain ⟨a, ha⟩ := hf (x v) x rfl
    rw [← read_coordinate _ _ ψ x ha]
    exact congrFun (mem_solution.mp hψ (x v) a) x
  rw [he]
  simp

end RandomQSAT.HighRank
