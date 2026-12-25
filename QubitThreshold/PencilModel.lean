/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.Pencil
public import QubitThreshold.Units

/-!
# Generic dimensions and trial clauses

A clause acts linearly in its coefficients, including after restriction to a
fixed subspace. The generic rank of a contraction and the generic dimension
of the common kernel are therefore attained on dense open sets. The trial
clause estimate compares the unrestricted shadow of the new kernel with the
image of just one contraction on the old kernel.
-/

@[expose] public section

open Filter Topology Module Finset

namespace QubitThreshold

variable {V I J : Type}

section Coefficients

variable [DecidableEq V]

/-- Linearity of a contraction in its covector. -/
noncomputable def contractFamily (E : Finset V) : Ket V →ₗ[ℂ] Ket V →ₗ[ℂ] Ket V where
  toFun := contract E
  map_add' a b := by
    apply LinearMap.ext
    intro ψ
    simp only [contract_eq_sum, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      LinearMap.add_apply]
  map_smul' z a := by
    apply LinearMap.ext
    intro ψ
    simp only [contract_eq_sum, Pi.smul_apply, RingHom.id_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_eq_mul, mul_smul]

theorem contractFamily_apply (E : Finset V) (c : Ket V) :
    contractFamily E c = contract E c := rfl

theorem contract_add_coeff (E : Finset V) (a b : Ket V) :
    contract E (a + b) = contract E a + contract E b :=
  (contractFamily E).map_add a b

theorem contract_smul_coeff (E : Finset V) (t : ℂ) (a : Ket V) :
    contract E (t • a) = t • contract E a :=
  (contractFamily E).map_smul t a

/-- Contractions restricted to the state space under consideration. -/
noncomputable def restrictedFamily (E : Finset V) (W : Sub V) :
    Ket V →ₗ[ℂ] W →ₗ[ℂ] Ket V where
  toFun c := (contract E c).domRestrict W
  map_add' a b := by rw [contract_add_coeff]; rfl
  map_smul' z a := by rw [contract_smul_coeff, RingHom.id_apply]; rfl

theorem restrictedFamily_apply (E : Finset V) (W : Sub V) (c : Ket V) (v : W) :
    restrictedFamily E W c v = contract E c v := rfl

theorem range_restrictedFamily (E : Finset V) (W : Sub V) (c : Ket V) :
    LinearMap.range (restrictedFamily E W c) = W.map (contract E c) :=
  LinearMap.range_domRestrict _ _

/-- A subfamily of clauses depends linearly on the whole coefficient array. -/
noncomputable def stackFamilyOn (e : I → Finset V) (u : I → J) :
    (J → Ket V) →ₗ[ℂ] Ket V →ₗ[ℂ] (I → Ket V) where
  toFun c := stack e (fun i => c (u i))
  map_add' a b := by
    apply LinearMap.ext
    intro ψ
    funext i
    simp only [stack, LinearMap.pi_apply, LinearMap.add_apply, Pi.add_apply, contract_add_coeff]
  map_smul' z a := by
    apply LinearMap.ext
    intro ψ
    funext i
    simp only [stack, LinearMap.pi_apply, LinearMap.smul_apply, Pi.smul_apply, RingHom.id_apply,
      contract_smul_coeff]

theorem stackFamilyOn_apply (e : I → Finset V) (u : I → J) (c : J → Ket V) :
    stackFamilyOn e u c = stack e (fun i => c (u i)) := rfl

end Coefficients

section Ranks

variable [Fintype V]

/-- Rank-nullity for the restriction to a state subspace. -/
theorem rankOn_add_finrank_ker (f : Ket V →ₗ[ℂ] Ket V) (W : Sub V) :
    rankOn f W + finrank ℂ (W ⊓ LinearMap.ker f : Sub V) = finrank ℂ W := by
  unfold rankOn
  rw [← Submodule.map_comap_subtype W (LinearMap.ker f), Submodule.finrank_map_subtype_eq,
    ← LinearMap.ker_domRestrict, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_add_finrank_ker _

theorem rankOn_le_finrank (f : Ket V →ₗ[ℂ] Ket V) (W : Sub V) :
    rankOn f W ≤ finrank ℂ W :=
  Submodule.finrank_map_le f W

variable [DecidableEq V]

theorem rankOn_le_maxRank (E : Finset V) (W : Sub V) (c : Ket V) :
    rankOn (contract E c) W ≤ maxRank E W := by
  refine le_csSup ?_ (Set.mem_range_self c)
  refine ⟨finrank ℂ W, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact rankOn_le_finrank _ _

theorem maxRank_le_finrank (E : Finset V) (W : Sub V) :
    maxRank E W ≤ finrank ℂ W := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨a, rfl⟩
  exact rankOn_le_finrank _ _

theorem eventually_maxRank_contract (E : Finset V) (W : Sub V) :
    ∀ᶠ c in denseOpen (Ket V), rankOn (contract E c) W = maxRank E W := by
  filter_upwards [eventually_maxRank (restrictedFamily E W)] with c hc
  refine le_antisymm (rankOn_le_maxRank E W c) (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨a, rfl⟩
  specialize hc a
  rw [range_restrictedFamily, range_restrictedFamily] at hc
  exact hc

theorem exists_maxRank (E : Finset V) (W : Sub V) :
    ∃ c : Ket V, rankOn (contract E c) W = maxRank E W :=
  (eventually_maxRank_contract E W).exists

end Ranks

section Trial

variable [Fintype V] [DecidableEq V]

/-- The image of a maximal-rank trial contraction contains *every* contraction
of every state surviving the trial. Fix one surviving state, vary the trial in
one direction, and use that the direction applied to the state is in the range
for every nonzero value of the parameter. -/
theorem trial_contract_mem (E : Finset V) (W : Sub V) (c : Ket V)
    (h : rankOn (contract E c) W = maxRank E W)
    (u ψ : Ket V) (hψ : ψ ∈ W) (hker : contract E c ψ = 0) :
    contract E u ψ ∈ W.map (contract E c) := by
  let H := fun t : ℝ => restrictedFamily E W (c + (t : ℂ) • u)
  have h₀ : H 0 = restrictedFamily E W c := by simp [H]
  have hc (v : W) : ContinuousAt (fun t => H t v) 0 := by
    change ContinuousAt (fun t : ℝ => (restrictedFamily E W).flip v (c + (t : ℂ) • u)) 0
    exact ((restrictedFamily E W).flip v).continuous_of_finiteDimensional.continuousAt.comp
      (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.smul continuousAt_const))
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ),
      finrank ℂ (LinearMap.range (H t)) ≤ finrank ℂ (LinearMap.range (H 0)) := by
    refine Eventually.of_forall fun t => ?_
    rw [h₀, range_restrictedFamily]
    rw [range_restrictedFamily]
    exact (rankOn_le_maxRank E W _).trans h.ge
  rw [← range_restrictedFamily, ← h₀]
  refine pencil H hc hm _ ?_
  intro t ht
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  refine ⟨(t : ℂ)⁻¹ • (⟨ψ, hψ⟩ : W), ?_⟩
  rw [map_smul]
  change (t : ℂ)⁻¹ • contract E (c + (t : ℂ) • u) ψ = _
  rw [contract_add_coeff, contract_smul_coeff, LinearMap.add_apply, LinearMap.smul_apply,
    hker, zero_add, inv_smul_smul₀ ht']

theorem shadow_trial_subspace (E : Finset V) (W : Sub V) (c : Ket V)
    (h : rankOn (contract E c) W = maxRank E W) :
    shadow E (W ⊓ LinearMap.ker (contract E c)) ≤ W.map (contract E c) := by
  refine iSup₂_le fun b hb => ?_
  rw [← contract_single (Finset.mem_powerset.mp hb)]
  rintro _ ⟨ψ, ⟨hψ, hk⟩, rfl⟩
  exact trial_contract_mem E W c h _ ψ hψ (LinearMap.mem_ker.mp hk)

/-- The total exterior support after a maximal-rank trial is no larger than
the dimension lost in the trial. -/
theorem shadow_trial_le (E : Finset V) (W : Sub V) (c : Ket V)
    (h : rankOn (contract E c) W = maxRank E W) :
    finrank ℂ (shadow E (W ⊓ LinearMap.ker (contract E c))) ≤ rankOn (contract E c) W :=
  Submodule.finrank_mono (shadow_trial_subspace E W c h)

end Trial

section GenericDimension

variable [DecidableEq V]

theorem genericDim_le (e : I → Finset V) (c : I → Ket V) :
    genericDim e ≤ finrank ℂ (ground e c) :=
  Nat.sInf_le (Set.mem_range_self c)

variable [Fintype V] [Fintype I]

/-- One may draw the coefficients for an arbitrary subfamily from a larger
array of free parameters while preserving generic dimension. -/
theorem eventually_genericDim_comp [Fintype J] (e : I → Finset V) (u : I → J)
    (hu : Function.Injective u) :
    ∀ᶠ c in denseOpen (J → Ket V),
      finrank ℂ (ground e (fun i => c (u i))) = genericDim e := by
  filter_upwards [eventually_maxRank (stackFamilyOn e u)] with c hc
  refine le_antisymm (le_csInf (Set.range_nonempty _) ?_) (genericDim_le e _)
  rintro _ ⟨a, rfl⟩
  have hext : (fun i => Function.extend u a 0 (u i)) = a := funext (hu.extend_apply a 0)
  specialize hc (Function.extend u a 0)
  rw [stackFamilyOn_apply, stackFamilyOn_apply, hext] at hc
  let b := fun i => c (u i)
  have ha := (stack e a).finrank_range_add_finrank_ker
  have hb := (stack e b).finrank_range_add_finrank_ker
  change finrank ℂ (LinearMap.ker (stack e b)) ≤ finrank ℂ (LinearMap.ker (stack e a))
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right hc _).trans (hb.trans ha.symm).le)

theorem eventually_genericDim (e : I → Finset V) :
    ∀ᶠ c in denseOpen (I → Ket V), finrank ℂ (ground e c) = genericDim e :=
  eventually_genericDim_comp e id Function.injective_id

theorem exists_genericDim (e : I → Finset V) :
    ∃ c : I → Ket V, finrank ℂ (ground e c) = genericDim e :=
  (eventually_genericDim e).exists

theorem eventually_genericDim_some (e : I → Finset V) :
    ∀ᶠ c in denseOpen (Option I → Ket V),
      finrank ℂ (ground e (fun i => c (some i))) = genericDim e :=
  eventually_genericDim_comp e some (Option.some_injective I)

end GenericDimension

section Extension

variable [DecidableEq V]

theorem mem_ground_iff_contract {e : I → Finset V} {c : I → Ket V} {ψ : Ket V} :
    ψ ∈ ground e c ↔ ∀ i, contract (e i) (c i) ψ = 0 := by
  rw [ground, LinearMap.mem_ker, funext_iff]
  rfl

/-- Renaming the clauses and coefficients by the same surjection preserves
the solution space. -/
theorem ground_reindex (e : I → Finset V) (c : I → Ket V) (u : J → I)
    (hu : Function.Surjective u) : ground (e ∘ u) (c ∘ u) = ground e c := by
  apply Submodule.ext
  intro ψ
  rw [mem_ground_iff_contract, mem_ground_iff_contract, hu.forall]
  rfl

theorem genericDim_reindex (e : I → Finset V) (u : J ≃ I) :
    genericDim (e ∘ u) = genericDim e := by
  unfold genericDim
  congr 1
  ext d
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨b ∘ u.symm, ?_⟩
    have he : b ∘ u.symm ∘ u = b := by funext j; simp
    have hg := ground_reindex e (b ∘ u.symm) u u.surjective
    rw [Function.comp_assoc, he] at hg
    exact congrArg (fun S : Sub V => finrank ℂ S) hg.symm
  · rintro ⟨c, rfl⟩
    exact ⟨c ∘ u, congrArg (fun S : Sub V => finrank ℂ S)
      (ground_reindex e c u u.surjective)⟩

/-- The label `none` represents a trial clause. -/
theorem ground_option (e : I → Finset V) (T : Finset V) (c : Option I → Ket V) :
    ground (Option.elim' T e) c =
      ground e (fun i => c (some i)) ⊓ LinearMap.ker (contract T (c none)) := by
  apply Submodule.ext
  intro ψ
  rw [mem_ground_iff_contract, Submodule.mem_inf, mem_ground_iff_contract, LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨fun i => h (some i), h none⟩
  · rintro ⟨h, h₀⟩ (_ | i)
    · exact h₀
    · exact h i

theorem genericDim_cons {m : ℕ} (e : Fin m → Finset V) (T : Finset V) :
    genericDim (Fin.cons (α := fun _ => Finset V) T e) = genericDim (Option.elim' T e) := by
  rw [← genericDim_reindex (Option.elim' T e) (finSuccEquiv m)]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem genericDim_snoc {m : ℕ} (e : Fin m → Finset V) (T : Finset V) :
    genericDim (Fin.snoc (α := fun _ => Finset V) e T) = genericDim (Option.elim' T e) := by
  rw [← genericDim_reindex (Option.elim' T e) finSuccEquivLast]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

variable [Fintype V]

theorem trial_dim_add_rankOn (e : I → Finset V) (T : Finset V) (c : Option I → Ket V) :
    finrank ℂ (ground (Option.elim' T e) c) +
      rankOn (contract T (c none)) (ground e (fun i => c (some i))) =
      finrank ℂ (ground e (fun i => c (some i))) := by
  rw [ground_option, Nat.add_comm]
  exact rankOn_add_finrank_ker _ _

/-- Trying one maximal-rank covector gives a deterministic upper bound for
the minimum dimension after adding a new clause. -/
theorem genericDim_trial_add_maxRank_le (e : I → Finset V) (T : Finset V) (c : I → Ket V) :
    genericDim (Option.elim' T e) + maxRank T (ground e c) ≤ finrank ℂ (ground e c) := by
  obtain ⟨b, hb⟩ := exists_maxRank T (ground e c)
  rw [← hb]
  have hg := genericDim_le (Option.elim' T e) (Option.elim' b c)
  exact (Nat.add_le_add_right hg _).trans_eq (trial_dim_add_rankOn e T (Option.elim' b c))

theorem genericDim_option_add_maxRank_le (e : I → Finset V) (T : Finset V) (c : I → Ket V)
    (hc : finrank ℂ (ground e c) = genericDim e) :
    genericDim (Option.elim' T e) + maxRank T (ground e c) ≤ genericDim e :=
  (genericDim_trial_add_maxRank_le e T c).trans_eq hc

/-- Coefficients attaining the minimum for the extended instance also make
the trial contraction maximal on the old kernel. -/
theorem trial_rank_eq_maxRank (e : I → Finset V) (T : Finset V) (c : Option I → Ket V)
    (hc : finrank ℂ (ground (Option.elim' T e) c) = genericDim (Option.elim' T e)) :
    rankOn (contract T (c none)) (ground e (fun i => c (some i))) =
      maxRank T (ground e (fun i => c (some i))) := by
  have he := trial_dim_add_rankOn e T c
  rw [hc] at he
  exact le_antisymm (rankOn_le_maxRank T _ _) (Nat.le_of_add_le_add_left
    ((genericDim_trial_add_maxRank_le e T (fun i => c (some i))).trans_eq he.symm))

theorem eventually_trial_maxRank [Fintype I] (e : I → Finset V) (T : Finset V) :
    ∀ᶠ c in denseOpen (Option I → Ket V),
      rankOn (contract T (c none)) (ground e (fun i => c (some i))) =
        maxRank T (ground e (fun i => c (some i))) :=
  (eventually_genericDim (Option.elim' T e)).mono (trial_rank_eq_maxRank e T)

end Extension

end QubitThreshold
