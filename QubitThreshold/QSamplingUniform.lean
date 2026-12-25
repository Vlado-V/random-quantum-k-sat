/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QProbLimit
public import Mathlib.Data.Fintype.Perm

/-!
# Unordered uniform distinct supports

Dropping the order from an embedding produces the uniform finite set of
the requested cardinality.
-/

@[expose] public section

open Finset Filter Topology QubitThreshold
namespace RandomQSAT

variable {Ω A : Type} {m n k : ℕ}

/-- Enumerate a fixed set of size `m` according to a permutation. -/
private noncomputable def listing (s : {s : Finset Ω // s.card = m}) (π : Equiv.Perm (Fin m)) :
    Fin m ↪ Ω :=
  (π.trans (Finset.equivFinOfCardEq s.2).symm).toEmbedding.trans (Function.Embedding.subtype _)

private theorem listing_image (s : {s : Finset Ω // s.card = m}) (π : Equiv.Perm (Fin m)) :
    univ.map (listing s π) = s.1 := by
  rw [listing, ← Finset.map_map, Finset.map_univ_equiv, Finset.univ_eq_attach, Finset.attach_map_val]

private theorem listing_bijective (m : ℕ) (Ω : Type) :
    Function.Bijective (fun t : {s : Finset Ω // s.card = m} × Equiv.Perm (Fin m) =>
      listing t.1 t.2) := by
  constructor
  · rintro ⟨s, π⟩ ⟨t, σ⟩ h
    change listing s π = listing t σ at h
    have hst : s = t := Subtype.ext (by rw [← listing_image s π, h, listing_image])
    subst t
    have he : π = σ := by
      apply Equiv.ext
      intro i
      apply (equivFinOfCardEq s.2).symm.injective
      apply Subtype.ext
      exact DFunLike.congr_fun h i
    rw [he]
  · intro f
    let s : {s : Finset Ω // s.card = m} := ⟨univ.map f, by simp⟩
    let g (i : Fin m) : s.1 := ⟨f i, Finset.mem_map_of_mem _ (mem_univ i)⟩
    have hg : Function.Bijective g := by
      constructor
      · exact fun i j h => f.injective (congrArg Subtype.val h)
      · rintro ⟨a, ha⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
        exact ⟨i, rfl⟩
    let e := Finset.equivFinOfCardEq s.2
    refine ⟨⟨s, (Equiv.ofBijective g hg).trans e⟩, ?_⟩
    apply Function.Embedding.ext
    intro i
    change (e.symm (e (g i))).1 = f i
    rw [e.symm_apply_apply]

theorem qprob_left [Fintype Ω] [Fintype A] [Nonempty A] (P : Ω → Prop) :
    qprob (fun w : Ω × A => P w.1) = qprob P := by
  classical
  rw [qprob_eq_sum, qprob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  have ha : (Fintype.card A : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [← mul_div_mul_right (∑ w : Ω, if P w then (1 : ℝ) else 0) (Fintype.card Ω : ℝ) ha,
    Finset.sum_mul]
  apply congrArg (fun a => a / ((Fintype.card Ω : ℝ) * Fintype.card A))
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : P w <;> simp [hw]

/-- A uniformly sampled set with an independent uniform enumeration gives a
uniformly sampled embedding. Thus reindexing-invariant events have the same law. -/
theorem qprob_uniform_set [Fintype Ω] (P : (Fin m ↪ Ω) → Prop)
    (Q : {s : Finset Ω // s.card = m} → Prop)
    (h : ∀ (s : {s : Finset Ω // s.card = m}) (u : Fin m ≃ s.1),
      Q s ↔ P (u.toEmbedding.trans (Function.Embedding.subtype _))) :
    qprob Q = qprob P := by
  classical
  let e := Equiv.ofBijective _ (listing_bijective m Ω)
  rw [← qprob_equiv e P, ← qprob_left (A := Equiv.Perm (Fin m))]
  apply qprob_congr
  exact fun t => h t.1 (t.2.trans (Finset.equivFinOfCardEq t.1.2).symm)

/-- Conditioning on an event whose probability tends to one preserves and
reflects high-probability events. -/
theorem qprob_tendsto_subtype_iff {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (A : ∀ n, Ω n → Prop) [∀ n, Fintype {w // A n w}]
    (ha : Tendsto (fun n => qprob (A n)) atTop (𝓝 1)) (P : ∀ n, Ω n → Prop) :
    Tendsto (fun n => qprob (fun w : {w // A n w} => P n w)) atTop (𝓝 1) ↔
    Tendsto (fun n => qprob (P n)) atTop (𝓝 1) := by
  have hΩ := qprob_eventually_nonempty ha
  constructor
  · intro h
    have hmul := h.mul ha
    rw [mul_one] at hmul
    refine qprob_tendsto_mono (P := fun n w => A n w ∧ P n w)
      (Eventually.of_forall fun _ _ hp => hp.2) (hmul.congr' ?_)
    filter_upwards [ha.eventually_ne one_ne_zero, hΩ] with n hn hne
    rw [qprob_subtype, div_mul_cancel₀ _ hn]
  · intro h
    refine (qprob_tendsto_inter_div ha h).congr' ?_
    filter_upwards [hΩ] with n hne
    exact (qprob_subtype (A n) (P n)).symm

/-- Sampling an ordered list of distinct supports is equivalent to sampling
with replacement for high-probability events at every fixed density. -/
theorem qprob_tendsto_embedding_density_iff {k : ℕ} (hk : 3 ≤ k) (a : ℝ)
    (P : (n : ℕ) → (Fin ⌈a * n⌉₊ → Edge n k) → Prop) :
    Tendsto (fun n : ℕ => qprob (fun w : Fin ⌈a * n⌉₊ ↪ Edge n k => P n w)) atTop (𝓝 1) ↔
    Tendsto (fun n => qprob (P n)) atTop (𝓝 1) := by
  have hm : (fun n : ℕ => ⌈a * n⌉₊) = fun n => steps n k (a * (k : ℝ)^2 / 2^k) := by
    have hk' : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < k)).ne'
    funext n
    unfold steps
    congr 1
    field_simp
  have hi : Tendsto (fun n : ℕ => qprob (fun w : Fin ⌈a * n⌉₊ → Edge n k =>
      Function.Injective w)) atTop (𝓝 1) := by
    let f (m : ℕ → ℕ) (n : ℕ) := qprob (fun w : Fin (m n) → Edge n k => Function.Injective w)
    change Tendsto (f fun n => ⌈a * n⌉₊) atTop (𝓝 1)
    rw [hm]
    exact qprob_tendsto_injective hk _
  rw [← qprob_tendsto_subtype_iff _ hi P]
  have he (n : ℕ) :
      qprob (fun w : {w : Fin ⌈a * n⌉₊ → Edge n k // Function.Injective w} => P n w) =
      qprob (fun w : Fin ⌈a * n⌉₊ ↪ Edge n k => P n w) :=
    qprob_equiv (Equiv.subtypeInjectiveEquivEmbedding _ _) (fun w => P n w)
  simp only [he]

end RandomQSAT
