/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QDim
public import QubitThreshold.QFiberDefs
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dimension after imposing fresh product constraints

Fix a family of words left by the first part of the process. At any later
history we minimize dimension on the coordinate plane of that family.
Extending a minimizing choice by trial rows gives an upper bound for the
new minimum. No measurable selection of rows is needed.
-/

@[expose] public section
noncomputable section
open Finset Module QubitThreshold
namespace RandomQSAT.FinalDrift

variable {q r k n m : ℕ} {A : Finset (Word q (Fin n))}

def residual (r : ℕ) (A : Finset (Word q (Fin n))) (w : Fin m → Edge n k) : ℕ :=
  sInf (Set.range fun f : Fin m → Fin r → Fin n → Fin q → ℂ =>
    finrank ℂ ↥(coordPlane A ⊓ solution (supports w) (prodRows (supports w) f)))

theorem attained (r : ℕ) (A : Finset (Word q (Fin n))) (w : Fin m → Edge n k) :
    ∃ f : Fin m → Fin r → Fin n → Fin q → ℂ,
      finrank ℂ ↥(coordPlane A ⊓ solution (supports w) (prodRows (supports w) f)) =
        residual r A w :=
  Nat.sInf_mem (Set.range_nonempty _)

theorem residual_le (A : Finset (Word q (Fin n))) (w : Fin m → Edge n k)
    (f : Fin m → Fin r → Fin n → Fin q → ℂ) :
    residual r A w ≤
      finrank ℂ ↥(coordPlane A ⊓ solution (supports w) (prodRows (supports w) f)) :=
  Nat.sInf_le ⟨f, rfl⟩

theorem residual_le_pow (r : ℕ) (A : Finset (Word q (Fin n))) (w : Fin m → Edge n k) :
    residual r A w ≤ q^n := by
  obtain ⟨f, hf⟩ := attained r A w
  rw [← hf]
  refine (Submodule.finrank_le _).trans_eq ?_
  simp [Vec, Word]

theorem residual_snoc_le_trial (A : Finset (Word q (Fin n))) (w : Fin m → Edge n k)
    (f : Fin m → Fin r → Fin n → Fin q → ℂ) (T : Edge n k)
    (g : Fin r → Fin n → Fin q → ℂ) :
    residual r A (Fin.snoc w T) ≤
      finrank ℂ ↥((coordPlane A ⊓ solution (supports w) (prodRows (supports w) f)) ⊓
        solution (fun _ : Unit => T.1) (fun _ a => prodRow T.1 (g a))) := by
  refine (residual_le A (Fin.snoc w T) (Fin.snoc f g)).trans
    (Submodule.finrank_mono ?_)
  intro ψ hψ
  have h := mem_solution.mp hψ.2
  refine ⟨⟨hψ.1, mem_solution.mpr fun i a => ?_⟩, mem_solution.mpr fun _ a => ?_⟩
  · simpa only [prodRows, supports, Fin.snoc_castSucc] using h i.castSucc a
  · simpa only [prodRows, supports, Fin.snoc_last] using h (Fin.last m) a

theorem residual_snoc_le (r : ℕ) (A : Finset (Word q (Fin n))) (w : Fin m → Edge n k)
    (T : Edge n k) : residual r A (Fin.snoc w T) ≤ residual r A w := by
  obtain ⟨f, hf⟩ := attained r A w
  exact (residual_snoc_le_trial A w f T 0).trans
    ((Submodule.finrank_mono inf_le_left).trans_eq hf)

/-- The dimension corresponding to deficit `u`. -/
def cut (q n k : ℕ) (u : ℝ) : ℝ := (q : ℝ)^n * Real.exp (-u * n / k)

variable {u v : ℝ} {D D' : ℕ}

theorem cut_pos (hq : 0 < q) (n k : ℕ) (u : ℝ) : 0 < cut q n k u := by
  unfold cut
  positivity

theorem cut_anti (q n k : ℕ) (h : v ≤ u) : cut q n k u ≤ cut q n k v := by
  unfold cut
  gcongr

theorem le_deficitZ (hq : 0 < q) (hk : 0 < k) (hn : 0 < n)
    (hD : 0 < D) (h : (D : ℝ) ≤ cut q n k u) : u ≤ deficitZ q n k D := by
  have hn' : (0 : ℝ) < n := by positivity
  have hk' : (0 : ℝ) < k := by positivity
  have hD' : (0 : ℝ) < D := by positivity
  have hp : (0 : ℝ) < (q : ℝ)^n := by positivity
  have hlog := Real.log_le_log hD' h
  rw [cut, Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [deficitZ, Real.log_div hp.ne' hD'.ne', div_mul_eq_mul_div, le_div_iff₀ hn']
  rw [neg_mul, neg_div, ← sub_eq_add_neg, le_sub_comm, div_le_iff₀ hk'] at hlog
  exact hlog.trans_eq (mul_comm _ _)

/-- We cross a positive level strictly. Thus the last level, whose cutoff
is one, forces dimension zero. Equality at the initial level is allowed. -/
def Past (q n k : ℕ) (u : ℝ) (D : ℕ) : Prop :=
  (D : ℝ) < cut q n k u ∨ (u ≤ 0 ∧ (D : ℝ) ≤ cut q n k u)

theorem Past.le (h : Past q n k u D) : (D : ℝ) ≤ cut q n k u :=
  h.elim LT.lt.le And.right

theorem Past.mono (h : Past q n k u D) (hvu : v ≤ u) (hle : D' ≤ D) :
    Past q n k v D' := by
  have hcut := cut_anti q n k hvu
  have hle' : (D' : ℝ) ≤ D := by exact_mod_cast hle
  exact h.imp (fun ht => hle'.trans_lt (ht.trans_le hcut))
    (fun ⟨hu, hd⟩ => ⟨hvu.trans hu, hle'.trans (hd.trans hcut)⟩)

theorem past_zero (r : ℕ) (A : Finset (Word q (Fin n))) (w : Fin m → Edge n k) :
    Past q n k 0 (residual r A w) := by
  refine Or.inr ⟨le_rfl, ?_⟩
  simpa [cut] using (Nat.cast_le (α := ℝ)).mpr (residual_le_pow r A w)

theorem Past.eq_zero (hq : 2 ≤ q) (hk : 0 < k)
    (h : Past q n k (k * Real.log q) D) : D = 0 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 := zero_lt_one.trans hq'
  have hk' : (0 : ℝ) < k := by positivity
  have hlog := Real.log_pos hq'
  have ht := h.resolve_right (fun hu => (not_le_of_gt (mul_pos hk' hlog)) hu.1)
  have he : cut q n k (k * Real.log q) = 1 := by
    rw [cut, show -((k : ℝ) * Real.log q) * n / k = -(n * Real.log q) by field_simp,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log hq0, mul_inv_cancel₀ (by positivity)]
  rw [he] at ht
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast ht))

end RandomQSAT.FinalDrift
end
