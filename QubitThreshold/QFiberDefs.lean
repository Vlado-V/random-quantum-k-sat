/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel
public import QubitThreshold.QProb

/-! # Fiber deficits for the uniform distribution on a finite family of words -/

@[expose] public section
namespace RandomQSAT
open QubitThreshold Finset
variable {V : Type} [Fintype V] [DecidableEq V] {q n k s : ℕ}

def wordFiber (F : Finset (Word q V)) (T : Finset V) (x : Word q V) :
    Finset (Word q V) := F.filter fun y => Agrees Tᶜ y x

noncomputable def fiberV (F : Finset (Word q V)) (T : Finset V) (x : Word q V) : ℝ :=
  T.card * Real.log q - Real.log (wordFiber F T x).card

noncomputable def fiberMean (F : Finset (Word q (Fin n))) (k : ℕ)
    (g : Finset (Fin n) → Word q (Fin n) → ℝ) : ℝ :=
  (∑ T : Edge n k, (∑ x ∈ F, g T.val x) / F.card) / Fintype.card (Edge n k)

noncomputable def avgV (F : Finset (Word q (Fin n))) (k : ℕ) : ℝ :=
  fiberMean F k (fiberV F)

noncomputable def avgMin (F : Finset (Word q (Fin n))) (k : ℕ) (L : ℝ) : ℝ :=
  fiberMean F k (fun T x => min L (Real.exp (fiberV F T x)))

noncomputable def deficitZ (q n k D : ℕ) : ℝ := (k : ℝ) / n * Real.log ((q : ℝ)^n / D)

theorem fiberMean_eq (F : Finset (Word q (Fin n))) (k : ℕ)
    (g : Finset (Fin n) → Word q (Fin n) → ℝ) :
    fiberMean F k g = (∑ T : Edge n k, ∑ x ∈ F, g T.val x) / F.card / Fintype.card (Edge n k) := by
  rw [fiberMean, ← Finset.sum_div]

theorem mem_wordFiber {F : Finset (Word q V)} {T : Finset V} {x y : Word q V} :
    y ∈ wordFiber F T x ↔ y ∈ F ∧ Agrees Tᶜ y x := mem_filter

theorem wordFiber_pos {F : Finset (Word q V)} {x : Word q V} (T : Finset V) (hx : x ∈ F) :
    0 < (wordFiber F T x).card :=
  card_pos.mpr ⟨x, mem_wordFiber.mpr ⟨hx, fun _ _ => rfl⟩⟩

variable {F : Finset (Word q V)} {x y : Word q V} {T : Finset V}

theorem self_mem_wordFiber (T : Finset V) (hx : x ∈ F) : x ∈ wordFiber F T x :=
  mem_wordFiber.mpr ⟨hx, fun _ _ => rfl⟩

theorem wordFiber_eq (hy : y ∈ wordFiber F T x) : wordFiber F T y = wordFiber F T x := by
  ext z
  have h := (mem_wordFiber.mp hy).2
  rw [mem_wordFiber, mem_wordFiber]
  exact and_congr_right fun _ =>
    ⟨fun hz v hv => (hz v hv).trans (h v hv), fun hz v hv => (hz v hv).trans (h v hv).symm⟩

@[simp] theorem wordFiber_univ (F : Finset (Word q V)) (x : Word q V) :
    wordFiber F univ x = F := by
  ext y
  simp [mem_wordFiber, Agrees]

theorem wordFiber_empty (hx : x ∈ F) : wordFiber F ∅ x = {x} := by
  ext y
  rw [mem_wordFiber, mem_singleton]
  refine ⟨fun h => funext fun v => h.2 v (by simp), ?_⟩
  rintro rfl
  exact ⟨hx, fun _ _ => rfl⟩

theorem exp_fiberV (hq : 0 < q) (T : Finset V) (hx : x ∈ F) :
    Real.exp (fiberV F T x) = (q : ℝ)^T.card / (wordFiber F T x).card := by
  rw [fiberV, Real.exp_sub, ← Real.log_pow, Real.exp_log, Real.exp_log]
  · exact Nat.cast_pos.mpr (wordFiber_pos T hx)
  · exact pow_pos (Nat.cast_pos.mpr hq) _

end RandomQSAT
