/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QRefreshRec
public import QubitThreshold.QRefreshTail
public import QubitThreshold.QRefreshBudget
public import QubitThreshold.QRefreshAverage

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-probability upper bound for paths staying in a residual family

First average over the data with a fixed starting word and fixed blocks.
A path either has few good steps, or its retained words give a separated
list to which the joint survival estimate applies. The bounds are uniform
over block arrangements. Averaging and Markov's inequality then give the
high-probability statement, including the event of good initial data.
-/

@[expose] public section
noncomputable section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT

variable {q n k P : ℕ}

open scoped Classical
open Refresh
variable {L : ℝ} {Ω I : Type} [Fintype Ω] [Fintype I]

private theorem refresh_from_expected (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : k ≤ n)
    (hd : 0 < width k L) (hd' : width k L ≤ 1)
    (G : Ω → Prop) (A : Ω → Finset (Word q (Fin n))) (h : WindowMany k L G A)
    (S : Fin (refreshCount k L) → Finset (Fin n))
    (hs : ∀ i, (S i).card = ⌊1000 * (n : ℝ) / k⌋₊)
    (hdis : Pairwise (Function.onFun Disjoint S)) (x : Word q (Fin n)) :
    (∑ w, if G w then refreshStayFrom S (A w) x else 0) / (Fintype.card Ω : ℝ) ≤
      Real.exp (-100 * n * Real.log k / k) := by
  let E (y : Fin (refreshCount k L) → Word q (Fin n)) : Prop :=
    ((refreshGood k S x y).card : ℝ) < 31 / 100 * refreshCount k L
  obtain ⟨h₁, h₂⟩ := refresh_budget hk hd hd' n
  have hE : qprob E ≤ Real.exp (-101 * n * Real.log k / k) :=
    (qprob_few_refreshGood hq (by omega) hn S hs x).trans h₁
  unfold refreshStayFrom
  rw [gated_qprob G (fun w y => ∀ j ≤ refreshCount k L, refreshPath S x y j ∈ A w)]
  refine (avg_le_qprob_add E _ (Real.exp_pos (-101 * n * Real.log k / k)).le
    (fun _ => qprob_le_one _) ?_).trans ((add_le_add_left hE _).trans (refresh_double hk hn))
  intro y hy
  obtain ⟨hp, hb⟩ := h₂ (refreshGood k S x y).card (le_of_not_gt hy)
  have hcount : (refreshGood k S x y).card ≤ refreshCount k L := by
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨z, hz, hsub⟩ := refresh_separated hdis k x y
  exact (qprob_mono (fun w hw => ⟨hw.1, hsub (A w) hw.2⟩)).trans
    ((h _ hp hcount z hz).trans hb)

/-- With fixed disjoint blocks, the survival probability averaged over
the data, the initial word and all replacements is exponentially small. -/
theorem refresh_expected (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : k ≤ n)
    (hd : 0 < width k L) (hd' : width k L ≤ 1)
    (G : Ω → Prop) (A : Ω → Finset (Word q (Fin n))) (h : WindowMany k L G A)
    (S : Fin (refreshCount k L) → Finset (Fin n))
    (hs : ∀ i, (S i).card = ⌊1000 * (n : ℝ) / k⌋₊)
    (hdis : Pairwise (Function.onFun Disjoint S)) :
    (∑ w, if G w then refreshStay S (A w) else 0) / (Fintype.card Ω : ℝ) ≤
      Real.exp (-100 * n * Real.log k / k) := by
  unfold refreshStay
  rw [gated_swap G (fun w x => refreshStayFrom S (A w) x)]
  exact avg_le _ (Real.exp_pos _).le (refresh_from_expected hq hk hn hd hd' G A h S hs hdis)

/-- Pass the averaged path bound to typical data. The indexing type
`I` can be any finite source of randomness for the block arrangement. -/
theorem refresh_whp_bound
    (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : k ≤ n)
    (hd : 0 < width k L) (hd' : width k L ≤ 1)
    (G : Ω → Prop) (A : Ω → Finset (Word q (Fin n))) (h : WindowMany k L G A)
    (f : I → Fin (refreshCount k L) → Finset (Fin n))
    (hs : ∀ i j, (f i j).card = ⌊1000 * (n : ℝ) / k⌋₊)
    (hdis : ∀ i, Pairwise (Function.onFun Disjoint (f i))) :
    qprob G - Real.exp (-50 * n * Real.log k / k) ≤
      qprob (fun w => G w ∧
        (∑ i, refreshStay (f i) (A w)) / (Fintype.card I : ℝ) ≤
          Real.exp (-50 * n * Real.log k / k)) := by
  refine gated_markov G _ ?_ (Real.exp_pos _) ?_
  · intro w
    exact div_nonneg (sum_nonneg fun i _ => div_nonneg
      (sum_nonneg fun x _ => refreshStayFrom_nonneg _ _ _) (by positivity)) (by positivity)
  · rw [gated_swap G (fun w i => refreshStay (f i) (A w)), ← Real.exp_add,
      show -50 * (n : ℝ) * Real.log k / k + -50 * n * Real.log k / k =
        -100 * n * Real.log k / k by ring]
    exact avg_le _ (Real.exp_pos _).le fun i =>
      refresh_expected hq hk hn hd hd' G A h (f i) (hs i) (hdis i)

/-- If the data event has probability tending to one as the number of
sites grows, the same holds after imposing the path probability bound. -/
theorem tendsto_refresh {D T : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Fintype (T n)]
    (hq : 2 ≤ q) (hk : 2 ≤ k) (hd : 0 < width k L) (hd' : width k L ≤ 1)
    (G : (n : ℕ) → D n → Prop) (A : (n : ℕ) → D n → Finset (Word q (Fin n)))
    (hG : Tendsto (fun n => qprob (G n)) atTop (𝓝 1))
    (h : ∀ᶠ n : ℕ in atTop, WindowMany k L (G n) (A n))
    (f : (n : ℕ) → T n → Fin (refreshCount k L) → Finset (Fin n))
    (hs : ∀ᶠ n : ℕ in atTop, ∀ i j, (f n i j).card = ⌊1000 * (n : ℝ) / k⌋₊)
    (hdis : ∀ᶠ n : ℕ in atTop, ∀ i, Pairwise (Function.onFun Disjoint (f n i))) :
    Tendsto (fun n => qprob (fun w => G n w ∧
       (∑ i, refreshStay (f n i) (A n w)) / (Fintype.card (T n) : ℝ) ≤
         Real.exp (-50 * n * Real.log k / k))) atTop (𝓝 1) := by
  have hlo := hG.sub (tendsto_refresh_error hk)
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_
    (Eventually.of_forall fun n => qprob_le_one _)
  filter_upwards [eventually_ge_atTop k, h, hs, hdis] with n hn hh hs' hd''
  exact refresh_whp_bound hq hk hn hd hd' (G n) (A n) hh (f n) hs' hd''

end RandomQSAT
end
