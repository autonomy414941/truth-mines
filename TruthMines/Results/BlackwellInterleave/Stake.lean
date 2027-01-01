module

public import TruthMines.Results.BlackwellInterleave.Plan

/-!
# Counting total scores

Keep a pointwise plan and a lower bound on its unnormalized sum.
After a binary split the protocol may continue on just the true
branch. On the other branch we use direct exchange.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical

variable {Ω Γ X Y A B : Type} [Fintype Ω] [Fintype Γ]
  {x : Ω → X} {y : Ω → Y} {a : Γ → A} {b : Γ → B} {d r s : ℝ}

def Stake (x : Ω → X) (y : Ω → Y) (d : ℝ) :=
  ∃ c, Plan x y c ∧ d ≤ ∑ w, c w

theorem Stake.relabel {m : Ω ≃ Γ} (h : Stake a b d)
    (hx : Same m x a) (hy : Same m y b) : Stake x y d := by
  obtain ⟨c,hc,hd⟩ := h
  exact ⟨c ∘ m,hc.relabel hx hy (fun _ ↦ rfl),
    hd.trans_eq (Fintype.sum_equiv m _ _ (fun _ ↦ rfl)).symm⟩

theorem Stake.mono (h : Stake x y d) (he : r ≤ d) : Stake x y r := by
  obtain ⟨c,hc,hd⟩ := h
  exact ⟨c,hc,he.trans hd⟩

private def extend (p : Ω → Bool) (k : {w // p w = true} → ℝ) (w : Ω) :=
  if h : p w = true then k ⟨w,h⟩ else 0

private theorem extend_sum (p : Ω → Bool) (k : {w // p w = true} → ℝ) :
    ∑ w, extend p k w = ∑ w, k w := by
  rw [← sum_filter_of_ne (p := fun w ↦ p w = true)
    (fun w _ hw ↦ by by_contra ht; exact hw (by simp [extend,ht]))]
  rw [sum_subtype _ (by simp : ∀ w, w ∈ ({w | p w = true} : Finset Ω) ↔ p w = true)]
  apply sum_congr rfl
  intro w _
  simp [extend,w.property]

theorem sum_reward (x : Ω → X) (y : Ω → Y) (p : Ω → Bool) :
    ∑ w, reward x y p w = info p x + info p y - mass Ω * toll := by
  simp only [reward,sum_sub_distrib,sum_add_distrib,info,mass,sum_const,card_univ,nsmul_eq_mul]

variable [Fintype X] [Fintype Y]

private theorem branches (hj : Joint x y) (p : Ω → Bool) {k : {w // p w = true} → ℝ}
    (h : Plan (piece p true x) (piece p true y) k) (i : Bool) :
    Plan (piece p i x) (piece p i y) (piece p i (extend p k)) := by
  cases i
  · have hh : piece p false (extend p k) = fun _ ↦ 0 := by
      funext w
      simp [piece,branch,extend,w.property]
    rw [hh]
    exact Plan.inst (Plan.done (hj.on_piece p false))
  · have hh : piece p true (extend p k) = k := by
      funext w
      simp [piece,branch,extend,w.property]
    rw [hh]; exact h

theorem Stake.disclose (hj : Joint x y) (p : Ω → Bool) (hl : Local y p)
    (h : Stake (piece p true x) (piece p true y) d) : Stake x y d := by
  obtain ⟨k,hk,hd⟩ := h
  refine ⟨extend p k,Plan.flip (Plan.disclose hl ?_),hd.trans_eq (extend_sum p k).symm⟩
  intro i _
  exact Plan.inst (Plan.flip (branches hj p hk i))

theorem Stake.query (hj : Joint x y) (p : Ω → Bool) (u : X → Bool) (v : Y → Bool)
    (hf : ∀ w, (u (x w) && v (y w)) = p w) (hl : r ≤ info p x) (hr : s ≤ info p y)
    (h : Stake (piece p true x) (piece p true y) d) :
    Stake x y (r+s-mass Ω*toll + d) := by
  obtain ⟨k,hk,hd⟩ := h
  refine ⟨_,Plan.query p u v hf (c := extend p k) (fun i _ ↦ branches hj p hk i),?_⟩
  rw [sum_add_distrib,sum_reward,extend_sum]
  linarith

theorem Stake.ask (hj : Joint x y) (p : Ω → Bool) (u : X → Bool) (v : Y → Bool)
    (hf : ∀ w, (u (x w) && v (y w)) = p w) (hl : r ≤ info p x) (hr : s ≤ info p y) :
    Stake x y (r+s-mass Ω*toll) := by
  refine ⟨_,Plan.ask hj p u v hf,?_⟩
  rw [sum_reward]
  linarith

end TruthMines.BMC.Corner.Interleave
