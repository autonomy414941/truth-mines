module

public import TruthMines.Results.BlackwellSharp.Condition

/-!
# Total directional gain at a proposed symmetric rate

Price a use at twice the proposed per-terminal rate. A positive
surplus on independent messages suffices by pairing the strategy
with its reflection. This permits asymmetry within a combination.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

def target := 0.6331358 * log 2

theorem target_pos : 0 < target := mul_pos (by norm_num) (log_pos (by norm_num))

def refPoint : Point := ⟨target,target,target_pos,target_pos⟩

def toll := 2*target

variable {A B C D Ω Γ X Y : Type} {n : ℕ}

private theorem reverse_talk {f : A → B → C} {g : A → B → D} (h : Talk n f g) :
    Talk n (fun b a ↦ g a b) (fun b a ↦ f a b) := by
  induction h with
  | done f g => exact Talk.done g f
  | send u v f g _ ih =>
    simpa only [Bool.and_comm] using Talk.send v u
      (fun d b a ↦ g d a b) (fun d b a ↦ f d a b) ih

private theorem reverse_batch [Fintype Ω] {a : Ω → A} {b : Ω → B} {x : Ω → X} {y : Ω → Y}
    {L R : Labels} {ε : ℝ} (h : Batch a b x y L R n ε) : Batch b a y x R L n ε := by
  obtain ⟨k,f,g,hk,ht,he⟩ := h
  refine ⟨k,_,_,hk,reverse_talk ht,?_⟩
  let e := (Equiv.refl Ω).prodCongr (Equiv.prodComm R.type L.type)
  refine le_trans (le_of_eq ?_) he
  apply avg_equiv e
  intro w
  simp [e,left,right,or_comm]

variable [Fintype Ω] {x : Ω → X} {y : Ω → Y} {a : Γ → A} {b : Γ → B}
  {t r s d e : ℝ}

theorem flip_gain (h : Gain refPoint x y t r s) : Gain refPoint y x t s r := by
  intro δ hδ
  obtain ⟨q,L,R,hq,hL,hR,hm⟩ := h δ hδ
  refine ⟨q,R,L,hq,hR,hL,?_⟩
  intro u hu ε hε
  filter_upwards [hm u hu ε hε] with n hn
  obtain ⟨k,hk,hb⟩ := hn
  exact ⟨k,hk,reverse_batch hb⟩

def Profit (x : Ω → X) (y : Ω → Y) (d : ℝ) :=
  ∃ t r s : ℝ, 0 ≤ t ∧ Gain refPoint x y t r s ∧ d ≤ r+s-toll*t

theorem Profit.flip (h : Profit x y d) : Profit y x d := by
  obtain ⟨t,r,s,ht,hg,hd⟩ := h
  exact ⟨t,s,r,ht,flip_gain hg,by linarith⟩

theorem Profit.mono (h : Profit x y d) (he : e ≤ d) : Profit x y e := by
  obtain ⟨t,r,s,ht,hg,hd⟩ := h
  exact ⟨t,r,s,ht,hg,he.trans hd⟩

theorem Profit.inst {W : Type} {s₁ s₂ : Fintype W} {l : W → X} {r : W → Y}
    (h : @Profit W X Y s₁ l r d) : @Profit W X Y s₂ l r d := by
  rwa [Subsingleton.elim s₂ s₁]

variable [Nonempty Ω]

theorem Profit.zero [Fintype X] [Fintype Y] (hj : Joint x y) : Profit x y 0 :=
  ⟨0,0,0,le_rfl,finish_direct _ hj,by simp⟩

theorem Profit.relabel [Fintype Γ] (h : Profit a b d) {m : Ω ≃ Γ}
    (hx : Same m x a) (hy : Same m y b) : Profit x y d := by
  obtain ⟨t,r,s,ht,hg,hd⟩ := h
  exact ⟨t,r,s,ht,hg.relabel hx hy,hd⟩

theorem Profit.product [Fintype Γ] [Nonempty Γ] (h : Profit x y d) (j : Profit a b e) :
    Profit (Prod.map x a) (Prod.map y b) (d+e) := by
  obtain ⟨t,r,s,ht,hg,hd⟩ := h
  obtain ⟨u,v,w,hu,hj,he⟩ := j
  exact ⟨_,_,_,add_nonneg ht hu,hg.product hj,by linarith⟩

theorem Profit.unmark [Fintype Γ] [Nonempty Γ]
    (h : Profit (mark Γ x) (forget Γ y) d) : Profit x y d := by
  obtain ⟨t,r,s,ht,hg,hd⟩ := h
  exact ⟨t,r,s,ht,hg.unmark,hd⟩

theorem Profit.unblock (hn : 0 < n) (h : Profit (block n x) (block n y) d) :
    Profit x y (d/n) := by
  obtain ⟨t,r,s,ht,hg,hd⟩ := h
  refine ⟨_,_,_,by exact div_nonneg ht (Nat.cast_nonneg n),hg.unblock hn,?_⟩
  refine (div_le_div_of_nonneg_right hd (Nat.cast_nonneg n)).trans_eq ?_
  ring

theorem Profit.repeat [Fintype X] [Fintype Y] (h : Profit x y d) (n : ℕ) :
    Profit (block n x) (block n y) (n*d) := by
  obtain ⟨t,r,s,ht,hg,hd⟩ := h
  exact ⟨_,_,_,mul_nonneg (Nat.cast_nonneg n) ht,hg.replicate n,
    by linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)]⟩

end TruthMines.BMC.Corner.Interleave
