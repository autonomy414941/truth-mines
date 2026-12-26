module

public import TruthMines.Results.BlackwellCorner.RightMark

/-!
# Parametrizing a group of zero outputs

The first input is silent on a symbol of type A and active on a symbol
of type U. Given output zero, the right bit is free exactly at a silence.
The representation below separates all the extra left symbol data from
the hidden pair and its two fair bits.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open Finset Filter Real
open scoped Classical

namespace Pairs

abbrev Residual (A U : Type) := (A × Bool) ⊕ U

variable {A U M : Type}

def first : Residual A U → A ⊕ U
  | .inl z => .inl z.1
  | .inr u => .inr u

def second : Residual A U → Bool := Sum.elim Prod.snd (fun _ ↦ false)

def marked (w : Residual A U) : Prop := w.isLeft

theorem residual_joint : Joint (first (A := A) (U := U)) second := by
  rintro (⟨a,b⟩|u) (⟨v,w⟩|z) h <;> simp_all [both,first,second]

theorem local_mark : Local (first (A := A) (U := U)) marked := by
  rintro (_|_) (_|_) h <;> simp_all [first,marked]

def pattern (c : Choice M) (i : Slot M) : Prop := ((order c).symm i).isLeft

def allowed (p : Slot M → Prop) : Prop := ∃ c, p = pattern c

theorem allowed_weight [Fintype M] (p : Slot M → Prop) (h : allowed p) : weight p = 2 := by
  obtain ⟨c,rfl⟩ := h
  rw [← weight_comp (pattern c) (order c),weight_sum,Fintype.sum_sum_type]
  simp [pattern]

private theorem ordinary (b : Bool) (m : M) (i : Slot M) :
    pattern (some (b,m)) i ↔ i = .inl b ∨ i = .inr m := by
  obtain ⟨j,rfl⟩ := (order (some (b,m))).surjective i
  rw [pattern,Equiv.symm_apply_apply]
  cases j with
  | inl a =>
    change true = true ↔ pos (some (b,m)) a = .inl b ∨ pos (some (b,m)) a = .inr m
    by_cases h : a = b
    · simp [h]
    · have h' : a = !b := by cases a <;> cases b <;> simp_all
      simp [h']
  | inr z =>
    rw [← pos_good b m,← pos_other b m]
    simp [pos]

private theorem unique_choice : Function.Injective (pattern (M := M)) := by
  rintro (_|⟨b,m⟩) (_|⟨c,n⟩) h
  · rfl
  · have hh := congrFun h (.inr n)
    simp [ordinary,show ¬ pattern (M := M) none (.inr n) from Bool.false_ne_true] at hh
  · have hh := congrFun h (.inr m)
    simp [ordinary,show ¬ pattern (M := M) none (.inr m) from Bool.false_ne_true] at hh
  · have h₁ := congrFun h (.inl b)
    have h₂ := congrFun h (.inr m)
    simp [ordinary] at h₁ h₂
    simp [h₁,h₂]

abbrev Data (A U M : Type) := (Bool → A) × (M → U)
abbrev Group (A U M : Type) := Double M × Data A U M

def pack (w : Group A U M) (i : Slot M) : Residual A U :=
  Sum.elim (fun b ↦ Sum.inl (w.2.1 b,w.1.2 b)) (fun m ↦ Sum.inr (w.2.2 m)) ((order w.1.1).symm i)

theorem shape (w : Group A U M) : marked ∘ pack w = pattern w.1.1 := by
  funext i
  simp only [Function.comp_apply,marked,pack,pattern]
  cases (order w.1.1).symm i <;> rfl

theorem pack_seen (w : Group A U M) : second ∘ pack w = seen w.1 := by
  funext i
  simp only [Function.comp_apply,second,pack,seen]
  cases (order w.1.1).symm i <;> rfl

theorem pack_left (v w : Group A U M) :
    first ∘ pack v = first ∘ pack w ↔ (v.1.1,v.2) = (w.1.1,w.2) := by
  constructor
  · intro h
    have hc : v.1.1 = w.1.1 := by
      apply unique_choice
      rw [← shape,← shape]
      exact funext fun i ↦ local_mark _ _ (congrFun h i)
    refine Prod.ext hc (Prod.ext (funext fun b ↦ ?_) (funext fun m ↦ ?_))
    · have hh := congrFun h (order w.1.1 (.inl b))
      simpa [pack,hc,first] using hh
    · have hh := congrFun h (order w.1.1 (.inr m))
      simpa [pack,hc,first] using hh
  · intro h
    obtain ⟨hc,hd⟩ := Prod.mk.inj h
    funext i
    simp only [Function.comp_apply,pack,hc,hd]
    cases (order w.1.1).symm i <;> rfl

theorem pack_inj : Function.Injective (pack (A := A) (U := U) (M := M)) := by
  intro v w h
  obtain ⟨hc,hd⟩ := Prod.mk.inj ((pack_left v w).mp (by rw [h]))
  have he : seen v.1 = seen w.1 := by rw [← pack_seen,← pack_seen,h]
  exact Prod.ext (double_joint (Prod.ext hc he)) hd

theorem pack_onto (v : Slot M → Residual A U) (hv : template marked allowed v) :
    ∃ w, pack w = v := by
  obtain ⟨c,hc⟩ := hv
  have ha (b : Bool) : ∃ z, v (order c (.inl b)) = Sum.inl z := by
    have hh := congrFun hc (order c (.inl b))
    simp [pattern,marked] at hh
    cases h : v (order c (.inl b)) <;> simp_all
  have hu (m : M) : ∃ u, v (order c (.inr m)) = Sum.inr u := by
    have hh := congrFun hc (order c (.inr m))
    simp [pattern,marked] at hh
    cases h : v (order c (.inr m)) <;> simp_all
  choose z hz using ha
  choose u hu using hu
  refine ⟨((c,Prod.snd ∘ z),Prod.fst ∘ z,u),?_⟩
  funext i
  obtain ⟨j,rfl⟩ := (order c).surjective i
  cases j <;> simp [pack,hz,hu]

def packEquiv : Group A U M ≃ {v : Slot M → Residual A U // template marked allowed v} :=
  branchEquiv pack pack_inj (fun w ↦ ⟨w.1.1,shape w⟩) pack_onto

theorem same_left : Same (packEquiv (A := A) (U := U) (M := M))
    (Prod.map Prod.fst id) (branch (template marked allowed) (atIndices _ first)) :=
  fun i j ↦ (pack_left i j).symm

theorem same_right : Same (packEquiv (A := A) (U := U) (M := M))
    (Prod.map seen (fun _ ↦ ())) (branch (template marked allowed) (atIndices _ second)) := by
  intro i j
  change (seen i.1,()) = (seen j.1,()) ↔ second ∘ pack i = second ∘ pack j
  simp [pack_seen]

end Pairs

end TruthMines.BMC.Corner
