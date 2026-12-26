module

public import TruthMines.Results.BlackwellSharp.Pooling

/-!
# Hiding data in a marked position

A slot consists of a uniform label d and a fair bit. The left sees d,
the right sees the bit and sees d only on a one. Arranging one silence
at d in a set of positions realizes precisely this observation law.
All additional letter data can be handled by direct compression.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open Finset Filter Real
open scoped Classical

open Pairs

namespace Slots

variable {D A U : Type} {P : Point} {Z : Ticket} {t : ℝ} {k : ℕ}

def observe [Zero D] (w : D × Bool) := (w.2,if w.2 then w.1 else 0)

def unique (p : D → Prop) : Prop := ∃ i, ∀ j, p j ↔ j = i

abbrev Single (A U D : Type) :=
  {w : D → Residual A U // template marked unique w}

theorem unique_weight [Fintype D] (p : D → Prop) (h : unique p) : weight p = 1 := by
  obtain ⟨i,hi⟩ := h
  rw [weight_sum]
  simp [hi]

abbrev Other (D : Type) [Zero D] := {i : D // i ≠ 0}
abbrev Extra (A U D : Type) [Zero D] := A × (Other D → U)

variable [AddCommGroup D]

def place (w : (D × Bool) × Extra A U D) (i : D) : Residual A U :=
  if h : i = w.1.1 then .inl (w.2.1,w.1.2) else .inr (w.2.2 ⟨i-w.1.1,sub_ne_zero.mpr h⟩)

theorem at_mark (w : (D × Bool) × Extra A U D) :
    place w w.1.1 = .inl (w.2.1,w.1.2) := by simp [place]

theorem off_mark (w : (D × Bool) × Extra A U D) (j : Other D) :
    place w (j.val+w.1.1) = .inr (w.2.2 j) := by
  simp [place,j.property]

theorem shape (w : (D × Bool) × Extra A U D) (i : D) :
    marked (place w i) ↔ i = w.1.1 := by
  by_cases h : i = w.1.1 <;> simp [place,marked,h]

theorem left_view (w v : (D × Bool) × Extra A U D) :
    Pairs.first ∘ place w = Pairs.first ∘ place v ↔ (w.1.1,w.2) = (v.1.1,v.2) := by
  constructor
  · intro h
    have hc : w.1.1 = v.1.1 := (shape v w.1.1).mp
      ((local_mark _ _ (congrFun h w.1.1)) ▸ (shape w w.1.1).mpr rfl)
    refine Prod.ext hc (Prod.ext ?_ (funext fun j ↦ ?_))
    · have hh := congrFun h w.1.1
      rw [Function.comp_apply,Function.comp_apply,at_mark,hc,at_mark] at hh
      simp only [Pairs.first,Sum.inl.injEq] at hh
      exact hh
    · have hh := congrFun h (j.val+w.1.1)
      rw [Function.comp_apply,Function.comp_apply,off_mark,hc,off_mark] at hh
      simp only [Pairs.first,Sum.inr.injEq] at hh
      exact hh
  · intro h
    obtain ⟨hc,hd⟩ := Prod.mk.inj h
    funext i
    by_cases hi : i = v.1.1
    · simp [place,hc,hi,Pairs.first,hd]
    · simp [place,hc,hi,Pairs.first,hd]

theorem right_view (w v : (D × Bool) × Extra A U D) :
    Pairs.second ∘ place w = Pairs.second ∘ place v ↔ observe w.1 = observe v.1 := by
  have he (z : (D × Bool) × Extra A U D) (i : D) :
      (Pairs.second ∘ place z) i = true ↔ z.1.2 = true ∧ z.1.1 = i := by
    by_cases hi : i = z.1.1 <;> simp [place,Pairs.second,hi,Ne.symm]
  rw [funext_iff]
  have hi (i : D) : ((Pairs.second ∘ place w) i = (Pairs.second ∘ place v) i) ↔
      ((w.1.2 = true ∧ w.1.1 = i) ↔ v.1.2 = true ∧ v.1.1 = i) := by
    rw [Bool.eq_iff_iff,he,he]
  simp_rw [hi]
  cases hw : w.1.2 <;> cases hv : v.1.2 <;> simp [observe,hw,hv]

theorem place_inj : Function.Injective (place (A := A) (U := U) (D := D)) := by
  intro w v h
  obtain ⟨hc,hd⟩ := Prod.mk.inj ((left_view w v).mp (by rw [h]))
  have he := (right_view w v).mp (by rw [h])
  exact Prod.ext (Prod.ext hc (Prod.mk.inj he).1) hd

theorem place_onto (v : D → Residual A U) (h : template marked unique v) :
    ∃ w, place w = v := by
  obtain ⟨d,hd⟩ := h
  have hm : ∃ z, v d = .inl z := by
    have hh := (hd d).mpr rfl
    cases he : v d <;> simp_all [marked]
  obtain ⟨⟨a,b⟩,ha⟩ := hm
  have hu (j : Other D) : ∃ u, v (j.val+d) = .inr u := by
    have hh := (hd (j.val+d)).not.mpr (by simp [j.property])
    cases he : v (j.val+d) <;> simp_all [marked]
  choose u hu using hu
  let w : (D × Bool) × Extra A U D := ((d,b),a,u)
  refine ⟨w,?_⟩
  funext i
  by_cases hi : i = d
  · subst i
    exact (at_mark w).trans ha.symm
  · let j : Other D := ⟨i-d,sub_ne_zero.mpr hi⟩
    rw [show i = j.val + d by simp [j]]
    exact (off_mark w j).trans (hu j).symm

def placeEquiv : (D × Bool) × Extra A U D ≃ Single A U D :=
  branchEquiv place place_inj (fun w ↦ ⟨_,shape w⟩) place_onto

variable [Fintype D] [DecidableEq D] [Fintype A] [Fintype U] [Nonempty A] [Nonempty U]

theorem use_single (h : Use Z P (Prod.fst : D × Bool → _) observe t) :
    Use Z P (branch (template marked unique) (atIndices D (Pairs.first (A := A) (U := U))))
      (branch (template marked unique) (atIndices D Pairs.second)) t := by
  have hd : Joint (id : Extra A U D → _) (fun _ ↦ ()) := fun _ _ he ↦ congrArg Prod.fst he
  have hg := h.product (Use.zero _ _ hd)
  rw [add_zero] at hg
  have hn := Nonempty.map (placeEquiv (A := A) (U := U) (D := D)) inferInstance
  apply Use.relabel hg (e := placeEquiv.symm)
  · apply Same.symm
    exact fun w v ↦ (left_view w v).symm
  · apply Same.symm
    intro w v
    change (observe w.1,()) = (observe v.1,()) ↔ Pairs.second ∘ place w = Pairs.second ∘ place v
    simp [right_view]

end Slots

end TruthMines.BMC.Corner.Sharp
