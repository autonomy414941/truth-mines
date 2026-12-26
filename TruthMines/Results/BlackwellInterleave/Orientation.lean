module

public import TruthMines.Results.BlackwellInterleave.Cells

/-!
# Hiding a biased orientation

The location of a left heavy letter is initially a fair bit. Disclose
whether it agrees with the bit specified by the letter itself. After
this public swap the left knows the orientation, whose two weights are
5 and 9. The right sees its two physical letters in the new order.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical

theorem Profit.masked {Ω Γ X Y A B K : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype Γ] [Fintype K] [Nonempty K] {x : Ω → X} {y : Ω → Y}
    {a : Γ → A} {b : Γ → B} {d : ℝ} (h : Profit x y d) (e : K × Ω ≃ Γ)
    (hx : ∀ i j u v, a (e (i,u)) = a (e (j,v)) ↔ i = j ∧ x u = x v)
    (hy : ∀ i u v, b (e (i,u)) = b (e (i,v)) ↔ y u = y v) : Profit a b d := by
  have : Nonempty Γ := Nonempty.map e inferInstance
  have hl : Local (a ∘ e) Prod.fst := fun w z h₀ ↦ ((hx _ _ _ _).mp h₀).1
  have hp : Profit (a ∘ e) (b ∘ e) d := by
    apply Profit.constant hl
    intro i hi
    let l : {w : K × Ω // w.1 = i} ≃ Ω :=
      ⟨fun w ↦ w.val.2,fun z ↦ ⟨(i,z),rfl⟩,
       fun w ↦ Subtype.ext (Prod.ext w.property.symm rfl),fun _ ↦ rfl⟩
    apply h.relabel (m := l)
    · rintro ⟨⟨j,u⟩,hj⟩ ⟨⟨k,v⟩,hk⟩
      change j = i at hj
      change k = i at hk
      subst j k
      exact (hx i i u v).trans (and_iff_right rfl)
    · rintro ⟨⟨j,u⟩,hj⟩ ⟨⟨k,v⟩,hk⟩
      change j = i at hj
      change k = i at hk
      subst j k
      exact hy i u v
  apply hp.relabel (m := e.symm)
  all_goals intro u v; simp

namespace First

def scatter (i : Bool) (z : Cell) : Bend × Bend :=
  order i (order z.1.1.isRight (.inl z.1,.inr z.2))

theorem scatter_left (i j : Bool) (w z : Cell) :
    Prod.map lx lx (scatter i w) = Prod.map lx lx (scatter j z) ↔
      i = j ∧ px w = px z := by
  rcases w with ⟨⟨a|a,b⟩,c⟩ <;> rcases z with ⟨⟨d|d,e⟩,f⟩ <;>
    cases i <;> cases j <;> simp [scatter,px,order,lx,Prod.map,and_comm]

theorem scatter_right (i : Bool) (w z : Cell) :
    Prod.map ly ly (scatter i w) = Prod.map ly ly (scatter i z) ↔ py w = py z := by
  have hh (v : Cell) : Prod.map ly ly (scatter i v) = order i (py v) := by
    rcases v with ⟨⟨a|a,b⟩,c⟩ <;> cases i <;> rfl
  rw [hh,hh,(order_inj _).eq_iff]

theorem scatter_mem (i : Bool) (z : Cell) :
    heavy (scatter i z).1 ↔ ¬ heavy (scatter i z).2 := by
  rcases z with ⟨⟨d|d,e⟩,f⟩ <;> cases i <;> simp [heavy,scatter,order]

theorem scatter_cover (u v : Bend) (h : heavy u ↔ ¬ heavy v) :
    ∃ z : Bool × Cell, scatter z.1 z.2 = (u,v) := by
  rcases u with a|b <;> rcases v with c|d <;> simp [heavy] at h
  · exact ⟨(a.1.isRight,a,d),order_order a.1.isRight _⟩
  · exact ⟨(!c.1.isRight,c,b),by rcases c with ⟨d|d,e⟩ <;> rfl⟩

end First

end TruthMines.BMC.Corner.Interleave
