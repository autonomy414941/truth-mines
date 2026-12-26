module

public import TruthMines.Results.CycleSeparation.BlockRate
import Mathlib.Tactic.Linarith

/-!
# A plan at every sufficiently large binary width

Take two equal binary factors and optionally three extra bits.
A transversal of triples on the equal factors has the form
(x,y), (y,x+y), (x+y,x). Erasing the first component still
leaves y and x visible. Put every shift in the erased factor.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

private structure Third (Y : Type) [AddCommGroup Y] where
  char : ∀ y : Y, y+y = 0
  next : Y → Y
  inj : Function.Injective next
  inj' : Function.Injective fun y => y+next y

private def smallThird : Third (ZMod 1) :=
  ⟨by decide,id,fun _ _ h => h,fun _ _ _ => Subsingleton.elim _ _⟩

private def slide (z : V) : V := (z.2.1,z.2.2,z.1+z.2.1)

private def bigThird : Third V :=
  ⟨twiceV,slide,
    fun x y => (by decide +kernel : ∀ u v, slide u = slide v → u = v) x y,
    fun x y => (by decide +kernel : ∀ u v, u+slide u = v+slide v → u = v) x y⟩

variable {X Y I : Type} [AddCommGroup X] [AddCommGroup Y]

private def triples (t : Third Y) (b : X × X × Y) : Word (X × X × Y) :=
  let (x,y,z) := b
  tri b (y,x+y,t.next z) (x+y,x,z+t.next z)

private def plan (hx : ∀ x : X, x+x = 0) (t : Third Y)
    (s : Job I ↪ {x : X // x ≠ 0}) : Plan (X × X × Y) I where
  char x := Prod.ext (hx _) (Prod.ext (hx _) (t.char _))
  base := triples t
  total := by
    rintro ⟨x,y,z⟩
    rw [tot,sum_tri]
    refine Prod.ext (hx (x+y)) (Prod.ext ?_ (t.char (z+t.next z)))
    change y + (x+y) + x = 0
    rw [add_comm x y, ← add_assoc, hx, zero_add,hx]
  unique := by
    rintro i ⟨x,y,z⟩ ⟨a,b,c⟩ e
    fin_cases i <;> simp [triples,tri] at e ⊢
    · exact e
    · obtain ⟨rfl,h,h'⟩ := e
      exact ⟨add_right_cancel h,rfl,t.inj h'⟩
    · obtain ⟨h,rfl,h'⟩ := e
      exact ⟨rfl,add_left_cancel h,t.inj' h'⟩
  step j := ((s j).val,0,0)
  nz j h := (s j).property (congrArg Prod.fst h)
  inj _ _ h := s.injective (Subtype.ext (congrArg Prod.fst h))
  mark x := (0,x.2)
  unchanged x _ := by simp
  recover := by
    rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
    have e := h 0
    have f := h 2
    simp [triples,tri] at e f ⊢
    exact ⟨f.1,e⟩

structure Parameters (I : Type) (n : ℕ) where
  G : Type
  [add : AddCommGroup G]
  [finite : Fintype G]
  rule : Plan G I
  size : 8 * Fintype.card G = n

attribute [instance] Parameters.add Parameters.finite

private theorem powers' [Fintype I] [Fintype Y] (t : Third Y)
    (hI : Fintype.card I = 1048576) {k : ℕ} (hk : 27 ≤ k) :
    Nonempty (Parameters I (8 * (2^k * (2^k * Fintype.card Y)))) := by
  let B := Fin k → ZMod 2
  have hb : Fintype.card B = 2^k := by simp [B,ZMod.card]
  have big : 134217728 ≤ 2^k :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have num : Fintype.card {b : B // b ≠ 0} = 2^k-1 := by
    simp [hb]
  have le : Fintype.card (Job I) ≤ Fintype.card {b : B // b ≠ 0} := by
    rw [num,Fintype.card_prod,Fintype.card_fin,hI]
    omega
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le le
  have char (b : B) : b+b = 0 :=
    funext fun i => (by decide : ∀ x : ZMod 2, x+x=0) (b i)
  refine ⟨⟨B × B × Y,plan char t s,?_⟩⟩
  rw [Fintype.card_prod,Fintype.card_prod,hb]

theorem powers [Fintype I] (hI : Fintype.card I = 1048576)
    (k : ℕ) (hk : 60 ≤ k) : Nonempty (Parameters I (2^k)) := by
  by_cases he : k % 2 = 1
  · let m := (k-3)/2
    have h := powers' smallThird hI (k := m) (by unfold m; omega)
    rw [ZMod.card,mul_one,← pow_add,show 8 = 2^(3:ℕ) by decide, ← pow_add,
      show 3+(m+m) = k by unfold m; omega] at h
    exact h
  · let m := (k-6)/2
    have h := powers' bigThird hI (k := m) (by unfold m; omega)
    rw [cardV,show 8 = 2^(3:ℕ) by decide,← pow_add,← pow_add,← pow_add,
      show 3+(m+(m+3)) = k by unfold m; omega] at h
    exact h

end TruthMines.Results.CycleSeparation
