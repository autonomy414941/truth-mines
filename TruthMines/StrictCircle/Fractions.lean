module

public import TruthMines.StrictCircle.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fraction graphs in the distinguishability convention. Multiplying
a residue by five and dividing by the numerator gives its pentagon
site and its within-site offset. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.FractionalSpectrum TruthMines.GraphSpectrum
namespace TruthMines.StrictCircle

variable {p q : ℕ}

def Apart (q : ℕ) (x y : Fin p) := x.val + q ≤ y.val ∧ y.val + q ≤ x.val + p

def fraction (p q : ℕ) : Graph where
  V := Fin p
  D := {
    Adj := fun x y => x ≠ y ∧ (Apart q x y ∨ Apart q y x)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

theorem small_fraction (p q : ℕ) : (fraction p q).Small := inferInstanceAs (Finite (Fin p))

theorem close_input : ∀ a b : Site, ¬(fraction 5 2).D.Adj a b → Close a b := by
  change ∀ a b : Site, ¬(a ≠ b ∧ (Apart 2 a b ∨ Apart 2 b a)) → _
  unfold Apart
  decide

def site (x : Fin p) : Site := ⟨5*x.val/p,
  (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt x.isLt)).mpr (Nat.mul_lt_mul_of_pos_left x.isLt (by decide))⟩

def offset (x : Fin p) : ℝ := ↑(5*x.val%p)

private theorem ordered (hpq : 2*p < 5*q) {x y : Fin p} (h : Apart q x y) :
    (site x + 2 = site y ∧ offset x < offset y) ∨ (site y + 2 = site x ∧ offset y < offset x) := by
  have hp : 0 < p := Nat.zero_lt_of_lt x.isLt
  have hx : 5*x.val % p + p*(site x).val = 5*x.val := Nat.mod_add_div _ _
  have hy : 5*y.val % p + p*(site y).val = 5*y.val := Nat.mod_add_div _ _
  have u := Nat.mod_lt (5*x.val) hp
  have v := Nat.mod_lt (5*y.val) hp
  unfold Apart at h
  have l : (site x).val + 2 ≤ (site y).val := by
    by_contra! e
    have q := Nat.mul_le_mul_left p (show (site y).val ≤ (site x).val + 1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at q
    omega
  have r : (site y).val ≤ (site x).val + 3 := by
    by_contra! e
    have q := Nat.mul_le_mul_left p (show (site x).val + 4 ≤ (site y).val by omega)
    rw [Nat.mul_add] at q
    omega
  rcases l.eq_or_lt with e|e
  · have a : ∀ a b : Site, a.val + 2 = b.val → a + 2 = b := by decide
    refine .inl ⟨a _ _ e,?_⟩
    rw [← e,Nat.mul_add] at hy
    unfold offset
    exact_mod_cast (show 5*x.val % p < 5*y.val % p by omega)
  · have he : (site y).val = (site x).val + 3 := by omega
    have a : ∀ a b : Site, b.val = a.val + 3 → b + 2 = a := by decide
    refine .inr ⟨a _ _ he,?_⟩
    rw [he,Nat.mul_add] at hy
    unfold offset
    exact_mod_cast (show 5*y.val % p < 5*x.val % p by omega)

theorem confusable (hpq : 2*p < 5*q) {x y : Fin p}
    (h : Close (site x) (site y) ∨ Miss (site x) (site y) (offset x) (offset y)) :
    ¬(fraction p q).D.Adj x y := by
  rintro ⟨_,e⟩
  have u := e.elim (ordered hpq) (fun k => (ordered hpq k).symm)
  rcases u with ⟨a,b⟩|⟨a,b⟩
  · have t := (h.resolve_left (far_not_close _ _ (.inl a))).2
    exact b.not_ge (by simpa [orient,a] using t)
  · have t := (h.resolve_left (far_not_close _ _ (.inr a))).2
    exact b.not_ge (by simpa [orient,not_both _ _ a] using t)

theorem scale_fraction {d : ℕ} (hd : 0 < d) (hpq : 2*p < 5*q) :
    (fraction p q).Maps (fraction (5*(d*p)) (2*(d*p)+1)) := by
  let f (x : Fin p) : Fin (5*(d*p)) :=
    ⟨5*d*x.val, by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_left x.isLt (by positivity)⟩
  have go (x y : Fin p) (e : Apart q x y) : Apart (2*(d*p)+1) (f x) (f y) := by
    have a := Nat.mul_le_mul_left (5*d) e.1
    have b := Nat.mul_le_mul_left (5*d) e.2
    have t := Nat.mul_lt_mul_of_pos_left hpq hd
    change 5*d*x.val + (2*(d*p)+1) ≤ 5*d*y.val ∧
      5*d*y.val + (2*(d*p)+1) ≤ 5*d*x.val + 5*(d*p)
    constructor <;> linarith
  refine ⟨f,fun x y h => ⟨?_,h.2.imp (go x y) (go y x)⟩⟩
  intro e
  apply h.1
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5*d) (congrArg Fin.val e))

end TruthMines.StrictCircle
