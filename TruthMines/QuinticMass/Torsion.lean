module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.IntervalCases

/-!
# A cyclotomic action on the discriminant group forces fourth powers
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

namespace Discriminant

variable {A : Type} [AddCommGroup A]

/-- The integral relation for the generator, retained after passing
to any invariant quotient. -/
def Cyclo (T : A →+ A) : Prop := ∀ x, x + T x + T (T x) + T (T (T x)) + T (T (T (T x))) = 0

variable {T : A →+ A}

theorem Cyclo.five (h : Cyclo T) (x : A) : T (T (T (T (T x)))) = x := by
  have e := h (T x)
  have g := h x
  calc
    _ = x + (T x + T (T x) + T (T (T x)) + T (T (T (T x))) + T (T (T (T (T x))))) -
          (x + T x + T (T x) + T (T (T x)) + T (T (T (T x)))) := by abel
    _ = x := by rw [e,g,add_zero,sub_zero]

def killed (A : Type) [AddCommGroup A] (p : ℕ) : AddSubgroup A where
  carrier := {x | p • x = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    exact (smul_add p x y).trans ((congrArg₂ (· + ·) hx hy).trans (add_zero _))
  neg_mem' := by
    intro x hx
    exact (smul_neg p x).trans ((congrArg Neg.neg hx).trans neg_zero)

variable (p : ℕ)

theorem killed_eq (x : killed A p) : p • (x : A) = 0 := x.property

def onKilled (T : A →+ A) : Function.End (killed A p) :=
  fun x => ⟨T x,show p • T (x : A) = 0 by rw [← map_nsmul,killed_eq,map_zero]⟩

theorem fixed_zero (hp : p = 2 ∨ p = 3) (h : Cyclo T) (x : killed A p)
    (e : onKilled p T x = x) : x = 0 := by
  have ex : T (x : A) = x := congrArg Subtype.val e
  have e5 : 5 • (x : A) = 0 := by
    have g := h x
    simp only [ex] at g
    simpa only [show (5:ℕ) = 1+1+1+1+1 from rfl,add_smul,one_smul] using g
  apply Subtype.ext
  change (x : A) = 0
  have ek := killed_eq p x
  rcases hp with rfl|rfl
  · rw [show (5:ℕ) = 2+2+1 from rfl,add_smul,add_smul,ek,zero_add,zero_add,one_smul] at e5
    exact e5
  · have e6 : (6:ℕ) • (x : A) = 0 := by
      rw [show (6:ℕ) = 3+3 from rfl,add_smul,ek,zero_add]
    rw [show (6:ℕ) = 5+1 from rfl,add_smul,e5,zero_add,one_smul] at e6
    exact e6

variable [Finite A]

theorem congruence (hp : p = 2 ∨ p = 3) (h : Cyclo T) :
    Nat.card (killed A p) ≡ 1 [MOD 5] := by
  classical
  let _ := Fintype.ofFinite (killed A p)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (onKilled p T) ^ ((5:ℕ) ^ (1:ℕ)) = 1 := by
    funext x
    exact Subtype.ext (h.five x)
  have e := Equiv.Perm.card_fixedPoints_modEq (p := 5) (n := 1) h5
  have ha : Function.fixedPoints (onKilled p T) = {0} := by
    ext x
    change onKilled p T x = x ↔ x = 0
    exact ⟨fixed_zero p hp h x,fun hx => by rw [hx]; exact Subtype.ext (map_zero T)⟩
  have lone : Nat.card (Function.fixedPoints (onKilled p T)) = 1 := by
    rw [ha]
    exact Nat.card_unique
  simpa only [← Nat.card_eq_fintype_card,lone] using e

omit [Finite A] in
theorem p_group : IsPGroup p (Multiplicative (killed A p)) := by
  intro x
  refine ⟨1,?_⟩
  rw [pow_one]
  change p • (x.toAdd : killed A p) = 0
  exact Subtype.ext (killed_eq p _)

theorem four (hp : p = 2 ∨ p = 3) (h : Cyclo T) (hd : p ∣ Nat.card A) :
    p^4 ∣ Nat.card A := by
  have : Fact (Nat.Prime p) := ⟨by rcases hp with rfl|rfl <;> decide⟩
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' p hd
  have ne : x ≠ 0 := by
    intro e
    rw [e,addOrderOf_zero] at hx
    omega
  have hx0 : p • x = 0 := by rw [← hx,addOrderOf_nsmul_eq_zero]
  let y : killed A p := ⟨x,hx0⟩
  have hu : Nontrivial (Multiplicative (killed A p)) :=
    ⟨⟨Multiplicative.ofAdd y, Multiplicative.ofAdd 0,
      fun e => ne (congrArg (fun t : Multiplicative (killed A p) => (t.toAdd : A)) e)⟩⟩
  obtain ⟨n,hn,hc⟩ := (p_group (A := A) p).nontrivial_iff_card.mp hu
  change Nat.card (killed A p) = p^n at hc
  have hm := congruence p hp h
  rw [hc] at hm
  have h4 : 4 ≤ n := by
    by_contra! hn'
    rcases hp with rfl|rfl <;> interval_cases n <;> revert hm <;> decide
  apply dvd_trans _ (killed A p).card_addSubgroup_dvd_card
  rw [hc]
  exact Nat.pow_dvd_pow p h4

theorem both (h : Cyclo T) (h2 : 2 ∣ Nat.card A) (h3 : 3 ∣ Nat.card A) :
    1296 ∣ Nat.card A :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime (2^4) (3^4))
    (four 2 (.inl rfl) h h2) (four 3 (.inr rfl) h h3)

end Discriminant

end

end TruthMines.QuinticMass
