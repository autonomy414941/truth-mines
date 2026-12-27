module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SubstitutionBound
public import Mathlib.Tactic.LinearCombination

/-!
# Integer pairs for complex coefficients
-/

@[expose] public section
namespace TruthMines.SubextremalKerrHorizonGluing.Substitution


structure Number (H : Type) where
  re : ℤ
  im : ℤ
  size : H

namespace Number
variable {H : Type} [CommSemiring H]

instance : Add (Number H) := ⟨fun x y => ⟨x.re+y.re, x.im+y.im, x.size+y.size⟩⟩
instance : Neg (Number H) := ⟨fun x => ⟨-x.re, -x.im, x.size⟩⟩
instance : Sub (Number H) := ⟨fun x y => x + -y⟩
instance : Mul (Number H) :=
  ⟨fun x y => ⟨x.re*y.re - x.im*y.im, x.re*y.im + x.im*y.re, x.size*y.size⟩⟩
instance : Zero (Number H) := ⟨⟨0,0,0⟩⟩
instance : One (Number H) := ⟨⟨1,0,1⟩⟩

def imag : Number H := ⟨0,1,1⟩

def power (x : Number H) : ℕ → Number H
  | 0 => 1
  | n+1 => power x n * x

end Number

variable {R H : Type} [CommRing R] [CommSemiring H]

structure Plane (R H : Type) [CommRing R] [CommSemiring H] where
  test : Test R H
  i : R
  sq : i*i = -1

def Matches (P : Plane R H) (x : R) (a : Number H) : Prop :=
  ∃ (u v : R) (s t : H), P.test.holds u a.re s ∧ P.test.holds v a.im t ∧
    x = u + P.i*v ∧ a.size = s+t

namespace Matches
variable {P : Plane R H} {x y : R} {a b : Number H}

lemma real {r : ℤ} {s : H} (h : P.test.holds x r s) : Matches P x ⟨r,0,s⟩ :=
  ⟨x,0,s,0,h,P.test.zero,by simp,by simp⟩

lemma zero (P : Plane R H) : Matches P 0 0 := real P.test.zero
lemma one (P : Plane R H) : Matches P 1 1 := real P.test.one
lemma imag (P : Plane R H) : Matches P P.i Number.imag :=
  ⟨0,1,0,1,P.test.zero,P.test.one,by simp,by simp [Number.imag]⟩

lemma add (hx : Matches P x a) (hy : Matches P y b) : Matches P (x+y) (a+b) := by
  obtain ⟨u,v,s,t,hu,hv,ex,ea⟩ := hx
  obtain ⟨u',v',s',t',hu',hv',ey,eb⟩ := hy
  refine ⟨_,_,_,_, P.test.add hu hu', P.test.add hv hv', ?_, ?_⟩
  · rw [ex, ey]; ring
  · change a.size+b.size = _
    rw [ea, eb]; ring

lemma neg (hx : Matches P x a) : Matches P (-x) (-a) := by
  obtain ⟨u,v,s,t,hu,hv,ex,ea⟩ := hx
  refine ⟨_,_,_,_,P.test.neg hu,P.test.neg hv,?_,ea⟩
  rw [ex]; ring

lemma sub (hx : Matches P x a) (hy : Matches P y b) : Matches P (x-y) (a-b) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma mul (hx : Matches P x a) (hy : Matches P y b) : Matches P (x*y) (a*b) := by
  obtain ⟨u,v,s,t,hu,hv,ex,ea⟩ := hx
  obtain ⟨u',v',s',t',hu',hv',ey,eb⟩ := hy
  refine ⟨_,_,_,_, P.test.add (P.test.mul hu hu') (P.test.neg (P.test.mul hv hv')),
    P.test.add (P.test.mul hu hv') (P.test.mul hv hu'), ?_, ?_⟩
  · rw [ex, ey]; linear_combination v*v'*P.sq
  · change a.size*b.size = _
    rw [ea, eb]; ring

lemma pow (hx : Matches P x a) (n : ℕ) : Matches P (x^n) (a.power n) := by
  induction n with
  | zero => rw [pow_zero]; exact one P
  | succ n ih => rw [pow_succ]; exact ih.mul hx

lemma sound (hx : Matches P x a) (hr : a.re = 0) (hi : a.im = 0)
    (hc : P.test.small a.size) : x = 0 := by
  obtain ⟨u,v,s,t,hu,hv,ex,ea⟩ := hx
  rw [ea] at hc
  have hr' := P.test.sound hu hr (P.test.lower hc)
  rw [add_comm] at hc
  have hi' := P.test.sound hv hi (P.test.lower hc)
  rw [ex, hr', hi', mul_zero, zero_add]

end Matches

end TruthMines.SubextremalKerrHorizonGluing.Substitution
