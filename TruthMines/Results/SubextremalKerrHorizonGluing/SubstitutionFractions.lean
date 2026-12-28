module

public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Algebra.Order.Group.Nat

/-!
# Exact substitution for rational coefficients
-/

@[expose] public section

namespace TruthMines.SubextremalKerrHorizonGluing.Substitution

/-! ## Exact substitution by an integer with a checked coefficient bound -/

section SubstitutionDigits

/-- A relation between a value in a ring, an integer code and a cost.
Soundness is needed only when the integer is zero. Each new variable adds
one cost, bounding the absolute sum of the integer coefficients in it. -/
structure Test (R H : Type) [CommRing R] [CommSemiring H] where
  holds : R → ℤ → H → Prop
  small : H → Prop
  lower : ∀ {a b}, small (a+b) → small a
  zero : holds 0 0 0
  one : holds 1 1 1
  add : ∀ {x y a b c d}, holds x a c → holds y b d → holds (x+y) (a+b) (c+d)
  neg : ∀ {x a c}, holds x a c → holds (-x) (-a) c
  mul : ∀ {x y a b c d}, holds x a c → holds y b d → holds (x*y) (a*b) (c*d)
  sound : ∀ {x a c}, holds x a c → a = 0 → small c → x = 0

variable {R H : Type} [CommRing R] [CommSemiring H]

def integers (R : Type) [CommRing R] : Test R ℕ where
  holds x a _ := x = (a : R)
  small _ := True
  lower _ := trivial
  zero := by simp
  one := by simp
  add := by intros; simp_all
  neg := by intros; simp_all
  mul := by intros; simp_all
  sound := by intros; simp_all

variable (T : Test R H) (X : R) (B : ℕ)

/-- A finite sum of terms of degree below n. The coefficient relation may
itself be obtained by another substitution. -/
inductive Digits : ℕ → R → ℤ → ℕ × H → Prop
  | zero {n} : Digits n 0 0 0
  | mono {n j x a c} (hj : j < n) (hx : T.holds x a c) :
      Digits n (x*X^j) (a*(B : ℤ)^j) (a.natAbs,c)
  | add {n x y a b c d} (hx : Digits n x a c) (hy : Digits n y b d) :
      Digits n (x+y) (a+b) (c+d)

namespace Digits
variable {T X B} {n l : ℕ} {x y : R} {a b : ℤ} {c d : ℕ × H}

lemma widen (hx : Digits T X B n x a c) (h : n ≤ l) : Digits T X B l x a c := by
  induction hx with
  | zero => exact .zero
  | mono hj hx => exact .mono (lt_of_lt_of_le hj h) hx
  | add _ _ ih ik => exact .add ih ik

lemma neg (hx : Digits T X B n x a c) : Digits T X B n (-x) (-a) c := by
  induction hx with
  | zero => simpa using (Digits.zero (T := T) (X := X) (B := B))
  | mono hj hx => simpa [neg_mul] using (Digits.mono (T := T) (X := X) (B := B) hj (T.neg hx))
  | add _ _ ih ik => simpa only [neg_add] using ih.add ik

lemma mul_mono (hx : Digits T X B n x a c) {j : ℕ} {d : H} (hj : j < l)
    (hy : T.holds y b d) :
    Digits T X B (n+l) (x*(y*X^j)) (a*(b*(B : ℤ)^j)) (c*(b.natAbs,d)) := by
  induction hx with
  | zero => simp only [zero_mul]; exact .zero
  | @mono i x a c hi hx =>
    have h := Digits.mono (T := T) (X := X) (B := B)
      (Nat.add_lt_add hi hj) (T.mul hx hy)
    rw [pow_add, pow_add, Int.natAbs_mul] at h
    convert h using 1 <;> ring
  | add _ _ ih ik =>
    rw [add_mul, add_mul, add_mul]
    exact ih.add ik

lemma mul (hx : Digits T X B n x a c) (hy : Digits T X B l y b d) :
    Digits T X B (n+l) (x*y) (a*b) (c*d) := by
  induction hy with
  | zero => simp only [mul_zero]; exact .zero
  | mono hj hy => exact hx.mul_mono hj hy
  | add _ _ ih ik =>
    rw [mul_add, mul_add, mul_add]
    exact ih.add ik

end Digits

end SubstitutionDigits

/-! ## No cancellation between different powers of a sufficiently large integer -/

section SubstitutionBound

variable {R H : Type} [CommRing R] [CommSemiring H]
variable {T : Test R H} {X : R} {B n : ℕ} {x : R} {a : ℤ} {c : ℕ × H}

namespace Digits

lemma peel (h : Digits T X B (n+1) x a c) :
    ∃ (u : R) (r : ℤ) (t : H) (v : R) (s : ℤ) (d : ℕ × H),
      T.holds u r t ∧ Digits T X B n v s d ∧
      x = u + v*X ∧ a = r + s*B ∧ r.natAbs + d.1 ≤ c.1 ∧ c.2 = t+d.2 := by
  induction h with
  | zero =>
    exact ⟨0, 0, 0, 0, 0, 0, T.zero, .zero, by simp, by simp, by simp, by simp⟩
  | @mono j x a c hj hx =>
    cases j with
    | zero =>
      exact ⟨x, a, c, 0, 0, 0, hx, .zero, by simp, by simp, by simp, by simp⟩
    | succ j =>
      exact ⟨0, 0, 0, _, _, _, T.zero, .mono (Nat.lt_of_succ_lt_succ hj) hx,
        by simp [pow_succ, mul_assoc], by simp [pow_succ, mul_assoc], by simp, by simp⟩
  | add _ _ ha hb =>
    obtain ⟨u,r,t,v,s,d,hu,hv,h₁,h₂,h₃,h₄⟩ := ha
    obtain ⟨u',r',t',v',s',d',hu',hv',h₁',h₂',h₃',h₄'⟩ := hb
    refine ⟨_,_,_,_,_,_, T.add hu hu', hv.add hv', ?_, ?_, ?_, ?_⟩
    · rw [h₁, h₁']; ring
    · rw [h₂, h₂']; ring
    · simp only [Prod.fst_add]
      have := Int.natAbs_add_le r r'
      omega
    · simp only [Prod.snd_add, h₄, h₄']
      ring

lemma sound (h : Digits T X B n x a c) (ha : a = 0)
    (hb : c.1 < B) (hc : T.small c.2) : x = 0 := by
  induction n generalizing x a c with
  | zero =>
    clear ha hb hc
    induction h with
    | zero => rfl
    | mono hj _ => omega
    | add _ _ ih ik => rw [ih, ik, add_zero]
  | succ n ih =>
    obtain ⟨u,r,t,v,s,d,hu,hv,ex,ea,eb,ec⟩ := h.peel
    have hs : s = 0 := by
      by_contra hne
      have hp : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hne
      have hr : r = -(s * (B:ℤ)) := by omega
      rw [hr, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at eb
      have := Nat.mul_le_mul_right B hp
      omega
    have hr : r = 0 := by simp_all only [zero_mul, add_zero]
    rw [ec] at hc
    have he := T.sound hu hr (T.lower hc)
    rw [add_comm] at hc
    rw [ex, he, ih hv hs (by omega) (T.lower hc), zero_mul, zero_add]

end Digits

def extend (T : Test R H) (X : R) (B : ℕ) : Test R (ℕ × H) where
  holds x a c := ∃ n, Digits T X B n x a c
  small c := c.1 < B ∧ T.small c.2
  lower := by
    rintro a b ⟨hb,hc⟩
    exact ⟨lt_of_le_of_lt (Nat.le_add_right _ b.1) hb, T.lower hc⟩
  zero := ⟨0, .zero⟩
  one := ⟨1, by simpa using! (Digits.mono (X := X) (B := B) (by decide : 0 < 1) (T := T) T.one)⟩
  add := by
    rintro x y a b c d ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, .add (hn.widen (le_max_left _ _)) (hm.widen (le_max_right _ _))⟩
  neg := by
    rintro x a c ⟨n, h⟩
    exact ⟨n, h.neg⟩
  mul := by
    rintro x y a b c d ⟨n, h⟩ ⟨m, k⟩
    exact ⟨n+m, h.mul k⟩
  sound := by
    rintro x a c ⟨n, h⟩ ha ⟨hb,hc⟩
    exact h.sound ha hb hc

lemma lift_digit {j : H} (B : ℕ) (h : T.holds x a j) :
    (extend T X B).holds x a (a.natAbs,j) :=
  ⟨1, by simpa using! (Digits.mono (X := X) (B := B) (by decide : 0 < 1) (T := T) h)⟩

lemma variable_digit (T : Test R H) (X : R) (B : ℕ) :
    (extend T X B).holds X B 1 :=
  ⟨2, by simpa using! (Digits.mono (X := X) (B := B) (by decide : 1 < 2) (T := T) T.one)⟩

end SubstitutionBound

/-! ## Integer pairs for complex coefficients -/

section SubstitutionGaussian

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

end SubstitutionGaussian

/-! ## Exact fractions with a fixed family of denominator factors -/

abbrev Slot := Fin 7
abbrev Exponents := Slot → ℕ
abbrev Factors (H : Type) := Slot → Number H

variable {R H : Type} [CommRing R] [CommSemiring H]

/-- Only the powers of the factors need to be carried along. The factors need
not be distinct or irreducible. -/
structure Basis (P : Plane R H) (L : Factors H) where
  val : Slot → R
  regular : ∀ i, IsUnit (val i)
  code : ∀ i, Matches P (val i) (L i)

structure Fraction (H : Type) where
  num : Number H
  den : Exponents

def factorCode (L : Factors H) (d : Exponents) : Number H :=
  let q := fun i => (L i).power (d i)
  q 0 * q 1 * q 2 * q 3 * q 4 * q 5 * q 6

def factor (u : Slot → R) (d : Exponents) : R := ∏ i, u i ^ d i

lemma factor_zero (u : Slot → R) : factor u 0 = 1 := by simp [factor]

lemma factor_add (u : Slot → R) (a b : Exponents) :
    factor u (a+b) = factor u a * factor u b := by
  simp [factor, pow_add, Finset.prod_mul_distrib]

lemma factor_sub (u : Slot → R) {a b : Exponents} (h : a ≤ b) :
    factor u a * factor u (b-a) = factor u b := by
  rw [← factor_add, show a+(b-a) = b from funext (fun i => Nat.add_sub_of_le (h i))]

namespace Fraction

def neg (a : Fraction H) : Fraction H := ⟨-a.num,a.den⟩

def mul (a b : Fraction H) : Fraction H := ⟨a.num*b.num,a.den+b.den⟩

def add (L : Factors H) (a b : Fraction H) : Fraction H :=
  let d := fun i => max (a.den i) (b.den i)
  ⟨a.num * factorCode L (d-a.den) + b.num * factorCode L (d-b.den), d⟩

end Fraction

variable {P : Plane R H} {L : Factors H} (B : Basis P L)

lemma Basis.factor_unit (d : Exponents) : IsUnit (factor B.val d) := by
  exact IsUnit.prod_iff.mpr fun i _ => (B.regular i).pow _

lemma Basis.factor_code (d : Exponents) : Matches P (factor B.val d) (factorCode L d) := by
  have h := fun i => (B.code i).pow (d i)
  have ht := ((((((h 0).mul (h 1)).mul (h 2)).mul (h 3)).mul (h 4)).mul (h 5)).mul (h 6)
  rw [show factor B.val d = B.val 0 ^ d 0 * B.val 1 ^ d 1 * B.val 2 ^ d 2 *
      B.val 3 ^ d 3 * B.val 4 ^ d 4 * B.val 5 ^ d 5 * B.val 6 ^ d 6 by
    simp [factor, Slot, Fin.prod_univ_succ, mul_assoc]]
  exact ht

def Encodes (x : R) (a : Fraction H) : Prop :=
  Matches P (x * factor B.val a.den) a.num

namespace Encodes
variable {B} {x y : R} {a b : Fraction H}

lemma num {n : Number H} (hx : Matches P x n) : Encodes B x ⟨n,0⟩ := by
  simpa [Encodes, factor_zero] using hx

lemma neg (hx : Encodes B x a) : Encodes B (-x) a.neg := by
  unfold Encodes Fraction.neg
  simp only [neg_mul]
  exact Matches.neg hx

lemma mul (hx : Encodes B x a) (hy : Encodes B y b) :
    Encodes B (x*y) (a.mul b) := by
  unfold Encodes Fraction.mul
  simp only [factor_add, mul_mul_mul_comm x y]
  exact Matches.mul hx hy

lemma scale (hx : Encodes B x a) {d : Exponents} (hd : a.den ≤ d) :
    Matches P (x * factor B.val d) (a.num * factorCode L (d-a.den)) := by
  have h := Matches.mul hx (B.factor_code (d-a.den))
  rwa [mul_assoc, factor_sub _ hd] at h

lemma add (hx : Encodes B x a) (hy : Encodes B y b) :
    Encodes B (x+y) (Fraction.add L a b) := by
  unfold Encodes Fraction.add
  dsimp only
  rw [add_mul]
  exact (hx.scale (fun _ => Nat.le_max_left _ _)).add
    (hy.scale (fun _ => Nat.le_max_right _ _))

lemma sound (hx : Encodes B x a) (hr : a.num.re = 0) (hi : a.num.im = 0)
    (hc : P.test.small a.num.size) : x = 0 :=
  (B.factor_unit _).mul_left_eq_zero.mp (Matches.sound hx hr hi hc)

end Encodes

end TruthMines.SubextremalKerrHorizonGluing.Substitution
