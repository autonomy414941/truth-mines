module

public import TruthMines.Results.SquarefreeBoxes.Direction
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.FieldTheory.Perfect

/-!
# Descending a Bézout identity in the fibre variable

We pass to the fraction field to take the gcd with the derivative. Clearing
denominators twice gives an integral certificate, without any restriction
on the content of the original polynomial.
-/

@[expose] public section

open Polynomial
open scoped nonZeroDivisors
noncomputable section
namespace SquarefreeBoxes

variable {R S : Type} [CommRing R] [CommRing S]

lemma transport_squarefree {A B : Type} [CommMonoid A] [CommMonoid B] (e : A ≃* B)
    {x : A} (h : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have hh := map_dvd e.symm hy
  rw [map_mul, e.symm_apply_apply] at hh
  simpa using (h _ hh).map e

lemma localized_squarefree [DecompositionMonoid R] [Nontrivial R] [IsDomain S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (hi : Function.Injective (algebraMap R S))
    {p : R} (hp : Squarefree p) : Squarefree (algebraMap R S p) := by
  refine IsRadical.squarefree ((map_ne_zero_iff _ hi).mpr hp.ne_zero) ?_
  intro n z hz
  obtain ⟨⟨x,a⟩,ha⟩ := IsLocalization.surj M z
  let f := algebraMap R S
  change z * f a = f x at ha
  have h : f p ∣ f x ^ n := by rw [← ha, mul_pow]; exact dvd_mul_of_dvd_left hz _
  obtain ⟨w, hw⟩ := h
  obtain ⟨⟨y,b⟩,hb⟩ := IsLocalization.surj M w
  change w * f b = f y at hb
  have hd : p ∣ x ^ n * (b : R) := by
    refine ⟨y, hi ?_⟩
    change f _ = f _
    rw [map_mul, map_mul, map_pow, hw, mul_assoc, hb]
  have hq : p ∣ x * (b : R) :=
    hp.isRadical (n+1) _ (hd.trans ⟨x * (b : R)^n, by rw [mul_pow, pow_succ, pow_succ]; ring⟩)
  have hh := map_dvd f hq
  rw [map_mul, ← ha] at hh
  exact (IsLocalization.map_units S a).dvd_mul_right.mp
    ((IsLocalization.map_units S b).dvd_mul_right.mp hh)

def Certificate (p : R[X]) : Prop :=
  ∃ d : R, d ≠ 0 ∧ ∃ a b : R[X], a * p + b * derivative p = C d

attribute [local instance] Polynomial.algebra

section
variable [Algebra R S] (M : Submonoid R) [IsLocalization M S]

lemma clear_polynomial (p : S[X]) :
    ∃ (a : R[X]) (s : M), p * C (algebraMap R S s) = a.map (algebraMap R S) := by
  let _ := Polynomial.isLocalization M S
  obtain ⟨⟨a,⟨_,s,hs,rfl⟩⟩,ha⟩ := IsLocalization.surj (M.map C) p
  refine ⟨a, ⟨s,hs⟩, ?_⟩
  change p * (C s).map (algebraMap R S) = a.map (algebraMap R S) at ha
  rwa [map_C] at ha

include M in
lemma descend_certificate [IsDomain S] (hi : Function.Injective (algebraMap R S))
    {p : R[X]} (hp : Certificate (p.map (algebraMap R S))) : Certificate p := by
  obtain ⟨d,hd,a,b,he⟩ := hp
  let f := algebraMap R S
  obtain ⟨⟨c,u⟩,hc⟩ := IsLocalization.surj M d
  change d * f u = f c at hc
  obtain ⟨a',v,ha⟩ := clear_polynomial M a
  obtain ⟨b',w,hb⟩ := clear_polynomial M b
  refine ⟨c * v * w, ?_, a' * C (w : R) * C (u : R), b' * C (v : R) * C (u : R), ?_⟩
  · have hn (r : M) : f r ≠ 0 := (IsLocalization.map_units S r).ne_zero
    apply (map_ne_zero_iff f hi).mp
    rw [map_mul, map_mul, ← hc]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (hn u)) (hn v)) (hn w)
  · apply Polynomial.map_injective _ hi
    rw [derivative_map] at he
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← ha, ← hb, map_mul]
    change a * C (f v) * C (f w) * C (f u) * p.map f +
      b * C (f w) * C (f v) * C (f u) * (derivative p).map f =
      C (f c) * C (f v) * C (f w)
    rw [← hc, map_mul, ← he]
    ring
end

lemma certificate_rational {τ : Type} {p : Polynomial (MvPolynomial τ ℚ)}
    (hp : Squarefree p) : Certificate p := by
  let A := MvPolynomial τ ℚ
  let K := FractionRing A
  have hi := IsFractionRing.injective A K
  refine descend_certificate A⁰ hi ?_
  let _ := Polynomial.isLocalization A⁰ K
  have h : Squarefree (p.map (algebraMap A K)) :=
    localized_squarefree (S := Polynomial K) (A⁰.map C) (Polynomial.map_injective _ hi) hp
  obtain ⟨a,b,he⟩ := PerfectField.separable_iff_squarefree.mpr h
  exact ⟨1,one_ne_zero,a,b,by rw [map_one]; exact he⟩

attribute [local instance] MvPolynomial.algebraMvPolynomial in
lemma certificate_integral {τ : Type} {p : Poly τ}
    (hp : Squarefree (p.map (MvPolynomial.map (Int.castRingHom ℚ)))) : Certificate p := by
  have hi : Function.Injective (algebraMap (MvPolynomial τ ℤ) (MvPolynomial τ ℚ)) :=
    MvPolynomial.map_injective _ (IsFractionRing.injective ℤ ℚ)
  exact descend_certificate (ℤ⁰.map MvPolynomial.C) hi (certificate_rational hp)

end SquarefreeBoxes
