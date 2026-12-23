module

public import TruthMines.BiquadraticDicksonK3.Normal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# The fibers of the branch-pair parametrization

The transformed X-coordinate has no translation, by the missing
fourth power of X. Its scale relative to Z is a sign. The fourth
and third powers of R then give the same scale for R and Z.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K : Type*} [Field K] [CharZero K]
  {b c B C a j k d e f g h : K}

theorem Transforms.first_scale (p : Transforms b c B C a 0 k d 0 0 g h)
    (hh : h ≠ 0) : a ^ 5 = h ∧ k = 0 ∧ a ^ 2 = g ^ 2 := by
  have hc := quintic_coeff (a := a^5-h) (b := 5*a^4*k)
    (c := 10*a^3*k^2 - 5*a^3*g^2 + 5*h) (d := 10*a^2*k^3 - 15*a^2*k*g^2)
    (e := 5*a*k^4 - 15*a*k^2*g^2 + 5*a*g^4 - 5*h)
    (f := quintic B C k 0 g - h*(2*b+c)) (by
      intro x
      have v := p x 0 1
      simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add] at v
      unfold quintic at v ⊢
      linear_combination v)
  have ha := sub_eq_zero.mp hc.1
  have ha' : a ≠ 0 := fun e => hh (by rw [← ha, e]; norm_num)
  have hk := (mul_eq_zero.mp hc.2.1).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ ha'))
  refine ⟨ha, hk, ?_⟩
  subst k
  apply mul_left_cancel₀ (mul_ne_zero (show (5 : K) ≠ 0 by norm_num) (pow_ne_zero 3 ha'))
  linear_combination hc.2.2.1 + 5*ha

theorem Transforms.second_scale (p : Transforms b c B C a 0 0 d 0 0 g h)
    (hd : d ≠ 0) (hg : g ≠ 0) (hB : B ≠ 0) :
    d = g ∧ B * g ^ 5 = h * b ∧ C * g ^ 5 = h * c := by
  have hc := quintic_coeff (a := 0) (b := B*d^4*g - h*b) (c := -8*B*d^3*g^2 + 8*h*b)
    (d := 20*B*d^2*g^3 - 20*h*b) (e := -16*B*d*g^4 + 16*h*b)
    (f := 2*B*g^5 + C*g^5 - h*(2*b+c)) (by
      intro r
      have v := p 0 r 1
      simp only [mul_one, mul_zero, zero_mul, zero_add] at v
      unfold quintic at v
      linear_combination v)
  have ed : d = g := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (show (8 : K) ≠ 0 by norm_num) hB) (pow_ne_zero 3 hd)) hg)
    linear_combination hc.2.2.1 + 8*hc.2.1
  subst d
  exact ⟨rfl, by linear_combination hc.2.1, by linear_combination hc.2.2.2.2.2 - 2*hc.2.1⟩

theorem rigid (hb : b ≠ 0) (hB : B ≠ 0)
    (p : Equivalent b c B C) : (B = b ∧ C = c) ∨ (B = -b ∧ C = -c) := by
  obtain ⟨a,j,k,d,e,f,g,h,hD,hd,hh,p⟩ := p
  obtain ⟨he,hj,hf⟩ := p.diagonal hb hD hh
  subst j e f
  obtain ⟨ha,hk,hg⟩ := p.first_scale hh
  subst k
  have hg' : g ≠ 0 := by
    intro eg
    have ea : a = 0 := by simpa [eg] using hg
    exact hh (by rw [← ha, ea]; norm_num)
  obtain ⟨-,h1,h2⟩ := p.second_scale hd hg' hB
  subst h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hg with rfl | rfl
  · left
    exact ⟨mul_right_cancel₀ (pow_ne_zero 5 hg') (by linear_combination h1),
      mul_right_cancel₀ (pow_ne_zero 5 hg') (by linear_combination h2)⟩
  · right
    exact ⟨mul_right_cancel₀ (pow_ne_zero 5 hg') (by linear_combination h1),
      mul_right_cancel₀ (pow_ne_zero 5 hg') (by linear_combination h2)⟩

theorem equivalent_iff (hb : b ≠ 0) (hB : B ≠ 0) :
    Equivalent b c B C ↔ (B = b ∧ C = c) ∨ (B = -b ∧ C = -c) := by
  refine ⟨rigid hb hB, ?_⟩
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact ⟨1,0,0,1,0,0,1,1,by norm_num,one_ne_zero,one_ne_zero,by
      intro x r z; simp⟩
  · refine ⟨-1,0,0,1,0,0,1,-1,by norm_num,one_ne_zero,by norm_num,?_⟩
    intro x r z
    unfold quintic
    simp
    ring


end TruthMines.BiquadraticDicksonK3
