module

public import TruthMines.Results.PowerMoment.Volume
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Factorization.Basic

/-! # Two residue lines for each prime dividing the discriminant exactly once -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

lemma two_lines {L : Type} [Field L] (a b : L) (ha : a ≠ 0) :
    ∃ (f : L → L → Bool) (t : Bool → L),
      ∀ x y, a*x^2 = b*y^2 → x = t (f x y) * y := by
  by_cases h : ∃ z, a*z^2 = b
  · obtain ⟨z,rfl⟩ := h
    refine ⟨fun x y => decide (x = z*y),fun s => if s then z else -z,?_⟩
    intro x y he
    rw [mul_assoc,← mul_pow] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ ha he) with h|h
    · simp [h]
    · by_cases hg : x = z*y
      · simp [hg]
      · simp [neg_mul,h]
  · refine ⟨fun _ _ => false,fun _ => 0,?_⟩
    intro x y he
    by_cases hy : y = 0
    · simpa [ha,hy] using he
    · exact (h ⟨x/y,by rw [div_pow,← mul_div_assoc,he,mul_div_cancel_right₀ _ (by positivity)]⟩).elim

variable {a b c p : ℕ}

lemma in_field (p : ℕ) {x : Triple} (h : Conic a b c x) :
    (a : ZMod p)*x 0^2 + (b : ZMod p)*x 1^2 = (c : ZMod p)*x 2^2 := by
  have he := congrArg (Nat.cast : ℕ → ZMod p) h
  push_cast at he
  exact he

lemma at_prime [Fact p.Prime] (hp : p ∣ a*b*c) (hh : ¬ p^2 ∣ a*b*c) :
    ∃ f : Triple → Bool, ∀ x y z, Conic a b c x → Conic a b c y → Conic a b c z →
      f x = f y → f x = f z → (p:ℤ) ∣ vol x y z := by
  have hpr : p.Prime := Fact.out
  rcases (hpr.dvd_mul.mp hp) with h|h
  · rcases (hpr.dvd_mul.mp h) with h|h
    · have h₀ : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
      have h₁ : (b : ZMod p) ≠ 0 := fun hb => hh (by
        rw [sq]; exact dvd_mul_of_dvd_left
          (mul_dvd_mul h ((ZMod.natCast_eq_zero_iff _ _).mp hb)) _)
      obtain ⟨f,t,ht⟩ := two_lines _ (c : ZMod p) h₁
      let g (x : Triple) := f (x 1) (x 2)
      have e (x) (hx : Conic a b c x) : (x 1:ZMod p) = t (g x) * x 2 :=
        ht _ _ (by simpa only [h₀,zero_mul,zero_add] using in_field p hx)
      refine ⟨g,fun x y z a b c u v => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
      unfold vol
      push_cast
      rw [e x a,e y b,e z c,← u,← v]
      ring
    · have h₀ : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
      have h₁ : (a : ZMod p) ≠ 0 := fun ha => hh (by
        rw [sq]; exact dvd_mul_of_dvd_left
          (mul_dvd_mul ((ZMod.natCast_eq_zero_iff _ _).mp ha) h) _)
      obtain ⟨f,t,ht⟩ := two_lines _ (c : ZMod p) h₁
      let g (x : Triple) := f (x 0) (x 2)
      have e (x) (hx : Conic a b c x) : (x 0:ZMod p) = t (g x) * x 2 :=
        ht _ _ (by simpa only [h₀,zero_mul,add_zero] using in_field p hx)
      refine ⟨g,fun x y z a b c u v => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
      unfold vol
      push_cast
      rw [e x a,e y b,e z c,← u,← v]
      ring
  · have h₀ : (c : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    have h₁ : (a : ZMod p) ≠ 0 := fun ha => hh (by
      rw [sq]; exact mul_dvd_mul (dvd_mul_of_dvd_left
        ((ZMod.natCast_eq_zero_iff _ _).mp ha) _) h)
    obtain ⟨f,t,ht⟩ := two_lines _ (-(b : ZMod p)) h₁
    let g (x : Triple) := f (x 0) (x 1)
    have e (x) (hx : Conic a b c x) : (x 0:ZMod p) = t (g x) * x 1 :=
      ht _ _ (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left (by simpa only [h₀,zero_mul] using in_field p hx))
    refine ⟨g,fun x y z a b c u v => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    unfold vol
    push_cast
    rw [e x a,e y b,e z c,← u,← v]
    ring

end PowerMoment
