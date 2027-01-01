module

public import TruthMines.Results.SandglassCoupling.Signal

/-!
# Coupling two possibly different conditional laws

Multiply the product law by 1−U(x)U′(y). Centering preserves each
marginal, the absolute bounds ensure positivity and the expectation
of a product has an explicit rank-one correction.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass.Antithetic

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {Ω Γ Δ I A B : Type} [Fintype Ω]

namespace Signal

variable {p q : Law Ω} (s : Signal p) (t : Signal q)

def raw (z : Ω × Ω) := p.w z.1 * q.w z.2 * (1-s.u z.1*t.u z.2)

private theorem factorize (f g : Ω → ℝ) :
    (∑ z, s.raw t z * (f z.1 * g z.2)) =
      p.mean f * q.mean g - s.cross f * t.cross g := by
  simp only [raw,Fintype.sum_prod_type,Law.mean,cross,sum_mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring

theorem cross_const (d : ℝ) : s.cross (fun _ ↦ d) = 0 := by
  rw [cross,Law.rmul,s.zero,zero_mul]

def joint : Law (Ω × Ω) where
  w := s.raw t
  nonneg z := by
    have hh := mul_le_mul (s.bound z.1) (t.bound z.2) (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at hh
    exact mul_nonneg (mul_nonneg (p.nonneg _) (q.nonneg _))
      (sub_nonneg.mpr ((le_abs_self _).trans hh))
  total := by
    simpa only [one_mul,mul_one,cross_const,Law.const,mul_zero,sub_zero] using
      s.factorize t (fun _ ↦ 1) (fun _ ↦ 1)

theorem product (f g : Ω → ℝ) :
    (s.joint t).mean (fun z ↦ f z.1 * g z.2) =
      p.mean f * q.mean g - s.cross f * t.cross g := s.factorize t f g

theorem left (f : Ω → ℝ) :
    (s.joint t).mean (fun z ↦ f z.1) = p.mean f := by
  simpa only [mul_one,cross_const,Law.const,mul_zero,sub_zero] using
    s.product t f (fun _ ↦ 1)

theorem right (f : Ω → ℝ) :
    (s.joint t).mean (fun z ↦ f z.2) = q.mean f := by
  simpa only [one_mul,cross_const,Law.const,zero_mul,sub_zero] using
    s.product t (fun _ ↦ 1) f

def neutral (p : Law Ω) : Signal p where
  u _ := 0
  bound _ := by norm_num
  zero := p.const 0
  energy := by norm_num

end Signal

variable [Fintype Γ]

def mix (p : Law Ω) (q : Ω → Law Γ) : Law Γ where
  w b := p.mean (fun a ↦ (q a).w b)
  nonneg b := p.mean_nonneg fun a ↦ (q a).nonneg b
  total := by
    rw [← p.sum_mean]
    simp only [Law.total,Law.const]

theorem mix_mean (p : Law Ω) (q : Ω → Law Γ) (g : Γ → ℝ) :
    (mix p q).mean g = p.mean (fun a ↦ (q a).mean g) := by
  simp only [mix,Law.mean,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_assoc ..


end TruthMines.Sandglass.Antithetic
