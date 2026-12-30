module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Algebraic components of JointWindings.md. The kernel comparison here is
for finite arrays. All lattice-geometric and limiting claims are separate.
-/

namespace JointWindings

/-- Quantitative absence of a common fixed triple from the Gram determinant.
    The diagonal entries a,b,c are squared imaginary lengths. -/
public theorem gram {a b c u v w T : ℝ}
    (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (hc' : c ≤ 1)
    (hw : w^2 ≤ 1)
    (hT : T^2 = a*b*c + 2*u*v*w - a*v^2 - b*w^2 - c*u^2) :
    1 ≤ (1-a) + (1-b) + (1-c) + 2*(u^2+v^2+w^2) + T^2 := by
  have hab : a*b ≤ 1 := by
    calc
      a*b ≤ 1*b := mul_le_mul_of_nonneg_right ha' hb
      _ ≤ 1 := by linarith only [hb']
  have h₁ := sub_nonneg.mpr ha'
  have h₂ := sub_nonneg.mpr hb'
  have h₃ := sub_nonneg.mpr hc'
  have hD : a+b+c-2 ≤ a*b*c := by
    linarith only [mul_nonneg h₁ h₂,mul_nonneg (sub_nonneg.mpr hab) h₃]
  have hG : 0 ≤ u^2+v^2+w^2+2*u*v*w := by
    linarith only [sq_nonneg (u+v*w), sq_nonneg w,
      mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hw)]
  linarith only [hG,hD,hT,mul_nonneg h₁ (sq_nonneg v),
    mul_nonneg h₂ (sq_nonneg w),mul_nonneg h₃ (sq_nonneg u)]

/-- A weighted Cauchy term for one side of the kernel comparison. -/
public theorem cost {ι : Type*} (s : Finset ι) (a b d : ι → ℝ)
    {E Z v : ℝ} (hv : 0 ≤ v) (h : E*Z ≤ v^2)
    (ha : (∑ i ∈ s, (d i*a i)^2) ≤ E)
    (hb : (∑ i ∈ s, (b i)^2) ≤ Z) :
    (∑ i ∈ s, d i*a i*b i) ≤ v := by
  have h₀ : 0 ≤ ∑ i ∈ s, (d i*a i)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h₁ : 0 ≤ ∑ i ∈ s, (b i)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq := (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => d i*a i) b).trans
    ((mul_le_mul ha hb h₁ (h₀.trans ha)).trans h)
  by_contra! hn
  have hc := mul_pos (sub_pos.mpr hn) (show 0 < (∑ i ∈ s, d i*a i*b i) + v
    by linarith only [hv,hn])
  linarith only [hc,hsq]

/-- Compare the kernel overlap with a common event mass. The function
    e is half the indicator. Distances d,f cover its complement. -/
public theorem affinity {ι : Type*} (s : Finset ι) (a b e d f : ι → ℝ)
    {E Z v P t : ℝ} (hv : 0 ≤ v) (h : E*Z ≤ v^2) (ht : 0 ≤ t)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (he : ∀ i ∈ s, 0 ≤ e i)
    (hcover : ∀ i ∈ s, t ≤ 2*t*e i + d i + f i)
    (hmask : (∑ i ∈ s, e i*((a i)^2+(b i)^2)) ≤ P)
    (hda : (∑ i ∈ s, (d i*a i)^2) ≤ E)
    (hfb : (∑ i ∈ s, (f i*b i)^2) ≤ E)
    (hza : (∑ i ∈ s, (a i)^2) ≤ Z)
    (hzb : (∑ i ∈ s, (b i)^2) ≤ Z) :
    t*(∑ i ∈ s, a i*b i) ≤ t*P + 2*v := by
  calc
    _ ≤ t * (∑ i ∈ s, e i*((a i)^2+(b i)^2)) +
        (∑ i ∈ s, d i*a i*b i) + (∑ i ∈ s, f i*b i*a i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      have hc := mul_le_mul_of_nonneg_right (hcover i hi) (mul_nonneg (ha i hi) (hb i hi))
      have hu := mul_nonneg (mul_nonneg ht (he i hi)) (sq_nonneg (a i-b i))
      linarith only [hu,hc]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hmask ht, cost s a b d hv h hda hzb,
        cost s b a f hv h hfb hza]

/-- In the limiting commuting quadruple, let p0 be the all-central
    probability, and b,d the one-noncentral probabilities separated by
    whether that entry is traceless. -/
public theorem conditional_count {p0 b d A r q : ℝ}
    (hr : 12*r ≤ A) (hq : 2*q = 1-r)
    (hcond : (4*p0+b+d)/4 ≤ 4*p0+d)
    (hcount : 13*A ≤ 36 + 3*(b-12*p0-3*d)) : 5/13 ≤ q := by
  linarith only [hr,hq,hcond,hcount]

/-- Passing from the size of the stabilizer to single-bit occupation. -/
public theorem three_bits {p q c : ℝ}
    (h : 8*p ≤ c) (hc : c ≤ 4) (hu : 1-p ≤ 3*q) :
    p ≤ 1/2 ∧ 1/6 ≤ q := by
  constructor <;> linarith only [h,hc,hu]

end JointWindings
