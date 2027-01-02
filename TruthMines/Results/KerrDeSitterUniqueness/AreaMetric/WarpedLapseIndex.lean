module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.IndexTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # Warped index form and the logarithmic lapse

The weighted geodesic comparison cannot discard the warp
\(ρ''/ρ\) pointwise. Its exact integrated square, together with the
ordinary transverse index form, yields the scalar estimate used for
the lower and upper lapse bounds. -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

/-- The retained radial warp in the index form has a nonnegative
quadratic integral. This is the exact integration-by-parts identity
with the endpoint terms zero, not a pointwise curvature bound. -/
theorem warped_vertical_index_square {a b:ℝ}(ab:a≤b)
    {ρ ρ₁ ρ₂ φ φ₁:ℝ→ℝ}
    (pos:∀s∈Icc a b,0<ρ s)
    (dρ:∀s∈Icc a b,HasDerivAt ρ (ρ₁ s) s)
    (dρ₁:∀s∈Icc a b,HasDerivAt ρ₁ (ρ₂ s) s)
    (dφ:∀s∈Icc a b,HasDerivAt φ (φ₁ s) s)
    (cρ₂:ContinuousOn ρ₂ (Icc a b))(cφ₁:ContinuousOn φ₁ (Icc a b))
    (za:φ a=0)(zb:φ b=0):
    (∫s in a..b,φ₁ s^2+(ρ₂ s/ρ s)*φ s^2)=
      ∫s in a..b,(φ₁ s-ρ₁ s/ρ s*φ s)^2 := by
  let F:=fun s=>φ s^2*(ρ₁ s/ρ s)
  let G:=fun s=>2*φ s*φ₁ s*(ρ₁ s/ρ s)+φ s^2*((ρ₂ s*ρ s-ρ₁ s*ρ₁ s)/(ρ s)^2)
  have d(s:ℝ)(hs:s∈Icc a b):HasDerivAt F (G s) s:=by
    have H:=((dφ s hs).pow 2).mul ((dρ₁ s hs).div (dρ s hs) (pos s hs).ne')
    convert H using 1
    norm_num [G]
  have A:ContinuousOn ρ (Icc a b):=fun s hs=>(dρ s hs).continuousAt.continuousWithinAt
  have B:ContinuousOn ρ₁ (Icc a b):=fun s hs=>(dρ₁ s hs).continuousAt.continuousWithinAt
  have C:ContinuousOn φ (Icc a b):=fun s hs=>(dφ s hs).continuousAt.continuousWithinAt
  have u:ContinuousOn (fun s=>ρ₁ s/ρ s) (Icc a b):=B.div A (fun s hs=>(pos s hs).ne')
  have CG:ContinuousOn G (Icc a b):=
    (((C.const_mul 2).mul cφ₁).mul u).add
      ((C.pow 2).mul (((cρ₂.mul A).sub (B.mul B)).div (A.pow 2) (fun s hs=>pow_ne_zero _ (pos s hs).ne')))
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs=>d s (uIcc_of_le ab ▸ hs)) (CG.intervalIntegrable_of_Icc ab)
  have Z:∫s in a..b,G s=0:=by rw [I];simp [F,za,zb]
  have Csq:ContinuousOn (fun s=>(φ₁ s-ρ₁ s/ρ s*φ s)^2) (Icc a b):=(cφ₁.sub (u.mul C)).pow 2
  calc (∫s in a..b,φ₁ s^2+(ρ₂ s/ρ s)*φ s^2)=
      (∫s in a..b,(φ₁ s-ρ₁ s/ρ s*φ s)^2+G s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have nz:ρ s≠0:=(pos s (uIcc_of_le ab ▸ hs)).ne'
        dsimp [G]
        field_simp [nz]
        ring
     _ = (∫s in a..b,(φ₁ s-ρ₁ s/ρ s*φ s)^2) + (∫s in a..b,G s):=
        intervalIntegral.integral_add (Csq.intervalIntegrable_of_Icc ab) (CG.intervalIntegrable_of_Icc ab)
     _ = _ :=by rw [Z,add_zero]

/-- The horizontal Ricci identity, the actual minimizing geodesic
index inequality and the warp square imply the logarithmic lapse
bound, with exactly the same constant for the cosmological term. -/
theorem warped_lapse_index {a b:ℝ}(ab:a≤b)
    {ρ ρ₁ ρ₂ φ φ₁ K w₁ V:ℝ→ℝ}{Λ:ℝ}
    (pos:∀s∈Icc a b,0<ρ s)(vpos:∀s∈Icc a b,0<V s)
    (dρ:∀s∈Icc a b,HasDerivAt ρ (ρ₁ s) s)
    (dρ₁:∀s∈Icc a b,HasDerivAt ρ₁ (ρ₂ s) s)
    (dφ:∀s∈Icc a b,HasDerivAt φ (φ₁ s) s)
    (cρ₂:ContinuousOn ρ₂ (Icc a b))(cφ₁:ContinuousOn φ₁ (Icc a b))
    (cK:ContinuousOn K (Icc a b))(cw:ContinuousOn w₁ (Icc a b))(cV:ContinuousOn V (Icc a b))
    (za:φ a=0)(zb:φ b=0)
    (index:0≤∫s in a..b,φ₁ s^2-K s*φ s^2)
    (ricci:∀s∈Icc a b,2*w₁ s^2+2*Λ/(V s)^2≤K s-ρ₂ s/ρ s):
    (∫s in a..b,(w₁ s^2+Λ/(V s)^2)*φ s^2)≤∫s in a..b,φ₁ s^2 := by
  have vert:=warped_vertical_index_square ab pos dρ dρ₁ dφ cρ₂ cφ₁ za zb
  have hnonneg:0≤∫s in a..b,φ₁ s^2+(ρ₂ s/ρ s)*φ s^2:=by
    rw [vert]
    exact intervalIntegral.integral_nonneg ab (fun s _=>sq_nonneg _)
  have A:ContinuousOn ρ (Icc a b):=fun s hs=>(dρ s hs).continuousAt.continuousWithinAt
  have B:ContinuousOn φ (Icc a b):=fun s hs=>(dφ s hs).continuousAt.continuousWithinAt
  have I:IntervalIntegrable (fun s=>φ₁ s^2) volume a b:=(cφ₁.pow 2).intervalIntegrable_of_Icc ab
  have IK:IntervalIntegrable (fun s=>K s*φ s^2) volume a b:=(cK.mul (B.pow 2)).intervalIntegrable_of_Icc ab
  have IR:IntervalIntegrable (fun s=>(ρ₂ s/ρ s)*φ s^2) volume a b:=
    ((cρ₂.div A (fun s hs=>(pos s hs).ne')).mul (B.pow 2)).intervalIntegrable_of_Icc ab
  have IL:IntervalIntegrable (fun s=>(w₁ s^2+Λ/(V s)^2)*φ s^2) volume a b:=
    (((cw.pow 2).add (continuousOn_const.div (cV.pow 2) (fun s hs=>pow_ne_zero _ (vpos s hs).ne'))).mul (B.pow 2)).intervalIntegrable_of_Icc ab
  have L: (∫s in a..b,2*((w₁ s^2+Λ/(V s)^2)*φ s^2))≤
      ∫s in a..b,K s*φ s^2-(ρ₂ s/ρ s)*φ s^2 :=by
    apply intervalIntegral.integral_mono_on ab (IL.const_mul 2) (IK.sub IR)
    intro s hs
    have h:=mul_le_mul_of_nonneg_right (ricci s hs) (sq_nonneg (φ s))
    convert h using 1 <;> ring
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub IK IR] at L
  rw [intervalIntegral.integral_sub I IK] at index
  rw [intervalIntegral.integral_add I IR] at hnonneg
  linarith only [L,index,hnonneg]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
