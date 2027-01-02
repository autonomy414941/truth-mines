/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEdgeDensityQuotient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0SignedLocalHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0SignedLocalHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSemilinearInitial
import Mathlib.Tactic

/-! # Actual initial density coefficients on both static edges

The stipulated signed C¹ density of the actual limit is recentered at
either edge by the native affine isometry. The previously verified
normal quotient applies on a small signed rectangle; oddness makes
its coefficient even, and the true sine bounds control it on the
whole signed rectangle. This does not establish any edge PDE or
higher edge regularity.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The same actual signed quotient at the radius selected explicitly
by the input derivative modulus. This exposes the radius used by the
proof, so a common input modulus gives a common quotient modulus. -/
theorem cornerStatic_edge_density_quotient_at_radius (v:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hzero:∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)
    (hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))
    (hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,Real.pi-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))
    {c C:ℝ}(hc:0<c)(hC:0≤C)
    (hsine:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧
      v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))
    (t0:ℝ)(upper:Bool){ρ:ℝ}(hρ:0<ρ)
    (hρV:closedBall (microscopicEuclidean (t0,cornerNormalOffset upper)) ρ⊆
      nativeCornerStrip (-(Real.pi/2)) Real.pi)
    {H:ℝ≥0}(hH:HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ v)
      (closedBall (microscopicEuclidean (t0,cornerNormalOffset upper)) ρ)):
      let r:=min (ρ/4) (Real.pi/8)
      let K:=cornerPackedRect (-r) r (-r) r
      let f:=fun z:E₂=>v (microscopicEuclidean (t0+z 0,if upper then Real.pi/2-z 1 else z 1))
      let g:=edgeDensityQuotient f
      ContDiffOn ℝ 1 f K∧
      (∀z∈K,f z=z 1*g z)∧(∀z∈K,z 1=0→g z=partialDeriv 1 f z)∧
      HolderOnWith H (1/3:ℝ≥0) g K∧ContinuousOn g K∧
      (∀s∈Icc (-r) r,∀d∈Icc (-r) r,
        g (microscopicEuclidean (s,-d))=g (microscopicEuclidean (s,d)))∧
      (∀z∈K,4*c/Real.pi≤g z∧g z≤2*C):=by
  let V:=nativeCornerStrip (-(Real.pi/2)) Real.pi
  let b:=cornerNormalOffset upper
  let o:=microscopicEuclidean (t0,b)
  let φ:=polarAffine t0 b upper
  let P:=polarAffineLinear upper
  let r:=min (ρ/4) (Real.pi/8)
  have hr:0<r:=lt_min (by positivity) (by positivity)
  have hrπ:r≤Real.pi/4:=(min_le_right _ _).trans (by linarith [Real.pi_pos])
  let K:=cornerPackedRect (-r) r (-r) r
  let f:=fun z:E₂=>v (microscopicEuclidean (t0+z 0,if upper then Real.pi/2-z 1 else z 1))
  let Ω:=φ ⁻¹' V
  have φeq(z:E₂):φ z=microscopicEuclidean (t0+z 0,if upper then Real.pi/2-z 1 else z 1):=by
    have Hφ:=polarAffine_coords t0 b upper z
    ext i
    fin_cases i
    · exact Hφ.1
    · change (φ z) 1=(if upper then Real.pi/2-z 1 else z 1)
      rw [Hφ.2]
      cases upper <;> simp [b,cornerNormalOffset,sub_eq_add_neg]
  have fEq:f=v∘φ:=funext fun z=>by simp only [f,Function.comp_apply,φeq]
  have hPN(z:E₂):‖P z‖=‖z‖:=by
    cases upper
    · simp [P,polarAffineLinear]
    · exact polarAffineLinear_reflection_norm z
  have hPd:‖P‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    rw [one_mul,hPN]
  have hdist(x y:E₂):dist (φ x) (φ y)=dist x y:=by
    rw [dist_eq_norm,dist_eq_norm]
    change ‖(o+P x)-(o+P y)‖=_
    rw [show (o+P x)-(o+P y)=P x-P y by abel,←map_sub,hPN]
  have hKball:∀z∈K,φ z∈closedBall o ρ:=by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    change ‖(o+P z)-o‖≤ρ
    rw [add_sub_cancel_left,hPN]
    have hn:‖z‖≤|z 0|+|z 1|:=by
      have E:microscopicEuclidean (z 0,z 1)=z:=microscopicEuclidean_leftInv z
      rw [←E]
      exact microscopicEuclidean_norm_le _
    exact hn.trans (by
      have h0:=abs_le.mpr hz.1
      have h1:=abs_le.mpr hz.2
      have hrρ:r≤ρ/4:=min_le_left _ _
      linarith)
  have hsub:K⊆Ω:=fun z hz=>hρV (hKball z hz)
  have hΩ:IsOpen Ω:=(nativeCornerStrip_open _ _).preimage (polarAffine_smooth t0 b upper).continuous
  have hf:ContDiffOn ℝ 1 f Ω:=by
    rw [fEq]
    exact hv.comp ((polarAffine_smooth t0 b upper).of_le (by simp)).contDiffOn
      (fun z hz=>hz)
  have hfD(z:E₂)(hz:z∈K):fderiv ℝ f z=(fderiv ℝ v (φ z)).comp P:=by
    rw [fEq]
    exact (((hv.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (hsub hz))).differentiableAt (by norm_num)).hasFDerivAt.comp
      z (polarAffine_deriv t0 b upper z)).fderiv
  have hfH:HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ f) K:=by
    apply holder_from_dist
    intro x hx y hy
    have J:=hH.dist_le (hKball x hx) (hKball y hy)
    rw [hdist,dist_eq_norm] at J
    rw [dist_eq_norm,hfD x hx,hfD y hy,
      show ((fderiv ℝ v (φ x)).comp P)-((fderiv ℝ v (φ y)).comp P)=
        (fderiv ℝ v (φ x)-fderiv ℝ v (φ y)).comp P by ext w;rfl]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hPd).trans J)
  have fzero(s:ℝ)(_hs:s∈Icc (-r) r):f (microscopicEuclidean (s,0))=0:=by
    change v (microscopicEuclidean (t0+s,if upper then Real.pi/2-0 else 0))=0
    cases upper
    · simpa using (hzero (t0+s)).1
    · simpa using (hzero (t0+s)).2
  obtain ⟨hfac,haxis,hg,hgc⟩:=edgeDensityQuotient_factor_holder hΩ hf hsub fzero hfH
  let g:=edgeDensityQuotient f
  have fodd(s d:ℝ)(hs:s∈Icc (-r) r)(hd:d∈Icc (-r) r):
      f (microscopicEuclidean (s,-d))= -f (microscopicEuclidean (s,d)):=by
    have hnd:-d∈Icc (-r) r:=⟨by linarith [hd.2],by linarith [hd.1]⟩
    have h₁:=hsub (show microscopicEuclidean (s,d)∈K from ⟨hs,hd⟩)
    have h₂:=hsub (show microscopicEuclidean (s,-d)∈K from ⟨hs,hnd⟩)
    change φ (microscopicEuclidean (s,d))∈V at h₁
    change φ (microscopicEuclidean (s,-d))∈V at h₂
    rw [φeq] at h₁ h₂
    change microscopicEuclidean (t0+s,if upper then Real.pi/2-d else d)∈V at h₁
    change microscopicEuclidean (t0+s,if upper then Real.pi/2-(-d) else -d)∈V at h₂
    change v (microscopicEuclidean (t0+s,if upper then Real.pi/2-(-d) else -d))=
      -v (microscopicEuclidean (t0+s,if upper then Real.pi/2-d else d))
    cases upper
    · exact hodd₀ (t0+s) d h₁ h₂
    · simp only [ite_true] at h₁ h₂ ⊢
      rw [show Real.pi/2-(-d)=Real.pi-(Real.pi/2-d) by ring] at h₂ ⊢
      exact hodd₁ (t0+s) (Real.pi/2-d) h₁ h₂
  have geven(s:ℝ)(hs:s∈Icc (-r) r)(d:ℝ)(hd:d∈Icc (-r) r):
      g (microscopicEuclidean (s,-d))=g (microscopicEuclidean (s,d)):=by
    by_cases h:d=0
    · simp [h]
    · have hnd:-d∈Icc (-r) r:=⟨by linarith [hd.2],by linarith [hd.1]⟩
      have h₁:=hfac (microscopicEuclidean (s,d)) (show microscopicEuclidean (s,d)∈K from ⟨hs,hd⟩)
      have h₂:=hfac (microscopicEuclidean (s,-d)) (show microscopicEuclidean (s,-d)∈K from ⟨hs,hnd⟩)
      change f (microscopicEuclidean (s,d))=d*g (microscopicEuclidean (s,d)) at h₁
      change f (microscopicEuclidean (s,-d))=(-d)*g (microscopicEuclidean (s,-d)) at h₂
      rw [fodd s d hs hd,h₁] at h₂
      apply mul_left_cancel₀ (a:=-d) (neg_ne_zero.mpr h)
      linarith
  have fsine(z:E₂)(hz:z∈K)(hd:0≤z 1):
      c*Real.sin (2*z 1)≤f z∧f z≤C*Real.sin (2*z 1):=by
    have hdz:z 1≤Real.pi/4:=hz.2.2.trans hrπ
    change c*Real.sin (2*z 1)≤v (microscopicEuclidean
      (t0+z 0,if upper then Real.pi/2-z 1 else z 1))∧
      v (microscopicEuclidean (t0+z 0,if upper then Real.pi/2-z 1 else z 1))≤C*Real.sin (2*z 1)
    cases upper
    · exact hsine (t0+z 0) (z 1) ⟨hd,by linarith [Real.pi_pos]⟩
    · simp only [ite_true]
      have J:=hsine (t0+z 0) (Real.pi/2-z 1) ⟨by linarith [Real.pi_pos],by linarith⟩
      rw [show 2*(Real.pi/2-z 1)=Real.pi-2*z 1 by ring,Real.sin_pi_sub] at J
      exact J
  have gpos:=edgeDensityQuotient_sine_bounds hΩ hf hr hrπ hsub fzero hfH hc hC fsine
  refine ⟨hf.mono hsub,hfac,haxis,hg,hgc,geven,?_⟩
  intro z hz
  by_cases hd:0≤z 1
  · exact gpos z hz hd
  · have hnd:-z 1∈Icc (-r) r:=⟨by linarith [hz.2.2],by linarith [hz.2.1]⟩
    have J:=gpos (microscopicEuclidean (z 0,-z 1))
      (show microscopicEuclidean (z 0,-z 1)∈K from ⟨hz.1,hnd⟩) (by exact (neg_nonneg.mpr (le_of_not_ge hd)))
    have E:=geven (z 0) hz.1 (z 1) hz.2
    change 4*c/Real.pi≤g (microscopicEuclidean (z 0,-z 1))∧
      g (microscopicEuclidean (z 0,-z 1))≤2*C at J
    have ez:microscopicEuclidean (z 0,z 1)=z:=microscopicEuclidean_leftInv z
    rw [E,ez] at J
    exact J

/-- The actual signed density at either edge has an even, positive
Hölder normal coefficient on a small signed rectangle. All C¹,
Holder, edge-zero, oddness and global sine-comparison data are the
literal hypotheses of the preceding positive-window limit. -/
theorem cornerStatic_edge_density_quotient (v:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hHolder:∀c∈nativeCornerStrip (-(Real.pi/2)) Real.pi,
      ∃r>0,closedBall c r⊆nativeCornerStrip (-(Real.pi/2)) Real.pi∧∃H:ℝ≥0,
        HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ v) (closedBall c r))
    (hzero:∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)
    (hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))
    (hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,Real.pi-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))
    {c C:ℝ}(hc:0<c)(hC:0≤C)
    (hsine:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧
      v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))
    (t0:ℝ)(upper:Bool):
    ∃r>0,r≤Real.pi/4∧∃H:ℝ≥0,
      let K:=cornerPackedRect (-r) r (-r) r
      let f:=fun z:E₂=>v (microscopicEuclidean (t0+z 0,if upper then Real.pi/2-z 1 else z 1))
      let g:=edgeDensityQuotient f
      ContDiffOn ℝ 1 f K∧
      (∀z∈K,f z=z 1*g z)∧(∀z∈K,z 1=0→g z=partialDeriv 1 f z)∧
      HolderOnWith H (1/3:ℝ≥0) g K∧ContinuousOn g K∧
      (∀s∈Icc (-r) r,∀d∈Icc (-r) r,
        g (microscopicEuclidean (s,-d))=g (microscopicEuclidean (s,d)))∧
      (∀z∈K,4*c/Real.pi≤g z∧g z≤2*C):=by
  let o:=microscopicEuclidean (t0,cornerNormalOffset upper)
  have ho:o∈nativeCornerStrip (-(Real.pi/2)) Real.pi:=by
    change -(Real.pi/2)<cornerNormalOffset upper∧cornerNormalOffset upper<Real.pi
    cases upper <;> simp [cornerNormalOffset] <;> linarith [Real.pi_pos]
  obtain ⟨ρ,hρ,hρV,H,hH⟩:=hHolder o ho
  refine ⟨min (ρ/4) (Real.pi/8),lt_min (by positivity) (by positivity),
    (min_le_right _ _).trans (by linarith [Real.pi_pos]),H,?_⟩
  exact cornerStatic_edge_density_quotient_at_radius v hv hzero hodd₀ hodd₁ hc hC hsine
    t0 upper hρ hρV hH

/-- A common signed derivative modulus gives one quotient radius and
one Hölder constant for every time and both true edges. -/
theorem cornerStatic_edge_density_quotient_uniform (v:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hHolder:∃ρ>0,ρ≤Real.pi/8∧∃H:ℝ≥0,∀t0:ℝ,∀upper:Bool,
      let o:=microscopicEuclidean (t0,cornerNormalOffset upper)
      closedBall o ρ⊆nativeCornerStrip (-(Real.pi/2)) Real.pi∧
        HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ v) (closedBall o ρ))
    (hzero:∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)
    (hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))
    (hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,Real.pi-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))
    {c C:ℝ}(hc:0<c)(hC:0≤C)
    (hsine:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧
      v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))
    :
    ∃r>0,r≤Real.pi/8∧∃H:ℝ≥0,∀t0:ℝ,∀upper:Bool,
      let K:=cornerPackedRect (-r) r (-r) r
      let f:=fun z:E₂=>v (microscopicEuclidean (t0+z 0,if upper then Real.pi/2-z 1 else z 1))
      let g:=edgeDensityQuotient f
      ContDiffOn ℝ 1 f K∧
      (∀z∈K,f z=z 1*g z)∧(∀z∈K,z 1=0→g z=partialDeriv 1 f z)∧
      HolderOnWith H (1/3:ℝ≥0) g K∧ContinuousOn g K∧
      (∀s∈Icc (-r) r,∀d∈Icc (-r) r,
        g (microscopicEuclidean (s,-d))=g (microscopicEuclidean (s,d)))∧
      (∀z∈K,4*c/Real.pi≤g z∧g z≤2*C):=by
  obtain ⟨ρ,hρ,_,H,HH⟩:=hHolder
  refine ⟨min (ρ/4) (Real.pi/8),lt_min (by positivity) (by positivity),min_le_right _ _,H,?_⟩
  intro t0 upper
  exact cornerStatic_edge_density_quotient_at_radius v hv hzero hodd₀ hodd₁ hc hC hsine
    t0 upper hρ (HH t0 upper).1 (HH t0 upper).2

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
