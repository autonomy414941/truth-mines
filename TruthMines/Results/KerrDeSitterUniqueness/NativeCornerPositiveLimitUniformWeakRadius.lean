/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitUniformEdgeHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveWindowWeakEdgeData
import Mathlib.Tactic

/-! # The actual positive-window weak equations at a common radius

The radius of the original quotient proof is now explicit in both
weak radial reductions. The uniform signed derivative modulus of the
actual positive-window limit therefore gives one radius for the
genuine weak cylinders at every time and both collapsed edges.
No weak elliptic regularity is inferred by choosing that radius.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Both actual native weak radial equations admit a common radius
and coefficient Hölder constant, with the actual positive forcing
moments. All hypotheses are the data of the preceding actual limit. -/
theorem nativeCornerD0Normalized_positive_limit_uniform_radial_weak
    {Λ r0 δ B d Mmax dstar Dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(hDstar:0<Dstar)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hwin:∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
      dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))
    (v p σ:E₂→ℝ)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)))
        (fderiv ℝ v) atTop K)
    (hv1:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hzero:∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)
    (hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))
    (hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,Real.pi-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))
    {c C:ℝ}(hc:0<c)(hC:0≤C)
    (hsine:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))
    (hQ:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -cornerStaticPotential Λ Dstar σ z*v z)
    (hP:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ p z=cornerStaticDrift v p z-cornerStaticPotential Λ Dstar σ z/2)
    (hE:∀a b:ℝ,∀upper:Bool,a<b→
      let K:=cornerPackedRect a b (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4)
      let h:=cornerStaticRegularField v p upper
      IntegrableOn (fun z=>(h z)^2) K∧IntegrableOn (fun z=>‖planarGradient h z‖^2) K)
    (hQmom:∀k:ℝ,0<k→∀a b:ℝ,IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^k)
      (cornerPackedRect a b 0 (Real.pi/2))):
    ∃r>0,r≤Real.pi/8∧∃H:ℝ≥0,∀t0:ℝ,∀upper:Bool,
      let E:=staticEdgeOrbitChart t0 upper
      let h:=cornerStaticRegularField v p upper∘E
      let gp:=staticEdgeCoefficient v t0 upper
      let Qe:=cornerStaticPotential Λ Dstar σ∘E
      let Z3:=radialOpenCylinder r (-r) r
      let Z4:=radialOpenCylinder4 r (-r) r
      let A:=Icc (-r) r×ˢIcc (-r) r
      let u:=lift3 h
      let coeff:=lift3 gp
      let F3:=lift3 (fun w=>gp w*Qe w/2)
      let F4:=lift4 (fun w=>Qe w*gp w)
      (∀z∈Z3,4*c/Real.pi≤coeff z∧coeff z≤2*C)∧
      HolderOnWith H (1/3:ℝ≥0) coeff Z3∧IntegrableOn F3 Z3∧
      HasH1GradOn Z3 u (fun i=>partialDeriv i u)∧
      (scalarConductivityOperator coeff).IsWeakSolutionWithGradOn Z3 F3 u (fun i=>partialDeriv i u)∧
      (∀k:ℝ,0<k→IntegrableOn (fun z=>|F3 z|^k) Z3∧MemLp F3 (ENNReal.ofReal k) (volume.restrict Z3))∧
      ContinuousOn gp A∧(∀w∈A,4*c/Real.pi≤gp w∧gp w≤2*C)∧
      (∀w∈A,v (E w)=w.1*gp w)∧
      (∀k:ℝ,0<k→IntegrableOn (fun z=>|lift4 Qe z|^k) Z4)∧
      IntegrableOn F4 Z4∧HasH1GradOn Z4 (lift4 gp) (fun i=>partialDeriv i (lift4 gp))∧
      (scalarConductivityOperator (fun _:E₄=>1)).IsWeakSolutionWithGradOn Z4 F4 (lift4 gp)
        (fun i=>partialDeriv i (lift4 gp))∧
      (∀k:ℝ,0<k→IntegrableOn (fun z=>|F4 z|^k) Z4∧MemLp F4 (ENNReal.ofReal k) (volume.restrict Z4)):=by
  obtain ⟨ρ,hρ,_,H,HH⟩:=nativeCornerD0Normalized_positive_limit_uniform_edge_holder
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar left north S T t ht hclass hwin v hlim
  let r:=min (ρ/4) (Real.pi/8)
  have hr':0<r:=lt_min (by positivity) (by positivity)
  have hrπ:r≤Real.pi/8:=min_le_right _ _
  have hrπ':r≤Real.pi/4:=hrπ.trans (by linarith [Real.pi_pos])
  have hQ0(z:E₂):0≤cornerStaticPotential Λ Dstar σ z:=by unfold cornerStaticPotential;positivity
  have hQ1(a b:ℝ)(_hab:a<b):IntegrableOn (cornerStaticPotential Λ Dstar σ) (cornerPackedRect a b 0 (Real.pi/2)):=by
    simpa only [Real.rpow_one,abs_of_nonneg (hQ0 _)] using hQmom 1 one_pos a b
  refine ⟨r,hr',hrπ,H,?_⟩
  intro t0 upper E h gp Qe Z3 Z4 A u coeff F3 F4
  have hV:=(HH t0 upper).1
  have hH:=(HH t0 upper).2
  obtain ⟨hb,hhold,hF,hH1,hsol⟩:=
    cornerStatic_regular_radial_weak_at_radius v p σ hΛ hDstar hc hC hv1 hzero hodd₀ hodd₁ hsine
      hv hp hσ hpos hQ hP hE hQ1 t0 upper hρ hV hH
  have hF3mom:=cornerStatic_radial_force_moments v σ hc hC hr' hrπ' hσ.continuousOn
    (fun k hk a b _=>hQmom k hk a b) t0 upper hb hhold
  obtain ⟨hgC,hgB,hfact,hQ4,hF4,hH4,hsol4⟩:=
    cornerStatic_edge_density_radial_weak_at_radius hΛ hDstar v σ hv1 hv hσ hzero hodd₀ hodd₁ hc hC
      hsine hQ hQmom t0 upper hρ hV hH
  refine ⟨hb,hhold,hF,hH1,hsol,hF3mom,hgC,hgB,hfact,hQ4,hF4,hH4,hsol4,?_⟩
  intro k hk
  have hFI0:IntegrableOn F4 Z4:=hF4
  have hFm:AEStronglyMeasurable F4 (volume.restrict Z4):=hFI0.aestronglyMeasurable
  have hW:Continuous (fun x:ℝ=>|x|^k):=continuous_iff_continuousAt.mpr fun x=>
    (Real.continuousAt_rpow_const _ _ (Or.inr hk.le)).comp continuous_abs.continuousAt
  have hMF:IntegrableOn (fun z=>|F4 z|^k) Z4:=by
    apply ((hQ4 k hk).const_mul ((2*C)^k)).mono' (hW.comp_aestronglyMeasurable hFm)
    filter_upwards [ae_restrict_mem (μ:=volume) (radialOpenCylinder4_open _ _ _).measurableSet] with z hz
    have hz':‖radialProj4 z‖<r∧z 3∈Ioo (-r) r:=hz
    have hp':radialPoint4 z∈A:=
      ⟨⟨by change -r≤‖radialProj4 z‖;linarith [norm_nonneg (radialProj4 z)],hz'.1.le⟩,
        ⟨hz'.2.1.le,hz'.2.2.le⟩⟩
    have J:=hgB (radialPoint4 z) hp'
    have hgp0:0≤gp (radialPoint4 z):=(by positivity : 0≤4*c/Real.pi).trans J.1
    have hFA:|F4 z|≤(2*C)*|lift4 Qe z|:=by
      change |Qe (radialPoint4 z)*gp (radialPoint4 z)|≤(2*C)*|Qe (radialPoint4 z)|
      rw [abs_mul,abs_of_nonneg hgp0,mul_comm (2*C)]
      exact mul_le_mul_of_nonneg_left J.2 (abs_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    calc
      _≤((2*C)*|lift4 Qe z|)^k:=Real.rpow_le_rpow (abs_nonneg _) hFA hk.le
      _=(2*C)^k*|lift4 Qe z|^k:=Real.mul_rpow (by positivity) (abs_nonneg _)
  refine ⟨hMF,?_⟩
  apply (integrable_norm_rpow_iff hFm (by simp [hk]) ENNReal.ofReal_ne_top).mp
  simpa [IntegrableOn,Real.norm_eq_abs,ENNReal.toReal_ofReal hk.le] using hMF

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
