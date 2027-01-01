/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticUniformRadialMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLocalWeakPoissonHolder
import Mathlib.Tactic

/-! # The actual four-dimensional static density has local C¹,α regularity

The genuine constant-conductivity weak equation converts to the
distributional Poisson equation by using the partial derivatives of
compact tests in the native weak-gradient identities. The actual
continuous radial quotient agrees pointwise with the C¹ representative
on a smaller ball. The exponent four fifths comes from the genuine
twentieth moment of the source. The radii are uniform in time; this
chapter does not yet claim uniform derivative bounds.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticRegularity.DivergenceEllipticOp
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- The native constant-conductivity sign is the negative Laplacian.
Here the original weak gradient, rather than an a priori classical
derivative, gives the genuine distributional Poisson identity. -/
theorem scalar_one_weak_poisson {n:ℕ}{U:Set (Euclidean n)}
    {u F:Euclidean n→ℝ}{gu:Fin n→Euclidean n→ℝ}
    (hsol:(scalarConductivityOperator (fun _:Euclidean n=>1)).IsWeakSolutionWithGradOn U F u gu):
    ∀φ:Euclidean n→ℝ,IsSmoothTestOn U φ→
      (∫z,u z*Δ φ z)=∫z,(-F z)*φ z:=by
  intro φ hφ
  have hGrad:=hsol.1
  have hweak:=(hsol.2 φ hφ).2.2
  have hbil(z:Euclidean n):
      (scalarConductivityOperator (fun _:Euclidean n=>1)).bilinearIntegrand u gu φ (fun i=>partialDeriv i φ) z=
        ∑i:Fin n,gu i z*partialDeriv i φ z:=by
    unfold scalarConductivityOperator DivergenceEllipticOp.bilinearIntegrand
    simp [ite_mul]
  have HE:(∫z in U,∑i:Fin n,gu i z*partialDeriv i φ z)=∫z in U,F z*φ z:=by
    simpa only [DivergenceEllipticOp.bilinearFormOn,hbil] using hweak
  have hi(i:Fin n):IntegrableOn (fun z=>u z*partialDeriv i (partialDeriv i φ) z) U:=
    hGrad.1.integrable_mul ((hφ.partialDeriv_test i).memLp_partialDeriv_restrict i 2)
  have hj(i:Fin n):IntegrableOn (fun z=>gu i z*partialDeriv i φ z) U:=
    (hGrad.2 i).1.integrable_mul (hφ.memLp_partialDeriv_restrict i 2)
  rw [←(euclidean_laplacian_test hφ).integral_restrict_eq u,
    ←hφ.integral_restrict_eq (fun z=>-F z)]
  simp_rw [euclidean_laplacian_eq_sum hφ.1,Finset.mul_sum,neg_mul]
  rw [integral_finsetSum _ (fun i _=>hi i),integral_neg]
  rw [integral_finsetSum _ (fun i _=>hj i)] at HE
  rw [←HE,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (hGrad.2 i).2.2.2 (partialDeriv i φ) (hφ.partialDeriv_test i)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem density_ball_in_cylinder {r:ℝ}(hr:0<r):
    ball (0:E₄) (r/2)⊆radialOpenCylinder4 r (-r) r:=by
  intro z hz
  have h:‖z‖<r/2:=by simpa only [mem_ball,dist_zero_right] using hz
  have hP:‖radialProj4 z‖≤‖z‖:=by
    nlinarith [radialSplit4_norm_sq z,norm_nonneg (radialProj4 z),norm_nonneg z,sq_nonneg (z 3)]
  have hT:|z 3|≤‖z‖:=by
    nlinarith [radialSplit4_norm_sq z,norm_nonneg z,sq_nonneg ‖radialProj4 z‖,abs_nonneg (z 3),sq_abs (z 3)]
  change ‖radialProj4 z‖<r∧z 3∈Ioo (-r) r
  exact ⟨by linarith,⟨by linarith [(abs_le.mp (hT.trans h.le)).1],by linarith [(abs_le.mp (hT.trans h.le)).2]⟩⟩

/-- The genuine continuous radial density quotient is C¹ on a fixed
smaller ball, and its actual Fréchet derivative has exponent 4/5 on
a further closed ball. The Hölder constant may depend on the solution. -/
theorem staticDensity_lift4_C1_holder_at_radius {r:ℝ}(hr:0<r)
    (g:OrbitPlane→ℝ)(F:E₄→ℝ)
    (hg:ContinuousOn g (Icc (-r) r×ˢIcc (-r) r))
    (hF:IntegrableOn F (radialOpenCylinder4 r (-r) r))
    (hF20:MemLp F (ENNReal.ofReal 20) (volume.restrict (radialOpenCylinder4 r (-r) r)))
    (hsol:(scalarConductivityOperator (fun _:E₄=>1)).IsWeakSolutionWithGradOn
      (radialOpenCylinder4 r (-r) r) F (lift4 g) (fun i=>partialDeriv i (lift4 g))):
    ContDiffOn ℝ 1 (lift4 g) (ball (0:E₄) (r/8))∧
      ∃K:ℝ≥0,HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ (lift4 g)) (closedBall (0:E₄) (r/16)):=by
  let R:=r/8
  let Z:=radialOpenCylinder4 r (-r) r
  let u:=lift4 g
  let U:=ball (0:E₄) (4*R)
  have hR:0<R:=by dsimp [R];positivity
  have hUZ:U⊆Z:=by
    have h:=density_ball_in_cylinder hr
    change ball (0:E₄) (4*(r/8))⊆radialOpenCylinder4 r (-r) r
    rwa [show 4*(r/8)=r/2 by ring]
  have hmap:MapsTo radialPoint4 Z (Icc (-r) r×ˢIcc (-r) r):=by
    intro z hz
    change ‖radialProj4 z‖<r∧z 3∈Ioo (-r) r at hz
    exact ⟨⟨by change -r≤‖radialProj4 z‖;linarith [norm_nonneg (radialProj4 z)],hz.1.le⟩,
      ⟨hz.2.1.le,hz.2.2.le⟩⟩
  have huC:ContinuousOn u Z:=hg.comp radialPoint4_continuous.continuousOn hmap
  have huI:IntegrableOn u U:=by
    have :IsFiniteMeasure (volume.restrict U):=isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact (hsol.1.1.mono_measure (Measure.restrict_mono hUZ le_rfl)).integrable (by norm_num)
  have hF1:IntegrableOn (fun z=>-F z) U:=(hF.mono_set hUZ).neg
  have hF2:MemLp (fun z=>-F z) (ENNReal.ofReal 20) (volume.restrict U):=
    (hF20.mono_measure (Measure.restrict_mono hUZ le_rfl)).neg
  have hw:∀φ,IsSmoothTestOn U φ→(∫z,u z*Δ φ z)=∫z,(-F z)*φ z:=by
    intro φ hφ
    exact scalar_one_weak_poisson hsol φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans hUZ⟩
  have hpq:(20:ℝ).HolderConjugate (20/19:ℝ):=Real.holderConjugate_iff.mpr (by norm_num)
  obtain ⟨w,hwc,hwAE,K,hKH⟩:=weak_poisson_local_C1_holder_representative
    (n:=4) (by norm_num) (by norm_num : (4:ℝ)<20) hpq hR (0:E₄) u (fun z=>-F z) huI hF1 hF2 hw
  have hBZ:ball (0:E₄) R⊆Z:=(ball_subset_ball (by linarith)).trans hUZ
  have he:EqOn u w (ball (0:E₄) R):=
    Measure.eqOn_open_of_ae_eq hwAE isOpen_ball (huC.mono hBZ) hwc.continuous.continuousOn
  refine ⟨hwc.contDiffOn.congr he,K,?_⟩
  have Hexp:Real.toNNReal (1-(4:ℝ)/20)=(4/5:ℝ≥0):=by
    ext;norm_num
  change HolderOnWith K (Real.toNNReal (1-(4:ℝ)/20)) (fderiv ℝ w) (closedBall (0:E₄) R) at hKH
  rw [Hexp] at hKH
  have hs:closedBall (0:E₄) (r/16)⊆ball (0:E₄) R:=closedBall_subset_ball (by dsimp [R];linarith)
  have hD(z:E₄)(hz:z∈closedBall (0:E₄) (r/16)):fderiv ℝ u z=fderiv ℝ w z:=
    (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hs hz))).fderiv_eq
  intro x hx y hy
  rw [hD x hx,hD y hy]
  exact hKH x (ball_subset_closedBall (hs hx)) y (ball_subset_closedBall (hs hy))

/-- Actual positive-window density regularity at one common radius
before all time centers and both edges. The Hölder constants themselves
are not yet asserted to be uniform. -/
theorem nativeCornerD0Normalized_positive_limit_density_radial_C1_holder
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
    ∃r>0,r≤Real.pi/8∧∀t0:ℝ,∀upper:Bool,
      let gp:=staticEdgeCoefficient v t0 upper
      let u4:=lift4 gp
      ContDiffOn ℝ 1 u4 (ball (0:E₄) (r/8))∧
        ∃K:ℝ≥0,HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ u4) (closedBall (0:E₄) (r/16)):=by
  obtain ⟨r,hr',hrπ,H,HH⟩:=nativeCornerD0Normalized_positive_limit_uniform_radial_weak
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
    v p σ hlim hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE hQmom
  refine ⟨r,hr',hrπ,?_⟩
  intro t0 upper gp u4
  obtain ⟨_,_,_,_,_,_,hg,_,_,_,hFI,_,hsol,hFM⟩:=HH t0 upper
  exact staticDensity_lift4_C1_holder_at_radius hr' gp _ hg hFI (hFM 20 (by norm_num)).2 hsol

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
