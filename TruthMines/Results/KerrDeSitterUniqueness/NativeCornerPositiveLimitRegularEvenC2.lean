/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticSignedRegularC2
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitSignedConformalExtension
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticUniformDensityC1
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticGlobalDensity
import Mathlib.Tactic

/-! # Actual signed regular C² fields on a common strip

The actual original-class radial weak equations, fixed-radius C¹
regular and density estimates, and the previously chosen signed
conformal field give genuine C² representatives on a common radius.
The even fold uses the already chosen regular field, and its values at
the edge are the new continuous values, not old totalized values.
Each centered Hessian has a Hölder bound, without a claim that this
constant is uniform in the center. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticRegularity.DivergenceEllipticOp
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation


/-- The even fold in the global time-normal coordinates. -/
def staticCornerRegularEvenFold (h:E₂→ℝ)(z:E₂):ℝ:=
  h (microscopicEuclidean (z 0,|z 1|))

private theorem staticCornerRegularEvenFold_local
    {a r:ℝ}(ha:0<a)(har:a≤r)(_hr:0<r)
    (h:E₂→ℝ)(hh:ContinuousOn h (nativeCornerStrip (-r) r))
    (v p:E₂→ℝ)(upper:Bool)
    (he:∀z∈nativeCornerStrip 0 r,h z=cornerStaticRegularField v p upper
      (polarAffine 0 (cornerNormalOffset upper) upper z))
    (t0:ℝ)(V:BoundedHolder E₂ ℝ 2 (1/3:ℝ≥0))
    (hp:∀z∈ball (0:E₂) a,0<z 0→
      V z=(cornerStaticRegularField v p upper∘staticEdgeOrbitChart t0 upper) (z 0,z 1))
    (hev:∀d s:ℝ,microscopicEuclidean (d,s)∈ball (0:E₂) a→
      V (microscopicEuclidean (-d,s))=V (microscopicEuclidean (d,s))):
    ∃W:BoundedHolder E₂ ℝ 2 (1/3:ℝ≥0),
      EqOn (staticCornerRegularEvenFold h) (W:E₂→ℝ)
        (ball (microscopicEuclidean (t0,0)) a)∧
      ∀z∈ball (0:E₂) a,V z=staticCornerRegularEvenFold h (microscopicEuclidean (t0+z 1,z 0)):=by
  let P:E₂→E₂:=fun z=>densityRecenterLinear z+microscopicEuclidean (t0,0)
  have hP(z:E₂):P z=microscopicEuclidean (t0+z 1,z 0):=by
    ext i
    fin_cases i
    · change z 1+t0=t0+z 1;ring
    · change z 0+0=z 0;ring
  have hPC:Continuous P:=densityRecenterLinear.continuous.add continuous_const
  let g:=h∘P
  have hg:ContinuousOn g (ball (0:E₂) a):=by
    apply hh.comp hPC.continuousOn
    intro z hz
    have hz0:=microscopic_coordinate_abs_le z 0
    have hn:=mem_ball_zero_iff.mp hz
    rw [hP]
    change -r<z 0∧z 0<r
    constructor <;> linarith [abs_le.mp hz0,har]
  have hpos(z:E₂)(hz:z∈ball (0:E₂) a)(hd:0<z 0):V z=g z:=by
    have hn:=mem_ball_zero_iff.mp hz
    have hz0:=microscopic_coordinate_abs_le z 0
    have hPmem:P z∈nativeCornerStrip 0 r:=by
      rw [hP]
      change 0<z 0∧z 0<r
      exact ⟨hd,by linarith [le_abs_self (z 0)]⟩
    have HE:polarAffine 0 (cornerNormalOffset upper) upper (P z)=
        staticEdgeOrbitChart t0 upper (z 0,z 1):=by
      rw [staticEdgeOrbitChart_coords,hP]
      ext i
      fin_cases i
      · change (polarAffine 0 (cornerNormalOffset upper) upper (microscopicEuclidean (t0+z 1,z 0))) 0=t0+z 1
        rw [(polarAffine_coords _ _ _ _).1]
        change 0+(t0+z 1)=t0+z 1;ring
      · change (polarAffine 0 (cornerNormalOffset upper) upper (microscopicEuclidean (t0+z 1,z 0))) 1=
          (if upper then Real.pi/2-z 0 else z 0)
        rw [(polarAffine_coords _ _ _ _).2]
        cases upper <;> simp [cornerNormalOffset,microscopicEuclidean,sub_eq_add_neg]
    change V z=h (P z)
    rw [he _ hPmem,HE]
    exact hp z hz hd
  obtain ⟨hFold,_,_⟩:=signedRadialRegular_evenFold_C2 ha V g hg hpos hev
  have hA:‖densityRecenterLinear‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z;rw [densityRecenterLinear_norm,one_mul]
  have hα:(1/3:ℝ≥0)≤1:=by exact_mod_cast (show (1:ℝ)/3≤1 by norm_num)
  let W:=BoundedHolder.affineHolder densityRecenterLinear (microscopicEuclidean (0,-t0)) hA hα V
  refine ⟨W,?_,?_⟩
  · intro z hz
    have hMap:densityRecenter t0 z∈ball (0:E₂) a:=by
      change dist (densityRecenter t0 z) 0<a
      rw [←densityRecenter_zero t0,densityRecenter_dist]
      exact hz
    have hW:W z=V (densityRecenter t0 z):=by
      exact BoundedHolder.affineHolder_apply _ _ _ _ _ _
    rw [hW,←hFold hMap]
    unfold staticCornerRegularEvenFold signedRegularEvenFold
    change h (microscopicEuclidean (z 0,|z 1|))=
      h (P (microscopicEuclidean (|(densityRecenter t0 z) 0|,(densityRecenter t0 z) 1)))
    rw [hP,(densityRecenter_coords t0 z).1,(densityRecenter_coords t0 z).2]
    congr 1
    ext i
    fin_cases i
    · change z 0=t0+(z 0-t0);ring
    · rfl
  · intro z hz
    have E:=hFold hz
    change h (P (microscopicEuclidean (|z 0|,z 1)))=V z at E
    rw [hP] at E
    exact E.symm

/-- The normal/time section of a genuine radial point has exactly
the original Euclidean norm and the original radial point. -/
private theorem staticRegularMeridian_norm (z:E₃):
    ‖microscopicEuclidean (radialPoint z)‖=‖z‖:=by
  have H:‖microscopicEuclidean (radialPoint z)‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_three]
    change ‖(radialPoint z).1‖^2+‖(radialPoint z).2‖^2=_
    simp only [radialPoint,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg (radialProj z)),sq_abs]
    rw [radialNorm_sq]
  nlinarith [norm_nonneg (microscopicEuclidean (radialPoint z)),norm_nonneg z]

private theorem staticRegularMeridian_radialPoint (z:E₃):
    radialPoint (staticRegularSection3 (microscopicEuclidean (radialPoint z)))=radialPoint z:=by
  rw [staticRegularSection3_radialPoint]
  change (|‖radialProj z‖|,z 2)=(‖radialProj z‖,z 2)
  rw [abs_of_nonneg (norm_nonneg _)]

/-- The actual radial lift of the new time-normal even representative.
At zero radius the value is that of the continuous new representative,
not an old totalized value. -/
def staticCornerRegularEvenRadial3 (h:E₂→ℝ)(t:ℝ)(z:E₃):ℝ:=
  lift3 (fun q=>h (microscopicEuclidean (t+q.2,q.1))) z

private theorem staticRegularRadial_eq_evenFold {a:ℝ}
    (h:E₂→ℝ)(t:ℝ)(U:BoundedHolder E₃ ℝ 2 (1/3:ℝ≥0))
    (V:BoundedHolder E₂ ℝ 2 (1/3:ℝ≥0))
    (hV:(V:E₂→ℝ)=(U:E₃→ℝ)∘staticRegularSection3)
    (hMeridian:∀z∈ball (0:E₂) a,V z=staticCornerRegularEvenFold h (microscopicEuclidean (t+z 1,z 0)))
    (hrad:∀z∈ball (0:E₃) a,∀z'∈ball (0:E₃) a,radialPoint z=radialPoint z'→U z=U z'):
    EqOn (U:E₃→ℝ) (staticCornerRegularEvenRadial3 (staticCornerRegularEvenFold h) t)
      (ball (0:E₃) a):=by
  intro z hz
  let q:=microscopicEuclidean (radialPoint z)
  have hq:q∈ball (0:E₂) a:=mem_ball_zero_iff.mpr (by
    rw [show ‖q‖=‖z‖ from staticRegularMeridian_norm z];exact mem_ball_zero_iff.mp hz)
  have hJ:staticRegularSection3 q∈ball (0:E₃) a:=mem_ball_zero_iff.mpr (by
    rw [staticRegularSection3_norm];exact mem_ball_zero_iff.mp hq)
  calc
    U z=U (staticRegularSection3 q):=hrad z hz _ hJ (staticRegularMeridian_radialPoint z).symm
    _=V q:=(congrFun hV q).symm
    _=staticCornerRegularEvenRadial3 (staticCornerRegularEvenFold h) t z:=hMeridian q hq


/-- On the true common-width signed strip, local bounded C² Hölder
representatives imply a C² global even fold. The Hessian constant may
vary from one centered ball to another. -/
theorem staticCornerRegularEvenFold_C2_of_local {a:ℝ}(ha:0<a)(h:E₂→ℝ)
    (hlocal:∀s:ℝ,∃V:BoundedHolder E₂ ℝ 2 (1/3:ℝ≥0),
      EqOn (staticCornerRegularEvenFold h) (V:E₂→ℝ) (ball (microscopicEuclidean (s,0)) a)):
    ContDiffOn ℝ 2 (staticCornerRegularEvenFold h) (nativeCornerStrip (-a/2) (a/2))∧
    ∀s:ℝ,∃H:ℝ≥0,HolderOnWith H (1/3:ℝ≥0)
      (iteratedFDeriv ℝ 2 (staticCornerRegularEvenFold h))
      (closedBall (microscopicEuclidean (s,0)) (a/2)):=by
  have hDist(z:E₂):dist z (microscopicEuclidean (z 0,0))=|z 1|:=by
    rw [←densityRecenter_dist (z 0),densityRecenter_zero,dist_zero_right]
    have E:densityRecenter (z 0) z=microscopicEuclidean (z 1,0):=by
      ext i
      fin_cases i
      · exact (densityRecenter_coords (z 0) z).1
      · change (densityRecenter (z 0) z) 1=0
        rw [(densityRecenter_coords (z 0) z).2,sub_self]
    rw [E]
    have H:‖microscopicEuclidean (z 1,0)‖^2=|z 1|^2:=by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp [microscopicEuclidean,Real.norm_eq_abs]
    nlinarith [norm_nonneg (microscopicEuclidean (z 1,0)),abs_nonneg (z 1)]
  refine ⟨?_,?_⟩
  · intro z hz
    have hz':|z 1|<a/2:=abs_lt.mpr ⟨by linarith [hz.1],hz.2⟩
    have hb:z∈ball (microscopicEuclidean (z 0,0)) a:=by
      change dist z _<a;rw [hDist];linarith
    obtain ⟨V,hV⟩:=hlocal (z 0)
    exact ((V.contDiff.contDiffAt).congr_of_eventuallyEq
      (hV.eventuallyEq_of_mem (isOpen_ball.mem_nhds hb))).contDiffWithinAt
  · intro s
    obtain ⟨V,hV⟩:=hlocal s
    refine ⟨‖V‖₊,?_⟩
    intro x hx y hy
    have hxB:x∈ball (microscopicEuclidean (s,0)) a:=by
      change dist x _<a
      exact lt_of_le_of_lt hx (by linarith)
    have hyB:y∈ball (microscopicEuclidean (s,0)) a:=by
      change dist y _<a
      exact lt_of_le_of_lt hy (by linarith)
    have hxE:=hV.eventuallyEq_of_mem (isOpen_ball.mem_nhds hxB)
    have hyE:=hV.eventuallyEq_of_mem (isOpen_ball.mem_nhds hyB)
    rw [(hxE.iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds,
      (hyE.iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds]
    exact ((V.norm_le_iff ‖V‖₊).1 le_rfl).2 x y

set_option maxHeartbeats 1400000 in
/-- Actual original-class regular fields are C² on a common signed
strip. The inputs h and Sconf are precisely the already chosen new
continuous signed fields and conformal representatives; no choice of
their edge values is replaced by the old totalized fields. -/
theorem nativeCornerD0Normalized_positive_limit_regular_even_C2_with_radial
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
    (hlimq:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)) v atTop K∧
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
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 Dstar))
    (hlimp:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)) p atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n))) (fderiv ℝ p) atTop K∧
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)) σ atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n))) (fderiv ℝ σ) atTop K)
    {r width M W:ℝ}(hrg:0<r)(hwidth:0<width)(hM:0≤M)(hW:0≤W)
    (g conf:Bool→E₂→ℝ)
    (hg:∀upper:Bool,ContDiffOn ℝ 1 (g upper) (nativeCornerStrip (-r) r))
    (he:∀upper:Bool,∀z∈nativeCornerStrip 0 r,g upper z=cornerStaticRegularField v p upper
      (polarAffine 0 (cornerNormalOffset upper) upper z))
    (hSc:∀upper:Bool,ContDiffOn ℝ 1 (conf upper) (nativeCornerStrip (-width/2) (width/2)))
    (hBSc:∀upper:Bool,∀z:E₂,|z 1|≤width/4→
      |conf upper z|≤M∧‖fderiv ℝ (conf upper) z‖≤W)
    (heSc:∀upper:Bool,∀z∈nativeCornerStrip 0 (width/2),
      conf upper z=σ (polarAffine 0 (cornerNormalOffset upper) upper z)):
    ∃a>0,a≤r∧∀upper:Bool,
      let h:=staticCornerRegularEvenFold (g upper)
      ContDiffOn ℝ 2 h (nativeCornerStrip (-a/2) (a/2))∧
      (∀s:ℝ,∃H:ℝ≥0,HolderOnWith H (1/3:ℝ≥0) (iteratedFDeriv ℝ 2 h)
        (closedBall (microscopicEuclidean (s,0)) (a/2)))∧
      (∀z:E₂,0≤z 1→h z=g upper z)∧
      (∀s d:ℝ,h (microscopicEuclidean (s,-d))=h (microscopicEuclidean (s,d)))∧
      (∀s:ℝ,∃U:BoundedHolder E₃ ℝ 2 (1/3:ℝ≥0),
        EqOn (U:E₃→ℝ) (staticCornerRegularEvenRadial3 h s) (ball (0:E₃) a)∧
        ∀z∈ball (0:E₃) a,
          let gp:=lift3 (staticEdgeCoefficient v s upper)
          Δ (U:E₃→ℝ) z= -staticCornerEvenPotential3 Λ Dstar s (conf upper) z/2-
            ∑i:Fin 3,partialDeriv i gp z*partialDeriv i (U:E₃→ℝ) z/gp z):=by
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let V:=nativeCornerStrip (-(Real.pi/2)) Real.pi
  have hUV:U⊆V:=fun z hz=>⟨by linarith [hz.1,Real.pi_pos],by linarith [hz.2,Real.pi_pos]⟩
  have hlim:=fun K hK hKV=>(hlimq K hK hKV).2
  have hlimReg(K:Set E₂)(hK:IsCompact K)(hKU:K⊆U):
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)) v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n))) (fderiv ℝ v) atTop K∧
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)) p atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n))) (fderiv ℝ p) atTop K:=
    ⟨(hlimq K hK (hKU.trans hUV)).1,(hlimq K hK (hKU.trans hUV)).2,
      (hlimp K hK hKU).1,(hlimp K hK hKU).2.1⟩
  have hlimσ:=fun K hK hKU=>(hlimp K hK hKU).2.2.1
  have hE(a b:ℝ)(upper:Bool)(_hab:a<b):
      let K:=cornerPackedRect a b (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4)
      let h:=cornerStaticRegularField v p upper
      IntegrableOn (fun z=>(h z)^2) K∧IntegrableOn (fun z=>‖planarGradient h z‖^2) K:=by
    have H:=nativeCornerD0Normalized_regular_limit_finite_energy hΛ hr hry hrδ hδ hδπ hB hd hMmax
      left north S T t ht hclass v p (hv.of_le (by simp)) (hp.of_le (by simp)) hpos hlimReg a b upper
    exact ⟨H.1,H.2.1⟩
  have hQall(k:ℝ)(hk:0<k):=
    nativeCorner_positive_limit_potential_moments hΛ hr hry hrδ hδ hδπ hB hd hMmax hDstar hk
      left north S T t ht hclass hD σ hσ.continuousOn hlimσ
  obtain ⟨rA,hrA,hA,HA,HWeak⟩:=nativeCornerD0Normalized_positive_limit_uniform_radial_weak
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin v p σ hlim
    hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE (fun k hk=>(hQall k hk).2)
  obtain ⟨rC,hrC,hCπ,K,HC⟩:=nativeCornerD0Normalized_positive_limit_uniform_density_C1_holder
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin v p σ hlim
    hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE
    (fun k hk=>(hQall k hk).2) (fun k hk=>(hQall k hk).1)

  obtain ⟨N,hN,hMom⟩:=nativeCornerD0Normalized_regular_limit_uniform_moments
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar left north S T t ht hclass hwin
    v p (hv.of_le (by simp)) (hp.of_le (by simp)) hpos hlimReg hc hC hsine
  obtain ⟨NQ,hNQ,hQmom⟩:=(hQall (9/2) (by norm_num)).1
  obtain ⟨ρ,hρ,W0,hW0,M0,hM0,K0,Local⟩:=cornerStatic_regular_radial_C1_rep_uniform_at_radius
    (Λ:=Λ) (Dstar:=Dstar) hrA hA hc hC hN hNQ v p σ HA hv hp hσ.continuousOn hpos hMom hQmom
    (by
      intro t0 upper
      obtain ⟨hb,hH,hFI,hH1,hsol,hmom,hgc,hgb,_⟩:=HWeak t0 upper
      exact ⟨hb,hH,hFI,hH1,hsol,(hmom (9/2) (by norm_num)).2,hgc,hgb⟩)
  let a:=min (rA/8) (min (rC/64) (min (ρ/4) (min (width/64) (min (1/8) r))))
  have ha:0<a:=lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity [hρ.1]) (lt_min (by positivity) (lt_min (by norm_num) hrg))))
  have haA:a≤rA/8:=min_le_left _ _
  have haC:a≤rC/64:=(min_le_right _ _).trans (min_le_left _ _)
  have haρ:a≤ρ/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haW:a≤width/64:=(min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have ha1:a≤1/8:=(min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have har:a≤r:=(min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨a,ha,har,?_⟩
  intro upper h
  have hlocal(s:ℝ):∃(V:BoundedHolder E₂ ℝ 2 (1/3:ℝ≥0))(U:BoundedHolder E₃ ℝ 2 (1/3:ℝ≥0)),
      EqOn h (V:E₂→ℝ) (ball (microscopicEuclidean (s,0)) a)∧
      EqOn (U:E₃→ℝ) (staticCornerRegularEvenRadial3 h s) (ball (0:E₃) a)∧
      ∀z∈ball (0:E₃) a,
        let gp:=lift3 (staticEdgeCoefficient v s upper)
        Δ (U:E₃→ℝ) z= -staticCornerEvenPotential3 Λ Dstar s (conf upper) z/2-
          ∑i:Fin 3,partialDeriv i gp z*partialDeriv i (U:E₃→ℝ) z/gp z:=by
    obtain ⟨hb,_,_,_,hsol,_⟩:=HWeak s upper
    obtain ⟨h4,_,h4H,_⟩:=HC s upper
    obtain ⟨w,hAE,hw,huD,hwH,_,heq,hrad⟩:=Local s upper
    have hsub:ball (0:E₃) (2*a)⊆ball (0:E₃) (2*ρ):=ball_subset_ball (by linarith)
    obtain ⟨U,_,hU,hradU,hPDE⟩:=staticCorner_regular_radial_C2_holder hrA ha
      (by linarith:2*a≤rA/2) (by linarith:3*a≤1) hwidth (by linarith:4*(2*a)≤width/4)
      (by positivity:0<4*c/Real.pi) hΛ hDstar hM hW
      v p σ (conf upper) s upper (hSc upper) (hBSc upper) (heSc upper)
      w K K0
      (h4.mono (ball_subset_ball (by linarith)))
      (h4H.mono (closedBall_subset_closedBall (by linarith)))
      (fun z hz=>(hb z hz).1) hsol
      (hAE.filter_mono (ae_mono (Measure.restrict_mono (hsub.trans ball_subset_closedBall) le_rfl)))
      (fun i=>(huD i).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
      (hw.mono hsub) (hwH.mono (closedBall_subset_closedBall (by linarith)))
      (fun z hz=>heq ⟨hsub hz.1,hz.2⟩)
      (fun z hz z' hz' hEq=>hrad z (hsub hz) z' (hsub hz') hEq)
    obtain ⟨V,hV,_,_,hposV,hevV,_⟩:=signedRadialRegular_C2_holder_of_rep
      (cornerStaticRegularField v p upper∘staticEdgeOrbitChart s upper) U hU hradU
    obtain ⟨W,hW,hMeridian⟩:=staticCornerRegularEvenFold_local ha har hrg (g upper) (hg upper).continuousOn
      v p upper (he upper) s V hposV hevV
    exact ⟨W,U,hW,staticRegularRadial_eq_evenFold (g upper) s U V hV hMeridian hradU,hPDE⟩
  obtain ⟨hC2,hH⟩:=staticCornerRegularEvenFold_C2_of_local ha (g upper)
    (fun s=>by obtain ⟨V,_,hV,_⟩:=hlocal s;exact ⟨V,hV⟩)
  refine ⟨hC2,hH,?_,?_,?_⟩
  · intro z hz
    change g upper (microscopicEuclidean (z 0,|z 1|))=g upper z
    rw [abs_of_nonneg hz]
    congr 1
    ext i;fin_cases i <;> rfl
  · intro s d
    change g upper (microscopicEuclidean (s,|-d|))=g upper (microscopicEuclidean (s,|d|))
    rw [abs_neg]
  · intro s
    obtain ⟨_,U,_,hU,hPDE⟩:=hlocal s
    exact ⟨U,hU,hPDE⟩

/-- The original common-strip conclusion, with exactly its original
statement, is the projection of the stronger theorem exposing the
same actual local radial representatives. -/
theorem nativeCornerD0Normalized_positive_limit_regular_even_C2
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
    (hlimq:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)) v atTop K∧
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
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 Dstar))
    (hlimp:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2)→
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)) p atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n))) (fderiv ℝ p) atTop K∧
      TendstoUniformlyOn (fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)) σ atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n))) (fderiv ℝ σ) atTop K)
    {r width M W:ℝ}(hrg:0<r)(hwidth:0<width)(hM:0≤M)(hW:0≤W)
    (g conf:Bool→E₂→ℝ)
    (hg:∀upper:Bool,ContDiffOn ℝ 1 (g upper) (nativeCornerStrip (-r) r))
    (he:∀upper:Bool,∀z∈nativeCornerStrip 0 r,g upper z=cornerStaticRegularField v p upper
      (polarAffine 0 (cornerNormalOffset upper) upper z))
    (hSc:∀upper:Bool,ContDiffOn ℝ 1 (conf upper) (nativeCornerStrip (-width/2) (width/2)))
    (hBSc:∀upper:Bool,∀z:E₂,|z 1|≤width/4→
      |conf upper z|≤M∧‖fderiv ℝ (conf upper) z‖≤W)
    (heSc:∀upper:Bool,∀z∈nativeCornerStrip 0 (width/2),
      conf upper z=σ (polarAffine 0 (cornerNormalOffset upper) upper z)):
    ∃a>0,a≤r∧∀upper:Bool,
      let h:=staticCornerRegularEvenFold (g upper)
      ContDiffOn ℝ 2 h (nativeCornerStrip (-a/2) (a/2))∧
      (∀s:ℝ,∃H:ℝ≥0,HolderOnWith H (1/3:ℝ≥0) (iteratedFDeriv ℝ 2 h)
        (closedBall (microscopicEuclidean (s,0)) (a/2)))∧
      (∀z:E₂,0≤z 1→h z=g upper z)∧
      (∀s d:ℝ,h (microscopicEuclidean (s,-d))=h (microscopicEuclidean (s,d))):=by
  obtain ⟨a,ha,har,H⟩:=nativeCornerD0Normalized_positive_limit_regular_even_C2_with_radial
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
    v p σ hlimq hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hD hlimp
    hrg hwidth hM hW g conf hg he hSc hBSc heSc
  refine ⟨a,ha,har,?_⟩
  intro upper
  obtain ⟨hC,hH,hpos,hev,_⟩:=H upper
  exact ⟨hC,hH,hpos,hev⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
