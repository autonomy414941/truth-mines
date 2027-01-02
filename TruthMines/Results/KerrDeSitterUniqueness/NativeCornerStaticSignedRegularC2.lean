/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticRegularRadialC2
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticSignedRegularC1
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticSignedRegularC1
import TruthMines.Core.Analysis.HolderSpaces.AffinePullback
import Mathlib.Tactic

/-! # Actual signed C² regular-field representative

The ordinary bounded Hölder affine pullback along the actual normal/time
isometric section preserves the full C² Hölder Hessian. The signed C¹
representative theorem supplies the positive-side identity, evenness and
vanishing normal derivative. A continuous new signed representative
which agrees on the open positive side has the same axis values by
one-sided continuity; its even fold thus agrees with the C² representative
on the entire ball. The old totalized axis values are not used. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Genuine signed restriction of the three-dimensional C²,α
representative. The full bounded Holder pullback retains the actual
second Fréchet derivative and its Hölder continuity. The previously
proved normal trace and positive-side identities apply to this same map. -/
theorem signedRadialRegular_C2_holder_of_rep {ρ:ℝ}
    (h:OrbitPlane→ℝ)(U:BoundedHolder E₃ ℝ 2 (1/3:ℝ≥0))
    (heq:EqOn (U:E₃→ℝ) (lift3 h) (ball (0:E₃) ρ∩{z|radialProj z≠0}))
    (hrad:∀z∈ball (0:E₃) ρ,∀z'∈ball (0:E₃) ρ,radialPoint z=radialPoint z'→U z=U z'):
    ∃V:BoundedHolder E₂ ℝ 2 (1/3:ℝ≥0),
      (V:E₂→ℝ)=(U:E₃→ℝ)∘staticRegularSection3 ∧
      ‖V‖≤2*‖U‖ ∧
      HolderWith ‖V‖₊ (1/3:ℝ≥0) (iteratedFDeriv ℝ 2 (V:E₂→ℝ)) ∧
      (∀z∈ball (0:E₂) ρ,0<z 0→V z=h (z 0,z 1))∧
      (∀d s:ℝ,microscopicEuclidean (d,s)∈ball (0:E₂) ρ→
        V (microscopicEuclidean (-d,s))=V (microscopicEuclidean (d,s)))∧
      (∀s:ℝ,|s|<ρ→partialDeriv 0 (V:E₂→ℝ) (microscopicEuclidean (0,s))=0):=by
  let J:=staticRegularSection3
  have hJ:‖J‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z;rw [one_mul,staticRegularSection3_norm]
  have hα:(1/3:ℝ≥0)≤1:=by exact_mod_cast (show (1:ℝ)/3≤1 by norm_num)
  let V:BoundedHolder E₂ ℝ 2 (1/3:ℝ≥0):=BoundedHolder.affineHolder J 0 hJ hα U
  have hV:(V:E₂→ℝ)=(U:E₃→ℝ)∘J:=by
    funext z
    change BoundedHolder.affineHolder J 0 hJ hα U z=U (J z)
    rw [BoundedHolder.affineHolder_apply,add_zero]
  have hn:‖V‖≤2*‖U‖:=BoundedHolder.norm_affineHolder_le J 0 hJ hα U
  let G:BoundedHolder E₃ (E₃→L[ℝ]ℝ) 1 (1/3:ℝ≥0):=BoundedHolder.fderivHolder U
  have hG:(G:E₃→(E₃→L[ℝ]ℝ))=fderiv ℝ (U:E₃→ℝ):=BoundedHolder.coe_fderivHolder U
  have hH:HolderOnWith (2*‖G‖₊) (1/3:ℝ≥0) (fderiv ℝ (U:E₃→ℝ)) (ball (0:E₃) ρ):=by
    rw [←hG]
    exact (G.holderWith_coe hα).holderOnWith _
  have hC:ContDiffOn ℝ 1 (U:E₃→ℝ) (ball (0:E₃) ρ):=
    (U.contDiff.of_le (by simp: (1:ℕ∞ω)≤2)).contDiffOn
  obtain ⟨_,_,hpos,hEven,hNormal⟩:=signedRadialRegular_C1_holder_of_rep h
    (U:E₃→ℝ) (2*‖G‖₊) hC hH heq hrad
  refine ⟨V,hV,hn,((V.norm_le_iff ‖V‖₊).1 le_rfl).2,?_,?_,?_⟩
  · simpa only [hV] using hpos
  · simpa only [hV] using hEven
  · simpa only [hV] using hNormal

/-- The even fold uses only the values of the new continuous field on
the nonnegative side, not the old singular totalized regular field. -/
def signedRegularEvenFold (g:E₂→ℝ)(z:E₂):ℝ:=
  g (microscopicEuclidean (|z 0|,z 1))

/-- Positive-side equality and continuity uniquely determine the signed
C² representative when the latter is even. The new fold, including its
axis value from the continuous input, is that same C² field on the ball. -/
theorem signedRadialRegular_evenFold_C2 {ρ:ℝ}(_hρ:0<ρ)
    (V:BoundedHolder E₂ ℝ 2 (1/3:ℝ≥0))(g:E₂→ℝ)
    (hg:ContinuousOn g (ball (0:E₂) ρ))
    (hpos:∀z∈ball (0:E₂) ρ,0<z 0→V z=g z)
    (hEven:∀d s:ℝ,microscopicEuclidean (d,s)∈ball (0:E₂) ρ→
      V (microscopicEuclidean (-d,s))=V (microscopicEuclidean (d,s))):
    let f:=signedRegularEvenFold g
    EqOn f (V:E₂→ℝ) (ball (0:E₂) ρ)∧
    ContDiffOn ℝ 2 f (ball (0:E₂) ρ)∧
    HolderOnWith ‖V‖₊ (1/3:ℝ≥0) (iteratedFDeriv ℝ 2 f) (ball (0:E₂) ρ):=by
  intro f
  let B:=ball (0:E₂) ρ
  have coord(z:E₂):microscopicEuclidean (z 0,z 1)=z:=by
    ext i;fin_cases i <;> simp [microscopicEuclidean]
  have hEq:EqOn f (V:E₂→ℝ) B:=by
    intro z hz
    by_cases hp:0<z 0
    · change g (microscopicEuclidean (|z 0|,z 1))=V z
      rw [abs_of_pos hp,coord]
      exact (hpos z hz hp).symm
    by_cases hn:z 0<0
    · let z':=microscopicEuclidean (-(z 0),z 1)
      have hz':z'∈B:=by
        apply mem_ball_zero_iff.mpr
        change ‖microscopicEuclidean (-(z 0),z 1)‖<ρ
        rw [signedMeridian_reflect_norm,coord]
        exact mem_ball_zero_iff.mp hz
      have hp':0<z' 0:=by simpa [z',microscopicEuclidean] using neg_pos.mpr hn
      change g (microscopicEuclidean (|z 0|,z 1))=V z
      rw [abs_of_neg hn,←show z'=microscopicEuclidean (-(z 0),z 1) from rfl,
        ←hpos z' hz' hp']
      have H:=hEven (z 0) (z 1) (by rw [coord];exact hz)
      simpa only [z',coord] using H
    · have h0:z 0=0:=le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
      let p(d:ℝ):E₂:=microscopicEuclidean (d,z 1)
      have hp0:p 0=z:=by change microscopicEuclidean (0,z 1)=z;rw [←h0,coord]
      have hpc:Continuous p:=microscopicEuclidean_smooth.continuous.comp (continuous_id.prodMk continuous_const)
      have ht:Tendsto p (𝓝[>] (0:ℝ)) (𝓝 z):=by
        rw [←hp0]
        exact hpc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hvg:Tendsto ((V:E₂→ℝ)∘p) (𝓝[>] (0:ℝ)) (𝓝 (V z)):=
        V.contDiff.continuous.continuousAt.tendsto.comp ht
      have hgg:Tendsto (g∘p) (𝓝[>] (0:ℝ)) (𝓝 (g z)):=
        (hg.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp ht
      have HE:(V:E₂→ℝ)∘p=ᶠ[𝓝[>] (0:ℝ)]g∘p:=by
        filter_upwards [ht.eventually (isOpen_ball.mem_nhds hz),
          (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with d hd hdpos
        exact hpos (p d) hd (show 0<(p d) 0 from hdpos)
      have hAt:V z=g z:=tendsto_nhds_unique hvg (hgg.congr' HE.symm)
      change g (microscopicEuclidean (|z 0|,z 1))=V z
      rw [h0,abs_zero]
      change g (p 0)=V z
      rw [hp0]
      exact hAt.symm
  refine ⟨hEq,V.contDiff.contDiffOn.congr hEq,?_⟩
  have H:=((V.norm_le_iff ‖V‖₊).1 le_rfl).2
  intro x hx y hy
  have hxE:f=ᶠ[𝓝 x](V:E₂→ℝ):=hEq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)
  have hyE:f=ᶠ[𝓝 y](V:E₂→ℝ):=hEq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
  rw [(hxE.iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds,
    (hyE.iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds]
  exact H x y

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
