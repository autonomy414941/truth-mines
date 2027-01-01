/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitCoupledC2
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanHigherWeakSchauder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticGlobalDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalWeakSchauder
import Mathlib.Tactic

/-! # Genuine local Hölder starting representatives and sections

The local finite-order iteration can work with one common Hölder
exponent. Here actual bounded Hölder functions are lowered in
exponent, true strong local equations give compact-test equations,
and the exact radial isometric sections preserve representatives.
No higher-order gain is asserted in this chapter. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- A genuine bounded Hölder function has the same underlying
function at every smaller nonnegative exponent. -/
theorem boundedHolder_weaken_exponent
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E] {m:ℕ}{α β:ℝ≥0}
    (hβα:β≤α)(u:BoundedHolder E ℝ m α):
    ∃v:BoundedHolder E ℝ m β,(v:E→ℝ)=u:=by
  have hu:=(u.norm_le_iff ‖u‖₊).1 le_rfl
  have hH:HolderWith (2*‖u‖₊) β (iteratedFDeriv ℝ m (u:E→ℝ)):=by
    intro x y
    rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ β.coe_nonneg,
      ←ENNReal.coe_mul,ENNReal.coe_le_coe]
    change dist (iteratedFDeriv ℝ m (u:E→ℝ) x) (iteratedFDeriv ℝ m (u:E→ℝ) y)≤
      ((2*‖u‖₊:ℝ≥0):ℝ)*(dist x y)^(β:ℝ)
    by_cases hxy:x=y
    · subst y;simp;positivity
    by_cases hdist:dist x y≤1
    · have H:=hu.2.dist_le x y
      have hpow:dist x y^(α:ℝ)≤dist x y^(β:ℝ):=
        Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr hxy) hdist (by exact_mod_cast hβα)
      exact H.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans (by
        push_cast;gcongr;linarith [norm_nonneg u]))
    · have H:1≤dist x y^(β:ℝ):=Real.one_le_rpow (le_of_not_ge hdist) β.coe_nonneg
      rw [dist_eq_norm]
      have J:‖iteratedFDeriv ℝ m (u:E→ℝ) x-iteratedFDeriv ℝ m (u:E→ℝ) y‖≤2*‖u‖:=
        (norm_sub_le _ _).trans (by
          have hx:‖iteratedFDeriv ℝ m (u:E→ℝ) x‖≤‖u‖:=by simpa only [coe_nnnorm] using hu.1 m le_rfl x
          have hy:‖iteratedFDeriv ℝ m (u:E→ℝ) y‖≤‖u‖:=by simpa only [coe_nnnorm] using hu.1 m le_rfl y
          linarith)
      refine J.trans ?_
      push_cast
      exact le_mul_of_one_le_right (by positivity) H
  let v:=BoundedHolder.ofBound (u:E→ℝ) u.contDiff (2*‖u‖₊)
    (fun j hj x=>(hu.1 j hj x).trans (by push_cast;linarith [norm_nonneg u])) hH
  exact ⟨v,BoundedHolder.coe_ofBound _ _ _ _ _⟩

/-- A strong equation on an open neighborhood gives its genuine
compact-test identity, by using the same local C² representative
on the support of the test and its Laplacian. -/
theorem local_strong_poisson_weak_of_boundedHolder
    {n k:ℕ}{α:ℝ≥0}{U:Set (Euclidean n)}(hU:IsOpen U)(hk:2≤k)
    (u F:Euclidean n→ℝ)(A:BoundedHolder (Euclidean n) ℝ k α)
    (hA:EqOn A u U)(hEq:∀x∈U,Δ u x=F x):
    ∀φ,IsSmoothTestOn U φ→(∫x,u x*Δ φ x)=∫x,F x*φ x:=by
  intro φ hφ
  have hφΔ:=euclidean_laplacian_test hφ
  have h1:(∫x,u x*Δ φ x)=∫x,A x*Δ φ x:=by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈U
    · rw [hA hx]
    · rw [hφΔ.eq_zero_of_notMem hx]
      simp
  have h2:(∫x,Δ (A:Euclidean n→ℝ) x*φ x)=∫x,F x*φ x:=by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈U
    · rw [(InnerProductSpace.laplacian_congr_nhds (hA.eventuallyEq_of_mem (hU.mem_nhds hx))).eq_of_nhds,hEq x hx]
    · rw [hφ.eq_zero_of_notMem hx]
      simp
  exact h1.trans ((euclideanWeakSchauder_integral_green_second
    (A.contDiff.of_le (by exact_mod_cast hk)) (hφ.1.of_le (by simp)) hφ.2.1).trans h2)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- A true local finite-order representative centered at the edge.
Every order may use a smaller radius, but the underlying actual
field is fixed throughout. -/
def StaticLocalHolderRep (n k:ℕ)(α:ℝ≥0)(u:Euclidean n→ℝ)(c:Euclidean n)(r:ℝ):Prop:=
  ∃V:BoundedHolder (Euclidean n) ℝ k α,EqOn V u (ball c r)

theorem staticLocalHolderRep_mono {n k:ℕ}{α:ℝ≥0}{u:Euclidean n→ℝ}{c:Euclidean n}{r s:ℝ}
    (hrs:r≤s)(h:StaticLocalHolderRep n k α u c s):StaticLocalHolderRep n k α u c r:=by
  obtain ⟨U,hU⟩:=h
  exact ⟨U,hU.mono (ball_subset_ball hrs)⟩

/-- The static three-dimensional density lift is the exact
isometric restriction of the four-dimensional density lift. -/
theorem staticCornerGlobalDensityRadial3_section34 (v:E₂→ℝ)(upper:Bool)(t:ℝ):
    staticCornerGlobalDensityRadial3 v upper t=
      staticCornerGlobalDensityRadial4 v upper t∘staticDensitySection34:=by
  funext z
  unfold staticCornerGlobalDensityRadial3 staticCornerGlobalDensityRadial4
  simp only [Function.comp_apply,staticCornerRadialInput3,staticCornerRadialInput4]
  rw [staticDensitySection34_radialPoint]

theorem staticCornerDensityRadial3_rep_of_radial4 {k:ℕ}{α:ℝ≥0}(hα:α≤1)
    {b:ℝ}(v:E₂→ℝ)(upper:Bool)(t:ℝ)
    (h:StaticLocalHolderRep 4 k α (staticCornerGlobalDensityRadial4 v upper t) 0 b):
    StaticLocalHolderRep 3 k α (staticCornerGlobalDensityRadial3 v upper t) 0 b:=by
  obtain ⟨U,hU⟩:=h
  have hJ:‖staticDensitySection34‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z;rw [staticDensitySection34_norm,one_mul]
  refine ⟨BoundedHolder.affineHolder staticDensitySection34 0 hJ hα U,?_⟩
  intro z hz
  rw [BoundedHolder.affineHolder_apply,add_zero,hU ?_,staticCornerGlobalDensityRadial3_section34]
  · rfl
  · rw [mem_ball_zero_iff,staticDensitySection34_norm]
    exact mem_ball_zero_iff.mp hz

private theorem densityRecenter_into_ball (t:ℝ){b:ℝ}{z:E₂}
    (hz:z∈ball (microscopicEuclidean (t,0)) b):densityRecenter t z∈ball (0:E₂) b:=by
  change dist (densityRecenter t z) 0<b
  rw [←densityRecenter_zero t,densityRecenter_dist]
  exact hz

private theorem staticCornerRadialInput3_section (t:ℝ)(z:E₂):
    staticCornerRadialInput3 t (staticRegularSection3 (densityRecenter t z))=
      microscopicEuclidean (z 0,|z 1|):=by
  unfold staticCornerRadialInput3
  rw [staticRegularSection3_radialPoint,(densityRecenter_coords t z).1,(densityRecenter_coords t z).2]
  change microscopicEuclidean (t+(z 0-t),|z 1|)=_
  rw [show t+(z 0-t)=z 0 by ring]

private theorem staticCornerRadialInput4_section (t:ℝ)(z:E₂):
    staticCornerRadialInput4 t (staticDensitySection4 (densityRecenter t z))=
      microscopicEuclidean (z 0,|z 1|):=by
  unfold staticCornerRadialInput4
  rw [staticDensitySection4_radialPoint,(densityRecenter_coords t z).1,(densityRecenter_coords t z).2]
  change microscopicEuclidean (t+(z 0-t),|z 1|)=_
  rw [show t+(z 0-t)=z 0 by ring]

/-- Genuine even time-normal meridians are restrictions of the
three-dimensional radial representative, with no loss of order. -/
theorem staticCornerRadial3_meridian_rep {k:ℕ}{α:ℝ≥0}(hα:α≤1)
    {b:ℝ}(h:E₂→ℝ)(t:ℝ)
    (he:∀z∈ball (microscopicEuclidean (t,0)) b,
      h (microscopicEuclidean (z 0,-z 1))=h z)
    (hRep:StaticLocalHolderRep 3 k α (h∘staticCornerRadialInput3 t) 0 b):
    StaticLocalHolderRep 2 k α h (microscopicEuclidean (t,0)) b:=by
  obtain ⟨U,hU⟩:=hRep
  let L:=staticRegularSection3.comp densityRecenterLinear
  have hL:‖L‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    change ‖staticRegularSection3 (densityRecenterLinear z)‖≤1*‖z‖
    rw [staticRegularSection3_norm,densityRecenterLinear_norm,one_mul]
  let V:=BoundedHolder.affineHolder L (staticRegularSection3 (microscopicEuclidean (0,-t))) hL hα U
  refine ⟨V,?_⟩
  intro z hz
  have hJ:staticRegularSection3 (densityRecenter t z)∈ball (0:E₃) b:=by
    rw [mem_ball_zero_iff,staticRegularSection3_norm]
    exact mem_ball_zero_iff.mp (densityRecenter_into_ball t hz)
  have hV:V z=U (staticRegularSection3 (densityRecenter t z)):=by
    rw [BoundedHolder.affineHolder_apply]
    change U (staticRegularSection3 (densityRecenterLinear z)+staticRegularSection3 (microscopicEuclidean (0,-t)))=_
    rw [←map_add];rfl
  rw [hV,hU hJ,Function.comp_apply,staticCornerRadialInput3_section]
  by_cases hz1:0≤z 1
  · rw [abs_of_nonneg hz1]
    congr 1
    ext i;fin_cases i <;> rfl
  · rw [abs_of_neg (lt_of_not_ge hz1)]
    exact he z hz

/-- Genuine even density meridians are restrictions of the
four-dimensional radial representative, with no loss of order. -/
theorem staticCornerRadial4_meridian_rep {k:ℕ}{α:ℝ≥0}(hα:α≤1)
    {b:ℝ}(h:E₂→ℝ)(t:ℝ)
    (he:∀z∈ball (microscopicEuclidean (t,0)) b,
      h (microscopicEuclidean (z 0,-z 1))=h z)
    (hRep:StaticLocalHolderRep 4 k α (h∘staticCornerRadialInput4 t) 0 b):
    StaticLocalHolderRep 2 k α h (microscopicEuclidean (t,0)) b:=by
  obtain ⟨U,hU⟩:=hRep
  let L:=staticDensitySection4.comp densityRecenterLinear
  have hL:‖L‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    change ‖staticDensitySection4 (densityRecenterLinear z)‖≤1*‖z‖
    rw [staticDensitySection4_norm,densityRecenterLinear_norm,one_mul]
  let V:=BoundedHolder.affineHolder L (staticDensitySection4 (microscopicEuclidean (0,-t))) hL hα U
  refine ⟨V,?_⟩
  intro z hz
  have hJ:staticDensitySection4 (densityRecenter t z)∈ball (0:E₄) b:=by
    rw [mem_ball_zero_iff,staticDensitySection4_norm]
    exact mem_ball_zero_iff.mp (densityRecenter_into_ball t hz)
  have hV:V z=U (staticDensitySection4 (densityRecenter t z)):=by
    rw [BoundedHolder.affineHolder_apply]
    change U (staticDensitySection4 (densityRecenterLinear z)+staticDensitySection4 (microscopicEuclidean (0,-t)))=_
    rw [←map_add];rfl
  rw [hV,hU hJ,Function.comp_apply,staticCornerRadialInput4_section]
  by_cases hz1:0≤z 1
  · rw [abs_of_nonneg hz1]
    congr 1
    ext i;fin_cases i <;> rfl
  · rw [abs_of_neg (lt_of_not_ge hz1)]
    exact he z hz

/-- The actual R578 local C² starting data have one common Holder
exponent and common local radius, with no changing field values. -/
theorem staticCornerCoupled_C2_local_base
    {a:ℝ}(ha:0<a)(G4:E₄→ℝ)(H3:E₃→ℝ)(W:E₂→ℝ)(t:ℝ)
    (hG:StaticLocalHolderRep 4 2 (1/4:ℝ≥0) G4 0 (2*a))
    (hH:StaticLocalHolderRep 3 2 (1/3:ℝ≥0) H3 0 (2*a))
    (hW:ContDiffOn ℝ 2 W (nativeCornerStrip (-(2*a)) (2*a)))
    (hWH:∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (iteratedFDeriv ℝ 2 W)
      (closedBall (microscopicEuclidean (t,0)) (2*a))):
    StaticLocalHolderRep 4 2 (1/4:ℝ≥0) G4 0 a∧
    StaticLocalHolderRep 3 2 (1/4:ℝ≥0) H3 0 a∧
    StaticLocalHolderRep 2 2 (1/4:ℝ≥0) W (microscopicEuclidean (t,0)) a:=by
  refine ⟨staticLocalHolderRep_mono (by linarith) hG,?_,?_⟩
  · obtain ⟨U,hU⟩:=hH
    obtain ⟨V,hV⟩:=boundedHolder_weaken_exponent (β:=(1/4:ℝ≥0))
      (by exact_mod_cast (show (1:ℝ)/4≤1/3 by norm_num)) U
    refine ⟨V,?_⟩
    intro z hz
    rw [hV]
    exact hU (ball_subset_ball (by linarith) hz)
  · have hsub:ball (microscopicEuclidean (t,0)) (2*a)⊆nativeCornerStrip (-(2*a)) (2*a):=by
      intro z hz
      have J:=microscopic_coordinate_abs_le (z-microscopicEuclidean (t,0)) 1
      change |z 1-0|≤‖z-microscopicEuclidean (t,0)‖ at J
      rw [sub_zero,←dist_eq_norm] at J
      exact abs_lt.mp (J.trans_lt hz)
    obtain ⟨K,hK⟩:=hWH
    obtain ⟨A,hA⟩:=exists_local_boundedHolder_representative (n:=2) (k:=2)
      (by exact_mod_cast (show (1:ℝ)/4≤1 by norm_num)) ha (microscopicEuclidean (t,0)) W
      (hW.mono hsub) (hK.mono (closedBall_subset_closedBall (by linarith)))
    exact ⟨A,hA.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
