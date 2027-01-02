module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.ExteriorBasicsPre
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.ExteriorSimpleConnected
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Filter Set Topology
open scoped Classical ContDiff Manifold Matrix

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

theorem sliceInt_simplyConnected (S : SmoothVacuumBlackHoleExterior) :
    SimplyConnectedSpace S.SliceInt := by
  have : SimplyConnectedSpace S.exterior := S.exterior_simplyConnected
  let ι : C(S.SliceInt, S.exterior) :=
    ⟨fun q => ⟨S.sliceMarking.map q, (S.sliceMarking_range ▸ Set.mem_range_self q).2⟩,
     Continuous.subtype_mk S.sliceMarking.embedded.contMDiff.continuous
       (fun q => (S.sliceMarking_range ▸ Set.mem_range_self q).2)⟩
  let proj : C(S.exterior, S.SliceInt) :=
    ⟨fun p => sliceProj S p.1,
     continuousOn_iff_continuous_domRestrict.mp (sliceProj_smoothOn S).continuousOn⟩
  have htime_cont : Continuous (fun p : S.exterior => sliceTime S p.1) :=
    continuousOn_iff_continuous_domRestrict.mp (sliceTime_smoothOn S).continuousOn
  let heq : ContinuousMap.HomotopyEquiv S.SliceInt S.exterior :=
    { toFun := ι
      invFun := proj
      left_inv := by
        have h : proj.comp ι = ContinuousMap.id S.SliceInt := by
          ext q; exact sliceProj_sliceMarking S q
        rw [h]
      right_inv := ⟨{
        toFun := fun tp =>
          ⟨S.stationFlow ((tp.1 : ℝ) * sliceTime S tp.2.1) (S.sliceMarking.map (sliceProj S tp.2.1)),
           stationFlow_mem_exterior S _
             (S.sliceMarking_range ▸ Set.mem_range_self (sliceProj S tp.2.1)).2⟩
        continuous_toFun := Continuous.subtype_mk
          (S.station_smooth.continuous.comp
            (((continuous_subtype_val.comp continuous_fst).mul
              (htime_cont.comp continuous_snd)).prodMk
              (S.sliceMarking.embedded.contMDiff.continuous.comp
                (proj.continuous.comp continuous_snd)))) _
        map_zero_left := fun p => Subtype.ext (by simp [ι, proj, S.station_zero])
        map_one_left := fun p => Subtype.ext (by
          simpa [sliceFlow, sliceTime, sliceProj] using sliceFlow_sliceFlowInv S p.2) }⟩ }
  exact heq.simplyConnectedSpace

theorem sliceInt_connected (S : SmoothVacuumBlackHoleExterior) : ConnectedSpace S.SliceInt := by
  have := sliceInt_simplyConnected S
  infer_instance

/-- Induced smooth isometric `U(1)²`-action on `S.SliceInt`. -/
def axialSlice (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.SliceInt) : S.SliceInt :=
  sliceProj S (S.axialFlow θ₁ θ₂ (S.sliceMarking.map q))

theorem sliceMarking_axialSlice (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.SliceInt) :
    S.sliceMarking.map (axialSlice S θ₁ θ₂ q) = S.axialFlow θ₁ θ₂ (S.sliceMarking.map q) := by
  have hmem : S.sliceMarking.map q ∈ S.slice ∩ S.exterior :=
    S.sliceMarking_range ▸ Set.mem_range_self q
  have hmem' : S.axialFlow θ₁ θ₂ (S.sliceMarking.map q) ∈ Set.range S.sliceMarking.map := by
    rw [S.sliceMarking_range]
    exact ⟨S.slice_axial θ₁ θ₂ _ hmem.1, axialFlow_mem_exterior S θ₁ θ₂ hmem.2⟩
  obtain ⟨q', hq'⟩ := hmem'
  have hproj : axialSlice S θ₁ θ₂ q = q' := by
    unfold axialSlice
    rw [← hq', sliceProj_sliceMarking]
  rw [hproj, hq']

theorem axialSlice_zero (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) :
    axialSlice S 0 0 q = q := by
  apply S.sliceMarking.embedded.isEmbedding.injective
  rw [sliceMarking_axialSlice, S.axial_zero]

theorem axialSlice_add (S : SmoothVacuumBlackHoleExterior) (a₁ a₂ b₁ b₂ : ℝ) (q : S.SliceInt) :
    axialSlice S (a₁ + b₁) (a₂ + b₂) q = axialSlice S a₁ a₂ (axialSlice S b₁ b₂ q) := by
  apply S.sliceMarking.embedded.isEmbedding.injective
  rw [sliceMarking_axialSlice, sliceMarking_axialSlice, sliceMarking_axialSlice, S.axial_add]

theorem axialSlice_period₁ (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.SliceInt) :
    axialSlice S (θ₁ + 2 * Real.pi) θ₂ q = axialSlice S θ₁ θ₂ q := by
  apply S.sliceMarking.embedded.isEmbedding.injective
  rw [sliceMarking_axialSlice, sliceMarking_axialSlice, S.axial_period₁]

theorem axialSlice_period₂ (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.SliceInt) :
    axialSlice S θ₁ (θ₂ + 2 * Real.pi) q = axialSlice S θ₁ θ₂ q := by
  apply S.sliceMarking.embedded.isEmbedding.injective
  rw [sliceMarking_axialSlice, sliceMarking_axialSlice, S.axial_period₂]

theorem axialSlice_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord4) ∞
      (fun x : (ℝ × ℝ) × S.SliceInt => axialSlice S x.1.1 x.1.2 x.2) := by
  intro x
  refine contMDiffAt_of_comp_smoothEmbedding (f := S.sliceMarking.map) S.sliceMarking.embedded ?_
  have hcomp : S.sliceMarking.map ∘ (fun y : (ℝ × ℝ) × S.SliceInt => axialSlice S y.1.1 y.1.2 y.2) =
      fun y : (ℝ × ℝ) × S.SliceInt => S.axialFlow y.1.1 y.1.2 (S.sliceMarking.map y.2) :=
    funext fun y => sliceMarking_axialSlice S y.1.1 y.1.2 y.2
  rw [hcomp]
  have hsm : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord4)) 𝓘(ℝ, Coord5) ∞
      (fun y : (ℝ × ℝ) × S.SliceInt => S.axialFlow y.1.1 y.1.2 (S.sliceMarking.map y.2)) :=
    S.axial_smooth.comp (contMDiff_fst.prodMk (S.sliceMarking.embedded.contMDiff.comp contMDiff_snd))
  exact hsm.contMDiffAt

theorem axialSlice_isom (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.SliceInt)
    (u v : TangentSpace 𝓘(ℝ, Coord4) q) :
    (gSlice S).form (axialSlice S θ₁ θ₂ q)
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q u)
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q v) =
    (gSlice S).form q u v := by
  have hsm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (axialSlice S θ₁ θ₂) :=
    (axialSlice_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)
  have hchain : ∀ w : TangentSpace 𝓘(ℝ, Coord4) q,
      mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map (axialSlice S θ₁ θ₂ q)
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q w) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (S.sliceMarking.map q)
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q w) := by
    intro w
    have hcomp : S.sliceMarking.map ∘ axialSlice S θ₁ θ₂ = S.axialFlow θ₁ θ₂ ∘ S.sliceMarking.map :=
      funext (sliceMarking_axialSlice S θ₁ θ₂)
    have h1 := mfderiv_comp_apply q (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _)
      (hsm.mdifferentiable (by simp) _) w
    have h2 := mfderiv_comp_apply q ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _)
      (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _) w
    have h3 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (S.sliceMarking.map ∘ axialSlice S θ₁ θ₂) q w =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂ ∘ S.sliceMarking.map) q w := by
      rw [hcomp]
    rw [← h1, h3, h2]
  simp only [gSlice, pullbackRiemannianMetric, ContinuousLinearMap.bilinearComp_apply]
  rw [hchain u, hchain v, sliceMarking_axialSlice, S.axial_isom]

/-- Induced smooth isometric `U(1)²`-action on the compact horizon cross-section `S.H`. -/
def axialH (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.H) : S.H :=
  (axialFlow_mem_horizonEmb_range S θ₁ θ₂ q).choose

theorem horizonEmb_axialH (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.H) :
    S.horizonEmb (axialH S θ₁ θ₂ q) = S.axialFlow θ₁ θ₂ (S.horizonEmb q) :=
  (axialFlow_mem_horizonEmb_range S θ₁ θ₂ q).choose_spec

theorem axialH_zero (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    axialH S 0 0 q = q := by
  apply horizonEmb_inj S
  rw [horizonEmb_axialH, S.axial_zero]

theorem axialH_add (S : SmoothVacuumBlackHoleExterior) (a₁ a₂ b₁ b₂ : ℝ) (q : S.H) :
    axialH S (a₁ + b₁) (a₂ + b₂) q = axialH S a₁ a₂ (axialH S b₁ b₂ q) := by
  apply horizonEmb_inj S
  rw [horizonEmb_axialH, horizonEmb_axialH, horizonEmb_axialH, S.axial_add]

theorem axialH_period₁ (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.H) :
    axialH S (θ₁ + 2 * Real.pi) θ₂ q = axialH S θ₁ θ₂ q := by
  apply horizonEmb_inj S
  rw [horizonEmb_axialH, horizonEmb_axialH, S.axial_period₁]

theorem axialH_period₂ (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.H) :
    axialH S θ₁ (θ₂ + 2 * Real.pi) q = axialH S θ₁ θ₂ q := by
  apply horizonEmb_inj S
  rw [horizonEmb_axialH, horizonEmb_axialH, S.axial_period₂]

theorem axialH_smooth (S : SmoothVacuumBlackHoleExterior) :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, Vec3) ∞
      (fun x : (ℝ × ℝ) × S.H => axialH S x.1.1 x.1.2 x.2) := by
  let g : (ℝ × ℝ) × S.H → HorizonCylinder S.H := fun x => (((0 : ℝ), axialH S x.1.1 x.1.2 x.2) : HorizonCylinder S.H)
  have hg_sm : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Vec3)) 𝓘(ℝ, ℝ × Vec3) ∞ g := by
    intro x
    refine contMDiffAt_of_comp_smoothEmbedding (f := S.sliceCollar.map) S.sliceCollar.embedded ?_
    have hcomp : S.sliceCollar.map ∘ g =
        fun y : (ℝ × ℝ) × S.H => S.axialFlow y.1.1 y.1.2 (S.horizonEmb y.2) :=
      funext fun y => by
        change S.sliceCollar.map (((0 : ℝ), axialH S y.1.1 y.1.2 y.2) : HorizonCylinder S.H) = _
        rw [S.sliceCollar_zero, horizonEmb_axialH]
    rw [hcomp]
    exact (S.axial_smooth.comp
      (contMDiff_fst.prodMk ((horizonEmb_contMDiff S).comp contMDiff_snd))).contMDiffAt
  exact (horizonCylinder_snd_contMDiff S).comp hg_sm

theorem axialH_isom (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.H)
    (u v : TangentSpace 𝓘(ℝ, Vec3) q) :
    (gH S).form (axialH S θ₁ θ₂ q)
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) q u)
      (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) q v) =
    (gH S).form q u v := by
  have hsm : ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (axialH S θ₁ θ₂) :=
    (axialH_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)
  have hchain : ∀ w : TangentSpace 𝓘(ℝ, Vec3) q,
      mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb (axialH S θ₁ θ₂ q)
        (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) q w) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (S.horizonEmb q)
        (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) S.horizonEmb q w) := by
    intro w
    have hcomp : S.horizonEmb ∘ axialH S θ₁ θ₂ = S.axialFlow θ₁ θ₂ ∘ S.horizonEmb :=
      funext (horizonEmb_axialH S θ₁ θ₂)
    have h1 := mfderiv_comp_apply q ((horizonEmb_contMDiff S).mdifferentiable (by simp) _)
      (hsm.mdifferentiable (by simp) _) w
    have h2 := mfderiv_comp_apply q ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _)
      ((horizonEmb_contMDiff S).mdifferentiable (by simp) _) w
    have h3 : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ axialH S θ₁ θ₂) q w =
        mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂ ∘ S.horizonEmb) q w := by
      rw [hcomp]
    rw [← h1, h3, h2]
  simp only [gH, pullbackRiemannianMetric, ContinuousLinearMap.bilinearComp_apply]
  rw [hchain u, hchain v, horizonEmb_axialH, S.axial_isom]

/-! ## Section 6: Isometry Rigidity, Effectiveness, Horizon Non-Fixation & Axis Corners -/

theorem axialFlow_isLocalIsometry (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) :
    S.g.IsLocalIsometry S.g (axialFlowHomeo S θ₁ θ₂).toOpenPartialHomeomorph :=
  ⟨(axialFlow_contMDiff S θ₁ θ₂).contMDiffOn,
   (axialFlow_contMDiff S (-θ₁) (-θ₂)).contMDiffOn,
   fun p _ u v => S.axial_isom θ₁ θ₂ p u v⟩

theorem id_isLocalIsometry (S : SmoothVacuumBlackHoleExterior) :
    S.g.IsLocalIsometry S.g (OpenPartialHomeomorph.refl S.M) :=
  ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun p _ u v => by
    change S.g.form p (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) id p u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) id p v) = S.g.form p u v
    simp [mfderiv_id]⟩

private theorem exists_int_of_cos_one_sin_zero {θ : ℝ}
    (hc : Real.cos θ = 1) (hs : Real.sin θ = 0) :
    ∃ m : ℤ, θ = 2 * Real.pi * m := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  have hck : Real.cos (k * Real.pi) = 1 := by rwa [hk]
  rw [Real.cos_int_mul_pi] at hck
  have heven : Even k := by
    by_contra hodd
    have h1 := (Int.not_even_iff_odd.mp hodd).neg_one_zpow (α := ℝ)
    linarith
  obtain ⟨m, rfl⟩ := heven
  refine ⟨m, ?_⟩
  rw [← hk]
  push_cast
  ring

/-- A `2π`-periodic rotation fixing the asymptotic end chart must have angles in `2πℤ`. -/
theorem period_of_axialFlow_eq_id_endRegion (S : SmoothVacuumBlackHoleExterior)
    {θ₁ θ₂ : ℝ} (hid : EqOn (S.axialFlow θ₁ θ₂) id S.endRegion) :
    ∃ m n : ℤ, θ₁ = 2 * Real.pi * m ∧ θ₂ = 2 * Real.pi * n := by
  let R := S.R_end + 1
  have hRpos : 0 < R := by linarith [S.R_end_pos]
  let x : Coord5 := ![0, R, 0, R, 0]
  have hx : x ∈ endDomain S.R_end := by
    change S.R_end < spatialRadius x
    unfold spatialRadius
    simp only [x, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : R ^ 2 + 0 ^ 2 + R ^ 2 + 0 ^ 2 = 2 * R ^ 2 := by ring
    rw [hsq]
    have hle : R ≤ Real.sqrt (2 * R ^ 2) := by
      have hsq_le : R ^ 2 ≤ 2 * R ^ 2 := by nlinarith [sq_nonneg R]
      calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hRpos.le).symm
        _ ≤ Real.sqrt (2 * R ^ 2) := Real.sqrt_le_sqrt hsq_le
    linarith
  have hmem : S.endChart x ∈ S.endRegion := ⟨x, hx, rfl⟩
  have hfix : S.axialFlow θ₁ θ₂ (S.endChart x) = S.endChart x := hid hmem
  rw [← S.endChart_axial θ₁ θ₂ x hx] at hfix
  have hrot_mem : axialRot5 θ₁ θ₂ x ∈ endDomain S.R_end := by
    simpa [endDomain, spatialRadius_axialRot5] using hx
  have hrot_eq : axialRot5 θ₁ θ₂ x = x := by
    have := congrArg S.endChartInv hfix
    rwa [S.endChart_left_inv _ hrot_mem, S.endChart_left_inv _ hx] at this
  have hc1 : Real.cos θ₁ = 1 := by
    have h := congrFun hrot_eq 1
    simp only [axialRot5, x, Matrix.cons_val_one, Matrix.cons_val, mul_zero, sub_zero] at h
    exact mul_right_cancel₀ hRpos.ne' (h.trans (one_mul R).symm)
  have hs1 : Real.sin θ₁ = 0 := by
    have h := congrFun hrot_eq 2
    simp only [axialRot5, x, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hRpos.ne'
  have hc2 : Real.cos θ₂ = 1 := by
    have h := congrFun hrot_eq 3
    simp only [axialRot5, x, Matrix.cons_val_one, Matrix.cons_val, mul_zero, sub_zero] at h
    exact mul_right_cancel₀ hRpos.ne' (h.trans (one_mul R).symm)
  have hs2 : Real.sin θ₂ = 0 := by
    have h := congrFun hrot_eq 4
    simp only [axialRot5, x, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hRpos.ne'
  obtain ⟨m, hm⟩ := exists_int_of_cos_one_sin_zero hc1 hs1
  obtain ⟨n, hn⟩ := exists_int_of_cos_one_sin_zero hc2 hs2
  exact ⟨m, n, hm, hn⟩

/-- If `S.axialFlow θ₁ θ₂` fixes one exterior point `p ∈ S.exterior` together with its entire
tangent space `T_p M`, then `(θ₁, θ₂) ∈ (2πℤ)²`. -/
theorem axialFlow_fix_tangent_exterior_imp_period (S : SmoothVacuumBlackHoleExterior)
    {θ₁ θ₂ : ℝ} {p : S.M} (hp : p ∈ S.exterior)
    (hfix : S.axialFlow θ₁ θ₂ p = p)
    (hd : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p =
      hfix ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p)) :
    ∃ m n : ℤ, θ₁ = 2 * Real.pi * m ∧ θ₂ = 2 * Real.pi * n := by
  have : SimplyConnectedSpace S.exterior := S.exterior_simplyConnected
  have hpre : IsPreconnected S.exterior :=
    isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have heq : EqOn (S.axialFlow θ₁ θ₂) id S.exterior := by
    have h := MGHD.localIsometry_agrees_on_preconnected
      (axialFlow_isLocalIsometry S θ₁ θ₂) (id_isLocalIsometry S)
      (isOpen_exterior S) hpre (subset_univ _) (subset_univ _) hp hfix
      (by
        have hid_d : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5)
            ((OpenPartialHomeomorph.refl S.M : OpenPartialHomeomorph S.M S.M) : S.M → S.M) p =
            ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p) := mfderiv_id
        rw [hid_d]
        apply eq_of_heq
        have h1 : HEq (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p)
            (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p)) := by
          rw [hd]; exact heq_of_eq_rec _ _
        exact h1.trans (HEq.symm (by
          exact heq_of_eq_rec _ _)))
    exact h
  exact period_of_axialFlow_eq_id_endRegion S (heq.mono (endRegion_subset_exterior S))

/-- Helper: a Lorentzian isometry fixing a spacelike hyperplane pointwise and preserving `timeOrient`
must also fix its unit timelike normal (hence equal the identity on the full tangent space). -/
private theorem isometry_fix_normal_of_fix_hyperplane (S : SmoothVacuumBlackHoleExterior)
    {f : S.M → S.M} {p : S.M}
    (hIsom : ∀ u v : TangentSpace 𝓘(ℝ, Coord5) p,
      S.g.form p (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p u)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p v) = S.g.form p u v)
    (hFut : S.g.form p (S.timeOrient.field p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p (S.timeOrient.field p)) < 0)
    (n : TangentSpace 𝓘(ℝ, Coord5) p) (hn_unit : S.g.form p n n = -1)
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    (ι : EX →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) p)
    (hdim : Module.finrank ℝ EX + 1 = Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord5) p))
    (hι_inj : Function.Injective ι)
    (hι_orth : ∀ v : EX, S.g.form p n (ι v) = 0)
    (hfix_ι : ∀ v : EX, mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p (ι v) = ι v) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p) := by
  let L := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p
  -- Every tangent vector decomposes as `c • n + ι v`
  have hdecomp : ∀ w : TangentSpace 𝓘(ℝ, Coord5) p,
      ∃ (c : ℝ) (v : EX), w = c • n + ι v := by
    intro w
    -- First show `LinearMap.range ι` has codimension 1 and does not contain `n`
    let U : Submodule ℝ (TangentSpace 𝓘(ℝ, Coord5) p) := LinearMap.range ι.toLinearMap
    let V : Submodule ℝ (TangentSpace 𝓘(ℝ, Coord5) p) := Submodule.span ℝ {n}
    have hdisj : Disjoint V U := by
      rw [Submodule.disjoint_def]
      intro x hxV hxU
      rw [Submodule.mem_span_singleton] at hxV
      rcases hxV with ⟨a, rfl⟩
      rcases hxU with ⟨v, hv⟩
      have h0 : S.g.form p n (a • n) = 0 := by rw [← hv]; exact hι_orth v
      rw [map_smul, smul_eq_mul, hn_unit] at h0
      have ha : a = 0 := by linarith
      simp [ha]
    have hdimU : Module.finrank ℝ U = Module.finrank ℝ EX :=
      LinearMap.finrank_range_of_inj hι_inj
    have hn_ne : n ≠ 0 := fun h => by rw [h, map_zero] at hn_unit; norm_num at hn_unit
    have hdimV : Module.finrank ℝ V = 1 := finrank_span_singleton hn_ne
    have hsup : V ⊔ U = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq V U
      rw [hdisj.eq_bot, finrank_bot, add_zero, hdimV, hdimU] at h1
      linarith
    have hw : w ∈ V ⊔ U := hsup.symm ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hw
    rcases hw with ⟨x, hxV, y, hyU, rfl⟩
    rw [Submodule.mem_span_singleton] at hxV
    rcases hxV with ⟨c, rfl⟩
    rcases hyU with ⟨v, rfl⟩
    exact ⟨c, v, rfl⟩
  -- `L n` is orthogonal to `range ι`, so `L n = a • n` with `a² = 1`
  obtain ⟨a, v₀, hLn⟩ := hdecomp (L n)
  have hv0_orth : ∀ v : EX, S.g.form p (ι v₀) (ι v) = 0 := by
    intro v
    have h1 : S.g.form p (L n) (ι v) = 0 := by
      rw [← hfix_ι v, hIsom, hι_orth v]
    rw [hLn, map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, hι_orth v, mul_zero, zero_add] at h1
    exact h1
  have hv0_zero : ι v₀ = 0 := by
    by_contra hne
    have hpos : 0 < S.g.form p (ι v₀) (ι v₀) :=
      ObserverFrame.positive_perpendicular S.g (by linarith : S.g.form p n n < 0) hne (hι_orth v₀)
    linarith [hv0_orth v₀]
  rw [hv0_zero, add_zero] at hLn
  have ha_sq : a ^ 2 = 1 := by
    have h1 : S.g.form p (L n) (L n) = -1 := by rw [hIsom, hn_unit]
    rw [hLn, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      hn_unit] at h1
    nlinarith
  -- Rule out `a = -1` using `hFut`
  have ha_eq : a = 1 := by
    rcases sq_eq_one_iff.mp ha_sq with h1 | hm1
    · exact h1
    · exfalso
      obtain ⟨c_t, v_t, ht⟩ := hdecomp (S.timeOrient.field p)
      have ht_tl : S.g.form p (S.timeOrient.field p) (S.timeOrient.field p) < 0 :=
        S.timeOrient.timelike p
      have hL_t : L (S.timeOrient.field p) = (-c_t) • n + ι v_t := by
        rw [ht, map_add, map_smul, hLn, hm1, hfix_ι]; simp
      have hg_tt : S.g.form p (S.timeOrient.field p) (S.timeOrient.field p) =
          -(c_t ^ 2) + S.g.form p (ι v_t) (ι v_t) := by
        rw [ht]
        simp only [map_add, map_smul, add_apply, smul_apply,
          smul_eq_mul, hn_unit, hι_orth, S.g.symmetric p (ι v_t) n]
        ring
      have hg_tLt : S.g.form p (S.timeOrient.field p) (L (S.timeOrient.field p)) =
          c_t ^ 2 + S.g.form p (ι v_t) (ι v_t) := by
        rw [hL_t, ht]
        simp only [map_add, map_smul, add_apply, smul_apply,
          smul_eq_mul, hn_unit, hι_orth, S.g.symmetric p (ι v_t) n]
        ring
      have hsp_nonneg : 0 ≤ S.g.form p (ι v_t) (ι v_t) := by
        by_cases hv : ι v_t = 0
        · simp [hv]
        · exact (ObserverFrame.positive_perpendicular S.g (by linarith : S.g.form p n n < 0)
            hv (hι_orth v_t)).le
      nlinarith [sq_nonneg c_t]
  rw [ha_eq, one_smul] at hLn
  ext w
  obtain ⟨c, v, rfl⟩ := hdecomp w
  change L (c • n + ι v) = c • n + ι v
  rw [map_add, map_smul, hLn, hfix_ι]

/-- Faithfulness of the linear isotropy representation on `S.SliceInt`:
if `axialSlice S θ₁ θ₂` fixes a point `q : S.SliceInt` and its tangent space `T_q SliceInt`,
then `(θ₁, θ₂) ∈ (2πℤ)²`. -/
theorem axialSlice_fix_tangent_imp_period (S : SmoothVacuumBlackHoleExterior)
    {θ₁ θ₂ : ℝ} {q : S.SliceInt}
    (hfix : axialSlice S θ₁ θ₂ q = q)
    (hd : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q =
      hfix ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord4) q)) :
    ∃ m n : ℤ, θ₁ = 2 * Real.pi * m ∧ θ₂ = 2 * Real.pi * n := by
  let p := S.sliceMarking.map q
  have hp_ext : p ∈ S.exterior := (S.sliceMarking_range ▸ Set.mem_range_self q).2
  have hfixM : S.axialFlow θ₁ θ₂ p = p := by
    rw [← sliceMarking_axialSlice, hfix]
  have hsm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (axialSlice S θ₁ θ₂) :=
    (axialSlice_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)
  have hfix_ι : ∀ v : TangentSpace 𝓘(ℝ, Coord4) q,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q v) =
      hfixM ▸ mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q v := by
    intro v
    have hcomp : S.sliceMarking.map ∘ axialSlice S θ₁ θ₂ = S.axialFlow θ₁ θ₂ ∘ S.sliceMarking.map :=
      funext (sliceMarking_axialSlice S θ₁ θ₂)
    have h1 := mfderiv_comp_apply q (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _)
      (hsm.mdifferentiable (by simp) _) v
    have h2 := mfderiv_comp_apply q ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _)
      (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _) v
    have h3 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (S.sliceMarking.map ∘ axialSlice S θ₁ θ₂) q v =
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂ ∘ S.sliceMarking.map) q v := by
      rw [hcomp]
    rw [h1, h2] at h3
    have haux : ∀ {q' : S.SliceInt} {p' : S.M} (hq' : q' = q) (hp' : p' = p)
        (D : TangentSpace 𝓘(ℝ, Coord4) q →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) q')
        (u : TangentSpace 𝓘(ℝ, Coord5) p'),
        HEq D (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord4) q)) →
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q' (D v) = u →
        HEq u (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q v) := by
      rintro _ _ rfl rfl D u hD hu
      have hD' := eq_of_heq hD
      subst hD'
      exact heq_of_eq hu.symm
    have hhd : HEq (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q)
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord4) q)) := by
      rw [hd]; exact heq_of_eq_rec _ _
    apply eq_of_heq
    exact (haux hfix hfixM _ _ hhd h3).trans
      (HEq.symm (by exact heq_of_eq_rec _ _))
  -- Apply `isometry_fix_normal_of_fix_hyperplane` after rewriting `hfixM`
  have hL_id : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p =
      hfixM ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p) := by
    have haux : ∀ {p' : S.M} (heq : p' = p)
        (f : S.M → S.M) (hfp : f p = p')
        (hIsom : ∀ u v, S.g.form p' (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p u)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p v) = S.g.form p u v)
        (hFut : S.g.form p' (S.timeOrient.field p')
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p (S.timeOrient.field p)) < 0)
        (hfix_ι' : ∀ v : TangentSpace 𝓘(ℝ, Coord4) q,
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q v) =
          heq ▸ mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q v),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p =
          heq ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p) := by
      rintro _ rfl f _ hIsom' hFut' hfix_ι''
      refine isometry_fix_normal_of_fix_hyperplane S hIsom' hFut'
        (S.sliceMarking.normal q) (S.sliceMarking.unit q)
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q)
        (by change Module.finrank ℝ Coord4 + 1 = Module.finrank ℝ Coord5; simp [Coord4, Coord5])
        (S.sliceMarking.embedded.isImmersion.mfderiv_injective (by simp) q)
        (S.sliceMarking.orth q) hfix_ι''
    exact haux hfixM (S.axialFlow θ₁ θ₂) rfl (S.axial_isom θ₁ θ₂ p)
      (axialFlow_preserves_timeOrient S θ₁ θ₂ p) hfix_ι
  exact axialFlow_fix_tangent_exterior_imp_period S hp_ext hfixM hL_id

/-- Faithfulness of the linear isotropy representation on the compact horizon `S.H`:
if `axialH S θ₁ θ₂` fixes a point `q : S.H` and its tangent space `T_q H`, then
`(θ₁, θ₂) ∈ (2πℤ)²`. -/
theorem axialH_fix_tangent_imp_period (S : SmoothVacuumBlackHoleExterior)
    {θ₁ θ₂ : ℝ} {q : S.H}
    (hfix : axialH S θ₁ θ₂ q = q)
    (hd : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) q =
      hfix ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Vec3) q)) :
    ∃ m n : ℤ, θ₁ = 2 * Real.pi * m ∧ θ₂ = 2 * Real.pi * n := by
  let x₀ : HorizonCylinder S.H := ((0 : ℝ), q)
  let p := S.horizonEmb q
  have hp_col : S.sliceCollar.map x₀ = p := S.sliceCollar_zero q
  have hfixM : S.axialFlow θ₁ θ₂ p = p := by
    rw [← horizonEmb_axialH, hfix]
  -- `S.axialFlow θ₁ θ₂` preserves `sliceCollar.map` with `id` on `ℝ` and `axialH θ₁ θ₂` on `S.H`
  let φH : HorizonCylinder S.H → HorizonCylinder S.H := fun x => (x.1, axialH S θ₁ θ₂ x.2)
  have hsmH : ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (axialH S θ₁ θ₂) :=
    (axialH_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)
  have hφH_sm : ContMDiff 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) ∞ φH := by
    rw [contMDiff_iff]
    refine ⟨continuous_fst.prodMk (hsmH.continuous.comp continuous_snd), fun x y => ?_⟩
    have hm := (contMDiff_iff.mp hsmH).2 x.2 y.2
    have hcomp : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 =>
        (z.1, (chartAt Vec3 y.2) (axialH S θ₁ θ₂ ((chartAt Vec3 x.2).symm z.2))))
        ((extChartAt 𝓘(ℝ, ℝ × Vec3) x).target ∩
          (extChartAt 𝓘(ℝ, ℝ × Vec3) x).symm ⁻¹' (φH ⁻¹' (extChartAt 𝓘(ℝ, ℝ × Vec3) y).source)) := by
      refine contDiff_fst.contDiffOn.prodMk (hm.comp contDiff_snd.contDiffOn ?_)
      rintro ⟨ρ, v⟩ ⟨hv1, hv2⟩
      exact ⟨⟨Set.mem_univ v, hv1.2.2⟩, ⟨hv2.1.2, Set.mem_univ _⟩⟩
    exact hcomp
  have hcol_comm : S.sliceCollar.map ∘ φH = S.axialFlow θ₁ θ₂ ∘ S.sliceCollar.map := by
    funext ⟨ρ, r⟩
    exact (S.sliceCollar_axial θ₁ θ₂ ρ r (axialH S θ₁ θ₂ r) (horizonEmb_axialH S θ₁ θ₂ r).symm).symm
  have hfix_col : φH x₀ = x₀ := Prod.ext rfl hfix
  -- Compute `mfderiv φH x₀` directly in the chart `(refl ℝ).prod (chartAt Vec3 q)`
  have hφH_d : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) φH x₀ =
      hfix_col ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀) := by
    let cH := chartAt Vec3 q
    have hcH : cH ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec3) ∞ S.H := IsManifold.chart_mem_maximalAtlas q
    have hqc : q ∈ cH.source := mem_chart_source Vec3 q
    let cP : OpenPartialHomeomorph (HorizonCylinder S.H) (ℝ × Vec3) :=
      chartAt (ℝ × Vec3) x₀
    have hcP_mem : cP ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × Vec3) ∞ (HorizonCylinder S.H) :=
      IsManifold.chart_mem_maximalAtlas x₀
    have hx0c : x₀ ∈ cP.source := mem_chart_source (ℝ × Vec3) x₀
    have haux_id : ∀ {x' : HorizonCylinder S.H} (hx' : x' = x₀)
        (T : TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀ →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × Vec3) x'),
        (∀ w, mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) (cP : HorizonCylinder S.H → ℝ × Vec3) x' (T w) =
          mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) (cP : HorizonCylinder S.H → ℝ × Vec3) x₀ w) →
        T = hx' ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀) := by
      rintro _ rfl T hT
      apply ContinuousLinearMap.ext; intro w
      exact (AtlasChart.deriv_invertible cP hcP_mem hx0c).injective (hT w)
    refine haux_id hfix_col _ fun w => ?_
    have hcomp_cP : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) (cP : HorizonCylinder S.H → ℝ × Vec3) (φH x₀)
        (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) φH x₀ w) =
        mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) ((cP : HorizonCylinder S.H → ℝ × Vec3) ∘ φH) x₀ w :=
      (mfderiv_comp_apply x₀
        ((contMDiffAt_of_mem_maximalAtlas hcP_mem (hfix_col.symm ▸ hx0c)).mdifferentiableAt (by simp))
        (hφH_sm.mdifferentiable (by simp) x₀) w).symm
    rw [hcomp_cP]
    let gH : Vec3 → Vec3 := fun v => cH (axialH S θ₁ θ₂ (cH.symm v))
    let gP : ℝ × Vec3 → ℝ × Vec3 := fun z => (z.1, gH z.2)
    have hgH_sm : ContDiffAt ℝ ∞ gH (cH q) := by
      have hcH_s : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (cH.symm : Vec3 → S.H) (cH q) :=
        contMDiffAt_symm_of_mem_maximalAtlas hcH (cH.map_source hqc)
      have hcH_f : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (cH : S.H → Vec3)
          (axialH S θ₁ θ₂ (cH.symm (cH q))) := by
        rw [cH.left_inv hqc, hfix]
        exact contMDiffAt_of_mem_maximalAtlas hcH hqc
      exact contMDiffAt_iff_contDiffAt.mp (hcH_f.comp (cH q) (hsmH.contMDiffAt.comp (cH q) hcH_s))
    have hgH_d : fderiv ℝ gH (cH q) = ContinuousLinearMap.id ℝ Vec3 := by
      have hcH_s : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (cH.symm : Vec3 → S.H) (cH q) :=
        contMDiffAt_symm_of_mem_maximalAtlas hcH (cH.map_source hqc)
      have hcH_f : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (cH : S.H → Vec3)
          (axialH S θ₁ θ₂ (cH.symm (cH q))) := by
        rw [cH.left_inv hqc, hfix]
        exact contMDiffAt_of_mem_maximalAtlas hcH hqc
      apply ContinuousLinearMap.ext; intro v
      have h1 : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) gH (cH q) v =
          mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH : S.H → Vec3) (axialH S θ₁ θ₂ (cH.symm (cH q)))
            (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) (cH.symm (cH q))
              (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH.symm : Vec3 → S.H) (cH q) v)) := by
        change mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ((cH : S.H → Vec3) ∘ (axialH S θ₁ θ₂ ∘ cH.symm)) (cH q) v = _
        have hm1 := mfderiv_comp_apply (cH q) (hcH_f.mdifferentiableAt (by simp))
          ((hsmH.mdifferentiable (by simp) _).comp (cH q) (hcH_s.mdifferentiableAt (by simp))) v
        have hm2 := mfderiv_comp_apply (cH q) (hsmH.mdifferentiable (by simp) _)
          (hcH_s.mdifferentiableAt (by simp)) v
        rw [hm1, hm2]
        rfl
      have h2 : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) gH (cH q) v = v := by
        rw [h1]
        have hleft : (cH : S.H → Vec3) ∘ (cH.symm : Vec3 → S.H) =ᶠ[𝓝 (cH q)] id :=
          Filter.mem_of_superset (cH.open_target.mem_nhds (cH.map_source hqc)) fun y hy => cH.right_inv hy
        have hqeq : cH.symm (cH q) = q := cH.left_inv hqc
        have hcid : mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH : S.H → Vec3) q
            (hqeq ▸ mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH.symm : Vec3 → S.H) (cH q) v) = v := by
          have hcm := congrArg (fun T => T v) (hleft.mfderiv_eq (I := 𝓘(ℝ, Vec3)) (I' := 𝓘(ℝ, Vec3)))
          rw [mfderiv_comp_apply (cH q)
            ((contMDiffAt_of_mem_maximalAtlas hcH (by rw [cH.left_inv hqc]; exact hqc)).mdifferentiableAt (by simp))
            (hcH_s.mdifferentiableAt (by simp)), mfderiv_id] at hcm
          have haux : ∀ {r : S.H} (hr : r = q) (u : TangentSpace 𝓘(ℝ, Vec3) r),
              mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH : S.H → Vec3) r u =
              mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH : S.H → Vec3) q (hr ▸ u) := by
            rintro _ rfl u; rfl
          rw [haux hqeq] at hcm
          have hcast : ∀ {a b : Vec3} (hab : a = b) (x : Vec3),
              (tangentSpaceCast 𝓘(ℝ, Vec3) a b) x = x := by
            rintro _ _ rfl x; rfl
          exact hcm.trans (hcast (cH.right_inv (cH.map_source hqc)).symm v)
        have haux2 : ∀ {r₁ r₂ : S.H} (h1' : r₁ = q) (h2' : r₂ = q)
            (u : TangentSpace 𝓘(ℝ, Vec3) r₁)
            (L : TangentSpace 𝓘(ℝ, Vec3) r₁ →L[ℝ] TangentSpace 𝓘(ℝ, Vec3) r₂),
            (h1' ▸ L : TangentSpace 𝓘(ℝ, Vec3) q →L[ℝ] TangentSpace 𝓘(ℝ, Vec3) r₂) =
              h2' ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Vec3) q) →
            mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH : S.H → Vec3) r₂ (L u) =
            mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (cH : S.H → Vec3) q (h1' ▸ u) := by
          rintro _ _ rfl rfl u _ rfl; rfl
        have hfix' : axialH S θ₁ θ₂ (cH.symm (cH q)) = q := by rw [hqeq, hfix]
        have hL' : (hqeq ▸ mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) (cH.symm (cH q)) :
            TangentSpace 𝓘(ℝ, Vec3) q →L[ℝ] TangentSpace 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂ (cH.symm (cH q)))) =
            hfix' ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Vec3) q) := by
          have haux3 : ∀ {r : S.H} (hr : r = q) (hf' : axialH S θ₁ θ₂ r = q),
              (hr ▸ mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂) r :
                TangentSpace 𝓘(ℝ, Vec3) q →L[ℝ] TangentSpace 𝓘(ℝ, Vec3) (axialH S θ₁ θ₂ r)) =
              hf' ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Vec3) q) := by
            rintro _ rfl _; exact hd
          exact haux3 hqeq hfix'
        rw [haux2 hqeq hfix' _ _ hL']
        exact hcid
      rw [mfderiv_eq_fderiv] at h2
      exact h2
    have hgP_d : HasFDerivAt gP (ContinuousLinearMap.id ℝ (ℝ × Vec3)) (cP x₀) := by
      have h1 : HasFDerivAt (fun z : ℝ × Vec3 => z.1) (ContinuousLinearMap.fst ℝ ℝ Vec3) (cP x₀) :=
        (ContinuousLinearMap.fst ℝ ℝ Vec3).hasFDerivAt
      have h2 : HasFDerivAt (fun z : ℝ × Vec3 => gH z.2)
          ((ContinuousLinearMap.id ℝ Vec3).comp (ContinuousLinearMap.snd ℝ ℝ Vec3)) (cP x₀) := by
        have hfd : HasFDerivAt gH (ContinuousLinearMap.id ℝ Vec3) (cH q) := by
          rw [← hgH_d]; exact (hgH_sm.differentiableAt (by simp)).hasFDerivAt
        exact hfd.comp (cP x₀) (ContinuousLinearMap.snd ℝ ℝ Vec3).hasFDerivAt
      have hp := h1.prodMk h2
      convert hp using 1
      apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; rfl
    have hev_cP : (cP : HorizonCylinder S.H → ℝ × Vec3) ∘ φH =ᶠ[𝓝 x₀]
        gP ∘ (cP : HorizonCylinder S.H → ℝ × Vec3) := by
      filter_upwards [cP.open_source.mem_nhds hx0c] with x hx
      have hx2 : x.2 ∈ cH.source := hx.2
      change (x.1, cH (axialH S θ₁ θ₂ x.2)) = (x.1, cH (axialH S θ₁ θ₂ (cH.symm (cH x.2))))
      rw [cH.left_inv hx2]
    have hmeq := congrArg (fun T => T w) (hev_cP.mfderiv_eq (I := 𝓘(ℝ, ℝ × Vec3)) (I' := 𝓘(ℝ, ℝ × Vec3)))
    change (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) ((cP : HorizonCylinder S.H → ℝ × Vec3) ∘ φH) x₀ w : ℝ × Vec3) =
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) (cP : HorizonCylinder S.H → ℝ × Vec3) x₀ w : ℝ × Vec3)
    rw [hmeq]
    have hcast : ∀ {a b : ℝ × Vec3} (hab : a = b) (u : TangentSpace 𝓘(ℝ, ℝ × Vec3) a),
        ((tangentSpaceCast 𝓘(ℝ, ℝ × Vec3) a b) u : ℝ × Vec3) = (u : ℝ × Vec3) := by
      rintro _ _ rfl u; rfl
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [hcast hev_cP.self_of_nhds.symm]
    have hcm := mfderiv_comp_apply x₀ hgP_d.differentiableAt.mdifferentiableAt
      ((contMDiffAt_of_mem_maximalAtlas hcP_mem hx0c).mdifferentiableAt (by simp)) w
    rw [hcm]
    change (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) gP (cP x₀)
      (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) (cP : HorizonCylinder S.H → ℝ × Vec3) x₀ w) : ℝ × Vec3) = _
    rw [mfderiv_eq_fderiv, hgP_d.fderiv]
    rfl
  -- Hence `mfderiv (S.axialFlow θ₁ θ₂) p` fixes the full 4D tangent space of `sliceCollar`
  have hfixM_col : S.axialFlow θ₁ θ₂ (S.sliceCollar.map x₀) = S.sliceCollar.map x₀ := by
    rw [hp_col]; exact hfixM
  have hfix_ι : ∀ v : TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (S.sliceCollar.map x₀)
        (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀ v) =
      hfixM_col ▸ mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀ v := by
    intro v
    have h1 := mfderiv_comp_apply x₀
      (S.sliceCollar.embedded.contMDiff.mdifferentiable (by simp) _)
      (hφH_sm.mdifferentiable (by simp) _) v
    have h2 := mfderiv_comp_apply x₀
      ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _)
      (S.sliceCollar.embedded.contMDiff.mdifferentiable (by simp) _) v
    have h3 : mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) (S.sliceCollar.map ∘ φH) x₀ v =
        mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂ ∘ S.sliceCollar.map) x₀ v := by
      rw [hcol_comm]
    rw [h1, h2] at h3
    have haux : ∀ {x' : HorizonCylinder S.H} {p' : S.M} (hx' : x' = x₀) (hp' : p' = S.sliceCollar.map x₀)
        (D : TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀ →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × Vec3) x')
        (u : TangentSpace 𝓘(ℝ, Coord5) p'),
        HEq D (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀)) →
        mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x' (D v) = u →
        HEq u (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀ v) := by
      rintro _ _ rfl rfl D u hD hu
      have hD' := eq_of_heq hD
      subst hD'
      exact heq_of_eq hu.symm
    have hhd : HEq (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, ℝ × Vec3) φH x₀)
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀)) := by
      rw [hφH_d]; exact heq_of_eq_rec _ _
    apply eq_of_heq
    exact (haux hfix_col hfixM_col _ _ hhd h3).trans
      (HEq.symm (by exact heq_of_eq_rec _ _))
  -- Deduce `mfderiv (S.axialFlow θ₁ θ₂) p = id` on `T_p M`
  have hL_id : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (S.sliceCollar.map x₀) =
      hfixM_col ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) (S.sliceCollar.map x₀)) := by
    have haux : ∀ {p' : S.M} (heq : p' = S.sliceCollar.map x₀)
        (f : S.M → S.M)
        (hIsom : ∀ u v, S.g.form p' (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f (S.sliceCollar.map x₀) u)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f (S.sliceCollar.map x₀) v) =
          S.g.form (S.sliceCollar.map x₀) u v)
        (hFut : S.g.form p' (S.timeOrient.field p')
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f (S.sliceCollar.map x₀)
            (S.timeOrient.field (S.sliceCollar.map x₀))) < 0)
        (hfix_ι' : ∀ v : TangentSpace 𝓘(ℝ, ℝ × Vec3) x₀,
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f (S.sliceCollar.map x₀)
            (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀ v) =
          heq ▸ mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀ v),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f (S.sliceCollar.map x₀) =
          heq ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) (S.sliceCollar.map x₀)) := by
      rintro _ rfl f hIsom' hFut' hfix_ι''
      refine isometry_fix_normal_of_fix_hyperplane S hIsom' hFut'
        (S.sliceCollar.normal x₀) (S.sliceCollar.unit x₀)
        (mfderiv 𝓘(ℝ, ℝ × Vec3) 𝓘(ℝ, Coord5) S.sliceCollar.map x₀)
        (by change Module.finrank ℝ (ℝ × Vec3) + 1 = Module.finrank ℝ Coord5; simp [Vec3, Coord5])
        (S.sliceCollar.embedded.isImmersion.mfderiv_injective (by simp) x₀)
        (S.sliceCollar.orth x₀) hfix_ι''
    exact haux hfixM_col (S.axialFlow θ₁ θ₂) (S.axial_isom θ₁ θ₂ _)
      (axialFlow_preserves_timeOrient S θ₁ θ₂ _) hfix_ι
  -- By local isometry rigidity, `S.axialFlow θ₁ θ₂ = id` on an open neighborhood `W` of `p`
  have hgerm : S.axialFlow θ₁ θ₂ =ᶠ[𝓝 (S.sliceCollar.map x₀)] id :=
    MGHD.localIsometry_agrees_of_first_jet
      (axialFlow_isLocalIsometry S θ₁ θ₂) (id_isLocalIsometry S)
      (mem_univ _) (mem_univ _) hfixM_col
      (by
        have hid_d : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5)
            ((OpenPartialHomeomorph.refl S.M : OpenPartialHomeomorph S.M S.M) : S.M → S.M)
            (S.sliceCollar.map x₀) =
            ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) (S.sliceCollar.map x₀)) := mfderiv_id
        rw [hid_d]
        apply eq_of_heq
        have h1 : HEq (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) (S.sliceCollar.map x₀))
            (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) (S.sliceCollar.map x₀))) := by
          rw [hL_id]; exact heq_of_eq_rec _ _
        exact h1.trans (HEq.symm (by
          exact heq_of_eq_rec _ _)))
  -- Pick small `ρ > 0` with `S.sliceCollar.map (ρ, q) ∈ W ∩ S.exterior`
  obtain ⟨W, hWsub, hWo, hpW⟩ := mem_nhds_iff.mp hgerm
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp (hWo.preimage
    (S.sliceCollar.embedded.contMDiff.continuous.comp
      (show Continuous (fun ρ : ℝ => ((ρ, q) : HorizonCylinder S.H)) from
        continuous_id.prodMk continuous_const))) 0 hpW
  let ρ := δ / 2
  have hρpos : 0 < ρ := half_pos hδpos
  have hρ_mem : S.sliceCollar.map ((ρ, q) : HorizonCylinder S.H) ∈ W := hδsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρpos]; dsimp only [ρ]; linarith)
  have hρ_ext : S.sliceCollar.map ((ρ, q) : HorizonCylinder S.H) ∈ S.exterior :=
    S.sliceCollar_pos_mem_exterior ρ q hρpos
  have hgerm_ρ : S.axialFlow θ₁ θ₂ =ᶠ[𝓝 (S.sliceCollar.map ((ρ, q) : HorizonCylinder S.H))] id :=
    Filter.mem_of_superset (hWo.mem_nhds hρ_mem) hWsub
  have hfix_ρ : S.axialFlow θ₁ θ₂ (S.sliceCollar.map ((ρ, q) : HorizonCylinder S.H)) =
      S.sliceCollar.map ((ρ, q) : HorizonCylinder S.H) :=
    hgerm_ρ.self_of_nhds
  have hd_ρ : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂)
        (S.sliceCollar.map ((ρ, q) : HorizonCylinder S.H)) =
      hfix_ρ ▸ ContinuousLinearMap.id ℝ
        (TangentSpace 𝓘(ℝ, Coord5) (S.sliceCollar.map ((ρ, q) : HorizonCylinder S.H))) := by
    have h1 := hgerm_ρ.mfderiv_eq (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5))
    have haux : ∀ {p₁ p₂ : S.M} (heq : p₁ = p₂)
        (L₁ : TangentSpace 𝓘(ℝ, Coord5) p₂ →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) p₁),
        L₁ = (tangentSpaceCast 𝓘(ℝ, Coord5) p₂ p₁).toContinuousLinearMap.comp
          (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p₂)) →
        L₁ = heq ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p₂) := by
      rintro _ _ rfl _ h
      rw [h]
      apply ContinuousLinearMap.ext
      intro v
      rfl
    exact haux hfix_ρ _ (by simpa [mfderiv_id] using h1)
  exact axialFlow_fix_tangent_exterior_imp_period S hρ_ext hfix_ρ hd_ρ

/-- If a smooth 1-parameter flow has vanishing generator at `p` and commutes with itself, it
fixes `p` for all parameter values. -/
theorem flow_fix_of_generator_zero (S : SmoothVacuumBlackHoleExterior)
    (Ψ : ℝ → S.M → S.M)
    (hSm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
      (fun x : ℝ × S.M => Ψ x.1 x.2))
    (hZero : ∀ p, Ψ 0 p = p)
    (hAdd : ∀ a b p, Ψ (a + b) p = Ψ a (Ψ b p))
    {p : S.M} (h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s => Ψ s p) 0 (1 : ℝ) = 0) :
    ∀ t : ℝ, Ψ t p = p := by
  let A : Set ℝ := {t : ℝ | Ψ t p = p}
  have hcont : Continuous (fun t : ℝ => Ψ t p) :=
    hSm.continuous.comp (continuous_id.prodMk continuous_const)
  have hA_closed : IsClosed A := isClosed_eq hcont continuous_const
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    let c := chartAt Coord5 p
    have hpc : p ∈ c.source := mem_chart_source Coord5 p
    have hmem : ∀ᶠ t in 𝓝 t₀, Ψ t p ∈ c.source :=
      hcont.continuousAt.eventually (c.open_source.mem_nhds (by
        change Ψ t₀ p ∈ c.source; rw [ht₀]; exact hpc))
    obtain ⟨ε, hεpos, hεsub⟩ := Metric.eventually_nhds_iff.mp hmem
    -- On `Metric.ball t₀ ε`, the coordinate curve `t ↦ c (Ψ t p)` has derivative `0` everywhere
    have hderiv_zero : ∀ t ∈ Metric.ball t₀ ε, deriv (fun s => c (Ψ s p)) t = 0 := by
      intro t ht
      have ht_src : Ψ t p ∈ c.source := hεsub ht
      have hcomp : (fun s => c (Ψ s p)) =
          (c : S.M → Coord5) ∘ (Ψ t) ∘ (fun u => Ψ u p) ∘ (fun s => s - t) := by
        funext s; simp only [Function.comp_apply, ← hAdd, add_sub_cancel]
      have hd_sub : HasFDerivAt (fun s : ℝ => s - t) (ContinuousLinearMap.id ℝ ℝ) t :=
        (hasFDerivAt_id t).sub_const t
      have hd_orb : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun u => Ψ u p) (t - t) :=
        (hSm.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _
      have hd_Ψt : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Ψ t) (Ψ (t - t) p) :=
        (hSm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _
      have hd_c : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (c : S.M → Coord5) (Ψ t (Ψ (t - t) p)) := by
        rw [sub_self, hZero]
        exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ∞) p) ht_src).mdifferentiableAt (by simp)
      have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s => c (Ψ s p)) t (1 : ℝ) = 0 := by
        have hc1 := mfderiv_comp_apply (g := (c : S.M → Coord5) ∘ Ψ t ∘ fun u => Ψ u p)
          (f := fun s : ℝ => s - t) t
          (hd_c.comp (t - t) (hd_Ψt.comp (t - t) hd_orb))
          hd_sub.differentiableAt.mdifferentiableAt (1 : ℝ)
        have hc2 := mfderiv_comp_apply (g := (c : S.M → Coord5) ∘ Ψ t) (f := fun u => Ψ u p)
          (t - t) (hd_c.comp (Ψ (t - t) p) hd_Ψt) hd_orb
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - t) t (1 : ℝ))
        have hc3 := mfderiv_comp_apply (g := (c : S.M → Coord5)) (f := Ψ t) (Ψ (t - t) p) hd_c hd_Ψt
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun u => Ψ u p) (t - t)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - t) t (1 : ℝ)))
        have hs1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s - t) t (1 : ℝ) = (1 : ℝ) := by
          rw [mfderiv_eq_fderiv, hd_sub.fderiv]; rfl
        rw [hcomp]
        refine hc1.trans (hc2.trans (hc3.trans ?_))
        rw [hs1, sub_self, h0, map_zero, map_zero]
      have hd_all : DifferentiableAt ℝ (fun s => c (Ψ s p)) t := by
        have hcm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun s => c (Ψ s p)) t :=
          (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ∞) p) ht_src).comp t
            ((hSm.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt)
        exact (contMDiffAt_iff_contDiffAt.mp hcm).differentiableAt (by simp)
      rw [hd_all.hasFDerivAt.hasDerivAt.deriv]
      rw [mfderiv_eq_fderiv] at hm
      exact hm
    obtain ⟨a₀, ha₀⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball t₀ ε).isPreconnected
      (fun s hs => by
        have hs_src : Ψ s p ∈ c.source := hεsub hs
        have hm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun u => c (Ψ u p)) s :=
          (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ∞) p) hs_src).comp s
            ((hSm.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt)
        exact ((contMDiffAt_iff_contDiffAt.mp hm).differentiableAt (by simp)).differentiableWithinAt)
      hderiv_zero
    have hconst : ∀ t ∈ Metric.ball t₀ ε, c (Ψ t p) = c (Ψ t₀ p) := fun t ht =>
      (ha₀ t ht).trans (ha₀ t₀ (Metric.mem_ball_self hεpos)).symm
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hεpos) fun t ht => ?_
    have hc_eq : c (Ψ t p) = c p := (hconst t ht).trans (by rw [ht₀])
    exact c.injOn (hεsub ht) hpc hc_eq
  have h0_mem : (0 : ℝ) ∈ A := hZero p
  have hAu : A = Set.univ :=
    isClopen_iff.mp ⟨hA_closed, hA_open⟩ |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0_mem⟩)
  intro t
  have htA : t ∈ A := hAu.symm ▸ Set.mem_univ t
  exact htA

theorem axialFlow_fix_of_Φ_zero (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (h1 : S.Φ₁ p = 0) (h2 : S.Φ₂ p = 0) (θ₁ θ₂ : ℝ) :
    S.axialFlow θ₁ θ₂ p = p := by
  have hf1 : ∀ t : ℝ, S.axialFlow t 0 p = p :=
    flow_fix_of_generator_zero S (fun θ q => S.axialFlow θ 0 q)
      (S.axial_smooth.comp ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd))
      S.axial_zero (fun a b q => by simpa using S.axial_add a 0 b 0 q)
      (by rwa [← S.Φ₁_gen])
  have hf2 : ∀ t : ℝ, S.axialFlow 0 t p = p :=
    flow_fix_of_generator_zero S (fun θ q => S.axialFlow 0 θ q)
      (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd))
      S.axial_zero (fun a b q => by simpa using S.axial_add 0 a 0 b q)
      (by rwa [← S.Φ₂_gen])
  calc S.axialFlow θ₁ θ₂ p = S.axialFlow (θ₁ + 0) (0 + θ₂) p := by simp
    _ = S.axialFlow θ₁ 0 (S.axialFlow 0 θ₂ p) := S.axial_add θ₁ 0 0 θ₂ p
    _ = p := by rw [hf2 θ₂, hf1 θ₁]

/-- Construct an orthonormal basis for any finite-dimensional real vector space equipped with
a symmetric positive-definite bilinear form. -/
theorem exists_orthonormalBasis_of_posDef {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hSymm : ∀ u v, B u v = B v u)
    (hPos : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun u v => B u v
      conj_inner_symm := fun u v => by simp [hSymm u v]
      re_inner_nonneg := fun v => by
        by_cases hv : v = 0
        · simp [hv]
        · exact (hPos v hv).le
      definite := fun v hv => by
        by_contra hne
        exact (hPos v hne).ne' hv
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  let ob := stdOrthonormalBasis ℝ V
  refine ⟨ob.toBasis, fun i j => ?_⟩
  have h := orthonormal_iff_ite.mp ob.orthonormal i j
  exact h

/-- Continuous `O(3)`-valued representation of `ℝ × ℝ` sending `(0, 0) ↦ 1` lands in `SO(3)`. -/
private theorem isSO3_of_continuous_orth_rep (ρ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hcont : Continuous ρ)
    (horth : ∀ x, (ρ x)ᵀ * ρ x = 1)
    (h0 : ρ (0, 0) = 1) :
    ∀ x, OrbitSpace.IsSO3 (ρ x) := by
  intro x
  refine ⟨horth x, ?_⟩
  have hdet_sq : ∀ y, (ρ y).det ^ 2 = 1 := fun y => by
    have h1 := congrArg Matrix.det (horth y)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    nlinarith
  have hdet_cont : Continuous (fun y => (ρ y).det) :=
    (continuous_id.matrix_det).comp hcont
  let S1 : Set (ℝ × ℝ) := {y | (ρ y).det = 1}
  let Sm1 : Set (ℝ × ℝ) := {y | (ρ y).det = -1}
  have hcl1 : IsClosed S1 := isClosed_eq hdet_cont continuous_const
  have hclm1 : IsClosed Sm1 := isClosed_eq hdet_cont continuous_const
  have hunion : S1 ∪ Sm1 = Set.univ := by
    ext y; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S1, Sm1]
    exact sq_eq_one_iff.mp (hdet_sq y)
  have hdisj : Disjoint S1 Sm1 := Set.disjoint_left.mpr fun y h1 hm1 => by
    change (ρ y).det = 1 at h1
    change (ρ y).det = -1 at hm1
    linarith
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ S1 := by simp [S1, h0]
  have hopen1 : IsOpen S1 := by
    have : S1 = Sm1ᶜ := by
      ext y; constructor
      · intro h1 hm1; exact Set.disjoint_left.mp hdisj h1 hm1
      · intro hnm1
        rcases sq_eq_one_iff.mp (hdet_sq y) with h1 | hm1
        · exact h1
        · exact absurd hm1 hnm1
    rw [this]; exact hclm1.isOpen_compl
  have hS1_univ : S1 = Set.univ :=
    isClopen_iff.mp ⟨hcl1, hopen1⟩ |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨(0, 0), h0_mem⟩)
  have hxS1 : x ∈ S1 := hS1_univ.symm ▸ Set.mem_univ x
  exact hxS1

/-- Linear isotropy operator `d(act (2π x.1) (2π x.2))_{q₀}` at a fixed point `q₀` of a smooth
`U(1)²`-action on a manifold `B`. -/
private noncomputable def torusIsotropyCLM
    (EB : Type*) {B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B]
    (act : ℝ → ℝ → B → B) (q₀ : B) (hfix : ∀ θ₁ θ₂, act θ₁ θ₂ q₀ = q₀) (x : ℝ × ℝ) :
    TangentSpace 𝓘(ℝ, EB) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, EB) q₀ :=
  (hfix (2 * Real.pi * x.1) (2 * Real.pi * x.2)).symm ▸
    mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act (2 * Real.pi * x.1) (2 * Real.pi * x.2)) q₀

private theorem torusIsotropyCLM_isom
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [CompleteSpace EB] [FiniteDimensional ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
    (gB : PseudoRiemannianMetric 𝓘(ℝ, EB) B)
    (act : ℝ → ℝ → B → B) (q₀ : B) (hfix : ∀ θ₁ θ₂, act θ₁ θ₂ q₀ = q₀)
    (hIsom : ∀ θ₁ θ₂ u v, gB.form (act θ₁ θ₂ q₀)
      (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act θ₁ θ₂) q₀ u)
      (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act θ₁ θ₂) q₀ v) = gB.form q₀ u v)
    (x : ℝ × ℝ) (u v : TangentSpace 𝓘(ℝ, EB) q₀) :
    gB.form q₀ (torusIsotropyCLM EB act q₀ hfix x u) (torusIsotropyCLM EB act q₀ hfix x v) =
      gB.form q₀ u v := by
  have haux : ∀ {r : B} (hr : r = q₀)
      (f : TangentSpace 𝓘(ℝ, EB) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, EB) r),
      gB.form r (f u) (f v) = gB.form q₀ u v →
      gB.form q₀ ((hr.symm ▸ f : TangentSpace 𝓘(ℝ, EB) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, EB) q₀) u)
        ((hr.symm ▸ f : TangentSpace 𝓘(ℝ, EB) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, EB) q₀) v) =
        gB.form q₀ u v := by
    rintro _ rfl _ h; exact h
  exact haux (hfix _ _) _ (hIsom _ _ u v)

private theorem torusIsotropyCLM_zero
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B]
    (act : ℝ → ℝ → B → B) (q₀ : B) (hfix : ∀ θ₁ θ₂, act θ₁ θ₂ q₀ = q₀)
    (hZero : ∀ r, act 0 0 r = r) :
    torusIsotropyCLM EB act q₀ hfix (0, 0) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EB) q₀) := by
  apply ContinuousLinearMap.ext; intro v
  change @Eq EB (torusIsotropyCLM EB act q₀ hfix (0, 0) v) v
  rw [torusIsotropyCLM, transport_clm_apply (hfix _ _)]
  have hfun : act (2 * Real.pi * 0) (2 * Real.pi * 0) = id := by
    simp only [mul_zero]; exact funext hZero
  have hmf : ∀ {f : B → B}, f = id → @Eq EB (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) f q₀ v) v := by
    rintro _ rfl; rw [mfderiv_id]; rfl
  exact hmf hfun

private theorem torusIsotropyCLM_add
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B]
    (act : ℝ → ℝ → B → B) (q₀ : B) (hfix : ∀ θ₁ θ₂, act θ₁ θ₂ q₀ = q₀)
    (hAdd : ∀ a₁ a₂ b₁ b₂ r, act (a₁ + b₁) (a₂ + b₂) r = act a₁ a₂ (act b₁ b₂ r))
    (hDiff : ∀ θ₁ θ₂, MDifferentiableAt 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act θ₁ θ₂) q₀)
    (x y : ℝ × ℝ) :
    torusIsotropyCLM EB act q₀ hfix (x + y) =
      (torusIsotropyCLM EB act q₀ hfix x).comp (torusIsotropyCLM EB act q₀ hfix y) := by
  apply ContinuousLinearMap.ext; intro v
  change @Eq EB (torusIsotropyCLM EB act q₀ hfix (x + y) v)
    (torusIsotropyCLM EB act q₀ hfix x (torusIsotropyCLM EB act q₀ hfix y v))
  rw [torusIsotropyCLM, transport_clm_apply (hfix _ _),
    torusIsotropyCLM, transport_clm_apply (hfix _ _)]
  have hcomp : act (2 * Real.pi * (x + y).1) (2 * Real.pi * (x + y).2) =
      act (2 * Real.pi * x.1) (2 * Real.pi * x.2) ∘
      act (2 * Real.pi * y.1) (2 * Real.pi * y.2) := by
    funext r; simp only [Prod.fst_add, Prod.snd_add, Function.comp_apply, mul_add, hAdd]
  have hfy : MDifferentiableAt 𝓘(ℝ, EB) 𝓘(ℝ, EB)
      (act (2 * Real.pi * x.1) (2 * Real.pi * x.2))
      (act (2 * Real.pi * y.1) (2 * Real.pi * y.2) q₀) := by
    rw [hfix]; exact hDiff _ _
  have hmf : ∀ {f : B → B},
      f = act (2 * Real.pi * x.1) (2 * Real.pi * x.2) ∘ act (2 * Real.pi * y.1) (2 * Real.pi * y.2) →
      @Eq EB (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) f q₀ v)
        (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act (2 * Real.pi * x.1) (2 * Real.pi * x.2)) q₀
          (torusIsotropyCLM EB act q₀ hfix y v)) := by
    rintro _ rfl
    rw [mfderiv_comp_apply q₀ hfy (hDiff _ _) v]
    exact mfderiv_apply_coe_eq_of_point_eq (act (2 * Real.pi * x.1) (2 * Real.pi * x.2))
      (hfix _ _) _ _ (transport_clm_apply (hfix _ _) _ v).symm
  exact hmf hcomp

private theorem torusIsotropyCLM_per
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B]
    (act : ℝ → ℝ → B → B) (q₀ : B) (hfix : ∀ θ₁ θ₂, act θ₁ θ₂ q₀ = q₀)
    (hPer₁ : ∀ θ₁ θ₂ r, act (θ₁ + 2 * Real.pi) θ₂ r = act θ₁ θ₂ r)
    (hPer₂ : ∀ θ₁ θ₂ r, act θ₁ (θ₂ + 2 * Real.pi) r = act θ₁ θ₂ r)
    (x : ℝ × ℝ) (m n : ℤ) :
    torusIsotropyCLM EB act q₀ hfix (x.1 + m, x.2 + n) = torusIsotropyCLM EB act q₀ hfix x := by
  have hp1 : ∀ (k : ℤ) (a b : ℝ) (r : B), act (a + 2 * Real.pi * k) b r = act a b r := by
    intro k a b r
    induction k with
    | zero => simp
    | succ k ih =>
      have h : a + 2 * Real.pi * (((k : ℤ) + 1 : ℤ) : ℝ) = (a + 2 * Real.pi * ((k : ℤ) : ℝ)) + 2 * Real.pi := by
        push_cast; ring
      rw [h, hPer₁, ih]
    | pred k ih =>
      have h : a + 2 * Real.pi * ((-(k : ℤ) - 1 : ℤ) : ℝ) + 2 * Real.pi =
          a + 2 * Real.pi * ((-(k : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [← hPer₁, h, ih]
  have hp2 : ∀ (k : ℤ) (a b : ℝ) (r : B), act a (b + 2 * Real.pi * k) r = act a b r := by
    intro k a b r
    induction k with
    | zero => simp
    | succ k ih =>
      have h : b + 2 * Real.pi * (((k : ℤ) + 1 : ℤ) : ℝ) = (b + 2 * Real.pi * ((k : ℤ) : ℝ)) + 2 * Real.pi := by
        push_cast; ring
      rw [h, hPer₂, ih]
    | pred k ih =>
      have h : b + 2 * Real.pi * ((-(k : ℤ) - 1 : ℤ) : ℝ) + 2 * Real.pi =
          b + 2 * Real.pi * ((-(k : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [← hPer₂, h, ih]
  have hfun : act (2 * Real.pi * (x.1 + m)) (2 * Real.pi * (x.2 + n)) =
      act (2 * Real.pi * x.1) (2 * Real.pi * x.2) := by
    funext r; rw [mul_add, mul_add, hp1, hp2]
  apply ContinuousLinearMap.ext; intro v
  change @Eq EB (torusIsotropyCLM EB act q₀ hfix (x.1 + m, x.2 + n) v)
    (torusIsotropyCLM EB act q₀ hfix x v)
  rw [torusIsotropyCLM, transport_clm_apply (hfix _ _),
    torusIsotropyCLM, transport_clm_apply (hfix _ _)]
  have hmf : ∀ {f : B → B}, f = act (2 * Real.pi * x.1) (2 * Real.pi * x.2) →
      @Eq EB (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) f q₀ v)
        (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act (2 * Real.pi * x.1) (2 * Real.pi * x.2)) q₀ v) := by
    rintro _ rfl; rfl
  exact hmf hfun

private theorem torusIsotropyCLM_continuous
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
    (act : ℝ → ℝ → B → B)
    (hSmooth : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB) ∞
      (fun z : (ℝ × ℝ) × B => act z.1.1 z.1.2 z.2))
    (q₀ : B) (hfix : ∀ θ₁ θ₂, act θ₁ θ₂ q₀ = q₀)
    (v : TangentSpace 𝓘(ℝ, EB) q₀) :
    Continuous (fun x : ℝ × ℝ => torusIsotropyCLM EB act q₀ hfix x v) := by
  rw [continuous_iff_continuousAt]; intro x₀
  let F : (ℝ × ℝ) × B → B := fun z => act (2 * Real.pi * z.1.1) (2 * Real.pi * z.1.2) z.2
  have hF_sm : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB) ∞ F :=
    hSmooth.comp
      ((((contDiff_const.mul contDiff_id).contMDiff.comp (contMDiff_fst.comp contMDiff_fst)).prodMk
        ((contDiff_const.mul contDiff_id).contMDiff.comp (contMDiff_snd.comp contMDiff_fst))).prodMk
        contMDiff_snd)
  let trB := trivializationAt EB (TangentSpace 𝓘(ℝ, EB)) q₀
  let trP := trivializationAt ((ℝ × ℝ) × EB)
    (TangentSpace ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB))) (x₀, q₀)
  have hcoord : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ((ℝ × ℝ) × EB) →L[ℝ] EB) ∞
      (fun x => inTangentCoordinates ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB)
        (fun y : ℝ × ℝ => (y, q₀)) (fun y : ℝ × ℝ => F (y, q₀))
        (fun y => mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB) F (y, q₀)) x₀ x) x₀ :=
    ((hF_sm.contMDiffAt (x := (x₀, q₀))).mfderiv_const (m := ∞) (by simp)).comp x₀
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
  let v0 : (ℝ × ℝ) × EB := (((0 : ℝ), (0 : ℝ)), (v : EB))
  have htr_cont : ContinuousAt (fun x : ℝ × ℝ =>
      (trB.continuousLinearEquivAt ℝ q₀
        (mem_baseSet_trivializationAt EB (TangentSpace 𝓘(ℝ, EB)) q₀)).symm
        ((inTangentCoordinates ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB)
          (fun y : ℝ × ℝ => (y, q₀)) (fun y : ℝ × ℝ => F (y, q₀))
          (fun y => mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB) F (y, q₀)) x₀ x) v0)) x₀ :=
    (trB.continuousLinearEquivAt ℝ q₀ _).symm.continuous.continuousAt.comp
      (hcoord.continuousAt.clm_apply continuousAt_const)
  refine htr_cont.congr (Filter.Eventually.of_forall fun x => ?_)
  have hmemP : (x, q₀) ∈ trP.baseSet := by
    change (x, q₀) ∈ ((chartAt ℝ x₀.1).source ×ˢ (chartAt ℝ x₀.2).source) ×ˢ (chartAt EB q₀).source
    exact ⟨⟨mem_univ _, mem_univ _⟩, mem_chart_source EB q₀⟩
  have hFxq : F (x, q₀) = q₀ := hfix _ _
  have hFx0 : F (x₀, q₀) = q₀ := hfix _ _
  have hmemB' : F (x, q₀) ∈ (trivializationAt EB (TangentSpace 𝓘(ℝ, EB)) (F (x₀, q₀))).baseSet := by
    rw [hFxq, hFx0]; exact mem_baseSet_trivializationAt EB (TangentSpace 𝓘(ℝ, EB)) q₀
  change (trB.continuousLinearEquivAt ℝ q₀ _).symm
    ((ContinuousLinearMap.inCoordinates ((ℝ × ℝ) × EB)
      (TangentSpace ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB))) EB (TangentSpace 𝓘(ℝ, EB))
      (x₀, q₀) (x, q₀) (F (x₀, q₀)) (F (x, q₀))
      (mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB) F (x, q₀))) v0) =
    torusIsotropyCLM EB act q₀ hfix x v
  rw [ContinuousLinearMap.inCoordinates_eq hmemP hmemB']
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hsymmP : ((trivializationAt ((ℝ × ℝ) × EB)
      (TangentSpace ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB))) (x₀, q₀)).continuousLinearEquivAt ℝ
      (x, q₀) hmemP).symm v0 = (((0 : ℝ), (0 : ℝ)), v) := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact (trivializationAt_prod_same_second (IX := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (by ext ⟨a, b⟩; simp [ModelWithCorners.prod])
      (fun _ _ => ⟨rfl, rfl⟩) x₀ x q₀ (0, 0) v).symm
  rw [hsymmP]
  have htan : mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) 𝓘(ℝ, EB) F (x, q₀) (((0 : ℝ), (0 : ℝ)), v) =
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act (2 * Real.pi * x.1) (2 * Real.pi * x.2)) q₀ v := by
    have hcomp : act (2 * Real.pi * x.1) (2 * Real.pi * x.2) = F ∘ (fun r : B => (x, r)) := rfl
    have hpair_sm : ContMDiff 𝓘(ℝ, EB) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, EB)) ∞
        (fun r : B => (x, r)) := contMDiff_const.prodMk contMDiff_id
    rw [hcomp, mfderiv_comp_apply q₀ (hF_sm.mdifferentiable (by simp) _)
      (hpair_sm.mdifferentiable (by simp) _)]
    congr 1
    have hp := mfderiv_prodMk (I := 𝓘(ℝ, EB)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, EB))
      (x := q₀) (f := fun _ : B => x) (g := fun r : B => r)
      ((contMDiffAt_const (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiffAt_id (n := ∞)).mdifferentiableAt (by simp))
    rw [hp]
    change (((0 : ℝ), (0 : ℝ)), v) =
      (mfderiv 𝓘(ℝ, EB) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun _ : B => x) q₀ v,
       mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (fun r : B => r) q₀ v)
    rw [mfderiv_const]
    change (((0 : ℝ), (0 : ℝ)), v) = (((0 : ℝ), (0 : ℝ)), mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) id q₀ v)
    rw [mfderiv_id]; rfl
  rw [htan]
  have haux : ∀ {r r₀ : B} (hr : r = q₀) (hr0 : r₀ = q₀)
      (hrmem : r ∈ (trivializationAt EB (TangentSpace 𝓘(ℝ, EB)) r₀).baseSet)
      (u : TangentSpace 𝓘(ℝ, EB) r),
      @Eq EB ((trB.continuousLinearEquivAt ℝ q₀ (mem_baseSet_trivializationAt EB (TangentSpace 𝓘(ℝ, EB)) q₀)).symm
        (((trivializationAt EB (TangentSpace 𝓘(ℝ, EB)) r₀).continuousLinearEquivAt ℝ r hrmem) u)) u := by
    intro r r₀ hr hr0 hrmem u
    subst r; subst r₀
    exact congrArg (fun z : TangentSpace 𝓘(ℝ, EB) q₀ => (z : EB))
      ((trB.continuousLinearEquivAt ℝ q₀ _).symm_apply_apply u)
  change @Eq EB _ _
  exact (haux hFxq hFx0 hmemB' _).trans (transport_clm_apply (hfix _ _) _ v).symm

private theorem torusIsotropyCLM_eq_id_imp
    {EB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace B] [ChartedSpace EB B]
    (act : ℝ → ℝ → B → B) (q₀ : B) (hfix : ∀ θ₁ θ₂, act θ₁ θ₂ q₀ = q₀) (x : ℝ × ℝ)
    (h : torusIsotropyCLM EB act q₀ hfix x = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EB) q₀)) :
    mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EB) (act (2 * Real.pi * x.1) (2 * Real.pi * x.2)) q₀ =
      (hfix (2 * Real.pi * x.1) (2 * Real.pi * x.2)) ▸
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EB) q₀) := by
  have haux : ∀ {r : B} (hr : r = q₀)
      (T : TangentSpace 𝓘(ℝ, EB) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, EB) r),
      (hr.symm ▸ T : TangentSpace 𝓘(ℝ, EB) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, EB) q₀) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EB) q₀) →
      T = hr ▸ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EB) q₀) := by
    rintro _ rfl _ h'; exact h'
  exact haux (hfix _ _) _ h

/-- No horizon point `q : S.H` can be a torus fixed point (`Φ₁ = Φ₂ = 0`), because a faithful
`U(1)²` linear isotropy action cannot embed into `SO(3)`. -/
theorem horizon_no_fixed_point (S : SmoothVacuumBlackHoleExterior) (q : S.H) :
    ¬ (S.Φ₁ (S.horizonEmb q) = 0 ∧ S.Φ₂ (S.horizonEmb q) = 0) := by
  rintro ⟨h1, h2⟩
  have hfixH : ∀ θ₁ θ₂ : ℝ, axialH S θ₁ θ₂ q = q := fun θ₁ θ₂ =>
    horizonEmb_inj S
      (by rw [horizonEmb_axialH, axialFlow_fix_of_Φ_zero S h1 h2])
  let B : TangentSpace 𝓘(ℝ, Vec3) q →ₗ[ℝ] TangentSpace 𝓘(ℝ, Vec3) q →ₗ[ℝ] ℝ :=
    { toFun := fun u => ((gH S).form q u).toLinearMap
      map_add' := fun u v => by ext w; simp
      map_smul' := fun c u => by ext w; simp }
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_posDef B
    (fun u v => (gH S).symmetric q u v) (fun v hv => gH_pos S q hv)
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Vec3) q) = 3 := by
    change Module.finrank ℝ Vec3 = 3; simp [Vec3]
  let b3 : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, Vec3) q) := b.reindex (finCongr hdim)
  have hb3 : ∀ i j : Fin 3, (gH S).form q (b3 i) (b3 j) = if i = j then 1 else 0 := fun i j => by
    have := hb ((finCongr hdim).symm i) ((finCongr hdim).symm j)
    simpa [b3, B] using this
  let L := torusIsotropyCLM Vec3 (axialH S) q hfixH
  let ρ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun x i j =>
    (gH S).form q (b3 i) (L x (b3 j))
  have hL_orth : ∀ x u v, (gH S).form q (L x u) (L x v) = (gH S).form q u v :=
    torusIsotropyCLM_isom (gH S) (axialH S) q hfixH (fun θ₁ θ₂ => axialH_isom S θ₁ θ₂ q)
  have hL_repr : ∀ x w, L x w = ∑ i : Fin 3, (gH S).form q (b3 i) (L x w) • b3 i := by
    intro x w
    conv_lhs => rw [← b3.sum_repr (L x w)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hpair : (gH S).form q (b3 i) (L x w) = b3.repr (L x w) i := by
      conv_lhs => rw [← b3.sum_repr (L x w)]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, hb3]
      simp
    exact hpair.symm
  have hρ_orth : ∀ x, (ρ x)ᵀ * ρ x = 1 := by
    intro x; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ρ]
    have h1 := hL_orth x (b3 i) (b3 j)
    rw [hb3 i j] at h1
    rw [← h1]
    conv_rhs => rw [hL_repr x (b3 i)]
    rw [map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul]
  have hL0 : L (0, 0) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Vec3) q) :=
    torusIsotropyCLM_zero (axialH S) q hfixH (axialH_zero S)
  have hρ0 : ρ (0, 0) = 1 := by
    ext i j
    simp only [ρ, Matrix.one_apply, hL0, ContinuousLinearMap.id_apply, hb3 i j]
  have hL_add : ∀ x y, L (x + y) = (L x).comp (L y) :=
    torusIsotropyCLM_add (axialH S) q hfixH (axialH_add S) fun θ₁ θ₂ =>
      ((axialH_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).mdifferentiable
        (by simp) q
  have hρ_add : ∀ x y, ρ (x + y) = ρ x * ρ y := by
    intro x y; ext i j
    simp only [ρ, hL_add, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
    conv_lhs => rw [hL_repr y (b3 j), map_sum]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
  have hρ_per : ∀ (x : ℝ × ℝ) (m n : ℤ), ρ (x.1 + m, x.2 + n) = ρ x := fun x m n => by
    have hLeq := torusIsotropyCLM_per (EB := Vec3) (axialH S) q hfixH (axialH_period₁ S) (axialH_period₂ S) x m n
    ext i j; simp only [ρ, L, hLeq]
  have hρ_cont : Continuous ρ := by
    rw [continuous_pi_iff]; intro i
    rw [continuous_pi_iff]; intro j
    exact ((gH S).form q (b3 i)).continuous.comp
      (torusIsotropyCLM_continuous (axialH S) (axialH_smooth S) q hfixH (b3 j))
  have hSO3 := isSO3_of_continuous_orth_rep ρ hρ_cont hρ_orth hρ0
  obtain ⟨x, hx1, hxnot⟩ := OrbitSpace.no_injective_torus_in_so3 ρ hSO3 hρ0 hρ_add hρ_per
  have hLx_id : L x = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Vec3) q) := by
    ext v
    rw [← b3.sum_repr v, map_sum, ContinuousLinearMap.id_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]; congr 1
    rw [hL_repr x (b3 j)]
    have hrow : ∀ i : Fin 3, (gH S).form q (b3 i) (L x (b3 j)) = if i = j then 1 else 0 := fun i => by
      have := congrFun (congrFun hx1 i) j
      simpa [ρ, Matrix.one_apply] using this
    simp [hrow]
  obtain ⟨m, n, hm, hn⟩ := axialH_fix_tangent_imp_period S (hfixH _ _)
    (torusIsotropyCLM_eq_id_imp (axialH S) q hfixH x hLx_id)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  exact hxnot ⟨m, n, mul_left_cancel₀ h2pi hm, mul_left_cancel₀ h2pi hn⟩

/-- Every torus fixed point (`axisCorners S`) lies strictly in the interior `S.slice ∩ S.exterior`. -/
theorem axisCorners_subset_exterior (S : SmoothVacuumBlackHoleExterior) :
    axisCorners S ⊆ S.slice ∩ S.exterior := by
  rintro p ⟨hpSlice, h1, h2⟩
  refine ⟨hpSlice, ?_⟩
  rcases S.slice_subset hpSlice with hpExt | hpHor
  · exact hpExt
  · exfalso
    have hpFr : p ∈ S.slice ∩ frontier (exteriorOf S.timeOrient S.endChart S.R_end) :=
      ⟨hpSlice, hpHor.1⟩
    rw [← S.horizonEmb_range] at hpFr
    obtain ⟨q, rfl⟩ := hpFr
    exact horizon_no_fixed_point S q ⟨h1, h2⟩

/-- At an axis-axis corner `q₀ : S.SliceInt`, no nonzero tangent vector in `T_{q₀} SliceInt`
is fixed by the entire `U(1)²` linear isotropy representation. -/
theorem axisCorner_no_fixed_tangent (S : SmoothVacuumBlackHoleExterior)
    (q₀ : S.SliceInt) (hfixS : ∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀)
    (w : TangentSpace 𝓘(ℝ, Coord4) q₀)
    (hw_fix : ∀ θ₁ θ₂ : ℝ, mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ w =
      hfixS θ₁ θ₂ ▸ w) :
    w = 0 := by
  by_contra hw_ne
  let W : Submodule ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) :=
    LinearMap.ker ((gSlice S).form q₀ w).toLinearMap
  have hdimW : Module.finrank ℝ W = 3 := by
    have hsurj : Function.Surjective ((gSlice S).form q₀ w).toLinearMap := by
      intro r
      have hpos : 0 < (gSlice S).form q₀ w w := gSlice_pos S q₀ hw_ne
      refine ⟨(r / (gSlice S).form q₀ w w) • w, ?_⟩
      simp [hpos.ne']
    have hkr := LinearMap.finrank_range_add_finrank_ker ((gSlice S).form q₀ w).toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hkr
    have h4 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) = 4 := by
      change Module.finrank ℝ Coord4 = 4; simp [Coord4]
    have h1' : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    rw [h1', h4] at hkr
    change 1 + Module.finrank ℝ W = 4 at hkr
    omega
  let BW : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => (gSlice S).form q₀ u.1 v.1
          map_add' := fun v₁ v₂ => by simp
          map_smul' := fun c v => by simp }
      map_add' := fun u₁ u₂ => by ext v; simp
      map_smul' := fun c u => by ext v; simp }
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_posDef BW
    (fun u v => (gSlice S).symmetric q₀ u.1 v.1)
    (fun v hv => gSlice_pos S q₀ (fun h => hv (Subtype.ext h)))
  let b3 : Module.Basis (Fin 3) ℝ W := b.reindex (finCongr hdimW)
  have hb3 : ∀ i j : Fin 3, (gSlice S).form q₀ (b3 i).1 (b3 j).1 = if i = j then 1 else 0 := fun i j => by
    have := hb ((finCongr hdimW).symm i) ((finCongr hdimW).symm j)
    simpa [b3, BW] using this
  let L := torusIsotropyCLM Coord4 (axialSlice S) q₀ hfixS
  have hL_orth : ∀ x u v, (gSlice S).form q₀ (L x u) (L x v) = (gSlice S).form q₀ u v :=
    torusIsotropyCLM_isom (gSlice S) (axialSlice S) q₀ hfixS (fun θ₁ θ₂ => axialSlice_isom S θ₁ θ₂ q₀)
  have hLw : ∀ x, L x w = w := fun x => by
    have haux : ∀ {r : S.SliceInt} (hr : r = q₀)
        (T : TangentSpace 𝓘(ℝ, Coord4) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) r)
        (T₀ : TangentSpace 𝓘(ℝ, Coord4) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) q₀),
        HEq T₀ T → HEq (T w) w → T₀ w = w := by
      rintro _ rfl T T₀ hT hTw
      have h1 := eq_of_heq hT; subst h1; exact eq_of_heq hTw
    refine haux (hfixS (2 * Real.pi * x.1) (2 * Real.pi * x.2))
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S (2 * Real.pi * x.1) (2 * Real.pi * x.2)) q₀)
      (L x) ?_ ?_
    · unfold L torusIsotropyCLM
      exact heq_of_eq_rec _ _
    · rw [hw_fix (2 * Real.pi * x.1) (2 * Real.pi * x.2)]
      exact heq_of_eq_rec _ _
  have hLW : ∀ x (u : W), L x u.1 ∈ W := fun x u => by
    change (gSlice S).form q₀ w (L x u.1) = 0
    rw [← hLw x, hL_orth]
    exact u.2
  let ρ : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun x i j =>
    (gSlice S).form q₀ (b3 i).1 (L x (b3 j).1)
  have hLW_repr : ∀ x (u : W), L x u.1 = ∑ i : Fin 3, (gSlice S).form q₀ (b3 i).1 (L x u.1) • (b3 i).1 := by
    intro x u
    let lu : W := ⟨L x u.1, hLW x u⟩
    have h1 : lu = ∑ i : Fin 3, b3.repr lu i • b3 i := (b3.sum_repr lu).symm
    have hval : L x u.1 = ∑ i : Fin 3, b3.repr lu i • (b3 i).1 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val h1
    conv_lhs => rw [hval]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hp : (gSlice S).form q₀ (b3 i).1 (L x u.1) = b3.repr lu i := by
      rw [hval, map_sum]
      simp only [map_smul, smul_eq_mul, hb3]
      simp
    exact hp.symm
  have hρ_orth : ∀ x, (ρ x)ᵀ * ρ x = 1 := by
    intro x; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ρ]
    have h1 := hL_orth x (b3 i).1 (b3 j).1
    rw [hb3 i j] at h1
    rw [← h1]
    conv_rhs => rw [hLW_repr x (b3 i)]
    rw [map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul]
  have hL0 : L (0, 0) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) :=
    torusIsotropyCLM_zero (axialSlice S) q₀ hfixS (axialSlice_zero S)
  have hρ0 : ρ (0, 0) = 1 := by
    ext i j
    simp only [ρ, Matrix.one_apply, hL0, ContinuousLinearMap.id_apply, hb3 i j]
  have hL_add : ∀ x y, L (x + y) = (L x).comp (L y) :=
    torusIsotropyCLM_add (axialSlice S) q₀ hfixS (axialSlice_add S) fun θ₁ θ₂ =>
      ((axialSlice_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).mdifferentiable
        (by simp) q₀
  have hρ_add : ∀ x y, ρ (x + y) = ρ x * ρ y := by
    intro x y; ext i j
    simp only [ρ, hL_add, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
    conv_lhs => rw [hLW_repr y (b3 j), map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  have hρ_per : ∀ (x : ℝ × ℝ) (m n : ℤ), ρ (x.1 + m, x.2 + n) = ρ x := fun x m n => by
    have hLeq := torusIsotropyCLM_per (EB := Coord4) (axialSlice S) q₀ hfixS (axialSlice_period₁ S) (axialSlice_period₂ S) x m n
    ext i j; simp only [ρ, L, hLeq]
  have hρ_cont : Continuous ρ := by
    rw [continuous_pi_iff]; intro i
    rw [continuous_pi_iff]; intro j
    exact ((gSlice S).form q₀ (b3 i).1).continuous.comp
      (torusIsotropyCLM_continuous (axialSlice S) (axialSlice_smooth S) q₀ hfixS (b3 j).1)
  have hSO3 := isSO3_of_continuous_orth_rep ρ hρ_cont hρ_orth hρ0
  obtain ⟨x, hx1, hxnot⟩ := OrbitSpace.no_injective_torus_in_so3 ρ hSO3 hρ0 hρ_add hρ_per
  have hLx_id : L x = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) := by
    ext v
    have hpos : 0 < (gSlice S).form q₀ w w := gSlice_pos S q₀ hw_ne
    let c := (gSlice S).form q₀ w v / (gSlice S).form q₀ w w
    let u : W := ⟨v - c • w, by
      change (gSlice S).form q₀ w (v - c • w) = 0
      simp only [map_sub, map_smul, smul_eq_mul, c]
      field_simp [hpos.ne']; ring⟩
    have hv_eq : v = c • w + u.1 := by simp [u]
    rw [hv_eq, map_add, map_smul, hLw x, ContinuousLinearMap.id_apply]
    congr 1
    have h1 : u = ∑ j : Fin 3, b3.repr u j • b3 j := (b3.sum_repr u).symm
    have hval : u.1 = ∑ j : Fin 3, b3.repr u j • (b3 j).1 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val h1
    conv_lhs => rw [hval, map_sum]
    conv_rhs => rw [hval]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]; congr 1
    rw [hLW_repr x (b3 j)]
    have hrow : ∀ i : Fin 3, (gSlice S).form q₀ (b3 i).1 (L x (b3 j).1) = if i = j then 1 else 0 := fun i => by
      have := congrFun (congrFun hx1 i) j
      simpa [ρ, Matrix.one_apply] using this
    simp [hrow]
  obtain ⟨m, n, hm, hn⟩ := axialSlice_fix_tangent_imp_period S (hfixS _ _)
    (torusIsotropyCLM_eq_id_imp (axialSlice S) q₀ hfixS x hLx_id)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  exact hxnot ⟨m, n, mul_left_cancel₀ h2pi hm, mul_left_cancel₀ h2pi hn⟩

/-- At any axis-axis corner `p₀ = S.sliceMarking.map q₀ ∈ axisCorners S`, the stationary Killing
vector `S.T p₀` is strictly timelike and orthogonal to `T_{p₀} slice`. -/
theorem axisCorner_T_orthogonal_and_timelike (S : SmoothVacuumBlackHoleExterior)
    (q₀ : S.SliceInt) (h1 : S.Φ₁ (S.sliceMarking.map q₀) = 0)
    (h2 : S.Φ₂ (S.sliceMarking.map q₀) = 0) :
    S.g.form (S.sliceMarking.map q₀) (S.T (S.sliceMarking.map q₀)) (S.T (S.sliceMarking.map q₀)) < 0 ∧
    ∀ v : TangentSpace 𝓘(ℝ, Coord4) q₀,
      S.g.form (S.sliceMarking.map q₀) (S.T (S.sliceMarking.map q₀))
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀ v) = 0 := by
  let p₀ := S.sliceMarking.map q₀
  have hfixS : ∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q₀ = q₀ := fun θ₁ θ₂ =>
    S.sliceMarking.embedded.isEmbedding.injective
      (by rw [sliceMarking_axialSlice, axialFlow_fix_of_Φ_zero S h1 h2])
  -- Project `S.T p₀` orthogonally onto `T_{q₀} SliceInt` via an orthonormal basis of `(gSlice S).form q₀`
  let α : TangentSpace 𝓘(ℝ, Coord4) q₀ →L[ℝ] ℝ :=
    (S.g.form p₀ (S.T p₀)).comp (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀)
  let B4 : TangentSpace 𝓘(ℝ, Coord4) q₀ →ₗ[ℝ] TangentSpace 𝓘(ℝ, Coord4) q₀ →ₗ[ℝ] ℝ :=
    { toFun := fun u => ((gSlice S).form q₀ u).toLinearMap
      map_add' := fun u v => by ext z; simp
      map_smul' := fun c u => by ext z; simp }
  obtain ⟨b4, hb4⟩ := exists_orthonormalBasis_of_posDef B4
    (fun u v => (gSlice S).symmetric q₀ u v) (fun v hv => gSlice_pos S q₀ hv)
  let w : TangentSpace 𝓘(ℝ, Coord4) q₀ := ∑ i, α (b4 i) • b4 i
  have hw_pair : ∀ v : TangentSpace 𝓘(ℝ, Coord4) q₀, (gSlice S).form q₀ w v = α v := by
    intro v
    rw [← b4.sum_repr v, map_sum]
    simp only [w, map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul,
      smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ i, (gSlice S).form q₀ (b4 i) (b4 j) = if i = j then 1 else 0 := fun i => hb4 i j
    simp [h1]
  -- `w` is fixed by every `mfderiv (axialSlice S θ₁ θ₂) q₀`
  have hw_fix : ∀ θ₁ θ₂ : ℝ,
      mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ w = hfixS θ₁ θ₂ ▸ w := by
    intro θ₁ θ₂
    have hsm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (axialSlice S θ₁ θ₂) :=
      (axialSlice_smooth S).comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)
    -- Test pairing against every `v : T_{q₀} SliceInt`
    have haux : ∀ {r : S.SliceInt} (hr : r = q₀)
        (L : TangentSpace 𝓘(ℝ, Coord4) q₀ →L[ℝ] TangentSpace 𝓘(ℝ, Coord4) r)
        (_hsurj : Function.Surjective L)
        (u : TangentSpace 𝓘(ℝ, Coord4) r),
        (∀ v : TangentSpace 𝓘(ℝ, Coord4) q₀,
          (gSlice S).form r u (L v) = (gSlice S).form q₀ w (hr.symm ▸ L v)) →
        HEq u w := by
      intro r hr L hsurj u hpair
      subst r
      apply heq_of_eq
      apply (gSlice S).eq_of_form_eq
      intro z
      obtain ⟨v, rfl⟩ := hsurj z
      exact hpair v
    have hsurjL : Function.Surjective
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀) :=
      ((gSlice S).mfderiv_isInvertible_of_metric_isometry (gSlice S)
        (axialSlice S θ₁ θ₂) rfl (fun r u v => (axialSlice_isom S θ₁ θ₂ r u v).symm) q₀).surjective
    apply eq_of_heq
    refine (haux (hfixS θ₁ θ₂) _ hsurjL
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ w) fun v => ?_).trans
      (HEq.symm (by exact heq_of_eq_rec _ _))
    rw [axialSlice_isom S θ₁ θ₂ q₀ w v, hw_pair v]
    -- Show `α v = α (L_θ v)` using `S.axial_isom` and `mfderiv_axialFlow_T`
    have hT_inv : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p₀ (S.T p₀) =
        S.T (S.axialFlow θ₁ θ₂ p₀) := mfderiv_axialFlow_T S θ₁ θ₂ p₀
    have hcomp : S.sliceMarking.map ∘ axialSlice S θ₁ θ₂ = S.axialFlow θ₁ θ₂ ∘ S.sliceMarking.map :=
      funext (sliceMarking_axialSlice S θ₁ θ₂)
    have hch : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map (axialSlice S θ₁ θ₂ q₀)
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ v) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂) p₀
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀ v) := by
      have h1 := mfderiv_comp_apply q₀ (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _)
        (hsm.mdifferentiable (by simp) _) v
      have h2 := mfderiv_comp_apply q₀ ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _)
        (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _) v
      have h3 : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (S.sliceMarking.map ∘ axialSlice S θ₁ θ₂) q₀ v =
          mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) (S.axialFlow θ₁ θ₂ ∘ S.sliceMarking.map) q₀ v := by
        rw [hcomp]
      rw [← h1, h3, h2]
    have hrhs : (gSlice S).form q₀ w
        ((hfixS θ₁ θ₂).symm ▸ mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ v) =
        S.g.form (S.axialFlow θ₁ θ₂ p₀) (S.T (S.axialFlow θ₁ θ₂ p₀))
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map (axialSlice S θ₁ θ₂ q₀)
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ v)) := by
      rw [hw_pair]
      have haux2 : ∀ {r : S.SliceInt} {p' : S.M} (hr : r = q₀) (hp' : S.sliceMarking.map r = p')
          (z : TangentSpace 𝓘(ℝ, Coord4) r),
          α (hr.symm ▸ z) = S.g.form p' (S.T p')
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map r z : Coord5) := by
        rintro _ _ rfl rfl z; rfl
      exact haux2 (hfixS θ₁ θ₂) (sliceMarking_axialSlice S θ₁ θ₂ q₀)
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q₀ v)
    rw [hrhs, hch, ← hT_inv, S.axial_isom θ₁ θ₂ p₀]
    rfl
  have hw0 : w = 0 := axisCorner_no_fixed_tangent S q₀ hfixS w hw_fix
  have horth : ∀ v : TangentSpace 𝓘(ℝ, Coord4) q₀,
      S.g.form p₀ (S.T p₀) (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀ v) = 0 := fun v => by
    have := hw_pair v
    rw [hw0, map_zero] at this
    exact this.symm
  -- Hence `S.T p₀ = c • S.sliceMarking.normal q₀` with `c ≠ 0`
  let c : ℝ := -S.g.form p₀ (S.sliceMarking.normal q₀) (S.T p₀)
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (S.slice_T_transverse q₀)
  have hT_eq : S.T p₀ = c • S.sliceMarking.normal q₀ := by
    let u := S.T p₀ - c • S.sliceMarking.normal q₀
    have hu_n : S.g.form p₀ (S.sliceMarking.normal q₀) u = 0 := by
      simp only [p₀, u, map_sub, map_smul, smul_eq_mul, S.sliceMarking.unit q₀, c]; ring
    have hu_sl : ∀ v : TangentSpace 𝓘(ℝ, Coord4) q₀,
        S.g.form p₀ u (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀ v) = 0 := fun v => by
      simp only [p₀, u, map_sub, map_smul, sub_apply,
        smul_apply, smul_eq_mul, horth v, S.sliceMarking.orth q₀ v, mul_zero,
        sub_zero]
    -- Show `u` is orthogonal to `u` (in fact `u = 0` since `u` is orthogonal to both `normal` and `range d(sliceMarking)`)
    have hu_zero : u = 0 := by
      -- Since `u` is orthogonal to `normal q₀`, either `u = 0` or `0 < g(u, u)`
      -- Also `u` is orthogonal to every vector of `T_{p₀} M = ℝ normal q₀ ⊕ range d(sliceMarking)`!
      apply S.g.eq_of_form_eq
      intro z
      rw [map_zero]
      -- Decompose `z = a • normal q₀ + d(sliceMarking.map) v`
      let U : Submodule ℝ (TangentSpace 𝓘(ℝ, Coord5) p₀) :=
        LinearMap.range (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀).toLinearMap
      let V : Submodule ℝ (TangentSpace 𝓘(ℝ, Coord5) p₀) :=
        Submodule.span ℝ {S.sliceMarking.normal q₀}
      have hdisj : Disjoint V U := by
        rw [Submodule.disjoint_def]
        intro x hxV hxU
        rw [Submodule.mem_span_singleton] at hxV; rcases hxV with ⟨a, rfl⟩
        rcases hxU with ⟨v, hv⟩
        have h0 : S.g.form p₀ (S.sliceMarking.normal q₀) (a • S.sliceMarking.normal q₀) = 0 := by
          rw [← hv]; exact S.sliceMarking.orth q₀ v
        rw [map_smul, smul_eq_mul, S.sliceMarking.unit q₀] at h0
        have ha : a = 0 := by linarith
        simp [ha]
      have hn_ne : S.sliceMarking.normal q₀ ≠ 0 := fun h => by
        have := S.sliceMarking.unit q₀; rw [h, map_zero] at this; norm_num at this
      have hsup : V ⊔ U = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq V U
        rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hn_ne,
          LinearMap.finrank_range_of_inj (S.sliceMarking.embedded.isImmersion.mfderiv_injective (by simp) q₀)] at h1
        have h4 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord4) q₀) = 4 := by
          change Module.finrank ℝ Coord4 = 4; simp [Coord4]
        have h5 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord5) p₀) = 5 := by
          change Module.finrank ℝ Coord5 = 5; simp [Coord5]
        omega
      have hz : z ∈ V ⊔ U := hsup.symm ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hz
      rcases hz with ⟨x, hxV, y, hyU, rfl⟩
      rw [Submodule.mem_span_singleton] at hxV; rcases hxV with ⟨a, rfl⟩
      rcases hyU with ⟨v, rfl⟩
      rw [map_add, map_smul, smul_eq_mul, S.g.symmetric p₀ u (S.sliceMarking.normal q₀),
        hu_n, mul_zero, zero_add]
      exact hu_sl v
    exact sub_eq_zero.mp hu_zero
  refine ⟨?_, horth⟩
  rw [hT_eq, map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul,
    S.sliceMarking.unit q₀]
  have : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
  nlinarith

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
