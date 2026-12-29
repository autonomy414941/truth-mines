/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.UnadaptedHorizonConstraint5
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma horizon_mem_collarBeltRegSet5 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltBox5 S) (hz1 : z 1 = 0) :
    z ∈ collarBeltRegSet5 S g := by
  refine ⟨hz, ?_⟩
  have hdetJ : (jacobianMat5 (collarBeltChart5 S) z).det ≠ 0 :=
    jacobianMat5_collarBeltChart5_det_ne_zero S hz hz1
  have hx : collarBeltChart5 S z ∈ S.collarDomain5 := mapsTo_collarBeltChart5 S hz
  have hdet_g : (g (collarBeltChart5 S z)).det ≠ 0 :=
    ne_of_lt (D.vacuum.lorentzian _ hx).det_neg
  unfold collarBeltMetric5 pullbackSym2_5
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hdetJ hdet_g) hdetJ

lemma embedBelt3_5_mem_collarBeltRegSet5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x ∈ beltDomain3) :
    embedBelt3_5CLM x ∈ collarBeltRegSet5 S g ∧ (embedBelt3_5CLM x) 1 = 0 := by
  rw [embedBelt3_5CLM_eq_mkVec5]
  have hr0 : (0 : ℝ) ∈ Ioo (-S.r₀) S.r₀ := ⟨neg_lt_zero.mpr S.hr₀, S.hr₀⟩
  have h1 : (mkVec5 0 0 (x 0) (x 1) (x 2)) 1 = 0 := by simp [mkVec5]
  have hx0 : x 0 ∈ Ioo (-1 : ℝ) 1 := hx
  have hbox : mkVec5 0 0 (x 0) (x 1) (x 2) ∈ collarBeltBox5 S :=
    ⟨by simpa [mkVec5] using hr0, by simpa [mkVec5] using hx0⟩
  exact ⟨horizon_mem_collarBeltRegSet5 D hbox h1, h1⟩

/-- The true unadapted radial metric jet is minus the ambient
horizon twist pairing, without first averaging the twist. -/
lemma radialJet_eq_twistForm
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {z₀ : Vec5} (hz0_mem : z₀∈collarBeltBox5 S) (hz0_1 : z₀ 1=0) (a : Fin 3) :
    pderiv5 1 (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 a)) z₀ =
      -S.horizonTwistForm5 g (collarBeltChart5 S z₀)
          (colJ5 (collarBeltChart5 S) z₀ (spatialIdx5 a)) := by
  have hOpenDom := S.isOpen_collarDomain5
  have hOpenBox := isOpen_collarBeltBox5 S
  have hx0 := collarBeltChart5_mem_horizonSet5 S hz0_mem hz0_1
  let y := z₀ 2
  let θ₁' := z₀ 3
  let θ₂' := z₀ 4
  let ν0 : Vec5 → Vec5 := fun w => embed4_5 0 (S.gradR4 (S.chart (w 2) (w 3) (w 4)))
  have hν0_eq : ∀ w ∈ collarBeltBox5 S, ν0 w = S.radialDir5 (collarBeltChart5 S w) := by
    intro w hw
    have hsec := S.chart_mem_section (w 2) ⟨hw.2.1.le, hw.2.2.le⟩ (w 3) (w 4)
    have hray_ν : S.gradR4 (proj4 (collarBeltChart5 S w)) = S.gradR4 (S.chart (w 2) (w 3) (w 4)) := by
      simpa [collarBeltChart5] using S.gradR4_ray_eq hsec.1 hsec.2 hw.1
    simp [ν0, CompactT2HorizonShell3.radialDir5, hray_ν]
  have hev_sum : (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 a)) =ᶠ[𝓝 z₀]
      fun w => ∑ ν : Fin 5, (g (collarBeltChart5 S w) 0 ν - ν0 w ν) *
        jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a) := by
    filter_upwards [hOpenBox.mem_nhds hz0_mem] with w hw
    have h1 : collarBeltMetric5 S g w 0 (spatialIdx5 a) =
        ∑ ν : Fin 5, g (collarBeltChart5 S w) 0 ν *
          jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a) := by
      unfold collarBeltMetric5
      rw [pullbackSym2_5_eq_bilinForm5_colJ5, colJ5_collarBeltChart5_zero S hw]
      unfold bilinForm5 colJ5
      simp [basisVec5, EuclideanSpace.single, Fin.sum_univ_five]
    have h2 : ∑ ν : Fin 5, ν0 w ν *
        jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a) = 0 := by
      rw [hν0_eq w hw]
      exact radialDir5_dot_colJ5_spatial_eq_zero S hw a
    calc
      collarBeltMetric5 S g w 0 (spatialIdx5 a)
        = (∑ ν : Fin 5, g (collarBeltChart5 S w) 0 ν *
            jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a)) -
          (∑ ν : Fin 5, ν0 w ν *
            jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a)) := by rw [h1, h2, sub_zero]
      _ = ∑ ν : Fin 5, (g (collarBeltChart5 S w) 0 ν - ν0 w ν) *
            jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ν _ => by ring
  have hJ_sm : ∀ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a))
        (collarBeltBox5 S) :=
    fun ν => Coordinate.smooth_jacobian_entry basisVec5 proj5CLM hOpenBox (contDiffOn_collarBeltChart5 S) ν _
  have hg_sm : ∀ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => g (collarBeltChart5 S w) 0 ν) (collarBeltBox5 S) :=
    fun ν => (D.vacuum.smooth 0 ν).comp (contDiffOn_collarBeltChart5 S) (mapsTo_collarBeltChart5 S)
  have hν0_sm : ∀ ν : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ν0 w ν) (collarBeltBox5 S) := by
    intro ν
    have hν0_vec : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w => S.radialDir5 (collarBeltChart5 S w)) (collarBeltBox5 S) := by
      unfold CompactT2HorizonShell3.radialDir5
      exact contDiff_embed4_5.comp_contDiffOn (contDiffOn_const.prodMk
        (S.contDiffOn_gradR4.comp (contDiff_proj4.contDiffOn.comp (contDiffOn_collarBeltChart5 S)
          (Set.mapsTo_univ _ _)) (fun w hw => mapsTo_collarBeltChart5 S hw)))
    exact ((proj5CLM ν).contDiff.comp_contDiffOn hν0_vec).congr fun w hw =>
      congr_arg (fun v : Vec5 => v ν) (hν0_eq w hw)
  have hν0_pderiv1 : ∀ ν : Fin 5, pderiv5 1 (fun w => ν0 w ν) z₀ = 0 := by
    intro ν
    have hd1 := hasDerivAt_along_basis5 hOpenBox (hν0_sm ν) hz0_mem 1
    have hfn : (fun t : ℝ => ν0 (z₀ + t • basisVec5 1) ν) = fun _ => ν0 z₀ ν := by
      ext t
      simp [ν0, basisVec5, EuclideanSpace.single]
    rw [hfn] at hd1
    exact hd1.unique (hasDerivAt_const 0 (ν0 z₀ ν))
  have hdiff_sub : ∀ ν : Fin 5,
      DifferentiableAt ℝ (fun w => g (collarBeltChart5 S w) 0 ν - ν0 w ν) z₀ := fun ν =>
    (((hg_sm ν).contDiffAt (hOpenBox.mem_nhds hz0_mem)).differentiableAt (by simp)).sub
      (((hν0_sm ν).contDiffAt (hOpenBox.mem_nhds hz0_mem)).differentiableAt (by simp))
  have hdiff_prod : ∀ ν ∈ (Finset.univ : Finset (Fin 5)),
      DifferentiableAt ℝ (fun w => (g (collarBeltChart5 S w) 0 ν - ν0 w ν) *
        jacobianMat5 (collarBeltChart5 S) w ν (spatialIdx5 a)) z₀ := fun ν _ =>
    (hdiff_sub ν).mul
      (((hJ_sm ν).contDiffAt (hOpenBox.mem_nhds hz0_mem)).differentiableAt (by simp))
  have hd_sum : pderiv5 1 (fun w => collarBeltMetric5 S g w 0 (spatialIdx5 a)) z₀ =
      ∑ ν : Fin 5, pderiv5 1 (fun w => g (collarBeltChart5 S w) 0 ν) z₀ *
        jacobianMat5 (collarBeltChart5 S) z₀ ν (spatialIdx5 a) := by
    unfold pderiv5
    rw [Coordinate.partialAlong_congr_nhds basisVec5 hev_sum 1,
        Coordinate.partialAlong_sum basisVec5 Finset.univ hdiff_prod 1]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hmul := Coordinate.partialAlong_mul basisVec5 (hdiff_sub ν)
      (((hJ_sm ν).contDiffAt (hOpenBox.mem_nhds hz0_mem)).differentiableAt (by simp)) 1
    have hsub := Coordinate.partialAlong_sub basisVec5
      (((hg_sm ν).contDiffAt (hOpenBox.mem_nhds hz0_mem)).differentiableAt (by simp))
      (((hν0_sm ν).contDiffAt (hOpenBox.mem_nhds hz0_mem)).differentiableAt (by simp)) 1
    have hzero_at : g (collarBeltChart5 S z₀) 0 ν - ν0 z₀ ν = 0 := by
      rw [hν0_eq z₀ hz0_mem, ambient_horizon_row_eq_radialDir5 D hx0 ν, sub_self]
    have hp1 : Coordinate.partialAlong basisVec5 1 (fun w => ν0 w ν) z₀ = 0 := hν0_pderiv1 ν
    rw [hmul, hzero_at, zero_mul, add_zero, hsub, hp1, sub_zero]
  rw [hd_sum]
  let V₀ : Vec5 := embed4_5 0 ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
    pderiv3 a (fun u => S.chart (u 0) (u 1) (u 2) i) (mkVec3 y θ₁' θ₂'))
  have hJ_V0 : ∀ ν : Fin 5,
      jacobianMat5 (collarBeltChart5 S) z₀ ν (spatialIdx5 a) = V₀ ν := fun ν =>
    congr_arg (fun v : Vec5 => v ν) (colJ5_collarBeltChart5_horizon_spatial S hz0_mem hz0_1 a)
  have hc1 : ∀ μ : Fin 5,
      Coordinate.jacobian basisVec5 proj5CLM (collarBeltChart5 S) z₀ μ 1 =
        S.radialDir5 (collarBeltChart5 S z₀) μ := fun μ =>
    congr_arg (fun v : Vec5 => v μ) (colJ5_collarBeltChart5_one S hz0_mem)
  have htwist_eq :
      ∑ ν : Fin 5, pderiv5 1 (fun w => g (collarBeltChart5 S w) 0 ν) z₀ *
        jacobianMat5 (collarBeltChart5 S) z₀ ν (spatialIdx5 a) =
      - S.horizonTwistForm5 g (collarBeltChart5 S z₀) V₀ := by
    have lhs_eq :
        ∑ ν : Fin 5, pderiv5 1 (fun w => g (collarBeltChart5 S w) 0 ν) z₀ *
          jacobianMat5 (collarBeltChart5 S) z₀ ν (spatialIdx5 a) =
        ∑ μ : Fin 5, S.radialDir5 (collarBeltChart5 S z₀) μ *
          ∑ ν : Fin 5, pderiv5 μ (fun x => g x 0 ν) (collarBeltChart5 S z₀) * V₀ ν := by
      trans (∑ ν : Fin 5, (∑ μ : Fin 5, S.radialDir5 (collarBeltChart5 S z₀) μ *
          pderiv5 μ (fun x => g x 0 ν) (collarBeltChart5 S z₀)) * V₀ ν)
      · refine Finset.sum_congr rfl fun ν _ => ?_
        rw [hJ_V0 ν]
        have hch := Coordinate.partialAlong_comp basisVec5 proj5CLM vec5_eq_sum_proj_basis
          hOpenBox hOpenDom (contDiffOn_collarBeltChart5 S) (mapsTo_collarBeltChart5 S)
          (D.vacuum.smooth 0 ν) hz0_mem 1
        change Coordinate.partialAlong basisVec5 1 _ z₀ * V₀ ν = _
        rw [hch]
        congr 1
        exact Finset.sum_congr rfl fun μ _ => by rw [hc1 μ]; rfl
      · simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [lhs_eq]
    unfold CompactT2HorizonShell3.horizonTwistForm5
    rw [neg_neg]
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 1
    have hbf : (fun x : Vec5 => bilinForm5 (g x) (horizonNullGen5 x) V₀) =
        fun x => ∑ ν : Fin 5, g x 0 ν * V₀ ν := by
      ext x; simp [bilinForm5, horizonNullGen5, basisVec5, EuclideanSpace.single, Fin.sum_univ_five]
    rw [hbf]
    have hdiff_x : ∀ ν ∈ (Finset.univ : Finset (Fin 5)),
        DifferentiableAt ℝ (fun x => g x 0 ν * V₀ ν) (collarBeltChart5 S z₀) := fun ν _ =>
      (((D.vacuum.smooth 0 ν).contDiffAt
        (hOpenDom.mem_nhds (mapsTo_collarBeltChart5 S hz0_mem))).differentiableAt
        (by simp)).mul_const (V₀ ν)
    unfold pderiv5
    rw [Coordinate.partialAlong_sum basisVec5 Finset.univ hdiff_x μ]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hm := Coordinate.partialAlong_mul basisVec5
      (((D.vacuum.smooth 0 ν).contDiffAt
        (hOpenDom.mem_nhds (mapsTo_collarBeltChart5 S hz0_mem))).differentiableAt (by simp))
      (differentiableAt_const (V₀ ν)) μ
    rw [hm, Coordinate.partialAlong_const, mul_zero, add_zero]
  rw [htwist_eq]
  rw [colJ5_collarBeltChart5_horizon_spatial S hz0_mem hz0_1 a]

/-- Smooth ambient surface gravity and twist restricted to the
unadapted zero-time belt. -/
def beltAlpha (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec3) : ℝ :=
  -(1/2 : ℝ)*pderiv5 1 (fun w => collarBeltMetric5 S g w 0 0) (embedBelt3_5CLM x)

def beltBeta (S : CompactT2HorizonShell3) (g : Sym2Field5) (a : Fin 3) (x : Vec3) : ℝ :=
  -pderiv5 1 (fun w => collarBeltMetric5 S g w (spatialIdx5 a) 0) (embedBelt3_5CLM x)

theorem pderiv3_comp_embedBelt {f : Vec5→ℝ} {U : Set Vec5} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : Vec3} (hx : embedBelt3_5CLM x∈U) (a : Fin 3) :
    pderiv3 a (fun y => f (embedBelt3_5CLM y)) x =
      pderiv5 (spatialIdx5 a) f (embedBelt3_5CLM x) := by
  have hd := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have h := hd.hasFDerivAt.comp x embedBelt3_5CLM.hasFDerivAt
  change fderiv ℝ (f ∘ (embedBelt3_5CLM : Vec3→Vec5)) x (basisVec3 a) =
    fderiv ℝ f (embedBelt3_5CLM x) (basisVec5 (spatialIdx5 a))
  rw [h.fderiv,ContinuousLinearMap.comp_apply,embedBelt3_5CLM_basisVec3]

theorem helixDerivative_of_shiftInvariant (S : CompactT2HorizonShell3) (Ω₁ Ω₂ : ℝ)
    {f : Vec5→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (collarBeltBox5 S))
    (hshift : ∀ s w, w∈collarBeltBox5 S → f (w+helixShift5 Ω₁ Ω₂ s)=f w)
    {z : Vec5} (hz : z∈collarBeltBox5 S) :
    pderiv5 0 f z= -Ω₁*pderiv5 3 f z-Ω₂*pderiv5 4 f z := by
  let v := mkVec5 1 0 0 Ω₁ Ω₂
  have hv (t : ℝ) : helixShift5 Ω₁ Ω₂ t=t • v := by
    ext μ
    fin_cases μ <;> simp [v,helixShift5,mkVec5]
  have hγ : HasDerivAt (fun t : ℝ => z+t • v) v 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const v
    rw [one_smul] at h
    simpa using h.const_add z
  have hdf : DifferentiableAt ℝ f (z+(0:ℝ) • v) := by
    simpa using (hf.contDiffAt ((isOpen_collarBeltBox5 S).mem_nhds hz)).differentiableAt (by simp)
  have hd := hasDerivAt_comp_vec5 hdf hγ
  have hconst : (fun t : ℝ => f (z+t • v))=fun _ => f z := by
    funext t
    rw [←hv]
    exact hshift t z hz
  rw [hconst] at hd
  have hsol := hd.unique (hasDerivAt_const (0:ℝ) (f z))
  simp [v,Fin.sum_univ_five,mkVec5] at hsol
  linarith

theorem radialJet_helixInvariant {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (s : ℝ)
    {w : Vec5} (hw : w∈collarBeltBox5 S) (μ ν : Fin 5) :
    pderiv5 1 (fun z => collarBeltMetric5 S g z μ ν) (w+helixShift5 Ω₁ Ω₂ s)=
      pderiv5 1 (fun z => collarBeltMetric5 S g z μ ν) w := by
  have hwt : w+helixShift5 Ω₁ Ω₂ s∈collarBeltBox5 S :=
    (collarBeltBox5_add_shift (by simp [helixShift5]) (by simp [helixShift5])).mpr hw
  rw [← pderiv5_comp_translate (isOpen_collarBeltBox5 S) (helixShift5 Ω₁ Ω₂ s)
    (contDiffOn_collarBeltMetric5 S D.vacuum.smooth μ ν) hwt 1]
  apply pderiv5_congr_nhds
  filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hw] with z hz
  exact congr_fun (congr_fun (collarBeltMetric5_helixShift5 D s hz) μ) ν

/-- Actual drift equation on the unadapted belt, obtained from vacuum
Ric_{uA}=0, the exact helix, and native coordinate differentiation. -/
theorem vacuum_twist_gradient_constraint {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec3} (hx : x∈beltDomain3) (a : Fin 3) :
    pderiv3 a (beltAlpha S g) x =
      -(1/2 : ℝ)*(Ω₁*pderiv3 1 (beltBeta S g a) x+Ω₂*pderiv3 2 (beltBeta S g a) x) := by
  let z := embedBelt3_5CLM x
  obtain ⟨hz,hz1⟩ := embedBelt3_5_mem_collarBeltRegSet5 D hx
  let f := pderiv5 1 (fun w => collarBeltMetric5 S g w (spatialIdx5 a) 0)
  let h := pderiv5 1 (fun w => collarBeltMetric5 S g w 0 0)
  have hU := isOpen_collarBeltBox5 S
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f (collarBeltBox5 S) :=
    contDiffOn_pderiv5_of_isOpen hU (contDiffOn_collarBeltMetric5 S D.vacuum.smooth _ _) 1
  have hh : ContDiffOn ℝ (⊤ : ℕ∞) h (collarBeltBox5 S) :=
    contDiffOn_pderiv5_of_isOpen hU (contDiffOn_collarBeltMetric5 S D.vacuum.smooth _ _) 1
  have hr := ricci5_collarBeltMetric5_horizon_zero_spatial D hz hz1 a
  rw [ricci5_collarBeltMetric5_eq_zero D hz 0 (spatialIdx5 a)] at hr
  change (0:ℝ)=1/2*pderiv5 (spatialIdx5 a) h z-1/2*pderiv5 0 f z at hr
  have ht := helixDerivative_of_shiftInvariant S Ω₁ Ω₂ hf
    (fun t w hw => radialJet_helixInvariant D t hw (spatialIdx5 a) 0) hz.1
  have hdH := (hh.contDiffAt (hU.mem_nhds hz.1)).comp x embedBelt3_5CLM.contDiff.contDiffAt
  have hdF := (hf.contDiffAt (hU.mem_nhds hz.1)).comp x embedBelt3_5CLM.contDiff.contDiffAt
  have hpA : pderiv3 a (beltAlpha S g) x = -(1/2 : ℝ)*pderiv5 (spatialIdx5 a) h z := by
    change pderiv3 a (fun y => -(1/2:ℝ)*h (embedBelt3_5CLM y)) x=_
    unfold pderiv3 Coordinate.partialAlong
    change fderiv ℝ (fun y => -(1/2:ℝ)*(h ∘ (embedBelt3_5CLM : Vec3→Vec5)) y) x (basisVec3 a)=_
    rw [((hdH.differentiableAt (by simp)).hasFDerivAt.const_mul (-(1/2:ℝ))).fderiv]
    have hh' := pderiv3_comp_embedBelt hU hh hz.1 a
    change fderiv ℝ (h ∘ (embedBelt3_5CLM : Vec3→Vec5)) x (basisVec3 a)=_ at hh'
    simp [hh',smul_eq_mul,z]
  have hpB (i : Fin 3) : pderiv3 i (beltBeta S g a) x= -pderiv5 (spatialIdx5 i) f z := by
    change pderiv3 i (fun y => -f (embedBelt3_5CLM y)) x=_
    unfold pderiv3 Coordinate.partialAlong
    change fderiv ℝ (-(f ∘ (embedBelt3_5CLM : Vec3→Vec5))) x (basisVec3 i)=_
    rw [(hdF.differentiableAt (by simp)).hasFDerivAt.neg.fderiv]
    have hf' := pderiv3_comp_embedBelt hU hf hz.1 i
    change fderiv ℝ (f ∘ (embedBelt3_5CLM : Vec3→Vec5)) x (basisVec3 i)=_ at hf'
    simp [hf',z]
  rw [hpA,hpB 1,hpB 2]
  change pderiv5 0 f z= -Ω₁*pderiv5 3 f z-Ω₂*pderiv5 4 f z at ht
  change -(1/2 : ℝ)*pderiv5 (spatialIdx5 a) h z=
    -(1/2 : ℝ)*(Ω₁*(-pderiv5 3 f z)+Ω₂*(-pderiv5 4 f z))
  linarith [hr,ht]

end UnadaptedReslicing

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
