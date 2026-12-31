/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualCutoffCoefficients

/-!
# The actual product cutoff and its uniformly bounded scaled jets

The two fixed-width transition bands control both radial derivatives.
The angular term differentiates only the true section weight. Time
independence removes every potentially growing generator scale.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open TruthMines.Core.Geometry.Lorentzian
open NormalChart4

/-- The real indicator of the two actual radial transition bands. -/
def actualCutoffBand (T:ℝ) (N:ℕ) (t:ℝ):ℝ :=
  (Icc T (T+1)∪Icc ((N:ℝ)-1) N : Set ℝ).indicator (fun _=>1) t

lemma actualCutoffBand_nonneg (T:ℝ) (N:ℕ) (t:ℝ):0≤actualCutoffBand T N t := by
  classical
  by_cases h:t∈Icc T (T+1)∪Icc ((N:ℝ)-1) N
  · simp [actualCutoffBand,Set.indicator_of_mem h]
  · simp [actualCutoffBand,Set.indicator_of_notMem h]

lemma tailCutoff_jet_band_bound :
    ∃ B≥1,∀ T:ℝ,∀ N:ℕ,∀ t:ℝ,
      |deriv (tailCutoff T N) t|≤B*actualCutoffBand T N t ∧
      |deriv (deriv (tailCutoff T N)) t|≤B*actualCutoffBand T N t := by
  classical
  obtain ⟨C,_,hC⟩:=tailCutoff_deriv_bound
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro T N t
  by_cases h:t∈Icc T (T+1)∪Icc ((N:ℝ)-1) N
  · have hB:actualCutoffBand T N t=1:=Set.indicator_of_mem h _
    rw [hB,mul_one]
    exact ⟨(hC T N t).1.trans (le_max_right _ _),(hC T N t).2.trans (le_max_right _ _)⟩
  · obtain ⟨h1,h2⟩:=tailCutoff_deriv_support T N t h
    have hB:actualCutoffBand T N t=0:=Set.indicator_of_notMem h _
    simp [h1,h2,hB]

lemma tailCutoff_radial_smooth (T:ℝ) (N:ℕ) :
    ContDiff ℝ ∞ (fun z:E=>tailCutoff T N (z 1)) :=
  (tailCutoff_smooth T N).comp (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff

lemma tailCutoff_radial_D (T:ℝ) (N:ℕ) (a:I) (z:E) :
    D a (fun y:E=>tailCutoff T N (y 1)) z =
      if a=1 then deriv (tailCutoff T N) (z 1) else 0 :=
  cylRadialFunction_D (((tailCutoff_smooth T N).differentiable (by simp) (z 1)).hasDerivAt) a

lemma tailCutoff_radial_DD (T:ℝ) (N:ℕ) (a b:I) (z:E) :
    D a (D b (fun y:E=>tailCutoff T N (y 1))) z =
      if a=1 ∧ b=1 then deriv (deriv (tailCutoff T N)) (z 1) else 0 := by
  have hs:ContDiff ℝ ∞ (deriv (tailCutoff T N)):=
    (contDiff_infty_iff_deriv.mp (tailCutoff_smooth T N)).2
  by_cases hb:b=1
  · subst b
    rw [show D 1 (fun y:E=>tailCutoff T N (y 1)) =
      (fun y:E=>deriv (tailCutoff T N) (y 1)) from
      funext (fun y=>by simp [tailCutoff_radial_D])]
    simpa using cylRadialFunction_D ((hs.differentiable (by simp) (z 1)).hasDerivAt) a
  · rw [show D b (fun y:E=>tailCutoff T N (y 1))=(fun _=>0) from
      funext (fun y=>by simp [tailCutoff_radial_D,hb])]
    simp [D,Coordinate.partialAlong_const,hb]

private lemma scaled_partial_of_time_constant {W:Set E} (_ho:IsOpen W)
    {f:E→ℝ} (h0:∀ z∈W,D 0 f z=0) {z:E} (hz:z∈W) (a:I) :
    cylScaledPartial a f z=D a f z := by
  by_cases ha:a=0
  · subst a;simp [cylScaledPartial,h0 z hz]
  · simp [cylScaledPartial,logBasisScale,ha]

private lemma scaled_second_of_time_constant {W:Set E} (ho:IsOpen W)
    {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f W) (h0:∀ z∈W,D 0 f z=0)
    {z:E} (hz:z∈W) (a b:I) :
    cylScaledPartial a (cylScaledPartial b f) z=D a (D b f) z := by
  have he:cylScaledPartial b f=ᶠ[𝓝 z] D b f:=by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact scaled_partial_of_time_constant ho h0 hy b
  change logBasisScale z a*D a (cylScaledPartial b f) z=_
  rw [D_congr_nhds he a]
  change cylScaledPartial a (D b f) z=_
  exact scaled_partial_of_time_constant ho (fun y hy=>by
    rw [D_commute ho hf hy]
    exact D_const_on_open ho h0 hy b) hz a

private lemma abs_mul_le_mul_bound {x y A B:ℝ} (hx:|x|≤A) (hy:|y|≤B) :
    |x*y|≤A*B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

namespace HorizonShell4.AngularPartition
variable {S:HorizonShell4} (p:S.AngularPartition) (i:Fin p.n)

lemma calibration_tailCutoff_smooth (T:ℝ) (N:ℕ) :
    let c:=p.chart i
    let χ:=c.chartCalibration (p.weight i)
    ContDiffOn ℝ ∞ (fun z:E=>χ z*tailCutoff T N (z 1)) c.chartHorizonDomain := by
  intro c χ
  exact (c.chartCalibration_horizon_smooth (p.smooth i).contDiffOn).mul
    (tailCutoff_radial_smooth T N).contDiffOn

lemma calibration_tailCutoff_time_zero (T:ℝ) (N:ℕ) {z:E}
    (hz:z∈(p.chart i).chartHorizonDomain) :
    D 0 (fun y:E=>(p.chart i).chartCalibration (p.weight i) y*tailCutoff T N (y 1)) z=0 := by
  let c:=p.chart i
  let χ:=c.chartCalibration (p.weight i)
  let η:=fun y:E=>tailCutoff T N (y 1)
  change D 0 (fun y=>χ y*η y) z=0
  rw [D_product c.chartHorizonDomain_open
    (c.chartCalibration_horizon_smooth (p.smooth i).contDiffOn)
    (tailCutoff_radial_smooth T N).contDiffOn hz,
    c.chartCalibration_D_distinguished_zero (p.smooth i).contDiffOn hz (Or.inl rfl)]
  change (0:ℝ)*η z+χ z*D 0 (fun y:E=>tailCutoff T N (y 1)) z=0
  simp [tailCutoff_radial_D]

lemma calibration_tailCutoff_rotation (T:ℝ) (N:ℕ) {z:E}
    (hz:z∈(p.chart i).chartHorizonDomain) :
    let c:=p.chart i
    let χ:=c.chartCalibration (p.weight i)
    let η:=fun y:E=>tailCutoff T N (y 1)
    let φ:=fun y:E=>χ y*η y
    ∑ a:Fin 3,c.chartRotGenerator z a*D (angularIndex a) φ z =
      η z*∑ a:Fin 3,c.chartRotGenerator z a*D (angularIndex a) χ z := by
  intro c χ η φ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change c.chartRotGenerator z a*D (angularIndex a) (fun y=>χ y*η y) z=_
  rw [D_product c.chartHorizonDomain_open
    (c.chartCalibration_horizon_smooth (p.smooth i).contDiffOn)
    (tailCutoff_radial_smooth T N).contDiffOn hz]
  have he:D (angularIndex a) η z=0:=by
    change D (angularIndex a) (fun y:E=>tailCutoff T N (y 1)) z=0
    simp [tailCutoff_radial_D,show angularIndex a≠(1:I) by fin_cases a <;> decide]
  rw [he]
  ring

/-- Outside the actual topological support of the section weight,
both ordinary and scaled cutoff jets vanish. -/
lemma calibration_tailCutoff_jets_zero_outside (T:ℝ) (N:ℕ) {z:E}
    (hz:z∈(p.chart i).chartHorizonDomain)
    (hs:(p.chart i).horizonSectionPoint z∉tsupport (p.weight i)) :
    let c:=p.chart i
    let χ:=c.chartCalibration (p.weight i)
    let η:=fun y:E=>tailCutoff T N (y 1)
    let φ:=fun y:E=>χ y*η y
    φ z=0 ∧ (∀ a:I,D a φ z=0) ∧ (∀ a b:I,D a (D b φ) z=0) ∧
      (∀ a:I,cylScaledPartial a φ z=0) ∧
      (∀ a b:I,cylScaledPartial a (cylScaledPartial b φ) z=0) := by
  intro c χ η φ
  obtain ⟨h0,h1,h2⟩:=c.chartCalibration_jets_zero_outside hz hs
  change χ z=0 at h0
  change ∀ a:I,D a χ z=0 at h1
  change ∀ a b:I,D a (D b χ) z=0 at h2
  have hχs:ContDiffOn ℝ ∞ χ c.chartHorizonDomain:=c.chartCalibration_horizon_smooth (p.smooth i).contDiffOn
  have hηs:ContDiffOn ℝ ∞ η c.chartHorizonDomain:=(tailCutoff_radial_smooth T N).contDiffOn
  have hφs:ContDiffOn ℝ ∞ φ c.chartHorizonDomain:=hχs.mul hηs
  have ht(y:E)(hy:y∈c.chartHorizonDomain):D 0 φ y=0:=
    p.calibration_tailCutoff_time_zero i T N hy
  have he1(a:I):D a φ z=0:=by
    change D a (fun y=>χ y*η y) z=0
    rw [D_product c.chartHorizonDomain_open hχs hηs hz]
    change D a χ z*η z+χ z*D a η z=0
    rw [h0,h1 a]
    ring
  have he2(a b:I):D a (D b φ) z=0:=by
    change D a (D b (fun y=>χ y*η y)) z=0
    rw [D_product_second c.chartHorizonDomain_open hχs hηs hz]
    change D a (D b χ) z*η z+χ z*D a (D b η) z+
      (D b χ z*D a η z+D a χ z*D b η z)=0
    rw [h0,h1 a,h1 b,h2 a b]
    ring
  refine ⟨?_,he1,he2,fun a=>?_,fun a b=>?_⟩
  · change χ z*η z=0
    rw [h0,zero_mul]
  · rw [scaled_partial_of_time_constant c.chartHorizonDomain_open ht hz,he1]
  · rw [scaled_second_of_time_constant c.chartHorizonDomain_open hφs ht hz,he2]

/-- Exact scaled first and second product jets and the angular
rotation source have uniform bounds. The constant does not depend
on the logarithmic radius, lower cutoff, or upper cutoff. -/
theorem calibration_tailCutoff_jets :
    let c:=p.chart i
    let χ:=c.chartCalibration (p.weight i)
    ∃ C≥1,∀ T:ℝ,∀ N:ℕ,∀ z∈c.chartHorizonDomain,
      let η:=fun y:E=>tailCutoff T N (y 1)
      let φ:=fun y:E=>χ y*η y
      let m:=|η z|+actualCutoffBand T N (z 1)
      (∀ a:I,|cylScaledPartial a φ z|≤C*m) ∧
      (∀ a b:I,|cylScaledPartial a (cylScaledPartial b φ) z|≤C*m) ∧
      |∑ a:Fin 3,c.chartRotGenerator z a*D (angularIndex a) φ z|≤C*|η z| := by
  intro c χ
  obtain ⟨A,hA,hχ⟩:=p.calibration_angular_jets_uniform i
  obtain ⟨B,hB,hη⟩:=tailCutoff_jet_band_bound
  let C:=4*A*B+3*A^2
  have hC:1≤C:=by
    have hAB: A≤A*B:=by nlinarith
    dsimp [C]; nlinarith [sq_nonneg A]
  refine ⟨C,hC,?_⟩
  intro T N z hz η φ m
  let b:=actualCutoffBand T N (z 1)
  have hb:0≤b:=actualCutoffBand_nonneg T N (z 1)
  have hm:0≤m:=add_nonneg (abs_nonneg _) hb
  have hη1(a:I):|D a η z|≤B*b:=by
    change |D a (fun y:E=>tailCutoff T N (y 1)) z|≤_
    rw [tailCutoff_radial_D]
    split
    · exact (hη T N (z 1)).1
    · rw [abs_zero];positivity
  have hη2(a b':I):|D a (D b' η) z|≤B*b:=by
    change |D a (D b' (fun y:E=>tailCutoff T N (y 1))) z|≤_
    rw [tailCutoff_radial_DD]
    split
    · exact (hη T N (z 1)).2
    · rw [abs_zero];positivity
  have hχs:ContDiffOn ℝ ∞ χ c.chartHorizonDomain:=c.chartCalibration_horizon_smooth (p.smooth i).contDiffOn
  have hηs:ContDiffOn ℝ ∞ η c.chartHorizonDomain:=(tailCutoff_radial_smooth T N).contDiffOn
  have hφs:ContDiffOn ℝ ∞ φ c.chartHorizonDomain:=hχs.mul hηs
  have h0(y:E)(hy:y∈c.chartHorizonDomain):D 0 φ y=0:=
    p.calibration_tailCutoff_time_zero i T N hy
  obtain ⟨hχ0,hχ1,hχ2,hrot⟩:=hχ z hz
  have hAB:A≤A*B:=by nlinarith
  have hAC:4*A*B≤C:=by dsimp [C];nlinarith [sq_nonneg A]
  have hbound:A*|η z|+3*A*(B*b)≤C*m:=by
    have hle:A*|η z|≤(A*B)*|η z|:=mul_le_mul_of_nonneg_right hAB (abs_nonneg _)
    have hh:0≤A*B:=by positivity
    have h1:(A*B)*|η z|≤(4*A*B)*|η z|:=mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
    have h2:3*A*(B*b)≤(4*A*B)*b:=by
      have hc:3*A*B≤4*A*B:=by nlinarith
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc hb
    calc
      _≤(4*A*B)*m:=by dsimp [m];nlinarith
      _≤_:=mul_le_mul_of_nonneg_right hAC hm
  refine ⟨fun a=>?_,fun a b'=>?_,?_⟩
  · rw [scaled_partial_of_time_constant c.chartHorizonDomain_open h0 hz,
      show D a φ z=D a (fun y=>χ y*η y) z from rfl,
      D_product c.chartHorizonDomain_open hχs hηs hz]
    calc
      _≤|D a χ z*η z|+|χ z*D a η z|:=abs_add_le _ _
      _≤A*|η z|+A*(B*b):=add_le_add
        (abs_mul_le_mul_bound (hχ1 a) le_rfl) (abs_mul_le_mul_bound hχ0 (hη1 a))
      _≤A*|η z|+3*A*(B*b):=by
        have h:0≤A*(B*b):=by positivity
        linarith
      _≤_:=hbound
  · rw [scaled_second_of_time_constant c.chartHorizonDomain_open hφs h0 hz,
      show D a (D b' φ) z=D a (D b' (fun y=>χ y*η y)) z from rfl,
      D_product_second c.chartHorizonDomain_open hχs hηs hz]
    calc
      _≤(|D a (D b' χ) z*η z|+|χ z*D a (D b' η) z|)+
          (|D b' χ z*D a η z|+|D a χ z*D b' η z|):=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _≤(A*|η z|+A*(B*b))+(A*(B*b)+A*(B*b)):=
        add_le_add (add_le_add (abs_mul_le_mul_bound (hχ2 a b') le_rfl)
          (abs_mul_le_mul_bound hχ0 (hη2 a b')))
          (add_le_add (abs_mul_le_mul_bound (hχ1 b') (hη1 a))
            (abs_mul_le_mul_bound (hχ1 a) (hη1 b')))
      _≤_:=by linarith
  · have he:=p.calibration_tailCutoff_rotation i T N hz
    dsimp only at he
    change (∑ a:Fin 3,c.chartRotGenerator z a*D (angularIndex a) φ z)=
      η z*∑ a:Fin 3,c.chartRotGenerator z a*D (angularIndex a) χ z at he
    rw [he,abs_mul]
    have hsum:|∑ a:Fin 3,c.chartRotGenerator z a*D (angularIndex a) χ z|≤3*A^2:=by
      by_cases hs:c.horizonSectionPoint z∈tsupport (p.weight i)
      · calc
          _≤∑ a:Fin 3,|c.chartRotGenerator z a*D (angularIndex a) χ z|:=Finset.abs_sum_le_sum_abs _ _
          _≤∑ _ :Fin 3,A^2:=Finset.sum_le_sum fun a _=>by
            rw [pow_two]
            exact abs_mul_le_mul_bound (hrot hs a) (hχ1 (angularIndex a))
          _=_:=by norm_num
      · have hzero:∀ a:Fin 3,D (angularIndex a) χ z=0:=
          fun a=>(c.chartCalibration_jets_zero_outside hz hs).2.1 (angularIndex a)
        simp only [hzero,mul_zero,Finset.sum_const_zero,abs_zero]
        positivity
    calc
      _≤|η z| *(3*A^2):=mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _≤C*|η z|:=by
        rw [mul_comm C]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        dsimp [C]
        have h:0≤4*A*B:=by positivity
        linarith

end HorizonShell4.AngularPartition
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
