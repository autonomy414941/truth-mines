import TruthMines.Results.WeylBlackLens.ConeSlopeControl
import TruthMines.Results.WeylBlackLens.Faces
import Mathlib.Tactic

/-!
An interface control outside the submitted theorem package. At the
Emparan–Reall ring parameters λ=1/2, ν=1/4 the genuine non-unit opening
is tested in signed Weyl height, with actual primitive lattice complements.
Only the needed components of the physical axis Gram field are used.
This is not a complete VacuumExterior or a global metric witness.
-/

namespace TruthMines.Results.WeylBlackLens.ERCorner

open Set Filter Topology Matrix
open TruthMines.Results.VacuumLens

noncomputable section

def erAngles : Angles :=
  ⟨opening (1/2) (1/4),1,nonunit_deficit_control.1,
    nonunit_deficit_control.2.1.le,zero_lt_one,le_rfl⟩

def erPattern : Pattern where
  h := 4/9
  left := ⟨{4/9,10/9},fun t => if t=4/9 then (1,0) else (0,1),10/9⟩
  right := ⟨{4/9},fun _ => (1,0),4/9⟩
  generator := ![1,0,Real.sqrt (1/3)]
  angles := fun d => match d with | .left => erAngles | .right => Angles.smooth

def erI : ℝ := -(2/3)
def erU (z : ℝ) : ℝ := (4/3+z)/(-z)
def erV (z : ℝ) : ℝ := (-16/9-z)/(4/9-z)

theorem erHeights :
    erPattern.h = height (1/2) (1/4) 1 (-4) -
      height (1/2) (1/4) (-1) (-4) ∧
    erPattern.h-erPattern.left.tip =
      height (1/2) (1/4) 1 (-4) - height (1/2) (1/4) 1 (-1) ∧
    erPattern.h-erPattern.left.tip = erI := by
  norm_num [erPattern,height,scaleSq,erI]

theorem erU_left : Tendsto erU (𝓝[<] erI) (𝓝[<] (1:ℝ)) := by
  have hc : ContinuousAt erU erI := by
    unfold erU erI
    fun_prop (disch := norm_num)
  have he : erU erI = 1 := by norm_num [erU,erI]
  rw [← he]
  rw [tendsto_nhdsWithin_iff]
  refine ⟨hc.continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hh : z < erI := hz
  have hd : 0 < -z := by unfold erI at hh; linarith
  change erU z < erU erI
  rw [he]
  unfold erU
  rw [div_lt_iff₀ hd]
  unfold erI at hh
  linarith

theorem erV_right : Tendsto erV (𝓝[>] erI) (𝓝[<] (-1:ℝ)) := by
  have hc : ContinuousAt erV erI := by
    unfold erV erI
    fun_prop (disch := norm_num)
  have he : erV erI = -1 := by norm_num [erV,erI]
  have hz0 : ∀ᶠ z in 𝓝[>] erI, z < (0:ℝ) :=
    (eventually_lt_nhds (show erI < 0 by norm_num [erI])).filter_mono nhdsWithin_le_nhds
  rw [← he]
  rw [tendsto_nhdsWithin_iff]
  refine ⟨hc.continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin,hz0] with z hz h0
  have hh : erI < z := hz
  have hd : 0 < 4/9-z := by linarith
  change erV z < erV erI
  rw [he]
  unfold erV
  rw [div_lt_iff₀ hd]
  unfold erI at hh
  linarith

theorem erHeight_left (z : ℝ) (hz : z < erI) :
    height (1/2) (1/4) (erU z) (-1) = 2/9-z := by
  unfold erI at hz
  have hn : -z ≠ 0 := by linarith
  have hu : erU z + 1 ≠ 0 := by
    unfold erU
    intro h
    have h' : (4/3+z)/(-z) = (-1:ℝ) := by linarith
    rw [div_eq_iff hn] at h'
    linarith
  have he : height (1/2) (1/4) (erU z) (-1) =
      (14/9+2/9*erU z)/(erU z+1) := by
    unfold height scaleSq
    have hx : erU z - (-1) ≠ 0 := by simpa [sub_neg_eq_add] using hu
    field_simp [hu,hx]
    ring
  rw [he,div_eq_iff hu]
  have hc : erU z * (-z) = 4/3+z := by unfold erU; exact div_mul_cancel₀ _ hn
  linear_combination -hc

theorem erHeight_right (z : ℝ) (_hz : erI < z) (h0 : z < 0) :
    height (1/2) (1/4) 1 (erV z) = 2/9-z := by
  have hn : (4:ℝ)/9-z ≠ 0 := by linarith
  have hv : 1-erV z ≠ 0 := by
    unfold erV
    intro h
    have h' : (-16/9-z)/(4/9-z) = (1:ℝ) := by linarith
    rw [div_eq_iff hn] at h'
    linarith
  have he : height (1/2) (1/4) 1 (erV z) =
      (2+2/9*erV z)/(1-erV z) := by
    unfold height scaleSq
    field_simp [hv]
    ring
  rw [he,div_eq_iff hv]
  have hc : erV z * (4/9-z) = -16/9-z := by unfold erV; exact div_mul_cancel₀ _ hn
  linear_combination hc

theorem erHeight_at : height (1/2) (1/4) 1 (-1) = 2/9-erI := by
  norm_num [height,scaleSq,erI]

private theorem left_outside (z : ℝ) (hz : z < erI) :
    erPattern.n z = rotation (0,1) := by
  have h0 : z < 0 := hz.trans (by norm_num [erI])
  have hx : (10:ℝ)/9 < 4/9-z := by unfold erI at hz; linarith
  unfold Pattern.n
  rw [ite_eq_left h0]
  change rotation (erPattern.left.rod (erPattern.left.previous (4/9) (4/9-z))) = _
  rw [VacuumExterior.before_site (i := 10/9)]
  · norm_num [erPattern]
  · simp [erPattern]
  · norm_num
  · exact hx
  · intro j hj _
    simp [erPattern] at hj
    rcases hj with rfl|rfl <;> norm_num

private theorem left_inside (z : ℝ) (hz : erI < z) (h0 : z < 0) :
    erPattern.n z = rotation (1,0) := by
  have hx : 4/9-z < (10:ℝ)/9 := by unfold erI at hz; linarith
  unfold Pattern.n
  rw [ite_eq_left h0]
  change rotation (erPattern.left.rod (erPattern.left.previous (4/9) (4/9-z))) = _
  rw [VacuumExterior.before_site (i := 4/9)]
  · simp [erPattern]
  · simp [erPattern]
  · exact le_rfl
  · linarith
  · intro j hj hh
    simp [erPattern] at hj
    rcases hj with rfl|rfl
    · exact le_rfl
    · exact False.elim (hx.not_gt hh)

private theorem erFace_out : erPattern.face .left erI = rotation (0,1) := by
  unfold Pattern.face End.germ
  have hh : Tendsto erPattern.n (𝓝[<] erI) (𝓝 (rotation (0,1))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (left_outside z hz).symm
  exact hh.limUnder_eq

private theorem erFace_in : erPattern.face .right erI = rotation (1,0) := by
  unfold Pattern.face End.germ
  have hh : Tendsto erPattern.n (𝓝[>] erI) (𝓝 (rotation (1,0))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show erI < 0 by norm_num [erI])).filter_mono nhdsWithin_le_nhds]
      with z hz h0
    exact (left_inside z hz h0).symm
  exact hh.limUnder_eq

/-- The metric is reflected into the left-corner convention and its
angular axes exchanged. The hypotheses are the actual ER restricted
angular metric entries in inverse height coordinates near the two
axis faces, and the stationary Gram at the nut. No off-axis data is used. -/
theorem erPeriod_control (w : Weyl)
    (hnut : w.g (0,erI) 0 0 = -lapseSq (1/2))
    (hout : ∀ᶠ z in 𝓝[<] erI,
      w.g (0,z) 1 1 = angular22 (1/2) (1/4) (erU z) (-1))
    (hin : ∀ᶠ z in 𝓝[>] erI,
      w.g (0,z) 2 2 = angular11 (1/2) (1/4) 1 (erV z)) :
    period w erPattern .left erI 1 erAngles.first ∧
    period w erPattern .right erI erAngles.first 1 := by
  have hr : lapse w erI = Real.sqrt (lapseSq (1/2)) := by simp [lapse,hnut]
  obtain ⟨ho,hi⟩ := face_limits (1/2) (1/4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨no,ni⟩ := normalized_faces (1/2) (1/4) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · unfold period
    rw [erFace_out]
    refine ⟨(1,0),by norm_num [rotation],?_⟩
    change Tendsto _ (𝓝[<] erI) (𝓝 (opening (1/2) (1/4)/(1*lapse w erI)))
    rw [one_mul,hr,← no]
    apply (ho.comp erU_left).congr'
    filter_upwards [self_mem_nhdsWithin,hout] with z hz hz'
    have hh := erHeight_left z hz
    simp [End.sign,rotation,dotProduct,mulVec,Fin.sum_univ_three,hz']
    have ht := erHeight_at
    simp only [one_div] at hh ht
    rw [hh,ht,show 2/9-z-(2/9-erI)=erI-z by ring]
  · unfold period
    rw [erFace_in]
    refine ⟨(0,1),by norm_num [rotation],?_⟩
    change Tendsto _ (𝓝[>] erI) (𝓝 (1/(opening (1/2) (1/4)*lapse w erI)))
    rw [hr,← ni]
    apply (hi.comp erV_right).congr'
    filter_upwards [self_mem_nhdsWithin,hin,
      (eventually_lt_nhds (show erI < 0 by norm_num [erI])).filter_mono nhdsWithin_le_nhds]
      with z hz hz' h0
    have hh := erHeight_right z hz h0
    simp [End.sign,rotation,dotProduct,mulVec,Fin.sum_univ_three,hz']
    have ht := erHeight_at
    simp only [one_div] at hh ht
    rw [hh,ht,show 2/9-erI-(2/9-z)=z-erI by ring]

/-- Actual ER Gram restricted to the two faces. The angular basis is
swapped, and the height is shifted and reflected, as in erPattern.
No claim about its off-axis coordinate field is made here. -/
def erGram (u v : ℝ) : Mat :=
  let g00 := -(1+v/2)/(1+u/2)
  let g02 := Real.sqrt (boostSq (1/2) (1/4) * scaleSq (1/2) (1/4)) *
    (1+v)/(1+u/2)
  !![g00,0,g02; 0,angular22 (1/2) (1/4) u v,0;
    g02,0,angular11 (1/2) (1/4) u v]

def erAxisGram (z : ℝ) : Mat :=
  if z < erI then erGram (erU z) (-1) else erGram 1 (erV z)

/-- Boundary-only datum used to instantiate period, not VacuumExterior. -/
def erAxisControl : Weyl :=
  ⟨fun p => erAxisGram p.2,fun _ => 0,fun _ => 0,fun _ => 0,
    fun _ => 0,fun _ => 0,fun _ => 0⟩

theorem erAxisPeriods :
    period erAxisControl erPattern .left erI 1 erAngles.first ∧
    period erAxisControl erPattern .right erI erAngles.first 1 := by
  apply erPeriod_control
  · norm_num [erAxisControl,erAxisGram,erGram,erV,erI,lapseSq]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change erAxisGram z 1 1 = _
    rw [erAxisGram,ite_eq_left (show z<erI from hz)]
    rfl
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change erAxisGram z 2 2 = _
    rw [erAxisGram,ite_eq_right (show ¬ z<erI from (show erI<z from hz).not_gt)]
    rfl


/-- Local product-cone control of the second tested corner, with two
different deficits. Its primitive basis has nonorthogonal columns
(1,0) and (1,1). This is a local metric model, not a full exterior. -/
def innerPattern : Pattern where
  h := 1
  left := ⟨{1,2,4},fun t=> if t=1 then (1,1) else if t=2 then (1,0) else (0,1),4⟩
  right := ⟨{1},fun _=>(1,0),1⟩
  generator := time
  angles := fun d => match d with
    | .left => ⟨1/2,3/4,by norm_num,by norm_num,by norm_num,by norm_num⟩
    | .right => Angles.smooth

def innerGram (z : ℝ) : Mat :=
  if z < -1 then !![-1,0,0;0,0,0;0,0, (3/2)*(-1-z)]
  else let a := (2/3)*(z+1)
       !![-1,0,0;0,a,-a;0,-a,a]

def innerAxisControl : Weyl :=
  ⟨fun p=>innerGram p.2,fun _=>0,fun _=>0,fun _=>0,
    fun _=>0,fun _=>0,fun _=>0⟩

private theorem innerFace_out : innerPattern.face .left (-1) = rotation (1,0) := by
  unfold Pattern.face End.germ
  have hh : Tendsto innerPattern.n (𝓝[<] (-1:ℝ)) (𝓝 (rotation (1,0))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (-3:ℝ)< -1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with z hz h3
    have h0 : z < 0 := (show z< -1 from hz).trans (by norm_num)
    unfold Pattern.n
    rw [ite_eq_left h0]
    change rotation (1,0) = rotation (innerPattern.left.rod (innerPattern.left.previous 1 (1-z)))
    rw [VacuumExterior.before_site (i:=2)]
    · norm_num [innerPattern]
    · simp [innerPattern]
    · norm_num
    · linarith [show z < -1 from hz]
    · intro j hj h
      simp [innerPattern] at hj
      rcases hj with rfl|rfl|rfl <;> linarith
  exact hh.limUnder_eq

private theorem innerFace_in : innerPattern.face .right (-1) = rotation (1,1) := by
  unfold Pattern.face End.germ
  have hh : Tendsto innerPattern.n (𝓝[>] (-1:ℝ)) (𝓝 (rotation (1,1))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (-1:ℝ)<0 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with z hz h0
    unfold Pattern.n
    rw [ite_eq_left h0]
    change rotation (1,1) = rotation (innerPattern.left.rod (innerPattern.left.previous 1 (1-z)))
    rw [VacuumExterior.before_site (i:=1)]
    · norm_num [innerPattern]
    · simp [innerPattern]
    · exact le_rfl
    · linarith
    · intro j hj h
      simp [innerPattern] at hj
      rcases hj with rfl|rfl|rfl <;> linarith [show (-1:ℝ)<z from hz]
  exact hh.limUnder_eq

theorem innerAxisPeriods :
    period innerAxisControl innerPattern .left (-1) (1/2) (3/4) ∧
    period innerAxisControl innerPattern .right (-1) (3/4) (1/2) := by
  have hl : lapse innerAxisControl (-1) = 1 := by
    norm_num [lapse,innerAxisControl,innerGram]
  constructor
  · unfold period
    rw [innerFace_out]
    refine ⟨(1,1),by norm_num [rotation],?_⟩
    rw [hl, mul_one,show ((3:ℝ)/4)/(1/2)=3/2 by norm_num]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h : z < -1 := hz
    have hm : rotation (1,1) ⬝ᵥ innerAxisControl.g (0,z) *ᵥ rotation (1,1) =
        (3/2)*(-1-z) := by
      simp [innerAxisControl,innerGram,ite_eq_left h,rotation,dotProduct,
        mulVec,Fin.sum_univ_three]
    have hd : End.left.sign * (z - (-1)) = -1-z := by
      simp [End.sign]
      ring
    change (3:ℝ)/2 = (rotation (1,1) ⬝ᵥ innerAxisControl.g (0,z) *ᵥ rotation (1,1))/
      (End.left.sign*(z-(-1)))
    rw [hm,hd]
    exact (mul_div_cancel_right₀ _ (by linarith : (-1:ℝ)-z ≠ 0)).symm
  · unfold period
    rw [innerFace_in]
    refine ⟨(1,0),by norm_num [rotation],?_⟩
    rw [hl,mul_one,show ((1:ℝ)/2)/(3/4)=2/3 by norm_num]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h : (-1:ℝ)<z := hz
    simp [innerAxisControl,innerGram,ite_eq_right h.not_gt,End.sign,rotation,dotProduct,
      mulVec,Fin.sum_univ_three]
    have hne : z+1 ≠ 0 := by linarith
    field_simp [hne] <;> ring

-- The second spectral limit is the reciprocal surviving-block slope
-- multiplied by the squared distance between corners.
example : ((1:ℝ)/2)*2^2/((3/4)*1)=8/3 ∧
    ((3:ℝ)/4)*2^2/((1/2)*1)=6 := by norm_num


#print axioms erAxisPeriods
#print axioms innerAxisPeriods

end

end TruthMines.Results.WeylBlackLens.ERCorner
