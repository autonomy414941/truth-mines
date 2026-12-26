module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SubextremalTeukolsky
public import TruthMines.Results.SubextremalKerrHorizonGluing.Defs

/-!
# Subextremal Kerr Horizon Conformal Uniformization and Full-Spin Operator Invertibility

Completes the uniformized tracefree bundle calculus, strict separation, compact-perturbation
Fredholm reduction, and full-spin (`b ∈ (-1, 1)`, all `m ∈ 2ℤ`) analytic `ContinuousLinearEquiv`
invertibility of Operator 1 (`subextremalPSubEquiv`) and Operator 2 (`subextremalQShearEquiv`).
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing
open TruthMines.BlackHoleUniqueness

/-! ### 6. Unit-Mass Kerr Event-Horizon Conformal Uniformization and `SO(3)` Tracefree Bundle Calculus -/

/-- Multiplication by an invertible `a : SmoothSphereFn` (`a * a_inv = 1`) as a `ContinuousLinearEquiv`
on `SphereH s`. -/
def mulSmoothSphereEquiv (a a_inv : SmoothSphereFn) (ha : a * a_inv = 1) (s : ℕ) :
    SphereH s ≃L[ℝ] SphereH s :=
  ContinuousLinearEquiv.equivOfInverse
    (mulSmoothCLM a s)
    (mulSmoothCLM a_inv s)
    (fun u => congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (mulSmoothCLM a_inv s).comp (mulSmoothCLM a s))
      (L₂ := ContinuousLinearMap.id ℝ (SphereH s)) fun f => by
        dsimp
        rw [mulSmoothCLM_smooth, mulSmoothCLM_smooth]
        congr 1
        rw [← mul_assoc, mul_comm a_inv a, ha, one_mul])) u)
    (fun u => congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (mulSmoothCLM a s).comp (mulSmoothCLM a_inv s))
      (L₂ := ContinuousLinearMap.id ℝ (SphereH s)) fun f => by
        dsimp
        rw [mulSmoothCLM_smooth, mulSmoothCLM_smooth]
        congr 1
        rw [← mul_assoc, ha, one_mul])) u)

lemma halfTurnCLM_mulSmoothCLM_of_even {a : SmoothSphereFn}
    (ha_even : SmoothSphereFn.halfTurnLinear a = a) (s : ℕ) (u : SphereH s) :
    halfTurnCLM s (mulSmoothCLM a s u) = mulSmoothCLM a s (halfTurnCLM s u) := by
  refine congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
    (L₁ := (halfTurnCLM s).comp (mulSmoothCLM a s))
    (L₂ := (mulSmoothCLM a s).comp (halfTurnCLM s)) fun f => ?_)) u
  dsimp
  rw [mulSmoothCLM_smooth, halfTurnCLM_smooth, halfTurnCLM_smooth, mulSmoothCLM_smooth]
  congr 1
  ext c p
  change a.chart c (halfTurn2 p) * f.chart c (halfTurn2 p) =
    a.chart c p * f.chart c (halfTurn2 p)
  have h1 : a.chart c (halfTurn2 p) = (SmoothSphereFn.halfTurnLinear a).chart c p := rfl
  rw [h1, ha_even]

/-- Multiplication by an `R_π`-even invertible `a : SmoothSphereFn` (`a * a_inv = 1`) as a
`ContinuousLinearEquiv` on `SphereEvenH s`. -/
def mulSmoothEvenEquiv (a a_inv : SmoothSphereFn) (ha : a * a_inv = 1)
    (ha_even : SmoothSphereFn.halfTurnLinear a = a) (s : ℕ) :
    SphereEvenH s ≃L[ℝ] SphereEvenH s :=
  restrictSphereEvenEquiv (mulSmoothSphereEquiv a a_inv ha s)
    (halfTurnCLM_mulSmoothCLM_of_even ha_even s)

/-- Unit-mass Kerr spin `a(b) = 2 b / (1 + b²)` parameterized by `b = a / r_+ ∈ (-1, 1)`. -/
def unitKerrSpin (b : ℝ) : ℝ :=
  2 * b / (1 + b ^ 2)

/-- Unit-mass Kerr outer event-horizon radius `r_+(1, a(b)) = 2 / (1 + b²)`. -/
def unitKerrRPlus (b : ℝ) : ℝ :=
  2 / (1 + b ^ 2)

/-- Unit-mass Kerr surface gravity `κ_ℋ(1, a(b)) = (1 - b²) / 4`. -/
def unitKerrKappa (b : ℝ) : ℝ :=
  (1 - b ^ 2) / 4

/-- Unit-mass Kerr horizon angular velocity `Ω_ℋ(1, a(b)) = b / 2`. -/
def unitKerrOmH (b : ℝ) : ℝ :=
  b / 2

lemma abs_unitKerrSpin_lt_one {b : ℝ} (hb : |b| < 1) : |unitKerrSpin b| < 1 := by
  unfold unitKerrSpin
  have hd : 0 < 1 + b ^ 2 := by positivity
  rw [abs_div, abs_of_pos hd, div_lt_one hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlt : |b| < 1 := hb
  have hsq : (1 - |b|) ^ 2 > 0 := sq_pos_of_ne_zero (by linarith)
  have habs2 : |b| ^ 2 = b ^ 2 := sq_abs b
  nlinarith

lemma unitKerrKappa_pos {b : ℝ} (hb : |b| < 1) : 0 < unitKerrKappa b := by
  unfold unitKerrKappa
  have hb_lt := abs_lt.mp hb
  nlinarith [hb_lt.1, hb_lt.2]

lemma kerrOuterHorizonRadius_unit_eq {b : ℝ} (hb : |b| ≤ 1) :
    kerrOuterHorizonRadius 1 (unitKerrSpin b) = unitKerrRPlus b := by
  unfold kerrOuterHorizonRadius unitKerrSpin unitKerrRPlus
  have hd : 1 + b ^ 2 ≠ 0 := by positivity
  have h1b2 : 0 ≤ 1 - b ^ 2 := by
    have hb_le := abs_le.mp hb
    nlinarith [hb_le.1, hb_le.2]
  have hrad : (1 : ℝ) ^ 2 - (2 * b / (1 + b ^ 2)) ^ 2 = ((1 - b ^ 2) / (1 + b ^ 2)) ^ 2 := by
    field_simp [hd]; ring
  rw [hrad, Real.sqrt_sq (div_nonneg h1b2 (by positivity))]
  field_simp [hd]; ring

lemma kerrSurfaceGravity_unit_eq {b : ℝ} (hb : |b| ≤ 1) :
    kerrSurfaceGravity 1 (unitKerrSpin b) = unitKerrKappa b := by
  unfold kerrSurfaceGravity
  rw [kerrOuterHorizonRadius_unit_eq hb]
  unfold unitKerrSpin unitKerrRPlus unitKerrKappa
  have hd : 1 + b ^ 2 ≠ 0 := by positivity
  have h1b2 : 0 ≤ 1 - b ^ 2 := by
    have hb_le := abs_le.mp hb
    nlinarith [hb_le.1, hb_le.2]
  have hrad : (1 : ℝ) ^ 2 - (2 * b / (1 + b ^ 2)) ^ 2 = ((1 - b ^ 2) / (1 + b ^ 2)) ^ 2 := by
    field_simp [hd]; ring
  rw [hrad, Real.sqrt_sq (div_nonneg h1b2 (by positivity))]
  field_simp [hd]; ring

lemma kerrHorizonAngularVelocity_unit_eq {b : ℝ} (hb : |b| ≤ 1) :
    kerrHorizonAngularVelocity 1 (unitKerrSpin b) = unitKerrOmH b := by
  unfold kerrHorizonAngularVelocity
  rw [kerrOuterHorizonRadius_unit_eq hb]
  unfold unitKerrSpin unitKerrRPlus unitKerrOmH
  have hd : 1 + b ^ 2 ≠ 0 := by positivity
  field_simp [hd]

/-- Carter stereographic weight `w_b(p) = 1 + b² ((1 - |p|²) / (1 + |p|²))² > 0` (identical in
North and South charts). -/
def unitKerrW (b : ℝ) (p : Pt2) : ℝ :=
  1 + b ^ 2 * ((1 - normSq2 p) / (1 + normSq2 p)) ^ 2

lemma unitKerrW_pos (b : ℝ) (p : Pt2) : 0 < unitKerrW b p := by
  unfold unitKerrW; positivity

lemma contDiff_unitKerrW (b : ℝ) : ContDiff ℝ smoothOrder (unitKerrW b) := by
  unfold unitKerrW
  exact contDiff_const.add
    (contDiff_const.mul
      (((contDiff_const.sub contDiff_normSq2_smooth).div
        (contDiff_const.add contDiff_normSq2_smooth)
        fun p => one_add_normSq2_ne_zero p).pow 2))

lemma unitKerrW_halfTurn2 (b : ℝ) (p : Pt2) :
    unitKerrW b (halfTurn2 p) = unitKerrW b p := by
  have hn : normSq2 (halfTurn2 p) = normSq2 p := by
    unfold halfTurn2 normSq2; dsimp; ring
  unfold unitKerrW; rw [hn]

lemma unitKerrW_stereoTransition2 (b : ℝ) {p : Pt2} (hp : normSq2 p ≠ 0) :
    unitKerrW b (stereoTransition2 p) = unitKerrW b p := by
  unfold unitKerrW
  rw [normSq2_stereoTransition2 hp]
  congr 2
  have h1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have h2 : 1 + 1 / normSq2 p ≠ 0 := by
    have hp_pos : 0 < normSq2 p := lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm hp)
    positivity
  have hneg : (1 - 1 / normSq2 p) / (1 + 1 / normSq2 p) =
      -((1 - normSq2 p) / (1 + normSq2 p)) := by
    rw [div_eq_iff h2]
    apply eq_of_sub_eq_zero; field_simp [hp, h1]; ring
  rw [hneg, neg_sq]

/-- Isotropic part `16 / ((1 + |p|²)² w_b(p))` of the unit-mass Kerr horizon 2-sphere metric. -/
def unitKerrHorA0 (b : ℝ) (p : Pt2) : ℝ :=
  16 / ((1 + normSq2 p) ^ 2 * unitKerrW b p)

/-- Anisotropic radial coefficient `64 b² (2 + b² + b² z²) / ((1 + b²)² w_b(p) (1 + |p|²)⁴)` of
the unit-mass Kerr horizon 2-sphere metric. -/
def unitKerrHorB0 (b : ℝ) (p : Pt2) : ℝ :=
  64 * b ^ 2 * (2 + b ^ 2 + b ^ 2 * ((1 - normSq2 p) / (1 + normSq2 p)) ^ 2) /
    ((1 + b ^ 2) ^ 2 * unitKerrW b p * (1 + normSq2 p) ^ 4)

/-- Unit-mass Kerr event-horizon 2-sphere metric components `g_{ℋ, AB}(b, p)` in either North or
South stereographic chart (`A, B ∈ {2, 3}`). -/
def unitKerrHorG22 (b : ℝ) (p : Pt2) : ℝ :=
  unitKerrHorA0 b p - unitKerrHorB0 b p * p.1 ^ 2

def unitKerrHorG23 (b : ℝ) (p : Pt2) : ℝ :=
  -unitKerrHorB0 b p * p.1 * p.2

def unitKerrHorG33 (b : ℝ) (p : Pt2) : ℝ :=
  unitKerrHorA0 b p - unitKerrHorB0 b p * p.2 ^ 2

/-- Exact determinant `256 / ((1 + b²)² (1 + |p|²)⁴)` of `unitKerrHorG`. -/
def unitKerrHorDet (b : ℝ) (p : Pt2) : ℝ :=
  256 / ((1 + b ^ 2) ^ 2 * (1 + normSq2 p) ^ 4)

lemma unitKerrHorDet_pos (b : ℝ) (p : Pt2) : 0 < unitKerrHorDet b p := by
  unfold unitKerrHorDet
  have h1 : 0 < 1 + normSq2 p := by linarith [normSq2_nonneg p]
  positivity

lemma unitKerrHor_det_eq (b : ℝ) (p : Pt2) :
    unitKerrHorG22 b p * unitKerrHorG33 b p - (unitKerrHorG23 b p) ^ 2 =
      unitKerrHorDet b p := by
  have h1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hb : 1 + b ^ 2 ≠ 0 := by positivity
  have hw : unitKerrW b p ≠ 0 := ne_of_gt (unitKerrW_pos b p)
  unfold unitKerrHorG22 unitKerrHorG23 unitKerrHorG33 unitKerrHorA0 unitKerrHorB0 unitKerrHorDet
  unfold unitKerrW at hw ⊢
  apply eq_of_sub_eq_zero
  field_simp [h1, hb, hw]
  unfold normSq2
  ring

lemma unitKerrHorG22_pos (b : ℝ) (p : Pt2) : 0 < unitKerrHorG22 b p := by
  have h1 : 0 < 1 + normSq2 p := by linarith [normSq2_nonneg p]
  have hb : 0 < 1 + b ^ 2 := by positivity
  have hw : 0 < unitKerrW b p := unitKerrW_pos b p
  have h1_ne : 1 + normSq2 p ≠ 0 := ne_of_gt h1
  have hb_ne : 1 + b ^ 2 ≠ 0 := ne_of_gt hb
  have hw_ne : unitKerrW b p ≠ 0 := ne_of_gt hw
  -- Direct sum-of-squares positivity: `A0 - B0 X^2 ≥ A0 - B0 r^2 = 16 w / ((1+b^2)^2 (1+r^2)^2) > 0`!
  have hB0_nn : 0 ≤ unitKerrHorB0 b p := by
    unfold unitKerrHorB0; positivity
  have hrad_pos : unitKerrHorA0 b p - unitKerrHorB0 b p * normSq2 p =
      16 * unitKerrW b p / ((1 + b ^ 2) ^ 2 * (1 + normSq2 p) ^ 2) := by
    unfold unitKerrHorA0 unitKerrHorB0 unitKerrW
    apply eq_of_sub_eq_zero
    field_simp [h1_ne, hb_ne, hw_ne]
    unfold normSq2; ring
  have hle : p.1 ^ 2 ≤ normSq2 p := by unfold normSq2; linarith [sq_nonneg p.2]
  have hsub : unitKerrHorB0 b p * p.1 ^ 2 ≤ unitKerrHorB0 b p * normSq2 p :=
    mul_le_mul_of_nonneg_left hle hB0_nn
  have hrhs_pos : 0 < 16 * unitKerrW b p / ((1 + b ^ 2) ^ 2 * (1 + normSq2 p) ^ 2) := by
    positivity
  unfold unitKerrHorG22
  linarith

/-- Inverse metric `(unitKerrHorG(b, p))⁻¹` components. -/
def unitKerrHorInv22 (b : ℝ) (p : Pt2) : ℝ :=
  unitKerrHorG33 b p / unitKerrHorDet b p

def unitKerrHorInv23 (b : ℝ) (p : Pt2) : ℝ :=
  -unitKerrHorG23 b p / unitKerrHorDet b p

def unitKerrHorInv33 (b : ℝ) (p : Pt2) : ℝ :=
  unitKerrHorG22 b p / unitKerrHorDet b p

lemma contDiff_unitKerrHorG (b : ℝ) :
    ContDiff ℝ smoothOrder (unitKerrHorG22 b) ∧
    ContDiff ℝ smoothOrder (unitKerrHorG23 b) ∧
    ContDiff ℝ smoothOrder (unitKerrHorG33 b) := by
  have h1 : ContDiff ℝ smoothOrder (fun p : Pt2 => 1 + normSq2 p) :=
    contDiff_const.add contDiff_normSq2_smooth
  have hw := contDiff_unitKerrW b
  have hA0 : ContDiff ℝ smoothOrder (unitKerrHorA0 b) :=
    contDiff_const.div ((h1.pow 2).mul hw) fun p =>
      mul_ne_zero (pow_ne_zero 2 (one_add_normSq2_ne_zero p)) (ne_of_gt (unitKerrW_pos b p))
  have hz2 : ContDiff ℝ smoothOrder (fun p : Pt2 => ((1 - normSq2 p) / (1 + normSq2 p)) ^ 2) :=
    (((contDiff_const.sub contDiff_normSq2_smooth).div h1 fun p =>
      one_add_normSq2_ne_zero p).pow 2)
  have hB0 : ContDiff ℝ smoothOrder (unitKerrHorB0 b) :=
    (contDiff_const.mul (contDiff_const.add (contDiff_const.mul hz2))).div
      ((contDiff_const.mul hw).mul (h1.pow 4)) fun p =>
      mul_ne_zero (mul_ne_zero (by positivity) (ne_of_gt (unitKerrW_pos b p)))
        (pow_ne_zero 4 (one_add_normSq2_ne_zero p))
  exact ⟨hA0.sub (hB0.mul (contDiff_fst.pow 2)),
         (hB0.neg.mul contDiff_fst).mul contDiff_snd,
         hA0.sub (hB0.mul (contDiff_snd.pow 2))⟩

lemma contDiff_unitKerrHorInv (b : ℝ) :
    ContDiff ℝ smoothOrder (unitKerrHorInv22 b) ∧
    ContDiff ℝ smoothOrder (unitKerrHorInv23 b) ∧
    ContDiff ℝ smoothOrder (unitKerrHorInv33 b) := by
  obtain ⟨hg22, hg23, hg33⟩ := contDiff_unitKerrHorG b
  have hdet : ContDiff ℝ smoothOrder (unitKerrHorDet b) :=
    contDiff_const.div (contDiff_const.mul ((contDiff_const.add contDiff_normSq2_smooth).pow 4))
      fun p => mul_ne_zero (by positivity) (pow_ne_zero 4 (one_add_normSq2_ne_zero p))
  have hdet_ne : ∀ p : Pt2, unitKerrHorDet b p ≠ 0 := fun p => ne_of_gt (unitKerrHorDet_pos b p)
  exact ⟨hg33.div hdet hdet_ne, hg23.neg.div hdet hdet_ne, hg22.div hdet hdet_ne⟩


/-- Radial derivative coefficient `(-2 b² / ((1 + b²)(1 + |p|²)²)) E_b(|p|²)` appearing in `D Θ_b(p)`. -/
def dThetaFwdCoeff (b : ℝ) (p : Pt2) : ℝ :=
  -2 * b ^ 2 / ((1 + b ^ 2) * (1 + normSq2 p) ^ 2) * thetaExpFactor b (normSq2 p)

/-- Jacobian entries `(D Θ_b(p))_{i j}` (`i, j ∈ {1, 2}`) of `thetaFwd b` on `Pt2`. -/
def dThetaFwd11 (b : ℝ) (p : Pt2) : ℝ :=
  thetaExpFactor b (normSq2 p) + 2 * p.1 ^ 2 * dThetaFwdCoeff b p

def dThetaFwd12 (b : ℝ) (p : Pt2) : ℝ :=
  2 * p.1 * p.2 * dThetaFwdCoeff b p

def dThetaFwd22 (b : ℝ) (p : Pt2) : ℝ :=
  thetaExpFactor b (normSq2 p) + 2 * p.2 ^ 2 * dThetaFwdCoeff b p

lemma contDiff_dThetaFwd (b : ℝ) :
    ContDiff ℝ smoothOrder (dThetaFwd11 b) ∧
    ContDiff ℝ smoothOrder (dThetaFwd12 b) ∧
    ContDiff ℝ smoothOrder (dThetaFwd22 b) := by
  have h1 : ContDiff ℝ smoothOrder (fun p : Pt2 => 1 + normSq2 p) :=
    contDiff_const.add contDiff_normSq2_smooth
  have hexp : ContDiff ℝ smoothOrder (fun p : Pt2 => thetaExpFactor b (normSq2 p)) := by
    unfold thetaExpFactor
    exact Real.contDiff_exp.comp
      (((contDiff_const.mul (contDiff_const.sub contDiff_normSq2_smooth)).div h1
        fun p => one_add_normSq2_ne_zero p))
  have hc : ContDiff ℝ smoothOrder (dThetaFwdCoeff b) := by
    unfold dThetaFwdCoeff
    exact (contDiff_const.div (contDiff_const.mul (h1.pow 2)) fun p =>
      mul_ne_zero (by positivity) (pow_ne_zero 2 (one_add_normSq2_ne_zero p))).mul hexp
  exact ⟨hexp.add ((contDiff_const.mul (contDiff_fst.pow 2)).mul hc),
         ((contDiff_const.mul contDiff_fst).mul contDiff_snd).mul hc,
         hexp.add ((contDiff_const.mul (contDiff_snd.pow 2)).mul hc)⟩

lemma det_dThetaFwd_eq (b : ℝ) (p : Pt2) :
    dThetaFwd11 b p * dThetaFwd22 b p - (dThetaFwd12 b p) ^ 2 =
      (thetaExpFactor b (normSq2 p)) ^ 2 * unitKerrW b p / (1 + b ^ 2) := by
  have h1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hb : 1 + b ^ 2 ≠ 0 := by positivity
  unfold dThetaFwd11 dThetaFwd12 dThetaFwd22 dThetaFwdCoeff unitKerrW
  apply eq_of_sub_eq_zero
  field_simp [h1, hb]
  unfold normSq2
  ring

lemma det_dThetaFwd_pos (b : ℝ) (p : Pt2) :
    0 < dThetaFwd11 b p * dThetaFwd22 b p - (dThetaFwd12 b p) ^ 2 := by
  rw [det_dThetaFwd_eq]
  have he := thetaExpFactor_pos b (normSq2 p)
  have hw := unitKerrW_pos b p
  positivity

lemma pderiv_thetaFwd (b : ℝ) (p : Pt2) :
    pderivX (fun q => (thetaFwd b q).1) p = dThetaFwd11 b p ∧
    pderivY (fun q => (thetaFwd b q).1) p = dThetaFwd12 b p ∧
    pderivX (fun q => (thetaFwd b q).2) p = dThetaFwd12 b p ∧
    pderivY (fun q => (thetaFwd b q).2) p = dThetaFwd22 b p := by
  have h1_ne : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hb_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have h1_d : DifferentiableAt ℝ (fun q : Pt2 => 1 + normSq2 q) p :=
    (differentiableAt_const 1).fun_add (differentiable_normSq2 p)
  have hsub_d : DifferentiableAt ℝ (fun q : Pt2 => 1 - normSq2 q) p :=
    (differentiableAt_const 1).fun_sub (differentiable_normSq2 p)
  have hq_d : DifferentiableAt ℝ (fun q : Pt2 => (1 - normSq2 q) / (1 + normSq2 q)) p :=
    differentiableAt_div_pt2 hsub_d h1_d h1_ne
  have hexp_fn : (fun q : Pt2 => thetaExpFactor b (normSq2 q)) =
      fun q => Real.exp (thetaSpinCoeff b * ((1 - normSq2 q) / (1 + normSq2 q))) := by
    ext q; unfold thetaExpFactor; rw [mul_div_assoc]
  have hexp_d : DifferentiableAt ℝ (fun q : Pt2 => thetaExpFactor b (normSq2 q)) p := by
    rw [hexp_fn]
    exact ((differentiableAt_const _).fun_mul hq_d).exp
  have hq_u : HasDerivAt (fun u : ℝ => thetaSpinCoeff b * (1 - u) / (1 + u))
      (-2 * b ^ 2 / ((1 + b ^ 2) * (1 + normSq2 p) ^ 2)) (normSq2 p) := by
    have hfn : (fun u : ℝ => thetaSpinCoeff b * (1 - u) / (1 + u)) =
        fun u => thetaSpinCoeff b * ((1 - u) / (1 + u)) := by
      ext u; exact mul_div_assoc _ _ _
    rw [hfn]
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) (normSq2 p) := by
      simpa using (hasDerivAt_const (normSq2 p) (1 : ℝ)).fun_sub (hasDerivAt_id (normSq2 p))
    have h2 : HasDerivAt (fun u : ℝ => 1 + u) 1 (normSq2 p) := by
      simpa using (hasDerivAt_const (normSq2 p) (1 : ℝ)).fun_add (hasDerivAt_id (normSq2 p))
    convert (h1.div h2 h1_ne).const_mul (thetaSpinCoeff b) using 1
    unfold thetaSpinCoeff; field_simp [h1_ne, hb_ne]; ring
  have hexp_X : pderivX (fun q : Pt2 => thetaExpFactor b (normSq2 q)) p =
      2 * p.1 * dThetaFwdCoeff b p := by
    have hn : HasDerivAt (fun x : ℝ => normSq2 (x, p.2)) (2 * p.1) p.1 := by
      have hfn : (fun x : ℝ => normSq2 (x, p.2)) = fun x => x ^ 2 + p.2 ^ 2 := rfl
      rw [hfn]
      simpa using (hasDerivAt_pow 2 p.1).fun_add (hasDerivAt_const p.1 (p.2 ^ 2))
    have h1d : HasDerivAt (fun x : ℝ => thetaExpFactor b (normSq2 (x, p.2)))
        (2 * p.1 * dThetaFwdCoeff b p) p.1 := by
      have hcomp := hq_u.exp.comp p.1 hn
      refine hcomp.congr_deriv ?_
      unfold dThetaFwdCoeff thetaExpFactor; ring
    exact (hasDerivAt_pderivX hexp_d).unique h1d
  have hexp_Y : pderivY (fun q : Pt2 => thetaExpFactor b (normSq2 q)) p =
      2 * p.2 * dThetaFwdCoeff b p := by
    have hn : HasDerivAt (fun y : ℝ => normSq2 (p.1, y)) (2 * p.2) p.2 := by
      have hfn : (fun y : ℝ => normSq2 (p.1, y)) = fun y => p.1 ^ 2 + y ^ 2 := rfl
      rw [hfn]
      simpa using (hasDerivAt_const p.2 (p.1 ^ 2)).fun_add (hasDerivAt_pow 2 p.2)
    have h1d : HasDerivAt (fun y : ℝ => thetaExpFactor b (normSq2 (p.1, y)))
        (2 * p.2 * dThetaFwdCoeff b p) p.2 := by
      have hcomp := hq_u.exp.comp p.2 hn
      refine hcomp.congr_deriv ?_
      unfold dThetaFwdCoeff thetaExpFactor; ring
    exact (hasDerivAt_pderivY hexp_d).unique h1d
  refine ⟨?_, ?_, ?_, ?_⟩
  · change pderivX (fun q : Pt2 => thetaExpFactor b (normSq2 q) * q.1) p = _
    rw [pderivX_mul hexp_d differentiableAt_fst, hexp_X, pderivX_fst]
    unfold dThetaFwd11; ring
  · change pderivY (fun q : Pt2 => thetaExpFactor b (normSq2 q) * q.1) p = _
    rw [pderivY_mul hexp_d differentiableAt_fst, hexp_Y, pderivY_fst]
    unfold dThetaFwd12; ring
  · change pderivX (fun q : Pt2 => thetaExpFactor b (normSq2 q) * q.2) p = _
    rw [pderivX_mul hexp_d differentiableAt_snd, hexp_X, pderivX_snd]
    unfold dThetaFwd12; ring
  · change pderivY (fun q : Pt2 => thetaExpFactor b (normSq2 q) * q.2) p = _
    rw [pderivY_mul hexp_d differentiableAt_snd, hexp_Y, pderivY_snd]
    unfold dThetaFwd22; ring

/-- **Global Conformal Uniformization Identity (`D Θ_b · g_ℋ(b)⁻¹ · D Θ_bᵀ = c_iso I₂`)**:
At every `p ∈ ℝ²` and for every `b ∈ ℝ`, `thetaFwd b` conformally uniformizes the anisotropic Kerr
event-horizon inverse metric `unitKerrHorInv` to a positive scalar multiple of the Euclidean identity. -/
theorem dThetaFwd_unitKerrHorInv_dThetaFwdT (b : ℝ) (p : Pt2) :
    let c := unitKerrW b p * (1 + normSq2 p) ^ 2 * (thetaExpFactor b (normSq2 p)) ^ 2 / 16
    dThetaFwd11 b p * (unitKerrHorInv22 b p * dThetaFwd11 b p + unitKerrHorInv23 b p * dThetaFwd12 b p) +
      dThetaFwd12 b p * (unitKerrHorInv23 b p * dThetaFwd11 b p + unitKerrHorInv33 b p * dThetaFwd12 b p) = c ∧
    dThetaFwd11 b p * (unitKerrHorInv22 b p * dThetaFwd12 b p + unitKerrHorInv23 b p * dThetaFwd22 b p) +
      dThetaFwd12 b p * (unitKerrHorInv23 b p * dThetaFwd12 b p + unitKerrHorInv33 b p * dThetaFwd22 b p) = 0 ∧
    dThetaFwd12 b p * (unitKerrHorInv22 b p * dThetaFwd12 b p + unitKerrHorInv23 b p * dThetaFwd22 b p) +
      dThetaFwd22 b p * (unitKerrHorInv23 b p * dThetaFwd12 b p + unitKerrHorInv33 b p * dThetaFwd22 b p) = c := by
  have h1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hb : 1 + b ^ 2 ≠ 0 := by positivity
  have hw : unitKerrW b p ≠ 0 := ne_of_gt (unitKerrW_pos b p)
  dsimp only
  unfold dThetaFwd11 dThetaFwd12 dThetaFwd22 dThetaFwdCoeff
    unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33
    unitKerrHorG22 unitKerrHorG23 unitKerrHorG33 unitKerrHorA0 unitKerrHorB0 unitKerrHorDet
  unfold unitKerrW at hw ⊢
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply eq_of_sub_eq_zero
     field_simp [h1, hb, hw]
     unfold normSq2
     ring)

/-- Global conformal factor `Φ_b(p) = 4 (1 + |Θ_b(p)|²)² / (w_b(p) (1 + |p|²)² E_b(|p|²)²) > 0`
satisfying `(Θ_b^* γ₀)_p = Φ_b(p) g_ℋ(b, p)`. -/
def thetaConfFactor (b : ℝ) (p : Pt2) : ℝ :=
  4 * (1 + normSq2 (thetaFwd b p)) ^ 2 /
    (unitKerrW b p * (1 + normSq2 p) ^ 2 * (thetaExpFactor b (normSq2 p)) ^ 2)

lemma thetaConfFactor_pos (b : ℝ) (p : Pt2) : 0 < thetaConfFactor b p := by
  unfold thetaConfFactor
  have hq : 0 < 1 + normSq2 (thetaFwd b p) := by linarith [normSq2_nonneg (thetaFwd b p)]
  have hp : 0 < 1 + normSq2 p := by linarith [normSq2_nonneg p]
  have hw := unitKerrW_pos b p
  have he := thetaExpFactor_pos b (normSq2 p)
  positivity

lemma contDiff_thetaConfFactor (b : ℝ) : ContDiff ℝ smoothOrder (thetaConfFactor b) := by
  have h1 : ContDiff ℝ smoothOrder (fun p : Pt2 => 1 + normSq2 p) :=
    contDiff_const.add contDiff_normSq2_smooth
  have hexp : ContDiff ℝ smoothOrder (fun p : Pt2 => thetaExpFactor b (normSq2 p)) := by
    unfold thetaExpFactor
    exact Real.contDiff_exp.comp
      (((contDiff_const.mul (contDiff_const.sub contDiff_normSq2_smooth)).div h1
        fun p => one_add_normSq2_ne_zero p))
  have hnum : ContDiff ℝ smoothOrder (fun p : Pt2 => 4 * (1 + normSq2 (thetaFwd b p)) ^ 2) :=
    contDiff_const.mul ((contDiff_const.add (contDiff_normSq2_smooth.comp (contDiff_thetaFwd b))).pow 2)
  have hden : ContDiff ℝ smoothOrder
      (fun p : Pt2 => unitKerrW b p * (1 + normSq2 p) ^ 2 * (thetaExpFactor b (normSq2 p)) ^ 2) :=
    ((contDiff_unitKerrW b).mul (h1.pow 2)).mul (hexp.pow 2)
  exact hnum.div hden fun p =>
    mul_ne_zero (mul_ne_zero (ne_of_gt (unitKerrW_pos b p))
      (pow_ne_zero 2 (one_add_normSq2_ne_zero p)))
      (pow_ne_zero 2 (ne_of_gt (thetaExpFactor_pos b (normSq2 p))))

lemma thetaConfFactor_halfTurn2 (b : ℝ) (p : Pt2) :
    thetaConfFactor b (halfTurn2 p) = thetaConfFactor b p := by
  have hn : ∀ q : Pt2, normSq2 (halfTurn2 q) = normSq2 q := fun q => by
    unfold halfTurn2 normSq2; dsimp; ring
  unfold thetaConfFactor
  rw [thetaFwd_halfTurn2, hn, hn, unitKerrW_halfTurn2]

lemma thetaConfFactor_stereoTransition2 (b : ℝ) {p : Pt2} (hp : normSq2 p ≠ 0) :
    thetaConfFactor b (stereoTransition2 p) = thetaConfFactor b p := by
  have hq : normSq2 (thetaFwd b p) ≠ 0 := normSq2_thetaFwd_ne_zero b hp
  have hexp_inv : thetaExpFactor b (1 / normSq2 p) =
      (thetaExpFactor b (normSq2 p))⁻¹ := by
    unfold thetaExpFactor
    rw [← Real.exp_neg]
    congr 1
    have h1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
    have h2 : 1 + 1 / normSq2 p ≠ 0 := by
      have hp_pos : 0 < normSq2 p := lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm hp)
      positivity
    rw [div_eq_iff h2]
    apply eq_of_sub_eq_zero; field_simp [hp, h1]; ring
  unfold thetaConfFactor
  rw [thetaFwd_stereoTransition2 b hp, normSq2_stereoTransition2 hq,
      unitKerrW_stereoTransition2 b hp, normSq2_stereoTransition2 hp, hexp_inv]
  have h1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hw : unitKerrW b p ≠ 0 := ne_of_gt (unitKerrW_pos b p)
  have he : thetaExpFactor b (normSq2 p) ≠ 0 := ne_of_gt (thetaExpFactor_pos b _)
  have hpsi : normSq2 (thetaFwd b p) = normSq2 p * (thetaExpFactor b (normSq2 p)) ^ 2 := by
    rw [normSq2_thetaFwd]; rfl
  have hrec1 : 1 + 1 / normSq2 p = (1 + normSq2 p) / normSq2 p := by
    field_simp [hp]; ring
  have hrec2 : 1 + 1 / normSq2 (thetaFwd b p) =
      (1 + normSq2 (thetaFwd b p)) / normSq2 (thetaFwd b p) := by
    field_simp [hq]; ring
  rw [hrec1, hrec2]
  rw [hpsi] at hq ⊢
  have h1q : 1 + normSq2 p * (thetaExpFactor b (normSq2 p)) ^ 2 ≠ 0 := by
    have : 0 ≤ normSq2 p * (thetaExpFactor b (normSq2 p)) ^ 2 :=
      mul_nonneg (normSq2_nonneg p) (sq_nonneg _)
    linarith
  apply eq_of_sub_eq_zero
  field_simp [hp, h1, hw, he, hq, h1q]
  ring

/-- Global `SmoothSphereFn` representing the conformal factor `Φ_b > 0` on `S²`. -/
def thetaConfSmooth (b : ℝ) : SmoothSphereFn where
  chart _ := thetaConfFactor b
  smooth _ := contDiff_thetaConfFactor b
  transition _ hp := thetaConfFactor_stereoTransition2 b hp

/-- Global `SmoothSphereFn` representing `Φ_b⁻¹ > 0` on `S²`. -/
def thetaConfInvSmooth (b : ℝ) : SmoothSphereFn :=
  (thetaConfSmooth b).invOfPos fun _ p => thetaConfFactor_pos b p

lemma thetaConfSmooth_mul_inv (b : ℝ) :
    thetaConfSmooth b * thetaConfInvSmooth b = 1 :=
  (thetaConfSmooth b).mul_invOfPos _

lemma halfTurnLinear_thetaConfSmooth (b : ℝ) :
    SmoothSphereFn.halfTurnLinear (thetaConfSmooth b) = thetaConfSmooth b := by
  ext c p
  exact thetaConfFactor_halfTurn2 b p

lemma halfTurnLinear_thetaConfInvSmooth (b : ℝ) :
    SmoothSphereFn.halfTurnLinear (thetaConfInvSmooth b) = thetaConfInvSmooth b := by
  ext c p
  change (thetaConfFactor b (halfTurn2 p))⁻¹ = (thetaConfFactor b p)⁻¹
  rw [thetaConfFactor_halfTurn2]

/-- Multiplication by `Φ_b` as a `ContinuousLinearEquiv` on `SphereEvenH s`. -/
def thetaConfEvenEquiv (b : ℝ) (s : ℕ) : SphereEvenH s ≃L[ℝ] SphereEvenH s :=
  mulSmoothEvenEquiv (thetaConfSmooth b) (thetaConfInvSmooth b)
    (thetaConfSmooth_mul_inv b) (halfTurnLinear_thetaConfSmooth b) s

/-! #### `SO(3)` Lie Algebra and Round Spin-2 Dual-Hessian / Divergence-Curl Identities -/

lemma sum_sphereOmega_sq_eq_one :
    (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * SmoothSphereFn.sphereOmega a) = 1 := by
  ext c p
  rw [SmoothSphereFn.sum_chart]
  have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  cases c <;>
    (simp only [Fin.sum_univ_three, SmoothSphereFn.mul_chart, SmoothSphereFn.one_chart,
      SmoothSphereFn.sphereOmega]
     dsimp [poleSign]
     apply eq_of_sub_eq_zero; field_simp [hd]; unfold normSq2; ring)

lemma sum_sphereOmega_mul_killL (f : SmoothSphereFn) :
    (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * killL a f) = 0 := by
  ext c p
  rw [SmoothSphereFn.sum_chart]
  have hd : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  cases c <;>
    (simp only [Fin.sum_univ_three, SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart,
      SmoothSphereFn.sphereOmega, killL_chart, killChart, killVecX, killVecY]
     dsimp [poleSign]
     apply eq_of_sub_eq_zero; field_simp [hd]; unfold normSq2; ring)

lemma tangentialGradL_0 (f : SmoothSphereFn) :
    tangentialGradL 0 f =
      SmoothSphereFn.sphereOmega 1 * killL 2 f - SmoothSphereFn.sphereOmega 2 * killL 1 f := by
  ext c p
  unfold tangentialGradL
  simp only [Fin.sum_univ_three, SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart,
    leviCivita3, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

lemma tangentialGradL_1 (f : SmoothSphereFn) :
    tangentialGradL 1 f =
      SmoothSphereFn.sphereOmega 2 * killL 0 f - SmoothSphereFn.sphereOmega 0 * killL 2 f := by
  ext c p
  unfold tangentialGradL
  simp only [Fin.sum_univ_three, SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart,
    leviCivita3, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

lemma tangentialGradL_2 (f : SmoothSphereFn) :
    tangentialGradL 2 f =
      SmoothSphereFn.sphereOmega 0 * killL 1 f - SmoothSphereFn.sphereOmega 1 * killL 0 f := by
  ext c p
  unfold tangentialGradL
  simp only [Fin.sum_univ_three, SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart,
    leviCivita3, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

lemma sum_killL_tangentialGradL (f : SmoothSphereFn) :
    (∑ a : Fin 3, killL a (tangentialGradL a f)) = 0 := by
  obtain ⟨_, k01, k02, k10, _, k12, k20, k21, _⟩ := killL_sphereOmega
  have c01 := killL_comm_01 f
  have c12 := killL_comm_12 f
  have c20 := killL_comm_20 f
  have horth := sum_sphereOmega_mul_killL f
  simp only [Fin.sum_univ_three] at horth ⊢
  rw [tangentialGradL_0, tangentialGradL_1, tangentialGradL_2]
  simp only [map_sub, killL_mul, k01, k02, k10, k12, k20, k21]
  ext ch p
  have e01 := congrFun (congrArg (fun g => g.chart ch) c01) p
  have e12 := congrFun (congrArg (fun g => g.chart ch) c12) p
  have e20 := congrFun (congrArg (fun g => g.chart ch) c20) p
  have ho := congrFun (congrArg (fun g => g.chart ch) horth) p
  simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
    SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart] at e01 e12 e20 ho ⊢
  linear_combination
    -(SmoothSphereFn.sphereOmega 2).chart ch p * e01 -
    (SmoothSphereFn.sphereOmega 0).chart ch p * e12 -
    (SmoothSphereFn.sphereOmega 1).chart ch p * e20 - ho

lemma sum_tangentialGradL_killL (f : SmoothSphereFn) :
    (∑ a : Fin 3, tangentialGradL a (killL a f)) = 0 := by
  have c01 := killL_comm_01 f
  have c12 := killL_comm_12 f
  have c20 := killL_comm_20 f
  have horth := sum_sphereOmega_mul_killL f
  simp only [Fin.sum_univ_three] at horth ⊢
  rw [tangentialGradL_0, tangentialGradL_1, tangentialGradL_2]
  ext ch p
  have e01 := congrFun (congrArg (fun g => g.chart ch) c01) p
  have e12 := congrFun (congrArg (fun g => g.chart ch) c12) p
  have e20 := congrFun (congrArg (fun g => g.chart ch) c20) p
  have ho := congrFun (congrArg (fun g => g.chart ch) horth) p
  simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
    SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart] at e01 e12 e20 ho ⊢
  linear_combination
    (SmoothSphereFn.sphereOmega 2).chart ch p * e01 +
    (SmoothSphereFn.sphereOmega 0).chart ch p * e12 +
    (SmoothSphereFn.sphereOmega 1).chart ch p * e20 - ho

lemma sum_tangentialGradL_self (f : SmoothSphereFn) :
    (∑ a : Fin 3, tangentialGradL a (tangentialGradL a f)) = sphereLap f := by
  obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22⟩ := killL_sphereOmega
  have hsq := sum_sphereOmega_sq_eq_one
  have horth0 := sum_sphereOmega_mul_killL (killL 0 f)
  have horth1 := sum_sphereOmega_mul_killL (killL 1 f)
  have horth2 := sum_sphereOmega_mul_killL (killL 2 f)
  simp only [Fin.sum_univ_three] at hsq horth0 horth1 horth2 ⊢
  rw [tangentialGradL_0, tangentialGradL_1, tangentialGradL_2,
      tangentialGradL_0, tangentialGradL_1, tangentialGradL_2]
  simp only [map_sub, killL_mul, k00, k01, k02, k10, k11, k12, k20, k21, k22,
    zero_mul, zero_add]
  ext ch p
  have hl : (sphereLap f).chart ch p =
      (killL 0 (killL 0 f)).chart ch p + (killL 1 (killL 1 f)).chart ch p +
        (killL 2 (killL 2 f)).chart ch p := by
    simp [sphereLap, Fin.sum_univ_three]
  rw [hl]
  have hs := congrFun (congrArg (fun g => g.chart ch) hsq) p
  have ho0 := congrFun (congrArg (fun g => g.chart ch) horth0) p
  have ho1 := congrFun (congrArg (fun g => g.chart ch) horth1) p
  have ho2 := congrFun (congrArg (fun g => g.chart ch) horth2) p
  simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
    SmoothSphereFn.mul_chart, SmoothSphereFn.one_chart, SmoothSphereFn.zero_chart]
    at hs ho0 ho1 ho2 ⊢
  set w0 := (SmoothSphereFn.sphereOmega 0).chart ch p
  set w1 := (SmoothSphereFn.sphereOmega 1).chart ch p
  set w2 := (SmoothSphereFn.sphereOmega 2).chart ch p
  linear_combination
    ((killL 0 (killL 0 f)).chart ch p + (killL 1 (killL 1 f)).chart ch p +
      (killL 2 (killL 2 f)).chart ch p) * hs -
    w0 * ho0 - w1 * ho1 - w2 * ho2

/-- Global `SO(3)` Hodge-dual tracefree Hessian component `(*S)_{a b}(f) = ∑_{i, j} ε_{a j i} ω_i S_{j b}(f)`
on `SmoothSphereFn`. -/
def dualTracefreeHessL (a b : Fin 3) : SmoothSphereFn →ₗ[ℝ] SmoothSphereFn :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    leviCivita3 a j i •
      ((LinearMap.mulLeft ℝ (SmoothSphereFn.sphereOmega i)).comp (tracefreeHessL j b))

/-- Global `SO(3)` Hodge-dual tracefree Hessian component `(*S)_{a b} : SphereH (s + 2) →L[ℝ] SphereH s`. -/
def dualTracefreeHessLH (a b : Fin 3) (s : ℕ) : SphereH (s + 2) →L[ℝ] SphereH s :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    leviCivita3 a j i •
      ((mulSmoothCLM (SmoothSphereFn.sphereOmega i) s).comp (tracefreeHessLH j b s))

@[simp] lemma dualTracefreeHessLH_smooth (a b : Fin 3) (s : ℕ) (f : SmoothSphereFn) :
    dualTracefreeHessLH a b s (smoothToSphereH (s + 2) f) =
      smoothToSphereH s (dualTracefreeHessL a b f) := by
  unfold dualTracefreeHessLH dualTracefreeHessL
  change _ = smoothToSphereHLM s _
  rw [_root_.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

lemma dualTracefreeHessL_0 (b : Fin 3) (f : SmoothSphereFn) :
    dualTracefreeHessL 0 b f =
      SmoothSphereFn.sphereOmega 2 * tracefreeHessL 1 b f -
        SmoothSphereFn.sphereOmega 1 * tracefreeHessL 2 b f := by
  ext c p
  unfold dualTracefreeHessL
  simp only [Fin.sum_univ_three, SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart,
    leviCivita3, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

lemma dualTracefreeHessL_1 (b : Fin 3) (f : SmoothSphereFn) :
    dualTracefreeHessL 1 b f =
      SmoothSphereFn.sphereOmega 0 * tracefreeHessL 2 b f -
        SmoothSphereFn.sphereOmega 2 * tracefreeHessL 0 b f := by
  ext c p
  unfold dualTracefreeHessL
  simp only [Fin.sum_univ_three, SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart,
    leviCivita3, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

lemma dualTracefreeHessL_2 (b : Fin 3) (f : SmoothSphereFn) :
    dualTracefreeHessL 2 b f =
      SmoothSphereFn.sphereOmega 1 * tracefreeHessL 0 b f -
        SmoothSphereFn.sphereOmega 0 * tracefreeHessL 1 b f := by
  ext c p
  unfold dualTracefreeHessL
  simp only [Fin.sum_univ_three, SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart,
    leviCivita3, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

lemma tracefreeHessL_symm (a b : Fin 3) (f : SmoothSphereFn) :
    tracefreeHessL a b f = tracefreeHessL b a f := by
  unfold tracefreeHessL
  by_cases h : a = b
  · subst h; rfl
  · have h' : b ≠ a := Ne.symm h
    simp only [h, h', ↓reduceIte, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      mul_comm (SmoothSphereFn.sphereOmega a) (SmoothSphereFn.sphereOmega b),
      add_comm (killL a (killL b f)) (killL b (killL a f)),
      add_comm (SmoothSphereFn.sphereOmega a * tangentialGradL b f)
        (SmoothSphereFn.sphereOmega b * tangentialGradL a f)]

lemma sum_tracefreeHessL_diag (f : SmoothSphereFn) :
    (∑ a : Fin 3, tracefreeHessL a a f) = 0 := by
  unfold tracefreeHessL
  have hsq := sum_sphereOmega_sq_eq_one
  simp only [Fin.sum_univ_three, ↓reduceIte, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply] at hsq ⊢
  ext ch p
  have hs := congrFun (congrArg (fun g => g.chart ch) hsq) p
  have hl : (sphereLap f).chart ch p =
      (killL 0 (killL 0 f)).chart ch p + (killL 1 (killL 1 f)).chart ch p +
        (killL 2 (killL 2 f)).chart ch p := by
    simp [sphereLap, Fin.sum_univ_three]
  rw [tangentialGradL_0, tangentialGradL_1, tangentialGradL_2]
  simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart,
    SmoothSphereFn.mul_chart, SmoothSphereFn.one_chart, SmoothSphereFn.zero_chart, hl] at hs ⊢
  linear_combination (1 / 2 : ℝ) *
    ((killL 0 (killL 0 f)).chart ch p + (killL 1 (killL 1 f)).chart ch p +
      (killL 2 (killL 2 f)).chart ch p) * hs

lemma sum_sphereOmega_tracefreeHessL (b : Fin 3) (f : SmoothSphereFn) :
    (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * tracefreeHessL a b f) = 0 := by
  unfold tracefreeHessL
  have hsq := sum_sphereOmega_sq_eq_one
  have horth := sum_sphereOmega_mul_killL f
  have horth_b := sum_sphereOmega_mul_killL (killL b f)
  have c01 := killL_comm_01 f
  have c12 := killL_comm_12 f
  have c20 := killL_comm_20 f
  simp only [Fin.sum_univ_three] at hsq horth horth_b ⊢
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply]
  fin_cases b <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
       tangentialGradL_0, tangentialGradL_1, tangentialGradL_2]
       at horth_b ⊢
     ext ch p
     have hs := congrFun (congrArg (fun g => g.chart ch) hsq) p
     have ho := congrFun (congrArg (fun g => g.chart ch) horth) p
     have hob := congrFun (congrArg (fun g => g.chart ch) horth_b) p
     have e01 := congrFun (congrArg (fun g => g.chart ch) c01) p
     have e12 := congrFun (congrArg (fun g => g.chart ch) c12) p
     have e20 := congrFun (congrArg (fun g => g.chart ch) c20) p
     simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
       SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.one_chart,
       SmoothSphereFn.zero_chart] at hs ho hob e01 e12 e20 ⊢
     set w0 := (SmoothSphereFn.sphereOmega 0).chart ch p
     set w1 := (SmoothSphereFn.sphereOmega 1).chart ch p
     set w2 := (SmoothSphereFn.sphereOmega 2).chart ch p)
  · linear_combination
      ((1 / 2 : ℝ) * (w0 * (sphereLap f).chart ch p +
        (w1 * (killL 2 f).chart ch p - w2 * (killL 1 f).chart ch p))) * hs +
      hob + (1 / 2 : ℝ) * w1 * e01 - (1 / 2 : ℝ) * w2 * e20
  · linear_combination
      ((1 / 2 : ℝ) * (w1 * (sphereLap f).chart ch p +
        (w2 * (killL 0 f).chart ch p - w0 * (killL 2 f).chart ch p))) * hs +
      hob - (1 / 2 : ℝ) * w0 * e01 + (1 / 2 : ℝ) * w2 * e12
  · linear_combination
      ((1 / 2 : ℝ) * (w2 * (sphereLap f).chart ch p +
        (w0 * (killL 1 f).chart ch p - w1 * (killL 0 f).chart ch p))) * hs +
      hob + (1 / 2 : ℝ) * w0 * e20 - (1 / 2 : ℝ) * w1 * e12

/-- **Exact `SO(3)` Single-Divergence Identity for `tracefreeHessL`**:
`∑_b L_b (S_{a b}(f)) = (1/2) L_a (Δ_γ f + 2 f)`. -/
theorem sum_killL_tracefreeHessL (a : Fin 3) (f : SmoothSphereFn) :
    (∑ b : Fin 3, killL b (tracefreeHessL a b f)) =
      (1 / 2 : ℝ) • killL a (sphereLap f + (2 : ℝ) • f) := by
  obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22⟩ := killL_sphereOmega
  have h1 : (∑ b : Fin 3, killL b ((1 / 2 : ℝ) • (killL a (killL b f) + killL b (killL a f)))) =
      killL a (sphereLap f) + (1 / 2 : ℝ) • killL a f := by
    rw [killL_sphereLap_comm a f]
    have c01 := killL_comm_01 f
    have c12 := killL_comm_12 f
    have c20 := killL_comm_20 f
    have c01_0 := congrArg (killL 0) c01
    have c01_1 := congrArg (killL 1) c01
    have c12_1 := congrArg (killL 1) c12
    have c12_2 := congrArg (killL 2) c12
    have c20_0 := congrArg (killL 0) c20
    have c20_2 := congrArg (killL 2) c20
    rw [map_sub, map_neg] at c01_0 c01_1 c12_1 c12_2 c20_0 c20_2
    simp only [Fin.sum_univ_three, LinearMap.map_smul, map_add]
    have hlap_eq : ∀ g : SmoothSphereFn, ∀ (ch : Bool) (p : Pt2),
        (sphereLap g).chart ch p =
          (killL 0 (killL 0 g)).chart ch p + (killL 1 (killL 1 g)).chart ch p +
            (killL 2 (killL 2 g)).chart ch p := fun g ch p => by
      simp [sphereLap, Fin.sum_univ_three]
    fin_cases a <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
       ext ch p
       have e01 := congrFun (congrArg (fun g => g.chart ch) c01) p
       have e12 := congrFun (congrArg (fun g => g.chart ch) c12) p
       have e20 := congrFun (congrArg (fun g => g.chart ch) c20) p
       have e01_0 := congrFun (congrArg (fun g => g.chart ch) c01_0) p
       have e01_1 := congrFun (congrArg (fun g => g.chart ch) c01_1) p
       have e12_1 := congrFun (congrArg (fun g => g.chart ch) c12_1) p
       have e12_2 := congrFun (congrArg (fun g => g.chart ch) c12_2) p
       have e20_0 := congrFun (congrArg (fun g => g.chart ch) c20_0) p
       have e20_2 := congrFun (congrArg (fun g => g.chart ch) c20_2) p
       simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
         SmoothSphereFn.smul_chart, hlap_eq] at e01 e12 e20 e01_0 e01_1 e12_1 e12_2 e20_0 e20_2 ⊢
       linarith)
  have h2 : (∑ b : Fin 3, killL b
      ((1 / 2 : ℝ) • (((if a = b then (1 : SmoothSphereFn) else 0) -
        SmoothSphereFn.sphereOmega a * SmoothSphereFn.sphereOmega b) * sphereLap f))) =
      (1 / 2 : ℝ) • killL a (sphereLap f) := by
    have horth_lap := sum_sphereOmega_mul_killL (sphereLap f)
    simp only [Fin.sum_univ_three] at horth_lap ⊢
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        LinearMap.map_smul, sub_mul, one_mul, zero_mul, zero_sub, map_sub, map_neg,
        killL_mul, k00, k10, k11, k20, k22]
      ext ch p
      have ho := congrFun (congrArg (fun g => g.chart ch) horth_lap) p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
        SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart] at ho ⊢
      linear_combination -(1 / 2 : ℝ) * (SmoothSphereFn.sphereOmega 0).chart ch p * ho
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        LinearMap.map_smul, sub_mul, one_mul, zero_mul, zero_sub, map_sub, map_neg,
        killL_mul, k00, k01, k11, k21, k22]
      ext ch p
      have ho := congrFun (congrArg (fun g => g.chart ch) horth_lap) p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
        SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart] at ho ⊢
      linear_combination -(1 / 2 : ℝ) * (SmoothSphereFn.sphereOmega 1).chart ch p * ho
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        LinearMap.map_smul, sub_mul, one_mul, zero_mul, zero_sub, map_sub, map_neg,
        killL_mul, k00, k02, k11, k12, k22]
      ext ch p
      have ho := congrFun (congrArg (fun g => g.chart ch) horth_lap) p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
        SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart] at ho ⊢
      linear_combination -(1 / 2 : ℝ) * (SmoothSphereFn.sphereOmega 2).chart ch p * ho
  have h3 : (∑ b : Fin 3, killL b
      ((1 / 2 : ℝ) • (SmoothSphereFn.sphereOmega a * tangentialGradL b f +
        SmoothSphereFn.sphereOmega b * tangentialGradL a f))) =
      (1 / 2 : ℝ) • killL a f := by
    have hdivD := sum_killL_tangentialGradL f
    have horthD := sum_sphereOmega_mul_killL (tangentialGradL a f)
    have horth := sum_sphereOmega_mul_killL f
    have hsq := sum_sphereOmega_sq_eq_one
    simp only [Fin.sum_univ_three] at hsq hdivD horthD horth ⊢
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, LinearMap.map_smul, map_add, killL_mul,
        k00, k10, k11, k20, k22] at horthD ⊢
      rw [tangentialGradL_1, tangentialGradL_2] at hdivD ⊢
      ext ch p
      have hd1 := congrFun (congrArg (fun g => g.chart ch) hdivD) p
      have hd2 := congrFun (congrArg (fun g => g.chart ch) horthD) p
      have ho := congrFun (congrArg (fun g => g.chart ch) horth) p
      have hs := congrFun (congrArg (fun g => g.chart ch) hsq) p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
        SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.one_chart,
        SmoothSphereFn.zero_chart] at hd1 hd2 ho hs ⊢
      set w0 := (SmoothSphereFn.sphereOmega 0).chart ch p
      set w1 := (SmoothSphereFn.sphereOmega 1).chart ch p
      set w2 := (SmoothSphereFn.sphereOmega 2).chart ch p
      linear_combination (1 / 2 : ℝ) * w0 * hd1 + (1 / 2 : ℝ) * hd2 +
        (1 / 2 : ℝ) * ((killL 0 f).chart ch p) * hs - (1 / 2 : ℝ) * w0 * ho
    · simp only [Fin.mk_one, Fin.isValue, LinearMap.map_smul, map_add, killL_mul,
        k00, k01, k11, k21, k22] at horthD ⊢
      rw [tangentialGradL_0, tangentialGradL_2] at hdivD ⊢
      ext ch p
      have hd1 := congrFun (congrArg (fun g => g.chart ch) hdivD) p
      have hd2 := congrFun (congrArg (fun g => g.chart ch) horthD) p
      have ho := congrFun (congrArg (fun g => g.chart ch) horth) p
      have hs := congrFun (congrArg (fun g => g.chart ch) hsq) p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
        SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.one_chart,
        SmoothSphereFn.zero_chart] at hd1 hd2 ho hs ⊢
      set w0 := (SmoothSphereFn.sphereOmega 0).chart ch p
      set w1 := (SmoothSphereFn.sphereOmega 1).chart ch p
      set w2 := (SmoothSphereFn.sphereOmega 2).chart ch p
      linear_combination (1 / 2 : ℝ) * w1 * hd1 + (1 / 2 : ℝ) * hd2 +
        (1 / 2 : ℝ) * ((killL 1 f).chart ch p) * hs - (1 / 2 : ℝ) * w1 * ho
    · simp only [Fin.reduceFinMk, Fin.isValue, LinearMap.map_smul, map_add, killL_mul,
        k00, k02, k11, k12, k22] at horthD ⊢
      rw [tangentialGradL_0, tangentialGradL_1] at hdivD ⊢
      ext ch p
      have hd1 := congrFun (congrArg (fun g => g.chart ch) hdivD) p
      have hd2 := congrFun (congrArg (fun g => g.chart ch) horthD) p
      have ho := congrFun (congrArg (fun g => g.chart ch) horth) p
      have hs := congrFun (congrArg (fun g => g.chart ch) hsq) p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
        SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.one_chart,
        SmoothSphereFn.zero_chart] at hd1 hd2 ho hs ⊢
      set w0 := (SmoothSphereFn.sphereOmega 0).chart ch p
      set w1 := (SmoothSphereFn.sphereOmega 1).chart ch p
      set w2 := (SmoothSphereFn.sphereOmega 2).chart ch p
      linear_combination (1 / 2 : ℝ) * w2 * hd1 + (1 / 2 : ℝ) * hd2 +
        (1 / 2 : ℝ) * ((killL 2 f).chart ch p) * hs - (1 / 2 : ℝ) * w2 * ho
  have hexp : ∀ b : Fin 3, tracefreeHessL a b f =
      (1 / 2 : ℝ) • (killL a (killL b f) + killL b (killL a f)) -
      (1 / 2 : ℝ) • (((if a = b then (1 : SmoothSphereFn) else 0) -
        SmoothSphereFn.sphereOmega a * SmoothSphereFn.sphereOmega b) * sphereLap f) +
      (1 / 2 : ℝ) • (SmoothSphereFn.sphereOmega a * tangentialGradL b f +
        SmoothSphereFn.sphereOmega b * tangentialGradL a f) := fun _ => rfl
  simp_rw [hexp, map_add, map_sub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3,
    LinearMap.map_smul, smul_add, smul_smul]
  norm_num
  module

/-- **Exact `SO(3)` Single-Divergence Identity for `dualTracefreeHessL`**:
`∑_b L_b ((*S)_{a b}(f)) = -(1/2) D_a (Δ_γ f + 2 f)`. -/
theorem sum_killL_dualTracefreeHessL (a : Fin 3) (f : SmoothSphereFn) :
    (∑ b : Fin 3, killL b (dualTracefreeHessL a b f)) =
      -(1 / 2 : ℝ) • tangentialGradL a (sphereLap f + (2 : ℝ) • f) := by
  obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22⟩ := killL_sphereOmega
  have hdiv0 := sum_killL_tracefreeHessL 0 f
  have hdiv1 := sum_killL_tracefreeHessL 1 f
  have hdiv2 := sum_killL_tracefreeHessL 2 f
  have htr := sum_tracefreeHessL_diag f
  have horth0 := sum_sphereOmega_tracefreeHessL 0 f
  have horth1 := sum_sphereOmega_tracefreeHessL 1 f
  have horth2 := sum_sphereOmega_tracefreeHessL 2 f
  have hsym10 := tracefreeHessL_symm 1 0 f
  have hsym20 := tracefreeHessL_symm 2 0 f
  have hsym21 := tracefreeHessL_symm 2 1 f
  simp only [Fin.sum_univ_three] at hdiv0 hdiv1 hdiv2 htr horth0 horth1 horth2 ⊢
  rw [hsym10, hsym20] at horth0
  rw [hsym21] at horth1
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, dualTracefreeHessL_0, tangentialGradL_0,
      map_sub, killL_mul, k01, k02, k11, k12, k21, k22, hsym10, hsym20, hsym21]
    ext ch p
    have d1 := congrFun (congrArg (fun g => g.chart ch) hdiv1) p
    have d2 := congrFun (congrArg (fun g => g.chart ch) hdiv2) p
    have ht := congrFun (congrArg (fun g => g.chart ch) htr) p
    have o0 := congrFun (congrArg (fun g => g.chart ch) horth0) p
    simp only [hsym10, hsym20, hsym21] at d1 d2
    simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
      SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart]
      at d1 d2 ht o0 ⊢
    linear_combination
      (SmoothSphereFn.sphereOmega 2).chart ch p * d1 -
      (SmoothSphereFn.sphereOmega 1).chart ch p * d2 -
      (SmoothSphereFn.sphereOmega 0).chart ch p * ht + o0
  · simp only [Fin.mk_one, Fin.isValue, dualTracefreeHessL_1, tangentialGradL_1,
      map_sub, killL_mul, k00, k02, k10, k12, k20, k22, hsym20, hsym21]
    ext ch p
    have d0 := congrFun (congrArg (fun g => g.chart ch) hdiv0) p
    have d2 := congrFun (congrArg (fun g => g.chart ch) hdiv2) p
    have ht := congrFun (congrArg (fun g => g.chart ch) htr) p
    have o1 := congrFun (congrArg (fun g => g.chart ch) horth1) p
    simp only [hsym20, hsym21] at d0 d2
    simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
      SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart]
      at d0 d2 ht o1 ⊢
    linear_combination
      (SmoothSphereFn.sphereOmega 0).chart ch p * d2 -
      (SmoothSphereFn.sphereOmega 2).chart ch p * d0 -
      (SmoothSphereFn.sphereOmega 1).chart ch p * ht + o1
  · simp only [Fin.reduceFinMk, Fin.isValue, dualTracefreeHessL_2, tangentialGradL_2,
      map_sub, killL_mul, k00, k01, k10, k11, k20, k21, hsym10]
    ext ch p
    have d0 := congrFun (congrArg (fun g => g.chart ch) hdiv0) p
    have d1 := congrFun (congrArg (fun g => g.chart ch) hdiv1) p
    have ht := congrFun (congrArg (fun g => g.chart ch) htr) p
    have o2 := congrFun (congrArg (fun g => g.chart ch) horth2) p
    simp only [hsym10] at d0 d1
    simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
      SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart]
      at d0 d1 ht o2 ⊢
    linear_combination
      (SmoothSphereFn.sphereOmega 1).chart ch p * d0 -
      (SmoothSphereFn.sphereOmega 0).chart ch p * d1 -
      (SmoothSphereFn.sphereOmega 2).chart ch p * ht + o2

/-- Global `SO(3)` double-divergence `∑_{a, b} L_a (L_b (T a b))` on `Fin 3 → Fin 3 → SmoothSphereFn`. -/
def divDivKillingL (T : Fin 3 → Fin 3 → SmoothSphereFn) : SmoothSphereFn :=
  ∑ a : Fin 3, killL a (∑ b : Fin 3, killL b (T a b))

/-- Global `SO(3)` curl-divergence `-∑_a D_a (∑_b L_b (T a b))` on `Fin 3 → Fin 3 → SmoothSphereFn`. -/
def curlDivKillingL (T : Fin 3 → Fin 3 → SmoothSphereFn) : SmoothSphereFn :=
  -∑ a : Fin 3, tangentialGradL a (∑ b : Fin 3, killL b (T a b))

/-- Component projection `T ↦ T a b` on `Fin 3 → Fin 3 → SphereH r`. -/
def projKillingMatCLM (r : ℕ) (a b : Fin 3) :
    (Fin 3 → Fin 3 → SphereH r) →L[ℝ] SphereH r :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => SphereH r) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → SphereH r) a)

@[simp] lemma projKillingMatCLM_apply (r : ℕ) (a b : Fin 3) (T : Fin 3 → Fin 3 → SphereH r) :
    projKillingMatCLM r a b T = T a b := rfl

/-- Global `SO(3)` double-divergence `divDivKillingH` on `(Fin 3 → Fin 3 → SphereH (s + 2)) →L[ℝ] SphereH s`. -/
def divDivKillingH (s : ℕ) : (Fin 3 → Fin 3 → SphereH (s + 2)) →L[ℝ] SphereH s :=
  ∑ a : Fin 3, ∑ b : Fin 3,
    (killLH a s).comp ((killLH b (s + 1)).comp (projKillingMatCLM (s + 2) a b))

/-- Global `SO(3)` curl-divergence `curlDivKillingH` on `(Fin 3 → Fin 3 → SphereH (s + 2)) →L[ℝ] SphereH s`. -/
def curlDivKillingH (s : ℕ) : (Fin 3 → Fin 3 → SphereH (s + 2)) →L[ℝ] SphereH s :=
  -∑ a : Fin 3, ∑ b : Fin 3,
    (tangentialGradLH a s).comp ((killLH b (s + 1)).comp (projKillingMatCLM (s + 2) a b))

@[simp] lemma divDivKillingH_smooth (s : ℕ) (T : Fin 3 → Fin 3 → SmoothSphereFn) :
    divDivKillingH s (fun a b => smoothToSphereH (s + 2) (T a b)) =
      smoothToSphereH s (divDivKillingL T) := by
  unfold divDivKillingH divDivKillingL
  change _ = smoothToSphereHLM s _
  rw [_root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [_root_.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp [projKillingMatCLM]
  rw [killLH_smooth, killLH_smooth]

@[simp] lemma curlDivKillingH_smooth (s : ℕ) (T : Fin 3 → Fin 3 → SmoothSphereFn) :
    curlDivKillingH s (fun a b => smoothToSphereH (s + 2) (T a b)) =
      smoothToSphereH s (curlDivKillingL T) := by
  unfold curlDivKillingH curlDivKillingL
  change _ = smoothToSphereHLM s _
  rw [_root_.neg_apply, map_neg, _root_.sum_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [_root_.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp [projKillingMatCLM]
  rw [killLH_smooth, tangentialGradLH_smooth]

/-- **Four Exact Round Spin-2 Hodge Recovery Identities on `SmoothSphereFn`**:
`divDivKillingL` and `curlDivKillingL` diagonalize `(tracefreeHessL, dualTracefreeHessL)` onto
`(1/2) (Δ_γ (Δ_γ + 2))`! -/
theorem round_spin2_hodge_identities (f : SmoothSphereFn) :
    divDivKillingL (fun a b => tracefreeHessL a b f) =
      (1 / 2 : ℝ) • (sphereLap (sphereLap f) + (2 : ℝ) • sphereLap f) ∧
    divDivKillingL (fun a b => dualTracefreeHessL a b f) = 0 ∧
    curlDivKillingL (fun a b => tracefreeHessL a b f) = 0 ∧
    curlDivKillingL (fun a b => dualTracefreeHessL a b f) =
      (1 / 2 : ℝ) • (sphereLap (sphereLap f) + (2 : ℝ) • sphereLap f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold divDivKillingL
    simp_rw [sum_killL_tracefreeHessL, LinearMap.map_smul, ← Finset.smul_sum]
    change (1 / 2 : ℝ) • sphereLap (sphereLap f + (2 : ℝ) • f) = _
    rw [map_add, LinearMap.map_smul]
  · unfold divDivKillingL
    simp_rw [sum_killL_dualTracefreeHessL, LinearMap.map_smul, ← Finset.smul_sum,
      sum_killL_tangentialGradL, smul_zero]
  · unfold curlDivKillingL
    simp_rw [sum_killL_tracefreeHessL, LinearMap.map_smul, ← Finset.smul_sum,
      sum_tangentialGradL_killL, smul_zero, neg_zero]
  · unfold curlDivKillingL
    simp_rw [sum_killL_dualTracefreeHessL, LinearMap.map_smul, ← Finset.smul_sum,
      sum_tangentialGradL_self, neg_smul, neg_neg, map_add, LinearMap.map_smul]

theorem round_spin2_hodge_identities_H (s : ℕ) (u : SphereH (s + 4)) :
    divDivKillingH s (fun a b => tracefreeHessLH a b (s + 2) u) = biharmonicSpin2H s u ∧
    divDivKillingH s (fun a b => dualTracefreeHessLH a b (s + 2) u) = 0 ∧
    curlDivKillingH s (fun a b => tracefreeHessLH a b (s + 2) u) = 0 ∧
    curlDivKillingH s (fun a b => dualTracefreeHessLH a b (s + 2) u) = biharmonicSpin2H s u := by
  let S_map : SphereH (s + 4) →L[ℝ] (Fin 3 → Fin 3 → SphereH (s + 2)) :=
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b => tracefreeHessLH a b (s + 2)
  let dS_map : SphereH (s + 4) →L[ℝ] (Fin 3 → Fin 3 → SphereH (s + 2)) :=
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b => dualTracefreeHessLH a b (s + 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (divDivKillingH s).comp S_map) (L₂ := biharmonicSpin2H s) fun f => by
        dsimp [S_map]
        have hEq : (fun a b : Fin 3 => tracefreeHessLH a b (s + 2) (smoothToSphereH (s + 4) f)) =
            fun a b => smoothToSphereH (s + 2) (tracefreeHessL a b f) := by
          ext a b; exact tracefreeHessLH_smooth a b (s + 2) f
        rw [hEq, divDivKillingH_smooth, biharmonicSpin2H_smooth,
          (round_spin2_hodge_identities f).1])) u
  · exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (divDivKillingH s).comp dS_map) (L₂ := 0) fun f => by
        dsimp [dS_map]
        have hEq : (fun a b : Fin 3 => dualTracefreeHessLH a b (s + 2) (smoothToSphereH (s + 4) f)) =
            fun a b => smoothToSphereH (s + 2) (dualTracefreeHessL a b f) := by
          ext a b; exact dualTracefreeHessLH_smooth a b (s + 2) f
        rw [hEq, divDivKillingH_smooth, (round_spin2_hodge_identities f).2.1]
        exact smoothToSphereH_zero s)) u
  · exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (curlDivKillingH s).comp S_map) (L₂ := 0) fun f => by
        dsimp [S_map]
        have hEq : (fun a b : Fin 3 => tracefreeHessLH a b (s + 2) (smoothToSphereH (s + 4) f)) =
            fun a b => smoothToSphereH (s + 2) (tracefreeHessL a b f) := by
          ext a b; exact tracefreeHessLH_smooth a b (s + 2) f
        rw [hEq, curlDivKillingH_smooth, (round_spin2_hodge_identities f).2.2.1]
        exact smoothToSphereH_zero s)) u
  · exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (curlDivKillingH s).comp dS_map) (L₂ := biharmonicSpin2H s) fun f => by
        dsimp [dS_map]
        have hEq : (fun a b : Fin 3 => dualTracefreeHessLH a b (s + 2) (smoothToSphereH (s + 4) f)) =
            fun a b => smoothToSphereH (s + 2) (dualTracefreeHessL a b f) := by
          ext a b; exact dualTracefreeHessLH_smooth a b (s + 2) f
        rw [hEq, curlDivKillingH_smooth, biharmonicSpin2H_smooth,
          (round_spin2_hodge_identities f).2.2.2])) u

end TruthMines.SubextremalKerrHorizonGluing
