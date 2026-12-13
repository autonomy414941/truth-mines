import TruthMines.BucklingPlateRatio.HigherDimMomentSoundness
import TruthMines.BucklingPlateRatio.HigherDimSobolev

/-!
# Normal-Form Bridge from $H^2_0(\Omega)$ ($\Omega \subseteq \mathbb{R}^n$) to `NormalFormMomentsNd`

This module constructs a verified `NormalFormMomentsNd kind n (sys.secondEigenvalue / sys.firstEigenvalue)`
from any weak first-eigenfunction system `WeakEigenSystemNd kind n Ω` over `H2ZeroNd n Ω`
($\Omega \subseteq \mathbb{R}^n$ bounded, $n \ge 2$).
-/

set_option autoImplicit false

namespace TruthMines.BucklingPlateRatio

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

/-! ### Part 1: Algebraic properties of `mulContLpNd` and smooth 2-jet multipliers on `H2ZeroNd` -/

theorem mulContLpNd_one {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    mulContLpNd Ω hΩ (fun _ => (1 : ℝ)) continuous_const f = f := by
  rw [Lp.ext_iff]
  filter_upwards [mulContLpNd_coeFn hΩ continuous_const f] with z hz
  rw [hz, one_mul]

theorem mulContLpNd_zero_weight {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    mulContLpNd Ω hΩ (fun _ => (0 : ℝ)) continuous_const f = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [mulContLpNd_coeFn hΩ continuous_const f,
    Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz hzero
  rw [hz, hzero, Pi.zero_apply, zero_mul]

theorem mulContLpNd_congr_weight {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    {wLeft wRight : Eucl n → ℝ} (hwLeft : Continuous wLeft) (hwRight : Continuous wRight)
    (heq : ∀ z, wLeft z = wRight z) (f : Lp ℝ 2 (volume.restrict Ω)) :
    mulContLpNd Ω hΩ wLeft hwLeft f = mulContLpNd Ω hΩ wRight hwRight f := by
  rw [Lp.ext_iff]
  filter_upwards [mulContLpNd_coeFn hΩ hwLeft f, mulContLpNd_coeFn hΩ hwRight f]
    with z hLeft hRight
  rw [hLeft, hRight, heq z]

theorem mulContLpNd_add_weight {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    {wSum wLeft wRight : Eucl n → ℝ} (hwSum : Continuous wSum)
    (hwLeft : Continuous wLeft) (hwRight : Continuous wRight)
    (hEq : ∀ z, wSum z = wLeft z + wRight z)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    mulContLpNd Ω hΩ wSum hwSum f =
      mulContLpNd Ω hΩ wLeft hwLeft f + mulContLpNd Ω hΩ wRight hwRight f := by
  rw [Lp.ext_iff]
  filter_upwards [mulContLpNd_coeFn hΩ hwSum f,
    Lp.coeFn_add (mulContLpNd Ω hΩ wLeft hwLeft f) (mulContLpNd Ω hΩ wRight hwRight f),
    mulContLpNd_coeFn hΩ hwLeft f, mulContLpNd_coeFn hΩ hwRight f]
    with z hSum hAdd hLeft hRight
  rw [hSum, hEq z, hAdd, Pi.add_apply, hLeft, hRight, add_mul]

theorem mulContLpNd_const_mul_weight {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    {wScaled w : Eucl n → ℝ} (c : ℝ) (hwScaled : Continuous wScaled) (hw : Continuous w)
    (hEq : ∀ z, wScaled z = c * w z) (f : Lp ℝ 2 (volume.restrict Ω)) :
    mulContLpNd Ω hΩ wScaled hwScaled f =
      c • mulContLpNd Ω hΩ w hw f := by
  rw [Lp.ext_iff]
  filter_upwards [mulContLpNd_coeFn hΩ hwScaled f,
    Lp.coeFn_smul c (mulContLpNd Ω hΩ w hw f), mulContLpNd_coeFn hΩ hw f]
    with z hMul hSmul hBase
  rw [hMul, hEq z, hSmul, Pi.smul_apply, hBase, smul_eq_mul, mul_assoc]

theorem mulContLpNd_mul_weight {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    {wProd wLeft wRight : Eucl n → ℝ} (hwProd : Continuous wProd)
    (hwLeft : Continuous wLeft) (hwRight : Continuous wRight)
    (hEq : ∀ z, wProd z = wLeft z * wRight z)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    mulContLpNd Ω hΩ wProd hwProd f =
      mulContLpNd Ω hΩ wLeft hwLeft (mulContLpNd Ω hΩ wRight hwRight f) := by
  rw [Lp.ext_iff]
  filter_upwards [mulContLpNd_coeFn hΩ hwProd f,
    mulContLpNd_coeFn hΩ hwLeft (mulContLpNd Ω hΩ wRight hwRight f),
    mulContLpNd_coeFn hΩ hwRight f]
    with z hProd hOuter hInner
  rw [hProd, hEq z, hOuter, hInner, mul_assoc]

theorem inner_mulContLpNd_selfAdjoint {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    {w : Eucl n → ℝ} (hw : Continuous w)
    (f g : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪mulContLpNd Ω hΩ w hw f, g⟫ = ⟪f, mulContLpNd Ω hΩ w hw g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulContLpNd_coeFn hΩ hw f, mulContLpNd_coeFn hΩ hw g] with z hf hg
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hf, hg]
  ring

/-- Componentwise Leibniz formula for multiplying a 2-jet `f : JetL2Nd n Ω` by a smooth weight
`w ∈ C^∞(ℝⁿ)`. -/
noncomputable def mulSmoothJetNdComp {n : ℕ} (Ω : Set (Eucl n)) (hΩ : Bornology.IsBounded Ω)
    (w : Eucl n → ℝ) (hw : ContDiff ℝ smoothOrder w) (f : JetL2Nd n Ω) :
    DerivOrderNd n → Lp ℝ 2 (volume.restrict Ω)
  | .u => mulContLpNd Ω hΩ w hw.continuous (f.ofLp .u)
  | .grad i =>
    mulContLpNd Ω hΩ (partialDerivNd i w) (contDiff_partialDerivNd i hw).continuous (f.ofLp .u) +
      mulContLpNd Ω hΩ w hw.continuous (f.ofLp (.grad i))
  | .hess i j =>
    mulContLpNd Ω hΩ (rawDerivNd (.hess i j) w)
        (contDiff_rawDerivNd (.hess i j) hw).continuous (f.ofLp .u) +
      mulContLpNd Ω hΩ (partialDerivNd i w) (contDiff_partialDerivNd i hw).continuous
        (f.ofLp (.grad j)) +
      mulContLpNd Ω hΩ (partialDerivNd j w) (contDiff_partialDerivNd j hw).continuous
        (f.ofLp (.grad i)) +
      mulContLpNd Ω hΩ w hw.continuous (f.ofLp (.hess i j))

/-- Smooth 2-jet multiplication operator on `JetL2Nd n Ω`. -/
noncomputable def mulSmoothJetNd {n : ℕ} (Ω : Set (Eucl n)) (hΩ : Bornology.IsBounded Ω)
    (w : Eucl n → ℝ) (hw : ContDiff ℝ smoothOrder w) (f : JetL2Nd n Ω) : JetL2Nd n Ω :=
  WithLp.toLp 2 (mulSmoothJetNdComp Ω hΩ w hw f)

theorem continuous_mulSmoothJetNdComp {n : ℕ} (Ω : Set (Eucl n)) (hΩ : Bornology.IsBounded Ω)
    (w : Eucl n → ℝ) (hw : ContDiff ℝ smoothOrder w) (β : DerivOrderNd n) :
    Continuous (fun f : JetL2Nd n Ω => mulSmoothJetNdComp Ω hΩ w hw f β) := by
  have hMap (g : Eucl n → ℝ) (hg : Continuous g) (δ : DerivOrderNd n) :
      Continuous (fun f : JetL2Nd n Ω => mulContLpNd Ω hΩ g hg (f.ofLp δ)) :=
    (mulContLpNd Ω hΩ g hg).continuous.comp (continuous_ofLp_apply_nd Ω δ)
  cases β with
  | u => exact hMap w hw.continuous .u
  | grad i =>
    exact (hMap (partialDerivNd i w) (contDiff_partialDerivNd i hw).continuous .u).add
      (hMap w hw.continuous (.grad i))
  | hess i j =>
    exact (((hMap (rawDerivNd (.hess i j) w)
        (contDiff_rawDerivNd (.hess i j) hw).continuous .u).add
      (hMap (partialDerivNd i w) (contDiff_partialDerivNd i hw).continuous (.grad j))).add
      (hMap (partialDerivNd j w) (contDiff_partialDerivNd j hw).continuous (.grad i))).add
      (hMap w hw.continuous (.hess i j))

theorem continuous_mulSmoothJetNd {n : ℕ} (Ω : Set (Eucl n)) (hΩ : Bornology.IsBounded Ω)
    (w : Eucl n → ℝ) (hw : ContDiff ℝ smoothOrder w) :
    Continuous (mulSmoothJetNd Ω hΩ w hw) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi (continuous_mulSmoothJetNdComp Ω hΩ w hw))

theorem rawDerivNd_mul_smooth {n : ℕ} (β : DerivOrderNd n) {w g : Eucl n → ℝ}
    (hw : ContDiff ℝ smoothOrder w) (hg : ContDiff ℝ smoothOrder g) (z : Eucl n) :
    rawDerivNd β (fun p => w p * g p) z =
      match β with
      | .u => w z * g z
      | .grad i => partialDerivNd i w z * g z + w z * partialDerivNd i g z
      | .hess i j =>
        rawDerivNd (.hess i j) w z * g z +
          partialDerivNd i w z * partialDerivNd j g z +
          partialDerivNd j w z * partialDerivNd i g z +
          w z * rawDerivNd (.hess i j) g z := by
  have hdw := differentiable_of_smooth_nd hw
  have hdg := differentiable_of_smooth_nd hg
  cases β with
  | u => rfl
  | grad i => exact partialDerivNd_mul i hdw hdg z
  | hess i j =>
    change partialDerivNd i (partialDerivNd j (fun p => w p * g p)) z = _
    have hgj : partialDerivNd j (fun p => w p * g p) =
        fun p => partialDerivNd j w p * g p + w p * partialDerivNd j g p := by
      funext p; exact partialDerivNd_mul j hdw hdg p
    have hdwj := differentiable_of_smooth_nd (contDiff_partialDerivNd j hw)
    have hdgj := differentiable_of_smooth_nd (contDiff_partialDerivNd j hg)
    rw [hgj]
    rw [partialDerivNd_add i (f := fun p => partialDerivNd j w p * g p)
      (g := fun p => w p * partialDerivNd j g p) (hdwj.mul hdg) (hdw.mul hdgj)]
    dsimp only
    rw [partialDerivNd_mul i hdwj hdg z, partialDerivNd_mul i hdw hdgj z]
    dsimp only [rawDerivNd]
    ring

theorem mulSmoothJetNd_smoothJetLpNd {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    (w : Eucl n → ℝ) (hw : ContDiff ℝ smoothOrder w) (φ : SmoothCompactSupportNd n Ω) :
    mulSmoothJetNd Ω hΩ w hw (smoothJetLpNd n Ω φ) = smoothJetLpNd n Ω (φ.mulSmooth hw) := by
  apply PiLp.ext
  intro β
  change mulSmoothJetNdComp Ω hΩ w hw (smoothJetLpNd n Ω φ) β =
    ((φ.mulSmooth hw).memLp_rawDeriv β).toLp (rawDerivNd β (φ.mulSmooth hw).toFun)
  rw [Lp.ext_iff]
  have hRhs := ((φ.mulSmooth hw).memLp_rawDeriv β).coeFn_toLp
  have hU := (φ.memLp_rawDeriv .u).coeFn_toLp
  cases β with
  | u =>
    dsimp only [mulSmoothJetNdComp, smoothJetLpNd_apply]
    filter_upwards [mulContLpNd_coeFn hΩ hw.continuous ((φ.memLp_rawDeriv .u).toLp _), hU, hRhs]
      with z hm hu hr
    rw [hm, hu, hr]
    exact (rawDerivNd_mul_smooth .u hw φ.smooth z).symm
  | grad i =>
    dsimp only [mulSmoothJetNdComp, smoothJetLpNd_apply]
    have hGi := (φ.memLp_rawDeriv (.grad i)).coeFn_toLp
    filter_upwards [
      Lp.coeFn_add
        (mulContLpNd Ω hΩ (partialDerivNd i w) (contDiff_partialDerivNd i hw).continuous
          ((φ.memLp_rawDeriv .u).toLp _))
        (mulContLpNd Ω hΩ w hw.continuous ((φ.memLp_rawDeriv (.grad i)).toLp _)),
      mulContLpNd_coeFn hΩ (contDiff_partialDerivNd i hw).continuous ((φ.memLp_rawDeriv .u).toLp _),
      mulContLpNd_coeFn hΩ hw.continuous ((φ.memLp_rawDeriv (.grad i)).toLp _),
      hU, hGi, hRhs] with z hadd hm1 hm2 hu hgi hr
    rw [hadd, Pi.add_apply, hm1, hm2, hu, hgi, hr]
    exact (rawDerivNd_mul_smooth (.grad i) hw φ.smooth z).symm
  | hess i j =>
    dsimp only [mulSmoothJetNdComp, smoothJetLpNd_apply]
    have hGi := (φ.memLp_rawDeriv (.grad i)).coeFn_toLp
    have hGj := (φ.memLp_rawDeriv (.grad j)).coeFn_toLp
    have hHij := (φ.memLp_rawDeriv (.hess i j)).coeFn_toLp
    set t1 := mulContLpNd Ω hΩ (rawDerivNd (.hess i j) w)
      (contDiff_rawDerivNd (.hess i j) hw).continuous ((φ.memLp_rawDeriv .u).toLp _)
    set t2 := mulContLpNd Ω hΩ (partialDerivNd i w)
      (contDiff_partialDerivNd i hw).continuous ((φ.memLp_rawDeriv (.grad j)).toLp _)
    set t3 := mulContLpNd Ω hΩ (partialDerivNd j w)
      (contDiff_partialDerivNd j hw).continuous ((φ.memLp_rawDeriv (.grad i)).toLp _)
    set t4 := mulContLpNd Ω hΩ w hw.continuous ((φ.memLp_rawDeriv (.hess i j)).toLp _)
    filter_upwards [
      Lp.coeFn_add (t1 + t2 + t3) t4,
      Lp.coeFn_add (t1 + t2) t3,
      Lp.coeFn_add t1 t2,
      mulContLpNd_coeFn hΩ (contDiff_rawDerivNd (.hess i j) hw).continuous
        ((φ.memLp_rawDeriv .u).toLp _),
      mulContLpNd_coeFn hΩ (contDiff_partialDerivNd i hw).continuous
        ((φ.memLp_rawDeriv (.grad j)).toLp _),
      mulContLpNd_coeFn hΩ (contDiff_partialDerivNd j hw).continuous
        ((φ.memLp_rawDeriv (.grad i)).toLp _),
      mulContLpNd_coeFn hΩ hw.continuous ((φ.memLp_rawDeriv (.hess i j)).toLp _),
      hU, hGi, hGj, hHij, hRhs]
      with z ha1234 ha123 ha12 hm1 hm2 hm3 hm4 hu hgi hgj hhij hr
    rw [ha1234, Pi.add_apply, ha123, Pi.add_apply, ha12, Pi.add_apply,
      hm1, hm2, hm3, hm4, hu, hgi, hgj, hhij, hr]
    exact (rawDerivNd_mul_smooth (.hess i j) hw φ.smooth z).symm

theorem mulSmoothJetNd_add {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    (w : Eucl n → ℝ) (hw : ContDiff ℝ smoothOrder w) (f g : JetL2Nd n Ω) :
    mulSmoothJetNd Ω hΩ w hw (f + g) =
      mulSmoothJetNd Ω hΩ w hw f + mulSmoothJetNd Ω hΩ w hw g := by
  apply PiLp.ext; intro β
  change mulSmoothJetNdComp Ω hΩ w hw (f + g) β =
    mulSmoothJetNdComp Ω hΩ w hw f β + mulSmoothJetNdComp Ω hΩ w hw g β
  cases β with
  | u => simp [mulSmoothJetNdComp, map_add]
  | grad i => simp [mulSmoothJetNdComp, map_add]; abel
  | hess i j => simp [mulSmoothJetNdComp, map_add]; abel

theorem mulSmoothJetNd_smul {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    (w : Eucl n → ℝ) (hw : ContDiff ℝ smoothOrder w) (c : ℝ) (f : JetL2Nd n Ω) :
    mulSmoothJetNd Ω hΩ w hw (c • f) = c • mulSmoothJetNd Ω hΩ w hw f := by
  apply PiLp.ext; intro β
  change mulSmoothJetNdComp Ω hΩ w hw (c • f) β =
    c • mulSmoothJetNdComp Ω hΩ w hw f β
  cases β with
  | u => simp [mulSmoothJetNdComp, map_smul]
  | grad i => simp [mulSmoothJetNdComp, map_smul, smul_add]
  | hess i j => simp [mulSmoothJetNdComp, map_smul, smul_add]

theorem mulSmoothJetNd_mem_h2ZeroNd {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    (w : Eucl n → ℝ) (hw : ContDiff ℝ smoothOrder w) {f : JetL2Nd n Ω} (hf : f ∈ H2ZeroNd n Ω) :
    mulSmoothJetNd Ω hΩ w hw f ∈ H2ZeroNd n Ω := by
  let L : JetL2Nd n Ω →ₗ[ℝ] JetL2Nd n Ω :=
    { toFun := mulSmoothJetNd Ω hΩ w hw
      map_add' := mulSmoothJetNd_add hΩ w hw
      map_smul' := fun c g => by simp [mulSmoothJetNd_smul] }
  let S : Submodule ℝ (JetL2Nd n Ω) := (H2ZeroNd n Ω).comap L
  have hClosed : IsClosed (S : Set (JetL2Nd n Ω)) :=
    (Submodule.isClosed_topologicalClosure (smoothJetSubmoduleNd n Ω)).preimage
      (continuous_mulSmoothJetNd Ω hΩ w hw)
  have hSpan : smoothJetSubmoduleNd n Ω ≤ S := by
    intro x hx
    rcases hx with ⟨φ, rfl⟩
    change mulSmoothJetNd Ω hΩ w hw (smoothJetLpNd n Ω φ) ∈ H2ZeroNd n Ω
    rw [mulSmoothJetNd_smoothJetLpNd hΩ w hw φ]
    exact smoothJetLpNd_mem_h2ZeroNd n Ω (φ.mulSmooth hw)
  have hSub : (H2ZeroNd n Ω : Set (JetL2Nd n Ω)) ⊆ (S : Set (JetL2Nd n Ω)) := by
    unfold H2ZeroNd
    rw [Submodule.topologicalClosure_coe]
    exact closure_minimal (SetLike.coe_subset_coe.mpr hSpan) hClosed
  exact hSub hf

/-- Smooth multiplication operator restricted to `H2ZeroNd n Ω`. -/
noncomputable def mulSmoothH2Nd {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    (w : Eucl n → ℝ) (hw : ContDiff ℝ smoothOrder w) (u : H2ZeroNd n Ω) : H2ZeroNd n Ω :=
  ⟨mulSmoothJetNd Ω hΩ w hw u.1, mulSmoothJetNd_mem_h2ZeroNd hΩ w hw u.2⟩

theorem mulSmoothH2Nd_one {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    (u : H2ZeroNd n Ω) :
    mulSmoothH2Nd hΩ (fun _ => (1 : ℝ)) contDiff_const u = u := by
  apply Subtype.ext
  revert u
  apply h2ZeroNd_eq_of_smooth (continuous_mulSmoothJetNd Ω hΩ _ contDiff_const) continuous_id
  intro φ
  rw [mulSmoothJetNd_smoothJetLpNd hΩ _ contDiff_const φ]
  have hφ : φ.mulSmooth (w := fun _ => (1 : ℝ)) contDiff_const = φ := by
    cases φ; simp [SmoothCompactSupportNd.mulSmooth]
  rw [hφ, id_eq]

theorem mulSmoothH2Nd_congr_weight {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    {wLeft wRight : Eucl n → ℝ} (hwLeft : ContDiff ℝ smoothOrder wLeft)
    (hwRight : ContDiff ℝ smoothOrder wRight) (heq : ∀ z, wLeft z = wRight z)
    (u : H2ZeroNd n Ω) :
    mulSmoothH2Nd hΩ wLeft hwLeft u = mulSmoothH2Nd hΩ wRight hwRight u := by
  apply Subtype.ext
  revert u
  apply h2ZeroNd_eq_of_smooth (continuous_mulSmoothJetNd Ω hΩ wLeft hwLeft)
    (continuous_mulSmoothJetNd Ω hΩ wRight hwRight)
  intro φ
  rw [mulSmoothJetNd_smoothJetLpNd, mulSmoothJetNd_smoothJetLpNd]
  have hφ : φ.mulSmooth hwLeft = φ.mulSmooth hwRight := by
    cases φ; simp [SmoothCompactSupportNd.mulSmooth, funext heq]
  rw [hφ]

theorem mulSmoothH2Nd_add_weight {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    {wLeft wRight : Eucl n → ℝ} (hwLeft : ContDiff ℝ smoothOrder wLeft)
    (hwRight : ContDiff ℝ smoothOrder wRight) (u : H2ZeroNd n Ω) :
    mulSmoothH2Nd hΩ (fun z => wLeft z + wRight z) (hwLeft.add hwRight) u =
      mulSmoothH2Nd hΩ wLeft hwLeft u + mulSmoothH2Nd hΩ wRight hwRight u := by
  apply Subtype.ext
  revert u
  apply h2ZeroNd_eq_of_smooth (continuous_mulSmoothJetNd Ω hΩ _ (hwLeft.add hwRight))
    ((continuous_mulSmoothJetNd Ω hΩ wLeft hwLeft).add
      (continuous_mulSmoothJetNd Ω hΩ wRight hwRight))
  intro φ
  change mulSmoothJetNd Ω hΩ _ _ (smoothJetLpNd n Ω φ) =
    mulSmoothJetNd Ω hΩ wLeft hwLeft (smoothJetLpNd n Ω φ) +
      mulSmoothJetNd Ω hΩ wRight hwRight (smoothJetLpNd n Ω φ)
  rw [mulSmoothJetNd_smoothJetLpNd, mulSmoothJetNd_smoothJetLpNd, mulSmoothJetNd_smoothJetLpNd]
  apply PiLp.ext; intro β
  change ((φ.mulSmooth (hwLeft.add hwRight)).memLp_rawDeriv β).toLp _ = _
  rw [Lp.ext_iff]
  have h1 := ((φ.mulSmooth (hwLeft.add hwRight)).memLp_rawDeriv β).coeFn_toLp
  have h2 := ((φ.mulSmooth hwLeft).memLp_rawDeriv β).coeFn_toLp
  have h3 := ((φ.mulSmooth hwRight).memLp_rawDeriv β).coeFn_toLp
  have hadd := Lp.coeFn_add ((smoothJetLpNd n Ω (φ.mulSmooth hwLeft)).ofLp β)
    ((smoothJetLpNd n Ω (φ.mulSmooth hwRight)).ofLp β)
  filter_upwards [h1, h2, h3, hadd] with z hz1 hz2 hz3 hzadd
  change ((smoothJetLpNd n Ω (φ.mulSmooth (hwLeft.add hwRight))).ofLp β) z =
    ((smoothJetLpNd n Ω (φ.mulSmooth hwLeft)).ofLp β +
      (smoothJetLpNd n Ω (φ.mulSmooth hwRight)).ofLp β) z
  rw [hzadd, Pi.add_apply]
  simp only [smoothJetLpNd_apply]
  rw [hz1, hz2, hz3]
  dsimp only [SmoothCompactSupportNd.mulSmooth]
  have hfun : (fun p => (wLeft p + wRight p) * φ.toFun p) =
      (fun p => wLeft p * φ.toFun p) + (fun p => wRight p * φ.toFun p) := by
    funext p; simp only [Pi.add_apply]; ring
  rw [hfun, rawDerivNd_add β (hwLeft.mul φ.smooth) (hwRight.mul φ.smooth)]
  rfl

theorem mulSmoothH2Nd_const_mul_weight {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    (c : ℝ) {w : Eucl n → ℝ} (hw : ContDiff ℝ smoothOrder w) (u : H2ZeroNd n Ω) :
    mulSmoothH2Nd hΩ (fun z => c * w z) (contDiff_const.mul hw) u =
      c • mulSmoothH2Nd hΩ w hw u := by
  apply Subtype.ext
  revert u
  apply h2ZeroNd_eq_of_smooth (continuous_mulSmoothJetNd Ω hΩ _ (contDiff_const.mul hw))
    ((continuous_const_smul c).comp (continuous_mulSmoothJetNd Ω hΩ w hw))
  intro φ
  change mulSmoothJetNd Ω hΩ _ _ (smoothJetLpNd n Ω φ) =
    c • mulSmoothJetNd Ω hΩ w hw (smoothJetLpNd n Ω φ)
  rw [mulSmoothJetNd_smoothJetLpNd, mulSmoothJetNd_smoothJetLpNd]
  apply PiLp.ext; intro β
  change ((φ.mulSmooth (contDiff_const.mul hw)).memLp_rawDeriv β).toLp _ =
    c • ((smoothJetLpNd n Ω (φ.mulSmooth hw)).ofLp β)
  rw [Lp.ext_iff]
  let hwC : ContDiff ℝ smoothOrder (fun z => c * w z) := contDiff_const.mul hw
  have h1 := ((φ.mulSmooth hwC).memLp_rawDeriv β).coeFn_toLp
  have h2 := ((φ.mulSmooth hw).memLp_rawDeriv β).coeFn_toLp
  have hsmul := Lp.coeFn_smul c ((smoothJetLpNd n Ω (φ.mulSmooth hw)).ofLp β)
  filter_upwards [h1, h2, hsmul] with z hz1 hz2 hzsmul
  rw [hzsmul, Pi.smul_apply, smul_eq_mul]
  simp only [smoothJetLpNd_apply]
  rw [hz1, hz2]
  dsimp only [SmoothCompactSupportNd.mulSmooth]
  have hfun : (fun p => c * w p * φ.toFun p) = c • (fun p => w p * φ.toFun p) := by
    funext p; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfun, rawDerivNd_smul β c (hw.mul φ.smooth)]
  rfl

/-! ### Part 2: Similarity scaling-translation frame `FrameNd` and `frameDerivNd` -/

/-- Scaling-translation coordinate frame $\tilde{x}_i(z) = s z_i - q_i$ ($s > 0$) on $\mathbb{R}^n$. -/
structure FrameNd (n : ℕ) where
  scale : ℝ
  scale_pos : 0 < scale
  shift : Eucl n

def frameCoord {n : ℕ} (F : FrameNd n) (i : Fin n) (z : Eucl n) : ℝ :=
  F.scale * z i - F.shift i

def frameR2 {n : ℕ} (F : FrameNd n) (z : Eucl n) : ℝ :=
  ∑ i : Fin n, (frameCoord F i z) ^ 2

theorem contDiff_frameCoord {n : ℕ} (F : FrameNd n) (i : Fin n) :
    ContDiff ℝ smoothOrder (frameCoord F i) :=
  (contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff).sub
    contDiff_const

theorem contDiff_frameR2 {n : ℕ} (F : FrameNd n) :
    ContDiff ℝ smoothOrder (frameR2 F) :=
  ContDiff.sum (fun i _ => (contDiff_frameCoord F i).pow 2)

theorem partialDerivNd_frameCoord {n : ℕ} (F : FrameNd n) (i j : Fin n) (z : Eucl n) :
    partialDerivNd j (frameCoord F i) z = if j = i then F.scale else 0 := by
  have hfc : HasFDerivAt (frameCoord F i) (F.scale • ContinuousLinearMap.proj (R := ℝ) i) z := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt (x := z)
    exact (hp.const_smul F.scale).sub_const (F.shift i)
  unfold partialDerivNd
  rw [hfc.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem partialDerivNd_frameR2 {n : ℕ} (F : FrameNd n) (i : Fin n) (z : Eucl n) :
    partialDerivNd i (frameR2 F) z = 2 * F.scale * frameCoord F i z := by
  have hsum : (frameR2 F) = ∑ j : Fin n, (fun p => (frameCoord F j p) ^ 2) := by
    funext p; simp [frameR2]
  have hd : ∀ j : Fin n, Differentiable ℝ (fun p => (frameCoord F j p) ^ 2) :=
    fun j => (differentiable_of_smooth_nd (contDiff_frameCoord F j)).pow 2
  have hderiv : partialDerivNd i (∑ j : Fin n, (fun p => (frameCoord F j p) ^ 2)) z =
      ∑ j : Fin n, partialDerivNd i (fun p => (frameCoord F j p) ^ 2) z := by
    unfold partialDerivNd
    rw [fderiv_sum (fun j _ => hd j z)]
    simp
  rw [hsum, hderiv]
  have hterm : ∀ j : Fin n,
      partialDerivNd i (fun p => (frameCoord F j p) ^ 2) z =
        2 * frameCoord F j z * partialDerivNd i (frameCoord F j) z := by
    intro j
    have hsq : (fun p => (frameCoord F j p) ^ 2) =
        fun p => frameCoord F j p * frameCoord F j p := by funext p; ring
    rw [hsq, partialDerivNd_mul i (differentiable_of_smooth_nd (contDiff_frameCoord F j))
      (differentiable_of_smooth_nd (contDiff_frameCoord F j)) z]
    ring
  simp_rw [hterm, partialDerivNd_frameCoord]
  simp [Finset.mem_univ]
  ring

/-- Dimensionless frame partial derivative $\tilde{\partial}_i f := s^{-1} \partial_i f$. -/
noncomputable def frameDerivNd {n : ℕ} (F : FrameNd n) (i : Fin n) (f : Eucl n → ℝ) (z : Eucl n) :
    ℝ :=
  F.scale⁻¹ * partialDerivNd i f z

theorem contDiff_frameDerivNd {n : ℕ} (F : FrameNd n) (i : Fin n) {f : Eucl n → ℝ}
    (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (frameDerivNd F i f) :=
  contDiff_const.mul (contDiff_partialDerivNd i hf)

theorem frameDerivNd_comm {n : ℕ} (F : FrameNd n) (i j : Fin n) {f : Eucl n → ℝ}
    (hf : ContDiff ℝ smoothOrder f) :
    frameDerivNd F i (frameDerivNd F j f) = frameDerivNd F j (frameDerivNd F i f) := by
  funext z
  change F.scale⁻¹ * partialDerivNd i (fun p => F.scale⁻¹ * partialDerivNd j f p) z =
    F.scale⁻¹ * partialDerivNd j (fun p => F.scale⁻¹ * partialDerivNd i f p) z
  rw [congrFun (partialDerivNd_const_mul i F.scale⁻¹
      (differentiable_of_smooth_nd (contDiff_partialDerivNd j hf))) z,
    congrFun (partialDerivNd_const_mul j F.scale⁻¹
      (differentiable_of_smooth_nd (contDiff_partialDerivNd i hf))) z,
    partialDerivNd_comm i j hf]

theorem frameDerivNd_mul {n : ℕ} (F : FrameNd n) (i : Fin n) {f g : Eucl n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : Eucl n) :
    frameDerivNd F i (fun p => f p * g p) z =
      frameDerivNd F i f z * g z + f z * frameDerivNd F i g z := by
  dsimp only [frameDerivNd]
  rw [partialDerivNd_mul i hf hg z]
  ring

theorem frameDerivNd_frameCoord {n : ℕ} (F : FrameNd n) (i j : Fin n) (z : Eucl n) :
    frameDerivNd F j (frameCoord F i) z = if j = i then 1 else 0 := by
  dsimp only [frameDerivNd]
  rw [partialDerivNd_frameCoord]
  have hs : F.scale ≠ 0 := F.scale_pos.ne'
  split_ifs <;> simp [hs]

theorem frameDerivNd_frameR2 {n : ℕ} (F : FrameNd n) (i : Fin n) (z : Eucl n) :
    frameDerivNd F i (frameR2 F) z = 2 * frameCoord F i z := by
  dsimp only [frameDerivNd]
  rw [partialDerivNd_frameR2]
  have hs : F.scale ≠ 0 := F.scale_pos.ne'
  field_simp [hs]

theorem setIntegral_frameDerivNd_eq_zero {n : ℕ} {Ω : Set (Eucl n)} (F : FrameNd n) (i : Fin n)
    {Ψ : Eucl n → ℝ} (hΨ : ContDiff ℝ smoothOrder Ψ) (hcomp : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Ω) :
    (∫ z in Ω, frameDerivNd F i Ψ z) = 0 := by
  dsimp only [frameDerivNd]
  rw [integral_const_mul, setIntegral_partialDerivNd_eq_zero i hΨ hcomp hsupp, mul_zero]

/-- Rescaled 2-jet components in the frame `F`. -/
noncomputable def frameJetNd {n : ℕ} (Ω : Set (Eucl n)) (F : FrameNd n) (f : JetL2Nd n Ω) :
    DerivOrderNd n → Lp ℝ 2 (volume.restrict Ω)
  | .u => f.ofLp .u
  | .grad i => F.scale⁻¹ • f.ofLp (.grad i)
  | .hess i j => (F.scale⁻¹ ^ 2) • f.ofLp (.hess i j)

theorem frameJetNd_laplacian {n : ℕ} (Ω : Set (Eucl n)) (F : FrameNd n) (f : JetL2Nd n Ω) :
    (∑ i : Fin n, frameJetNd Ω F f (.hess i i)) =
      (F.scale⁻¹ ^ 2) • laplacianJetNd f := by
  dsimp only [frameJetNd, laplacianJetNd]
  rw [← Finset.smul_sum]

theorem frameJetNd_aForm {n : ℕ} (Ω : Set (Eucl n)) (F : FrameNd n) (f g : JetL2Nd n Ω) :
    ⟪∑ i : Fin n, frameJetNd Ω F f (.hess i i),
     ∑ i : Fin n, frameJetNd Ω F g (.hess i i)⟫ =
      (F.scale⁻¹ ^ 4) * aFormJetNd Ω f g := by
  rw [frameJetNd_laplacian, frameJetNd_laplacian, inner_smul_left, inner_smul_right]
  dsimp only [aFormJetNd, RCLike.conj_to_real]
  ring

theorem frameJetNd_grad_inner {n : ℕ} (Ω : Set (Eucl n)) (F : FrameNd n) (f g : JetL2Nd n Ω) :
    (∑ i : Fin n, ⟪frameJetNd Ω F f (.grad i), frameJetNd Ω F g (.grad i)⟫) =
      (F.scale⁻¹ ^ 2) * bFormJetNd Ω .buckling f g := by
  dsimp only [frameJetNd, bFormJetNd]
  simp_rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← Finset.mul_sum]
  ring

/-! ### Part 3: The 31 $O(n)$-invariant moments and the 4 PSD Gram blocks -/

/-- Bundle of $L^2(\Omega)$ fields derived from `f : JetL2Nd n Ω` in frame `F`. -/
structure JetFieldsNd (n : ℕ) (Ω : Set (Eucl n)) where
  u : Lp ℝ 2 (volume.restrict Ω)
  g : Fin n → Lp ℝ 2 (volume.restrict Ω)
  h : Fin n → Fin n → Lp ℝ 2 (volume.restrict Ω)
  lap : Lp ℝ 2 (volume.restrict Ω)
  r2U : Lp ℝ 2 (volume.restrict Ω)
  r2G : Fin n → Lp ℝ 2 (volume.restrict Ω)
  r2H : Fin n → Fin n → Lp ℝ 2 (volume.restrict Ω)
  r2Lap : Lp ℝ 2 (volume.restrict Ω)
  xU : Fin n → Lp ℝ 2 (volume.restrict Ω)
  xLap : Fin n → Lp ℝ 2 (volume.restrict Ω)
  radG : Lp ℝ 2 (volume.restrict Ω)
  xRadG : Fin n → Lp ℝ 2 (volume.restrict Ω)
  hx : Fin n → Lp ℝ 2 (volume.restrict Ω)
  hxx : Lp ℝ 2 (volume.restrict Ω)
  xG : Fin n → Fin n → Lp ℝ 2 (volume.restrict Ω)
  xxU : Fin n → Fin n → Lp ℝ 2 (volume.restrict Ω)
  xxLap : Fin n → Fin n → Lp ℝ 2 (volume.restrict Ω)
  xHx : Fin n → Fin n → Lp ℝ 2 (volume.restrict Ω)

/-- Construct `JetFieldsNd` from `f : JetL2Nd n Ω` in frame `F`. -/
noncomputable def mkJetFieldsNd {n : ℕ} (Ω : Set (Eucl n)) (hΩ : Bornology.IsBounded Ω)
    (F : FrameNd n) (f : JetL2Nd n Ω) : JetFieldsNd n Ω :=
  let mX (i : Fin n) := mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
  let mR2 := mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous
  let u := frameJetNd Ω F f .u
  let g := fun i => frameJetNd Ω F f (.grad i)
  let h := fun i j => frameJetNd Ω F f (.hess i j)
  let lap := ∑ i : Fin n, h i i
  let radG := ∑ i : Fin n, mX i (g i)
  let hx := fun i => ∑ j : Fin n, mX j (h i j)
  { u := u
    g := g
    h := h
    lap := lap
    r2U := mR2 u
    r2G := fun i => mR2 (g i)
    r2H := fun i j => mR2 (h i j)
    r2Lap := mR2 lap
    xU := fun i => mX i u
    xLap := fun i => mX i lap
    radG := radG
    xRadG := fun i => mX i radG
    hx := hx
    hxx := ∑ i : Fin n, mX i (hx i)
    xG := fun i j => mX i (g j)
    xxU := fun i j => mX i (mX j u)
    xxLap := fun i j => mX i (mX j lap)
    xHx := fun i j => mX i (hx j) }

/-- The 31 $O(n)$-invariant moments `RealMoments31` evaluated on `f : JetL2Nd n Ω`. -/
noncomputable def realMoments31OfJet {n : ℕ} (Ω : Set (Eucl n)) (hΩ : Bornology.IsBounded Ω)
    (F : FrameNd n) (f : JetL2Nd n Ω) : RealMoments31 :=
  let jf := mkJetFieldsNd Ω hΩ F f
  { m0 := ⟪jf.u, jf.u⟫
    m2 := ⟪jf.r2U, jf.u⟫
    m4 := ⟪jf.r2U, jf.r2U⟫
    ur1 := ⟪jf.u, jf.radG⟫
    ur3 := ⟪jf.r2U, jf.radG⟫
    uL0 := ⟪jf.u, jf.lap⟫
    uL2 := ⟪jf.r2U, jf.lap⟫
    uH2 := ⟪jf.u, jf.hxx⟫
    uL4 := ⟪jf.r2U, jf.r2Lap⟫
    uH4 := ⟪jf.r2U, jf.hxx⟫
    g0 := ∑ i : Fin n, ⟪jf.g i, jf.g i⟫
    d2 := ∑ i : Fin n, ⟪jf.r2G i, jf.g i⟫
    r2 := ⟪jf.radG, jf.radG⟫
    d4 := ∑ i : Fin n, ⟪jf.r2G i, jf.r2G i⟫
    r4 := ∑ i : Fin n, ⟪jf.r2G i, jf.xRadG i⟫
    rL1 := ⟪jf.lap, jf.radG⟫
    gHx1 := ∑ i : Fin n, ⟪jf.g i, jf.hx i⟫
    rL3 := ⟪jf.r2Lap, jf.radG⟫
    gHx3 := ∑ i : Fin n, ⟪jf.r2G i, jf.hx i⟫
    rH3 := ⟪jf.radG, jf.hxx⟫
    a0 := ⟪jf.lap, jf.lap⟫
    f0 := ∑ i : Fin n, ∑ j : Fin n, ⟪jf.h i j, jf.h i j⟫
    a2 := ⟪jf.lap, jf.r2Lap⟫
    f2 := ∑ i : Fin n, ∑ j : Fin n, ⟪jf.h i j, jf.r2H i j⟫
    b2a := ⟪jf.lap, jf.hxx⟫
    b2b := ∑ i : Fin n, ⟪jf.hx i, jf.hx i⟫
    a4 := ⟪jf.r2Lap, jf.r2Lap⟫
    f4 := ∑ i : Fin n, ∑ j : Fin n, ⟪jf.r2H i j, jf.r2H i j⟫
    b4a := ⟪jf.r2Lap, jf.hxx⟫
    b4b := ∑ i : Fin n, ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (jf.hx i), jf.hx i⟫
    b4c := ⟪jf.hxx, jf.hxx⟫ }

theorem mulContLpNd_comm {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    {w1 w2 : Eucl n → ℝ} (hw1 : Continuous w1) (hw2 : Continuous w2)
    (a : Lp ℝ 2 (volume.restrict Ω)) :
    mulContLpNd Ω hΩ w1 hw1 (mulContLpNd Ω hΩ w2 hw2 a) =
      mulContLpNd Ω hΩ w2 hw2 (mulContLpNd Ω hΩ w1 hw1 a) := by
  rw [Lp.ext_iff]
  filter_upwards [
    mulContLpNd_coeFn hΩ hw1 (mulContLpNd Ω hΩ w2 hw2 a),
    mulContLpNd_coeFn hΩ hw2 a,
    mulContLpNd_coeFn hΩ hw2 (mulContLpNd Ω hΩ w1 hw1 a),
    mulContLpNd_coeFn hΩ hw1 a] with z h12 h2 h21 h1
  rw [h12, h2, h21, h1]
  ring

theorem lp_coeFn_finsetSum {n : ℕ} {Ω : Set (Eucl n)} {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℝ 2 (volume.restrict Ω)) :
    ((∑ i ∈ s, g i : Lp ℝ 2 (volume.restrict Ω)) : Eucl n → ℝ) =ᵐ[volume.restrict Ω]
      fun z => ∑ i ∈ s, (g i : Eucl n → ℝ) z := by
  classical
  induction s using Finset.induction with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz
    simpa using hz
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with z hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert has]

theorem sum_inner_mulX {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    (F : FrameNd n) (a b : Lp ℝ 2 (volume.restrict Ω)) :
    (∑ i : Fin n, ⟪mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous a,
      mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous b⟫) =
      ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous a, b⟫ := by
  have hint : ∀ i : Fin n, Integrable (fun z =>
      ((mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous b : Eucl n → ℝ) z) *
      ((mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous a : Eucl n → ℝ) z))
      (volume.restrict Ω) := fun i =>
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  simp_rw [L2.inner_def, RCLike.inner_apply, conj_trivial]
  rw [← integral_finsetSum _ (fun i _ => hint i)]
  apply integral_congr_ae
  have haAll : ∀ᵐ z ∂(volume.restrict Ω), ∀ i : Fin n,
      (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous a : Eucl n → ℝ) z =
        frameCoord F i z * (a : Eucl n → ℝ) z :=
    ae_all_iff.mpr (fun i => mulContLpNd_coeFn hΩ (contDiff_frameCoord F i).continuous a)
  have hbAll : ∀ᵐ z ∂(volume.restrict Ω), ∀ i : Fin n,
      (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous b : Eucl n → ℝ) z =
        frameCoord F i z * (b : Eucl n → ℝ) z :=
    ae_all_iff.mpr (fun i => mulContLpNd_coeFn hΩ (contDiff_frameCoord F i).continuous b)
  filter_upwards [haAll, hbAll, mulContLpNd_coeFn hΩ (contDiff_frameR2 F).continuous a]
    with z ha hb hr2
  simp_rw [ha, hb, hr2, frameR2]
  simp_rw [show ∀ i : Fin n, frameCoord F i z * (b : Eucl n → ℝ) z *
      (frameCoord F i z * (a : Eucl n → ℝ) z) =
    (frameCoord F i z) ^ 2 * ((b : Eucl n → ℝ) z * (a : Eucl n → ℝ) z) from fun i => by ring]
  rw [← Finset.sum_mul]
  ring

theorem h2ZeroNd_hess_symm {n : ℕ} (Ω : Set (Eucl n)) (i j : Fin n) (u : H2ZeroNd n Ω) :
    u.1.ofLp (.hess i j) = u.1.ofLp (.hess j i) := by
  revert u
  apply h2ZeroNd_eq_of_smooth (continuous_ofLp_apply_nd Ω (.hess i j))
    (continuous_ofLp_apply_nd Ω (.hess j i))
  intro φ
  rw [smoothJetLpNd_apply, smoothJetLpNd_apply, Lp.ext_iff]
  filter_upwards [(φ.memLp_rawDeriv (.hess i j)).coeFn_toLp,
    (φ.memLp_rawDeriv (.hess j i)).coeFn_toLp] with z h1 h2
  rw [h1, h2]
  exact congrFun (partialDerivNd_comm i j φ.smooth) z

theorem jetFieldsNd_hess_symm {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    (F : FrameNd n) (u : H2ZeroNd n Ω) (i j : Fin n) :
    (mkJetFieldsNd Ω hΩ F u.1).h i j = (mkJetFieldsNd Ω hΩ F u.1).h j i := by
  dsimp only [mkJetFieldsNd, frameJetNd]
  rw [h2ZeroNd_hess_symm Ω i j u]

theorem realMoments31OfJet_gramS_psd {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    (F : FrameNd n) (f : JetL2Nd n Ω) (c : Vec6 ℝ) :
    0 ≤ quadEval6 (realMoments31OfJet Ω hΩ F f) gramBlockS c := by
  let jf := mkJetFieldsNd Ω hΩ F f
  let w : Lp ℝ 2 (volume.restrict Ω) :=
    c.e0 • jf.u + c.e1 • jf.lap + c.e2 • jf.radG +
      c.e3 • jf.r2U + c.e4 • jf.r2Lap + c.e5 • jf.hxx
  have hw : 0 ≤ ⟪w, w⟫ := real_inner_self_nonneg
  have heq : ⟪w, w⟫ = quadEval6 (realMoments31OfJet Ω hΩ F f) gramBlockS c := by
    dsimp only [quadEval6, Vec6.get, gramBlockS, realMoments31OfJet, jf]
    simp only [Fin.sum_univ_six]
    dsimp only [w]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have h12 : ⟪jf.lap, jf.u⟫ = ⟪jf.u, jf.lap⟫ := real_inner_comm _ _
    have h13 : ⟪jf.radG, jf.u⟫ = ⟪jf.u, jf.radG⟫ := real_inner_comm _ _
    have h14 : ⟪jf.r2U, jf.u⟫ = ⟪jf.u, jf.r2U⟫ := real_inner_comm _ _
    have h15 : ⟪jf.r2Lap, jf.u⟫ = ⟪jf.u, jf.r2Lap⟫ := real_inner_comm _ _
    have h16 : ⟪jf.hxx, jf.u⟫ = ⟪jf.u, jf.hxx⟫ := real_inner_comm _ _
    have h23 : ⟪jf.radG, jf.lap⟫ = ⟪jf.lap, jf.radG⟫ := real_inner_comm _ _
    have h24 : ⟪jf.r2U, jf.lap⟫ = ⟪jf.lap, jf.r2U⟫ := real_inner_comm _ _
    have h25 : ⟪jf.r2Lap, jf.lap⟫ = ⟪jf.lap, jf.r2Lap⟫ := real_inner_comm _ _
    have h26 : ⟪jf.hxx, jf.lap⟫ = ⟪jf.lap, jf.hxx⟫ := real_inner_comm _ _
    have h34 : ⟪jf.r2U, jf.radG⟫ = ⟪jf.radG, jf.r2U⟫ := real_inner_comm _ _
    have h35 : ⟪jf.r2Lap, jf.radG⟫ = ⟪jf.radG, jf.r2Lap⟫ := real_inner_comm _ _
    have h36 : ⟪jf.hxx, jf.radG⟫ = ⟪jf.radG, jf.hxx⟫ := real_inner_comm _ _
    have h45 : ⟪jf.r2Lap, jf.r2U⟫ = ⟪jf.r2U, jf.r2Lap⟫ := real_inner_comm _ _
    have h46 : ⟪jf.hxx, jf.r2U⟫ = ⟪jf.r2U, jf.hxx⟫ := real_inner_comm _ _
    have h56 : ⟪jf.hxx, jf.r2Lap⟫ = ⟪jf.r2Lap, jf.hxx⟫ := real_inner_comm _ _
    have hu_r2Lap : ⟪jf.u, jf.r2Lap⟫ = ⟪jf.r2U, jf.lap⟫ := by
      dsimp only [jf, mkJetFieldsNd]
      exact (inner_mulContLpNd_selfAdjoint hΩ (contDiff_frameR2 F).continuous _ _).symm
    have hlap_r2U : ⟪jf.lap, jf.r2U⟫ = ⟪jf.r2U, jf.lap⟫ := real_inner_comm _ _
    have hr2U_u : ⟪jf.u, jf.r2U⟫ = ⟪jf.r2U, jf.u⟫ := real_inner_comm _ _
    simp only [evalForm31, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, zero_add]
    rw [h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56,
      hu_r2Lap, hlap_r2U, hr2U_u]
    ring
  linarith

theorem realMoments31OfJet_gramV_psd {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    (F : FrameNd n) (f : JetL2Nd n Ω) (c : Vec6 ℝ) :
    0 ≤ quadEval6 (realMoments31OfJet Ω hΩ F f) gramBlockV c := by
  let jf := mkJetFieldsNd Ω hΩ F f
  let w (i : Fin n) : Lp ℝ 2 (volume.restrict Ω) :=
    c.e0 • jf.g i + c.e1 • jf.xU i + c.e2 • jf.xLap i +
      c.e3 • jf.hx i + c.e4 • jf.r2G i + c.e5 • jf.xRadG i
  have hw : 0 ≤ ∑ i : Fin n, ⟪w i, w i⟫ :=
    Finset.sum_nonneg (fun i _ => real_inner_self_nonneg)
  have mX_sa (i : Fin n) (a b : Lp ℝ 2 (volume.restrict Ω)) :
      ⟪mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous a, b⟫ =
        ⟪a, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous b⟫ :=
    inner_mulContLpNd_selfAdjoint hΩ (contDiff_frameCoord F i).continuous a b
  have mR2_sa (a b : Lp ℝ 2 (volume.restrict Ω)) :
      ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous a, b⟫ =
        ⟪a, mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous b⟫ :=
    inner_mulContLpNd_selfAdjoint hΩ (contDiff_frameR2 F).continuous a b
  have h01 : (∑ i : Fin n, ⟪jf.g i, jf.xU i⟫) = ⟪jf.u, jf.radG⟫ := by
    have h : ∀ i : Fin n, ⟪jf.g i, jf.xU i⟫ =
        ⟪jf.u, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g i)⟫ := by
      intro i; dsimp only [jf, mkJetFieldsNd]; rw [← mX_sa, real_inner_comm]
    simp_rw [h, ← inner_sum]; rfl
  have h02 : (∑ i : Fin n, ⟪jf.g i, jf.xLap i⟫) = ⟪jf.lap, jf.radG⟫ := by
    have h : ∀ i : Fin n, ⟪jf.g i, jf.xLap i⟫ =
        ⟪jf.lap, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g i)⟫ := by
      intro i; dsimp only [jf, mkJetFieldsNd]; rw [← mX_sa, real_inner_comm]
    simp_rw [h, ← inner_sum]; rfl
  have h04 : (∑ i : Fin n, ⟪jf.g i, jf.r2G i⟫) = ∑ i : Fin n, ⟪jf.r2G i, jf.g i⟫ :=
    Finset.sum_congr rfl (fun i _ => real_inner_comm _ _)
  have h05 : (∑ i : Fin n, ⟪jf.g i, jf.xRadG i⟫) = ⟪jf.radG, jf.radG⟫ := by
    have h : ∀ i : Fin n, ⟪jf.g i, jf.xRadG i⟫ =
        ⟪mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g i), jf.radG⟫ := by
      intro i; dsimp only [jf, mkJetFieldsNd]; rw [← mX_sa]
    simp_rw [h, ← sum_inner]; rfl
  have h11 : (∑ i : Fin n, ⟪jf.xU i, jf.xU i⟫) = ⟪jf.r2U, jf.u⟫ :=
    sum_inner_mulX hΩ F jf.u jf.u
  have h12 : (∑ i : Fin n, ⟪jf.xU i, jf.xLap i⟫) = ⟪jf.r2U, jf.lap⟫ :=
    sum_inner_mulX hΩ F jf.u jf.lap
  have h13 : (∑ i : Fin n, ⟪jf.xU i, jf.hx i⟫) = ⟪jf.u, jf.hxx⟫ := by
    have h : ∀ i : Fin n, ⟪jf.xU i, jf.hx i⟫ =
        ⟪jf.u, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.hx i)⟫ := by
      intro i; dsimp only [jf, mkJetFieldsNd]; rw [mX_sa]
    simp_rw [h, ← inner_sum]; rfl
  have h14 : (∑ i : Fin n, ⟪jf.xU i, jf.r2G i⟫) = ⟪jf.r2U, jf.radG⟫ := by
    have h : ∀ i : Fin n, ⟪jf.xU i, jf.r2G i⟫ =
        ⟪jf.r2U, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g i)⟫ := by
      intro i; dsimp only [jf, mkJetFieldsNd]; rw [mX_sa, mulContLpNd_comm, ← mR2_sa]
    simp_rw [h, ← inner_sum]; rfl
  have h15 : (∑ i : Fin n, ⟪jf.xU i, jf.xRadG i⟫) = ⟪jf.r2U, jf.radG⟫ :=
    sum_inner_mulX hΩ F jf.u jf.radG
  have h22 : (∑ i : Fin n, ⟪jf.xLap i, jf.xLap i⟫) = ⟪jf.lap, jf.r2Lap⟫ := by
    dsimp only [jf, mkJetFieldsNd]
    rw [sum_inner_mulX hΩ F _ _, real_inner_comm]
  have h23 : (∑ i : Fin n, ⟪jf.xLap i, jf.hx i⟫) = ⟪jf.lap, jf.hxx⟫ := by
    have h : ∀ i : Fin n, ⟪jf.xLap i, jf.hx i⟫ =
        ⟪jf.lap, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.hx i)⟫ := by
      intro i; dsimp only [jf, mkJetFieldsNd]; rw [mX_sa]
    simp_rw [h, ← inner_sum]; rfl
  have h24 : (∑ i : Fin n, ⟪jf.xLap i, jf.r2G i⟫) = ⟪jf.r2Lap, jf.radG⟫ := by
    have h : ∀ i : Fin n, ⟪jf.xLap i, jf.r2G i⟫ =
        ⟪jf.r2Lap, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g i)⟫ := by
      intro i; dsimp only [jf, mkJetFieldsNd]; rw [mX_sa, mulContLpNd_comm, ← mR2_sa]
    simp_rw [h, ← inner_sum]; rfl
  have h25 : (∑ i : Fin n, ⟪jf.xLap i, jf.xRadG i⟫) = ⟪jf.r2Lap, jf.radG⟫ :=
    sum_inner_mulX hΩ F jf.lap jf.radG
  have h34 : (∑ i : Fin n, ⟪jf.hx i, jf.r2G i⟫) = ∑ i : Fin n, ⟪jf.r2G i, jf.hx i⟫ :=
    Finset.sum_congr rfl (fun i _ => real_inner_comm _ _)
  have h35 : (∑ i : Fin n, ⟪jf.hx i, jf.xRadG i⟫) = ⟪jf.radG, jf.hxx⟫ := by
    have h : ∀ i : Fin n, ⟪jf.hx i, jf.xRadG i⟫ =
        ⟪jf.radG, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.hx i)⟫ := by
      intro i; dsimp only [jf, mkJetFieldsNd]; rw [← mX_sa, real_inner_comm]
    simp_rw [h, ← inner_sum]; rfl
  have h55 : (∑ i : Fin n, ⟪jf.xRadG i, jf.xRadG i⟫) = ∑ i : Fin n, ⟪jf.r2G i, jf.xRadG i⟫ := by
    rw [show (∑ i : Fin n, ⟪jf.xRadG i, jf.xRadG i⟫) =
        ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous jf.radG, jf.radG⟫ from
      sum_inner_mulX hΩ F jf.radG jf.radG]
    have h' : ∀ i : Fin n,
        ⟪jf.r2G i, jf.xRadG i⟫ =
        ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (jf.xG i i),
         jf.radG⟫ := by
      intro i; change ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (jf.g i),
        mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous jf.radG⟫ = _
      rw [← mX_sa, mulContLpNd_comm]; rfl
    simp_rw [h', ← sum_inner]
    rw [← map_sum]
    rfl
  have heq : (∑ i : Fin n, ⟪w i, w i⟫) = quadEval6 (realMoments31OfJet Ω hΩ F f) gramBlockV c := by
    dsimp only [quadEval6, Vec6.get, gramBlockV, realMoments31OfJet, jf]
    simp only [Fin.sum_univ_six]
    simp only [w, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [evalForm31, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, zero_add]
    have hSym : ∀ (a b : Fin n → Lp ℝ 2 (volume.restrict Ω)),
        (∑ i : Fin n, ⟪a i, b i⟫) = ∑ i : Fin n, ⟪b i, a i⟫ :=
      fun a b => Finset.sum_congr rfl (fun i _ => real_inner_comm _ _)
    rw [hSym jf.xU jf.g, hSym jf.xLap jf.g, hSym jf.hx jf.g, hSym jf.r2G jf.g, hSym jf.xRadG jf.g,
      hSym jf.xLap jf.xU, hSym jf.hx jf.xU, hSym jf.r2G jf.xU, hSym jf.xRadG jf.xU,
      hSym jf.hx jf.xLap, hSym jf.r2G jf.xLap, hSym jf.xRadG jf.xLap,
      hSym jf.r2G jf.hx, hSym jf.xRadG jf.hx, hSym jf.xRadG jf.r2G]
    rw [h01, h02, h04, h05, h11, h12, h13, h14, h15, h22, h23, h24, h25, h34, h35, h55]
    ring
  linarith

theorem realMoments31OfJet_gramA_psd {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    (F : FrameNd n) (f : JetL2Nd n Ω) (c : Vec2 ℝ) :
    0 ≤ quadEval2 (realMoments31OfJet Ω hΩ F f) gramBlockA c := by
  let jf := mkJetFieldsNd Ω hΩ F f
  let A0 (i j : Fin n) := jf.xG i j - jf.xG j i
  let A1 (i j : Fin n) := jf.xHx i j - jf.xHx j i
  let w (i j : Fin n) := c.e0 • A0 i j + c.e1 • A1 i j
  have hw : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ⟪w i j, w i j⟫ :=
    mul_nonneg (by norm_num)
      (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => real_inner_self_nonneg)))
  have mX_sa (i : Fin n) (a b : Lp ℝ 2 (volume.restrict Ω)) :
      ⟪mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous a, b⟫ =
        ⟪a, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous b⟫ :=
    inner_mulContLpNd_selfAdjoint hΩ (contDiff_frameCoord F i).continuous a b
  have hAnti (P Q : Fin n → Fin n → Lp ℝ 2 (volume.restrict Ω)) :
      (∑ i : Fin n, ∑ j : Fin n, ⟪P i j - P j i, Q i j - Q j i⟫) =
        2 * ((∑ i : Fin n, ∑ j : Fin n, ⟪P i j, Q i j⟫) -
          (∑ i : Fin n, ∑ j : Fin n, ⟪P i j, Q j i⟫)) := by
    have hswap1 : (∑ i : Fin n, ∑ j : Fin n, ⟪P j i, Q j i⟫) =
        ∑ i : Fin n, ∑ j : Fin n, ⟪P i j, Q i j⟫ := Finset.sum_comm
    have hswap2 : (∑ i : Fin n, ∑ j : Fin n, ⟪P j i, Q i j⟫) =
        ∑ i : Fin n, ∑ j : Fin n, ⟪P i j, Q j i⟫ := Finset.sum_comm
    simp_rw [inner_sub_left, inner_sub_right, Finset.sum_sub_distrib]
    linarith [hswap1, hswap2]
  have h00_a : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG i j, jf.xG j i⟫) = ⟪jf.radG, jf.radG⟫ := by
    have hcomm : ∀ i j : Fin n, ⟪jf.xG i j, jf.xG j i⟫ =
        ⟪mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous (jf.g j),
         mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g i)⟫ := by
      intro i j; dsimp only [jf, mkJetFieldsNd]
      rw [mX_sa i, mulContLpNd_comm, ← mX_sa j]
    simp_rw [hcomm, ← sum_inner, ← inner_sum]; rfl
  have h00_b : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG i j, jf.xG i j⟫) =
      ∑ j : Fin n, ⟪jf.r2G j, jf.g j⟫ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => sum_inner_mulX hΩ F (jf.g j) (jf.g j))
  have h01_a : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG i j, jf.xHx j i⟫) = ⟪jf.radG, jf.hxx⟫ := by
    have hcomm : ∀ i j : Fin n, ⟪jf.xG i j, jf.xHx j i⟫ =
        ⟪mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous (jf.g j),
         mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.hx i)⟫ := by
      intro i j; dsimp only [jf, mkJetFieldsNd]
      rw [mX_sa i, mulContLpNd_comm, ← mX_sa j]
    simp_rw [hcomm, ← sum_inner, ← inner_sum]; rfl
  have h01_b : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG i j, jf.xHx i j⟫) =
      ∑ j : Fin n, ⟪jf.r2G j, jf.hx j⟫ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => sum_inner_mulX hΩ F (jf.g j) (jf.hx j))
  have h11_a : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xHx i j, jf.xHx j i⟫) = ⟪jf.hxx, jf.hxx⟫ := by
    have hcomm : ∀ i j : Fin n, ⟪jf.xHx i j, jf.xHx j i⟫ =
        ⟪mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous (jf.hx j),
         mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.hx i)⟫ := by
      intro i j; dsimp only [jf, mkJetFieldsNd]
      rw [mX_sa i, mulContLpNd_comm, ← mX_sa j]
    simp_rw [hcomm, ← sum_inner, ← inner_sum]; rfl
  have h11_b : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xHx i j, jf.xHx i j⟫) =
      ∑ j : Fin n, ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (jf.hx j), jf.hx j⟫ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => sum_inner_mulX hΩ F (jf.hx j) (jf.hx j))
  have heq : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ⟪w i j, w i j⟫ =
      quadEval2 (realMoments31OfJet Ω hΩ F f) gramBlockA c := by
    dsimp only [quadEval2, Vec2.get, gramBlockA, realMoments31OfJet, jf]
    simp only [Fin.sum_univ_two]
    simp only [w, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA00 := hAnti jf.xG jf.xG
    have hA01 := hAnti jf.xG jf.xHx
    have hA11 := hAnti jf.xHx jf.xHx
    have hA10 : (∑ i : Fin n, ∑ j : Fin n, ⟪A1 i j, A0 i j⟫) =
        ∑ i : Fin n, ∑ j : Fin n, ⟪A0 i j, A1 i j⟫ :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => real_inner_comm _ _))
    simp only [evalForm31, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_mul,
      zero_mul, add_zero, zero_add]
    rw [hA10, hA00, hA01, hA11, h00_a, h00_b, h01_a, h01_b, h11_a, h11_b]
    ring
  linarith

theorem sum_sq_trace_le_mul_sum_sq_matrix {n : ℕ} {Ω : Set (Eucl n)}
    (M : Fin n → Fin n → Lp ℝ 2 (volume.restrict Ω)) :
    ⟪∑ i : Fin n, M i i, ∑ i : Fin n, M i i⟫ ≤
      (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ⟪M i j, M i j⟫ := by
  have hint_mat : ∀ i j : Fin n, Integrable (fun z => (M i j : Eucl n → ℝ) z * (M i j : Eucl n → ℝ) z)
      (volume.restrict Ω) := fun i j => (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hint_tr : Integrable (fun z => ((∑ i : Fin n, M i i : Lp ℝ 2 (volume.restrict Ω)) :
      Eucl n → ℝ) z * ((∑ i : Fin n, M i i : Lp ℝ 2 (volume.restrict Ω)) : Eucl n → ℝ) z)
      (volume.restrict Ω) := (Lp.memLp _).integrable_mul (Lp.memLp _)
  rw [L2.inner_def]
  simp_rw [L2.inner_def, RCLike.inner_apply, conj_trivial]
  simp_rw [← integral_finsetSum _ (fun j _ => hint_mat _ j)]
  rw [← integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hint_mat i j))]
  rw [← integral_const_mul]
  apply integral_mono_ae hint_tr
  · exact (integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hint_mat i j))).const_mul (n : ℝ)
  · filter_upwards [lp_coeFn_finsetSum Finset.univ (fun i => M i i)] with z hz
    rw [hz]
    have hcs : (∑ i : Fin n, (M i i : Eucl n → ℝ) z) ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, ((M i i : Eucl n → ℝ) z) ^ 2 := by
      let a : Fin n → ℝ := fun i => (M i i : Eucl n → ℝ) z
      have h0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 :=
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
      have h1 : (∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2) =
          2 * (n : ℝ) * (∑ i : Fin n, a i ^ 2) - 2 * (∑ i : Fin n, a i) ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum,
          ← Finset.sum_mul]
        ring
      linarith
    have hdiag : ∑ i : Fin n, ((M i i : Eucl n → ℝ) z) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, ((M i j : Eucl n → ℝ) z) ^ 2 := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      exact Finset.single_le_sum (fun j _ => sq_nonneg ((M i j : Eucl n → ℝ) z)) (Finset.mem_univ i)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (∑ i : Fin n, (M i i : Eucl n → ℝ) z) * (∑ i : Fin n, (M i i : Eucl n → ℝ) z)
        = (∑ i : Fin n, (M i i : Eucl n → ℝ) z) ^ 2 := by ring
      _ ≤ (n : ℝ) * ∑ i : Fin n, ((M i i : Eucl n → ℝ) z) ^ 2 := hcs
      _ ≤ (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ((M i j : Eucl n → ℝ) z) ^ 2 :=
          mul_le_mul_of_nonneg_left hdiag hn0
      _ = (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (M i j : Eucl n → ℝ) z * (M i j : Eucl n → ℝ) z := by
          congr 1; refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem realMoments31OfJet_gramNT_psd {n : ℕ} {Ω : Set (Eucl n)} (hΩ : Bornology.IsBounded Ω)
    (F : FrameNd n) (u : H2ZeroNd n Ω) (c : Vec6 ℝ) :
    0 ≤ quadEval6 (realMoments31OfJet Ω hΩ F u.1) (gramBlockNT (n : Int)) c := by
  let jf := mkJetFieldsNd Ω hΩ F u.1
  let B0 (i j : Fin n) := jf.h i j
  let B1 (i j : Fin n) := jf.xG i j + jf.xG j i
  let B2 (i j : Fin n) := jf.xxU i j
  let B3 (i j : Fin n) := jf.r2H i j
  let B4 (i j : Fin n) := jf.xxLap i j
  let B5 (i j : Fin n) := jf.xHx i j + jf.xHx j i
  let M (i j : Fin n) :=
    c.e0 • B0 i j + c.e1 • B1 i j + c.e2 • B2 i j +
      c.e3 • B3 i j + c.e4 • B4 i j + c.e5 • B5 i j
  have hle := sum_sq_trace_le_mul_sum_sq_matrix M
  have hsum_xx (a : Lp ℝ 2 (volume.restrict Ω)) :
      (∑ i : Fin n, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
        (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous a)) =
      mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous a := by
    apply Lp.ext_iff.mpr
    have hAll : ∀ᵐ z ∂(volume.restrict Ω), ∀ i : Fin n,
        (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
          (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous a) :
          Eucl n → ℝ) z = frameCoord F i z * (frameCoord F i z * (a : Eucl n → ℝ) z) := by
      rw [ae_all_iff]; intro i
      filter_upwards [mulContLpNd_coeFn hΩ (contDiff_frameCoord F i).continuous
          (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous a),
        mulContLpNd_coeFn hΩ (contDiff_frameCoord F i).continuous a] with z h1 h2
      rw [h1, h2]
    filter_upwards [hAll, lp_coeFn_finsetSum (Finset.univ : Finset (Fin n)) _,
      mulContLpNd_coeFn hΩ (contDiff_frameR2 F).continuous a] with z hall hs hr2
    rw [hs, hr2, frameR2]
    simp_rw [hall]
    simp_rw [show ∀ i : Fin n, frameCoord F i z * (frameCoord F i z * (a : Eucl n → ℝ) z) =
      (frameCoord F i z) ^ 2 * (a : Eucl n → ℝ) z from fun i => by ring]
    rw [← Finset.sum_mul]
  have hT : (∑ i : Fin n, M i i) =
      c.e0 • jf.lap + (2 * c.e1) • jf.radG + c.e2 • jf.r2U +
        (c.e3 + c.e4) • jf.r2Lap + (2 * c.e5) • jf.hxx := by
    dsimp only [M, B0, B1, B2, B3, B4, B5]
    simp only [Finset.sum_add_distrib, ← Finset.smul_sum]
    have hB1 : (∑ i : Fin n, jf.xG i i) = jf.radG := rfl
    have hB2 : (∑ i : Fin n, jf.xxU i i) = jf.r2U := hsum_xx jf.u
    have hB3 : (∑ i : Fin n, jf.r2H i i) = jf.r2Lap := by
      dsimp only [jf, mkJetFieldsNd]; rw [← map_sum]
    have hB4 : (∑ i : Fin n, jf.xxLap i i) = jf.r2Lap := hsum_xx jf.lap
    have hB5 : (∑ i : Fin n, jf.xHx i i) = jf.hxx := rfl
    rw [hB1, hB2, hB3, hB4, hB5]
    change c.e0 • jf.lap + c.e1 • (jf.radG + jf.radG) + c.e2 • jf.r2U +
        c.e3 • jf.r2Lap + c.e4 • jf.r2Lap + c.e5 • (jf.hxx + jf.hxx) = _
    module
  have mX_sa (i : Fin n) (a b : Lp ℝ 2 (volume.restrict Ω)) :
      ⟪mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous a, b⟫ =
        ⟪a, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous b⟫ :=
    inner_mulContLpNd_selfAdjoint hΩ (contDiff_frameCoord F i).continuous a b
  have mR2_sa (a b : Lp ℝ 2 (volume.restrict Ω)) :
      ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous a, b⟫ =
        ⟪a, mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous b⟫ :=
    inner_mulContLpNd_selfAdjoint hΩ (contDiff_frameR2 F).continuous a b
  have hSymm_h : ∀ i j : Fin n, jf.h i j = jf.h j i := jetFieldsNd_hess_symm hΩ F u
  have hSymm_xxU : ∀ i j : Fin n, jf.xxU i j = jf.xxU j i :=
    fun i j => mulContLpNd_comm hΩ _ _ _
  have hSymm_xxLap : ∀ i j : Fin n, jf.xxLap i j = jf.xxLap j i :=
    fun i j => mulContLpNd_comm hΩ _ _ _
  have hSymm_r2H : ∀ i j : Fin n, jf.r2H i j = jf.r2H j i := by
    intro i j; change mulContLpNd Ω hΩ (frameR2 F) _ (jf.h i j) =
      mulContLpNd Ω hΩ (frameR2 F) _ (jf.h j i)
    rw [hSymm_h i j]
  have h01 : (∑ i : Fin n, ∑ j : Fin n, ⟪B0 i j, B1 i j⟫) = 2 * ∑ i : Fin n, ⟪jf.g i, jf.hx i⟫ := by
    dsimp only [B0, B1]
    simp_rw [inner_add_right, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.h i j, jf.xG i j⟫) = ∑ i : Fin n, ⟪jf.g i, jf.hx i⟫ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hc : ∀ i : Fin n, ⟪jf.h i j, jf.xG i j⟫ =
          ⟪jf.g j, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.h j i)⟫ := by
        intro i; rw [real_inner_comm, hSymm_h i j]; dsimp only [jf, mkJetFieldsNd]; rw [mX_sa i]
      simp_rw [hc, ← inner_sum]; rfl
    have h2 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.h i j, jf.xG j i⟫) = ∑ i : Fin n, ⟪jf.g i, jf.hx i⟫ := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hc : ∀ j : Fin n, ⟪jf.h i j, jf.xG j i⟫ =
          ⟪jf.g i, mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous (jf.h i j)⟫ := by
        intro j; rw [real_inner_comm]; dsimp only [jf, mkJetFieldsNd]; rw [mX_sa j]
      simp_rw [hc, ← inner_sum]; rfl
    rw [h1, h2]; ring
  have h02 : (∑ i : Fin n, ∑ j : Fin n, ⟪B0 i j, B2 i j⟫) = ⟪jf.u, jf.hxx⟫ := by
    have hc : ∀ i j : Fin n, ⟪B0 i j, B2 i j⟫ =
        ⟪jf.u, mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous
          (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.h i j))⟫ := by
      intro i j; dsimp only [B0, B2, jf, mkJetFieldsNd]; rw [← mX_sa i, ← mX_sa j, real_inner_comm]
    simp_rw [hc, ← inner_sum]
    have hsum : ∀ i : Fin n, (∑ j : Fin n, mulContLpNd Ω hΩ (frameCoord F j)
        (contDiff_frameCoord F j).continuous
        (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
          (frameJetNd Ω F u.1 (.hess i j)))) =
        mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.hx i) := by
      intro i
      dsimp only [jf, mkJetFieldsNd]
      have hc2 : ∀ j : Fin n, mulContLpNd Ω hΩ (frameCoord F j)
          (contDiff_frameCoord F j).continuous
          (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
            (frameJetNd Ω F u.1 (.hess i j))) =
          mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
          (mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous
            (frameJetNd Ω F u.1 (.hess i j))) :=
        fun j => mulContLpNd_comm hΩ _ _ _
      simp_rw [hc2]
      rw [← map_sum]
    have hsum' : ∀ i : Fin n, (∑ j : Fin n, mulContLpNd Ω hΩ (frameCoord F j)
        (contDiff_frameCoord F j).continuous
        (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.h i j))) =
        mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.hx i) := hsum
    simp_rw [hsum']
    rfl
  have h03 : (∑ i : Fin n, ∑ j : Fin n, ⟪B0 i j, B3 i j⟫) =
      ∑ i : Fin n, ∑ j : Fin n, ⟪jf.h i j, jf.r2H i j⟫ := rfl
  have h04 : (∑ i : Fin n, ∑ j : Fin n, ⟪B0 i j, B4 i j⟫) = ⟪jf.lap, jf.hxx⟫ := by
    have hc : ∀ i j : Fin n, ⟪B0 i j, B4 i j⟫ =
        ⟪jf.lap, mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous
          (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.h i j))⟫ := by
      intro i j; dsimp only [B0, B4, jf, mkJetFieldsNd]; rw [← mX_sa i, ← mX_sa j, real_inner_comm]
    simp_rw [hc, ← inner_sum]
    have hsum : ∀ i : Fin n, (∑ j : Fin n, mulContLpNd Ω hΩ (frameCoord F j)
        (contDiff_frameCoord F j).continuous
        (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
          (frameJetNd Ω F u.1 (.hess i j)))) =
        mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.hx i) := by
      intro i
      dsimp only [jf, mkJetFieldsNd]
      have hc2 : ∀ j : Fin n, mulContLpNd Ω hΩ (frameCoord F j)
          (contDiff_frameCoord F j).continuous
          (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
            (frameJetNd Ω F u.1 (.hess i j))) =
          mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
          (mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous
            (frameJetNd Ω F u.1 (.hess i j))) :=
        fun j => mulContLpNd_comm hΩ _ _ _
      simp_rw [hc2]
      rw [← map_sum]
    have hsum' : ∀ i : Fin n, (∑ j : Fin n, mulContLpNd Ω hΩ (frameCoord F j)
        (contDiff_frameCoord F j).continuous
        (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.h i j))) =
        mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.hx i) := hsum
    simp_rw [hsum']
    rfl
  have h05 : (∑ i : Fin n, ∑ j : Fin n, ⟪B0 i j, B5 i j⟫) = 2 * ∑ i : Fin n, ⟪jf.hx i, jf.hx i⟫ := by
    dsimp only [B0, B5]
    simp_rw [inner_add_right, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.h i j, jf.xHx i j⟫) = ∑ i : Fin n, ⟪jf.hx i, jf.hx i⟫ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hc : ∀ i : Fin n, ⟪jf.h i j, jf.xHx i j⟫ =
          ⟪jf.hx j, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.h j i)⟫ := by
        intro i; rw [real_inner_comm, hSymm_h i j]; dsimp only [jf, mkJetFieldsNd]; rw [mX_sa i]
      simp_rw [hc, ← inner_sum]; rfl
    have h2 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.h i j, jf.xHx j i⟫) = ∑ i : Fin n, ⟪jf.hx i, jf.hx i⟫ := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hc : ∀ j : Fin n, ⟪jf.h i j, jf.xHx j i⟫ =
          ⟪jf.hx i, mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous (jf.h i j)⟫ := by
        intro j; rw [real_inner_comm]; dsimp only [jf, mkJetFieldsNd]; rw [mX_sa j]
      simp_rw [hc, ← inner_sum]; rfl
    rw [h1, h2]; ring
  have h11 : (∑ i : Fin n, ∑ j : Fin n, ⟪B1 i j, B1 i j⟫) =
      2 * (∑ i : Fin n, ⟪jf.r2G i, jf.g i⟫) + 2 * ⟪jf.radG, jf.radG⟫ := by
    dsimp only [B1]
    simp_rw [inner_add_left, inner_add_right, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG i j, jf.xG i j⟫) = ∑ j : Fin n, ⟪jf.r2G j, jf.g j⟫ := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ => sum_inner_mulX hΩ F (jf.g j) (jf.g j))
    have hs2 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG j i, jf.xG j i⟫) = ∑ j : Fin n, ⟪jf.r2G j, jf.g j⟫ := by
      rw [← hs1]; exact Finset.sum_comm
    have hs3 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG i j, jf.xG j i⟫) = ⟪jf.radG, jf.radG⟫ := by
      have hc : ∀ i j : Fin n, ⟪jf.xG i j, jf.xG j i⟫ =
          ⟪mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous (jf.g j),
           mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g i)⟫ := by
        intro i j; dsimp only [jf, mkJetFieldsNd]; rw [mX_sa i, mulContLpNd_comm, ← mX_sa j]
      simp_rw [hc, ← sum_inner, ← inner_sum]; rfl
    have hs4 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG j i, jf.xG i j⟫) = ⟪jf.radG, jf.radG⟫ := by
      rw [← hs3]; exact Finset.sum_comm
    rw [hs1, hs2, hs3, hs4]; ring
  have h12 : (∑ i : Fin n, ∑ j : Fin n, ⟪B1 i j, B2 i j⟫) = 2 * ⟪jf.r2U, jf.radG⟫ := by
    dsimp only [B1, B2]
    simp_rw [inner_add_left, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG i j, jf.xxU i j⟫) = ⟪jf.r2U, jf.radG⟫ := by
      rw [Finset.sum_comm]
      have h' : ∀ j : Fin n, (∑ i : Fin n, ⟪jf.xG i j, jf.xxU i j⟫) =
          ⟪jf.r2U, jf.xG j j⟫ := by
        intro j
        change (∑ i : Fin n,
          ⟪mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g j),
           mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.xU j)⟫) = _
        rw [sum_inner_mulX hΩ F (jf.g j) (jf.xU j)]
        change ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (jf.g j),
          mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous jf.u⟫ = _
        rw [mR2_sa, mulContLpNd_comm, ← mX_sa j, real_inner_comm]; rfl
      simp_rw [h', ← inner_sum]; rfl
    have h2 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG j i, jf.xxU i j⟫) = ⟪jf.r2U, jf.radG⟫ := by
      rw [← h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hSymm_xxU j i]
    rw [h1, h2]; ring
  have h13 : (∑ i : Fin n, ∑ j : Fin n, ⟪B1 i j, B3 i j⟫) = 2 * ∑ i : Fin n, ⟪jf.r2G i, jf.hx i⟫ := by
    dsimp only [B1, B3]
    simp_rw [inner_add_left, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG i j, jf.r2H i j⟫) =
        ∑ i : Fin n, ⟪jf.r2G i, jf.hx i⟫ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hc : ∀ i : Fin n, ⟪jf.xG i j, jf.r2H i j⟫ =
          ⟪jf.r2G j, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.h j i)⟫ := by
        intro i; rw [hSymm_r2H i j]; dsimp only [jf, mkJetFieldsNd]
        rw [mX_sa i, mulContLpNd_comm, mR2_sa]
      simp_rw [hc, ← inner_sum]; rfl
    have h2 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG j i, jf.r2H i j⟫) =
        ∑ i : Fin n, ⟪jf.r2G i, jf.hx i⟫ := by
      rw [← h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hSymm_r2H j i]
    rw [h1, h2]; ring
  have h14 : (∑ i : Fin n, ∑ j : Fin n, ⟪B1 i j, B4 i j⟫) = 2 * ⟪jf.r2Lap, jf.radG⟫ := by
    dsimp only [B1, B4]
    simp_rw [inner_add_left, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG i j, jf.xxLap i j⟫) = ⟪jf.r2Lap, jf.radG⟫ := by
      rw [Finset.sum_comm]
      have h' : ∀ j : Fin n, (∑ i : Fin n, ⟪jf.xG i j, jf.xxLap i j⟫) =
          ⟪jf.r2Lap, jf.xG j j⟫ := by
        intro j
        change (∑ i : Fin n,
          ⟪mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g j),
           mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.xLap j)⟫) = _
        rw [sum_inner_mulX hΩ F (jf.g j) (jf.xLap j)]
        change ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (jf.g j),
          mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous jf.lap⟫ = _
        rw [mR2_sa, mulContLpNd_comm, ← mX_sa j, real_inner_comm]; rfl
      simp_rw [h', ← inner_sum]; rfl
    have h2 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG j i, jf.xxLap i j⟫) = ⟪jf.r2Lap, jf.radG⟫ := by
      rw [← h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hSymm_xxLap j i]
    rw [h1, h2]; ring
  have h15 : (∑ i : Fin n, ∑ j : Fin n, ⟪B1 i j, B5 i j⟫) =
      2 * (∑ i : Fin n, ⟪jf.r2G i, jf.hx i⟫) + 2 * ⟪jf.radG, jf.hxx⟫ := by
    dsimp only [B1, B5]
    simp_rw [inner_add_left, inner_add_right, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG i j, jf.xHx i j⟫) = ∑ j : Fin n, ⟪jf.r2G j, jf.hx j⟫ := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ => sum_inner_mulX hΩ F (jf.g j) (jf.hx j))
    have hs2 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG j i, jf.xHx j i⟫) = ∑ j : Fin n, ⟪jf.r2G j, jf.hx j⟫ := by
      rw [← hs1]; exact Finset.sum_comm
    have hs3 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG i j, jf.xHx j i⟫) = ⟪jf.radG, jf.hxx⟫ := by
      have hc : ∀ i j : Fin n, ⟪jf.xG i j, jf.xHx j i⟫ =
          ⟪mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous (jf.g j),
           mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.hx i)⟫ := by
        intro i j; dsimp only [jf, mkJetFieldsNd]; rw [mX_sa i, mulContLpNd_comm, ← mX_sa j]
      simp_rw [hc, ← sum_inner, ← inner_sum]; rfl
    have hs4 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xG j i, jf.xHx i j⟫) = ⟪jf.radG, jf.hxx⟫ := by
      rw [← hs3]; exact Finset.sum_comm
    rw [hs1, hs2, hs3, hs4]; ring
  have h22 : (∑ i : Fin n, ∑ j : Fin n, ⟪B2 i j, B2 i j⟫) = ⟪jf.r2U, jf.r2U⟫ := by
    dsimp only [B2]
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin n, (∑ i : Fin n, ⟪jf.xxU i j, jf.xxU i j⟫) =
        ⟪mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous jf.r2U,
         mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous jf.u⟫ := by
      intro j
      change (∑ i : Fin n,
        ⟪mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.xU j),
         mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.xU j)⟫) = _
      rw [sum_inner_mulX hΩ F (jf.xU j) (jf.xU j)]
      dsimp only [jf, mkJetFieldsNd]
      rw [mulContLpNd_comm]
    simp_rw [h1]
    rw [sum_inner_mulX hΩ F jf.r2U jf.u, mR2_sa]; rfl
  have h23 : (∑ i : Fin n, ∑ j : Fin n, ⟪B2 i j, B3 i j⟫) = ⟪jf.r2U, jf.hxx⟫ := by
    rw [Finset.sum_comm]
    have hc : ∀ j i : Fin n, ⟪B2 i j, B3 i j⟫ =
        ⟪jf.r2U, mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous
          (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.h j i))⟫ := by
      intro j i; dsimp only [B2, B3]; rw [hSymm_r2H i j]; dsimp only [jf, mkJetFieldsNd]
      rw [mX_sa i, mulContLpNd_comm, mX_sa j, mulContLpNd_comm, mR2_sa]
    simp_rw [hc, ← inner_sum]
    have hsum_hx : ∀ j : Fin n,
        (∑ i : Fin n, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.h j i)) =
          jf.hx j := fun j => rfl
    have hsum_j : ∀ j : Fin n,
        (∑ i : Fin n, mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous
          (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.h j i))) =
          mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous (jf.hx j) := by
      intro j; rw [← map_sum, hsum_hx j]
    simp_rw [hsum_j]
    rfl
  have h24 : (∑ i : Fin n, ∑ j : Fin n, ⟪B2 i j, B4 i j⟫) = ⟪jf.r2U, jf.r2Lap⟫ := by
    dsimp only [B2, B4]
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin n, (∑ i : Fin n, ⟪jf.xxU i j, jf.xxLap i j⟫) =
        ⟪mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous jf.r2U,
         mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous jf.lap⟫ := by
      intro j
      change (∑ i : Fin n,
        ⟪mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.xU j),
         mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.xLap j)⟫) = _
      rw [sum_inner_mulX hΩ F (jf.xU j) (jf.xLap j)]
      dsimp only [jf, mkJetFieldsNd]
      rw [mulContLpNd_comm]
    simp_rw [h1]
    rw [sum_inner_mulX hΩ F jf.r2U jf.lap, mR2_sa]; rfl
  have h25 : (∑ i : Fin n, ∑ j : Fin n, ⟪B2 i j, B5 i j⟫) = 2 * ⟪jf.r2U, jf.hxx⟫ := by
    dsimp only [B2, B5]
    simp_rw [inner_add_right, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xxU i j, jf.xHx i j⟫) = ⟪jf.r2U, jf.hxx⟫ := by
      rw [Finset.sum_comm]
      have h' : ∀ j : Fin n, (∑ i : Fin n, ⟪jf.xxU i j, jf.xHx i j⟫) =
          ⟪jf.r2U, mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous (jf.hx j)⟫ := by
        intro j
        change (∑ i : Fin n,
          ⟪mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.xU j),
           mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.hx j)⟫) = _
        rw [sum_inner_mulX hΩ F (jf.xU j) (jf.hx j)]
        dsimp only [jf, mkJetFieldsNd]
        rw [mulContLpNd_comm, mX_sa j]
      simp_rw [h', ← inner_sum]; rfl
    have h2 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xxU i j, jf.xHx j i⟫) = ⟪jf.r2U, jf.hxx⟫ := by
      rw [← h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hSymm_xxU j i]
    rw [h1, h2]; ring
  have h33 : (∑ i : Fin n, ∑ j : Fin n, ⟪B3 i j, B3 i j⟫) =
      ∑ i : Fin n, ∑ j : Fin n, ⟪jf.r2H i j, jf.r2H i j⟫ := rfl
  have h34 : (∑ i : Fin n, ∑ j : Fin n, ⟪B3 i j, B4 i j⟫) = ⟪jf.r2Lap, jf.hxx⟫ := by
    rw [Finset.sum_comm]
    have hc : ∀ j i : Fin n, ⟪B3 i j, B4 i j⟫ =
        ⟪jf.r2Lap, mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous
          (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.h j i))⟫ := by
      intro j i; dsimp only [B3, B4]; rw [hSymm_r2H i j]; dsimp only [jf, mkJetFieldsNd]
      rw [real_inner_comm, mX_sa i, mulContLpNd_comm, mX_sa j, mulContLpNd_comm, mR2_sa]
    simp_rw [hc, ← inner_sum]
    have hsum_hx : ∀ j : Fin n,
        (∑ i : Fin n, mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.h j i)) =
          jf.hx j := fun j => rfl
    have hsum_j : ∀ j : Fin n,
        (∑ i : Fin n, mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous
          (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.h j i))) =
          mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous (jf.hx j) := by
      intro j; rw [← map_sum, hsum_hx j]
    simp_rw [hsum_j]
    rfl
  have h35 : (∑ i : Fin n, ∑ j : Fin n, ⟪B3 i j, B5 i j⟫) =
      2 * ∑ i : Fin n, ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (jf.hx i), jf.hx i⟫ := by
    dsimp only [B3, B5]
    simp_rw [inner_add_right, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.r2H i j, jf.xHx i j⟫) =
        ∑ j : Fin n, ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (jf.hx j), jf.hx j⟫ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hc : ∀ i : Fin n, ⟪jf.r2H i j, jf.xHx i j⟫ =
          ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous
            (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.h j i)),
           jf.hx j⟫ := by
        intro i; rw [hSymm_r2H i j]; dsimp only [jf, mkJetFieldsNd]
        rw [mR2_sa, mulContLpNd_comm, ← mX_sa i, ← mR2_sa]
      simp_rw [hc, ← sum_inner]
      rw [← map_sum]; rfl
    have h2 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.r2H i j, jf.xHx j i⟫) =
        ∑ j : Fin n, ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (jf.hx j), jf.hx j⟫ := by
      rw [← h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hSymm_r2H j i]
    rw [h1, h2]; ring
  have h44 : (∑ i : Fin n, ∑ j : Fin n, ⟪B4 i j, B4 i j⟫) = ⟪jf.r2Lap, jf.r2Lap⟫ := by
    dsimp only [B4]
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin n, (∑ i : Fin n, ⟪jf.xxLap i j, jf.xxLap i j⟫) =
        ⟪mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous jf.r2Lap,
         mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous jf.lap⟫ := by
      intro j
      change (∑ i : Fin n,
        ⟪mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.xLap j),
         mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.xLap j)⟫) = _
      rw [sum_inner_mulX hΩ F (jf.xLap j) (jf.xLap j)]
      dsimp only [jf, mkJetFieldsNd]
      rw [mulContLpNd_comm]
    simp_rw [h1]
    rw [sum_inner_mulX hΩ F jf.r2Lap jf.lap, mR2_sa]; rfl
  have h45 : (∑ i : Fin n, ∑ j : Fin n, ⟪B4 i j, B5 i j⟫) = 2 * ⟪jf.r2Lap, jf.hxx⟫ := by
    dsimp only [B4, B5]
    simp_rw [inner_add_right, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xxLap i j, jf.xHx i j⟫) = ⟪jf.r2Lap, jf.hxx⟫ := by
      rw [Finset.sum_comm]
      have h' : ∀ j : Fin n, (∑ i : Fin n, ⟪jf.xxLap i j, jf.xHx i j⟫) =
          ⟪jf.r2Lap, mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous (jf.hx j)⟫ := by
        intro j
        change (∑ i : Fin n,
          ⟪mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.xLap j),
           mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.hx j)⟫) = _
        rw [sum_inner_mulX hΩ F (jf.xLap j) (jf.hx j)]
        change ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous
          (mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous jf.lap), _⟫ = _
        rw [mulContLpNd_comm, mX_sa j]; rfl
      simp_rw [h', ← inner_sum]; rfl
    have h2 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xxLap i j, jf.xHx j i⟫) = ⟪jf.r2Lap, jf.hxx⟫ := by
      rw [← h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hSymm_xxLap j i]
    rw [h1, h2]; ring
  have h55 : (∑ i : Fin n, ∑ j : Fin n, ⟪B5 i j, B5 i j⟫) =
      2 * (∑ i : Fin n, ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (jf.hx i), jf.hx i⟫) +
      2 * ⟪jf.hxx, jf.hxx⟫ := by
    dsimp only [B5]
    simp_rw [inner_add_left, inner_add_right, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xHx i j, jf.xHx i j⟫) =
        ∑ j : Fin n, ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (jf.hx j), jf.hx j⟫ := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ => sum_inner_mulX hΩ F (jf.hx j) (jf.hx j))
    have hs2 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xHx j i, jf.xHx j i⟫) =
        ∑ j : Fin n, ⟪mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (jf.hx j), jf.hx j⟫ := by
      rw [← hs1]; exact Finset.sum_comm
    have hs3 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xHx i j, jf.xHx j i⟫) = ⟪jf.hxx, jf.hxx⟫ := by
      have hc : ∀ i j : Fin n, ⟪jf.xHx i j, jf.xHx j i⟫ =
          ⟪mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous (jf.hx j),
           mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.hx i)⟫ := by
        intro i j; dsimp only [jf, mkJetFieldsNd]; rw [mX_sa i, mulContLpNd_comm, ← mX_sa j]
      simp_rw [hc, ← sum_inner, ← inner_sum]; rfl
    have hs4 : (∑ i : Fin n, ∑ j : Fin n, ⟪jf.xHx j i, jf.xHx i j⟫) = ⟪jf.hxx, jf.hxx⟫ := by
      rw [← hs3]; exact Finset.sum_comm
    rw [hs1, hs2, hs3, hs4]; ring
  have hFrob : (∑ i : Fin n, ∑ j : Fin n, ⟪M i j, M i j⟫) =
      c.e0 ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ⟪B0 i j, B0 i j⟫) +
      c.e1 ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ⟪B1 i j, B1 i j⟫) +
      c.e2 ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ⟪B2 i j, B2 i j⟫) +
      c.e3 ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ⟪B3 i j, B3 i j⟫) +
      c.e4 ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ⟪B4 i j, B4 i j⟫) +
      c.e5 ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ⟪B5 i j, B5 i j⟫) +
      2 * (c.e0 * c.e1 * (∑ i : Fin n, ∑ j : Fin n, ⟪B0 i j, B1 i j⟫) +
        c.e0 * c.e2 * (∑ i : Fin n, ∑ j : Fin n, ⟪B0 i j, B2 i j⟫) +
        c.e0 * c.e3 * (∑ i : Fin n, ∑ j : Fin n, ⟪B0 i j, B3 i j⟫) +
        c.e0 * c.e4 * (∑ i : Fin n, ∑ j : Fin n, ⟪B0 i j, B4 i j⟫) +
        c.e0 * c.e5 * (∑ i : Fin n, ∑ j : Fin n, ⟪B0 i j, B5 i j⟫) +
        c.e1 * c.e2 * (∑ i : Fin n, ∑ j : Fin n, ⟪B1 i j, B2 i j⟫) +
        c.e1 * c.e3 * (∑ i : Fin n, ∑ j : Fin n, ⟪B1 i j, B3 i j⟫) +
        c.e1 * c.e4 * (∑ i : Fin n, ∑ j : Fin n, ⟪B1 i j, B4 i j⟫) +
        c.e1 * c.e5 * (∑ i : Fin n, ∑ j : Fin n, ⟪B1 i j, B5 i j⟫) +
        c.e2 * c.e3 * (∑ i : Fin n, ∑ j : Fin n, ⟪B2 i j, B3 i j⟫) +
        c.e2 * c.e4 * (∑ i : Fin n, ∑ j : Fin n, ⟪B2 i j, B4 i j⟫) +
        c.e2 * c.e5 * (∑ i : Fin n, ∑ j : Fin n, ⟪B2 i j, B5 i j⟫) +
        c.e3 * c.e4 * (∑ i : Fin n, ∑ j : Fin n, ⟪B3 i j, B4 i j⟫) +
        c.e3 * c.e5 * (∑ i : Fin n, ∑ j : Fin n, ⟪B3 i j, B5 i j⟫) +
        c.e4 * c.e5 * (∑ i : Fin n, ∑ j : Fin n, ⟪B4 i j, B5 i j⟫)) := by
    simp only [M, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hSym : ∀ P Q : Fin n → Fin n → Lp ℝ 2 (volume.restrict Ω),
        (∑ i : Fin n, ∑ j : Fin n, ⟪P i j, Q i j⟫) = ∑ i : Fin n, ∑ j : Fin n, ⟪Q i j, P i j⟫ :=
      fun P Q => Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => real_inner_comm _ _))
    rw [hSym B1 B0, hSym B2 B0, hSym B3 B0, hSym B4 B0, hSym B5 B0,
      hSym B2 B1, hSym B3 B1, hSym B4 B1, hSym B5 B1,
      hSym B3 B2, hSym B4 B2, hSym B5 B2,
      hSym B4 B3, hSym B5 B3, hSym B5 B4]
    ring
  have hTrSq : ⟪∑ i : Fin n, M i i, ∑ i : Fin n, M i i⟫ =
      c.e0 ^ 2 * ⟪jf.lap, jf.lap⟫ +
      (2 * c.e1) ^ 2 * ⟪jf.radG, jf.radG⟫ +
      c.e2 ^ 2 * ⟪jf.r2U, jf.r2U⟫ +
      (c.e3 + c.e4) ^ 2 * ⟪jf.r2Lap, jf.r2Lap⟫ +
      (2 * c.e5) ^ 2 * ⟪jf.hxx, jf.hxx⟫ +
      2 * (c.e0 * (2 * c.e1) * ⟪jf.lap, jf.radG⟫ +
        c.e0 * c.e2 * ⟪jf.r2U, jf.lap⟫ +
        c.e0 * (c.e3 + c.e4) * ⟪jf.lap, jf.r2Lap⟫ +
        c.e0 * (2 * c.e5) * ⟪jf.lap, jf.hxx⟫ +
        (2 * c.e1) * c.e2 * ⟪jf.r2U, jf.radG⟫ +
        (2 * c.e1) * (c.e3 + c.e4) * ⟪jf.r2Lap, jf.radG⟫ +
        (2 * c.e1) * (2 * c.e5) * ⟪jf.radG, jf.hxx⟫ +
        c.e2 * (c.e3 + c.e4) * ⟪jf.r2U, jf.r2Lap⟫ +
        c.e2 * (2 * c.e5) * ⟪jf.r2U, jf.hxx⟫ +
        (c.e3 + c.e4) * (2 * c.e5) * ⟪jf.r2Lap, jf.hxx⟫) := by
    rw [hT]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have h_lap_r2U : ⟪jf.lap, jf.r2U⟫ = ⟪jf.r2U, jf.lap⟫ := real_inner_comm _ _
    have h_radG_lap : ⟪jf.radG, jf.lap⟫ = ⟪jf.lap, jf.radG⟫ := real_inner_comm _ _
    have h_r2Lap_lap : ⟪jf.r2Lap, jf.lap⟫ = ⟪jf.lap, jf.r2Lap⟫ := real_inner_comm _ _
    have h_hxx_lap : ⟪jf.hxx, jf.lap⟫ = ⟪jf.lap, jf.hxx⟫ := real_inner_comm _ _
    have h_radG_r2U : ⟪jf.radG, jf.r2U⟫ = ⟪jf.r2U, jf.radG⟫ := real_inner_comm _ _
    have h_radG_r2Lap : ⟪jf.radG, jf.r2Lap⟫ = ⟪jf.r2Lap, jf.radG⟫ := real_inner_comm _ _
    have h_hxx_radG : ⟪jf.hxx, jf.radG⟫ = ⟪jf.radG, jf.hxx⟫ := real_inner_comm _ _
    have h_r2Lap_r2U : ⟪jf.r2Lap, jf.r2U⟫ = ⟪jf.r2U, jf.r2Lap⟫ := real_inner_comm _ _
    have h_hxx_r2U : ⟪jf.hxx, jf.r2U⟫ = ⟪jf.r2U, jf.hxx⟫ := real_inner_comm _ _
    have h_hxx_r2Lap : ⟪jf.hxx, jf.r2Lap⟫ = ⟪jf.r2Lap, jf.hxx⟫ := real_inner_comm _ _
    rw [h_lap_r2U, h_radG_lap, h_r2Lap_lap, h_hxx_lap, h_radG_r2U, h_radG_r2Lap,
      h_hxx_radG, h_r2Lap_r2U, h_hxx_r2U, h_hxx_r2Lap]
    ring
  have h00 : (∑ i : Fin n, ∑ j : Fin n, ⟪B0 i j, B0 i j⟫) =
      ∑ i : Fin n, ∑ j : Fin n, ⟪jf.h i j, jf.h i j⟫ := rfl
  have hQuad : quadEval6 (realMoments31OfJet Ω hΩ F u.1) (gramBlockNT (n : Int)) c =
      (n : ℝ) * (∑ i : Fin n, ∑ j : Fin n, ⟪M i j, M i j⟫) -
        ⟪∑ i : Fin n, M i i, ∑ i : Fin n, M i i⟫ := by
    rw [hFrob, hTrSq, h00, h01, h02, h03, h04, h05, h11, h12, h13, h14, h15,
      h22, h23, h24, h25, h33, h34, h35, h44, h45, h55]
    dsimp only [quadEval6, Vec6.get, gramBlockNT, realMoments31OfJet, jf]
    simp only [Fin.sum_univ_six, evalForm31]
    push_cast
    ring
  linarith [hle, hQuad]


/-! ### Part 4: The 20 $O(n)$-invariant kinematic identities on `H2ZeroNd n Ω` -/

theorem frameDerivNd_add {n : ℕ} (F : FrameNd n) (i : Fin n) {f g : Eucl n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : Eucl n) :
    frameDerivNd F i (fun p => f p + g p) z = frameDerivNd F i f z + frameDerivNd F i g z := by
  dsimp only [frameDerivNd]
  rw [congrFun (partialDerivNd_add i hf hg) z]
  ring

theorem frameDerivNd_sub {n : ℕ} (F : FrameNd n) (i : Fin n) {f g : Eucl n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : Eucl n) :
    frameDerivNd F i (fun p => f p - g p) z = frameDerivNd F i f z - frameDerivNd F i g z := by
  dsimp only [frameDerivNd]
  have h1 : (fun p => f p - g p) = fun p => f p + (-1 : ℝ) * g p := by funext p; ring
  rw [h1, congrFun (partialDerivNd_add i hf (hg.const_mul (-1))) z,
    congrFun (partialDerivNd_const_mul i (-1) hg) z]
  ring

theorem frameDerivNd_const_mul {n : ℕ} (F : FrameNd n) (i : Fin n) (c : ℝ) {f : Eucl n → ℝ}
    (hf : Differentiable ℝ f) (z : Eucl n) :
    frameDerivNd F i (fun p => c * f p) z = c * frameDerivNd F i f z := by
  dsimp only [frameDerivNd]
  rw [congrFun (partialDerivNd_const_mul i c hf) z]
  ring

theorem frameDerivNd_sum {n : ℕ} {ι : Type*} [Fintype ι] (F : FrameNd n) (i : Fin n)
    (f : ι → Eucl n → ℝ) (hf : ∀ j, Differentiable ℝ (f j)) (z : Eucl n) :
    frameDerivNd F i (fun p => ∑ j : ι, f j p) z = ∑ j : ι, frameDerivNd F i (f j) z := by
  dsimp only [frameDerivNd, partialDerivNd]
  have hsum : (fun p => ∑ j : ι, f j p) = ∑ j : ι, f j := by funext p; simp
  rw [hsum, fderiv_sum (fun j _ => hf j z), ContinuousLinearMap.sum_apply, Finset.mul_sum]

theorem frameDerivNd_pow_two {n : ℕ} (F : FrameNd n) (i : Fin n) {f : Eucl n → ℝ}
    (hf : Differentiable ℝ f) (z : Eucl n) :
    frameDerivNd F i (fun p => (f p) ^ 2) z = 2 * f z * frameDerivNd F i f z := by
  have hsq : (fun p => (f p) ^ 2) = fun p => f p * f p := by funext p; ring
  rw [hsq, frameDerivNd_mul F i hf hf z]
  ring

theorem hasCompactSupport_frameDerivNd {n : ℕ} (F : FrameNd n) (i : Fin n) {f : Eucl n → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (frameDerivNd F i f) := by
  change HasCompactSupport (fun z => F.scale⁻¹ * partialDerivNd i f z)
  exact (hasCompactSupport_partialDerivNd i hf).mul_left

theorem tsupport_frameDerivNd_subset {n : ℕ} (F : FrameNd n) (i : Fin n) (f : Eucl n → ℝ) :
    tsupport (frameDerivNd F i f) ⊆ tsupport f := by
  have h1 : tsupport (fun z => F.scale⁻¹ * partialDerivNd i f z) ⊆
      tsupport (partialDerivNd i f) := tsupport_mul_right_subset_nd (fun _ => F.scale⁻¹) _
  exact h1.trans (tsupport_partialDerivNd_subset i f)

theorem hasCompactSupport_sum_nd {n : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → Eucl n → ℝ) (hf : ∀ j, HasCompactSupport (f j)) :
    HasCompactSupport (fun z => ∑ j : ι, f j z) := by
  classical
  have hsub : (Function.support fun z => ∑ j : ι, f j z) ⊆ ⋃ j : ι, tsupport (f j) := by
    intro z hz
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have h0 : ∀ j : ι, f j z = 0 := fun j =>
      Function.notMem_support.mp (fun h => hnot j (subset_tsupport _ h))
    exact hz (Finset.sum_eq_zero (fun j _ => h0 j))
  exact HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion (fun j => (hf j).isCompact)) hsub

theorem tsupport_sum_subset_nd {n : ℕ} {Ω : Set (Eucl n)} {ι : Type*} [Fintype ι]
    (f : ι → Eucl n → ℝ) (hsub : ∀ j, tsupport (f j) ⊆ Ω) :
    tsupport (fun z => ∑ j : ι, f j z) ⊆ Ω := by
  have hsupp : (Function.support fun z => ∑ j : ι, f j z) ⊆ ⋃ j : ι, tsupport (f j) := by
    intro z hz
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have h0 : ∀ j : ι, f j z = 0 := fun j =>
      Function.notMem_support.mp (fun h => hnot j (subset_tsupport _ h))
    exact hz (Finset.sum_eq_zero (fun j _ => h0 j))
  have hcl : IsClosed (⋃ j : ι, tsupport (f j)) :=
    isClosed_iUnion_of_finite (fun j => isClosed_tsupport (f j))
  exact (closure_minimal hsupp hcl).trans (Set.iUnion_subset hsub)

theorem setIntegral_frameDiv_eq_zero {n : ℕ} (F : FrameNd n) {Ω : Set (Eucl n)}
    (W : Fin n → Eucl n → ℝ)
    (hSmooth : ∀ i, ContDiff ℝ smoothOrder (W i))
    (hComp : ∀ i, HasCompactSupport (W i))
    (hSub : ∀ i, tsupport (W i) ⊆ Ω) :
    (∫ z in Ω, ∑ i : Fin n, frameDerivNd F i (W i) z) = 0 := by
  have hint : ∀ i : Fin n, Integrable (frameDerivNd F i (W i)) (volume.restrict Ω) := fun i =>
    ((contDiff_frameDerivNd F i (hSmooth i)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_frameDerivNd F i (hComp i))).restrict
  rw [integral_finsetSum _ (fun i _ => hint i)]
  exact Finset.sum_eq_zero (fun i _ =>
    setIntegral_frameDerivNd_eq_zero F i (hSmooth i) (hComp i) (hSub i))

/-! ### Continuity of `realMoments31OfJet` and smooth-function moment evaluation -/

theorem continuous_frameJetNd_apply {n : ℕ} (Ω : Set (Eucl n)) (F : FrameNd n)
    (β : DerivOrderNd n) :
    Continuous (fun f : JetL2Nd n Ω => frameJetNd Ω F f β) := by
  cases β with
  | u => exact continuous_ofLp_apply_nd Ω .u
  | grad i => exact (continuous_const_smul F.scale⁻¹).comp (continuous_ofLp_apply_nd Ω (.grad i))
  | hess i j =>
    exact (continuous_const_smul (F.scale⁻¹ ^ 2)).comp (continuous_ofLp_apply_nd Ω (.hess i j))

theorem continuous_evalForm31_realMoments31OfJet {n : ℕ} (Ω : Set (Eucl n))
    (hΩ : Bornology.IsBounded Ω) (F : FrameNd n) (aff : AffineForm31) :
    Continuous (fun f : JetL2Nd n Ω => evalForm31 (realMoments31OfJet Ω hΩ F f) aff) := by
  have hU : Continuous (fun f : JetL2Nd n Ω => (mkJetFieldsNd Ω hΩ F f).u) :=
    continuous_frameJetNd_apply Ω F .u
  have hG : ∀ i : Fin n, Continuous (fun f : JetL2Nd n Ω => (mkJetFieldsNd Ω hΩ F f).g i) :=
    fun i => continuous_frameJetNd_apply Ω F (.grad i)
  have hH : ∀ i j : Fin n, Continuous (fun f : JetL2Nd n Ω => (mkJetFieldsNd Ω hΩ F f).h i j) :=
    fun i j => continuous_frameJetNd_apply Ω F (.hess i j)
  have hLap : Continuous (fun f : JetL2Nd n Ω => (mkJetFieldsNd Ω hΩ F f).lap) :=
    continuous_finsetSum Finset.univ (fun i _ => hH i i)
  have hX (i : Fin n) {g : JetL2Nd n Ω → Lp ℝ 2 (volume.restrict Ω)} (hg : Continuous g) :
      Continuous (fun f : JetL2Nd n Ω =>
        mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (g f)) :=
    (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous).continuous.comp hg
  have hR2 {g : JetL2Nd n Ω → Lp ℝ 2 (volume.restrict Ω)} (hg : Continuous g) :
      Continuous (fun f : JetL2Nd n Ω =>
        mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (g f)) :=
    (mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous).continuous.comp hg
  have hR2U : Continuous (fun f : JetL2Nd n Ω => (mkJetFieldsNd Ω hΩ F f).r2U) := hR2 hU
  have hR2G : ∀ i : Fin n, Continuous (fun f : JetL2Nd n Ω => (mkJetFieldsNd Ω hΩ F f).r2G i) :=
    fun i => hR2 (hG i)
  have hR2H : ∀ i j : Fin n, Continuous (fun f : JetL2Nd n Ω => (mkJetFieldsNd Ω hΩ F f).r2H i j) :=
    fun i j => hR2 (hH i j)
  have hR2Lap : Continuous (fun f : JetL2Nd n Ω => (mkJetFieldsNd Ω hΩ F f).r2Lap) := hR2 hLap
  have hRadG : Continuous (fun f : JetL2Nd n Ω => (mkJetFieldsNd Ω hΩ F f).radG) :=
    continuous_finsetSum Finset.univ (fun i _ => hX i (hG i))
  have hXRadG : ∀ i : Fin n, Continuous (fun f : JetL2Nd n Ω => (mkJetFieldsNd Ω hΩ F f).xRadG i) :=
    fun i => hX i hRadG
  have hHx : ∀ i : Fin n, Continuous (fun f : JetL2Nd n Ω => (mkJetFieldsNd Ω hΩ F f).hx i) :=
    fun i => continuous_finsetSum Finset.univ (fun j _ => hX j (hH i j))
  have hHxx : Continuous (fun f : JetL2Nd n Ω => (mkJetFieldsNd Ω hΩ F f).hxx) :=
    continuous_finsetSum Finset.univ (fun i _ => hX i (hHx i))
  have hIn {a b : JetL2Nd n Ω → Lp ℝ 2 (volume.restrict Ω)}
      (ha : Continuous a) (hb : Continuous b) :
      Continuous (fun f : JetL2Nd n Ω => ⟪a f, b f⟫) :=
    continuous_inner.comp (ha.prodMk hb)
  have hSumIn {ι : Type} [Fintype ι] {a b : ι → JetL2Nd n Ω → Lp ℝ 2 (volume.restrict Ω)}
      (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i)) :
      Continuous (fun f : JetL2Nd n Ω => ∑ i : ι, ⟪a i f, b i f⟫) :=
    continuous_finsetSum Finset.univ (fun i _ => hIn (ha i) (hb i))
  have hSumIn2 {a b : Fin n → Fin n → JetL2Nd n Ω → Lp ℝ 2 (volume.restrict Ω)}
      (ha : ∀ i j, Continuous (a i j)) (hb : ∀ i j, Continuous (b i j)) :
      Continuous (fun f : JetL2Nd n Ω => ∑ i : Fin n, ∑ j : Fin n, ⟪a i j f, b i j f⟫) :=
    continuous_finsetSum Finset.univ (fun i _ => hSumIn (ha i) (hb i))
  unfold evalForm31 realMoments31OfJet
  dsimp only
  repeat apply Continuous.add
  · exact continuous_const
  · exact continuous_const.mul (hIn hU hU)
  · exact continuous_const.mul (hIn hR2U hU)
  · exact continuous_const.mul (hIn hR2U hR2U)
  · exact continuous_const.mul (hIn hU hRadG)
  · exact continuous_const.mul (hIn hR2U hRadG)
  · exact continuous_const.mul (hIn hU hLap)
  · exact continuous_const.mul (hIn hR2U hLap)
  · exact continuous_const.mul (hIn hU hHxx)
  · exact continuous_const.mul (hIn hR2U hR2Lap)
  · exact continuous_const.mul (hIn hR2U hHxx)
  · exact continuous_const.mul (hSumIn hG hG)
  · exact continuous_const.mul (hSumIn hR2G hG)
  · exact continuous_const.mul (hIn hRadG hRadG)
  · exact continuous_const.mul (hSumIn hR2G hR2G)
  · exact continuous_const.mul (hSumIn hR2G hXRadG)
  · exact continuous_const.mul (hIn hLap hRadG)
  · exact continuous_const.mul (hSumIn hG hHx)
  · exact continuous_const.mul (hIn hR2Lap hRadG)
  · exact continuous_const.mul (hSumIn hR2G hHx)
  · exact continuous_const.mul (hIn hRadG hHxx)
  · exact continuous_const.mul (hIn hLap hLap)
  · exact continuous_const.mul (hSumIn2 hH hH)
  · exact continuous_const.mul (hIn hLap hR2Lap)
  · exact continuous_const.mul (hSumIn2 hH hR2H)
  · exact continuous_const.mul (hIn hLap hHxx)
  · exact continuous_const.mul (hSumIn hHx hHx)
  · exact continuous_const.mul (hIn hR2Lap hR2Lap)
  · exact continuous_const.mul (hSumIn2 hR2H hR2H)
  · exact continuous_const.mul (hIn hR2Lap hHxx)
  · exact continuous_const.mul (hSumIn (fun i => hR2 (hHx i)) hHx)
  · exact continuous_const.mul (hIn hHxx hHxx)

private theorem inner_eq_setIntegral_of_ae {n : ℕ} {Ω : Set (Eucl n)}
    {a b : Lp ℝ 2 (volume.restrict Ω)} {a0 b0 : Eucl n → ℝ}
    (ha : (a : Eucl n → ℝ) =ᵐ[volume.restrict Ω] a0)
    (hb : (b : Eucl n → ℝ) =ᵐ[volume.restrict Ω] b0) :
    ⟪a, b⟫ = ∫ z in Ω, a0 z * b0 z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha, hb] with z hza hzb
  simp only [RCLike.inner_apply, conj_trivial, hza, hzb, mul_comm]

private theorem sum_inner_eq_setIntegral_of_ae {n : ℕ} {Ω : Set (Eucl n)} {ι : Type*} [Fintype ι]
    {a b : ι → Lp ℝ 2 (volume.restrict Ω)} {a0 b0 : ι → Eucl n → ℝ}
    (ha : ∀ i, (a i : Eucl n → ℝ) =ᵐ[volume.restrict Ω] a0 i)
    (hb : ∀ i, (b i : Eucl n → ℝ) =ᵐ[volume.restrict Ω] b0 i) :
    (∑ i : ι, ⟪a i, b i⟫) = ∫ z in Ω, ∑ i : ι, a0 i z * b0 i z := by
  have hint : ∀ i : ι, Integrable (fun z => (b i : Eucl n → ℝ) z * (a i : Eucl n → ℝ) z)
      (volume.restrict Ω) := fun i => (Lp.memLp (b i)).integrable_mul (Lp.memLp (a i))
  simp_rw [L2.inner_def, RCLike.inner_apply, conj_trivial]
  rw [← integral_finsetSum _ (fun i _ => hint i)]
  apply integral_congr_ae
  have haAll := ae_all_iff.mpr ha
  have hbAll := ae_all_iff.mpr hb
  filter_upwards [haAll, hbAll] with z hza hzb
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hza i, hzb i, mul_comm]

private theorem sum2_inner_eq_setIntegral_of_ae {n : ℕ} {Ω : Set (Eucl n)}
    {a b : Fin n → Fin n → Lp ℝ 2 (volume.restrict Ω)} {a0 b0 : Fin n → Fin n → Eucl n → ℝ}
    (ha : ∀ i j, (a i j : Eucl n → ℝ) =ᵐ[volume.restrict Ω] a0 i j)
    (hb : ∀ i j, (b i j : Eucl n → ℝ) =ᵐ[volume.restrict Ω] b0 i j) :
    (∑ i : Fin n, ∑ j : Fin n, ⟪a i j, b i j⟫) =
      ∫ z in Ω, ∑ i : Fin n, ∑ j : Fin n, a0 i j z * b0 i j z := by
  have hint : ∀ i j : Fin n, Integrable (fun z => (b i j : Eucl n → ℝ) z * (a i j : Eucl n → ℝ) z)
      (volume.restrict Ω) := fun i j => (Lp.memLp (b i j)).integrable_mul (Lp.memLp (a i j))
  simp_rw [L2.inner_def, RCLike.inner_apply, conj_trivial]
  simp_rw [← integral_finsetSum _ (fun j _ => hint _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  apply integral_congr_ae
  have haAll := ae_all_iff.mpr (fun i => ae_all_iff.mpr (ha i))
  have hbAll := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hb i))
  filter_upwards [haAll, hbAll] with z hza hzb
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hza i j, hzb i j, mul_comm]

private theorem realMoments31OfJet_smooth_ae {n : ℕ} {Ω : Set (Eucl n)}
    (hΩ : Bornology.IsBounded Ω) (F : FrameNd n) (φ : SmoothCompactSupportNd n Ω) :
    let jf := mkJetFieldsNd Ω hΩ F (smoothJetLpNd n Ω φ)
    let u0 := φ.toFun
    let g0 := fun i => frameDerivNd F i φ.toFun
    let h0 := fun i j => frameDerivNd F i (frameDerivNd F j φ.toFun)
    let lap0 := fun z => ∑ i : Fin n, h0 i i z
    let radG0 := fun z => ∑ i : Fin n, frameCoord F i z * g0 i z
    let hx0 := fun i z => ∑ j : Fin n, frameCoord F j z * h0 i j z
    let hxx0 := fun z => ∑ i : Fin n, frameCoord F i z * hx0 i z
    ((jf.u : Eucl n → ℝ) =ᵐ[volume.restrict Ω] u0) ∧
    (∀ i, (jf.g i : Eucl n → ℝ) =ᵐ[volume.restrict Ω] g0 i) ∧
    (∀ i j, (jf.h i j : Eucl n → ℝ) =ᵐ[volume.restrict Ω] h0 i j) ∧
    ((jf.lap : Eucl n → ℝ) =ᵐ[volume.restrict Ω] lap0) ∧
    ((jf.r2U : Eucl n → ℝ) =ᵐ[volume.restrict Ω] fun z => frameR2 F z * u0 z) ∧
    (∀ i, (jf.r2G i : Eucl n → ℝ) =ᵐ[volume.restrict Ω] fun z => frameR2 F z * g0 i z) ∧
    (∀ i j, (jf.r2H i j : Eucl n → ℝ) =ᵐ[volume.restrict Ω] fun z => frameR2 F z * h0 i j z) ∧
    ((jf.r2Lap : Eucl n → ℝ) =ᵐ[volume.restrict Ω] fun z => frameR2 F z * lap0 z) ∧
    ((jf.radG : Eucl n → ℝ) =ᵐ[volume.restrict Ω] radG0) ∧
    (∀ i, (jf.xRadG i : Eucl n → ℝ) =ᵐ[volume.restrict Ω] fun z => frameCoord F i z * radG0 z) ∧
    (∀ i, (jf.hx i : Eucl n → ℝ) =ᵐ[volume.restrict Ω] hx0 i) ∧
    ((jf.hxx : Eucl n → ℝ) =ᵐ[volume.restrict Ω] hxx0) := by
  intro jf u0 g0 h0 lap0 radG0 hx0 hxx0
  have hu : (jf.u : Eucl n → ℝ) =ᵐ[volume.restrict Ω] u0 := by
    change ((smoothJetLpNd n Ω φ).ofLp .u : Eucl n → ℝ) =ᵐ[volume.restrict Ω] φ.toFun
    rw [smoothJetLpNd_apply]
    exact (φ.memLp_rawDeriv .u).coeFn_toLp
  have hg : ∀ i, (jf.g i : Eucl n → ℝ) =ᵐ[volume.restrict Ω] g0 i := by
    intro i
    change ((F.scale⁻¹ • (smoothJetLpNd n Ω φ).ofLp (.grad i) : Lp ℝ 2 (volume.restrict Ω)) :
      Eucl n → ℝ) =ᵐ[volume.restrict Ω] fun z => F.scale⁻¹ * partialDerivNd i φ.toFun z
    rw [smoothJetLpNd_apply]
    filter_upwards [Lp.coeFn_smul F.scale⁻¹ ((φ.memLp_rawDeriv (.grad i)).toLp _),
      (φ.memLp_rawDeriv (.grad i)).coeFn_toLp] with z hsmul hcoe
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hcoe]
    rfl
  have hh : ∀ i j, (jf.h i j : Eucl n → ℝ) =ᵐ[volume.restrict Ω] h0 i j := by
    intro i j
    change (((F.scale⁻¹ ^ 2) • (smoothJetLpNd n Ω φ).ofLp (.hess i j) :
      Lp ℝ 2 (volume.restrict Ω)) : Eucl n → ℝ) =ᵐ[volume.restrict Ω] h0 i j
    rw [smoothJetLpNd_apply]
    filter_upwards [Lp.coeFn_smul (F.scale⁻¹ ^ 2) ((φ.memLp_rawDeriv (.hess i j)).toLp _),
      (φ.memLp_rawDeriv (.hess i j)).coeFn_toLp] with z hsmul hcoe
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hcoe]
    change F.scale⁻¹ ^ 2 * partialDerivNd i (partialDerivNd j φ.toFun) z =
      F.scale⁻¹ * partialDerivNd i (fun p => F.scale⁻¹ * partialDerivNd j φ.toFun p) z
    rw [congrFun (partialDerivNd_const_mul i F.scale⁻¹
      (differentiable_of_smooth_nd (contDiff_partialDerivNd j φ.smooth))) z]
    ring
  have hlap : (jf.lap : Eucl n → ℝ) =ᵐ[volume.restrict Ω] lap0 := by
    have hhAll := ae_all_iff.mpr (fun i => hh i i)
    filter_upwards [lp_coeFn_finsetSum Finset.univ (fun i => jf.h i i), hhAll] with z hs hhz
    change ((∑ i : Fin n, jf.h i i : Lp ℝ 2 (volume.restrict Ω)) : Eucl n → ℝ) z = _
    rw [hs]
    exact Finset.sum_congr rfl (fun i _ => hhz i)
  have hr2U : (jf.r2U : Eucl n → ℝ) =ᵐ[volume.restrict Ω] fun z => frameR2 F z * u0 z := by
    filter_upwards [mulContLpNd_coeFn hΩ (contDiff_frameR2 F).continuous jf.u, hu] with z hm hzu
    change ((mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous jf.u :
      Lp ℝ 2 (volume.restrict Ω)) : Eucl n → ℝ) z = _
    rw [hm, hzu]
  have hr2G : ∀ i, (jf.r2G i : Eucl n → ℝ) =ᵐ[volume.restrict Ω] fun z => frameR2 F z * g0 i z := by
    intro i
    filter_upwards [mulContLpNd_coeFn hΩ (contDiff_frameR2 F).continuous (jf.g i), hg i]
      with z hm hzg
    change ((mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (jf.g i) :
      Lp ℝ 2 (volume.restrict Ω)) : Eucl n → ℝ) z = _
    rw [hm, hzg]
  have hr2H : ∀ i j, (jf.r2H i j : Eucl n → ℝ) =ᵐ[volume.restrict Ω] fun z => frameR2 F z * h0 i j z := by
    intro i j
    filter_upwards [mulContLpNd_coeFn hΩ (contDiff_frameR2 F).continuous (jf.h i j), hh i j]
      with z hm hzh
    change ((mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (jf.h i j) :
      Lp ℝ 2 (volume.restrict Ω)) : Eucl n → ℝ) z = _
    rw [hm, hzh]
  have hr2Lap : (jf.r2Lap : Eucl n → ℝ) =ᵐ[volume.restrict Ω] fun z => frameR2 F z * lap0 z := by
    filter_upwards [mulContLpNd_coeFn hΩ (contDiff_frameR2 F).continuous jf.lap, hlap]
      with z hm hzl
    change ((mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous jf.lap :
      Lp ℝ 2 (volume.restrict Ω)) : Eucl n → ℝ) z = _
    rw [hm, hzl]
  have hradG : (jf.radG : Eucl n → ℝ) =ᵐ[volume.restrict Ω] radG0 := by
    have hxAll := ae_all_iff.mpr (fun i =>
      mulContLpNd_coeFn hΩ (contDiff_frameCoord F i).continuous (jf.g i))
    have hgAll := ae_all_iff.mpr hg
    filter_upwards [lp_coeFn_finsetSum Finset.univ (fun i => jf.xG i i), hxAll, hgAll]
      with z hs hxz hgz
    change ((∑ i : Fin n, jf.xG i i : Lp ℝ 2 (volume.restrict Ω)) : Eucl n → ℝ) z = _
    rw [hs]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact (hxz i).trans (congrArg (frameCoord F i z * ·) (hgz i))
  have hxRadG : ∀ i, (jf.xRadG i : Eucl n → ℝ) =ᵐ[volume.restrict Ω] fun z => frameCoord F i z * radG0 z := by
    intro i
    filter_upwards [mulContLpNd_coeFn hΩ (contDiff_frameCoord F i).continuous jf.radG, hradG]
      with z hm hzr
    change ((mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous jf.radG :
      Lp ℝ 2 (volume.restrict Ω)) : Eucl n → ℝ) z = _
    rw [hm, hzr]
  have hhx : ∀ i, (jf.hx i : Eucl n → ℝ) =ᵐ[volume.restrict Ω] hx0 i := by
    intro i
    have hxAll := ae_all_iff.mpr (fun j =>
      mulContLpNd_coeFn hΩ (contDiff_frameCoord F j).continuous (jf.h i j))
    have hhAll := ae_all_iff.mpr (hh i)
    filter_upwards [lp_coeFn_finsetSum Finset.univ (fun j =>
      mulContLpNd Ω hΩ (frameCoord F j) (contDiff_frameCoord F j).continuous (jf.h i j)),
      hxAll, hhAll] with z hs hxz hhz
    change ((∑ j : Fin n, mulContLpNd Ω hΩ (frameCoord F j)
      (contDiff_frameCoord F j).continuous (jf.h i j) : Lp ℝ 2 (volume.restrict Ω)) :
      Eucl n → ℝ) z = _
    rw [hs]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hxz j, hhz j]
  have hhxx : (jf.hxx : Eucl n → ℝ) =ᵐ[volume.restrict Ω] hxx0 := by
    have hxAll := ae_all_iff.mpr (fun i =>
      mulContLpNd_coeFn hΩ (contDiff_frameCoord F i).continuous (jf.hx i))
    have hhxAll := ae_all_iff.mpr hhx
    filter_upwards [lp_coeFn_finsetSum Finset.univ (fun i =>
      mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.hx i)),
      hxAll, hhxAll] with z hs hxz hhxz
    change ((∑ i : Fin n, mulContLpNd Ω hΩ (frameCoord F i)
      (contDiff_frameCoord F i).continuous (jf.hx i) : Lp ℝ 2 (volume.restrict Ω)) :
      Eucl n → ℝ) z = _
    rw [hs]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hxz i, hhxz i]
  exact ⟨hu, hg, hh, hlap, hr2U, hr2G, hr2H, hr2Lap, hradG, hxRadG, hhx, hhxx⟩

private theorem integrable_of_smooth_compact {n : ℕ} (Ω : Set (Eucl n)) {f : Eucl n → ℝ}
    (hf : ContDiff ℝ smoothOrder f) (hcomp : HasCompactSupport f) :
    Integrable f (volume.restrict Ω) :=
  (hf.continuous.integrable_of_hasCompactSupport hcomp).restrict

theorem realMoments31OfJet_kinematic_zero {n : ℕ} {Ω : Set (Eucl n)}
    (hΩ : Bornology.IsBounded Ω) (F : FrameNd n) (u : H2ZeroNd n Ω) :
    ∀ f ∈ kinematicFormsNd (n : Int),
      evalForm31 (realMoments31OfJet Ω hΩ F u.1) f = 0 := by
  intro f hf
  revert u
  apply h2ZeroNd_eq_of_smooth (continuous_evalForm31_realMoments31OfJet Ω hΩ F f) continuous_const
  intro φ
  obtain ⟨hu, hg, hh, hlap, hr2U, hr2G, hr2H, hr2Lap, hradG, hxRadG, hhx, hhxx⟩ :=
    realMoments31OfJet_smooth_ae hΩ F φ
  let u0 : Eucl n → ℝ := φ.toFun
  let g0 : Fin n → Eucl n → ℝ := fun i => frameDerivNd F i φ.toFun
  let h0 : Fin n → Fin n → Eucl n → ℝ := fun i j => frameDerivNd F i (frameDerivNd F j φ.toFun)
  let lap0 : Eucl n → ℝ := fun z => ∑ i : Fin n, h0 i i z
  let x : Fin n → Eucl n → ℝ := fun i => frameCoord F i
  let r2 : Eucl n → ℝ := frameR2 F
  let radG0 : Eucl n → ℝ := fun z => ∑ i : Fin n, x i z * g0 i z
  let hx0 : Fin n → Eucl n → ℝ := fun i z => ∑ j : Fin n, x j z * h0 i j z
  let hxx0 : Eucl n → ℝ := fun z => ∑ i : Fin n, x i z * hx0 i z
  -- Smoothness & compact support & tsupport ⊆ Ω for basic fields
  have huS : ContDiff ℝ smoothOrder u0 := φ.smooth
  have huC : HasCompactSupport u0 := φ.compactSupport
  have huT : tsupport u0 ⊆ Ω := φ.tsupport_subset
  have hgS : ∀ i, ContDiff ℝ smoothOrder (g0 i) := fun i => contDiff_frameDerivNd F i huS
  have hgC : ∀ i, HasCompactSupport (g0 i) := fun i => hasCompactSupport_frameDerivNd F i huC
  have hgT : ∀ i, tsupport (g0 i) ⊆ Ω := fun i =>
    (tsupport_frameDerivNd_subset F i u0).trans huT
  have hhS : ∀ i j, ContDiff ℝ smoothOrder (h0 i j) := fun i j =>
    contDiff_frameDerivNd F i (hgS j)
  have hhC : ∀ i j, HasCompactSupport (h0 i j) := fun i j =>
    hasCompactSupport_frameDerivNd F i (hgC j)
  have hhT : ∀ i j, tsupport (h0 i j) ⊆ Ω := fun i j =>
    (tsupport_frameDerivNd_subset F i (g0 j)).trans (hgT j)
  have hhSymm : ∀ i j z, h0 i j z = h0 j i z := fun i j z =>
    congrFun (frameDerivNd_comm F i j huS) z
  have hlapS : ContDiff ℝ smoothOrder lap0 := ContDiff.sum (fun i _ => hhS i i)
  have hlapC : HasCompactSupport lap0 := hasCompactSupport_sum_nd (fun i => h0 i i) (fun i => hhC i i)
  have hlapT : tsupport lap0 ⊆ Ω := tsupport_sum_subset_nd (fun i => h0 i i) (fun i => hhT i i)
  have hxS : ∀ i, ContDiff ℝ smoothOrder (x i) := fun i => contDiff_frameCoord F i
  have hr2S : ContDiff ℝ smoothOrder r2 := contDiff_frameR2 F
  have hradGS : ContDiff ℝ smoothOrder radG0 :=
    ContDiff.sum (fun i _ => (hxS i).mul (hgS i))
  have hradGC : HasCompactSupport radG0 :=
    hasCompactSupport_sum_nd (fun i z => x i z * g0 i z) (fun i => (hgC i).mul_left)
  have hradGT : tsupport radG0 ⊆ Ω :=
    tsupport_sum_subset_nd (fun i z => x i z * g0 i z)
      (fun i => (tsupport_mul_right_subset_nd (x i) (g0 i)).trans (hgT i))
  have hhxS : ∀ i, ContDiff ℝ smoothOrder (hx0 i) := fun i =>
    ContDiff.sum (fun j _ => (hxS j).mul (hhS i j))
  have hhxC : ∀ i, HasCompactSupport (hx0 i) := fun i =>
    hasCompactSupport_sum_nd (fun j z => x j z * h0 i j z) (fun j => (hhC i j).mul_left)
  have hhxT : ∀ i, tsupport (hx0 i) ⊆ Ω := fun i =>
    tsupport_sum_subset_nd (fun j z => x j z * h0 i j z)
      (fun j => (tsupport_mul_right_subset_nd (x j) (h0 i j)).trans (hhT i j))
  have hhxxS : ContDiff ℝ smoothOrder hxx0 :=
    ContDiff.sum (fun i _ => (hxS i).mul (hhxS i))
  have hhxxC : HasCompactSupport hxx0 :=
    hasCompactSupport_sum_nd (fun i z => x i z * hx0 i z) (fun i => (hhxC i).mul_left)
  have hhxxT : tsupport hxx0 ⊆ Ω :=
    tsupport_sum_subset_nd (fun i z => x i z * hx0 i z)
      (fun i => (tsupport_mul_right_subset_nd (x i) (hx0 i)).trans (hhxT i))
  -- Derivatives of x, r2, radG0
  have hdx : ∀ i j z, frameDerivNd F i (x j) z = if i = j then 1 else 0 :=
    fun i j z => frameDerivNd_frameCoord F j i z
  have hdr2 : ∀ i z, frameDerivNd F i r2 z = 2 * x i z :=
    fun i z => frameDerivNd_frameR2 F i z
  have hdradG : ∀ i z, frameDerivNd F i radG0 z = g0 i z + hx0 i z := by
    intro i z
    change frameDerivNd F i (fun p => ∑ j : Fin n, x j p * g0 j p) z = _
    rw [frameDerivNd_sum F i _ (fun j => differentiable_of_smooth_nd ((hxS j).mul (hgS j))) z]
    have hterm : ∀ j : Fin n,
        frameDerivNd F i (fun p => x j p * g0 j p) z =
          (if i = j then 1 else 0) * g0 j z + x j z * h0 i j z := by
      intro j
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd (hxS j))
        (differentiable_of_smooth_nd (hgS j)) z, hdx i j z]
    simp_rw [hterm, Finset.sum_add_distrib]
    change (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * g0 j z) + hx0 i z = _
    simp
  -- Integral representations of moments
  let jf := mkJetFieldsNd Ω hΩ F (smoothJetLpNd n Ω φ)
  let M := realMoments31OfJet Ω hΩ F (smoothJetLpNd n Ω φ)
  have hm0 : M.m0 = ∫ z in Ω, u0 z * u0 z := inner_eq_setIntegral_of_ae hu hu
  have hm2 : M.m2 = ∫ z in Ω, (r2 z * u0 z) * u0 z := inner_eq_setIntegral_of_ae hr2U hu
  have hur1 : M.ur1 = ∫ z in Ω, u0 z * radG0 z := inner_eq_setIntegral_of_ae hu hradG
  have hur3 : M.ur3 = ∫ z in Ω, (r2 z * u0 z) * radG0 z := inner_eq_setIntegral_of_ae hr2U hradG
  have huL0 : M.uL0 = ∫ z in Ω, u0 z * lap0 z := inner_eq_setIntegral_of_ae hu hlap
  have huL2 : M.uL2 = ∫ z in Ω, (r2 z * u0 z) * lap0 z := inner_eq_setIntegral_of_ae hr2U hlap
  have huH2 : M.uH2 = ∫ z in Ω, u0 z * hxx0 z := inner_eq_setIntegral_of_ae hu hhxx
  have huL4 : M.uL4 = ∫ z in Ω, (r2 z * u0 z) * (r2 z * lap0 z) :=
    inner_eq_setIntegral_of_ae hr2U hr2Lap
  have huH4 : M.uH4 = ∫ z in Ω, (r2 z * u0 z) * hxx0 z := inner_eq_setIntegral_of_ae hr2U hhxx
  have hg0 : M.g0 = ∫ z in Ω, ∑ i : Fin n, g0 i z * g0 i z :=
    sum_inner_eq_setIntegral_of_ae hg hg
  have hd2 : M.d2 = ∫ z in Ω, ∑ i : Fin n, (r2 z * g0 i z) * g0 i z :=
    sum_inner_eq_setIntegral_of_ae hr2G hg
  have hr2_eq : M.r2 = ∫ z in Ω, radG0 z * radG0 z := inner_eq_setIntegral_of_ae hradG hradG
  have hd4 : M.d4 = ∫ z in Ω, ∑ i : Fin n, (r2 z * g0 i z) * (r2 z * g0 i z) :=
    sum_inner_eq_setIntegral_of_ae hr2G hr2G
  have hr4 : M.r4 = ∫ z in Ω, ∑ i : Fin n, (r2 z * g0 i z) * (x i z * radG0 z) :=
    sum_inner_eq_setIntegral_of_ae hr2G hxRadG
  have hrL1 : M.rL1 = ∫ z in Ω, lap0 z * radG0 z := inner_eq_setIntegral_of_ae hlap hradG
  have hgHx1 : M.gHx1 = ∫ z in Ω, ∑ i : Fin n, g0 i z * hx0 i z :=
    sum_inner_eq_setIntegral_of_ae hg hhx
  have hrL3 : M.rL3 = ∫ z in Ω, (r2 z * lap0 z) * radG0 z := inner_eq_setIntegral_of_ae hr2Lap hradG
  have hgHx3 : M.gHx3 = ∫ z in Ω, ∑ i : Fin n, (r2 z * g0 i z) * hx0 i z :=
    sum_inner_eq_setIntegral_of_ae hr2G hhx
  have hrH3 : M.rH3 = ∫ z in Ω, radG0 z * hxx0 z := inner_eq_setIntegral_of_ae hradG hhxx
  have ha0 : M.a0 = ∫ z in Ω, lap0 z * lap0 z := inner_eq_setIntegral_of_ae hlap hlap
  have hf0 : M.f0 = ∫ z in Ω, ∑ i : Fin n, ∑ j : Fin n, h0 i j z * h0 i j z :=
    sum2_inner_eq_setIntegral_of_ae hh hh
  have ha2 : M.a2 = ∫ z in Ω, lap0 z * (r2 z * lap0 z) := inner_eq_setIntegral_of_ae hlap hr2Lap
  have hf2 : M.f2 = ∫ z in Ω, ∑ i : Fin n, ∑ j : Fin n, h0 i j z * (r2 z * h0 i j z) :=
    sum2_inner_eq_setIntegral_of_ae hh hr2H
  have hb2a : M.b2a = ∫ z in Ω, lap0 z * hxx0 z := inner_eq_setIntegral_of_ae hlap hhxx
  have hb2b : M.b2b = ∫ z in Ω, ∑ i : Fin n, hx0 i z * hx0 i z :=
    sum_inner_eq_setIntegral_of_ae hhx hhx
  have ha4 : M.a4 = ∫ z in Ω, (r2 z * lap0 z) * (r2 z * lap0 z) :=
    inner_eq_setIntegral_of_ae hr2Lap hr2Lap
  have hf4 : M.f4 = ∫ z in Ω, ∑ i : Fin n, ∑ j : Fin n, (r2 z * h0 i j z) * (r2 z * h0 i j z) :=
    sum2_inner_eq_setIntegral_of_ae hr2H hr2H
  have hb4a : M.b4a = ∫ z in Ω, (r2 z * lap0 z) * hxx0 z := inner_eq_setIntegral_of_ae hr2Lap hhxx
  have hb4b : M.b4b = ∫ z in Ω, ∑ i : Fin n, (r2 z * hx0 i z) * hx0 i z := by
    have hR2Hx : ∀ i, (mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous (jf.hx i) :
        Eucl n → ℝ) =ᵐ[volume.restrict Ω] fun z => r2 z * hx0 i z := by
      intro i
      filter_upwards [mulContLpNd_coeFn hΩ (contDiff_frameR2 F).continuous (jf.hx i), hhx i]
        with z hm hzh
      rw [hm, hzh]
    exact sum_inner_eq_setIntegral_of_ae hR2Hx hhx
  -- Helper for combining linear combinations of integrals
  have hInt_add : ∀ {p q : Eucl n → ℝ},
      Integrable p (volume.restrict Ω) → Integrable q (volume.restrict Ω) →
      Integrable (fun z => p z + q z) (volume.restrict Ω) := fun hp hq => hp.add hq
  have hInt_sub : ∀ {p q : Eucl n → ℝ},
      Integrable p (volume.restrict Ω) → Integrable q (volume.restrict Ω) →
      Integrable (fun z => p z - q z) (volume.restrict Ω) := fun hp hq => hp.sub hq
  have hInt_mul : ∀ {p q : Eucl n → ℝ},
      ContDiff ℝ smoothOrder p → ContDiff ℝ smoothOrder q → HasCompactSupport q →
      Integrable (fun z => p z * q z) (volume.restrict Ω) :=
    fun hp hq hqc => integrable_of_smooth_compact Ω (hp.mul hq) hqc.mul_left
  have hInt_sum : ∀ {p q : Fin n → Eucl n → ℝ},
      (∀ i, ContDiff ℝ smoothOrder (p i)) → (∀ i, ContDiff ℝ smoothOrder (q i)) →
      (∀ i, HasCompactSupport (q i)) →
      Integrable (fun z => ∑ i : Fin n, p i z * q i z) (volume.restrict Ω) :=
    fun hp hq hqc => integrable_of_smooth_compact Ω
      (ContDiff.sum (fun i _ => (hp i).mul (hq i)))
      (hasCompactSupport_sum_nd _ (fun i => (hqc i).mul_left))
  have hInt_sum2 : ∀ {p q : Fin n → Fin n → Eucl n → ℝ},
      (∀ i j, ContDiff ℝ smoothOrder (p i j)) → (∀ i j, ContDiff ℝ smoothOrder (q i j)) →
      (∀ i j, HasCompactSupport (q i j)) →
      Integrable (fun z => ∑ i : Fin n, ∑ j : Fin n, p i j z * q i j z) (volume.restrict Ω) :=
    fun hp hq hqc => integrable_of_smooth_compact Ω
      (ContDiff.sum (fun i _ => ContDiff.sum (fun j _ => (hp i j).mul (hq i j))))
      (hasCompactSupport_sum_nd _ (fun i =>
        hasCompactSupport_sum_nd _ (fun j => (hqc i j).mul_left)))
  -- Prove the 20 kinematic identities
  have hk1 : (n : ℝ) * M.m0 + 2 * M.ur1 = 0 := by
    rw [hm0, hur1, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hInt_mul huS huS huC).const_mul _) ((hInt_mul huS hradGS hradGC).const_mul _)]
    have hdiv := setIntegral_frameDiv_eq_zero F (fun i z => x i z * (u0 z * u0 z))
      (fun i => (hxS i).mul (huS.mul huS))
      (fun i => (huC.mul_left).mul_left)
      (fun i => (tsupport_mul_right_subset_nd (x i) _).trans
        ((tsupport_mul_right_subset_nd u0 u0).trans huT))
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans hdiv
    have hterm : ∀ i : Fin n, frameDerivNd F i (fun p => x i p * (u0 p * u0 p)) z =
        u0 z * u0 z + 2 * x i z * u0 z * g0 i z := by
      intro i
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd (hxS i))
        (differentiable_of_smooth_nd (huS.mul huS)) z, hdx i i z, if_pos rfl,
        frameDerivNd_mul F i (differentiable_of_smooth_nd huS) (differentiable_of_smooth_nd huS) z]
      change 1 * (u0 z * u0 z) + x i z * (g0 i z * u0 z + u0 z * g0 i z) = _
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [radG0, Finset.mul_sum]
    ring
  have hk2 : ((n : ℝ) + 2) * M.m2 + 2 * M.ur3 = 0 := by
    rw [hm2, hur3, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hInt_mul (hr2S.mul huS) huS huC).const_mul _)
        ((hInt_mul (hr2S.mul huS) hradGS hradGC).const_mul _)]
    have hdiv := setIntegral_frameDiv_eq_zero F (fun i z => r2 z * x i z * (u0 z * u0 z))
      (fun i => (hr2S.mul (hxS i)).mul (huS.mul huS))
      (fun i => (huC.mul_left).mul_left)
      (fun i => (tsupport_mul_right_subset_nd (fun p => r2 p * x i p) _).trans
        ((tsupport_mul_right_subset_nd u0 u0).trans huT))
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans hdiv
    have hterm : ∀ i : Fin n, frameDerivNd F i (fun p => r2 p * x i p * (u0 p * u0 p)) z =
        2 * x i z * x i z * (u0 z * u0 z) + r2 z * (u0 z * u0 z) +
          2 * r2 z * x i z * u0 z * g0 i z := by
      intro i
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd (hr2S.mul (hxS i)))
        (differentiable_of_smooth_nd (huS.mul huS)) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd hr2S)
          (differentiable_of_smooth_nd (hxS i)) z,
        hdr2 i z, hdx i i z, if_pos rfl,
        frameDerivNd_mul F i (differentiable_of_smooth_nd huS) (differentiable_of_smooth_nd huS) z]
      change (2 * x i z * x i z + r2 z * 1) * (u0 z * u0 z) +
        r2 z * x i z * (g0 i z * u0 z + u0 z * g0 i z) = _
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hr2_def : (∑ i : Fin n, 2 * x i z * x i z * (u0 z * u0 z)) = 2 * r2 z * (u0 z * u0 z) := by
      simp_rw [show ∀ i : Fin n, 2 * x i z * x i z * (u0 z * u0 z) =
        2 * (u0 z * u0 z) * (x i z) ^ 2 from fun i => by ring, ← Finset.mul_sum]
      change 2 * (u0 z * u0 z) * r2 z = _
      ring
    simp only [hr2_def, radG0, Finset.mul_sum]
    ring
  have hk3 : M.g0 + M.uL0 = 0 := by
    rw [hg0, huL0, ← integral_add (hInt_sum hgS hgS hgC) (hInt_mul huS hlapS hlapC)]
    have hdiv := setIntegral_frameDiv_eq_zero F (fun i z => u0 z * g0 i z)
      (fun i => huS.mul (hgS i)) (fun i => (hgC i).mul_left)
      (fun i => (tsupport_mul_right_subset_nd u0 (g0 i)).trans (hgT i))
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans hdiv
    have hterm : ∀ i : Fin n, frameDerivNd F i (fun p => u0 p * g0 i p) z =
        g0 i z * g0 i z + u0 z * h0 i i z := by
      intro i
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd huS)
        (differentiable_of_smooth_nd (hgS i)) z]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [lap0, Finset.mul_sum]
  have hk4 : 2 * M.ur1 + M.d2 + M.uL2 = 0 := by
    rw [hur1, hd2, huL2, ← integral_const_mul,
      ← integral_add ((hInt_mul huS hradGS hradGC).const_mul _)
        (hInt_sum (fun i => hr2S.mul (hgS i)) hgS hgC),
      ← integral_add (hInt_add ((hInt_mul huS hradGS hradGC).const_mul _)
        (hInt_sum (fun i => hr2S.mul (hgS i)) hgS hgC))
        (hInt_mul (hr2S.mul huS) hlapS hlapC)]
    have hdiv := setIntegral_frameDiv_eq_zero F (fun i z => r2 z * u0 z * g0 i z)
      (fun i => (hr2S.mul huS).mul (hgS i)) (fun i => (hgC i).mul_left)
      (fun i => (tsupport_mul_right_subset_nd (fun p => r2 p * u0 p) (g0 i)).trans (hgT i))
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans hdiv
    have hterm : ∀ i : Fin n, frameDerivNd F i (fun p => r2 p * u0 p * g0 i p) z =
        2 * x i z * u0 z * g0 i z + r2 z * g0 i z * g0 i z + r2 z * u0 z * h0 i i z := by
      intro i
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd (hr2S.mul huS))
        (differentiable_of_smooth_nd (hgS i)) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd hr2S)
          (differentiable_of_smooth_nd huS) z, hdr2 i z]
      change (2 * x i z * u0 z + r2 z * g0 i z) * g0 i z + r2 z * u0 z * h0 i i z = _
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [radG0, lap0, Finset.mul_sum]
    ring
  have hk5 : 4 * M.ur3 + M.d4 + M.uL4 = 0 := by
    rw [hur3, hd4, huL4, ← integral_const_mul,
      ← integral_add ((hInt_mul (hr2S.mul huS) hradGS hradGC).const_mul _)
        (hInt_sum (fun i => hr2S.mul (hgS i)) (fun i => hr2S.mul (hgS i))
          (fun i => (hgC i).mul_left)),
      ← integral_add (hInt_add ((hInt_mul (hr2S.mul huS) hradGS hradGC).const_mul _)
        (hInt_sum (fun i => hr2S.mul (hgS i)) (fun i => hr2S.mul (hgS i))
          (fun i => (hgC i).mul_left)))
        (hInt_mul (hr2S.mul huS) (hr2S.mul hlapS) hlapC.mul_left)]
    have hdiv := setIntegral_frameDiv_eq_zero F (fun i z => r2 z * r2 z * u0 z * g0 i z)
      (fun i => ((hr2S.mul hr2S).mul huS).mul (hgS i)) (fun i => (hgC i).mul_left)
      (fun i => (tsupport_mul_right_subset_nd (fun p => r2 p * r2 p * u0 p) (g0 i)).trans (hgT i))
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans hdiv
    have hterm : ∀ i : Fin n, frameDerivNd F i (fun p => r2 p * r2 p * u0 p * g0 i p) z =
        4 * r2 z * x i z * u0 z * g0 i z + r2 z * r2 z * g0 i z * g0 i z +
          r2 z * r2 z * u0 z * h0 i i z := by
      intro i
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd ((hr2S.mul hr2S).mul huS))
        (differentiable_of_smooth_nd (hgS i)) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd (hr2S.mul hr2S))
          (differentiable_of_smooth_nd huS) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd hr2S)
          (differentiable_of_smooth_nd hr2S) z, hdr2 i z]
      change ((2 * x i z * r2 z + r2 z * (2 * x i z)) * u0 z + r2 z * r2 z * g0 i z) * g0 i z +
        r2 z * r2 z * u0 z * h0 i i z = _
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [radG0, lap0, Finset.mul_sum]
    ring
  have hk6 : ((n : ℝ) + 1) * M.ur1 + M.r2 + M.uH2 = 0 := by
    rw [hur1, hr2_eq, huH2, ← integral_const_mul,
      ← integral_add ((hInt_mul huS hradGS hradGC).const_mul _) (hInt_mul hradGS hradGS hradGC),
      ← integral_add (hInt_add ((hInt_mul huS hradGS hradGC).const_mul _)
        (hInt_mul hradGS hradGS hradGC)) (hInt_mul huS hhxxS hhxxC)]
    have hdiv := setIntegral_frameDiv_eq_zero F (fun i z => x i z * u0 z * radG0 z)
      (fun i => ((hxS i).mul huS).mul hradGS) (fun i => hradGC.mul_left)
      (fun i => (tsupport_mul_right_subset_nd (fun p => x i p * u0 p) radG0).trans hradGT)
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans hdiv
    have hterm : ∀ i : Fin n, frameDerivNd F i (fun p => x i p * u0 p * radG0 p) z =
        u0 z * radG0 z + x i z * g0 i z * radG0 z +
          x i z * u0 z * (g0 i z + hx0 i z) := by
      intro i
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd ((hxS i).mul huS))
        (differentiable_of_smooth_nd hradGS) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd (hxS i))
          (differentiable_of_smooth_nd huS) z, hdx i i z, if_pos rfl, hdradG i z]
      dsimp only [g0]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h1 : (∑ i : Fin n, x i z * g0 i z * radG0 z) = radG0 z * radG0 z := by
      rw [← Finset.sum_mul]
    have h2 : (∑ i : Fin n, x i z * u0 z * (g0 i z + hx0 i z)) =
        u0 z * radG0 z + u0 z * hxx0 z := by
      simp_rw [show ∀ i : Fin n, x i z * u0 z * (g0 i z + hx0 i z) =
        u0 z * (x i z * g0 i z) + u0 z * (x i z * hx0 i z) from fun i => by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    rw [h1, h2]
    ring
  have hk7 : ((n : ℝ) + 3) * M.ur3 + M.r4 + M.uH4 = 0 := by
    rw [hur3, hr4, huH4, ← integral_const_mul,
      ← integral_add ((hInt_mul (hr2S.mul huS) hradGS hradGC).const_mul _)
        (hInt_sum (fun i => hr2S.mul (hgS i)) (fun i => (hxS i).mul hradGS)
          (fun i => hradGC.mul_left)),
      ← integral_add (hInt_add ((hInt_mul (hr2S.mul huS) hradGS hradGC).const_mul _)
        (hInt_sum (fun i => hr2S.mul (hgS i)) (fun i => (hxS i).mul hradGS)
          (fun i => hradGC.mul_left)))
        (hInt_mul (hr2S.mul huS) hhxxS hhxxC)]
    have hdiv := setIntegral_frameDiv_eq_zero F (fun i z => r2 z * x i z * u0 z * radG0 z)
      (fun i => ((hr2S.mul (hxS i)).mul huS).mul hradGS) (fun i => hradGC.mul_left)
      (fun i => (tsupport_mul_right_subset_nd (fun p => r2 p * x i p * u0 p) radG0).trans hradGT)
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans hdiv
    have hterm : ∀ i : Fin n, frameDerivNd F i (fun p => r2 p * x i p * u0 p * radG0 p) z =
        2 * x i z * x i z * u0 z * radG0 z + r2 z * u0 z * radG0 z +
          r2 z * x i z * g0 i z * radG0 z + r2 z * x i z * u0 z * (g0 i z + hx0 i z) := by
      intro i
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd ((hr2S.mul (hxS i)).mul huS))
        (differentiable_of_smooth_nd hradGS) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd (hr2S.mul (hxS i)))
          (differentiable_of_smooth_nd huS) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd hr2S)
          (differentiable_of_smooth_nd (hxS i)) z,
        hdr2 i z, hdx i i z, if_pos rfl, hdradG i z]
      change ((2 * x i z * x i z + r2 z * 1) * u0 z + r2 z * x i z * g0 i z) * radG0 z +
        r2 z * x i z * u0 z * (g0 i z + hx0 i z) = _
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h1 : (∑ i : Fin n, 2 * x i z * x i z * u0 z * radG0 z) = 2 * r2 z * u0 z * radG0 z := by
      simp_rw [show ∀ i : Fin n, 2 * x i z * x i z * u0 z * radG0 z =
        2 * u0 z * radG0 z * (x i z) ^ 2 from fun i => by ring, ← Finset.mul_sum]
      change 2 * u0 z * radG0 z * r2 z = _
      ring
    have h2 : (∑ i : Fin n, r2 z * x i z * g0 i z * radG0 z) =
        ∑ i : Fin n, (r2 z * g0 i z) * (x i z * radG0 z) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    have h3 : (∑ i : Fin n, r2 z * x i z * u0 z * (g0 i z + hx0 i z)) =
        r2 z * u0 z * radG0 z + r2 z * u0 z * hxx0 z := by
      simp_rw [show ∀ i : Fin n, r2 z * x i z * u0 z * (g0 i z + hx0 i z) =
        r2 z * u0 z * (x i z * g0 i z) + r2 z * u0 z * (x i z * hx0 i z) from fun i => by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    rw [h1, h2, h3]
    ring
  have hk8 : (n : ℝ) * M.g0 + 2 * M.gHx1 = 0 := by
    rw [hg0, hgHx1, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hInt_sum hgS hgS hgC).const_mul _) ((hInt_sum hgS hhxS hhxC).const_mul _)]
    have hdiv := setIntegral_frameDiv_eq_zero F
      (fun i z => x i z * ∑ j : Fin n, g0 j z * g0 j z)
      (fun i => (hxS i).mul (ContDiff.sum (fun j _ => (hgS j).mul (hgS j))))
      (fun i => (hasCompactSupport_sum_nd _ (fun j => (hgC j).mul_left)).mul_left)
      (fun i => (tsupport_mul_right_subset_nd (x i) _).trans
        (tsupport_sum_subset_nd _ (fun j => (tsupport_mul_right_subset_nd (g0 j) (g0 j)).trans (hgT j))))
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans hdiv
    have hterm : ∀ i : Fin n,
        frameDerivNd F i (fun p => x i p * ∑ j : Fin n, g0 j p * g0 j p) z =
          (∑ j : Fin n, g0 j z * g0 j z) + 2 * x i z * ∑ j : Fin n, g0 j z * h0 i j z := by
      intro i
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd (hxS i))
        (differentiable_of_smooth_nd (ContDiff.sum (fun j _ => (hgS j).mul (hgS j)))) z,
        hdx i i z, if_pos rfl,
        frameDerivNd_sum F i _ (fun j => differentiable_of_smooth_nd ((hgS j).mul (hgS j))) z]
      have hd : ∀ j : Fin n, frameDerivNd F i (fun p => g0 j p * g0 j p) z =
          2 * (g0 j z * h0 i j z) := fun j => by
        rw [frameDerivNd_mul F i (differentiable_of_smooth_nd (hgS j))
          (differentiable_of_smooth_nd (hgS j)) z]
        change h0 i j z * g0 j z + g0 j z * h0 i j z = _
        ring
      simp_rw [hd, ← Finset.mul_sum]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hswap : (∑ i : Fin n, 2 * x i z * ∑ j : Fin n, g0 j z * h0 i j z) =
        2 * ∑ j : Fin n, g0 j z * hx0 j z := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [hx0, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hhSymm i j z]; ring
    rw [hswap]
  have hk9 : ((n : ℝ) + 2) * M.d2 + 2 * M.gHx3 = 0 := by
    rw [hd2, hgHx3, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hInt_sum (fun i => hr2S.mul (hgS i)) hgS hgC).const_mul _)
        ((hInt_sum (fun i => hr2S.mul (hgS i)) hhxS hhxC).const_mul _)]
    have hdiv := setIntegral_frameDiv_eq_zero F
      (fun i z => r2 z * x i z * ∑ j : Fin n, g0 j z * g0 j z)
      (fun i => (hr2S.mul (hxS i)).mul (ContDiff.sum (fun j _ => (hgS j).mul (hgS j))))
      (fun i => (hasCompactSupport_sum_nd _ (fun j => (hgC j).mul_left)).mul_left)
      (fun i => (tsupport_mul_right_subset_nd (fun p => r2 p * x i p) _).trans
        (tsupport_sum_subset_nd _ (fun j => (tsupport_mul_right_subset_nd (g0 j) (g0 j)).trans (hgT j))))
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans hdiv
    have hterm : ∀ i : Fin n,
        frameDerivNd F i (fun p => r2 p * x i p * ∑ j : Fin n, g0 j p * g0 j p) z =
          (2 * x i z * x i z + r2 z) * (∑ j : Fin n, g0 j z * g0 j z) +
            2 * r2 z * x i z * ∑ j : Fin n, g0 j z * h0 i j z := by
      intro i
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd (hr2S.mul (hxS i)))
        (differentiable_of_smooth_nd (ContDiff.sum (fun j _ => (hgS j).mul (hgS j)))) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd hr2S)
          (differentiable_of_smooth_nd (hxS i)) z, hdr2 i z, hdx i i z, if_pos rfl,
        frameDerivNd_sum F i _ (fun j => differentiable_of_smooth_nd ((hgS j).mul (hgS j))) z]
      have hd : ∀ j : Fin n, frameDerivNd F i (fun p => g0 j p * g0 j p) z =
          2 * (g0 j z * h0 i j z) := fun j => by
        rw [frameDerivNd_mul F i (differentiable_of_smooth_nd (hgS j))
          (differentiable_of_smooth_nd (hgS j)) z]
        change h0 i j z * g0 j z + g0 j z * h0 i j z = _
        ring
      simp_rw [hd, ← Finset.mul_sum]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, (2 * x i z * x i z + r2 z) * ∑ j : Fin n, g0 j z * g0 j z) =
        ((n : ℝ) + 2) * ∑ j : Fin n, r2 z * g0 j z * g0 j z := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hr2_s : (∑ i : Fin n, 2 * x i z * x i z) = 2 * r2 z := by
        simp_rw [show ∀ i : Fin n, 2 * x i z * x i z = 2 * (x i z) ^ 2 from fun i => by ring,
          ← Finset.mul_sum]
        rfl
      rw [hr2_s, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have h2 : (∑ i : Fin n, 2 * r2 z * x i z * ∑ j : Fin n, g0 j z * h0 i j z) =
        2 * ∑ j : Fin n, r2 z * g0 j z * hx0 j z := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [hx0, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hhSymm i j z]; ring
    rw [h1, h2, Finset.mul_sum]
  have hk10 : M.g0 + M.gHx1 + M.rL1 = 0 := by
    rw [hg0, hgHx1, hrL1,
      ← integral_add (hInt_sum hgS hgS hgC) (hInt_sum hgS hhxS hhxC),
      ← integral_add (hInt_add (hInt_sum hgS hgS hgC) (hInt_sum hgS hhxS hhxC))
        (hInt_mul hlapS hradGS hradGC)]
    have hdiv := setIntegral_frameDiv_eq_zero F (fun i z => g0 i z * radG0 z)
      (fun i => (hgS i).mul hradGS) (fun i => hradGC.mul_left)
      (fun i => (tsupport_mul_right_subset_nd (g0 i) radG0).trans hradGT)
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans hdiv
    have hterm : ∀ i : Fin n, frameDerivNd F i (fun p => g0 i p * radG0 p) z =
        h0 i i z * radG0 z + g0 i z * (g0 i z + hx0 i z) := by
      intro i
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd (hgS i))
        (differentiable_of_smooth_nd hradGS) z, hdradG i z]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [lap0, Finset.sum_mul, show ∀ i : Fin n, g0 i z * (g0 i z + hx0 i z) =
      g0 i z * g0 i z + g0 i z * hx0 i z from fun i => by ring, Finset.sum_add_distrib]
    ring
  have hk11 : 2 * M.r2 + M.d2 + M.gHx3 + M.rL3 = 0 := by
    rw [hr2_eq, hd2, hgHx3, hrL3, ← integral_const_mul,
      ← integral_add ((hInt_mul hradGS hradGS hradGC).const_mul _)
        (hInt_sum (fun i => hr2S.mul (hgS i)) hgS hgC),
      ← integral_add (hInt_add ((hInt_mul hradGS hradGS hradGC).const_mul _)
        (hInt_sum (fun i => hr2S.mul (hgS i)) hgS hgC))
        (hInt_sum (fun i => hr2S.mul (hgS i)) hhxS hhxC),
      ← integral_add (hInt_add (hInt_add ((hInt_mul hradGS hradGS hradGC).const_mul _)
        (hInt_sum (fun i => hr2S.mul (hgS i)) hgS hgC))
        (hInt_sum (fun i => hr2S.mul (hgS i)) hhxS hhxC))
        (hInt_mul (hr2S.mul hlapS) hradGS hradGC)]
    have hdiv := setIntegral_frameDiv_eq_zero F (fun i z => r2 z * g0 i z * radG0 z)
      (fun i => (hr2S.mul (hgS i)).mul hradGS) (fun i => hradGC.mul_left)
      (fun i => (tsupport_mul_right_subset_nd (fun p => r2 p * g0 i p) radG0).trans hradGT)
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans hdiv
    have hterm : ∀ i : Fin n, frameDerivNd F i (fun p => r2 p * g0 i p * radG0 p) z =
        2 * x i z * g0 i z * radG0 z + r2 z * h0 i i z * radG0 z +
          r2 z * g0 i z * (g0 i z + hx0 i z) := by
      intro i
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd (hr2S.mul (hgS i)))
        (differentiable_of_smooth_nd hradGS) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd hr2S)
          (differentiable_of_smooth_nd (hgS i)) z, hdr2 i z, hdradG i z]
      dsimp only [h0, g0]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, 2 * x i z * g0 i z * radG0 z) = 2 * (radG0 z * radG0 z) := by
      simp_rw [show ∀ i : Fin n, 2 * x i z * g0 i z * radG0 z =
        2 * radG0 z * (x i z * g0 i z) from fun i => by ring, ← Finset.mul_sum]
      change 2 * radG0 z * radG0 z = _; ring
    have h2 : (∑ i : Fin n, r2 z * h0 i i z * radG0 z) = r2 z * lap0 z * radG0 z := by
      simp_rw [show ∀ i : Fin n, r2 z * h0 i i z * radG0 z =
        r2 z * radG0 z * h0 i i z from fun i => by ring, ← Finset.mul_sum]
      change r2 z * radG0 z * lap0 z = _; ring
    have h3 : (∑ i : Fin n, r2 z * g0 i z * (g0 i z + hx0 i z)) =
        (∑ i : Fin n, r2 z * g0 i z * g0 i z) + ∑ i : Fin n, r2 z * g0 i z * hx0 i z := by
      simp_rw [show ∀ i : Fin n, r2 z * g0 i z * (g0 i z + hx0 i z) =
        r2 z * g0 i z * g0 i z + r2 z * g0 i z * hx0 i z from fun i => by ring,
        Finset.sum_add_distrib]
    rw [h1, h2, h3]
    ring
  have hk12 : ((n : ℝ) + 2) * M.r2 + 2 * M.rH3 = 0 := by
    rw [hr2_eq, hrH3, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hInt_mul hradGS hradGS hradGC).const_mul _)
        ((hInt_mul hradGS hhxxS hhxxC).const_mul _)]
    have hdiv := setIntegral_frameDiv_eq_zero F (fun i z => x i z * (radG0 z * radG0 z))
      (fun i => (hxS i).mul (hradGS.mul hradGS)) (fun i => (hradGC.mul_left).mul_left)
      (fun i => (tsupport_mul_right_subset_nd (x i) _).trans
        ((tsupport_mul_right_subset_nd radG0 radG0).trans hradGT))
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans hdiv
    have hterm : ∀ i : Fin n, frameDerivNd F i (fun p => x i p * (radG0 p * radG0 p)) z =
        radG0 z * radG0 z + 2 * x i z * radG0 z * (g0 i z + hx0 i z) := by
      intro i
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd (hxS i))
        (differentiable_of_smooth_nd (hradGS.mul hradGS)) z, hdx i i z, if_pos rfl,
        frameDerivNd_mul F i (differentiable_of_smooth_nd hradGS)
          (differentiable_of_smooth_nd hradGS) z, hdradG i z]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h1 : (∑ i : Fin n, 2 * x i z * radG0 z * (g0 i z + hx0 i z)) =
        2 * (radG0 z * radG0 z) + 2 * (radG0 z * hxx0 z) := by
      simp_rw [show ∀ i : Fin n, 2 * x i z * radG0 z * (g0 i z + hx0 i z) =
        2 * radG0 z * (x i z * g0 i z) + 2 * radG0 z * (x i z * hx0 i z) from fun i => by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [radG0, hxx0]; ring
    rw [h1]
    ring
  have hk13 : M.a0 - M.f0 = 0 := by
    rw [ha0, hf0, ← integral_sub (hInt_mul hlapS hlapS hlapC) (hInt_sum2 hhS hhS hhC)]
    have hdiv := setIntegral_frameDiv_eq_zero F
      (fun i z => ∑ j : Fin n, (h0 i j z * g0 j z - h0 j j z * g0 i z))
      (fun i => ContDiff.sum (fun j _ => ((hhS i j).mul (hgS j)).sub ((hhS j j).mul (hgS i))))
      (fun i => hasCompactSupport_sum_nd _ (fun j =>
        ((hgC j).mul_left).sub ((hgC i).mul_left)))
      (fun i => tsupport_sum_subset_nd _ (fun j =>
        (tsupport_sub _ _).trans (Set.union_subset
          ((tsupport_mul_right_subset_nd (h0 i j) (g0 j)).trans (hgT j))
          ((tsupport_mul_right_subset_nd (h0 j j) (g0 i)).trans (hgT i)))))
    have hzero : (∫ z in Ω, ∑ i : Fin n,
        frameDerivNd F i (fun p => ∑ j : Fin n, (h0 i j p * g0 j p - h0 j j p * g0 i p)) z) = 0 :=
      hdiv
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans (by rw [integral_neg, neg_eq_zero]; exact hzero)
    have hterm : ∀ i : Fin n,
        frameDerivNd F i (fun p => ∑ j : Fin n, (h0 i j p * g0 j p - h0 j j p * g0 i p)) z =
          ∑ j : Fin n, (frameDerivNd F i (h0 i j) z * g0 j z + h0 i j z * h0 i j z -
            (frameDerivNd F i (h0 j j) z * g0 i z + h0 j j z * h0 i i z)) := by
      intro i
      rw [frameDerivNd_sum F i _ (fun j => differentiable_of_smooth_nd
        (((hhS i j).mul (hgS j)).sub ((hhS j j).mul (hgS i)))) z]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [frameDerivNd_sub F i (differentiable_of_smooth_nd ((hhS i j).mul (hgS j)))
        (differentiable_of_smooth_nd ((hhS j j).mul (hgS i))) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd (hhS i j))
          (differentiable_of_smooth_nd (hgS j)) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd (hhS j j))
          (differentiable_of_smooth_nd (hgS i)) z]
    simp_rw [hterm]
    have h3rd : (∑ i : Fin n, ∑ j : Fin n, frameDerivNd F i (h0 i j) z * g0 j z) =
        ∑ i : Fin n, ∑ j : Fin n, frameDerivNd F i (h0 j j) z * g0 i z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
      have hcomm : frameDerivNd F i (h0 i j) z = frameDerivNd F j (h0 i i) z := by
        have h1 : h0 i j = h0 j i := funext (hhSymm i j)
        rw [h1]
        exact congrFun (frameDerivNd_comm F i j (hgS i)) z
      rw [hcomm]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h3rd]
    have hlap_sq : (∑ i : Fin n, ∑ j : Fin n, h0 j j z * h0 i i z) = lap0 z * lap0 z := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl
    rw [hlap_sq]
    ring
  have hk14 : 2 * M.rL1 + M.a2 - 2 * M.gHx1 - M.f2 = 0 := by
    rw [hrL1, ha2, hgHx1, hf2, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hInt_mul hlapS hradGS hradGC).const_mul _) (hInt_mul hlapS (hr2S.mul hlapS) hlapC.mul_left),
      ← integral_sub (hInt_add ((hInt_mul hlapS hradGS hradGC).const_mul _)
        (hInt_mul hlapS (hr2S.mul hlapS) hlapC.mul_left)) ((hInt_sum hgS hhxS hhxC).const_mul _),
      ← integral_sub (hInt_sub (hInt_add ((hInt_mul hlapS hradGS hradGC).const_mul _)
        (hInt_mul hlapS (hr2S.mul hlapS) hlapC.mul_left)) ((hInt_sum hgS hhxS hhxC).const_mul _))
        (hInt_sum2 hhS (fun i j => hr2S.mul (hhS i j)) (fun i j => (hhC i j).mul_left))]
    have hdiv := setIntegral_frameDiv_eq_zero F
      (fun i z => r2 z * ∑ j : Fin n, (h0 i j z * g0 j z - h0 j j z * g0 i z))
      (fun i => hr2S.mul (ContDiff.sum (fun j _ => ((hhS i j).mul (hgS j)).sub ((hhS j j).mul (hgS i)))))
      (fun i => (hasCompactSupport_sum_nd _ (fun j =>
        ((hgC j).mul_left).sub ((hgC i).mul_left))).mul_left)
      (fun i => (tsupport_mul_right_subset_nd r2 _).trans (tsupport_sum_subset_nd _ (fun j =>
        (tsupport_sub _ _).trans (Set.union_subset
          ((tsupport_mul_right_subset_nd (h0 i j) (g0 j)).trans (hgT j))
          ((tsupport_mul_right_subset_nd (h0 j j) (g0 i)).trans (hgT i))))))
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans (by rw [integral_neg, neg_eq_zero]; exact hdiv)
    have hInnerS : ∀ i, ContDiff ℝ smoothOrder
        (fun p => ∑ j : Fin n, (h0 i j p * g0 j p - h0 j j p * g0 i p)) := fun i =>
      ContDiff.sum (fun j _ => ((hhS i j).mul (hgS j)).sub ((hhS j j).mul (hgS i)))
    have hterm : ∀ i : Fin n,
        frameDerivNd F i (fun p => r2 p * ∑ j : Fin n, (h0 i j p * g0 j p - h0 j j p * g0 i p)) z =
          2 * x i z * (∑ j : Fin n, (h0 i j z * g0 j z - h0 j j z * g0 i z)) +
            r2 z * ∑ j : Fin n, (frameDerivNd F i (h0 i j) z * g0 j z + h0 i j z * h0 i j z -
              (frameDerivNd F i (h0 j j) z * g0 i z + h0 j j z * h0 i i z)) := by
      intro i
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd hr2S)
        (differentiable_of_smooth_nd (hInnerS i)) z, hdr2 i z,
        frameDerivNd_sum F i _ (fun j => differentiable_of_smooth_nd
          (((hhS i j).mul (hgS j)).sub ((hhS j j).mul (hgS i)))) z]
      congr 2
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [frameDerivNd_sub F i (differentiable_of_smooth_nd ((hhS i j).mul (hgS j)))
        (differentiable_of_smooth_nd ((hhS j j).mul (hgS i))) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd (hhS i j))
          (differentiable_of_smooth_nd (hgS j)) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd (hhS j j))
          (differentiable_of_smooth_nd (hgS i)) z]
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, 2 * x i z * ∑ j : Fin n, (h0 i j z * g0 j z - h0 j j z * g0 i z)) =
        2 * (∑ j : Fin n, g0 j z * hx0 j z) - 2 * (lap0 z * radG0 z) := by
      simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      have ha : (∑ i : Fin n, ∑ j : Fin n, 2 * x i z * (h0 i j z * g0 j z)) =
          2 * ∑ j : Fin n, g0 j z * hx0 j z := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [hx0, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hhSymm i j z]; ring
      have hb : (∑ i : Fin n, ∑ j : Fin n, 2 * x i z * (h0 j j z * g0 i z)) =
          2 * (lap0 z * radG0 z) := by
        simp_rw [show ∀ i j : Fin n, 2 * x i z * (h0 j j z * g0 i z) =
          2 * (x i z * g0 i z) * h0 j j z from fun i j => by ring,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        change 2 * radG0 z * lap0 z = _; ring
      rw [ha, hb, Finset.mul_sum]
    have h3rd : (∑ i : Fin n, ∑ j : Fin n, frameDerivNd F i (h0 i j) z * g0 j z) =
        ∑ i : Fin n, ∑ j : Fin n, frameDerivNd F i (h0 j j) z * g0 i z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
      have hcomm : frameDerivNd F i (h0 i j) z = frameDerivNd F j (h0 i i) z := by
        have h1' : h0 i j = h0 j i := funext (hhSymm i j)
        rw [h1']
        exact congrFun (frameDerivNd_comm F i j (hgS i)) z
      rw [hcomm]
    have h2 : (∑ i : Fin n, r2 z * ∑ j : Fin n,
        (frameDerivNd F i (h0 i j) z * g0 j z + h0 i j z * h0 i j z -
          (frameDerivNd F i (h0 j j) z * g0 i z + h0 j j z * h0 i i z))) =
        (∑ i : Fin n, ∑ j : Fin n, h0 i j z * (r2 z * h0 i j z)) - lap0 z * (r2 z * lap0 z) := by
      rw [← Finset.mul_sum]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [h3rd]
      have hlap_sq : (∑ i : Fin n, ∑ j : Fin n, h0 j j z * h0 i i z) = lap0 z * lap0 z := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl
      rw [hlap_sq, Finset.mul_sum]
      have hF2 : r2 z * (∑ i : Fin n, ∑ j : Fin n, h0 i j z * h0 i j z) =
          ∑ i : Fin n, ∑ j : Fin n, h0 i j z * (r2 z * h0 i j z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      have hL2 : r2 z * (∑ i : Fin n, lap0 z * h0 i i z) = lap0 z * (r2 z * lap0 z) := by
        rw [← Finset.mul_sum]
        change r2 z * (lap0 z * lap0 z) = _
        ring
      rw [mul_sub, mul_add, mul_add, hF2, hL2]; ring
    rw [h1, h2]
    ring
  have hk15 : (n : ℝ) * M.rL1 + M.b2a - M.gHx1 - M.b2b = 0 := by
    rw [hrL1, hb2a, hgHx1, hb2b, ← integral_const_mul,
      ← integral_add ((hInt_mul hlapS hradGS hradGC).const_mul _) (hInt_mul hlapS hhxxS hhxxC),
      ← integral_sub (hInt_add ((hInt_mul hlapS hradGS hradGC).const_mul _)
        (hInt_mul hlapS hhxxS hhxxC)) (hInt_sum hgS hhxS hhxC),
      ← integral_sub (hInt_sub (hInt_add ((hInt_mul hlapS hradGS hradGC).const_mul _)
        (hInt_mul hlapS hhxxS hhxxC)) (hInt_sum hgS hhxS hhxC)) (hInt_sum hhxS hhxS hhxC)]
    have hdiv := setIntegral_frameDiv_eq_zero F
      (fun i z => ∑ j : Fin n, (x j z * h0 i j z * radG0 z - x i z * h0 j j z * radG0 z))
      (fun i => ContDiff.sum (fun j _ =>
        (((hxS j).mul (hhS i j)).mul hradGS).sub (((hxS i).mul (hhS j j)).mul hradGS)))
      (fun i => hasCompactSupport_sum_nd _ (fun j =>
        (hradGC.mul_left).sub (hradGC.mul_left)))
      (fun i => tsupport_sum_subset_nd _ (fun j =>
        (tsupport_sub _ _).trans (Set.union_subset
          ((tsupport_mul_right_subset_nd _ radG0).trans hradGT)
          ((tsupport_mul_right_subset_nd _ radG0).trans hradGT))))
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans (by rw [integral_neg, neg_eq_zero]; exact hdiv)
    have hterm : ∀ i : Fin n,
        frameDerivNd F i (fun p => ∑ j : Fin n,
          (x j p * h0 i j p * radG0 p - x i p * h0 j j p * radG0 p)) z =
          ∑ j : Fin n,
            (((if i = j then (1 : ℝ) else 0) * h0 i j z * radG0 z +
              x j z * frameDerivNd F i (h0 i j) z * radG0 z +
              x j z * h0 i j z * (g0 i z + hx0 i z)) -
             (1 * h0 j j z * radG0 z +
              x i z * frameDerivNd F i (h0 j j) z * radG0 z +
              x i z * h0 j j z * (g0 i z + hx0 i z))) := by
      intro i
      rw [frameDerivNd_sum F i _ (fun j => differentiable_of_smooth_nd
        ((((hxS j).mul (hhS i j)).mul hradGS).sub (((hxS i).mul (hhS j j)).mul hradGS))) z]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [frameDerivNd_sub F i (differentiable_of_smooth_nd (((hxS j).mul (hhS i j)).mul hradGS))
        (differentiable_of_smooth_nd (((hxS i).mul (hhS j j)).mul hradGS)) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd ((hxS j).mul (hhS i j)))
          (differentiable_of_smooth_nd hradGS) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd (hxS j))
          (differentiable_of_smooth_nd (hhS i j)) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd ((hxS i).mul (hhS j j)))
          (differentiable_of_smooth_nd hradGS) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd (hxS i))
          (differentiable_of_smooth_nd (hhS j j)) z,
        hdx i j z, hdx i i z, if_pos rfl, hdradG i z]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h3rd : (∑ i : Fin n, ∑ j : Fin n, x j z * frameDerivNd F i (h0 i j) z * radG0 z) =
        ∑ i : Fin n, ∑ j : Fin n, x i z * frameDerivNd F i (h0 j j) z * radG0 z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
      have hcomm : frameDerivNd F i (h0 i j) z = frameDerivNd F j (h0 i i) z := by
        have h1' : h0 i j = h0 j i := funext (hhSymm i j)
        rw [h1']
        exact congrFun (frameDerivNd_comm F i j (hgS i)) z
      rw [hcomm]
    rw [h3rd]
    have hA1 : (∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * h0 i j z * radG0 z) =
        lap0 z * radG0 z := by
      simp [lap0, Finset.sum_mul]
    have hA2 : (∑ i : Fin n, ∑ j : Fin n, x j z * h0 i j z * (g0 i z + hx0 i z)) =
        (∑ i : Fin n, g0 i z * hx0 i z) + ∑ i : Fin n, hx0 i z * hx0 i z := by
      have hi : ∀ i : Fin n, (∑ j : Fin n, x j z * h0 i j z * (g0 i z + hx0 i z)) =
          g0 i z * hx0 i z + hx0 i z * hx0 i z := by
        intro i
        rw [← Finset.sum_mul]
        change hx0 i z * (g0 i z + hx0 i z) = _
        ring
      simp_rw [hi, Finset.sum_add_distrib]
    have hB1 : (∑ i : Fin n, ∑ j : Fin n, 1 * h0 j j z * radG0 z) =
        (n : ℝ) * (lap0 z * radG0 z) := by
      simp_rw [one_mul, ← Finset.sum_mul]
      simp [lap0]
      ring
    have hB2 : (∑ i : Fin n, ∑ j : Fin n, x i z * h0 j j z * (g0 i z + hx0 i z)) =
        lap0 z * radG0 z + lap0 z * hxx0 z := by
      simp_rw [show ∀ i j : Fin n, x i z * h0 j j z * (g0 i z + hx0 i z) =
        (x i z * g0 i z + x i z * hx0 i z) * h0 j j z from fun i j => by ring,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib]
      change (radG0 z + hxx0 z) * lap0 z = _
      ring
    rw [hA1, hA2, hB1, hB2]
    ring
  have hk16 : ((n : ℝ) + 1) * M.uL2 + M.rL3 - 2 * M.uH2 - M.gHx3 = 0 := by
    rw [huL2, hrL3, huH2, hgHx3, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hInt_mul (hr2S.mul huS) hlapS hlapC).const_mul _)
        (hInt_mul (hr2S.mul hlapS) hradGS hradGC),
      ← integral_sub (hInt_add ((hInt_mul (hr2S.mul huS) hlapS hlapC).const_mul _)
        (hInt_mul (hr2S.mul hlapS) hradGS hradGC)) ((hInt_mul huS hhxxS hhxxC).const_mul _),
      ← integral_sub (hInt_sub (hInt_add ((hInt_mul (hr2S.mul huS) hlapS hlapC).const_mul _)
        (hInt_mul (hr2S.mul hlapS) hradGS hradGC)) ((hInt_mul huS hhxxS hhxxC).const_mul _))
        (hInt_sum (fun i => hr2S.mul (hgS i)) hhxS hhxC)]
    have hdiv := setIntegral_frameDiv_eq_zero F
      (fun i z => ∑ j : Fin n, (r2 z * u0 z * x j z * h0 i j z - r2 z * u0 z * x i z * h0 j j z))
      (fun i => ContDiff.sum (fun j _ =>
        (((hr2S.mul huS).mul (hxS j)).mul (hhS i j)).sub
          (((hr2S.mul huS).mul (hxS i)).mul (hhS j j))))
      (fun i => hasCompactSupport_sum_nd _ (fun j =>
        ((hhC i j).mul_left).sub ((hhC j j).mul_left)))
      (fun i => tsupport_sum_subset_nd _ (fun j =>
        (tsupport_sub _ _).trans (Set.union_subset
          ((tsupport_mul_right_subset_nd _ (h0 i j)).trans (hhT i j))
          ((tsupport_mul_right_subset_nd _ (h0 j j)).trans (hhT j j)))))
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans (by rw [integral_neg, neg_eq_zero]; exact hdiv)
    have hterm : ∀ i : Fin n,
        frameDerivNd F i (fun p => ∑ j : Fin n,
          (r2 p * u0 p * x j p * h0 i j p - r2 p * u0 p * x i p * h0 j j p)) z =
          ∑ j : Fin n,
            (((2 * x i z * u0 z * x j z + r2 z * g0 i z * x j z +
                r2 z * u0 z * (if i = j then (1 : ℝ) else 0)) * h0 i j z +
                r2 z * u0 z * x j z * frameDerivNd F i (h0 i j) z) -
             ((2 * x i z * u0 z * x i z + r2 z * g0 i z * x i z +
                r2 z * u0 z * 1) * h0 j j z +
                r2 z * u0 z * x i z * frameDerivNd F i (h0 j j) z)) := by
      intro i
      rw [frameDerivNd_sum F i _ (fun j => differentiable_of_smooth_nd
        ((((hr2S.mul huS).mul (hxS j)).mul (hhS i j)).sub
          (((hr2S.mul huS).mul (hxS i)).mul (hhS j j)))) z]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [frameDerivNd_sub F i (differentiable_of_smooth_nd (((hr2S.mul huS).mul (hxS j)).mul (hhS i j)))
        (differentiable_of_smooth_nd (((hr2S.mul huS).mul (hxS i)).mul (hhS j j))) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd ((hr2S.mul huS).mul (hxS j)))
          (differentiable_of_smooth_nd (hhS i j)) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd (hr2S.mul huS))
          (differentiable_of_smooth_nd (hxS j)) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd hr2S)
          (differentiable_of_smooth_nd huS) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd ((hr2S.mul huS).mul (hxS i)))
          (differentiable_of_smooth_nd (hhS j j)) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd (hr2S.mul huS))
          (differentiable_of_smooth_nd (hxS i)) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd hr2S)
          (differentiable_of_smooth_nd huS) z,
        hdr2 i z, hdx i j z, hdx i i z, if_pos rfl]
      dsimp only [g0]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h3rd : (∑ i : Fin n, ∑ j : Fin n, r2 z * u0 z * x j z * frameDerivNd F i (h0 i j) z) =
        ∑ i : Fin n, ∑ j : Fin n, r2 z * u0 z * x i z * frameDerivNd F i (h0 j j) z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
      have hcomm : frameDerivNd F i (h0 i j) z = frameDerivNd F j (h0 i i) z := by
        have h1' : h0 i j = h0 j i := funext (hhSymm i j)
        rw [h1']
        exact congrFun (frameDerivNd_comm F i j (hgS i)) z
      rw [hcomm]
    rw [h3rd]
    have hA : (∑ i : Fin n, ∑ j : Fin n,
        (2 * x i z * u0 z * x j z + r2 z * g0 i z * x j z +
          r2 z * u0 z * (if i = j then (1 : ℝ) else 0)) * h0 i j z) =
        2 * (u0 z * hxx0 z) + (∑ i : Fin n, (r2 z * g0 i z) * hx0 i z) + r2 z * u0 z * lap0 z := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hA1 : (∑ i : Fin n, ∑ j : Fin n, 2 * x i z * u0 z * x j z * h0 i j z) =
          2 * (u0 z * hxx0 z) := by
        simp_rw [show ∀ i j : Fin n, 2 * x i z * u0 z * x j z * h0 i j z =
          2 * u0 z * (x i z * (x j z * h0 i j z)) from fun i j => by ring,
          ← Finset.mul_sum]
        change 2 * u0 z * hxx0 z = _; ring
      have hA2 : (∑ i : Fin n, ∑ j : Fin n, r2 z * g0 i z * x j z * h0 i j z) =
          ∑ i : Fin n, (r2 z * g0 i z) * hx0 i z := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp_rw [show ∀ j : Fin n, r2 z * g0 i z * x j z * h0 i j z =
          (r2 z * g0 i z) * (x j z * h0 i j z) from fun j => by ring, ← Finset.mul_sum]
        rfl
      have hA3 : (∑ i : Fin n, ∑ j : Fin n, r2 z * u0 z * (if i = j then (1 : ℝ) else 0) * h0 i j z) =
          r2 z * u0 z * lap0 z := by
        simp [lap0, Finset.mul_sum]
      rw [hA1, hA2, hA3]
    have hB : (∑ i : Fin n, ∑ j : Fin n,
        (2 * x i z * u0 z * x i z + r2 z * g0 i z * x i z + r2 z * u0 z * 1) * h0 j j z) =
        2 * (r2 z * u0 z * lap0 z) + (r2 z * lap0 z) * radG0 z + (n : ℝ) * (r2 z * u0 z * lap0 z) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [Finset.sum_add_distrib]
      have hB1 : (∑ i : Fin n, 2 * x i z * u0 z * x i z) = 2 * r2 z * u0 z := by
        simp_rw [show ∀ i : Fin n, 2 * x i z * u0 z * x i z =
          2 * u0 z * (x i z) ^ 2 from fun i => by ring, ← Finset.mul_sum]
        change 2 * u0 z * r2 z = _; ring
      have hB2 : (∑ i : Fin n, r2 z * g0 i z * x i z) = r2 z * radG0 z := by
        simp_rw [show ∀ i : Fin n, r2 z * g0 i z * x i z =
          r2 z * (x i z * g0 i z) from fun i => by ring, ← Finset.mul_sum]
        rfl
      have hB3 : (∑ i : Fin n, r2 z * u0 z * 1) = (n : ℝ) * (r2 z * u0 z) := by
        simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hB1, hB2, hB3]
      change (2 * r2 z * u0 z + r2 z * radG0 z + (n : ℝ) * (r2 z * u0 z)) * lap0 z = _
      ring
    rw [hA, hB]
    ring
  have hk17 : 4 * M.rL3 + M.a4 - 4 * M.gHx3 - M.f4 = 0 := by
    rw [hrL3, ha4, hgHx3, hf4, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hInt_mul (hr2S.mul hlapS) hradGS hradGC).const_mul _)
        (hInt_mul (hr2S.mul hlapS) (hr2S.mul hlapS) hlapC.mul_left),
      ← integral_sub (hInt_add ((hInt_mul (hr2S.mul hlapS) hradGS hradGC).const_mul _)
        (hInt_mul (hr2S.mul hlapS) (hr2S.mul hlapS) hlapC.mul_left))
        ((hInt_sum (fun i => hr2S.mul (hgS i)) hhxS hhxC).const_mul _),
      ← integral_sub (hInt_sub (hInt_add ((hInt_mul (hr2S.mul hlapS) hradGS hradGC).const_mul _)
        (hInt_mul (hr2S.mul hlapS) (hr2S.mul hlapS) hlapC.mul_left))
        ((hInt_sum (fun i => hr2S.mul (hgS i)) hhxS hhxC).const_mul _))
        (hInt_sum2 (fun i j => hr2S.mul (hhS i j)) (fun i j => hr2S.mul (hhS i j))
          (fun i j => (hhC i j).mul_left))]
    have hdiv := setIntegral_frameDiv_eq_zero F
      (fun i z => r2 z * r2 z * ∑ j : Fin n, (h0 i j z * g0 j z - h0 j j z * g0 i z))
      (fun i => (hr2S.mul hr2S).mul
        (ContDiff.sum (fun j _ => ((hhS i j).mul (hgS j)).sub ((hhS j j).mul (hgS i)))))
      (fun i => (hasCompactSupport_sum_nd _ (fun j =>
        ((hgC j).mul_left).sub ((hgC i).mul_left))).mul_left)
      (fun i => (tsupport_mul_right_subset_nd (fun p => r2 p * r2 p) _).trans
        (tsupport_sum_subset_nd _ (fun j =>
          (tsupport_sub _ _).trans (Set.union_subset
            ((tsupport_mul_right_subset_nd (h0 i j) (g0 j)).trans (hgT j))
            ((tsupport_mul_right_subset_nd (h0 j j) (g0 i)).trans (hgT i))))))
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans (by rw [integral_neg, neg_eq_zero]; exact hdiv)
    have hInnerS : ∀ i, ContDiff ℝ smoothOrder
        (fun p => ∑ j : Fin n, (h0 i j p * g0 j p - h0 j j p * g0 i p)) := fun i =>
      ContDiff.sum (fun j _ => ((hhS i j).mul (hgS j)).sub ((hhS j j).mul (hgS i)))
    have hterm : ∀ i : Fin n,
        frameDerivNd F i (fun p => r2 p * r2 p * ∑ j : Fin n, (h0 i j p * g0 j p - h0 j j p * g0 i p)) z =
          4 * r2 z * x i z * (∑ j : Fin n, (h0 i j z * g0 j z - h0 j j z * g0 i z)) +
            r2 z * r2 z * ∑ j : Fin n, (frameDerivNd F i (h0 i j) z * g0 j z + h0 i j z * h0 i j z -
              (frameDerivNd F i (h0 j j) z * g0 i z + h0 j j z * h0 i i z)) := by
      intro i
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd (hr2S.mul hr2S))
        (differentiable_of_smooth_nd (hInnerS i)) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd hr2S)
          (differentiable_of_smooth_nd hr2S) z, hdr2 i z,
        frameDerivNd_sum F i _ (fun j => differentiable_of_smooth_nd
          (((hhS i j).mul (hgS j)).sub ((hhS j j).mul (hgS i)))) z]
      have hd : ∑ j : Fin n, frameDerivNd F i (fun p => h0 i j p * g0 j p - h0 j j p * g0 i p) z =
          ∑ j : Fin n, (frameDerivNd F i (h0 i j) z * g0 j z + h0 i j z * h0 i j z -
            (frameDerivNd F i (h0 j j) z * g0 i z + h0 j j z * h0 i i z)) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [frameDerivNd_sub F i (differentiable_of_smooth_nd ((hhS i j).mul (hgS j)))
          (differentiable_of_smooth_nd ((hhS j j).mul (hgS i))) z,
          frameDerivNd_mul F i (differentiable_of_smooth_nd (hhS i j))
            (differentiable_of_smooth_nd (hgS j)) z,
          frameDerivNd_mul F i (differentiable_of_smooth_nd (hhS j j))
            (differentiable_of_smooth_nd (hgS i)) z]
      rw [hd]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, 4 * r2 z * x i z * ∑ j : Fin n, (h0 i j z * g0 j z - h0 j j z * g0 i z)) =
        4 * (∑ j : Fin n, (r2 z * g0 j z) * hx0 j z) - 4 * ((r2 z * lap0 z) * radG0 z) := by
      simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      have ha : (∑ i : Fin n, ∑ j : Fin n, 4 * r2 z * x i z * (h0 i j z * g0 j z)) =
          4 * ∑ j : Fin n, (r2 z * g0 j z) * hx0 j z := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [hx0, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hhSymm i j z]; ring
      have hb : (∑ i : Fin n, ∑ j : Fin n, 4 * r2 z * x i z * (h0 j j z * g0 i z)) =
          4 * ((r2 z * lap0 z) * radG0 z) := by
        simp_rw [show ∀ i j : Fin n, 4 * r2 z * x i z * (h0 j j z * g0 i z) =
          4 * r2 z * (x i z * g0 i z) * h0 j j z from fun i j => by ring,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        change 4 * r2 z * radG0 z * lap0 z = _; ring
      rw [ha, hb, Finset.mul_sum]
    have h3rd : (∑ i : Fin n, ∑ j : Fin n, frameDerivNd F i (h0 i j) z * g0 j z) =
        ∑ i : Fin n, ∑ j : Fin n, frameDerivNd F i (h0 j j) z * g0 i z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
      have hcomm : frameDerivNd F i (h0 i j) z = frameDerivNd F j (h0 i i) z := by
        have h1' : h0 i j = h0 j i := funext (hhSymm i j)
        rw [h1']
        exact congrFun (frameDerivNd_comm F i j (hgS i)) z
      rw [hcomm]
    have h2 : (∑ i : Fin n, r2 z * r2 z * ∑ j : Fin n,
        (frameDerivNd F i (h0 i j) z * g0 j z + h0 i j z * h0 i j z -
          (frameDerivNd F i (h0 j j) z * g0 i z + h0 j j z * h0 i i z))) =
        (∑ i : Fin n, ∑ j : Fin n, (r2 z * h0 i j z) * (r2 z * h0 i j z)) -
          (r2 z * lap0 z) * (r2 z * lap0 z) := by
      rw [← Finset.mul_sum]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [h3rd]
      have hlap_sq : (∑ i : Fin n, ∑ j : Fin n, h0 j j z * h0 i i z) = lap0 z * lap0 z := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl
      rw [hlap_sq, Finset.mul_sum]
      have hF4 : r2 z * r2 z * (∑ i : Fin n, ∑ j : Fin n, h0 i j z * h0 i j z) =
          ∑ i : Fin n, ∑ j : Fin n, (r2 z * h0 i j z) * (r2 z * h0 i j z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      have hL4 : r2 z * r2 z * (∑ i : Fin n, lap0 z * h0 i i z) = (r2 z * lap0 z) * (r2 z * lap0 z) := by
        rw [← Finset.mul_sum]
        change r2 z * r2 z * (lap0 z * lap0 z) = _
        ring
      rw [mul_sub, mul_add, mul_add, hF4, hL4]; ring
    rw [h1, h2]
    ring
  have hk18 : ((n : ℝ) + 2) * M.rL3 + M.b4a - 2 * M.rH3 - M.gHx3 - M.b4b = 0 := by
    rw [hrL3, hb4a, hrH3, hgHx3, hb4b, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hInt_mul (hr2S.mul hlapS) hradGS hradGC).const_mul _)
        (hInt_mul (hr2S.mul hlapS) hhxxS hhxxC),
      ← integral_sub (hInt_add ((hInt_mul (hr2S.mul hlapS) hradGS hradGC).const_mul _)
        (hInt_mul (hr2S.mul hlapS) hhxxS hhxxC)) ((hInt_mul hradGS hhxxS hhxxC).const_mul _),
      ← integral_sub (hInt_sub (hInt_add ((hInt_mul (hr2S.mul hlapS) hradGS hradGC).const_mul _)
        (hInt_mul (hr2S.mul hlapS) hhxxS hhxxC)) ((hInt_mul hradGS hhxxS hhxxC).const_mul _))
        (hInt_sum (fun i => hr2S.mul (hgS i)) hhxS hhxC),
      ← integral_sub (hInt_sub (hInt_sub (hInt_add ((hInt_mul (hr2S.mul hlapS) hradGS hradGC).const_mul _)
        (hInt_mul (hr2S.mul hlapS) hhxxS hhxxC)) ((hInt_mul hradGS hhxxS hhxxC).const_mul _))
        (hInt_sum (fun i => hr2S.mul (hgS i)) hhxS hhxC))
        (hInt_sum (fun i => hr2S.mul (hhxS i)) hhxS hhxC)]
    have hdiv := setIntegral_frameDiv_eq_zero F
      (fun i z => r2 z * ∑ j : Fin n, (x j z * h0 i j z * radG0 z - x i z * h0 j j z * radG0 z))
      (fun i => hr2S.mul (ContDiff.sum (fun j _ =>
        (((hxS j).mul (hhS i j)).mul hradGS).sub (((hxS i).mul (hhS j j)).mul hradGS))))
      (fun i => (hasCompactSupport_sum_nd _ (fun j =>
        (hradGC.mul_left).sub (hradGC.mul_left))).mul_left)
      (fun i => (tsupport_mul_right_subset_nd r2 _).trans (tsupport_sum_subset_nd _ (fun j =>
        (tsupport_sub _ _).trans (Set.union_subset
          ((tsupport_mul_right_subset_nd _ radG0).trans hradGT)
          ((tsupport_mul_right_subset_nd _ radG0).trans hradGT)))))
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans (by rw [integral_neg, neg_eq_zero]; exact hdiv)
    have hInnerS : ∀ i, ContDiff ℝ smoothOrder
        (fun p => ∑ j : Fin n, (x j p * h0 i j p * radG0 p - x i p * h0 j j p * radG0 p)) :=
      fun i => ContDiff.sum (fun j _ =>
        (((hxS j).mul (hhS i j)).mul hradGS).sub (((hxS i).mul (hhS j j)).mul hradGS))
    have hterm : ∀ i : Fin n,
        frameDerivNd F i (fun p => r2 p * ∑ j : Fin n,
          (x j p * h0 i j p * radG0 p - x i p * h0 j j p * radG0 p)) z =
          2 * x i z * (∑ j : Fin n, (x j z * h0 i j z * radG0 z - x i z * h0 j j z * radG0 z)) +
            r2 z * ∑ j : Fin n,
              (((if i = j then (1 : ℝ) else 0) * h0 i j z * radG0 z +
                x j z * frameDerivNd F i (h0 i j) z * radG0 z +
                x j z * h0 i j z * (g0 i z + hx0 i z)) -
               (1 * h0 j j z * radG0 z +
                x i z * frameDerivNd F i (h0 j j) z * radG0 z +
                x i z * h0 j j z * (g0 i z + hx0 i z))) := by
      intro i
      rw [frameDerivNd_mul F i (differentiable_of_smooth_nd hr2S)
        (differentiable_of_smooth_nd (hInnerS i)) z, hdr2 i z,
        frameDerivNd_sum F i _ (fun j => differentiable_of_smooth_nd
          ((((hxS j).mul (hhS i j)).mul hradGS).sub (((hxS i).mul (hhS j j)).mul hradGS))) z]
      congr 2
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [frameDerivNd_sub F i (differentiable_of_smooth_nd (((hxS j).mul (hhS i j)).mul hradGS))
        (differentiable_of_smooth_nd (((hxS i).mul (hhS j j)).mul hradGS)) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd ((hxS j).mul (hhS i j)))
          (differentiable_of_smooth_nd hradGS) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd (hxS j))
          (differentiable_of_smooth_nd (hhS i j)) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd ((hxS i).mul (hhS j j)))
          (differentiable_of_smooth_nd hradGS) z,
        frameDerivNd_mul F i (differentiable_of_smooth_nd (hxS i))
          (differentiable_of_smooth_nd (hhS j j)) z,
        hdx i j z, hdx i i z, if_pos rfl, hdradG i z]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, 2 * x i z * ∑ j : Fin n,
        (x j z * h0 i j z * radG0 z - x i z * h0 j j z * radG0 z)) =
        2 * (radG0 z * hxx0 z) - 2 * ((r2 z * lap0 z) * radG0 z) := by
      simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      have ha : (∑ i : Fin n, ∑ j : Fin n, 2 * x i z * (x j z * h0 i j z * radG0 z)) =
          2 * (radG0 z * hxx0 z) := by
        simp_rw [show ∀ i j : Fin n, 2 * x i z * (x j z * h0 i j z * radG0 z) =
          2 * radG0 z * (x i z * (x j z * h0 i j z)) from fun i j => by ring,
          ← Finset.mul_sum]
        change 2 * radG0 z * hxx0 z = _; ring
      have hb : (∑ i : Fin n, ∑ j : Fin n, 2 * x i z * (x i z * h0 j j z * radG0 z)) =
          2 * ((r2 z * lap0 z) * radG0 z) := by
        simp_rw [show ∀ i j : Fin n, 2 * x i z * (x i z * h0 j j z * radG0 z) =
          2 * radG0 z * ((x i z) ^ 2 * h0 j j z) from fun i j => by ring,
          ← Finset.mul_sum]
        rw [← Finset.sum_mul]
        change 2 * radG0 z * (r2 z * lap0 z) = _; ring
      rw [ha, hb]
    have h3rd : (∑ i : Fin n, ∑ j : Fin n, x j z * frameDerivNd F i (h0 i j) z * radG0 z) =
        ∑ i : Fin n, ∑ j : Fin n, x i z * frameDerivNd F i (h0 j j) z * radG0 z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
      have hcomm : frameDerivNd F i (h0 i j) z = frameDerivNd F j (h0 i i) z := by
        have h1' : h0 i j = h0 j i := funext (hhSymm i j)
        rw [h1']
        exact congrFun (frameDerivNd_comm F i j (hgS i)) z
      rw [hcomm]
    have h2 : (∑ i : Fin n, r2 z * ∑ j : Fin n,
        (((if i = j then (1 : ℝ) else 0) * h0 i j z * radG0 z +
          x j z * frameDerivNd F i (h0 i j) z * radG0 z +
          x j z * h0 i j z * (g0 i z + hx0 i z)) -
         (1 * h0 j j z * radG0 z +
          x i z * frameDerivNd F i (h0 j j) z * radG0 z +
          x i z * h0 j j z * (g0 i z + hx0 i z)))) =
        (∑ i : Fin n, (r2 z * g0 i z) * hx0 i z) + (∑ i : Fin n, (r2 z * hx0 i z) * hx0 i z) -
          (n : ℝ) * ((r2 z * lap0 z) * radG0 z) - (r2 z * lap0 z) * hxx0 z := by
      rw [← Finset.mul_sum]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [h3rd]
      have hA1 : (∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * h0 i j z * radG0 z) =
          lap0 z * radG0 z := by simp [lap0, Finset.sum_mul]
      have hA2 : (∑ i : Fin n, ∑ j : Fin n, x j z * h0 i j z * (g0 i z + hx0 i z)) =
          (∑ i : Fin n, g0 i z * hx0 i z) + ∑ i : Fin n, hx0 i z * hx0 i z := by
        have hi : ∀ i : Fin n, (∑ j : Fin n, x j z * h0 i j z * (g0 i z + hx0 i z)) =
            g0 i z * hx0 i z + hx0 i z * hx0 i z := by
          intro i; rw [← Finset.sum_mul]; change hx0 i z * (g0 i z + hx0 i z) = _; ring
        simp_rw [hi, Finset.sum_add_distrib]
      have hB1 : (∑ i : Fin n, ∑ j : Fin n, 1 * h0 j j z * radG0 z) =
          (n : ℝ) * (lap0 z * radG0 z) := by
        simp_rw [one_mul, ← Finset.sum_mul]; simp [lap0]; ring
      have hB2 : (∑ i : Fin n, ∑ j : Fin n, x i z * h0 j j z * (g0 i z + hx0 i z)) =
          lap0 z * radG0 z + lap0 z * hxx0 z := by
        simp_rw [show ∀ i j : Fin n, x i z * h0 j j z * (g0 i z + hx0 i z) =
          (x i z * g0 i z + x i z * hx0 i z) * h0 j j z from fun i j => by ring,
          ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib]
        change (radG0 z + hxx0 z) * lap0 z = _; ring
      rw [hA1, hA2, hB1, hB2]
      have hR2G : r2 z * (∑ i : Fin n, g0 i z * hx0 i z) =
          ∑ i : Fin n, (r2 z * g0 i z) * hx0 i z := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
      have hR2H : r2 z * (∑ i : Fin n, hx0 i z * hx0 i z) =
          ∑ i : Fin n, (r2 z * hx0 i z) * hx0 i z := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
      ring_nf at *
      linarith [hR2G, hR2H]
    rw [h1, h2]
    ring
  have hk19 : ((n : ℝ) - 1) * M.gHx1 + M.b2b - M.b2a = 0 := by
    linear_combination (n : ℝ) * hk10 - hk8 - hk15
  have hk20 : ((n : ℝ) + 1) * M.gHx3 - 2 * M.rH3 + M.b4b - M.b4a = 0 := by
    linear_combination ((n : ℝ) + 2) * hk11 - hk9 - 2 * hk12 - hk18
  simp only [kinematicFormsNd, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [evalForm31]; push_cast; linarith only [hk1]
  · dsimp only [evalForm31]; push_cast; linarith only [hk2]
  · dsimp only [evalForm31]; push_cast; linarith only [hk3]
  · dsimp only [evalForm31]; push_cast; linarith only [hk4]
  · dsimp only [evalForm31]; push_cast; linarith only [hk5]
  · dsimp only [evalForm31]; push_cast; linarith only [hk6]
  · dsimp only [evalForm31]; push_cast; linarith only [hk7]
  · dsimp only [evalForm31]; push_cast; linarith only [hk8]
  · dsimp only [evalForm31]; push_cast; linarith only [hk9]
  · dsimp only [evalForm31]; push_cast; linarith only [hk10]
  · dsimp only [evalForm31]; push_cast; linarith only [hk11]
  · dsimp only [evalForm31]; push_cast; linarith only [hk12]
  · dsimp only [evalForm31]; push_cast; linarith only [hk13]
  · dsimp only [evalForm31]; push_cast; linarith only [hk14]
  · dsimp only [evalForm31]; push_cast; linarith only [hk15]
  · dsimp only [evalForm31]; push_cast; linarith only [hk16]
  · dsimp only [evalForm31]; push_cast; linarith only [hk17]
  · dsimp only [evalForm31]; push_cast; linarith only [hk18]
  · dsimp only [evalForm31]; push_cast; linarith only [hk19]
  · dsimp only [evalForm31]; push_cast; linarith only [hk20]

/-! ### Part 5: `WeakEigenSystemNd` and `exists_normalFormMomentsNd` -/

/-- Minimal weak spectral datum on `H2ZeroNd n Ω` for either the buckling problem
(`kind = .buckling`: $\Delta^2 u = -\Lambda \Delta u$) or the clamped plate problem
(`kind = .plate`: $\Delta^2 u = \Gamma u$). -/
structure WeakEigenSystemNd (kind : ProblemKind) (n : ℕ) (Ω : Set (Eucl n)) where
  hn : 2 ≤ n
  firstEigenvalue : ℝ
  firstEigenfunction : H2ZeroNd n Ω
  firstEigenfunction_ne_zero : firstEigenfunction ≠ 0
  weak_first_equation :
    ∀ v : H2ZeroNd n Ω,
      aFormH2Nd Ω firstEigenfunction v = firstEigenvalue * bFormH2Nd Ω kind firstEigenfunction v
  secondEigenvalue : ℝ
  rayleigh_orthog :
    ∀ v : H2ZeroNd n Ω,
      bFormH2Nd Ω kind v firstEigenfunction = 0 →
      secondEigenvalue * bFormH2Nd Ω kind v v ≤ aFormH2Nd Ω v v

theorem WeakEigenSystemNd.firstEigenvalue_pos {kind : ProblemKind} {n : ℕ} {Ω : Set (Eucl n)}
    (hΩ : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd kind n Ω) :
    0 < sys.firstEigenvalue := by
  have hn := sys.hn
  have hn1 : 0 < n := by omega
  have ha : 0 < aFormH2Nd Ω sys.firstEigenfunction sys.firstEigenfunction :=
    aFormH2Nd_pos_of_ne_zero hn1 hΩ sys.firstEigenfunction_ne_zero
  have hb : 0 < bFormH2Nd Ω kind sys.firstEigenfunction sys.firstEigenfunction :=
    bFormH2Nd_pos_of_ne_zero hn1 hΩ kind sys.firstEigenfunction_ne_zero
  have heq := sys.weak_first_equation sys.firstEigenfunction
  nlinarith

noncomputable def bScaleNd : ProblemKind → ℝ → ℝ
  | .buckling, s => s⁻¹ ^ 2
  | .plate, _ => 1

theorem bScaleNd_pos (kind : ProblemKind) {s : ℝ} (hs : 0 < s) : 0 < bScaleNd kind s := by
  cases kind <;> simp [bScaleNd, hs]

theorem exists_normalForm_scale_nd (kind : ProblemKind) {lam1 : ℝ} (hlam1 : 0 < lam1)
    (lam2 : ℝ) :
    ∃ s : ℝ, 0 < s ∧
      (s⁻¹ ^ 4) * lam1 = bScaleNd kind s ∧
      (s⁻¹ ^ 4) * lam2 = (lam2 / lam1) * bScaleNd kind s := by
  cases kind with
  | buckling =>
    refine ⟨Real.sqrt lam1, Real.sqrt_pos.mpr hlam1, ?_, ?_⟩
    · have hsq : (Real.sqrt lam1) ^ 2 = lam1 := Real.sq_sqrt (le_of_lt hlam1)
      have hne : Real.sqrt lam1 ≠ 0 := (Real.sqrt_pos.mpr hlam1).ne'
      simp only [bScaleNd]
      field_simp [hne]
      nlinarith [hsq]
    · have hsq : (Real.sqrt lam1) ^ 2 = lam1 := Real.sq_sqrt (le_of_lt hlam1)
      have hne : Real.sqrt lam1 ≠ 0 := (Real.sqrt_pos.mpr hlam1).ne'
      simp only [bScaleNd]
      field_simp [hne, hlam1.ne']
      rw [hsq]; ring
  | plate =>
    let s := Real.sqrt (Real.sqrt lam1)
    have hs : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hlam1)
    have h4 : s ^ 4 = lam1 := by
      have h1 : s ^ 2 = Real.sqrt lam1 := Real.sq_sqrt (Real.sqrt_nonneg lam1)
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = (Real.sqrt lam1) ^ 2 := by rw [h1]
        _ = lam1 := Real.sq_sqrt (le_of_lt hlam1)
    refine ⟨s, hs, ?_, ?_⟩
    · simp only [bScaleNd]
      field_simp [hs.ne']
      linarith [h4]
    · simp only [bScaleNd]
      field_simp [hs.ne', hlam1.ne']
      rw [h4]; ring

private theorem aFormH2Nd_eq_scaled_inner {n : ℕ} {Ω : Set (Eucl n)}
    (hΩ : Bornology.IsBounded Ω) (F : FrameNd n) (f g : H2ZeroNd n Ω) :
    (F.scale⁻¹ ^ 4) * aFormH2Nd Ω f g =
      ⟪(mkJetFieldsNd Ω hΩ F f.1).lap, (mkJetFieldsNd Ω hΩ F g.1).lap⟫ := by
  have h1 : (mkJetFieldsNd Ω hΩ F f.1).lap = (F.scale⁻¹ * F.scale⁻¹) • laplacianJetNd f.1 := by
    simp only [mkJetFieldsNd, frameJetNd, laplacianJetNd, ← Finset.smul_sum, sq]
  have h2 : (mkJetFieldsNd Ω hΩ F g.1).lap = (F.scale⁻¹ * F.scale⁻¹) • laplacianJetNd g.1 := by
    simp only [mkJetFieldsNd, frameJetNd, laplacianJetNd, ← Finset.smul_sum, sq]
  rw [h1, h2, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  unfold aFormH2Nd aFormJetNd
  ring

private theorem bFormH2Nd_eq_scaled_inner {n : ℕ} {Ω : Set (Eucl n)}
    (hΩ : Bornology.IsBounded Ω) (kind : ProblemKind) (F : FrameNd n) (f g : H2ZeroNd n Ω) :
    bScaleNd kind F.scale * bFormH2Nd Ω kind f g =
      match kind with
      | .buckling => ∑ i : Fin n, ⟪(mkJetFieldsNd Ω hΩ F f.1).g i, (mkJetFieldsNd Ω hΩ F g.1).g i⟫
      | .plate => ⟪(mkJetFieldsNd Ω hΩ F f.1).u, (mkJetFieldsNd Ω hΩ F g.1).u⟫ := by
  cases kind with
  | buckling =>
    simp only [bScaleNd, bFormH2Nd, bFormJetNd, mkJetFieldsNd, frameJetNd,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← Finset.mul_sum]
    ring
  | plate =>
    simp only [bScaleNd, bFormH2Nd, bFormJetNd, mkJetFieldsNd, frameJetNd, one_mul]

private theorem mkJetFieldsNd_mulSmoothH2Nd_coord {n : ℕ} {Ω : Set (Eucl n)}
    (hΩ : Bornology.IsBounded Ω) (F : FrameNd n) (i : Fin n) (u : H2ZeroNd n Ω) :
    let jf := mkJetFieldsNd Ω hΩ F u.1
    let w := mulSmoothH2Nd hΩ (frameCoord F i) (contDiff_frameCoord F i) u
    let jfw := mkJetFieldsNd Ω hΩ F w.1
    (jfw.u = jf.xU i) ∧
    (∀ j, jfw.g j = (if j = i then jf.u else 0) + mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g j)) ∧
    (jfw.lap = (2 : ℝ) • jf.g i + jf.xLap i) := by
  intro jf w jfw
  have hwU : jfw.u = jf.xU i := by
    dsimp only [jfw, jf, w, mkJetFieldsNd, mulSmoothH2Nd]
    revert u
    apply h2ZeroNd_eq_of_smooth
      (continuous_frameJetNd_apply Ω F .u |>.comp (continuous_mulSmoothJetNd Ω hΩ _ _))
      ((mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous).continuous.comp
        (continuous_frameJetNd_apply Ω F .u))
    intro φ
    simp only [Function.comp_apply, frameJetNd, mulSmoothJetNd_smoothJetLpNd]
    rw [smoothJetLpNd_apply, smoothJetLpNd_apply,
      mulContLpNd_toLp hΩ _ (φ.memLp_rawDeriv .u)
        ((φ.mulSmooth (contDiff_frameCoord F i)).memLp_rawDeriv .u)]
    rfl
  have hwG : ∀ j, jfw.g j = (if j = i then jf.u else 0) +
      mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g j) := by
    intro j
    have hcontIf : Continuous (fun f : JetL2Nd n Ω => if j = i then frameJetNd Ω F f .u else 0) := by
      by_cases hji : j = i
      · simp [hji, continuous_frameJetNd_apply]
      · simp [hji, continuous_const]
    refine h2ZeroNd_eq_of_smooth
      (continuous_frameJetNd_apply Ω F (.grad j) |>.comp
        (continuous_mulSmoothJetNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i)))
      (hcontIf.add
        ((mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous).continuous.comp
          (continuous_frameJetNd_apply Ω F (.grad j)))) ?_ u
    intro φ
    simp only [Function.comp_apply, frameJetNd, mulSmoothJetNd_smoothJetLpNd]
    change F.scale⁻¹ • (smoothJetLpNd n Ω (φ.mulSmooth (contDiff_frameCoord F i))).ofLp (.grad j) =
      (if j = i then (smoothJetLpNd n Ω φ).ofLp .u else 0) +
        mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
          (F.scale⁻¹ • (smoothJetLpNd n Ω φ).ofLp (.grad j))
    rw [smoothJetLpNd_apply, smoothJetLpNd_apply, smoothJetLpNd_apply, Lp.ext_iff]
    have h1 := ((φ.mulSmooth (contDiff_frameCoord F i)).memLp_rawDeriv (.grad j)).coeFn_toLp
    have h2 := (φ.memLp_rawDeriv .u).coeFn_toLp
    have h3 := (φ.memLp_rawDeriv (.grad j)).coeFn_toLp
    have hsm1 := Lp.coeFn_smul F.scale⁻¹
      (((φ.mulSmooth (contDiff_frameCoord F i)).memLp_rawDeriv (.grad j)).toLp _)
    have hsm2 := Lp.coeFn_smul F.scale⁻¹ ((φ.memLp_rawDeriv (.grad j)).toLp _)
    have hm := mulContLpNd_coeFn hΩ (contDiff_frameCoord F i).continuous
      (F.scale⁻¹ • ((φ.memLp_rawDeriv (.grad j)).toLp _))
    have hzero := Lp.coeFn_zero (E := ℝ) 2 (volume.restrict Ω)
    have hadd := Lp.coeFn_add (if j = i then (φ.memLp_rawDeriv .u).toLp _ else 0)
      (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
        (F.scale⁻¹ • ((φ.memLp_rawDeriv (.grad j)).toLp _)))
    filter_upwards [h1, h2, h3, hsm1, hsm2, hm, hzero, hadd] with z hz1 hz2 hz3 hzs1 hzs2 hzm hz0 hza
    rw [hzs1, Pi.smul_apply, smul_eq_mul, hz1, hza, Pi.add_apply, hzm, hzs2,
      Pi.smul_apply, smul_eq_mul, hz3]
    change F.scale⁻¹ * partialDerivNd j (fun p => frameCoord F i p * φ.toFun p) z = _
    rw [partialDerivNd_mul j (differentiable_of_smooth_nd (contDiff_frameCoord F i))
      (differentiable_of_smooth_nd φ.smooth) z, partialDerivNd_frameCoord]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, hz2]
      have hs : F.scale ≠ 0 := F.scale_pos.ne'
      change F.scale⁻¹ * (F.scale * φ.toFun z + frameCoord F j z * partialDerivNd j φ.toFun z) =
        φ.toFun z + frameCoord F j z * (F.scale⁻¹ * partialDerivNd j φ.toFun z)
      field_simp [hs]
    · simp only [hji, ↓reduceIte]
      rw [hz0, Pi.zero_apply, zero_add]
      change F.scale⁻¹ * (0 * φ.toFun z + frameCoord F i z * partialDerivNd j φ.toFun z) =
        frameCoord F i z * (F.scale⁻¹ * partialDerivNd j φ.toFun z)
      ring
  have hwLap : jfw.lap = (2 : ℝ) • jf.g i + jf.xLap i := by
    refine h2ZeroNd_eq_of_smooth
      (continuous_finsetSum Finset.univ (fun k _ =>
        continuous_frameJetNd_apply Ω F (.hess k k) |>.comp
          (continuous_mulSmoothJetNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i))))
      (((continuous_const_smul (2 : ℝ)).comp (continuous_frameJetNd_apply Ω F (.grad i))).add
        ((mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous).continuous.comp
          (continuous_finsetSum Finset.univ (fun k _ => continuous_frameJetNd_apply Ω F (.hess k k)))))
      ?_ u
    intro φ
    simp only [Function.comp_apply, frameJetNd, mulSmoothJetNd_smoothJetLpNd, sq]
    change (∑ k : Fin n, (F.scale⁻¹ * F.scale⁻¹) •
      (smoothJetLpNd n Ω (φ.mulSmooth (contDiff_frameCoord F i))).ofLp (.hess k k)) =
      (2 : ℝ) • (F.scale⁻¹ • (smoothJetLpNd n Ω φ).ofLp (.grad i)) +
        mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
          (∑ k : Fin n, (F.scale⁻¹ * F.scale⁻¹) • (smoothJetLpNd n Ω φ).ofLp (.hess k k))
    rw [Lp.ext_iff]
    have hLAll := ae_all_iff.mpr (fun k : Fin n =>
      ((φ.mulSmooth (contDiff_frameCoord F i)).memLp_rawDeriv (.hess k k)).coeFn_toLp)
    have hRAll := ae_all_iff.mpr (fun k : Fin n =>
      (φ.memLp_rawDeriv (.hess k k)).coeFn_toLp)
    have hsmL := ae_all_iff.mpr (fun k : Fin n =>
      Lp.coeFn_smul (F.scale⁻¹ * F.scale⁻¹)
        ((smoothJetLpNd n Ω (φ.mulSmooth (contDiff_frameCoord F i))).ofLp (.hess k k)))
    have hsmR := ae_all_iff.mpr (fun k : Fin n =>
      Lp.coeFn_smul (F.scale⁻¹ * F.scale⁻¹) ((smoothJetLpNd n Ω φ).ofLp (.hess k k)))
    have hG := (φ.memLp_rawDeriv (.grad i)).coeFn_toLp
    have hsmG := Lp.coeFn_smul F.scale⁻¹ ((smoothJetLpNd n Ω φ).ofLp (.grad i))
    have hsm2G := Lp.coeFn_smul (2 : ℝ) (F.scale⁻¹ • (smoothJetLpNd n Ω φ).ofLp (.grad i))
    have hsumL := lp_coeFn_finsetSum Finset.univ (fun k : Fin n =>
      (F.scale⁻¹ * F.scale⁻¹) •
        (smoothJetLpNd n Ω (φ.mulSmooth (contDiff_frameCoord F i))).ofLp (.hess k k))
    have hsumR := lp_coeFn_finsetSum Finset.univ (fun k : Fin n =>
      (F.scale⁻¹ * F.scale⁻¹) • (smoothJetLpNd n Ω φ).ofLp (.hess k k))
    have hm := mulContLpNd_coeFn hΩ (contDiff_frameCoord F i).continuous
      (∑ k : Fin n, (F.scale⁻¹ * F.scale⁻¹) • (smoothJetLpNd n Ω φ).ofLp (.hess k k))
    have hadd := Lp.coeFn_add ((2 : ℝ) • (F.scale⁻¹ • (smoothJetLpNd n Ω φ).ofLp (.grad i)))
      (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
        (∑ k : Fin n, (F.scale⁻¹ * F.scale⁻¹) • (smoothJetLpNd n Ω φ).ofLp (.hess k k)))
    filter_upwards [hLAll, hRAll, hsmL, hsmR, hG, hsmG, hsm2G, hsumL, hsumR, hm, hadd]
      with z hl hr hsl hsr hg hsg hs2g hsL hsR hzm hza
    rw [hsL, hza, Pi.add_apply, hs2g, Pi.smul_apply, smul_eq_mul, hsg, Pi.smul_apply, smul_eq_mul,
      smoothJetLpNd_apply, hg, hzm, hsR]
    have htermL : ∀ k : Fin n,
        (((F.scale⁻¹ * F.scale⁻¹) •
          (smoothJetLpNd n Ω (φ.mulSmooth (contDiff_frameCoord F i))).ofLp (.hess k k) :
            Lp ℝ 2 (volume.restrict Ω)) : Eucl n → ℝ) z =
          frameDerivNd F k (frameDerivNd F k (fun p => frameCoord F i p * φ.toFun p)) z := by
      intro k
      rw [hsl k, Pi.smul_apply, smul_eq_mul, smoothJetLpNd_apply, hl k]
      change F.scale⁻¹ * F.scale⁻¹ *
        partialDerivNd k (partialDerivNd k (fun p => frameCoord F i p * φ.toFun p)) z =
        F.scale⁻¹ * partialDerivNd k (fun q => F.scale⁻¹ *
          partialDerivNd k (fun p => frameCoord F i p * φ.toFun p) q) z
      rw [congrFun (partialDerivNd_const_mul k F.scale⁻¹
        (differentiable_of_smooth_nd (contDiff_partialDerivNd k
          ((contDiff_frameCoord F i).mul φ.smooth)))) z]
      ring
    have htermR : ∀ k : Fin n,
        (((F.scale⁻¹ * F.scale⁻¹) • (smoothJetLpNd n Ω φ).ofLp (.hess k k) :
            Lp ℝ 2 (volume.restrict Ω)) : Eucl n → ℝ) z =
          frameDerivNd F k (frameDerivNd F k φ.toFun) z := by
      intro k
      rw [hsr k, Pi.smul_apply, smul_eq_mul, smoothJetLpNd_apply, hr k]
      change F.scale⁻¹ * F.scale⁻¹ * partialDerivNd k (partialDerivNd k φ.toFun) z =
        F.scale⁻¹ * partialDerivNd k (fun q => F.scale⁻¹ * partialDerivNd k φ.toFun q) z
      rw [congrFun (partialDerivNd_const_mul k F.scale⁻¹
        (differentiable_of_smooth_nd (contDiff_partialDerivNd k φ.smooth))) z]
      ring
    simp_rw [htermL, htermR]
    have hfd : ∀ k : Fin n,
        frameDerivNd F k (frameDerivNd F k (fun p => frameCoord F i p * φ.toFun p)) z =
          (if k = i then 2 * frameDerivNd F i φ.toFun z else 0) +
            frameCoord F i z * frameDerivNd F k (frameDerivNd F k φ.toFun) z := by
      intro k
      have h1 : frameDerivNd F k (fun p => frameCoord F i p * φ.toFun p) =
          fun p => (if k = i then 1 else 0) * φ.toFun p +
            frameCoord F i p * frameDerivNd F k φ.toFun p := by
        funext p
        rw [frameDerivNd_mul F k (differentiable_of_smooth_nd (contDiff_frameCoord F i))
          (differentiable_of_smooth_nd φ.smooth) p, frameDerivNd_frameCoord]
      rw [h1, frameDerivNd_add F k
        (differentiable_of_smooth_nd (contDiff_const.mul φ.smooth))
        (differentiable_of_smooth_nd ((contDiff_frameCoord F i).mul (contDiff_frameDerivNd F k φ.smooth))) z,
        frameDerivNd_const_mul F k _ (differentiable_of_smooth_nd φ.smooth) z,
        frameDerivNd_mul F k (differentiable_of_smooth_nd (contDiff_frameCoord F i))
          (differentiable_of_smooth_nd (contDiff_frameDerivNd F k φ.smooth)) z,
        frameDerivNd_frameCoord]
      by_cases hki : k = i
      · subst hki; simp; ring
      · simp [hki]
    simp_rw [hfd, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change 2 * frameDerivNd F i φ.toFun z + _ = 2 * (F.scale⁻¹ * partialDerivNd i φ.toFun z) + _
    rfl
  exact ⟨hwU, hwG, hwLap⟩

private theorem mkJetFieldsNd_mulSmoothH2Nd_r2 {n : ℕ} {Ω : Set (Eucl n)}
    (hΩ : Bornology.IsBounded Ω) (F : FrameNd n) (u : H2ZeroNd n Ω) :
    let jf := mkJetFieldsNd Ω hΩ F u.1
    let w := mulSmoothH2Nd hΩ (frameR2 F) (contDiff_frameR2 F) u
    let jfw := mkJetFieldsNd Ω hΩ F w.1
    (jfw.u = jf.r2U) ∧
    (∀ i, jfw.g i = (2 : ℝ) • jf.xU i + jf.r2G i) ∧
    (jfw.lap = (2 * (n : ℝ)) • jf.u + (4 : ℝ) • jf.radG + jf.r2Lap) := by
  intro jf w jfw
  have hwU : jfw.u = jf.r2U := by
    dsimp only [jfw, jf, w, mkJetFieldsNd, mulSmoothH2Nd]
    revert u
    apply h2ZeroNd_eq_of_smooth
      (continuous_frameJetNd_apply Ω F .u |>.comp (continuous_mulSmoothJetNd Ω hΩ _ _))
      ((mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous).continuous.comp
        (continuous_frameJetNd_apply Ω F .u))
    intro φ
    simp only [Function.comp_apply, frameJetNd, mulSmoothJetNd_smoothJetLpNd]
    rw [smoothJetLpNd_apply, smoothJetLpNd_apply,
      mulContLpNd_toLp hΩ _ (φ.memLp_rawDeriv .u)
        ((φ.mulSmooth (contDiff_frameR2 F)).memLp_rawDeriv .u)]
    rfl
  have hwG : ∀ i, jfw.g i = (2 : ℝ) • jf.xU i + jf.r2G i := by
    intro i
    refine h2ZeroNd_eq_of_smooth
      (continuous_frameJetNd_apply Ω F (.grad i) |>.comp
        (continuous_mulSmoothJetNd Ω hΩ (frameR2 F) (contDiff_frameR2 F)))
      (((continuous_const_smul (2 : ℝ)).comp
        ((mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous).continuous.comp
          (continuous_frameJetNd_apply Ω F .u))).add
        ((mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous).continuous.comp
          (continuous_frameJetNd_apply Ω F (.grad i)))) ?_ u
    intro φ
    simp only [Function.comp_apply, frameJetNd, mulSmoothJetNd_smoothJetLpNd]
    change F.scale⁻¹ • (smoothJetLpNd n Ω (φ.mulSmooth (contDiff_frameR2 F))).ofLp (.grad i) =
      (2 : ℝ) • mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
        ((smoothJetLpNd n Ω φ).ofLp .u) +
      mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous
        (F.scale⁻¹ • (smoothJetLpNd n Ω φ).ofLp (.grad i))
    rw [smoothJetLpNd_apply, smoothJetLpNd_apply, smoothJetLpNd_apply, Lp.ext_iff]
    have h1 := ((φ.mulSmooth (contDiff_frameR2 F)).memLp_rawDeriv (.grad i)).coeFn_toLp
    have h2 := (φ.memLp_rawDeriv .u).coeFn_toLp
    have h3 := (φ.memLp_rawDeriv (.grad i)).coeFn_toLp
    have hsm1 := Lp.coeFn_smul F.scale⁻¹
      (((φ.mulSmooth (contDiff_frameR2 F)).memLp_rawDeriv (.grad i)).toLp _)
    have hsm2 := Lp.coeFn_smul F.scale⁻¹ ((φ.memLp_rawDeriv (.grad i)).toLp _)
    have hmx := mulContLpNd_coeFn hΩ (contDiff_frameCoord F i).continuous
      ((φ.memLp_rawDeriv .u).toLp _)
    have hsmx := Lp.coeFn_smul (2 : ℝ)
      (mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
        ((φ.memLp_rawDeriv .u).toLp _))
    have hmr2 := mulContLpNd_coeFn hΩ (contDiff_frameR2 F).continuous
      (F.scale⁻¹ • ((φ.memLp_rawDeriv (.grad i)).toLp _))
    have hadd := Lp.coeFn_add
      ((2 : ℝ) • mulContLpNd Ω hΩ (frameCoord F i) (contDiff_frameCoord F i).continuous
        ((φ.memLp_rawDeriv .u).toLp _))
      (mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous
        (F.scale⁻¹ • ((φ.memLp_rawDeriv (.grad i)).toLp _)))
    filter_upwards [h1, h2, h3, hsm1, hsm2, hmx, hsmx, hmr2, hadd]
      with z hz1 hz2 hz3 hzs1 hzs2 hzx hzsx hzr2 hza
    rw [hzs1, Pi.smul_apply, smul_eq_mul, hz1, hza, Pi.add_apply, hzsx, Pi.smul_apply, smul_eq_mul,
      hzx, hz2, hzr2, hzs2, Pi.smul_apply, smul_eq_mul, hz3]
    change F.scale⁻¹ * partialDerivNd i (fun p => frameR2 F p * φ.toFun p) z = _
    rw [partialDerivNd_mul i (differentiable_of_smooth_nd (contDiff_frameR2 F))
      (differentiable_of_smooth_nd φ.smooth) z, partialDerivNd_frameR2]
    have hs : F.scale ≠ 0 := F.scale_pos.ne'
    change F.scale⁻¹ * (2 * F.scale * frameCoord F i z * φ.toFun z +
      frameR2 F z * partialDerivNd i φ.toFun z) =
      2 * (frameCoord F i z * φ.toFun z) + frameR2 F z * (F.scale⁻¹ * partialDerivNd i φ.toFun z)
    field_simp [hs]
  have hwLap : jfw.lap = (2 * (n : ℝ)) • jf.u + (4 : ℝ) • jf.radG + jf.r2Lap := by
    refine h2ZeroNd_eq_of_smooth
      (continuous_finsetSum Finset.univ (fun k _ =>
        continuous_frameJetNd_apply Ω F (.hess k k) |>.comp
          (continuous_mulSmoothJetNd Ω hΩ (frameR2 F) (contDiff_frameR2 F))))
      ((((continuous_const_smul (2 * (n : ℝ))).comp (continuous_frameJetNd_apply Ω F .u)).add
        ((continuous_const_smul (4 : ℝ)).comp (continuous_finsetSum Finset.univ (fun k _ =>
          (mulContLpNd Ω hΩ (frameCoord F k) (contDiff_frameCoord F k).continuous).continuous.comp
            (continuous_frameJetNd_apply Ω F (.grad k)))))).add
        ((mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous).continuous.comp
          (continuous_finsetSum Finset.univ (fun k _ => continuous_frameJetNd_apply Ω F (.hess k k)))))
      ?_ u
    intro φ
    simp only [Function.comp_apply, frameJetNd, mulSmoothJetNd_smoothJetLpNd, sq]
    change (∑ k : Fin n, (F.scale⁻¹ * F.scale⁻¹) •
      (smoothJetLpNd n Ω (φ.mulSmooth (contDiff_frameR2 F))).ofLp (.hess k k)) =
      (2 * (n : ℝ)) • (smoothJetLpNd n Ω φ).ofLp .u +
      (4 : ℝ) • (∑ k : Fin n, mulContLpNd Ω hΩ (frameCoord F k) (contDiff_frameCoord F k).continuous
        (F.scale⁻¹ • (smoothJetLpNd n Ω φ).ofLp (.grad k))) +
      mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous
        (∑ k : Fin n, (F.scale⁻¹ * F.scale⁻¹) • (smoothJetLpNd n Ω φ).ofLp (.hess k k))
    rw [Lp.ext_iff]
    have hLAll := ae_all_iff.mpr (fun k : Fin n =>
      ((φ.mulSmooth (contDiff_frameR2 F)).memLp_rawDeriv (.hess k k)).coeFn_toLp)
    have hRAll := ae_all_iff.mpr (fun k : Fin n => (φ.memLp_rawDeriv (.hess k k)).coeFn_toLp)
    have hsmL := ae_all_iff.mpr (fun k : Fin n =>
      Lp.coeFn_smul (F.scale⁻¹ * F.scale⁻¹)
        ((smoothJetLpNd n Ω (φ.mulSmooth (contDiff_frameR2 F))).ofLp (.hess k k)))
    have hsmR := ae_all_iff.mpr (fun k : Fin n =>
      Lp.coeFn_smul (F.scale⁻¹ * F.scale⁻¹) ((smoothJetLpNd n Ω φ).ofLp (.hess k k)))
    have hU := (φ.memLp_rawDeriv .u).coeFn_toLp
    have hsmU := Lp.coeFn_smul (2 * (n : ℝ)) ((smoothJetLpNd n Ω φ).ofLp .u)
    have hGAll := ae_all_iff.mpr (fun k : Fin n => (φ.memLp_rawDeriv (.grad k)).coeFn_toLp)
    have hsmGAll := ae_all_iff.mpr (fun k : Fin n =>
      Lp.coeFn_smul F.scale⁻¹ ((smoothJetLpNd n Ω φ).ofLp (.grad k)))
    have hxGAll := ae_all_iff.mpr (fun k : Fin n =>
      mulContLpNd_coeFn hΩ (contDiff_frameCoord F k).continuous
        (F.scale⁻¹ • (smoothJetLpNd n Ω φ).ofLp (.grad k)))
    have hsumXG := lp_coeFn_finsetSum Finset.univ (fun k : Fin n =>
      mulContLpNd Ω hΩ (frameCoord F k) (contDiff_frameCoord F k).continuous
        (F.scale⁻¹ • (smoothJetLpNd n Ω φ).ofLp (.grad k)))
    have hsmRad := Lp.coeFn_smul (4 : ℝ) (∑ k : Fin n,
      mulContLpNd Ω hΩ (frameCoord F k) (contDiff_frameCoord F k).continuous
        (F.scale⁻¹ • (smoothJetLpNd n Ω φ).ofLp (.grad k)))
    have hsumL := lp_coeFn_finsetSum Finset.univ (fun k : Fin n =>
      (F.scale⁻¹ * F.scale⁻¹) •
        (smoothJetLpNd n Ω (φ.mulSmooth (contDiff_frameR2 F))).ofLp (.hess k k))
    have hsumR := lp_coeFn_finsetSum Finset.univ (fun k : Fin n =>
      (F.scale⁻¹ * F.scale⁻¹) • (smoothJetLpNd n Ω φ).ofLp (.hess k k))
    have hmr2 := mulContLpNd_coeFn hΩ (contDiff_frameR2 F).continuous
      (∑ k : Fin n, (F.scale⁻¹ * F.scale⁻¹) • (smoothJetLpNd n Ω φ).ofLp (.hess k k))
    have hadd1 := Lp.coeFn_add
      ((2 * (n : ℝ)) • (smoothJetLpNd n Ω φ).ofLp .u)
      ((4 : ℝ) • (∑ k : Fin n, mulContLpNd Ω hΩ (frameCoord F k) (contDiff_frameCoord F k).continuous
        (F.scale⁻¹ • (smoothJetLpNd n Ω φ).ofLp (.grad k))))
    have hadd2 := Lp.coeFn_add
      ((2 * (n : ℝ)) • (smoothJetLpNd n Ω φ).ofLp .u +
        (4 : ℝ) • (∑ k : Fin n, mulContLpNd Ω hΩ (frameCoord F k) (contDiff_frameCoord F k).continuous
          (F.scale⁻¹ • (smoothJetLpNd n Ω φ).ofLp (.grad k))))
      (mulContLpNd Ω hΩ (frameR2 F) (contDiff_frameR2 F).continuous
        (∑ k : Fin n, (F.scale⁻¹ * F.scale⁻¹) • (smoothJetLpNd n Ω φ).ofLp (.hess k k)))
    filter_upwards [hLAll, hRAll, hsmL, hsmR, hU, hsmU, hGAll, hsmGAll, hxGAll, hsumXG, hsmRad,
      hsumL, hsumR, hmr2, hadd1, hadd2]
      with z hl hr hsl hsr hu hsu hg hsg hxg hsxg hsrad hsL hsR hzr2 ha1 ha2
    rw [hsL, ha2, Pi.add_apply, ha1, Pi.add_apply, hsu, Pi.smul_apply, smul_eq_mul,
      smoothJetLpNd_apply, hu, hsrad, Pi.smul_apply, smul_eq_mul, hsxg, hzr2, hsR]
    have htermL : ∀ k : Fin n,
        (((F.scale⁻¹ * F.scale⁻¹) •
          (smoothJetLpNd n Ω (φ.mulSmooth (contDiff_frameR2 F))).ofLp (.hess k k) :
            Lp ℝ 2 (volume.restrict Ω)) : Eucl n → ℝ) z =
          frameDerivNd F k (frameDerivNd F k (fun p => frameR2 F p * φ.toFun p)) z := by
      intro k
      rw [hsl k, Pi.smul_apply, smul_eq_mul, smoothJetLpNd_apply, hl k]
      change F.scale⁻¹ * F.scale⁻¹ *
        partialDerivNd k (partialDerivNd k (fun p => frameR2 F p * φ.toFun p)) z =
        F.scale⁻¹ * partialDerivNd k (fun q => F.scale⁻¹ *
          partialDerivNd k (fun p => frameR2 F p * φ.toFun p) q) z
      rw [congrFun (partialDerivNd_const_mul k F.scale⁻¹
        (differentiable_of_smooth_nd (contDiff_partialDerivNd k
          ((contDiff_frameR2 F).mul φ.smooth)))) z]
      ring
    have htermR : ∀ k : Fin n,
        (((F.scale⁻¹ * F.scale⁻¹) • (smoothJetLpNd n Ω φ).ofLp (.hess k k) :
            Lp ℝ 2 (volume.restrict Ω)) : Eucl n → ℝ) z =
          frameDerivNd F k (frameDerivNd F k φ.toFun) z := by
      intro k
      rw [hsr k, Pi.smul_apply, smul_eq_mul, smoothJetLpNd_apply, hr k]
      change F.scale⁻¹ * F.scale⁻¹ * partialDerivNd k (partialDerivNd k φ.toFun) z =
        F.scale⁻¹ * partialDerivNd k (fun q => F.scale⁻¹ * partialDerivNd k φ.toFun q) z
      rw [congrFun (partialDerivNd_const_mul k F.scale⁻¹
        (differentiable_of_smooth_nd (contDiff_partialDerivNd k φ.smooth))) z]
      ring
    have htermG : ∀ k : Fin n,
        (mulContLpNd Ω hΩ (frameCoord F k) (contDiff_frameCoord F k).continuous
          (F.scale⁻¹ • (smoothJetLpNd n Ω φ).ofLp (.grad k)) : Eucl n → ℝ) z =
          frameCoord F k z * frameDerivNd F k φ.toFun z := by
      intro k
      rw [hxg k, hsg k, Pi.smul_apply, smul_eq_mul, smoothJetLpNd_apply, hg k]
      rfl
    simp_rw [htermL, htermR, htermG]
    have hfd : ∀ k : Fin n,
        frameDerivNd F k (frameDerivNd F k (fun p => frameR2 F p * φ.toFun p)) z =
          2 * φ.toFun z + 4 * frameCoord F k z * frameDerivNd F k φ.toFun z +
            frameR2 F z * frameDerivNd F k (frameDerivNd F k φ.toFun) z := by
      intro k
      have h1 : frameDerivNd F k (fun p => frameR2 F p * φ.toFun p) =
          fun p => 2 * frameCoord F k p * φ.toFun p +
            frameR2 F p * frameDerivNd F k φ.toFun p := by
        funext p
        rw [frameDerivNd_mul F k (differentiable_of_smooth_nd (contDiff_frameR2 F))
          (differentiable_of_smooth_nd φ.smooth) p, frameDerivNd_frameR2]
      rw [h1, frameDerivNd_add F k
        (differentiable_of_smooth_nd ((contDiff_const.mul (contDiff_frameCoord F k)).mul φ.smooth))
        (differentiable_of_smooth_nd ((contDiff_frameR2 F).mul (contDiff_frameDerivNd F k φ.smooth))) z,
        frameDerivNd_mul F k (differentiable_of_smooth_nd (contDiff_const.mul (contDiff_frameCoord F k)))
          (differentiable_of_smooth_nd φ.smooth) z,
        frameDerivNd_const_mul F k 2 (differentiable_of_smooth_nd (contDiff_frameCoord F k)) z,
        frameDerivNd_frameCoord, if_pos rfl,
        frameDerivNd_mul F k (differentiable_of_smooth_nd (contDiff_frameR2 F))
          (differentiable_of_smooth_nd (contDiff_frameDerivNd F k φ.smooth)) z,
        frameDerivNd_frameR2]
      ring
    simp_rw [hfd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [show rawDerivNd DerivOrderNd.u φ.toFun z = φ.toFun z from rfl]
    ring
  exact ⟨hwU, hwG, hwLap⟩

private lemma hbLin_sum_helper {kind : ProblemKind} {n : ℕ} {Ω : Set (Eucl n)}
    (hΩ_bdd : Bornology.IsBounded Ω) (F : FrameNd n) (u : H2ZeroNd n Ω)
    (hsum_xxU : (∑ i : Fin n, mulContLpNd Ω hΩ_bdd (frameCoord F i)
      (contDiff_frameCoord F i).continuous ((mkJetFieldsNd Ω hΩ_bdd F u.1).xU i)) =
      (mkJetFieldsNd Ω hΩ_bdd F u.1).r2U) :
    (∑ i : Fin n, bScaleNd kind F.scale * bFormH2Nd Ω kind
      (mulSmoothH2Nd hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i) u)
      (mulSmoothH2Nd hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i) u)) =
      evalForm31 (realMoments31OfJet Ω hΩ_bdd F u.1) (bLinFormNd kind (n : Int)) := by
  let jf := mkJetFieldsNd Ω hΩ_bdd F u.1
  let mom := realMoments31OfJet Ω hΩ_bdd F u.1
  let wLin (i : Fin n) : H2ZeroNd n Ω :=
    mulSmoothH2Nd hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i) u
  have mX_sa (i : Fin n) (a b : Lp ℝ 2 (volume.restrict Ω)) :
      ⟪mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous a, b⟫ =
        ⟪a, mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous b⟫ :=
    inner_mulContLpNd_selfAdjoint hΩ_bdd (contDiff_frameCoord F i).continuous a b
  change (∑ i : Fin n, bScaleNd kind F.scale * bFormH2Nd Ω kind (wLin i) (wLin i)) =
    evalForm31 mom (bLinFormNd kind (n : Int))
  cases kind with
  | plate =>
    have hterm : ∀ i : Fin n, bScaleNd .plate F.scale * bFormH2Nd Ω .plate (wLin i) (wLin i) =
        ⟪jf.xU i, jf.xU i⟫ := by
      intro i
      rw [bFormH2Nd_eq_scaled_inner hΩ_bdd .plate F (wLin i) (wLin i),
        (mkJetFieldsNd_mulSmoothH2Nd_coord hΩ_bdd F i u).1]
    simp_rw [hterm]
    have h' : ∀ i : Fin n, ⟪jf.xU i, jf.xU i⟫ =
        ⟪mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.xU i),
         jf.u⟫ := by
      intro i; dsimp only [jf, mkJetFieldsNd]; rw [← mX_sa i]
    simp_rw [h', ← sum_inner]
    dsimp only [jf]
    rw [hsum_xxU]
    dsimp only [evalForm31, bLinFormNd, mom, realMoments31OfJet]; ring
  | buckling =>
    have hterm : ∀ i : Fin n, bScaleNd .buckling F.scale * bFormH2Nd Ω .buckling (wLin i) (wLin i) =
        ⟪jf.u, jf.u⟫ +
        2 * ⟪jf.u, mulContLpNd Ω hΩ_bdd (frameCoord F i)
          (contDiff_frameCoord F i).continuous (jf.g i)⟫ +
        ∑ j : Fin n, ⟪mulContLpNd Ω hΩ_bdd (frameCoord F i)
          (contDiff_frameCoord F i).continuous (jf.g j),
          mulContLpNd Ω hΩ_bdd (frameCoord F i)
          (contDiff_frameCoord F i).continuous (jf.g j)⟫ := by
      intro i
      rw [bFormH2Nd_eq_scaled_inner hΩ_bdd .buckling F (wLin i) (wLin i)]
      have hg := (mkJetFieldsNd_mulSmoothH2Nd_coord hΩ_bdd F i u).2.1
      dsimp only [wLin]
      simp_rw [hg, inner_add_left, inner_add_right, Finset.sum_add_distrib]
      have hA : (∑ j : Fin n, ⟪if j = i then jf.u else 0,
          if j = i then jf.u else 0⟫) = ⟪jf.u, jf.u⟫ := by
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg hji, inner_zero_left])
          (fun hi => absurd (Finset.mem_univ i) hi), if_pos rfl]
      have hB : (∑ j : Fin n, ⟪if j = i then jf.u else 0,
          mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g j)⟫) =
          ⟪jf.u, mulContLpNd Ω hΩ_bdd (frameCoord F i)
            (contDiff_frameCoord F i).continuous (jf.g i)⟫ := by
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg hji, inner_zero_left])
          (fun hi => absurd (Finset.mem_univ i) hi), if_pos rfl]
      have hC : (∑ j : Fin n, ⟪mulContLpNd Ω hΩ_bdd (frameCoord F i)
          (contDiff_frameCoord F i).continuous (jf.g j),
          if j = i then jf.u else 0⟫) =
          ⟪jf.u, mulContLpNd Ω hΩ_bdd (frameCoord F i)
            (contDiff_frameCoord F i).continuous (jf.g i)⟫ := by
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg hji, inner_zero_right])
          (fun hi => absurd (Finset.mem_univ i) hi), if_pos rfl, real_inner_comm]
      rw [hA, hB, hC]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hrad : (∑ i : Fin n, ⟪jf.u, mulContLpNd Ω hΩ_bdd (frameCoord F i)
        (contDiff_frameCoord F i).continuous (jf.g i)⟫) = ⟪jf.u, jf.radG⟫ := by
      rw [← inner_sum]; rfl
    rw [← Finset.mul_sum, hrad]
    have h1 : ⟪jf.u, jf.u⟫ = mom.m0 := rfl
    have h2 : ⟪jf.u, jf.radG⟫ = mom.ur1 := rfl
    have h3 : (∑ i : Fin n, ∑ j : Fin n,
        ⟪mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g j),
         mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g j)⟫) =
        mom.d2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h' : ∀ i : Fin n,
          ⟪mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g j),
           mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g j)⟫ =
          ⟪mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous
            (mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g j)),
           jf.g j⟫ := fun i => (mX_sa i _ _).symm
      have hsum_xxG : (∑ i : Fin n, mulContLpNd Ω hΩ_bdd (frameCoord F i)
          (contDiff_frameCoord F i).continuous
          (mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g j))) =
          jf.r2G j := by
        rw [Lp.ext_iff]
        have hAll : ∀ᵐ z ∂(volume.restrict Ω), ∀ i : Fin n,
            (mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous
              (mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous
                (jf.g j)) : Eucl n → ℝ) z =
              (frameCoord F i z) ^ 2 * (jf.g j : Eucl n → ℝ) z := by
          rw [ae_all_iff]; intro i
          filter_upwards [mulContLpNd_coeFn hΩ_bdd (contDiff_frameCoord F i).continuous
            (mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g j)),
            mulContLpNd_coeFn hΩ_bdd (contDiff_frameCoord F i).continuous (jf.g j)] with z h1 h2
          rw [h1, h2]; ring
        filter_upwards [hAll, lp_coeFn_finsetSum (Finset.univ : Finset (Fin n)) _,
          mulContLpNd_coeFn hΩ_bdd (contDiff_frameR2 F).continuous (jf.g j)] with z hall hs hr2
        dsimp only [jf, mkJetFieldsNd] at hall hr2 ⊢
        rw [hs, hr2, frameR2]; simp_rw [hall]; rw [← Finset.sum_mul]
      simp_rw [h', ← sum_inner, hsum_xxG]; rfl
    rw [h1, h2, h3]
    dsimp only [evalForm31, bLinFormNd, mom, realMoments31OfJet]
    push_cast; ring

private lemma hbRad_eq_helper {kind : ProblemKind} {n : ℕ} {Ω : Set (Eucl n)}
    (hΩ_bdd : Bornology.IsBounded Ω) (F : FrameNd n) (u : H2ZeroNd n Ω)
    (hwR2_u : (mkJetFieldsNd Ω hΩ_bdd F
        (mulSmoothH2Nd hΩ_bdd (frameR2 F) (contDiff_frameR2 F) u).1).u =
      (mkJetFieldsNd Ω hΩ_bdd F u.1).r2U)
    (hwR2_g : ∀ i : Fin n,
      (mkJetFieldsNd Ω hΩ_bdd F
        (mulSmoothH2Nd hΩ_bdd (frameR2 F) (contDiff_frameR2 F) u).1).g i =
      (2 : ℝ) • (mkJetFieldsNd Ω hΩ_bdd F u.1).xU i + (mkJetFieldsNd Ω hΩ_bdd F u.1).r2G i)
    (hsum_xxU : (∑ i : Fin n, mulContLpNd Ω hΩ_bdd (frameCoord F i)
      (contDiff_frameCoord F i).continuous ((mkJetFieldsNd Ω hΩ_bdd F u.1).xU i)) =
      (mkJetFieldsNd Ω hΩ_bdd F u.1).r2U) :
    bScaleNd kind F.scale * bFormH2Nd Ω kind
        (mulSmoothH2Nd hΩ_bdd (frameR2 F) (contDiff_frameR2 F) u)
        (mulSmoothH2Nd hΩ_bdd (frameR2 F) (contDiff_frameR2 F) u) =
      evalForm31 (realMoments31OfJet Ω hΩ_bdd F u.1) (bRadFormNd kind) := by
  let jf := mkJetFieldsNd Ω hΩ_bdd F u.1
  let mom := realMoments31OfJet Ω hΩ_bdd F u.1
  let wR2 := mulSmoothH2Nd hΩ_bdd (frameR2 F) (contDiff_frameR2 F) u
  have mR2_sa (a b : Lp ℝ 2 (volume.restrict Ω)) :
      ⟪mulContLpNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F).continuous a, b⟫ =
        ⟪a, mulContLpNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F).continuous b⟫ :=
    inner_mulContLpNd_selfAdjoint hΩ_bdd (contDiff_frameR2 F).continuous a b
  have mX_sa (i : Fin n) (a b : Lp ℝ 2 (volume.restrict Ω)) :
      ⟪mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous a, b⟫ =
        ⟪a, mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous b⟫ :=
    inner_mulContLpNd_selfAdjoint hΩ_bdd (contDiff_frameCoord F i).continuous a b
  cases kind with
  | plate =>
    rw [bFormH2Nd_eq_scaled_inner hΩ_bdd .plate F wR2 wR2]
    dsimp only [wR2] at *; rw [hwR2_u]
    dsimp only [evalForm31, bRadFormNd, mom, realMoments31OfJet]; ring
  | buckling =>
    rw [bFormH2Nd_eq_scaled_inner hΩ_bdd .buckling F wR2 wR2]
    dsimp only [wR2]
    have hterm : ∀ i : Fin n,
        ⟪(mkJetFieldsNd Ω hΩ_bdd F (mulSmoothH2Nd hΩ_bdd (frameR2 F) (contDiff_frameR2 F) u).1).g i,
         (mkJetFieldsNd Ω hΩ_bdd F (mulSmoothH2Nd hΩ_bdd (frameR2 F) (contDiff_frameR2 F) u).1).g i⟫ =
        4 * ⟪jf.xU i, jf.xU i⟫ + 2 * ⟪jf.xU i, jf.r2G i⟫ + 2 * ⟪jf.r2G i, jf.xU i⟫ +
          ⟪jf.r2G i, jf.r2G i⟫ := by
      intro i
      rw [hwR2_g]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : (∑ i : Fin n, ⟪jf.xU i, jf.xU i⟫) = mom.m2 := by
      have h' : ∀ i : Fin n, ⟪jf.xU i, jf.xU i⟫ =
          ⟪mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.xU i),
           jf.u⟫ := by
        intro i; dsimp only [jf, mkJetFieldsNd]; rw [← mX_sa i]
      simp_rw [h', ← sum_inner]
      dsimp only [jf]
      rw [hsum_xxU]; rfl
    have h2 : (∑ i : Fin n, ⟪jf.xU i, jf.r2G i⟫) = mom.ur3 := by
      have h' : ∀ i : Fin n, ⟪jf.xU i, jf.r2G i⟫ =
          ⟪jf.r2U, mulContLpNd Ω hΩ_bdd (frameCoord F i)
            (contDiff_frameCoord F i).continuous (jf.g i)⟫ := by
        intro i; dsimp only [jf, mkJetFieldsNd]
        rw [← mX_sa i, mulContLpNd_comm, ← mR2_sa]
      simp_rw [h', ← inner_sum]; rfl
    have h3 : (∑ i : Fin n, ⟪jf.r2G i, jf.xU i⟫) = mom.ur3 := by
      have h' : ∀ i : Fin n, ⟪jf.r2G i, jf.xU i⟫ = ⟪jf.xU i, jf.r2G i⟫ :=
        fun i => real_inner_comm _ _
      simp_rw [h']; exact h2
    have h4 : (∑ i : Fin n, ⟪jf.r2G i, jf.r2G i⟫) = mom.d4 := rfl
    rw [h1, h2, h3, h4]
    simp only [evalForm31, bRadFormNd]
    norm_num
    ring

private lemma haPerp_eq_helper {kind : ProblemKind} {n : ℕ} {Ω : Set (Eucl n)}
    (hΩ_bdd : Bornology.IsBounded Ω) (F : FrameNd n)
    (s kappa : ℝ) (u wR2 : H2ZeroNd n Ω)
    (hNormUnit : bScaleNd kind s * bFormH2Nd Ω kind u u = 1)
    (hEigScaled : ∀ v : H2ZeroNd n Ω,
      (s⁻¹ ^ 4) * aFormH2Nd Ω u v = bScaleNd kind s * bFormH2Nd Ω kind u v)
    (hkappa_eq : bScaleNd kind s * bFormH2Nd Ω kind wR2 u = kappa)
    (haRad_eq : (s⁻¹ ^ 4) * aFormH2Nd Ω wR2 wR2 =
      evalForm31 (realMoments31OfJet Ω hΩ_bdd F u.1) (aRadFormNd (n : Int))) :
    (s⁻¹ ^ 4) * aFormH2Nd Ω (wR2 - kappa • u) (wR2 - kappa • u) =
      evalForm31 (realMoments31OfJet Ω hΩ_bdd F u.1) (aRadFormNd (n : Int)) - kappa ^ 2 := by
  have hau_wR2 : (s⁻¹ ^ 4) * aFormH2Nd Ω wR2 u = kappa := by
    have hsymm : aFormH2Nd Ω wR2 u = aFormH2Nd Ω u wR2 := by
      unfold aFormH2Nd; exact aFormJetNd_symm Ω wR2.1 u.1
    rw [hsymm, hEigScaled wR2, ← hkappa_eq]
    congr 1; unfold bFormH2Nd; exact bFormJetNd_symm Ω kind u.1 wR2.1
  have hau_u : (s⁻¹ ^ 4) * aFormH2Nd Ω u u = 1 := by
    rw [hEigScaled u, hNormUnit]
  unfold aFormH2Nd
  have hwP : (wR2 - kappa • u).1 = wR2.1 + (-kappa) • u.1 := by
    rw [sub_eq_add_neg, neg_smul]; rfl
  rw [hwP, aFormJetNd_add_left, aFormJetNd_add_right, aFormJetNd_add_right,
    aFormJetNd_smul_left, aFormJetNd_smul_right, aFormJetNd_smul_left, aFormJetNd_smul_right]
  have hsymm : aFormJetNd Ω u.1 wR2.1 = aFormJetNd Ω wR2.1 u.1 := aFormJetNd_symm Ω u.1 wR2.1
  rw [hsymm]
  have h1 : (s⁻¹ ^ 4) * aFormJetNd Ω wR2.1 wR2.1 =
      evalForm31 (realMoments31OfJet Ω hΩ_bdd F u.1) (aRadFormNd (n : Int)) := haRad_eq
  have h2 : (s⁻¹ ^ 4) * aFormJetNd Ω wR2.1 u.1 = kappa := hau_wR2
  have h3 : (s⁻¹ ^ 4) * aFormJetNd Ω u.1 u.1 = 1 := hau_u
  calc (s⁻¹ ^ 4) * (aFormJetNd Ω wR2.1 wR2.1 + -kappa * aFormJetNd Ω wR2.1 u.1 +
        (-kappa * aFormJetNd Ω wR2.1 u.1 + -kappa * (-kappa * aFormJetNd Ω u.1 u.1)))
      = (s⁻¹ ^ 4) * aFormJetNd Ω wR2.1 wR2.1 -
        2 * kappa * ((s⁻¹ ^ 4) * aFormJetNd Ω wR2.1 u.1) +
        kappa ^ 2 * ((s⁻¹ ^ 4) * aFormJetNd Ω u.1 u.1) := by ring
    _ = evalForm31 (realMoments31OfJet Ω hΩ_bdd F u.1) (aRadFormNd (n : Int)) - kappa ^ 2 := by
        rw [h1, h2, h3]; ring

theorem WeakEigenSystemNd.exists_normalFormMomentsNd {kind : ProblemKind} {n : ℕ}
    {Ω : Set (Eucl n)} (hΩ_bdd : Bornology.IsBounded Ω) (sys : WeakEigenSystemNd kind n Ω) :
    Nonempty (NormalFormMomentsNd kind n (sys.secondEigenvalue / sys.firstEigenvalue)) := by
  have hFirstEigPos : 0 < sys.firstEigenvalue := sys.firstEigenvalue_pos hΩ_bdd
  obtain ⟨s, hsPos, hScaleLam1, hScaleLam2⟩ :=
    exists_normalForm_scale_nd kind hFirstEigPos sys.secondEigenvalue
  have hbScalePos : 0 < bScaleNd kind s := bScaleNd_pos kind hsPos
  have hbInitPos : 0 < bFormH2Nd Ω kind sys.firstEigenfunction sys.firstEigenfunction :=
    bFormH2Nd_pos_of_ne_zero (by have := sys.hn; omega : 0 < n) hΩ_bdd kind sys.firstEigenfunction_ne_zero
  have hProdPos : 0 < bScaleNd kind s * bFormH2Nd Ω kind sys.firstEigenfunction sys.firstEigenfunction :=
    mul_pos hbScalePos hbInitPos
  let amp : ℝ := (Real.sqrt
    (bScaleNd kind s * bFormH2Nd Ω kind sys.firstEigenfunction sys.firstEigenfunction))⁻¹
  have hAmpPos : 0 < amp := inv_pos.mpr (Real.sqrt_pos.mpr hProdPos)
  let u : H2ZeroNd n Ω := amp • sys.firstEigenfunction
  have hNormUnit : bScaleNd kind s * bFormH2Nd Ω kind u u = 1 := by
    have hAmpSq : amp ^ 2 *
        (bScaleNd kind s * bFormH2Nd Ω kind sys.firstEigenfunction sys.firstEigenfunction) = 1 := by
      dsimp only [amp]
      rw [inv_pow, Real.sq_sqrt (le_of_lt hProdPos), inv_mul_cancel₀ hProdPos.ne']
    unfold bFormH2Nd at hAmpSq ⊢
    change bScaleNd kind s * bFormJetNd Ω kind (amp • sys.firstEigenfunction.1)
      (amp • sys.firstEigenfunction.1) = 1
    rw [bFormJetNd_smul_left, bFormJetNd_smul_right]
    linarith [hAmpSq]
  have huEq : ∀ v : H2ZeroNd n Ω,
      aFormH2Nd Ω u v = sys.firstEigenvalue * bFormH2Nd Ω kind u v := by
    intro v
    have hBase := sys.weak_first_equation v
    unfold aFormH2Nd bFormH2Nd at hBase ⊢
    change aFormJetNd Ω (amp • sys.firstEigenfunction.1) v.1 =
      sys.firstEigenvalue * bFormJetNd Ω kind (amp • sys.firstEigenfunction.1) v.1
    rw [aFormJetNd_smul_left, bFormJetNd_smul_left, hBase]
    ring
  -- Translation shift `q i` killing `b(x_i u, u) = 0`
  let BVal (w : Eucl n → ℝ) (hw : ContDiff ℝ smoothOrder w) : ℝ :=
    bScaleNd kind s * bFormH2Nd Ω kind (mulSmoothH2Nd hΩ_bdd w hw u) u
  have hBVal_one : BVal (fun _ => (1 : ℝ)) contDiff_const = 1 := by
    dsimp only [BVal]; rw [mulSmoothH2Nd_one hΩ_bdd u]; exact hNormUnit
  have hBVal_congr {wLeft wRight : Eucl n → ℝ}
      (hwLeft : ContDiff ℝ smoothOrder wLeft) (hwRight : ContDiff ℝ smoothOrder wRight)
      (heq : ∀ z, wLeft z = wRight z) : BVal wLeft hwLeft = BVal wRight hwRight := by
    dsimp only [BVal]; rw [mulSmoothH2Nd_congr_weight hΩ_bdd hwLeft hwRight heq u]
  have hBVal_add {wLeft wRight : Eucl n → ℝ}
      (hwLeft : ContDiff ℝ smoothOrder wLeft) (hwRight : ContDiff ℝ smoothOrder wRight) :
      BVal (fun z => wLeft z + wRight z) (hwLeft.add hwRight) =
        BVal wLeft hwLeft + BVal wRight hwRight := by
    dsimp only [BVal]
    rw [mulSmoothH2Nd_add_weight hΩ_bdd hwLeft hwRight u]
    unfold bFormH2Nd
    change bScaleNd kind s * bFormJetNd Ω kind ((mulSmoothH2Nd hΩ_bdd wLeft hwLeft u).1 +
      (mulSmoothH2Nd hΩ_bdd wRight hwRight u).1) u.1 = _
    rw [bFormJetNd_add_left]; ring
  have hBVal_const_mul (c : ℝ) {w : Eucl n → ℝ} (hw : ContDiff ℝ smoothOrder w) :
      BVal (fun z => c * w z) (contDiff_const.mul hw) = c * BVal w hw := by
    dsimp only [BVal]
    rw [mulSmoothH2Nd_const_mul_weight hΩ_bdd c hw u]
    unfold bFormH2Nd
    change bScaleNd kind s * bFormJetNd Ω kind (c • (mulSmoothH2Nd hΩ_bdd w hw u).1) u.1 = _
    rw [bFormJetNd_smul_left]; ring
  let hRaw (i : Fin n) : ContDiff ℝ smoothOrder (fun z : Eucl n => s * z i) :=
    contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff
  let q : Eucl n := fun i => BVal (fun z => s * z i) (hRaw i)
  let F : FrameNd n := ⟨s, hsPos, q⟩
  have hGaugeLin : ∀ i : Fin n,
      bFormH2Nd Ω kind (mulSmoothH2Nd hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i) u) u = 0 := by
    intro i
    have hB0 : BVal (frameCoord F i) (contDiff_frameCoord F i) = 0 := by
      have hL : ContDiff ℝ smoothOrder (fun z : Eucl n => 1 * (s * z i)) :=
        contDiff_const.mul (hRaw i)
      have hR : ContDiff ℝ smoothOrder (fun _ : Eucl n => (-q i) * (1 : ℝ)) :=
        contDiff_const.mul contDiff_const
      rw [hBVal_congr (contDiff_frameCoord F i) (hL.add hR)
            (fun z => by dsimp only [frameCoord, F]; ring),
          hBVal_add hL hR, hBVal_const_mul 1 (hRaw i), hBVal_const_mul (-q i) contDiff_const,
          hBVal_one]
      dsimp only [q]; ring
    exact (mul_eq_zero.mp hB0).resolve_left hbScalePos.ne'
  -- Assemble `NormalFormMomentsNd`
  let jf := mkJetFieldsNd Ω hΩ_bdd F u.1
  let mom := realMoments31OfJet Ω hΩ_bdd F u.1
  have hEigScaled : ∀ v : H2ZeroNd n Ω,
      (s⁻¹ ^ 4) * aFormH2Nd Ω u v = bScaleNd kind s * bFormH2Nd Ω kind u v := by
    intro v
    rw [huEq v, ← mul_assoc, hScaleLam1]
  have hRayScaled : ∀ v : H2ZeroNd n Ω,
      bFormH2Nd Ω kind v u = 0 →
      (sys.secondEigenvalue / sys.firstEigenvalue) * (bScaleNd kind s * bFormH2Nd Ω kind v v) ≤
        (s⁻¹ ^ 4) * aFormH2Nd Ω v v := by
    intro v hv
    have hvInit : bFormH2Nd Ω kind v sys.firstEigenfunction = 0 := by
      unfold bFormH2Nd at hv ⊢
      change bFormJetNd Ω kind v.1 (amp • sys.firstEigenfunction.1) = 0 at hv
      rw [bFormJetNd_smul_right] at hv
      exact (mul_eq_zero.mp hv).resolve_left hAmpPos.ne'
    have hRay := sys.rayleigh_orthog v hvInit
    have hS4 : (0 : ℝ) < s⁻¹ ^ 4 := by positivity
    have hSc := mul_le_mul_of_nonneg_left hRay (le_of_lt hS4)
    calc (sys.secondEigenvalue / sys.firstEigenvalue) * (bScaleNd kind s * bFormH2Nd Ω kind v v)
        = ((sys.secondEigenvalue / sys.firstEigenvalue) * bScaleNd kind s) *
            bFormH2Nd Ω kind v v := by ring
      _ = ((s⁻¹ ^ 4) * sys.secondEigenvalue) * bFormH2Nd Ω kind v v := by rw [← hScaleLam2]
      _ ≤ (s⁻¹ ^ 4) * aFormH2Nd Ω v v := by linarith [hSc]
  -- Evaluate the 4 `pdeNormFormsNd` equations
  let wR2 := mulSmoothH2Nd hΩ_bdd (frameR2 F) (contDiff_frameR2 F) u
  let wR4 := mulSmoothH2Nd hΩ_bdd (fun z => frameR2 F z * frameR2 F z)
    ((contDiff_frameR2 F).mul (contDiff_frameR2 F)) u
  obtain ⟨hwR2_u, hwR2_g, hwR2_lap⟩ := mkJetFieldsNd_mulSmoothH2Nd_r2 hΩ_bdd F u
  have hwR4_eq2 : wR4 = mulSmoothH2Nd hΩ_bdd (frameR2 F) (contDiff_frameR2 F) wR2 := by
    apply Subtype.ext
    refine h2ZeroNd_eq_of_smooth
      (continuous_mulSmoothJetNd Ω hΩ_bdd (fun z => frameR2 F z * frameR2 F z)
        ((contDiff_frameR2 F).mul (contDiff_frameR2 F)))
      ((continuous_mulSmoothJetNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F)).comp
        (continuous_mulSmoothJetNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F))) ?_ u
    intro φ
    simp only [Function.comp_apply, mulSmoothJetNd_smoothJetLpNd]
    congr 1; cases φ; simp [SmoothCompactSupportNd.mulSmooth]; funext z; ring
  obtain ⟨hwR4_u, hwR4_g, hwR4_lap⟩ := mkJetFieldsNd_mulSmoothH2Nd_r2 hΩ_bdd F wR2
  rw [← hwR4_eq2] at hwR4_u hwR4_g hwR4_lap
  have hwR4_u' : (mkJetFieldsNd Ω hΩ_bdd F wR4.1).u =
      mulContLpNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F).continuous jf.r2U := by
    rw [hwR4_u]
    change mulContLpNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F).continuous
      (mkJetFieldsNd Ω hΩ_bdd F wR2.1).u = _
    rw [hwR2_u]
  have mR2_sa (a b : Lp ℝ 2 (volume.restrict Ω)) :
      ⟪mulContLpNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F).continuous a, b⟫ =
        ⟪a, mulContLpNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F).continuous b⟫ :=
    inner_mulContLpNd_selfAdjoint hΩ_bdd (contDiff_frameR2 F).continuous a b
  have mX_sa (i : Fin n) (a b : Lp ℝ 2 (volume.restrict Ω)) :
      ⟪mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous a, b⟫ =
        ⟪a, mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous b⟫ :=
    inner_mulContLpNd_selfAdjoint hΩ_bdd (contDiff_frameCoord F i).continuous a b
  have hsum_xxU : (∑ i : Fin n, mulContLpNd Ω hΩ_bdd (frameCoord F i)
      (contDiff_frameCoord F i).continuous (jf.xU i)) = jf.r2U := by
    rw [Lp.ext_iff]
    have hAll : ∀ᵐ z ∂(volume.restrict Ω), ∀ i : Fin n,
        (mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous
          (jf.xU i) : Eucl n → ℝ) z = (frameCoord F i z) ^ 2 * (jf.u : Eucl n → ℝ) z := by
      rw [ae_all_iff]; intro i
      filter_upwards [mulContLpNd_coeFn hΩ_bdd (contDiff_frameCoord F i).continuous (jf.xU i),
        mulContLpNd_coeFn hΩ_bdd (contDiff_frameCoord F i).continuous jf.u] with z h1 h2
      change (jf.xU i : Eucl n → ℝ) z = frameCoord F i z * (jf.u : Eucl n → ℝ) z at h2
      rw [h1, h2]; ring
    filter_upwards [hAll, lp_coeFn_finsetSum (Finset.univ : Finset (Fin n)) _,
      mulContLpNd_coeFn hΩ_bdd (contDiff_frameR2 F).continuous jf.u] with z hall hs hr2
    dsimp only [jf, mkJetFieldsNd] at hall hr2 ⊢
    rw [hs, hr2, frameR2]; simp_rw [hall]; rw [← Finset.sum_mul]
  have hwR2_radG : (mkJetFieldsNd Ω hΩ_bdd F wR2.1).radG =
      (2 : ℝ) • jf.r2U + (∑ i : Fin n, mulContLpNd Ω hΩ_bdd (frameCoord F i)
        (contDiff_frameCoord F i).continuous (jf.r2G i)) := by
    have hterm : ∀ i : Fin n,
        mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous
          ((mkJetFieldsNd Ω hΩ_bdd F wR2.1).g i) =
        (2 : ℝ) • mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous
          (jf.xU i) +
        mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.r2G i) := by
      intro i; rw [hwR2_g i, map_add, map_smul]
    change (∑ i : Fin n, mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous
      ((mkJetFieldsNd Ω hΩ_bdd F wR2.1).g i)) = _
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, hsum_xxU]
  have hwR2_r2Lap : (mkJetFieldsNd Ω hΩ_bdd F wR2.1).r2Lap =
      (2 * (n : ℝ)) • jf.r2U +
      (4 : ℝ) • mulContLpNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F).continuous jf.radG +
      mulContLpNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F).continuous jf.r2Lap := by
    change mulContLpNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F).continuous
      (mkJetFieldsNd Ω hΩ_bdd F wR2.1).lap = _
    rw [hwR2_lap, map_add, map_add, map_smul, map_smul]; rfl
  have h_u_r2Lap : ⟪jf.u, jf.r2Lap⟫ = mom.uL2 := by
    dsimp only [jf, mkJetFieldsNd]; rw [← mR2_sa]; rfl
  have h_lap_r2G : (∑ i : Fin n, ⟪jf.lap, mulContLpNd Ω hΩ_bdd (frameCoord F i)
      (contDiff_frameCoord F i).continuous (jf.r2G i)⟫) = mom.rL3 := by
    have h' : ∀ i : Fin n, ⟪jf.lap, mulContLpNd Ω hΩ_bdd (frameCoord F i)
        (contDiff_frameCoord F i).continuous (jf.r2G i)⟫ =
        ⟪jf.r2Lap, mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g i)⟫ := by
      intro i; dsimp only [jf, mkJetFieldsNd]; rw [mulContLpNd_comm, ← mR2_sa]
    simp_rw [h', ← inner_sum]
    dsimp only [mom, realMoments31OfJet]; rfl
  have h_lap_mR2_radG : ⟪jf.lap, mulContLpNd Ω hΩ_bdd (frameR2 F)
      (contDiff_frameR2 F).continuous jf.radG⟫ = mom.rL3 := by
    dsimp only [jf, mkJetFieldsNd]
    rw [← mR2_sa]
    dsimp only [mom, realMoments31OfJet]; rfl
  have h_a_u_wR2 : (s⁻¹ ^ 4) * aFormH2Nd Ω u wR2 =
      2 * (n : ℝ) * mom.uL0 + 4 * mom.rL1 + mom.a2 := by
    rw [aFormH2Nd_eq_scaled_inner hΩ_bdd F u wR2, hwR2_lap,
      inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    have h1 : ⟪jf.lap, jf.u⟫ = mom.uL0 := real_inner_comm _ _
    have h2 : ⟪jf.lap, jf.radG⟫ = mom.rL1 := rfl
    have h3 : ⟪jf.lap, jf.r2Lap⟫ = mom.a2 := rfl
    rw [h1, h2, h3]
  have h_a_u_wR4 : (s⁻¹ ^ 4) * aFormH2Nd Ω u wR4 =
      4 * ((n : ℝ) + 2) * mom.uL2 + 8 * mom.rL3 + mom.a4 := by
    rw [aFormH2Nd_eq_scaled_inner hΩ_bdd F u wR4, hwR4_lap, hwR2_radG, hwR2_r2Lap, hwR2_u]
    simp only [inner_add_right, inner_smul_right, inner_sum]
    have h1 : ⟪jf.lap, jf.r2U⟫ = mom.uL2 := real_inner_comm _ _
    have h2 : ⟪jf.lap, mulContLpNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F).continuous jf.r2Lap⟫ =
        mom.a4 := by
      dsimp only [jf, mkJetFieldsNd]; rw [← mR2_sa]; rfl
    rw [h1, h_lap_r2G, h_lap_mR2_radG, h2]; ring
  have h_b_u_wR2_buckling : bScaleNd .buckling s * bFormH2Nd Ω .buckling u wR2 =
      2 * mom.ur1 + mom.d2 := by
    rw [bFormH2Nd_eq_scaled_inner hΩ_bdd .buckling F u wR2]
    dsimp only [wR2]
    simp_rw [hwR2_g, inner_add_right, inner_smul_right, Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
    have h1 : (∑ i : Fin n, ⟪jf.g i, jf.xU i⟫) = mom.ur1 := by
      have h' : ∀ i : Fin n, ⟪jf.g i, jf.xU i⟫ =
          ⟪jf.u, mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g i)⟫ := by
        intro i; dsimp only [jf, mkJetFieldsNd]; rw [← mX_sa i, real_inner_comm]
      simp_rw [h', ← inner_sum]; rfl
    have h2 : (∑ i : Fin n, ⟪jf.g i, jf.r2G i⟫) = mom.d2 :=
      Finset.sum_congr rfl (fun i _ => real_inner_comm _ _)
    rw [h1, h2]
  have h_b_u_wR4_buckling : bScaleNd .buckling s * bFormH2Nd Ω .buckling u wR4 =
      4 * mom.ur3 + mom.d4 := by
    rw [bFormH2Nd_eq_scaled_inner hΩ_bdd .buckling F u wR4]
    simp_rw [hwR4_g, inner_add_right, inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h_xU : ∀ i : Fin n,
        ⟪jf.g i, (mkJetFieldsNd Ω hΩ_bdd F wR2.1).xU i⟫ =
          ⟪jf.r2U, mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g i)⟫ := by
      intro i
      change ⟪jf.g i, mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous
        (mkJetFieldsNd Ω hΩ_bdd F wR2.1).u⟫ = _
      rw [hwR2_u, ← mX_sa i, real_inner_comm]
    have h1 : (∑ i : Fin n, ⟪jf.g i, (mkJetFieldsNd Ω hΩ_bdd F wR2.1).xU i⟫) = mom.ur3 := by
      simp_rw [h_xU, ← inner_sum]; rfl
    have h2 : (∑ i : Fin n, ⟪jf.g i, (mkJetFieldsNd Ω hΩ_bdd F wR2.1).r2G i⟫) =
        2 * mom.ur3 + mom.d4 := by
      have hterm : ∀ i : Fin n,
          ⟪jf.g i, (mkJetFieldsNd Ω hΩ_bdd F wR2.1).r2G i⟫ =
            2 * ⟪jf.r2U, mulContLpNd Ω hΩ_bdd (frameCoord F i)
              (contDiff_frameCoord F i).continuous (jf.g i)⟫ +
            ⟪jf.r2G i, jf.r2G i⟫ := by
        intro i
        change ⟪jf.g i, mulContLpNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F).continuous
          ((mkJetFieldsNd Ω hΩ_bdd F wR2.1).g i)⟫ = _
        rw [hwR2_g i, map_add, map_smul, inner_add_right, inner_smul_right]
        have ha : ⟪jf.g i, mulContLpNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F).continuous (jf.xU i)⟫ =
            ⟪jf.r2U, mulContLpNd Ω hΩ_bdd (frameCoord F i)
              (contDiff_frameCoord F i).continuous (jf.g i)⟫ := by
          dsimp only [jf, mkJetFieldsNd]
          rw [← mR2_sa, ← mX_sa i, mulContLpNd_comm, real_inner_comm, ← mR2_sa]
        have hb : ⟪jf.g i, mulContLpNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F).continuous (jf.r2G i)⟫ =
            ⟪jf.r2G i, jf.r2G i⟫ := by
          dsimp only [jf, mkJetFieldsNd]; rw [mR2_sa]
        rw [ha, hb]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← inner_sum]; rfl
    rw [h1, h2]; ring
  have hPde : ∀ f ∈ pdeNormFormsNd kind (n : Int), evalForm31 mom f = 0 := by
    have ha0_sc := hEigScaled u
    have hwR2_eq := hEigScaled wR2
    have hwR4_eq := hEigScaled wR4
    cases kind with
    | buckling =>
      intro f hf
      simp only [pdeNormFormsNd, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · dsimp only [evalForm31, mom, realMoments31OfJet]
        rw [bFormH2Nd_eq_scaled_inner hΩ_bdd .buckling F u u] at hNormUnit
        push_cast; linarith [hNormUnit]
      · dsimp only [evalForm31, mom, realMoments31OfJet]
        rw [aFormH2Nd_eq_scaled_inner hΩ_bdd F u u,
          bFormH2Nd_eq_scaled_inner hΩ_bdd .buckling F u u] at ha0_sc
        push_cast; linarith [ha0_sc]
      · dsimp only [evalForm31]
        rw [h_a_u_wR2, h_b_u_wR2_buckling] at hwR2_eq
        push_cast; linarith [hwR2_eq]
      · dsimp only [evalForm31]
        rw [h_a_u_wR4, h_b_u_wR4_buckling] at hwR4_eq
        push_cast; linarith [hwR4_eq]
    | plate =>
      intro f hf
      simp only [pdeNormFormsNd, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · dsimp only [evalForm31, mom, realMoments31OfJet]
        rw [bFormH2Nd_eq_scaled_inner hΩ_bdd .plate F u u] at hNormUnit
        push_cast; linarith [hNormUnit]
      · dsimp only [evalForm31, mom, realMoments31OfJet]
        rw [aFormH2Nd_eq_scaled_inner hΩ_bdd F u u,
          bFormH2Nd_eq_scaled_inner hΩ_bdd .plate F u u] at ha0_sc
        push_cast; linarith [ha0_sc]
      · dsimp only [evalForm31]
        rw [h_a_u_wR2, bFormH2Nd_eq_scaled_inner hΩ_bdd .plate F u wR2] at hwR2_eq
        dsimp only at hwR2_eq
        rw [hwR2_u, real_inner_comm] at hwR2_eq
        change 2 * (n : ℝ) * mom.uL0 + 4 * mom.rL1 + mom.a2 = mom.m2 at hwR2_eq
        push_cast; linarith [hwR2_eq]
      · dsimp only [evalForm31]
        rw [h_a_u_wR4, bFormH2Nd_eq_scaled_inner hΩ_bdd .plate F u wR4] at hwR4_eq
        dsimp only at hwR4_eq
        rw [hwR4_u'] at hwR4_eq
        have hm4 : ⟪jf.u, mulContLpNd Ω hΩ_bdd (frameR2 F) (contDiff_frameR2 F).continuous jf.r2U⟫ =
            mom.m4 := by
          dsimp only [jf, mkJetFieldsNd]; rw [← mR2_sa]; rfl
        rw [hm4] at hwR4_eq
        push_cast; linarith [hwR4_eq]
  -- Linear trial sum: `wLin i = mulSmoothH2Nd hΩ_bdd (frameCoord F i) _ u`
  let wLin (i : Fin n) : H2ZeroNd n Ω :=
    mulSmoothH2Nd hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i) u
  have haLin_sum : (∑ i : Fin n, (s⁻¹ ^ 4) * aFormH2Nd Ω (wLin i) (wLin i)) =
      evalForm31 mom aLinFormNd := by
    have hterm : ∀ i : Fin n, (s⁻¹ ^ 4) * aFormH2Nd Ω (wLin i) (wLin i) =
        4 * ⟪jf.g i, jf.g i⟫ + 4 * ⟪jf.g i, jf.xLap i⟫ + ⟪jf.xLap i, jf.xLap i⟫ := by
      intro i
      rw [aFormH2Nd_eq_scaled_inner hΩ_bdd F (wLin i) (wLin i),
        (mkJetFieldsNd_mulSmoothH2Nd_coord hΩ_bdd F i u).2.2]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      have hc : ⟪jf.xLap i, jf.g i⟫ = ⟪jf.g i, jf.xLap i⟫ := real_inner_comm _ _
      rw [hc]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : (∑ i : Fin n, ⟪jf.g i, jf.g i⟫) = mom.g0 := rfl
    have h2 : (∑ i : Fin n, ⟪jf.g i, jf.xLap i⟫) = mom.rL1 := by
      have h' : ∀ i : Fin n, ⟪jf.g i, jf.xLap i⟫ =
          ⟪mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.g i),
           jf.lap⟫ := by
        intro i; dsimp only [jf, mkJetFieldsNd]; rw [← mX_sa i]
      simp_rw [h', ← sum_inner, real_inner_comm]; rfl
    have h3 : (∑ i : Fin n, ⟪jf.xLap i, jf.xLap i⟫) = mom.a2 := by
      have h' : ∀ i : Fin n, ⟪jf.xLap i, jf.xLap i⟫ =
          ⟪mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous (jf.xLap i),
           jf.lap⟫ := by
        intro i; dsimp only [jf, mkJetFieldsNd]; rw [← mX_sa i]
      have hsum_xxL : (∑ i : Fin n, mulContLpNd Ω hΩ_bdd (frameCoord F i)
          (contDiff_frameCoord F i).continuous (jf.xLap i)) = jf.r2Lap := by
        rw [Lp.ext_iff]
        have hAll : ∀ᵐ z ∂(volume.restrict Ω), ∀ i : Fin n,
            (mulContLpNd Ω hΩ_bdd (frameCoord F i) (contDiff_frameCoord F i).continuous
              (jf.xLap i) : Eucl n → ℝ) z = (frameCoord F i z) ^ 2 * (jf.lap : Eucl n → ℝ) z := by
          rw [ae_all_iff]; intro i
          filter_upwards [mulContLpNd_coeFn hΩ_bdd (contDiff_frameCoord F i).continuous (jf.xLap i),
            mulContLpNd_coeFn hΩ_bdd (contDiff_frameCoord F i).continuous jf.lap] with z h1 h2
          change (jf.xLap i : Eucl n → ℝ) z = frameCoord F i z * (jf.lap : Eucl n → ℝ) z at h2
          rw [h1, h2]; ring
        filter_upwards [hAll, lp_coeFn_finsetSum (Finset.univ : Finset (Fin n)) _,
          mulContLpNd_coeFn hΩ_bdd (contDiff_frameR2 F).continuous jf.lap] with z hall hs hr2
        dsimp only [jf, mkJetFieldsNd] at hall hr2 ⊢
        rw [hs, hr2, frameR2]; simp_rw [hall]; rw [← Finset.sum_mul]
      simp_rw [h', ← sum_inner, hsum_xxL, real_inner_comm]; rfl
    rw [h1, h2, h3]
    dsimp only [evalForm31, aLinFormNd]; ring
  have hbLin_sum : (∑ i : Fin n, bScaleNd kind s * bFormH2Nd Ω kind (wLin i) (wLin i)) =
      evalForm31 mom (bLinFormNd kind (n : Int)) :=
    hbLin_sum_helper hΩ_bdd F u hsum_xxU
  have hbLin_nonneg : 0 ≤ evalForm31 mom (bLinFormNd kind (n : Int)) := by
    rw [← hbLin_sum]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg hbScalePos.le
      (bFormJetNd_self_nonneg Ω kind (wLin i).1))
  have hritz_lin : (sys.secondEigenvalue / sys.firstEigenvalue) *
      evalForm31 mom (bLinFormNd kind (n : Int)) ≤ evalForm31 mom aLinFormNd := by
    rw [← hbLin_sum, ← haLin_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hRayScaled (wLin i) (hGaugeLin i))
  -- Radial quadratic trial `wPerp = wR2 - kappa • u`
  let kappa : ℝ := evalForm31 mom (kappaFormNd kind)
  have hkappa_eq : bScaleNd kind s * bFormH2Nd Ω kind wR2 u = kappa := by
    have hsymm : bFormH2Nd Ω kind wR2 u = bFormH2Nd Ω kind u wR2 := by
      unfold bFormH2Nd; rw [bFormJetNd_symm]
    rw [hsymm]
    cases kind with
    | plate =>
      rw [bFormH2Nd_eq_scaled_inner hΩ_bdd .plate F u wR2]
      dsimp only [wR2] at *; rw [hwR2_u]
      dsimp only [kappa, evalForm31, kappaFormNd, mom, realMoments31OfJet]
      rw [real_inner_comm]; ring
    | buckling =>
      rw [h_b_u_wR2_buckling]
      dsimp only [kappa, evalForm31, kappaFormNd, mom, realMoments31OfJet]; ring
  let wPerp : H2ZeroNd n Ω := wR2 - kappa • u
  have hwPerp_orth : bFormH2Nd Ω kind wPerp u = 0 := by
    have hB0 : bScaleNd kind s * bFormH2Nd Ω kind wPerp u = 0 := by
      unfold bFormH2Nd
      have hwP : wPerp.1 = wR2.1 + (-kappa) • u.1 := by
        dsimp only [wPerp]; rw [sub_eq_add_neg, neg_smul]; rfl
      rw [hwP, bFormJetNd_add_left, bFormJetNd_smul_left, mul_add, mul_left_comm (bScaleNd kind s) (-kappa)]
      have h1 : bScaleNd kind s * bFormJetNd Ω kind wR2.1 u.1 = kappa := hkappa_eq
      have h2 : bScaleNd kind s * bFormJetNd Ω kind u.1 u.1 = 1 := hNormUnit
      rw [h1, h2]; ring
    exact (mul_eq_zero.mp hB0).resolve_left hbScalePos.ne'
  have haRad_eq : (s⁻¹ ^ 4) * aFormH2Nd Ω wR2 wR2 = evalForm31 mom (aRadFormNd (n : Int)) := by
    rw [aFormH2Nd_eq_scaled_inner hΩ_bdd F wR2 wR2]
    dsimp only [wR2] at *; rw [hwR2_lap]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have h1 : ⟪jf.u, jf.u⟫ = mom.m0 := rfl
    have h2 : ⟪jf.radG, jf.radG⟫ = mom.r2 := rfl
    have h3 : ⟪jf.r2Lap, jf.r2Lap⟫ = mom.a4 := rfl
    have h4 : ⟪jf.u, jf.radG⟫ = mom.ur1 := rfl
    have h5 : ⟪jf.radG, jf.u⟫ = mom.ur1 := real_inner_comm _ _
    have h6 : ⟪jf.u, jf.r2Lap⟫ = mom.uL2 := h_u_r2Lap
    have h7 : ⟪jf.r2Lap, jf.u⟫ = mom.uL2 := (real_inner_comm _ _).trans h_u_r2Lap
    have h8 : ⟪jf.radG, jf.r2Lap⟫ = mom.rL3 := real_inner_comm _ _
    have h9 : ⟪jf.r2Lap, jf.radG⟫ = mom.rL3 := rfl
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    dsimp only [evalForm31, aRadFormNd]; push_cast; ring
  have hbRad_eq : bScaleNd kind s * bFormH2Nd Ω kind wR2 wR2 = evalForm31 mom (bRadFormNd kind) :=
    hbRad_eq_helper hΩ_bdd F u hwR2_u hwR2_g hsum_xxU
  have hbPerp_eq : bScaleNd kind s * bFormH2Nd Ω kind wPerp wPerp =
      evalForm31 mom (bRadFormNd kind) - kappa ^ 2 := by
    unfold bFormH2Nd
    have hwP : wPerp.1 = wR2.1 + (-kappa) • u.1 := by
      dsimp only [wPerp]; rw [sub_eq_add_neg, neg_smul]; rfl
    rw [hwP, bFormJetNd_add_left, bFormJetNd_add_right, bFormJetNd_add_right,
      bFormJetNd_smul_left, bFormJetNd_smul_right, bFormJetNd_smul_left, bFormJetNd_smul_right]
    have hsymm : bFormJetNd Ω kind u.1 wR2.1 = bFormJetNd Ω kind wR2.1 u.1 :=
      bFormJetNd_symm Ω kind u.1 wR2.1
    rw [hsymm]
    have h1 : bScaleNd kind s * bFormJetNd Ω kind wR2.1 wR2.1 = evalForm31 mom (bRadFormNd kind) :=
      hbRad_eq
    have h2 : bScaleNd kind s * bFormJetNd Ω kind wR2.1 u.1 = kappa := hkappa_eq
    have h3 : bScaleNd kind s * bFormJetNd Ω kind u.1 u.1 = 1 := hNormUnit
    calc bScaleNd kind s * (bFormJetNd Ω kind wR2.1 wR2.1 + -kappa * bFormJetNd Ω kind wR2.1 u.1 +
          (-kappa * bFormJetNd Ω kind wR2.1 u.1 + -kappa * (-kappa * bFormJetNd Ω kind u.1 u.1)))
        = bScaleNd kind s * bFormJetNd Ω kind wR2.1 wR2.1 -
          2 * kappa * (bScaleNd kind s * bFormJetNd Ω kind wR2.1 u.1) +
          kappa ^ 2 * (bScaleNd kind s * bFormJetNd Ω kind u.1 u.1) := by ring
      _ = evalForm31 mom (bRadFormNd kind) - kappa ^ 2 := by rw [h1, h2, h3]; ring
  have haPerp_eq : (s⁻¹ ^ 4) * aFormH2Nd Ω wPerp wPerp =
      evalForm31 mom (aRadFormNd (n : Int)) - kappa ^ 2 :=
    haPerp_eq_helper hΩ_bdd F s kappa u wR2 hNormUnit hEigScaled hkappa_eq haRad_eq
  exact ⟨{
    hn := sys.hn
    mom := mom
    eq_zero := fun f hf => by
      simp only [eqFormsNd, List.mem_append] at hf
      rcases hf with hkin | hpde
      · exact realMoments31OfJet_kinematic_zero hΩ_bdd F u f hkin
      · exact hPde f hpde
    gramS_psd := realMoments31OfJet_gramS_psd hΩ_bdd F u.1
    gramV_psd := realMoments31OfJet_gramV_psd hΩ_bdd F u.1
    gramA_psd := realMoments31OfJet_gramA_psd hΩ_bdd F u.1
    gramNT_psd := realMoments31OfJet_gramNT_psd hΩ_bdd F u
    bLin_nonneg := hbLin_nonneg
    ritz_lin := hritz_lin
    bRad_orth_nonneg := by
      rw [← hbPerp_eq]
      exact mul_nonneg hbScalePos.le (bFormJetNd_self_nonneg Ω kind wPerp.1)
    ritz_rad := by
      rw [← hbPerp_eq, ← haPerp_eq]
      exact hRayScaled wPerp hwPerp_orth }⟩
