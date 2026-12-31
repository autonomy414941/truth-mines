module

public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.SphericalSpin2WitnessCollar

/-!
# Part 3D-2: Principal-Frame Tidal Curvature and `O(2)` Frame Invariance of the Spin-`2` Witness

Evaluates the screen tidal Riemann curvature components `R(E₄, ·, E₄, ·)` on `(MWit, gWit, cLCWit)`
via `tidal_riccati_component4` in the `SO(2)`-adapted principal orthonormal screen frame
`(EThetaWit, EPhiWit)`, proving `R₁₁ + R₂₂ = 0` everywhere and `‖psi_tf‖ = |αPrWit|` away from poles.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian.NullOptics (
  scalarRate4 screenField4 SmoothTangentFieldOn4 MDiffTangentFieldAt4 chiScreen4 omegaSpin4
  alphaTidal4 chiScreen4_sub_comm tidal_riccati_component4)

open TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4 (
  spatialProj4 joinTimeSpatial4 spatialProj4_joinTimeSpatial4)

open MeasureTheory Filter Topology Set Bundle Function
open scoped ENNReal Topology Manifold ContDiff InnerProductSpace
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel
open TruthMines.Results.AsymptoticallyKasnerInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)
local notation "⟪" x ", " y "⟫" => inner ℝ x y

private lemma mfderiv_eventually_const_zero_curv (f : MWit → ℝ) (c : ℝ) {p : MWit}
    (h : f =ᶠ[𝓝 p] fun _ => c) (v : TangentSpace I₄ p) :
    mfderiv I₄ 𝓘(ℝ, ℝ) f p v = 0 := by
  rw [h.mfderiv_eq]; simp

/-! ### 3. Principal Orthonormal Screen Frame `(E_θ, E_φ)` and Tidal Curvature Evaluation -/

def uTheta3 (ξ : Vec3) : Vec3 :=
  (Real.sqrt (1 - (ξ 2) ^ 2))⁻¹ •
    (-(ξ 2 * ξ 0) • EuclideanSpace.single 0 (1 : ℝ) -
      (ξ 2 * ξ 1) • EuclideanSpace.single 1 (1 : ℝ) +
      (1 - (ξ 2) ^ 2) • EuclideanSpace.single 2 (1 : ℝ))

def uPhi3 (ξ : Vec3) : Vec3 :=
  (Real.sqrt (1 - (ξ 2) ^ 2))⁻¹ •
    (-(ξ 1) • EuclideanSpace.single 0 (1 : ℝ) +
      (ξ 0) • EuclideanSpace.single 1 (1 : ℝ))

private lemma sq_lt_one_of_abs_lt_one {r : ℝ} (h : |r| < 1) : r ^ 2 < 1 := by
  rw [← sq_abs]; nlinarith [abs_nonneg r, h]

lemma uTheta3_apply_0 (ξ : Vec3) :
    (uTheta3 ξ) 0 = -(Real.sqrt (1 - (ξ 2) ^ 2))⁻¹ * (ξ 2 * ξ 0) := by
  simp [uTheta3, EuclideanSpace.single]

lemma uTheta3_apply_1 (ξ : Vec3) :
    (uTheta3 ξ) 1 = -(Real.sqrt (1 - (ξ 2) ^ 2))⁻¹ * (ξ 2 * ξ 1) := by
  simp [uTheta3, EuclideanSpace.single]

lemma uTheta3_apply_2 (ξ : Vec3) :
    (uTheta3 ξ) 2 = (Real.sqrt (1 - (ξ 2) ^ 2))⁻¹ * (1 - (ξ 2) ^ 2) := by
  simp [uTheta3, EuclideanSpace.single]

lemma uPhi3_apply_0 (ξ : Vec3) :
    (uPhi3 ξ) 0 = -(Real.sqrt (1 - (ξ 2) ^ 2))⁻¹ * (ξ 1) := by
  simp [uPhi3, EuclideanSpace.single]

lemma uPhi3_apply_1 (ξ : Vec3) :
    (uPhi3 ξ) 1 = (Real.sqrt (1 - (ξ 2) ^ 2))⁻¹ * (ξ 0) := by
  simp [uPhi3, EuclideanSpace.single]

lemma uPhi3_apply_2 (ξ : Vec3) :
    (uPhi3 ξ) 2 = 0 := by
  simp [uPhi3, EuclideanSpace.single]

lemma contDiffOn_uTheta3 : ContDiffOn ℝ (⊤ : ℕ∞) uTheta3 {ξ : Vec3 | |ξ 2| < 1} := by
  intro ξ hξ
  have hq_pos : 0 < 1 - (ξ 2) ^ 2 := sub_pos.mpr (sq_lt_one_of_abs_lt_one hξ)
  have hq : 1 - (ξ 2) ^ 2 ≠ 0 := hq_pos.ne'
  have hc : ∀ k : Fin 3, ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec3 => z k) ξ :=
    fun k => (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt
  have hq_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec3 => 1 - (z 2) ^ 2) ξ :=
    contDiffAt_const.sub ((hc 2).pow 2)
  have hinv_sqrt : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec3 => (Real.sqrt (1 - (z 2) ^ 2))⁻¹) ξ :=
    (hq_cd.sqrt hq).inv (Real.sqrt_ne_zero'.mpr hq_pos)
  have hvec : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec3 =>
      -(z 2 * z 0) • (EuclideanSpace.single 0 (1 : ℝ) : Vec3) -
        (z 2 * z 1) • EuclideanSpace.single 1 (1 : ℝ) +
        (1 - (z 2) ^ 2) • EuclideanSpace.single 2 (1 : ℝ)) ξ :=
    ((((hc 2).mul (hc 0)).neg.smul contDiffAt_const).sub
      (((hc 2).mul (hc 1)).smul contDiffAt_const)).add (hq_cd.smul contDiffAt_const)
  exact (hinv_sqrt.smul hvec).contDiffWithinAt

lemma contDiffOn_uPhi3 : ContDiffOn ℝ (⊤ : ℕ∞) uPhi3 {ξ : Vec3 | |ξ 2| < 1} := by
  intro ξ hξ
  have hq_pos : 0 < 1 - (ξ 2) ^ 2 := sub_pos.mpr (sq_lt_one_of_abs_lt_one hξ)
  have hq : 1 - (ξ 2) ^ 2 ≠ 0 := hq_pos.ne'
  have hc : ∀ k : Fin 3, ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec3 => z k) ξ :=
    fun k => (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt
  have hq_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec3 => 1 - (z 2) ^ 2) ξ :=
    contDiffAt_const.sub ((hc 2).pow 2)
  have hinv_sqrt : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec3 => (Real.sqrt (1 - (z 2) ^ 2))⁻¹) ξ :=
    (hq_cd.sqrt hq).inv (Real.sqrt_ne_zero'.mpr hq_pos)
  have hvec : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec3 =>
      -(z 1) • (EuclideanSpace.single 0 (1 : ℝ) : Vec3) +
        (z 0) • EuclideanSpace.single 1 (1 : ℝ)) ξ :=
    ((hc 1).neg.smul contDiffAt_const).add ((hc 0).smul contDiffAt_const)
  exact (hinv_sqrt.smul hvec).contDiffWithinAt

lemma uTheta3_uPhi3_algebra {ξ : Vec3}
    (hξ : (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 = 1) (hlt : |ξ 2| < 1) :
    let q := 1 - (ξ 2) ^ 2
    ⟪ξ, uTheta3 ξ⟫ = 0 ∧
    ⟪ξ, uPhi3 ξ⟫ = 0 ∧
    ⟪uTheta3 ξ, uTheta3 ξ⟫ = 1 ∧
    ⟪uPhi3 ξ, uPhi3 ξ⟫ = 1 ∧
    ⟪uTheta3 ξ, uPhi3 ξ⟫ = 0 ∧
    (uTheta3 ξ) 2 = Real.sqrt q ∧
    wCrossFunctional ξ (uTheta3 ξ) = 0 ∧
    (uPhi3 ξ) 2 = 0 ∧
    wCrossFunctional ξ (uPhi3 ξ) = Real.sqrt q := by
  intro q
  have hq_pos : 0 < q := sub_pos.mpr (sq_lt_one_of_abs_lt_one hlt)
  have hρ_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hρ_ne : Real.sqrt (1 - (ξ 2) ^ 2) ≠ 0 := hρ_pos.ne'
  have hρ_sq : Real.sqrt (1 - (ξ 2) ^ 2) ^ 2 = 1 - (ξ 2) ^ 2 := Real.sq_sqrt hq_pos.le
  have h01_sq : (ξ 0) ^ 2 + (ξ 1) ^ 2 = 1 - (ξ 2) ^ 2 := by linarith [hξ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [uTheta3_apply_0, uTheta3_apply_1, uTheta3_apply_2, RCLike.inner_apply, conj_trivial]
    field_simp [hρ_ne]
    simp only [mul_zero]
    linear_combination -(ξ 2) * h01_sq
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [uPhi3_apply_0, uPhi3_apply_1, uPhi3_apply_2, RCLike.inner_apply, conj_trivial]
    ring
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [uTheta3_apply_0, uTheta3_apply_1, uTheta3_apply_2, RCLike.inner_apply, conj_trivial]
    field_simp [hρ_ne]; rw [hρ_sq]; nlinarith [h01_sq, hξ]
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [uPhi3_apply_0, uPhi3_apply_1, uPhi3_apply_2, RCLike.inner_apply, conj_trivial]
    field_simp [hρ_ne]; rw [hρ_sq]; linarith [h01_sq]
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [uTheta3_apply_0, uTheta3_apply_1, uTheta3_apply_2,
      uPhi3_apply_0, uPhi3_apply_1, uPhi3_apply_2, RCLike.inner_apply, conj_trivial]
    ring
  · simp only [uTheta3_apply_2]
    dsimp [q]; field_simp [hρ_ne]; linarith [hρ_sq]
  · rw [wCrossFunctional_apply]
    simp only [uTheta3_apply_0, uTheta3_apply_1]
    ring
  · exact uPhi3_apply_2 ξ
  · rw [wCrossFunctional_apply]
    simp only [uPhi3_apply_0, uPhi3_apply_1]
    dsimp [q]; field_simp [hρ_ne]; linarith [h01_sq, hρ_sq]

lemma decomp_perp_uTheta_uPhi {ξ V : Vec3}
    (hξ : (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 = 1) (hlt : |ξ 2| < 1)
    (hperp : ⟪ξ, V⟫ = 0) :
    let q := 1 - (ξ 2) ^ 2
    V = ((V 2) / Real.sqrt q) • uTheta3 ξ +
      (wCrossFunctional ξ V / Real.sqrt q) • uPhi3 ξ := by
  intro q
  have hq_pos : 0 < q := sub_pos.mpr (sq_lt_one_of_abs_lt_one hlt)
  have hρ_ne : Real.sqrt (1 - (ξ 2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  have hρ_sq : Real.sqrt (1 - (ξ 2) ^ 2) ^ 2 = 1 - (ξ 2) ^ 2 := Real.sq_sqrt hq_pos.le
  have h01_sq : (ξ 0) ^ 2 + (ξ 1) ^ 2 = 1 - (ξ 2) ^ 2 := by linarith [hξ]
  have hinner : (ξ 0) * (V 0) + (ξ 1) * (V 1) + (ξ 2) * (V 2) = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hperp
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hperp
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      uTheta3_apply_0, uPhi3_apply_0, wCrossFunctional_apply, q]
    field_simp [hρ_ne]; rw [hρ_sq]
    linear_combination -(V 0) * h01_sq + (ξ 0) * hinner
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      uTheta3_apply_1, uPhi3_apply_1, wCrossFunctional_apply, q]
    field_simp [hρ_ne]; rw [hρ_sq]
    linear_combination -(V 1) * h01_sq + (ξ 1) * hinner
  · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      uTheta3_apply_2, uPhi3_apply_2, wCrossFunctional_apply, q]
    field_simp [hρ_ne]; rw [hρ_sq]; ring

lemma bScreenWit_uTheta_uPhi (v : ℝ) {ξ : Vec3}
    (hξ : (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 = 1) (hlt : |ξ 2| < 1) :
    let q := 1 - (ξ 2) ^ 2
    bScreenWit v ξ (uTheta3 ξ) (uTheta3 ξ) = Real.exp (2 * alphaWit v ξ + q * psiWit v) ∧
    bScreenWit v ξ (uPhi3 ξ) (uPhi3 ξ) = Real.exp (2 * alphaWit v ξ - q * psiWit v) ∧
    bScreenWit v ξ (uTheta3 ξ) (uPhi3 ξ) = 0 := by
  intro q
  obtain ⟨_, _, hθθ, hφφ, hθφ, hθ2, hwθ, hφ2, hwφ⟩ := uTheta3_uPhi3_algebra hξ hlt
  have hq_pos : 0 < q := sub_pos.mpr (sq_lt_one_of_abs_lt_one hlt)
  have hρ_sq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_pos.le
  have hsinhc : psiWit v * sinhcReal (q * psiWit v) * q = Real.sinh (q * psiWit v) := by
    have : psiWit v * sinhcReal (q * psiWit v) * q =
        (q * psiWit v) * sinhcReal (q * psiWit v) := by ring
    rw [this, mul_sinhcReal]
  have hcosh_add : ∀ x : ℝ, Real.cosh x + Real.sinh x = Real.exp x := fun x => by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hcosh_sub : ∀ x : ℝ, Real.cosh x - Real.sinh x = Real.exp (-x) := fun x => by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [bScreenWit_apply, sigmaBilinS2_apply, hθθ, hθ2, hwθ]
    dsimp [q] at hρ_sq hsinhc ⊢
    rw [hρ_sq]
    have hq0 : 1 - (ξ 2) ^ 2 - 0 * 0 = 1 - (ξ 2) ^ 2 := by ring
    rw [mul_one, hq0, hsinhc, hcosh_add, ← Real.exp_add]
  · rw [bScreenWit_apply, sigmaBilinS2_apply, hφφ, hφ2, hwφ]
    dsimp [q] at hρ_sq hsinhc ⊢
    rw [hρ_sq]
    have hq0 : psiWit v * sinhcReal ((1 - (ξ 2) ^ 2) * psiWit v) * (0 * 0 - (1 - (ξ 2) ^ 2)) =
        -(psiWit v * sinhcReal ((1 - (ξ 2) ^ 2) * psiWit v) * (1 - (ξ 2) ^ 2)) := by ring
    rw [mul_one, hq0, hsinhc, ← sub_eq_add_neg, hcosh_sub, ← Real.exp_add, ← sub_eq_add_neg]
  · rw [bScreenWit_apply, sigmaBilinS2_apply, hθφ, hθ2, hwθ, hφ2, hwφ]
    ring

def WEqOpen4 : Set Vec4 :=
  {w : Vec4 | w ∈ WShellOpen4 ∧ |(xiSpatial4 w) 2| < 1}

lemma isOpen_WEqOpen4 : IsOpen WEqOpen4 := by
  have hr_open : IsOpen {w : Vec4 | 0 < rSpatial4 w} :=
    isOpen_lt continuous_const continuous_rSpatial4
  have hξ2_cont : ContinuousOn (fun w : Vec4 => |(xiSpatial4 w) 2|) {w : Vec4 | 0 < rSpatial4 w} :=
    continuous_abs.comp_continuousOn
      ((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).continuous.comp_continuousOn contDiffOn_xiSpatial4.continuousOn)
  have hopen2 : IsOpen {w : Vec4 | 0 < rSpatial4 w ∧ |(xiSpatial4 w) 2| < 1} :=
    hξ2_cont.isOpen_inter_preimage hr_open (isOpen_Iio)
  have heq : WEqOpen4 = WShellOpen4 ∩ {w : Vec4 | 0 < rSpatial4 w ∧ |(xiSpatial4 w) 2| < 1} := by
    ext w; simp only [WEqOpen4, mem_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, rSpatial4_pos_of_WShellOpen4 h1, h2⟩,
           fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  rw [heq]
  exact isOpen_WShellOpen4.inter hopen2

def UEqWit : Set MWit :=
  {x : MWit | (x : Vec4) ∈ WEqOpen4}

lemma isOpen_UEqWit : IsOpen UEqWit :=
  isOpen_WEqOpen4.preimage continuous_subtype_val

def lamThetaMod (w : Vec4) : ℝ :=
  alphaWit (rSpatial4 w - 2) (xiSpatial4 w) +
    (1 / 2 : ℝ) * (1 - ((xiSpatial4 w) 2) ^ 2) * psiWit (rSpatial4 w - 2)

def lamPhiMod (w : Vec4) : ℝ :=
  alphaWit (rSpatial4 w - 2) (xiSpatial4 w) -
    (1 / 2 : ℝ) * (1 - ((xiSpatial4 w) 2) ^ 2) * psiWit (rSpatial4 w - 2)

def EThetaMod (w : Vec4) : Vec4 :=
  Real.exp (-lamThetaMod w) • S_mod uTheta3 w

def EPhiMod (w : Vec4) : Vec4 :=
  Real.exp (-lamPhiMod w) • S_mod uPhi3 w

def EThetaWit (x : MWit) : TangentSpace I₄ x :=
  EThetaMod (x : Vec4)

def EPhiWit (x : MWit) : TangentSpace I₄ x :=
  EPhiMod (x : Vec4)

lemma contDiffOn_lamTheta_lamPhi :
    ContDiffOn ℝ (⊤ : ℕ∞) lamThetaMod WShellOpen4 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) lamPhiMod WShellOpen4 := by
  have hr_sub : WShellOpen4 ⊆ {w : Vec4 | 0 < rSpatial4 w} :=
    fun _ hw => rSpatial4_pos_of_WShellOpen4 hw
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => rSpatial4 w - 2) WShellOpen4 :=
    (contDiffOn_rSpatial4.mono hr_sub).sub contDiffOn_const
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => aLogWit (rSpatial4 w - 2)) WShellOpen4 :=
    contDiffOn_aLogWit.comp hv fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => psiWit (rSpatial4 w - 2)) WShellOpen4 :=
    contDiffOn_psiWit.comp hv fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hξ2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => (xiSpatial4 w) 2) WShellOpen4 :=
    (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (contDiffOn_xiSpatial4.mono hr_sub)
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => 1 - ((xiSpatial4 w) 2) ^ 2) WShellOpen4 :=
    contDiffOn_const.sub (hξ2.pow 2)
  have hα : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Vec4 => alphaWit (rSpatial4 w - 2) (xiSpatial4 w)) WShellOpen4 :=
    (hq.pow 2).mul ha
  have hhalf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Vec4 => (1 / 2 : ℝ) * (1 - ((xiSpatial4 w) 2) ^ 2) * psiWit (rSpatial4 w - 2))
      WShellOpen4 :=
    (contDiffOn_const.mul hq).mul hp
  exact ⟨hα.add hhalf, hα.sub hhalf⟩

lemma contDiffOn_EThetaMod : ContDiffOn ℝ (⊤ : ℕ∞) EThetaMod WEqOpen4 := by
  have hr_sub : WEqOpen4 ⊆ {w : Vec4 | 0 < rSpatial4 w} :=
    fun _ hw => rSpatial4_pos_of_WShellOpen4 hw.1
  have hS : ContDiffOn ℝ (⊤ : ℕ∞) (S_mod uTheta3) WEqOpen4 := by
    have heq : S_mod uTheta3 = fun z : Vec4 =>
        rSpatial4 z • joinTimeSpatialCLM4 (0, uTheta3 (xiSpatial4 z)) :=
      funext fun z => by simp [S_mod, joinTimeSpatialCLM4_apply]
    rw [heq]
    exact (contDiffOn_rSpatial4.mono hr_sub).smul
      (joinTimeSpatialCLM4.contDiff.comp_contDiffOn
        (contDiffOn_const.prodMk
          (contDiffOn_uTheta3.comp (contDiffOn_xiSpatial4.mono hr_sub) fun _ hw => hw.2)))
  exact (Real.contDiff_exp.comp_contDiffOn
    (contDiffOn_lamTheta_lamPhi.1.neg.mono fun _ hw => hw.1)).smul hS

lemma contDiffOn_EPhiMod : ContDiffOn ℝ (⊤ : ℕ∞) EPhiMod WEqOpen4 := by
  have hr_sub : WEqOpen4 ⊆ {w : Vec4 | 0 < rSpatial4 w} :=
    fun _ hw => rSpatial4_pos_of_WShellOpen4 hw.1
  have hS : ContDiffOn ℝ (⊤ : ℕ∞) (S_mod uPhi3) WEqOpen4 := by
    have heq : S_mod uPhi3 = fun z : Vec4 =>
        rSpatial4 z • joinTimeSpatialCLM4 (0, uPhi3 (xiSpatial4 z)) :=
      funext fun z => by simp [S_mod, joinTimeSpatialCLM4_apply]
    rw [heq]
    exact (contDiffOn_rSpatial4.mono hr_sub).smul
      (joinTimeSpatialCLM4.contDiff.comp_contDiffOn
        (contDiffOn_const.prodMk
          (contDiffOn_uPhi3.comp (contDiffOn_xiSpatial4.mono hr_sub) fun _ hw => hw.2)))
  exact (Real.contDiff_exp.comp_contDiffOn
    (contDiffOn_lamTheta_lamPhi.2.neg.mono fun _ hw => hw.1)).smul hS

lemma smooth_EThetaWit : SmoothTangentFieldOn4 UEqWit EThetaWit :=
  smoothTangentFieldOn_of_contDiffOn isOpen_WEqOpen4 contDiffOn_EThetaMod

lemma smooth_EPhiWit : SmoothTangentFieldOn4 UEqWit EPhiWit :=
  smoothTangentFieldOn_of_contDiffOn isOpen_WEqOpen4 contDiffOn_EPhiMod

lemma principalFrame_orthonormal {x : MWit} (hx : x ∈ UEqWit) :
    gWit.form x (e₄_wit x) (e₄_wit x) = 0 ∧
    gWit.form x (e₄_wit x) (EThetaWit x) = 0 ∧
    gWit.form x (e₄_wit x) (EPhiWit x) = 0 ∧
    gWit.form x (EThetaWit x) (EThetaWit x) = 1 ∧
    gWit.form x (EPhiWit x) (EPhiWit x) = 1 ∧
    gWit.form x (EThetaWit x) (EPhiWit x) = 0 := by
  have hr := rSpatial4_pos_of_WShellOpen4 hx.1
  have hξ_sq : ((xiSpatial4 (x : Vec4)) 0) ^ 2 + ((xiSpatial4 (x : Vec4)) 1) ^ 2 +
      ((xiSpatial4 (x : Vec4)) 2) ^ 2 = 1 :=
    norm_iotaS2Wit_sq ⟨xiSpatial4 (x : Vec4), xiSpatial4_mem_sphere hr⟩
  obtain ⟨hξθ, hξφ, _, _, _, _, _, _, _⟩ := uTheta3_uPhi3_algebra hξ_sq hx.2
  obtain ⟨hbθθ, hbφφ, hbθφ⟩ := bScreenWit_uTheta_uPhi (rSpatial4 (x : Vec4) - 2) hξ_sq hx.2
  have hθ0 : (EThetaMod (x : Vec4)) 0 = 0 := by simp [EThetaMod, S_mod, joinTimeSpatial4]
  have hφ0 : (EPhiMod (x : Vec4)) 0 = 0 := by simp [EPhiMod, S_mod, joinTimeSpatial4]
  have hsp_θ : spatialProj4 (S_mod uTheta3 (x : Vec4)) =
      rSpatial4 (x : Vec4) • uTheta3 (xiSpatial4 (x : Vec4)) := by
    rw [← spatialProjCLM4_apply, S_mod, map_smul, spatialProjCLM4_apply, spatialProj4_joinTimeSpatial4]
  have hsp_φ : spatialProj4 (S_mod uPhi3 (x : Vec4)) =
      rSpatial4 (x : Vec4) • uPhi3 (xiSpatial4 (x : Vec4)) := by
    rw [← spatialProjCLM4_apply, S_mod, map_smul, spatialProjCLM4_apply, spatialProj4_joinTimeSpatial4]
  have hθ_dv : dvCLM4 (x : Vec4) (EThetaMod (x : Vec4)) = 0 := by
    rw [EThetaMod, map_smul, dvCLM4_apply, hsp_θ, inner_smul_right, hξθ, mul_zero, smul_zero]
  have hφ_dv : dvCLM4 (x : Vec4) (EPhiMod (x : Vec4)) = 0 := by
    rw [EPhiMod, map_smul, dvCLM4_apply, hsp_φ, inner_smul_right, hξφ, mul_zero, smul_zero]
  have hθ_vp : vPerpCLM4 (x : Vec4) (EThetaMod (x : Vec4)) =
      Real.exp (-lamThetaMod (x : Vec4)) • uTheta3 (xiSpatial4 (x : Vec4)) := by
    rw [EThetaMod, map_smul, vPerpCLM4_apply, hsp_θ,
      inner_smul_right, hξθ, mul_zero, zero_smul, sub_zero, inv_smul_smul₀ hr.ne']
  have hφ_vp : vPerpCLM4 (x : Vec4) (EPhiMod (x : Vec4)) =
      Real.exp (-lamPhiMod (x : Vec4)) • uPhi3 (xiSpatial4 (x : Vec4)) := by
    rw [EPhiMod, map_smul, vPerpCLM4_apply, hsp_φ,
      inner_smul_right, hξφ, mul_zero, zero_smul, sub_zero, inv_smul_smul₀ hr.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [form_e₄_wit]; simp [e₄_wit, e₄_mod, R_mod, joinTimeSpatial4]
  · change gWit.form x (e₄_wit x) (EThetaMod (x : Vec4)) = 0
    rw [form_e₄_wit, hθ0, mul_zero]
  · change gWit.form x (e₄_wit x) (EPhiMod (x : Vec4)) = 0
    rw [form_e₄_wit, hφ0, mul_zero]
  · change formHalfWit (x : Vec4) (rSpatial4 (x : Vec4) - 2)
      (EThetaMod (x : Vec4)) (EThetaMod (x : Vec4)) = 1
    rw [formHalfWit_apply, hθ0, hθ_dv, hθ_vp, map_smul, map_smul, smul_apply,
      smul_eq_mul, smul_eq_mul, hbθθ]
    simp only [mul_zero, zero_add, lamThetaMod]
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : - (alphaWit (rSpatial4 (x : Vec4) - 2) (xiSpatial4 (x : Vec4)) +
        1 / 2 * (1 - (xiSpatial4 (x : Vec4)) 2 ^ 2) * psiWit (rSpatial4 (x : Vec4) - 2)) +
      (-(alphaWit (rSpatial4 (x : Vec4) - 2) (xiSpatial4 (x : Vec4)) +
        1 / 2 * (1 - (xiSpatial4 (x : Vec4)) 2 ^ 2) * psiWit (rSpatial4 (x : Vec4) - 2)) +
      (2 * alphaWit (rSpatial4 (x : Vec4) - 2) (xiSpatial4 (x : Vec4)) +
        (1 - (xiSpatial4 (x : Vec4)) 2 ^ 2) * psiWit (rSpatial4 (x : Vec4) - 2))) = 0 := by ring
    rw [h0, Real.exp_zero]
  · change formHalfWit (x : Vec4) (rSpatial4 (x : Vec4) - 2)
      (EPhiMod (x : Vec4)) (EPhiMod (x : Vec4)) = 1
    rw [formHalfWit_apply, hφ0, hφ_dv, hφ_vp, map_smul, map_smul, smul_apply,
      smul_eq_mul, smul_eq_mul, hbφφ]
    simp only [mul_zero, zero_add, lamPhiMod]
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : - (alphaWit (rSpatial4 (x : Vec4) - 2) (xiSpatial4 (x : Vec4)) -
        1 / 2 * (1 - (xiSpatial4 (x : Vec4)) 2 ^ 2) * psiWit (rSpatial4 (x : Vec4) - 2)) +
      (-(alphaWit (rSpatial4 (x : Vec4) - 2) (xiSpatial4 (x : Vec4)) -
        1 / 2 * (1 - (xiSpatial4 (x : Vec4)) 2 ^ 2) * psiWit (rSpatial4 (x : Vec4) - 2)) +
      (2 * alphaWit (rSpatial4 (x : Vec4) - 2) (xiSpatial4 (x : Vec4)) -
        (1 - (xiSpatial4 (x : Vec4)) 2 ^ 2) * psiWit (rSpatial4 (x : Vec4) - 2))) = 0 := by ring
    rw [h0, Real.exp_zero]
  · change formHalfWit (x : Vec4) (rSpatial4 (x : Vec4) - 2)
      (EThetaMod (x : Vec4)) (EPhiMod (x : Vec4)) = 0
    rw [formHalfWit_apply, hθ0, hφ0, hθ_dv, hφ_dv, hθ_vp, hφ_vp, map_smul, map_smul,
      smul_apply, smul_eq_mul, smul_eq_mul, hbθφ]
    ring

def dlamThetaMod (w : Vec4) : ℝ :=
  (1 - ((xiSpatial4 w) 2) ^ 2) ^ 2 * aLogWitDeriv1 (rSpatial4 w - 2) +
    (1 / 2 : ℝ) * (1 - ((xiSpatial4 w) 2) ^ 2) * psiWitDeriv1 (rSpatial4 w - 2)

def dlamPhiMod (w : Vec4) : ℝ :=
  (1 - ((xiSpatial4 w) 2) ^ 2) ^ 2 * aLogWitDeriv1 (rSpatial4 w - 2) -
    (1 / 2 : ℝ) * (1 - ((xiSpatial4 w) 2) ^ 2) * psiWitDeriv1 (rSpatial4 w - 2)

def αPrWit (v : ℝ) (ξ : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (1 - (ξ 2) ^ 2) * (omegaSqWit v ξ)⁻¹ ^ 2 *
    (psiWitDeriv2 v + (1 - (ξ 2) ^ 2) ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v)

def R_wit (x : MWit) : TangentSpace I₄ x :=
  R_mod (x : Vec4)

private lemma hasDerivAt_shift_zero {f : ℝ → ℝ} {f' v₀ : ℝ} (hf : HasDerivAt f f' v₀) :
    HasDerivAt (fun s : ℝ => f (v₀ + s)) f' 0 := by
  have hf0 : HasDerivAt f f' (v₀ + 0) := by rwa [add_zero]
  have hc := hf0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add v₀)
  rw [mul_one] at hc
  exact hc

private lemma fderiv_smul_apply_vec4 {c : Vec4 → ℝ} {V : Vec4 → Vec4} {y : Vec4}
    (hc : DifferentiableAt ℝ c y) (hV : DifferentiableAt ℝ V y) (u : Vec4) :
    fderiv ℝ (fun z => c z • V z) y u =
      (fderiv ℝ c y u) • V y + c y • (fderiv ℝ V y u) := by
  have h := DFunLike.congr_fun (hc.hasFDerivAt.smul hV.hasFDerivAt).fderiv u
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at h
  exact h.trans (add_comm _ _)

/-- Evaluation of `chiScreen4`, `omegaSpin4 = 0`, and `alphaTidal4` for `(e₄_wit, EThetaWit, EPhiWit)`
on `UEqWit`. -/
lemma alphaTidal4_principalFrame {x : MWit} (hx : x ∈ UEqWit) :
    let v := rSpatial4 (x : Vec4) - 2
    let ξ := xiSpatial4 (x : Vec4)
    alphaTidal4 gWit cLCWit hreg_cLCWit htorsion_cLCWit e₄_wit EThetaWit EPhiWit 0 0 x =
      αPrWit v ξ ∧
    alphaTidal4 gWit cLCWit hreg_cLCWit htorsion_cLCWit e₄_wit EThetaWit EPhiWit 1 1 x =
      -αPrWit v ξ ∧
    alphaTidal4 gWit cLCWit hreg_cLCWit htorsion_cLCWit e₄_wit EThetaWit EPhiWit 0 1 x = 0 := by
  -- First compute `chiScreen4` and `Ω_rot` at every `y ∈ UEqWit`
  have hchi_and_rot : ∀ y ∈ UEqWit,
      chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 0 0 y =
        (Ω_mod (y : Vec4))⁻¹ * dlamThetaMod (y : Vec4) ∧
      chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 1 1 y =
        (Ω_mod (y : Vec4))⁻¹ * dlamPhiMod (y : Vec4) ∧
      chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 0 1 y = 0 ∧
      chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 1 0 y = 0 ∧
      (∀ C₁ C₂ : Fin 2,
        gWit.form y (along cLCWit e₄_wit (screenField4 EThetaWit EPhiWit C₁) y)
          (screenField4 EThetaWit EPhiWit C₂ y) = 0) := by
    intro y hy
    have hw := hy.1
    have hr := rSpatial4_pos_of_WShellOpen4 hw
    have hv_lo : -δ0Wit < rSpatial4 (y : Vec4) - 2 := by linarith [hw.1]
    have hv_hi : rSpatial4 (y : Vec4) - 2 < 0 := by linarith [hw.2]
    have hξ_sq : ((xiSpatial4 (y : Vec4)) 0) ^ 2 + ((xiSpatial4 (y : Vec4)) 1) ^ 2 +
        ((xiSpatial4 (y : Vec4)) 2) ^ 2 = 1 :=
      norm_iotaS2Wit_sq ⟨xiSpatial4 (y : Vec4), xiSpatial4_mem_sphere hr⟩
    obtain ⟨hξθ, hξφ, _, _, _, _, _, _, _⟩ := uTheta3_uPhi3_algebra hξ_sq hy.2
    obtain ⟨hnull_y, horth1_y, horth2_y, hnorm1_y, hnorm2_y, horth12_y⟩ :=
      principalFrame_orthonormal hy
    have he₄_at : ContDiffAt ℝ (⊤ : ℕ∞) e₄_mod (y : Vec4) :=
      contDiffOn_e₄_mod.contDiffAt (isOpen_WShellOpen4.mem_nhds hw)
    have hEθ_at : ContDiffAt ℝ (⊤ : ℕ∞) EThetaMod (y : Vec4) :=
      contDiffOn_EThetaMod.contDiffAt (isOpen_WEqOpen4.mem_nhds hy)
    have hEφ_at : ContDiffAt ℝ (⊤ : ℕ∞) EPhiMod (y : Vec4) :=
      contDiffOn_EPhiMod.contDiffAt (isOpen_WEqOpen4.mem_nhds hy)
    -- `g(e₄, [E_θ, E_φ]) = 0`
    have hinteg_y : gWit.form y (e₄_wit y)
        (VectorField.mlieBracket I₄ EThetaWit EPhiWit y) = 0 := by
      change gWit.form y (e₄_wit y)
        (VectorField.mlieBracket I₄
          (fun z : MWit => (EThetaMod (z : Vec4) : TangentSpace I₄ z))
          (fun z : MWit => (EPhiMod (z : Vec4) : TangentSpace I₄ z)) y) = 0
      rw [mlieBracket_opens_eq hEθ_at hEφ_at, form_e₄_wit]
      have h0 : ∀ (V : Vec4 → Vec4) (u : Vec4),
          (∀ z ∈ WEqOpen4, (V z) 0 = 0) → DifferentiableAt ℝ V (y : Vec4) →
          (fderiv ℝ V (y : Vec4) u) 0 = 0 := by
        intro V u hV0 hVd
        have hev0 : ((EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ) ∘ V) =ᶠ[𝓝 (y : Vec4)]
            fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_WEqOpen4.mem_nhds hy] with z hz; exact hV0 z hz
        have hc := ((EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp (y : Vec4)
          hVd.hasFDerivAt).fderiv
        have hconst : fderiv ℝ ((EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ) ∘ V) (y : Vec4) = 0 := by
          rw [hev0.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
        simpa using DFunLike.congr_fun (hc.symm.trans hconst) u
      have h1 := h0 EPhiMod (EThetaMod (y : Vec4))
        (fun _ _ => by simp [EPhiMod, S_mod, joinTimeSpatial4])
        (hEφ_at.differentiableAt (by simp))
      have h2 := h0 EThetaMod (EPhiMod (y : Vec4))
        (fun _ _ => by simp [EThetaMod, S_mod, joinTimeSpatial4])
        (hEθ_at.differentiableAt (by simp))
      simp [h1, h2]
    -- Symmetry `χ_{01} = χ_{10}` from `chiScreen4_sub_comm`
    have hchi_symm : chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 0 1 y =
        chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 1 0 y := by
      have hsub := chiScreen4_sub_comm gWit cLCWit hcompat_cLCWit htorsion_cLCWit
        isOpen_UEqWit hy (smooth_e₄_wit.mono (subset_univ _)) smooth_EThetaWit smooth_EPhiWit
        (fun q hq => (principalFrame_orthonormal hq).2.1)
        (fun q hq => (principalFrame_orthonormal hq).2.2.1)
      rw [hinteg_y] at hsub
      linarith
    -- Compute `[e₄_wit, EThetaWit] y` and `[e₄_wit, EPhiWit] y` modulo `R_wit`
    have hR_perp_θ : gWit.form y (R_wit y) (EThetaWit y) = 0 := by
      have hΩ_ne : Ω_mod (y : Vec4) ≠ 0 := (Ω_mod_pos hw).ne'
      have : R_wit y = Ω_mod (y : Vec4) • e₄_wit y := by
        dsimp [R_wit, e₄_wit, e₄_mod]; rw [smul_inv_smul₀ hΩ_ne]
      rw [this, map_smul, smul_apply, horth1_y, smul_zero]
    have hR_perp_φ : gWit.form y (R_wit y) (EPhiWit y) = 0 := by
      have hΩ_ne : Ω_mod (y : Vec4) ≠ 0 := (Ω_mod_pos hw).ne'
      have : R_wit y = Ω_mod (y : Vec4) • e₄_wit y := by
        dsimp [R_wit, e₄_wit, e₄_mod]; rw [smul_inv_smul₀ hΩ_ne]
      rw [this, map_smul, smul_apply, horth2_y, smul_zero]
    -- Compute `[e₄_wit, EThetaWit] y`
    have hbr_θ : ∃ c_R : ℝ,
        VectorField.mlieBracket I₄ e₄_wit EThetaWit y =
          (-((Ω_mod (y : Vec4))⁻¹ * dlamThetaMod (y : Vec4))) • EThetaWit y +
            c_R • R_wit y := by
      have huθ_diff : DifferentiableAt ℝ uTheta3 (xiSpatial4 (y : Vec4)) :=
        (contDiffOn_uTheta3.contDiffAt
          ((isOpen_Iio.preimage (continuous_abs.comp
            (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).continuous)).mem_nhds hy.2)).differentiableAt
          (by simp)
      have hlam_diff : DifferentiableAt ℝ (fun z => Real.exp (-lamThetaMod z)) (y : Vec4) :=
        ((Real.contDiff_exp.comp_contDiffOn contDiffOn_lamTheta_lamPhi.1.neg).contDiffAt
          (isOpen_WShellOpen4.mem_nhds hw)).differentiableAt (by simp)
      have hS_diff : DifferentiableAt ℝ (S_mod uTheta3) (y : Vec4) := by
        have heq : S_mod uTheta3 = fun z : Vec4 =>
            rSpatial4 z • joinTimeSpatialCLM4 (0, uTheta3 (xiSpatial4 z)) :=
          funext fun z => by simp [S_mod, joinTimeSpatialCLM4_apply]
        rw [heq]
        exact (hasFDerivAt_rSpatial4 hr).differentiableAt.smul
          (joinTimeSpatialCLM4.differentiableAt.comp (y : Vec4)
            ((differentiableAt_const (0 : ℝ)).prodMk
              (huθ_diff.comp (y : Vec4) (hasFDerivAt_xiSpatial4 hr).differentiableAt)))
      have hΩinv_diff : DifferentiableAt ℝ (fun z => (Ω_mod z)⁻¹) (y : Vec4) :=
        ((contDiffOn_Ω_mod.inv fun _ hz => (Ω_mod_pos hz).ne').contDiffAt
          (isOpen_WShellOpen4.mem_nhds hw)).differentiableAt (by simp)
      have hR_diff : DifferentiableAt ℝ R_mod (y : Vec4) := (hasFDerivAt_R_mod hr).differentiableAt
      have hfd_E : fderiv ℝ EThetaMod (y : Vec4) (e₄_mod (y : Vec4)) =
          (Ω_mod (y : Vec4))⁻¹ •
            ((fderiv ℝ (fun z => Real.exp (-lamThetaMod z)) (y : Vec4) (R_mod (y : Vec4))) •
              S_mod uTheta3 (y : Vec4) +
             Real.exp (-lamThetaMod (y : Vec4)) •
              fderiv ℝ (S_mod uTheta3) (y : Vec4) (R_mod (y : Vec4))) := by
        dsimp [e₄_mod]
        rw [map_smul]
        congr 1
        exact fderiv_smul_apply_vec4 hlam_diff hS_diff (R_mod (y : Vec4))
      have hfd_e4 : fderiv ℝ e₄_mod (y : Vec4) (EThetaMod (y : Vec4)) =
          (fderiv ℝ (fun z => (Ω_mod z)⁻¹) (y : Vec4) (EThetaMod (y : Vec4))) • R_mod (y : Vec4) +
            (Ω_mod (y : Vec4))⁻¹ • (Real.exp (-lamThetaMod (y : Vec4)) •
              fderiv ℝ R_mod (y : Vec4) (S_mod uTheta3 (y : Vec4))) := by
        have h1 := fderiv_smul_apply_vec4 hΩinv_diff hR_diff (EThetaMod (y : Vec4))
        have hR_sm : fderiv ℝ R_mod (y : Vec4) (EThetaMod (y : Vec4)) =
            Real.exp (-lamThetaMod (y : Vec4)) • fderiv ℝ R_mod (y : Vec4) (S_mod uTheta3 (y : Vec4)) :=
          map_smul _ _ _
        change fderiv ℝ (fun z => (Ω_mod z)⁻¹ • R_mod z) (y : Vec4) (EThetaMod (y : Vec4)) = _
        rw [h1, hR_sm]
      have hcomm := fderiv_S_mod_sub_R_mod_eq_zero hr huθ_diff hξθ
      have hd_exp : fderiv ℝ (fun z => Real.exp (-lamThetaMod z)) (y : Vec4) (R_mod (y : Vec4)) =
          -dlamThetaMod (y : Vec4) * Real.exp (-lamThetaMod (y : Vec4)) := by
        refine fderiv_apply_R_mod_eq_deriv hlam_diff ?_
        let v₀ := rSpatial4 (y : Vec4) - 2
        let q₀ := 1 - ((xiSpatial4 (y : Vec4)) 2) ^ 2
        have hd_a := hasDerivAt_shift_zero (hasDerivAt_aLogWit hv_lo hv_hi)
        have hd_p := hasDerivAt_shift_zero (hasDerivAt_psiWit hv_lo hv_hi)
        have hd_lam : HasDerivAt (fun s : ℝ => -(q₀ ^ 2 * aLogWit (v₀ + s) +
            (1 / 2 : ℝ) * q₀ * psiWit (v₀ + s))) (-dlamThetaMod (y : Vec4)) 0 := by
          have h := ((hd_a.const_mul (q₀ ^ 2)).add (hd_p.const_mul ((1 / 2 : ℝ) * q₀))).neg
          refine h.congr_deriv ?_
          dsimp [dlamThetaMod, q₀, v₀]
        have hd_e := (Real.hasDerivAt_exp _).comp (0 : ℝ) hd_lam
        refine (hd_e.congr_deriv (by
          dsimp [lamThetaMod, alphaWit, q₀, v₀]; simp only [add_zero]; ring)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds (neg_lt_zero.mpr hr)] with s hs
        obtain ⟨hr_s, hξ_s⟩ := rSpatial4_add_smul_R_mod hr hs
        dsimp [lamThetaMod, alphaWit, q₀, v₀]
        rw [hr_s, hξ_s]
        have hsub : rSpatial4 (y : Vec4) + s - 2 = rSpatial4 (y : Vec4) - 2 + s := by ring
        rw [hsub]
      refine ⟨-(fderiv ℝ (fun z => (Ω_mod z)⁻¹) (y : Vec4) (EThetaMod (y : Vec4))), ?_⟩
      have hml : (show Vec4 from VectorField.mlieBracket I₄ e₄_wit EThetaWit y) =
          fderiv ℝ EThetaMod (y : Vec4) (e₄_mod (y : Vec4)) -
            fderiv ℝ e₄_mod (y : Vec4) (EThetaMod (y : Vec4)) :=
        mlieBracket_opens_eq he₄_at hEθ_at
      change (show Vec4 from VectorField.mlieBracket I₄ e₄_wit EThetaWit y) =
        (-((Ω_mod (y : Vec4))⁻¹ * dlamThetaMod (y : Vec4))) • EThetaMod (y : Vec4) +
          (-(fderiv ℝ (fun z => (Ω_mod z)⁻¹) (y : Vec4) (EThetaMod (y : Vec4)))) • R_mod (y : Vec4)
      exact hml.trans (by
        rw [hfd_E, hfd_e4, hd_exp, sub_eq_zero.mp hcomm]
        dsimp [EThetaMod]
        ext μ; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    -- Compute `[e₄_wit, EPhiWit] y`
    have hbr_φ : ∃ c_R : ℝ,
        VectorField.mlieBracket I₄ e₄_wit EPhiWit y =
          (-((Ω_mod (y : Vec4))⁻¹ * dlamPhiMod (y : Vec4))) • EPhiWit y +
            c_R • R_wit y := by
      have hlam_diff : DifferentiableAt ℝ (fun z => Real.exp (-lamPhiMod z)) (y : Vec4) :=
        ((Real.contDiff_exp.comp_contDiffOn contDiffOn_lamTheta_lamPhi.2.neg).contDiffAt
          (isOpen_WShellOpen4.mem_nhds hw)).differentiableAt (by simp)
      have huφ_diff : DifferentiableAt ℝ uPhi3 (xiSpatial4 (y : Vec4)) :=
        (contDiffOn_uPhi3.contDiffAt
          ((isOpen_Iio.preimage (continuous_abs.comp
            (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).continuous)).mem_nhds hy.2)).differentiableAt
          (by simp)
      have hS_diff : DifferentiableAt ℝ (S_mod uPhi3) (y : Vec4) := by
        have heq : S_mod uPhi3 = fun z : Vec4 =>
            rSpatial4 z • joinTimeSpatialCLM4 (0, uPhi3 (xiSpatial4 z)) :=
          funext fun z => by simp [S_mod, joinTimeSpatialCLM4_apply]
        rw [heq]
        exact (hasFDerivAt_rSpatial4 hr).differentiableAt.smul
          (joinTimeSpatialCLM4.differentiableAt.comp (y : Vec4)
            ((differentiableAt_const (0 : ℝ)).prodMk
              (huφ_diff.comp (y : Vec4) (hasFDerivAt_xiSpatial4 hr).differentiableAt)))
      have hΩinv_diff : DifferentiableAt ℝ (fun z => (Ω_mod z)⁻¹) (y : Vec4) :=
        ((contDiffOn_Ω_mod.inv fun _ hz => (Ω_mod_pos hz).ne').contDiffAt
          (isOpen_WShellOpen4.mem_nhds hw)).differentiableAt (by simp)
      have hR_diff : DifferentiableAt ℝ R_mod (y : Vec4) := (hasFDerivAt_R_mod hr).differentiableAt
      have hfd_E : fderiv ℝ EPhiMod (y : Vec4) (e₄_mod (y : Vec4)) =
          (Ω_mod (y : Vec4))⁻¹ •
            ((fderiv ℝ (fun z => Real.exp (-lamPhiMod z)) (y : Vec4) (R_mod (y : Vec4))) •
              S_mod uPhi3 (y : Vec4) +
             Real.exp (-lamPhiMod (y : Vec4)) •
              fderiv ℝ (S_mod uPhi3) (y : Vec4) (R_mod (y : Vec4))) := by
        dsimp [e₄_mod]; rw [map_smul]; congr 1
        exact fderiv_smul_apply_vec4 hlam_diff hS_diff (R_mod (y : Vec4))
      have hfd_e4 : fderiv ℝ e₄_mod (y : Vec4) (EPhiMod (y : Vec4)) =
          (fderiv ℝ (fun z => (Ω_mod z)⁻¹) (y : Vec4) (EPhiMod (y : Vec4))) • R_mod (y : Vec4) +
            (Ω_mod (y : Vec4))⁻¹ • (Real.exp (-lamPhiMod (y : Vec4)) •
              fderiv ℝ R_mod (y : Vec4) (S_mod uPhi3 (y : Vec4))) := by
        have h1 := fderiv_smul_apply_vec4 hΩinv_diff hR_diff (EPhiMod (y : Vec4))
        have hR_sm : fderiv ℝ R_mod (y : Vec4) (EPhiMod (y : Vec4)) =
            Real.exp (-lamPhiMod (y : Vec4)) • fderiv ℝ R_mod (y : Vec4) (S_mod uPhi3 (y : Vec4)) :=
          map_smul _ _ _
        change fderiv ℝ (fun z => (Ω_mod z)⁻¹ • R_mod z) (y : Vec4) (EPhiMod (y : Vec4)) = _
        rw [h1, hR_sm]
      have hcomm := fderiv_S_mod_sub_R_mod_eq_zero hr huφ_diff hξφ
      have hd_exp : fderiv ℝ (fun z => Real.exp (-lamPhiMod z)) (y : Vec4) (R_mod (y : Vec4)) =
          -dlamPhiMod (y : Vec4) * Real.exp (-lamPhiMod (y : Vec4)) := by
        refine fderiv_apply_R_mod_eq_deriv hlam_diff ?_
        let v₀ := rSpatial4 (y : Vec4) - 2
        let q₀ := 1 - ((xiSpatial4 (y : Vec4)) 2) ^ 2
        have hd_a := hasDerivAt_shift_zero (hasDerivAt_aLogWit hv_lo hv_hi)
        have hd_p := hasDerivAt_shift_zero (hasDerivAt_psiWit hv_lo hv_hi)
        have hd_lam : HasDerivAt (fun s : ℝ => -(q₀ ^ 2 * aLogWit (v₀ + s) -
            (1 / 2 : ℝ) * q₀ * psiWit (v₀ + s))) (-dlamPhiMod (y : Vec4)) 0 := by
          have h := ((hd_a.const_mul (q₀ ^ 2)).sub (hd_p.const_mul ((1 / 2 : ℝ) * q₀))).neg
          refine h.congr_deriv ?_
          dsimp [dlamPhiMod, q₀, v₀]
        have hd_e := (Real.hasDerivAt_exp _).comp (0 : ℝ) hd_lam
        refine (hd_e.congr_deriv (by
          dsimp [lamPhiMod, alphaWit, q₀, v₀]; simp only [add_zero]; ring)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds (neg_lt_zero.mpr hr)] with s hs
        obtain ⟨hr_s, hξ_s⟩ := rSpatial4_add_smul_R_mod hr hs
        dsimp [lamPhiMod, alphaWit, q₀, v₀]; rw [hr_s, hξ_s]
        have hsub : rSpatial4 (y : Vec4) + s - 2 = rSpatial4 (y : Vec4) - 2 + s := by ring
        rw [hsub]
      refine ⟨-(fderiv ℝ (fun z => (Ω_mod z)⁻¹) (y : Vec4) (EPhiMod (y : Vec4))), ?_⟩
      have hml : (show Vec4 from VectorField.mlieBracket I₄ e₄_wit EPhiWit y) =
          fderiv ℝ EPhiMod (y : Vec4) (e₄_mod (y : Vec4)) -
            fderiv ℝ e₄_mod (y : Vec4) (EPhiMod (y : Vec4)) :=
        mlieBracket_opens_eq he₄_at hEφ_at
      change (show Vec4 from VectorField.mlieBracket I₄ e₄_wit EPhiWit y) =
        (-((Ω_mod (y : Vec4))⁻¹ * dlamPhiMod (y : Vec4))) • EPhiMod (y : Vec4) +
          (-(fderiv ℝ (fun z => (Ω_mod z)⁻¹) (y : Vec4) (EPhiMod (y : Vec4)))) • R_mod (y : Vec4)
      exact hml.trans (by
        rw [hfd_E, hfd_e4, hd_exp, sub_eq_zero.mp hcomm]
        dsimp [EPhiMod]
        ext μ; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    -- Solve torsion + metric compatibility for `Ω_rot` and `chiScreen4`
    have he₄_d : MDiffTangentFieldAt4 e₄_wit y :=
      ((smooth_e₄_wit y trivial).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
    have hEθ_d : MDiffTangentFieldAt4 EThetaWit y :=
      ((smooth_EThetaWit y hy).contMDiffAt (isOpen_UEqWit.mem_nhds hy)).mdifferentiableAt (by simp)
    have hEφ_d : MDiffTangentFieldAt4 EPhiWit y :=
      ((smooth_EPhiWit y hy).contMDiffAt (isOpen_UEqWit.mem_nhds hy)).mdifferentiableAt (by simp)
    have hΩ00 : gWit.form y (along cLCWit e₄_wit EThetaWit y) (EThetaWit y) = 0 := by
      have hev : gWit.toPseudoRiemannianMetric.pairField EThetaWit EThetaWit =ᶠ[𝓝 y]
          fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_UEqWit.mem_nhds hy] with z hz
        exact (principalFrame_orthonormal hz).2.2.2.1
      have h0 := mfderiv_eventually_const_zero_curv _ 1 hev (e₄_wit y)
      have h1 := hcompat_cLCWit y EThetaWit EThetaWit hEθ_d hEθ_d (e₄_wit y)
      rw [h0] at h1
      change (0 : ℝ) = gWit.form y (along cLCWit e₄_wit EThetaWit y) (EThetaWit y) +
        gWit.form y (along cLCWit e₄_wit EThetaWit y) (EThetaWit y) at h1
      linarith [h1]
    have hΩ11 : gWit.form y (along cLCWit e₄_wit EPhiWit y) (EPhiWit y) = 0 := by
      have hev : gWit.toPseudoRiemannianMetric.pairField EPhiWit EPhiWit =ᶠ[𝓝 y]
          fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_UEqWit.mem_nhds hy] with z hz
        exact (principalFrame_orthonormal hz).2.2.2.2.1
      have h0 := mfderiv_eventually_const_zero_curv _ 1 hev (e₄_wit y)
      have h1 := hcompat_cLCWit y EPhiWit EPhiWit hEφ_d hEφ_d (e₄_wit y)
      rw [h0] at h1
      change (0 : ℝ) = gWit.form y (along cLCWit e₄_wit EPhiWit y) (EPhiWit y) +
        gWit.form y (along cLCWit e₄_wit EPhiWit y) (EPhiWit y) at h1
      linarith [h1]
    have hΩ_skew : gWit.form y (along cLCWit e₄_wit EThetaWit y) (EPhiWit y) +
        gWit.form y (along cLCWit e₄_wit EPhiWit y) (EThetaWit y) = 0 := by
      have hev : gWit.toPseudoRiemannianMetric.pairField EThetaWit EPhiWit =ᶠ[𝓝 y]
          fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_UEqWit.mem_nhds hy] with z hz
        exact (principalFrame_orthonormal hz).2.2.2.2.2
      have h0 := mfderiv_eventually_const_zero_curv _ 0 hev (e₄_wit y)
      have h1 := hcompat_cLCWit y EThetaWit EPhiWit hEθ_d hEφ_d (e₄_wit y)
      rw [h0] at h1
      exact h1.symm
    have htor_θ : along cLCWit e₄_wit EThetaWit y - along cLCWit EThetaWit e₄_wit y =
        VectorField.mlieBracket I₄ e₄_wit EThetaWit y :=
      cLCWit.torsion_eq_zero_iff.mp htorsion_cLCWit he₄_d hEθ_d
    have htor_φ : along cLCWit e₄_wit EPhiWit y - along cLCWit EPhiWit e₄_wit y =
        VectorField.mlieBracket I₄ e₄_wit EPhiWit y :=
      cLCWit.torsion_eq_zero_iff.mp htorsion_cLCWit he₄_d hEφ_d
    obtain ⟨cR_θ, hbr_θ_eq⟩ := hbr_θ
    obtain ⟨cR_φ, hbr_φ_eq⟩ := hbr_φ
    have hpair_θθ : gWit.form y (VectorField.mlieBracket I₄ e₄_wit EThetaWit y) (EThetaWit y) =
        -((Ω_mod (y : Vec4))⁻¹ * dlamThetaMod (y : Vec4)) := by
      rw [hbr_θ_eq, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
        hnorm1_y, hR_perp_θ]
      simp [smul_eq_mul]
    have hpair_θφ : gWit.form y (VectorField.mlieBracket I₄ e₄_wit EThetaWit y) (EPhiWit y) = 0 := by
      rw [hbr_θ_eq, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
        horth12_y, hR_perp_φ]
      simp
    have hpair_φθ : gWit.form y (VectorField.mlieBracket I₄ e₄_wit EPhiWit y) (EThetaWit y) = 0 := by
      rw [hbr_φ_eq, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
        gWit.symmetric y (EPhiWit y) (EThetaWit y), horth12_y, hR_perp_θ]
      simp
    have hpair_φφ : gWit.form y (VectorField.mlieBracket I₄ e₄_wit EPhiWit y) (EPhiWit y) =
        -((Ω_mod (y : Vec4))⁻¹ * dlamPhiMod (y : Vec4)) := by
      rw [hbr_φ_eq, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
        hnorm2_y, hR_perp_φ]
      simp [smul_eq_mul]
    have heq_00 : gWit.form y (along cLCWit e₄_wit EThetaWit y) (EThetaWit y) -
        chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 0 0 y =
        -((Ω_mod (y : Vec4))⁻¹ * dlamThetaMod (y : Vec4)) := by
      rw [← hpair_θθ, ← htor_θ, map_sub, sub_apply]; rfl
    have heq_11 : gWit.form y (along cLCWit e₄_wit EPhiWit y) (EPhiWit y) -
        chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 1 1 y =
        -((Ω_mod (y : Vec4))⁻¹ * dlamPhiMod (y : Vec4)) := by
      rw [← hpair_φφ, ← htor_φ, map_sub, sub_apply]; rfl
    have heq_01 : gWit.form y (along cLCWit e₄_wit EThetaWit y) (EPhiWit y) -
        chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 0 1 y = 0 := by
      rw [← hpair_θφ, ← htor_θ, map_sub, sub_apply]; rfl
    have heq_10 : gWit.form y (along cLCWit e₄_wit EPhiWit y) (EThetaWit y) -
        chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 1 0 y = 0 := by
      rw [← hpair_φθ, ← htor_φ, map_sub, sub_apply]; rfl
    have hχ00 : chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 0 0 y =
        (Ω_mod (y : Vec4))⁻¹ * dlamThetaMod (y : Vec4) := by linarith [hΩ00, heq_00]
    have hχ11 : chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 1 1 y =
        (Ω_mod (y : Vec4))⁻¹ * dlamPhiMod (y : Vec4) := by linarith [hΩ11, heq_11]
    have hχ01 : chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 0 1 y = 0 := by
      linarith [hΩ_skew, heq_01, heq_10, hchi_symm]
    have hχ10 : chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 1 0 y = 0 := by
      linarith [hχ01, hchi_symm]
    have hΩ01 : gWit.form y (along cLCWit e₄_wit EThetaWit y) (EPhiWit y) = 0 := by
      linarith [heq_01, hχ01]
    have hΩ10 : gWit.form y (along cLCWit e₄_wit EPhiWit y) (EThetaWit y) = 0 := by
      linarith [heq_10, hχ10]
    refine ⟨hχ00, hχ11, hχ01, hχ10, fun C₁ C₂ => ?_⟩
    fin_cases C₁ <;> fin_cases C₂ <;> simp [hΩ00, hΩ01, hΩ10, hΩ11]
  -- Invoke `tidal_riccati_component4` at `x`
  have hricc := fun A B => tidal_riccati_component4 gWit cLCWit hreg_cLCWit hcompat_cLCWit
    htorsion_cLCWit isOpen_UEqWit hx (smooth_e₄_wit.mono (subset_univ _))
    smooth_EThetaWit smooth_EPhiWit (e₄_wit_ne_zero x)
    (fun q hq => (principalFrame_orthonormal hq).1)
    (fun q hq => (principalFrame_orthonormal hq).2.1)
    (fun q hq => (principalFrame_orthonormal hq).2.2.1)
    (fun q hq => (principalFrame_orthonormal hq).2.2.2.1)
    (fun q hq => (principalFrame_orthonormal hq).2.2.2.2.1)
    (fun q hq => (principalFrame_orthonormal hq).2.2.2.2.2)
    (fun q _ => along_cLCWit_e₄_wit_zero q) A B
  obtain ⟨hχ00_x, hχ11_x, hχ01_x, hχ10_x, hΩ_x⟩ := hchi_and_rot x hx
  have hw := hx.1
  have hr := rSpatial4_pos_of_WShellOpen4 hw
  have hv_lo : -δ0Wit < rSpatial4 (x : Vec4) - 2 := by linarith [hw.1]
  have hv_hi : rSpatial4 (x : Vec4) - 2 < 0 := by linarith [hw.2]
  let v₀ := rSpatial4 (x : Vec4) - 2
  let ξ₀ := xiSpatial4 (x : Vec4)
  let q₀ := 1 - (ξ₀ 2) ^ 2
  have hray_bal := raychaudhuri_balance_aLog_psi hv_lo hv_hi
  -- `scalarRate4` of `χ_{01}` is `0`
  have hrate_01 : scalarRate4 (chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 0 1) x (e₄_wit x) = 0 := by
    have hev : chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 0 1 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_UEqWit.mem_nhds hx] with y hy
      exact (hchi_and_rot y hy).2.2.1
    rw [scalarRate4_opens_eq hev (differentiableAt_const (0 : ℝ)), fderiv_const_apply, zero_apply]
  have hda1_Ioo : ContDiffOn ℝ (⊤ : ℕ∞) aLogWitDeriv1 (Set.Ioo (-δ0Wit) 0) :=
    (contDiffOn_aLogWit.deriv_of_isOpen isOpen_Ioo (by simp)).congr
      fun v hv => ((hasDerivAt_aLogWit hv.1 hv.2).deriv).symm
  have hdp1_Ioo : ContDiffOn ℝ (⊤ : ℕ∞) psiWitDeriv1 (Set.Ioo (-δ0Wit) 0) :=
    (contDiffOn_psiWit.deriv_of_isOpen isOpen_Ioo (by simp)).congr
      fun v hv => ((hasDerivAt_psiWit hv.1 hv.2).deriv).symm
  have hd_a_x : HasDerivAt (fun s : ℝ => aLogWit (v₀ + s)) (aLogWitDeriv1 v₀) 0 :=
    hasDerivAt_shift_zero (hasDerivAt_aLogWit hv_lo hv_hi)
  have hd_da_x : HasDerivAt (fun s : ℝ => aLogWitDeriv1 (v₀ + s)) (aLogWitDeriv2 v₀) 0 :=
    hasDerivAt_shift_zero (hasDerivAt_aLogWitDeriv1 hv_lo hv_hi)
  have hd_dp_x : HasDerivAt (fun s : ℝ => psiWitDeriv1 (v₀ + s)) (psiWitDeriv2 v₀) 0 :=
    hasDerivAt_shift_zero (hasDerivAt_psiWitDeriv1 hv_lo hv_hi)
  -- `scalarRate4` of `χ_{00}`
  let F00 : Vec4 → ℝ := fun z => (Ω_mod z)⁻¹ * dlamThetaMod z
  have hF00_diff : DifferentiableAt ℝ F00 (x : Vec4) := by
    have hr_sub : WShellOpen4 ⊆ {w : Vec4 | 0 < rSpatial4 w} :=
      fun _ h => rSpatial4_pos_of_WShellOpen4 h
    have hv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => rSpatial4 w - 2) WShellOpen4 :=
      (contDiffOn_rSpatial4.mono hr_sub).sub contDiffOn_const
    have hda_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => aLogWitDeriv1 (rSpatial4 w - 2)) WShellOpen4 :=
      hda1_Ioo.comp hv_cd fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hdp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => psiWitDeriv1 (rSpatial4 w - 2)) WShellOpen4 :=
      hdp1_Ioo.comp hv_cd fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hξ2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => (xiSpatial4 w) 2) WShellOpen4 :=
      (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (contDiffOn_xiSpatial4.mono hr_sub)
    have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => 1 - ((xiSpatial4 w) 2) ^ 2) WShellOpen4 :=
      contDiffOn_const.sub (hξ2.pow 2)
    have hdlam : ContDiffOn ℝ (⊤ : ℕ∞) dlamThetaMod WShellOpen4 :=
      ((hq_cd.pow 2).mul hda_cd).add ((contDiffOn_const.mul hq_cd).mul hdp_cd)
    have hF : ContDiffOn ℝ (⊤ : ℕ∞) F00 WShellOpen4 :=
      (contDiffOn_Ω_mod.inv fun _ hz => (Ω_mod_pos hz).ne').mul hdlam
    exact (hF.contDiffAt (isOpen_WShellOpen4.mem_nhds hw)).differentiableAt (by simp)
  have hrate_00 : scalarRate4 (chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 0 0) x (e₄_wit x) =
      (omegaSqWit v₀ ξ₀)⁻¹ ^ 2 *
        (-(q₀ ^ 2 * aLogWitDeriv1 v₀) * dlamThetaMod (x : Vec4) +
          (q₀ ^ 2 * aLogWitDeriv2 v₀ + (1 / 2 : ℝ) * q₀ * psiWitDeriv2 v₀)) := by
    have hev : chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 0 0 =ᶠ[𝓝 x]
        fun y => F00 (y : Vec4) := by
      filter_upwards [isOpen_UEqWit.mem_nhds hx] with y hy
      exact (hchi_and_rot y hy).1
    rw [scalarRate4_opens_eq hev hF00_diff]
    dsimp [e₄_wit, e₄_mod]
    rw [map_smul, smul_eq_mul]
    have hdR : fderiv ℝ F00 (x : Vec4) (R_mod (x : Vec4)) =
        (omegaSqWit v₀ ξ₀)⁻¹ *
          (-(q₀ ^ 2 * aLogWitDeriv1 v₀) * dlamThetaMod (x : Vec4) +
            (q₀ ^ 2 * aLogWitDeriv2 v₀ + (1 / 2 : ℝ) * q₀ * psiWitDeriv2 v₀)) := by
      refine fderiv_apply_R_mod_eq_deriv hF00_diff ?_
      have hd_exp : HasDerivAt (fun s : ℝ => Real.exp (-(q₀ ^ 2 * aLogWit (v₀ + s))))
          (Real.exp (-(q₀ ^ 2 * aLogWit (v₀ + 0))) * (-(q₀ ^ 2 * aLogWitDeriv1 v₀))) 0 := by
        have h := (Real.hasDerivAt_exp _).comp (0 : ℝ) (hd_a_x.const_mul (q₀ ^ 2)).neg
        exact h.congr_deriv rfl
      have hd_dlam := (hd_da_x.const_mul (q₀ ^ 2)).add (hd_dp_x.const_mul ((1 / 2 : ℝ) * q₀))
      have hd_prod := hd_exp.mul hd_dlam
      have hexp_inv : Real.exp (-(q₀ ^ 2 * aLogWit v₀)) = (omegaSqWit v₀ ξ₀)⁻¹ := by
        rw [Real.exp_neg]; rfl
      refine (hd_prod.congr_deriv ?_).congr_of_eventuallyEq ?_
      · dsimp [Pi.add_apply, dlamThetaMod, q₀, v₀, ξ₀]
        simp only [add_zero]; rw [hexp_inv]; ring
      · filter_upwards [isOpen_Ioi.mem_nhds (neg_lt_zero.mpr hr)] with s hs
        obtain ⟨hr_s, hξ_s⟩ := rSpatial4_add_smul_R_mod hr hs
        dsimp [F00, Ω_mod, omegaSqWit, alphaWit, dlamThetaMod, q₀, v₀, ξ₀]
        rw [hr_s, hξ_s, ← Real.exp_neg]
        have hsub : rSpatial4 (x : Vec4) + s - 2 = rSpatial4 (x : Vec4) - 2 + s := by ring
        rw [hsub]
    rw [hdR]
    dsimp [Ω_mod, v₀, ξ₀]; ring
  -- `scalarRate4` of `χ_{11}`
  let F11 : Vec4 → ℝ := fun z => (Ω_mod z)⁻¹ * dlamPhiMod z
  have hF11_diff : DifferentiableAt ℝ F11 (x : Vec4) := by
    have hr_sub : WShellOpen4 ⊆ {w : Vec4 | 0 < rSpatial4 w} :=
      fun _ h => rSpatial4_pos_of_WShellOpen4 h
    have hv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => rSpatial4 w - 2) WShellOpen4 :=
      (contDiffOn_rSpatial4.mono hr_sub).sub contDiffOn_const
    have hda_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => aLogWitDeriv1 (rSpatial4 w - 2)) WShellOpen4 :=
      hda1_Ioo.comp hv_cd fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hdp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => psiWitDeriv1 (rSpatial4 w - 2)) WShellOpen4 :=
      hdp1_Ioo.comp hv_cd fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hξ2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => (xiSpatial4 w) 2) WShellOpen4 :=
      (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (contDiffOn_xiSpatial4.mono hr_sub)
    have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => 1 - ((xiSpatial4 w) 2) ^ 2) WShellOpen4 :=
      contDiffOn_const.sub (hξ2.pow 2)
    have hdlam : ContDiffOn ℝ (⊤ : ℕ∞) dlamPhiMod WShellOpen4 :=
      ((hq_cd.pow 2).mul hda_cd).sub ((contDiffOn_const.mul hq_cd).mul hdp_cd)
    have hF : ContDiffOn ℝ (⊤ : ℕ∞) F11 WShellOpen4 :=
      (contDiffOn_Ω_mod.inv fun _ hz => (Ω_mod_pos hz).ne').mul hdlam
    exact (hF.contDiffAt (isOpen_WShellOpen4.mem_nhds hw)).differentiableAt (by simp)
  have hrate_11 : scalarRate4 (chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 1 1) x (e₄_wit x) =
      (omegaSqWit v₀ ξ₀)⁻¹ ^ 2 *
        (-(q₀ ^ 2 * aLogWitDeriv1 v₀) * dlamPhiMod (x : Vec4) +
          (q₀ ^ 2 * aLogWitDeriv2 v₀ - (1 / 2 : ℝ) * q₀ * psiWitDeriv2 v₀)) := by
    have hev : chiScreen4 gWit cLCWit e₄_wit EThetaWit EPhiWit 1 1 =ᶠ[𝓝 x]
        fun y => F11 (y : Vec4) := by
      filter_upwards [isOpen_UEqWit.mem_nhds hx] with y hy
      exact (hchi_and_rot y hy).2.1
    rw [scalarRate4_opens_eq hev hF11_diff]
    dsimp [e₄_wit, e₄_mod]
    rw [map_smul, smul_eq_mul]
    have hdR : fderiv ℝ F11 (x : Vec4) (R_mod (x : Vec4)) =
        (omegaSqWit v₀ ξ₀)⁻¹ *
          (-(q₀ ^ 2 * aLogWitDeriv1 v₀) * dlamPhiMod (x : Vec4) +
            (q₀ ^ 2 * aLogWitDeriv2 v₀ - (1 / 2 : ℝ) * q₀ * psiWitDeriv2 v₀)) := by
      refine fderiv_apply_R_mod_eq_deriv hF11_diff ?_
      have hd_exp : HasDerivAt (fun s : ℝ => Real.exp (-(q₀ ^ 2 * aLogWit (v₀ + s))))
          (Real.exp (-(q₀ ^ 2 * aLogWit (v₀ + 0))) * (-(q₀ ^ 2 * aLogWitDeriv1 v₀))) 0 := by
        have h := (Real.hasDerivAt_exp _).comp (0 : ℝ) (hd_a_x.const_mul (q₀ ^ 2)).neg
        exact h.congr_deriv rfl
      have hd_dlam := (hd_da_x.const_mul (q₀ ^ 2)).sub (hd_dp_x.const_mul ((1 / 2 : ℝ) * q₀))
      have hd_prod := hd_exp.mul hd_dlam
      have hexp_inv : Real.exp (-(q₀ ^ 2 * aLogWit v₀)) = (omegaSqWit v₀ ξ₀)⁻¹ := by
        rw [Real.exp_neg]; rfl
      refine (hd_prod.congr_deriv ?_).congr_of_eventuallyEq ?_
      · dsimp [Pi.sub_apply, dlamPhiMod, q₀, v₀, ξ₀]
        simp only [add_zero]; rw [hexp_inv]; ring
      · filter_upwards [isOpen_Ioi.mem_nhds (neg_lt_zero.mpr hr)] with s hs
        obtain ⟨hr_s, hξ_s⟩ := rSpatial4_add_smul_R_mod hr hs
        dsimp [F11, Ω_mod, omegaSqWit, alphaWit, dlamPhiMod, q₀, v₀, ξ₀]
        rw [hr_s, hξ_s, ← Real.exp_neg]
        have hsub : rSpatial4 (x : Vec4) + s - 2 = rSpatial4 (x : Vec4) - 2 + s := by ring
        rw [hsub]
    rw [hdR]
    dsimp [Ω_mod, v₀, ξ₀]; ring
  have ha2_eq : aLogWitDeriv2 v₀ = -(1 / 4 : ℝ) * (psiWitDeriv1 v₀) ^ 2 := by
    linarith [hray_bal]
  refine ⟨?_, ?_, ?_⟩
  · have h00 := hricc 0 0
    dsimp only at h00
    rw [← h00, hrate_00, hχ00_x, hχ01_x, hχ10_x, hΩ_x 0 0, hΩ_x 0 1]
    dsimp [αPrWit, Ω_mod, dlamThetaMod, v₀, ξ₀, q₀]
    rw [ha2_eq]; ring
  · have h11 := hricc 1 1
    dsimp only at h11
    rw [← h11, hrate_11, hχ11_x, hχ01_x, hχ10_x, hΩ_x 1 0, hΩ_x 1 1]
    dsimp [αPrWit, Ω_mod, dlamPhiMod, v₀, ξ₀, q₀]
    rw [ha2_eq]; ring
  · have h01 := hricc 0 1
    dsimp only at h01
    rw [← h01, hrate_01, hχ01_x, hΩ_x 0 0, hΩ_x 0 1, hΩ_x 1 0, hΩ_x 1 1]
    ring

private lemma pole_of_not_abs_lt_one {ϑ : S2Wit} (h : ¬ |(iotaS2Wit ϑ) 2| < 1) :
    ϑ = northPoleS2Wit ∨ ϑ = southPoleS2Wit := by
  have hsq := norm_iotaS2Wit_sq ϑ
  have h1 : 1 ≤ |(iotaS2Wit ϑ) 2| := not_lt.mp h
  have hge1 : 1 ≤ ((iotaS2Wit ϑ) 2) ^ 2 := by nlinarith [sq_abs ((iotaS2Wit ϑ) 2)]
  have h0 : (iotaS2Wit ϑ) 0 = 0 := by
    nlinarith [sq_nonneg ((iotaS2Wit ϑ) 0), sq_nonneg ((iotaS2Wit ϑ) 1)]
  have h1' : (iotaS2Wit ϑ) 1 = 0 := by
    nlinarith [sq_nonneg ((iotaS2Wit ϑ) 0), sq_nonneg ((iotaS2Wit ϑ) 1)]
  have h2_sq : ((iotaS2Wit ϑ) 2) ^ 2 = 1 := by nlinarith
  rcases sq_eq_one_iff.mp h2_sq with h2 | h2
  · left; apply Subtype.ext; ext k; fin_cases k
    · simpa [northPoleS2Wit, iotaS2Wit, EuclideanSpace.single] using h0
    · simpa [northPoleS2Wit, iotaS2Wit, EuclideanSpace.single] using h1'
    · simpa [northPoleS2Wit, iotaS2Wit, EuclideanSpace.single] using h2
  · right; apply Subtype.ext; ext k; fin_cases k
    · simpa [southPoleS2Wit, iotaS2Wit, EuclideanSpace.single] using h0
    · simpa [southPoleS2Wit, iotaS2Wit, EuclideanSpace.single] using h1'
    · simpa [southPoleS2Wit, iotaS2Wit, EuclideanSpace.single] using h2

lemma γScreenWit_apply (u v : ℝ) (ϑ : S2Wit) (w₁ w₂ : TangentSpace I₂ ϑ) :
    γScreenWit u v ϑ w₁ w₂ = bScreenWit v (iotaS2Wit ϑ) (dIotaS2Wit ϑ w₁) (dIotaS2Wit ϑ w₂) := rfl

private lemma loweredRiemann_bilin_24 (q : MWit) (E₄ U V : TangentSpace I₄ q) (c₁ s₁ c₂ s₂ : ℝ) :
    (loweredRiemann gWit.toPseudoRiemannianMetric
      cLCWit hreg_cLCWit htorsion_cLCWit q).eval
      E₄ (c₁ • U + s₁ • V) E₄ (c₂ • U + s₂ • V) =
    c₁ * c₂ * (loweredRiemann gWit.toPseudoRiemannianMetric
      cLCWit hreg_cLCWit htorsion_cLCWit q).eval E₄ U E₄ U +
    c₁ * s₂ * (loweredRiemann gWit.toPseudoRiemannianMetric
      cLCWit hreg_cLCWit htorsion_cLCWit q).eval E₄ U E₄ V +
    s₁ * c₂ * (loweredRiemann gWit.toPseudoRiemannianMetric
      cLCWit hreg_cLCWit htorsion_cLCWit q).eval E₄ V E₄ U +
    s₁ * s₂ * (loweredRiemann gWit.toPseudoRiemannianMetric
      cLCWit hreg_cLCWit htorsion_cLCWit q).eval E₄ V E₄ V := by
  simp only [loweredRiemann_eval, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma bScreenWit_bilin (v : ℝ) (ξ U V : Vec3) (c₁ s₁ c₂ s₂ : ℝ) :
    bScreenWit v ξ (c₁ • U + s₁ • V) (c₂ • U + s₂ • V) =
      c₁ * c₂ * bScreenWit v ξ U U + c₁ * s₂ * bScreenWit v ξ U V +
      s₁ * c₂ * bScreenWit v ξ V U + s₁ * s₂ * bScreenWit v ξ V V := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma loweredRiemann_e4_00 (q : MWit) :
    (loweredRiemann gWit.toPseudoRiemannianMetric cLCWit hreg_cLCWit htorsion_cLCWit q).eval
      (e₄_wit q) (EThetaWit q) (e₄_wit q) (EThetaWit q) =
    alphaTidal4 gWit cLCWit hreg_cLCWit htorsion_cLCWit e₄_wit EThetaWit EPhiWit 0 0 q := rfl

private lemma loweredRiemann_e4_11 (q : MWit) :
    (loweredRiemann gWit.toPseudoRiemannianMetric cLCWit hreg_cLCWit htorsion_cLCWit q).eval
      (e₄_wit q) (EPhiWit q) (e₄_wit q) (EPhiWit q) =
    alphaTidal4 gWit cLCWit hreg_cLCWit htorsion_cLCWit e₄_wit EThetaWit EPhiWit 1 1 q := rfl

private lemma loweredRiemann_e4_01 (q : MWit) :
    (loweredRiemann gWit.toPseudoRiemannianMetric cLCWit hreg_cLCWit htorsion_cLCWit q).eval
      (e₄_wit q) (EThetaWit q) (e₄_wit q) (EPhiWit q) =
    alphaTidal4 gWit cLCWit hreg_cLCWit htorsion_cLCWit e₄_wit EThetaWit EPhiWit 0 1 q := rfl

private lemma loweredRiemann_congr_point
    {u v : ℝ} {z ϑ : S2Wit} (hz : z = ϑ)
    {a₁ : TangentSpace I₂ z} {w₁ : TangentSpace I₂ ϑ} (h1 : (a₁ : Vec2) = (w₁ : Vec2))
    {a₂ : TangentSpace I₂ z} {w₂ : TangentSpace I₂ ϑ} (h2 : (a₂ : Vec2) = (w₂ : Vec2))
    (heq :
      (loweredRiemann gWit.toPseudoRiemannianMetric
        cLCWit hreg_cLCWit htorsion_cLCWit (ΦWit u v z)).eval
        ((ΩSqCollarWit u v z)⁻¹ • curveVelocity (I := I₄) (fun s => ΦWit u s z) v)
        (mfderiv I₂ I₄ (fun z' => ΦWit u v z') z a₁)
        ((ΩSqCollarWit u v z)⁻¹ • curveVelocity (I := I₄) (fun s => ΦWit u s z) v)
        (mfderiv I₂ I₄ (fun z' => ΦWit u v z') z a₂) =
      (1 / 2 : ℝ) * (psiWitDeriv2 v + (1 - ((iotaS2Wit z) 2) ^ 2) ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v) *
        (Real.exp ((1 - ((iotaS2Wit z) 2) ^ 2) * psiWit v) *
            ((dIotaS2Wit z a₁) 2 * (dIotaS2Wit z a₂) 2) -
          Real.exp (-((1 - ((iotaS2Wit z) 2) ^ 2) * psiWit v)) *
            (wCrossFunctional (iotaS2Wit z) (dIotaS2Wit z a₁) *
              wCrossFunctional (iotaS2Wit z) (dIotaS2Wit z a₂)))) :
    (loweredRiemann gWit.toPseudoRiemannianMetric
      cLCWit hreg_cLCWit htorsion_cLCWit (ΦWit u v ϑ)).eval
      ((ΩSqCollarWit u v ϑ)⁻¹ • curveVelocity (I := I₄) (fun s => ΦWit u s ϑ) v)
      (mfderiv I₂ I₄ (fun z' => ΦWit u v z') ϑ w₁)
      ((ΩSqCollarWit u v ϑ)⁻¹ • curveVelocity (I := I₄) (fun s => ΦWit u s ϑ) v)
      (mfderiv I₂ I₄ (fun z' => ΦWit u v z') ϑ w₂) =
    (1 / 2 : ℝ) * (psiWitDeriv2 v + (1 - ((iotaS2Wit ϑ) 2) ^ 2) ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v) *
      (Real.exp ((1 - ((iotaS2Wit ϑ) 2) ^ 2) * psiWit v) *
          ((dIotaS2Wit ϑ w₁) 2 * (dIotaS2Wit ϑ w₂) 2) -
        Real.exp (-((1 - ((iotaS2Wit ϑ) 2) ^ 2) * psiWit v)) *
          (wCrossFunctional (iotaS2Wit ϑ) (dIotaS2Wit ϑ w₁) *
            wCrossFunctional (iotaS2Wit ϑ) (dIotaS2Wit ϑ w₂))) := by
  subst hz
  have h1' : a₁ = w₁ := h1
  have h2' : a₂ = w₂ := h2
  subst h1'; subst h2'
  exact heq

private def riemannBasisWit (α β γ δ : Fin 4) (x : MWit) : ℝ :=
  (loweredRiemann gWit.toPseudoRiemannianMetric
    cLCWit hreg_cLCWit htorsion_cLCWit x).eval
    (basisVec4 α) (basisVec4 β) (basisVec4 γ) (basisVec4 δ)

private lemma continuous_riemannBasisWit (α β γ δ : Fin 4) :
    Continuous (riemannBasisWit α β γ δ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let fα : PseudoRiemannianMetric.TangentField I₄ MWit := fun _ => basisVec4 α
  let fβ : PseudoRiemannianMetric.TangentField I₄ MWit := fun _ => basisVec4 β
  let fγ : PseudoRiemannianMetric.TangentField I₄ MWit := fun _ => basisVec4 γ
  let fδ : PseudoRiemannianMetric.TangentField I₄ MWit := fun _ => basisVec4 δ
  have hsm : ∀ μ : Fin 4, SmoothTangentFieldOn4 (Set.univ : Set MWit)
      (fun _ : MWit => (basisVec4 μ : Vec4)) :=
    fun _ => smoothTangentFieldOn_of_contDiffOn isOpen_univ contDiffOn_const
  have halong_sm : ∀ (A B : PseudoRiemannianMetric.TangentField I₄ MWit),
      SmoothTangentFieldOn4 Set.univ A → SmoothTangentFieldOn4 Set.univ B →
      SmoothTangentFieldOn4 Set.univ (along cLCWit A B) := fun A B hA hB x hx =>
    ((((hreg_cLCWit Set.univ isOpen_univ).contMDiff hB x hx).contMDiffAt Filter.univ_mem).clm_bundle_apply
      ((hA x hx).contMDiffAt Filter.univ_mem)).contMDiffWithinAt
  have hbr0 : VectorField.mlieBracket I₄ fα fβ = fun _ : MWit => (0 : Vec4) := by
    funext x
    change VectorField.mlieBracket I₄ (fun y : MWit => (basisVec4 α : TangentSpace I₄ y))
      (fun y : MWit => (basisVec4 β : TangentSpace I₄ y)) x = 0
    rw [mlieBracket_opens_eq contDiffAt_const contDiffAt_const,
      fderiv_const_apply, fderiv_const_apply]
    simp
  have hD0 : ∀ x : MWit, along cLCWit (fun _ : MWit => (0 : Vec4)) fγ x = 0 := fun x => by
    change cLCWit fγ x 0 = 0; exact map_zero _
  have hcurv_eq : curvature cLCWit fα fβ fγ =
      fun x => along cLCWit fα (along cLCWit fβ fγ) x -
        along cLCWit fβ (along cLCWit fα fγ) x := by
    funext x
    unfold curvature
    simp only [Pi.sub_apply, hbr0, hD0, sub_zero]
  have hcurv_md : MDiffTangentFieldAt4 (curvature cLCWit fα fβ fγ) x₀ := by
    rw [hcurv_eq]
    have h1 := ((halong_sm fα _ (hsm α) (halong_sm fβ fγ (hsm β) (hsm γ)) x₀ trivial).contMDiffAt Filter.univ_mem)
    have h2 := ((halong_sm fβ _ (hsm β) (halong_sm fα fγ (hsm α) (hsm γ)) x₀ trivial).contMDiffAt Filter.univ_mem)
    exact (h1.sub_section h2).mdifferentiableAt (by simp)
  have hpair_md := gWit.toPseudoRiemannianMetric.pairField_mdifferentiableAt
    (curvature cLCWit fα fβ fγ) fδ x₀ hcurv_md
    (((hsm δ x₀ trivial).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp))
  have heq_fn : riemannBasisWit α β γ δ =
      gWit.toPseudoRiemannianMetric.pairField (curvature cLCWit fα fβ fγ) fδ := by
    funext x
    unfold riemannBasisWit
    rw [loweredRiemann_eval, curvatureTensor_apply cLCWit hreg_cLCWit htorsion_cLCWit
      isOpen_univ (mem_univ x) fα fβ fγ (hsm α) (hsm β) (hsm γ)]
    rfl
  rw [heq_fn]
  exact hpair_md.continuousAt

private lemma multilinear4_basisVec4_expand
    (g_form : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)
    (R_op : Vec4 →L[ℝ] Vec4 →L[ℝ] Vec4 →L[ℝ] Vec4)
    (a b c d : Vec4) :
    g_form (R_op a b c) d =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        (a α * b β * c γ * d δ) *
          g_form (R_op (basisVec4 α) (basisVec4 β) (basisVec4 γ)) (basisVec4 δ) := by
  have hd : ∀ w : Vec4, w = ∑ μ : Fin 4, (w μ) • basisVec4 μ := fun w => by
    ext ν; fin_cases ν <;> simp [Fin.sum_univ_four, basisVec4]
  have h4 : ∀ u1 u2 u3 : Vec4, g_form (R_op u1 u2 u3) d =
      ∑ δ : Fin 4, d δ * g_form (R_op u1 u2 u3) (basisVec4 δ) := fun u1 u2 u3 => by
    rw [congrArg (fun z => g_form (R_op u1 u2 u3) z) (hd d)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have h3 : ∀ u1 u2 : Vec4, ∀ δ : Fin 4, g_form (R_op u1 u2 c) (basisVec4 δ) =
      ∑ γ : Fin 4, c γ * g_form (R_op u1 u2 (basisVec4 γ)) (basisVec4 δ) := fun u1 u2 δ => by
    rw [congrArg (fun z => g_form (R_op u1 u2 z) (basisVec4 δ)) (hd c)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have h2 : ∀ u1 : Vec4, ∀ γ δ : Fin 4, g_form (R_op u1 b (basisVec4 γ)) (basisVec4 δ) =
      ∑ β : Fin 4, b β * g_form (R_op u1 (basisVec4 β) (basisVec4 γ)) (basisVec4 δ) := fun u1 γ δ => by
    rw [congrArg (fun z => g_form (R_op u1 z (basisVec4 γ)) (basisVec4 δ)) (hd b)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have h1 : ∀ β γ δ : Fin 4, g_form (R_op a (basisVec4 β) (basisVec4 γ)) (basisVec4 δ) =
      ∑ α : Fin 4, a α * g_form (R_op (basisVec4 α) (basisVec4 β) (basisVec4 γ)) (basisVec4 δ) :=
    fun β γ δ => by
    rw [congrArg (fun z => g_form (R_op z (basisVec4 β) (basisVec4 γ)) (basisVec4 δ)) (hd a)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  rw [h4]
  simp_rw [h3, Finset.mul_sum]
  simp_rw [h2, Finset.mul_sum]
  simp_rw [h1, Finset.mul_sum]
  simp only [Fin.sum_univ_four]
  ring

private lemma loweredRiemann_expand_riemannBasisWit
    (x : MWit) (a b c d : Vec4) :
    (loweredRiemann gWit.toPseudoRiemannianMetric
      cLCWit hreg_cLCWit htorsion_cLCWit x).eval a b c d =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        (a α * b β * c γ * d δ) *
          riemannBasisWit α β γ δ x :=
  multilinear4_basisVec4_expand (gWit.form x)
    (curvatureTensor cLCWit hreg_cLCWit htorsion_cLCWit x) a b c d

private lemma loweredRiemann_ΦWit_screen_nonpole
    {u v : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (hv : v ∈ Set.Ioo (-δ0Wit) 0)
    (ϑ' : S2Wit) (hlt : |(iotaS2Wit ϑ') 2| < 1)
    (a₁ a₂ : TangentSpace I₂ ϑ') :
    let q := ΦWit u v ϑ'
    let dv_vec := curveVelocity (I := I₄) (fun s => ΦWit u s ϑ') v
    let ι_tan := mfderiv I₂ I₄ (fun z => ΦWit u v z) ϑ'
    let E₄ := (ΩSqCollarWit u v ϑ')⁻¹ • dv_vec
    let ξ := iotaS2Wit ϑ'
    let q_lat := 1 - (ξ 2) ^ 2
    let V₁ := dIotaS2Wit ϑ' a₁
    let V₂ := dIotaS2Wit ϑ' a₂
    (loweredRiemann gWit.toPseudoRiemannianMetric
      cLCWit hreg_cLCWit htorsion_cLCWit q).eval E₄ (ι_tan a₁) E₄ (ι_tan a₂) =
      (1 / 2 : ℝ) * (psiWitDeriv2 v + q_lat ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v) *
        (Real.exp (q_lat * psiWit v) * (V₁ 2 * V₂ 2) -
          Real.exp (-(q_lat * psiWit v)) *
            (wCrossFunctional ξ V₁ * wCrossFunctional ξ V₂)) := by
    intro q dv_vec ι_tan E₄ ξ q_lat V₁ V₂
    have hq_val : (q : Vec4) = ΦWitVec u v ϑ' := ΦWit_val_of_mem hu hv ϑ'
    have hr_q : rSpatial4 (q : Vec4) = 2 + v := by rw [hq_val, rSpatial4_ΦWitVec u hv.1 ϑ']
    have hξ_q : xiSpatial4 (q : Vec4) = iotaS2Wit ϑ' := by rw [hq_val, xiSpatial4_ΦWitVec u hv.1 ϑ']
    have hv_q : rSpatial4 (q : Vec4) - 2 = v := by linarith
    have hq_mem : q ∈ UEqWit := ⟨mem_WShellOpen4_of_M q, by rwa [hξ_q]⟩
    obtain ⟨hα00, hα11, hα01⟩ := alphaTidal4_principalFrame hq_mem
    have hE4_eq : E₄ = e₄_wit q := by
      dsimp only [E₄, dv_vec]
      rw [curveVelocity_ΦWit_v hu hv ϑ']
      dsimp [e₄_wit, e₄_mod, Ω_mod, R_mod, ΩSqCollarWit]
      rw [hv_q, hξ_q]
    have hq_pos : 0 < q_lat := sub_pos.mpr (sq_lt_one_of_abs_lt_one hlt)
    have hρ_ne : Real.sqrt q_lat ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hρ_sq : Real.sqrt q_lat ^ 2 = q_lat := Real.sq_sqrt hq_pos.le
    have hξ_sq : (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 = 1 := norm_iotaS2Wit_sq ϑ'
    have htan_decomp : ∀ a : TangentSpace I₂ ϑ',
        ι_tan a =
          (((dIotaS2Wit ϑ' a) 2 / Real.sqrt q_lat) * Real.exp (lamThetaMod (q : Vec4))) • EThetaWit q +
          ((wCrossFunctional ξ (dIotaS2Wit ϑ' a) / Real.sqrt q_lat) * Real.exp (lamPhiMod (q : Vec4))) •
            EPhiWit q := by
      intro a
      dsimp only [ι_tan]
      rw [mfderiv_ΦWit_ϑ hu hv ϑ' a]
      have hd := decomp_perp_uTheta_uPhi hξ_sq hlt (inner_iotaS2Wit_dIotaS2Wit_self ϑ' a)
      dsimp only [ξ, q_lat] at hd ⊢
      conv_lhs => rw [hd]
      dsimp only [EThetaWit, EPhiWit, EThetaMod, EPhiMod, S_mod]
      rw [hr_q, hξ_q]
      have he1 : Real.exp (lamThetaMod (q : Vec4)) * Real.exp (-lamThetaMod (q : Vec4)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have he2 : Real.exp (lamPhiMod (q : Vec4)) * Real.exp (-lamPhiMod (q : Vec4)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hj_add : ∀ x y : Vec3, joinTimeSpatial4 0 (x + y) =
          joinTimeSpatial4 0 x + joinTimeSpatial4 0 y := by
        intro x y
        simp only [joinTimeSpatial4_eq_basis, zero_smul, zero_add, PiLp.add_apply, add_smul]
        abel
      have hj_smul : ∀ (r : ℝ) (x : Vec3), joinTimeSpatial4 0 (r • x) =
          r • joinTimeSpatial4 0 x := by
        intro r x
        simp only [joinTimeSpatial4_eq_basis, zero_smul, zero_add, PiLp.smul_apply, smul_eq_mul,
          smul_add, smul_smul]
      have hvec : joinTimeSpatial4 0 ((2 + v) •
          (((dIotaS2Wit ϑ' a) 2 / Real.sqrt (1 - ((iotaS2Wit ϑ') 2) ^ 2)) • uTheta3 (iotaS2Wit ϑ') +
            (wCrossFunctional (iotaS2Wit ϑ') (dIotaS2Wit ϑ' a) /
              Real.sqrt (1 - ((iotaS2Wit ϑ') 2) ^ 2)) • uPhi3 (iotaS2Wit ϑ'))) =
        (((dIotaS2Wit ϑ' a) 2 / Real.sqrt (1 - ((iotaS2Wit ϑ') 2) ^ 2)) * Real.exp (lamThetaMod (q : Vec4))) •
          (Real.exp (-lamThetaMod (q : Vec4)) • ((2 + v) • joinTimeSpatial4 0 (uTheta3 (iotaS2Wit ϑ')))) +
        ((wCrossFunctional (iotaS2Wit ϑ') (dIotaS2Wit ϑ' a) / Real.sqrt (1 - ((iotaS2Wit ϑ') 2) ^ 2)) *
          Real.exp (lamPhiMod (q : Vec4))) •
          (Real.exp (-lamPhiMod (q : Vec4)) • ((2 + v) • joinTimeSpatial4 0 (uPhi3 (iotaS2Wit ϑ')))) := by
        rw [smul_add, hj_add, smul_smul, smul_smul, hj_smul, hj_smul,
          smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1
        · congr 1
          linear_combination -(2 + v) * ((dIotaS2Wit ϑ' a) 2 / Real.sqrt (1 - ((iotaS2Wit ϑ') 2) ^ 2)) * he1
        · congr 1
          linear_combination -(2 + v) * (wCrossFunctional (iotaS2Wit ϑ') (dIotaS2Wit ϑ' a) /
            Real.sqrt (1 - ((iotaS2Wit ϑ') 2) ^ 2)) * he2
      exact hvec
    have hR00 : (loweredRiemann gWit.toPseudoRiemannianMetric
        cLCWit hreg_cLCWit htorsion_cLCWit q).eval
        (e₄_wit q) (EThetaWit q) (e₄_wit q) (EThetaWit q) = αPrWit v ξ := by
      rw [loweredRiemann_e4_00 q]; dsimp only [ξ]; rw [← hv_q, ← hξ_q]; exact hα00
    have hR11 : (loweredRiemann gWit.toPseudoRiemannianMetric
        cLCWit hreg_cLCWit htorsion_cLCWit q).eval
        (e₄_wit q) (EPhiWit q) (e₄_wit q) (EPhiWit q) = -αPrWit v ξ := by
      rw [loweredRiemann_e4_11 q]; dsimp only [ξ]; rw [← hv_q, ← hξ_q]; exact hα11
    have hR01 : (loweredRiemann gWit.toPseudoRiemannianMetric
        cLCWit hreg_cLCWit htorsion_cLCWit q).eval
        (e₄_wit q) (EThetaWit q) (e₄_wit q) (EPhiWit q) = 0 := by
      rw [loweredRiemann_e4_01 q]; exact hα01
    have hR10 : (loweredRiemann gWit.toPseudoRiemannianMetric
        cLCWit hreg_cLCWit htorsion_cLCWit q).eval
        (e₄_wit q) (EPhiWit q) (e₄_wit q) (EThetaWit q) = 0 := by
      rw [loweredRiemann_exchange_pairs gWit.toPseudoRiemannianMetric
        cLCWit hreg_cLCWit htorsion_cLCWit hcompat_cLCWit q
        (e₄_wit q) (EPhiWit q) (e₄_wit q) (EThetaWit q)]
      exact hR01
    rw [hE4_eq, htan_decomp a₁, htan_decomp a₂, loweredRiemann_bilin_24,
      hR00, hR11, hR01, hR10]
    dsimp only [V₁, V₂]
    have hlamθ_eq : lamThetaMod (q : Vec4) = alphaWit v ξ + (1 / 2 : ℝ) * q_lat * psiWit v := by
      dsimp [lamThetaMod, ξ, q_lat]; rw [hv_q, hξ_q]
    have hlamφ_eq : lamPhiMod (q : Vec4) = alphaWit v ξ - (1 / 2 : ℝ) * q_lat * psiWit v := by
      dsimp [lamPhiMod, ξ, q_lat]; rw [hv_q, hξ_q]
    rw [hlamθ_eq, hlamφ_eq]
    dsimp only [αPrWit, omegaSqWit]
    have hexp_θ : Real.exp (alphaWit v ξ + (1 / 2 : ℝ) * q_lat * psiWit v) *
        Real.exp (alphaWit v ξ + (1 / 2 : ℝ) * q_lat * psiWit v) *
        (Real.exp (alphaWit v ξ))⁻¹ ^ 2 = Real.exp (q_lat * psiWit v) := by
      rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hexp_φ : Real.exp (alphaWit v ξ - (1 / 2 : ℝ) * q_lat * psiWit v) *
        Real.exp (alphaWit v ξ - (1 / 2 : ℝ) * q_lat * psiWit v) *
        (Real.exp (alphaWit v ξ))⁻¹ ^ 2 = Real.exp (-(q_lat * psiWit v)) := by
      rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hdiv_sq : ∀ r1 r2 : ℝ, (r1 / Real.sqrt q_lat) * (r2 / Real.sqrt q_lat) * q_lat = r1 * r2 := by
      intro r1 r2
      field_simp [hρ_ne]; rw [hρ_sq]; ring
    have h1 := hdiv_sq ((dIotaS2Wit ϑ' a₁) 2) ((dIotaS2Wit ϑ' a₂) 2)
    have h2 := hdiv_sq (wCrossFunctional (iotaS2Wit ϑ') (dIotaS2Wit ϑ' a₁))
      (wCrossFunctional (iotaS2Wit ϑ') (dIotaS2Wit ϑ' a₂))
    dsimp only [q_lat, ξ] at hexp_θ hexp_φ h1 h2 ⊢
    linear_combination
      (1 / 2 : ℝ) * (psiWitDeriv2 v + (1 - ((iotaS2Wit ϑ') 2) ^ 2) ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v) *
        (Real.exp ((1 - ((iotaS2Wit ϑ') 2) ^ 2) * psiWit v) * h1 +
         (((dIotaS2Wit ϑ' a₁) 2 / Real.sqrt (1 - ((iotaS2Wit ϑ') 2) ^ 2)) *
          ((dIotaS2Wit ϑ' a₂) 2 / Real.sqrt (1 - ((iotaS2Wit ϑ') 2) ^ 2)) *
          (1 - ((iotaS2Wit ϑ') 2) ^ 2)) * hexp_θ -
         Real.exp (-((1 - ((iotaS2Wit ϑ') 2) ^ 2) * psiWit v)) * h2 -
         ((wCrossFunctional (iotaS2Wit ϑ') (dIotaS2Wit ϑ' a₁) / Real.sqrt (1 - ((iotaS2Wit ϑ') 2) ^ 2)) *
          (wCrossFunctional (iotaS2Wit ϑ') (dIotaS2Wit ϑ' a₂) / Real.sqrt (1 - ((iotaS2Wit ϑ') 2) ^ 2)) *
          (1 - ((iotaS2Wit ϑ') 2) ^ 2)) * hexp_φ)

/-- Global pole-free screen tidal Riemann evaluation on `(MWit, gWit, cLCWit)` at `ΦWit u v ϑ`. -/
theorem loweredRiemann_ΦWit_screen
    {u v : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (hv : v ∈ Set.Ioo (-δ0Wit) 0)
    (ϑ : S2Wit) (w₁ w₂ : TangentSpace I₂ ϑ) :
    let q := ΦWit u v ϑ
    let dv_vec := curveVelocity (I := I₄) (fun s => ΦWit u s ϑ) v
    let ι_tan := mfderiv I₂ I₄ (fun z => ΦWit u v z) ϑ
    let E₄ := (ΩSqCollarWit u v ϑ)⁻¹ • dv_vec
    let ξ := iotaS2Wit ϑ
    let q_lat := 1 - (ξ 2) ^ 2
    let V₁ := dIotaS2Wit ϑ w₁
    let V₂ := dIotaS2Wit ϑ w₂
    (loweredRiemann gWit.toPseudoRiemannianMetric
      cLCWit hreg_cLCWit htorsion_cLCWit q).eval E₄ (ι_tan w₁) E₄ (ι_tan w₂) =
      (1 / 2 : ℝ) * (psiWitDeriv2 v + q_lat ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v) *
        (Real.exp (q_lat * psiWit v) * (V₁ 2 * V₂ 2) -
          Real.exp (-(q_lat * psiWit v)) *
            (wCrossFunctional ξ V₁ * wCrossFunctional ξ V₂)) := by
  by_cases hlt : |(iotaS2Wit ϑ) 2| < 1
  · exact loweredRiemann_ΦWit_screen_nonpole hu hv ϑ hlt w₁ w₂
  · -- Pick stereographic chart containing `ϑ`: `eChartS2Wit 1` if `ϑ = northPoleS2Wit`, else `eChartS2Wit 0`
    obtain ⟨i, hϑ_src⟩ : ∃ i : Fin 2, ϑ ∈ (eChartS2Wit i).source := by
      have h := eChartS2Wit_cover ▸ (mem_univ ϑ)
      exact mem_iUnion.mp h
    let e := eChartS2Wit i
    have he_atlas := eChartS2Wit_mem_maximalAtlas i
    let y₀ : Vec2 := e ϑ
    have hy₀_tgt : y₀ ∈ e.target := e.map_source hϑ_src
    have hsymm_y₀ : e.symm y₀ = ϑ := e.left_inv hϑ_src
    let v₁ : Vec2 := mfderiv I₂ I₂ e ϑ w₁
    let v₂ : Vec2 := mfderiv I₂ I₂ e ϑ w₂
    -- Sequence `y_n = y₀ + ((n : ℝ) + 1)⁻¹ • single 0 1` in `e.target` avoiding both poles
    have htarget_open : IsOpen e.target := e.open_target
    obtain ⟨ε_b, hε_b_pos, hball_sub⟩ := Metric.isOpen_iff.mp htarget_open y₀ hy₀_tgt
    let y_seq : ℕ → Vec2 := fun n =>
      y₀ + ((ε_b / 2) / ((n : ℝ) + 1)) • EuclideanSpace.single 0 (1 : ℝ)
    have hy_tendsto : Tendsto y_seq atTop (𝓝 y₀) := by
      have h0 : Tendsto (fun n : ℕ => (ε_b / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ε_b / 2)
      simpa using tendsto_const_nhds.add (h0.smul_const (EuclideanSpace.single 0 (1 : ℝ) : Vec2))
    have he0_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : Vec2)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [EuclideanSpace.single]
    have hy_mem_tgt : ∀ n : ℕ, y_seq n ∈ e.target := fun n => by
      apply hball_sub
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp [y_seq]
      rw [add_sub_cancel_left, norm_smul]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : 0 < (ε_b / 2) / ((n : ℝ) + 1) := by positivity
      rw [he0_norm, mul_one, Real.norm_of_nonneg hpos.le]
      linarith [div_le_self (by positivity : 0 ≤ ε_b / 2) hn1]
    have hy_ne_y₀ : ∀ n : ℕ, y_seq n ≠ y₀ := fun n h => by
      have hnorm : ‖y_seq n - y₀‖ = 0 := by rw [h, sub_self, norm_zero]
      dsimp [y_seq] at hnorm
      have hpos : 0 < (ε_b / 2) / ((n : ℝ) + 1) := by positivity
      rw [add_sub_cancel_left, norm_smul, he0_norm, mul_one, Real.norm_of_nonneg hpos.le] at hnorm
      linarith
    have hϑ_pole : ϑ = northPoleS2Wit ∨ ϑ = southPoleS2Wit :=
      pole_of_not_abs_lt_one hlt
    have hy_nonpole : ∀ n : ℕ, |(iotaS2Wit (e.symm (y_seq n))) 2| < 1 := fun n => by
      by_contra hnot
      have hpole_n : e.symm (y_seq n) = northPoleS2Wit ∨ e.symm (y_seq n) = southPoleS2Wit :=
        pole_of_not_abs_lt_one hnot
      have hsrc_n : e.symm (y_seq n) ∈ e.source := e.map_target (hy_mem_tgt n)
      have hne_ϑ : e.symm (y_seq n) ≠ ϑ := fun heq =>
        hy_ne_y₀ n (by rw [← e.right_inv (hy_mem_tgt n), heq])
      fin_cases i
      · have hnot_north : ∀ z ∈ (eChartS2Wit 0).source, z ≠ northPoleS2Wit := by
          intro z hz; simpa [eChartS2Wit] using hz
        have hϑ_eq : ϑ = southPoleS2Wit :=
          hϑ_pole.resolve_left (hnot_north ϑ hϑ_src)
        rcases hpole_n with hn | hs
        · exact hnot_north _ hsrc_n hn
        · exact hne_ϑ (hs.trans hϑ_eq.symm)
      · have hnot_south : ∀ z ∈ (eChartS2Wit 1).source, z ≠ southPoleS2Wit := by
          intro z hz; simpa [eChartS2Wit] using hz
        have hϑ_eq : ϑ = northPoleS2Wit :=
          hϑ_pole.resolve_right (hnot_south ϑ hϑ_src)
        rcases hpole_n with hn | hs
        · exact hne_ϑ (hn.trans hϑ_eq.symm)
        · exact hnot_south _ hsrc_n hs
    -- Define `w₁_y y := mfderiv e.symm y v₁` and `w₂_y y := mfderiv e.symm y v₂`
    let w₁_y : (y : Vec2) → TangentSpace I₂ (e.symm y) := fun y => mfderiv I₂ I₂ e.symm y v₁
    let w₂_y : (y : Vec2) → TangentSpace I₂ (e.symm y) := fun y => mfderiv I₂ I₂ e.symm y v₂
    have hw₁_y₀ : (w₁_y y₀ : Vec2) = (w₁ : Vec2) := by
      have hcomp := mfderiv_comp ϑ
        ((contMDiffAt_symm_of_mem_maximalAtlas he_atlas hy₀_tgt).mdifferentiableAt (by simp))
        ((contMDiffAt_of_mem_maximalAtlas he_atlas hϑ_src).mdifferentiableAt (by simp))
      have hev : (e.symm ∘ e) =ᶠ[𝓝 ϑ] id := by
        filter_upwards [e.open_source.mem_nhds hϑ_src] with z hz
        exact e.left_inv hz
      have hid : mfderiv I₂ I₂ (e.symm ∘ e) ϑ = ContinuousLinearMap.id ℝ (TangentSpace I₂ ϑ) := by
        rw [hev.mfderiv_eq]; exact mfderiv_id
      exact DFunLike.congr_fun (hcomp.symm.trans hid) w₁
    have hw₂_y₀ : (w₂_y y₀ : Vec2) = (w₂ : Vec2) := by
      have hcomp := mfderiv_comp ϑ
        ((contMDiffAt_symm_of_mem_maximalAtlas he_atlas hy₀_tgt).mdifferentiableAt (by simp))
        ((contMDiffAt_of_mem_maximalAtlas he_atlas hϑ_src).mdifferentiableAt (by simp))
      have hev : (e.symm ∘ e) =ᶠ[𝓝 ϑ] id := by
        filter_upwards [e.open_source.mem_nhds hϑ_src] with z hz
        exact e.left_inv hz
      have hid : mfderiv I₂ I₂ (e.symm ∘ e) ϑ = ContinuousLinearMap.id ℝ (TangentSpace I₂ ϑ) := by
        rw [hev.mfderiv_eq]; exact mfderiv_id
      exact DFunLike.congr_fun (hcomp.symm.trans hid) w₂
    -- Both LHS and RHS as functions of `y ∈ e.target` are continuous at `y₀` and agree at `y_seq n`
    let LHS_y : Vec2 → ℝ := fun y =>
      let z := e.symm y
      let q := ΦWit u v z
      let E₄ := (ΩSqCollarWit u v z)⁻¹ • curveVelocity (I := I₄) (fun s => ΦWit u s z) v
      let X₁ := mfderiv I₂ I₄ (fun z' => ΦWit u v z') z (w₁_y y)
      let X₂ := mfderiv I₂ I₄ (fun z' => ΦWit u v z') z (w₂_y y)
      (loweredRiemann gWit.toPseudoRiemannianMetric
        cLCWit hreg_cLCWit htorsion_cLCWit q).eval E₄ X₁ E₄ X₂
    let RHS_y : Vec2 → ℝ := fun y =>
      let z := e.symm y
      let ξ := iotaS2Wit z
      let q_lat := 1 - (ξ 2) ^ 2
      let V₁ := dIotaS2Wit z (w₁_y y)
      let V₂ := dIotaS2Wit z (w₂_y y)
      (1 / 2 : ℝ) * (psiWitDeriv2 v + q_lat ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v) *
        (Real.exp (q_lat * psiWit v) * (V₁ 2 * V₂ 2) -
          Real.exp (-(q_lat * psiWit v)) *
            (wCrossFunctional ξ V₁ * wCrossFunctional ξ V₂))
    have heq_seq : ∀ n : ℕ, LHS_y (y_seq n) = RHS_y (y_seq n) :=
      fun n => loweredRiemann_ΦWit_screen_nonpole hu hv
        (e.symm (y_seq n)) (hy_nonpole n) (w₁_y (y_seq n)) (w₂_y (y_seq n))
    -- Continuity of `dIotaS2Wit (e.symm y) (w_k y) = fderiv ℝ (iotaS2Wit ∘ e.symm) y v_k` at `y₀`
    have hdIota_eq : ∀ {y : Vec2} (hy : y ∈ e.target) (vk : Vec2),
        dIotaS2Wit (e.symm y) (mfderiv I₂ I₂ e.symm y vk) =
          fderiv ℝ (iotaS2Wit ∘ e.symm) y vk := by
      intro y hy vk
      have hc := mfderiv_comp y ((contMDiff_iotaS2Wit (e.symm y)).mdifferentiableAt (by simp))
        ((contMDiffAt_symm_of_mem_maximalAtlas he_atlas hy).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hc
      exact (DFunLike.congr_fun hc vk).symm
    have hIota_cd : ContDiffOn ℝ (⊤ : ℕ∞) (iotaS2Wit ∘ e.symm) e.target := by
      intro y hy
      exact (((contMDiff_iotaS2Wit (e.symm y)).comp y
        (contMDiffAt_symm_of_mem_maximalAtlas he_atlas hy)).contDiffAt).contDiffWithinAt
    have hdIota_cont : ∀ vk : Vec2,
        ContinuousAt (fun y : Vec2 => fderiv ℝ (iotaS2Wit ∘ e.symm) y vk) y₀ := fun vk =>
      (((hIota_cd.continuousOn_fderiv_of_isOpen e.open_target (by simp)).clm_apply
        continuousOn_const).continuousAt (e.open_target.mem_nhds hy₀_tgt))
    have hξ_cont : ContinuousAt (fun y : Vec2 => iotaS2Wit (e.symm y)) y₀ :=
      hIota_cd.continuousOn.continuousAt (e.open_target.mem_nhds hy₀_tgt)
    have hRHS_at : ContinuousAt RHS_y y₀ := by
      let RHS_alt : Vec2 → ℝ := fun y =>
        let ξ := (iotaS2Wit ∘ e.symm) y
        let q_lat := 1 - (ξ 2) ^ 2
        let V₁ := fderiv ℝ (iotaS2Wit ∘ e.symm) y v₁
        let V₂ := fderiv ℝ (iotaS2Wit ∘ e.symm) y v₂
        (1 / 2 : ℝ) * (psiWitDeriv2 v + q_lat ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v) *
          (Real.exp (q_lat * psiWit v) * (V₁ 2 * V₂ 2) -
            Real.exp (-(q_lat * psiWit v)) *
              (-(ξ 1) * (V₁ 0) + (ξ 0) * (V₁ 1)) * (-(ξ 1) * (V₂ 0) + (ξ 0) * (V₂ 1)))
      have hev : RHS_y =ᶠ[𝓝 y₀] RHS_alt := by
        filter_upwards [e.open_target.mem_nhds hy₀_tgt] with y hy
        dsimp [RHS_y, RHS_alt, w₁_y, w₂_y]
        rw [hdIota_eq hy v₁, hdIota_eq hy v₂, wCrossFunctional_apply, wCrossFunctional_apply]
        ring
      refine (ContinuousAt.congr ?_ hev.symm)
      have hξk : ∀ k : Fin 3, ContinuousAt (fun y : Vec2 => ((iotaS2Wit ∘ e.symm) y) k) y₀ :=
        fun k => (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).continuous.continuousAt.comp hξ_cont
      have hV1k : ∀ k : Fin 3, ContinuousAt (fun y : Vec2 => (fderiv ℝ (iotaS2Wit ∘ e.symm) y v₁) k) y₀ :=
        fun k => (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).continuous.continuousAt.comp (hdIota_cont v₁)
      have hV2k : ∀ k : Fin 3, ContinuousAt (fun y : Vec2 => (fderiv ℝ (iotaS2Wit ∘ e.symm) y v₂) k) y₀ :=
        fun k => (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).continuous.continuousAt.comp (hdIota_cont v₂)
      have hql : ContinuousAt (fun y : Vec2 => 1 - (((iotaS2Wit ∘ e.symm) y) 2) ^ 2) y₀ :=
        continuousAt_const.sub ((hξk 2).pow 2)
      exact (continuousAt_const.mul
        (continuousAt_const.add (((hql.pow 2).mul continuousAt_const).mul continuousAt_const))).mul
        (((Real.continuous_exp.continuousAt.comp (hql.mul continuousAt_const)).mul
          ((hV1k 2).mul (hV2k 2))).sub
          (((Real.continuous_exp.continuousAt.comp (hql.mul continuousAt_const).neg).mul
            (((hξk 1).neg.mul (hV1k 0)).add ((hξk 0).mul (hV1k 1)))).mul
            (((hξk 1).neg.mul (hV2k 0)).add ((hξk 0).mul (hV2k 1)))))
    -- Continuity of `LHS_y` at `y₀` by expanding in `basisVec4` on `MWit`
    have hLHS_at : ContinuousAt LHS_y y₀ := by
      have hsymm_cont : ContinuousAt e.symm y₀ :=
        (contMDiffAt_symm_of_mem_maximalAtlas he_atlas hy₀_tgt).continuousAt
      have hq_cont : ContinuousAt (fun y : Vec2 => ΦWit u v (e.symm y)) y₀ := by
        let emb : Vec2 → Vec2 × S2Wit := fun y =>
          (u • EuclideanSpace.single 0 1 + v • EuclideanSpace.single 1 1, e.symm y)
        have hp' : emb y₀ ∈ collarUVDomWit ×ˢ (Set.univ : Set S2Wit) := by
          refine ⟨⟨?_, ?_⟩, trivial⟩ <;> simp [emb, hu, hv]
        have hopen : IsOpen (collarUVDomWit ×ˢ (Set.univ : Set S2Wit)) :=
          isOpen_collarUVDomWit.prod isOpen_univ
        have hemb_at : ContinuousAt emb y₀ := continuousAt_const.prodMk hsymm_cont
        have hcomp := ((hΦ_smooth_ΦWit (emb y₀) hp').continuousWithinAt.continuousAt
          (hopen.mem_nhds hp')).comp hemb_at
        have heq : ((fun p : Vec2 × S2Wit => ΦWit (p.1 0) (p.1 1) p.2) ∘ emb) =
            fun y => ΦWit u v (e.symm y) := by
          funext y; dsimp [emb]; congr 1 <;> simp
        rwa [heq] at hcomp
      have hE4_vec : ∀ {y : Vec2}, y ∈ e.target →
          ((ΩSqCollarWit u v (e.symm y))⁻¹ •
            curveVelocity (I := I₄) (fun s => ΦWit u s (e.symm y)) v : Vec4) =
          (omegaSqWit v (iotaS2Wit (e.symm y)))⁻¹ •
            joinTimeSpatialCLM4 (0, iotaS2Wit (e.symm y)) := by
        intro y _
        rw [curveVelocity_ΦWit_v hu hv (e.symm y), joinTimeSpatialCLM4_apply]
        rfl
      have hX_vec : ∀ {y : Vec2} (hy : y ∈ e.target) (vk : Vec2),
          (mfderiv I₂ I₄ (fun z' => ΦWit u v z') (e.symm y) (mfderiv I₂ I₂ e.symm y vk) : Vec4) =
          joinTimeSpatialCLM4 (0, (2 + v) • fderiv ℝ (iotaS2Wit ∘ e.symm) y vk) := by
        intro y hy vk
        rw [mfderiv_ΦWit_ϑ hu hv (e.symm y), hdIota_eq hy vk, joinTimeSpatialCLM4_apply]
      have hΩ_at : ContinuousAt (fun y : Vec2 => (omegaSqWit v (iotaS2Wit (e.symm y)))⁻¹) y₀ := by
        have hξ2 : ContinuousAt (fun y : Vec2 => ((iotaS2Wit ∘ e.symm) y) 2) y₀ :=
          (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).continuous.continuousAt.comp hξ_cont
        have hα_at : ContinuousAt (fun y : Vec2 =>
            (1 - (((iotaS2Wit ∘ e.symm) y) 2) ^ 2) ^ 2 * aLogWit v) y₀ :=
          ((continuousAt_const.sub (hξ2.pow 2)).pow 2).mul continuousAt_const
        exact (Real.continuous_exp.continuousAt.comp hα_at).inv₀
          (hΩ_pos_ΦWit u hu v hv (e.symm y₀)).ne'
      let E4_alt : Vec2 → Vec4 := fun y =>
        (omegaSqWit v (iotaS2Wit (e.symm y)))⁻¹ • joinTimeSpatialCLM4 (0, iotaS2Wit (e.symm y))
      let X1_alt : Vec2 → Vec4 := fun y =>
        joinTimeSpatialCLM4 (0, (2 + v) • fderiv ℝ (iotaS2Wit ∘ e.symm) y v₁)
      let X2_alt : Vec2 → Vec4 := fun y =>
        joinTimeSpatialCLM4 (0, (2 + v) • fderiv ℝ (iotaS2Wit ∘ e.symm) y v₂)
      have hE4_at : ContinuousAt E4_alt y₀ :=
        hΩ_at.smul (joinTimeSpatialCLM4.continuous.continuousAt.comp
          (continuousAt_const.prodMk hξ_cont))
      have hX1_at : ContinuousAt X1_alt y₀ :=
        joinTimeSpatialCLM4.continuous.continuousAt.comp
          (continuousAt_const.prodMk ((hdIota_cont v₁).const_smul (2 + v)))
      have hX2_at : ContinuousAt X2_alt y₀ :=
        joinTimeSpatialCLM4.continuous.continuousAt.comp
          (continuousAt_const.prodMk ((hdIota_cont v₂).const_smul (2 + v)))
      let LHS_alt : Vec2 → ℝ := fun y =>
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          (E4_alt y α * X1_alt y β * E4_alt y γ * X2_alt y δ) *
            riemannBasisWit α β γ δ (ΦWit u v (e.symm y))
      have hev_LHS : LHS_y =ᶠ[𝓝 y₀] LHS_alt := by
        filter_upwards [e.open_target.mem_nhds hy₀_tgt] with y hy
        dsimp only [LHS_y, LHS_alt, w₁_y, w₂_y]
        have h1 : ((ΩSqCollarWit u v (e.symm y))⁻¹ •
            curveVelocity (I := I₄) (fun s => ΦWit u s (e.symm y)) v :
            TangentSpace I₄ (ΦWit u v (e.symm y))) = E4_alt y := hE4_vec hy
        have h2 : (mfderiv I₂ I₄ (fun z' => ΦWit u v z') (e.symm y) (mfderiv I₂ I₂ e.symm y v₁) :
            TangentSpace I₄ (ΦWit u v (e.symm y))) = X1_alt y := hX_vec hy v₁
        have h3 : (mfderiv I₂ I₄ (fun z' => ΦWit u v z') (e.symm y) (mfderiv I₂ I₂ e.symm y v₂) :
            TangentSpace I₄ (ΦWit u v (e.symm y))) = X2_alt y := hX_vec hy v₂
        rw [h1, h2, h3]
        exact loweredRiemann_expand_riemannBasisWit (ΦWit u v (e.symm y))
          (E4_alt y) (X1_alt y) (E4_alt y) (X2_alt y)
      refine ContinuousAt.congr ?_ hev_LHS.symm
      show Tendsto LHS_alt (𝓝 y₀) (𝓝 (LHS_alt y₀))
      refine tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ =>
        tendsto_finsetSum _ fun γ _ => tendsto_finsetSum _ fun δ _ => ?_
      have hcEα : ContinuousAt (fun y => E4_alt y α) y₀ :=
        (EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).continuous.continuousAt.comp hE4_at
      have hcX1 : ContinuousAt (fun y => X1_alt y β) y₀ :=
        (EuclideanSpace.proj β : Vec4 →L[ℝ] ℝ).continuous.continuousAt.comp hX1_at
      have hcEγ : ContinuousAt (fun y => E4_alt y γ) y₀ :=
        (EuclideanSpace.proj γ : Vec4 →L[ℝ] ℝ).continuous.continuousAt.comp hE4_at
      have hcX2 : ContinuousAt (fun y => X2_alt y δ) y₀ :=
        (EuclideanSpace.proj δ : Vec4 →L[ℝ] ℝ).continuous.continuousAt.comp hX2_at
      have hcR : ContinuousAt (fun y => riemannBasisWit α β γ δ (ΦWit u v (e.symm y))) y₀ :=
        ContinuousAt.comp (g := riemannBasisWit α β γ δ)
          (continuous_riemannBasisWit α β γ δ).continuousAt hq_cont
      exact ((((hcEα.mul hcX1).mul hcEγ).mul hcX2).mul hcR).tendsto
    -- Pass to limit `y_seq n → y₀`
    have hL_lim : Tendsto (LHS_y ∘ y_seq) atTop (𝓝 (LHS_y y₀)) := hLHS_at.tendsto.comp hy_tendsto
    have hR_lim : Tendsto (RHS_y ∘ y_seq) atTop (𝓝 (RHS_y y₀)) := hRHS_at.tendsto.comp hy_tendsto
    have heq_y₀ : LHS_y y₀ = RHS_y y₀ :=
      tendsto_nhds_unique hL_lim (hR_lim.congr fun n => (heq_seq n).symm)
    exact loweredRiemann_congr_point hsymm_y₀ hw₁_y₀ hw₂_y₀ heq_y₀

private lemma gramSchmidtScreenBasis2_orthonormal_aux
    (γ : (z : S2Wit) → TangentSpace I₂ z →L[ℝ] TangentSpace I₂ z →L[ℝ] ℝ)
    (e : OpenPartialHomeomorph S2Wit Vec2) {ϑ : S2Wit}
    (hγ_pos : ∀ w : TangentSpace I₂ ϑ, w ≠ 0 → 0 < γ ϑ w w)
    (hγ_symm : ∀ w₁ w₂ : TangentSpace I₂ ϑ, γ ϑ w₁ w₂ = γ ϑ w₂ w₁)
    (hlin_indep : ∀ c0 c1 : ℝ,
      c0 • (mfderiv I₂ I₂ e.symm (e ϑ) (EuclideanSpace.single 0 (1 : ℝ)) : TangentSpace I₂ ϑ) +
      c1 • (mfderiv I₂ I₂ e.symm (e ϑ) (EuclideanSpace.single 1 (1 : ℝ)) : TangentSpace I₂ ϑ) = 0 →
      c0 = 0 ∧ c1 = 0) :
    let gs := gramSchmidtScreenBasis2 γ e ϑ
    γ ϑ gs.1 gs.1 = 1 ∧ γ ϑ gs.2 gs.2 = 1 ∧ γ ϑ gs.1 gs.2 = 0 := by
  intro gs
  dsimp only [gs, gramSchmidtScreenBasis2]
  let v1 : TangentSpace I₂ ϑ := mfderiv I₂ I₂ e.symm (e ϑ) (EuclideanSpace.single 0 (1 : ℝ))
  let v2 : TangentSpace I₂ ϑ := mfderiv I₂ I₂ e.symm (e ϑ) (EuclideanSpace.single 1 (1 : ℝ))
  have hv1_ne : v1 ≠ 0 := fun h => by
    have := hlin_indep 1 0 (by simpa using h); norm_num at this
  have hγ11_pos : 0 < γ ϑ v1 v1 := hγ_pos v1 hv1_ne
  have hs1_ne : Real.sqrt (γ ϑ v1 v1) ≠ 0 := (Real.sqrt_pos.mpr hγ11_pos).ne'
  have hs1_sq : Real.sqrt (γ ϑ v1 v1) ^ 2 = γ ϑ v1 v1 := Real.sq_sqrt hγ11_pos.le
  let E₁ : TangentSpace I₂ ϑ := (Real.sqrt (γ ϑ v1 v1))⁻¹ • v1
  have hE1_norm : γ ϑ E₁ E₁ = 1 := by
    dsimp only [E₁]
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp [hs1_ne]; linarith [hs1_sq]
  let b₂_orth : TangentSpace I₂ ϑ := v2 - (γ ϑ v2 E₁) • E₁
  have hb2_ne : b₂_orth ≠ 0 := fun h => by
    have h2 : (-(γ ϑ v2 E₁)) • E₁ + (1 : ℝ) • v2 = 0 := by
      rw [one_smul, neg_smul, add_comm, ← sub_eq_add_neg]; exact h
    dsimp only [E₁] at h2
    rw [smul_smul] at h2
    exact absurd (hlin_indep _ _ h2).2 one_ne_zero
  have hγ22_pos : 0 < γ ϑ b₂_orth b₂_orth := hγ_pos b₂_orth hb2_ne
  have hs2_ne : Real.sqrt (γ ϑ b₂_orth b₂_orth) ≠ 0 := (Real.sqrt_pos.mpr hγ22_pos).ne'
  have hs2_sq : Real.sqrt (γ ϑ b₂_orth b₂_orth) ^ 2 = γ ϑ b₂_orth b₂_orth := Real.sq_sqrt hγ22_pos.le
  let E₂ : TangentSpace I₂ ϑ := (Real.sqrt (γ ϑ b₂_orth b₂_orth))⁻¹ • b₂_orth
  have hE2_norm : γ ϑ E₂ E₂ = 1 := by
    dsimp only [E₂]
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp [hs2_ne]; linarith [hs2_sq]
  have horth_b2 : γ ϑ E₁ b₂_orth = 0 := by
    have hsym : γ ϑ E₁ v2 = γ ϑ v2 E₁ := hγ_symm E₁ v2
    change (γ ϑ E₁) (v2 - (γ ϑ v2 E₁) • E₁) = 0
    rw [(γ ϑ E₁).map_sub, (γ ϑ E₁).map_smul, smul_eq_mul, hsym, hE1_norm, mul_one, sub_self]
  have hE12_orth : γ ϑ E₁ E₂ = 0 := by
    change (γ ϑ E₁) ((Real.sqrt (γ ϑ b₂_orth b₂_orth))⁻¹ • b₂_orth) = 0
    rw [(γ ϑ E₁).map_smul, smul_eq_mul, horth_b2, mul_zero]
  exact ⟨hE1_norm, hE2_norm, hE12_orth⟩

/-- Orthonormality of `gramSchmidtScreenBasis2` on `(S2Wit, γScreenWit u v)` over `eChartS2Wit i`. -/
lemma gramSchmidtScreenBasis2_orthonormal (i : Fin 2)
    {u v : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (hv : v ∈ Set.Ioo (-δ0Wit) 0)
    {ϑ : S2Wit} (hϑ : ϑ ∈ (eChartS2Wit i).source) :
    let gs := gramSchmidtScreenBasis2 (γScreenWit u v) (eChartS2Wit i) ϑ
    γScreenWit u v ϑ gs.1 gs.1 = 1 ∧
    γScreenWit u v ϑ gs.2 gs.2 = 1 ∧
    γScreenWit u v ϑ gs.1 gs.2 = 0 := by
  let e := eChartS2Wit i
  have he_atlas := eChartS2Wit_mem_maximalAtlas i
  have hy : e ϑ ∈ e.target := e.map_source hϑ
  have hlin_indep : ∀ c0 c1 : ℝ,
      c0 • (mfderiv I₂ I₂ e.symm (e ϑ) (EuclideanSpace.single 0 (1 : ℝ)) : TangentSpace I₂ ϑ) +
      c1 • (mfderiv I₂ I₂ e.symm (e ϑ) (EuclideanSpace.single 1 (1 : ℝ)) : TangentSpace I₂ ϑ) = 0 →
      c0 = 0 ∧ c1 = 0 := by
    intro c0 c1 h0
    have hinv : mfderiv I₂ I₂ e (e.symm (e ϑ)) ∘L mfderiv I₂ I₂ e.symm (e ϑ) =
        ContinuousLinearMap.id ℝ Vec2 := by
      have hc2 := mfderiv_comp (e ϑ)
        ((contMDiffAt_of_mem_maximalAtlas he_atlas (e.map_target hy)).mdifferentiableAt (by simp))
        ((contMDiffAt_symm_of_mem_maximalAtlas he_atlas hy).mdifferentiableAt (by simp))
      have hev2 : (e ∘ e.symm) =ᶠ[𝓝 (e ϑ)] id := by
        filter_upwards [e.open_target.mem_nhds hy] with y' hy'; exact e.right_inv hy'
      have hid2 : mfderiv I₂ I₂ (e ∘ e.symm) (e ϑ) = ContinuousLinearMap.id ℝ Vec2 := by
        rw [hev2.mfderiv_eq]; exact mfderiv_id
      exact hc2.symm.trans hid2
    let u_lin : Vec2 := c0 • EuclideanSpace.single 0 (1 : ℝ) + c1 • EuclideanSpace.single 1 (1 : ℝ)
    have hvec_eq : mfderiv I₂ I₂ e.symm (e ϑ) u_lin = 0 := by
      simpa [u_lin, map_add, map_smul] using h0
    have happ : (mfderiv I₂ I₂ e (e.symm (e ϑ)) ∘L mfderiv I₂ I₂ e.symm (e ϑ)) u_lin = 0 := by
      change mfderiv I₂ I₂ e (e.symm (e ϑ)) (mfderiv I₂ I₂ e.symm (e ϑ) u_lin) = 0
      rw [hvec_eq, map_zero]
    have happ2 : u_lin = 0 := by
      have hcongr := DFunLike.congr_fun hinv u_lin
      exact hcongr.symm.trans happ
    have h0' := congrArg (fun z : Vec2 => z 0) happ2
    have h1' := congrArg (fun z : Vec2 => z 1) happ2
    simp [u_lin, EuclideanSpace.single] at h0' h1'
    exact ⟨h0', h1'⟩
  exact gramSchmidtScreenBasis2_orthonormal_aux (γScreenWit u v) (eChartS2Wit i)
    (hγ_pos_ΦWit u hu v hv ϑ) (hγ_symm_ΦWit u v ϑ) hlin_indep

private lemma trace_and_psi_tf_of_orthonormal
    {u v : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (hv : v ∈ Set.Ioo (-δ0Wit) 0)
    (ϑ : S2Wit) {b₁ b₂ : TangentSpace I₂ ϑ}
    (hγ11 : γScreenWit u v ϑ b₁ b₁ = 1)
    (hγ22 : γScreenWit u v ϑ b₂ b₂ = 1)
    (hγ12 : γScreenWit u v ϑ b₁ b₂ = 0) :
    let q := ΦWit u v ϑ
    let dv_vec := curveVelocity (I := I₄) (fun s => ΦWit u s ϑ) v
    let ι_tan := mfderiv I₂ I₄ (fun z => ΦWit u v z) ϑ
    let E₄ := (ΩSqCollarWit u v ϑ)⁻¹ • dv_vec
    let E₁ := ι_tan b₁
    let E₂ := ι_tan b₂
    let R_eval := (loweredRiemann gWit.toPseudoRiemannianMetric
      cLCWit hreg_cLCWit htorsion_cLCWit q).eval
    let R₁₁ : ℝ := R_eval E₄ E₁ E₄ E₁
    let R₂₂ : ℝ := R_eval E₄ E₂ E₄ E₂
    let R₁₂ : ℝ := R_eval E₄ E₁ E₄ E₂
    let psi_tf : ℂ := ((-(1 / 2 : ℝ) * (R₁₁ - R₂₂) : ℝ) : ℂ) - Complex.I * (R₁₂ : ℂ)
    R₁₁ + R₂₂ = 0 ∧
      (|(iotaS2Wit ϑ) 2| < 1 → ‖psi_tf‖ = |αPrWit v (iotaS2Wit ϑ)|) := by
  intro q dv_vec ι_tan E₄ E₁ E₂ R_eval R₁₁ R₂₂ R₁₂ psi_tf
  have hR11 := loweredRiemann_ΦWit_screen hu hv ϑ b₁ b₁
  have hR22 := loweredRiemann_ΦWit_screen hu hv ϑ b₂ b₂
  have hR12 := loweredRiemann_ΦWit_screen hu hv ϑ b₁ b₂
  rw [γScreenWit_apply] at hγ11 hγ22 hγ12
  let ξ := iotaS2Wit ϑ
  let q_lat := 1 - (ξ 2) ^ 2
  let V₁ := dIotaS2Wit ϑ b₁
  let V₂ := dIotaS2Wit ϑ b₂
  have hξ_sq : (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 = 1 := norm_iotaS2Wit_sq ϑ
  by_cases hlt : |(ξ 2)| < 1
  · have hq_pos : 0 < q_lat := sub_pos.mpr (sq_lt_one_of_abs_lt_one hlt)
    have hρ_pos : 0 < Real.sqrt q_lat := Real.sqrt_pos.mpr hq_pos
    have hρ_ne : Real.sqrt q_lat ≠ 0 := hρ_pos.ne'
    have hρ_sq : Real.sqrt q_lat ^ 2 = q_lat := Real.sq_sqrt hq_pos.le
    let e_p : ℝ := Real.exp (alphaWit v ξ + (1 / 2 : ℝ) * q_lat * psiWit v)
    let e_m : ℝ := Real.exp (alphaWit v ξ - (1 / 2 : ℝ) * q_lat * psiWit v)
    let c₁ : ℝ := e_p * (V₁ 2 / Real.sqrt q_lat)
    let s₁ : ℝ := e_m * (wCrossFunctional ξ V₁ / Real.sqrt q_lat)
    let c₂ : ℝ := e_p * (V₂ 2 / Real.sqrt q_lat)
    let s₂ : ℝ := e_m * (wCrossFunctional ξ V₂ / Real.sqrt q_lat)
    have hb_pair : ∀ (A B : Vec3), ⟪ξ, A⟫ = 0 → ⟪ξ, B⟫ = 0 →
        bScreenWit v ξ A B =
          (e_p * (A 2 / Real.sqrt q_lat)) * (e_p * (B 2 / Real.sqrt q_lat)) +
          (e_m * (wCrossFunctional ξ A / Real.sqrt q_lat)) *
            (e_m * (wCrossFunctional ξ B / Real.sqrt q_lat)) := by
      intro A B hA hB
      have hA_dec := decomp_perp_uTheta_uPhi hξ_sq hlt hA
      have hB_dec := decomp_perp_uTheta_uPhi hξ_sq hlt hB
      obtain ⟨hbθθ, hbφφ, hbθφ⟩ := bScreenWit_uTheta_uPhi v hξ_sq hlt
      have hbφθ : bScreenWit v ξ (uPhi3 ξ) (uTheta3 ξ) = 0 := by
        rw [bScreenWit_symm]; exact hbθφ
      dsimp only [q_lat] at hA_dec hB_dec hbθθ hbφφ ⊢
      conv_lhs => rw [hA_dec, hB_dec]
      rw [bScreenWit_bilin, hbθθ, hbφφ, hbθφ, hbφθ]
      have hep_sq : e_p * e_p = Real.exp (2 * alphaWit v ξ + (1 - (ξ 2) ^ 2) * psiWit v) := by
        dsimp only [e_p, q_lat]; rw [← Real.exp_add]; congr 1; ring
      have hem_sq : e_m * e_m = Real.exp (2 * alphaWit v ξ - (1 - (ξ 2) ^ 2) * psiWit v) := by
        dsimp only [e_m, q_lat]; rw [← Real.exp_add]; congr 1; ring
      rw [← hep_sq, ← hem_sq]; ring
    have ho1 : c₁ ^ 2 + s₁ ^ 2 = 1 := by
      have h := hb_pair V₁ V₁ (inner_iotaS2Wit_dIotaS2Wit_self ϑ b₁) (inner_iotaS2Wit_dIotaS2Wit_self ϑ b₁)
      dsimp only [ξ, V₁] at h
      dsimp only [c₁, s₁]; linarith [h, hγ11]
    have ho2 : c₂ ^ 2 + s₂ ^ 2 = 1 := by
      have h := hb_pair V₂ V₂ (inner_iotaS2Wit_dIotaS2Wit_self ϑ b₂) (inner_iotaS2Wit_dIotaS2Wit_self ϑ b₂)
      dsimp only [ξ, V₂] at h
      dsimp only [c₂, s₂]; linarith [h, hγ22]
    have ho12 : c₁ * c₂ + s₁ * s₂ = 0 := by
      have h := hb_pair V₁ V₂ (inner_iotaS2Wit_dIotaS2Wit_self ϑ b₁) (inner_iotaS2Wit_dIotaS2Wit_self ϑ b₂)
      dsimp only [ξ, V₁, V₂] at h
      dsimp only [c₁, s₁, c₂, s₂]; linarith [h, hγ12]
    have hc1_s2 : c₁ ^ 2 = s₂ ^ 2 := by
      calc c₁ ^ 2 = c₁ ^ 2 * (c₂ ^ 2 + s₂ ^ 2) := by rw [ho2, mul_one]
        _ = (c₁ * c₂) ^ 2 + c₁ ^ 2 * s₂ ^ 2 := by ring
        _ = (-s₁ * s₂) ^ 2 + c₁ ^ 2 * s₂ ^ 2 := by
            rw [show c₁ * c₂ = -s₁ * s₂ by linarith [ho12]]
        _ = (c₁ ^ 2 + s₁ ^ 2) * s₂ ^ 2 := by ring
        _ = s₂ ^ 2 := by rw [ho1, one_mul]
    have hs1_c2 : s₁ ^ 2 = c₂ ^ 2 := by linarith [ho1, ho2, hc1_s2]
    have hR_pair : ∀ (A B : Vec3),
        (1 / 2 : ℝ) * (psiWitDeriv2 v + q_lat ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v) *
          (Real.exp (q_lat * psiWit v) * (A 2 * B 2) -
            Real.exp (-(q_lat * psiWit v)) * (wCrossFunctional ξ A * wCrossFunctional ξ B)) =
        αPrWit v ξ *
          ((e_p * (A 2 / Real.sqrt q_lat)) * (e_p * (B 2 / Real.sqrt q_lat)) -
           (e_m * (wCrossFunctional ξ A / Real.sqrt q_lat)) *
             (e_m * (wCrossFunctional ξ B / Real.sqrt q_lat))) := by
      intro A B
      have hep_id : (omegaSqWit v ξ)⁻¹ ^ 2 * (e_p * e_p) = Real.exp (q_lat * psiWit v) := by
        dsimp only [omegaSqWit, e_p]; rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      have hem_id : (omegaSqWit v ξ)⁻¹ ^ 2 * (e_m * e_m) = Real.exp (-(q_lat * psiWit v)) := by
        dsimp only [omegaSqWit, e_m]; rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      have hdiv_q : ∀ r1 r2 : ℝ, q_lat * ((r1 / Real.sqrt q_lat) * (r2 / Real.sqrt q_lat)) = r1 * r2 := by
        intro r1 r2; field_simp [hρ_ne]; rw [hρ_sq]; ring
      dsimp only [αPrWit]
      calc (1 / 2 : ℝ) * (psiWitDeriv2 v + q_lat ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v) *
              (Real.exp (q_lat * psiWit v) * (A 2 * B 2) -
                Real.exp (-(q_lat * psiWit v)) * (wCrossFunctional ξ A * wCrossFunctional ξ B))
          = (1 / 2 : ℝ) * (psiWitDeriv2 v + q_lat ^ 2 * aLogWitDeriv1 v * psiWitDeriv1 v) *
              (((omegaSqWit v ξ)⁻¹ ^ 2 * (e_p * e_p)) *
                (q_lat * ((A 2 / Real.sqrt q_lat) * (B 2 / Real.sqrt q_lat))) -
               ((omegaSqWit v ξ)⁻¹ ^ 2 * (e_m * e_m)) *
                (q_lat * ((wCrossFunctional ξ A / Real.sqrt q_lat) *
                  (wCrossFunctional ξ B / Real.sqrt q_lat)))) := by
              rw [hep_id, hem_id, hdiv_q, hdiv_q]
        _ = _ := by dsimp only [q_lat]; ring
    have hR11_eq : R₁₁ = αPrWit v ξ * (c₁ ^ 2 - s₁ ^ 2) := by
      dsimp only [R₁₁, R_eval, E₄, E₁, q, dv_vec, ι_tan]
      rw [hR11]
      have h1 := hR_pair V₁ V₁
      dsimp only [V₁, q_lat, ξ] at h1
      rw [h1]; dsimp only [c₁, s₁, V₁, q_lat, ξ]; ring
    have hR22_eq : R₂₂ = αPrWit v ξ * (c₂ ^ 2 - s₂ ^ 2) := by
      dsimp only [R₂₂, R_eval, E₄, E₂, q, dv_vec, ι_tan]
      rw [hR22]
      have h1 := hR_pair V₂ V₂
      dsimp only [V₂, q_lat, ξ] at h1
      rw [h1]; dsimp only [c₂, s₂, V₂, q_lat, ξ]; ring
    have hR12_eq : R₁₂ = αPrWit v ξ * (c₁ * c₂ - s₁ * s₂) := by
      dsimp only [R₁₂, R_eval, E₄, E₁, E₂, q, dv_vec, ι_tan]
      rw [hR12]
      have h1 := hR_pair V₁ V₂
      dsimp only [V₁, V₂, q_lat, ξ] at h1
      exact h1
    refine ⟨?_, fun _ => ?_⟩
    · rw [hR11_eq, hR22_eq, ← hs1_c2, hc1_s2]; ring
    · have hpsi_eq : psi_tf = ⟨-(1 / 2 : ℝ) * (R₁₁ - R₂₂), -R₁₂⟩ := by
        dsimp only [psi_tf]
        apply Complex.ext <;> simp
      rw [hpsi_eq, Complex.norm_def, Complex.normSq_mk]
      have hsq_eq : (-(1 / 2 : ℝ) * (R₁₁ - R₂₂)) * (-(1 / 2 : ℝ) * (R₁₁ - R₂₂)) + (-R₁₂) * (-R₁₂) =
          (αPrWit v ξ) ^ 2 := by
        rw [hR11_eq, hR22_eq, hR12_eq]
        have hcs : c₁ * c₂ - s₁ * s₂ = 2 * (c₁ * c₂) := by linarith [ho12]
        rw [hcs, ← hs1_c2, hc1_s2]
        calc -(1 / 2 : ℝ) * (αPrWit v ξ * (s₂ ^ 2 - s₁ ^ 2) - αPrWit v ξ * (s₁ ^ 2 - s₂ ^ 2)) *
              (-(1 / 2 : ℝ) * (αPrWit v ξ * (s₂ ^ 2 - s₁ ^ 2) - αPrWit v ξ * (s₁ ^ 2 - s₂ ^ 2))) +
            -(αPrWit v ξ * (2 * (c₁ * c₂))) * -(αPrWit v ξ * (2 * (c₁ * c₂)))
            = (αPrWit v ξ) ^ 2 * ((s₂ ^ 2 - s₁ ^ 2) ^ 2 + 4 * c₁ ^ 2 * c₂ ^ 2) := by ring
          _ = (αPrWit v ξ) ^ 2 * ((c₁ ^ 2 - s₁ ^ 2) ^ 2 + 4 * c₁ ^ 2 * s₁ ^ 2) := by
              rw [← hc1_s2, ← hs1_c2]
          _ = (αPrWit v ξ) ^ 2 * (c₁ ^ 2 + s₁ ^ 2) ^ 2 := by ring
          _ = (αPrWit v ξ) ^ 2 := by rw [ho1]; ring
      rw [hsq_eq, Real.sqrt_sq_eq_abs]
  · have hξ0 : ξ 0 = 0 ∧ ξ 1 = 0 ∧ (ξ 2) ^ 2 = 1 := by
      have h1 : 1 ≤ |ξ 2| := not_lt.mp hlt
      have hge1 : 1 ≤ (ξ 2) ^ 2 := by nlinarith only [h1, sq_abs (ξ 2)]
      refine ⟨by nlinarith only [hξ_sq, hge1, sq_nonneg (ξ 0), sq_nonneg (ξ 1)],
              by nlinarith only [hξ_sq, hge1, sq_nonneg (ξ 0), sq_nonneg (ξ 1)],
              by nlinarith only [hξ_sq, hge1, sq_nonneg (ξ 0), sq_nonneg (ξ 1)]⟩
    have hV_zero : ∀ w : TangentSpace I₂ ϑ,
        (dIotaS2Wit ϑ w) 2 = 0 ∧ wCrossFunctional ξ (dIotaS2Wit ϑ w) = 0 := by
      intro w
      have hp := inner_iotaS2Wit_dIotaS2Wit_self ϑ w
      rw [PiLp.inner_apply, Fin.sum_univ_three] at hp
      change (dIotaS2Wit ϑ w) 0 * ξ 0 + (dIotaS2Wit ϑ w) 1 * ξ 1 +
        (dIotaS2Wit ϑ w) 2 * ξ 2 = 0 at hp
      rw [hξ0.1, hξ0.2.1, mul_zero, mul_zero, zero_add, zero_add] at hp
      have hξ2_ne : ξ 2 ≠ 0 := fun h0 => by
        have hsq2 := hξ0.2.2; rw [h0] at hsq2; norm_num at hsq2
      refine ⟨(mul_eq_zero.mp hp).resolve_right hξ2_ne, ?_⟩
      rw [wCrossFunctional_apply, hξ0.1, hξ0.2.1]; ring
    have h11_0 : R₁₁ = 0 := by
      dsimp only [R₁₁, R_eval, E₄, E₁, q, dv_vec, ι_tan]
      rw [hR11, (hV_zero b₁).1, (hV_zero b₁).2]; ring
    have h22_0 : R₂₂ = 0 := by
      dsimp only [R₂₂, R_eval, E₄, E₂, q, dv_vec, ι_tan]
      rw [hR22, (hV_zero b₂).1, (hV_zero b₂).2]; ring
    exact ⟨by rw [h11_0, h22_0, add_zero], fun h => False.elim (hlt h)⟩

/-- `O(2)` frame invariance of `R₁₁ + R₂₂ = 0` (everywhere on `(eChartS2Wit i).source`) and
`‖psi_tf‖ = |αPrWit v (iotaS2Wit ϑ)|` (away from the poles `|(iotaS2Wit ϑ) 2| < 1`). -/
theorem trace_and_psi_tf_ΦWit (i : Fin 2)
    {u v : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (hv : v ∈ Set.Ioo (-δ0Wit) 0)
    {ϑ : S2Wit} (hϑ : ϑ ∈ (eChartS2Wit i).source) :
    let q := ΦWit u v ϑ
    let dv_vec := curveVelocity (I := I₄) (fun s => ΦWit u s ϑ) v
    let ι_tan := mfderiv I₂ I₄ (fun z => ΦWit u v z) ϑ
    let E₄ := (ΩSqCollarWit u v ϑ)⁻¹ • dv_vec
    let gs := gramSchmidtScreenBasis2 (γScreenWit u v) (eChartS2Wit i) ϑ
    let E₁ := ι_tan gs.1
    let E₂ := ι_tan gs.2
    let R_eval := (loweredRiemann gWit.toPseudoRiemannianMetric
      cLCWit hreg_cLCWit htorsion_cLCWit q).eval
    let R₁₁ : ℝ := R_eval E₄ E₁ E₄ E₁
    let R₂₂ : ℝ := R_eval E₄ E₂ E₄ E₂
    let R₁₂ : ℝ := R_eval E₄ E₁ E₄ E₂
    let psi_tf : ℂ := ((-(1 / 2 : ℝ) * (R₁₁ - R₂₂) : ℝ) : ℂ) - Complex.I * (R₁₂ : ℂ)
    R₁₁ + R₂₂ = 0 ∧
      (|(iotaS2Wit ϑ) 2| < 1 → ‖psi_tf‖ = |αPrWit v (iotaS2Wit ϑ)|) := by
  obtain ⟨hγ11, hγ22, hγ12⟩ := gramSchmidtScreenBasis2_orthonormal i hu hv hϑ
  exact trace_and_psi_tf_of_orthonormal hu hv ϑ hγ11 hγ22 hγ12

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
