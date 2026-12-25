module

public import TruthMines.SmoothExtremalKerrUniqueness.WeylGlobalChartAndCorner4

/-!
# Boundary/Corner/Axis Boundedness, Outer Decay, & Global Exhaustion Uniqueness of Ernst Potentials

Establishes uniform local boundedness of the Mazur deviation across `S₀.Q ∪ S₀.horizonSection3`
(including `Γ_plus`, `Γ_minus`, regular horizon points, and both `κ = 0` horizon–axis pole corners),
proves uniform `r → ∞` decay `σ → 0`, and executes the global exhaustion maximum principle via
`local_circular_max_constancy4` to identify `(X, G_tw.u₃) = (ekErnstX ∘ (ρ, z_Weyl), ekErnstU ∘ (ρ, z_Weyl))`
everywhere on `S₀.Q \ Axis₃`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Matrix Set
open scoped BigOperators ContDiff Topology

namespace TruthMines.SmoothExtremalKerrUniqueness

open TruthMines.DegenerateErgoregionKillingExtension
open RotatingDegenerateVacuumExterior4
open TruthMines.Core.Geometry.Lorentzian.Ernst

private lemma zero_add_one_le_coe_top' : (0 : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
private lemma one_le_coe_top' : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
private lemma two_le_coe_top' : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp

/-! ### 4. Rescaled `(W, z)` & Horizon `(σ_3, W_til₃, Z_til₃)` Profiles and Local Boundedness Across `Q ∪ ∂Q` -/

/-- `(W, z)`-variables isotropic Weyl radius `r_W(W, z) = √(W + z²)` (`= ekWeylR0 √W z` for `0 ≤ W`). -/
def ekWeylRW (W z : ℝ) : ℝ :=
  Real.sqrt (W + z ^ 2)

/-- `(W, z)`-variables Boyer–Lindquist denominator `Σ_2(M; W, z) = r_W² (M + r_W)² + M² z²`. -/
def ekSig2W (M W z : ℝ) : ℝ :=
  let r := ekWeylRW W z
  r ^ 2 * (M + r) ^ 2 + M ^ 2 * z ^ 2

/-- Smooth off-origin axial-norm factor `F_X(M; W, z)` satisfying `ekErnstX M √W z = W * F_X(M; W, z)`. -/
def ekXFactorW (M W z : ℝ) : ℝ :=
  let r := ekWeylRW W z
  (((M + r) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * W) / ekSig2W M W z

/-- Smooth off-origin twist potential `U_W(M, a_W; W, z)` agreeing with `ekErnstU M a_W √W z` for `0 ≤ W`, `0 < W + z²`. -/
def ekUW (M a_W W z : ℝ) : ℝ :=
  let r := ekWeylRW W z
  2 * M * a_W * z * (3 * W + 2 * z ^ 2) / r ^ 3 +
    2 * M ^ 3 * a_W * z * W ^ 2 / (r ^ 3 * ekSig2W M W z)

lemma ekWeylRW_pos {W z : ℝ} (h : 0 < W + z ^ 2) : 0 < ekWeylRW W z :=
  Real.sqrt_pos.mpr h

lemma ekSig2W_pos {M W z : ℝ} (hM : 0 < M) (h : 0 < W + z ^ 2) : 0 < ekSig2W M W z := by
  unfold ekSig2W
  have hr : 0 < ekWeylRW W z := ekWeylRW_pos h
  have h1 : 0 < (ekWeylRW W z) ^ 2 * (M + ekWeylRW W z) ^ 2 := by positivity
  have h2 : 0 ≤ M ^ 2 * z ^ 2 := by positivity
  linarith

lemma ekWeylR0_sqrt_eq_ekWeylRW {W : ℝ} (hW : 0 ≤ W) (z : ℝ) :
    ekWeylR0 (Real.sqrt W) z = ekWeylRW W z := by
  unfold ekWeylR0 ekWeylRW; rw [Real.sq_sqrt hW]

lemma ekErnstX_sqrt_eq_mul_ekXFactorW (M : ℝ) {W : ℝ} (hW : 0 ≤ W) (z : ℝ) :
    ekErnstX M (Real.sqrt W) z = W * ekXFactorW M W z := by
  unfold ekErnstX ekXFactorW ekSig2W ekPolarSig2
  rw [ekWeylR0_sqrt_eq_ekWeylRW hW z, Real.sq_sqrt hW, mul_div_assoc]

lemma ekErnstU_sqrt_eq_ekUW (M a_W : ℝ) {W : ℝ} (hW : 0 ≤ W) {z : ℝ} (h : 0 < W + z ^ 2) :
    ekErnstU M a_W (Real.sqrt W) z = ekUW M a_W W z := by
  unfold ekErnstU ekUW ekSig2W ekPolarSig2
  dsimp only []
  rw [ekWeylR0_sqrt_eq_ekWeylRW hW z]
  have hr2 : (ekWeylRW W z) ^ 2 = W + z ^ 2 := Real.sq_sqrt (le_of_lt h)
  have hW4 : (Real.sqrt W) ^ 4 = W ^ 2 := by
    calc (Real.sqrt W) ^ 4 = ((Real.sqrt W) ^ 2) ^ 2 := by ring
      _ = W ^ 2 := by rw [Real.sq_sqrt hW]
  have h3r : 3 * (ekWeylRW W z) ^ 2 - z ^ 2 = 3 * W + 2 * z ^ 2 := by linarith
  rw [h3r, hW4]

lemma contDiffOn_ekXFactorW {M : ℝ} (hM : 0 < M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ekXFactorW M p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 + p.2 ^ 2} := by
  let U := {p : ℝ × ℝ | 0 < p.1 + p.2 ^ 2}
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ekWeylRW p.1 p.2) U := fun p hp =>
    ((Real.contDiffAt_sqrt (ne_of_gt hp)).comp p
      (contDiff_fst.add (contDiff_snd.pow 2)).contDiffAt).contDiffWithinAt
  have hnum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (((M + ekWeylRW p.1 p.2) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * p.1)) U :=
    ((((contDiffOn_const.add hr).pow 2).add contDiffOn_const).pow 2).sub
      (contDiffOn_const.mul contDiff_fst.contDiffOn)
  have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ekSig2W M p.1 p.2) U :=
    ((hr.pow 2).mul ((contDiffOn_const.add hr).pow 2)).add
      (contDiffOn_const.mul (contDiff_snd.pow 2).contDiffOn)
  exact hnum.div hden fun p hp => ne_of_gt (ekSig2W_pos hM hp)

lemma contDiffOn_ekUW {M : ℝ} (hM : 0 < M) (a_W : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ekUW M a_W p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 + p.2 ^ 2} := by
  let U := {p : ℝ × ℝ | 0 < p.1 + p.2 ^ 2}
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ekWeylRW p.1 p.2) U := fun p hp =>
    ((Real.contDiffAt_sqrt (ne_of_gt hp)).comp p
      (contDiff_fst.add (contDiff_snd.pow 2)).contDiffAt).contDiffWithinAt
  have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ekSig2W M p.1 p.2) U :=
    ((hr.pow 2).mul ((contDiffOn_const.add hr).pow 2)).add
      (contDiffOn_const.mul (contDiff_snd.pow 2).contDiffOn)
  have hr3_ne : ∀ p ∈ U, (ekWeylRW p.1 p.2) ^ 3 ≠ 0 :=
    fun p hp => pow_ne_zero 3 (ne_of_gt (ekWeylRW_pos hp))
  have ht1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 2 * M * a_W * p.2 * (3 * p.1 + 2 * p.2 ^ 2) / (ekWeylRW p.1 p.2) ^ 3) U :=
    ((contDiffOn_const.mul contDiff_snd.contDiffOn).mul
      ((contDiffOn_const.mul contDiff_fst.contDiffOn).add
        (contDiffOn_const.mul (contDiff_snd.pow 2).contDiffOn))).div (hr.pow 3) hr3_ne
  have ht2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 2 * M ^ 3 * a_W * p.2 * p.1 ^ 2 /
        ((ekWeylRW p.1 p.2) ^ 3 * ekSig2W M p.1 p.2)) U :=
    ((contDiffOn_const.mul contDiff_snd.contDiffOn).mul (contDiff_fst.pow 2).contDiffOn).div
      ((hr.pow 3).mul hden) fun p hp => mul_ne_zero (hr3_ne p hp) (ne_of_gt (ekSig2W_pos hM hp))
  exact ht1.add ht2

lemma ekXFactorW_zero_pos {M z : ℝ} (hM : 0 < M) (hz : z ≠ 0) :
    0 < ekXFactorW M 0 z := by
  unfold ekXFactorW
  have hz2 : 0 < (0 : ℝ) + z ^ 2 := by positivity
  have hden : 0 < ekSig2W M 0 z := ekSig2W_pos hM hz2
  have hr : 0 < ekWeylRW 0 z := ekWeylRW_pos hz2
  have hnum : 0 < ((M + ekWeylRW 0 z) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * 0 := by rw [mul_zero, sub_zero]; positivity
  exact div_pos hnum hden

lemma ekUW_zero_pos_axis (M a_W : ℝ) {z : ℝ} (hz : 0 < z) :
    ekUW M a_W 0 z = 4 * M * a_W := by
  unfold ekUW ekWeylRW
  dsimp only []
  rw [zero_add, Real.sqrt_sq (le_of_lt hz)]
  have hzne : z ≠ 0 := ne_of_gt hz
  have h0 : 2 * M ^ 3 * a_W * z * (0 : ℝ) ^ 2 /
      (z ^ 3 * ekSig2W M 0 z) = 0 := by simp
  rw [h0, add_zero]
  field_simp [hzne]; ring

lemma ekUW_zero_neg_axis (M a_W : ℝ) {z : ℝ} (hz : z < 0) :
    ekUW M a_W 0 z = -(4 * M * a_W) := by
  unfold ekUW ekWeylRW
  dsimp only []
  have hsq : (0 : ℝ) + z ^ 2 = (-z) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith)]
  have hzne : z ≠ 0 := ne_of_lt hz
  have hnzne : -z ≠ 0 := neg_ne_zero.mpr hzne
  have h0 : 2 * M ^ 3 * a_W * z * (0 : ℝ) ^ 2 /
      ((-z) ^ 3 * ekSig2W M 0 z) = 0 := by simp
  rw [h0, add_zero]
  field_simp [hzne, hnzne]; ring

/-- Horizon-collar rescaled denominator `Σ̃_hor(M; s, Wt, Zt) = r̃² (M + s r̃)² + M² Zt²` (`r̃ = √(Wt + Zt²)`). -/
def ekHorDen (M s Wt Zt : ℝ) : ℝ :=
  let r := ekWeylRW Wt Zt
  r ^ 2 * (M + s * r) ^ 2 + M ^ 2 * Zt ^ 2

/-- Horizon-collar rescaled axial-norm factor `F_hor(M; s, Wt, Zt)` satisfying
`ekErnstX M √(s² Wt) (s Zt) = Wt * F_hor(M; s, Wt, Zt)` for `0 < s`, `0 ≤ Wt`. -/
def ekHorXFactor (M s Wt Zt : ℝ) : ℝ :=
  let r := ekWeylRW Wt Zt
  (((M + s * r) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * s ^ 2 * Wt) / ekHorDen M s Wt Zt

/-- Horizon-collar rescaled twist potential `U_hor(M, a_W; s, Wt, Zt)` agreeing with
`ekErnstU M a_W √(s² Wt) (s Zt)` for `0 < s`, `0 ≤ Wt`, `0 < Wt + Zt²`. -/
def ekHorU (M a_W s Wt Zt : ℝ) : ℝ :=
  let r := ekWeylRW Wt Zt
  2 * M * a_W * Zt * (3 * Wt + 2 * Zt ^ 2) / r ^ 3 +
    2 * M ^ 3 * a_W * Zt * Wt ^ 2 / (r ^ 3 * ekHorDen M s Wt Zt)

/-- Smoothness domain `{(s, Wt, Zt) ∈ ℝ × ℝ × ℝ | 0 < Wt + Zt² ∧ 0 < M + s √(Wt + Zt²)}`. -/
def ekHorDom (M : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ | 0 < p.2.1 + p.2.2 ^ 2 ∧ 0 < M + p.1 * ekWeylRW p.2.1 p.2.2}

lemma isOpen_ekHorDom (M : ℝ) : IsOpen (ekHorDom M) := by
  have hc1 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1 + p.2.2 ^ 2) :=
    (continuous_fst.comp continuous_snd).add ((continuous_snd.comp continuous_snd).pow 2)
  have hc2 : Continuous (fun p : ℝ × ℝ × ℝ => M + p.1 * ekWeylRW p.2.1 p.2.2) :=
    continuous_const.add (continuous_fst.mul (Real.continuous_sqrt.comp hc1))
  exact (isOpen_Ioi.preimage hc1).inter (isOpen_Ioi.preimage hc2)

lemma ekHorDen_pos {M : ℝ} (hM : 0 < M) {p : ℝ × ℝ × ℝ} (hp : p ∈ ekHorDom M) :
    0 < ekHorDen M p.1 p.2.1 p.2.2 := by
  unfold ekHorDen
  have hr : 0 < ekWeylRW p.2.1 p.2.2 := ekWeylRW_pos hp.1
  have hm : 0 < M + p.1 * ekWeylRW p.2.1 p.2.2 := hp.2
  have h1 : 0 < (ekWeylRW p.2.1 p.2.2) ^ 2 * (M + p.1 * ekWeylRW p.2.1 p.2.2) ^ 2 := by positivity
  have h2 : 0 ≤ M ^ 2 * p.2.2 ^ 2 := by positivity
  linarith

lemma contDiffOn_ekHorXFactor {M : ℝ} (hM : 0 < M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => ekHorXFactor M p.1 p.2.1 p.2.2) (ekHorDom M) := by
  have hc_sum : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => p.2.1 + p.2.2 ^ 2) :=
    (contDiff_fst.comp contDiff_snd).add ((contDiff_snd.comp contDiff_snd).pow 2)
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => ekWeylRW p.2.1 p.2.2) (ekHorDom M) :=
    fun p hp => ((Real.contDiffAt_sqrt (ne_of_gt hp.1)).comp p hc_sum.contDiffAt).contDiffWithinAt
  have hsr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => M + p.1 * ekWeylRW p.2.1 p.2.2)
      (ekHorDom M) := contDiffOn_const.add (contDiff_fst.contDiffOn.mul hr)
  have hnum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ × ℝ =>
        (((M + p.1 * ekWeylRW p.2.1 p.2.2) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * p.1 ^ 2 * p.2.1))
      (ekHorDom M) :=
    (((hsr.pow 2).add contDiffOn_const).pow 2).sub
      ((contDiffOn_const.mul (contDiff_fst.pow 2).contDiffOn).mul
        (contDiff_fst.comp contDiff_snd).contDiffOn)
  have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => ekHorDen M p.1 p.2.1 p.2.2)
      (ekHorDom M) :=
    ((hr.pow 2).mul (hsr.pow 2)).add
      (contDiffOn_const.mul ((contDiff_snd.comp contDiff_snd).pow 2).contDiffOn)
  exact hnum.div hden fun p hp => ne_of_gt (ekHorDen_pos hM hp)

lemma contDiffOn_ekHorU {M : ℝ} (hM : 0 < M) (a_W : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => ekHorU M a_W p.1 p.2.1 p.2.2) (ekHorDom M) := by
  have hc_sum : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => p.2.1 + p.2.2 ^ 2) :=
    (contDiff_fst.comp contDiff_snd).add ((contDiff_snd.comp contDiff_snd).pow 2)
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => ekWeylRW p.2.1 p.2.2) (ekHorDom M) :=
    fun p hp => ((Real.contDiffAt_sqrt (ne_of_gt hp.1)).comp p hc_sum.contDiffAt).contDiffWithinAt
  have hsr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => M + p.1 * ekWeylRW p.2.1 p.2.2)
      (ekHorDom M) := contDiffOn_const.add (contDiff_fst.contDiffOn.mul hr)
  have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => ekHorDen M p.1 p.2.1 p.2.2)
      (ekHorDom M) :=
    ((hr.pow 2).mul (hsr.pow 2)).add
      (contDiffOn_const.mul ((contDiff_snd.comp contDiff_snd).pow 2).contDiffOn)
  have hr3_ne : ∀ p ∈ ekHorDom M, (ekWeylRW p.2.1 p.2.2) ^ 3 ≠ 0 :=
    fun p hp => pow_ne_zero 3 (ne_of_gt (ekWeylRW_pos hp.1))
  have hc_Wt : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => p.2.1) (ekHorDom M) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hc_Zt : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => p.2.2) (ekHorDom M) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have ht1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ × ℝ =>
        2 * M * a_W * p.2.2 * (3 * p.2.1 + 2 * p.2.2 ^ 2) / (ekWeylRW p.2.1 p.2.2) ^ 3)
      (ekHorDom M) :=
    ((contDiffOn_const.mul hc_Zt).mul
      ((contDiffOn_const.mul hc_Wt).add (contDiffOn_const.mul (hc_Zt.pow 2)))).div
      (hr.pow 3) hr3_ne
  have ht2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ × ℝ =>
        2 * M ^ 3 * a_W * p.2.2 * p.2.1 ^ 2 /
          ((ekWeylRW p.2.1 p.2.2) ^ 3 * ekHorDen M p.1 p.2.1 p.2.2))
      (ekHorDom M) :=
    ((contDiffOn_const.mul hc_Zt).mul (hc_Wt.pow 2)).div ((hr.pow 3).mul hden)
      fun p hp => mul_ne_zero (hr3_ne p hp) (ne_of_gt (ekHorDen_pos hM hp))
  exact ht1.add ht2

lemma ekWeylRW_hor_scale {s Wt Zt : ℝ} (hs : 0 < s) :
    ekWeylRW (s ^ 2 * Wt) (s * Zt) = s * ekWeylRW Wt Zt := by
  unfold ekWeylRW
  have h1 : s ^ 2 * Wt + (s * Zt) ^ 2 = s ^ 2 * (Wt + Zt ^ 2) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq (le_of_lt hs)]

lemma ekErnstX_hor_scale {M s Wt Zt : ℝ} (hM : 0 < M) (hs : 0 < s) (hWt : 0 ≤ Wt)
    (hsum : 0 < Wt + Zt ^ 2) :
    ekErnstX M (Real.sqrt (s ^ 2 * Wt)) (s * Zt) = Wt * ekHorXFactor M s Wt Zt := by
  have hW : 0 ≤ s ^ 2 * Wt := mul_nonneg (sq_nonneg s) hWt
  rw [ekErnstX_sqrt_eq_mul_ekXFactorW M hW (s * Zt)]
  unfold ekXFactorW ekHorXFactor ekSig2W ekHorDen
  dsimp only []
  rw [ekWeylRW_hor_scale hs]
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hp_dom : (s, Wt, Zt) ∈ ekHorDom M :=
    ⟨hsum, by have := ekWeylRW_pos hsum; positivity⟩
  have hden_ne : (ekWeylRW Wt Zt) ^ 2 * (M + s * ekWeylRW Wt Zt) ^ 2 + M ^ 2 * Zt ^ 2 ≠ 0 :=
    ne_of_gt (ekHorDen_pos hM hp_dom)
  have hden_eq : (s * ekWeylRW Wt Zt) ^ 2 * (M + s * ekWeylRW Wt Zt) ^ 2 + M ^ 2 * (s * Zt) ^ 2 =
      s ^ 2 * ((ekWeylRW Wt Zt) ^ 2 * (M + s * ekWeylRW Wt Zt) ^ 2 + M ^ 2 * Zt ^ 2) := by ring
  rw [hden_eq]
  field_simp [hs_ne, hden_ne]

lemma ekErnstU_hor_scale {M a_W s Wt Zt : ℝ} (hM : 0 < M) (hs : 0 < s) (hWt : 0 ≤ Wt)
    (hsum : 0 < Wt + Zt ^ 2) :
    ekErnstU M a_W (Real.sqrt (s ^ 2 * Wt)) (s * Zt) = ekHorU M a_W s Wt Zt := by
  have hW : 0 ≤ s ^ 2 * Wt := mul_nonneg (sq_nonneg s) hWt
  have hs2_sum : 0 < s ^ 2 * Wt + (s * Zt) ^ 2 := by
    have : s ^ 2 * Wt + (s * Zt) ^ 2 = s ^ 2 * (Wt + Zt ^ 2) := by ring
    rw [this]; positivity
  rw [ekErnstU_sqrt_eq_ekUW M a_W hW hs2_sum]
  unfold ekUW ekHorU ekSig2W ekHorDen
  dsimp only []
  rw [ekWeylRW_hor_scale hs]
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have hr_ne : ekWeylRW Wt Zt ≠ 0 := ne_of_gt (ekWeylRW_pos hsum)
  have hp_dom : (s, Wt, Zt) ∈ ekHorDom M :=
    ⟨hsum, by have := ekWeylRW_pos hsum; positivity⟩
  have hden_ne : (ekWeylRW Wt Zt) ^ 2 * (M + s * ekWeylRW Wt Zt) ^ 2 + M ^ 2 * Zt ^ 2 ≠ 0 :=
    ne_of_gt (ekHorDen_pos hM hp_dom)
  have hden_eq : (s * ekWeylRW Wt Zt) ^ 2 * (M + s * ekWeylRW Wt Zt) ^ 2 + M ^ 2 * (s * Zt) ^ 2 =
      s ^ 2 * ((ekWeylRW Wt Zt) ^ 2 * (M + s * ekWeylRW Wt Zt) ^ 2 + M ^ 2 * Zt ^ 2) := by ring
  rw [hden_eq]
  field_simp [hs_ne, hr_ne, hden_ne]

lemma ekHor_on_horizon_vals {M : ℝ} (hM : 0 < M) (a_W y : ℝ) :
    ((0 : ℝ), 4 * (1 - y ^ 2), 2 * y) ∈ ekHorDom M ∧
    ekHorXFactor M 0 (4 * (1 - y ^ 2)) (2 * y) = M ^ 2 / (1 + y ^ 2) ∧
    ekHorU M a_W 0 (4 * (1 - y ^ 2)) (2 * y) = 8 * M * a_W * y / (1 + y ^ 2) := by
  have hsum4 : 4 * (1 - y ^ 2) + (2 * y) ^ 2 = (2 : ℝ) ^ 2 := by ring
  have hr2 : ekWeylRW (4 * (1 - y ^ 2)) (2 * y) = 2 := by
    unfold ekWeylRW; rw [hsum4, Real.sqrt_sq (by norm_num)]
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hy_pos : 0 < 1 + y ^ 2 := by positivity
  have hy_ne : 1 + y ^ 2 ≠ 0 := ne_of_gt hy_pos
  refine ⟨⟨by rw [hsum4]; norm_num, by rw [zero_mul, add_zero]; exact hM⟩, ?_, ?_⟩
  · unfold ekHorXFactor ekHorDen
    dsimp only []
    rw [hr2]
    field_simp [hM_ne, hy_ne]; ring
  · unfold ekHorU ekHorDen
    dsimp only []
    rw [hr2]
    field_simp [hM_ne, hy_ne]; ring

lemma ekHorU_zero_pos_axis (M a_W s : ℝ) {Zt : ℝ} (hZt : 0 < Zt) :
    ekHorU M a_W s 0 Zt = 4 * M * a_W := by
  unfold ekHorU ekWeylRW
  dsimp only []
  rw [zero_add, Real.sqrt_sq (le_of_lt hZt)]
  have hne : Zt ≠ 0 := ne_of_gt hZt
  have h0 : 2 * M ^ 3 * a_W * Zt * (0 : ℝ) ^ 2 /
      (Zt ^ 3 * ekHorDen M s 0 Zt) = 0 := by simp
  rw [h0, add_zero]
  field_simp [hne]; ring

lemma ekHorU_zero_neg_axis (M a_W s : ℝ) {Zt : ℝ} (hZt : Zt < 0) :
    ekHorU M a_W s 0 Zt = -(4 * M * a_W) := by
  unfold ekHorU ekWeylRW
  dsimp only []
  have hsq : (0 : ℝ) + Zt ^ 2 = (-Zt) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith)]
  have hne : Zt ≠ 0 := ne_of_lt hZt
  have hnne : -Zt ≠ 0 := neg_ne_zero.mpr hne
  have h0 : 2 * M ^ 3 * a_W * Zt * (0 : ℝ) ^ 2 /
      ((-Zt) ^ 3 * ekHorDen M s 0 Zt) = 0 := by simp
  rw [h0, add_zero]
  field_simp [hne, hnne]; ring

/-! ### 4b. Transverse `r_{23}²` Axial Norm Bounds, Two-Sided `u₃` Invariance, & Joint Horizon Collar Factorization -/

private lemma quad23_two_sided_bound
    {c₀ m22 m33 m23 m32 : ℝ} (_hc₀ : 0 < c₀)
    (h22_lo : (3 / 4 : ℝ) * c₀ < m22) (h22_hi : m22 < (7 / 4 : ℝ) * c₀)
    (h33_lo : (3 / 4 : ℝ) * c₀ < m33) (h33_hi : m33 < (7 / 4 : ℝ) * c₀)
    (h23_bd : |m23| < (1 / 8 : ℝ) * c₀) (h32_bd : |m32| < (1 / 8 : ℝ) * c₀)
    (z2 z3 : ℝ) :
    (c₀ / 2) * (z2 ^ 2 + z3 ^ 2) ≤ z3 ^ 2 * m22 - z2 * z3 * (m23 + m32) + z2 ^ 2 * m33 ∧
    z3 ^ 2 * m22 - z2 * z3 * (m23 + m32) + z2 ^ 2 * m33 ≤ 4 * (c₀ / 2) * (z2 ^ 2 + z3 ^ 2) := by
  have h1 : |z2 * z3| ≤ (z2 ^ 2 + z3 ^ 2) / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z2 + z3), sq_nonneg (z2 - z3)]
  have h2 : |m23 + m32| ≤ (1 / 4 : ℝ) * c₀ := by
    calc |m23 + m32| ≤ |m23| + |m32| := abs_add_le _ _
      _ ≤ (1 / 8 : ℝ) * c₀ + (1 / 8 : ℝ) * c₀ := by linarith
      _ = (1 / 4 : ℝ) * c₀ := by ring
  have hcross_abs : |z2 * z3 * (m23 + m32)| ≤ (1 / 8 : ℝ) * c₀ * (z2 ^ 2 + z3 ^ 2) := by
    rw [abs_mul]
    calc |z2 * z3| * |m23 + m32|
        ≤ ((z2 ^ 2 + z3 ^ 2) / 2) * ((1 / 4 : ℝ) * c₀) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (1 / 8 : ℝ) * c₀ * (z2 ^ 2 + z3 ^ 2) := by ring
  have hcross := abs_le.mp hcross_abs
  constructor
  · nlinarith [sq_nonneg z2, sq_nonneg z3, h22_lo, h33_lo, hcross.2]
  · nlinarith [sq_nonneg z2, sq_nonneg z3, h22_hi, h33_hi, hcross.1]

/-- In any `StationaryRot23BochnerChart4 S A E_col q₀`, `killingNorm4 E_col.Z_ext S₀.g` satisfies
uniform two-sided `((z 2)² + (z 3)²)` bounds on a shrunk box `rot23Box4 δ_X` (`0 < δ_X ≤ C.δ`). -/
lemma rot23_axial_norm_quadratic_bounds4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {q₀ : Vec3} (C : StationaryRot23BochnerChart4 S A E_col q₀) :
    ∃ (δ_X c_X : ℝ),
      0 < δ_X ∧ δ_X ≤ C.δ ∧ 0 < c_X ∧
      ∀ z ∈ rot23Box4 δ_X,
        c_X * ((z 2) ^ 2 + (z 3) ^ 2) ≤
          killingNorm4 E_col.Z_ext S.toExterior.g (spacetimePoint4 0 (spatialProj4 (C.Φ_chart z))) ∧
        killingNorm4 E_col.Z_ext S.toExterior.g (spacetimePoint4 0 (spatialProj4 (C.Φ_chart z))) ≤
          4 * c_X * ((z 2) ^ 2 + (z 3) ^ 2) := by
  let S₀ := S.toExterior
  let Uext := stationaryCylinder4 E_col.W_ext
  have hUext_open : IsOpen Uext := isOpen_stationaryCylinder4 E_col.W_ext_open
  have hUext_sub_Ω : Uext ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono E_col.W_ext_sub_Ω₃
  have hg_ext : IsSmoothLorentzianMetric4 S₀.g Uext :=
    ⟨hUext_open, fun a b => (S₀.vacuum.smooth a b).mono hUext_sub_Ω,
     fun x hx => S₀.vacuum.lorentzian x (hUext_sub_Ω hx)⟩
  let h : Sym2Field4 := pullbackSym2_4 C.Φ_chart S₀.g
  have hh_lor : IsSmoothLorentzianMetric4 h (rot23Box4 C.δ) :=
    isSmoothLorentzianMetric4_pullback_on (isOpen_rot23Box4 C.δ) hg_ext
      C.Φ_chart_smooth C.Φ_chart_maps C.jac_unit
  have hh_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 C.δ, pullbackSym2_4 (rot23Map4 θ) h z = h z := by
    intro θ z hz
    have hrot_C : rot23Map4 θ z ∈ rot23Box4 C.δ := rot23Map4_mem_rot23Box4 θ hz
    have hpb_Φext : ∀ x ∈ Uext, pullbackSym2_4 (E_col.Φ_ext θ) S₀.g x = S₀.g x :=
      (spatial_flow_pullbackMetric3_and_jac_bound S₀ E_col.W_ext_open E_col.W_ext_sub_Ω₃
        E_col.periodic_flow.toIsPeriodicKillingFlow4).2.2.2.2.1 θ
    have hd_rot : DifferentiableAt ℝ (rot23Map4 θ) z :=
      ((contDiff_rot23Map4 θ).contDiffAt.of_le one_le_coe_top').differentiableAt one_ne_zero
    have hd_Φ_rot : DifferentiableAt ℝ C.Φ_chart (rot23Map4 θ z) :=
      ((C.Φ_chart_smooth.contDiffAt ((isOpen_rot23Box4 C.δ).mem_nhds hrot_C)).of_le
        one_le_coe_top').differentiableAt one_ne_zero
    have hd_Φ_z : DifferentiableAt ℝ C.Φ_chart z :=
      ((C.Φ_chart_smooth.contDiffAt ((isOpen_rot23Box4 C.δ).mem_nhds hz)).of_le
        one_le_coe_top').differentiableAt one_ne_zero
    have hd_ext : DifferentiableAt ℝ (E_col.Φ_ext θ) (C.Φ_chart z) := by
      have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (E_col.Φ_ext θ) Uext :=
        (contDiffOn_pi.mpr fun μ => E_col.periodic_flow.flow_smooth μ).comp
          (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨trivial, hx⟩
      exact ((hcd.contDiffAt (hUext_open.mem_nhds (C.Φ_chart_maps hz))).of_le
        one_le_coe_top').differentiableAt one_ne_zero
    have hev_eq : (C.Φ_chart ∘ rot23Map4 θ) =ᶠ[nhds z] (E_col.Φ_ext θ ∘ C.Φ_chart) := by
      filter_upwards [(isOpen_rot23Box4 C.δ).mem_nhds hz] with w hw
      exact C.equivariant_rot23 θ w hw
    have hJ_chain : jacobianMat4 C.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z =
        jacobianMat4 (E_col.Φ_ext θ) (C.Φ_chart z) * jacobianMat4 C.Φ_chart z :=
      (jacobianMat4_comp hd_Φ_rot hd_rot).symm.trans
        ((Matrix.ext fun μ b => pderiv4_eq_of_eventuallyEq (hev_eq.fun_comp (fun x => x μ)) b).trans
          (jacobianMat4_comp hd_ext hd_Φ_z))
    change (jacobianMat4 (rot23Map4 θ) z).transpose *
        ((jacobianMat4 C.Φ_chart (rot23Map4 θ z)).transpose *
          S₀.g (C.Φ_chart (rot23Map4 θ z)) *
          jacobianMat4 C.Φ_chart (rot23Map4 θ z)) *
        jacobianMat4 (rot23Map4 θ) z =
      (jacobianMat4 C.Φ_chart z).transpose * S₀.g (C.Φ_chart z) * jacobianMat4 C.Φ_chart z
    calc (jacobianMat4 (rot23Map4 θ) z).transpose *
          ((jacobianMat4 C.Φ_chart (rot23Map4 θ z)).transpose *
            S₀.g (C.Φ_chart (rot23Map4 θ z)) *
            jacobianMat4 C.Φ_chart (rot23Map4 θ z)) *
          jacobianMat4 (rot23Map4 θ) z
        = (jacobianMat4 C.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z).transpose *
            S₀.g (E_col.Φ_ext θ (C.Φ_chart z)) *
            (jacobianMat4 C.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z) := by
          rw [C.equivariant_rot23 θ z hz, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (jacobianMat4 C.Φ_chart z).transpose *
            ((jacobianMat4 (E_col.Φ_ext θ) (C.Φ_chart z)).transpose *
              S₀.g (E_col.Φ_ext θ (C.Φ_chart z)) *
              jacobianMat4 (E_col.Φ_ext θ) (C.Φ_chart z)) *
            jacobianMat4 C.Φ_chart z := by
          rw [hJ_chain, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (jacobianMat4 C.Φ_chart z).transpose * S₀.g (C.Φ_chart z) * jacobianMat4 C.Φ_chart z := by
          rw [show (jacobianMat4 (E_col.Φ_ext θ) (C.Φ_chart z)).transpose *
                S₀.g (E_col.Φ_ext θ (C.Φ_chart z)) *
                jacobianMat4 (E_col.Φ_ext θ) (C.Φ_chart z) =
              pullbackSym2_4 (E_col.Φ_ext θ) S₀.g (C.Φ_chart z) from rfl,
              hpb_Φext _ (C.Φ_chart_maps hz)]
  obtain ⟨_, _, _, _, _, _, _, _, h23_0, h32_0, h33_eq_22, h22_pos⟩ :=
    rot23_metric_at_zero_props4 C.δ_pos hh_lor hh_rot
  let c₀ : ℝ := h 0 2 2
  have hc₀_pos : 0 < c₀ := h22_pos
  have hB_nhds : rot23Box4 C.δ ∈ nhds (0 : Vec4) :=
    (isOpen_rot23Box4 C.δ).mem_nhds (zero_mem_rot23Box4 C.δ_pos)
  have hca22 : ContinuousAt (fun z => h z 2 2) 0 :=
    (hh_lor.smooth 2 2).continuousOn.continuousAt hB_nhds
  have hca33 : ContinuousAt (fun z => h z 3 3) 0 :=
    (hh_lor.smooth 3 3).continuousOn.continuousAt hB_nhds
  have hca23 : ContinuousAt (fun z => |h z 2 3|) 0 :=
    (hh_lor.smooth 2 3).continuousOn.abs.continuousAt hB_nhds
  have hca32 : ContinuousAt (fun z => |h z 3 2|) 0 :=
    (hh_lor.smooth 3 2).continuousOn.abs.continuousAt hB_nhds
  have hev_good : ∀ᶠ z in nhds (0 : Vec4),
      z ∈ rot23Box4 C.δ ∧
      (3 / 4 : ℝ) * c₀ < h z 2 2 ∧ h z 2 2 < (7 / 4 : ℝ) * c₀ ∧
      (3 / 4 : ℝ) * c₀ < h z 3 3 ∧ h z 3 3 < (7 / 4 : ℝ) * c₀ ∧
      |h z 2 3| < (1 / 8 : ℝ) * c₀ ∧ |h z 3 2| < (1 / 8 : ℝ) * c₀ := by
    filter_upwards [hB_nhds,
      hca22.eventually (lt_mem_nhds (by dsimp [c₀]; linarith : (3 / 4 : ℝ) * c₀ < h 0 2 2)),
      hca22.eventually (gt_mem_nhds (by dsimp [c₀]; linarith : h 0 2 2 < (7 / 4 : ℝ) * c₀)),
      hca33.eventually (lt_mem_nhds (by rw [h33_eq_22]; dsimp [c₀]; linarith : (3 / 4 : ℝ) * c₀ < h 0 3 3)),
      hca33.eventually (gt_mem_nhds (by rw [h33_eq_22]; dsimp [c₀]; linarith : h 0 3 3 < (7 / 4 : ℝ) * c₀)),
      hca23.eventually (gt_mem_nhds (by rw [h23_0, abs_zero]; positivity : |h 0 2 3| < (1 / 8 : ℝ) * c₀)),
      hca32.eventually (gt_mem_nhds (by rw [h32_0, abs_zero]; positivity : |h 0 3 2| < (1 / 8 : ℝ) * c₀))]
      with z h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨r_g, hr_g_pos, hr_g_sub⟩ := Metric.mem_nhds_iff.mp hev_good
  let δ_X : ℝ := min C.δ (r_g / 2)
  have hδX_pos : 0 < δ_X := lt_min C.δ_pos (half_pos hr_g_pos)
  have hδX_le : δ_X ≤ C.δ := min_le_left _ _
  refine ⟨δ_X, c₀ / 2, hδX_pos, hδX_le, half_pos hc₀_pos, fun z hz => ?_⟩
  have hdist : dist z 0 < r_g := by
    rw [dist_pi_lt_iff hr_g_pos]
    intro μ; fin_cases μ
    · simpa using lt_of_lt_of_le hz.1 ((min_le_right _ _).trans (le_of_lt (half_lt_self hr_g_pos)))
    · simpa using lt_of_lt_of_le hz.2.1 ((min_le_right _ _).trans (le_of_lt (half_lt_self hr_g_pos)))
    · have hsq : |z 2| ^ 2 < δ_X ^ 2 := by rw [sq_abs]; linarith [hz.2.2, sq_nonneg (z 3)]
      have hlt : |z 2| < δ_X := lt_of_pow_lt_pow_left₀ 2 (le_of_lt hδX_pos) hsq
      simpa using lt_of_lt_of_le hlt ((min_le_right _ _).trans (le_of_lt (half_lt_self hr_g_pos)))
    · have hsq : |z 3| ^ 2 < δ_X ^ 2 := by rw [sq_abs]; linarith [hz.2.2, sq_nonneg (z 2)]
      have hlt : |z 3| < δ_X := lt_of_pow_lt_pow_left₀ 2 (le_of_lt hδX_pos) hsq
      simpa using lt_of_lt_of_le hlt ((min_le_right _ _).trans (le_of_lt (half_lt_self hr_g_pos)))
  obtain ⟨hz_C, h22_lo, h22_hi, h33_lo, h33_hi, h23_bd, h32_bd⟩ := hr_g_sub hdist
  have hx_ext : C.Φ_chart z ∈ Uext := C.Φ_chart_maps hz_C
  have hx0_ext : spacetimePoint4 0 (spatialProj4 (C.Φ_chart z)) ∈ Uext := hx_ext
  have hst : C.Φ_chart z =
      stationaryFlow4 ((C.Φ_chart z) 0) (spacetimePoint4 0 (spatialProj4 (C.Φ_chart z))) := by
    ext μ; cases μ using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
  have hZ_stat : E_col.Z_ext (C.Φ_chart z) =
      E_col.Z_ext (spacetimePoint4 0 (spatialProj4 (C.Φ_chart z))) := by
    ext μ
    rw [← E_col.periodic_flow.flow_generator _ hx_ext μ,
        ← E_col.periodic_flow.flow_generator _ hx0_ext μ]
    have hfl : (fun θ : ℝ => E_col.Φ_ext θ (C.Φ_chart z) μ) =
        fun θ : ℝ => E_col.Φ_ext θ (spacetimePoint4 0 (spatialProj4 (C.Φ_chart z))) μ +
          (((C.Φ_chart z) 0) • basisVec4 0 : Vec4) μ := by
      ext θ; conv_lhs => rw [hst]
      rw [E_col.periodic_flow.flow_stationary θ ((C.Φ_chart z) 0) _ hx0_ext,
          stationaryFlow4_eq_add_smul]; rfl
    rw [hfl, deriv_add_const]
  have hg_stat : S₀.g (C.Φ_chart z) =
      S₀.g (spacetimePoint4 0 (spatialProj4 (C.Φ_chart z))) := by
    conv_lhs => rw [hst]
    exact S₀.g_stationaryFlow4_eq ((C.Φ_chart z) 0) (hUext_sub_Ω hx0_ext)
  have hrv0 : rot23Vec4 z 0 = 0 := rfl
  have hrv1 : rot23Vec4 z 1 = 0 := rfl
  have hrv2 : rot23Vec4 z 2 = -z 3 := rfl
  have hrv3 : rot23Vec4 z 3 = z 2 := rfl
  have hkn_eq :
      killingNorm4 E_col.Z_ext S₀.g (spacetimePoint4 0 (spatialProj4 (C.Φ_chart z))) =
        (z 3) ^ 2 * h z 2 2 - z 2 * z 3 * (h z 2 3 + h z 3 2) + (z 2) ^ 2 * h z 3 3 := by
    have hpb := bilinForm4_pullback_mulVec_eq C.Φ_chart S₀.g z (rot23Vec4 z) (rot23Vec4 z)
    rw [C.push_rot23 z hz_C] at hpb
    unfold killingNorm4 quadForm4
    rw [← hZ_stat, ← hg_stat, ← hpb]
    change bilinForm4 (h z) (rot23Vec4 z) (rot23Vec4 z) = _
    unfold bilinForm4
    simp only [Fin.sum_univ_four, hrv0, hrv1, hrv2, hrv3]
    ring
  rw [hkn_eq]
  exact quad23_two_sided_bound hc₀_pos h22_lo h22_hi h33_lo h33_hi h23_bd h32_bd (z 2) (z 3)

/-- Two-sided `E_col.Φ_ext`-invariance of `G_tw.u₃` on any `E_col.Φ_ext`-invariant open subset
`W₀ ⊆ E_col.W_ball` (`W₀ ⊆ E_col.W_ext`). -/
lemma u₃_invariant_on_W_ball_flow4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    {W₀ : Set Vec3} (hW₀_sub_ball : W₀ ⊆ E_col.W_ball)
    (hW₀_flow : ∀ τ : ℝ, ∀ x ∈ stationaryCylinder4 W₀, E_col.Φ_ext τ x ∈ stationaryCylinder4 W₀)
    (θ : ℝ) {x : Vec4} (hx : x ∈ stationaryCylinder4 W₀) :
    G_tw.u₃ (spatialProj4 (E_col.Φ_ext θ x)) = G_tw.u₃ (spatialProj4 x) := by
  let S₀ := S.toExterior
  have hWball_sub_ext : E_col.W_ball ⊆ E_col.W_ext :=
    E_col.W_ball_sub_union.trans fun _ h => E_col.W_ext_eq ▸ h
  have hUball_open : IsOpen (stationaryCylinder4 E_col.W_ball) :=
    isOpen_stationaryCylinder4 E_col.W_ball_open
  let u₄ : Vec4 → ℝ := fun y => G_tw.u₃ (spatialProj4 y)
  have hu₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) u₄ (stationaryCylinder4 E_col.W_ball) :=
    G_tw.u₃_smooth.comp (s := stationaryCylinder4 E_col.W_ball) (t := E_col.W_ball)
      contDiff_spatialProj4.contDiffOn fun _ hy => hy
  have hd_zero : ∀ τ : ℝ, HasDerivAt (fun t : ℝ => u₄ (E_col.Φ_ext t x)) 0 τ := by
    intro τ
    let y := E_col.Φ_ext τ x
    have hy_W₀ : y ∈ stationaryCylinder4 W₀ := hW₀_flow τ x hx
    have hy_ball : y ∈ stationaryCylinder4 E_col.W_ball := hW₀_sub_ball hy_W₀
    have hy_ext : y ∈ stationaryCylinder4 E_col.W_ext := hWball_sub_ext hy_ball
    have hu₄_d : DifferentiableAt ℝ u₄ y :=
      ((hu₄_cd.contDiffAt (hUball_open.mem_nhds hy_ball)).of_le one_le_coe_top').differentiableAt
        one_ne_zero
    have hfl_hd : ∀ μ : Fin 4, HasDerivAt (fun t : ℝ => E_col.Φ_ext t x μ) (E_col.Z_ext y μ) τ := by
      intro μ
      have hcd_fl : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => E_col.Φ_ext t x μ) :=
        (E_col.periodic_flow.flow_smooth μ).comp_contDiff
          (contDiff_id.prodMk contDiff_const) fun _ => ⟨trivial, hWball_sub_ext (hW₀_sub_ball hx)⟩
      have hhd := (((hcd_fl.contDiffAt (x := τ)).of_le one_le_coe_top').differentiableAt one_ne_zero).hasDerivAt
      have heq_fn : (fun t : ℝ => E_col.Φ_ext (τ + (t - τ)) x μ) = fun t : ℝ => E_col.Φ_ext t x μ := by
        ext t; congr 1; ring
      have hgen : deriv (fun s : ℝ => E_col.Φ_ext s y μ) 0 = E_col.Z_ext y μ :=
        E_col.periodic_flow.flow_generator y hy_ext μ
      have hhd0 : HasDerivAt (fun t : ℝ => E_col.Φ_ext t x μ)
          (deriv (fun t : ℝ => E_col.Φ_ext t x μ) τ) ((0 : ℝ) + τ) := by
        simpa [zero_add] using hhd
      have hcomp : HasDerivAt (fun s : ℝ => E_col.Φ_ext (s + τ) x μ)
          (deriv (fun t : ℝ => E_col.Φ_ext t x μ) τ) 0 := by
        simpa [Function.comp_def, one_mul] using
          hhd0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const τ)
      have hadd_fn : (fun s : ℝ => E_col.Φ_ext (s + τ) x μ) = fun s : ℝ => E_col.Φ_ext s y μ := by
        ext s; exact E_col.periodic_flow.flow_add s τ x (hWball_sub_ext (hW₀_sub_ball hx)) ▸ rfl
      rw [hadd_fn] at hcomp
      have hderiv_eq : deriv (fun t : ℝ => E_col.Φ_ext t x μ) τ = E_col.Z_ext y μ :=
        hcomp.deriv.symm.trans hgen
      rwa [hderiv_eq] at hhd
    have hc := hasDerivAt_comp_vec4_curve hu₄_d hfl_hd
    refine hc.congr_deriv ?_
    have hsum : (∑ μ : Fin 4, E_col.Z_ext y μ * pderiv4 μ u₄ y) =
        ∑ μ : Fin 4, E_col.Z_ext y μ * twistOneForm4 S₀.g E_col.Z_ext y μ :=
      Finset.sum_congr rfl fun μ _ => by rw [G_tw.u₃_pderiv4 y hy_ball μ]
    rw [hsum]
    exact twistOneForm4_self_contraction_eq_zero E_col.Z_ext
      (S₀.vacuum.lorentzian y (E_col.W_ext_sub_Ω₃ hy_ext)).symm
  have hconst := is_const_of_deriv_eq_zero (fun τ => (hd_zero τ).differentiableAt)
    (fun τ => (hd_zero τ).deriv) θ 0
  simpa [u₄, E_col.periodic_flow.flow_zero x (hWball_sub_ext (hW₀_sub_ball hx))] using hconst

/-- Along the 2D axis `{z ∈ rot23Box4 δ₀ | z 2 = 0 ∧ z 3 = 0}` of any
`StationaryRot23BochnerChart4 S A E_col q₀` mapped into `stationaryCylinder4 E_col.W_ball`,
`G_tw.u₃ (spatialProj4 (C.Φ_chart z)) = G_tw.u₃ q₀`. -/
lemma u₃_const_on_rot23_axis4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    {q₀ : Vec3} (C : StationaryRot23BochnerChart4 S A E_col q₀)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ C.δ)
    (hmaps_ball : MapsTo C.Φ_chart (rot23Box4 δ₀) (stationaryCylinder4 E_col.W_ball))
    {z : Vec4} (hz : z ∈ rot23Box4 δ₀) (hz2 : z 2 = 0) (hz3 : z 3 = 0) :
    G_tw.u₃ (spatialProj4 (C.Φ_chart z)) = G_tw.u₃ q₀ := by
  have hB₀_sub : rot23Box4 δ₀ ⊆ rot23Box4 C.δ := fun w hw =>
    ⟨lt_of_lt_of_le hw.1 hδ₀_le, lt_of_lt_of_le hw.2.1 hδ₀_le,
     lt_of_lt_of_le hw.2.2 (pow_le_pow_left₀ (le_of_lt hδ₀_pos) hδ₀_le 2)⟩
  let γ : ℝ → Vec4 := fun t => ![t * z 0, t * z 1, 0, 0]
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ := by
    rw [contDiff_pi]; intro μ; fin_cases μ
    · exact contDiff_id.mul contDiff_const
    · exact contDiff_id.mul contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  let I_open : Set ℝ := {t : ℝ | |t| * |z 0| < δ₀ ∧ |t| * |z 1| < δ₀}
  have hI_open : IsOpen I_open :=
    (isOpen_Iio.preimage (continuous_abs.mul continuous_const)).inter
      (isOpen_Iio.preimage (continuous_abs.mul continuous_const))
  have hIcc_sub : Icc (0 : ℝ) 1 ⊆ I_open := by
    intro t ht
    have ht_abs : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    refine ⟨lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht_abs) hz.1,
            lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht_abs) hz.2.1⟩
  have hγ_in : ∀ t ∈ I_open, γ t ∈ rot23Box4 δ₀ := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · change |t * z 0| < δ₀; rw [abs_mul]; exact ht.1
    · change |t * z 1| < δ₀; rw [abs_mul]; exact ht.2
    · change (0 : ℝ) ^ 2 + 0 ^ 2 < δ₀ ^ 2; norm_num; exact sq_pos_of_pos hδ₀_pos
  let f : ℝ → ℝ := fun t => G_tw.u₃ (spatialProj4 (C.Φ_chart (γ t)))
  have hf_hd : ∀ t ∈ I_open, HasDerivAt f 0 t := by
    intro t ht
    let w := γ t
    have hw₀ : w ∈ rot23Box4 δ₀ := hγ_in t ht
    have hw_C : w ∈ rot23Box4 C.δ := hB₀_sub hw₀
    let q_t := spatialProj4 (C.Φ_chart w)
    have hqt_ball : q_t ∈ E_col.W_ball := hmaps_ball hw₀
    have hZ_wt : E_col.Z_ext (C.Φ_chart w) = 0 :=
      (C.axis_iff w hw_C).mpr ⟨rfl, rfl⟩
    have hZ_0qt : E_col.Z_ext (spacetimePoint4 0 q_t) = 0 := by
      have hx_ext : C.Φ_chart w ∈ stationaryCylinder4 E_col.W_ext := C.Φ_chart_maps hw_C
      have hx0_ext : spacetimePoint4 0 q_t ∈ stationaryCylinder4 E_col.W_ext := hx_ext
      have hst : C.Φ_chart w = stationaryFlow4 ((C.Φ_chart w) 0) (spacetimePoint4 0 q_t) := by
        ext μ; cases μ using Fin.cases <;> simp [q_t, stationaryFlow4, spacetimePoint4, spatialProj4]
      ext μ
      have hstat : E_col.Z_ext (C.Φ_chart w) μ = E_col.Z_ext (spacetimePoint4 0 q_t) μ := by
        rw [← E_col.periodic_flow.flow_generator _ hx_ext μ,
            ← E_col.periodic_flow.flow_generator _ hx0_ext μ]
        have hfl : (fun θ : ℝ => E_col.Φ_ext θ (C.Φ_chart w) μ) =
            fun θ : ℝ => E_col.Φ_ext θ (spacetimePoint4 0 q_t) μ +
              (((C.Φ_chart w) 0) • basisVec4 0 : Vec4) μ := by
          ext θ; conv_lhs => rw [hst]
          rw [E_col.periodic_flow.flow_stationary θ ((C.Φ_chart w) 0) _ hx0_ext,
              stationaryFlow4_eq_add_smul]; rfl
        rw [hfl, deriv_add_const]
      rw [← hstat, hZ_wt]
    have hsp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => spatialProj4 (C.Φ_chart (γ s))) I_open :=
      contDiff_spatialProj4.comp_contDiffOn
        ((C.Φ_chart_smooth.mono hB₀_sub).comp hγ_cd.contDiffOn hγ_in)
    have hsp_d : DifferentiableAt ℝ (fun s : ℝ => spatialProj4 (C.Φ_chart (γ s))) t :=
      ((hsp_cd.contDiffAt (hI_open.mem_nhds ht)).of_le one_le_coe_top').differentiableAt one_ne_zero
    have hu_d : DifferentiableAt ℝ G_tw.u₃ q_t :=
      ((G_tw.u₃_smooth.contDiffAt (E_col.W_ball_open.mem_nhds hqt_ball)).of_le
        one_le_coe_top').differentiableAt one_ne_zero
    have hc := hu_d.hasFDerivAt.comp_hasDerivAt t hsp_d.hasDerivAt
    rw [G_tw.u₃_fderiv_zero_of_axis q_t hqt_ball hZ_0qt, _root_.zero_apply] at hc
    exact hc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (fun t ht => hf_hd t (hIcc_sub (by rwa [uIcc_of_le zero_le_one] at ht)))
    intervalIntegrable_const
  simp only [intervalIntegral.integral_const, smul_zero] at hftc
  have hγ1 : γ 1 = z := by
    ext μ; fin_cases μ <;> simp [γ, hz2, hz3]
  have hγ0 : γ 0 = 0 := by ext μ; fin_cases μ <;> simp [γ]
  have hf1 : f 1 = G_tw.u₃ (spatialProj4 (C.Φ_chart z)) := by dsimp [f]; rw [hγ1]
  have hf0 : f 0 = G_tw.u₃ q₀ := by
    dsimp [f]; rw [hγ0, C.Φ_chart_zero, spatialProj4_spacetimePoint4]
  linarith

/-- Joint horizon-collar `σ_3` factorization of both `W₃ = σ_3² * W_til₃` and
`W_pot.z_Weyl = σ_3 * Z_til₃` on an `S¹`-invariant open horizon neighborhood
`W_hor ⊆ E_col.W_inv ∩ W_pot.W_ball'`. -/
lemma exists_horizon_ernst_collar_factorization4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    let S₀ := S.toExterior
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
    ∃ (W_hor : Set Vec3) (σ_3 W_til₃ Z_til₃ c_hor H_til : Vec3 → ℝ),
      IsOpen W_hor ∧
      W_hor ⊆ E_col.W_inv ∧
      W_hor ⊆ W_pot.W_ball' ∧
      S₀.horizonSection3 ⊆ W_hor ∧
      (∀ α : ℝ, ∀ q ∈ W_hor, S₀.spatialFlow3 α q ∈ W_hor) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_hor ∧
      (∀ α : ℝ, ∀ q ∈ W_hor, σ_3 (S₀.spatialFlow3 α q) = σ_3 q) ∧
      (∀ q ∈ W_hor, q ∈ S₀.Q ↔ 0 < σ_3 q) ∧
      (∀ q ∈ W_hor, q ∈ S₀.horizonSection3 ↔ σ_3 q = 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) W_til₃ W_hor ∧
      (∀ q ∈ W_hor, W₃ q = (σ_3 q) ^ 2 * W_til₃ q) ∧
      (∀ w ∈ unitSphere3, W_til₃ (S₀.Ψ₃ w) = 4 * (1 - (W_pot.y_W w) ^ 2)) ∧
      (∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_hor,
        W_til₃ (spatialProj4 (E_col.Φ_ext θ x)) = W_til₃ (spatialProj4 x)) ∧
      (∀ q ∈ W_hor, E_col.Z_ext (spacetimePoint4 0 q) = 0 → W_til₃ q = 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Z_til₃ W_hor ∧
      (∀ q ∈ W_hor, W_pot.z_Weyl q = σ_3 q * Z_til₃ q) ∧
      (∀ w ∈ unitSphere3, Z_til₃ (S₀.Ψ₃ w) = 2 * W_pot.y_W w) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) c_hor W_hor ∧
      ContDiffOn ℝ (⊤ : ℕ∞) H_til W_hor ∧
      (∀ q ∈ W_hor,
        W_til₃ q = c_hor q * killingNorm4 S₀.Z_col S₀.g (spacetimePoint4 0 q) + σ_3 q * H_til q) ∧
      (∀ w_pole ∈ unitSphere3, S₀.sphereGen3 w_pole = 0 →
        c_hor (S₀.Ψ₃ w_pole) = 2 / G_tw.M ^ 2 ∧ H_til (S₀.Ψ₃ w_pole) = 0) := by
  intro S₀ W₃
  obtain ⟨r_tub, W_tub, Ξ_inv, hrt_pos, hrt_le, hWtub_open, hWtub_sub, hH_sub_tub,
    hΞinv_cd, hΞ_maps, hΞinv_maps, hΞ_left, hΞ_right, hQ_iff_tub, hH_iff_tub⟩ :=
    exists_collar_tubular_diffeo S₀
  obtain ⟨W_inv_σ, σ_3, _, _, hWinvσ_open, hWinvσ_sub, hH_sub_invσ, hWinvσ_flow,
    hσ3_cd_inv, hσ3_flow_inv, hQ_iff_σ, hH_iff_σ, _, hσ3_rad_jet⟩ :=
    exists_averaged_collar_function S₀ hrt_pos hrt_le hWtub_open hWtub_sub hH_sub_tub
      hΞinv_cd hΞ_maps hΞinv_maps hΞ_left hΞ_right hQ_iff_tub hH_iff_tub
      G_tw.y_S_smooth G_tw.y_S_invariant
  -- 1. Shrink `r_tub` to `r_hor ∈ (0, r_tub]` so `Ξ '' tubShell3 r_hor ⊆ W_inv_σ ∩ E_col.W_inv ∩ W_pot.W_ball'`:
  let W_target : Set Vec3 := W_inv_σ ∩ (E_col.W_inv ∩ W_pot.W_ball')
  have hWt_open : IsOpen W_target :=
    hWinvσ_open.inter (E_col.W_inv_open.inter W_pot.W_ball'_open)
  have hH_sub_Wt : S₀.horizonSection3 ⊆ W_target :=
    fun q hq => ⟨hH_sub_invσ hq, E_col.horizon_sub_W_inv hq, W_pot.horizon_sub_W_ball' hq⟩
  have hex_rhor : ∃ r_hor : ℝ, 0 < r_hor ∧ r_hor ≤ r_tub ∧
      MapsTo S₀.collarTubularMap3 (tubShell3 r_hor) W_target := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ u : Vec3,
        |euclidNorm3 u - 1| ≤ min r_tub (1 / ((n : ℝ) + 4)) ∧
        S₀.collarTubularMap3 u ∉ W_target := by
      intro n
      let rn := min r_tub (1 / ((n : ℝ) + 4))
      have hrn_pos : 0 < rn := lt_min hrt_pos (by positivity)
      have hnot_maps := hno rn hrn_pos (min_le_left _ _)
      dsimp only [MapsTo] at hnot_maps
      push Not at hnot_maps
      obtain ⟨u', hu'_sh, hu_not⟩ := hnot_maps
      exact ⟨u', le_of_lt hu'_sh, hu_not⟩
    choose u_seq hu_le hu_not using hseq
    have hcomp : IsCompact {u : Vec3 | |euclidNorm3 u - 1| ≤ r_tub} :=
      isCompact_closedTubShell3 (hrt_le.trans (by norm_num))
    obtain ⟨u₀, _, φ, hφ_mono, hu_lim⟩ :=
      hcomp.tendsto_subseq fun n => (hu_le n).trans (min_le_left _ _)
    have hnorm_lim : Tendsto (fun k => |euclidNorm3 (u_seq (φ k)) - 1|) atTop
        (nhds |euclidNorm3 u₀ - 1|) :=
      (((Real.continuous_sqrt.comp continuous_euclidNormSq3).sub continuous_const).abs.tendsto
        u₀).comp hu_lim
    have hzero_lim : Tendsto (fun k => min r_tub (1 / ((φ k : ℝ) + 4))) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 4)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 := (tendsto_const_nhds (x := r_tub)).min (h1.comp hφ_mono.tendsto_atTop)
      simpa [min_eq_right (le_of_lt hrt_pos)] using h2
    have habs0 : |euclidNorm3 u₀ - 1| ≤ 0 :=
      le_of_tendsto_of_tendsto hnorm_lim hzero_lim
        (Eventually.of_forall fun k => hu_le (φ k))
    have hu₀_sph : u₀ ∈ unitSphere3 := by
      have hn1 : euclidNorm3 u₀ = 1 := by
        linarith [abs_nonneg (euclidNorm3 u₀ - 1), abs_le.mp habs0]
      change euclidNormSq3 u₀ = 1
      rw [← sq_euclidNorm3 u₀, hn1, one_pow]
    have hΞu₀ : S₀.collarTubularMap3 u₀ ∈ W_target := by
      rw [S₀.collarTubularMap3_on_unitSphere3 hu₀_sph]
      exact hH_sub_Wt ⟨u₀, hu₀_sph, rfl⟩
    have hu₀_half : u₀ ∈ exteriorBall3 (1 / 2 : ℝ) := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u₀
      have hw1 : euclidNormSq3 u₀ = 1 := hu₀_sph; rw [hw1]; norm_num
    have hΞ_ca : ContinuousAt S₀.collarTubularMap3 u₀ :=
      S₀.contDiffOn_collarTubularMap3.continuousOn.continuousAt
        ((isOpen_exteriorBall3 (1 / 2 : ℝ)).mem_nhds hu₀_half)
    obtain ⟨k, hk⟩ := ((hΞ_ca.tendsto.comp hu_lim).eventually (hWt_open.mem_nhds hΞu₀)).exists
    exact hu_not (φ k) hk
  obtain ⟨r_hor, hrhor_pos, hrhor_le_tub, hΞ_maps_Wt⟩ := hex_rhor
  have hrhor_le : r_hor ≤ 1 / 4 := hrhor_le_tub.trans hrt_le
  let Sh := tubShell3 r_hor
  have hSh_sub_tub : Sh ⊆ tubShell3 r_tub := fun _ hu => lt_of_lt_of_le hu hrhor_le_tub
  have hSh_sub_half : Sh ⊆ exteriorBall3 (1 / 2 : ℝ) :=
    tubShell3_sub_exteriorBall3_half (hrhor_le.trans (by norm_num))
  let W_sh : Set Vec3 := W_tub ∩ (Ξ_inv ⁻¹' Sh)
  have hWsh_open : IsOpen W_sh :=
    hΞinv_cd.continuousOn.isOpen_inter_preimage hWtub_open (isOpen_tubShell3 r_hor)
  have hWsh_sub_Wt : W_sh ⊆ W_target := by
    intro q ⟨hq_tub, hq_sh⟩; rw [← hΞ_right q hq_tub]; exact hΞ_maps_Wt hq_sh
  have hH_sub_Wsh : S₀.horizonSection3 ⊆ W_sh := by
    intro q hq
    refine ⟨hH_sub_tub hq, ?_⟩
    change |euclidNorm3 (Ξ_inv q) - 1| < r_hor
    rw [(hH_iff_tub q (hH_sub_tub hq)).mp hq]; simp [hrhor_pos]
  have hΞ_maps_Wsh : MapsTo S₀.collarTubularMap3 Sh W_sh := by
    intro u hu
    refine ⟨hΞ_maps (hSh_sub_tub hu), ?_⟩
    change Ξ_inv (S₀.collarTubularMap3 u) ∈ Sh
    rwa [hΞ_left u (hSh_sub_tub hu)]
  have hΞ_cd_Sh : ContDiffOn ℝ (⊤ : ℕ∞) S₀.collarTubularMap3 Sh :=
    S₀.contDiffOn_collarTubularMap3.mono hSh_sub_half
  -- Stationary `x 0`-invariance on `stationaryCylinder4 S₀.W_col`:
  have hZcol_stat : ∀ x ∈ stationaryCylinder4 S₀.W_col,
      S₀.Z_col x = S₀.Z_col (spacetimePoint4 0 (spatialProj4 x)) := by
    intro x hx; ext μ
    have hx0 : spacetimePoint4 0 (spatialProj4 x) ∈ stationaryCylinder4 S₀.W_col :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hx
    rw [← S₀.periodic_collar_flow.flow_generator _ hx μ,
        ← S₀.periodic_collar_flow.flow_generator _ hx0 μ]
    have hfl : (fun θ : ℝ => S₀.Φ_col θ x μ) =
        fun θ : ℝ => S₀.Φ_col θ (spacetimePoint4 0 (spatialProj4 x)) μ +
          ((x 0) • basisVec4 0 : Vec4) μ := by
      ext θ
      have hst : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
        ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
      conv_lhs => rw [hst]
      rw [S₀.periodic_collar_flow.flow_stationary θ (x 0) _ hx0, stationaryFlow4_eq_add_smul]; rfl
    rw [hfl, deriv_add_const]
  have horient_stat : ∀ x ∈ stationaryCylinder4 S₀.W_col,
      S₀.orientedGen4 x = S₀.orientedGen4 (spacetimePoint4 0 (spatialProj4 x)) := by
    intro x hx; ext μ
    unfold orientedGen4 rawGen4
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hZcol_stat x hx]; rfl
  have hg_stat : ∀ x ∈ stationaryCylinder4 S₀.W_col,
      S₀.g x = S₀.g (spacetimePoint4 0 (spatialProj4 x)) := by
    intro x hx
    have hst : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
      ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    conv_lhs => rw [hst]
    exact S₀.g_stationaryFlow4_eq (x 0) (S₀.W_col_sub hx)
  have hsp0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => spacetimePoint4 0 q) := by
    rw [contDiff_pi]; intro μ; cases μ using Fin.cases with
    | zero => exact contDiff_const
    | succ i => exact (coordCLM3 i).contDiff
  -- 2. Factor `σ_3`, `z_Weyl`, `f_KZ`, `f_KK` on `Sh`:
  let R_tub : Vec3 → ℝ := fun q => euclidNorm3 (Ξ_inv q) - 1
  -- 2a. `σ_3`:
  have hσ_sh_cd : ContDiffOn ℝ (⊤ : ℕ∞) (σ_3 ∘ S₀.collarTubularMap3) Sh :=
    (hσ3_cd_inv.mono fun _ h => (hWsh_sub_Wt h).1).comp hΞ_cd_Sh hΞ_maps_Wsh
  have hσ_sh_sph : ∀ w ∈ unitSphere3, (σ_3 ∘ S₀.collarTubularMap3) w = 0 := by
    intro w hw
    simp only [Function.comp_apply, S₀.collarTubularMap3_on_unitSphere3 hw]
    exact (hH_iff_σ _ (hH_sub_invσ ⟨w, hw, rfl⟩)).mp ⟨w, hw, rfl⟩
  obtain ⟨Q_σ_u, hQσu_cd, hQσu_fac, hQσu_sph⟩ :=
    tubular_hadamard_one3 hrhor_pos hrhor_le hσ_sh_cd hσ_sh_sph
  let κ_σ : Vec3 → ℝ := fun q => Q_σ_u (Ξ_inv q)
  have hκσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) κ_σ W_sh :=
    hQσu_cd.comp (hΞinv_cd.mono fun _ h => h.1) fun _ h => h.2
  have hσ3_fac : ∀ q ∈ W_sh, σ_3 q = R_tub q * κ_σ q := by
    intro q hq
    have h1 := hQσu_fac (Ξ_inv q) hq.2
    simp only [Function.comp_apply, hΞ_right q hq.1] at h1
    exact h1
  have hκσ_hor : ∀ w ∈ unitSphere3, κ_σ (S₀.Ψ₃ w) = 1 / (1 + (G_tw.y_S w) ^ 2) := by
    intro w hw
    have hw_sh : w ∈ Sh := unitSphere3_sub_tubShell3 hrhor_pos hw
    dsimp only [κ_σ]
    rw [← S₀.collarTubularMap3_on_unitSphere3 hw, hΞ_left w (hSh_sub_tub hw_sh), hQσu_sph w hw]
    have hd_Ξ : DifferentiableAt ℝ S₀.collarTubularMap3 w :=
      ((hΞ_cd_Sh.contDiffAt ((isOpen_tubShell3 r_hor).mem_nhds hw_sh)).of_le
        one_le_coe_top').differentiableAt one_ne_zero
    have hd_σ : DifferentiableAt ℝ σ_3 (S₀.collarTubularMap3 w) :=
      ((hσ3_cd_inv.contDiffAt (hWinvσ_open.mem_nhds (hΞ_maps_Wt hw_sh).1)).of_le
        one_le_coe_top').differentiableAt one_ne_zero
    rw [(hd_σ.hasFDerivAt.comp w hd_Ξ.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
        S₀.collarTubularMap3_on_unitSphere3 hw, S₀.fderiv_collarTubularMap3_radial hw]
    exact hσ3_rad_jet w hw
  -- 2a'. `z_Weyl`:
  have hz_sh_cd : ContDiffOn ℝ (⊤ : ℕ∞) (W_pot.z_Weyl ∘ S₀.collarTubularMap3) Sh :=
    (W_pot.z_Weyl_smooth.mono fun _ h => (hWsh_sub_Wt h).2.2).comp hΞ_cd_Sh hΞ_maps_Wsh
  have hz_sh_sph : ∀ w ∈ unitSphere3, (W_pot.z_Weyl ∘ S₀.collarTubularMap3) w = 0 := by
    intro w hw
    simp only [Function.comp_apply, S₀.collarTubularMap3_on_unitSphere3 hw]
    exact W_pot.z_Weyl_on_horizon w hw
  obtain ⟨Q_zu, hQzu_cd, hQzu_fac, hQzu_sph⟩ :=
    tubular_hadamard_one3 hrhor_pos hrhor_le hz_sh_cd hz_sh_sph
  let Q_z : Vec3 → ℝ := fun q => Q_zu (Ξ_inv q)
  have hQz_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q_z W_sh :=
    hQzu_cd.comp (hΞinv_cd.mono fun _ h => h.1) fun _ h => h.2
  have hz_fac : ∀ q ∈ W_sh, W_pot.z_Weyl q = R_tub q * Q_z q := by
    intro q hq
    have h1 := hQzu_fac (Ξ_inv q) hq.2
    simp only [Function.comp_apply, hΞ_right q hq.1] at h1
    exact h1
  have hQz_hor : ∀ w ∈ unitSphere3,
      Q_z (S₀.Ψ₃ w) = 2 * W_pot.y_W w / (1 + (W_pot.y_W w) ^ 2) := by
    intro w hw
    have hw_sh : w ∈ Sh := unitSphere3_sub_tubShell3 hrhor_pos hw
    dsimp only [Q_z]
    rw [← S₀.collarTubularMap3_on_unitSphere3 hw, hΞ_left w (hSh_sub_tub hw_sh), hQzu_sph w hw]
    have hd_Ξ : DifferentiableAt ℝ S₀.collarTubularMap3 w :=
      ((hΞ_cd_Sh.contDiffAt ((isOpen_tubShell3 r_hor).mem_nhds hw_sh)).of_le
        one_le_coe_top').differentiableAt one_ne_zero
    have hd_z : DifferentiableAt ℝ W_pot.z_Weyl (S₀.collarTubularMap3 w) :=
      ((W_pot.z_Weyl_smooth.contDiffAt (W_pot.W_ball'_open.mem_nhds (hΞ_maps_Wt hw_sh).2.2)).of_le
        one_le_coe_top').differentiableAt one_ne_zero
    rw [(hd_z.hasFDerivAt.comp w hd_Ξ.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
        S₀.collarTubularMap3_on_unitSphere3 hw, S₀.fderiv_collarTubularMap3_radial hw]
    exact W_pot.z_Weyl_outward_null_jet w hw
  -- 2b. `f_KZ`:
  let f_KZ : Vec3 → ℝ := fun q =>
    bilinForm4 (S₀.g (spacetimePoint4 0 q)) (S₀.orientedGen4 (spacetimePoint4 0 q))
      (S₀.Z_col (spacetimePoint4 0 q))
  have hfKZ_cd_col : ContDiffOn ℝ (⊤ : ℕ∞) f_KZ S₀.W_col := by
    unfold f_KZ bilinForm4
    have hU_sub : stationaryCylinder4 S₀.W_col ⊆ stationaryCylinder4 S₀.Ω₃ :=
      fun _ hx => S₀.W_col_sub hx
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((S₀.isKillingField_orientedGen4.smooth μ).comp hsp0_cd.contDiffOn
        fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq).mul
        (((S₀.vacuum.smooth μ ν).mono hU_sub).comp hsp0_cd.contDiffOn
          fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq)).mul
        ((S₀.periodic_collar_flow.killing.smooth ν).comp hsp0_cd.contDiffOn
          fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq)
  have hfKZ_sh_cd : ContDiffOn ℝ (⊤ : ℕ∞) (f_KZ ∘ S₀.collarTubularMap3) Sh :=
    (hfKZ_cd_col.mono (fun _ h => hWtub_sub h.1)).comp hΞ_cd_Sh hΞ_maps_Wsh
  have hfKZ_sh_sph : ∀ w ∈ unitSphere3, (f_KZ ∘ S₀.collarTubularMap3) w = 0 := by
    intro w hw
    have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
    have hp_col : S₀.horizonEmbed4 w ∈ stationaryCylinder4 S₀.W_col :=
      S₀.horizonEmbed4_maps_collar hw_ssh
    simp only [Function.comp_apply, S₀.collarTubularMap3_on_unitSphere3 hw]
    dsimp only [f_KZ]
    rw [← S₀.spatialProj4_horizonEmbed4 w, ← hg_stat _ hp_col, ← horient_stat _ hp_col,
        ← hZcol_stat _ hp_col, S₀.Z_col_horizonEmbed4 hw_ssh]
    have hZ_tang : (∑ i : Fin 3, w i * S₀.sphereGen3 w i) = 0 :=
      S₀.sphereGen3_tangent_unitSphere3 hw
    have hte : fderiv ℝ S₀.horizonEmbed4 w (S₀.sphereGen3 w) =
        S₀.tangEmbedVec4 w (S₀.sphereGen3 w) := by
      unfold tangEmbedVec4; rw [tangProj3_eq_self_of_orth hZ_tang]
    rw [hte]; exact S₀.orientedGen4_orth_tangEmbedVec4 hw _
  obtain ⟨Q_KZu, hQKZu_cd, hQKZu_fac, hQKZu_sph⟩ :=
    tubular_hadamard_one3 hrhor_pos hrhor_le hfKZ_sh_cd hfKZ_sh_sph
  let Q_KZ : Vec3 → ℝ := fun q => Q_KZu (Ξ_inv q)
  have hQKZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q_KZ W_sh :=
    hQKZu_cd.comp (hΞinv_cd.mono fun _ h => h.1) fun _ h => h.2
  have hfKZ_fac : ∀ q ∈ W_sh, f_KZ q = R_tub q * Q_KZ q := by
    intro q hq
    have h1 := hQKZu_fac (Ξ_inv q) hq.2
    simp only [Function.comp_apply, hΞ_right q hq.1] at h1; exact h1
  have hQKZ_hor : ∀ w ∈ unitSphere3, Q_KZ (S₀.Ψ₃ w) = S₀.horizonTwistAxial3 w := by
    intro w hw
    have hw_sh : w ∈ Sh := unitSphere3_sub_tubShell3 hrhor_pos hw
    have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
    let p_w := S₀.horizonEmbed4 w
    have hp_col : p_w ∈ stationaryCylinder4 S₀.W_col := S₀.horizonEmbed4_maps_collar hw_ssh
    have hUcol_open : IsOpen (stationaryCylinder4 S₀.W_col) :=
      isOpen_stationaryCylinder4 S₀.W_col_open
    dsimp only [Q_KZ]
    rw [← S₀.collarTubularMap3_on_unitSphere3 hw, hΞ_left w (hSh_sub_tub hw_sh), hQKZu_sph w hw]
    have hd_comp : DifferentiableAt ℝ (f_KZ ∘ S₀.collarTubularMap3) w :=
      ((hfKZ_sh_cd.contDiffAt ((isOpen_tubShell3 r_hor).mem_nhds hw_sh)).of_le
        one_le_coe_top').differentiableAt one_ne_zero
    have hlin : HasDerivAt (fun s : ℝ => (1 + s) • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const w
    have hlhs_hd : HasDerivAt (fun s : ℝ => (f_KZ ∘ S₀.collarTubularMap3) ((1 + s) • w))
        (fderiv ℝ (f_KZ ∘ S₀.collarTubularMap3) w w) 0 := by
      have hat : HasFDerivAt (f_KZ ∘ S₀.collarTubularMap3)
          (fderiv ℝ (f_KZ ∘ S₀.collarTubularMap3) w) (((1 : ℝ) + 0) • w) := by
        simpa using hd_comp.hasFDerivAt
      have hc := hat.comp_hasDerivAt (0 : ℝ) hlin
      exact hc
    have hjet_cont : Continuous (S₀.transverseJet4 w) := by
      rw [continuous_pi_iff]; intro μ
      exact continuous_iff_continuousAt.mpr fun s =>
        (S₀.hasDerivAt_transverseJet4_coord w s μ).continuousAt
    have hpre_jet : (S₀.transverseJet4 w) ⁻¹' (stationaryCylinder4 S₀.W_col) ∈ nhds (0 : ℝ) := by
      apply hjet_cont.continuousAt.preimage_mem_nhds
      rw [S₀.transverseJet4_zero]; exact hUcol_open.mem_nhds hp_col
    have hev_eq : (fun s : ℝ => (f_KZ ∘ S₀.collarTubularMap3) ((1 + s) • w)) =ᶠ[nhds (0 : ℝ)]
        fun s : ℝ => ∑ μ : Fin 4,
          covectorLower4 S₀.g S₀.orientedGen4 (S₀.transverseJet4 w s) μ *
            S₀.Z_col (S₀.transverseJet4 w s) μ := by
      filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num), hpre_jet] with s hs hcol_s
      simp only [Function.comp_apply, S₀.collarTubularMap3_radial hw hs]
      dsimp only [f_KZ]
      rw [← hg_stat _ hcol_s, ← horient_stat _ hcol_s, ← hZcol_stat _ hcol_s]
      have hgs := (S₀.vacuum.lorentzian _ (S₀.W_col_sub hcol_s)).symm
      unfold bilinForm4 covectorLower4
      simp only [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      have hsym : S₀.g (S₀.transverseJet4 w s) ν μ = S₀.g (S₀.transverseJet4 w s) μ ν := by
        have := congr_fun (congr_fun hgs μ) ν; simpa [Matrix.transpose_apply] using this
      rw [hsym]; ring
    have hZ_d : DifferentiableAt ℝ S₀.Z_col p_w :=
      (((contDiffOn_pi.mpr S₀.periodic_collar_flow.killing.smooth).contDiffAt
        (hUcol_open.mem_nhds hp_col)).of_le one_le_coe_top').differentiableAt one_ne_zero
    have hjet_hd : HasDerivAt (S₀.transverseJet4 w) (S₀.outwardNull4 w) 0 :=
      hasDerivAt_vec4_of_coords fun ν => by simpa using S₀.hasDerivAt_transverseJet4_coord w 0 ν
    have hZ_jet_hd : HasDerivAt (fun s : ℝ => S₀.Z_col (S₀.transverseJet4 w s))
        (fderiv ℝ S₀.outwardNull4 w (S₀.sphereGen3 w)) 0 := by
      have hat : HasFDerivAt S₀.Z_col (fderiv ℝ S₀.Z_col p_w) (S₀.transverseJet4 w 0) := by
        rw [S₀.transverseJet4_zero]; exact hZ_d.hasFDerivAt
      have hc := hat.comp_hasDerivAt 0 hjet_hd
      rwa [S₀.fderiv_Z_col_outwardNull4 hw] at hc
    have hrhs_hd : HasDerivAt
        (fun s : ℝ => ∑ μ : Fin 4,
          covectorLower4 S₀.g S₀.orientedGen4 (S₀.transverseJet4 w s) μ *
            S₀.Z_col (S₀.transverseJet4 w s) μ)
        (S₀.horizonTwistAxial3 w) 0 := by
      have hterm : ∀ μ : Fin 4,
          HasDerivAt
            (fun s : ℝ => covectorLower4 S₀.g S₀.orientedGen4 (S₀.transverseJet4 w s) μ *
              S₀.Z_col (S₀.transverseJet4 w s) μ)
            ((∑ ν : Fin 4, S₀.outwardNull4 w ν *
                pderiv4 ν (fun x => covectorLower4 S₀.g S₀.orientedGen4 x μ) p_w) *
              fderiv ℝ S₀.horizonEmbed4 w (S₀.sphereGen3 w) μ +
             covectorLower4 S₀.g S₀.orientedGen4 p_w μ *
              fderiv ℝ S₀.outwardNull4 w (S₀.sphereGen3 w) μ) 0 := by
        intro μ
        have hcov_d : DifferentiableAt ℝ (fun x => covectorLower4 S₀.g S₀.orientedGen4 x μ)
            (S₀.transverseJet4 w 0) := by
          rw [S₀.transverseJet4_zero]
          exact (((S₀.contDiffOn_covectorLower_orientedGen4 μ).contDiffAt
            (hUcol_open.mem_nhds hp_col)).of_le one_le_coe_top').differentiableAt one_ne_zero
        have hc1 := hasDerivAt_comp_vec4_curve hcov_d
          (fun ν => by simpa using S₀.hasDerivAt_transverseJet4_coord w 0 ν)
        rw [S₀.transverseJet4_zero] at hc1
        have hc2 : HasDerivAt (fun s : ℝ => S₀.Z_col (S₀.transverseJet4 w s) μ)
            (fderiv ℝ S₀.outwardNull4 w (S₀.sphereGen3 w) μ) 0 :=
          (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt 0 hZ_jet_hd
        have hm := hc1.fun_mul hc2
        rw [S₀.transverseJet4_zero, S₀.Z_col_horizonEmbed4 hw_ssh] at hm
        exact hm
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => hterm μ
      rw [Finset.sum_add_distrib] at hs
      exact hs
    exact (hlhs_hd.congr_of_eventuallyEq hev_eq.symm).unique hrhs_hd
  -- 2c. `f_KK`:
  let f_KK : Vec3 → ℝ := fun q =>
    killingNorm4 S₀.orientedGen4 S₀.g (spacetimePoint4 0 q)
  have hfKK_cd_col : ContDiffOn ℝ (⊤ : ℕ∞) f_KK S₀.W_col :=
    S₀.contDiffOn_killingNorm_orientedGen4.comp hsp0_cd.contDiffOn
      fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq
  have hfKK_sh_cd : ContDiffOn ℝ (⊤ : ℕ∞) (f_KK ∘ S₀.collarTubularMap3) Sh :=
    (hfKK_cd_col.mono (fun _ h => hWtub_sub h.1)).comp hΞ_cd_Sh hΞ_maps_Wsh
  have hfKK_sh_sph : ∀ w ∈ unitSphere3, (f_KK ∘ S₀.collarTubularMap3) w = 0 := by
    intro w hw
    have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
    have hp_col : S₀.horizonEmbed4 w ∈ stationaryCylinder4 S₀.W_col :=
      S₀.horizonEmbed4_maps_collar hw_ssh
    simp only [Function.comp_apply, S₀.collarTubularMap3_on_unitSphere3 hw]
    dsimp only [f_KK]
    have hkn : killingNorm4 S₀.orientedGen4 S₀.g (spacetimePoint4 0 (S₀.Ψ₃ w)) =
        killingNorm4 S₀.orientedGen4 S₀.g (S₀.horizonEmbed4 w) := by
      unfold killingNorm4 quadForm4
      rw [← S₀.spatialProj4_horizonEmbed4 w, ← hg_stat _ hp_col, ← horient_stat _ hp_col]
    rw [hkn]; exact S₀.orientedGen4_null_on_horizon (S₀.horizonEmbed4_maps_horizon hw)
  have hfKK_sh_d1 : ∀ w ∈ unitSphere3, fderiv ℝ (f_KK ∘ S₀.collarTubularMap3) w w = 0 := by
    intro w hw
    have hw_sh : w ∈ Sh := unitSphere3_sub_tubShell3 hrhor_pos hw
    have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
    let p_w := S₀.horizonEmbed4 w
    have hp_col : p_w ∈ stationaryCylinder4 S₀.W_col := S₀.horizonEmbed4_maps_collar hw_ssh
    have hUcol_open : IsOpen (stationaryCylinder4 S₀.W_col) :=
      isOpen_stationaryCylinder4 S₀.W_col_open
    have hd_comp : DifferentiableAt ℝ (f_KK ∘ S₀.collarTubularMap3) w :=
      ((hfKK_sh_cd.contDiffAt ((isOpen_tubShell3 r_hor).mem_nhds hw_sh)).of_le
        one_le_coe_top').differentiableAt one_ne_zero
    have hlin : HasDerivAt (fun s : ℝ => (1 + s) • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const w
    have hlhs_hd : HasDerivAt (fun s : ℝ => (f_KK ∘ S₀.collarTubularMap3) ((1 + s) • w))
        (fderiv ℝ (f_KK ∘ S₀.collarTubularMap3) w w) 0 := by
      have hat : HasFDerivAt (f_KK ∘ S₀.collarTubularMap3)
          (fderiv ℝ (f_KK ∘ S₀.collarTubularMap3) w) (((1 : ℝ) + 0) • w) := by
        simpa using hd_comp.hasFDerivAt
      have hc := hat.comp_hasDerivAt (0 : ℝ) hlin
      exact hc
    have hjet_cont : Continuous (S₀.transverseJet4 w) := by
      rw [continuous_pi_iff]; intro μ
      exact continuous_iff_continuousAt.mpr fun s =>
        (S₀.hasDerivAt_transverseJet4_coord w s μ).continuousAt
    have hpre_jet : (S₀.transverseJet4 w) ⁻¹' (stationaryCylinder4 S₀.W_col) ∈ nhds (0 : ℝ) := by
      apply hjet_cont.continuousAt.preimage_mem_nhds
      rw [S₀.transverseJet4_zero]; exact hUcol_open.mem_nhds hp_col
    have hev_eq : (fun s : ℝ => (f_KK ∘ S₀.collarTubularMap3) ((1 + s) • w)) =ᶠ[nhds (0 : ℝ)]
        fun s : ℝ => killingNorm4 S₀.orientedGen4 S₀.g (S₀.transverseJet4 w s) := by
      filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num), hpre_jet] with s hs hcol_s
      simp only [Function.comp_apply, S₀.collarTubularMap3_radial hw hs]
      dsimp only [f_KK]; unfold killingNorm4 quadForm4
      rw [← hg_stat _ hcol_s, ← horient_stat _ hcol_s]
    have hkn_d : DifferentiableAt ℝ (killingNorm4 S₀.orientedGen4 S₀.g) (S₀.transverseJet4 w 0) := by
      rw [S₀.transverseJet4_zero]
      exact ((S₀.contDiffOn_killingNorm_orientedGen4.contDiffAt
        (hUcol_open.mem_nhds hp_col)).of_le one_le_coe_top').differentiableAt one_ne_zero
    have hrhs_hd := hasDerivAt_comp_vec4_curve hkn_d
      (fun ν => by simpa using S₀.hasDerivAt_transverseJet4_coord w 0 ν)
    rw [S₀.transverseJet4_zero] at hrhs_hd
    have h0 : (∑ ν : Fin 4,
        S₀.outwardNull4 w ν *
          pderiv4 ν (killingNorm4 S₀.orientedGen4 S₀.g) (S₀.horizonEmbed4 w)) = 0 :=
      Finset.sum_eq_zero fun ν _ => by
        rw [S₀.pderiv4_killingNorm_orientedGen4_horizon hw ν, mul_zero]
    rw [h0] at hrhs_hd
    exact (hlhs_hd.congr_of_eventuallyEq hev_eq.symm).unique hrhs_hd
  obtain ⟨Q_KKu, hQKKu_cd, hQKKu_fac, hQKKu_sph⟩ :=
    tubular_hadamard_two3 hrhor_pos hrhor_le hfKK_sh_cd hfKK_sh_sph hfKK_sh_d1
  let Q_KK : Vec3 → ℝ := fun q => Q_KKu (Ξ_inv q)
  have hQKK_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q_KK W_sh :=
    hQKKu_cd.comp (hΞinv_cd.mono fun _ h => h.1) fun _ h => h.2
  have hfKK_fac : ∀ q ∈ W_sh, f_KK q = (R_tub q) ^ 2 * Q_KK q := by
    intro q hq
    have h1 := hQKKu_fac (Ξ_inv q) hq.2
    simp only [Function.comp_apply, hΞ_right q hq.1] at h1; exact h1
  have hQKK_hor : ∀ w ∈ unitSphere3, Q_KK (S₀.Ψ₃ w) = -S₀.horizonRedshiftCoeff3 w := by
    intro w hw
    have hw_sh : w ∈ Sh := unitSphere3_sub_tubShell3 hrhor_pos hw
    have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
    have hp_col : S₀.horizonEmbed4 w ∈ stationaryCylinder4 S₀.W_col :=
      S₀.horizonEmbed4_maps_collar hw_ssh
    have hUcol_open : IsOpen (stationaryCylinder4 S₀.W_col) :=
      isOpen_stationaryCylinder4 S₀.W_col_open
    dsimp only [Q_KK]
    rw [← S₀.collarTubularMap3_on_unitSphere3 hw, hΞ_left w (hSh_sub_tub hw_sh), hQKKu_sph w hw]
    have hjet_cd : ContDiff ℝ (⊤ : ℕ∞) (S₀.transverseJet4 w) :=
      S₀.contDiffOn_transverseJet4.comp_contDiff (contDiff_const.prodMk contDiff_id)
        fun _ => ⟨S₀.unitSphere3_sub_outwardShell3 hw, trivial⟩
    have hpre_jet : (S₀.transverseJet4 w) ⁻¹' (stationaryCylinder4 S₀.W_col) ∈ nhds (0 : ℝ) := by
      apply hjet_cd.continuous.continuousAt.preimage_mem_nhds
      rw [S₀.transverseJet4_zero]; exact hUcol_open.mem_nhds hp_col
    have hev_eq : (fun R : ℝ => (f_KK ∘ S₀.collarTubularMap3) ((1 + R) • w)) =ᶠ[nhds (0 : ℝ)]
        fun R : ℝ => killingNorm4 S₀.orientedGen4 S₀.g (S₀.transverseJet4 w R) := by
      filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num), hpre_jet] with R hR hcol_R
      simp only [Function.comp_apply, S₀.collarTubularMap3_radial hw hR]
      dsimp only [f_KK]; unfold killingNorm4 quadForm4
      rw [← hg_stat _ hcol_R, ← horient_stat _ hcol_R]
    rw [hev_eq.deriv.deriv_eq]
    have hd2 := S₀.second_deriv_killingNorm_orientedGen4_along_curve hw one_pos
      (hjet_cd.contDiffOn.of_le two_le_coe_top') (S₀.transverseJet4_zero w)
      (fun μ => by simpa using S₀.deriv_transverseJet4_coord w 0 μ)
    rw [hd2]; ring
  -- 3. `S¹`-invariant sub-collar `W_hor ⊆ {q ∈ W_sh | 0 < κ_σ q}`:
  let W_pos : Set Vec3 := {q ∈ W_sh | 0 < κ_σ q}
  have hWpos_open : IsOpen W_pos :=
    hκσ_cd.continuousOn.isOpen_inter_preimage hWsh_open isOpen_Ioi
  have hWpos_sub_col : W_pos ⊆ S₀.W_col := fun _ h => hWtub_sub h.1.1
  have hH_sub_Wpos : S₀.horizonSection3 ⊆ W_pos := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hH_sub_Wsh ⟨w, hw, rfl⟩, ?_⟩
    rw [hκσ_hor w hw]; positivity
  have ⟨hWhor_open, hWhor_sub_pos, hWhor_flow⟩ := S₀.isOpen_flowCore3 hWpos_open hWpos_sub_col
  let W_hor : Set Vec3 :=
    {q ∈ S₀.W_col | ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), S₀.spatialFlow3 α q ∈ W_pos}
  have hH_sub_Whor : S₀.horizonSection3 ⊆ W_hor :=
    fun q hq => ⟨S₀.horizon_sub_collar hq, fun α _ =>
      hH_sub_Wpos (S₀.spatialFlow3_preserves_horizon α hq)⟩
  have hWhor_sub_sh : W_hor ⊆ W_sh := fun _ hq => (hWhor_sub_pos hq).1
  have hWhor_sub_Wt : W_hor ⊆ W_target := hWhor_sub_sh.trans hWsh_sub_Wt
  have hWhor_sub_invσ : W_hor ⊆ W_inv_σ := fun _ hq => (hWhor_sub_Wt hq).1
  have hWhor_sub_Winv : W_hor ⊆ E_col.W_inv := fun _ hq => (hWhor_sub_Wt hq).2.1
  have hWhor_sub_Wball' : W_hor ⊆ W_pot.W_ball' := fun _ hq => (hWhor_sub_Wt hq).2.2
  have hκσ_pos_hor : ∀ q ∈ W_hor, 0 < κ_σ q := fun _ hq => (hWhor_sub_pos hq).2
  have hR_eq_div : ∀ q ∈ W_hor, R_tub q = σ_3 q / κ_σ q := by
    intro q hq
    rw [hσ3_fac q (hWhor_sub_sh hq), mul_div_cancel_right₀ _ (ne_of_gt (hκσ_pos_hor q hq))]
  -- 4. Construct `W_til₃` and `Z_til₃` on `W_hor`:
  let g_ZZ : Vec3 → ℝ := fun q => killingNorm4 S₀.Z_col S₀.g (spacetimePoint4 0 q)
  have hgZZ_cd_col : ContDiffOn ℝ (⊤ : ℕ∞) g_ZZ S₀.W_col := by
    unfold g_ZZ killingNorm4 quadForm4 bilinForm4
    have hU_sub : stationaryCylinder4 S₀.W_col ⊆ stationaryCylinder4 S₀.Ω₃ :=
      fun _ hx => S₀.W_col_sub hx
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((S₀.periodic_collar_flow.killing.smooth μ).comp hsp0_cd.contDiffOn
        fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq).mul
        (((S₀.vacuum.smooth μ ν).mono hU_sub).comp hsp0_cd.contDiffOn
          fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq)).mul
        ((S₀.periodic_collar_flow.killing.smooth ν).comp hsp0_cd.contDiffOn
          fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq)
  let W_til₃ : Vec3 → ℝ := fun q => ((Q_KZ q) ^ 2 - Q_KK q * g_ZZ q) / (κ_σ q) ^ 2
  have hW_til₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_til₃ W_hor :=
    (((hQKZ_cd.mono hWhor_sub_sh).pow 2).sub
      ((hQKK_cd.mono hWhor_sub_sh).mul (hgZZ_cd_col.mono (hWhor_sub_pos.trans hWpos_sub_col)))).div
      ((hκσ_cd.mono hWhor_sub_sh).pow 2)
      fun q hq => pow_ne_zero 2 (ne_of_gt (hκσ_pos_hor q hq))
  let Z_til₃ : Vec3 → ℝ := fun q => Q_z q / κ_σ q
  have hZ_til₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z_til₃ W_hor :=
    (hQz_cd.mono hWhor_sub_sh).div (hκσ_cd.mono hWhor_sub_sh)
      fun q hq => ne_of_gt (hκσ_pos_hor q hq)
  have hy_W_sq : ∀ w : Vec3, (W_pot.y_W w) ^ 2 = (G_tw.y_S w) ^ 2 := by
    intro w; rw [W_pot.y_W_def]
    have hσ_sq : W_pot.σ_pole ^ 2 = 1 := by rcases W_pot.σ_pole_cases with h | h <;> simp [h]
    linear_combination (G_tw.y_S w) ^ 2 * hσ_sq
  have hz_Weyl_fac : ∀ q ∈ W_hor, W_pot.z_Weyl q = σ_3 q * Z_til₃ q := by
    intro q hq
    rw [hz_fac q (hWhor_sub_sh hq), hR_eq_div q hq]
    dsimp only [Z_til₃]
    have hκ_ne : κ_σ q ≠ 0 := ne_of_gt (hκσ_pos_hor q hq)
    field_simp [hκ_ne]
  have hZ_til₃_hor : ∀ w ∈ unitSphere3, Z_til₃ (S₀.Ψ₃ w) = 2 * W_pot.y_W w := by
    intro w hw
    dsimp only [Z_til₃]
    rw [hQz_hor w hw, hκσ_hor w hw, ← hy_W_sq w]
    have hden_ne : 1 + (W_pot.y_W w) ^ 2 ≠ 0 := by positivity
    field_simp [hden_ne]
  have hT_decomp : ∀ x : Vec4,
      stationaryVec4 x = S₀.ε_K • S₀.orientedGen4 x + S₀.Ω_rot • S₀.Z_col x := by
    intro x; ext μ
    have hε2 : S₀.ε_K ^ 2 = 1 := S₀.ε_K_sq
    unfold orientedGen4 rawGen4
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (stationaryVec4 x μ - S₀.Ω_rot * S₀.Z_col x μ) * (-hε2)
  have hW₃_fac : ∀ q ∈ W_hor, W₃ q = (σ_3 q) ^ 2 * W_til₃ q := by
    intro q hq
    let x0 := spacetimePoint4 0 q
    have hx0_Winv : x0 ∈ stationaryCylinder4 E_col.W_inv :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (hWhor_sub_Winv hq)
    have hx0_col : x0 ∈ stationaryCylinder4 S₀.W_col :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (hWpos_sub_col (hWhor_sub_pos hq))
    have hgs : (S₀.g x0).IsSymm := (S₀.vacuum.lorentzian x0 (S₀.W_col_sub hx0_col)).symm
    have hZeq : E_col.Z_ext x0 = S₀.Z_col x0 := E_col.agrees_Z_on_W_inv x0 hx0_Winv
    have horb_eq : W₃ q = orbitAreaInvariant4 S₀.orientedGen4 S₀.Z_col S₀.g x0 := by
      dsimp only [W₃]
      have h1 : orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g x0 =
          orbitAreaInvariant4 (fun y => S₀.ε_K • S₀.orientedGen4 y + S₀.Ω_rot • S₀.Z_col y)
            S₀.Z_col S₀.g x0 := by
        unfold orbitAreaInvariant4 killingNorm4 quadForm4
        dsimp only []
        rw [hZeq, hT_decomp x0]
      rw [h1]
      exact orbitAreaInvariant4_add_smul_left S₀.orientedGen4 S₀.Z_col S₀.ε_K_sq S₀.Ω_rot hgs
    rw [horb_eq]
    change (f_KZ q) ^ 2 - f_KK q * g_ZZ q = (σ_3 q) ^ 2 * W_til₃ q
    rw [hfKZ_fac q (hWhor_sub_sh hq), hfKK_fac q (hWhor_sub_sh hq), hR_eq_div q hq]
    dsimp only [W_til₃]
    have hκ_ne : κ_σ q ≠ 0 := ne_of_gt (hκσ_pos_hor q hq)
    field_simp [hκ_ne]
  have hgZZ_hor : ∀ w ∈ unitSphere3, g_ZZ (S₀.Ψ₃ w) = S₀.horizonOrbitNormSq3 w := by
    intro w hw
    have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
    have hp_col : S₀.horizonEmbed4 w ∈ stationaryCylinder4 S₀.W_col :=
      S₀.horizonEmbed4_maps_collar hw_ssh
    dsimp only [g_ZZ]
    have h1 : killingNorm4 S₀.Z_col S₀.g (spacetimePoint4 0 (S₀.Ψ₃ w)) =
        killingNorm4 S₀.Z_col S₀.g (S₀.horizonEmbed4 w) := by
      unfold killingNorm4 quadForm4
      rw [← S₀.spatialProj4_horizonEmbed4 w, ← hg_stat _ hp_col, ← hZcol_stat _ hp_col]
    rw [h1]
    unfold killingNorm4 quadForm4
    rw [S₀.Z_col_horizonEmbed4 hw_ssh]
    have hZ_tang : (∑ i : Fin 3, w i * S₀.sphereGen3 w i) = 0 :=
      S₀.sphereGen3_tangent_unitSphere3 hw
    have hte : fderiv ℝ S₀.horizonEmbed4 w (S₀.sphereGen3 w) =
        S₀.tangEmbedVec4 w (S₀.sphereGen3 w) := by
      unfold tangEmbedVec4; rw [tangProj3_eq_self_of_orth hZ_tang]
    rw [hte]
    have hb := S₀.bilinForm3_sphereMetric3 w (S₀.sphereGen3 w) (S₀.sphereGen3 w)
    rw [hZ_tang, zero_mul, zero_add] at hb
    exact hb.symm
  have hW_til₃_hor_yS : ∀ w ∈ unitSphere3, W_til₃ (S₀.Ψ₃ w) = 4 * (1 - (G_tw.y_S w) ^ 2) := by
    intro w hw
    dsimp only [W_til₃]
    rw [hQKZ_hor w hw, hQKK_hor w hw, hgZZ_hor w hw, hκσ_hor w hw,
        G_tw.horizon_twist_axial_eq w hw, G_tw.horizon_redshift_eq w hw,
        G_tw.horizon_orbit_norm_eq w hw]
    have hU_ne : G_tw.U_tot ≠ 0 := ne_of_gt G_tw.U_tot_pos
    have hden_ne : 1 + (G_tw.y_S w) ^ 2 ≠ 0 := by positivity
    have hk2 : G_tw.k ^ 2 = 1 := by rcases G_tw.k_cases with hk | hk <;> simp [hk]
    field_simp [hU_ne, hden_ne]
    rw [hk2]; ring
  have hW_til₃_hor : ∀ w ∈ unitSphere3, W_til₃ (S₀.Ψ₃ w) = 4 * (1 - (W_pot.y_W w) ^ 2) := by
    intro w hw; rw [hy_W_sq w]; exact hW_til₃_hor_yS w hw
  have hW₃_flow_hor : ∀ α : ℝ, ∀ q ∈ W_hor, W₃ (S₀.spatialFlow3 α q) = W₃ q := by
    intro α q hq
    let x0 := spacetimePoint4 0 q
    have hx0_ext : x0 ∈ stationaryCylinder4 E_col.W_ext :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr
        (E_col.W_ext_eq ▸ Or.inl (hWhor_sub_Winv hq))
    have hx0_Winv : x0 ∈ stationaryCylinder4 E_col.W_inv :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (hWhor_sub_Winv hq)
    have hx0_col : x0 ∈ stationaryCylinder4 S₀.W_col :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (hWpos_sub_col (hWhor_sub_pos hq))
    have hsp_fl : S₀.spatialFlow3 α q = spatialProj4 (E_col.Φ_ext α x0) := by
      rw [E_col.agrees_Φ_on_W_inv α x0 hx0_Winv, S₀.spatialProj4_Φ_col α hx0_col,
          spatialProj4_spacetimePoint4]
    have hW_orb := orbitAreaInvariant4_E_col_flow_eq S A E_col α hx0_ext
    have hslice_eq : ∀ y ∈ stationaryCylinder4 E_col.W_ext,
        orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g y = W₃ (spatialProj4 y) := by
      intro y hy
      dsimp only [W₃]
      have hy0 : spacetimePoint4 0 (spatialProj4 y) ∈ stationaryCylinder4 E_col.W_ext :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hy
      have hg_y : S₀.g y = S₀.g (spacetimePoint4 0 (spatialProj4 y)) := by
        have hst : y = stationaryFlow4 (y 0) (spacetimePoint4 0 (spatialProj4 y)) := by
          ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
        conv_lhs => rw [hst]
        exact S₀.g_stationaryFlow4_eq (y 0) (E_col.W_ext_sub_Ω₃ hy0)
      have hZ_y : E_col.Z_ext y = E_col.Z_ext (spacetimePoint4 0 (spatialProj4 y)) := by
        ext μ
        rw [← E_col.periodic_flow.flow_generator _ hy μ,
            ← E_col.periodic_flow.flow_generator _ hy0 μ]
        have hfl : (fun θ : ℝ => E_col.Φ_ext θ y μ) =
            fun θ : ℝ => E_col.Φ_ext θ (spacetimePoint4 0 (spatialProj4 y)) μ +
              ((y 0) • basisVec4 0 : Vec4) μ := by
          ext θ
          have hst : y = stationaryFlow4 (y 0) (spacetimePoint4 0 (spatialProj4 y)) := by
            ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
          conv_lhs => rw [hst]
          rw [E_col.periodic_flow.flow_stationary θ (y 0) _ hy0, stationaryFlow4_eq_add_smul]; rfl
        rw [hfl, deriv_add_const]
      unfold orbitAreaInvariant4 killingNorm4 quadForm4
      rw [hg_y, hZ_y]; rfl
    rw [hslice_eq _ (E_col.periodic_flow.flow_maps α x0 hx0_ext), hslice_eq x0 hx0_ext,
        spatialProj4_spacetimePoint4, ← hsp_fl] at hW_orb
    exact hW_orb
  have hW_til₃_flow : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_hor,
      W_til₃ (spatialProj4 (E_col.Φ_ext θ x)) = W_til₃ (spatialProj4 x) := by
    intro θ x hx
    let q := spatialProj4 x
    have hq_hor : q ∈ W_hor := hx
    have hx_Winv : x ∈ stationaryCylinder4 E_col.W_inv := hWhor_sub_Winv hx
    have hx_col : x ∈ stationaryCylinder4 S₀.W_col := hWpos_sub_col (hWhor_sub_pos hx)
    have hsp_eq : spatialProj4 (E_col.Φ_ext θ x) = S₀.spatialFlow3 θ q := by
      rw [E_col.agrees_Φ_on_W_inv θ x hx_Winv, S₀.spatialProj4_Φ_col θ hx_col]
    rw [hsp_eq]
    change W_til₃ (S₀.spatialFlow3 θ q) = W_til₃ q
    by_cases hσ0 : σ_3 q = 0
    · obtain ⟨w, hw, hw_eq⟩ : q ∈ S₀.horizonSection3 :=
        (hH_iff_σ q (hWhor_sub_invσ hq_hor)).mpr hσ0
      rw [← hw_eq]
      have hfl_hor : S₀.spatialFlow3 θ (S₀.Ψ₃ w) = S₀.Ψ₃ (S₀.sphereFlow3 θ w) := by
        have hsh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
        have h1 := congr_arg spatialProj4 (S₀.Φ_col_horizonEmbed4 θ hsh)
        rw [S₀.spatialProj4_Φ_col θ (S₀.horizonEmbed4_maps_collar hsh),
            S₀.spatialProj4_horizonEmbed4, S₀.spatialProj4_horizonEmbed4] at h1
        exact h1
      rw [hfl_hor, hW_til₃_hor_yS _ (S₀.sphereFlow3_preserves_unitSphere3 θ hw),
          hW_til₃_hor_yS w hw, G_tw.y_S_invariant θ w hw]
    · have hσ_fl : σ_3 (S₀.spatialFlow3 θ q) = σ_3 q := hσ3_flow_inv θ q (hWhor_sub_invσ hq_hor)
      have h1 := hW₃_fac (S₀.spatialFlow3 θ q) (hWhor_flow θ q hq_hor)
      rw [hσ_fl, hW₃_flow_hor θ q hq_hor, hW₃_fac q hq_hor] at h1
      exact mul_left_cancel₀ (pow_ne_zero 2 hσ0) h1.symm
  have hW_til₃_axis0 : ∀ q ∈ W_hor, E_col.Z_ext (spacetimePoint4 0 q) = 0 → W_til₃ q = 0 := by
    intro q hq hZ0
    by_cases hσ0 : σ_3 q = 0
    · obtain ⟨w, hw, hw_eq⟩ : q ∈ S₀.horizonSection3 :=
        (hH_iff_σ q (hWhor_sub_invσ hq)).mpr hσ0
      have hZcol0 : S₀.Z_col (spacetimePoint4 0 q) = 0 := by
        rw [← E_col.agrees_Z_on_W_inv _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr
          (hWhor_sub_Winv hq))]
        exact hZ0
      rw [← hw_eq] at hZcol0 ⊢
      have hg0 : S₀.horizonOrbitNormSq3 w = 0 := by
        rw [← hgZZ_hor w hw]; dsimp [g_ZZ]; unfold killingNorm4 quadForm4 bilinForm4; simp [hZcol0]
      rw [G_tw.horizon_orbit_norm_eq w hw] at hg0
      have hnum0 : G_tw.U_tot * (1 - (G_tw.y_S w) ^ 2) = 0 :=
        (div_eq_zero_iff.mp hg0).resolve_right (by positivity)
      have hy1 : 1 - (G_tw.y_S w) ^ 2 = 0 :=
        (mul_eq_zero.mp hnum0).resolve_left (ne_of_gt G_tw.U_tot_pos)
      rw [hW_til₃_hor_yS w hw, hy1, mul_zero]
    · have hW0 : W₃ q = 0 := by
        dsimp [W₃]; unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4; simp [hZ0]
      have h1 := hW₃_fac q hq
      rw [hW0] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero 2 hσ0)
  -- 5. Decomposition `W_til₃ q = c_hor q * g_ZZ q + σ_3 q * H_til q` on `W_hor2 ⊆ W_hor`:
  let c_hor : Vec3 → ℝ := fun q =>
    4 * (1 + (G_tw.y_S (radialProj3 (Ξ_inv q))) ^ 2) / G_tw.U_tot
  have hc_hor_cd_sh : ContDiffOn ℝ (⊤ : ℕ∞) c_hor W_sh := by
    have hrad_maps : MapsTo (fun q => radialProj3 (Ξ_inv q)) W_sh (exteriorBall3 (1 / 2 : ℝ)) := by
      intro q hq
      have hw := radialProj3_mem_unitSphere3
        (euclidNormSq3_pos_of_mem_exteriorBall3 (hSh_sub_half hq.2))
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 (radialProj3 (Ξ_inv q))
      have hw1 : euclidNormSq3 (radialProj3 (Ξ_inv q)) = 1 := hw
      rw [hw1]; norm_num
    have hy_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => G_tw.y_S (radialProj3 (Ξ_inv q))) W_sh :=
      G_tw.y_S_smooth.comp ((contDiffOn_radialProj3.mono hSh_sub_half).comp
        (hΞinv_cd.mono fun _ h => h.1) fun _ h => h.2) hrad_maps
    exact (contDiffOn_const.mul (contDiffOn_const.add (hy_c.pow 2))).div contDiffOn_const
      fun _ _ => ne_of_gt G_tw.U_tot_pos
  have hex_rhor2 : ∃ r_hor2 : ℝ, 0 < r_hor2 ∧ r_hor2 ≤ r_hor ∧
      MapsTo S₀.collarTubularMap3 (tubShell3 r_hor2) W_hor := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ u : Vec3,
        |euclidNorm3 u - 1| ≤ min r_hor (1 / ((n : ℝ) + 4)) ∧
        S₀.collarTubularMap3 u ∉ W_hor := by
      intro n
      let rn := min r_hor (1 / ((n : ℝ) + 4))
      have hrn_pos : 0 < rn := lt_min hrhor_pos (by positivity)
      have hnot_maps := hno rn hrn_pos (min_le_left _ _)
      dsimp only [MapsTo] at hnot_maps
      push Not at hnot_maps
      obtain ⟨u', hu'_sh, hu_not⟩ := hnot_maps
      exact ⟨u', le_of_lt hu'_sh, hu_not⟩
    choose u_seq hu_le hu_not using hseq
    have hcomp : IsCompact {u : Vec3 | |euclidNorm3 u - 1| ≤ r_hor} :=
      isCompact_closedTubShell3 (hrhor_le.trans (by norm_num))
    obtain ⟨u₀, _, φ, hφ_mono, hu_lim⟩ :=
      hcomp.tendsto_subseq fun n => (hu_le n).trans (min_le_left _ _)
    have hnorm_lim : Tendsto (fun k => |euclidNorm3 (u_seq (φ k)) - 1|) atTop
        (nhds |euclidNorm3 u₀ - 1|) :=
      (((Real.continuous_sqrt.comp continuous_euclidNormSq3).sub continuous_const).abs.tendsto
        u₀).comp hu_lim
    have hzero_lim : Tendsto (fun k => min r_hor (1 / ((φ k : ℝ) + 4))) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 4)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 := (tendsto_const_nhds (x := r_hor)).min (h1.comp hφ_mono.tendsto_atTop)
      simpa [min_eq_right (le_of_lt hrhor_pos)] using h2
    have habs0 : |euclidNorm3 u₀ - 1| ≤ 0 :=
      le_of_tendsto_of_tendsto hnorm_lim hzero_lim (Eventually.of_forall fun k => hu_le (φ k))
    have hu₀_sph : u₀ ∈ unitSphere3 := by
      have hn1 : euclidNorm3 u₀ = 1 := by
        linarith [abs_nonneg (euclidNorm3 u₀ - 1), abs_le.mp habs0]
      change euclidNormSq3 u₀ = 1; rw [← sq_euclidNorm3 u₀, hn1, one_pow]
    have hΞu₀ : S₀.collarTubularMap3 u₀ ∈ W_hor := by
      rw [S₀.collarTubularMap3_on_unitSphere3 hu₀_sph]
      exact hH_sub_Whor ⟨u₀, hu₀_sph, rfl⟩
    have hu₀_half : u₀ ∈ exteriorBall3 (1 / 2 : ℝ) := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u₀
      have hw1 : euclidNormSq3 u₀ = 1 := hu₀_sph; rw [hw1]; norm_num
    have hΞ_ca : ContinuousAt S₀.collarTubularMap3 u₀ :=
      S₀.contDiffOn_collarTubularMap3.continuousOn.continuousAt
        ((isOpen_exteriorBall3 (1 / 2 : ℝ)).mem_nhds hu₀_half)
    obtain ⟨k, hk⟩ := ((hΞ_ca.tendsto.comp hu_lim).eventually (hWhor_open.mem_nhds hΞu₀)).exists
    exact hu_not (φ k) hk
  obtain ⟨r_hor2, hr2_pos, hr2_le_hor, hΞ_maps_Whor⟩ := hex_rhor2
  have hr2_le : r_hor2 ≤ 1 / 4 := hr2_le_hor.trans hrhor_le
  let Sh2 := tubShell3 r_hor2
  have hSh2_sub_Sh : Sh2 ⊆ Sh := fun _ hu => lt_of_lt_of_le hu hr2_le_hor
  let W_sh2 : Set Vec3 := W_hor ∩ (Ξ_inv ⁻¹' Sh2)
  have hWsh2_open : IsOpen W_sh2 :=
    (hΞinv_cd.mono fun _ h => (hWhor_sub_sh h).1).continuousOn.isOpen_inter_preimage
      hWhor_open (isOpen_tubShell3 r_hor2)
  have hH_sub_Wsh2 : S₀.horizonSection3 ⊆ W_sh2 := by
    intro q hq
    refine ⟨hH_sub_Whor hq, ?_⟩
    change |euclidNorm3 (Ξ_inv q) - 1| < r_hor2
    rw [(hH_iff_tub q (hH_sub_tub hq)).mp hq]; simp [hr2_pos]
  have ⟨hWhor2_open, hWhor2_sub, hWhor2_flow⟩ :=
    S₀.isOpen_flowCore3 hWsh2_open (fun _ h => hWpos_sub_col (hWhor_sub_pos h.1))
  let W_hor2 : Set Vec3 :=
    {q ∈ S₀.W_col | ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), S₀.spatialFlow3 α q ∈ W_sh2}
  have hH_sub_Whor2 : S₀.horizonSection3 ⊆ W_hor2 :=
    fun q hq => ⟨S₀.horizon_sub_collar hq, fun α _ =>
      hH_sub_Wsh2 (S₀.spatialFlow3_preserves_horizon α hq)⟩
  have hWhor2_sub_hor : W_hor2 ⊆ W_hor := fun _ hq => (hWhor2_sub hq).1
  have hWhor2_maps_Sh2 : MapsTo Ξ_inv W_hor2 Sh2 := fun _ hq => (hWhor2_sub hq).2
  let D_H : Vec3 → ℝ := fun q => W_til₃ q - c_hor q * g_ZZ q
  have hDH_sh2_cd : ContDiffOn ℝ (⊤ : ℕ∞) (D_H ∘ S₀.collarTubularMap3) Sh2 := by
    have hDH_hor : ContDiffOn ℝ (⊤ : ℕ∞) D_H W_hor :=
      hW_til₃_cd.sub ((hc_hor_cd_sh.mono hWhor_sub_sh).mul
        (hgZZ_cd_col.mono (hWhor_sub_pos.trans hWpos_sub_col)))
    exact hDH_hor.comp (hΞ_cd_Sh.mono hSh2_sub_Sh) hΞ_maps_Whor
  have hDH_sph : ∀ w ∈ unitSphere3, (D_H ∘ S₀.collarTubularMap3) w = 0 := by
    intro w hw
    have hw_sh : w ∈ Sh := unitSphere3_sub_tubShell3 hrhor_pos hw
    simp only [Function.comp_apply, S₀.collarTubularMap3_on_unitSphere3 hw]
    dsimp only [D_H, c_hor]
    rw [← S₀.collarTubularMap3_on_unitSphere3 hw, hΞ_left w (hSh_sub_tub hw_sh),
        radialProj3_eq_self hw, S₀.collarTubularMap3_on_unitSphere3 hw,
        hW_til₃_hor_yS w hw, hgZZ_hor w hw, G_tw.horizon_orbit_norm_eq w hw]
    have hU_ne : G_tw.U_tot ≠ 0 := ne_of_gt G_tw.U_tot_pos
    have hden_ne : 1 + (G_tw.y_S w) ^ 2 ≠ 0 := by positivity
    field_simp [hU_ne, hden_ne]; ring
  obtain ⟨Q_Hu, hQHu_cd, hQHu_fac, _⟩ :=
    tubular_hadamard_one3 hr2_pos hr2_le hDH_sh2_cd hDH_sph
  let H_til : Vec3 → ℝ := fun q => Q_Hu (Ξ_inv q) / κ_σ q
  have hH_til_cd : ContDiffOn ℝ (⊤ : ℕ∞) H_til W_hor2 :=
    (hQHu_cd.comp (hΞinv_cd.mono fun _ h => (hWhor_sub_sh (hWhor2_sub_hor h)).1)
      hWhor2_maps_Sh2).div (hκσ_cd.mono (hWhor2_sub_hor.trans hWhor_sub_sh))
      fun q hq => ne_of_gt (hκσ_pos_hor q (hWhor2_sub_hor hq))
  have hW_til₃_decomp : ∀ q ∈ W_hor2, W_til₃ q = c_hor q * g_ZZ q + σ_3 q * H_til q := by
    intro q hq
    have hq_hor : q ∈ W_hor := hWhor2_sub_hor hq
    have hq_sh : q ∈ W_sh := hWhor_sub_sh hq_hor
    have h1 := hQHu_fac (Ξ_inv q) (hWhor2_maps_Sh2 hq)
    simp only [Function.comp_apply, hΞ_right q hq_sh.1] at h1
    dsimp only [D_H, H_til] at h1 ⊢
    have hR := hR_eq_div q hq_hor
    change euclidNorm3 (Ξ_inv q) - 1 = σ_3 q / κ_σ q at hR
    rw [hR] at h1
    have hκ_ne : κ_σ q ≠ 0 := ne_of_gt (hκσ_pos_hor q hq_hor)
    have hmul : (σ_3 q / κ_σ q) * Q_Hu (Ξ_inv q) = σ_3 q * (Q_Hu (Ξ_inv q) / κ_σ q) := by
      field_simp [hκ_ne]
    linarith
  have hpole_vals : ∀ w_pole ∈ unitSphere3, S₀.sphereGen3 w_pole = 0 →
      c_hor (S₀.Ψ₃ w_pole) = 2 / G_tw.M ^ 2 ∧ H_til (S₀.Ψ₃ w_pole) = 0 := by
    intro w_pole hw_pole hz_pole
    have hw_sh : w_pole ∈ Sh := unitSphere3_sub_tubShell3 hrhor_pos hw_pole
    have hc_val : c_hor (S₀.Ψ₃ w_pole) = 2 / G_tw.M ^ 2 := by
      dsimp only [c_hor]
      rw [← S₀.collarTubularMap3_on_unitSphere3 hw_pole, hΞ_left w_pole (hSh_sub_tub hw_sh),
          radialProj3_eq_self hw_pole, G_tw.U_tot_eq_four_M_sq]
      have hy_sq : (G_tw.y_S w_pole) ^ 2 = 1 := by
        rcases (G_tw.sphere_gen_zero_iff w_pole hw_pole).mp hz_pole with hy | hy <;> simp [hy]
      rw [hy_sq]
      have hM_ne : G_tw.M ≠ 0 := ne_of_gt G_tw.M_pos
      field_simp [hM_ne]; ring
    refine ⟨hc_val, ?_⟩
    obtain ⟨δ_ax, γ_ax, hδ_ax_pos, hγ_ax_cd, hγ_ax0, _, hγ_ax_ball, hγ_ax_Q⟩ :=
      S₀.exists_axis_curve_in_collar hw_pole hz_pole hWhor2_open
        (fun _ h => hWpos_sub_col (hWhor_sub_pos (hWhor2_sub_hor h)))
        (hH_sub_Whor2 ⟨w_pole, hw_pole, rfl⟩)
    have hH_til_cont0 : ContinuousAt (H_til ∘ γ_ax) 0 := by
      have hγ_ca : ContinuousAt γ_ax 0 :=
        hγ_ax_cd.continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_ax_pos))
      have hH_ca : ContinuousAt H_til (γ_ax 0) :=
        hH_til_cd.continuousOn.continuousAt
          (hWhor2_open.mem_nhds (hγ_ax_ball 0 (Metric.mem_ball_self hδ_ax_pos)).1)
      exact ContinuousAt.comp hH_ca hγ_ca
    have hev0 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), (H_til ∘ γ_ax) s = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hδ_ax_pos] with s hs
      have hs_ball : s ∈ Metric.ball (0 : ℝ) δ_ax := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2
      obtain ⟨hγ_hor2, hZcol0⟩ := hγ_ax_ball s hs_ball
      have hγ_hor : γ_ax s ∈ W_hor := hWhor2_sub_hor hγ_hor2
      have hσ_pos : 0 < σ_3 (γ_ax s) := (hQ_iff_σ _ (hWhor_sub_invσ hγ_hor)).mp (hγ_ax_Q s hs)
      have hZext0 : E_col.Z_ext (spacetimePoint4 0 (γ_ax s)) = 0 := by
        rw [E_col.agrees_Z_on_W_inv _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
          (hWhor_sub_Winv hγ_hor)), hZcol0]
      have hW_til0 : W_til₃ (γ_ax s) = 0 := hW_til₃_axis0 (γ_ax s) hγ_hor hZext0
      have hg0 : g_ZZ (γ_ax s) = 0 := by
        dsimp [g_ZZ]; unfold killingNorm4 quadForm4 bilinForm4; simp [hZcol0]
      have hdec := hW_til₃_decomp (γ_ax s) hγ_hor2
      rw [hW_til0, hg0, mul_zero, zero_add] at hdec
      exact (mul_eq_zero.mp hdec.symm).resolve_left (ne_of_gt hσ_pos)
    have ht1 : Tendsto (H_til ∘ γ_ax) (nhdsWithin 0 (Ioi 0)) (nhds ((H_til ∘ γ_ax) 0)) :=
      hH_til_cont0.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (H_til ∘ γ_ax) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.congr' (hev0.mono fun _ hs => hs.symm)
    have heq := tendsto_nhds_unique ht1 ht2
    simpa [Function.comp_def, hγ_ax0] using heq
  exact ⟨W_hor2, σ_3, W_til₃, Z_til₃, c_hor, H_til,
    hWhor2_open,
    hWhor2_sub_hor.trans hWhor_sub_Winv,
    hWhor2_sub_hor.trans hWhor_sub_Wball',
    hH_sub_Whor2,
    hWhor2_flow,
    hσ3_cd_inv.mono (hWhor2_sub_hor.trans hWhor_sub_invσ),
    fun α q hq => hσ3_flow_inv α q (hWhor_sub_invσ (hWhor2_sub_hor hq)),
    fun q hq => hQ_iff_σ q (hWhor_sub_invσ (hWhor2_sub_hor hq)),
    fun q hq => hH_iff_σ q (hWhor_sub_invσ (hWhor2_sub_hor hq)),
    hW_til₃_cd.mono hWhor2_sub_hor,
    fun q hq => hW₃_fac q (hWhor2_sub_hor hq),
    hW_til₃_hor,
    fun θ x hx => hW_til₃_flow θ x (hWhor2_sub_hor hx),
    fun q hq => hW_til₃_axis0 q (hWhor2_sub_hor hq),
    hZ_til₃_cd.mono hWhor2_sub_hor,
    fun q hq => hz_Weyl_fac q (hWhor2_sub_hor hq),
    hZ_til₃_hor,
    hc_hor_cd_sh.mono (hWhor2_sub_hor.trans hWhor_sub_sh),
    hH_til_cd,
    hW_til₃_decomp,
    hpole_vals⟩


/-! ### 4c. Unified Local Boundedness of Mazur Deviation Across `S₀.Q ∪ S₀.horizonSection3` -/

private lemma r23_quotient_bound
    {r23_sq X X_ek u u_ek c_X hi_X lo_Xek hi_Xek C_u : ℝ}
    (hr : 0 < r23_sq) (hc_X : 0 < c_X) (hlo_Xek : 0 < lo_Xek)
    (_hhi_X : 0 ≤ hi_X) (_hhi_Xek : 0 ≤ hi_Xek) (_hC_u : 0 ≤ C_u)
    (hX_lo : c_X * r23_sq ≤ X) (hX_hi : X ≤ hi_X * r23_sq)
    (hXek_lo : lo_Xek * r23_sq ≤ X_ek) (hXek_hi : X_ek ≤ hi_Xek * r23_sq)
    (hu_bd : |u_ek - u| ≤ C_u * r23_sq) :
    ((X_ek - X) ^ 2 + (u_ek - u) ^ 2) / (X * X_ek) ≤
      ((hi_Xek + hi_X) ^ 2 + C_u ^ 2) / (c_X * lo_Xek) := by
  have hX_pos : 0 < X := lt_of_lt_of_le (mul_pos hc_X hr) hX_lo
  have hXek_pos : 0 < X_ek := lt_of_lt_of_le (mul_pos hlo_Xek hr) hXek_lo
  have hden_lo : (c_X * lo_Xek) * r23_sq ^ 2 ≤ X * X_ek := by
    calc (c_X * lo_Xek) * r23_sq ^ 2 = (c_X * r23_sq) * (lo_Xek * r23_sq) := by ring
      _ ≤ X * X_ek := mul_le_mul hX_lo hXek_lo (le_of_lt (mul_pos hlo_Xek hr)) (le_of_lt hX_pos)
  have hdiff_X : |X_ek - X| ≤ (hi_Xek + hi_X) * r23_sq := by
    rw [abs_le]; constructor <;> nlinarith
  have hsq_X : (X_ek - X) ^ 2 ≤ (hi_Xek + hi_X) ^ 2 * r23_sq ^ 2 := by
    have h1 := mul_self_le_mul_self (abs_nonneg (X_ek - X)) hdiff_X
    rw [← sq, ← sq, sq_abs] at h1
    calc (X_ek - X) ^ 2 ≤ ((hi_Xek + hi_X) * r23_sq) ^ 2 := h1
      _ = (hi_Xek + hi_X) ^ 2 * r23_sq ^ 2 := by ring
  have hsq_u : (u_ek - u) ^ 2 ≤ C_u ^ 2 * r23_sq ^ 2 := by
    have h1 := mul_self_le_mul_self (abs_nonneg (u_ek - u)) hu_bd
    rw [← sq, ← sq, sq_abs] at h1
    calc (u_ek - u) ^ 2 ≤ (C_u * r23_sq) ^ 2 := h1
      _ = C_u ^ 2 * r23_sq ^ 2 := by ring
  have hnum_hi : (X_ek - X) ^ 2 + (u_ek - u) ^ 2 ≤
      ((hi_Xek + hi_X) ^ 2 + C_u ^ 2) * r23_sq ^ 2 := by linarith
  have hden_pos : 0 < c_X * lo_Xek := mul_pos hc_X hlo_Xek
  rw [div_le_div_iff₀ (mul_pos hX_pos hXek_pos) hden_pos]
  calc ((X_ek - X) ^ 2 + (u_ek - u) ^ 2) * (c_X * lo_Xek)
      ≤ (((hi_Xek + hi_X) ^ 2 + C_u ^ 2) * r23_sq ^ 2) * (c_X * lo_Xek) :=
        mul_le_mul_of_nonneg_right hnum_hi (le_of_lt hden_pos)
    _ = ((hi_Xek + hi_X) ^ 2 + C_u ^ 2) * ((c_X * lo_Xek) * r23_sq ^ 2) := by ring
    _ ≤ ((hi_Xek + hi_X) ^ 2 + C_u ^ 2) * (X * X_ek) :=
        mul_le_mul_of_nonneg_left hden_lo (by positivity)

private lemma weylConjugateOneForm4_self_Z_zero
    (g : Sym2Field4) (Z : VecField4) (x : Vec4) :
    (∑ σ : Fin 4, Z x σ * weylConjugateOneForm4 g stationaryVec4 Z x σ) = 0 := by
  unfold weylConjugateOneForm4
  let c : ℝ := -(Real.sqrt (-(g x).det) / (2 * orbitAreaInvariant4 stationaryVec4 Z g x))
  have hpull :
      (∑ σ : Fin 4, Z x σ *
        (c * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
          leviCivita4 μ ν α σ * stationaryVec4 x μ * Z x ν * (g x)⁻¹ α lam *
            pderiv4 lam (orbitAreaInvariant4 stationaryVec4 Z g) x)) =
      c * ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
        leviCivita4 μ ν α σ * stationaryVec4 x μ * Z x ν * Z x σ *
          (g x)⁻¹ α lam * pderiv4 lam (orbitAreaInvariant4 stationaryVec4 Z g) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun lam _ => by ring
  change (∑ σ : Fin 4, Z x σ *
    (c * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
      leviCivita4 μ ν α σ * stationaryVec4 x μ * Z x ν * (g x)⁻¹ α lam *
        pderiv4 lam (orbitAreaInvariant4 stationaryVec4 Z g) x)) = 0
  rw [hpull]
  suffices h0 : (∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
      leviCivita4 μ ν α σ * stationaryVec4 x μ * Z x ν * Z x σ *
        (g x)⁻¹ α lam * pderiv4 lam (orbitAreaInvariant4 stationaryVec4 Z g) x) = 0 by
    rw [h0, mul_zero]
  have hst0 : stationaryVec4 x 0 = 1 := rfl
  have hst1 : stationaryVec4 x 1 = 0 := rfl
  have hst2 : stationaryVec4 x 2 = 0 := rfl
  have hst3 : stationaryVec4 x 3 = 0 := rfl
  simp only [Fin.sum_univ_four, leviCivita4, hst0, hst1, hst2, hst3]
  norm_num; ring

private lemma dist_zero_lt_of_mem_rot23Box4
    {δ r : ℝ} (hδ_pos : 0 < δ) (hr_pos : 0 < r) (hδ_lt : δ < r)
    {z : Vec4} (hz : z ∈ rot23Box4 δ) : dist z 0 < r := by
  rw [dist_pi_lt_iff hr_pos]
  intro μ; fin_cases μ
  · change |z 0 - 0| < r; rw [sub_zero]; exact lt_trans hz.1 hδ_lt
  · change |z 1 - 0| < r; rw [sub_zero]; exact lt_trans hz.2.1 hδ_lt
  · change |z 2 - 0| < r; rw [sub_zero]
    have hsq : |z 2| ^ 2 < δ ^ 2 := by rw [sq_abs]; linarith [hz.2.2, sq_nonneg (z 3)]
    exact lt_trans (lt_of_pow_lt_pow_left₀ 2 (le_of_lt hδ_pos) hsq) hδ_lt
  · change |z 3 - 0| < r; rw [sub_zero]
    have hsq : |z 3| ^ 2 < δ ^ 2 := by rw [sq_abs]; linarith [hz.2.2, sq_nonneg (z 2)]
    exact lt_trans (lt_of_pow_lt_pow_left₀ 2 (le_of_lt hδ_pos) hsq) hδ_lt

private lemma orbitAreaInvariant4_zero_of_Z_zero
    {g : Sym2Field4} {Z : VecField4} {x : Vec4} (hZ : Z x = 0) :
    orbitAreaInvariant4 stationaryVec4 Z g x = 0 := by
  unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4; simp [hZ]

private lemma Z_ext_spacetimePoint4_zero_eq
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {y : Vec4} (hy : y ∈ stationaryCylinder4 E_col.W_ext) :
    E_col.Z_ext (spacetimePoint4 0 (spatialProj4 y)) = E_col.Z_ext y := by
  have hy0 : spacetimePoint4 0 (spatialProj4 y) ∈ stationaryCylinder4 E_col.W_ext := hy
  have hst : y = stationaryFlow4 (y 0) (spacetimePoint4 0 (spatialProj4 y)) := by
    ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
  ext μ
  rw [← E_col.periodic_flow.flow_generator _ hy0 μ,
      ← E_col.periodic_flow.flow_generator _ hy μ]
  have hfl : (fun τ : ℝ => E_col.Φ_ext τ y μ) =
      fun τ : ℝ => E_col.Φ_ext τ (spacetimePoint4 0 (spatialProj4 y)) μ +
        ((y 0) • basisVec4 0 : Vec4) μ := by
    ext τ; conv_lhs => rw [hst]
    rw [E_col.periodic_flow.flow_stationary τ (y 0) _ hy0, stationaryFlow4_eq_add_smul]; rfl
  rw [hfl, deriv_add_const]

private lemma orbitAreaInvariant4_E_col_spacetimePoint4_zero_eq
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {y : Vec4} (hy : y ∈ stationaryCylinder4 E_col.W_ext) :
    orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g y =
      orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g
        (spacetimePoint4 0 (spatialProj4 y)) := by
  have hy0 : spacetimePoint4 0 (spatialProj4 y) ∈ stationaryCylinder4 E_col.W_ext := hy
  have hst : y = stationaryFlow4 (y 0) (spacetimePoint4 0 (spatialProj4 y)) := by
    ext ν; cases ν using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
  have hg_y : S.toExterior.g y = S.toExterior.g (spacetimePoint4 0 (spatialProj4 y)) := by
    conv_lhs => rw [hst]; exact S.toExterior.g_stationaryFlow4_eq (y 0) (E_col.W_ext_sub_Ω₃ hy0)
  have hZ_y := (Z_ext_spacetimePoint4_zero_eq S A E_col hy).symm
  unfold orbitAreaInvariant4 killingNorm4 quadForm4 stationaryVec4; rw [hg_y, hZ_y]

private lemma hasDerivAt_E_col_flow_coord4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 E_col.W_ext) (τ : ℝ) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => E_col.Φ_ext t x μ) (E_col.Z_ext (E_col.Φ_ext τ x) μ) τ := by
  let y := E_col.Φ_ext τ x
  have hy_ext : y ∈ stationaryCylinder4 E_col.W_ext := E_col.periodic_flow.flow_maps τ x hx
  have hcd_fl : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => E_col.Φ_ext t x μ) :=
    (E_col.periodic_flow.flow_smooth μ).comp_contDiff
      (contDiff_id.prodMk contDiff_const) fun _ => ⟨trivial, hx⟩
  have hhd := (((hcd_fl.contDiffAt (x := τ)).of_le one_le_coe_top').differentiableAt
    one_ne_zero).hasDerivAt
  have hgen : deriv (fun s : ℝ => E_col.Φ_ext s y μ) 0 = E_col.Z_ext y μ :=
    E_col.periodic_flow.flow_generator y hy_ext μ
  have hhd0 : HasDerivAt (fun t : ℝ => E_col.Φ_ext t x μ)
      (deriv (fun t : ℝ => E_col.Φ_ext t x μ) τ) ((0 : ℝ) + τ) := by
    simpa [zero_add] using hhd
  have hcomp : HasDerivAt (fun s : ℝ => E_col.Φ_ext (s + τ) x μ)
      (deriv (fun t : ℝ => E_col.Φ_ext t x μ) τ) 0 := by
    simpa [Function.comp_def, one_mul] using
      hhd0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const τ)
  have hadd_fn : (fun s : ℝ => E_col.Φ_ext (s + τ) x μ) = fun s : ℝ => E_col.Φ_ext s y μ := by
    ext s; exact E_col.periodic_flow.flow_add s τ x hx ▸ rfl
  rw [hadd_fn] at hcomp
  have hderiv_eq : deriv (fun t : ℝ => E_col.Φ_ext t x μ) τ = E_col.Z_ext y μ :=
    hcomp.deriv.symm.trans hgen
  rwa [hderiv_eq] at hhd

private lemma Z_col_horizon_pole_zero4
    (S₀ : RotatingDegenerateVacuumExterior4)
    {w₀ : Vec3} (hw₀ : w₀ ∈ unitSphere3) (hgen0 : S₀.sphereGen3 w₀ = 0) :
    S₀.Z_col (spacetimePoint4 0 (S₀.Ψ₃ w₀)) = 0 := by
  have hw_ssh : w₀ ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw₀
  have hp_col : S₀.horizonEmbed4 w₀ ∈ stationaryCylinder4 S₀.W_col :=
    S₀.horizonEmbed4_maps_collar hw_ssh
  have hZ_emb : S₀.Z_col (S₀.horizonEmbed4 w₀) = 0 := by
    rw [S₀.Z_col_horizonEmbed4 hw_ssh, hgen0, map_zero]
  have hZ_stat : S₀.Z_col (S₀.horizonEmbed4 w₀) = S₀.Z_col (spacetimePoint4 0 (S₀.Ψ₃ w₀)) := by
    ext μ
    have hx0 : spacetimePoint4 0 (S₀.Ψ₃ w₀) ∈ stationaryCylinder4 S₀.W_col :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
        (S₀.horizon_sub_collar ⟨w₀, hw₀, rfl⟩)
    rw [← S₀.periodic_collar_flow.flow_generator _ hp_col μ,
        ← S₀.periodic_collar_flow.flow_generator _ hx0 μ]
    have hst : S₀.horizonEmbed4 w₀ =
        stationaryFlow4 ((S₀.horizonEmbed4 w₀) 0) (spacetimePoint4 0 (S₀.Ψ₃ w₀)) := by
      ext ν; cases ν using Fin.cases with
      | zero => simp [stationaryFlow4, spacetimePoint4]
      | succ i =>
        have hsp := congr_fun (S₀.spatialProj4_horizonEmbed4 w₀) i
        simpa [stationaryFlow4, spacetimePoint4, spatialProj4] using hsp
    have hfl : (fun θ : ℝ => S₀.Φ_col θ (S₀.horizonEmbed4 w₀) μ) =
        fun θ : ℝ => S₀.Φ_col θ (spacetimePoint4 0 (S₀.Ψ₃ w₀)) μ +
          (((S₀.horizonEmbed4 w₀) 0) • basisVec4 0 : Vec4) μ := by
      ext θ; conv_lhs => rw [hst]
      rw [S₀.periodic_collar_flow.flow_stationary θ _ _ hx0, stationaryFlow4_eq_add_smul]; rfl
    rw [hfl, deriv_add_const]
  rw [← hZ_stat]; exact hZ_emb

private lemma rot23Map4_fix_of_zero {z : Vec4} (hz2 : z 2 = 0) (hz3 : z 3 = 0) (θ : ℝ) :
    rot23Map4 θ z = z := by
  ext μ; fin_cases μ <;> simp [rot23Map4, hz2, hz3]

private lemma contDiff_spacetimePoint4_zero :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => spacetimePoint4 0 q) := by
  rw [contDiff_pi]; intro μ; cases μ using Fin.cases with
  | zero => exact contDiff_const
  | succ i => exact (coordCLM3 i).contDiff

private lemma contDiffOn_X_ext_W₃_ext4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => killingNorm4 E_col.Z_ext S.toExterior.g (spacetimePoint4 0 q)) E_col.W_ext ∧
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g (spacetimePoint4 0 q))
      E_col.W_ext ∧
    S.toExterior.Q ⊆ E_col.W_ext ∧
    (∀ q ∈ S.toExterior.Q,
      killingNorm4 A.Z S.toExterior.g (spacetimePoint4 0 q) =
        killingNorm4 E_col.Z_ext S.toExterior.g (spacetimePoint4 0 q) ∧
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q) =
        orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g (spacetimePoint4 0 q)) := by
  let S₀ := S.toExterior
  let X_ext : Vec3 → ℝ := fun q => killingNorm4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
  let W₃_ext : Vec3 → ℝ := fun q =>
    orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
  have hUext_open : IsOpen (stationaryCylinder4 E_col.W_ext) :=
    isOpen_stationaryCylinder4 E_col.W_ext_open
  have hUext_sub_Ω : stationaryCylinder4 E_col.W_ext ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono E_col.W_ext_sub_Ω₃
  have hg_ext : IsSmoothLorentzianMetric4 S₀.g (stationaryCylinder4 E_col.W_ext) :=
    ⟨hUext_open, fun a b => (S₀.vacuum.smooth a b).mono hUext_sub_Ω,
     fun x hx => S₀.vacuum.lorentzian x (hUext_sub_Ω hx)⟩
  have hsp0_cd := contDiff_spacetimePoint4_zero
  have hsp0_maps_ext : MapsTo (fun q : Vec3 => spacetimePoint4 0 q) E_col.W_ext
      (stationaryCylinder4 E_col.W_ext) :=
    fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq
  have hX_ext_cd : ContDiffOn ℝ (⊤ : ℕ∞) X_ext E_col.W_ext := by
    unfold X_ext killingNorm4 quadForm4 bilinForm4
    exact (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((E_col.periodic_flow.killing.smooth μ).mul (hg_ext.smooth μ ν)).mul
        (E_col.periodic_flow.killing.smooth ν)).comp hsp0_cd.contDiffOn hsp0_maps_ext
  have hW₃_ext_cd : ContDiffOn ℝ (⊤ : ℕ∞) W₃_ext E_col.W_ext := by
    unfold W₃_ext orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    exact (((ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (contDiffOn_const.mul (hg_ext.smooth μ ν)).mul
        (E_col.periodic_flow.killing.smooth ν)).pow 2).sub
      ((ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        (contDiffOn_const.mul (hg_ext.smooth μ ν)).mul contDiffOn_const).mul
        (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ((E_col.periodic_flow.killing.smooth μ).mul (hg_ext.smooth μ ν)).mul
            (E_col.periodic_flow.killing.smooth ν)))).comp hsp0_cd.contDiffOn hsp0_maps_ext
  have hQ_sub_Wext : S₀.Q ⊆ E_col.W_ext := by
    rw [E_col.W_ext_eq]; exact Set.subset_union_right
  have hXW_eq_Q : ∀ q ∈ S₀.Q,
      killingNorm4 A.Z S₀.g (spacetimePoint4 0 q) =
        killingNorm4 E_col.Z_ext S₀.g (spacetimePoint4 0 q) ∧
      orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q) =
        orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q) := by
    intro q hq
    have hx : spacetimePoint4 0 q ∈ S₀.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq
    have hZ := E_col.agrees_Z_on_Q _ hx
    exact ⟨by unfold killingNorm4 quadForm4; rw [hZ],
           by unfold orbitAreaInvariant4 killingNorm4 quadForm4; rw [hZ]⟩
  exact ⟨hX_ext_cd, hW₃_ext_cd, hQ_sub_Wext, hXW_eq_Q⟩

private lemma mazur_deviation_rat_on_Q4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    let S₀ := S.toExterior
    let X : Vec3 → ℝ := fun q => killingNorm4 A.Z S₀.g (spacetimePoint4 0 q)
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q)
    let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
    let X_ek : Vec3 → ℝ := fun q => ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)
    let u_ek : Vec3 → ℝ := fun q => ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)
    ∀ q ∈ S₀.Q, A.Z (spacetimePoint4 0 q) ≠ 0 →
      0 < X q ∧ 0 < W₃ q ∧ 0 < X_ek q ∧
      deviation X G_tw.u₃ X_ek u_ek q =
        ((X_ek q - X q) ^ 2 + (u_ek q - G_tw.u₃ q) ^ 2) / (X q * X_ek q) := by
  intro S₀ X W₃ ρ X_ek u_ek q hq hZ_ne
  have hx : spacetimePoint4 0 q ∈ S₀.exteriorDomain :=
    (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq
  obtain ⟨hX_p, hW_p⟩ := (A.spacelike_and_orbit_area_pos_off_axis _ hx).2.2 hZ_ne
  have hXek_p : 0 < X_ek q := ekErnstX_pos G_tw.M_pos (Real.sqrt_pos.mpr hW_p) (W_pot.z_Weyl q)
  exact ⟨hX_p, hW_p, hXek_p,
    relative_trace_eq (ne_of_gt hX_p) (ne_of_gt hXek_p) (G_tw.u₃ q) (u_ek q)⟩

private lemma eq_zero_of_not_add_sq_pos {a b : ℝ} (h : ¬ 0 < a ^ 2 + b ^ 2) :
    a = 0 ∧ b = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

private lemma eq_zero_of_add_sq_eq_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 = 0) :
    a = 0 ∧ b = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

private lemma local_mazur_bound_of_rot23_chart_factors4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {q₁ q₀ : Vec3} (hq_eq : q₁ = q₀)
    (C : StationaryRot23BochnerChart4 S A E_col q₁)
    {δ_a c_X : ℝ} (hδ_a_pos : 0 < δ_a) (hδ_a_le_C : δ_a ≤ C.δ) (hc_X_pos : 0 < c_X)
    {X X_ek u_ek u₃ : Vec3 → ℝ}
    {Ω_W F_X Ω_u : Vec4 → ℝ}
    (hΩW_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ω_W (rot23Box4 δ_a))
    (hFX_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_X (rot23Box4 δ_a))
    (hΩu_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ω_u (rot23Box4 δ_a))
    (hΩW_0_pos : 0 < Ω_W 0) (hFX_0_pos : 0 < F_X 0)
    (hfac : ∀ z ∈ rot23Box4 δ_a,
      spatialProj4 (C.Φ_chart z) ∈ S.toExterior.Q →
        0 < (z 2) ^ 2 + (z 3) ^ 2 →
          A.Z (spacetimePoint4 0 (spatialProj4 (C.Φ_chart z))) ≠ 0 →
            c_X * ((z 2) ^ 2 + (z 3) ^ 2) ≤ X (spatialProj4 (C.Φ_chart z)) ∧
            X (spatialProj4 (C.Φ_chart z)) ≤ 4 * c_X * ((z 2) ^ 2 + (z 3) ^ 2) ∧
            X_ek (spatialProj4 (C.Φ_chart z)) = ((z 2) ^ 2 + (z 3) ^ 2) * (Ω_W z * F_X z) ∧
            u_ek (spatialProj4 (C.Φ_chart z)) - u₃ (spatialProj4 (C.Φ_chart z)) =
              ((z 2) ^ 2 + (z 3) ^ 2) * Ω_u z) :
    ∃ (V₀ : Set Vec3) (C₀ : ℝ),
      IsOpen V₀ ∧ q₀ ∈ V₀ ∧ 0 ≤ C₀ ∧
      ∀ q ∈ V₀ ∩ S.toExterior.Q,
        A.Z (spacetimePoint4 0 q) ≠ 0 →
          ((X_ek q - X q) ^ 2 + (u_ek q - u₃ q) ^ 2) / (X q * X_ek q) ≤ C₀ := by
  have hBa_sub_C : rot23Box4 δ_a ⊆ rot23Box4 C.δ := fun z hz =>
    ⟨lt_of_lt_of_le hz.1 hδ_a_le_C, lt_of_lt_of_le hz.2.1 hδ_a_le_C,
     lt_of_lt_of_le hz.2.2 (pow_le_pow_left₀ (le_of_lt hδ_a_pos) hδ_a_le_C 2)⟩
  have hBa_nhds : rot23Box4 δ_a ∈ nhds (0 : Vec4) :=
    (isOpen_rot23Box4 δ_a).mem_nhds (zero_mem_rot23Box4 hδ_a_pos)
  have hev_bd : ∀ᶠ z in nhds (0 : Vec4),
      z ∈ rot23Box4 δ_a ∧
      Ω_W 0 / 2 < Ω_W z ∧ Ω_W z < 2 * Ω_W 0 ∧
      F_X 0 / 2 < F_X z ∧ F_X z < 2 * F_X 0 ∧
      |Ω_u z| < |Ω_u 0| + 1 := by
    have hcW := hΩW_cd.continuousOn.continuousAt hBa_nhds
    have hcF := hFX_cd.continuousOn.continuousAt hBa_nhds
    have hcu := hΩu_cd.continuousOn.abs.continuousAt hBa_nhds
    filter_upwards [hBa_nhds,
      hcW.eventually (lt_mem_nhds (half_lt_self hΩW_0_pos)),
      hcW.eventually (gt_mem_nhds (by linarith : Ω_W 0 < 2 * Ω_W 0)),
      hcF.eventually (lt_mem_nhds (half_lt_self hFX_0_pos)),
      hcF.eventually (gt_mem_nhds (by linarith : F_X 0 < 2 * F_X 0)),
      hcu.eventually (gt_mem_nhds (by linarith : |Ω_u 0| < |Ω_u 0| + 1))]
      with z h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hev_bd
  let δ₁ : ℝ := min δ_a (r₁ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_a_pos (half_pos hr₁_pos)
  have hB₁_ball : ∀ z ∈ rot23Box4 δ₁, dist z 0 < r₁ :=
    fun _ hz => dist_zero_lt_of_mem_rot23Box4 hδ₁_pos hr₁_pos
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁_pos)) hz
  let φ_inv3 : Vec3 → Vec4 := fun q => C.Φ_chart_inv (spacetimePoint4 0 q)
  have hφ_inv3_cont : ContinuousOn φ_inv3 C.V_q :=
    C.Φ_chart_inv_smooth.continuousOn.comp contDiff_spacetimePoint4_zero.continuous.continuousOn
      fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq
  let V₀ : Set Vec3 := {q ∈ C.V_q | φ_inv3 q ∈ rot23Box4 δ₁}
  have hV₀_open : IsOpen V₀ :=
    hφ_inv3_cont.isOpen_inter_preimage C.V_q_open (isOpen_rot23Box4 δ₁)
  have hq₀_V₀ : q₀ ∈ V₀ := by
    rw [← hq_eq]
    exact ⟨C.q₀_mem_V_q, by
      dsimp only [φ_inv3]; rw [C.Φ_chart_inv_zero]; exact zero_mem_rot23Box4 hδ₁_pos⟩
  let lo_Xek : ℝ := (Ω_W 0 / 2) * (F_X 0 / 2)
  let hi_Xek : ℝ := (2 * Ω_W 0) * (2 * F_X 0)
  let C_u : ℝ := |Ω_u 0| + 1
  let C₀ : ℝ := ((hi_Xek + 4 * c_X) ^ 2 + C_u ^ 2) / (c_X * lo_Xek)
  have hlo_Xek_pos : 0 < lo_Xek := mul_pos (half_pos hΩW_0_pos) (half_pos hFX_0_pos)
  refine ⟨V₀, C₀, hV₀_open, hq₀_V₀, by positivity, fun q ⟨⟨hq_Vq, hz_B₁⟩, hq_Q⟩ hZ_ne => ?_⟩
  let z := φ_inv3 q
  have hΦz : C.Φ_chart z = spacetimePoint4 0 q :=
    C.Φ_chart_right_inv _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq_Vq)
  have hq_sp : spatialProj4 (C.Φ_chart z) = q := by rw [hΦz, spatialProj4_spacetimePoint4]
  obtain ⟨hz_Ba, hΩW_lo, hΩW_hi, hFX_lo, hFX_hi, hΩu_bd⟩ := hr₁_sub (hB₁_ball z hz_B₁)
  have hr23_pos : 0 < (z 2) ^ 2 + (z 3) ^ 2 := by
    by_contra hnot
    obtain ⟨hz2, hz3⟩ := eq_zero_of_not_add_sq_pos hnot
    have hZz0 : E_col.Z_ext (C.Φ_chart z) = 0 :=
      (C.axis_iff z (hBa_sub_C hz_Ba)).mpr ⟨hz2, hz3⟩
    rw [hΦz, E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq_Q)]
      at hZz0
    exact hZ_ne hZz0
  have hq_Q' : spatialProj4 (C.Φ_chart z) ∈ S.toExterior.Q := by rwa [hq_sp]
  have hZ_ne' : A.Z (spacetimePoint4 0 (spatialProj4 (C.Φ_chart z))) ≠ 0 := by rwa [hq_sp]
  obtain ⟨hX_lo, hX_hi, hXek_eq, huek_eq⟩ := hfac z hz_Ba hq_Q' hr23_pos hZ_ne'
  rw [hq_sp] at hX_lo hX_hi hXek_eq huek_eq
  have hXek_lo : lo_Xek * ((z 2) ^ 2 + (z 3) ^ 2) ≤ X_ek q := by
    rw [hXek_eq, mul_comm lo_Xek]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (le_of_lt hΩW_lo) (le_of_lt hFX_lo)
        (le_of_lt (half_pos hFX_0_pos)) (le_of_lt (lt_trans (half_pos hΩW_0_pos) hΩW_lo)))
      (le_of_lt hr23_pos)
  have hXek_hi : X_ek q ≤ hi_Xek * ((z 2) ^ 2 + (z 3) ^ 2) := by
    rw [hXek_eq, mul_comm hi_Xek]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (le_of_lt hΩW_hi) (le_of_lt hFX_hi)
        (le_of_lt (lt_trans (half_pos hFX_0_pos) hFX_lo)) (by positivity))
      (le_of_lt hr23_pos)
  have hu_bd : |u_ek q - u₃ q| ≤ C_u * ((z 2) ^ 2 + (z 3) ^ 2) := by
    rw [huek_eq, abs_mul, abs_of_pos hr23_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_lt hΩu_bd) (le_of_lt hr23_pos)
  exact r23_quotient_bound hr23_pos hc_X_pos hlo_Xek_pos
    (by positivity) (by positivity) (by positivity)
    hX_lo hX_hi hXek_lo hXek_hi hu_bd

private lemma local_mazur_bound_interior_axis4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {q₀ : Vec3} (hq₀_Q : q₀ ∈ S.toExterior.Q)
    (hZ0 : A.Z (spacetimePoint4 0 q₀) = 0) :
    let X : Vec3 → ℝ := fun q => killingNorm4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
    let X_ek : Vec3 → ℝ := fun q => ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)
    let u_ek : Vec3 → ℝ := fun q => ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)
    ∃ (V₀ : Set Vec3) (C₀ : ℝ),
      IsOpen V₀ ∧ q₀ ∈ V₀ ∧ 0 ≤ C₀ ∧
      ∀ q ∈ V₀ ∩ S.toExterior.Q,
        A.Z (spacetimePoint4 0 q) ≠ 0 →
          ((X_ek q - X q) ^ 2 + (u_ek q - G_tw.u₃ q) ^ 2) / (X q * X_ek q) ≤ C₀ := by
  intro X W₃ ρ X_ek u_ek
  let S₀ := S.toExterior
  let W₃_ext : Vec3 → ℝ := fun q =>
    orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
  obtain ⟨_, hW₃_ext_cd, hQ_sub_Wext, hXW_eq_Q⟩ := contDiffOn_X_ext_W₃_ext4 S A E_col
  have hdev_rat_Q := mazur_deviation_rat_on_Q4 S A E_col G_tw D_out W_pot
  exact by
      -- Case 2: Interior symmetry axis `q₀ ∈ Γ_plus ∪ Γ_minus`:
      have hz0_ne : W_pot.z_Weyl q₀ ≠ 0 := W_pot.axis_z_Weyl_ne_zero q₀ hq₀_Q hZ0
      have hZext0 : E_col.Z_ext (spacetimePoint4 0 q₀) = 0 := by
        rw [E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q₀).mpr hq₀_Q), hZ0]
      let W₀ : Set Vec3 :=
        if 0 < W_pot.z_Weyl q₀ then {q ∈ S₀.Q | 0 < W_pot.z_Weyl q}
        else {q ∈ S₀.Q | W_pot.z_Weyl q < 0}
      have hz_cont_Q : ContinuousOn W_pot.z_Weyl S₀.Q :=
        W_pot.z_Weyl_smooth.continuousOn.mono W_pot.Q_sub_W_ball'
      have hW₀_open : IsOpen W₀ := by
        dsimp only [W₀]; split_ifs
        · exact hz_cont_Q.isOpen_inter_preimage S₀.isOpen_Q isOpen_Ioi
        · exact hz_cont_Q.isOpen_inter_preimage S₀.isOpen_Q isOpen_Iio
      have hW₀_sub_Q : W₀ ⊆ S₀.Q := by
        intro q hq; dsimp only [W₀] at hq; split_ifs at hq <;> exact hq.1
      have hq₀_W₀ : q₀ ∈ W₀ := by
        dsimp only [W₀]; split_ifs with hpos
        · exact ⟨hq₀_Q, hpos⟩
        · exact ⟨hq₀_Q, lt_of_le_of_ne (not_lt.mp hpos) hz0_ne⟩
      have hW_nonneg_Q : ∀ q ∈ S₀.Q, 0 ≤ W₃_ext q := by
        intro q hq
        dsimp only [W₃_ext]
        rw [← (hXW_eq_Q q hq).2]
        by_cases hZq : A.Z (spacetimePoint4 0 q) = 0
        · rw [orbitAreaInvariant4_zero_of_Z_zero hZq]
        · exact le_of_lt (hdev_rat_Q q hq hZq).2.1
      have hsum_pos_W₀ : ∀ q ∈ W₀, 0 < W₃_ext q + (W_pot.z_Weyl q) ^ 2 := by
        intro q hq
        have hW_nn : 0 ≤ W₃_ext q := hW_nonneg_Q q (hW₀_sub_Q hq)
        have hz_ne : W_pot.z_Weyl q ≠ 0 := by
          dsimp only [W₀] at hq; split_ifs at hq
          · exact ne_of_gt hq.2
          · exact ne_of_lt hq.2
        have hz_sq_pos : 0 < (W_pot.z_Weyl q) ^ 2 := sq_pos_of_ne_zero hz_ne
        linarith
      obtain ⟨_, C, hV_sub_W₀⟩ :=
        exists_stationary_rot23_bochner_chart4 S A E_col (hQ_sub_Wext hq₀_Q) hZext0
          hW₀_open (hW₀_sub_Q.trans hQ_sub_Wext) hq₀_W₀
      obtain ⟨δ_X, c_X, hδX_pos, hδX_le, hc_X_pos, hX_quad⟩ :=
        rot23_axial_norm_quadratic_bounds4 S A E_col C
      -- Shrink `C.δ` to `δ₀ ∈ (0, min C.δ δ_X]` mapped into `stationaryCylinder4 C.V_q`:
      have hpre_Vq : IsOpen {z ∈ rot23Box4 C.δ | C.Φ_chart z ∈ stationaryCylinder4 C.V_q} :=
        C.Φ_chart_smooth.continuousOn.isOpen_inter_preimage (isOpen_rot23Box4 C.δ)
          (isOpen_stationaryCylinder4 C.V_q_open)
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hpre_Vq 0
        ⟨zero_mem_rot23Box4 C.δ_pos, by
          rw [C.Φ_chart_zero]
          exact (mem_stationaryCylinder4_spacetimePoint4 _ 0 q₀).mpr C.q₀_mem_V_q⟩
      let δ₀ : ℝ := min δ_X (r₀ / 2)
      have hδ₀_pos : 0 < δ₀ := lt_min hδX_pos (half_pos hr₀_pos)
      have hδ₀_le_X : δ₀ ≤ δ_X := min_le_left _ _
      have hδ₀_le_C : δ₀ ≤ C.δ := hδ₀_le_X.trans hδX_le
      have hB₀_sub_X : rot23Box4 δ₀ ⊆ rot23Box4 δ_X := fun z hz =>
        ⟨lt_of_lt_of_le hz.1 hδ₀_le_X, lt_of_lt_of_le hz.2.1 hδ₀_le_X,
         lt_of_lt_of_le hz.2.2 (pow_le_pow_left₀ (le_of_lt hδ₀_pos) hδ₀_le_X 2)⟩
      have hB₀_sub_C : rot23Box4 δ₀ ⊆ rot23Box4 C.δ := hB₀_sub_X.trans fun z hz =>
        ⟨lt_of_lt_of_le hz.1 hδX_le, lt_of_lt_of_le hz.2.1 hδX_le,
         lt_of_lt_of_le hz.2.2 (pow_le_pow_left₀ (le_of_lt hδX_pos) hδX_le 2)⟩
      have hΦ_maps_Vq : MapsTo C.Φ_chart (rot23Box4 δ₀) (stationaryCylinder4 C.V_q) :=
        fun z hz => (hr₀_sub (dist_zero_lt_of_mem_rot23Box4 hδ₀_pos hr₀_pos
          (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀_pos)) hz)).2
      let q_ch : Vec4 → Vec3 := fun z => spatialProj4 (C.Φ_chart z)
      have hq_ch_cd : ContDiffOn ℝ (⊤ : ℕ∞) q_ch (rot23Box4 δ₀) :=
        contDiff_spatialProj4.comp_contDiffOn (C.Φ_chart_smooth.mono hB₀_sub_C)
      have hq_ch_W₀ : ∀ z ∈ rot23Box4 δ₀, q_ch z ∈ W₀ :=
        fun z hz => hV_sub_W₀ (hΦ_maps_Vq hz)
      have hq_ch_Q : ∀ z ∈ rot23Box4 δ₀, q_ch z ∈ S₀.Q :=
        fun z hz => hW₀_sub_Q (hq_ch_W₀ z hz)
      have hq_ch_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ₀,
          q_ch (rot23Map4 θ z) = exteriorSpatialFlow3 S A θ (q_ch z) := by
        intro θ z hz
        dsimp only [q_ch]
        rw [C.equivariant_rot23 θ z (hB₀_sub_C hz)]
        have hx_E : C.Φ_chart z ∈ S₀.exteriorDomain := hq_ch_Q z hz
        rw [E_col.agrees_Φ_on_Q θ _ hx_E]
        exact spatialProj4_flow_eq_exteriorSpatialFlow3 S A θ hx_E
      -- Hadamard factorization of `W_ch z := W₃_ext (q_ch z)`:
      let W_ch : Vec4 → ℝ := fun z => W₃_ext (q_ch z)
      have hW_ch_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_ch (rot23Box4 δ₀) :=
        hW₃_ext_cd.comp hq_ch_cd fun z hz => hQ_sub_Wext (hq_ch_Q z hz)
      have hW_ch_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ₀, W_ch (rot23Map4 θ z) = W_ch z := by
        intro θ z hz
        have hx_ext : C.Φ_chart z ∈ stationaryCylinder4 E_col.W_ext :=
          C.Φ_chart_maps (hB₀_sub_C hz)
        have h1 := orbitAreaInvariant4_E_col_flow_eq S A E_col θ hx_ext
        dsimp only [W_ch, q_ch, W₃_ext]
        rw [C.equivariant_rot23 θ z (hB₀_sub_C hz),
            ← orbitAreaInvariant4_E_col_spacetimePoint4_zero_eq S A E_col
              (E_col.periodic_flow.flow_maps θ _ hx_ext),
            ← orbitAreaInvariant4_E_col_spacetimePoint4_zero_eq S A E_col hx_ext]
        exact h1
      have hW_ch_ax0 : ∀ z ∈ rot23Box4 δ₀, z 2 = 0 → z 3 = 0 → W_ch z = 0 := by
        intro z hz hz2 hz3
        have hZz : E_col.Z_ext (C.Φ_chart z) = 0 :=
          (C.axis_iff z (hB₀_sub_C hz)).mpr ⟨hz2, hz3⟩
        have hZ0_q : E_col.Z_ext (spacetimePoint4 0 (q_ch z)) = 0 := by
          dsimp only [q_ch]
          rw [Z_ext_spacetimePoint4_zero_eq S A E_col (C.Φ_chart_maps (hB₀_sub_C hz)), hZz]
        exact orbitAreaInvariant4_zero_of_Z_zero hZ0_q
      obtain ⟨_, Ω_W, _, hΩW_cd, hW_fac_all, hΩW_0_all⟩ :=
        rot23_hadamard_factorization4 hW_ch_cd hW_ch_rot hW_ch_ax0
      have hW_ch_fac : ∀ z ∈ rot23Box4 δ₀, W_ch z = ((z 2) ^ 2 + (z 3) ^ 2) * Ω_W z :=
        fun z hz => (hW_fac_all z hz).2.2
      have hΩW_0_pos : 0 < Ω_W 0 := by
        rw [(hΩW_0_all 0 (zero_mem_rot23Box4 hδ₀_pos) rfl rfl).2]
        have hlap : 0 < pderiv4 2 (pderiv4 2 W_ch) 0 + pderiv4 3 (pderiv4 3 W_ch) 0 :=
          laplacian_orbitArea_pos_at_interior_axis4 S A E_col hq₀_Q hZext0 C
        exact mul_pos (by norm_num) hlap
      -- Smoothness & Hadamard factorization of `F_X_ch` and `Δu_ch`:
      let z_ch : Vec4 → ℝ := fun z => W_pot.z_Weyl (q_ch z)
      have hz_ch_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_ch (rot23Box4 δ₀) :=
        W_pot.z_Weyl_smooth.comp hq_ch_cd fun z hz => W_pot.Q_sub_W_ball' (hq_ch_Q z hz)
      have hpair_maps : MapsTo (fun z => (W_ch z, z_ch z)) (rot23Box4 δ₀)
          {p : ℝ × ℝ | 0 < p.1 + p.2 ^ 2} :=
        fun z hz => hsum_pos_W₀ (q_ch z) (hq_ch_W₀ z hz)
      let F_X_ch : Vec4 → ℝ := fun z => ekXFactorW G_tw.M (W_ch z) (z_ch z)
      have hFX_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_X_ch (rot23Box4 δ₀) := by
        have heq : F_X_ch =
            ((fun p : ℝ × ℝ => ekXFactorW G_tw.M p.1 p.2) ∘ fun z => (W_ch z, z_ch z)) := by
          ext z; rfl
        rw [heq]
        exact (contDiffOn_ekXFactorW G_tw.M_pos).comp (hW_ch_cd.prodMk hz_ch_cd) hpair_maps
      have hq_ch_0 : q_ch 0 = q₀ := by
        dsimp only [q_ch]; rw [C.Φ_chart_zero, spatialProj4_spacetimePoint4]
      have hW_ch_0 : W_ch 0 = 0 := hW_ch_ax0 0 (zero_mem_rot23Box4 hδ₀_pos) rfl rfl
      have hFX_0_pos : 0 < F_X_ch 0 := by
        dsimp only [F_X_ch, z_ch]; rw [hW_ch_0, hq_ch_0]
        exact ekXFactorW_zero_pos G_tw.M_pos hz0_ne
      let Δu_ch : Vec4 → ℝ := fun z =>
        ekUW G_tw.M W_pot.a_W (W_ch z) (z_ch z) - G_tw.u₃ (q_ch z)
      have hΔu_cd : ContDiffOn ℝ (⊤ : ℕ∞) Δu_ch (rot23Box4 δ₀) := by
        have heq : (fun z => ekUW G_tw.M W_pot.a_W (W_ch z) (z_ch z)) =
            ((fun p : ℝ × ℝ => ekUW G_tw.M W_pot.a_W p.1 p.2) ∘ fun z => (W_ch z, z_ch z)) := by
          ext z; rfl
        change ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => (fun w => ekUW G_tw.M W_pot.a_W (W_ch w) (z_ch w)) z - G_tw.u₃ (q_ch z))
          (rot23Box4 δ₀)
        rw [heq]
        exact ((contDiffOn_ekUW G_tw.M_pos W_pot.a_W).comp (hW_ch_cd.prodMk hz_ch_cd) hpair_maps).sub
          (G_tw.u₃_smooth.comp hq_ch_cd fun z hz => E_col.Q_sub_W_ball (hq_ch_Q z hz))
      have hΔu_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ₀, Δu_ch (rot23Map4 θ z) = Δu_ch z := by
        intro θ z hz
        dsimp only [Δu_ch, z_ch]
        rw [hW_ch_rot θ z hz, hq_ch_rot θ z hz,
            W_pot.z_Weyl_invariant_Q θ (q_ch z) (hq_ch_Q z hz),
            G_tw.u₃_invariant_Q θ (q_ch z) (hq_ch_Q z hz)]
      have hΔu_ax0 : ∀ z ∈ rot23Box4 δ₀, z 2 = 0 → z 3 = 0 → Δu_ch z = 0 := by
        intro z hz hz2 hz3
        have hW0 : W_ch z = 0 := hW_ch_ax0 z hz hz2 hz3
        have hq_W₀ : q_ch z ∈ W₀ := hq_ch_W₀ z hz
        have hq_Q : q_ch z ∈ S₀.Q := hW₀_sub_Q hq_W₀
        have hAZ0_q : A.Z (spacetimePoint4 0 (q_ch z)) = 0 := by
          rw [← E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hq_Q)]
          dsimp only [q_ch]
          rw [Z_ext_spacetimePoint4_zero_eq S A E_col (C.Φ_chart_maps (hB₀_sub_C hz))]
          exact (C.axis_iff z (hB₀_sub_C hz)).mpr ⟨hz2, hz3⟩
        dsimp only [Δu_ch, z_ch]
        rw [hW0]
        dsimp only [W₀] at hq_W₀
        split_ifs at hq_W₀ with hpos
        · have hΓ : q_ch z ∈ W_pot.Γ_plus := by
            rw [W_pot.Γ_plus_def]; exact ⟨hq_Q, hAZ0_q, hq_W₀.2⟩
          rw [ekUW_zero_pos_axis G_tw.M W_pot.a_W hq_W₀.2, W_pot.u₃_on_Γ_plus _ hΓ, sub_self]
        · have hΓ : q_ch z ∈ W_pot.Γ_minus := by
            rw [W_pot.Γ_minus_def]; exact ⟨hq_Q, hAZ0_q, hq_W₀.2⟩
          rw [ekUW_zero_neg_axis G_tw.M W_pot.a_W hq_W₀.2, W_pot.u₃_on_Γ_minus _ hΓ, sub_self]
      obtain ⟨_, Ω_u, _, hΩu_cd, hΔu_fac_all, _⟩ :=
        rot23_hadamard_factorization4 hΔu_cd hΔu_rot hΔu_ax0
      have hΔu_fac : ∀ z ∈ rot23Box4 δ₀, Δu_ch z = ((z 2) ^ 2 + (z 3) ^ 2) * Ω_u z :=
        fun z hz => (hΔu_fac_all z hz).2.2
      refine local_mazur_bound_of_rot23_chart_factors4 S A E_col rfl C
        hδ₀_pos hδ₀_le_C hc_X_pos hΩW_cd hFX_cd hΩu_cd hΩW_0_pos hFX_0_pos
        fun z hz_B₀ hq_Q _ hZ_ne => ?_
      obtain ⟨_, hW_p, _, _⟩ := hdev_rat_Q (q_ch z) hq_Q hZ_ne
      have hXq_eq : X (q_ch z) = killingNorm4 E_col.Z_ext S₀.g (spacetimePoint4 0 (q_ch z)) :=
        (hXW_eq_Q (q_ch z) hq_Q).1
      obtain ⟨hX_lo, hX_hi⟩ := hX_quad z (hB₀_sub_X hz_B₀)
      rw [← hXq_eq] at hX_lo hX_hi
      have hW_p' : 0 < W₃ (q_ch z) := hW_p
      have hW_eq_ch : W₃ (q_ch z) = W_ch z := (hXW_eq_Q (q_ch z) hq_Q).2
      have hXek_eq : X_ek (q_ch z) = ((z 2) ^ 2 + (z 3) ^ 2) * (Ω_W z * F_X_ch z) := by
        dsimp only [X_ek, ρ]
        rw [ekErnstX_sqrt_eq_mul_ekXFactorW G_tw.M (le_of_lt hW_p') (W_pot.z_Weyl (q_ch z)),
            hW_eq_ch]
        change W_ch z * F_X_ch z = _
        rw [hW_ch_fac z hz_B₀]; ring
      have huek_eq : u_ek (q_ch z) - G_tw.u₃ (q_ch z) = ((z 2) ^ 2 + (z 3) ^ 2) * Ω_u z := by
        have hsum_q : 0 < W₃ (q_ch z) + (W_pot.z_Weyl (q_ch z)) ^ 2 := by
          rw [hW_eq_ch]; exact hsum_pos_W₀ (q_ch z) (hq_ch_W₀ z hz_B₀)
        dsimp only [u_ek, ρ]
        rw [ekErnstU_sqrt_eq_ekUW G_tw.M W_pot.a_W (le_of_lt hW_p') hsum_q, hW_eq_ch]
        exact hΔu_fac z hz_B₀
      exact ⟨hX_lo, hX_hi, hXek_eq, huek_eq⟩

private lemma local_mazur_bound_off_axis4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {q₀ : Vec3} (hq₀_Q : q₀ ∈ S.toExterior.Q)
    (hZ0 : A.Z (spacetimePoint4 0 q₀) ≠ 0) :
    let X : Vec3 → ℝ := fun q => killingNorm4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
    let X_ek : Vec3 → ℝ := fun q => ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)
    let u_ek : Vec3 → ℝ := fun q => ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)
    ∃ (V₀ : Set Vec3) (C₀ : ℝ),
      IsOpen V₀ ∧ q₀ ∈ V₀ ∧ 0 ≤ C₀ ∧
      ∀ q ∈ V₀ ∩ S.toExterior.Q,
        A.Z (spacetimePoint4 0 q) ≠ 0 →
          ((X_ek q - X q) ^ 2 + (u_ek q - G_tw.u₃ q) ^ 2) / (X q * X_ek q) ≤ C₀ := by
  intro X W₃ ρ X_ek u_ek
  let S₀ := S.toExterior
  let X_ext : Vec3 → ℝ := fun q => killingNorm4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
  let W₃_ext : Vec3 → ℝ := fun q =>
    orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
  obtain ⟨hX_ext_cd, hW₃_ext_cd, hQ_sub_Wext, hXW_eq_Q⟩ := contDiffOn_X_ext_W₃_ext4 S A E_col
  have hdev_rat_Q := mazur_deviation_rat_on_Q4 S A E_col G_tw D_out W_pot
  obtain ⟨_, hW0_p, hXek0_p, _⟩ := hdev_rat_Q q₀ hq₀_Q hZ0
  let R_int : Vec3 → ℝ := fun q =>
    ((X_ek q - X_ext q) ^ 2 + (u_ek q - G_tw.u₃ q) ^ 2) / (X_ext q * X_ek q)
  have hX0_ext_p : 0 < X_ext q₀ := by
    dsimp only [X_ext]; rw [← (hXW_eq_Q q₀ hq₀_Q).1]; exact (hdev_rat_Q q₀ hq₀_Q hZ0).1
  have hQ_nhds : S₀.Q ∈ nhds q₀ := S₀.isOpen_Q.mem_nhds hq₀_Q
  have hW_ca : ContinuousAt W₃_ext q₀ :=
    (hW₃_ext_cd.mono hQ_sub_Wext).continuousOn.continuousAt hQ_nhds
  have hX_ca : ContinuousAt X_ext q₀ :=
    (hX_ext_cd.mono hQ_sub_Wext).continuousOn.continuousAt hQ_nhds
  have hz_ca : ContinuousAt W_pot.z_Weyl q₀ :=
    (W_pot.z_Weyl_smooth.mono W_pot.Q_sub_W_ball').continuousOn.continuousAt hQ_nhds
  have hu_ca : ContinuousAt G_tw.u₃ q₀ :=
    (G_tw.u₃_smooth.mono E_col.Q_sub_W_ball).continuousOn.continuousAt hQ_nhds
  have hρ_ca : ContinuousAt ρ q₀ := by
    have hev : ρ =ᶠ[nhds q₀] fun q => Real.sqrt (W₃_ext q) := by
      filter_upwards [hQ_nhds] with q hq; dsimp only [ρ, W₃, W₃_ext]; rw [(hXW_eq_Q q hq).2]
    exact (ContinuousAt.comp (g := Real.sqrt) Real.continuous_sqrt.continuousAt hW_ca).congr hev.symm
  let P_weyl : Vec3 → ℝ × ℝ := fun q => (ρ q, W_pot.z_Weyl q)
  have hP_ca : ContinuousAt P_weyl q₀ := hρ_ca.prodMk_nhds hz_ca
  have hp_whp : P_weyl q₀ ∈ weylHalfPlane := Real.sqrt_pos.mpr hW0_p
  have hwhp_nhds : weylHalfPlane ∈ nhds (P_weyl q₀) :=
    isOpen_weylHalfPlane.mem_nhds hp_whp
  have hXek_ca : ContinuousAt X_ek q₀ :=
    ContinuousAt.comp (f := P_weyl)
      ((contDiffOn_ekErnstX G_tw.M_pos).continuousOn.continuousAt hwhp_nhds) hP_ca
  have huek_ca : ContinuousAt u_ek q₀ :=
    ContinuousAt.comp (f := P_weyl)
      ((contDiffOn_ekErnstU G_tw.M_pos W_pot.a_W).continuousOn.continuousAt hwhp_nhds) hP_ca
  have hR_ca : ContinuousAt R_int q₀ :=
    (((hXek_ca.sub hX_ca).pow 2).add ((huek_ca.sub hu_ca).pow 2)).div
      (hX_ca.mul hXek_ca) (ne_of_gt (mul_pos hX0_ext_p hXek0_p))
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
    (hR_ca.eventually (gt_mem_nhds (by linarith : R_int q₀ < R_int q₀ + 1)))
  refine ⟨Metric.ball q₀ r₀, max 0 (R_int q₀ + 1), Metric.isOpen_ball,
    Metric.mem_ball_self hr₀_pos, le_max_left _ _, fun q ⟨hq_b, hq_Q⟩ _ => ?_⟩
  have heq : ((X_ek q - X q) ^ 2 + (u_ek q - G_tw.u₃ q) ^ 2) / (X q * X_ek q) = R_int q := by
    dsimp only [R_int, X, X_ext]; rw [(hXW_eq_Q q hq_Q).1]
  rw [heq]
  exact le_trans (le_of_lt (hr₀_sub hq_b)) (le_max_right _ _)

private lemma z_Weyl_const_along_ext_orbit4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {x : Vec4} (hx_ext : x ∈ stationaryCylinder4 E_col.W_ext)
    (hy_wb' : ∀ τ : ℝ, E_col.Φ_ext τ x ∈ stationaryCylinder4 W_pot.W_ball')
    (hW_pos : ∀ τ : ℝ,
      0 < orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g
        (spacetimePoint4 0 (spatialProj4 (E_col.Φ_ext τ x))))
    (θ : ℝ) :
    W_pot.z_Weyl (spatialProj4 (E_col.Φ_ext θ x)) = W_pot.z_Weyl (spatialProj4 x) := by
  let S₀ := S.toExterior
  let z₄ : Vec4 → ℝ := fun y => W_pot.z_Weyl (spatialProj4 y)
  have hz₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) z₄ (stationaryCylinder4 W_pot.W_ball') :=
    W_pot.z_Weyl_smooth.comp
      (s := stationaryCylinder4 W_pot.W_ball') (t := W_pot.W_ball')
      contDiff_spatialProj4.contDiffOn fun _ hy => hy
  have hd_z0 : ∀ τ : ℝ, HasDerivAt (fun t : ℝ => z₄ (E_col.Φ_ext t x)) 0 τ := by
    intro τ
    let y := E_col.Φ_ext τ x
    have hz₄_d : DifferentiableAt ℝ z₄ y :=
      ((hz₄_cd.contDiffAt ((isOpen_stationaryCylinder4 W_pot.W_ball'_open).mem_nhds
        (hy_wb' τ))).of_le one_le_coe_top').differentiableAt one_ne_zero
    have hfl_hd : ∀ μ : Fin 4,
        HasDerivAt (fun t : ℝ => E_col.Φ_ext t x μ) (E_col.Z_ext y μ) τ :=
      hasDerivAt_E_col_flow_coord4 S A E_col hx_ext τ
    refine (hasDerivAt_comp_vec4_curve hz₄_d hfl_hd).congr_deriv ?_
    have hsum : (∑ μ : Fin 4, E_col.Z_ext y μ * pderiv4 μ z₄ y) =
        D_out.ε_z * ∑ μ : Fin 4,
          E_col.Z_ext y μ * weylConjugateOneForm4 S₀.g stationaryVec4 E_col.Z_ext y μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [W_pot.z_Weyl_pderiv4 y (hy_wb' τ) (hW_pos τ) μ]; ring
    rw [hsum, weylConjugateOneForm4_self_Z_zero, mul_zero]
  have hz_const := is_const_of_deriv_eq_zero (fun τ => (hd_z0 τ).differentiableAt)
    (fun τ => (hd_z0 τ).deriv) θ 0
  dsimp only [z₄] at hz_const
  rwa [E_col.periodic_flow.flow_zero x hx_ext] at hz_const

private lemma local_mazur_bound_horizon_pole4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {q₀ w₀ : Vec3} (hw₀ : w₀ ∈ unitSphere3) (hq₀_eq : S.toExterior.Ψ₃ w₀ = q₀)
    (hgen0 : S.toExterior.sphereGen3 w₀ = 0) :
    let X : Vec3 → ℝ := fun q => killingNorm4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
    let X_ek : Vec3 → ℝ := fun q => ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)
    let u_ek : Vec3 → ℝ := fun q => ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)
    ∃ (V₀ : Set Vec3) (C₀ : ℝ),
      IsOpen V₀ ∧ q₀ ∈ V₀ ∧ 0 ≤ C₀ ∧
      ∀ q ∈ V₀ ∩ S.toExterior.Q,
        A.Z (spacetimePoint4 0 q) ≠ 0 →
          ((X_ek q - X q) ^ 2 + (u_ek q - G_tw.u₃ q) ^ 2) / (X q * X_ek q) ≤ C₀ := by
  intro X W₃ ρ X_ek u_ek
  let S₀ := S.toExterior
  let W₃_ext : Vec3 → ℝ := fun q =>
    orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
  obtain ⟨_, _, _, hXW_eq_Q⟩ := contDiffOn_X_ext_W₃_ext4 S A E_col
  exact by
    have hq₀_H' : q₀ ∈ S₀.horizonSection3 := ⟨w₀, hw₀, hq₀_eq⟩
    obtain ⟨W_hor, σ_3, W_til₃, Z_til₃, c_hor, H_til,
      hWhor_open, hWhor_sub_Winv, hWhor_sub_Wball', hH_sub_Whor, hWhor_flow,
      hσ3_cd, hσ3_flow, hQ_iff_σ, hH_iff_σ,
      hW_til₃_cd, hW₃_fac, hW_til₃_hor, hW_til₃_flow, hW_til₃_axis0,
      hZ_til₃_cd, hz_Weyl_fac, hZ_til₃_hor,
      hc_hor_cd, hH_til_cd, hW_til₃_decomp, hpole_vals⟩ :=
      exists_horizon_ernst_collar_factorization4 S A E_col G_tw D_out W_pot
    change ∀ q ∈ W_hor, W₃_ext q = (σ_3 q) ^ 2 * W_til₃ q at hW₃_fac
    have hq₀_hor : q₀ ∈ W_hor := hH_sub_Whor hq₀_H'
    have hWhor_sub_ext : W_hor ⊆ E_col.W_ext :=
      fun _ hq => E_col.W_ext_eq ▸ Or.inl (hWhor_sub_Winv hq)
    have hWhor_sub_ball : W_hor ⊆ E_col.W_ball :=
      hWhor_sub_Wball'.trans W_pot.W_ball'_sub_W_ball
    let P_hor : Vec3 → ℝ × ℝ × ℝ := fun q => (σ_3 q, W_til₃ q, Z_til₃ q)
    have hP_hor_cd : ContDiffOn ℝ (⊤ : ℕ∞) P_hor W_hor :=
      hσ3_cd.prodMk (hW_til₃_cd.prodMk hZ_til₃_cd)
    have hP_q₀ : P_hor q₀ = (0, 4 * (1 - (W_pot.y_W w₀) ^ 2), 2 * W_pot.y_W w₀) := by
      dsimp only [P_hor]
      rw [(hH_iff_σ q₀ hq₀_hor).mp hq₀_H', ← hq₀_eq, hW_til₃_hor w₀ hw₀, hZ_til₃_hor w₀ hw₀]
    obtain ⟨hP0_dom, hFX0_hor, _⟩ :=
      ekHor_on_horizon_vals G_tw.M_pos W_pot.a_W (W_pot.y_W w₀)
    have hPq₀_dom : P_hor q₀ ∈ ekHorDom G_tw.M := by rw [hP_q₀]; exact hP0_dom
    exact by
      -- Case 4: `κ = 0` horizon–axis pole corner (`w₀ = w_plus ∨ w₀ = w_minus`, `y_W w₀ = ±1`):
      have hy_cases : W_pot.y_W w₀ = 1 ∨ W_pot.y_W w₀ = -1 := by
        rcases (W_pot.sphere_gen_zero_iff_eq_poles w₀ hw₀).mp hgen0 with rfl | rfl
        · exact Or.inl W_pot.y_W_w_plus
        · exact Or.inr W_pot.y_W_w_minus
      have hZt0_ne : Z_til₃ q₀ ≠ 0 := by
        rw [← hq₀_eq, hZ_til₃_hor w₀ hw₀]
        rcases hy_cases with hy | hy <;> rw [hy] <;> norm_num
      have hZext0_q₀ : E_col.Z_ext (spacetimePoint4 0 q₀) = 0 := by
        rw [E_col.agrees_Z_on_W_inv _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q₀).mpr
          (hWhor_sub_Winv hq₀_hor)), ← hq₀_eq]
        exact Z_col_horizon_pole_zero4 S₀ hw₀ hgen0
      let W_dom : Set Vec3 := {q ∈ W_hor | P_hor q ∈ ekHorDom G_tw.M}
      have hWdom_open : IsOpen W_dom :=
        hP_hor_cd.continuousOn.isOpen_inter_preimage hWhor_open (isOpen_ekHorDom G_tw.M)
      let W₀ : Set Vec3 :=
        if 0 < Z_til₃ q₀ then {q ∈ W_dom | 0 < Z_til₃ q}
        else {q ∈ W_dom | Z_til₃ q < 0}
      have hW₀_open : IsOpen W₀ := by
        have hZc := (hZ_til₃_cd.mono (fun _ h => h.1 : W_dom ⊆ W_hor)).continuousOn
        dsimp only [W₀]; split_ifs
        · exact hZc.isOpen_inter_preimage hWdom_open isOpen_Ioi
        · exact hZc.isOpen_inter_preimage hWdom_open isOpen_Iio
      have hW₀_sub_dom : W₀ ⊆ W_dom := by
        intro q hq; dsimp only [W₀] at hq; split_ifs at hq <;> exact hq.1
      have hW₀_sub_hor : W₀ ⊆ W_hor := fun _ hq => (hW₀_sub_dom hq).1
      have hq₀_W₀ : q₀ ∈ W₀ := by
        dsimp only [W₀]; split_ifs with hpos
        · exact ⟨⟨hq₀_hor, hPq₀_dom⟩, hpos⟩
        · exact ⟨⟨hq₀_hor, hPq₀_dom⟩, lt_of_le_of_ne (not_lt.mp hpos) hZt0_ne⟩
      have hq₀_rw : q₀ = S₀.Ψ₃ w₀ := hq₀_eq.symm
      rw [hq₀_rw] at hq₀_W₀ hZext0_q₀
      obtain ⟨_, C, hV_sub_W₀⟩ :=
        exists_stationary_rot23_bochner_chart4 S A E_col
          (hWhor_sub_ext (hW₀_sub_hor hq₀_W₀)) hZext0_q₀
          hW₀_open (hW₀_sub_hor.trans hWhor_sub_ext) hq₀_W₀
      obtain ⟨δ_X, c_X, hδX_pos, hδX_le, hc_X_pos, hX_quad⟩ :=
        rot23_axial_norm_quadratic_bounds4 S A E_col C
      -- Shrink `C.δ` to `δ₀ ∈ (0, min C.δ δ_X]` mapped into `stationaryCylinder4 C.V_q`:
      have hpre_Vq : IsOpen {z ∈ rot23Box4 C.δ | C.Φ_chart z ∈ stationaryCylinder4 C.V_q} :=
        C.Φ_chart_smooth.continuousOn.isOpen_inter_preimage (isOpen_rot23Box4 C.δ)
          (isOpen_stationaryCylinder4 C.V_q_open)
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hpre_Vq 0
        ⟨zero_mem_rot23Box4 C.δ_pos, by
          rw [C.Φ_chart_zero]
          exact (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr C.q₀_mem_V_q⟩
      let δ₀ : ℝ := min δ_X (r₀ / 2)
      have hδ₀_pos : 0 < δ₀ := lt_min hδX_pos (half_pos hr₀_pos)
      have hδ₀_le_X : δ₀ ≤ δ_X := min_le_left _ _
      have hδ₀_le_C : δ₀ ≤ C.δ := hδ₀_le_X.trans hδX_le
      have hB₀_sub_X : rot23Box4 δ₀ ⊆ rot23Box4 δ_X := fun z hz =>
        ⟨lt_of_lt_of_le hz.1 hδ₀_le_X, lt_of_lt_of_le hz.2.1 hδ₀_le_X,
         lt_of_lt_of_le hz.2.2 (pow_le_pow_left₀ (le_of_lt hδ₀_pos) hδ₀_le_X 2)⟩
      have hB₀_sub_C : rot23Box4 δ₀ ⊆ rot23Box4 C.δ := hB₀_sub_X.trans fun z hz =>
        ⟨lt_of_lt_of_le hz.1 hδX_le, lt_of_lt_of_le hz.2.1 hδX_le,
         lt_of_lt_of_le hz.2.2 (pow_le_pow_left₀ (le_of_lt hδX_pos) hδX_le 2)⟩
      have hΦ_maps_Vq : MapsTo C.Φ_chart (rot23Box4 δ₀) (stationaryCylinder4 C.V_q) :=
        fun z hz => (hr₀_sub (dist_zero_lt_of_mem_rot23Box4 hδ₀_pos hr₀_pos
          (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀_pos)) hz)).2
      let q_ch : Vec4 → Vec3 := fun z => spatialProj4 (C.Φ_chart z)
      have hq_ch_cd : ContDiffOn ℝ (⊤ : ℕ∞) q_ch (rot23Box4 δ₀) :=
        contDiff_spatialProj4.comp_contDiffOn (C.Φ_chart_smooth.mono hB₀_sub_C)
      have hq_ch_W₀ : ∀ z ∈ rot23Box4 δ₀, q_ch z ∈ W₀ :=
        fun z hz => hV_sub_W₀ (hΦ_maps_Vq hz)
      have hq_ch_hor : ∀ z ∈ rot23Box4 δ₀, q_ch z ∈ W_hor :=
        fun z hz => hW₀_sub_hor (hq_ch_W₀ z hz)
      -- Hadamard factorization of `W_til_ch z := W_til₃ (q_ch z)`:
      let W_til_ch : Vec4 → ℝ := fun z => W_til₃ (q_ch z)
      have hWtil_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_til_ch (rot23Box4 δ₀) :=
        hW_til₃_cd.comp hq_ch_cd hq_ch_hor
      have hWtil_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ₀, W_til_ch (rot23Map4 θ z) = W_til_ch z := by
        intro θ z hz
        dsimp only [W_til_ch, q_ch]
        rw [C.equivariant_rot23 θ z (hB₀_sub_C hz)]
        exact hW_til₃_flow θ (C.Φ_chart z) (hq_ch_hor z hz)
      have hWtil_ax0 : ∀ z ∈ rot23Box4 δ₀, z 2 = 0 → z 3 = 0 → W_til_ch z = 0 := by
        intro z hz hz2 hz3
        have hZz : E_col.Z_ext (C.Φ_chart z) = 0 :=
          (C.axis_iff z (hB₀_sub_C hz)).mpr ⟨hz2, hz3⟩
        have hZ0_q : E_col.Z_ext (spacetimePoint4 0 (q_ch z)) = 0 := by
          dsimp only [q_ch]
          rw [Z_ext_spacetimePoint4_zero_eq S A E_col (C.Φ_chart_maps (hB₀_sub_C hz)), hZz]
        exact hW_til₃_axis0 (q_ch z) (hq_ch_hor z hz) hZ0_q
      obtain ⟨_, Ω_Wt, _, hΩWt_cd, hWtil_fac_all, hΩWt_0_all⟩ :=
        rot23_hadamard_factorization4 hWtil_cd hWtil_rot hWtil_ax0
      have hWtil_fac : ∀ z ∈ rot23Box4 δ₀, W_til_ch z = ((z 2) ^ 2 + (z 3) ^ 2) * Ω_Wt z :=
        fun z hz => (hWtil_fac_all z hz).2.2
      have hΩWt_0_pos : 0 < Ω_Wt 0 := by
        rw [(hΩWt_0_all 0 (zero_mem_rot23Box4 hδ₀_pos) rfl rfl).2]
        obtain ⟨hc_p, hH_p⟩ := hpole_vals w₀ hw₀ hgen0
        have hlap : 0 < pderiv4 2 (pderiv4 2 W_til_ch) 0 + pderiv4 3 (pderiv4 3 W_til_ch) 0 :=
          laplacian_tildeW_pos_at_horizon_pole4 S A E_col G_tw.M_pos
            hWhor_open hWhor_sub_Winv hσ3_cd hσ3_flow hH_iff_σ hW_til₃_cd hc_hor_cd hH_til_cd
            hW_til₃_decomp hw₀ hc_p hH_p C (hV_sub_W₀.trans hW₀_sub_hor)
        exact mul_pos (by norm_num) hlap
      -- Rescaled `F_hor_ch` and `U_hor_ch` on `rot23Box4 δ₀`:
      let σ_ch : Vec4 → ℝ := fun z => σ_3 (q_ch z)
      let Z_til_ch : Vec4 → ℝ := fun z => Z_til₃ (q_ch z)
      have hP_ch_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => P_hor (q_ch z)) (rot23Box4 δ₀) :=
        hP_hor_cd.comp hq_ch_cd hq_ch_hor
      have hP_ch_maps : MapsTo (fun z => P_hor (q_ch z)) (rot23Box4 δ₀) (ekHorDom G_tw.M) :=
        fun z hz => (hW₀_sub_dom (hq_ch_W₀ z hz)).2
      let F_hor_ch : Vec4 → ℝ := fun z => ekHorXFactor G_tw.M (σ_ch z) (W_til_ch z) (Z_til_ch z)
      have hFhor_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_hor_ch (rot23Box4 δ₀) := by
        have heq : F_hor_ch =
            ((fun p : ℝ × ℝ × ℝ => ekHorXFactor G_tw.M p.1 p.2.1 p.2.2) ∘
              fun z => P_hor (q_ch z)) := by
          ext z; rfl
        rw [heq]
        exact (contDiffOn_ekHorXFactor G_tw.M_pos).comp hP_ch_cd hP_ch_maps
      have hq_ch_0 : q_ch 0 = S₀.Ψ₃ w₀ := by
        dsimp only [q_ch]; rw [C.Φ_chart_zero, spatialProj4_spacetimePoint4]
      have hFhor_0_pos : 0 < F_hor_ch 0 := by
        change 0 < ekHorXFactor G_tw.M (P_hor (q_ch 0)).1 (P_hor (q_ch 0)).2.1 (P_hor (q_ch 0)).2.2
        rw [hq_ch_0, ← hq₀_rw, hP_q₀, hFX0_hor]
        have hM_pos := G_tw.M_pos
        positivity
      -- Shrink `δ₀` to `δ_a ∈ (0, δ₀]` so `Ω_Wt > Ω_Wt 0 / 2 > 0` and `F_hor_ch` is bounded:
      have hB₀_nhds : rot23Box4 δ₀ ∈ nhds (0 : Vec4) :=
        (isOpen_rot23Box4 δ₀).mem_nhds (zero_mem_rot23Box4 hδ₀_pos)
      have hev_a : ∀ᶠ z in nhds (0 : Vec4),
          z ∈ rot23Box4 δ₀ ∧
          Ω_Wt 0 / 2 < Ω_Wt z ∧ Ω_Wt z < 2 * Ω_Wt 0 ∧
          F_hor_ch 0 / 2 < F_hor_ch z ∧ F_hor_ch z < 2 * F_hor_ch 0 := by
        have hcW := hΩWt_cd.continuousOn.continuousAt hB₀_nhds
        have hcF := hFhor_cd.continuousOn.continuousAt hB₀_nhds
        filter_upwards [hB₀_nhds,
          hcW.eventually (lt_mem_nhds (half_lt_self hΩWt_0_pos)),
          hcW.eventually (gt_mem_nhds (by linarith : Ω_Wt 0 < 2 * Ω_Wt 0)),
          hcF.eventually (lt_mem_nhds (half_lt_self hFhor_0_pos)),
          hcF.eventually (gt_mem_nhds (by linarith : F_hor_ch 0 < 2 * F_hor_ch 0))]
          with z h1 h2 h3 h4 h5
        exact ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨r_a, hr_a_pos, hr_a_sub⟩ := Metric.mem_nhds_iff.mp hev_a
      let δ_a : ℝ := min δ₀ (r_a / 2)
      have hδ_a_pos : 0 < δ_a := lt_min hδ₀_pos (half_pos hr_a_pos)
      have hδ_a_le : δ_a ≤ δ₀ := min_le_left _ _
      have hBa_ball : ∀ z ∈ rot23Box4 δ_a, dist z 0 < r_a :=
        fun _ hz => dist_zero_lt_of_mem_rot23Box4 hδ_a_pos hr_a_pos
          (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_a_pos)) hz
      have hBa_sub_0 : rot23Box4 δ_a ⊆ rot23Box4 δ₀ := fun z hz => (hr_a_sub (hBa_ball z hz)).1
      -- Prove `rot23Map4`-invariance of `σ_ch` and `Z_til_ch` on `rot23Box4 δ_a`:
      have hWhor_ext_flow : ∀ τ : ℝ, ∀ x ∈ stationaryCylinder4 W_hor,
          E_col.Φ_ext τ x ∈ stationaryCylinder4 W_hor := by
        intro τ x hx
        have hx_Winv : x ∈ stationaryCylinder4 E_col.W_inv := hWhor_sub_Winv hx
        have hx_col : x ∈ stationaryCylinder4 S₀.W_col :=
          (E_col.W_inv_sub.trans A.W_col'_sub) hx_Winv
        change spatialProj4 (E_col.Φ_ext τ x) ∈ W_hor
        rw [E_col.agrees_Φ_on_W_inv τ x hx_Winv, S₀.spatialProj4_Φ_col τ hx_col]
        exact hWhor_flow τ (spatialProj4 x) hx
      have hsp_ext_eq : ∀ τ : ℝ, ∀ x ∈ stationaryCylinder4 W_hor,
          spatialProj4 (E_col.Φ_ext τ x) = S₀.spatialFlow3 τ (spatialProj4 x) := by
        intro τ x hx
        have hx_Winv : x ∈ stationaryCylinder4 E_col.W_inv := hWhor_sub_Winv hx
        have hx_col : x ∈ stationaryCylinder4 S₀.W_col :=
          (E_col.W_inv_sub.trans A.W_col'_sub) hx_Winv
        rw [E_col.agrees_Φ_on_W_inv τ x hx_Winv, S₀.spatialProj4_Φ_col τ hx_col]
      have hσ_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ_a, σ_ch (rot23Map4 θ z) = σ_ch z := by
        intro θ z hz
        have hz₀ := hBa_sub_0 hz
        dsimp only [σ_ch, q_ch]
        rw [C.equivariant_rot23 θ z (hB₀_sub_C hz₀),
            hsp_ext_eq θ (C.Φ_chart z) (hq_ch_hor z hz₀)]
        exact hσ3_flow θ (q_ch z) (hq_ch_hor z hz₀)
      have hZtil_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ_a, Z_til_ch (rot23Map4 θ z) = Z_til_ch z := by
        intro θ z hz
        have hz₀ := hBa_sub_0 hz
        by_cases hr0 : (z 2) ^ 2 + (z 3) ^ 2 = 0
        · obtain ⟨hz2, hz3⟩ := eq_zero_of_add_sq_eq_zero hr0
          rw [rot23Map4_fix_of_zero hz2 hz3 θ]
        · have hr_pos : 0 < (z 2) ^ 2 + (z 3) ^ 2 :=
            lt_of_le_of_ne (by positivity) (Ne.symm hr0)
          by_cases hσ0 : σ_ch z = 0
          · obtain ⟨w, hw, hw_eq⟩ : q_ch z ∈ S₀.horizonSection3 :=
              (hH_iff_σ (q_ch z) (hq_ch_hor z hz₀)).mpr hσ0
            dsimp only [Z_til_ch, q_ch]
            rw [C.equivariant_rot23 θ z (hB₀_sub_C hz₀),
                hsp_ext_eq θ (C.Φ_chart z) (hq_ch_hor z hz₀)]
            change Z_til₃ (S₀.spatialFlow3 θ (q_ch z)) = Z_til₃ (q_ch z)
            rw [← hw_eq]
            have hfl_hor : S₀.spatialFlow3 θ (S₀.Ψ₃ w) = S₀.Ψ₃ (S₀.sphereFlow3 θ w) := by
              have hsh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
              have h1 := congr_arg spatialProj4 (S₀.Φ_col_horizonEmbed4 θ hsh)
              rw [S₀.spatialProj4_Φ_col θ (S₀.horizonEmbed4_maps_collar hsh),
                  S₀.spatialProj4_horizonEmbed4, S₀.spatialProj4_horizonEmbed4] at h1
              exact h1
            rw [hfl_hor, hZ_til₃_hor _ (S₀.sphereFlow3_preserves_unitSphere3 θ hw),
                hZ_til₃_hor w hw, W_pot.y_W_def, W_pot.y_W_def, G_tw.y_S_invariant θ w hw]
          · let x := C.Φ_chart z
            have hx_hor : x ∈ stationaryCylinder4 W_hor := hq_ch_hor z hz₀
            have hz_const : W_pot.z_Weyl (spatialProj4 (E_col.Φ_ext θ x)) =
                W_pot.z_Weyl (spatialProj4 x) := by
              refine z_Weyl_const_along_ext_orbit4 S A E_col G_tw D_out W_pot
                (hWhor_sub_ext hx_hor) (fun τ => hWhor_sub_Wball' (hWhor_ext_flow τ x hx_hor))
                (fun τ => ?_) θ
              let y := E_col.Φ_ext τ x
              have hy_hor : y ∈ stationaryCylinder4 W_hor := hWhor_ext_flow τ x hx_hor
              have hz_rot_a : rot23Map4 τ z ∈ rot23Box4 δ_a := rot23Map4_mem_rot23Box4 τ hz
              have hΩ_pos : 0 < Ω_Wt (rot23Map4 τ z) :=
                lt_trans (half_pos hΩWt_0_pos) (hr_a_sub (hBa_ball _ hz_rot_a)).2.1
              have hr_rot : ((rot23Map4 τ z) 2) ^ 2 + ((rot23Map4 τ z) 3) ^ 2 =
                  (z 2) ^ 2 + (z 3) ^ 2 := by
                simp only [rot23Map4, Matrix.cons_val_two, Matrix.cons_val_three,
                  Matrix.tail_cons, Matrix.head_cons]
                linear_combination ((z 2) ^ 2 + (z 3) ^ 2) * (Real.sin_sq_add_cos_sq τ)
              have hWt_y : W_til₃ (spatialProj4 y) =
                  ((z 2) ^ 2 + (z 3) ^ 2) * Ω_Wt (rot23Map4 τ z) := by
                have h1 : spatialProj4 y = q_ch (rot23Map4 τ z) := by
                  dsimp only [y, x, q_ch]; rw [C.equivariant_rot23 τ z (hB₀_sub_C hz₀)]
                rw [h1]
                change W_til_ch (rot23Map4 τ z) = _
                rw [hWtil_fac (rot23Map4 τ z) (hBa_sub_0 hz_rot_a), hr_rot]
              have hσ_y : σ_3 (spatialProj4 y) = σ_ch z := by
                rw [hsp_ext_eq τ x hx_hor]; exact hσ3_flow τ (q_ch z) hx_hor
              change 0 < W₃_ext (spatialProj4 y)
              rw [hW₃_fac (spatialProj4 y) hy_hor, hσ_y, hWt_y]
              exact mul_pos (sq_pos_of_ne_zero hσ0) (mul_pos hr_pos hΩ_pos)
            have hrot_a : rot23Map4 θ z ∈ rot23Box4 δ_a := rot23Map4_mem_rot23Box4 θ hz
            have hq_rot : q_ch (rot23Map4 θ z) = spatialProj4 (E_col.Φ_ext θ x) := by
              dsimp only [q_ch, x]; rw [C.equivariant_rot23 θ z (hB₀_sub_C hz₀)]
            have hz_fac1 := hz_Weyl_fac (q_ch (rot23Map4 θ z)) (hq_ch_hor _ (hBa_sub_0 hrot_a))
            have hz_fac2 := hz_Weyl_fac (q_ch z) (hq_ch_hor z hz₀)
            have heq_z : W_pot.z_Weyl (q_ch (rot23Map4 θ z)) = W_pot.z_Weyl (q_ch z) := by
              rw [hq_rot]; exact hz_const
            rw [hz_fac1, hz_fac2] at heq_z
            change σ_ch (rot23Map4 θ z) * Z_til_ch (rot23Map4 θ z) = σ_ch z * Z_til_ch z at heq_z
            rw [hσ_rot θ z hz] at heq_z
            exact mul_left_cancel₀ hσ0 heq_z
      -- Hadamard factorization of `Δu_hor_ch z := ekHorU ... - G_tw.u₃ (q_ch z)` on `rot23Box4 δ_a`:
      let Δu_hor_ch : Vec4 → ℝ := fun z =>
        ekHorU G_tw.M W_pot.a_W (σ_ch z) (W_til_ch z) (Z_til_ch z) - G_tw.u₃ (q_ch z)
      have hΔu_cd : ContDiffOn ℝ (⊤ : ℕ∞) Δu_hor_ch (rot23Box4 δ_a) := by
        have heq : (fun z => ekHorU G_tw.M W_pot.a_W (σ_ch z) (W_til_ch z) (Z_til_ch z)) =
            ((fun p : ℝ × ℝ × ℝ => ekHorU G_tw.M W_pot.a_W p.1 p.2.1 p.2.2) ∘
              fun z => P_hor (q_ch z)) := by
          ext z; rfl
        change ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z =>
            (fun w => ekHorU G_tw.M W_pot.a_W (σ_ch w) (W_til_ch w) (Z_til_ch w)) z -
              G_tw.u₃ (q_ch z))
          (rot23Box4 δ_a)
        rw [heq]
        exact (((contDiffOn_ekHorU G_tw.M_pos W_pot.a_W).comp hP_ch_cd hP_ch_maps).sub
          (G_tw.u₃_smooth.comp hq_ch_cd fun z hz => hWhor_sub_ball (hq_ch_hor z hz))).mono hBa_sub_0
      have hΔu_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ_a, Δu_hor_ch (rot23Map4 θ z) = Δu_hor_ch z := by
        intro θ z hz
        have hz₀ := hBa_sub_0 hz
        dsimp only [Δu_hor_ch]
        rw [hσ_rot θ z hz, hWtil_rot θ z hz₀, hZtil_rot θ z hz]
        congr 1
        dsimp only [q_ch]
        rw [C.equivariant_rot23 θ z (hB₀_sub_C hz₀)]
        exact u₃_invariant_on_W_ball_flow4 S A E_col G_tw hWhor_sub_ball hWhor_ext_flow θ
          (hq_ch_hor z hz₀)
      have hΔu_ax0 : ∀ z ∈ rot23Box4 δ_a, z 2 = 0 → z 3 = 0 → Δu_hor_ch z = 0 := by
        intro z hz hz2 hz3
        have hz₀ := hBa_sub_0 hz
        have hWt0 : W_til_ch z = 0 := hWtil_ax0 z hz₀ hz2 hz3
        have hu_ax : G_tw.u₃ (q_ch z) = G_tw.u₃ (S₀.Ψ₃ w₀) :=
          u₃_const_on_rot23_axis4 S A E_col G_tw C hδ_a_pos (hδ_a_le.trans hδ₀_le_C)
            (fun w hw => hWhor_sub_ball (hq_ch_hor w (hBa_sub_0 hw))) hz hz2 hz3
        have hq_W₀ : q_ch z ∈ W₀ := hq_ch_W₀ z hz₀
        dsimp only [Δu_hor_ch]
        rw [hWt0, hu_ax, W_pot.u₃_on_horizon_y_W w₀ hw₀]
        dsimp only [W₀] at hq_W₀
        split_ifs at hq_W₀ with hpos
        · have hy1 : W_pot.y_W w₀ = 1 := by
            rcases hy_cases with hy | hy
            · exact hy
            · rw [← hq₀_eq, hZ_til₃_hor w₀ hw₀, hy] at hpos; norm_num at hpos
          rw [ekHorU_zero_pos_axis G_tw.M W_pot.a_W (σ_ch z) hq_W₀.2, hy1]; ring
        · have hy1 : W_pot.y_W w₀ = -1 := by
            rcases hy_cases with hy | hy
            · rw [← hq₀_eq, hZ_til₃_hor w₀ hw₀, hy] at hpos; norm_num at hpos
            · exact hy
          rw [ekHorU_zero_neg_axis G_tw.M W_pot.a_W (σ_ch z) hq_W₀.2, hy1]; ring
      obtain ⟨_, Ω_u, _, hΩu_cd, hΔu_fac_all, _⟩ :=
        rot23_hadamard_factorization4 hΔu_cd hΔu_rot hΔu_ax0
      have hΔu_fac : ∀ z ∈ rot23Box4 δ_a, Δu_hor_ch z = ((z 2) ^ 2 + (z 3) ^ 2) * Ω_u z :=
        fun z hz => (hΔu_fac_all z hz).2.2
      refine local_mazur_bound_of_rot23_chart_factors4 S A E_col hq₀_eq C
        hδ_a_pos (hδ_a_le.trans hδ₀_le_C) hc_X_pos
        (hΩWt_cd.mono hBa_sub_0) (hFhor_cd.mono hBa_sub_0) hΩu_cd
        hΩWt_0_pos hFhor_0_pos
        fun z hz_Ba hq_Q hr23_pos _ => ?_
      have hz_B₀ : z ∈ rot23Box4 δ₀ := hBa_sub_0 hz_Ba
      have hq_hor : q_ch z ∈ W_hor := hq_ch_hor z hz_B₀
      have hσ_pos : 0 < σ_3 (q_ch z) := (hQ_iff_σ (q_ch z) hq_hor).mp hq_Q
      obtain ⟨_, hΩWt_lo, _, _, _⟩ := hr_a_sub (hBa_ball z hz_Ba)
      have hWt_pos : 0 < W_til₃ (q_ch z) := by
        change 0 < W_til_ch z; rw [hWtil_fac z hz_B₀]
        exact mul_pos hr23_pos (lt_trans (half_pos hΩWt_0_pos) hΩWt_lo)
      have hsum_tz : 0 < W_til₃ (q_ch z) + (Z_til₃ (q_ch z)) ^ 2 := by
        have := sq_nonneg (Z_til₃ (q_ch z)); linarith
      have hXq_eq : X (q_ch z) = killingNorm4 E_col.Z_ext S₀.g (spacetimePoint4 0 (q_ch z)) :=
        (hXW_eq_Q (q_ch z) hq_Q).1
      obtain ⟨hX_lo, hX_hi⟩ := hX_quad z (hB₀_sub_X hz_B₀)
      rw [← hXq_eq] at hX_lo hX_hi
      have hXek_eq : X_ek (q_ch z) = ((z 2) ^ 2 + (z 3) ^ 2) * (Ω_Wt z * F_hor_ch z) := by
        dsimp only [X_ek, ρ, W₃]
        rw [(hXW_eq_Q (q_ch z) hq_Q).2]
        change ekErnstX G_tw.M (Real.sqrt (W₃_ext (q_ch z))) (W_pot.z_Weyl (q_ch z)) = _
        rw [hW₃_fac (q_ch z) hq_hor, hz_Weyl_fac (q_ch z) hq_hor,
            ekErnstX_hor_scale G_tw.M_pos hσ_pos (le_of_lt hWt_pos) hsum_tz]
        change W_til_ch z * F_hor_ch z = _
        rw [hWtil_fac z hz_B₀]; ring
      have huek_eq : u_ek (q_ch z) - G_tw.u₃ (q_ch z) = ((z 2) ^ 2 + (z 3) ^ 2) * Ω_u z := by
        dsimp only [u_ek, ρ, W₃]
        rw [(hXW_eq_Q (q_ch z) hq_Q).2]
        change ekErnstU G_tw.M W_pot.a_W (Real.sqrt (W₃_ext (q_ch z))) (W_pot.z_Weyl (q_ch z)) -
          G_tw.u₃ (q_ch z) = _
        rw [hW₃_fac (q_ch z) hq_hor, hz_Weyl_fac (q_ch z) hq_hor,
            ekErnstU_hor_scale G_tw.M_pos hσ_pos (le_of_lt hWt_pos) hsum_tz]
        exact hΔu_fac z hz_Ba
      exact ⟨hX_lo, hX_hi, hXek_eq, huek_eq⟩

private lemma local_mazur_bound_regular_horizon4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {q₀ w₀ : Vec3} (hw₀ : w₀ ∈ unitSphere3) (hq₀_eq : S.toExterior.Ψ₃ w₀ = q₀)
    (hgen0 : S.toExterior.sphereGen3 w₀ ≠ 0) :
    let X : Vec3 → ℝ := fun q => killingNorm4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
    let X_ek : Vec3 → ℝ := fun q => ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)
    let u_ek : Vec3 → ℝ := fun q => ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)
    ∃ (V₀ : Set Vec3) (C₀ : ℝ),
      IsOpen V₀ ∧ q₀ ∈ V₀ ∧ 0 ≤ C₀ ∧
      ∀ q ∈ V₀ ∩ S.toExterior.Q,
        A.Z (spacetimePoint4 0 q) ≠ 0 →
          ((X_ek q - X q) ^ 2 + (u_ek q - G_tw.u₃ q) ^ 2) / (X q * X_ek q) ≤ C₀ := by
  intro X W₃ ρ X_ek u_ek
  let S₀ := S.toExterior
  let X_ext : Vec3 → ℝ := fun q => killingNorm4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
  let W₃_ext : Vec3 → ℝ := fun q =>
    orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
  obtain ⟨hX_ext_cd, _, _, hXW_eq_Q⟩ := contDiffOn_X_ext_W₃_ext4 S A E_col
  exact by
    have hq₀_H' : q₀ ∈ S₀.horizonSection3 := ⟨w₀, hw₀, hq₀_eq⟩
    obtain ⟨W_hor, σ_3, W_til₃, Z_til₃, _, _,
      hWhor_open, hWhor_sub_Winv, hWhor_sub_Wball', hH_sub_Whor, _,
      hσ3_cd, _, hQ_iff_σ, hH_iff_σ,
      hW_til₃_cd, hW₃_fac, hW_til₃_hor, _, _,
      hZ_til₃_cd, hz_Weyl_fac, hZ_til₃_hor,
      _, _, _, _⟩ :=
      exists_horizon_ernst_collar_factorization4 S A E_col G_tw D_out W_pot
    change ∀ q ∈ W_hor, W₃_ext q = (σ_3 q) ^ 2 * W_til₃ q at hW₃_fac
    have hq₀_hor : q₀ ∈ W_hor := hH_sub_Whor hq₀_H'
    have hWhor_sub_ext : W_hor ⊆ E_col.W_ext :=
      fun _ hq => E_col.W_ext_eq ▸ Or.inl (hWhor_sub_Winv hq)
    have hWhor_sub_ball : W_hor ⊆ E_col.W_ball :=
      hWhor_sub_Wball'.trans W_pot.W_ball'_sub_W_ball
    let P_hor : Vec3 → ℝ × ℝ × ℝ := fun q => (σ_3 q, W_til₃ q, Z_til₃ q)
    have hP_hor_cd : ContDiffOn ℝ (⊤ : ℕ∞) P_hor W_hor :=
      hσ3_cd.prodMk (hW_til₃_cd.prodMk hZ_til₃_cd)
    have hP_q₀ : P_hor q₀ = (0, 4 * (1 - (W_pot.y_W w₀) ^ 2), 2 * W_pot.y_W w₀) := by
      dsimp only [P_hor]
      rw [(hH_iff_σ q₀ hq₀_hor).mp hq₀_H', ← hq₀_eq, hW_til₃_hor w₀ hw₀, hZ_til₃_hor w₀ hw₀]
    obtain ⟨hP0_dom, hFX0_hor, _⟩ :=
      ekHor_on_horizon_vals G_tw.M_pos W_pot.a_W (W_pot.y_W w₀)
    have hPq₀_dom : P_hor q₀ ∈ ekHorDom G_tw.M := by rw [hP_q₀]; exact hP0_dom
    exact by
      -- Case 3: Regular horizon point `q₀ = S₀.Ψ₃ w₀`, `S₀.sphereGen3 w₀ ≠ 0` (`|y_W w₀| < 1`):
      have hy_sq_lt1 : (W_pot.y_W w₀) ^ 2 < 1 := by
        have hy_eq : (W_pot.y_W w₀) ^ 2 = (G_tw.y_S w₀) ^ 2 := by
          rw [W_pot.y_W_def]
          have hsq : W_pot.σ_pole ^ 2 = 1 := by
            rcases W_pot.σ_pole_cases with h | h <;> simp [h]
          linear_combination (G_tw.y_S w₀) ^ 2 * hsq
        rw [hy_eq]
        have hb := G_tw.y_S_bounds w₀ hw₀
        have hne1 : G_tw.y_S w₀ ≠ 1 ∧ G_tw.y_S w₀ ≠ -1 := by
          constructor <;> intro h1 <;>
            exact hgen0 ((G_tw.sphere_gen_zero_iff w₀ hw₀).mpr (by tauto))
        have hlt1 : G_tw.y_S w₀ < 1 := lt_of_le_of_ne hb.2 hne1.1
        have hgt1 : -1 < G_tw.y_S w₀ := lt_of_le_of_ne hb.1 (Ne.symm hne1.2)
        nlinarith
      have hWt0_pos : 0 < W_til₃ q₀ := by
        rw [← hq₀_eq, hW_til₃_hor w₀ hw₀]; linarith
      have hXext0_pos : 0 < X_ext q₀ := by
        have hXeq_col : X_ext q₀ = killingNorm4 S₀.Z_col S₀.g (spacetimePoint4 0 (S₀.Ψ₃ w₀)) := by
          dsimp only [X_ext]; unfold killingNorm4 quadForm4
          rw [E_col.agrees_Z_on_W_inv _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q₀).mpr
            (hWhor_sub_Winv hq₀_hor)), ← hq₀_eq]
        rw [hXeq_col]
        have hw_ssh : w₀ ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw₀
        have hp_col : S₀.horizonEmbed4 w₀ ∈ stationaryCylinder4 S₀.W_col :=
          S₀.horizonEmbed4_maps_collar hw_ssh
        have hZ_stat : S₀.Z_col (S₀.horizonEmbed4 w₀) =
            S₀.Z_col (spacetimePoint4 0 (S₀.Ψ₃ w₀)) := by
          ext μ
          have hx0 : spacetimePoint4 0 (S₀.Ψ₃ w₀) ∈ stationaryCylinder4 S₀.W_col :=
            (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
              (S₀.horizon_sub_collar ⟨w₀, hw₀, rfl⟩)
          rw [← S₀.periodic_collar_flow.flow_generator _ hp_col μ,
              ← S₀.periodic_collar_flow.flow_generator _ hx0 μ]
          have hst : S₀.horizonEmbed4 w₀ =
              stationaryFlow4 ((S₀.horizonEmbed4 w₀) 0) (spacetimePoint4 0 (S₀.Ψ₃ w₀)) := by
            ext ν; cases ν using Fin.cases with
            | zero => simp [stationaryFlow4, spacetimePoint4]
            | succ i =>
              have hsp := congr_fun (S₀.spatialProj4_horizonEmbed4 w₀) i
              simpa [stationaryFlow4, spacetimePoint4, spatialProj4] using hsp
          have hfl : (fun θ : ℝ => S₀.Φ_col θ (S₀.horizonEmbed4 w₀) μ) =
              fun θ : ℝ => S₀.Φ_col θ (spacetimePoint4 0 (S₀.Ψ₃ w₀)) μ +
                (((S₀.horizonEmbed4 w₀) 0) • basisVec4 0 : Vec4) μ := by
            ext θ; conv_lhs => rw [hst]
            rw [S₀.periodic_collar_flow.flow_stationary θ _ _ hx0, stationaryFlow4_eq_add_smul]; rfl
          rw [hfl, deriv_add_const]
        have hg_st : S₀.g (S₀.horizonEmbed4 w₀) = S₀.g (spacetimePoint4 0 (S₀.Ψ₃ w₀)) := by
          have hst : S₀.horizonEmbed4 w₀ =
              stationaryFlow4 ((S₀.horizonEmbed4 w₀) 0) (spacetimePoint4 0 (S₀.Ψ₃ w₀)) := by
            ext ν; cases ν using Fin.cases with
            | zero => simp [stationaryFlow4, spacetimePoint4]
            | succ i =>
              have hsp := congr_fun (S₀.spatialProj4_horizonEmbed4 w₀) i
              simpa [stationaryFlow4, spacetimePoint4, spatialProj4] using hsp
          conv_lhs => rw [hst]
          exact S₀.g_stationaryFlow4_eq _
            (S₀.W_col_sub ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
              (S₀.horizon_sub_collar ⟨w₀, hw₀, rfl⟩)))
        have hkn_eq : killingNorm4 S₀.Z_col S₀.g (spacetimePoint4 0 (S₀.Ψ₃ w₀)) =
            S₀.horizonOrbitNormSq3 w₀ := by
          unfold killingNorm4 quadForm4
          rw [← hZ_stat, ← hg_st, S₀.Z_col_horizonEmbed4 hw_ssh]
          have hZ_tang : (∑ i : Fin 3, w₀ i * S₀.sphereGen3 w₀ i) = 0 :=
            S₀.sphereGen3_tangent_unitSphere3 hw₀
          have hte : fderiv ℝ S₀.horizonEmbed4 w₀ (S₀.sphereGen3 w₀) =
              S₀.tangEmbedVec4 w₀ (S₀.sphereGen3 w₀) := by
            unfold tangEmbedVec4; rw [tangProj3_eq_self_of_orth hZ_tang]
          rw [hte]
          have hb := S₀.bilinForm3_sphereMetric3 w₀ (S₀.sphereGen3 w₀) (S₀.sphereGen3 w₀)
          rw [hZ_tang, zero_mul, zero_add] at hb
          exact hb.symm
        rw [hkn_eq, G_tw.horizon_orbit_norm_eq w₀ hw₀]
        have hy_eq : (G_tw.y_S w₀) ^ 2 = (W_pot.y_W w₀) ^ 2 := by
          rw [W_pot.y_W_def]
          have hsq : W_pot.σ_pole ^ 2 = 1 := by
            rcases W_pot.σ_pole_cases with h | h <;> simp [h]
          linear_combination (G_tw.y_S w₀) ^ 2 * (-hsq)
        rw [hy_eq]
        have hUt_pos := G_tw.U_tot_pos
        have h1mp : 0 < 1 - (W_pot.y_W w₀) ^ 2 := by linarith
        positivity
      let F_hor_q : Vec3 → ℝ := fun q => ekHorXFactor G_tw.M (σ_3 q) (W_til₃ q) (Z_til₃ q)
      let U_hor_q : Vec3 → ℝ := fun q => ekHorU G_tw.M W_pot.a_W (σ_3 q) (W_til₃ q) (Z_til₃ q)
      let R_reg : Vec3 → ℝ := fun q =>
        ((W_til₃ q * F_hor_q q - X_ext q) ^ 2 + (U_hor_q q - G_tw.u₃ q) ^ 2) /
          (X_ext q * (W_til₃ q * F_hor_q q))
      have hFh0_pos : 0 < F_hor_q q₀ := by
        change 0 < ekHorXFactor G_tw.M (P_hor q₀).1 (P_hor q₀).2.1 (P_hor q₀).2.2
        rw [hP_q₀, hFX0_hor]
        have hM_pos := G_tw.M_pos
        positivity
      have hWhor_nhds : W_hor ∈ nhds q₀ := hWhor_open.mem_nhds hq₀_hor
      have hP_ca : ContinuousAt P_hor q₀ := hP_hor_cd.continuousOn.continuousAt hWhor_nhds
      have hdom_nhds : ekHorDom G_tw.M ∈ nhds (P_hor q₀) :=
        (isOpen_ekHorDom G_tw.M).mem_nhds hPq₀_dom
      have hFh_ca : ContinuousAt F_hor_q q₀ :=
        ContinuousAt.comp
          ((contDiffOn_ekHorXFactor G_tw.M_pos).continuousOn.continuousAt hdom_nhds) hP_ca
      have hUh_ca : ContinuousAt U_hor_q q₀ :=
        ContinuousAt.comp
          ((contDiffOn_ekHorU G_tw.M_pos W_pot.a_W).continuousOn.continuousAt hdom_nhds) hP_ca
      have hWt_ca : ContinuousAt W_til₃ q₀ := hW_til₃_cd.continuousOn.continuousAt hWhor_nhds
      have hX_ca : ContinuousAt X_ext q₀ :=
        (hX_ext_cd.mono hWhor_sub_ext).continuousOn.continuousAt hWhor_nhds
      have hu_ca : ContinuousAt G_tw.u₃ q₀ :=
        (G_tw.u₃_smooth.mono hWhor_sub_ball).continuousOn.continuousAt hWhor_nhds
      have hR_ca : ContinuousAt R_reg q₀ :=
        ((((hWt_ca.mul hFh_ca).sub hX_ca).pow 2).add ((hUh_ca.sub hu_ca).pow 2)).div
          (hX_ca.mul (hWt_ca.mul hFh_ca))
          (ne_of_gt (mul_pos hXext0_pos (mul_pos hWt0_pos hFh0_pos)))
      have hev_reg : ∀ᶠ q in nhds q₀,
          q ∈ W_hor ∧ 0 < W_til₃ q ∧ R_reg q < R_reg q₀ + 1 := by
        filter_upwards [hWhor_nhds,
          hWt_ca.eventually (lt_mem_nhds hWt0_pos),
          hR_ca.eventually (gt_mem_nhds (by linarith : R_reg q₀ < R_reg q₀ + 1))]
          with q h1 h2 h3
        exact ⟨h1, h2, h3⟩
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hev_reg
      refine ⟨Metric.ball q₀ r₀, max 0 (R_reg q₀ + 1), Metric.isOpen_ball,
        Metric.mem_ball_self hr₀_pos, le_max_left _ _, fun q ⟨hq_b, hq_Q⟩ _ => ?_⟩
      obtain ⟨hq_hor, hWt_p, hR_lt⟩ := hr₀_sub hq_b
      have hσ_p : 0 < σ_3 q := (hQ_iff_σ q hq_hor).mp hq_Q
      have hsum_tz : 0 < W_til₃ q + (Z_til₃ q) ^ 2 := by
        have := sq_nonneg (Z_til₃ q); linarith
      have hXek_eq : X_ek q = W_til₃ q * F_hor_q q := by
        dsimp only [X_ek, ρ, W₃, F_hor_q]
        rw [(hXW_eq_Q q hq_Q).2]
        change ekErnstX G_tw.M (Real.sqrt (W₃_ext q)) (W_pot.z_Weyl q) = _
        rw [hW₃_fac q hq_hor, hz_Weyl_fac q hq_hor]
        exact ekErnstX_hor_scale G_tw.M_pos hσ_p (le_of_lt hWt_p) hsum_tz
      have huek_eq : u_ek q = U_hor_q q := by
        dsimp only [u_ek, ρ, W₃, U_hor_q]
        rw [(hXW_eq_Q q hq_Q).2]
        change ekErnstU G_tw.M W_pot.a_W (Real.sqrt (W₃_ext q)) (W_pot.z_Weyl q) = _
        rw [hW₃_fac q hq_hor, hz_Weyl_fac q hq_hor]
        exact ekErnstU_hor_scale G_tw.M_pos hσ_p (le_of_lt hWt_p) hsum_tz
      have heq : ((X_ek q - X q) ^ 2 + (u_ek q - G_tw.u₃ q) ^ 2) / (X q * X_ek q) = R_reg q := by
        dsimp only [R_reg, X, X_ext]; rw [(hXW_eq_Q q hq_Q).1, hXek_eq, huek_eq]
      rw [heq]
      exact le_trans (le_of_lt hR_lt) (le_max_right _ _)

/-- Every point `q₀ ∈ S₀.Q ∪ S₀.horizonSection3` (off-axis interior, interior symmetry-axis rays
`Γ_plus ∪ Γ_minus`, regular horizon `∂Q \ {w_plus, w_minus}`, and both `κ = 0` horizon–axis pole
corners `S₀.Ψ₃ w_plus`, `S₀.Ψ₃ w_minus`) admits an open 3D neighborhood `V₀` on which the Mazur
deviation `σ` is uniformly bounded across `V₀ ∩ (S₀.Q \ Axis₃)`. -/
theorem exists_local_mazur_deviation_bound_on_closure4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {q₀ : Vec3} (hq₀ : q₀ ∈ S.toExterior.Q ∪ S.toExterior.horizonSection3) :
    let X : Vec3 → ℝ := fun q => killingNorm4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
    let X_ek : Vec3 → ℝ := fun q => ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)
    let u_ek : Vec3 → ℝ := fun q => ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)
    ∃ (V₀ : Set Vec3) (C₀ : ℝ),
      IsOpen V₀ ∧ q₀ ∈ V₀ ∧ 0 ≤ C₀ ∧
      ∀ q ∈ V₀ ∩ S.toExterior.Q,
        A.Z (spacetimePoint4 0 q) ≠ 0 →
          deviation X G_tw.u₃ X_ek u_ek q ≤ C₀ := by
  intro X W₃ ρ X_ek u_ek
  have hrat : ∃ (V₀ : Set Vec3) (C₀ : ℝ),
      IsOpen V₀ ∧ q₀ ∈ V₀ ∧ 0 ≤ C₀ ∧
      ∀ q ∈ V₀ ∩ S.toExterior.Q,
        A.Z (spacetimePoint4 0 q) ≠ 0 →
          ((X_ek q - X q) ^ 2 + (u_ek q - G_tw.u₃ q) ^ 2) / (X q * X_ek q) ≤ C₀ := by
    rcases hq₀ with hq₀_Q | ⟨w₀, hw₀, hq₀_eq⟩
    · by_cases hZ0 : A.Z (spacetimePoint4 0 q₀) = 0
      · exact local_mazur_bound_interior_axis4 S A E_col G_tw D_out W_pot hq₀_Q hZ0
      · exact local_mazur_bound_off_axis4 S A E_col G_tw D_out W_pot hq₀_Q hZ0
    · by_cases hgen0 : S.toExterior.sphereGen3 w₀ = 0
      · exact local_mazur_bound_horizon_pole4 S A E_col G_tw D_out W_pot hw₀ hq₀_eq hgen0
      · exact local_mazur_bound_regular_horizon4 S A E_col G_tw D_out W_pot hw₀ hq₀_eq hgen0
  obtain ⟨V₀, C₀, hV₀_open, hq₀_V₀, hC₀_nn, hbd⟩ := hrat
  have hdev_rat_Q := mazur_deviation_rat_on_Q4 S A E_col G_tw D_out W_pot
  refine ⟨V₀, C₀, hV₀_open, hq₀_V₀, hC₀_nn, fun q hq hZ_ne => ?_⟩
  rw [(hdev_rat_Q q hq.2 hZ_ne).2.2.2]
  exact hbd q hq hZ_ne


/-! ### 4d. Uniform Outer Asymptotic Decay `σ(q) → 0` as `euclidNorm3 (Ψ₃_inv q) → ∞` -/

private lemma vec3_eq_sum_basisVec3 (v : Vec3) :
    v = ∑ a : Fin 3, (v a) • basisVec3 a := by
  ext i; fin_cases i <;> simp [basisVec3]

private lemma mem_exteriorBall3_of_gt' {R : ℝ} (hR : 0 ≤ R) {u : Vec3}
    (h : R < euclidNorm3 u) : u ∈ exteriorBall3 R := by
  change R ^ 2 < euclidNormSq3 u
  have hsq : (euclidNorm3 u) ^ 2 = euclidNormSq3 u := sq_euclidNorm3 u
  nlinarith

private lemma le_euclidNorm3_of_sq_le {c : ℝ} (hc : 0 ≤ c) {u : Vec3}
    (h : c ^ 2 ≤ euclidNormSq3 u) : c ≤ euclidNorm3 u := by
  unfold euclidNorm3
  rw [← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt h

private lemma isCompact_superlevel_of_isCompact
    {K : Set Vec3} (hK : IsCompact K) {f : Vec3 → ℝ} (hf : ContinuousOn f K) (c : ℝ) :
    IsCompact {q ∈ K | c ≤ f q} := by
  refine IsCompact.of_isClosed_subset hK ?_ (fun _ h => h.1)
  rw [← isSeqClosed_iff_isClosed]
  intro seq q_lim hseq_mem hseq_lim
  have hq_K : q_lim ∈ K :=
    hK.isClosed.mem_of_tendsto hseq_lim (Eventually.of_forall fun n => (hseq_mem n).1)
  have hf_lim : Tendsto (f ∘ seq) atTop (nhds (f q_lim)) :=
    (hf q_lim hq_K).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Eventually.of_forall fun n => (hseq_mem n).1))
  exact ⟨hq_K, ge_of_tendsto hf_lim (Eventually.of_forall fun n => (hseq_mem n).2)⟩

private lemma abs_sub_le_of_fderiv_seg3
    {R : ℝ} {f : Vec3 → ℝ} (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (exteriorBall3 R))
    {u₀ u₁ : Vec3} {K : ℝ}
    (hseg_in : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u₀ + t • u₁ ∈ exteriorBall3 R)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      |∑ a : Fin 3, (u₁ a - u₀ a) * fderiv ℝ f ((1 - t) • u₀ + t • u₁) (basisVec3 a)| ≤ K) :
    |f u₁ - f u₀| ≤ K := by
  let γ : ℝ → Vec3 := fun t => (1 - t) • u₀ + t • u₁
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
  have hγ_hd : ∀ t : ℝ, HasDerivAt γ (u₁ - u₀) t := by
    intro t
    have h1 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const u₀).add
      ((hasDerivAt_id t).smul_const u₁)
    refine h1.congr_deriv ?_
    ext i; simp [Pi.sub_apply]; ring
  let g' : ℝ → ℝ := fun t => ∑ a : Fin 3, (u₁ a - u₀ a) * fderiv ℝ f (γ t) (basisVec3 a)
  have hg_hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => f (γ s)) (g' t) t := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at ht
    have hdf : DifferentiableAt ℝ f (γ t) :=
      ((hf_cd.contDiffAt ((isOpen_exteriorBall3 R).mem_nhds (hseg_in t ht_Icc))).of_le
        one_le_coe_top').differentiableAt one_ne_zero
    have hc := hdf.hasFDerivAt.comp_hasDerivAt t (hγ_hd t)
    refine hc.congr_deriv ?_
    conv_lhs => rw [vec3_eq_sum_basisVec3 (u₁ - u₀)]
    simp only [map_sum, map_smul, Pi.sub_apply, smul_eq_mul]
    rfl
  have hfd_cont : ContinuousOn (fderiv ℝ f) (exteriorBall3 R) :=
    (hf_cd.fderiv_of_isOpen (isOpen_exteriorBall3 R) zero_add_one_le_coe_top').continuousOn
  have hg'_cont : ContinuousOn g' (Icc (0 : ℝ) 1) := by
    refine continuousOn_finsetSum Finset.univ fun a _ =>
      continuousOn_const.mul ?_
    have hcomp : ContinuousOn (fun t : ℝ => fderiv ℝ f (γ t)) (Icc (0 : ℝ) 1) :=
      hfd_cont.comp hγ_cd.continuous.continuousOn hseg_in
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 a)).continuous.comp_continuousOn hcomp
  have hg'_int : IntervalIntegrable g' volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (hg'_cont.integrableOn_compact isCompact_Icc)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_hd hg'_int
  have hγ1 : γ 1 = u₁ := by dsimp [γ]; simp
  have hγ0 : γ 0 = u₀ := by dsimp [γ]; simp
  rw [hγ1, hγ0] at hftc
  rw [← hftc, ← Real.norm_eq_abs]
  have hnorm_bd : ∀ t ∈ Ioc (0 : ℝ) 1, ‖g' t‖ ≤ K := fun t ht => by
    rw [Real.norm_eq_abs]; exact hbd t ⟨le_of_lt ht.1, ht.2⟩
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    fun t ht => hnorm_bd t (by rwa [uIoc_of_le zero_le_one] at ht)

private lemma ekXFactorW_sub_one_bound
    {M W z : ℝ} (hM : 0 < M) (_hW_nn : 0 ≤ W) (hr_ge_M : M ≤ ekWeylRW W z) :
    |ekXFactorW M W z - 1| ≤ 20 * M / ekWeylRW W z := by
  let r := ekWeylRW W z
  have hr_pos : 0 < r := lt_of_lt_of_le hM hr_ge_M
  have hsum : 0 < W + z ^ 2 := by
    by_contra hnot
    have h0 : W + z ^ 2 ≤ 0 := not_lt.mp hnot
    have : r = 0 := by dsimp [r, ekWeylRW]; exact Real.sqrt_eq_zero_of_nonpos h0
    linarith
  have hr2 : r ^ 2 = W + z ^ 2 := Real.sq_sqrt (le_of_lt hsum)
  have hden_pos : 0 < ekSig2W M W z := ekSig2W_pos hM hsum
  have hden_ge : r ^ 4 ≤ ekSig2W M W z := by
    change r ^ 4 ≤ r ^ 2 * (M + r) ^ 2 + M ^ 2 * z ^ 2
    have h1 : r ^ 2 ≤ (M + r) ^ 2 := by nlinarith
    have h2 : 0 ≤ M ^ 2 * z ^ 2 := by positivity
    nlinarith [sq_nonneg r]
  have hnum_id :
      (((M + r) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * W) - ekSig2W M W z =
        (M + r) ^ 2 * (2 * M * r + 3 * M ^ 2) + M ^ 4 - M ^ 2 * r ^ 2 := by
    change (((M + r) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * W) - (r ^ 2 * (M + r) ^ 2 + M ^ 2 * z ^ 2) = _
    linear_combination M ^ 2 * hr2
  have hnum_abs : |(((M + r) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * W) - ekSig2W M W z| ≤ 20 * M * r ^ 3 := by
    rw [hnum_id, abs_le]
    have hMr : M + r ≤ 2 * r := by linarith
    have hMr_sq : (M + r) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
    have h2 : 2 * M * r + 3 * M ^ 2 ≤ 5 * M * r := by nlinarith
    have hprod : (M + r) ^ 2 * (2 * M * r + 3 * M ^ 2) ≤ 20 * M * r ^ 3 := by
      calc (M + r) ^ 2 * (2 * M * r + 3 * M ^ 2)
          ≤ (4 * r ^ 2) * (5 * M * r) := mul_le_mul hMr_sq h2 (by positivity) (by positivity)
        _ = 20 * M * r ^ 3 := by ring
    have hM4 : M ^ 4 ≤ M ^ 2 * r ^ 2 := by
      have : M ^ 2 ≤ r ^ 2 := by nlinarith
      nlinarith [sq_nonneg M]
    have hlo : 0 ≤ (M + r) ^ 2 * (2 * M * r + 3 * M ^ 2) + M ^ 4 - M ^ 2 * r ^ 2 := by
      have hMr_ge : r ^ 2 ≤ (M + r) ^ 2 := by nlinarith
      nlinarith [sq_nonneg M]
    constructor <;> nlinarith [sq_nonneg M, sq_nonneg r]
  change |(((M + r) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * W) / ekSig2W M W z - 1| ≤ 20 * M / r
  rw [div_sub_one (ne_of_gt hden_pos), abs_div, abs_of_pos hden_pos,
      div_le_div_iff₀ hden_pos hr_pos]
  calc |(((M + r) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * W) - ekSig2W M W z| * r
      ≤ (20 * M * r ^ 3) * r := mul_le_mul_of_nonneg_right hnum_abs (le_of_lt hr_pos)
    _ = 20 * M * r ^ 4 := by ring
    _ ≤ 20 * M * ekSig2W M W z := mul_le_mul_of_nonneg_left hden_ge (by positivity)

private lemma ekUW_sub_pos_axis_bound
    {M a_W W z : ℝ} (hM : 0 < M) (ha_abs : |a_W| = M) (hW_nn : 0 ≤ W) (hz : 0 < z)
    (hr_ge_M : M ≤ ekWeylRW W z) :
    |ekUW M a_W W z - 4 * M * a_W| ≤ 8 * M ^ 2 * W ^ 2 / (ekWeylRW W z) ^ 4 := by
  let r := ekWeylRW W z
  have hsum : 0 < W + z ^ 2 := by positivity
  have hr_pos : 0 < r := ekWeylRW_pos hsum
  have hr2 : r ^ 2 = W + z ^ 2 := Real.sq_sqrt (le_of_lt hsum)
  have hr_ge_z : z ≤ r := by
    rw [← Real.sqrt_sq (le_of_lt hz)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrz_pos : 0 < r + z := by linarith
  have hrmz : r - z = W / (r + z) := by
    rw [eq_div_iff (ne_of_gt hrz_pos)]; linarith
  have hden_pos : 0 < ekSig2W M W z := ekSig2W_pos hM hsum
  have hden_ge : r ^ 4 ≤ ekSig2W M W z := by
    change r ^ 4 ≤ r ^ 2 * (M + r) ^ 2 + M ^ 2 * z ^ 2
    have h1 : r ^ 2 ≤ (M + r) ^ 2 := by nlinarith
    have h2 : 0 ≤ M ^ 2 * z ^ 2 := by positivity
    nlinarith [sq_nonneg r]
  have ht1_id :
      2 * M * a_W * z * (3 * W + 2 * z ^ 2) / r ^ 3 - 4 * M * a_W =
        -(2 * M * a_W * (2 * r + z) * (r - z) ^ 2 / r ^ 3) := by
    have hr3_ne : r ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hr_pos)
    have h3 : 3 * W + 2 * z ^ 2 = 3 * r ^ 2 - z ^ 2 := by linarith
    rw [h3]
    field_simp [hr3_ne]; ring
  have ht1_bd : |2 * M * a_W * z * (3 * W + 2 * z ^ 2) / r ^ 3 - 4 * M * a_W| ≤
      6 * M ^ 2 * W ^ 2 / r ^ 4 := by
    rw [ht1_id, abs_neg, hrmz, abs_div, abs_of_pos (pow_pos hr_pos 3)]
    have hnum_abs : |2 * M * a_W * (2 * r + z) * (W / (r + z)) ^ 2| =
        2 * M ^ 2 * (2 * r + z) * W ^ 2 / (r + z) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos hM, ha_abs, abs_of_pos (by linarith : 0 < 2 * r + z),
          abs_pow, abs_div, abs_of_nonneg hW_nn, abs_of_pos hrz_pos, div_pow]
      ring
    rw [hnum_abs, div_div, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hrz_pos) (pow_pos hr_pos 3))
        (pow_pos hr_pos 4)]
    have h2rz : 2 * r + z ≤ 3 * r := by linarith
    have hrz2 : r ^ 2 ≤ (r + z) ^ 2 := by nlinarith
    calc 2 * M ^ 2 * (2 * r + z) * W ^ 2 * r ^ 4
        ≤ 2 * M ^ 2 * (3 * r) * W ^ 2 * r ^ 4 := by gcongr
      _ = 6 * M ^ 2 * W ^ 2 * (r ^ 2 * r ^ 3) := by ring
      _ ≤ 6 * M ^ 2 * W ^ 2 * ((r + z) ^ 2 * r ^ 3) := by gcongr
  have ht2_bd : |2 * M ^ 3 * a_W * z * W ^ 2 / (r ^ 3 * ekSig2W M W z)| ≤
      2 * M ^ 2 * W ^ 2 / r ^ 4 := by
    rw [abs_div, abs_of_pos (mul_pos (pow_pos hr_pos 3) hden_pos)]
    have hnum_abs : |2 * M ^ 3 * a_W * z * W ^ 2| = 2 * M ^ 4 * z * W ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * M ^ 3),
          ha_abs, abs_of_pos hz, abs_of_nonneg (sq_nonneg W)]
      ring
    rw [hnum_abs, div_le_div_iff₀ (mul_pos (pow_pos hr_pos 3) hden_pos) (pow_pos hr_pos 4)]
    have hM2_le : M ^ 2 ≤ r ^ 2 := by nlinarith
    have hMz : M ^ 4 * z ≤ M ^ 2 * r ^ 2 * r := by
      calc M ^ 4 * z = M ^ 2 * M ^ 2 * z := by ring
        _ ≤ M ^ 2 * r ^ 2 * r := by gcongr
    calc 2 * M ^ 4 * z * W ^ 2 * r ^ 4
        = 2 * (M ^ 4 * z) * (W ^ 2 * r ^ 4) := by ring
      _ ≤ 2 * (M ^ 2 * r ^ 2 * r) * (W ^ 2 * r ^ 4) := by gcongr
      _ = 2 * M ^ 2 * W ^ 2 * (r ^ 3 * r ^ 4) := by ring
      _ ≤ 2 * M ^ 2 * W ^ 2 * (r ^ 3 * ekSig2W M W z) := by gcongr
  change |2 * M * a_W * z * (3 * W + 2 * z ^ 2) / r ^ 3 +
      2 * M ^ 3 * a_W * z * W ^ 2 / (r ^ 3 * ekSig2W M W z) - 4 * M * a_W| ≤
    8 * M ^ 2 * W ^ 2 / r ^ 4
  calc |2 * M * a_W * z * (3 * W + 2 * z ^ 2) / r ^ 3 +
          2 * M ^ 3 * a_W * z * W ^ 2 / (r ^ 3 * ekSig2W M W z) - 4 * M * a_W|
      = |(2 * M * a_W * z * (3 * W + 2 * z ^ 2) / r ^ 3 - 4 * M * a_W) +
          2 * M ^ 3 * a_W * z * W ^ 2 / (r ^ 3 * ekSig2W M W z)| := by ring_nf
    _ ≤ |2 * M * a_W * z * (3 * W + 2 * z ^ 2) / r ^ 3 - 4 * M * a_W| +
          |2 * M ^ 3 * a_W * z * W ^ 2 / (r ^ 3 * ekSig2W M W z)| := abs_add_le _ _
    _ ≤ 6 * M ^ 2 * W ^ 2 / r ^ 4 + 2 * M ^ 2 * W ^ 2 / r ^ 4 := add_le_add ht1_bd ht2_bd
    _ = 8 * M ^ 2 * W ^ 2 / r ^ 4 := by ring

private lemma ekUW_neg_z (M a_W W z : ℝ) :
    ekUW M a_W W (-z) = -ekUW M a_W W z := by
  unfold ekUW ekSig2W ekWeylRW
  dsimp only []
  rw [neg_sq z]
  ring

private lemma ekUW_abs_bound
    {M a_W W z : ℝ} (hM : 0 < M) (ha_abs : |a_W| = M) (_hW_nn : 0 ≤ W)
    (hsum : 0 < W + z ^ 2) :
    |ekUW M a_W W z| ≤ 8 * M ^ 2 := by
  let r := ekWeylRW W z
  have hr_pos : 0 < r := ekWeylRW_pos hsum
  have hr2 : r ^ 2 = W + z ^ 2 := Real.sq_sqrt (le_of_lt hsum)
  have hz_le : |z| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hW_le : W ≤ r ^ 2 := by linarith [sq_nonneg z]
  have h3_le : |3 * W + 2 * z ^ 2| ≤ 3 * r ^ 2 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg z]
  have hden_pos : 0 < ekSig2W M W z := ekSig2W_pos hM hsum
  have hden_ge : r ^ 2 * M ^ 2 ≤ ekSig2W M W z := by
    change r ^ 2 * M ^ 2 ≤ r ^ 2 * (M + r) ^ 2 + M ^ 2 * z ^ 2
    have h1 : M ^ 2 ≤ (M + r) ^ 2 := by nlinarith
    nlinarith [sq_nonneg r, sq_nonneg (M * z)]
  have ht1 : |2 * M * a_W * z * (3 * W + 2 * z ^ 2) / r ^ 3| ≤ 6 * M ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos hr_pos 3), div_le_iff₀ (pow_pos hr_pos 3)]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hM, ha_abs]
    calc 2 * M * M * |z| * |3 * W + 2 * z ^ 2|
        ≤ 2 * M * M * r * (3 * r ^ 2) := by gcongr
      _ = 6 * M ^ 2 * r ^ 3 := by ring
  have ht2 : |2 * M ^ 3 * a_W * z * W ^ 2 / (r ^ 3 * ekSig2W M W z)| ≤ 2 * M ^ 2 := by
    rw [abs_div, abs_of_pos (mul_pos (pow_pos hr_pos 3) hden_pos),
        div_le_iff₀ (mul_pos (pow_pos hr_pos 3) hden_pos)]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * M ^ 3),
        ha_abs, abs_of_nonneg (sq_nonneg W)]
    have hW2_le : W ^ 2 ≤ r ^ 4 := by nlinarith
    calc 2 * M ^ 3 * M * |z| * W ^ 2
        ≤ 2 * M ^ 3 * M * r * r ^ 4 := by gcongr
      _ = 2 * M ^ 2 * (r ^ 3 * (r ^ 2 * M ^ 2)) := by ring
      _ ≤ 2 * M ^ 2 * (r ^ 3 * ekSig2W M W z) := by gcongr
  change |2 * M * a_W * z * (3 * W + 2 * z ^ 2) / r ^ 3 +
      2 * M ^ 3 * a_W * z * W ^ 2 / (r ^ 3 * ekSig2W M W z)| ≤ 8 * M ^ 2
  calc |2 * M * a_W * z * (3 * W + 2 * z ^ 2) / r ^ 3 +
          2 * M ^ 3 * a_W * z * W ^ 2 / (r ^ 3 * ekSig2W M W z)|
      ≤ |2 * M * a_W * z * (3 * W + 2 * z ^ 2) / r ^ 3| +
          |2 * M ^ 3 * a_W * z * W ^ 2 / (r ^ 3 * ekSig2W M W z)| := abs_add_le _ _
    _ ≤ 6 * M ^ 2 + 2 * M ^ 2 := add_le_add ht1 ht2
    _ = 8 * M ^ 2 := by ring

private lemma outer_aligned_twist_fderiv_bound4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A) :
    ∀ u ∈ exteriorBall3 D_out.R_out, ∀ a : Fin 3,
      |fderiv ℝ (G_tw.u₃ ∘ D_out.Φ_align) u (basisVec3 a)| ≤
        (D_out.C_out / (euclidNorm3 u) ^ 2) * cylRadius3 u := by
  let S₀ := S.toExterior
  have hQout_sub_Q : D_out.Q_out ⊆ S₀.Q := D_out.Q_out_sub_Q_end.trans S.Q_end_sub_Q
  intro u hu a
  let q := D_out.Φ_align u
  have hq_Q : q ∈ S₀.Q := hQout_sub_Q (D_out.Φ_align_maps hu)
  have hq_ball : q ∈ E_col.W_ball := E_col.Q_sub_W_ball hq_Q
  have hd_Φ : DifferentiableAt ℝ D_out.Φ_align u :=
    ((D_out.Φ_align_smooth.contDiffAt ((isOpen_exteriorBall3 D_out.R_out).mem_nhds hu)).of_le
      one_le_coe_top').differentiableAt one_ne_zero
  have hd_u : DifferentiableAt ℝ G_tw.u₃ q :=
    ((G_tw.u₃_smooth.contDiffAt (E_col.W_ball_open.mem_nhds hq_ball)).of_le
      one_le_coe_top').differentiableAt one_ne_zero
  have hcomp := (hd_u.hasFDerivAt.comp u hd_Φ.hasFDerivAt).fderiv
  have hZ_nhds : E_col.Z_ext =ᶠ[nhds (spacetimePoint4 0 q)] A.Z := by
    filter_upwards [(isOpen_stationaryCylinder4 S₀.isOpen_Q).mem_nhds
      ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq_Q)] with x hx
    exact E_col.agrees_Z_on_Q x hx
  have htw_eq : ∀ i : Fin 3,
      twistOneForm4 S₀.g E_col.Z_ext (spacetimePoint4 0 q) i.succ =
        twistOneForm4 S₀.g A.Z (spacetimePoint4 0 q) i.succ := by
    intro i
    unfold twistOneForm4 twistDualVec4 covDerivCovec4
    have hlow_nhds : ∀ μ : Fin 4,
        (fun x => covectorLower4 S₀.g E_col.Z_ext x μ) =ᶠ[nhds (spacetimePoint4 0 q)]
          fun x => covectorLower4 S₀.g A.Z x μ := fun μ => by
      filter_upwards [hZ_nhds] with x hx
      unfold covectorLower4; rw [hx]
    refine congrArg (-(Real.sqrt (-(S₀.g (spacetimePoint4 0 q)).det))⁻¹ * ·)
      (Finset.sum_congr rfl fun α _ => congrArg (S₀.g (spacetimePoint4 0 q) i.succ α * ·)
        (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun d _ => ?_))
    have hb0 : covectorLower4 S₀.g E_col.Z_ext (spacetimePoint4 0 q) b =
        covectorLower4 S₀.g A.Z (spacetimePoint4 0 q) b := (hlow_nhds b).self_of_nhds
    have hs0 : ∀ σ : Fin 4, covectorLower4 S₀.g E_col.Z_ext (spacetimePoint4 0 q) σ =
        covectorLower4 S₀.g A.Z (spacetimePoint4 0 q) σ := fun σ => (hlow_nhds σ).self_of_nhds
    simp_rw [hb0, hs0, pderiv4_eq_of_eventuallyEq (hlow_nhds d) c]
  have hfd_eq : fderiv ℝ (G_tw.u₃ ∘ D_out.Φ_align) u (basisVec3 a) =
      ∑ i : Fin 3, (fderiv ℝ D_out.Φ_align u (basisVec3 a)) i *
        twistOneForm4 S₀.g A.Z (spacetimePoint4 0 q) i.succ := by
    rw [hcomp, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [vec3_eq_sum_basisVec3 (fderiv ℝ D_out.Φ_align u (basisVec3 a))]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ * pderiv3 i G_tw.u₃ q = _
    rw [G_tw.u₃_pderiv3 q hq_ball i, htw_eq i]
  rw [hfd_eq]
  exact D_out.twist_pullback_bound u hu a

private lemma outer_aligned_z_ray_and_horiz_bounds4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {R_star Z_0 : ℝ}
    (hR_star_gt_out : D_out.R_out < R_star)
    (hR_star_ge_8C : 8 * D_out.C_out ≤ R_star)
    (hZ0_pos : |(W_pot.z_Weyl ∘ D_out.Φ_align) ![0, 0, R_star]| ≤ Z_0)
    (hZ0_neg : |(W_pot.z_Weyl ∘ D_out.Φ_align) ![0, 0, -R_star]| ≤ Z_0) :
    let z_al : Vec3 → ℝ := W_pot.z_Weyl ∘ D_out.Φ_align
    let u_al : Vec3 → ℝ := G_tw.u₃ ∘ D_out.Φ_align
    (∀ s : ℝ, R_star ≤ s → (7 / 8 : ℝ) * (s - R_star) - Z_0 ≤ z_al ![0, 0, s]) ∧
    (∀ s : ℝ, R_star ≤ s → z_al ![0, 0, -s] ≤ Z_0 - (7 / 8 : ℝ) * (s - R_star)) ∧
    (∀ w : Vec3, 2 * D_out.R_out < euclidNorm3 w →
      ∀ z_f : ℝ, euclidNorm3 w / 2 ≤ |z_f| →
        |z_al ![w 0, w 1, z_f] - z_al ![0, 0, z_f]| ≤ 4 * D_out.C_out ∧
        |u_al ![w 0, w 1, z_f] - u_al ![0, 0, z_f]| ≤
          (8 * D_out.C_out / (euclidNorm3 w) ^ 2) * (cylRadius3 w) ^ 2) := by
  intro z_al u_al
  let S₀ := S.toExterior
  have hCout_pos : 0 < D_out.C_out := D_out.C_out_pos
  have hR_out_pos : 0 < D_out.R_out := lt_of_lt_of_le zero_lt_one D_out.R_out_ge_one
  have hR_star_pos : 0 < R_star := lt_trans hR_out_pos hR_star_gt_out
  have hQout_sub_Q : D_out.Q_out ⊆ S₀.Q := D_out.Q_out_sub_Q_end.trans S.Q_end_sub_Q
  have hz_al_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_al (exteriorBall3 D_out.R_out) :=
    W_pot.z_Weyl_smooth.comp D_out.Φ_align_smooth
      fun _ hw => W_pot.Q_sub_W_ball' (hQout_sub_Q (D_out.Φ_align_maps hw))
  have hu_al_cd : ContDiffOn ℝ (⊤ : ℕ∞) u_al (exteriorBall3 D_out.R_out) :=
    G_tw.u₃_smooth.comp D_out.Φ_align_smooth
      fun _ hw => E_col.Q_sub_W_ball (hQout_sub_Q (D_out.Φ_align_maps hw))
  have hu_al_fderiv_bd := outer_aligned_twist_fderiv_bound4 S A E_col G_tw D_out
  have hz_ray_pos : ∀ s : ℝ, R_star ≤ s →
      (7 / 8 : ℝ) * (s - R_star) - Z_0 ≤ z_al ![0, 0, s] := by
    intro s hs
    let u₀ : Vec3 := ![0, 0, R_star]
    let u₁ : Vec3 := ![0, 0, s]
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u₀ + t • u₁ ∈ exteriorBall3 D_out.R_out := by
      intro t ht
      change D_out.R_out ^ 2 < euclidNormSq3 ((1 - t) • u₀ + t • u₁)
      have hzt : R_star ≤ (1 - t) * R_star + t * s := by nlinarith [ht.1, ht.2]
      have hsq : euclidNormSq3 ((1 - t) • u₀ + t • u₁) = ((1 - t) * R_star + t * s) ^ 2 := by
        unfold euclidNormSq3
        simp only [u₀, u₁, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        ring
      rw [hsq]; nlinarith [hR_out_pos, hR_star_gt_out]
    let g_lin : Vec3 → ℝ := fun v => z_al v - coordCLM3 2 v
    have hgl_cd : ContDiffOn ℝ (⊤ : ℕ∞) g_lin (exteriorBall3 D_out.R_out) :=
      hz_al_cd.sub (coordCLM3 2).contDiff.contDiffOn
    have hgl_bd : ∀ t ∈ Icc (0 : ℝ) 1,
        |∑ a : Fin 3, (u₁ a - u₀ a) * fderiv ℝ g_lin ((1 - t) • u₀ + t • u₁) (basisVec3 a)| ≤
          (1 / 8 : ℝ) * (s - R_star) := by
      intro t ht
      let ut := (1 - t) • u₀ + t • u₁
      have hut : ut ∈ exteriorBall3 D_out.R_out := hseg t ht
      have hzt_ge : R_star ≤ ut 2 := by
        change R_star ≤ (1 - t) * R_star + t * s; nlinarith [ht.1, ht.2]
      have hnorm_ge : R_star ≤ euclidNorm3 ut := by
        have h1 : (ut 2) ^ 2 ≤ euclidNormSq3 ut := by
          unfold euclidNormSq3; simp only [Fin.sum_univ_three]
          nlinarith [sq_nonneg (ut 0), sq_nonneg (ut 1)]
        exact le_trans hzt_ge
          (le_euclidNorm3_of_sq_le (le_trans (le_of_lt hR_star_pos) hzt_ge) h1)
      have hdf_z : DifferentiableAt ℝ z_al ut :=
        ((hz_al_cd.contDiffAt ((isOpen_exteriorBall3 D_out.R_out).mem_nhds hut)).of_le
          one_le_coe_top').differentiableAt one_ne_zero
      have hfd2 : fderiv ℝ g_lin ut (basisVec3 2) = fderiv ℝ z_al ut (basisVec3 2) - 1 := by
        have h1 : fderiv ℝ g_lin ut = fderiv ℝ z_al ut - coordCLM3 2 :=
          (hdf_z.hasFDerivAt.sub (coordCLM3 2).hasFDerivAt).fderiv
        rw [h1]; simp [coordCLM3, basisVec3]
      have hsum_eq : (∑ a : Fin 3, (u₁ a - u₀ a) * fderiv ℝ g_lin ut (basisVec3 a)) =
          (s - R_star) * (fderiv ℝ z_al ut (basisVec3 2) - 1) := by
        simp only [Fin.sum_univ_three, u₀, u₁, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hfd2]
        ring
      rw [hsum_eq, abs_mul, abs_of_nonneg (by linarith), mul_comm (1 / 8 : ℝ) (s - R_star)]
      have hw_bd : |fderiv ℝ z_al ut (basisVec3 2) - 1| ≤ D_out.C_out / euclidNorm3 ut := by
        have h := W_pot.z_Weyl_outer_fderiv_bound ut hut 2
        simpa only [z_al, ↓reduceIte] using h
      have hdiv_le : D_out.C_out / euclidNorm3 ut ≤ 1 / 8 := by
        rw [div_le_iff₀ (lt_of_lt_of_le hR_star_pos hnorm_ge)]; linarith
      exact mul_le_mul_of_nonneg_left (le_trans hw_bd hdiv_le) (by linarith)
    have hseg_res := abs_sub_le_of_fderiv_seg3 hgl_cd hseg hgl_bd
    have h1 := (abs_le.mp hseg_res).1
    have hZ_lo := (abs_le.mp hZ0_pos).1
    dsimp [z_al, g_lin, coordCLM3, u₀, u₁] at h1 hZ_lo ⊢
    linarith
  have hz_ray_neg : ∀ s : ℝ, R_star ≤ s →
      z_al ![0, 0, -s] ≤ Z_0 - (7 / 8 : ℝ) * (s - R_star) := by
    intro s hs
    let u₀ : Vec3 := ![0, 0, -R_star]
    let u₁ : Vec3 := ![0, 0, -s]
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u₀ + t • u₁ ∈ exteriorBall3 D_out.R_out := by
      intro t ht
      change D_out.R_out ^ 2 < euclidNormSq3 ((1 - t) • u₀ + t • u₁)
      have hzt : R_star ≤ (1 - t) * R_star + t * s := by nlinarith [ht.1, ht.2]
      have hsq : euclidNormSq3 ((1 - t) • u₀ + t • u₁) = ((1 - t) * R_star + t * s) ^ 2 := by
        unfold euclidNormSq3
        simp only [u₀, u₁, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        ring
      rw [hsq]; nlinarith [hR_out_pos, hR_star_gt_out]
    let g_lin : Vec3 → ℝ := fun v => z_al v - coordCLM3 2 v
    have hgl_cd : ContDiffOn ℝ (⊤ : ℕ∞) g_lin (exteriorBall3 D_out.R_out) :=
      hz_al_cd.sub (coordCLM3 2).contDiff.contDiffOn
    have hgl_bd : ∀ t ∈ Icc (0 : ℝ) 1,
        |∑ a : Fin 3, (u₁ a - u₀ a) * fderiv ℝ g_lin ((1 - t) • u₀ + t • u₁) (basisVec3 a)| ≤
          (1 / 8 : ℝ) * (s - R_star) := by
      intro t ht
      let ut := (1 - t) • u₀ + t • u₁
      have hut : ut ∈ exteriorBall3 D_out.R_out := hseg t ht
      have hzt_le : ut 2 ≤ -R_star := by
        change (1 - t) * (-R_star) + t * (-s) ≤ -R_star; nlinarith [ht.1, ht.2]
      have hnorm_ge : R_star ≤ euclidNorm3 ut := by
        have h1 : R_star ^ 2 ≤ euclidNormSq3 ut := by
          unfold euclidNormSq3; simp only [Fin.sum_univ_three]
          nlinarith [sq_nonneg (ut 0), sq_nonneg (ut 1), hR_star_pos, hzt_le]
        exact le_euclidNorm3_of_sq_le (le_of_lt hR_star_pos) h1
      have hdf_z : DifferentiableAt ℝ z_al ut :=
        ((hz_al_cd.contDiffAt ((isOpen_exteriorBall3 D_out.R_out).mem_nhds hut)).of_le
          one_le_coe_top').differentiableAt one_ne_zero
      have hfd2 : fderiv ℝ g_lin ut (basisVec3 2) = fderiv ℝ z_al ut (basisVec3 2) - 1 := by
        have h1 : fderiv ℝ g_lin ut = fderiv ℝ z_al ut - coordCLM3 2 :=
          (hdf_z.hasFDerivAt.sub (coordCLM3 2).hasFDerivAt).fderiv
        rw [h1]; simp [coordCLM3, basisVec3]
      have hsum_eq : (∑ a : Fin 3, (u₁ a - u₀ a) * fderiv ℝ g_lin ut (basisVec3 a)) =
          (-(s - R_star)) * (fderiv ℝ z_al ut (basisVec3 2) - 1) := by
        simp only [Fin.sum_univ_three, u₀, u₁, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hfd2]
        ring
      rw [hsum_eq, abs_mul, abs_neg, abs_of_nonneg (by linarith), mul_comm (1 / 8 : ℝ) (s - R_star)]
      have hw_bd : |fderiv ℝ z_al ut (basisVec3 2) - 1| ≤ D_out.C_out / euclidNorm3 ut := by
        have h := W_pot.z_Weyl_outer_fderiv_bound ut hut 2
        simpa only [z_al, ↓reduceIte] using h
      have hdiv_le : D_out.C_out / euclidNorm3 ut ≤ 1 / 8 := by
        rw [div_le_iff₀ (lt_of_lt_of_le hR_star_pos hnorm_ge)]; linarith
      exact mul_le_mul_of_nonneg_left (le_trans hw_bd hdiv_le) (by linarith)
    have hseg_res := abs_sub_le_of_fderiv_seg3 hgl_cd hseg hgl_bd
    have h1 := (abs_le.mp hseg_res).2
    have hZ_hi := (abs_le.mp hZ0_neg).2
    dsimp [z_al, g_lin, coordCLM3, u₀, u₁] at h1 hZ_hi ⊢
    linarith
  refine ⟨hz_ray_pos, hz_ray_neg, fun w hr_w_gt2 z_f hzf => ?_⟩
  let r_w : ℝ := euclidNorm3 w
  let ρ_w : ℝ := cylRadius3 w
  have hr_w_pos : 0 < r_w := lt_trans (by positivity) hr_w_gt2
  have hρ_le_r : ρ_w ≤ r_w := by
    have h1 : ρ_w ^ 2 ≤ r_w ^ 2 := by
      have ha : ρ_w ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 :=
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hb : r_w ^ 2 = euclidNormSq3 w := sq_euclidNorm3 w
      rw [ha, hb]; unfold euclidNormSq3; simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (w 2)]
    have hρ_nn : 0 ≤ ρ_w := Real.sqrt_nonneg _
    nlinarith [hρ_nn, hr_w_pos]
  let u₀ : Vec3 := ![0, 0, z_f]
  let u₁ : Vec3 := ![w 0, w 1, z_f]
  have hnorm_ut : ∀ t ∈ Icc (0 : ℝ) 1, r_w / 2 ≤ euclidNorm3 ((1 - t) • u₀ + t • u₁) := by
    intro t _
    have h1 : (r_w / 2) ^ 2 ≤ z_f ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hzf
      rwa [← sq, ← sq, sq_abs] at this
    have h2 : z_f ^ 2 ≤ euclidNormSq3 ((1 - t) • u₀ + t • u₁) := by
      unfold euclidNormSq3
      simp only [u₀, u₁, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hlin : (1 - t) * z_f + t * z_f = z_f := by ring
      rw [hlin]; nlinarith [sq_nonneg (t * 0 + t * w 0), sq_nonneg (t * w 0), sq_nonneg (t * w 1)]
    exact le_euclidNorm3_of_sq_le (by positivity) (le_trans h1 h2)
  have hseg_in : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u₀ + t • u₁ ∈ exteriorBall3 D_out.R_out := by
    intro t ht
    apply mem_exteriorBall3_of_gt' (le_of_lt hR_out_pos)
    have : D_out.R_out < r_w / 2 := by linarith
    exact lt_of_lt_of_le this (hnorm_ut t ht)
  have hw01_sum : |w 0| + |w 1| ≤ 2 * ρ_w := by
    have h0 : |w 0| ≤ ρ_w := by
      unfold ρ_w cylRadius3; rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (w 1)])
    have h1 : |w 1| ≤ ρ_w := by
      unfold ρ_w cylRadius3; rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (w 0)])
    linarith
  constructor
  · refine abs_sub_le_of_fderiv_seg3 hz_al_cd hseg_in fun t ht => ?_
    let ut := (1 - t) • u₀ + t • u₁
    have hut := hseg_in t ht
    have hnu := hnorm_ut t ht
    have hsum_eq : (∑ a : Fin 3, (u₁ a - u₀ a) * fderiv ℝ z_al ut (basisVec3 a)) =
        w 0 * fderiv ℝ z_al ut (basisVec3 0) + w 1 * fderiv ℝ z_al ut (basisVec3 1) := by
      simp only [Fin.sum_univ_three, u₀, u₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      ring
    rw [hsum_eq]
    have hb0 : |fderiv ℝ z_al ut (basisVec3 0)| ≤ 2 * D_out.C_out / r_w := by
      have h := W_pot.z_Weyl_outer_fderiv_bound ut hut 0
      simp only [Fin.reduceEq, ↓reduceIte, sub_zero] at h
      exact le_trans (by simpa only [z_al] using h) (by
        rw [div_le_div_iff₀ (lt_of_lt_of_le (half_pos hr_w_pos) hnu) hr_w_pos]
        nlinarith [hCout_pos, hnu])
    have hb1 : |fderiv ℝ z_al ut (basisVec3 1)| ≤ 2 * D_out.C_out / r_w := by
      have h := W_pot.z_Weyl_outer_fderiv_bound ut hut 1
      simp only [Fin.reduceEq, ↓reduceIte, sub_zero] at h
      exact le_trans (by simpa only [z_al] using h) (by
        rw [div_le_div_iff₀ (lt_of_lt_of_le (half_pos hr_w_pos) hnu) hr_w_pos]
        nlinarith [hCout_pos, hnu])
    calc |w 0 * fderiv ℝ z_al ut (basisVec3 0) + w 1 * fderiv ℝ z_al ut (basisVec3 1)|
        ≤ |w 0| * |fderiv ℝ z_al ut (basisVec3 0)| + |w 1| * |fderiv ℝ z_al ut (basisVec3 1)| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (|w 0| + |w 1|) * (2 * D_out.C_out / r_w) := by
          nlinarith [abs_nonneg (w 0), abs_nonneg (w 1)]
      _ ≤ (2 * r_w) * (2 * D_out.C_out / r_w) :=
          mul_le_mul_of_nonneg_right (le_trans hw01_sum (by linarith)) (by positivity)
      _ = 4 * D_out.C_out := by field_simp [ne_of_gt hr_w_pos]; ring
  · refine abs_sub_le_of_fderiv_seg3 hu_al_cd hseg_in fun t ht => ?_
    let ut := (1 - t) • u₀ + t • u₁
    have hut := hseg_in t ht
    have hnu := hnorm_ut t ht
    have hcyl_le : cylRadius3 ut ≤ ρ_w := by
      unfold cylRadius3 ρ_w
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hsq : (ut 0) ^ 2 + (ut 1) ^ 2 = t ^ 2 * ((w 0) ^ 2 + (w 1) ^ 2) := by
        simp only [ut, u₀, u₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hsq]
      exact Real.sqrt_le_sqrt (mul_le_of_le_one_left (by positivity) ht2)
    have hnu_sq : (r_w / 2) ^ 2 ≤ (euclidNorm3 ut) ^ 2 := by nlinarith [half_pos hr_w_pos]
    have hdiv_le : (D_out.C_out / (euclidNorm3 ut) ^ 2) * cylRadius3 ut ≤
        (4 * D_out.C_out / r_w ^ 2) * ρ_w := by
      have h1 : D_out.C_out / (euclidNorm3 ut) ^ 2 ≤ 4 * D_out.C_out / r_w ^ 2 := by
        rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hnu_sq) (sq_pos_of_pos hr_w_pos)]
        nlinarith [hCout_pos]
      exact mul_le_mul h1 hcyl_le (Real.sqrt_nonneg _) (by positivity)
    have hsum_eq : (∑ a : Fin 3, (u₁ a - u₀ a) * fderiv ℝ u_al ut (basisVec3 a)) =
        w 0 * fderiv ℝ u_al ut (basisVec3 0) + w 1 * fderiv ℝ u_al ut (basisVec3 1) := by
      simp only [Fin.sum_univ_three, u₀, u₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      ring
    rw [hsum_eq]
    have hb0 := le_trans (hu_al_fderiv_bd ut hut 0) hdiv_le
    have hb1 := le_trans (hu_al_fderiv_bd ut hut 1) hdiv_le
    calc |w 0 * fderiv ℝ u_al ut (basisVec3 0) + w 1 * fderiv ℝ u_al ut (basisVec3 1)|
        ≤ |w 0| * |fderiv ℝ u_al ut (basisVec3 0)| + |w 1| * |fderiv ℝ u_al ut (basisVec3 1)| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (|w 0| + |w 1|) * ((4 * D_out.C_out / r_w ^ 2) * ρ_w) := by
          nlinarith [abs_nonneg (w 0), abs_nonneg (w 1)]
      _ ≤ (2 * ρ_w) * ((4 * D_out.C_out / r_w ^ 2) * ρ_w) :=
          mul_le_mul_of_nonneg_right hw01_sum
            (mul_nonneg (div_nonneg (by positivity) (sq_nonneg _)) (Real.sqrt_nonneg _))
      _ = (8 * D_out.C_out / r_w ^ 2) * ρ_w ^ 2 := by ring

private lemma outer_polar_ekUW_tail_scale4
    {M W r_w ρ_w r_ek val : ℝ} (hM_pos : 0 < M) (hW_pos : 0 < W)
    (hr_w_pos : 0 < r_w) (hρ_le_r : ρ_w ≤ r_w) (hρ_pos : 0 < ρ_w)
    (hW_hi : W ≤ (9 / 8 : ℝ) * ρ_w ^ 2) (hr_ek_ge : r_w / 4 ≤ r_ek)
    (h1 : val ≤ 8 * M ^ 2 * W ^ 2 / r_ek ^ 4) :
    val ≤ (16384 * M ^ 2 / r_w ^ 2) * ρ_w ^ 2 := by
  refine le_trans h1 ?_
  have hrek_pos : 0 < r_ek := lt_of_lt_of_le (by positivity) hr_ek_ge
  have hrek4 : (r_w / 4) ^ 4 ≤ r_ek ^ 4 :=
    pow_le_pow_left₀ (by positivity) hr_ek_ge 4
  have hW2_a : W ^ 2 ≤ ((9 / 8 : ℝ) * ρ_w ^ 2) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hW_pos) hW_hi 2
  have hW2_b : ((9 / 8 : ℝ) * ρ_w ^ 2) ^ 2 ≤ 4 * ρ_w ^ 2 * ρ_w ^ 2 := by
    nlinarith [sq_nonneg (ρ_w ^ 2)]
  have hρ2_le : ρ_w ^ 2 ≤ r_w ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hρ_pos) hρ_le_r 2
  have hW2_le : W ^ 2 ≤ 4 * r_w ^ 2 * ρ_w ^ 2 :=
    le_trans (le_trans hW2_a hW2_b)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hρ2_le (by norm_num)) (sq_nonneg ρ_w))
  rw [div_mul_eq_mul_div,
      div_le_div_iff₀ (pow_pos hrek_pos 4) (sq_pos_of_pos hr_w_pos)]
  calc 8 * M ^ 2 * W ^ 2 * r_w ^ 2
      ≤ 8 * M ^ 2 * (4 * r_w ^ 2 * ρ_w ^ 2) * r_w ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hW2_le (by positivity)) (sq_nonneg r_w)
    _ = 8192 * M ^ 2 * ρ_w ^ 2 * (r_w / 4) ^ 4 := by ring
    _ ≤ 16384 * M ^ 2 * ρ_w ^ 2 * (r_w / 4) ^ 4 :=
        mul_le_mul_of_nonneg_right
          (by linarith [mul_pos (sq_pos_of_pos hM_pos) (sq_pos_of_pos hρ_pos)])
          (by positivity)
    _ ≤ 16384 * M ^ 2 * ρ_w ^ 2 * r_ek ^ 4 :=
        mul_le_mul_of_nonneg_left hrek4 (by positivity)

private lemma outer_mid_cone_rek_and_u_bound4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {q w : Vec3} {Z_0 C_num_u : ℝ}
    (hΦw : D_out.Φ_align w = q)
    (hR_out_lt_half : D_out.R_out < euclidNorm3 w / 2)
    (hrw_ge1 : (1 : ℝ) ≤ euclidNorm3 w)
    (hCu_ge : 16 * (12 * G_tw.M ^ 2 + 16 * D_out.C_out) ≤ C_num_u)
    (hz_top_ge : Z_0 + 4 * D_out.C_out < (W_pot.z_Weyl ∘ D_out.Φ_align) ![0, 0, euclidNorm3 w])
    (hZ0_nn : 0 ≤ Z_0)
    (hhoriz_top :
      |(G_tw.u₃ ∘ D_out.Φ_align) ![w 0, w 1, euclidNorm3 w] -
        (G_tw.u₃ ∘ D_out.Φ_align) ![0, 0, euclidNorm3 w]| ≤
          (8 * D_out.C_out / (euclidNorm3 w) ^ 2) * (cylRadius3 w) ^ 2)
    (hW_lo : (7 / 8 : ℝ) * (cylRadius3 w) ^ 2 ≤
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q))
    (hW_pos : 0 < orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q))
    (hρ_sq_add : (cylRadius3 w) ^ 2 + (w 2) ^ 2 = (euclidNorm3 w) ^ 2)
    (hρ_le_r : cylRadius3 w ≤ euclidNorm3 w)
    (hmid : |w 2| ≤ euclidNorm3 w / 2) :
    let W₃_q := orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    euclidNorm3 w / 4 ≤ ekWeylRW W₃_q (W_pot.z_Weyl q) ∧
    |ekErnstU G_tw.M W_pot.a_W (Real.sqrt W₃_q) (W_pot.z_Weyl q) - G_tw.u₃ q| ≤
      (C_num_u / euclidNorm3 w) * (cylRadius3 w) ^ 2 := by
  intro W₃_q
  let S₀ := S.toExterior
  have hQout_sub_Q : D_out.Q_out ⊆ S₀.Q := D_out.Q_out_sub_Q_end.trans S.Q_end_sub_Q
  let u_al : Vec3 → ℝ := G_tw.u₃ ∘ D_out.Φ_align
  have hu_al_cd : ContDiffOn ℝ (⊤ : ℕ∞) u_al (exteriorBall3 D_out.R_out) :=
    G_tw.u₃_smooth.comp D_out.Φ_align_smooth
      fun _ hw => E_col.Q_sub_W_ball (hQout_sub_Q (D_out.Φ_align_maps hw))
  have hu_al_fderiv_bd := outer_aligned_twist_fderiv_bound4 S A E_col G_tw D_out
  let r_w : ℝ := euclidNorm3 w
  let ρ_w : ℝ := cylRadius3 w
  change ρ_w ^ 2 + (w 2) ^ 2 = r_w ^ 2 at hρ_sq_add
  change |w 2| ≤ r_w / 2 at hmid
  have hR_out_pos : 0 < D_out.R_out := lt_of_lt_of_le zero_lt_one D_out.R_out_ge_one
  have hr_w_pos : 0 < r_w := by linarith
  have hCout_pos : 0 < D_out.C_out := D_out.C_out_pos
  have hM_pos : 0 < G_tw.M := G_tw.M_pos
  have hρ_sq_ge : (3 / 4 : ℝ) * r_w ^ 2 ≤ ρ_w ^ 2 := by
    have hw2_sq : (w 2) ^ 2 ≤ (r_w / 2) ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg _) hmid
      rwa [← sq, ← sq, sq_abs] at this
    linarith
  have hr_ek_ge : r_w / 4 ≤ ekWeylRW W₃_q (W_pot.z_Weyl q) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ r_w / 4)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (r_w / 4) ^ 2 ≤ W₃_q := by
      have ha : (r_w / 4) ^ 2 ≤ (7 / 8 : ℝ) * ((3 / 4 : ℝ) * r_w ^ 2) := by
        have := sq_nonneg r_w; linarith
      have hb : (7 / 8 : ℝ) * ((3 / 4 : ℝ) * r_w ^ 2) ≤ (7 / 8 : ℝ) * ρ_w ^ 2 :=
        mul_le_mul_of_nonneg_left hρ_sq_ge (by norm_num)
      exact le_trans ha (le_trans hb hW_lo)
    linarith [sq_nonneg (W_pot.z_Weyl q)]
  refine ⟨hr_ek_ge, ?_⟩
  have hz_top_pos : 0 < (W_pot.z_Weyl ∘ D_out.Φ_align) ![0, 0, r_w] := by linarith
  have hu_top : u_al ![0, 0, r_w] = 4 * G_tw.M * W_pot.a_W := by
    have hw_top_out : (![0, 0, r_w] : Vec3) ∈ exteriorBall3 D_out.R_out := by
      apply mem_exteriorBall3_of_gt' (le_of_lt hR_out_pos)
      have h1 : r_w / 2 ≤ euclidNorm3 ![0, 0, r_w] :=
        le_euclidNorm3_of_sq_le (by positivity) (by
          unfold euclidNormSq3
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          have := sq_nonneg r_w; linarith)
      linarith
    have hΓ : D_out.Φ_align ![0, 0, r_w] ∈ W_pot.Γ_plus := by
      rw [W_pot.Γ_plus_def]
      exact ⟨hQout_sub_Q (D_out.Φ_align_maps hw_top_out),
        (D_out.axis_iff _ hw_top_out).mpr ⟨rfl, rfl⟩, hz_top_pos⟩
    exact W_pot.u₃_on_Γ_plus _ hΓ
  have hseg1_u : |u_al ![w 0, w 1, r_w] - u_al ![0, 0, r_w]| ≤ 8 * D_out.C_out := by
    have h2 : (8 * D_out.C_out / r_w ^ 2) * ρ_w ^ 2 ≤ 8 * D_out.C_out := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hr_w_pos)]
      exact mul_le_mul_of_nonneg_left
        (by linarith [sq_nonneg (w 2)] : ρ_w ^ 2 ≤ r_w ^ 2) (by positivity)
    exact le_trans hhoriz_top h2
  have hseg2_u : |u_al w - u_al ![w 0, w 1, r_w]| ≤ 8 * D_out.C_out := by
    let u₀ : Vec3 := ![w 0, w 1, r_w]
    have hnorm_v : ∀ t ∈ Icc (0 : ℝ) 1, r_w / 2 ≤ euclidNorm3 ((1 - t) • u₀ + t • w) := by
      intro t _
      have h1 : (r_w / 2) ^ 2 ≤ (w 0) ^ 2 + (w 1) ^ 2 := by
        have hsq01 : ρ_w ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 :=
          Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
        have hq4 : (r_w / 2) ^ 2 = (1 / 4 : ℝ) * r_w ^ 2 := by ring
        linarith [sq_nonneg r_w]
      have h2 : (w 0) ^ 2 + (w 1) ^ 2 ≤ euclidNormSq3 ((1 - t) • u₀ + t • w) := by
        unfold euclidNormSq3
        simp only [u₀, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        have hx0 : (1 - t) * w 0 + t * w 0 = w 0 := by ring
        have hx1 : (1 - t) * w 1 + t * w 1 = w 1 := by ring
        rw [hx0, hx1]
        linarith [sq_nonneg ((1 - t) * r_w + t * w 2)]
      exact le_euclidNorm3_of_sq_le (by positivity) (le_trans h1 h2)
    have hseg_v : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u₀ + t • w ∈ exteriorBall3 D_out.R_out := by
      intro t ht
      exact mem_exteriorBall3_of_gt' (le_of_lt hR_out_pos) (lt_of_lt_of_le hR_out_lt_half (hnorm_v t ht))
    refine abs_sub_le_of_fderiv_seg3 hu_al_cd hseg_v fun t ht => ?_
    let ut := (1 - t) • u₀ + t • w
    have hut := hseg_v t ht
    have hnu := hnorm_v t ht
    have hsum_eq : (∑ a : Fin 3, (w a - u₀ a) * fderiv ℝ u_al ut (basisVec3 a)) =
        (w 2 - r_w) * fderiv ℝ u_al ut (basisVec3 2) := by
      simp only [Fin.sum_univ_three, u₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      ring
    rw [hsum_eq, abs_mul]
    have hcyl_eq : cylRadius3 ut = ρ_w := by
      unfold cylRadius3 ρ_w
      simp only [ut, u₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hx0 : (1 - t) * w 0 + t * w 0 = w 0 := by ring
      have hx1 : (1 - t) * w 1 + t * w 1 = w 1 := by ring
      rw [hx0, hx1]; rfl
    have hfd2 := hu_al_fderiv_bd ut hut 2
    rw [hcyl_eq] at hfd2
    have hnu_sq : (r_w / 2) ^ 2 ≤ (euclidNorm3 ut) ^ 2 := by
      have := mul_self_le_mul_self (le_of_lt (half_pos hr_w_pos)) hnu
      rwa [← sq, ← sq] at this
    have hfd2' : |fderiv ℝ u_al ut (basisVec3 2)| ≤ 4 * D_out.C_out / r_w := by
      refine le_trans hfd2 ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hnu_sq) hr_w_pos]
      have h1 : D_out.C_out * ρ_w * r_w ≤ D_out.C_out * r_w * r_w :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ_le_r (le_of_lt hCout_pos)) (le_of_lt hr_w_pos)
      have h2 : D_out.C_out * r_w * r_w = 4 * D_out.C_out * (r_w / 2) ^ 2 := by ring
      have h3 : 4 * D_out.C_out * (r_w / 2) ^ 2 ≤ 4 * D_out.C_out * (euclidNorm3 ut) ^ 2 :=
        mul_le_mul_of_nonneg_left hnu_sq (by positivity)
      exact le_trans h1 (h2 ▸ h3)
    have hw2_sub : |w 2 - r_w| ≤ 2 * r_w := by
      have := abs_le.mp hmid
      rw [abs_le]; constructor <;> linarith
    calc |w 2 - r_w| * |fderiv ℝ u_al ut (basisVec3 2)|
        ≤ (2 * r_w) * (4 * D_out.C_out / r_w) :=
          mul_le_mul hw2_sub hfd2' (abs_nonneg _) (by positivity)
      _ = 8 * D_out.C_out := by field_simp [ne_of_gt hr_w_pos]; ring
  have hu_q_abs : |G_tw.u₃ q| ≤ 4 * G_tw.M ^ 2 + 16 * D_out.C_out := by
    have hq_ual : G_tw.u₃ q = u_al w := by dsimp only [u_al, Function.comp_apply]; rw [hΦw]
    rw [hq_ual]
    have htop_abs : |u_al ![0, 0, r_w]| = 4 * G_tw.M ^ 2 := by
      rw [hu_top, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos hM_pos, W_pot.abs_a_W_eq_M]; ring
    calc |u_al w|
        = |(u_al w - u_al ![w 0, w 1, r_w]) +
            (u_al ![w 0, w 1, r_w] - u_al ![0, 0, r_w]) + u_al ![0, 0, r_w]| := by ring_nf
      _ ≤ |(u_al w - u_al ![w 0, w 1, r_w]) +
            (u_al ![w 0, w 1, r_w] - u_al ![0, 0, r_w])| + |u_al ![0, 0, r_w]| := abs_add_le _ _
      _ ≤ |u_al w - u_al ![w 0, w 1, r_w]| +
            |u_al ![w 0, w 1, r_w] - u_al ![0, 0, r_w]| + |u_al ![0, 0, r_w]| := by
          linarith [abs_add_le (u_al w - u_al ![w 0, w 1, r_w])
            (u_al ![w 0, w 1, r_w] - u_al ![0, 0, r_w])]
      _ ≤ 8 * D_out.C_out + 8 * D_out.C_out + 4 * G_tw.M ^ 2 := by linarith [htop_abs]
      _ = 4 * G_tw.M ^ 2 + 16 * D_out.C_out := by ring
  have huek_abs : |ekErnstU G_tw.M W_pot.a_W (Real.sqrt W₃_q) (W_pot.z_Weyl q)| ≤ 8 * G_tw.M ^ 2 := by
    have hsum_q : 0 < W₃_q + (W_pot.z_Weyl q) ^ 2 := by positivity
    rw [ekErnstU_sqrt_eq_ekUW G_tw.M W_pot.a_W (le_of_lt hW_pos) hsum_q]
    exact ekUW_abs_bound hM_pos W_pot.abs_a_W_eq_M (le_of_lt hW_pos) hsum_q
  have hdiff_u : |ekErnstU G_tw.M W_pot.a_W (Real.sqrt W₃_q) (W_pot.z_Weyl q) - G_tw.u₃ q| ≤
      12 * G_tw.M ^ 2 + 16 * D_out.C_out := by
    calc |ekErnstU G_tw.M W_pot.a_W (Real.sqrt W₃_q) (W_pot.z_Weyl q) - G_tw.u₃ q|
        ≤ |ekErnstU G_tw.M W_pot.a_W (Real.sqrt W₃_q) (W_pot.z_Weyl q)| + |G_tw.u₃ q| := abs_sub _ _
      _ ≤ 8 * G_tw.M ^ 2 + (4 * G_tw.M ^ 2 + 16 * D_out.C_out) := add_le_add huek_abs hu_q_abs
      _ = 12 * G_tw.M ^ 2 + 16 * D_out.C_out := by ring
  have h1 : 12 * G_tw.M ^ 2 + 16 * D_out.C_out ≤
      (16 * (12 * G_tw.M ^ 2 + 16 * D_out.C_out) / r_w) * ρ_w ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr_w_pos]
    have h4ρ : r_w ^ 2 ≤ 4 * ρ_w ^ 2 := by linarith [sq_nonneg r_w]
    have hrw_le_sq : r_w ≤ r_w ^ 2 := by
      have := mul_le_mul_of_nonneg_right hrw_ge1 (le_of_lt hr_w_pos)
      rwa [one_mul, ← sq] at this
    have hrw_ρ : r_w ≤ 16 * ρ_w ^ 2 := by linarith [sq_nonneg ρ_w]
    have hK_nn : 0 ≤ 12 * G_tw.M ^ 2 + 16 * D_out.C_out := by positivity
    calc (12 * G_tw.M ^ 2 + 16 * D_out.C_out) * r_w
        ≤ (12 * G_tw.M ^ 2 + 16 * D_out.C_out) * (16 * ρ_w ^ 2) :=
          mul_le_mul_of_nonneg_left hrw_ρ hK_nn
      _ = 16 * (12 * G_tw.M ^ 2 + 16 * D_out.C_out) * ρ_w ^ 2 := by ring
  refine le_trans hdiff_u (le_trans h1 ?_)
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_iff_of_pos_right hr_w_pos).mpr hCu_ge) (sq_nonneg _)

/-- Uniform outer asymptotic decay of the Mazur deviation `σ(q) → 0` as
`euclidNorm3 (S₀.Ψ₃_inv q) → ∞` across all off-axis points `q ∈ S₀.Q \ Axis₃`. -/
theorem mazur_deviation_outer_decay4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    let X : Vec3 → ℝ := fun q => killingNorm4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
    let X_ek : Vec3 → ℝ := fun q => ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)
    let u_ek : Vec3 → ℝ := fun q => ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)
    ∀ η > (0 : ℝ), ∃ R_η > (1 : ℝ),
      ∀ q ∈ S.toExterior.Q,
        A.Z (spacetimePoint4 0 q) ≠ 0 →
          R_η ≤ euclidNorm3 (S.toExterior.Ψ₃_inv q) →
            deviation X G_tw.u₃ X_ek u_ek q ≤ η := by
  intro X W₃ ρ X_ek u_ek η hη_pos
  let S₀ := S.toExterior
  have hQout_sub_Q : D_out.Q_out ⊆ S₀.Q := D_out.Q_out_sub_Q_end.trans S.Q_end_sub_Q
  let z_al : Vec3 → ℝ := W_pot.z_Weyl ∘ D_out.Φ_align
  let u_al : Vec3 → ℝ := G_tw.u₃ ∘ D_out.Φ_align
  let R_star : ℝ := max (2 * D_out.R_out + 4) (max (8 * D_out.C_out) (4 * G_tw.M))
  have hR_out_pos : 0 < D_out.R_out := lt_of_lt_of_le zero_lt_one D_out.R_out_ge_one
  have hR_star_gt_out : D_out.R_out < R_star := by
    have : 2 * D_out.R_out + 4 ≤ R_star := le_max_left _ _
    linarith
  have hR_star_ge_8C : 8 * D_out.C_out ≤ R_star :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  let Z_0 : ℝ := max |z_al ![0, 0, R_star]| |z_al ![0, 0, -R_star]|
  obtain ⟨hz_ray_pos, hz_ray_neg, hhoriz_seg_all⟩ :=
    outer_aligned_z_ray_and_horiz_bounds4 S A E_col G_tw D_out W_pot
      hR_star_gt_out hR_star_ge_8C (le_max_left _ _) (le_max_right _ _)
  let C_num_X : ℝ := 2 * D_out.C_out + 180 * G_tw.M
  let C_num_u : ℝ := 8 * D_out.C_out + 16384 * G_tw.M ^ 2 +
      16 * (12 * G_tw.M ^ 2 + 16 * D_out.C_out)
  let C_tot : ℝ := 4 * (C_num_X ^ 2 + C_num_u ^ 2)
  let B : ℝ := max (16 * (Z_0 + R_star + 4 * D_out.C_out + 20 * G_tw.M + 1))
      (Real.sqrt (C_tot / η) + 1)
  have hB_gt_out : D_out.R_out < B := by
    have hZ_nn : 0 ≤ Z_0 := le_max_of_le_left (abs_nonneg _)
    have hC_pos := D_out.C_out_pos
    have hM_pos := G_tw.M_pos
    have h1 : 16 * (Z_0 + R_star + 4 * D_out.C_out + 20 * G_tw.M + 1) ≤ B := le_max_left _ _
    linarith
  obtain ⟨R_B, hRB_gt1, hcov_B⟩ := D_out.covers_outer B hB_gt_out
  refine ⟨R_B + 1, by linarith, fun q hq_Q hZ_ne hr_ge => ?_⟩
  obtain ⟨hq_Qout, hr_w_gt⟩ := hcov_B q hq_Q (by linarith)
  let w : Vec3 := D_out.Φ_align_inv q
  have hw_out : w ∈ exteriorBall3 D_out.R_out := D_out.Φ_align_inv_maps hq_Qout
  have hΦw : D_out.Φ_align w = q := D_out.Φ_align_right_inv q hq_Qout
  let r_w : ℝ := euclidNorm3 w
  let ρ_w : ℝ := cylRadius3 w
  have hr_w_gt_B : B < r_w := hr_w_gt
  have hB_ge16 : 16 * (Z_0 + R_star + 4 * D_out.C_out + 20 * G_tw.M + 1) ≤ B := le_max_left _ _
  have hZ0_nn : 0 ≤ Z_0 := le_max_of_le_left (abs_nonneg _)
  have hCout_pos : 0 < D_out.C_out := D_out.C_out_pos
  have hM_pos : 0 < G_tw.M := G_tw.M_pos
  have hr_w_pos : 0 < r_w := lt_trans (lt_trans hR_out_pos hB_gt_out) hr_w_gt_B
  have hρ_w_pos : 0 < ρ_w := by
    have hnot01 : ¬(w 0 = 0 ∧ w 1 = 0) := by
      intro h01; apply hZ_ne; rw [← hΦw]; exact (D_out.axis_iff w hw_out).mpr h01
    have hsq_pos : 0 < (w 0) ^ 2 + (w 1) ^ 2 := by
      by_contra hnp
      exact hnot01 (eq_zero_of_not_add_sq_pos hnp)
    exact Real.sqrt_pos.mpr hsq_pos
  have hρ_sq_add : ρ_w ^ 2 + (w 2) ^ 2 = r_w ^ 2 := by
    have h1 : ρ_w ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have h2 : r_w ^ 2 = euclidNormSq3 w := sq_euclidNorm3 w
    rw [h1, h2]; unfold euclidNormSq3; simp only [Fin.sum_univ_three]
  have hρ_le_r : ρ_w ≤ r_w := by
    have h1 : ρ_w ^ 2 ≤ r_w ^ 2 := by linarith [sq_nonneg (w 2)]
    rw [← Real.sqrt_sq (le_of_lt hρ_w_pos), ← Real.sqrt_sq (le_of_lt hr_w_pos)]
    exact Real.sqrt_le_sqrt h1
  have hCout_div_rw : D_out.C_out / r_w ≤ 1 / 8 := by
    rw [div_le_iff₀ hr_w_pos]; linarith
  have hX_diff : |X q - ρ_w ^ 2| ≤ (D_out.C_out / r_w) * ρ_w ^ 2 := by
    dsimp only [X, ρ_w, r_w]; rw [← hΦw]; exact D_out.axial_norm_bound w hw_out
  have hW_diff : |W₃ q - ρ_w ^ 2| ≤ (D_out.C_out / r_w) * ρ_w ^ 2 := by
    dsimp only [W₃, ρ_w, r_w]; rw [← hΦw]; exact D_out.orbit_area_bound w hw_out
  have hX_lo : (7 / 8 : ℝ) * ρ_w ^ 2 ≤ X q := by
    have h1 := (abs_le.mp hX_diff).1
    have h2 : (D_out.C_out / r_w) * ρ_w ^ 2 ≤ (1 / 8 : ℝ) * ρ_w ^ 2 :=
      mul_le_mul_of_nonneg_right hCout_div_rw (sq_nonneg _)
    linarith
  have hW_lo : (7 / 8 : ℝ) * ρ_w ^ 2 ≤ W₃ q := by
    have h1 := (abs_le.mp hW_diff).1
    have h2 : (D_out.C_out / r_w) * ρ_w ^ 2 ≤ (1 / 8 : ℝ) * ρ_w ^ 2 :=
      mul_le_mul_of_nonneg_right hCout_div_rw (sq_nonneg _)
    linarith
  have hW_hi : W₃ q ≤ (9 / 8 : ℝ) * ρ_w ^ 2 := by
    have h1 := (abs_le.mp hW_diff).2
    have h2 : (D_out.C_out / r_w) * ρ_w ^ 2 ≤ (1 / 8 : ℝ) * ρ_w ^ 2 :=
      mul_le_mul_of_nonneg_right hCout_div_rw (sq_nonneg _)
    linarith
  have hX_pos : 0 < X q := lt_of_lt_of_le (by positivity) hX_lo
  have hW_pos : 0 < W₃ q := lt_of_lt_of_le (by positivity) hW_lo
  have hhoriz_seg : ∀ z_f : ℝ, r_w / 2 ≤ |z_f| →
      |z_al ![w 0, w 1, z_f] - z_al ![0, 0, z_f]| ≤ 4 * D_out.C_out ∧
      |u_al ![w 0, w 1, z_f] - u_al ![0, 0, z_f]| ≤ (8 * D_out.C_out / r_w ^ 2) * ρ_w ^ 2 :=
    hhoriz_seg_all w (by
      have : 2 * D_out.R_out + 4 ≤ R_star := le_max_left _ _
      linarith)
  let r_ek : ℝ := ekWeylRW (W₃ q) (W_pot.z_Weyl q)
  have hr_ek_and_u :
      r_w / 4 ≤ r_ek ∧ |u_ek q - G_tw.u₃ q| ≤ (C_num_u / r_w) * ρ_w ^ 2 := by
    by_cases hmid : |w 2| ≤ r_w / 2
    · have hrw_ge_Rs : R_star ≤ r_w := by linarith
      have hz_top_ge : Z_0 + 4 * D_out.C_out < z_al ![0, 0, r_w] := by
        have h1 := hz_ray_pos r_w hrw_ge_Rs; linarith
      have hCu_ge : 16 * (12 * G_tw.M ^ 2 + 16 * D_out.C_out) ≤ C_num_u := by
        dsimp only [C_num_u]; linarith [sq_nonneg G_tw.M, hCout_pos]
      exact outer_mid_cone_rek_and_u_bound4 S A E_col G_tw D_out W_pot hΦw
        (by linarith) (by linarith) hCu_ge hz_top_ge hZ0_nn
        (hhoriz_seg r_w (by rw [abs_of_pos hr_w_pos]; linarith)).2
        hW_lo hW_pos hρ_sq_add hρ_le_r hmid
    · have hw2_gt : r_w / 2 < |w 2| := not_le.mp hmid
      have hw_eta : (![w 0, w 1, w 2] : Vec3) = w := by ext i; fin_cases i <;> rfl
      have hw_ax_out : (![0, 0, w 2] : Vec3) ∈ exteriorBall3 D_out.R_out := by
        apply mem_exteriorBall3_of_gt' (le_of_lt hR_out_pos)
        have h1 : r_w / 2 ≤ euclidNorm3 ![0, 0, w 2] :=
          le_euclidNorm3_of_sq_le (by positivity) (by
            unfold euclidNormSq3
            simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            have hsq := mul_self_le_mul_self (by positivity) (le_of_lt hw2_gt)
            rw [← sq, ← sq, sq_abs] at hsq
            linarith)
        linarith
      have hCu_tail : (8 * D_out.C_out + 16384 * G_tw.M ^ 2) / r_w ^ 2 ≤ C_num_u / r_w := by
        have hrw_ge1 : (1 : ℝ) ≤ r_w := by linarith
        rw [div_le_div_iff₀ (sq_pos_of_pos hr_w_pos) hr_w_pos]
        have hCu_lo : 8 * D_out.C_out + 16384 * G_tw.M ^ 2 ≤ C_num_u := by
          dsimp only [C_num_u]; linarith [sq_nonneg G_tw.M, hCout_pos]
        calc (8 * D_out.C_out + 16384 * G_tw.M ^ 2) * r_w
            ≤ C_num_u * r_w := mul_le_mul_of_nonneg_right hCu_lo (le_of_lt hr_w_pos)
          _ = C_num_u * (1 * r_w) := by ring
          _ ≤ C_num_u * (r_w * r_w) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hrw_ge1 (le_of_lt hr_w_pos))
                (le_trans (by positivity) hCu_lo)
          _ = C_num_u * r_w ^ 2 := by ring
      obtain ⟨hz_h, hu_h⟩ := hhoriz_seg (w 2) (le_of_lt hw2_gt)
      rw [hw_eta] at hz_h hu_h
      have hz_q_eq : W_pot.z_Weyl q = z_al w := by
        dsimp only [z_al, Function.comp_apply]; rw [hΦw]
      have hu_q_eq : G_tw.u₃ q = u_al w := by
        dsimp only [u_al, Function.comp_apply]; rw [hΦw]
      rcases lt_or_ge (w 2) 0 with hw2_neg | hw2_nn
      · have hnw2_gt : r_w / 2 < -w 2 := by rwa [abs_of_neg hw2_neg] at hw2_gt
        have hnw2_ge_Rs : R_star ≤ -w 2 := by linarith
        have hz_ax_hi : z_al ![0, 0, w 2] ≤ -(r_w / 4) - 4 * D_out.C_out := by
          have h1 := hz_ray_neg (-w 2) hnw2_ge_Rs
          simp only [neg_neg] at h1; linarith
        have hz_q_le : W_pot.z_Weyl q ≤ -(r_w / 4) := by
          rw [hz_q_eq]; linarith [(abs_le.mp hz_h).2]
        have hr_ek_ge : r_w / 4 ≤ r_ek := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ r_w / 4)]
          refine Real.sqrt_le_sqrt ?_
          have h1 : r_w / 4 ≤ -W_pot.z_Weyl q := by linarith
          have h2 := mul_self_le_mul_self (by positivity) h1
          rw [← sq, ← sq, neg_sq] at h2
          linarith
        refine ⟨hr_ek_ge, ?_⟩
        have hu_ax : u_al ![0, 0, w 2] = -(4 * G_tw.M * W_pot.a_W) := by
          have hΓ : D_out.Φ_align ![0, 0, w 2] ∈ W_pot.Γ_minus := by
            rw [W_pot.Γ_minus_def]
            exact ⟨hQout_sub_Q (D_out.Φ_align_maps hw_ax_out),
              (D_out.axis_iff _ hw_ax_out).mpr ⟨rfl, rfl⟩,
              by change z_al ![0, 0, w 2] < 0; linarith⟩
          exact W_pot.u₃_on_Γ_minus _ hΓ
        have huek_bd : |u_ek q - (-(4 * G_tw.M * W_pot.a_W))| ≤
            (16384 * G_tw.M ^ 2 / r_w ^ 2) * ρ_w ^ 2 := by
          dsimp only [u_ek, ρ]
          have hsum_q : 0 < W₃ q + (W_pot.z_Weyl q) ^ 2 := by positivity
          rw [ekErnstU_sqrt_eq_ekUW G_tw.M W_pot.a_W (le_of_lt hW_pos) hsum_q]
          have hneg_id : ekUW G_tw.M W_pot.a_W (W₃ q) (W_pot.z_Weyl q) - (-(4 * G_tw.M * W_pot.a_W)) =
              -(ekUW G_tw.M W_pot.a_W (W₃ q) (-W_pot.z_Weyl q) - 4 * G_tw.M * W_pot.a_W) := by
            rw [ekUW_neg_z]; ring
          rw [hneg_id, abs_neg]
          have hr_neg : ekWeylRW (W₃ q) (-W_pot.z_Weyl q) = r_ek := by
            dsimp only [r_ek, ekWeylRW]; rw [neg_sq]
          have hr_ge_M : G_tw.M ≤ ekWeylRW (W₃ q) (-W_pot.z_Weyl q) := by
            rw [hr_neg]; linarith
          have h1 := ekUW_sub_pos_axis_bound hM_pos W_pot.abs_a_W_eq_M (le_of_lt hW_pos)
            (by linarith : 0 < -W_pot.z_Weyl q) hr_ge_M
          rw [hr_neg] at h1
          exact outer_polar_ekUW_tail_scale4 hM_pos hW_pos hr_w_pos hρ_le_r hρ_w_pos
            hW_hi hr_ek_ge h1
        rw [← hu_ax] at huek_bd
        have hsum_u : |u_ek q - G_tw.u₃ q| ≤
            ((8 * D_out.C_out + 16384 * G_tw.M ^ 2) / r_w ^ 2) * ρ_w ^ 2 := by
          rw [hu_q_eq]
          calc |u_ek q - u_al w|
              = |(u_ek q - u_al ![0, 0, w 2]) - (u_al w - u_al ![0, 0, w 2])| := by ring_nf
            _ ≤ |u_ek q - u_al ![0, 0, w 2]| + |u_al w - u_al ![0, 0, w 2]| := abs_sub _ _
            _ ≤ (16384 * G_tw.M ^ 2 / r_w ^ 2) * ρ_w ^ 2 + (8 * D_out.C_out / r_w ^ 2) * ρ_w ^ 2 :=
                add_le_add huek_bd hu_h
            _ = ((8 * D_out.C_out + 16384 * G_tw.M ^ 2) / r_w ^ 2) * ρ_w ^ 2 := by ring
        exact le_trans hsum_u (mul_le_mul_of_nonneg_right hCu_tail (sq_nonneg _))
      · have hw2_gt' : r_w / 2 < w 2 := by rwa [abs_of_nonneg hw2_nn] at hw2_gt
        have hw2_ge_Rs : R_star ≤ w 2 := by linarith
        have hz_ax_lo : r_w / 4 + 4 * D_out.C_out ≤ z_al ![0, 0, w 2] := by
          have h1 := hz_ray_pos (w 2) hw2_ge_Rs; linarith
        have hz_q_ge : r_w / 4 ≤ W_pot.z_Weyl q := by
          rw [hz_q_eq]; linarith [(abs_le.mp hz_h).1]
        have hr_ek_ge : r_w / 4 ≤ r_ek := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ r_w / 4)]
          refine Real.sqrt_le_sqrt ?_
          have h2 := mul_self_le_mul_self (by positivity) hz_q_ge
          rw [← sq, ← sq] at h2
          linarith
        refine ⟨hr_ek_ge, ?_⟩
        have hu_ax : u_al ![0, 0, w 2] = 4 * G_tw.M * W_pot.a_W := by
          have hΓ : D_out.Φ_align ![0, 0, w 2] ∈ W_pot.Γ_plus := by
            rw [W_pot.Γ_plus_def]
            exact ⟨hQout_sub_Q (D_out.Φ_align_maps hw_ax_out),
              (D_out.axis_iff _ hw_ax_out).mpr ⟨rfl, rfl⟩,
              by change 0 < z_al ![0, 0, w 2]; linarith⟩
          exact W_pot.u₃_on_Γ_plus _ hΓ
        have huek_bd : |u_ek q - 4 * G_tw.M * W_pot.a_W| ≤
            (16384 * G_tw.M ^ 2 / r_w ^ 2) * ρ_w ^ 2 := by
          dsimp only [u_ek, ρ]
          have hsum_q : 0 < W₃ q + (W_pot.z_Weyl q) ^ 2 := by positivity
          rw [ekErnstU_sqrt_eq_ekUW G_tw.M W_pot.a_W (le_of_lt hW_pos) hsum_q]
          have hr_ge_M : G_tw.M ≤ r_ek := by linarith
          have h1 := ekUW_sub_pos_axis_bound hM_pos W_pot.abs_a_W_eq_M (le_of_lt hW_pos)
            (by linarith : 0 < W_pot.z_Weyl q) hr_ge_M
          exact outer_polar_ekUW_tail_scale4 hM_pos hW_pos hr_w_pos hρ_le_r hρ_w_pos
            hW_hi hr_ek_ge h1
        rw [← hu_ax] at huek_bd
        have hsum_u : |u_ek q - G_tw.u₃ q| ≤
            ((8 * D_out.C_out + 16384 * G_tw.M ^ 2) / r_w ^ 2) * ρ_w ^ 2 := by
          rw [hu_q_eq]
          calc |u_ek q - u_al w|
              = |(u_ek q - u_al ![0, 0, w 2]) - (u_al w - u_al ![0, 0, w 2])| := by ring_nf
            _ ≤ |u_ek q - u_al ![0, 0, w 2]| + |u_al w - u_al ![0, 0, w 2]| := abs_sub _ _
            _ ≤ (16384 * G_tw.M ^ 2 / r_w ^ 2) * ρ_w ^ 2 + (8 * D_out.C_out / r_w ^ 2) * ρ_w ^ 2 :=
                add_le_add huek_bd hu_h
            _ = ((8 * D_out.C_out + 16384 * G_tw.M ^ 2) / r_w ^ 2) * ρ_w ^ 2 := by ring
        exact le_trans hsum_u (mul_le_mul_of_nonneg_right hCu_tail (sq_nonneg _))
  obtain ⟨hr_ek_ge, hu_diff_bd⟩ := hr_ek_and_u
  have hr_ek_ge_M : G_tw.M ≤ r_ek := by linarith
  have hFX_sub := ekXFactorW_sub_one_bound hM_pos (le_of_lt hW_pos) hr_ek_ge_M
  have hFX_div : 20 * G_tw.M / ekWeylRW (W₃ q) (W_pot.z_Weyl q) ≤ 80 * G_tw.M / r_w := by
    change 20 * G_tw.M / r_ek ≤ 80 * G_tw.M / r_w
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hr_ek_ge) hr_w_pos]
    calc 20 * G_tw.M * r_w = 80 * G_tw.M * (r_w / 4) := by ring
      _ ≤ 80 * G_tw.M * r_ek := mul_le_mul_of_nonneg_left hr_ek_ge (by positivity)
  have hFX_sub_rw : |ekXFactorW G_tw.M (W₃ q) (W_pot.z_Weyl q) - 1| ≤ 80 * G_tw.M / r_w :=
    le_trans hFX_sub hFX_div
  have hFX_lo : (3 / 4 : ℝ) ≤ ekXFactorW G_tw.M (W₃ q) (W_pot.z_Weyl q) := by
    have h1 := (abs_le.mp hFX_sub_rw).1
    have h2 : 80 * G_tw.M / r_w ≤ 1 / 4 := by rw [div_le_iff₀ hr_w_pos]; linarith
    linarith
  have hXek_eq : X_ek q = W₃ q * ekXFactorW G_tw.M (W₃ q) (W_pot.z_Weyl q) :=
    ekErnstX_sqrt_eq_mul_ekXFactorW G_tw.M (le_of_lt hW_pos) (W_pot.z_Weyl q)
  have hXek_lo : (1 / 2 : ℝ) * ρ_w ^ 2 ≤ X_ek q := by
    rw [hXek_eq]
    calc (1 / 2 : ℝ) * ρ_w ^ 2 ≤ ((7 / 8 : ℝ) * ρ_w ^ 2) * (3 / 4 : ℝ) := by
          have := sq_nonneg ρ_w; linarith
      _ ≤ W₃ q * ekXFactorW G_tw.M (W₃ q) (W_pot.z_Weyl q) :=
          mul_le_mul hW_lo hFX_lo (by norm_num) (le_of_lt hW_pos)
  have hXek_pos : 0 < X_ek q := lt_of_lt_of_le (by positivity) hXek_lo
  have hXek_diff : |X_ek q - X q| ≤ (C_num_X / r_w) * ρ_w ^ 2 := by
    rw [hXek_eq]
    have hid : W₃ q * ekXFactorW G_tw.M (W₃ q) (W_pot.z_Weyl q) - X q =
        W₃ q * (ekXFactorW G_tw.M (W₃ q) (W_pot.z_Weyl q) - 1) +
          (W₃ q - ρ_w ^ 2) - (X q - ρ_w ^ 2) := by ring
    rw [hid]
    have ht1 : |W₃ q * (ekXFactorW G_tw.M (W₃ q) (W_pot.z_Weyl q) - 1)| ≤
        (90 * G_tw.M / r_w) * ρ_w ^ 2 := by
      rw [abs_mul, abs_of_pos hW_pos]
      calc W₃ q * |ekXFactorW G_tw.M (W₃ q) (W_pot.z_Weyl q) - 1|
          ≤ ((9 / 8 : ℝ) * ρ_w ^ 2) * (80 * G_tw.M / r_w) :=
            mul_le_mul hW_hi hFX_sub_rw (abs_nonneg _) (by positivity)
        _ = (90 * G_tw.M / r_w) * ρ_w ^ 2 := by ring
    calc |W₃ q * (ekXFactorW G_tw.M (W₃ q) (W_pot.z_Weyl q) - 1) +
            (W₃ q - ρ_w ^ 2) - (X q - ρ_w ^ 2)|
        ≤ |W₃ q * (ekXFactorW G_tw.M (W₃ q) (W_pot.z_Weyl q) - 1) + (W₃ q - ρ_w ^ 2)| +
            |X q - ρ_w ^ 2| := abs_sub _ _
      _ ≤ |W₃ q * (ekXFactorW G_tw.M (W₃ q) (W_pot.z_Weyl q) - 1)| +
            |W₃ q - ρ_w ^ 2| + |X q - ρ_w ^ 2| := by
            linarith [abs_add_le (W₃ q * (ekXFactorW G_tw.M (W₃ q) (W_pot.z_Weyl q) - 1))
              (W₃ q - ρ_w ^ 2)]
      _ ≤ (90 * G_tw.M / r_w) * ρ_w ^ 2 + (D_out.C_out / r_w) * ρ_w ^ 2 +
            (D_out.C_out / r_w) * ρ_w ^ 2 := by linarith
      _ ≤ (C_num_X / r_w) * ρ_w ^ 2 := by
            have : (90 * G_tw.M / r_w) * ρ_w ^ 2 + (D_out.C_out / r_w) * ρ_w ^ 2 +
                (D_out.C_out / r_w) * ρ_w ^ 2 =
                ((2 * D_out.C_out + 90 * G_tw.M) / r_w) * ρ_w ^ 2 := by ring
            rw [this]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [div_le_div_iff_of_pos_right hr_w_pos]
            dsimp only [C_num_X]; linarith
  have hdev_eq_rat : deviation X G_tw.u₃ X_ek u_ek q =
      ((X_ek q - X q) ^ 2 + (u_ek q - G_tw.u₃ q) ^ 2) / (X q * X_ek q) :=
    (mazur_deviation_rat_on_Q4 S A E_col G_tw D_out W_pot q hq_Q hZ_ne).2.2.2
  rw [hdev_eq_rat]
  have hden_lo : (1 / 4 : ℝ) * ρ_w ^ 4 ≤ X q * X_ek q := by
    calc (1 / 4 : ℝ) * ρ_w ^ 4 ≤ ((7 / 8 : ℝ) * ρ_w ^ 2) * ((1 / 2 : ℝ) * ρ_w ^ 2) := by
          have := sq_nonneg (ρ_w ^ 2); linarith
      _ ≤ X q * X_ek q := mul_le_mul hX_lo hXek_lo (by positivity) (le_of_lt hX_pos)
  have hsqX : (X_ek q - X q) ^ 2 ≤ (C_num_X ^ 2 / r_w ^ 2) * ρ_w ^ 4 := by
    have h1 := mul_self_le_mul_self (abs_nonneg _) hXek_diff
    rw [← sq, ← sq, sq_abs] at h1
    calc (X_ek q - X q) ^ 2 ≤ ((C_num_X / r_w) * ρ_w ^ 2) ^ 2 := h1
      _ = (C_num_X ^ 2 / r_w ^ 2) * ρ_w ^ 4 := by ring
  have hsqu : (u_ek q - G_tw.u₃ q) ^ 2 ≤ (C_num_u ^ 2 / r_w ^ 2) * ρ_w ^ 4 := by
    have h1 := mul_self_le_mul_self (abs_nonneg _) hu_diff_bd
    rw [← sq, ← sq, sq_abs] at h1
    calc (u_ek q - G_tw.u₃ q) ^ 2 ≤ ((C_num_u / r_w) * ρ_w ^ 2) ^ 2 := h1
      _ = (C_num_u ^ 2 / r_w ^ 2) * ρ_w ^ 4 := by ring
  have hdev_le_C : ((X_ek q - X q) ^ 2 + (u_ek q - G_tw.u₃ q) ^ 2) / (X q * X_ek q) ≤
      C_tot / r_w ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos hX_pos hXek_pos) (sq_pos_of_pos hr_w_pos)]
    have hnum_le : ((X_ek q - X q) ^ 2 + (u_ek q - G_tw.u₃ q) ^ 2) * r_w ^ 2 ≤
        (C_num_X ^ 2 + C_num_u ^ 2) * ρ_w ^ 4 := by
      have hsum_le := add_le_add hsqX hsqu
      have hmul := mul_le_mul_of_nonneg_right hsum_le (sq_nonneg r_w)
      have hrhs : ((C_num_X ^ 2 / r_w ^ 2) * ρ_w ^ 4 + (C_num_u ^ 2 / r_w ^ 2) * ρ_w ^ 4) *
          r_w ^ 2 = (C_num_X ^ 2 + C_num_u ^ 2) * ρ_w ^ 4 := by
        field_simp [ne_of_gt (sq_pos_of_pos hr_w_pos)]
      linarith
    calc ((X_ek q - X q) ^ 2 + (u_ek q - G_tw.u₃ q) ^ 2) * r_w ^ 2
        ≤ (C_num_X ^ 2 + C_num_u ^ 2) * ρ_w ^ 4 := hnum_le
      _ = C_tot * ((1 / 4 : ℝ) * ρ_w ^ 4) := by dsimp only [C_tot]; ring
      _ ≤ C_tot * (X q * X_ek q) := mul_le_mul_of_nonneg_left hden_lo (by positivity)
  refine le_trans hdev_le_C ?_
  rw [div_le_iff₀ (sq_pos_of_pos hr_w_pos), mul_comm]
  have hB_sq : Real.sqrt (C_tot / η) < r_w := by
    have : Real.sqrt (C_tot / η) + 1 ≤ B := le_max_right _ _
    linarith
  have h1 : C_tot / η ≤ r_w ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) (le_of_lt hB_sq)
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at hsq
  exact (div_le_iff₀ hη_pos).mp h1

/-! ### 5. Global Exhaustion Maximum Principle & Off-Axis Extremal Kerr Ernst Identification -/

private lemma mem_closedShell3_iff_norm {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) {u : Vec3} :
    u ∈ closedShell3 r₁ r₂ ↔ r₁ ≤ euclidNorm3 u ∧ euclidNorm3 u ≤ r₂ := by
  change (r₁ ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ r₂ ^ 2) ↔ _
  rw [← sq_euclidNorm3 u]
  have hnn : 0 ≤ euclidNorm3 u := Real.sqrt_nonneg _
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-- Global uniform bound on the Mazur deviation `σ` across all of `S₀.Q \ Axis₃`. -/
lemma exists_global_mazur_deviation_bound4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    let X : Vec3 → ℝ := fun q => killingNorm4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
    let X_ek : Vec3 → ℝ := fun q => ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)
    let u_ek : Vec3 → ℝ := fun q => ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)
    ∃ C_σ : ℝ, 0 ≤ C_σ ∧
      ∀ q ∈ S.toExterior.Q,
        A.Z (spacetimePoint4 0 q) ≠ 0 →
          deviation X G_tw.u₃ X_ek u_ek q ≤ C_σ := by
  intro X W₃ ρ X_ek u_ek
  let S₀ := S.toExterior
  obtain ⟨R_1, hR1_gt1, hdecay1⟩ :=
    mazur_deviation_outer_decay4 S A E_col G_tw D_out W_pot 1 zero_lt_one
  have hR1_nn : 0 ≤ R_1 := le_of_lt (lt_trans zero_lt_one hR1_gt1)
  let K : Set Vec3 := S₀.Ψ₃ '' closedShell3 1 R_1
  have hsh_sub_in : closedShell3 1 R_1 ⊆ exteriorBall3 S₀.r_in := by
    intro u hu
    change S₀.r_in ^ 2 < euclidNormSq3 u
    have h1 : (1 : ℝ) ^ 2 ≤ euclidNormSq3 u := hu.1
    nlinarith [S₀.r_in_pos, S₀.r_in_lt_one]
  have hK_cpt : IsCompact K :=
    (isCompact_closedShell3 1 R_1).image_of_continuousOn
      ((contDiffOn_pi.mpr S₀.Ψ₃_smooth).continuousOn.mono hsh_sub_in)
  have hK_sub_QH : K ⊆ S₀.Q ∪ S₀.horizonSection3 := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hu_ge1, _⟩ := (mem_closedShell3_iff_norm zero_le_one hR1_nn).mp hu
    rcases eq_or_lt_of_le hu_ge1 with h1 | hgt1
    · right; refine ⟨u, ?_, rfl⟩
      change euclidNormSq3 u = 1; rw [← sq_euclidNorm3 u, ← h1, one_pow]
    · left; rw [S₀.Q_eq_image]; refine ⟨u, ?_, rfl⟩
      change (1 : ℝ) ^ 2 < euclidNormSq3 u; rw [← sq_euclidNorm3 u]; nlinarith
  have hloc : ∀ q : Vec3, ∃ (V : Set Vec3) (C_q : ℝ),
      IsOpen V ∧ (q ∈ K → q ∈ V) ∧ 0 ≤ C_q ∧
      (q ∈ K → ∀ y ∈ V ∩ S₀.Q, A.Z (spacetimePoint4 0 y) ≠ 0 →
        deviation X G_tw.u₃ X_ek u_ek y ≤ C_q) := by
    intro q
    by_cases hqK : q ∈ K
    · obtain ⟨V, C_q, hVo, hqV, hC_nn, hbd⟩ :=
        exists_local_mazur_deviation_bound_on_closure4 S A E_col G_tw D_out W_pot (hK_sub_QH hqK)
      exact ⟨V, C_q, hVo, fun _ => hqV, hC_nn, fun _ => hbd⟩
    · exact ⟨Set.univ, 0, isOpen_univ, fun h => absurd h hqK, le_rfl, fun h => absurd h hqK⟩
  choose V_of C_of hV_open hq_mem_V hC_nn hV_bd using hloc
  obtain ⟨F_fin, hF_sub_K, hK_cov⟩ := hK_cpt.elim_nhds_subcover V_of fun q hq =>
    (hV_open q).mem_nhds (hq_mem_V q hq)
  let C_K : ℝ := ∑ x ∈ F_fin, C_of x
  refine ⟨max C_K 1, le_max_of_le_right zero_le_one, fun q hq_Q hZ_ne => ?_⟩
  by_cases hr : R_1 ≤ euclidNorm3 (S₀.Ψ₃_inv q)
  · exact le_trans (hdecay1 q hq_Q hZ_ne hr) (le_max_right _ _)
  · have hu_ext1 : S₀.Ψ₃_inv q ∈ exteriorBall3 1 := by
      rw [S₀.Q_eq_image] at hq_Q
      rcases hq_Q with ⟨u, hu, rfl⟩
      rwa [S₀.Ψ₃_left_inv u (S₀.exteriorBall3_one_sub_r_in hu)]
    have hnorm_gt1 : 1 < euclidNorm3 (S₀.Ψ₃_inv q) := by
      have h1 : (1 : ℝ) ^ 2 < (euclidNorm3 (S₀.Ψ₃_inv q)) ^ 2 := by
        rw [sq_euclidNorm3]; exact hu_ext1
      have hnn : 0 ≤ euclidNorm3 (S₀.Ψ₃_inv q) := Real.sqrt_nonneg _
      nlinarith
    have hq_K : q ∈ K :=
      ⟨S₀.Ψ₃_inv q,
        (mem_closedShell3_iff_norm zero_le_one hR1_nn).mpr
          ⟨le_of_lt hnorm_gt1, le_of_lt (not_le.mp hr)⟩,
        S₀.Ψ₃_right_inv q (S₀.Q_sub_Ω₃ hq_Q)⟩
    obtain ⟨x₀, hx₀_F, hq_Vx₀⟩ := Set.mem_iUnion₂.mp (hK_cov hq_K)
    have h1 := hV_bd x₀ (hF_sub_K x₀ hx₀_F) q ⟨hq_Vx₀, hq_Q⟩ hZ_ne
    have h2 : C_of x₀ ≤ C_K := Finset.single_le_sum (fun x _ => hC_nn x) hx₀_F
    exact le_trans (le_trans h1 h2) (le_max_left _ _)

private lemma continuousOn_mazur_log_barrier4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {ε B_R : ℝ} (hBR_pos : 0 < B_R)
    {D : Set Vec3}
    (hD_off : ∀ q ∈ D, q ∈ S.toExterior.Q ∧ A.Z (spacetimePoint4 0 q) ≠ 0) :
    let X : Vec3 → ℝ := fun q => killingNorm4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
    let X_ek : Vec3 → ℝ := fun q => ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)
    let u_ek : Vec3 → ℝ := fun q => ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)
    ContinuousOn
      (fun q => deviation X G_tw.u₃ X_ek u_ek q + ε * Real.log (W₃ q / B_R)) D := by
  intro X W₃ ρ X_ek u_ek q hq
  let S₀ := S.toExterior
  let X_ext : Vec3 → ℝ := fun y => killingNorm4 E_col.Z_ext S₀.g (spacetimePoint4 0 y)
  let W₃_ext : Vec3 → ℝ := fun y =>
    orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 y)
  obtain ⟨hX_ext_cd, hW₃_ext_cd, hQ_sub_Wext, hXW_eq_Q⟩ := contDiffOn_X_ext_W₃_ext4 S A E_col
  have hdev_rat_Q := mazur_deviation_rat_on_Q4 S A E_col G_tw D_out W_pot
  obtain ⟨hq_Q, hZq_ne⟩ := hD_off q hq
  obtain ⟨hXq_p, hWq_p, hXekq_p, _⟩ := hdev_rat_Q q hq_Q hZq_ne
  have hQ_nhds : S₀.Q ∈ nhds q := S₀.isOpen_Q.mem_nhds hq_Q
  have hW_ca : ContinuousAt W₃ q := by
    have hev : W₃ =ᶠ[nhds q] W₃_ext := by
      filter_upwards [hQ_nhds] with y hy using (hXW_eq_Q y hy).2
    exact ((hW₃_ext_cd.mono hQ_sub_Wext).continuousOn.continuousAt hQ_nhds).congr hev.symm
  have hX_ca : ContinuousAt X q := by
    have hev : X =ᶠ[nhds q] X_ext := by
      filter_upwards [hQ_nhds] with y hy using (hXW_eq_Q y hy).1
    exact ((hX_ext_cd.mono hQ_sub_Wext).continuousOn.continuousAt hQ_nhds).congr hev.symm
  have hz_ca : ContinuousAt W_pot.z_Weyl q :=
    (W_pot.z_Weyl_smooth.mono W_pot.Q_sub_W_ball').continuousOn.continuousAt hQ_nhds
  have hu_ca : ContinuousAt G_tw.u₃ q :=
    (G_tw.u₃_smooth.mono E_col.Q_sub_W_ball).continuousOn.continuousAt hQ_nhds
  have hρ_ca : ContinuousAt ρ q :=
    ContinuousAt.comp (g := Real.sqrt) Real.continuous_sqrt.continuousAt hW_ca
  let P_weyl : Vec3 → ℝ × ℝ := fun y => (ρ y, W_pot.z_Weyl y)
  have hP_ca : ContinuousAt P_weyl q := hρ_ca.prodMk_nhds hz_ca
  have hwhp_nhds : weylHalfPlane ∈ nhds (P_weyl q) :=
    isOpen_weylHalfPlane.mem_nhds (Real.sqrt_pos.mpr hWq_p)
  have hXek_ca : ContinuousAt X_ek q :=
    ContinuousAt.comp (f := P_weyl)
      ((contDiffOn_ekErnstX G_tw.M_pos).continuousOn.continuousAt hwhp_nhds) hP_ca
  have huek_ca : ContinuousAt u_ek q :=
    ContinuousAt.comp (f := P_weyl)
      ((contDiffOn_ekErnstU G_tw.M_pos W_pot.a_W).continuousOn.continuousAt hwhp_nhds) hP_ca
  have hrat_ca : ContinuousAt
      (fun y => ((X_ek y - X y) ^ 2 + (u_ek y - G_tw.u₃ y) ^ 2) / (X y * X_ek y)) q :=
    (((hXek_ca.sub hX_ca).pow 2).add ((huek_ca.sub hu_ca).pow 2)).div
      (hX_ca.mul hXek_ca) (ne_of_gt (mul_pos hXq_p hXekq_p))
  have hσ_ev : deviation X G_tw.u₃ X_ek u_ek =ᶠ[nhds q]
      fun y => ((X_ek y - X y) ^ 2 + (u_ek y - G_tw.u₃ y) ^ 2) / (X y * X_ek y) := by
    have hev_W : ∀ᶠ y in nhds q, y ∈ S₀.Q ∧ 0 < W₃ y :=
      Filter.inter_mem hQ_nhds (hW_ca.eventually (lt_mem_nhds hWq_p))
    filter_upwards [hev_W] with y ⟨hy_Q, hy_W⟩
    have hy_Z : A.Z (spacetimePoint4 0 y) ≠ 0 := by
      intro h0
      have : W₃ y = 0 := orbitAreaInvariant4_zero_of_Z_zero h0
      linarith
    exact (hdev_rat_Q y hy_Q hy_Z).2.2.2
  have hσ_ca : ContinuousAt (deviation X G_tw.u₃ X_ek u_ek) q := hrat_ca.congr hσ_ev.symm
  have hlog_ca : ContinuousAt (fun y => Real.log (W₃ y / B_R)) q :=
    ContinuousAt.comp (g := Real.log)
      (Real.continuousAt_log (ne_of_gt (div_pos hWq_p hBR_pos)))
      (hW_ca.div_const B_R)
  exact (hσ_ca.add (continuousAt_const.mul hlog_ca)).continuousWithinAt

private lemma one_lt_euclidNorm3_of_mem_exteriorBall3_one {u : Vec3}
    (hu : u ∈ exteriorBall3 1) : 1 < euclidNorm3 u := by
  have h1 : (1 : ℝ) ^ 2 < (euclidNorm3 u) ^ 2 := by rw [sq_euclidNorm3]; exact hu
  have hnn : 0 ≤ euclidNorm3 u := Real.sqrt_nonneg _
  nlinarith

private lemma mazur_log_barrier_max_attained_on_bdry4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {R ε B_R δ : ℝ} (hR_nn : 0 ≤ R) (hε_pos : 0 < ε) (hBR_pos : 0 < B_R)
    {q₀ : Vec3} (hq₀_Q : q₀ ∈ S.toExterior.Q) (hZq₀_ne : A.Z (spacetimePoint4 0 q₀) ≠ 0)
    (hu₀_le_R : euclidNorm3 (S.toExterior.Ψ₃_inv q₀) ≤ R)
    (hW_q₀_ge_δ : δ ≤ orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q₀))
    (hmax_sub :
      let X : Vec3 → ℝ := fun q => killingNorm4 A.Z S.toExterior.g (spacetimePoint4 0 q)
      let W₃ : Vec3 → ℝ := fun q =>
        orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q)
      let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
      let X_ek : Vec3 → ℝ := fun q => ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)
      let u_ek : Vec3 → ℝ := fun q => ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)
      let G_bar : Vec3 → ℝ := fun q =>
        deviation X G_tw.u₃ X_ek u_ek q + ε * Real.log (W₃ q / B_R)
      ∀ q ∈ S.toExterior.Q,
        euclidNorm3 (S.toExterior.Ψ₃_inv q) ≤ R →
          δ ≤ W₃ q →
            (G_bar q ≤ G_bar q₀ ∧
              (G_bar q = G_bar q₀ →
                euclidNorm3 (S.toExterior.Ψ₃_inv q) ≤ euclidNorm3 (S.toExterior.Ψ₃_inv q₀)))) :
    euclidNorm3 (S.toExterior.Ψ₃_inv q₀) = R ∨
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q₀) = δ := by
  let S₀ := S.toExterior
  let X : Vec3 → ℝ := fun q => killingNorm4 A.Z S₀.g (spacetimePoint4 0 q)
  let W₃ : Vec3 → ℝ := fun q => orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q)
  let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
  let X_ek : Vec3 → ℝ := fun q => ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)
  let u_ek : Vec3 → ℝ := fun q => ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)
  let G_bar : Vec3 → ℝ := fun q => deviation X G_tw.u₃ X_ek u_ek q + ε * Real.log (W₃ q / B_R)
  let W₃_ext : Vec3 → ℝ := fun q =>
    orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
  obtain ⟨_, hW₃_ext_cd, hQ_sub_Wext, hXW_eq_Q⟩ := contDiffOn_X_ext_W₃_ext4 S A E_col
  have hW_eq_ext : ∀ y ∈ S₀.Q, W₃ y = W₃_ext y := fun y hy => (hXW_eq_Q y hy).2
  have hΨ_inv_cont_Q : ContinuousOn S₀.Ψ₃_inv S₀.Q :=
    (continuousOn_pi.mpr fun i => (S₀.Ψ₃_inv_smooth i).continuousOn).mono S₀.Q_sub_Ω₃
  let u₀ : Vec3 := S₀.Ψ₃_inv q₀
  have hu₀_ext1 : u₀ ∈ exteriorBall3 1 := by
    rw [S₀.Q_eq_image] at hq₀_Q
    rcases hq₀_Q with ⟨u, hu, rfl⟩
    dsimp only [u₀]; rwa [S₀.Ψ₃_left_inv u (S₀.exteriorBall3_one_sub_r_in hu)]
  have hu₀_gt1 : 1 < euclidNorm3 u₀ := one_lt_euclidNorm3_of_mem_exteriorBall3_one hu₀_ext1
  by_contra hnot_bdry
  push Not at hnot_bdry
  have hu₀_lt_R : euclidNorm3 u₀ < R := lt_of_le_of_ne hu₀_le_R hnot_bdry.1
  have hδ_lt_Wq₀ : δ < W₃ q₀ := lt_of_le_of_ne hW_q₀_ge_δ (Ne.symm hnot_bdry.2)
  let V₀ : Set Vec3 := {q ∈ S₀.Q | euclidNorm3 (S₀.Ψ₃_inv q) < R ∧ δ < W₃_ext q}
  have hV₀_open : IsOpen V₀ := by
    have h1 : IsOpen {q ∈ S₀.Q | euclidNorm3 (S₀.Ψ₃_inv q) < R} :=
      ((Real.continuous_sqrt.comp continuous_euclidNormSq3).comp_continuousOn
        hΨ_inv_cont_Q).isOpen_inter_preimage S₀.isOpen_Q isOpen_Iio
    have h2 : IsOpen {q ∈ S₀.Q | δ < W₃_ext q} :=
      (hW₃_ext_cd.mono hQ_sub_Wext).continuousOn.isOpen_inter_preimage S₀.isOpen_Q isOpen_Ioi
    convert h1.inter h2 using 1
    ext q; simp only [V₀, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have hq₀_V₀ : q₀ ∈ V₀ :=
    ⟨hq₀_Q, hu₀_lt_R, by rwa [← hW_eq_ext q₀ hq₀_Q]⟩
  have hmax_V₀ : ∀ q ∈ V₀, G_bar q ≤ G_bar q₀ := by
    intro q ⟨hqQ, hltR, hgtδ⟩
    exact (hmax_sub q hqQ (le_of_lt hltR)
      (le_of_lt (by change δ < W₃ q; rwa [hW_eq_ext q hqQ]))).1
  obtain ⟨r₃, hr₃_pos, hr₃_sub_V₀, hGbar_ball⟩ :=
    local_circular_max_constancy4 S A E_col G_tw D_out W_pot (le_of_lt hε_pos) hBR_pos
      hq₀_Q hZq₀_ne hV₀_open hq₀_V₀ hmax_V₀
  let γ_out : ℝ → Vec3 := fun s => S₀.Ψ₃ ((1 + s) • u₀)
  have hγ_0 : γ_out 0 = q₀ := by
    dsimp only [γ_out, u₀]; rw [add_zero, one_smul]
    exact S₀.Ψ₃_right_inv q₀ (S₀.Q_sub_Ω₃ hq₀_Q)
  have hγ_ca : ContinuousAt γ_out 0 := by
    have hu_ca : ContinuousAt (fun s : ℝ => (1 + s) • u₀) 0 :=
      ((continuous_const.add continuous_id).smul continuous_const).continuousAt
    have hΨ_ca : ContinuousAt S₀.Ψ₃ (((1 : ℝ) + 0) • u₀) := by
      rw [add_zero, one_smul]
      exact (contDiffOn_pi.mpr S₀.Ψ₃_smooth).continuousOn.continuousAt
        ((isOpen_exteriorBall3 S₀.r_in).mem_nhds (S₀.exteriorBall3_one_sub_r_in hu₀_ext1))
    exact ContinuousAt.comp (g := S₀.Ψ₃) hΨ_ca hu_ca
  have hev_ball : ∀ᶠ s in nhds (0 : ℝ), γ_out s ∈ Metric.ball q₀ r₃ := by
    apply hγ_ca.eventually; rw [hγ_0]; exact Metric.ball_mem_nhds q₀ hr₃_pos
  obtain ⟨r_s, hr_s_pos, hr_s_sub⟩ := Metric.mem_nhds_iff.mp hev_ball
  let s₁ : ℝ := r_s / 2
  have hs₁_pos : 0 < s₁ := half_pos hr_s_pos
  have hs₁_ball : s₁ ∈ Metric.ball (0 : ℝ) r_s := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs₁_pos]
    exact half_lt_self hr_s_pos
  have hγ_in_b : γ_out s₁ ∈ Metric.ball q₀ r₃ := hr_s_sub hs₁_ball
  obtain ⟨hγ_Q, hγ_ltR, hγ_gtδ⟩ := hr₃_sub_V₀ hγ_in_b
  have hnorm_le : euclidNorm3 (S₀.Ψ₃_inv (γ_out s₁)) ≤ euclidNorm3 u₀ :=
    (hmax_sub (γ_out s₁) hγ_Q (le_of_lt hγ_ltR)
      (le_of_lt (by change δ < W₃ (γ_out s₁); rwa [hW_eq_ext _ hγ_Q]))).2
      (hGbar_ball (γ_out s₁) hγ_in_b)
  have hsc_sq : euclidNormSq3 ((1 + s₁) • u₀) = (1 + s₁) ^ 2 * euclidNormSq3 u₀ := by
    unfold euclidNormSq3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  have hu₁_in : (1 + s₁) • u₀ ∈ exteriorBall3 S₀.r_in := by
    apply S₀.exteriorBall3_one_sub_r_in
    change (1 : ℝ) ^ 2 < euclidNormSq3 ((1 + s₁) • u₀)
    have hu1 : (1 : ℝ) < euclidNormSq3 u₀ := by
      have h : (1 : ℝ) ^ 2 < euclidNormSq3 u₀ := hu₀_ext1
      linarith
    have h1s_sq : (1 : ℝ) ≤ (1 + s₁) ^ 2 := by
      have : (1 + s₁) ^ 2 = 1 + 2 * s₁ + s₁ ^ 2 := by ring
      linarith [sq_nonneg s₁]
    rw [hsc_sq, one_pow]
    exact lt_of_lt_of_le hu1 (by
      calc euclidNormSq3 u₀ = 1 * euclidNormSq3 u₀ := (one_mul _).symm
        _ ≤ (1 + s₁) ^ 2 * euclidNormSq3 u₀ :=
            mul_le_mul_of_nonneg_right h1s_sq (le_of_lt (lt_trans zero_lt_one hu1)))
  have hinv_γ : S₀.Ψ₃_inv (γ_out s₁) = (1 + s₁) • u₀ := S₀.Ψ₃_left_inv _ hu₁_in
  have hnorm_gt : euclidNorm3 u₀ < euclidNorm3 (S₀.Ψ₃_inv (γ_out s₁)) := by
    rw [hinv_γ]
    have hsc : euclidNorm3 ((1 + s₁) • u₀) = (1 + s₁) * euclidNorm3 u₀ := by
      unfold euclidNorm3
      rw [hsc_sq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
    rw [hsc]
    calc euclidNorm3 u₀ = 1 * euclidNorm3 u₀ := (one_mul _).symm
      _ < (1 + s₁) * euclidNorm3 u₀ :=
          mul_lt_mul_of_pos_right (by linarith) (lt_trans zero_lt_one hu₀_gt1)
  have _ := hR_nn
  linarith

/-- **Global Off-Axis Extremal Kerr Ernst Uniqueness Theorem**:
Everywhere on the off-axis exterior `S₀.Q \ Axis₃` (`q ∈ S₀.Q`, `A.Z (0, q) ≠ 0`), the axial
Killing norm `X(q) = g(Z, Z)(0, q)` and axial Ernst twist potential `G_tw.u₃(q)` coincide
identically with the `c = 0` Extremal Kerr Weyl–Ernst reference potentials
`ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)` and `ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)`. -/
theorem ernst_potentials_eq_ekErnst_off_axis4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    let X : Vec3 → ℝ := fun q => killingNorm4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q)
    let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
    ∀ q ∈ S.toExterior.Q,
      A.Z (spacetimePoint4 0 q) ≠ 0 →
        X q = ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q) ∧
        G_tw.u₃ q = ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q) := by
  intro X W₃ ρ q_star hq_star hZ_star
  let S₀ := S.toExterior
  let X_ek : Vec3 → ℝ := fun q => ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)
  let u_ek : Vec3 → ℝ := fun q => ekErnstU G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)
  let σ : Vec3 → ℝ := deviation X G_tw.u₃ X_ek u_ek
  have hdev_rat_Q : ∀ q ∈ S₀.Q, A.Z (spacetimePoint4 0 q) ≠ 0 →
      0 < X q ∧ 0 < W₃ q ∧ 0 < X_ek q ∧
      σ q = ((X_ek q - X q) ^ 2 + (u_ek q - G_tw.u₃ q) ^ 2) / (X q * X_ek q) :=
    mazur_deviation_rat_on_Q4 S A E_col G_tw D_out W_pot
  obtain ⟨hX_star, hW_star, hXek_star, hσ_star_eq⟩ := hdev_rat_Q q_star hq_star hZ_star
  suffices hσ_zero : σ q_star = 0 by
    rw [hσ_star_eq] at hσ_zero
    have hnum0 : (X_ek q_star - X q_star) ^ 2 + (u_ek q_star - G_tw.u₃ q_star) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hσ_zero).resolve_right (ne_of_gt (mul_pos hX_star hXek_star))
    obtain ⟨h1, h2⟩ := eq_zero_of_add_sq_eq_zero hnum0
    exact ⟨by linarith, by linarith⟩
  have hσ_star_nn : 0 ≤ σ q_star := by rw [hσ_star_eq]; positivity
  refine le_antisymm ?_ hσ_star_nn
  by_contra hnot_le
  have hσ_pos : 0 < σ q_star := not_le.mp hnot_le
  let η : ℝ := σ q_star / 3
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  obtain ⟨C_σ, _, hσ_bdd⟩ :=
    exists_global_mazur_deviation_bound4 S A E_col G_tw D_out W_pot
  obtain ⟨R_η, hRη_gt1, hσ_decay⟩ :=
    mazur_deviation_outer_decay4 S A E_col G_tw D_out W_pot η hη_pos
  let R : ℝ := max R_η (euclidNorm3 (S₀.Ψ₃_inv q_star) + 1)
  have hRη_le_R : R_η ≤ R := le_max_left _ _
  have hqstar_lt_R : euclidNorm3 (S₀.Ψ₃_inv q_star) < R :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  let W₃_ext : Vec3 → ℝ := fun q =>
    orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
  obtain ⟨_, hW₃_ext_cd, _, hXW_eq_Q⟩ := contDiffOn_X_ext_W₃_ext4 S A E_col
  have hW_eq_ext : ∀ q ∈ S₀.Q, W₃ q = W₃_ext q := fun q hq => (hXW_eq_Q q hq).2
  have hW₃_ext_cont : ContinuousOn W₃_ext E_col.W_ext := hW₃_ext_cd.continuousOn
  obtain ⟨W_hor_z, σ_3_z, W_til_z, _, _, _,
    _, _, _, hH_sub_Whor_z, _, _, _, _, hH_iff_σ_z, _, hW₃_fac_z, _, _, _, _, _, _, _, _, _, _⟩ :=
    exists_horizon_ernst_collar_factorization4 S A E_col G_tw D_out W_pot
  have hW₃_zero_hor : ∀ q ∈ S₀.horizonSection3, W₃_ext q = 0 := by
    intro q hq
    have hq_w : q ∈ W_hor_z := hH_sub_Whor_z hq
    have hσ0 : σ_3_z q = 0 := (hH_iff_σ_z q hq_w).mp hq
    have hfac : W₃_ext q = (σ_3_z q) ^ 2 * W_til_z q := hW₃_fac_z q hq_w
    rw [hfac, hσ0]; ring
  let K_R : Set Vec3 := S₀.Ψ₃ '' closedShell3 1 R
  have hR_nn : 0 ≤ R := le_of_lt (lt_of_lt_of_le (lt_trans zero_lt_one hRη_gt1) hRη_le_R)
  have hsh_sub_in : closedShell3 1 R ⊆ exteriorBall3 S₀.r_in := by
    intro u hu
    change S₀.r_in ^ 2 < euclidNormSq3 u
    have h1 : (1 : ℝ) ^ 2 ≤ euclidNormSq3 u := hu.1
    have hr_in_sq : S₀.r_in ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ S₀.r_in_lt_one (le_of_lt S₀.r_in_pos) two_ne_zero
    linarith
  have hKR_cpt : IsCompact K_R :=
    (isCompact_closedShell3 1 R).image_of_continuousOn
      ((contDiffOn_pi.mpr S₀.Ψ₃_smooth).continuousOn.mono hsh_sub_in)
  have hKR_sub_ext : K_R ⊆ E_col.W_ext := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hu_ge1, _⟩ := (mem_closedShell3_iff_norm zero_le_one hR_nn).mp hu
    rw [E_col.W_ext_eq]
    rcases eq_or_lt_of_le hu_ge1 with h1 | hgt1
    · left; refine E_col.horizon_sub_W_inv ⟨u, ?_, rfl⟩
      change euclidNormSq3 u = 1; rw [← sq_euclidNorm3 u, ← h1, one_pow]
    · right; rw [S₀.Q_eq_image]; refine ⟨u, ?_, rfl⟩
      exact mem_exteriorBall3_of_gt' zero_le_one hgt1
  have hu_star_ext1 : S₀.Ψ₃_inv q_star ∈ exteriorBall3 1 := by
    rw [S₀.Q_eq_image] at hq_star
    rcases hq_star with ⟨u, hu, rfl⟩
    rwa [S₀.Ψ₃_left_inv u (S₀.exteriorBall3_one_sub_r_in hu)]
  have hu_star_gt1 : 1 < euclidNorm3 (S₀.Ψ₃_inv q_star) :=
    one_lt_euclidNorm3_of_mem_exteriorBall3_one hu_star_ext1
  have hqstar_KR : q_star ∈ K_R :=
    ⟨S₀.Ψ₃_inv q_star,
      (mem_closedShell3_iff_norm zero_le_one hR_nn).mpr
        ⟨le_of_lt hu_star_gt1, le_of_lt hqstar_lt_R⟩,
      S₀.Ψ₃_right_inv q_star (S₀.Q_sub_Ω₃ hq_star)⟩
  obtain ⟨q_Wmax, _, hWmax⟩ :=
    hKR_cpt.exists_isMaxOn ⟨q_star, hqstar_KR⟩ (hW₃_ext_cont.mono hKR_sub_ext)
  let B_R : ℝ := max 1 (W₃_ext q_Wmax) + 1
  have hBR_pos : 0 < B_R := by dsimp only [B_R]; positivity
  have hW_le_BR : ∀ q ∈ K_R ∩ S₀.Q, W₃ q ≤ B_R := by
    intro q ⟨hqK, hqQ⟩
    rw [hW_eq_ext q hqQ]
    have h1 : W₃_ext q ≤ W₃_ext q_Wmax := hWmax hqK
    have h2 : W₃_ext q_Wmax ≤ max 1 (W₃_ext q_Wmax) := le_max_right _ _
    dsimp only [B_R]; linarith
  let L_star : ℝ := |Real.log (W₃ q_star / B_R)| + 1
  have hL_star_pos : 0 < L_star := by dsimp only [L_star]; positivity
  let ε : ℝ := η / L_star
  have hε_pos : 0 < ε := div_pos hη_pos hL_star_pos
  let δ : ℝ := min (W₃ q_star / 2) (B_R * Real.exp (-(C_σ + 1) / ε))
  have hδ_pos : 0 < δ := lt_min (half_pos hW_star) (mul_pos hBR_pos (Real.exp_pos _))
  have hδ_lt_Wstar : δ < W₃ q_star :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hW_star)
  have hδ_barrier_le : C_σ + ε * Real.log (δ / B_R) ≤ η := by
    have hδ_le_exp : δ / B_R ≤ Real.exp (-(C_σ + 1) / ε) := by
      rw [div_le_iff₀ hBR_pos, mul_comm]; exact min_le_right _ _
    have hlog_le : Real.log (δ / B_R) ≤ -(C_σ + 1) / ε := by
      have h := Real.log_le_log (div_pos hδ_pos hBR_pos) hδ_le_exp
      rwa [Real.log_exp] at h
    have hmul : ε * Real.log (δ / B_R) ≤ -(C_σ + 1) := by
      have h := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hε_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hε_pos)] at h
    linarith
  let D_Rδ : Set Vec3 := {q ∈ K_R | δ ≤ W₃_ext q}
  have hDRδ_cpt : IsCompact D_Rδ :=
    isCompact_superlevel_of_isCompact hKR_cpt (hW₃_ext_cont.mono hKR_sub_ext) δ
  have hDRδ_off : ∀ q ∈ D_Rδ, q ∈ S₀.Q ∧ A.Z (spacetimePoint4 0 q) ≠ 0 := by
    rintro _ ⟨⟨u, hu, rfl⟩, hδ_le⟩
    obtain ⟨hu_ge1, _⟩ := (mem_closedShell3_iff_norm zero_le_one hR_nn).mp hu
    have hgt1 : 1 < euclidNorm3 u := by
      rcases eq_or_lt_of_le hu_ge1 with h1 | hgt
      · exfalso
        have hu_sph : u ∈ unitSphere3 := by
          change euclidNormSq3 u = 1; rw [← sq_euclidNorm3 u, ← h1, one_pow]
        have hW0 : W₃_ext (S₀.Ψ₃ u) = 0 := hW₃_zero_hor (S₀.Ψ₃ u) ⟨u, hu_sph, rfl⟩
        linarith
      · exact hgt
    have hq_Q : S₀.Ψ₃ u ∈ S₀.Q := by
      rw [S₀.Q_eq_image]; exact ⟨u, mem_exteriorBall3_of_gt' zero_le_one hgt1, rfl⟩
    refine ⟨hq_Q, fun hZ0 => ?_⟩
    have hW0 : W₃ (S₀.Ψ₃ u) = 0 := orbitAreaInvariant4_zero_of_Z_zero hZ0
    rw [hW_eq_ext _ hq_Q] at hW0
    linarith
  have hqstar_DRδ : q_star ∈ D_Rδ :=
    ⟨hqstar_KR, le_of_lt (by rwa [← hW_eq_ext q_star hq_star])⟩
  let G_bar : Vec3 → ℝ := fun q => σ q + ε * Real.log (W₃ q / B_R)
  have hGbar_cont_DRδ : ContinuousOn G_bar D_Rδ :=
    continuousOn_mazur_log_barrier4 S A E_col G_tw D_out W_pot hBR_pos hDRδ_off
  obtain ⟨q_max, hq_max_D, hGbar_max⟩ :=
    hDRδ_cpt.exists_isMaxOn ⟨q_star, hqstar_DRδ⟩ hGbar_cont_DRδ
  let M_max : ℝ := G_bar q_max
  let K_max : Set Vec3 := {q ∈ D_Rδ | M_max ≤ G_bar q}
  have hKmax_cpt : IsCompact K_max :=
    isCompact_superlevel_of_isCompact hDRδ_cpt hGbar_cont_DRδ M_max
  have hΨ_inv_cont_Q : ContinuousOn S₀.Ψ₃_inv S₀.Q :=
    (continuousOn_pi.mpr fun i => (S₀.Ψ₃_inv_smooth i).continuousOn).mono S₀.Q_sub_Ω₃
  have hnorm_inv_cont : ContinuousOn (fun q => euclidNorm3 (S₀.Ψ₃_inv q)) K_max :=
    (Real.continuous_sqrt.comp continuous_euclidNormSq3).comp_continuousOn
      (hΨ_inv_cont_Q.mono fun q hq => (hDRδ_off q hq.1).1)
  obtain ⟨q₀, hq₀_Kmax, hnorm_max⟩ :=
    hKmax_cpt.exists_isMaxOn ⟨q_max, hq_max_D, le_rfl⟩ hnorm_inv_cont
  have hq₀_D : q₀ ∈ D_Rδ := hq₀_Kmax.1
  obtain ⟨hq₀_Q, hZq₀_ne⟩ := hDRδ_off q₀ hq₀_D
  have hGbar_q₀_eq : G_bar q₀ = M_max :=
    le_antisymm (hGbar_max hq₀_D) hq₀_Kmax.2
  have hu₀_le_R : euclidNorm3 (S₀.Ψ₃_inv q₀) ≤ R := by
    rcases hq₀_D.1 with ⟨u, hu, hu_eq⟩
    have h_inv : S₀.Ψ₃_inv q₀ = u := by
      rw [← hu_eq]; exact S₀.Ψ₃_left_inv u (hsh_sub_in hu)
    rw [h_inv]; exact ((mem_closedShell3_iff_norm zero_le_one hR_nn).mp hu).2
  have hW_q₀_ge_δ : δ ≤ W₃ q₀ := by
    rw [hW_eq_ext q₀ hq₀_Q]; exact hq₀_D.2
  have hbdry : euclidNorm3 (S₀.Ψ₃_inv q₀) = R ∨ W₃ q₀ = δ := by
    refine mazur_log_barrier_max_attained_on_bdry4 S A E_col G_tw D_out W_pot
      hR_nn hε_pos hBR_pos hq₀_Q hZq₀_ne hu₀_le_R hW_q₀_ge_δ fun q hqQ hleR hgeδ => ?_
    have huq_ext1 : S₀.Ψ₃_inv q ∈ exteriorBall3 1 := by
      rw [S₀.Q_eq_image] at hqQ
      rcases hqQ with ⟨u, hu, rfl⟩
      rwa [S₀.Ψ₃_left_inv u (S₀.exteriorBall3_one_sub_r_in hu)]
    have hgeδ' : δ ≤ W₃ q := hgeδ
    have hq_D : q ∈ D_Rδ :=
      ⟨⟨S₀.Ψ₃_inv q,
        (mem_closedShell3_iff_norm zero_le_one hR_nn).mpr
          ⟨le_of_lt (one_lt_euclidNorm3_of_mem_exteriorBall3_one huq_ext1), hleR⟩,
        S₀.Ψ₃_right_inv q (S₀.Q_sub_Ω₃ hqQ)⟩,
        by rwa [← hW_eq_ext q hqQ]⟩
    refine ⟨?_, fun hEq => hnorm_max ⟨hq_D, ?_⟩⟩
    · change G_bar q ≤ G_bar q₀; rw [hGbar_q₀_eq]; exact hGbar_max hq_D
    · have hEq' : G_bar q = G_bar q₀ := hEq
      change M_max ≤ G_bar q; rw [← hGbar_q₀_eq, hEq']
  have hMmax_le_η : M_max ≤ η := by
    rw [← hGbar_q₀_eq]; dsimp only [G_bar]
    rcases hbdry with hr_eq | hW_eq
    · have hσ_le : σ q₀ ≤ η := hσ_decay q₀ hq₀_Q hZq₀_ne (by linarith)
      obtain ⟨_, hW_q₀_p, _, _⟩ := hdev_rat_Q q₀ hq₀_Q hZq₀_ne
      have hW_le : W₃ q₀ ≤ B_R := hW_le_BR q₀ ⟨hq₀_D.1, hq₀_Q⟩
      have hlog_np : Real.log (W₃ q₀ / B_R) ≤ 0 :=
        Real.log_nonpos (le_of_lt (div_pos hW_q₀_p hBR_pos)) ((div_le_one hBR_pos).mpr hW_le)
      have hbar_np : ε * Real.log (W₃ q₀ / B_R) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hε_pos) hlog_np
      linarith
    · have hσ_le : σ q₀ ≤ C_σ := hσ_bdd q₀ hq₀_Q hZq₀_ne
      rw [hW_eq]; linarith
  have hqstar_le_Mmax : G_bar q_star ≤ M_max := hGbar_max hqstar_DRδ
  have hlog_abs : |ε * Real.log (W₃ q_star / B_R)| ≤ η := by
    rw [abs_mul, abs_of_pos hε_pos]
    dsimp only [ε]
    rw [div_mul_eq_mul_div, div_le_iff₀ hL_star_pos]
    have : |Real.log (W₃ q_star / B_R)| ≤ L_star := by dsimp only [L_star]; linarith
    exact mul_le_mul_of_nonneg_left this (le_of_lt hη_pos)
  have hbar_lo : -η ≤ ε * Real.log (W₃ q_star / B_R) := (abs_le.mp hlog_abs).1
  dsimp only [G_bar] at hqstar_le_Mmax
  have hσ_le_2η : σ q_star ≤ 2 * η := by linarith
  dsimp only [η] at hσ_le_2η
  linarith


end TruthMines.SmoothExtremalKerrUniqueness
