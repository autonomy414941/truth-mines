module

public import TruthMines.Results.PPWEigenvalueSumConjecture.DiskBartaWitness

/-!
# Elongated Ellipse Barta Witness Construction (`EllipseSlabCert` → Slabs 6–8)

Constructs `AnisotropicBartaWitness R₁ R₂` (`1 < R₁, 1 < R₂`) from `EllipseSlabCert sl` across
`h ∈ [h_a, h_b] ∩ [0, 1)`, covering the inner disk `{|y|² < 1}`, the outer ellipse annulus
`{1 ≤ |y|² ∧ (y₁/R₁)² + (y₂/R₂)² < 1}`, and the ellipse exterior `{(y₁/R₁)² + (y₂/R₂)² > 1}`,
including the `h_b = 1` (`isHOne1 = true`) degenerate endpoint of `certSlab8`.
-/


@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology ContinuousLinearMap Set
open scoped BigOperators Real
open TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.PPWEigenvalueSumConjecture

noncomputable section

def ellR1 (sl : EllipseSlabData) : ℝ := (sl.r1Num : ℝ) / (sl.r1Den : ℝ)
def ellR2 (sl : EllipseSlabData) : ℝ := (sl.r2Num : ℝ) / (sl.r2Den : ℝ)

def constDiskWeightPiece (R₁ R₂ : ℝ) : WeightPiece R₁ R₂ :=
  truncEllWeightPiece R₁ R₂ 1 1 zero_lt_one zero_lt_one (Or.inl ⟨rfl, rfl⟩)
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    contDiff_const continuous_const continuous_const continuous_const continuous_const
    (fun p => (hasFDerivAt_const (1 : ℝ) p).congr_fderiv (by ext <;> simp))
    (fun x _ => hasDerivAt_const x (1 : ℝ))
    (fun x _ => hasDerivAt_const x (0 : ℝ))
    (fun _ z => hasDerivAt_const z (1 : ℝ))
    (fun _ z => hasDerivAt_const z (0 : ℝ))

def diffDiskWeightPiece (R₁ R₂ : ℝ) : WeightPiece R₁ R₂ :=
  truncEllWeightPiece R₁ R₂ 1 1 zero_lt_one zero_lt_one (Or.inl ⟨rfl, rfl⟩)
    (fun p => p.1 - p.2) (fun _ => 1) (fun _ => -1) (fun _ => 0) (fun _ => 0)
    (contDiff_fst.sub contDiff_snd)
    continuous_const continuous_const continuous_const continuous_const
    (fun p => (((fst ℝ ℝ ℝ).hasFDerivAt (x := p)).sub
      ((snd ℝ ℝ ℝ).hasFDerivAt (x := p))).congr_fderiv (by ext <;> simp))
    (fun x z => by simpa using (hasDerivAt_id' x).sub_const z)
    (fun x _ => hasDerivAt_const x (1 : ℝ))
    (fun x z => by simpa using (hasDerivAt_id' z).const_sub x)
    (fun _ z => hasDerivAt_const z (-1 : ℝ))

def constDiskDriftPiece1 (R₁ R₂ : ℝ) : DriftPiece1 R₁ R₂ :=
  truncEllDriftPiece1 R₁ R₂ 1 1 zero_lt_one zero_lt_one (Or.inl ⟨rfl, rfl⟩)
    (fun _ => 1) (fun _ => 0) continuous_const continuous_const
    (fun x _ => hasDerivAt_const x (1 : ℝ))

def constDiskDriftPiece2 (R₁ R₂ : ℝ) : DriftPiece2 R₁ R₂ :=
  truncEllDriftPiece2 R₁ R₂ 1 1 zero_lt_one zero_lt_one (Or.inl ⟨rfl, rfl⟩)
    (fun _ => 1) (fun _ => 0) continuous_const continuous_const
    (fun _ z => hasDerivAt_const z (1 : ℝ))

def diffDiskDriftPiece1 (R₁ R₂ : ℝ) : DriftPiece1 R₁ R₂ :=
  truncEllDriftPiece1 R₁ R₂ 1 1 zero_lt_one zero_lt_one (Or.inl ⟨rfl, rfl⟩)
    (fun p => p.1 - p.2) (fun _ => 1)
    (continuous_fst.sub continuous_snd) continuous_const
    (fun x z => by simpa using (hasDerivAt_id' x).sub_const z)

def diffDiskDriftPiece2 (R₁ R₂ : ℝ) : DriftPiece2 R₁ R₂ :=
  truncEllDriftPiece2 R₁ R₂ 1 1 zero_lt_one zero_lt_one (Or.inl ⟨rfl, rfl⟩)
    (fun p => p.1 - p.2) (fun _ => -1)
    (continuous_fst.sub continuous_snd) continuous_const
    (fun x z => by simpa using (hasDerivAt_id' z).const_sub x)

def ellipseSlabWP (sl : EllipseSlabData)
    (hR1 : 0 < ellR1 sl)
    (hR2 : 0 < ellR2 sl) :
    WeightPiece (ellR1 sl) (ellR2 sl) :=
  (((truncChebWeightPiece (ellR1 sl) (ellR2 sl) (ellR1 sl) (ellR2 sl) hR1 hR2 (Or.inr ⟨rfl, rfl⟩) sl.degEW 3 sl.cw).add
    (WeightPiece.smul (certCoeff sl.cw certDenom 0) (besselWeightPiece (ellR1 sl) (ellR2 sl)))).add
    (WeightPiece.smul (certCoeff sl.cw certDenom 1) (constDiskWeightPiece (ellR1 sl) (ellR2 sl)))).add
    (WeightPiece.smul (certCoeff sl.cw certDenom 2) (diffDiskWeightPiece (ellR1 sl) (ellR2 sl)))

def ellipseSlabEpDP1Raw (sl : EllipseSlabData)
    (hR1 : 0 < ellR1 sl)
    (hR2 : 0 < ellR2 sl)
    (ep : SlabEndpointData) :
    DriftPiece1 (ellR1 sl) (ellR2 sl) :=
  (((truncChebDriftPiece1 (ellR1 sl) (ellR2 sl) (ellR1 sl) (ellR2 sl) hR1 hR2 (Or.inr ⟨rfl, rfl⟩) sl.degEU 3 ep.cu1).add
    (DriftPiece1.smul (certCoeff ep.cu1 certDenom 0) (besselDriftPiece1 (ellR1 sl) (ellR2 sl)))).add
    (DriftPiece1.smul (certCoeff ep.cu1 certDenom 1) (constDiskDriftPiece1 (ellR1 sl) (ellR2 sl)))).add
    (DriftPiece1.smul (certCoeff ep.cu1 certDenom 2) (diffDiskDriftPiece1 (ellR1 sl) (ellR2 sl)))

def ellipseSlabEpDP1 (sl : EllipseSlabData)
    (hR1 : 0 < ellR1 sl)
    (hR2 : 0 < ellR2 sl)
    (isHOne : Bool) (ep : SlabEndpointData) :
    DriftPiece1 (ellR1 sl) (ellR2 sl) :=
  if isHOne then DriftPiece1.zero _ _ else ellipseSlabEpDP1Raw sl hR1 hR2 ep

def ellipseSlabEpDP2 (sl : EllipseSlabData)
    (hR1 : 0 < ellR1 sl)
    (hR2 : 0 < ellR2 sl)
    (ep : SlabEndpointData) :
    DriftPiece2 (ellR1 sl) (ellR2 sl) :=
  (((truncChebDriftPiece2 (ellR1 sl) (ellR2 sl) (ellR1 sl) (ellR2 sl) hR1 hR2 (Or.inr ⟨rfl, rfl⟩) sl.degEU 3 ep.cu2).add
    (DriftPiece2.smul (certCoeff ep.cu2 certDenom 0) (besselDriftPiece2 (ellR1 sl) (ellR2 sl)))).add
    (DriftPiece2.smul (certCoeff ep.cu2 certDenom 1) (constDiskDriftPiece2 (ellR1 sl) (ellR2 sl)))).add
    (DriftPiece2.smul (certCoeff ep.cu2 certDenom 2) (diffDiskDriftPiece2 (ellR1 sl) (ellR2 sl)))


lemma ellipseSlabWP_w (sl : EllipseSlabData)
    (hR1 : 0 < ellR1 sl) (hR2 : 0 < ellR2 sl) (y : Plane) :
    (ellipseSlabWP sl hR1 hR2).w y =
      truncEllWeight (ellR1 sl) (ellR2 sl) (fun p => bivarChebP sl.degEW 3 sl.cw certDenom p.1 p.2) y +
        certCoeff sl.cw certDenom 0 * besselBaseW y +
        certCoeff sl.cw certDenom 1 * truncEllWeight 1 1 (fun _ => 1) y +
        certCoeff sl.cw certDenom 2 * truncEllWeight 1 1 (fun p => p.1 - p.2) y := rfl

lemma ellipseSlabWP_w11 (sl : EllipseSlabData)
    (hR1 : 0 < ellR1 sl) (hR2 : 0 < ellR2 sl) (y : Plane) :
    (ellipseSlabWP sl hR1 hR2).w11 y =
      truncEllWeightD11 (ellR1 sl) (ellR2 sl)
        (fun p => bivarChebP sl.degEW 3 sl.cw certDenom p.1 p.2)
        (fun p => bivarChebPx sl.degEW 3 sl.cw certDenom p.1 p.2)
        (fun p => bivarChebPxx sl.degEW 3 sl.cw certDenom p.1 p.2) y +
        certCoeff sl.cw certDenom 0 * besselBaseWD11 y +
        certCoeff sl.cw certDenom 1 * truncEllWeightD11 1 1 (fun _ => 1) (fun _ => 0) (fun _ => 0) y +
        certCoeff sl.cw certDenom 2 * truncEllWeightD11 1 1 (fun p => p.1 - p.2) (fun _ => 1) (fun _ => 0) y := rfl

lemma ellipseSlabWP_w22 (sl : EllipseSlabData)
    (hR1 : 0 < ellR1 sl) (hR2 : 0 < ellR2 sl) (y : Plane) :
    (ellipseSlabWP sl hR1 hR2).w22 y =
      truncEllWeightD22 (ellR1 sl) (ellR2 sl)
        (fun p => bivarChebP sl.degEW 3 sl.cw certDenom p.1 p.2)
        (fun p => bivarChebPz sl.degEW 3 sl.cw certDenom p.1 p.2)
        (fun p => bivarChebPzz sl.degEW 3 sl.cw certDenom p.1 p.2) y +
        certCoeff sl.cw certDenom 0 * besselBaseWD22 y +
        certCoeff sl.cw certDenom 1 * truncEllWeightD22 1 1 (fun _ => 1) (fun _ => 0) (fun _ => 0) y +
        certCoeff sl.cw certDenom 2 * truncEllWeightD22 1 1 (fun p => p.1 - p.2) (fun _ => -1) (fun _ => 0) y := rfl

lemma ellipseSlabEpDP1Raw_U (sl : EllipseSlabData)
    (hR1 : 0 < ellR1 sl) (hR2 : 0 < ellR2 sl)
    (ep : SlabEndpointData) (y : Plane) :
    (ellipseSlabEpDP1Raw sl hR1 hR2 ep).U y =
      truncEllDrift1 (ellR1 sl) (ellR2 sl) (fun p => bivarChebP sl.degEU 3 ep.cu1 certDenom p.1 p.2) y +
        certCoeff ep.cu1 certDenom 0 * besselBaseU1 y +
        certCoeff ep.cu1 certDenom 1 * truncEllDrift1 1 1 (fun _ => 1) y +
        certCoeff ep.cu1 certDenom 2 * truncEllDrift1 1 1 (fun p => p.1 - p.2) y := rfl

lemma ellipseSlabEpDP1Raw_dU (sl : EllipseSlabData)
    (hR1 : 0 < ellR1 sl) (hR2 : 0 < ellR2 sl)
    (ep : SlabEndpointData) (y : Plane) :
    (ellipseSlabEpDP1Raw sl hR1 hR2 ep).dU y =
      truncEllDriftD1 (ellR1 sl) (ellR2 sl)
        (fun p => bivarChebP sl.degEU 3 ep.cu1 certDenom p.1 p.2)
        (fun p => bivarChebPx sl.degEU 3 ep.cu1 certDenom p.1 p.2) y +
        certCoeff ep.cu1 certDenom 0 * besselBaseDU1 y +
        certCoeff ep.cu1 certDenom 1 * truncEllDriftD1 1 1 (fun _ => 1) (fun _ => 0) y +
        certCoeff ep.cu1 certDenom 2 * truncEllDriftD1 1 1 (fun p => p.1 - p.2) (fun _ => 1) y := rfl

lemma ellipseSlabEpDP2_U (sl : EllipseSlabData)
    (hR1 : 0 < ellR1 sl) (hR2 : 0 < ellR2 sl)
    (ep : SlabEndpointData) (y : Plane) :
    (ellipseSlabEpDP2 sl hR1 hR2 ep).U y =
      truncEllDrift2 (ellR1 sl) (ellR2 sl) (fun p => bivarChebP sl.degEU 3 ep.cu2 certDenom p.1 p.2) y +
        certCoeff ep.cu2 certDenom 0 * besselBaseU2 y +
        certCoeff ep.cu2 certDenom 1 * truncEllDrift2 1 1 (fun _ => 1) y +
        certCoeff ep.cu2 certDenom 2 * truncEllDrift2 1 1 (fun p => p.1 - p.2) y := rfl

lemma ellipseSlabEpDP2_dU (sl : EllipseSlabData)
    (hR1 : 0 < ellR1 sl) (hR2 : 0 < ellR2 sl)
    (ep : SlabEndpointData) (y : Plane) :
    (ellipseSlabEpDP2 sl hR1 hR2 ep).dU y =
      truncEllDriftD2 (ellR1 sl) (ellR2 sl)
        (fun p => bivarChebP sl.degEU 3 ep.cu2 certDenom p.1 p.2)
        (fun p => bivarChebPz sl.degEU 3 ep.cu2 certDenom p.1 p.2) y +
        certCoeff ep.cu2 certDenom 0 * besselBaseDU2 y +
        certCoeff ep.cu2 certDenom 1 * truncEllDriftD2 1 1 (fun _ => 1) (fun _ => 0) y +
        certCoeff ep.cu2 certDenom 2 * truncEllDriftD2 1 1 (fun p => p.1 - p.2) (fun _ => -1) y := rfl

lemma ellCoord_sum_le_normSq {R₁ R₂ : ℝ} (hR₁ : 1 < R₁) (hR₂ : 1 < R₂) (y : Plane) :
    (ellCoord R₁ R₂ y).1 + (ellCoord R₁ R₂ y).2 ≤ y.1 ^ 2 + y.2 ^ 2 := by
  unfold ellCoord
  have h1 : (1 / R₁) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 1 / R₁ := by positivity
    have hlt : 1 / R₁ < 1 := (div_lt_one (lt_trans zero_lt_one hR₁)).mpr hR₁
    nlinarith
  have h2 : (1 / R₂) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 1 / R₂ := by positivity
    have hlt : 1 / R₂ < 1 := (div_lt_one (lt_trans zero_lt_one hR₂)).mpr hR₂
    nlinarith
  nlinarith [sq_nonneg y.1, sq_nonneg y.2]

/-- Ray-affine exterior positivity outside the ellipse `{(y₁/R₁)² + (y₂/R₂)² > 1}`. -/
lemma ppwBartaPotential_pos_of_ellipse_ext (sl : EllipseSlabData)
    {hep : ℝ} (ep : SlabEndpointData)
    (hR₁ : 1 < ellR1 sl)
    (hR₂ : 1 < ellR2 sl)
    (hc_u0 : 0 < ppwDelta - |(ep.alpha : ℝ) / certDenom|)
    (hbd : ∀ c ∈ Icc (0 : ℝ) 1, 0 < ellipseBoundaryVal sl hep ep c)
    {y : Plane} (hue_neg : ellSlack (ellR1 sl)
      (ellR2 sl) y < 0) :
    0 < ppwBartaPotential hep ((ep.alpha : ℝ) / certDenom) y := by
  set R₁ : ℝ := ellR1 sl
  set R₂ : ℝ := ellR2 sl
  have hR₁0 : 0 < R₁ := lt_trans zero_lt_one hR₁
  have hR₂0 : 0 < R₂ := lt_trans zero_lt_one hR₂
  set xh : ℝ := (ellCoord R₁ R₂ y).1
  set zh : ℝ := (ellCoord R₁ R₂ y).2
  set ρ2 : ℝ := xh + zh
  have hρ2_gt1 : 1 < ρ2 := by unfold ellSlack at hue_neg; dsimp [ρ2, xh, zh]; linarith
  have hρ2_pos : 0 < ρ2 := lt_trans zero_lt_one hρ2_gt1
  have ht_gt1 : 1 < y.1 ^ 2 + y.2 ^ 2 :=
    lt_of_lt_of_le hρ2_gt1 (ellCoord_sum_le_normSq hR₁ hR₂ y)
  have ht_pos : 0 < y.1 ^ 2 + y.2 ^ 2 := lt_trans zero_lt_one ht_gt1
  have hnot_lt1 : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr (le_of_lt ht_gt1)
  have hxh_nn : 0 ≤ xh := by dsimp [xh, ellCoord]; positivity
  have hzh_nn : 0 ≤ zh := by dsimp [zh, ellCoord]; positivity
  set ce : ℝ := xh / ρ2
  have hce_mem : ce ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hxh_nn (le_of_lt hρ2_pos),
     (div_le_one hρ2_pos).mpr (by dsimp [ρ2]; linarith)⟩
  have h1mce : 1 - ce = zh / ρ2 := by
    have hρ_ne : xh + zh ≠ 0 := ne_of_gt hρ2_pos
    dsimp [ce, ρ2]; field_simp [hρ_ne]; ring
  have hy1_eq : y.1 ^ 2 = ρ2 * (R₁ ^ 2 * ce) := by
    dsimp [ce, xh, ellCoord]; field_simp [ne_of_gt hρ2_pos, ne_of_gt hR₁0]
  have hy2_eq : y.2 ^ 2 = ρ2 * (R₂ ^ 2 * (1 - ce)) := by
    rw [h1mce]; dsimp [zh, ellCoord]; field_simp [ne_of_gt hρ2_pos, ne_of_gt hR₂0]
  set S_b : ℝ := R₁ ^ 2 * ce + R₂ ^ 2 * (1 - ce)
  have hSb_pos : 0 < S_b := by
    have hsum : y.1 ^ 2 + y.2 ^ 2 = ρ2 * S_b := by dsimp [S_b]; rw [hy1_eq, hy2_eq]; ring
    nlinarith
  set qr2 : ℝ := (R₁ ^ 2 * ce - R₂ ^ 2 * (1 - ce)) * (1 / S_b)
  have hqr2_abs : |qr2| ≤ 1 := by
    dsimp [qr2]; rw [abs_mul, abs_of_pos (one_div_pos.mpr hSb_pos)]
    have h1 : 0 ≤ R₁ ^ 2 * ce := mul_nonneg (sq_nonneg _) hce_mem.1
    have h2 : 0 ≤ R₂ ^ 2 * (1 - ce) := mul_nonneg (sq_nonneg _) (by linarith [hce_mem.2])
    have hab : |R₁ ^ 2 * ce - R₂ ^ 2 * (1 - ce)| ≤ S_b :=
      abs_le.mpr ⟨by dsimp [S_b]; linarith, by dsimp [S_b]; linarith⟩
    exact (mul_le_mul_of_nonneg_right hab (le_of_lt (one_div_pos.mpr hSb_pos))).trans
      (by rw [mul_one_div_cancel (ne_of_gt hSb_pos)])
  set alp : ℝ := (ep.alpha : ℝ) / certDenom
  have he_inf : 0 < ppwDelta + alp * qr2 := by
    have h1 : |alp * qr2| ≤ |alp| := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hqr2_abs (abs_nonneg alp)).trans (by rw [mul_one])
    linarith [(abs_le.mp h1).1]
  have he_bd := hbd ce hce_mem
  set θr : ℝ := 1 / ρ2
  have hθr0 : 0 < θr := one_div_pos.mpr hρ2_pos
  have hθr1 : θr < 1 := (div_lt_one hρ2_pos).mpr hρ2_gt1
  unfold ppwBartaPotential
  change 0 < if y.1 ^ 2 + y.2 ^ 2 < 1 then _ else _
  simp only [hnot_lt1, ↓reduceIte]
  have hid :
      (ppwDelta - 1 / (y.1 ^ 2 + y.2 ^ 2)) +
        hep * (-((y.1 ^ 2 - y.2 ^ 2) * (1 / (y.1 ^ 2 + y.2 ^ 2))) * (1 / (y.1 ^ 2 + y.2 ^ 2))) +
        alp * ((y.1 ^ 2 - y.2 ^ 2) * (1 / (y.1 ^ 2 + y.2 ^ 2))) =
      (1 - θr) * (ppwDelta + alp * qr2) + θr * ellipseBoundaryVal sl hep ep ce := by
    unfold ellipseBoundaryVal
    rw [show (sl.r1Num : ℝ) / (sl.r1Den : ℝ) = R₁ from rfl, show (sl.r2Num : ℝ) / (sl.r2Den : ℝ) = R₂ from rfl]
    dsimp only
    change _ = (1 - θr) * (ppwDelta + alp * qr2) +
      θr * ((ppwDelta - 1 / S_b) + hep * (-qr2 * (1 / S_b)) + alp * qr2)
    have ht_eq : y.1 ^ 2 + y.2 ^ 2 = ρ2 * S_b := by dsimp [S_b]; rw [hy1_eq, hy2_eq]; ring
    have hq_eq : y.1 ^ 2 - y.2 ^ 2 = ρ2 * (R₁ ^ 2 * ce - R₂ ^ 2 * (1 - ce)) := by
      rw [hy1_eq, hy2_eq]; ring
    rw [ht_eq, hq_eq]
    dsimp [θr, qr2]
    field_simp [ne_of_gt hρ2_pos, ne_of_gt hSb_pos]
    ring
  change 0 < (ppwDelta - 1 / (y.1 ^ 2 + y.2 ^ 2)) +
    hep * (-((y.1 ^ 2 - y.2 ^ 2) * (1 / (y.1 ^ 2 + y.2 ^ 2))) * (1 / (y.1 ^ 2 + y.2 ^ 2))) +
    alp * ((y.1 ^ 2 - y.2 ^ 2) * (1 / (y.1 ^ 2 + y.2 ^ 2)))
  rw [hid]
  exact add_pos
    (mul_pos (sub_pos.mpr hθr1) he_inf)
    (mul_pos hθr0 he_bd)

private lemma ellipse_inner_ep_eq (sl : EllipseSlabData)
    (hR₁0 : 0 < ellR1 sl) (hR₂0 : 0 < ellR2 sl)
    {y : Plane} (hlt : y.1 ^ 2 + y.2 ^ 2 < 1)
    (hue_pos : 0 < ellSlack (ellR1 sl) (ellR2 sl) y)
    (hw_eq : (ellipseSlabWP sl hR₁0 hR₂0).w y =
      (ellSlack (ellR1 sl) (ellR2 sl) y) ^ 2 * ellipseEvalInnerH sl (rayT y) (rayC y))
    (hH_pos : 0 < ellipseEvalInnerH sl (rayT y) (rayC y))
    (b : Bool) (hep : ℝ) (ep : SlabEndpointData) (hb1 : b = true → hep = 1) :
    ppwBartaPotential hep ((ep.alpha : ℝ) / certDenom) y -
      firstZeroBesselJ0 ^ 2 * (ellipseSlabWP sl hR₁0 hR₂0).w y -
      (1 / 2 : ℝ) * ((1 - hep) * (ellipseSlabWP sl hR₁0 hR₂0).w11 y +
        (1 + hep) * (ellipseSlabWP sl hR₁0 hR₂0).w22 y) -
      (1 - hep) * ((ellipseSlabEpDP1 sl hR₁0 hR₂0 b ep).dU y +
        ((ellipseSlabEpDP1 sl hR₁0 hR₂0 b ep).U y) ^ 2 / (ellipseSlabWP sl hR₁0 hR₂0).w y) -
      (1 + hep) * ((ellipseSlabEpDP2 sl hR₁0 hR₂0 ep).dU y +
        ((ellipseSlabEpDP2 sl hR₁0 hR₂0 ep).U y) ^ 2 / (ellipseSlabWP sl hR₁0 hR₂0).w y) =
      ellipseEvalInnerEp sl b hep ep (rayT y) (rayC y) := by
  set R₁ : ℝ := ellR1 sl
  set R₂ : ℝ := ellR2 sl
  have hR1_ell : ellR1 sl = R₁ := rfl
  have hR2_ell : ellR2 sl = R₂ := rfl
  have hR1_def : (sl.r1Num : ℝ) / (sl.r1Den : ℝ) = R₁ := rfl
  have hR2_def : (sl.r2Num : ℝ) / (sl.r2Den : ℝ) = R₂ := rfl
  set t := rayT y
  set c := rayC y
  have ht_eq : y.1 ^ 2 + y.2 ^ 2 = t := rfl
  have hx2 : t * c = y.1 ^ 2 := rayT_mul_rayC y
  have hz2 : t * (1 - c) = y.2 ^ 2 := rayT_mul_one_sub_rayC y
  have hslack11 : ellSlack 1 1 y = 1 - (y.1 ^ 2 + y.2 ^ 2) := by
    unfold ellSlack ellCoord; norm_num
  have hcoord11 : ellCoord 1 1 y = (y.1 ^ 2, y.2 ^ 2) := by
    unfold ellCoord; norm_num
  have hu_pos : 0 < 1 - t := by linarith
  have hsl11_pos : 0 < ellSlack 1 1 y := by rw [hslack11]; exact hu_pos
  have hue_ne : ellSlack R₁ R₂ y ≠ 0 := ne_of_gt hue_pos
  have hH_ne : ellipseEvalInnerH sl t c ≠ 0 := ne_of_gt hH_pos
  have hq2 : ((ellipseSlabEpDP2 sl hR₁0 hR₂0 ep).U y) ^ 2 / (ellipseSlabWP sl hR₁0 hR₂0).w y =
      (t * (1 - c)) *
        ((1 / R₂) * bivarChebP sl.degEU 3 ep.cu2 certDenom
            ((t * c) * (1 / R₁) ^ 2) ((t * (1 - c)) * (1 / R₂) ^ 2) +
          ((1 - t) / ellSlack R₁ R₂ y) *
            (certCoeff ep.cu2 certDenom 0 * 2 * besselK0 t +
             certCoeff ep.cu2 certDenom 1 +
             certCoeff ep.cu2 certDenom 2 * (t * c - t * (1 - c)))) ^ 2 /
        ellipseEvalInnerH sl t c := by
    rw [hw_eq, ellipseSlabEpDP2_U, hR1_ell, hR2_ell]
    unfold truncEllDrift2 besselBaseU2 besselU0
    simp only [hlt, ↓reduceIte]
    rw [hslack11, hcoord11, ht_eq,
      posPart_eq_self_of_nonneg (le_of_lt hue_pos),
      posPart_eq_self_of_nonneg (le_of_lt hu_pos)]
    unfold ellCoord
    rw [← hx2, ← hz2]
    have hy2_sq : y.2 ^ 2 = t * (1 - c) := hz2.symm
    set ru : ℝ := (1 - t) / ellSlack R₁ R₂ y
    have hu1 : 1 - t = ellSlack R₁ R₂ y * ru := (mul_div_cancel₀ (1 - t) hue_ne).symm
    rw [hu1, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hue_ne) hH_ne) hH_ne]
    linear_combination (ellSlack R₁ R₂ y ^ 2 * ellipseEvalInnerH sl t c *
      ((1 / R₂) * bivarChebP sl.degEU 3 ep.cu2 certDenom
          ((t * c) * (1 / R₁) ^ 2) ((t * (1 - c)) * (1 / R₂) ^ 2) +
        ru * (certCoeff ep.cu2 certDenom 0 * 2 * besselK0 t +
          certCoeff ep.cu2 certDenom 1 +
          certCoeff ep.cu2 certDenom 2 * (t * c - t * (1 - c)))) ^ 2) * hy2_sq
  have hterm1 : (1 - hep) * ((ellipseSlabEpDP1 sl hR₁0 hR₂0 b ep).dU y +
        ((ellipseSlabEpDP1 sl hR₁0 hR₂0 b ep).U y) ^ 2 / (ellipseSlabWP sl hR₁0 hR₂0).w y) =
      if b then 0 else
        let x2 := t * c
        let z2 := t * (1 - c)
        let xh := x2 * (1 / R₁) ^ 2
        let zh := z2 * (1 / R₂) ^ 2
        let ue := 1 - (xh + zh)
        let u := 1 - t
        let ru := u / ue
        let q := x2 - z2
        let Pu1 := bivarChebP sl.degEU 3 ep.cu1 certDenom xh zh
        let Pu1x := bivarChebPx sl.degEU 3 ep.cu1 certDenom xh zh
        let c10 := certCoeff ep.cu1 certDenom 0
        let c11 := certCoeff ep.cu1 certDenom 1
        let c12 := certCoeff ep.cu1 certDenom 2
        let K1r := (1 / R₁) * Pu1 + ru * (c10 * 2 * besselK0 t + c11 + c12 * q)
        let dU1 := (1 / R₁) * ((-2 * xh + ue) * Pu1 + 2 * xh * ue * Pu1x) +
          c10 * (2 * besselU0 t + 4 * x2 * besselU0D1 t) +
          c11 * (-2 * x2 + u) + c12 * ((3 * x2 - z2) * u - 2 * x2 * q)
        (1 - hep) * (dU1 + x2 * K1r ^ 2 / ellipseEvalInnerH sl t c) := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold ellipseSlabEpDP1; simp only [Bool.false_eq_true, ↓reduceIte]
      have hq1 : ((ellipseSlabEpDP1Raw sl hR₁0 hR₂0 ep).U y) ^ 2 / (ellipseSlabWP sl hR₁0 hR₂0).w y =
          (t * c) *
            ((1 / R₁) * bivarChebP sl.degEU 3 ep.cu1 certDenom
                ((t * c) * (1 / R₁) ^ 2) ((t * (1 - c)) * (1 / R₂) ^ 2) +
              ((1 - t) / ellSlack R₁ R₂ y) *
                (certCoeff ep.cu1 certDenom 0 * 2 * besselK0 t +
                 certCoeff ep.cu1 certDenom 1 +
                 certCoeff ep.cu1 certDenom 2 * (t * c - t * (1 - c)))) ^ 2 /
            ellipseEvalInnerH sl t c := by
        rw [hw_eq, ellipseSlabEpDP1Raw_U, hR1_ell, hR2_ell]
        unfold truncEllDrift1 besselBaseU1 besselU0
        simp only [hlt, ↓reduceIte]
        rw [hslack11, hcoord11, ht_eq,
          posPart_eq_self_of_nonneg (le_of_lt hue_pos),
          posPart_eq_self_of_nonneg (le_of_lt hu_pos)]
        unfold ellCoord
        rw [← hx2, ← hz2]
        have hy1_sq : y.1 ^ 2 = t * c := hx2.symm
        set ru : ℝ := (1 - t) / ellSlack R₁ R₂ y
        have hu1 : 1 - t = ellSlack R₁ R₂ y * ru := (mul_div_cancel₀ (1 - t) hue_ne).symm
        rw [hu1, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hue_ne) hH_ne) hH_ne]
        linear_combination (ellSlack R₁ R₂ y ^ 2 * ellipseEvalInnerH sl t c *
          ((1 / R₁) * bivarChebP sl.degEU 3 ep.cu1 certDenom
              ((t * c) * (1 / R₁) ^ 2) ((t * (1 - c)) * (1 / R₂) ^ 2) +
            ru * (certCoeff ep.cu1 certDenom 0 * 2 * besselK0 t +
              certCoeff ep.cu1 certDenom 1 +
              certCoeff ep.cu1 certDenom 2 * (t * c - t * (1 - c)))) ^ 2) * hy1_sq
      rw [hq1, ellipseSlabEpDP1Raw_dU, hR1_ell, hR2_ell]
      unfold truncEllDriftD1 besselBaseDU1
      simp only [hlt, hsl11_pos, hue_pos, ↓reduceIte]
      rw [hslack11, hcoord11, ht_eq]
      unfold ellSlack ellCoord
      rw [← hx2, ← hz2]
      ring
    · rw [hb1 rfl]; simp only [↓reduceIte, sub_self, zero_mul]
  have hHi_eq : ellipseEvalInnerH sl t c =
      bivarChebP sl.degEW 3 sl.cw certDenom ((t * c) * (1 / R₁) ^ 2) ((t * (1 - c)) * (1 / R₂) ^ 2) +
        certCoeff sl.cw certDenom 0 * (((1 - t) / (1 - ((t * c) * (1 / R₁) ^ 2 + (t * (1 - c)) * (1 / R₂) ^ 2))) ^ 2) * besselHw0 t +
        certCoeff sl.cw certDenom 1 * (((1 - t) / (1 - ((t * c) * (1 / R₁) ^ 2 + (t * (1 - c)) * (1 / R₂) ^ 2))) ^ 2) +
        certCoeff sl.cw certDenom 2 * (((1 - t) / (1 - ((t * c) * (1 / R₁) ^ 2 + (t * (1 - c)) * (1 / R₂) ^ 2))) ^ 2) * (t * c - t * (1 - c)) := by
    unfold ellipseEvalInnerH; rw [hR1_def, hR2_def]; dsimp only
    have hx_div : t * c / R₁ ^ 2 = (t * c) * (1 / R₁) ^ 2 := by ring
    have hz_div : t * (1 - c) / R₂ ^ 2 = (t * (1 - c)) * (1 / R₂) ^ 2 := by ring
    rw [hx_div, hz_div]
  rw [hterm1, hq2, hHi_eq, ellipseSlabWP_w, ellipseSlabWP_w11, ellipseSlabWP_w22,
    ellipseSlabEpDP2_dU, hR1_ell, hR2_ell]
  rw [besselBaseW_eq_of_lt_one hlt]
  unfold ppwBartaPotential truncEllWeight truncEllWeightD11 truncEllWeightD22
    besselBaseWD11 besselBaseWD22 truncEllDriftD2 besselBaseDU2
    ellipseEvalInnerEp
  rw [hR1_def, hR2_def]
  dsimp only
  simp only [hlt, hsl11_pos, hue_pos, ↓reduceIte]
  rw [posPartSq_eq_sq_of_nonneg (le_of_lt hue_pos),
    posPartSq_eq_sq_of_nonneg (le_of_lt hsl11_pos),
    hslack11, hcoord11, ht_eq]
  unfold ellSlack ellCoord
  rw [← hx2, ← hz2]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

private lemma ellipse_outer_ep_eq (sl : EllipseSlabData)
    (hR₁0 : 0 < ellR1 sl) (hR₂0 : 0 < ellR2 sl)
    {y : Plane} (hge1 : 1 ≤ y.1 ^ 2 + y.2 ^ 2)
    (hue_pos : 0 < ellSlack (ellR1 sl) (ellR2 sl) y)
    {s : ℝ}
    (ht_rec : 1 + s * (1 / (rayC y * (1 / ellR1 sl) ^ 2 + (1 - rayC y) * (1 / ellR2 sl) ^ 2) - 1) = rayT y)
    (hue_rec : (1 - s) * (1 - (rayC y * (1 / ellR1 sl) ^ 2 + (1 - rayC y) * (1 / ellR2 sl) ^ 2)) =
      ellSlack (ellR1 sl) (ellR2 sl) y)
    (hw_eq : (ellipseSlabWP sl hR₁0 hR₂0).w y =
      (ellSlack (ellR1 sl) (ellR2 sl) y) ^ 2 * ellipseEvalOuterH sl s (rayC y))
    (hH_pos : 0 < ellipseEvalOuterH sl s (rayC y))
    (b : Bool) (hep : ℝ) (ep : SlabEndpointData) (hb1 : b = true → hep = 1) :
    ppwBartaPotential hep ((ep.alpha : ℝ) / certDenom) y -
      firstZeroBesselJ0 ^ 2 * (ellipseSlabWP sl hR₁0 hR₂0).w y -
      (1 / 2 : ℝ) * ((1 - hep) * (ellipseSlabWP sl hR₁0 hR₂0).w11 y +
        (1 + hep) * (ellipseSlabWP sl hR₁0 hR₂0).w22 y) -
      (1 - hep) * ((ellipseSlabEpDP1 sl hR₁0 hR₂0 b ep).dU y +
        ((ellipseSlabEpDP1 sl hR₁0 hR₂0 b ep).U y) ^ 2 / (ellipseSlabWP sl hR₁0 hR₂0).w y) -
      (1 + hep) * ((ellipseSlabEpDP2 sl hR₁0 hR₂0 ep).dU y +
        ((ellipseSlabEpDP2 sl hR₁0 hR₂0 ep).U y) ^ 2 / (ellipseSlabWP sl hR₁0 hR₂0).w y) =
      ellipseEvalOuterEp sl b hep ep s (rayC y) := by
  set R₁ : ℝ := ellR1 sl
  set R₂ : ℝ := ellR2 sl
  have hR1_ell : ellR1 sl = R₁ := rfl
  have hR2_ell : ellR2 sl = R₂ := rfl
  have hR1_def : (sl.r1Num : ℝ) / (sl.r1Den : ℝ) = R₁ := rfl
  have hR2_def : (sl.r2Num : ℝ) / (sl.r2Den : ℝ) = R₂ := rfl
  set t := rayT y
  set c := rayC y
  have ht_eq : y.1 ^ 2 + y.2 ^ 2 = t := rfl
  have hlt : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr hge1
  have hx2 : t * c = y.1 ^ 2 := rayT_mul_rayC y
  have hz2 : t * (1 - c) = y.2 ^ 2 := rayT_mul_one_sub_rayC y
  have hslack11 : ellSlack 1 1 y = 1 - (y.1 ^ 2 + y.2 ^ 2) := by
    unfold ellSlack ellCoord; norm_num
  have hsl11_le : ellSlack 1 1 y ≤ 0 := by rw [hslack11]; linarith
  have hsl11_not : ¬ (0 < ellSlack 1 1 y) := not_lt.mpr hsl11_le
  have hue_ne : ellSlack R₁ R₂ y ≠ 0 := ne_of_gt hue_pos
  have hH_ne : ellipseEvalOuterH sl s c ≠ 0 := ne_of_gt hH_pos
  have hHo_eq : ellipseEvalOuterH sl s c =
      bivarChebP sl.degEW 3 sl.cw certDenom
        ((t * c) * (1 / R₁) ^ 2) ((t * (1 - c)) * (1 / R₂) ^ 2) := by
    unfold ellipseEvalOuterH; dsimp only
    rw [hR1_def, hR2_def]
    have hrec' : 1 + s * (1 / (c / R₁ ^ 2 + (1 - c) / R₂ ^ 2) - 1) = t := by
      convert ht_rec using 3; ring_nf
    rw [hrec']
    congr 1 <;> ring
  have hq2 : ((ellipseSlabEpDP2 sl hR₁0 hR₂0 ep).U y) ^ 2 / (ellipseSlabWP sl hR₁0 hR₂0).w y =
      (t * (1 - c)) *
        ((1 / R₂) * bivarChebP sl.degEU 3 ep.cu2 certDenom
          ((t * c) * (1 / R₁) ^ 2) ((t * (1 - c)) * (1 / R₂) ^ 2)) ^ 2 /
        ellipseEvalOuterH sl s c := by
    rw [hw_eq, ellipseSlabEpDP2_U, hR1_ell, hR2_ell]
    unfold truncEllDrift2 besselBaseU2
    simp only [hlt, ↓reduceIte]
    rw [posPart_eq_self_of_nonneg (le_of_lt hue_pos),
      posPart_eq_zero_of_nonpos hsl11_le]
    unfold ellCoord
    rw [← hx2, ← hz2]
    have hy2_sq : y.2 ^ 2 = t * (1 - c) := hz2.symm
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hue_ne) hH_ne) hH_ne]
    linear_combination (ellSlack R₁ R₂ y ^ 2 * ellipseEvalOuterH sl s c *
      ((1 / R₂) * bivarChebP sl.degEU 3 ep.cu2 certDenom (t * c * (1 / R₁) ^ 2)
        (t * (1 - c) * (1 / R₂) ^ 2)) ^ 2) * hy2_sq
  have hterm1 : (1 - hep) * ((ellipseSlabEpDP1 sl hR₁0 hR₂0 b ep).dU y +
        ((ellipseSlabEpDP1 sl hR₁0 hR₂0 b ep).U y) ^ 2 / (ellipseSlabWP sl hR₁0 hR₂0).w y) =
      if b then 0 else
        let x2 := t * c
        let xh := x2 * (1 / R₁) ^ 2
        let zh := (t * (1 - c)) * (1 / R₂) ^ 2
        let ue := ellSlack R₁ R₂ y
        let Pu1 := bivarChebP sl.degEU 3 ep.cu1 certDenom xh zh
        let Pu1x := bivarChebPx sl.degEU 3 ep.cu1 certDenom xh zh
        let K1r := (1 / R₁) * Pu1
        let dU1 := (1 / R₁) * ((-2 * xh + ue) * Pu1 + 2 * xh * ue * Pu1x)
        (1 - hep) * (dU1 + x2 * K1r ^ 2 / ellipseEvalOuterH sl s c) := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold ellipseSlabEpDP1; simp only [Bool.false_eq_true, ↓reduceIte]
      have hq1 : ((ellipseSlabEpDP1Raw sl hR₁0 hR₂0 ep).U y) ^ 2 / (ellipseSlabWP sl hR₁0 hR₂0).w y =
          (t * c) *
            ((1 / R₁) * bivarChebP sl.degEU 3 ep.cu1 certDenom
              ((t * c) * (1 / R₁) ^ 2) ((t * (1 - c)) * (1 / R₂) ^ 2)) ^ 2 /
            ellipseEvalOuterH sl s c := by
        rw [hw_eq, ellipseSlabEpDP1Raw_U, hR1_ell, hR2_ell]
        unfold truncEllDrift1 besselBaseU1
        simp only [hlt, ↓reduceIte]
        rw [posPart_eq_self_of_nonneg (le_of_lt hue_pos),
          posPart_eq_zero_of_nonpos hsl11_le]
        unfold ellCoord
        rw [← hx2, ← hz2]
        have hy1_sq : y.1 ^ 2 = t * c := hx2.symm
        rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hue_ne) hH_ne) hH_ne]
        linear_combination (ellSlack R₁ R₂ y ^ 2 * ellipseEvalOuterH sl s c *
          ((1 / R₁) * bivarChebP sl.degEU 3 ep.cu1 certDenom (t * c * (1 / R₁) ^ 2)
            (t * (1 - c) * (1 / R₂) ^ 2)) ^ 2) * hy1_sq
      rw [hq1, ellipseSlabEpDP1Raw_dU, hR1_ell, hR2_ell]
      unfold truncEllDriftD1 besselBaseDU1
      simp only [hlt, hsl11_not, hue_pos, ↓reduceIte]
      unfold ellSlack ellCoord
      rw [← hx2, ← hz2]
      ring
    · rw [hb1 rfl]; simp only [↓reduceIte, sub_self, zero_mul]
  rw [hterm1, hq2, hw_eq, hHo_eq, ellipseSlabWP_w11, ellipseSlabWP_w22,
    ellipseSlabEpDP2_dU, hR1_ell, hR2_ell]
  unfold ppwBartaPotential truncEllWeightD11 truncEllWeightD22
    besselBaseWD11 besselBaseWD22 truncEllDriftD2 besselBaseDU2
    ellipseEvalOuterEp
  rw [hR1_def, hR2_def]
  dsimp only
  simp only [hlt, hsl11_not, hue_pos, ↓reduceIte]
  have hq_y : y.1 ^ 2 - y.2 ^ 2 = t * c - t * (1 - c) := by rw [hx2, hz2]
  rw [ht_eq, hq_y, ← hue_rec]
  unfold ellCoord
  rw [← hx2, ← hz2]
  dsimp only
  rw [← ht_rec]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem ellipse_slab_witness_of_cert (sl : EllipseSlabData) (hCert : EllipseSlabCert sl)
    {h : ℝ}
    (hha0 : 0 ≤ (sl.hANum : ℝ) / (sl.hDen : ℝ))
    (hhab : (sl.hANum : ℝ) / (sl.hDen : ℝ) < (sl.hBNum : ℝ) / (sl.hDen : ℝ))
    (hhb1 : (sl.hBNum : ℝ) / (sl.hDen : ℝ) ≤ 1)
    (hR₁ : 1 < (sl.r1Num : ℝ) / (sl.r1Den : ℝ))
    (hR₂ : 1 < (sl.r2Num : ℝ) / (sl.r2Den : ℝ))
    (his0 : decide (sl.hANum = sl.hDen) = false)
    (his1 : decide (sl.hBNum = sl.hDen) = true ↔ (sl.hBNum : ℝ) / (sl.hDen : ℝ) = 1)
    (hh_mem : h ∈ Icc ((sl.hANum : ℝ) / (sl.hDen : ℝ)) ((sl.hBNum : ℝ) / (sl.hDen : ℝ)))
    (hh1 : h < 1) :
    ∃ (R₁ R₂ α : ℝ) (W : AnisotropicBartaWitness R₁ R₂),
      ∀ y : Plane, y ∉ bartaCurveSet R₁ R₂ →
        0 ≤ ppwBartaPotential h α y -
          firstZeroBesselJ0 ^ 2 * W.w y -
          (1 / 2 : ℝ) * ((1 - h) * W.w11 y + (1 + h) * W.w22 y) -
          (1 - h) * (W.dU1 y + (W.U1 y) ^ 2 / W.w y) -
          (1 + h) * (W.dU2 y + (W.U2 y) ^ 2 / W.w y) := by
  rcases hCert with ⟨hc0_u0, hc1_u0, hbd, hinner, houter⟩
  set R₁ : ℝ := ellR1 sl
  set R₂ : ℝ := ellR2 sl
  have hR1_ell : ellR1 sl = R₁ := rfl
  have hR2_ell : ellR2 sl = R₂ := rfl
  have hR1_def : (sl.r1Num : ℝ) / (sl.r1Den : ℝ) = R₁ := rfl
  have hR2_def : (sl.r2Num : ℝ) / (sl.r2Den : ℝ) = R₂ := rfl
  rw [hR1_def] at hR₁
  rw [hR2_def] at hR₂
  have hR₁0 : 0 < R₁ := lt_trans zero_lt_one hR₁
  have hR₂0 : 0 < R₂ := lt_trans zero_lt_one hR₂
  set ha : ℝ := (sl.hANum : ℝ) / (sl.hDen : ℝ)
  set hb : ℝ := (sl.hBNum : ℝ) / (sl.hDen : ℝ)
  set alp0 : ℝ := (sl.ep0.alpha : ℝ) / certDenom
  set alp1 : ℝ := (sl.ep1.alpha : ℝ) / certDenom
  set isH0 : Bool := decide (sl.hANum = sl.hDen)
  set isH1 : Bool := decide (sl.hBNum = sl.hDen)
  have hh0 : 0 ≤ h := le_trans hha0 hh_mem.1
  have hha_lt1 : ha < 1 := lt_of_le_of_lt hh_mem.1 hh1
  set θ : ℝ := (h - ha) / (hb - ha)
  have hba_pos : 0 < hb - ha := sub_pos.mpr hhab
  have hθ_mem : θ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hh_mem.1) (le_of_lt hba_pos),
     (div_le_one hba_pos).mpr (sub_le_sub_right hh_mem.2 ha)⟩
  have hh_comb : (1 - θ) * ha + θ * hb = h := by
    dsimp [θ]; field_simp [ne_of_gt hba_pos]; ring
  set α : ℝ := (1 - θ) * alp0 + θ * alp1
  have h1m_ha : 0 < 1 - ha := by linarith
  have h1m_hb_nn : 0 ≤ 1 - hb := by linarith
  have h1p_ha : 0 < 1 + ha := by linarith
  have h1p_hb : 0 < 1 + hb := by linarith
  have h1m_h : 0 < 1 - h := by linarith
  have h1p_h : 0 < 1 + h := by linarith
  have hθ_or_hb : θ < 1 ∨ 0 < 1 - hb := by
    rcases eq_or_lt_of_le hhb1 with hhb_eq | hhb_lt
    · left
      have hlt : h < hb := hhb_eq ▸ hh1
      exact (div_lt_one hba_pos).mpr (sub_lt_sub_right hlt ha)
    · right; linarith
  set WP : WeightPiece R₁ R₂ := ellipseSlabWP sl hR₁0 hR₂0
  set DP1_0 : DriftPiece1 R₁ R₂ := ellipseSlabEpDP1 sl hR₁0 hR₂0 isH0 sl.ep0
  set DP1_1 : DriftPiece1 R₁ R₂ := ellipseSlabEpDP1 sl hR₁0 hR₂0 isH1 sl.ep1
  set DP2_0 : DriftPiece2 R₁ R₂ := ellipseSlabEpDP2 sl hR₁0 hR₂0 sl.ep0
  set DP2_1 : DriftPiece2 R₁ R₂ := ellipseSlabEpDP2 sl hR₁0 hR₂0 sl.ep1
  let DP1 : DriftPiece1 R₁ R₂ :=
    DriftPiece1.smul (1 / (1 - h))
      ((DriftPiece1.smul ((1 - θ) * (1 - ha)) DP1_0).add
       (DriftPiece1.smul (θ * (1 - hb)) DP1_1))
  let DP2 : DriftPiece2 R₁ R₂ :=
    DriftPiece2.smul (1 / (1 + h))
      ((DriftPiece2.smul ((1 - θ) * (1 + ha)) DP2_0).add
       (DriftPiece2.smul (θ * (1 + hb)) DP2_1))
  have hslack11 : ∀ y : Plane, ellSlack 1 1 y = 1 - (y.1 ^ 2 + y.2 ^ 2) := by
    intro y; unfold ellSlack ellCoord; norm_num
  have hcoord11 : ∀ y : Plane, ellCoord 1 1 y = (y.1 ^ 2, y.2 ^ 2) := by
    intro y; unfold ellCoord; norm_num
  have hue_pos_of_lt1 : ∀ y : Plane, y.1 ^ 2 + y.2 ^ 2 < 1 → 0 < ellSlack R₁ R₂ y := by
    intro y hlt
    have hsum := ellCoord_sum_le_normSq hR₁ hR₂ y
    unfold ellSlack; linarith
  -- Outer ray parameters `(s, c)` for `{1 ≤ |y|² ∧ 0 < ellSlack R₁ R₂ y}`
  let outerInvRellSq : Plane → ℝ := fun y =>
    rayC y * (1 / R₁) ^ 2 + (1 - rayC y) * (1 / R₂) ^ 2
  let outerREllSq : Plane → ℝ := fun y => 1 / outerInvRellSq y
  let outerS : Plane → ℝ := fun y => (rayT y - 1) / (outerREllSq y - 1)
  have houter_params : ∀ y : Plane, 1 ≤ y.1 ^ 2 + y.2 ^ 2 → 0 < ellSlack R₁ R₂ y →
      0 < outerInvRellSq y ∧ outerInvRellSq y < 1 ∧
      1 < outerREllSq y ∧ outerS y ∈ Icc (0 : ℝ) 1 ∧
      1 + outerS y * (outerREllSq y - 1) = rayT y ∧
      (1 - outerS y) * (1 - outerInvRellSq y) = ellSlack R₁ R₂ y := by
    intro y hge1 hue_pos
    have hc_mem := rayC_mem_Icc y
    have hi1_pos : 0 < (1 / R₁) ^ 2 := by positivity
    have hi2_pos : 0 < (1 / R₂) ^ 2 := by positivity
    have hi1_lt1 : (1 / R₁) ^ 2 < 1 := by
      have hlt : 1 / R₁ < 1 := (div_lt_one hR₁0).mpr hR₁
      nlinarith [one_div_pos.mpr hR₁0]
    have hi2_lt1 : (1 / R₂) ^ 2 < 1 := by
      have hlt : 1 / R₂ < 1 := (div_lt_one hR₂0).mpr hR₂
      nlinarith [one_div_pos.mpr hR₂0]
    have hinv_pos : 0 < outerInvRellSq y := by
      dsimp [outerInvRellSq]
      rcases eq_or_lt_of_le hc_mem.1 with hc0 | hc_pos
      · rw [← hc0]; linarith [hi2_pos]
      · exact add_pos_of_pos_of_nonneg (mul_pos hc_pos hi1_pos)
          (mul_nonneg (by linarith [hc_mem.2]) (le_of_lt hi2_pos))
    have hinv_lt1 : outerInvRellSq y < 1 := by
      dsimp [outerInvRellSq]
      have h1 : rayC y * (1 / R₁) ^ 2 + (1 - rayC y) * (1 / R₂) ^ 2 <
          rayC y * 1 + (1 - rayC y) * 1 := by
        rcases eq_or_lt_of_le hc_mem.1 with hc0 | hc_pos
        · rw [← hc0]; linarith [hi2_lt1]
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hi1_lt1 hc_pos)
            (mul_le_mul_of_nonneg_left (le_of_lt hi2_lt1) (by linarith [hc_mem.2]))
      linarith
    have hrEll_gt1 : 1 < outerREllSq y := by
      dsimp [outerREllSq]; exact (one_lt_div hinv_pos).mpr hinv_lt1
    have ht_mul_inv : rayT y * outerInvRellSq y = 1 - ellSlack R₁ R₂ y := by
      dsimp [outerInvRellSq]
      have h1 : rayT y * (rayC y * (1 / R₁) ^ 2 + (1 - rayC y) * (1 / R₂) ^ 2) =
          (rayT y * rayC y) * (1 / R₁) ^ 2 + (rayT y * (1 - rayC y)) * (1 / R₂) ^ 2 := by ring
      rw [h1, rayT_mul_rayC y, rayT_mul_one_sub_rayC y]
      unfold ellSlack ellCoord; ring
    have hrEll_sub_pos : 0 < outerREllSq y - 1 := by linarith
    have ht_lt_rEll : rayT y < outerREllSq y := by
      dsimp [outerREllSq]
      rw [lt_div_iff₀ hinv_pos]
      linarith
    have hs_mem : outerS y ∈ Icc (0 : ℝ) 1 := by
      dsimp [outerS]
      exact ⟨div_nonneg (by unfold rayT; linarith) (le_of_lt hrEll_sub_pos),
        (div_le_one hrEll_sub_pos).mpr (by linarith)⟩
    have ht_rec : 1 + outerS y * (outerREllSq y - 1) = rayT y := by
      dsimp [outerS]; field_simp [ne_of_gt hrEll_sub_pos]; ring
    have hue_rec : (1 - outerS y) * (1 - outerInvRellSq y) = ellSlack R₁ R₂ y := by
      have h1 : 1 - outerS y = (outerREllSq y - rayT y) / (outerREllSq y - 1) := by
        dsimp [outerS]; field_simp [ne_of_gt hrEll_sub_pos]; ring
      rw [h1]
      dsimp [outerREllSq]
      have hinv_ne : outerInvRellSq y ≠ 0 := ne_of_gt hinv_pos
      have hsub_ne : 1 - outerInvRellSq y ≠ 0 := ne_of_gt (by linarith)
      have h2 : (1 / outerInvRellSq y - rayT y) / (1 / outerInvRellSq y - 1) *
          (1 - outerInvRellSq y) = 1 - rayT y * outerInvRellSq y := by
        field_simp [hinv_ne, hsub_ne]
      rw [h2, ht_mul_inv]; ring
    exact ⟨hinv_pos, hinv_lt1, hrEll_gt1, hs_mem, ht_rec, hue_rec⟩
  have hw_inner : ∀ y : Plane, y.1 ^ 2 + y.2 ^ 2 < 1 →
      WP.w y = (ellSlack R₁ R₂ y) ^ 2 * ellipseEvalInnerH sl (rayT y) (rayC y) := by
    intro y hlt
    have hue_pos := hue_pos_of_lt1 y hlt
    have hue_ne : ellSlack R₁ R₂ y ≠ 0 := ne_of_gt hue_pos
    have hu_pos : 0 < ellSlack 1 1 y := by rw [hslack11 y]; linarith
    rw [show WP.w y = (ellipseSlabWP sl hR₁0 hR₂0).w y from rfl, ellipseSlabWP_w, hR1_ell, hR2_ell]
    rw [besselBaseW_eq_of_lt_one hlt]
    unfold truncEllWeight ellipseEvalInnerH
    rw [hR1_def, hR2_def]
    dsimp only
    rw [posPartSq_eq_sq_of_nonneg (le_of_lt hue_pos),
      posPartSq_eq_sq_of_nonneg (le_of_lt hu_pos),
      hslack11 y, hcoord11 y, rayT_mul_rayC y, rayT_mul_one_sub_rayC y]
    have hxh : y.1 ^ 2 / R₁ ^ 2 = (ellCoord R₁ R₂ y).1 := by unfold ellCoord; ring
    have hzh : y.2 ^ 2 / R₂ ^ 2 = (ellCoord R₁ R₂ y).2 := by unfold ellCoord; ring
    rw [hxh, hzh]
    have hsl : 1 - ((ellCoord R₁ R₂ y).1 + (ellCoord R₁ R₂ y).2) = ellSlack R₁ R₂ y := rfl
    rw [hsl]
    have hru : (1 - (y.1 ^ 2 + y.2 ^ 2)) ^ 2 =
        (ellSlack R₁ R₂ y) ^ 2 * ((1 - rayT y) / ellSlack R₁ R₂ y) ^ 2 := by
      rw [← mul_pow, mul_div_cancel₀ _ hue_ne]; rfl
    have ht_def : y.1 ^ 2 + y.2 ^ 2 = rayT y := rfl
    rw [hru, ht_def]; ring
  have hw_outer : ∀ y : Plane, 1 ≤ y.1 ^ 2 + y.2 ^ 2 → 0 < ellSlack R₁ R₂ y →
      WP.w y = (ellSlack R₁ R₂ y) ^ 2 * ellipseEvalOuterH sl (outerS y) (rayC y) := by
    intro y hge1 hue_pos
    obtain ⟨_, _, _, _, ht_rec, _⟩ := houter_params y hge1 hue_pos
    have hu_le : ellSlack 1 1 y ≤ 0 := by rw [hslack11 y]; linarith
    rw [show WP.w y = (ellipseSlabWP sl hR₁0 hR₂0).w y from rfl, ellipseSlabWP_w, hR1_ell, hR2_ell]
    rw [besselBaseW_eq_zero_of_ge_one hge1]
    unfold truncEllWeight ellipseEvalOuterH
    rw [hR1_def, hR2_def]
    dsimp only
    rw [posPartSq_eq_sq_of_nonneg (le_of_lt hue_pos), posPartSq_eq_zero_of_nonpos hu_le]
    have hrec' : 1 + outerS y * (1 / (rayC y / R₁ ^ 2 + (1 - rayC y) / R₂ ^ 2) - 1) = rayT y := by
      convert ht_rec using 3
      dsimp [outerREllSq, outerInvRellSq]; ring_nf
    rw [hrec', rayT_mul_rayC y, rayT_mul_one_sub_rayC y]
    unfold ellCoord
    have hx_div : y.1 ^ 2 / R₁ ^ 2 = y.1 ^ 2 * (1 / R₁) ^ 2 := by ring
    have hz_div : y.2 ^ 2 / R₂ ^ 2 = y.2 ^ 2 * (1 / R₂) ^ 2 := by ring
    rw [hx_div, hz_div]; ring
  have hw_zero_ext : ∀ y : Plane, ellSlack R₁ R₂ y ≤ 0 → WP.w y = 0 := by
    intro y hue_le
    have hge1 : 1 ≤ y.1 ^ 2 + y.2 ^ 2 := by
      have hs := ellCoord_sum_le_normSq hR₁ hR₂ y
      unfold ellSlack at hue_le; linarith
    have hu_le : ellSlack 1 1 y ≤ 0 := by rw [hslack11 y]; linarith
    rw [show WP.w y = (ellipseSlabWP sl hR₁0 hR₂0).w y from rfl, ellipseSlabWP_w, hR1_ell, hR2_ell]
    rw [besselBaseW_eq_zero_of_ge_one hge1]
    unfold truncEllWeight
    rw [posPartSq_eq_zero_of_nonpos hue_le, posPartSq_eq_zero_of_nonpos hu_le]; ring
  have hw_pos_iff : ∀ y : Plane, 0 < WP.w y ↔ 0 < ellSlack R₁ R₂ y := by
    intro y; constructor
    · intro hw_pos
      by_contra hnot
      rw [hw_zero_ext y (not_lt.mp hnot)] at hw_pos
      exact lt_irrefl 0 hw_pos
    · intro hue_pos
      by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
      · rw [hw_inner y hlt]
        exact mul_pos (sq_pos_of_pos hue_pos)
          (hinner (rayT y) ⟨rayT_nonneg y, hlt⟩ (rayC y) (rayC_mem_Icc y)).1
      · have hge1 : 1 ≤ y.1 ^ 2 + y.2 ^ 2 := not_lt.mp hlt
        obtain ⟨_, _, _, hs_mem, _, _⟩ := houter_params y hge1 hue_pos
        rw [hw_outer y hge1 hue_pos]
        exact mul_pos (sq_pos_of_pos hue_pos)
          (houter (outerS y) hs_mem (rayC y) (rayC_mem_Icc y)).1
  have hw_nn : ∀ y : Plane, 0 ≤ WP.w y := by
    intro y
    by_cases hue : 0 < ellSlack R₁ R₂ y
    · exact le_of_lt ((hw_pos_iff y).mpr hue)
    · rw [hw_zero_ext y (not_lt.mp hue)]
  have hU_zero_ext : ∀ y : Plane, ellSlack R₁ R₂ y ≤ 0 → DP1.U y = 0 ∧ DP2.U y = 0 := by
    intro y hue_le
    have hge1 : 1 ≤ y.1 ^ 2 + y.2 ^ 2 := by
      have hs := ellCoord_sum_le_normSq hR₁ hR₂ y
      unfold ellSlack at hue_le; linarith
    have hnot : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr hge1
    have hu_le : ellSlack 1 1 y ≤ 0 := by rw [hslack11 y]; linarith
    have hraw1_0 : ∀ ep : SlabEndpointData, (ellipseSlabEpDP1Raw sl hR₁0 hR₂0 ep).U y = 0 := by
      intro ep
      rw [ellipseSlabEpDP1Raw_U, hR1_ell, hR2_ell]
      unfold truncEllDrift1 besselBaseU1
      simp only [hnot, ↓reduceIte]
      rw [posPart_eq_zero_of_nonpos hue_le, posPart_eq_zero_of_nonpos hu_le]; ring
    have hep1_0 : ∀ (b : Bool) (ep : SlabEndpointData),
        (ellipseSlabEpDP1 sl hR₁0 hR₂0 b ep).U y = 0 := by
      intro b ep; unfold ellipseSlabEpDP1
      cases b
      · exact hraw1_0 ep
      · rfl
    have hep2_0 : ∀ ep : SlabEndpointData, (ellipseSlabEpDP2 sl hR₁0 hR₂0 ep).U y = 0 := by
      intro ep
      rw [ellipseSlabEpDP2_U, hR1_ell, hR2_ell]
      unfold truncEllDrift2 besselBaseU2
      simp only [hnot, ↓reduceIte]
      rw [posPart_eq_zero_of_nonpos hue_le, posPart_eq_zero_of_nonpos hu_le]; ring
    exact ⟨by change (1 / (1 - h)) * (((1 - θ) * (1 - ha)) * DP1_0.U y + (θ * (1 - hb)) * DP1_1.U y) = 0
              rw [hep1_0 isH0 sl.ep0, hep1_0 isH1 sl.ep1]; ring,
           by change (1 / (1 + h)) * (((1 - θ) * (1 + ha)) * DP2_0.U y + (θ * (1 + hb)) * DP2_1.U y) = 0
              rw [hep2_0 sl.ep0, hep2_0 sl.ep1]; ring⟩
  have hU_zero : ∀ y : Plane, WP.w y = 0 → DP1.U y = 0 ∧ DP2.U y = 0 := by
    intro y hw0
    have hnot : ¬ (0 < ellSlack R₁ R₂ y) := fun hue => ne_of_gt ((hw_pos_iff y).mpr hue) hw0
    exact hU_zero_ext y (not_lt.mp hnot)
  -- Pointwise Barta non-negativity on the entire ellipse interior `{0 < ellSlack R₁ R₂ y}`
  have hpt_inside : ∀ y : Plane, 0 < ellSlack R₁ R₂ y →
      0 ≤ ppwBartaPotential h α y -
        firstZeroBesselJ0 ^ 2 * WP.w y -
        (1 / 2 : ℝ) * ((1 - h) * WP.w11 y + (1 + h) * WP.w22 y) -
        (1 - h) * (DP1.dU y + (DP1.U y) ^ 2 / WP.w y) -
        (1 + h) * (DP2.dU y + (DP2.U y) ^ 2 / WP.w y) := by
    intro y hue_pos
    have hw_pos : 0 < WP.w y := (hw_pos_iff y).mpr hue_pos
    have hpersp1 :
        (1 - h) * ((DP1.U y) ^ 2 / WP.w y) ≤
          (1 - θ) * ((1 - ha) * ((DP1_0.U y) ^ 2 / WP.w y)) +
          θ * ((1 - hb) * ((DP1_1.U y) ^ 2 / WP.w y)) := by
      have hd_comb : (1 - θ) * (1 - ha) + θ * (1 - hb) = 1 - h := by
        linear_combination -hh_comb
      have hU_comb : DP1.U y =
          ((1 - θ) * ((1 - ha) * DP1_0.U y) + θ * ((1 - hb) * DP1_1.U y)) / (1 - h) := by
        change (1 / (1 - h)) * (((1 - θ) * (1 - ha)) * DP1_0.U y + (θ * (1 - hb)) * DP1_1.U y) = _
        ring
      have hsq := sq_div_linear_le hθ_mem h1m_ha h1m_hb_nn
        (fun h0 => by rw [h0, zero_mul]) hθ_or_hb
        (n₀ := (1 - ha) * DP1_0.U y) (n₁ := (1 - hb) * DP1_1.U y)
      rw [hd_comb] at hsq
      have hlhs : (1 - h) * ((DP1.U y) ^ 2 / WP.w y) =
          (((1 - θ) * ((1 - ha) * DP1_0.U y) + θ * ((1 - hb) * DP1_1.U y)) ^ 2 / (1 - h)) /
            WP.w y := by
        rw [hU_comb]; field_simp [ne_of_gt h1m_h, ne_of_gt hw_pos]
      have hrhs0 : ((1 - ha) * DP1_0.U y) ^ 2 / (1 - ha) = (1 - ha) * (DP1_0.U y) ^ 2 := by
        field_simp [ne_of_gt h1m_ha]
      have hrhs1 : ((1 - hb) * DP1_1.U y) ^ 2 / (1 - hb) = (1 - hb) * (DP1_1.U y) ^ 2 := by
        by_cases hb0 : 1 - hb = 0
        · rw [hb0]; simp
        · field_simp [hb0]
      rw [hrhs0, hrhs1] at hsq
      have hrhs :
          ((1 - θ) * ((1 - ha) * (DP1_0.U y) ^ 2) +
           θ * ((1 - hb) * (DP1_1.U y) ^ 2)) / WP.w y =
          (1 - θ) * ((1 - ha) * ((DP1_0.U y) ^ 2 / WP.w y)) +
          θ * ((1 - hb) * ((DP1_1.U y) ^ 2 / WP.w y)) := by
        field_simp [ne_of_gt hw_pos]
      rw [hlhs, ← hrhs]
      exact div_le_div_of_nonneg_right hsq (le_of_lt hw_pos)
    have hpersp2 :
        (1 + h) * ((DP2.U y) ^ 2 / WP.w y) ≤
          (1 - θ) * ((1 + ha) * ((DP2_0.U y) ^ 2 / WP.w y)) +
          θ * ((1 + hb) * ((DP2_1.U y) ^ 2 / WP.w y)) := by
      have hd_comb : (1 - θ) * (1 + ha) + θ * (1 + hb) = 1 + h := by
        linear_combination hh_comb
      have hU_comb : DP2.U y =
          ((1 - θ) * ((1 + ha) * DP2_0.U y) + θ * ((1 + hb) * DP2_1.U y)) / (1 + h) := by
        change (1 / (1 + h)) * (((1 - θ) * (1 + ha)) * DP2_0.U y + (θ * (1 + hb)) * DP2_1.U y) = _
        ring
      have hsq := sq_div_linear_le hθ_mem h1p_ha (le_of_lt h1p_hb)
        (fun h0 => absurd h0 (ne_of_gt h1p_hb)) (Or.inr h1p_hb)
        (n₀ := (1 + ha) * DP2_0.U y) (n₁ := (1 + hb) * DP2_1.U y)
      rw [hd_comb] at hsq
      have hlhs : (1 + h) * ((DP2.U y) ^ 2 / WP.w y) =
          (((1 - θ) * ((1 + ha) * DP2_0.U y) + θ * ((1 + hb) * DP2_1.U y)) ^ 2 / (1 + h)) /
            WP.w y := by
        rw [hU_comb]; field_simp [ne_of_gt h1p_h, ne_of_gt hw_pos]
      have hrhs :
          ((1 - θ) * (((1 + ha) * DP2_0.U y) ^ 2 / (1 + ha)) +
           θ * (((1 + hb) * DP2_1.U y) ^ 2 / (1 + hb))) / WP.w y =
          (1 - θ) * ((1 + ha) * ((DP2_0.U y) ^ 2 / WP.w y)) +
          θ * ((1 + hb) * ((DP2_1.U y) ^ 2 / WP.w y)) := by
        field_simp [ne_of_gt h1p_ha, ne_of_gt h1p_hb, ne_of_gt hw_pos]
      rw [hlhs, ← hrhs]
      exact div_le_div_of_nonneg_right hsq (le_of_lt hw_pos)
    have hpot_comb : ppwBartaPotential h α y =
        (1 - θ) * ppwBartaPotential ha alp0 y + θ * ppwBartaPotential hb alp1 y := by
      rw [← hh_comb]; exact ppwBartaPotential_convex_comb θ ha hb alp0 alp1 y
    have hdU1_comb : (1 - h) * DP1.dU y =
        (1 - θ) * ((1 - ha) * DP1_0.dU y) + θ * ((1 - hb) * DP1_1.dU y) := by
      change (1 - h) * ((1 / (1 - h)) *
        (((1 - θ) * (1 - ha)) * DP1_0.dU y + (θ * (1 - hb)) * DP1_1.dU y)) = _
      field_simp [ne_of_gt h1m_h]
    have hdU2_comb : (1 + h) * DP2.dU y =
        (1 - θ) * ((1 + ha) * DP2_0.dU y) + θ * ((1 + hb) * DP2_1.dU y) := by
      change (1 + h) * ((1 / (1 + h)) *
        (((1 - θ) * (1 + ha)) * DP2_0.dU y + (θ * (1 + hb)) * DP2_1.dU y)) = _
      field_simp [ne_of_gt h1p_h]
    have hw_lin : (1 - h) * WP.w11 y + (1 + h) * WP.w22 y =
        (1 - θ) * ((1 - ha) * WP.w11 y + (1 + ha) * WP.w22 y) +
        θ * ((1 - hb) * WP.w11 y + (1 + hb) * WP.w22 y) := by
      linear_combination (WP.w22 y - WP.w11 y) * hh_comb.symm
    set t := rayT y
    set c := rayC y
    have ht_eq : y.1 ^ 2 + y.2 ^ 2 = t := rfl
    have hc_mem : c ∈ Icc (0 : ℝ) 1 := rayC_mem_Icc y
    by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
    · -- Inner disk `{t < 1}`
      obtain ⟨hH_pos, hE0_pos, hE1_pos⟩ := hinner t ⟨rayT_nonneg y, hlt⟩ c hc_mem
      have hw_eq : (ellipseSlabWP sl hR₁0 hR₂0).w y =
          (ellSlack (ellR1 sl) (ellR2 sl) y) ^ 2 * ellipseEvalInnerH sl t c :=
        hw_inner y hlt
      have hE0 := ellipse_inner_ep_eq sl hR₁0 hR₂0 hlt hue_pos hw_eq hH_pos isH0 ha sl.ep0
        (fun h0 => absurd (his0.symm.trans h0) Bool.false_ne_true)
      have hE1 := ellipse_inner_ep_eq sl hR₁0 hR₂0 hlt hue_pos hw_eq hH_pos isH1 hb sl.ep1 his1.mp
      have hid :
          (ppwBartaPotential h α y -
            firstZeroBesselJ0 ^ 2 * WP.w y -
            (1 / 2 : ℝ) * ((1 - h) * WP.w11 y + (1 + h) * WP.w22 y) -
            (1 - h) * (DP1.dU y + (DP1.U y) ^ 2 / WP.w y) -
            (1 + h) * (DP2.dU y + (DP2.U y) ^ 2 / WP.w y)) -
          ((1 - θ) * ellipseEvalInnerEp sl isH0 ha sl.ep0 t c +
           θ * ellipseEvalInnerEp sl isH1 hb sl.ep1 t c) =
          ((1 - θ) * ((1 - ha) * ((DP1_0.U y) ^ 2 / WP.w y)) +
            θ * ((1 - hb) * ((DP1_1.U y) ^ 2 / WP.w y)) -
            (1 - h) * ((DP1.U y) ^ 2 / WP.w y)) +
          ((1 - θ) * ((1 + ha) * ((DP2_0.U y) ^ 2 / WP.w y)) +
            θ * ((1 + hb) * ((DP2_1.U y) ^ 2 / WP.w y)) -
            (1 + h) * ((DP2.U y) ^ 2 / WP.w y)) := by
        rw [← hE0, ← hE1]
        dsimp only [alp0, alp1] at hpot_comb
        linear_combination hpot_comb - (1 / 2 : ℝ) * hw_lin - hdU1_comb - hdU2_comb -
          firstZeroBesselJ0 ^ 2 * WP.w y * (show (1 - θ) + θ = 1 by ring).symm
      have hcomb_ge :
          (1 - θ) * ellipseEvalInnerEp sl isH0 ha sl.ep0 t c +
           θ * ellipseEvalInnerEp sl isH1 hb sl.ep1 t c ≤
          ppwBartaPotential h α y -
            firstZeroBesselJ0 ^ 2 * WP.w y -
            (1 / 2 : ℝ) * ((1 - h) * WP.w11 y + (1 + h) * WP.w22 y) -
            (1 - h) * (DP1.dU y + (DP1.U y) ^ 2 / WP.w y) -
            (1 + h) * (DP2.dU y + (DP2.U y) ^ 2 / WP.w y) :=
        sub_nonneg.mp (by rw [hid]; exact add_nonneg (sub_nonneg.mpr hpersp1) (sub_nonneg.mpr hpersp2))
      exact (add_nonneg
        (mul_nonneg (sub_nonneg.mpr hθ_mem.2) (le_of_lt hE0_pos))
        (mul_nonneg hθ_mem.1 (le_of_lt hE1_pos))).trans hcomb_ge
    · -- Outer annulus `{1 ≤ t ∧ 0 < ellSlack R₁ R₂ y}`
      have hge1 : 1 ≤ y.1 ^ 2 + y.2 ^ 2 := not_lt.mp hlt
      obtain ⟨_, _, _, hs_mem, ht_rec, hue_rec⟩ := houter_params y hge1 hue_pos
      set s := outerS y
      obtain ⟨hH_pos, hE0_pos, hE1_pos⟩ := houter s hs_mem c hc_mem
      have hw_eq : (ellipseSlabWP sl hR₁0 hR₂0).w y =
          (ellSlack (ellR1 sl) (ellR2 sl) y) ^ 2 * ellipseEvalOuterH sl s c :=
        hw_outer y hge1 hue_pos
      have hE0 := ellipse_outer_ep_eq sl hR₁0 hR₂0 hge1 hue_pos ht_rec hue_rec hw_eq hH_pos
        isH0 ha sl.ep0 (fun h0 => absurd (his0.symm.trans h0) Bool.false_ne_true)
      have hE1 := ellipse_outer_ep_eq sl hR₁0 hR₂0 hge1 hue_pos ht_rec hue_rec hw_eq hH_pos
        isH1 hb sl.ep1 his1.mp
      have hid :
          (ppwBartaPotential h α y -
            firstZeroBesselJ0 ^ 2 * WP.w y -
            (1 / 2 : ℝ) * ((1 - h) * WP.w11 y + (1 + h) * WP.w22 y) -
            (1 - h) * (DP1.dU y + (DP1.U y) ^ 2 / WP.w y) -
            (1 + h) * (DP2.dU y + (DP2.U y) ^ 2 / WP.w y)) -
          ((1 - θ) * ellipseEvalOuterEp sl isH0 ha sl.ep0 s c +
           θ * ellipseEvalOuterEp sl isH1 hb sl.ep1 s c) =
          ((1 - θ) * ((1 - ha) * ((DP1_0.U y) ^ 2 / WP.w y)) +
            θ * ((1 - hb) * ((DP1_1.U y) ^ 2 / WP.w y)) -
            (1 - h) * ((DP1.U y) ^ 2 / WP.w y)) +
          ((1 - θ) * ((1 + ha) * ((DP2_0.U y) ^ 2 / WP.w y)) +
            θ * ((1 + hb) * ((DP2_1.U y) ^ 2 / WP.w y)) -
            (1 + h) * ((DP2.U y) ^ 2 / WP.w y)) := by
        rw [← hE0, ← hE1]
        dsimp only [alp0, alp1] at hpot_comb
        linear_combination hpot_comb - (1 / 2 : ℝ) * hw_lin - hdU1_comb - hdU2_comb -
          firstZeroBesselJ0 ^ 2 * WP.w y * (show (1 - θ) + θ = 1 by ring).symm
      have hcomb_ge :
          (1 - θ) * ellipseEvalOuterEp sl isH0 ha sl.ep0 s c +
           θ * ellipseEvalOuterEp sl isH1 hb sl.ep1 s c ≤
          ppwBartaPotential h α y -
            firstZeroBesselJ0 ^ 2 * WP.w y -
            (1 / 2 : ℝ) * ((1 - h) * WP.w11 y + (1 + h) * WP.w22 y) -
            (1 - h) * (DP1.dU y + (DP1.U y) ^ 2 / WP.w y) -
            (1 + h) * (DP2.dU y + (DP2.U y) ^ 2 / WP.w y) :=
        sub_nonneg.mp (by rw [hid]; exact add_nonneg (sub_nonneg.mpr hpersp1) (sub_nonneg.mpr hpersp2))
      exact (add_nonneg
        (mul_nonneg (sub_nonneg.mpr hθ_mem.2) (le_of_lt hE0_pos))
        (mul_nonneg hθ_mem.1 (le_of_lt hE1_pos))).trans hcomb_ge
  refine exists_witness_of_pieces hh0 hh1 α hR₁0 hR₂0 WP DP1 DP2 hw_nn hU_zero
    (fun y hwy => hpt_inside y ((hw_pos_iff y).mp hwy))
    (fun y hy => ?_)
  have hue_ne0 : ellSlack R₁ R₂ y ≠ 0 :=
    ellSlack_ne_zero_of_not_curve (Or.inr ⟨rfl, rfl⟩) hy
  rcases lt_or_gt_of_ne hue_ne0 with hue_neg | hue_pos
  · -- Exterior of ellipse `{ellSlack R₁ R₂ y < 0}`
    have hue_le : ellSlack R₁ R₂ y ≤ 0 := le_of_lt hue_neg
    have hge1 : 1 ≤ y.1 ^ 2 + y.2 ^ 2 := by
      have hs := ellCoord_sum_le_normSq hR₁ hR₂ y
      unfold ellSlack at hue_le; linarith
    have hnot1 : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr hge1
    have hue_not : ¬ (0 < ellSlack R₁ R₂ y) := not_lt.mpr hue_le
    have hsl11_not : ¬ (0 < ellSlack 1 1 y) := by rw [hslack11 y]; linarith
    have hw0 : WP.w y = 0 := hw_zero_ext y hue_le
    have hU0 := hU_zero_ext y hue_le
    have hw11_0 : WP.w11 y = 0 := by
      rw [show WP.w11 y = (ellipseSlabWP sl hR₁0 hR₂0).w11 y from rfl, ellipseSlabWP_w11, hR1_ell, hR2_ell]
      unfold truncEllWeightD11 besselBaseWD11
      simp only [hnot1, hue_not, hsl11_not, ↓reduceIte, mul_zero, add_zero]
    have hw22_0 : WP.w22 y = 0 := by
      rw [show WP.w22 y = (ellipseSlabWP sl hR₁0 hR₂0).w22 y from rfl, ellipseSlabWP_w22, hR1_ell, hR2_ell]
      unfold truncEllWeightD22 besselBaseWD22
      simp only [hnot1, hue_not, hsl11_not, ↓reduceIte, mul_zero, add_zero]
    have hdU1_ep0 : ∀ (b : Bool) (ep : SlabEndpointData),
        (ellipseSlabEpDP1 sl hR₁0 hR₂0 b ep).dU y = 0 := by
      intro b ep; unfold ellipseSlabEpDP1
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ellipseSlabEpDP1Raw_dU, hR1_ell, hR2_ell]
        unfold truncEllDriftD1 besselBaseDU1
        simp only [hnot1, hue_not, hsl11_not, ↓reduceIte, mul_zero, add_zero]
      · rfl
    have hdU1_0 : DP1.dU y = 0 := by
      change (1 / (1 - h)) * (((1 - θ) * (1 - ha)) * DP1_0.dU y + (θ * (1 - hb)) * DP1_1.dU y) = 0
      rw [hdU1_ep0 isH0 sl.ep0, hdU1_ep0 isH1 sl.ep1]; ring
    have hdU2_ep0 : ∀ ep : SlabEndpointData, (ellipseSlabEpDP2 sl hR₁0 hR₂0 ep).dU y = 0 := by
      intro ep
      rw [ellipseSlabEpDP2_dU, hR1_ell, hR2_ell]
      unfold truncEllDriftD2 besselBaseDU2
      simp only [hnot1, hue_not, hsl11_not, ↓reduceIte, mul_zero, add_zero]
    have hdU2_0 : DP2.dU y = 0 := by
      change (1 / (1 + h)) * (((1 - θ) * (1 + ha)) * DP2_0.dU y + (θ * (1 + hb)) * DP2_1.dU y) = 0
      rw [hdU2_ep0 sl.ep0, hdU2_ep0 sl.ep1]; ring
    rw [hw0, hw11_0, hw22_0, hdU1_0, hdU2_0, hU0.1, hU0.2]
    simp only [mul_zero, add_zero, sub_zero, div_zero]
    rw [← hh_comb, ppwBartaPotential_convex_comb θ ha hb alp0 alp1 y]
    have hp0 := ppwBartaPotential_pos_of_ellipse_ext sl sl.ep0 hR₁ hR₂ hc0_u0
      (fun c hc => (hbd c hc).1) hue_neg
    have hp1 := ppwBartaPotential_pos_of_ellipse_ext sl sl.ep1 hR₁ hR₂ hc1_u0
      (fun c hc => (hbd c hc).2) hue_neg
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr hθ_mem.2) (le_of_lt hp0))
      (mul_nonneg hθ_mem.1 (le_of_lt hp1))
  · exact hpt_inside y hue_pos

end

end TruthMines.PPWEigenvalueSumConjecture
