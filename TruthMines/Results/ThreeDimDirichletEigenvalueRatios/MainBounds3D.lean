module

public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.BesselZeroRatio3D
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TransverseVariational3D
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TransverseOnsetACerts3D
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TransverseOnsetBCerts3D
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TransverseLowerMidCerts3D
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TransverseMidUpperCerts3D
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TransverseBallCapCerts3D
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.Full3DVariational
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TriangleCerts3D_S1
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TriangleCerts3D_S2
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TriangleCerts3D_S3
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TriangleCerts3D_S4
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TriangleCerts3D_S5
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TriangleCerts3D_S6A0
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TriangleCerts3D_S6A1
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TriangleCerts3D_S6B
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TriangleCerts3D_S7S8S9

/-!
# Three-Dimensional Dirichlet Laplacian Eigenvalue Ratio and Payne–Pólya–Weinberger Sum Bounds

This module assembles the end-to-end machine-checked proofs of three universal strict upper bounds
for the first four Dirichlet Laplacian eigenvalues `0 < λ₁(Ω) ≤ λ₂(Ω) ≤ λ₃(Ω) ≤ λ₄(Ω)` on any
bounded open three-dimensional set `Ω ⊂ ℝ³` equipped with a weak Dirichlet spectral datum
`DirichletFirst3Spectrum3D Ω` or `DirichletFirst4Spectrum3D Ω` (requiring zero boundary smoothness,
connectedness, or eigenvalue-simplicity assumptions):

1. **Third-to-First Eigenvalue Ratio (`third_to_first_eigenvalue_ratio_lt_3d`, zero external
   eigenvalue-ratio hypotheses)**:
   $$\frac{\lambda_3(\Omega)}{\lambda_1(\Omega)} < \frac{1283}{500} = 2.566,$$
   improving pure Yang (`3.22347`), Yang + Thompson (`25 / 9 ≈ 2.77778`), and the author-derived
   optimization envelope (`2.69504`) across Yang (1991), Hile–Protter (1980) / Ashbaugh–Benguria
   (1993, `(λ₂ + λ₃ + λ₄) / λ₁ ≤ 6 + λ₁ / λ₂`), Cheng–Qi (2011), Wang–Xia (2021), and
   Li–Tang–Zhang (2026).
2. **Fourth-to-First Eigenvalue Ratio (`fourth_to_first_eigenvalue_ratio_lt_3d`, zero external
   eigenvalue-ratio hypotheses)**:
   $$\frac{\lambda_4(\Omega)}{\lambda_1(\Omega)} < \frac{323}{100} = 3.23,$$
   improving Ashbaugh–Benguria's partitioning bound (`4`, 1993), Yang + Thompson (`17 / 5 = 3.4`),
   the Yang + Hile–Protter / Ashbaugh–Benguria envelope (`3.25696`, or `3.25687` with
   `λ₄ / λ₂ < K₃`), and the full published + preprint envelope (`3.25048`).
3. **Three-Term 3D Payne–Pólya–Weinberger Sum Bound (`ppw_three_term_sum_lt_3d`,
   `ppw_three_term_sum_lt_of_ashbaugh_benguria_3d`)**:
   Whenever `λ₂(Ω) / λ₁(Ω) ≤ 41 / 20` (and in particular whenever `λ₂(Ω) / λ₁(Ω) ≤ K₃` via
   Ashbaugh and Benguria, *Ann. of Math.* (2) **135** (1992), Theorem 1),
   $$\frac{\lambda_2(\Omega) + \lambda_3(\Omega) + \lambda_4(\Omega)}{\lambda_1(\Omega)} < \frac{167}{25} = 6.68,$$
   improving Thompson's `7` (1969), the Yang + Hile–Protter / Ashbaugh–Benguria envelope
   (`6.78676`), and the full published + preprint envelope (`6.74881`), toward the 3D ball value
   `3 K₃ ≈ 6.13725`.
-/


@[expose] public section

set_option autoImplicit false

open TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.ThreeDimDirichletEigenvalueRatios

noncomputable section

private lemma cast_mkRat_real3 (a : Int) (b : Nat) :
    ((mkRat a b : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) := by
  rw [Rat.mkRat_eq_div]
  push_cast
  rfl

/-! ### Part I: Certified 9-Subinterval Transverse Curve and `λ₃ / λ₁ < 1283 / 500` -/

theorem spectrum3_lt_transverse_curve
    {Ω : Set Space3} (S : DirichletFirst3Spectrum3D Ω)
    {I : IntervalSpec} {cps : List CellPairCert}
    (hcert : TransverseIntervalCertified I cps (S.lam2 / S.lam1)) :
    S.lam3 / S.lam1 < I.evalCurve (S.lam2 / S.lam1) ∧
    S.lam3 / S.lam1 < max (I.tLo : ℝ) (I.tHi : ℝ) ∧
    (S.lam2 + S.lam3) / S.lam1 <
      max ((I.xLo : ℝ) + (I.tLo : ℝ)) ((I.xHi : ℝ) + (I.tHi : ℝ)) := by
  have hlt : S.lam3 / S.lam1 < I.evalCurve (S.lam2 / S.lam1) :=
    S.lam3_ratio_lt_of_transverse_certified hcert
  rcases hcert with ⟨_, _, ht_max, hsum_max, _⟩
  have hsum_eq : (S.lam2 + S.lam3) / S.lam1 = S.lam2 / S.lam1 + S.lam3 / S.lam1 :=
    add_div S.lam2 S.lam3 S.lam1
  exact ⟨hlt, hlt.trans_le ht_max, by rw [hsum_eq]; linarith⟩

/-- Ordered list of the 9 certified 3D transverse subintervals covering `[243 / 200, 7 / 3]`. -/
def certified3DIntervalSpecs : List IntervalSpec :=
  [onsetA3DSpec,
   onsetB3DSpec,
   lowerMid3DSpec,
   mid3DSpec,
   upperMid3DSpec,
   preBall3DSpec,
   nearBall3DSpec,
   postBall3DSpec,
   thompson3DSpec]

/-- Certified piecewise-affine upper curve `λ₃ / λ₁ < I.evalCurve (λ₂ / λ₁)` across all 9
subintervals of `[243 / 200, 7 / 3]`. -/
theorem three_dim_certified_third_eigenvalue_curve_lt
    {Ω : Set Space3} (S : DirichletFirst3Spectrum3D Ω)
    {I : IntervalSpec} (hI : I ∈ certified3DIntervalSpecs)
    (hxLo : (I.xLo : ℝ) ≤ S.lam2 / S.lam1)
    (hxHi : S.lam2 / S.lam1 ≤ (I.xHi : ℝ)) :
    S.lam3 / S.lam1 < I.evalCurve (S.lam2 / S.lam1) := by
  simp only [certified3DIntervalSpecs, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact S.lam3_ratio_lt_of_transverse_certified (onsetA3D_excludes_all_cells hxLo hxHi)
  · exact S.lam3_ratio_lt_of_transverse_certified (onsetB3D_excludes_all_cells hxLo hxHi)
  · exact S.lam3_ratio_lt_of_transverse_certified (lowerMid3D_excludes_all_cells hxLo hxHi)
  · exact S.lam3_ratio_lt_of_transverse_certified (mid3D_excludes_all_cells hxLo hxHi)
  · exact S.lam3_ratio_lt_of_transverse_certified (upperMid3D_excludes_all_cells hxLo hxHi)
  · exact S.lam3_ratio_lt_of_transverse_certified (preBall3D_excludes_all_cells hxLo hxHi)
  · exact S.lam3_ratio_lt_of_transverse_certified (nearBall3D_excludes_all_cells hxLo hxHi)
  · exact S.lam3_ratio_lt_of_transverse_certified (postBall3D_excludes_all_cells hxLo hxHi)
  · exact S.lam3_ratio_lt_of_transverse_certified (thompson3D_excludes_all_cells hxLo hxHi)

/-- **Theorem 1 (Unconditional 3D Third-to-First Dirichlet Eigenvalue Ratio Bound)**:
For every bounded open set `Ω ⊂ ℝ³` equipped with a weak first-three Dirichlet spectrum
`S : DirichletFirst3Spectrum3D Ω`, without any external eigenvalue-ratio hypothesis,
`S.lam3 / S.lam1 < 1283 / 500` (`= 2.566`). -/
theorem third_to_first_eigenvalue_ratio_lt_3d
    {Ω : Set Space3} (S : DirichletFirst3Spectrum3D Ω) :
    S.lam3 / S.lam1 < 1283 / 500 := by
  set x : ℝ := S.lam2 / S.lam1
  have hx_thompson : x ≤ 7 / 3 := by
    have hth := S.thompson_second_eigenvalue_le
    have hpos := S.lam1_pos
    dsimp only [x]
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  rcases le_total x (243 / 200) with h0 | h0
  · exact S.yang3_ratio_lt_of_le_start h0
  rcases le_total x (123 / 100) with h1 | h1
  · have h := spectrum3_lt_transverse_curve S (onsetA3D_excludes_all_cells
      (by simp [onsetA3DSpec, cast_mkRat_real3]; linarith)
      (by simp [onsetA3DSpec, cast_mkRat_real3]; linarith))
    exact h.2.1.trans_le (by simp [onsetA3DSpec, cast_mkRat_real3]; norm_num)
  rcases le_total x (127 / 100) with h2 | h2
  · have h := spectrum3_lt_transverse_curve S (onsetB3D_excludes_all_cells
      (by simp [onsetB3DSpec, cast_mkRat_real3]; linarith)
      (by simp [onsetB3DSpec, cast_mkRat_real3]; linarith))
    exact h.2.1.trans_le (by simp [onsetB3DSpec, cast_mkRat_real3]; norm_num)
  rcases le_total x (7 / 5) with h3 | h3
  · have h := spectrum3_lt_transverse_curve S (lowerMid3D_excludes_all_cells
      (by simp [lowerMid3DSpec, cast_mkRat_real3]; linarith)
      (by simp [lowerMid3DSpec, cast_mkRat_real3]; linarith))
    exact h.2.1.trans_le (by simp [lowerMid3DSpec, cast_mkRat_real3]; norm_num)
  rcases le_total x (39 / 25) with h4 | h4
  · have h := spectrum3_lt_transverse_curve S (mid3D_excludes_all_cells
      (by simp [mid3DSpec, cast_mkRat_real3]; linarith)
      (by simp [mid3DSpec, cast_mkRat_real3]; linarith))
    exact h.2.1.trans_le (by simp [mid3DSpec, cast_mkRat_real3]; norm_num)
  rcases le_total x (43 / 25) with h5 | h5
  · have h := spectrum3_lt_transverse_curve S (upperMid3D_excludes_all_cells
      (by simp [upperMid3DSpec, cast_mkRat_real3]; linarith)
      (by simp [upperMid3DSpec, cast_mkRat_real3]; linarith))
    exact h.2.1.trans_le (by simp [upperMid3DSpec, cast_mkRat_real3]; norm_num)
  rcases le_total x (19 / 10) with h6 | h6
  · have h := spectrum3_lt_transverse_curve S (preBall3D_excludes_all_cells
      (by simp [preBall3DSpec, cast_mkRat_real3]; linarith)
      (by simp [preBall3DSpec, cast_mkRat_real3]; linarith))
    exact h.2.1.trans_le (by simp [preBall3DSpec, cast_mkRat_real3]; norm_num)
  rcases le_total x (41 / 20) with h7 | h7
  · have h := spectrum3_lt_transverse_curve S (nearBall3D_excludes_all_cells
      (by simp [nearBall3DSpec, cast_mkRat_real3]; linarith)
      (by simp [nearBall3DSpec, cast_mkRat_real3]; linarith))
    exact h.2.1.trans_le (by simp [nearBall3DSpec, cast_mkRat_real3]; norm_num)
  rcases le_total x (11 / 5) with h8 | h8
  · have h := spectrum3_lt_transverse_curve S (postBall3D_excludes_all_cells
      (by simp [postBall3DSpec, cast_mkRat_real3]; linarith)
      (by simp [postBall3DSpec, cast_mkRat_real3]; linarith))
    exact h.2.1.trans_le (by simp [postBall3DSpec, cast_mkRat_real3]; norm_num)
  · have h := spectrum3_lt_transverse_curve S (thompson3D_excludes_all_cells
      (by simp [thompson3DSpec, cast_mkRat_real3]; linarith)
      (by simp [thompson3DSpec, cast_mkRat_real3]; linarith))
    exact h.2.1.trans_le (by simp [thompson3DSpec, cast_mkRat_real3]; norm_num)

/-! ### Part II: Trapezoid Triangulation Engine, Lower-Strip Yang $m = 3$ Certificates, `λ₄ / λ₁ < 323 / 100`, and `(λ₂ + λ₃ + λ₄) / λ₁ < 167 / 25` -/

/-- Exact diagonal split of a non-parallel vertical trapezoid
`{(x, y) | xLo ≤ x ≤ xHi, b(x) ≤ y ≤ t(x)}` into its upper-left triangle `TA`
(`(xLo, bLo), (xLo, tLo), (xHi, tHi)`) and lower-right triangle `TB`
(`(xLo, bLo), (xHi, bHi), (xHi, tHi)`). -/
private lemma trapezoid_bounds_of_triangles
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    {TA TB : TriangleSpec3D} {ctsA ctsB : List CellTripleCert3D}
    {xLo xHi bLo tLo bHi tHi wCap sCap : ℝ}
    (hcertA : ∀ {θ0 θ1 θ2 : ℝ}, 0 ≤ θ0 → 0 ≤ θ1 → 0 ≤ θ2 → θ0 + θ1 + θ2 = 1 →
      TriangleCertified3D TA ctsA
        (θ0 * (TA.v0.1 : ℝ) + θ1 * (TA.v1.1 : ℝ) + θ2 * (TA.v2.1 : ℝ))
        (θ0 * (TA.v0.2.1 : ℝ) + θ1 * (TA.v1.2.1 : ℝ) + θ2 * (TA.v2.2.1 : ℝ))
        (θ0 * (TA.v0.2.2 : ℝ) + θ1 * (TA.v1.2.2 : ℝ) + θ2 * (TA.v2.2.2 : ℝ)))
    (hcertB : ∀ {θ0 θ1 θ2 : ℝ}, 0 ≤ θ0 → 0 ≤ θ1 → 0 ≤ θ2 → θ0 + θ1 + θ2 = 1 →
      TriangleCertified3D TB ctsB
        (θ0 * (TB.v0.1 : ℝ) + θ1 * (TB.v1.1 : ℝ) + θ2 * (TB.v2.1 : ℝ))
        (θ0 * (TB.v0.2.1 : ℝ) + θ1 * (TB.v1.2.1 : ℝ) + θ2 * (TB.v2.2.1 : ℝ))
        (θ0 * (TB.v0.2.2 : ℝ) + θ1 * (TB.v1.2.2 : ℝ) + θ2 * (TB.v2.2.2 : ℝ)))
    (hgeom :
      xLo < xHi ∧ bLo ≤ tLo ∧ bHi ≤ tHi ∧
      (TA.v0.1 : ℝ) = xLo ∧ (TA.v0.2.1 : ℝ) = bLo ∧
      (TA.v1.1 : ℝ) = xLo ∧ (TA.v1.2.1 : ℝ) = tLo ∧
      (TA.v2.1 : ℝ) = xHi ∧ (TA.v2.2.1 : ℝ) = tHi ∧
      (TB.v0.1 : ℝ) = xLo ∧ (TB.v0.2.1 : ℝ) = bLo ∧
      (TB.v1.1 : ℝ) = xHi ∧ (TB.v1.2.1 : ℝ) = bHi ∧
      (TB.v2.1 : ℝ) = xHi ∧ (TB.v2.2.1 : ℝ) = tHi ∧
      max (TA.v0.2.2 : ℝ) (max (TA.v1.2.2 : ℝ) (TA.v2.2.2 : ℝ)) ≤ wCap ∧
      max (TB.v0.2.2 : ℝ) (max (TB.v1.2.2 : ℝ) (TB.v2.2.2 : ℝ)) ≤ wCap ∧
      max ((TA.v0.1 : ℝ) + (TA.v0.2.1 : ℝ) + (TA.v0.2.2 : ℝ))
        (max ((TA.v1.1 : ℝ) + (TA.v1.2.1 : ℝ) + (TA.v1.2.2 : ℝ))
             ((TA.v2.1 : ℝ) + (TA.v2.2.1 : ℝ) + (TA.v2.2.2 : ℝ))) ≤ sCap ∧
      max ((TB.v0.1 : ℝ) + (TB.v0.2.1 : ℝ) + (TB.v0.2.2 : ℝ))
        (max ((TB.v1.1 : ℝ) + (TB.v1.2.1 : ℝ) + (TB.v1.2.2 : ℝ))
             ((TB.v2.1 : ℝ) + (TB.v2.2.1 : ℝ) + (TB.v2.2.2 : ℝ))) ≤ sCap)
    (hx_lo : xLo ≤ S.lam2 / S.lam1)
    (hx_hi : S.lam2 / S.lam1 ≤ xHi)
    (hy_bot : ((xHi - S.lam2 / S.lam1) / (xHi - xLo)) * bLo +
      ((S.lam2 / S.lam1 - xLo) / (xHi - xLo)) * bHi ≤ S.lam3 / S.lam1)
    (hy_top : S.lam3 / S.lam1 ≤ ((xHi - S.lam2 / S.lam1) / (xHi - xLo)) * tLo +
      ((S.lam2 / S.lam1 - xLo) / (xHi - xLo)) * tHi) :
    S.lam4 / S.lam1 < wCap ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < sCap := by
  rcases hgeom with ⟨hx_lt, hbLo, hbHi,
    hA0x, hA0y, hA1x, hA1y, hA2x, hA2y,
    hB0x, hB0y, hB1x, hB1y, hB2x, hB2y,
    hwA, hwB, hsA, hsB⟩
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hdx : 0 < xHi - xLo := sub_pos.mpr hx_lt
  set θ : ℝ := (x - xLo) / (xHi - xLo)
  have h1mθ : 1 - θ = (xHi - x) / (xHi - xLo) := by
    dsimp only [θ]; field_simp [hdx.ne']; ring
  have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx_lo) hdx.le
  have h1mθ_nn : 0 ≤ 1 - θ := by rw [h1mθ]; exact div_nonneg (sub_nonneg.mpr hx_hi) hdx.le
  have hx_comb : (1 - θ) * xLo + θ * xHi = x := by
    dsimp only [θ]; field_simp [hdx.ne']; ring
  have hy_bot' : (1 - θ) * bLo + θ * bHi ≤ y := by rwa [h1mθ]
  have hy_top' : y ≤ (1 - θ) * tLo + θ * tHi := by rwa [h1mθ]
  set yDiag : ℝ := (1 - θ) * bLo + θ * tHi
  rcases le_total yDiag y with hupper | hlower
  · -- Upper-left triangle `TA`
    have hexA : ∃ θ0 θ1 θ2 : ℝ, 0 ≤ θ0 ∧ 0 ≤ θ1 ∧ 0 ≤ θ2 ∧ θ0 + θ1 + θ2 = 1 ∧
        θ0 * xLo + θ1 * xLo + θ2 * xHi = x ∧
        θ0 * bLo + θ1 * tLo + θ2 * tHi = y := by
      rcases eq_or_lt_of_le h1mθ_nn with h10 | h1pos
      · have hθ1 : θ = 1 := by
          calc θ = 0 + θ := (zero_add θ).symm
            _ = (1 - θ) + θ := congrArg (· + θ) h10
            _ = 1 := sub_add_cancel 1 θ
        have hy_le : y ≤ tHi :=
          hy_top'.trans_eq (by rw [hθ1]; ring)
        have hy_ge : tHi ≤ y :=
          (by dsimp only [yDiag]; rw [hθ1]; ring : tHi = yDiag).trans_le hupper
        have hy_eq : y = tHi := le_antisymm hy_le hy_ge
        have hx_eq : xHi = x :=
          (by rw [hθ1]; ring : xHi = (1 - θ) * xLo + θ * xHi).trans hx_comb
        exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num,
          by rw [← hx_eq]; ring, by rw [hy_eq]; ring⟩
      · rcases eq_or_lt_of_le hbLo with hbt | hbt_pos
        · have hy_le : y ≤ yDiag :=
            hy_top'.trans_eq (by dsimp only [yDiag]; rw [hbt])
          have hy_eq : y = yDiag := le_antisymm hy_le hupper
          exact ⟨1 - θ, 0, θ, h1mθ_nn, le_rfl, hθ_nn, by ring,
            (by ring : (1 - θ) * xLo + 0 * xLo + θ * xHi = (1 - θ) * xLo + θ * xHi).trans hx_comb,
            by rw [hy_eq]; dsimp only [yDiag]; ring⟩
        · have hden : 0 < (1 - θ) * (tLo - bLo) := mul_pos h1pos (sub_pos.mpr hbt_pos)
          let s : ℝ := (y - yDiag) / ((1 - θ) * (tLo - bLo))
          have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hupper) hden.le
          have hs1 : s ≤ 1 := by
            rw [div_le_one hden]
            dsimp only [yDiag]
            linarith only [hy_top']
          refine ⟨(1 - s) * (1 - θ), s * (1 - θ), θ,
            mul_nonneg (sub_nonneg.mpr hs1) h1mθ_nn,
            mul_nonneg hs0 h1mθ_nn, hθ_nn, by ring,
            (by ring : (1 - s) * (1 - θ) * xLo + s * (1 - θ) * xLo + θ * xHi =
              (1 - θ) * xLo + θ * xHi).trans hx_comb, ?_⟩
          dsimp only [s, yDiag]
          field_simp [hden.ne']; ring
    rcases hexA with ⟨θ0, θ1, θ2, h0, h1, h2, hsum, hxA, hyA⟩
    have hc := hcertA h0 h1 h2 hsum
    rw [hA0x, hA1x, hA2x, hxA, hA0y, hA1y, hA2y, hyA] at hc
    obtain ⟨_, h4, h34⟩ := S.lam4_ratio_lt_of_triangle_certified hc
    exact ⟨h4.trans_le hwA, h34.trans_le hsA⟩
  · -- Lower-right triangle `TB`
    have hexB : ∃ θ0 θ1 θ2 : ℝ, 0 ≤ θ0 ∧ 0 ≤ θ1 ∧ 0 ≤ θ2 ∧ θ0 + θ1 + θ2 = 1 ∧
        θ0 * xLo + θ1 * xHi + θ2 * xHi = x ∧
        θ0 * bLo + θ1 * bHi + θ2 * tHi = y := by
      rcases eq_or_lt_of_le hθ_nn with hθ0 | hθpos
      · have hθz : θ = 0 := hθ0.symm
        have hy_ge : bLo ≤ y :=
          (by rw [hθz]; ring : bLo = (1 - θ) * bLo + θ * bHi).trans_le hy_bot'
        have hy_le : y ≤ bLo :=
          hlower.trans_eq (by dsimp only [yDiag]; rw [hθz]; ring)
        have hy_eq : y = bLo := le_antisymm hy_le hy_ge
        have hx_eq : xLo = x :=
          (by rw [hθz]; ring : xLo = (1 - θ) * xLo + θ * xHi).trans hx_comb
        exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num,
          by rw [← hx_eq]; ring, by rw [hy_eq]; ring⟩
      · rcases eq_or_lt_of_le hbHi with hbt | hbt_pos
        · have hy_ge : yDiag ≤ y :=
            (by dsimp only [yDiag]; rw [← hbt] : yDiag = (1 - θ) * bLo + θ * bHi).trans_le hy_bot'
          have hy_eq : y = yDiag := le_antisymm hlower hy_ge
          exact ⟨1 - θ, θ, 0, h1mθ_nn, hθ_nn, le_rfl, by ring,
            (by ring : (1 - θ) * xLo + θ * xHi + 0 * xHi = (1 - θ) * xLo + θ * xHi).trans hx_comb,
            by rw [hy_eq]; dsimp only [yDiag]; rw [← hbt]; ring⟩
        · have hden : 0 < θ * (tHi - bHi) := mul_pos hθpos (sub_pos.mpr hbt_pos)
          let s : ℝ := (y - ((1 - θ) * bLo + θ * bHi)) / (θ * (tHi - bHi))
          have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hy_bot') hden.le
          have hs1 : s ≤ 1 := by
            rw [div_le_one hden]
            dsimp only [yDiag] at hlower
            linarith only [hlower]
          refine ⟨1 - θ, (1 - s) * θ, s * θ,
            h1mθ_nn, mul_nonneg (sub_nonneg.mpr hs1) hθ_nn, mul_nonneg hs0 hθ_nn,
            by ring,
            (by ring : (1 - θ) * xLo + (1 - s) * θ * xHi + s * θ * xHi =
              (1 - θ) * xLo + θ * xHi).trans hx_comb, ?_⟩
          dsimp only [s]
          field_simp [hden.ne']; ring
    rcases hexB with ⟨θ0, θ1, θ2, h0, h1, h2, hsum, hxB, hyB⟩
    have hc := hcertB h0 h1 h2 hsum
    rw [hB0x, hB1x, hB2x, hxB, hB0y, hB1y, hB2y, hyB] at hc
    obtain ⟨_, h4, h34⟩ := S.lam4_ratio_lt_of_triangle_certified hc
    exact ⟨h4.trans_le hwB, h34.trans_le hsB⟩

private lemma yang4_lower_s1_123_127
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_lo : (123 / 100 : ℝ) ≤ S.lam2 / S.lam1)
    (hx_hi : S.lam2 / S.lam1 ≤ (127 / 100 : ℝ))
    (hy_hi : S.lam3 / S.lam1 ≤ (((127 / 100 : ℝ) - S.lam2 / S.lam1) / ((127 / 100 : ℝ) - (123 / 100 : ℝ))) * (12 / 5 : ℝ) +
      ((S.lam2 / S.lam1 - (123 / 100 : ℝ)) / ((127 / 100 : ℝ) - (123 / 100 : ℝ))) * (227 / 100 : ℝ)) :
    S.lam4 / S.lam1 < 323 / 100 ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hxy : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 S.lam1_pos.le
  have hy_lin : y ≤ (2559 / 400 : ℝ) + (-13 / 4 : ℝ) * x := by
    have heq : (((127 / 100 : ℝ) - x) / ((127 / 100 : ℝ) - (123 / 100 : ℝ))) * (12 / 5 : ℝ) +
        ((x - (123 / 100 : ℝ)) / ((127 / 100 : ℝ) - (123 / 100 : ℝ))) * (227 / 100 : ℝ) = (2559 / 400 : ℝ) + (-13 / 4 : ℝ) * x := by ring
    linarith [hy_hi, heq]
  have hw_lt : S.lam4 / S.lam1 < 323 / 100 := by
    refine S.yang4_ratio_lt_of_quadratic_pos (by linarith) ?_
    have hident :
        9 * (323 / 100 : ℝ) ^ 2 - 10 * (1 + x + y) * (323 / 100) + 7 * (1 + x ^ 2 + y ^ 2) =
          7 * (x - (127 / 100 : ℝ)) ^ 2 + 7 * (y - (227 / 100 : ℝ)) ^ 2 +
          (0 : ℝ) * (x - (123 / 100 : ℝ)) + (1283 / 100 : ℝ) * ((127 / 100 : ℝ) - x) +
          (0 : ℝ) * (y - x) + (13 / 25 : ℝ) * ((2559 / 400 : ℝ) + (-13 / 4 : ℝ) * x - y) + (16147 / 10000 : ℝ) := by ring
    rw [hident]
    nlinarith [sq_nonneg (x - (127 / 100 : ℝ)), sq_nonneg (y - (227 / 100 : ℝ)), hx_lo, hx_hi, hxy, hy_lin]
  have hsum_lt : S.lam4 / S.lam1 < 167 / 25 - x - y := by
    refine S.yang4_ratio_lt_of_quadratic_pos (by linarith) ?_
    have hident :
        9 * (167 / 25 - x - y) ^ 2 - 10 * (1 + x + y) * (167 / 25 - x - y) + 7 * (1 + x ^ 2 + y ^ 2) =
          26 * ((y - (51519 / 21800 : ℝ)) + (19 / 26) * (x - (175893 / 141700 : ℝ))) ^ 2 +
          (315 / 26) * (x - (175893 / 141700 : ℝ)) ^ 2 +
          (0 : ℝ) * (x - (123 / 100 : ℝ)) + (0 : ℝ) * ((127 / 100 : ℝ) - x) +
          (0 : ℝ) * (y - x) + (247303 / 35425 : ℝ) * ((2559 / 400 : ℝ) + (-13 / 4 : ℝ) * x - y) + (11198851 / 28340000 : ℝ) := by ring
    rw [hident]
    nlinarith [sq_nonneg ((y - (51519 / 21800 : ℝ)) + (19 / 26) * (x - (175893 / 141700 : ℝ))),
      sq_nonneg (x - (175893 / 141700 : ℝ)), hx_lo, hx_hi, hxy, hy_lin]
  refine ⟨hw_lt, ?_⟩
  have hdiv : (S.lam2 + S.lam3 + S.lam4) / S.lam1 = x + y + S.lam4 / S.lam1 := by
    dsimp only [x, y]; ring
  linarith

private lemma yang4_lower_s2_127_140
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_lo : (127 / 100 : ℝ) ≤ S.lam2 / S.lam1)
    (hx_hi : S.lam2 / S.lam1 ≤ (7 / 5 : ℝ))
    (hy_hi : S.lam3 / S.lam1 ≤ (((7 / 5 : ℝ) - S.lam2 / S.lam1) / ((7 / 5 : ℝ) - (127 / 100 : ℝ))) * (227 / 100 : ℝ) +
      ((S.lam2 / S.lam1 - (127 / 100 : ℝ)) / ((7 / 5 : ℝ) - (127 / 100 : ℝ))) * (103 / 50 : ℝ)) :
    S.lam4 / S.lam1 < 323 / 100 ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hxy : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 S.lam1_pos.le
  have hy_lin : y ≤ (2809 / 650 : ℝ) + (-21 / 13 : ℝ) * x := by
    have heq : (((7 / 5 : ℝ) - x) / ((7 / 5 : ℝ) - (127 / 100 : ℝ))) * (227 / 100 : ℝ) +
        ((x - (127 / 100 : ℝ)) / ((7 / 5 : ℝ) - (127 / 100 : ℝ))) * (103 / 50 : ℝ) = (2809 / 650 : ℝ) + (-21 / 13 : ℝ) * x := by ring
    linarith [hy_hi, heq]
  have hw_lt : S.lam4 / S.lam1 < 323 / 100 := by
    refine S.yang4_ratio_lt_of_quadratic_pos (by linarith) ?_
    have hident :
        9 * (323 / 100 : ℝ) ^ 2 - 10 * (1 + x + y) * (323 / 100) + 7 * (1 + x ^ 2 + y ^ 2) =
          7 * (x - (7 / 5 : ℝ)) ^ 2 + 7 * (y - (103 / 50 : ℝ)) ^ 2 +
          (0 : ℝ) * (x - (127 / 100 : ℝ)) + (2311 / 325 : ℝ) * ((7 / 5 : ℝ) - x) +
          (0 : ℝ) * (y - x) + (173 / 50 : ℝ) * ((2809 / 650 : ℝ) + (-21 / 13 : ℝ) * x - y) + (2633 / 10000 : ℝ) := by ring
    rw [hident]
    nlinarith [sq_nonneg (x - (7 / 5 : ℝ)), sq_nonneg (y - (103 / 50 : ℝ)), hx_lo, hx_hi, hxy, hy_lin]
  have hsum_lt : S.lam4 / S.lam1 < 167 / 25 - x - y := by
    refine S.yang4_ratio_lt_of_quadratic_pos (by linarith) ?_
    have hident :
        9 * (167 / 25 - x - y) ^ 2 - 10 * (1 + x + y) * (167 / 25 - x - y) + 7 * (1 + x ^ 2 + y ^ 2) =
          26 * ((y - (572219 / 274300 : ℝ)) + (19 / 26) * (x - (29199 / 21100 : ℝ))) ^ 2 +
          (315 / 26) * (x - (29199 / 21100 : ℝ)) ^ 2 +
          (0 : ℝ) * (x - (127 / 100 : ℝ)) + (0 : ℝ) * ((7 / 5 : ℝ) - x) +
          (0 : ℝ) * (y - x) + (168553 / 10550 : ℝ) * ((2809 / 650 : ℝ) + (-21 / 13 : ℝ) * x - y) + (1650211 / 13715000 : ℝ) := by ring
    rw [hident]
    nlinarith [sq_nonneg ((y - (572219 / 274300 : ℝ)) + (19 / 26) * (x - (29199 / 21100 : ℝ))),
      sq_nonneg (x - (29199 / 21100 : ℝ)), hx_lo, hx_hi, hxy, hy_lin]
  refine ⟨hw_lt, ?_⟩
  have hdiv : (S.lam2 + S.lam3 + S.lam4) / S.lam1 = x + y + S.lam4 / S.lam1 := by
    dsimp only [x, y]; ring
  linarith

private lemma yang4_lower_s3_140_148
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_lo : (7 / 5 : ℝ) ≤ S.lam2 / S.lam1)
    (_hx_hi : S.lam2 / S.lam1 ≤ (37 / 25 : ℝ))
    (hy_hi : S.lam3 / S.lam1 ≤ (((37 / 25 : ℝ) - S.lam2 / S.lam1) / ((37 / 25 : ℝ) - (7 / 5 : ℝ))) * (103 / 50 : ℝ) +
      ((S.lam2 / S.lam1 - (7 / 5 : ℝ)) / ((37 / 25 : ℝ) - (7 / 5 : ℝ))) * (47 / 25 : ℝ)) :
    S.lam4 / S.lam1 < 323 / 100 ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hxy : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 S.lam1_pos.le
  have hy_lin : y ≤ (521 / 100 : ℝ) + (-9 / 4 : ℝ) * x := by
    have heq : (((37 / 25 : ℝ) - x) / ((37 / 25 : ℝ) - (7 / 5 : ℝ))) * (103 / 50 : ℝ) +
        ((x - (7 / 5 : ℝ)) / ((37 / 25 : ℝ) - (7 / 5 : ℝ))) * (47 / 25 : ℝ) = (521 / 100 : ℝ) + (-9 / 4 : ℝ) * x := by ring
    linarith [hy_hi, heq]
  have hw_lt : S.lam4 / S.lam1 < 323 / 100 := by
    refine S.yang4_ratio_lt_of_quadratic_pos (by linarith) ?_
    have hident :
        9 * (323 / 100 : ℝ) ^ 2 - 10 * (1 + x + y) * (323 / 100) + 7 * (1 + x ^ 2 + y ^ 2) =
          7 * (x - (24748 / 16975 : ℝ)) ^ 2 + 7 * (y - (131027 / 67900 : ℝ)) ^ 2 +
          (0 : ℝ) * (x - (7 / 5 : ℝ)) + (0 : ℝ) * ((37 / 25 : ℝ) - x) +
          (0 : ℝ) * (y - x) + (12814 / 2425 : ℝ) * ((521 / 100 : ℝ) + (-9 / 4 : ℝ) * x - y) + (410759 / 3395000 : ℝ) := by ring
    rw [hident]
    nlinarith [sq_nonneg (x - (24748 / 16975 : ℝ)), sq_nonneg (y - (131027 / 67900 : ℝ)), hx_lo, _hx_hi, hxy, hy_lin]
  have hsum_lt : S.lam4 / S.lam1 < 167 / 25 - x - y := by
    refine S.yang4_ratio_lt_of_quadratic_pos (by linarith) ?_
    have hident :
        9 * (167 / 25 - x - y) ^ 2 - 10 * (1 + x + y) * (167 / 25 - x - y) + 7 * (1 + x ^ 2 + y ^ 2) =
          26 * ((y - (103 / 50 : ℝ)) + (19 / 26) * (x - (7 / 5 : ℝ))) ^ 2 +
          (315 / 26) * (x - (7 / 5 : ℝ)) ^ 2 +
          (583 / 50 : ℝ) * (x - (7 / 5 : ℝ)) + (0 : ℝ) * ((37 / 25 : ℝ) - x) +
          (0 : ℝ) * (y - x) + (418 / 25 : ℝ) * ((521 / 100 : ℝ) + (-9 / 4 : ℝ) * x - y) + (161 / 1250 : ℝ) := by ring
    rw [hident]
    nlinarith [sq_nonneg ((y - (103 / 50 : ℝ)) + (19 / 26) * (x - (7 / 5 : ℝ))),
      sq_nonneg (x - (7 / 5 : ℝ)), hx_lo, _hx_hi, hxy, hy_lin]
  refine ⟨hw_lt, ?_⟩
  have hdiv : (S.lam2 + S.lam3 + S.lam4) / S.lam1 = x + y + S.lam4 / S.lam1 := by
    dsimp only [x, y]; ring
  linarith

private lemma yang4_lower_s4_148_156
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_lo : (37 / 25 : ℝ) ≤ S.lam2 / S.lam1)
    (_hx_hi : S.lam2 / S.lam1 ≤ (39 / 25 : ℝ))
    (hy_hi : S.lam3 / S.lam1 ≤ (((39 / 25 : ℝ) - S.lam2 / S.lam1) / ((39 / 25 : ℝ) - (37 / 25 : ℝ))) * (47 / 25 : ℝ) +
      ((S.lam2 / S.lam1 - (37 / 25 : ℝ)) / ((39 / 25 : ℝ) - (37 / 25 : ℝ))) * (44 / 25 : ℝ)) :
    S.lam4 / S.lam1 < 323 / 100 ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hxy : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 S.lam1_pos.le
  have hy_lin : y ≤ (41 / 10 : ℝ) + (-3 / 2 : ℝ) * x := by
    have heq : (((39 / 25 : ℝ) - x) / ((39 / 25 : ℝ) - (37 / 25 : ℝ))) * (47 / 25 : ℝ) +
        ((x - (37 / 25 : ℝ)) / ((39 / 25 : ℝ) - (37 / 25 : ℝ))) * (44 / 25 : ℝ) = (41 / 10 : ℝ) + (-3 / 2 : ℝ) * x := by ring
    linarith [hy_hi, heq]
  have hw_lt : S.lam4 / S.lam1 < 323 / 100 := by
    refine S.yang4_ratio_lt_of_quadratic_pos (by linarith) ?_
    have hident :
        9 * (323 / 100 : ℝ) ^ 2 - 10 * (1 + x + y) * (323 / 100) + 7 * (1 + x ^ 2 + y ^ 2) =
          7 * (x - (1399 / 910 : ℝ)) ^ 2 + 7 * (y - (653 / 364 : ℝ)) ^ 2 +
          (0 : ℝ) * (x - (37 / 25 : ℝ)) + (0 : ℝ) * ((39 / 25 : ℝ) - x) +
          (0 : ℝ) * (y - x) + (467 / 65 : ℝ) * ((41 / 10 : ℝ) + (-3 / 2 : ℝ) * x - y) + (30413 / 455000 : ℝ) := by ring
    rw [hident]
    nlinarith [sq_nonneg (x - (1399 / 910 : ℝ)), sq_nonneg (y - (653 / 364 : ℝ)), hx_lo, _hx_hi, hxy, hy_lin]
  have hsum_lt : S.lam4 / S.lam1 < 167 / 25 - x - y := by
    refine S.yang4_ratio_lt_of_quadratic_pos (by linarith) ?_
    have hident :
        9 * (167 / 25 - x - y) ^ 2 - 10 * (1 + x + y) * (167 / 25 - x - y) + 7 * (1 + x ^ 2 + y ^ 2) =
          26 * ((y - (47 / 25 : ℝ)) + (19 / 26) * (x - (37 / 25 : ℝ))) ^ 2 +
          (315 / 26) * (x - (37 / 25 : ℝ)) ^ 2 +
          (148 / 25 : ℝ) * (x - (37 / 25 : ℝ)) + (0 : ℝ) * ((39 / 25 : ℝ) - x) +
          (0 : ℝ) * (y - x) + (576 / 25 : ℝ) * ((41 / 10 : ℝ) + (-3 / 2 : ℝ) * x - y) + (952 / 625 : ℝ) := by ring
    rw [hident]
    nlinarith [sq_nonneg ((y - (47 / 25 : ℝ)) + (19 / 26) * (x - (37 / 25 : ℝ))),
      sq_nonneg (x - (37 / 25 : ℝ)), hx_lo, _hx_hi, hxy, hy_lin]
  refine ⟨hw_lt, ?_⟩
  have hdiv : (S.lam2 + S.lam3 + S.lam4) / S.lam1 = x + y + S.lam4 / S.lam1 := by
    dsimp only [x, y]; ring
  linarith

private lemma yang4_lower_s5_156_164
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_lo : (39 / 25 : ℝ) ≤ S.lam2 / S.lam1)
    (_hx_hi : S.lam2 / S.lam1 ≤ (41 / 25 : ℝ))
    (hy_hi : S.lam3 / S.lam1 ≤ (((41 / 25 : ℝ) - S.lam2 / S.lam1) / ((41 / 25 : ℝ) - (39 / 25 : ℝ))) * (44 / 25 : ℝ) +
      ((S.lam2 / S.lam1 - (39 / 25 : ℝ)) / ((41 / 25 : ℝ) - (39 / 25 : ℝ))) * (83 / 50 : ℝ)) :
    S.lam4 / S.lam1 < 323 / 100 ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hxy : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 S.lam1_pos.le
  have hy_lin : y ≤ (371 / 100 : ℝ) + (-5 / 4 : ℝ) * x := by
    have heq : (((41 / 25 : ℝ) - x) / ((41 / 25 : ℝ) - (39 / 25 : ℝ))) * (44 / 25 : ℝ) +
        ((x - (39 / 25 : ℝ)) / ((41 / 25 : ℝ) - (39 / 25 : ℝ))) * (83 / 50 : ℝ) = (371 / 100 : ℝ) + (-5 / 4 : ℝ) * x := by ring
    linarith [hy_hi, heq]
  have hw_lt : S.lam4 / S.lam1 < 323 / 100 := by
    refine S.yang4_ratio_lt_of_quadratic_pos (by linarith) ?_
    have hident :
        9 * (323 / 100 : ℝ) ^ 2 - 10 * (1 + x + y) * (323 / 100) + 7 * (1 + x ^ 2 + y ^ 2) =
          7 * (x - (2274 / 1435 : ℝ)) ^ 2 + 7 * (y - (49627 / 28700 : ℝ)) ^ 2 +
          (0 : ℝ) * (x - (39 / 25 : ℝ)) + (0 : ℝ) * ((41 / 25 : ℝ) - x) +
          (0 : ℝ) * (y - x) + (8294 / 1025 : ℝ) * ((371 / 100 : ℝ) + (-5 / 4 : ℝ) * x - y) + (96983 / 1435000 : ℝ) := by ring
    rw [hident]
    nlinarith [sq_nonneg (x - (2274 / 1435 : ℝ)), sq_nonneg (y - (49627 / 28700 : ℝ)), hx_lo, _hx_hi, hxy, hy_lin]
  have hsum_lt : S.lam4 / S.lam1 < 167 / 25 - x - y := by
    refine S.yang4_ratio_lt_of_quadratic_pos (by linarith) ?_
    have hident :
        9 * (167 / 25 - x - y) ^ 2 - 10 * (1 + x + y) * (167 / 25 - x - y) + 7 * (1 + x ^ 2 + y ^ 2) =
          26 * ((y - (44 / 25 : ℝ)) + (19 / 26) * (x - (39 / 25 : ℝ))) ^ 2 +
          (315 / 26) * (x - (39 / 25 : ℝ)) ^ 2 +
          (94 / 25 : ℝ) * (x - (39 / 25 : ℝ)) + (0 : ℝ) * ((41 / 25 : ℝ) - x) +
          (0 : ℝ) * (y - x) + (656 / 25 : ℝ) * ((371 / 100 : ℝ) + (-5 / 4 : ℝ) * x - y) + (1358 / 625 : ℝ) := by ring
    rw [hident]
    nlinarith [sq_nonneg ((y - (44 / 25 : ℝ)) + (19 / 26) * (x - (39 / 25 : ℝ))),
      sq_nonneg (x - (39 / 25 : ℝ)), hx_lo, _hx_hi, hxy, hy_lin]
  refine ⟨hw_lt, ?_⟩
  have hdiv : (S.lam2 + S.lam3 + S.lam4) / S.lam1 = x + y + S.lam4 / S.lam1 := by
    dsimp only [x, y]; ring
  linarith

private lemma strip_bounds_s1_123_127
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_lo : (123 / 100 : ℝ) ≤ S.lam2 / S.lam1)
    (hx_hi : S.lam2 / S.lam1 ≤ (127 / 100 : ℝ)) :
    S.lam4 / S.lam1 < 323 / 100 ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hxy : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 S.lam1_pos.le
  have hy_top : y ≤ (((127 / 100 : ℝ) - x) / ((127 / 100 : ℝ) - (123 / 100 : ℝ))) * (511 / 200 : ℝ) +
      ((x - (123 / 100 : ℝ)) / ((127 / 100 : ℝ) - (123 / 100 : ℝ))) * (507 / 200 : ℝ) := by
    have h1d := S.toDirichletFirst3Spectrum3D.lam3_ratio_lt_of_transverse_certified (onsetB3D_excludes_all_cells
      (by simp [onsetB3DSpec, cast_mkRat_real3]; linarith)
      (by simp [onsetB3DSpec, cast_mkRat_real3]; linarith))
    have heq : onsetB3DSpec.evalCurve x = (((127 / 100 : ℝ) - x) / ((127 / 100 : ℝ) - (123 / 100 : ℝ))) * (511 / 200 : ℝ) +
        ((x - (123 / 100 : ℝ)) / ((127 / 100 : ℝ) - (123 / 100 : ℝ))) * (507 / 200 : ℝ) := by
      unfold IntervalSpec.evalCurve
      simp only [onsetB3DSpec, cast_mkRat_real3]
      ring
    linarith [h1d, heq]
  rcases le_total y ((((127 / 100 : ℝ) - x) / ((127 / 100 : ℝ) - (123 / 100 : ℝ))) * (12 / 5 : ℝ) + ((x - (123 / 100 : ℝ)) / ((127 / 100 : ℝ) - (123 / 100 : ℝ))) * (227 / 100 : ℝ)) with hy0 | hy0
  · exact yang4_lower_s1_123_127 S hx_lo hx_hi hy0
  exact trapezoid_bounds_of_triangles S (@s1_123_127_0A_certified) (@s1_123_127_0B_certified)
    (by simp [s1_123_127_0ASpec, s1_123_127_0BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy0 hy_top

private lemma strip_bounds_s2_127_140
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_lo : (127 / 100 : ℝ) ≤ S.lam2 / S.lam1)
    (hx_hi : S.lam2 / S.lam1 ≤ (7 / 5 : ℝ)) :
    S.lam4 / S.lam1 < 323 / 100 ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hxy : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 S.lam1_pos.le
  have hy_top : y ≤ (((7 / 5 : ℝ) - x) / ((7 / 5 : ℝ) - (127 / 100 : ℝ))) * (507 / 200 : ℝ) +
      ((x - (127 / 100 : ℝ)) / ((7 / 5 : ℝ) - (127 / 100 : ℝ))) * (62 / 25 : ℝ) := by
    have h1d := S.toDirichletFirst3Spectrum3D.lam3_ratio_lt_of_transverse_certified (lowerMid3D_excludes_all_cells
      (by simp [lowerMid3DSpec, cast_mkRat_real3]; linarith)
      (by simp [lowerMid3DSpec, cast_mkRat_real3]; linarith))
    have heq : lowerMid3DSpec.evalCurve x = (((7 / 5 : ℝ) - x) / ((7 / 5 : ℝ) - (127 / 100 : ℝ))) * (507 / 200 : ℝ) +
        ((x - (127 / 100 : ℝ)) / ((7 / 5 : ℝ) - (127 / 100 : ℝ))) * (62 / 25 : ℝ) := by
      unfold IntervalSpec.evalCurve
      simp only [lowerMid3DSpec, cast_mkRat_real3]
      ring
    linarith [h1d, heq]
  rcases le_total y ((((7 / 5 : ℝ) - x) / ((7 / 5 : ℝ) - (127 / 100 : ℝ))) * (227 / 100 : ℝ) + ((x - (127 / 100 : ℝ)) / ((7 / 5 : ℝ) - (127 / 100 : ℝ))) * (103 / 50 : ℝ)) with hy0 | hy0
  · exact yang4_lower_s2_127_140 S hx_lo hx_hi hy0
  rcases le_total y ((((7 / 5 : ℝ) - x) / ((7 / 5 : ℝ) - (127 / 100 : ℝ))) * (12 / 5 : ℝ) + ((x - (127 / 100 : ℝ)) / ((7 / 5 : ℝ) - (127 / 100 : ℝ))) * (227 / 100 : ℝ)) with hy1 | hy1
  · exact trapezoid_bounds_of_triangles S (@s2_127_140_0A_certified) (@s2_127_140_0B_certified)
      (by simp [s2_127_140_0ASpec, s2_127_140_0BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy0 hy1
  exact trapezoid_bounds_of_triangles S (@s2_127_140_1A_certified) (@s2_127_140_1B_certified)
    (by simp [s2_127_140_1ASpec, s2_127_140_1BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy1 hy_top

private lemma strip_bounds_s3_140_148
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_lo : (7 / 5 : ℝ) ≤ S.lam2 / S.lam1)
    (hx_hi : S.lam2 / S.lam1 ≤ (37 / 25 : ℝ)) :
    S.lam4 / S.lam1 < 323 / 100 ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hxy : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 S.lam1_pos.le
  have hy_top : y ≤ (((37 / 25 : ℝ) - x) / ((37 / 25 : ℝ) - (7 / 5 : ℝ))) * (62 / 25 : ℝ) +
      ((x - (7 / 5 : ℝ)) / ((37 / 25 : ℝ) - (7 / 5 : ℝ))) * (489 / 200 : ℝ) := by
    have h1d := S.toDirichletFirst3Spectrum3D.lam3_ratio_lt_of_transverse_certified (mid3D_excludes_all_cells
      (by simp [mid3DSpec, cast_mkRat_real3]; linarith)
      (by simp [mid3DSpec, cast_mkRat_real3]; linarith))
    have heq : mid3DSpec.evalCurve x = (((37 / 25 : ℝ) - x) / ((37 / 25 : ℝ) - (7 / 5 : ℝ))) * (62 / 25 : ℝ) +
        ((x - (7 / 5 : ℝ)) / ((37 / 25 : ℝ) - (7 / 5 : ℝ))) * (489 / 200 : ℝ) := by
      unfold IntervalSpec.evalCurve
      simp only [mid3DSpec, cast_mkRat_real3]
      ring
    linarith [h1d, heq]
  rcases le_total y ((((37 / 25 : ℝ) - x) / ((37 / 25 : ℝ) - (7 / 5 : ℝ))) * (103 / 50 : ℝ) + ((x - (7 / 5 : ℝ)) / ((37 / 25 : ℝ) - (7 / 5 : ℝ))) * (47 / 25 : ℝ)) with hy0 | hy0
  · exact yang4_lower_s3_140_148 S hx_lo hx_hi hy0
  rcases le_total y ((((37 / 25 : ℝ) - x) / ((37 / 25 : ℝ) - (7 / 5 : ℝ))) * (227 / 100 : ℝ) + ((x - (7 / 5 : ℝ)) / ((37 / 25 : ℝ) - (7 / 5 : ℝ))) * (54 / 25 : ℝ)) with hy1 | hy1
  · exact trapezoid_bounds_of_triangles S (@s3_140_148_0A_certified) (@s3_140_148_0B_certified)
      (by simp [s3_140_148_0ASpec, s3_140_148_0BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy0 hy1
  exact trapezoid_bounds_of_triangles S (@s3_140_148_1A_certified) (@s3_140_148_1B_certified)
    (by simp [s3_140_148_1ASpec, s3_140_148_1BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy1 hy_top

private lemma strip_bounds_s4_148_156
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_lo : (37 / 25 : ℝ) ≤ S.lam2 / S.lam1)
    (hx_hi : S.lam2 / S.lam1 ≤ (39 / 25 : ℝ)) :
    S.lam4 / S.lam1 < 323 / 100 ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hxy : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 S.lam1_pos.le
  have hy_top : y ≤ (((39 / 25 : ℝ) - x) / ((39 / 25 : ℝ) - (37 / 25 : ℝ))) * (489 / 200 : ℝ) +
      ((x - (37 / 25 : ℝ)) / ((39 / 25 : ℝ) - (37 / 25 : ℝ))) * (241 / 100 : ℝ) := by
    have h1d := S.toDirichletFirst3Spectrum3D.lam3_ratio_lt_of_transverse_certified (mid3D_excludes_all_cells
      (by simp [mid3DSpec, cast_mkRat_real3]; linarith)
      (by simp [mid3DSpec, cast_mkRat_real3]; linarith))
    have heq : mid3DSpec.evalCurve x = (((39 / 25 : ℝ) - x) / ((39 / 25 : ℝ) - (37 / 25 : ℝ))) * (489 / 200 : ℝ) +
        ((x - (37 / 25 : ℝ)) / ((39 / 25 : ℝ) - (37 / 25 : ℝ))) * (241 / 100 : ℝ) := by
      unfold IntervalSpec.evalCurve
      simp only [mid3DSpec, cast_mkRat_real3]
      ring
    linarith [h1d, heq]
  rcases le_total y ((((39 / 25 : ℝ) - x) / ((39 / 25 : ℝ) - (37 / 25 : ℝ))) * (47 / 25 : ℝ) + ((x - (37 / 25 : ℝ)) / ((39 / 25 : ℝ) - (37 / 25 : ℝ))) * (44 / 25 : ℝ)) with hy0 | hy0
  · exact yang4_lower_s4_148_156 S hx_lo hx_hi hy0
  rcases le_total y ((((39 / 25 : ℝ) - x) / ((39 / 25 : ℝ) - (37 / 25 : ℝ))) * (197 / 100 : ℝ) + ((x - (37 / 25 : ℝ)) / ((39 / 25 : ℝ) - (37 / 25 : ℝ))) * (189 / 100 : ℝ)) with hy1 | hy1
  · exact trapezoid_bounds_of_triangles S (@s4_148_156_0A_certified) (@s4_148_156_0B_certified)
      (by simp [s4_148_156_0ASpec, s4_148_156_0BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy0 hy1
  rcases le_total y ((((39 / 25 : ℝ) - x) / ((39 / 25 : ℝ) - (37 / 25 : ℝ))) * (221 / 100 : ℝ) + ((x - (37 / 25 : ℝ)) / ((39 / 25 : ℝ) - (37 / 25 : ℝ))) * (43 / 20 : ℝ)) with hy2 | hy2
  · exact trapezoid_bounds_of_triangles S (@s4_148_156_1A_certified) (@s4_148_156_1B_certified)
      (by simp [s4_148_156_1ASpec, s4_148_156_1BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy1 hy2
  exact trapezoid_bounds_of_triangles S (@s4_148_156_2A_certified) (@s4_148_156_2B_certified)
    (by simp [s4_148_156_2ASpec, s4_148_156_2BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy2 hy_top

private lemma strip_bounds_s5_156_164
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_lo : (39 / 25 : ℝ) ≤ S.lam2 / S.lam1)
    (hx_hi : S.lam2 / S.lam1 ≤ (41 / 25 : ℝ)) :
    S.lam4 / S.lam1 < 323 / 100 ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hxy : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 S.lam1_pos.le
  have hy_top : y ≤ (((41 / 25 : ℝ) - x) / ((41 / 25 : ℝ) - (39 / 25 : ℝ))) * (241 / 100 : ℝ) +
      ((x - (39 / 25 : ℝ)) / ((41 / 25 : ℝ) - (39 / 25 : ℝ))) * (949 / 400 : ℝ) := by
    have h1d := S.toDirichletFirst3Spectrum3D.lam3_ratio_lt_of_transverse_certified (upperMid3D_excludes_all_cells
      (by simp [upperMid3DSpec, cast_mkRat_real3]; linarith)
      (by simp [upperMid3DSpec, cast_mkRat_real3]; linarith))
    have heq : upperMid3DSpec.evalCurve x = (((41 / 25 : ℝ) - x) / ((41 / 25 : ℝ) - (39 / 25 : ℝ))) * (241 / 100 : ℝ) +
        ((x - (39 / 25 : ℝ)) / ((41 / 25 : ℝ) - (39 / 25 : ℝ))) * (949 / 400 : ℝ) := by
      unfold IntervalSpec.evalCurve
      simp only [upperMid3DSpec, cast_mkRat_real3]
      ring
    linarith [h1d, heq]
  rcases le_total y ((((41 / 25 : ℝ) - x) / ((41 / 25 : ℝ) - (39 / 25 : ℝ))) * (44 / 25 : ℝ) + ((x - (39 / 25 : ℝ)) / ((41 / 25 : ℝ) - (39 / 25 : ℝ))) * (83 / 50 : ℝ)) with hy0 | hy0
  · exact yang4_lower_s5_156_164 S hx_lo hx_hi hy0
  rcases le_total y ((((41 / 25 : ℝ) - x) / ((41 / 25 : ℝ) - (39 / 25 : ℝ))) * (189 / 100 : ℝ) + ((x - (39 / 25 : ℝ)) / ((41 / 25 : ℝ) - (39 / 25 : ℝ))) * (181 / 100 : ℝ)) with hy1 | hy1
  · exact trapezoid_bounds_of_triangles S (@s5_156_164_0A_certified) (@s5_156_164_0B_certified)
      (by simp [s5_156_164_0ASpec, s5_156_164_0BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy0 hy1
  rcases le_total y ((((41 / 25 : ℝ) - x) / ((41 / 25 : ℝ) - (39 / 25 : ℝ))) * (43 / 20 : ℝ) + ((x - (39 / 25 : ℝ)) / ((41 / 25 : ℝ) - (39 / 25 : ℝ))) * (209 / 100 : ℝ)) with hy2 | hy2
  · exact trapezoid_bounds_of_triangles S (@s5_156_164_1A_certified) (@s5_156_164_1B_certified)
      (by simp [s5_156_164_1ASpec, s5_156_164_1BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy1 hy2
  exact trapezoid_bounds_of_triangles S (@s5_156_164_2A_certified) (@s5_156_164_2B_certified)
    (by simp [s5_156_164_2ASpec, s5_156_164_2BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy2 hy_top

private lemma strip_bounds_s6a_164_168
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_lo : (41 / 25 : ℝ) ≤ S.lam2 / S.lam1)
    (hx_hi : S.lam2 / S.lam1 ≤ (42 / 25 : ℝ)) :
    S.lam4 / S.lam1 < 323 / 100 ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hxy : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 S.lam1_pos.le
  have hy_top : y ≤ (((42 / 25 : ℝ) - x) / ((42 / 25 : ℝ) - (41 / 25 : ℝ))) * (949 / 400 : ℝ) +
      ((x - (41 / 25 : ℝ)) / ((42 / 25 : ℝ) - (41 / 25 : ℝ))) * (1883 / 800 : ℝ) := by
    have h1d := S.toDirichletFirst3Spectrum3D.lam3_ratio_lt_of_transverse_certified (upperMid3D_excludes_all_cells
      (by simp [upperMid3DSpec, cast_mkRat_real3]; linarith)
      (by simp [upperMid3DSpec, cast_mkRat_real3]; linarith))
    have heq : upperMid3DSpec.evalCurve x = (((42 / 25 : ℝ) - x) / ((42 / 25 : ℝ) - (41 / 25 : ℝ))) * (949 / 400 : ℝ) +
        ((x - (41 / 25 : ℝ)) / ((42 / 25 : ℝ) - (41 / 25 : ℝ))) * (1883 / 800 : ℝ) := by
      unfold IntervalSpec.evalCurve
      simp only [upperMid3DSpec, cast_mkRat_real3]
      ring
    linarith [h1d, heq]
  have hy0 : (((42 / 25 : ℝ) - x) / ((42 / 25 : ℝ) - (41 / 25 : ℝ))) * (41 / 25 : ℝ) + ((x - (41 / 25 : ℝ)) / ((42 / 25 : ℝ) - (41 / 25 : ℝ))) * (42 / 25 : ℝ) ≤ y := by
    have heq : (((42 / 25 : ℝ) - x) / ((42 / 25 : ℝ) - (41 / 25 : ℝ))) * (41 / 25 : ℝ) + ((x - (41 / 25 : ℝ)) / ((42 / 25 : ℝ) - (41 / 25 : ℝ))) * (42 / 25 : ℝ) = x := by ring
    linarith [hxy, heq]
  rcases le_total y ((((42 / 25 : ℝ) - x) / ((42 / 25 : ℝ) - (41 / 25 : ℝ))) * (181 / 100 : ℝ) + ((x - (41 / 25 : ℝ)) / ((42 / 25 : ℝ) - (41 / 25 : ℝ))) * (177 / 100 : ℝ)) with hy1 | hy1
  · exact trapezoid_bounds_of_triangles S (@s6a_164_168_0A_certified) (@s6a_164_168_0B_certified)
      (by simp [s6a_164_168_0ASpec, s6a_164_168_0BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy0 hy1
  rcases le_total y ((((42 / 25 : ℝ) - x) / ((42 / 25 : ℝ) - (41 / 25 : ℝ))) * (209 / 100 : ℝ) + ((x - (41 / 25 : ℝ)) / ((42 / 25 : ℝ) - (41 / 25 : ℝ))) * (103 / 50 : ℝ)) with hy2 | hy2
  · exact trapezoid_bounds_of_triangles S (@s6a_164_168_1A_certified) (@s6a_164_168_1B_certified)
      (by simp [s6a_164_168_1ASpec, s6a_164_168_1BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy1 hy2
  exact trapezoid_bounds_of_triangles S (@s6a_164_168_2A_certified) (@s6a_164_168_2B_certified)
    (by simp [s6a_164_168_2ASpec, s6a_164_168_2BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy2 hy_top

private lemma strip_bounds_s6b_168_172
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_lo : (42 / 25 : ℝ) ≤ S.lam2 / S.lam1)
    (hx_hi : S.lam2 / S.lam1 ≤ (43 / 25 : ℝ)) :
    S.lam4 / S.lam1 < 323 / 100 ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hxy : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 S.lam1_pos.le
  have hy_top : y ≤ (((43 / 25 : ℝ) - x) / ((43 / 25 : ℝ) - (42 / 25 : ℝ))) * (1883 / 800 : ℝ) +
      ((x - (42 / 25 : ℝ)) / ((43 / 25 : ℝ) - (42 / 25 : ℝ))) * (467 / 200 : ℝ) := by
    have h1d := S.toDirichletFirst3Spectrum3D.lam3_ratio_lt_of_transverse_certified (upperMid3D_excludes_all_cells
      (by simp [upperMid3DSpec, cast_mkRat_real3]; linarith)
      (by simp [upperMid3DSpec, cast_mkRat_real3]; linarith))
    have heq : upperMid3DSpec.evalCurve x = (((43 / 25 : ℝ) - x) / ((43 / 25 : ℝ) - (42 / 25 : ℝ))) * (1883 / 800 : ℝ) +
        ((x - (42 / 25 : ℝ)) / ((43 / 25 : ℝ) - (42 / 25 : ℝ))) * (467 / 200 : ℝ) := by
      unfold IntervalSpec.evalCurve
      simp only [upperMid3DSpec, cast_mkRat_real3]
      ring
    linarith [h1d, heq]
  have hy0 : (((43 / 25 : ℝ) - x) / ((43 / 25 : ℝ) - (42 / 25 : ℝ))) * (42 / 25 : ℝ) + ((x - (42 / 25 : ℝ)) / ((43 / 25 : ℝ) - (42 / 25 : ℝ))) * (43 / 25 : ℝ) ≤ y := by
    have heq : (((43 / 25 : ℝ) - x) / ((43 / 25 : ℝ) - (42 / 25 : ℝ))) * (42 / 25 : ℝ) + ((x - (42 / 25 : ℝ)) / ((43 / 25 : ℝ) - (42 / 25 : ℝ))) * (43 / 25 : ℝ) = x := by ring
    linarith [hxy, heq]
  rcases le_total y ((((43 / 25 : ℝ) - x) / ((43 / 25 : ℝ) - (42 / 25 : ℝ))) * (177 / 100 : ℝ) + ((x - (42 / 25 : ℝ)) / ((43 / 25 : ℝ) - (42 / 25 : ℝ))) * (173 / 100 : ℝ)) with hy1 | hy1
  · exact trapezoid_bounds_of_triangles S (@s6b_168_172_0A_certified) (@s6b_168_172_0B_certified)
      (by simp [s6b_168_172_0ASpec, s6b_168_172_0BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy0 hy1
  rcases le_total y ((((43 / 25 : ℝ) - x) / ((43 / 25 : ℝ) - (42 / 25 : ℝ))) * (103 / 50 : ℝ) + ((x - (42 / 25 : ℝ)) / ((43 / 25 : ℝ) - (42 / 25 : ℝ))) * (203 / 100 : ℝ)) with hy2 | hy2
  · exact trapezoid_bounds_of_triangles S (@s6b_168_172_1A_certified) (@s6b_168_172_1B_certified)
      (by simp [s6b_168_172_1ASpec, s6b_168_172_1BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy1 hy2
  exact trapezoid_bounds_of_triangles S (@s6b_168_172_2A_certified) (@s6b_168_172_2B_certified)
    (by simp [s6b_168_172_2ASpec, s6b_168_172_2BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy2 hy_top

private lemma strip_bounds_s7_172_190
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_lo : (43 / 25 : ℝ) ≤ S.lam2 / S.lam1)
    (hx_hi : S.lam2 / S.lam1 ≤ (19 / 10 : ℝ)) :
    S.lam4 / S.lam1 < 323 / 100 ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hxy : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 S.lam1_pos.le
  have hy_top : y ≤ (((19 / 10 : ℝ) - x) / ((19 / 10 : ℝ) - (43 / 25 : ℝ))) * (467 / 200 : ℝ) +
      ((x - (43 / 25 : ℝ)) / ((19 / 10 : ℝ) - (43 / 25 : ℝ))) * (9 / 4 : ℝ) := by
    have h1d := S.toDirichletFirst3Spectrum3D.lam3_ratio_lt_of_transverse_certified (preBall3D_excludes_all_cells
      (by simp [preBall3DSpec, cast_mkRat_real3]; linarith)
      (by simp [preBall3DSpec, cast_mkRat_real3]; linarith))
    have heq : preBall3DSpec.evalCurve x = (((19 / 10 : ℝ) - x) / ((19 / 10 : ℝ) - (43 / 25 : ℝ))) * (467 / 200 : ℝ) +
        ((x - (43 / 25 : ℝ)) / ((19 / 10 : ℝ) - (43 / 25 : ℝ))) * (9 / 4 : ℝ) := by
      unfold IntervalSpec.evalCurve
      simp only [preBall3DSpec, cast_mkRat_real3]
      ring
    linarith [h1d, heq]
  have hy0 : (((19 / 10 : ℝ) - x) / ((19 / 10 : ℝ) - (43 / 25 : ℝ))) * (43 / 25 : ℝ) + ((x - (43 / 25 : ℝ)) / ((19 / 10 : ℝ) - (43 / 25 : ℝ))) * (19 / 10 : ℝ) ≤ y := by
    have heq : (((19 / 10 : ℝ) - x) / ((19 / 10 : ℝ) - (43 / 25 : ℝ))) * (43 / 25 : ℝ) + ((x - (43 / 25 : ℝ)) / ((19 / 10 : ℝ) - (43 / 25 : ℝ))) * (19 / 10 : ℝ) = x := by ring
    linarith [hxy, heq]
  rcases le_total y ((((19 / 10 : ℝ) - x) / ((19 / 10 : ℝ) - (43 / 25 : ℝ))) * (203 / 100 : ℝ) + ((x - (43 / 25 : ℝ)) / ((19 / 10 : ℝ) - (43 / 25 : ℝ))) * (52 / 25 : ℝ)) with hy1 | hy1
  · exact trapezoid_bounds_of_triangles S (@s7_172_190_0A_certified) (@s7_172_190_0B_certified)
      (by simp [s7_172_190_0ASpec, s7_172_190_0BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy0 hy1
  exact trapezoid_bounds_of_triangles S (@s7_172_190_1A_certified) (@s7_172_190_1B_certified)
    (by simp [s7_172_190_1ASpec, s7_172_190_1BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy1 hy_top

private lemma strip_bounds_s8_190_205
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_lo : (19 / 10 : ℝ) ≤ S.lam2 / S.lam1)
    (hx_hi : S.lam2 / S.lam1 ≤ (41 / 20 : ℝ)) :
    S.lam4 / S.lam1 < 323 / 100 ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hxy : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 S.lam1_pos.le
  have hy_top : y ≤ (((41 / 20 : ℝ) - x) / ((41 / 20 : ℝ) - (19 / 10 : ℝ))) * (9 / 4 : ℝ) +
      ((x - (19 / 10 : ℝ)) / ((41 / 20 : ℝ) - (19 / 10 : ℝ))) * (109 / 50 : ℝ) := by
    have h1d := S.toDirichletFirst3Spectrum3D.lam3_ratio_lt_of_transverse_certified (nearBall3D_excludes_all_cells
      (by simp [nearBall3DSpec, cast_mkRat_real3]; linarith)
      (by simp [nearBall3DSpec, cast_mkRat_real3]; linarith))
    have heq : nearBall3DSpec.evalCurve x = (((41 / 20 : ℝ) - x) / ((41 / 20 : ℝ) - (19 / 10 : ℝ))) * (9 / 4 : ℝ) +
        ((x - (19 / 10 : ℝ)) / ((41 / 20 : ℝ) - (19 / 10 : ℝ))) * (109 / 50 : ℝ) := by
      unfold IntervalSpec.evalCurve
      simp only [nearBall3DSpec, cast_mkRat_real3]
      ring
    linarith [h1d, heq]
  have hy0 : (((41 / 20 : ℝ) - x) / ((41 / 20 : ℝ) - (19 / 10 : ℝ))) * (19 / 10 : ℝ) + ((x - (19 / 10 : ℝ)) / ((41 / 20 : ℝ) - (19 / 10 : ℝ))) * (41 / 20 : ℝ) ≤ y := by
    have heq : (((41 / 20 : ℝ) - x) / ((41 / 20 : ℝ) - (19 / 10 : ℝ))) * (19 / 10 : ℝ) + ((x - (19 / 10 : ℝ)) / ((41 / 20 : ℝ) - (19 / 10 : ℝ))) * (41 / 20 : ℝ) = x := by ring
    linarith [hxy, heq]
  exact trapezoid_bounds_of_triangles S (@s8_190_205_0A_certified) (@s8_190_205_0B_certified)
    (by simp [s8_190_205_0ASpec, s8_190_205_0BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy0 hy_top

private lemma strip_bounds_s9_205_233
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_lo : (41 / 20 : ℝ) ≤ S.lam2 / S.lam1)
    (hx_hi : S.lam2 / S.lam1 ≤ (7 / 3 : ℝ)) :
    S.lam4 / S.lam1 < 323 / 100 ∧ (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 8 := by
  set x : ℝ := S.lam2 / S.lam1
  set y : ℝ := S.lam3 / S.lam1
  have hxy : x ≤ y := div_le_div_of_nonneg_right S.lam2_le_lam3 S.lam1_pos.le
  have hy_top : y ≤ (((7 / 3 : ℝ) - x) / ((7 / 3 : ℝ) - (41 / 20 : ℝ))) * (109 / 50 : ℝ) +
      ((x - (41 / 20 : ℝ)) / ((7 / 3 : ℝ) - (41 / 20 : ℝ))) * (471 / 200 : ℝ) := by
    have htop_eq :
        (((7 / 3 : ℝ) - x) / ((7 / 3 : ℝ) - (41 / 20 : ℝ))) * (109 / 50 : ℝ) +
        ((x - (41 / 20 : ℝ)) / ((7 / 3 : ℝ) - (41 / 20 : ℝ))) * (471 / 200 : ℝ) =
          109 / 50 + (21 / 34) * (x - 41 / 20) := by ring
    rw [htop_eq]
    rcases le_total x (11 / 5) with hmid | hmid
    · have h1d : y < postBall3DSpec.evalCurve x :=
        S.toDirichletFirst3Spectrum3D.lam3_ratio_lt_of_transverse_certified (postBall3D_excludes_all_cells
          (by simp [postBall3DSpec, cast_mkRat_real3]; linarith)
          (by simp [postBall3DSpec, cast_mkRat_real3]; linarith))
      have heq : postBall3DSpec.evalCurve x = 109 / 50 + (11 / 30) * (x - 41 / 20) := by
        unfold IntervalSpec.evalCurve
        simp only [postBall3DSpec, cast_mkRat_real3]
        ring
      rw [heq] at h1d
      linarith [h1d, hx_lo, hmid]
    · have h1d : y < thompson3DSpec.evalCurve x :=
        S.toDirichletFirst3Spectrum3D.lam3_ratio_lt_of_transverse_certified (thompson3D_excludes_all_cells
          (by simp [thompson3DSpec, cast_mkRat_real3]; linarith)
          (by simp [thompson3DSpec, cast_mkRat_real3]; linarith))
      have heq : thompson3DSpec.evalCurve x = 447 / 200 + (9 / 10) * (x - 11 / 5) := by
        unfold IntervalSpec.evalCurve
        simp only [thompson3DSpec, cast_mkRat_real3]
        ring
      rw [heq] at h1d
      linarith [h1d, hmid, hx_hi]
  have hy0 : (((7 / 3 : ℝ) - x) / ((7 / 3 : ℝ) - (41 / 20 : ℝ))) * (41 / 20 : ℝ) + ((x - (41 / 20 : ℝ)) / ((7 / 3 : ℝ) - (41 / 20 : ℝ))) * (7 / 3 : ℝ) ≤ y := by
    have heq : (((7 / 3 : ℝ) - x) / ((7 / 3 : ℝ) - (41 / 20 : ℝ))) * (41 / 20 : ℝ) + ((x - (41 / 20 : ℝ)) / ((7 / 3 : ℝ) - (41 / 20 : ℝ))) * (7 / 3 : ℝ) = x := by ring
    linarith [hxy, heq]
  exact trapezoid_bounds_of_triangles S (@s9_205_233_0A_certified) (@s9_205_233_0B_certified)
    (by simp [s9_205_233_0ASpec, s9_205_233_0BSpec, cast_mkRat_real3]; norm_num) hx_lo hx_hi hy0 hy_top

/-- Unified `[1, 41 / 20]` theorem giving both `λ₄ / λ₁ < 323 / 100` and
`(λ₂ + λ₃ + λ₄) / λ₁ < 167 / 25`. -/
theorem fourth_and_three_term_sum_lt_upto_41_div_20_3d
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_hi : S.lam2 / S.lam1 ≤ 41 / 20) :
    S.lam4 / S.lam1 < 323 / 100 ∧
    (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  set x : ℝ := S.lam2 / S.lam1
  rcases le_total x (123 / 100) with h0 | h0
  · have hy_lt := third_to_first_eigenvalue_ratio_lt_3d S.toDirichletFirst3Spectrum3D
    exact S.yang4_bounds_le_123_div_100 h0 hy_lt.le
  rcases le_total x (127 / 100) with h1 | h1
  · exact strip_bounds_s1_123_127 S h0 h1
  rcases le_total x (7 / 5) with h2 | h2
  · exact strip_bounds_s2_127_140 S h1 h2
  rcases le_total x (37 / 25) with h3 | h3
  · exact strip_bounds_s3_140_148 S h2 h3
  rcases le_total x (39 / 25) with h4 | h4
  · exact strip_bounds_s4_148_156 S h3 h4
  rcases le_total x (41 / 25) with h5 | h5
  · exact strip_bounds_s5_156_164 S h4 h5
  rcases le_total x (42 / 25) with h6 | h6
  · exact strip_bounds_s6a_164_168 S h5 h6
  rcases le_total x (43 / 25) with h7 | h7
  · exact strip_bounds_s6b_168_172 S h6 h7
  rcases le_total x (19 / 10) with h8 | h8
  · exact strip_bounds_s7_172_190 S h7 h8
  · exact strip_bounds_s8_190_205 S h8 hx_hi

/-- **Theorem 2 (Unconditional 3D Fourth-to-First Dirichlet Eigenvalue Ratio Bound)**:
For every bounded open set `Ω ⊂ ℝ³` equipped with a weak first-four Dirichlet spectrum
`S : DirichletFirst4Spectrum3D Ω`, without any external eigenvalue-ratio hypothesis,
`S.lam4 / S.lam1 < 323 / 100` (`= 3.23`). -/
theorem fourth_to_first_eigenvalue_ratio_lt_3d
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω) :
    S.lam4 / S.lam1 < 323 / 100 := by
  have hx_thompson : S.lam2 / S.lam1 ≤ 7 / 3 := by
    have hth := S.thompson_second_eigenvalue_le
    have hpos := S.lam1_pos
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  rcases le_total (S.lam2 / S.lam1) (41 / 20) with hle | hge
  · exact (fourth_and_three_term_sum_lt_upto_41_div_20_3d S hle).1
  · exact (strip_bounds_s9_205_233 S hge hx_thompson).1

/-- **Theorem 3 (Three-Term 3D Payne–Pólya–Weinberger Eigenvalue Sum Bound on `[1, 41 / 20]`)**:
For every bounded open set `Ω ⊂ ℝ³` equipped with a weak first-four Dirichlet spectrum
`S : DirichletFirst4Spectrum3D Ω`, whenever `S.lam2 / S.lam1 ≤ 41 / 20` (`2.05`),
`(S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25` (`= 6.68`). -/
theorem ppw_three_term_sum_lt_3d
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hx_hi : S.lam2 / S.lam1 ≤ 41 / 20) :
    (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 :=
  (fourth_and_three_term_sum_lt_upto_41_div_20_3d S hx_hi).2

/-- **Corollary of Theorem 3 (Three-Term 3D Payne–Pólya–Weinberger Sum Bound under Ashbaugh–Benguria)**:
For every bounded open set `Ω ⊂ ℝ³` equipped with a weak first-four Dirichlet spectrum
`S : DirichletFirst4Spectrum3D Ω` satisfying `S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant3D`
(M. S. Ashbaugh and R. D. Benguria, *Ann. of Math.* (2) **135** (1992), Theorem 1, pp. 601–628:
`λ₂ / λ₁ ≤ (j_{3/2,1} / π)² < 2046 / 1000 < 41 / 20`),
`(S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25` (`= 6.68`). -/
theorem ppw_three_term_sum_lt_of_ashbaugh_benguria_3d
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    (hAB : S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant3D) :
    (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25 := by
  obtain ⟨_, _, hK_lt, hcap_lt⟩ := ashbaughBenguriaConstant3D_bounds
  exact ppw_three_term_sum_lt_3d S (hAB.trans_lt (hK_lt.trans hcap_lt)).le

end

end TruthMines.ThreeDimDirichletEigenvalueRatios
