module

public import TruthMines.DegenerateErgoregionKillingExtension.GeodesicCompleteness4
public import TruthMines.DegenerateErgoregionKillingExtension.KerrSchildVacuum4

/-!
# Unconditional Orthogonal Nontrapping (`NT`) on 4D Extremal Kerr Exteriors (`|a| = M > 0`)

Extends Radu (`arXiv:2609.23872v3`, Lemma 2.3, proved there for sub-extremal Kerr `|a| < M`) to
all four-dimensional extremal Kerr exteriors (`M > 0`, `|a| = M`) directly in global Cartesian
Kerr–Schild coordinates `(x₀, x₁, x₂, x₃)` without spherical chart singularities, and constructs
the verified `RotatingDegenerateVacuumExterior4` witness across all `M > 0` and `|a| = M`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

/-- Axial angular momentum `L_z(x, p) = x₁ p₂ - x₂ p₁` of a spatial covector `(p₁, p₂, p₃)`. -/
def kerrSchildAxialMom4 (x p : Vec4) : ℝ :=
  x 1 * p 2 - x 2 * p 1

/-- Global Cartesian Carter invariant
`K_cart(a, x, p) = r² (p₁² + p₂² + p₃²) + a² (p₁² + p₂²) - (x₁ p₁ + x₂ p₂ + x₃ p₃)²`
for `T`-orthogonal covectors (`p₀ = 0`). -/
def kerrSchildCarterConst4 (a : ℝ) (x p : Vec4) : ℝ :=
  let r := kerrSchildRadius4 a x
  r ^ 2 * ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) +
  a ^ 2 * ((p 1) ^ 2 + (p 2) ^ 2) -
  (x 1 * p 1 + x 2 * p 2 + x 3 * p 3) ^ 2

/-- Scaled radial momentum `R_mom(a, x, v) = r (x₁ v₁ + x₂ v₂) + (r² + a²) (x₃ / r) v₃`
(equal to `Σ(a, x) dr/dt` along any differentiable curve with velocity `v = γ̇(t)`). -/
def kerrSchildRadialMom4 (a : ℝ) (x v : Vec4) : ℝ :=
  let r := kerrSchildRadius4 a x
  r * (x 1 * v 1 + x 2 * v 2) + (r ^ 2 + a ^ 2) * (x 3 / r) * v 3

/-! ### 1. Algebraic Carter separation and strict positivity on `{r_KS > M}` -/

private def ksNullPair4 (a : ℝ) (x p : Vec4) : ℝ :=
  kerrSchildNullCov4 a x 1 * p 1 +
  kerrSchildNullCov4 a x 2 * p 2 +
  kerrSchildNullCov4 a x 3 * p 3

private lemma minkowskiMat4_eq_tab4' (μ ν : Fin 4) :
    minkowskiMat4 μ ν =
      tab4 (tab4 (-1) 0 0 0) (tab4 0 1 0 0) (tab4 0 0 1 0) (tab4 0 0 0 1) μ ν := by
  fin_cases μ <;> fin_cases ν <;> rfl

private lemma differentiableAt_div4 {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (hne : f₂ x ≠ 0) :
    DifferentiableAt ℝ (fun z => f₁ z / f₂ z) x := by
  simpa only [div_eq_mul_inv] using h₁.fun_mul (h₂.fun_inv hne)

private def coordCLM3 (i : Fin 3) : Vec3 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private lemma kerrSchildAxialMom4_sq_le_carterConst4
    {a : ℝ} {x : Vec4} (hx : x ∈ kerrSchildRegDomain4 a) (p : Vec4) :
    (kerrSchildAxialMom4 x p) ^ 2 ≤ kerrSchildCarterConst4 a x p := by
  let r := kerrSchildRadius4 a x
  have hr : 0 < r := kerrSchildRadius4_pos hx
  have hra_pos : 0 < r ^ 2 * (r ^ 2 + a ^ 2) := by positivity
  have hF := kerrSchildRadius4_ellipsoid_eq a x (le_of_lt hx.2)
  have hsos :
      r ^ 2 * (r ^ 2 + a ^ 2) *
        (kerrSchildCarterConst4 a x p - (kerrSchildAxialMom4 x p) ^ 2) =
      (r ^ 2 * x 1 * p 3 - (r ^ 2 + a ^ 2) * x 3 * p 1) ^ 2 +
      (r ^ 2 * x 2 * p 3 - (r ^ 2 + a ^ 2) * x 3 * p 2) ^ 2 := by
    unfold kerrSchildCarterConst4 kerrSchildAxialMom4
    dsimp only [r] at hF ⊢
    linear_combination
      -((kerrSchildRadius4 a x) ^ 2 + a ^ 2) * ((p 1) ^ 2 + (p 2) ^ 2) * hF -
      (kerrSchildRadius4 a x) ^ 2 * (p 3) ^ 2 * hF
  have hnn : 0 ≤ r ^ 2 * (r ^ 2 + a ^ 2) *
      (kerrSchildCarterConst4 a x p - (kerrSchildAxialMom4 x p) ^ 2) := by
    rw [hsos]; positivity
  have hdiff : 0 ≤ kerrSchildCarterConst4 a x p - (kerrSchildAxialMom4 x p) ^ 2 :=
    nonneg_of_mul_nonneg_right hnn hra_pos
  linarith

private lemma kerrSchild_radialMom_and_carter_sep
    {M a : ℝ} {x p : Vec4} (hx : x ∈ kerrSchildRegDomain4 a) :
    let r := kerrSchildRadius4 a x
    let H := kerrSchildProfile4 M a x
    let l := kerrSchildNullCov4 a x
    let lp := ksNullPair4 a x p
    let Δ := r ^ 2 - 2 * M * r + a ^ 2
    let v : Vec4 := mkVec4 (H * lp)
      (p 1 - H * l 1 * lp) (p 2 - H * l 2 * lp) (p 3 - H * l 3 * lp)
    kerrSchildRadialMom4 a x v = Δ * lp - a * kerrSchildAxialMom4 x p ∧
    kerrSchildCarterConst4 a x p + Δ * lp ^ 2 - 2 * a * lp * kerrSchildAxialMom4 x p =
      kerrSchildSigma4 a x * ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 - H * lp ^ 2) ∧
    (kerrSchildRadialMom4 a x v) ^ 2 + Δ * kerrSchildCarterConst4 a x p =
      Δ * kerrSchildSigma4 a x * ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 - H * lp ^ 2) +
      a ^ 2 * (kerrSchildAxialMom4 x p) ^ 2 := by
  intro r H l lp Δ v
  have hr : 0 < r := kerrSchildRadius4_pos hx
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hra_ne : r ^ 2 + a ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hD_ne : r ^ 4 + a ^ 2 * (x 3) ^ 2 ≠ 0 := ne_of_gt (kerrSchildDenom_pos hx)
  have hF := kerrSchildRadius4_ellipsoid_eq a x (le_of_lt hx.2)
  have h1 : kerrSchildRadialMom4 a x v = Δ * lp - a * kerrSchildAxialMom4 x p := by
    unfold kerrSchildRadialMom4 kerrSchildAxialMom4
    dsimp only [v, lp, ksNullPair4, l, H, Δ, kerrSchildNullCov4, kerrSchildProfile4]
    simp only [mkVec4_one, mkVec4_two, mkVec4_three]
    dsimp only [r] at hr_ne hra_ne hD_ne hF ⊢
    field_simp [hr_ne, hra_ne, hD_ne]
    linear_combination
      -2 * M * (kerrSchildRadius4 a x) ^ 3 *
        (kerrSchildRadius4 a x * (kerrSchildRadius4 a x * x 1 - a * x 2) * p 1 +
         kerrSchildRadius4 a x * (kerrSchildRadius4 a x * x 2 + a * x 1) * p 2 +
         ((kerrSchildRadius4 a x) ^ 2 + a ^ 2) * x 3 * p 3) * hF
  have h2 :
      kerrSchildCarterConst4 a x p + Δ * lp ^ 2 - 2 * a * lp * kerrSchildAxialMom4 x p =
        kerrSchildSigma4 a x * ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 - H * lp ^ 2) := by
    have hSigH : kerrSchildSigma4 a x * H = 2 * M * r := by
      unfold kerrSchildSigma4
      dsimp only [H, kerrSchildProfile4, r] at hr_ne hD_ne ⊢
      generalize hDg : (kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2 = Dg at hD_ne ⊢
      field_simp [hr_ne, hD_ne]
    have h2_red :
        kerrSchildCarterConst4 a x p + (r ^ 2 + a ^ 2) * lp ^ 2 -
          2 * a * lp * kerrSchildAxialMom4 x p =
        kerrSchildSigma4 a x * ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) := by
      unfold kerrSchildCarterConst4 kerrSchildAxialMom4 kerrSchildSigma4
      dsimp only [lp, ksNullPair4, l, kerrSchildNullCov4]
      simp only [mkVec4_one, mkVec4_two, mkVec4_three]
      dsimp only [r] at hr_ne hra_ne hF ⊢
      generalize hRg : (kerrSchildRadius4 a x) ^ 2 + a ^ 2 = Rg at hra_ne ⊢
      field_simp [hr_ne, hra_ne]
      subst hRg
      linear_combination
        -a ^ 2 * ((p 1) ^ 2 + (p 2) ^ 2) * hF
    have hDelta_eq : Δ * lp ^ 2 = (r ^ 2 + a ^ 2) * lp ^ 2 - 2 * M * r * lp ^ 2 := by
      dsimp only [Δ]; ring
    have hrhs_eq :
        kerrSchildSigma4 a x * ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 - H * lp ^ 2) =
          kerrSchildSigma4 a x * ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) - 2 * M * r * lp ^ 2 := by
      calc kerrSchildSigma4 a x * ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 - H * lp ^ 2)
          = kerrSchildSigma4 a x * ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) -
              (kerrSchildSigma4 a x * H) * lp ^ 2 := by ring
        _ = kerrSchildSigma4 a x * ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) - 2 * M * r * lp ^ 2 := by
              rw [hSigH]
    linarith
  refine ⟨h1, h2, ?_⟩
  have hK :
      kerrSchildCarterConst4 a x p =
        kerrSchildSigma4 a x * ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 - H * lp ^ 2) -
        Δ * lp ^ 2 + 2 * a * lp * kerrSchildAxialMom4 x p := by linarith [h2]
  rw [h1, hK]
  ring

/-! ### 2. Spatial partial derivatives and Hamiltonian ODEs in Cartesian Kerr–Schild coordinates -/

private lemma pderiv4_kerrSchildProfile4_spatial
    {M a : ℝ} {x : Vec4} (hx : x ∈ kerrSchildRegDomain4 a) :
    let r := kerrSchildRadius4 a x
    let D := r ^ 4 + a ^ 2 * (x 3) ^ 2
    pderiv4 1 (kerrSchildProfile4 M a) x =
      2 * M * r ^ 5 * x 1 * (3 * a ^ 2 * (x 3) ^ 2 - r ^ 4) / D ^ 3 ∧
    pderiv4 2 (kerrSchildProfile4 M a) x =
      2 * M * r ^ 5 * x 2 * (3 * a ^ 2 * (x 3) ^ 2 - r ^ 4) / D ^ 3 ∧
    pderiv4 3 (kerrSchildProfile4 M a) x =
      2 * M * r ^ 3 * x 3 *
        (-2 * a ^ 2 * D + (r ^ 2 + a ^ 2) * (3 * a ^ 2 * (x 3) ^ 2 - r ^ 4)) / D ^ 3 := by
  intro r D
  have hr_diff : DifferentiableAt ℝ (kerrSchildRadius4 a) x :=
    (((contDiffOn_kerrSchildRadius4 a).contDiffAt
      ((isOpen_kerrSchildRegDomain4 a).mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hc3 : DifferentiableAt ℝ (fun z : Vec4 => z 3) x := differentiableAt_coord4 3 x
  have hnum_diff : DifferentiableAt ℝ (fun z => 2 * M * (kerrSchildRadius4 a z) ^ 3) x :=
    ((hr_diff.hasFDerivAt.pow 3).differentiableAt).const_mul (2 * M)
  have hden_diff : DifferentiableAt ℝ (fun z => (kerrSchildRadius4 a z) ^ 4 + a ^ 2 * (z 3) ^ 2) x :=
    ((hr_diff.hasFDerivAt.pow 4).differentiableAt).fun_add
      (((hc3.hasFDerivAt.pow 2).differentiableAt).const_mul (a ^ 2))
  have hD_ne : D ≠ 0 := ne_of_gt (kerrSchildDenom_pos hx)
  rcases pderiv4_kerrSchildRadius4 hx with ⟨_, hdr1, hdr2, hdr3⟩
  have hcalc : ∀ i : Fin 4,
      pderiv4 i (kerrSchildProfile4 M a) x =
        (6 * M * r ^ 2 * pderiv4 i (kerrSchildRadius4 a) x * D -
         2 * M * r ^ 3 * (4 * r ^ 3 * pderiv4 i (kerrSchildRadius4 a) x +
           2 * a ^ 2 * x 3 * pderiv4 i (fun z : Vec4 => z 3) x)) / D ^ 2 := by
    intro i
    unfold kerrSchildProfile4
    change pderiv4 i (fun z => (2 * M * (kerrSchildRadius4 a z) ^ 3) /
      ((kerrSchildRadius4 a z) ^ 4 + a ^ 2 * (z 3) ^ 2)) x = _
    rw [pderiv4_div hnum_diff hden_diff hD_ne i,
        pderiv4_const_mul ((hr_diff.hasFDerivAt.pow 3).differentiableAt) (2 * M) i,
        pderiv4_pow hr_diff 3 i,
        pderiv4_add ((hr_diff.hasFDerivAt.pow 4).differentiableAt)
          (((hc3.hasFDerivAt.pow 2).differentiableAt).const_mul (a ^ 2)) i,
        pderiv4_pow hr_diff 4 i,
        pderiv4_const_mul ((hc3.hasFDerivAt.pow 2).differentiableAt) (a ^ 2) i,
        pderiv4_pow hc3 2 i]
    dsimp only [r, D]
    norm_num
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hcalc 1, hdr1, pderiv4_coord 1 3 x]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    dsimp only [r, D] at hD_ne ⊢
    generalize hDg : (kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2 = Dg at hD_ne ⊢
    field_simp [hD_ne]
    subst hDg; ring
  · rw [hcalc 2, hdr2, pderiv4_coord 2 3 x]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    dsimp only [r, D] at hD_ne ⊢
    generalize hDg : (kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2 = Dg at hD_ne ⊢
    field_simp [hD_ne]
    subst hDg; ring
  · rw [hcalc 3, hdr3, pderiv4_coord 3 3 x]
    simp only [Fin.isValue, ↓reduceIte]
    dsimp only [r, D] at hD_ne ⊢
    generalize hDg : (kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2 = Dg at hD_ne ⊢
    field_simp [hD_ne]
    subst hDg; ring

private lemma pderiv4_ksNullPair4_spatial
    {a : ℝ} {x : Vec4} (hx : x ∈ kerrSchildRegDomain4 a) (q : Vec4) :
    let r := kerrSchildRadius4 a x
    let ra := r ^ 2 + a ^ 2
    let D := r ^ 4 + a ^ 2 * (x 3) ^ 2
    let dlp_c :=
      -2 * q 1 * r ^ 3 * (-a * x 2 + r * x 1) + q 1 * r ^ 2 * x 1 * ra -
       2 * q 2 * r ^ 3 * (a * x 1 + r * x 2) + q 2 * r ^ 2 * x 2 * ra -
       q 3 * x 3 * ra ^ 2
    pderiv4 1 (fun z => ksNullPair4 a z q) x =
      ((r * q 1 + a * q 2) * ra * D + r * x 1 * dlp_c) / (ra ^ 2 * D) ∧
    pderiv4 2 (fun z => ksNullPair4 a z q) x =
      ((r * q 2 - a * q 1) * ra * D + r * x 2 * dlp_c) / (ra ^ 2 * D) ∧
    pderiv4 3 (fun z => ksNullPair4 a z q) x =
      (q 3 * ra * D + x 3 * dlp_c) / (r * ra * D) := by
  intro r ra D dlp_c
  have hr_diff : DifferentiableAt ℝ (kerrSchildRadius4 a) x :=
    (((contDiffOn_kerrSchildRadius4 a).contDiffAt
      ((isOpen_kerrSchildRegDomain4 a).mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hc1 : DifferentiableAt ℝ (fun z : Vec4 => z 1) x := differentiableAt_coord4 1 x
  have hc2 : DifferentiableAt ℝ (fun z : Vec4 => z 2) x := differentiableAt_coord4 2 x
  have hc3 : DifferentiableAt ℝ (fun z : Vec4 => z 3) x := differentiableAt_coord4 3 x
  have hr_ne : r ≠ 0 := ne_of_gt (kerrSchildRadius4_pos hx)
  have hra_ne : ra ≠ 0 := ne_of_gt (by have := kerrSchildRadius4_pos hx; dsimp [ra, r]; positivity)
  have hD_ne : D ≠ 0 := ne_of_gt (kerrSchildDenom_pos hx)
  have hra_diff : DifferentiableAt ℝ (fun z => (kerrSchildRadius4 a z) ^ 2 + a ^ 2) x :=
    ((hr_diff.hasFDerivAt.pow 2).differentiableAt).fun_add (differentiableAt_const (a ^ 2))
  have hn1_diff : DifferentiableAt ℝ (fun z => kerrSchildRadius4 a z * z 1 - a * z 2) x :=
    (hr_diff.fun_mul hc1).fun_sub (hc2.const_mul a)
  have hn2_diff : DifferentiableAt ℝ (fun z => kerrSchildRadius4 a z * z 2 + a * z 1) x :=
    (hr_diff.fun_mul hc2).fun_add (hc1.const_mul a)
  have hl1_diff : DifferentiableAt ℝ (fun z => kerrSchildNullCov4 a z 1) x := by
    change DifferentiableAt ℝ (fun z => (kerrSchildRadius4 a z * z 1 - a * z 2) /
      ((kerrSchildRadius4 a z) ^ 2 + a ^ 2)) x
    exact differentiableAt_div4 hn1_diff hra_diff hra_ne
  have hl2_diff : DifferentiableAt ℝ (fun z => kerrSchildNullCov4 a z 2) x := by
    change DifferentiableAt ℝ (fun z => (kerrSchildRadius4 a z * z 2 + a * z 1) /
      ((kerrSchildRadius4 a z) ^ 2 + a ^ 2)) x
    exact differentiableAt_div4 hn2_diff hra_diff hra_ne
  have hl3_diff : DifferentiableAt ℝ (fun z => kerrSchildNullCov4 a z 3) x := by
    change DifferentiableAt ℝ (fun z => z 3 / kerrSchildRadius4 a z) x
    exact differentiableAt_div4 hc3 hr_diff hr_ne
  rcases pderiv4_kerrSchildRadius4 hx with ⟨_, hdr1, hdr2, hdr3⟩
  have hcalc : ∀ i : Fin 4,
      pderiv4 i (fun z => ksNullPair4 a z q) x =
        (((pderiv4 i (kerrSchildRadius4 a) x * x 1 + r * pderiv4 i (fun z : Vec4 => z 1) x -
           a * pderiv4 i (fun z : Vec4 => z 2) x) * ra -
          (r * x 1 - a * x 2) * (2 * r * pderiv4 i (kerrSchildRadius4 a) x)) / ra ^ 2) * q 1 +
        (((pderiv4 i (kerrSchildRadius4 a) x * x 2 + r * pderiv4 i (fun z : Vec4 => z 2) x +
           a * pderiv4 i (fun z : Vec4 => z 1) x) * ra -
          (r * x 2 + a * x 1) * (2 * r * pderiv4 i (kerrSchildRadius4 a) x)) / ra ^ 2) * q 2 +
        ((pderiv4 i (fun z : Vec4 => z 3) x * r -
          x 3 * pderiv4 i (kerrSchildRadius4 a) x) / r ^ 2) * q 3 := by
    intro i
    unfold ksNullPair4
    have ht1 : DifferentiableAt ℝ (fun z => kerrSchildNullCov4 a z 1 * q 1) x :=
      hl1_diff.fun_mul (differentiableAt_const (q 1))
    have ht2 : DifferentiableAt ℝ (fun z => kerrSchildNullCov4 a z 2 * q 2) x :=
      hl2_diff.fun_mul (differentiableAt_const (q 2))
    have ht3 : DifferentiableAt ℝ (fun z => kerrSchildNullCov4 a z 3 * q 3) x :=
      hl3_diff.fun_mul (differentiableAt_const (q 3))
    rw [pderiv4_add (ht1.fun_add ht2) ht3 i, pderiv4_add ht1 ht2 i,
        pderiv4_mul hl1_diff (differentiableAt_const (q 1)) i,
        pderiv4_mul hl2_diff (differentiableAt_const (q 2)) i,
        pderiv4_mul hl3_diff (differentiableAt_const (q 3)) i]
    simp only [pderiv4_const, mul_zero, add_zero]
    have hd_l1 :
        pderiv4 i (fun z => kerrSchildNullCov4 a z 1) x =
          ((pderiv4 i (kerrSchildRadius4 a) x * x 1 + r * pderiv4 i (fun z : Vec4 => z 1) x -
            a * pderiv4 i (fun z : Vec4 => z 2) x) * ra -
           (r * x 1 - a * x 2) * (2 * r * pderiv4 i (kerrSchildRadius4 a) x)) / ra ^ 2 := by
      change pderiv4 i (fun z => (kerrSchildRadius4 a z * z 1 - a * z 2) /
        ((kerrSchildRadius4 a z) ^ 2 + a ^ 2)) x = _
      rw [pderiv4_div hn1_diff hra_diff (show (kerrSchildRadius4 a x) ^ 2 + a ^ 2 ≠ 0 from hra_ne) i,
          pderiv4_sub (hr_diff.fun_mul hc1) (hc2.const_mul a) i,
          pderiv4_mul hr_diff hc1 i, pderiv4_const_mul hc2 a i,
          pderiv4_add ((hr_diff.hasFDerivAt.pow 2).differentiableAt)
            (differentiableAt_const (a ^ 2)) i,
          pderiv4_pow hr_diff 2 i, pderiv4_const]
      dsimp only [r, ra]; push_cast; ring
    have hd_l2 :
        pderiv4 i (fun z => kerrSchildNullCov4 a z 2) x =
          ((pderiv4 i (kerrSchildRadius4 a) x * x 2 + r * pderiv4 i (fun z : Vec4 => z 2) x +
            a * pderiv4 i (fun z : Vec4 => z 1) x) * ra -
           (r * x 2 + a * x 1) * (2 * r * pderiv4 i (kerrSchildRadius4 a) x)) / ra ^ 2 := by
      change pderiv4 i (fun z => (kerrSchildRadius4 a z * z 2 + a * z 1) /
        ((kerrSchildRadius4 a z) ^ 2 + a ^ 2)) x = _
      rw [pderiv4_div hn2_diff hra_diff (show (kerrSchildRadius4 a x) ^ 2 + a ^ 2 ≠ 0 from hra_ne) i,
          pderiv4_add (hr_diff.fun_mul hc2) (hc1.const_mul a) i,
          pderiv4_mul hr_diff hc2 i, pderiv4_const_mul hc1 a i,
          pderiv4_add ((hr_diff.hasFDerivAt.pow 2).differentiableAt)
            (differentiableAt_const (a ^ 2)) i,
          pderiv4_pow hr_diff 2 i, pderiv4_const]
      dsimp only [r, ra]; push_cast; ring
    have hd_l3 :
        pderiv4 i (fun z => kerrSchildNullCov4 a z 3) x =
          (pderiv4 i (fun z : Vec4 => z 3) x * r -
           x 3 * pderiv4 i (kerrSchildRadius4 a) x) / r ^ 2 := by
      change pderiv4 i (fun z => z 3 / kerrSchildRadius4 a z) x = _
      rw [pderiv4_div hc3 hr_diff (show kerrSchildRadius4 a x ≠ 0 from hr_ne) i]
    rw [hd_l1, hd_l2, hd_l3]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcalc 1, hdr1, pderiv4_coord 1 1 x, pderiv4_coord 1 2 x, pderiv4_coord 1 3 x]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    dsimp only [r, ra, D, dlp_c] at hr_ne hra_ne hD_ne ⊢
    generalize hRg : (kerrSchildRadius4 a x) ^ 2 + a ^ 2 = Rg at hra_ne ⊢
    generalize hDg : (kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2 = Dg at hD_ne ⊢
    field_simp [hr_ne, hra_ne, hD_ne]
    subst hRg hDg; ring
  · rw [hcalc 2, hdr2, pderiv4_coord 2 1 x, pderiv4_coord 2 2 x, pderiv4_coord 2 3 x]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    dsimp only [r, ra, D, dlp_c] at hr_ne hra_ne hD_ne ⊢
    generalize hRg : (kerrSchildRadius4 a x) ^ 2 + a ^ 2 = Rg at hra_ne ⊢
    generalize hDg : (kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2 = Dg at hD_ne ⊢
    field_simp [hr_ne, hra_ne, hD_ne]
    subst hRg hDg; ring
  · rw [hcalc 3, hdr3, pderiv4_coord 3 1 x, pderiv4_coord 3 2 x, pderiv4_coord 3 3 x]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    dsimp only [r, ra, D, dlp_c] at hr_ne hra_ne hD_ne ⊢
    generalize hRg : (kerrSchildRadius4 a x) ^ 2 + a ^ 2 = Rg at hra_ne ⊢
    generalize hDg : (kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2 = Dg at hD_ne ⊢
    field_simp [hr_ne, hra_ne, hD_ne]
    subst hRg hDg; ring

private def ksCarterQuotP48_0 (a r x1 x2 x3 p1 p2 p3 : ℝ) : ℝ :=
  a ^ 6 * p1 * p3 * x1 * x3 ^ 3 + a ^ 6 * p2 * p3 * x2 * x3 ^ 3 + a ^ 6 * p3 ^ 2 * x3 ^ 4 - 3 * a ^ 5 * p1 ^ 2 * r * x1 * x2 * x3 ^ 2 + 3 * a ^ 5 * p1 * p2 * r * x1 ^ 2 * x3 ^ 2 - 3 * a ^ 5 * p1 * p2 * r * x2 ^ 2 * x3 ^ 2 - 3 * a ^ 5 * p1 * p3 * r * x2 * x3 ^ 3 + 3 * a ^ 5 * p2 ^ 2 * r * x1 * x2 * x3 ^ 2 + 3 * a ^ 5 * p2 * p3 * r * x1 * x3 ^ 3 + 2 * a ^ 4 * p1 ^ 2 * r ^ 4 * x3 ^ 2 + 5 * a ^ 4 * p1 ^ 2 * r ^ 2 * x1 ^ 2 * x3 ^ 2 + 10 * a ^ 4 * p1 * p2 * r ^ 2 * x1 * x2 * x3 ^ 2 - 3 * a ^ 4 * p1 * p3 * r ^ 4 * x1 * x3 + 7 * a ^ 4 * p1 * p3 * r ^ 2 * x1 * x3 ^ 3 + 2 * a ^ 4 * p2 ^ 2 * r ^ 4 * x3 ^ 2 + 5 * a ^ 4 * p2 ^ 2 * r ^ 2 * x2 ^ 2 * x3 ^ 2

private def ksCarterQuotP48_1 (a r x1 x2 x3 p1 p2 p3 : ℝ) : ℝ :=
  -3 * a ^ 4 * p2 * p3 * r ^ 4 * x2 * x3 + 7 * a ^ 4 * p2 * p3 * r ^ 2 * x2 * x3 ^ 3 - a ^ 4 * p3 ^ 2 * r ^ 4 * x3 ^ 2 + 2 * a ^ 4 * p3 ^ 2 * r ^ 2 * x3 ^ 4 + a ^ 3 * p1 ^ 2 * r ^ 5 * x1 * x2 + a ^ 3 * p1 ^ 2 * r ^ 3 * x1 * x2 * x3 ^ 2 - a ^ 3 * p1 * p2 * r ^ 5 * x1 ^ 2 + a ^ 3 * p1 * p2 * r ^ 5 * x2 ^ 2 - a ^ 3 * p1 * p2 * r ^ 3 * x1 ^ 2 * x3 ^ 2 + a ^ 3 * p1 * p2 * r ^ 3 * x2 ^ 2 * x3 ^ 2 + a ^ 3 * p1 * p3 * r ^ 5 * x2 * x3 + a ^ 3 * p1 * p3 * r ^ 3 * x2 * x3 ^ 3 - a ^ 3 * p2 ^ 2 * r ^ 5 * x1 * x2 - a ^ 3 * p2 ^ 2 * r ^ 3 * x1 * x2 * x3 ^ 2 - a ^ 3 * p2 * p3 * r ^ 5 * x1 * x3 - a ^ 3 * p2 * p3 * r ^ 3 * x1 * x3 ^ 3

private def ksCarterQuotP48_2 (a r x1 x2 x3 p1 p2 p3 : ℝ) : ℝ :=
  2 * a ^ 2 * p1 ^ 2 * r ^ 8 + a ^ 2 * p1 ^ 2 * r ^ 6 * x1 ^ 2 + 2 * a ^ 2 * p1 ^ 2 * r ^ 6 * x3 ^ 2 + a ^ 2 * p1 ^ 2 * r ^ 4 * x1 ^ 2 * x3 ^ 2 + 2 * a ^ 2 * p1 * p2 * r ^ 6 * x1 * x2 + 2 * a ^ 2 * p1 * p2 * r ^ 4 * x1 * x2 * x3 ^ 2 - 5 * a ^ 2 * p1 * p3 * r ^ 6 * x1 * x3 + 2 * a ^ 2 * p1 * p3 * r ^ 4 * x1 * x3 ^ 3 + 2 * a ^ 2 * p2 ^ 2 * r ^ 8 + a ^ 2 * p2 ^ 2 * r ^ 6 * x2 ^ 2 + 2 * a ^ 2 * p2 ^ 2 * r ^ 6 * x3 ^ 2 + a ^ 2 * p2 ^ 2 * r ^ 4 * x2 ^ 2 * x3 ^ 2 - 5 * a ^ 2 * p2 * p3 * r ^ 6 * x2 * x3 + 2 * a ^ 2 * p2 * p3 * r ^ 4 * x2 * x3 ^ 3 + 2 * a ^ 2 * p3 ^ 2 * r ^ 8 - 4 * a ^ 2 * p3 ^ 2 * r ^ 6 * x3 ^ 2

private def ksCarterQuotP48_3 (a r x1 x2 x3 p1 p2 p3 : ℝ) : ℝ :=
  a ^ 2 * p3 ^ 2 * r ^ 4 * x3 ^ 4 + 5 * a * p1 ^ 2 * r ^ 7 * x1 * x2 - 5 * a * p1 * p2 * r ^ 7 * x1 ^ 2 + 5 * a * p1 * p2 * r ^ 7 * x2 ^ 2 + 5 * a * p1 * p3 * r ^ 7 * x2 * x3 - 5 * a * p2 ^ 2 * r ^ 7 * x1 * x2 - 5 * a * p2 * p3 * r ^ 7 * x1 * x3 + 2 * p1 ^ 2 * r ^ 10 - 3 * p1 ^ 2 * r ^ 8 * x1 ^ 2 - 6 * p1 * p2 * r ^ 8 * x1 * x2 - 6 * p1 * p3 * r ^ 8 * x1 * x3 + 2 * p2 ^ 2 * r ^ 10 - 3 * p2 ^ 2 * r ^ 8 * x2 ^ 2 - 6 * p2 * p3 * r ^ 8 * x2 * x3 + 2 * p3 ^ 2 * r ^ 10 - 3 * p3 ^ 2 * r ^ 8 * x3 ^ 2

private def ksCarterQuotP48 (a r x1 x2 x3 p1 p2 p3 : ℝ) : ℝ :=
  ksCarterQuotP48_0 a r x1 x2 x3 p1 p2 p3 + ksCarterQuotP48_1 a r x1 x2 x3 p1 p2 p3 + ksCarterQuotP48_2 a r x1 x2 x3 p1 p2 p3 + ksCarterQuotP48_3 a r x1 x2 x3 p1 p2 p3

private def ksRadialQuotP114_0 (M a r x1 x2 x3 p1 p2 p3 : ℝ) : ℝ :=
  2 * M * a ^ 6 * p3 ^ 2 * r ^ 3 * x3 ^ 4 - 4 * M * a ^ 5 * p1 * p3 * r ^ 4 * x2 * x3 ^ 3 + 4 * M * a ^ 5 * p2 * p3 * r ^ 4 * x1 * x3 ^ 3 + 2 * M * a ^ 4 * p1 ^ 2 * r ^ 5 * x2 ^ 2 * x3 ^ 2 - 4 * M * a ^ 4 * p1 * p2 * r ^ 5 * x1 * x2 * x3 ^ 2 + 4 * M * a ^ 4 * p1 * p3 * r ^ 5 * x1 * x3 ^ 3 + 2 * M * a ^ 4 * p2 ^ 2 * r ^ 5 * x1 ^ 2 * x3 ^ 2 + 4 * M * a ^ 4 * p2 * p3 * r ^ 5 * x2 * x3 ^ 3 - 6 * M * a ^ 4 * p3 ^ 2 * r ^ 7 * x3 ^ 2 + 4 * M * a ^ 4 * p3 ^ 2 * r ^ 5 * x3 ^ 4 - 4 * M * a ^ 3 * p1 ^ 2 * r ^ 6 * x1 * x2 * x3 ^ 2 + 4 * M * a ^ 3 * p1 * p2 * r ^ 6 * x1 ^ 2 * x3 ^ 2 - 4 * M * a ^ 3 * p1 * p2 * r ^ 6 * x2 ^ 2 * x3 ^ 2 + 12 * M * a ^ 3 * p1 * p3 * r ^ 8 * x2 * x3 - 4 * M * a ^ 3 * p1 * p3 * r ^ 6 * x2 * x3 ^ 3 + 4 * M * a ^ 3 * p2 ^ 2 * r ^ 6 * x1 * x2 * x3 ^ 2

private def ksRadialQuotP114_1 (M a r x1 x2 x3 p1 p2 p3 : ℝ) : ℝ :=
  -12 * M * a ^ 3 * p2 * p3 * r ^ 8 * x1 * x3 + 4 * M * a ^ 3 * p2 * p3 * r ^ 6 * x1 * x3 ^ 3 - 6 * M * a ^ 2 * p1 ^ 2 * r ^ 9 * x2 ^ 2 + 2 * M * a ^ 2 * p1 ^ 2 * r ^ 7 * x1 ^ 2 * x3 ^ 2 + 12 * M * a ^ 2 * p1 * p2 * r ^ 9 * x1 * x2 + 4 * M * a ^ 2 * p1 * p2 * r ^ 7 * x1 * x2 * x3 ^ 2 - 12 * M * a ^ 2 * p1 * p3 * r ^ 9 * x1 * x3 + 4 * M * a ^ 2 * p1 * p3 * r ^ 7 * x1 * x3 ^ 3 - 6 * M * a ^ 2 * p2 ^ 2 * r ^ 9 * x1 ^ 2 + 2 * M * a ^ 2 * p2 ^ 2 * r ^ 7 * x2 ^ 2 * x3 ^ 2 - 12 * M * a ^ 2 * p2 * p3 * r ^ 9 * x2 * x3 + 4 * M * a ^ 2 * p2 * p3 * r ^ 7 * x2 * x3 ^ 3 - 12 * M * a ^ 2 * p3 ^ 2 * r ^ 9 * x3 ^ 2 + 2 * M * a ^ 2 * p3 ^ 2 * r ^ 7 * x3 ^ 4 + 12 * M * a * p1 ^ 2 * r ^ 10 * x1 * x2 - 12 * M * a * p1 * p2 * r ^ 10 * x1 ^ 2

private def ksRadialQuotP114_2 (M a r x1 x2 x3 p1 p2 p3 : ℝ) : ℝ :=
  12 * M * a * p1 * p2 * r ^ 10 * x2 ^ 2 + 12 * M * a * p1 * p3 * r ^ 10 * x2 * x3 - 12 * M * a * p2 ^ 2 * r ^ 10 * x1 * x2 - 12 * M * a * p2 * p3 * r ^ 10 * x1 * x3 - 6 * M * p1 ^ 2 * r ^ 11 * x1 ^ 2 - 12 * M * p1 * p2 * r ^ 11 * x1 * x2 - 12 * M * p1 * p3 * r ^ 11 * x1 * x3 - 6 * M * p2 ^ 2 * r ^ 11 * x2 ^ 2 - 12 * M * p2 * p3 * r ^ 11 * x2 * x3 - 6 * M * p3 ^ 2 * r ^ 11 * x3 ^ 2 - a ^ 10 * p1 ^ 2 * x3 ^ 4 - a ^ 10 * p2 ^ 2 * x3 ^ 4 - 2 * a ^ 8 * p1 ^ 2 * r ^ 4 * x3 ^ 2 - 2 * a ^ 8 * p2 ^ 2 * r ^ 4 * x3 ^ 2 - 3 * a ^ 8 * p3 ^ 2 * r ^ 2 * x3 ^ 4 + 6 * a ^ 7 * p1 * p3 * r ^ 3 * x2 * x3 ^ 3

private def ksRadialQuotP114_3 (_M a r x1 x2 x3 p1 p2 p3 : ℝ) : ℝ :=
  -6 * a ^ 7 * p2 * p3 * r ^ 3 * x1 * x3 ^ 3 - a ^ 6 * p1 ^ 2 * r ^ 8 - 3 * a ^ 6 * p1 ^ 2 * r ^ 4 * x2 ^ 2 * x3 ^ 2 + a ^ 6 * p1 ^ 2 * r ^ 4 * x3 ^ 4 + 6 * a ^ 6 * p1 * p2 * r ^ 4 * x1 * x2 * x3 ^ 2 - 6 * a ^ 6 * p1 * p3 * r ^ 4 * x1 * x3 ^ 3 - a ^ 6 * p2 ^ 2 * r ^ 8 - 3 * a ^ 6 * p2 ^ 2 * r ^ 4 * x1 ^ 2 * x3 ^ 2 + a ^ 6 * p2 ^ 2 * r ^ 4 * x3 ^ 4 - 6 * a ^ 6 * p2 * p3 * r ^ 4 * x2 * x3 ^ 3 + a ^ 6 * p3 ^ 2 * r ^ 6 * x3 ^ 2 - 5 * a ^ 6 * p3 ^ 2 * r ^ 4 * x3 ^ 4 + 6 * a ^ 5 * p1 ^ 2 * r ^ 5 * x1 * x2 * x3 ^ 2 - 6 * a ^ 5 * p1 * p2 * r ^ 5 * x1 ^ 2 * x3 ^ 2 + 6 * a ^ 5 * p1 * p2 * r ^ 5 * x2 ^ 2 * x3 ^ 2 - 2 * a ^ 5 * p1 * p3 * r ^ 7 * x2 * x3

private def ksRadialQuotP114_4 (_M a r x1 x2 x3 p1 p2 p3 : ℝ) : ℝ :=
  4 * a ^ 5 * p1 * p3 * r ^ 5 * x2 * x3 ^ 3 - 6 * a ^ 5 * p2 ^ 2 * r ^ 5 * x1 * x2 * x3 ^ 2 + 2 * a ^ 5 * p2 * p3 * r ^ 7 * x1 * x3 - 4 * a ^ 5 * p2 * p3 * r ^ 5 * x1 * x3 ^ 3 + a ^ 4 * p1 ^ 2 * r ^ 8 * x2 ^ 2 + 2 * a ^ 4 * p1 ^ 2 * r ^ 8 * x3 ^ 2 - 3 * a ^ 4 * p1 ^ 2 * r ^ 6 * x1 ^ 2 * x3 ^ 2 + a ^ 4 * p1 ^ 2 * r ^ 6 * x2 ^ 2 * x3 ^ 2 - 2 * a ^ 4 * p1 * p2 * r ^ 8 * x1 * x2 - 8 * a ^ 4 * p1 * p2 * r ^ 6 * x1 * x2 * x3 ^ 2 + 2 * a ^ 4 * p1 * p3 * r ^ 8 * x1 * x3 - 4 * a ^ 4 * p1 * p3 * r ^ 6 * x1 * x3 ^ 3 + a ^ 4 * p2 ^ 2 * r ^ 8 * x1 ^ 2 + 2 * a ^ 4 * p2 ^ 2 * r ^ 8 * x3 ^ 2 + a ^ 4 * p2 ^ 2 * r ^ 6 * x1 ^ 2 * x3 ^ 2 - 3 * a ^ 4 * p2 ^ 2 * r ^ 6 * x2 ^ 2 * x3 ^ 2

private def ksRadialQuotP114_5 (_M a r x1 x2 x3 p1 p2 p3 : ℝ) : ℝ :=
  2 * a ^ 4 * p2 * p3 * r ^ 8 * x2 * x3 - 4 * a ^ 4 * p2 * p3 * r ^ 6 * x2 * x3 ^ 3 + 7 * a ^ 4 * p3 ^ 2 * r ^ 8 * x3 ^ 2 - a ^ 4 * p3 ^ 2 * r ^ 6 * x3 ^ 4 - 2 * a ^ 3 * p1 ^ 2 * r ^ 9 * x1 * x2 - 2 * a ^ 3 * p1 ^ 2 * r ^ 7 * x1 * x2 * x3 ^ 2 + 2 * a ^ 3 * p1 * p2 * r ^ 9 * x1 ^ 2 - 2 * a ^ 3 * p1 * p2 * r ^ 9 * x2 ^ 2 + 2 * a ^ 3 * p1 * p2 * r ^ 7 * x1 ^ 2 * x3 ^ 2 - 2 * a ^ 3 * p1 * p2 * r ^ 7 * x2 ^ 2 * x3 ^ 2 - 12 * a ^ 3 * p1 * p3 * r ^ 9 * x2 * x3 - 2 * a ^ 3 * p1 * p3 * r ^ 7 * x2 * x3 ^ 3 + 2 * a ^ 3 * p2 ^ 2 * r ^ 9 * x1 * x2 + 2 * a ^ 3 * p2 ^ 2 * r ^ 7 * x1 * x2 * x3 ^ 2 + 12 * a ^ 3 * p2 * p3 * r ^ 9 * x1 * x3 + 2 * a ^ 3 * p2 * p3 * r ^ 7 * x1 * x3 ^ 3

private def ksRadialQuotP114_6 (_M a r x1 x2 x3 p1 p2 p3 : ℝ) : ℝ :=
  a ^ 2 * p1 ^ 2 * r ^ 12 + a ^ 2 * p1 ^ 2 * r ^ 10 * x1 ^ 2 + 5 * a ^ 2 * p1 ^ 2 * r ^ 10 * x2 ^ 2 + a ^ 2 * p1 ^ 2 * r ^ 8 * x1 ^ 2 * x3 ^ 2 - 8 * a ^ 2 * p1 * p2 * r ^ 10 * x1 * x2 + 2 * a ^ 2 * p1 * p2 * r ^ 8 * x1 * x2 * x3 ^ 2 + 12 * a ^ 2 * p1 * p3 * r ^ 10 * x1 * x3 + 2 * a ^ 2 * p1 * p3 * r ^ 8 * x1 * x3 ^ 3 + a ^ 2 * p2 ^ 2 * r ^ 12 + 5 * a ^ 2 * p2 ^ 2 * r ^ 10 * x1 ^ 2 + a ^ 2 * p2 ^ 2 * r ^ 10 * x2 ^ 2 + a ^ 2 * p2 ^ 2 * r ^ 8 * x2 ^ 2 * x3 ^ 2 + 12 * a ^ 2 * p2 * p3 * r ^ 10 * x2 * x3 + 2 * a ^ 2 * p2 * p3 * r ^ 8 * x2 * x3 ^ 3 + 11 * a ^ 2 * p3 ^ 2 * r ^ 10 * x3 ^ 2 + a ^ 2 * p3 ^ 2 * r ^ 8 * x3 ^ 4

private def ksRadialQuotP114_7 (_M a r x1 x2 x3 p1 p2 p3 : ℝ) : ℝ :=
  -10 * a * p1 ^ 2 * r ^ 11 * x1 * x2 + 10 * a * p1 * p2 * r ^ 11 * x1 ^ 2 - 10 * a * p1 * p2 * r ^ 11 * x2 ^ 2 - 10 * a * p1 * p3 * r ^ 11 * x2 * x3 + 10 * a * p2 ^ 2 * r ^ 11 * x1 * x2 + 10 * a * p2 * p3 * r ^ 11 * x1 * x3 + 5 * p1 ^ 2 * r ^ 12 * x1 ^ 2 + 10 * p1 * p2 * r ^ 12 * x1 * x2 + 10 * p1 * p3 * r ^ 12 * x1 * x3 + 5 * p2 ^ 2 * r ^ 12 * x2 ^ 2 + 10 * p2 * p3 * r ^ 12 * x2 * x3 + 5 * p3 ^ 2 * r ^ 12 * x3 ^ 2

private def ksRadialQuotP114 (M a r x1 x2 x3 p1 p2 p3 : ℝ) : ℝ :=
  ksRadialQuotP114_0 M a r x1 x2 x3 p1 p2 p3 + ksRadialQuotP114_1 M a r x1 x2 x3 p1 p2 p3 + ksRadialQuotP114_2 M a r x1 x2 x3 p1 p2 p3 + ksRadialQuotP114_3 M a r x1 x2 x3 p1 p2 p3 + ksRadialQuotP114_4 M a r x1 x2 x3 p1 p2 p3 + ksRadialQuotP114_5 M a r x1 x2 x3 p1 p2 p3 + ksRadialQuotP114_6 M a r x1 x2 x3 p1 p2 p3 + ksRadialQuotP114_7 M a r x1 x2 x3 p1 p2 p3

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private lemma ks_poly_identities (M a r x1 x2 x3 p1 p2 p3 : ℝ) :
    let F := r ^ 2 * (x1 ^ 2 + x2 ^ 2) + (r ^ 2 + a ^ 2) * x3 ^ 2 - r ^ 2 * (r ^ 2 + a ^ 2)
    let D := r ^ 4 + a ^ 2 * x3 ^ 2
    let ra := r ^ 2 + a ^ 2
    let Δ := r ^ 2 - 2 * M * r + a ^ 2
    let Kcart := r ^ 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) + a ^ 2 * (p1 ^ 2 + p2 ^ 2) -
      (x1 * p1 + x2 * p2 + x3 * p3) ^ 2
    let lp_num := r * (r * x1 - a * x2) * p1 + r * (r * x2 + a * x1) * p2 + ra * x3 * p3
    let N_num := ra ^ 2 * D * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) - 2 * M * r * lp_num ^ 2
    let xdot1 := ra ^ 2 * D * p1 - 2 * M * r ^ 2 * (r * x1 - a * x2) * lp_num
    let xdot2 := ra ^ 2 * D * p2 - 2 * M * r ^ 2 * (r * x2 + a * x1) * lp_num
    let xdot3 := ra ^ 2 * D * p3 - 2 * M * r * ra * x3 * lp_num
    let rdot_num := r ^ 3 * x1 * xdot1 + r ^ 3 * x2 * xdot2 + r * ra * x3 * xdot3
    let dlp_c := -2 * p1 * r ^ 3 * (-a * x2 + r * x1) + p1 * r ^ 2 * x1 * ra -
      2 * p2 * r ^ 3 * (a * x1 + r * x2) + p2 * r ^ 2 * x2 * ra - p3 * x3 * ra ^ 2
    let dlp1 := (r * p1 + a * p2) * ra * D + r * x1 * dlp_c
    let dlp2 := (r * p2 - a * p1) * ra * D + r * x2 * dlp_c
    let dlp3 := p3 * ra * D + x3 * dlp_c
    let pdot1 := M * r ^ 3 * x1 * (3 * a ^ 2 * x3 ^ 2 - r ^ 4) * ra * lp_num ^ 2 +
      2 * M * r ^ 2 * lp_num * D * dlp1
    let pdot2 := M * r ^ 3 * x2 * (3 * a ^ 2 * x3 ^ 2 - r ^ 4) * ra * lp_num ^ 2 +
      2 * M * r ^ 2 * lp_num * D * dlp2
    let pdot3 := M * r * x3 * (-2 * a ^ 2 * D + ra * (3 * a ^ 2 * x3 ^ 2 - r ^ 4)) * ra * lp_num ^ 2 +
      2 * M * r * ra * lp_num * D * dlp3
    (ra * D ^ 2 * (xdot1 * p2 - xdot2 * p1) + x1 * pdot2 - x2 * pdot1 = 0) ∧
    (2 * r * ra * D * rdot_num * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) +
     r ^ 2 * (2 * p1 * pdot1 + 2 * p2 * pdot2 + 2 * p3 * pdot3) +
     a ^ 2 * (2 * p1 * pdot1 + 2 * p2 * pdot2) -
     2 * (x1 * p1 + x2 * p2 + x3 * p3) *
       (ra * D ^ 2 * (xdot1 * p1 + xdot2 * p2 + xdot3 * p3) +
        x1 * pdot1 + x2 * pdot2 + x3 * pdot3) =
      -2 * a ^ 2 * x3 * ra * D * (p1 * x1 * x3 + p2 * x2 * x3 - p3 * r ^ 2 + p3 * x3 ^ 2) * N_num -
      2 * M * r * lp_num * ksCarterQuotP48 a r x1 x2 x3 p1 p2 p3 * F) ∧
    ((2 * r - 2 * M) * ra * D * rdot_num * lp_num +
     Δ * D * (r * dlp1 * xdot1 + r * dlp2 * xdot2 + ra * dlp3 * xdot3) +
     Δ * (r * (r * x1 - a * x2) * pdot1 + r * (r * x2 + a * x1) * pdot2 + ra * x3 * pdot3) +
     (r - M) * r ^ 3 * ra ^ 4 * D ^ 2 * Kcart =
      r * ra ^ 2 * D * (-M * a ^ 2 * x3 ^ 2 - 3 * M * r ^ 4 + a ^ 2 * r ^ 3 +
        a ^ 2 * r * x3 ^ 2 + 2 * r ^ 5) * N_num -
      M * r * ra * ksRadialQuotP114 M a r x1 x2 x3 p1 p2 p3 * F) := by
  dsimp only [ksCarterQuotP48, ksCarterQuotP48_0, ksCarterQuotP48_1, ksCarterQuotP48_2, ksCarterQuotP48_3, ksRadialQuotP114, ksRadialQuotP114_0, ksRadialQuotP114_1, ksRadialQuotP114_2, ksRadialQuotP114_3, ksRadialQuotP114_4, ksRadialQuotP114_5, ksRadialQuotP114_6, ksRadialQuotP114_7]
  refine ⟨by ring, by ring, by ring⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private lemma t_orthogonal_geodesic_odes_kerrSchild
    {M a : ℝ} {U : Set Vec4} {I : Set ℝ} {γ : ℝ → Vec4}
    (hU_open : IsOpen U) (hU_reg : U ⊆ kerrSchildRegDomain4 a)
    (hγ : IsAffineGeodesicOn4 (kerrSchildKerrMetric4 M a) U I γ)
    (hnull : ∀ s ∈ I, quadForm4 (kerrSchildKerrMetric4 M a (γ s))
      (fun μ => deriv (fun u => γ u μ) s) = 0)
    (horth : ∀ s ∈ I, bilinForm4 (kerrSchildKerrMetric4 M a (γ s))
      (stationaryVec4 (γ s)) (fun μ => deriv (fun u => γ u μ) s) = 0)
    {s : ℝ} (hs : s ∈ I) :
    let v : ℝ → Vec4 := fun t μ => deriv (fun u => γ u μ) t
    let p : ℝ → Vec4 := fun t α => ∑ μ : Fin 4, kerrSchildKerrMetric4 M a (γ t) α μ * v t μ
    let r := kerrSchildRadius4 a (γ s)
    let H := kerrSchildProfile4 M a (γ s)
    let l := kerrSchildNullCov4 a (γ s)
    let lp := ksNullPair4 a (γ s) (p s)
    p s 0 = 0 ∧
    v s 0 = H * lp ∧
    v s 1 = p s 1 - H * l 1 * lp ∧
    v s 2 = p s 2 - H * l 2 * lp ∧
    v s 3 = p s 3 - H * l 3 * lp ∧
    (p s 1) ^ 2 + (p s 2) ^ 2 + (p s 3) ^ 2 = H * lp ^ 2 ∧
    HasDerivAt (fun t => kerrSchildAxialMom4 (γ t) (p t)) 0 s ∧
    HasDerivAt (fun t => kerrSchildCarterConst4 a (γ t) (p t)) 0 s ∧
    HasDerivAt (fun t => kerrSchildRadialMom4 a (γ t) (v t))
      (-(r - M) * kerrSchildCarterConst4 a (γ s) (p s) / kerrSchildSigma4 a (γ s)) s := by
  intro v p r H l lp
  have hg : IsSmoothLorentzianMetric4 (kerrSchildKerrMetric4 M a) U :=
    (satisfiesEinsteinVacuum4_kerrSchild_on_open M a hU_open hU_reg).toIsSmoothLorentzianMetric4
  have hham : ∀ t ∈ I,
      (∀ μ : Fin 4, HasDerivAt (fun u => γ u μ) (v t μ) t) ∧
      (∀ μ : Fin 4, v t μ = ∑ ν : Fin 4, (kerrSchildKerrMetric4 M a (γ t))⁻¹ μ ν * p t ν) ∧
      (quadForm4 (kerrSchildKerrMetric4 M a (γ t)) (v t) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, (kerrSchildKerrMetric4 M a (γ t))⁻¹ μ ν * p t μ * p t ν) ∧
      (∀ α : Fin 4,
        HasDerivAt (fun u => p u α)
          (-(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
            pderiv4 α (fun x => (kerrSchildKerrMetric4 M a x)⁻¹ μ ν) (γ t) * p t μ * p t ν) t) :=
    fun t ht => hamilton_eq_of_isAffineGeodesicOn4 hg hγ ht
  have hp0_all : ∀ t ∈ I, p t 0 = 0 := by
    intro t ht
    have ho := horth t ht
    unfold bilinForm4 stationaryVec4 basisVec4 at ho
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul,
      add_zero] at ho
    dsimp only [p]
    simpa only [Fin.sum_univ_four] using ho
  have hv_all : ∀ t ∈ I,
      let Ht := kerrSchildProfile4 M a (γ t)
      let lt := kerrSchildNullCov4 a (γ t)
      let lpt := ksNullPair4 a (γ t) (p t)
      v t 0 = Ht * lpt ∧
      v t 1 = p t 1 - Ht * lt 1 * lpt ∧
      v t 2 = p t 2 - Ht * lt 2 * lpt ∧
      v t 3 = p t 3 - Ht * lt 3 * lpt ∧
      (p t 1) ^ 2 + (p t 2) ^ 2 + (p t 3) ^ 2 = Ht * lpt ^ 2 := by
    intro t ht Ht lt lpt
    have hxt : γ t ∈ kerrSchildRegDomain4 a := hU_reg (hγ.in_domain t ht)
    rcases hham t ht with ⟨_, hv_p, hq_p, _⟩
    have hinv := inv_kerrSchildKerrMetric4 (M := M) hxt
    have hp0t := hp0_all t ht
    have hl0 : lt 0 = 1 := rfl
    have hv0 : v t 0 = Ht * lpt := by
      rw [hv_p 0, hinv]
      simp only [Fin.sum_univ_four, kerrSchildInvMat4, kerrSchildNullVec4, Matrix.of_apply,
        minkowskiMat4_eq_tab4', tab4_zero, tab4_one, tab4_two, tab4_three, Fin.isValue,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, hp0t]
      dsimp only [Ht, lt, lpt, ksNullPair4] at hl0 ⊢
      rw [hl0]; ring
    have hv1 : v t 1 = p t 1 - Ht * lt 1 * lpt := by
      rw [hv_p 1, hinv]
      simp only [Fin.sum_univ_four, kerrSchildInvMat4, kerrSchildNullVec4, Matrix.of_apply,
        minkowskiMat4_eq_tab4', tab4_zero, tab4_one, tab4_two, tab4_three, Fin.isValue,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, hp0t]
      dsimp only [Ht, lt, lpt, ksNullPair4]; ring
    have hv2 : v t 2 = p t 2 - Ht * lt 2 * lpt := by
      rw [hv_p 2, hinv]
      simp only [Fin.sum_univ_four, kerrSchildInvMat4, kerrSchildNullVec4, Matrix.of_apply,
        minkowskiMat4_eq_tab4', tab4_zero, tab4_one, tab4_two, tab4_three, Fin.isValue,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, hp0t]
      dsimp only [Ht, lt, lpt, ksNullPair4]; ring
    have hv3 : v t 3 = p t 3 - Ht * lt 3 * lpt := by
      rw [hv_p 3, hinv]
      simp only [Fin.sum_univ_four, kerrSchildInvMat4, kerrSchildNullVec4, Matrix.of_apply,
        minkowskiMat4_eq_tab4', tab4_zero, tab4_one, tab4_two, tab4_three, Fin.isValue,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, hp0t]
      dsimp only [Ht, lt, lpt, ksNullPair4]; ring
    have hnt : (p t 1) ^ 2 + (p t 2) ^ 2 + (p t 3) ^ 2 = Ht * lpt ^ 2 := by
      have h0 := hnull t ht
      rw [hq_p, hinv] at h0
      simp only [Fin.sum_univ_four, kerrSchildInvMat4, kerrSchildNullVec4, Matrix.of_apply,
        minkowskiMat4_eq_tab4', tab4_zero, tab4_one, tab4_two, tab4_three, Fin.isValue,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, hp0t] at h0
      dsimp only [Ht, lt, lpt, ksNullPair4] at h0 ⊢
      linarith
    exact ⟨hv0, hv1, hv2, hv3, hnt⟩
  rcases hv_all s hs with ⟨hv0, hv1, hv2, hv3, hN0⟩
  rcases hham s hs with ⟨hγ_hd, _, _, hp_hd_raw⟩
  have hxs : γ s ∈ kerrSchildRegDomain4 a := hU_reg (hγ.in_domain s hs)
  have hr_pos : 0 < r := kerrSchildRadius4_pos hxs
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  let ra := r ^ 2 + a ^ 2
  let D := r ^ 4 + a ^ 2 * (γ s 3) ^ 2
  have hra_ne : ra ≠ 0 := ne_of_gt (by dsimp [ra]; positivity)
  have hD_ne : D ≠ 0 := ne_of_gt (kerrSchildDenom_pos hxs)
  have hF_s := kerrSchildRadius4_ellipsoid_eq a (γ s) (le_of_lt hxs.2)
  -- Simplify ṗ_α(s) for α = 1, 2, 3 via kerrSchildInvMat4:
  have hp_hd : ∀ α : Fin 4,
      HasDerivAt (fun u => p u α)
        ((1 / 2 : ℝ) * pderiv4 α (kerrSchildProfile4 M a) (γ s) * lp ^ 2 +
         H * lp * pderiv4 α (fun z => ksNullPair4 a z (p s)) (γ s)) s := by
    intro α
    have hraw := hp_hd_raw α
    have hev_inv : ∀ μ ν : Fin 4,
        (fun x => (kerrSchildKerrMetric4 M a x)⁻¹ μ ν) =ᶠ[nhds (γ s)]
        (fun x => kerrSchildInvMat4 M a x μ ν) := by
      intro μ ν
      filter_upwards [(isOpen_kerrSchildRegDomain4 a).mem_nhds hxs] with x hx
      rw [inv_kerrSchildKerrMetric4 hx]
    have hH_diff : DifferentiableAt ℝ (kerrSchildProfile4 M a) (γ s) :=
      (((contDiffOn_kerrSchildProfile4 M a).contDiffAt
        ((isOpen_kerrSchildRegDomain4 a).mem_nhds hxs)).of_le (by simp)).differentiableAt one_ne_zero
    have hl_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => kerrSchildNullCov4 a z μ) (γ s) :=
      fun μ => (((contDiffOn_kerrSchildNullCov4 a μ).contDiffAt
        ((isOpen_kerrSchildRegDomain4 a).mem_nhds hxs)).of_le (by simp)).differentiableAt one_ne_zero
    have hp0s := hp0_all s hs
    have hsum_eq :
        -(1 / 2 : ℝ) * (∑ μ : Fin 4, ∑ ν : Fin 4,
          pderiv4 α (fun x => (kerrSchildKerrMetric4 M a x)⁻¹ μ ν) (γ s) * p s μ * p s ν) =
        (1 / 2 : ℝ) * pderiv4 α (kerrSchildProfile4 M a) (γ s) * lp ^ 2 +
         H * lp * pderiv4 α (fun z => ksNullPair4 a z (p s)) (γ s) := by
      simp_rw [fun μ ν => pderiv4_eq_of_eventuallyEq (hev_inv μ ν) α]
      have hentry : ∀ (i j : Fin 4), i ≠ 0 → j ≠ 0 →
          pderiv4 α (fun x => kerrSchildInvMat4 M a x i j) (γ s) =
            -(pderiv4 α (kerrSchildProfile4 M a) (γ s) * l i * l j +
              H * (pderiv4 α (fun z => kerrSchildNullCov4 a z i) (γ s) * l j +
                   l i * pderiv4 α (fun z => kerrSchildNullCov4 a z j) (γ s))) := by
        intro i j hi hj
        have heq_fn : (fun x => kerrSchildInvMat4 M a x i j) =
            fun x => minkowskiMat4 i j -
              kerrSchildProfile4 M a x *
                (kerrSchildNullCov4 a x i * kerrSchildNullCov4 a x j) := by
          ext x
          fin_cases i <;> fin_cases j <;>
            first | contradiction | simp [kerrSchildInvMat4, kerrSchildNullVec4, mul_assoc]
        rw [heq_fn,
            pderiv4_sub (differentiableAt_const _)
              (hH_diff.fun_mul ((hl_diff i).fun_mul (hl_diff j))) α,
            pderiv4_const, zero_sub,
            pderiv4_mul hH_diff ((hl_diff i).fun_mul (hl_diff j)) α,
            pderiv4_mul (hl_diff i) (hl_diff j) α]
        dsimp only [H, l]; ring
      have hpair_d :
          pderiv4 α (fun z => ksNullPair4 a z (p s)) (γ s) =
            pderiv4 α (fun z => kerrSchildNullCov4 a z 1) (γ s) * p s 1 +
            pderiv4 α (fun z => kerrSchildNullCov4 a z 2) (γ s) * p s 2 +
            pderiv4 α (fun z => kerrSchildNullCov4 a z 3) (γ s) * p s 3 := by
        unfold ksNullPair4
        have ht1 := (hl_diff 1).fun_mul (differentiableAt_const (p s 1))
        have ht2 := (hl_diff 2).fun_mul (differentiableAt_const (p s 2))
        have ht3 := (hl_diff 3).fun_mul (differentiableAt_const (p s 3))
        rw [pderiv4_add (ht1.fun_add ht2) ht3 α, pderiv4_add ht1 ht2 α,
            pderiv4_mul (hl_diff 1) (differentiableAt_const _) α,
            pderiv4_mul (hl_diff 2) (differentiableAt_const _) α,
            pderiv4_mul (hl_diff 3) (differentiableAt_const _) α]
        simp only [pderiv4_const, mul_zero, add_zero]
      rw [hpair_d]
      simp only [Fin.sum_univ_four, hp0s, mul_zero, zero_mul, zero_add]
      rw [hentry 1 1 (by decide) (by decide), hentry 1 2 (by decide) (by decide),
          hentry 1 3 (by decide) (by decide), hentry 2 1 (by decide) (by decide),
          hentry 2 2 (by decide) (by decide), hentry 2 3 (by decide) (by decide),
          hentry 3 1 (by decide) (by decide), hentry 3 2 (by decide) (by decide),
          hentry 3 3 (by decide) (by decide)]
      dsimp only [lp, ksNullPair4, l]
      ring
    rwa [hsum_eq] at hraw
  rcases pderiv4_kerrSchildProfile4_spatial (M := M) hxs with ⟨hdH1, hdH2, hdH3⟩
  rcases pderiv4_ksNullPair4_spatial hxs (p s) with ⟨hdlp1, hdlp2, hdlp3⟩
  rcases pderiv4_kerrSchildRadius4 hxs with ⟨hdr0, hdr1, hdr2, hdr3⟩
  have hr_diff : DifferentiableAt ℝ (kerrSchildRadius4 a) (γ s) :=
    (((contDiffOn_kerrSchildRadius4 a).contDiffAt
      ((isOpen_kerrSchildRegDomain4 a).mem_nhds hxs)).of_le (by simp)).differentiableAt one_ne_zero
  have hr_hd :
      HasDerivAt (fun t => kerrSchildRadius4 a (γ t))
        (v s 1 * (r ^ 3 * γ s 1 / D) + v s 2 * (r ^ 3 * γ s 2 / D) +
         v s 3 * (r * ra * γ s 3 / D)) s := by
    convert hasDerivAt_comp_vec4_curve hr_diff hγ_hd using 1
    simp only [Fin.sum_univ_four, hdr0, hdr1, hdr2, hdr3, mul_zero, zero_add]
    dsimp only [r, ra, D]
  -- Chain rule for L_z(t), K_cart(t), and Δ(r(t)) * lp(t) - a * L_z(t):
  have hLz_hd :
      HasDerivAt (fun t => kerrSchildAxialMom4 (γ t) (p t))
        ((v s 1 * p s 2 + γ s 1 * ((1 / 2 : ℝ) * pderiv4 2 (kerrSchildProfile4 M a) (γ s) * lp ^ 2 +
            H * lp * pderiv4 2 (fun z => ksNullPair4 a z (p s)) (γ s))) -
         (v s 2 * p s 1 + γ s 2 * ((1 / 2 : ℝ) * pderiv4 1 (kerrSchildProfile4 M a) (γ s) * lp ^ 2 +
            H * lp * pderiv4 1 (fun z => ksNullPair4 a z (p s)) (γ s)))) s := by
    unfold kerrSchildAxialMom4
    exact ((hγ_hd 1).mul (hp_hd 2)).sub ((hγ_hd 2).mul (hp_hd 1))
  rcases ks_poly_identities M a r (γ s 1) (γ s 2) (γ s 3) (p s 1) (p s 2) (p s 3) with
    ⟨hpoly_Lz, hpoly_K, hpoly_R⟩
  have hlp_eq :
      ksNullPair4 a (γ s) (p s) =
        (r * (r * γ s 1 - a * γ s 2) * p s 1 +
         r * (r * γ s 2 + a * γ s 1) * p s 2 +
         ra * γ s 3 * p s 3) / (r * ra) := by
    dsimp only [ksNullPair4, kerrSchildNullCov4, mkVec4_one, mkVec4_two, mkVec4_three, r, ra] at hr_ne hra_ne ⊢
    generalize hRg : (kerrSchildRadius4 a (γ s)) ^ 2 + a ^ 2 = Rg at hra_ne ⊢
    field_simp [hr_ne, hra_ne]
  have hH_eq : kerrSchildProfile4 M a (γ s) = 2 * M * r ^ 3 / D := rfl
  have hl1_eq : kerrSchildNullCov4 a (γ s) 1 = (r * γ s 1 - a * γ s 2) / ra := rfl
  have hl2_eq : kerrSchildNullCov4 a (γ s) 2 = (r * γ s 2 + a * γ s 1) / ra := rfl
  have hl3_eq : kerrSchildNullCov4 a (γ s) 3 = γ s 3 / r := rfl
  have hF_zero :
      r ^ 2 * ((γ s 1) ^ 2 + (γ s 2) ^ 2) + (r ^ 2 + a ^ 2) * (γ s 3) ^ 2 -
        r ^ 2 * (r ^ 2 + a ^ 2) = 0 := by
    dsimp only [r] at hF_s ⊢; linarith [hF_s]
  have hN_num_zero :
      ra ^ 2 * D * ((p s 1) ^ 2 + (p s 2) ^ 2 + (p s 3) ^ 2) -
        2 * M * r * (r * (r * γ s 1 - a * γ s 2) * p s 1 +
          r * (r * γ s 2 + a * γ s 1) * p s 2 + ra * γ s 3 * p s 3) ^ 2 = 0 := by
    rw [hN0, hH_eq, hlp_eq]
    dsimp only [r, ra, D] at hr_ne hra_ne hD_ne ⊢
    generalize hRg : (kerrSchildRadius4 a (γ s)) ^ 2 + a ^ 2 = Rg at hra_ne ⊢
    generalize hDg : (kerrSchildRadius4 a (γ s)) ^ 4 + a ^ 2 * (γ s 3) ^ 2 = Dg at hD_ne ⊢
    field_simp [hr_ne, hra_ne, hD_ne]
    subst hRg hDg; ring
  -- Factored numerator bindings matching `ks_poly_identities` verbatim:
  let lp_num := r * (r * γ s 1 - a * γ s 2) * p s 1 +
    r * (r * γ s 2 + a * γ s 1) * p s 2 + ra * γ s 3 * p s 3
  let xdot1 := ra ^ 2 * D * p s 1 - 2 * M * r ^ 2 * (r * γ s 1 - a * γ s 2) * lp_num
  let xdot2 := ra ^ 2 * D * p s 2 - 2 * M * r ^ 2 * (r * γ s 2 + a * γ s 1) * lp_num
  let xdot3 := ra ^ 2 * D * p s 3 - 2 * M * r * ra * γ s 3 * lp_num
  let rdot_num := r ^ 3 * γ s 1 * xdot1 + r ^ 3 * γ s 2 * xdot2 + r * ra * γ s 3 * xdot3
  let dlp_c := -2 * p s 1 * r ^ 3 * (-a * γ s 2 + r * γ s 1) + p s 1 * r ^ 2 * γ s 1 * ra -
    2 * p s 2 * r ^ 3 * (a * γ s 1 + r * γ s 2) + p s 2 * r ^ 2 * γ s 2 * ra - p s 3 * γ s 3 * ra ^ 2
  let dlp1 := (r * p s 1 + a * p s 2) * ra * D + r * γ s 1 * dlp_c
  let dlp2 := (r * p s 2 - a * p s 1) * ra * D + r * γ s 2 * dlp_c
  let dlp3 := p s 3 * ra * D + γ s 3 * dlp_c
  let pdot1 := M * r ^ 3 * γ s 1 * (3 * a ^ 2 * (γ s 3) ^ 2 - r ^ 4) * ra * lp_num ^ 2 +
    2 * M * r ^ 2 * lp_num * D * dlp1
  let pdot2 := M * r ^ 3 * γ s 2 * (3 * a ^ 2 * (γ s 3) ^ 2 - r ^ 4) * ra * lp_num ^ 2 +
    2 * M * r ^ 2 * lp_num * D * dlp2
  let pdot3 := M * r * γ s 3 * (-2 * a ^ 2 * D + ra * (3 * a ^ 2 * (γ s 3) ^ 2 - r ^ 4)) * ra * lp_num ^ 2 +
    2 * M * r * ra * lp_num * D * dlp3
  have hv1_num : v s 1 = xdot1 / (ra ^ 2 * D) := by
    rw [hv1]; dsimp only [H, l, lp, xdot1, lp_num]; rw [hH_eq, hl1_eq, hlp_eq]
    field_simp [hr_ne, hra_ne, hD_ne]
  have hv2_num : v s 2 = xdot2 / (ra ^ 2 * D) := by
    rw [hv2]; dsimp only [H, l, lp, xdot2, lp_num]; rw [hH_eq, hl2_eq, hlp_eq]
    field_simp [hr_ne, hra_ne, hD_ne]
  have hv3_num : v s 3 = xdot3 / (ra ^ 2 * D) := by
    rw [hv3]; dsimp only [H, l, lp, xdot3, lp_num]; rw [hH_eq, hl3_eq, hlp_eq]
    field_simp [hr_ne, hra_ne, hD_ne]
  let rdot := v s 1 * (r ^ 3 * γ s 1 / D) + v s 2 * (r ^ 3 * γ s 2 / D) +
    v s 3 * (r * ra * γ s 3 / D)
  let pd1 := (1 / 2 : ℝ) * pderiv4 1 (kerrSchildProfile4 M a) (γ s) * lp ^ 2 +
    H * lp * pderiv4 1 (fun z => ksNullPair4 a z (p s)) (γ s)
  let pd2 := (1 / 2 : ℝ) * pderiv4 2 (kerrSchildProfile4 M a) (γ s) * lp ^ 2 +
    H * lp * pderiv4 2 (fun z => ksNullPair4 a z (p s)) (γ s)
  let pd3 := (1 / 2 : ℝ) * pderiv4 3 (kerrSchildProfile4 M a) (γ s) * lp ^ 2 +
    H * lp * pderiv4 3 (fun z => ksNullPair4 a z (p s)) (γ s)
  have hrdot_num : rdot = rdot_num / (ra ^ 2 * D ^ 2) := by
    dsimp only [rdot, rdot_num]; rw [hv1_num, hv2_num, hv3_num]
    field_simp [hra_ne, hD_ne]
  have hdlp1' : pderiv4 1 (fun z => ksNullPair4 a z (p s)) (γ s) = dlp1 / (ra ^ 2 * D) := hdlp1
  have hdlp2' : pderiv4 2 (fun z => ksNullPair4 a z (p s)) (γ s) = dlp2 / (ra ^ 2 * D) := hdlp2
  have hdlp3' : pderiv4 3 (fun z => ksNullPair4 a z (p s)) (γ s) = dlp3 / (r * ra * D) := hdlp3
  have hdH1' : pderiv4 1 (kerrSchildProfile4 M a) (γ s) =
      2 * M * r ^ 5 * γ s 1 * (3 * a ^ 2 * (γ s 3) ^ 2 - r ^ 4) / D ^ 3 := hdH1
  have hdH2' : pderiv4 2 (kerrSchildProfile4 M a) (γ s) =
      2 * M * r ^ 5 * γ s 2 * (3 * a ^ 2 * (γ s 3) ^ 2 - r ^ 4) / D ^ 3 := hdH2
  have hdH3' : pderiv4 3 (kerrSchildProfile4 M a) (γ s) =
      2 * M * r ^ 3 * γ s 3 * (-2 * a ^ 2 * D + ra * (3 * a ^ 2 * (γ s 3) ^ 2 - r ^ 4)) / D ^ 3 := hdH3
  have hlp_num : lp = lp_num / (r * ra) := hlp_eq
  have hH_num : H = 2 * M * r ^ 3 / D := hH_eq
  have hpd1_num : pd1 = pdot1 / (ra ^ 3 * D ^ 3) := by
    dsimp only [pd1, pdot1]; rw [hdH1', hdlp1', hH_num, hlp_num]
    field_simp [hr_ne, hra_ne, hD_ne]
  have hpd2_num : pd2 = pdot2 / (ra ^ 3 * D ^ 3) := by
    dsimp only [pd2, pdot2]; rw [hdH2', hdlp2', hH_num, hlp_num]
    field_simp [hr_ne, hra_ne, hD_ne]
  have hpd3_num : pd3 = pdot3 / (ra ^ 3 * D ^ 3) := by
    dsimp only [pd3, pdot3]; rw [hdH3', hdlp3', hH_num, hlp_num]
    field_simp [hr_ne, hra_ne, hD_ne]
  have hLz_zero :
      ((v s 1 * p s 2 + γ s 1 * ((1 / 2 : ℝ) * pderiv4 2 (kerrSchildProfile4 M a) (γ s) * lp ^ 2 +
          H * lp * pderiv4 2 (fun z => ksNullPair4 a z (p s)) (γ s))) -
       (v s 2 * p s 1 + γ s 2 * ((1 / 2 : ℝ) * pderiv4 1 (kerrSchildProfile4 M a) (γ s) * lp ^ 2 +
          H * lp * pderiv4 1 (fun z => ksNullPair4 a z (p s)) (γ s)))) = 0 := by
    change (v s 1 * p s 2 + γ s 1 * pd2) - (v s 2 * p s 1 + γ s 2 * pd1) = 0
    rw [hv1_num, hv2_num, hpd1_num, hpd2_num]
    have hfrac :
        (xdot1 / (ra ^ 2 * D) * p s 2 + γ s 1 * (pdot2 / (ra ^ 3 * D ^ 3))) -
          (xdot2 / (ra ^ 2 * D) * p s 1 + γ s 2 * (pdot1 / (ra ^ 3 * D ^ 3))) =
        (ra * D ^ 2 * (xdot1 * p s 2 - xdot2 * p s 1) + γ s 1 * pdot2 - γ s 2 * pdot1) /
          (ra ^ 3 * D ^ 3) := by
      field_simp [hra_ne, hD_ne]; ring
    have hpLz : ra * D ^ 2 * (xdot1 * p s 2 - xdot2 * p s 1) + γ s 1 * pdot2 - γ s 2 * pdot1 = 0 :=
      hpoly_Lz
    rw [hfrac, hpLz, zero_div]
  rw [hLz_zero] at hLz_hd
  -- Derivative of K_cart(t):
  have hp_sq_hd :
      HasDerivAt (fun t => (p t 1) ^ 2 + (p t 2) ^ 2 + (p t 3) ^ 2)
        (2 * p s 1 * pd1 + 2 * p s 2 * pd2 + 2 * p s 3 * pd3) s := by
    have h1 : HasDerivAt (fun t => (p t 1) ^ 2) (2 * p s 1 * pd1) s := by
      convert (hp_hd 1).pow 2 using 1; dsimp only [pd1]; ring
    have h2 : HasDerivAt (fun t => (p t 2) ^ 2) (2 * p s 2 * pd2) s := by
      convert (hp_hd 2).pow 2 using 1; dsimp only [pd2]; ring
    have h3 : HasDerivAt (fun t => (p t 3) ^ 2) (2 * p s 3 * pd3) s := by
      convert (hp_hd 3).pow 2 using 1; dsimp only [pd3]; ring
    exact (h1.add h2).add h3
  have hp12_sq_hd :
      HasDerivAt (fun t => (p t 1) ^ 2 + (p t 2) ^ 2)
        (2 * p s 1 * pd1 + 2 * p s 2 * pd2) s := by
    have h1 : HasDerivAt (fun t => (p t 1) ^ 2) (2 * p s 1 * pd1) s := by
      convert (hp_hd 1).pow 2 using 1; dsimp only [pd1]; ring
    have h2 : HasDerivAt (fun t => (p t 2) ^ 2) (2 * p s 2 * pd2) s := by
      convert (hp_hd 2).pow 2 using 1; dsimp only [pd2]; ring
    exact h1.add h2
  have hxp_hd :
      HasDerivAt (fun t => γ t 1 * p t 1 + γ t 2 * p t 2 + γ t 3 * p t 3)
        ((v s 1 * p s 1 + γ s 1 * pd1) + (v s 2 * p s 2 + γ s 2 * pd2) +
         (v s 3 * p s 3 + γ s 3 * pd3)) s :=
    (((hγ_hd 1).mul (hp_hd 1)).add ((hγ_hd 2).mul (hp_hd 2))).add ((hγ_hd 3).mul (hp_hd 3))
  have hr2_hd : HasDerivAt (fun t => (kerrSchildRadius4 a (γ t)) ^ 2) (2 * r * rdot) s := by
    convert hr_hd.pow 2 using 1; dsimp only [r, rdot]; ring
  have hK_hd :
      HasDerivAt (fun t => kerrSchildCarterConst4 a (γ t) (p t))
        ((2 * r * rdot * ((p s 1) ^ 2 + (p s 2) ^ 2 + (p s 3) ^ 2) +
          r ^ 2 * (2 * p s 1 * pd1 + 2 * p s 2 * pd2 + 2 * p s 3 * pd3)) +
         a ^ 2 * (2 * p s 1 * pd1 + 2 * p s 2 * pd2) -
         2 * (γ s 1 * p s 1 + γ s 2 * p s 2 + γ s 3 * p s 3) *
           ((v s 1 * p s 1 + γ s 1 * pd1) + (v s 2 * p s 2 + γ s 2 * pd2) +
            (v s 3 * p s 3 + γ s 3 * pd3))) s := by
    unfold kerrSchildCarterConst4
    have hxp2 : HasDerivAt (fun t => (γ t 1 * p t 1 + γ t 2 * p t 2 + γ t 3 * p t 3) ^ 2)
        (2 * (γ s 1 * p s 1 + γ s 2 * p s 2 + γ s 3 * p s 3) *
          ((v s 1 * p s 1 + γ s 1 * pd1) + (v s 2 * p s 2 + γ s 2 * pd2) +
           (v s 3 * p s 3 + γ s 3 * pd3))) s := by
      convert hxp_hd.pow 2 using 1; ring
    exact ((hr2_hd.mul hp_sq_hd).add (hp12_sq_hd.const_mul (a ^ 2))).sub hxp2
  have hK_zero :
      ((2 * r * rdot * ((p s 1) ^ 2 + (p s 2) ^ 2 + (p s 3) ^ 2) +
        r ^ 2 * (2 * p s 1 * pd1 + 2 * p s 2 * pd2 + 2 * p s 3 * pd3)) +
       a ^ 2 * (2 * p s 1 * pd1 + 2 * p s 2 * pd2) -
       2 * (γ s 1 * p s 1 + γ s 2 * p s 2 + γ s 3 * p s 3) *
         ((v s 1 * p s 1 + γ s 1 * pd1) + (v s 2 * p s 2 + γ s 2 * pd2) +
          (v s 3 * p s 3 + γ s 3 * pd3))) = 0 := by
    have hpoly_K0 :
        2 * r * ra * D * rdot_num * ((p s 1) ^ 2 + (p s 2) ^ 2 + (p s 3) ^ 2) +
        r ^ 2 * (2 * p s 1 * pdot1 + 2 * p s 2 * pdot2 + 2 * p s 3 * pdot3) +
        a ^ 2 * (2 * p s 1 * pdot1 + 2 * p s 2 * pdot2) -
        2 * (γ s 1 * p s 1 + γ s 2 * p s 2 + γ s 3 * p s 3) *
          (ra * D ^ 2 * (xdot1 * p s 1 + xdot2 * p s 2 + xdot3 * p s 3) +
           γ s 1 * pdot1 + γ s 2 * pdot2 + γ s 3 * pdot3) = 0 := by
      have hpK := hpoly_K
      dsimp only [r, ra, D] at hF_zero hN_num_zero
      rw [hF_zero, hN_num_zero] at hpK
      simp only [mul_zero, sub_zero] at hpK
      exact hpK
    rw [hrdot_num, hv1_num, hv2_num, hv3_num, hpd1_num, hpd2_num, hpd3_num]
    have hfrac :
        ((2 * r * (rdot_num / (ra ^ 2 * D ^ 2)) * ((p s 1) ^ 2 + (p s 2) ^ 2 + (p s 3) ^ 2) +
          r ^ 2 * (2 * p s 1 * (pdot1 / (ra ^ 3 * D ^ 3)) + 2 * p s 2 * (pdot2 / (ra ^ 3 * D ^ 3)) +
            2 * p s 3 * (pdot3 / (ra ^ 3 * D ^ 3)))) +
         a ^ 2 * (2 * p s 1 * (pdot1 / (ra ^ 3 * D ^ 3)) + 2 * p s 2 * (pdot2 / (ra ^ 3 * D ^ 3))) -
         2 * (γ s 1 * p s 1 + γ s 2 * p s 2 + γ s 3 * p s 3) *
           ((xdot1 / (ra ^ 2 * D) * p s 1 + γ s 1 * (pdot1 / (ra ^ 3 * D ^ 3))) +
            (xdot2 / (ra ^ 2 * D) * p s 2 + γ s 2 * (pdot2 / (ra ^ 3 * D ^ 3))) +
            (xdot3 / (ra ^ 2 * D) * p s 3 + γ s 3 * (pdot3 / (ra ^ 3 * D ^ 3))))) =
        (2 * r * ra * D * rdot_num * ((p s 1) ^ 2 + (p s 2) ^ 2 + (p s 3) ^ 2) +
         r ^ 2 * (2 * p s 1 * pdot1 + 2 * p s 2 * pdot2 + 2 * p s 3 * pdot3) +
         a ^ 2 * (2 * p s 1 * pdot1 + 2 * p s 2 * pdot2) -
         2 * (γ s 1 * p s 1 + γ s 2 * p s 2 + γ s 3 * p s 3) *
           (ra * D ^ 2 * (xdot1 * p s 1 + xdot2 * p s 2 + xdot3 * p s 3) +
            γ s 1 * pdot1 + γ s 2 * pdot2 + γ s 3 * pdot3)) / (ra ^ 3 * D ^ 3) := by
      field_simp [hra_ne, hD_ne]; ring
    rw [hfrac, hpoly_K0, zero_div]
  rw [hK_zero] at hK_hd
  -- Derivative of R_mom(t) = Δ(r(t)) * lp(t) - a * L_z(t):
  have hl_curve_hd : ∀ (i : Fin 4), i ≠ 0 →
      HasDerivAt (fun t => kerrSchildNullCov4 a (γ t) i)
        (v s 1 * pderiv4 1 (fun z => kerrSchildNullCov4 a z i) (γ s) +
         v s 2 * pderiv4 2 (fun z => kerrSchildNullCov4 a z i) (γ s) +
         v s 3 * pderiv4 3 (fun z => kerrSchildNullCov4 a z i) (γ s)) s := by
    intro i hi
    have hli_diff : DifferentiableAt ℝ (fun z => kerrSchildNullCov4 a z i) (γ s) :=
      (((contDiffOn_kerrSchildNullCov4 a i).contDiffAt
        ((isOpen_kerrSchildRegDomain4 a).mem_nhds hxs)).of_le (by simp)).differentiableAt one_ne_zero
    have hp0_li : pderiv4 0 (fun z => kerrSchildNullCov4 a z i) (γ s) = 0 := by
      refine pderiv4_eq_zero_of_indep hli_diff fun t => ?_
      unfold kerrSchildNullCov4 kerrSchildRadius4 kerrSchildRadiusSq4
      fin_cases i <;> first | contradiction | simp
    convert hasDerivAt_comp_vec4_curve hli_diff hγ_hd using 1
    simp only [Fin.sum_univ_four, hp0_li, mul_zero, zero_add]
  have hlp_hd :
      HasDerivAt (fun t => ksNullPair4 a (γ t) (p t))
        (v s 1 * pderiv4 1 (fun z => ksNullPair4 a z (p s)) (γ s) +
         v s 2 * pderiv4 2 (fun z => ksNullPair4 a z (p s)) (γ s) +
         v s 3 * pderiv4 3 (fun z => ksNullPair4 a z (p s)) (γ s) +
         (l 1 * pd1 + l 2 * pd2 + l 3 * pd3)) s := by
    have hl_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => kerrSchildNullCov4 a z μ) (γ s) :=
      fun μ => (((contDiffOn_kerrSchildNullCov4 a μ).contDiffAt
        ((isOpen_kerrSchildRegDomain4 a).mem_nhds hxs)).of_le (by simp)).differentiableAt one_ne_zero
    have hpair_d : ∀ k : Fin 4,
        pderiv4 k (fun z => ksNullPair4 a z (p s)) (γ s) =
          pderiv4 k (fun z => kerrSchildNullCov4 a z 1) (γ s) * p s 1 +
          pderiv4 k (fun z => kerrSchildNullCov4 a z 2) (γ s) * p s 2 +
          pderiv4 k (fun z => kerrSchildNullCov4 a z 3) (γ s) * p s 3 := by
      intro k
      unfold ksNullPair4
      have ht1 := (hl_diff 1).fun_mul (differentiableAt_const (p s 1))
      have ht2 := (hl_diff 2).fun_mul (differentiableAt_const (p s 2))
      have ht3 := (hl_diff 3).fun_mul (differentiableAt_const (p s 3))
      rw [pderiv4_add (ht1.fun_add ht2) ht3 k, pderiv4_add ht1 ht2 k,
          pderiv4_mul (hl_diff 1) (differentiableAt_const _) k,
          pderiv4_mul (hl_diff 2) (differentiableAt_const _) k,
          pderiv4_mul (hl_diff 3) (differentiableAt_const _) k]
      simp only [pderiv4_const, mul_zero, add_zero]
    rw [hpair_d 1, hpair_d 2, hpair_d 3]
    have hraw := (((hl_curve_hd 1 (by decide)).mul (hp_hd 1)).add
      ((hl_curve_hd 2 (by decide)).mul (hp_hd 2))).add
      ((hl_curve_hd 3 (by decide)).mul (hp_hd 3))
    unfold ksNullPair4
    convert hraw using 1
    dsimp only [l, pd1, pd2, pd3]
    ring
  have hDelta_hd :
      HasDerivAt (fun t => (kerrSchildRadius4 a (γ t)) ^ 2 - 2 * M * kerrSchildRadius4 a (γ t) + a ^ 2)
        ((2 * r - 2 * M) * rdot) s := by
    convert (hr2_hd.sub (hr_hd.const_mul (2 * M))).add_const (a ^ 2) using 1
    dsimp only [rdot]; ring
  have hR_alt_hd :
      HasDerivAt
        (fun t => ((kerrSchildRadius4 a (γ t)) ^ 2 - 2 * M * kerrSchildRadius4 a (γ t) + a ^ 2) *
          ksNullPair4 a (γ t) (p t) - a * kerrSchildAxialMom4 (γ t) (p t))
        (((2 * r - 2 * M) * rdot) * lp +
         (r ^ 2 - 2 * M * r + a ^ 2) *
           (v s 1 * pderiv4 1 (fun z => ksNullPair4 a z (p s)) (γ s) +
            v s 2 * pderiv4 2 (fun z => ksNullPair4 a z (p s)) (γ s) +
            v s 3 * pderiv4 3 (fun z => ksNullPair4 a z (p s)) (γ s) +
            (l 1 * pd1 + l 2 * pd2 + l 3 * pd3))) s := by
    convert ((hDelta_hd.mul hlp_hd).sub (hLz_hd.const_mul a)) using 1
    dsimp only [r, lp]; ring
  have hR_val_eq :
      (((2 * r - 2 * M) * rdot) * lp +
       (r ^ 2 - 2 * M * r + a ^ 2) *
         (v s 1 * pderiv4 1 (fun z => ksNullPair4 a z (p s)) (γ s) +
          v s 2 * pderiv4 2 (fun z => ksNullPair4 a z (p s)) (γ s) +
          v s 3 * pderiv4 3 (fun z => ksNullPair4 a z (p s)) (γ s) +
          (l 1 * pd1 + l 2 * pd2 + l 3 * pd3))) =
      -(r - M) * kerrSchildCarterConst4 a (γ s) (p s) / kerrSchildSigma4 a (γ s) := by
    let Δ := r ^ 2 - 2 * M * r + a ^ 2
    let Kcart := kerrSchildCarterConst4 a (γ s) (p s)
    have hpoly_R0 :
        (2 * r - 2 * M) * ra * D * rdot_num * lp_num +
        Δ * D * (r * dlp1 * xdot1 + r * dlp2 * xdot2 + ra * dlp3 * xdot3) +
        Δ * (r * (r * γ s 1 - a * γ s 2) * pdot1 + r * (r * γ s 2 + a * γ s 1) * pdot2 +
          ra * γ s 3 * pdot3) +
        (r - M) * r ^ 3 * ra ^ 4 * D ^ 2 * Kcart = 0 := by
      have hpR := hpoly_R
      dsimp only [r, ra, D] at hF_zero hN_num_zero
      rw [hF_zero, hN_num_zero] at hpR
      simp only [mul_zero, sub_zero] at hpR
      exact hpR
    have hSig_eq : kerrSchildSigma4 a (γ s) = D / r ^ 2 := rfl
    have hl1' : l 1 = (r * γ s 1 - a * γ s 2) / ra := hl1_eq
    have hl2' : l 2 = (r * γ s 2 + a * γ s 1) / ra := hl2_eq
    have hl3' : l 3 = γ s 3 / r := hl3_eq
    rw [← sub_eq_zero, hSig_eq]
    change (((2 * r - 2 * M) * rdot) * lp +
      Δ * (v s 1 * pderiv4 1 (fun z => ksNullPair4 a z (p s)) (γ s) +
           v s 2 * pderiv4 2 (fun z => ksNullPair4 a z (p s)) (γ s) +
           v s 3 * pderiv4 3 (fun z => ksNullPair4 a z (p s)) (γ s) +
           (l 1 * pd1 + l 2 * pd2 + l 3 * pd3))) -
      (-(r - M) * Kcart / (D / r ^ 2)) = 0
    rw [hrdot_num, hlp_num, hv1_num, hv2_num, hv3_num, hdlp1', hdlp2', hdlp3',
        hl1', hl2', hl3', hpd1_num, hpd2_num, hpd3_num]
    have hfrac :
        (((2 * r - 2 * M) * (rdot_num / (ra ^ 2 * D ^ 2))) * (lp_num / (r * ra)) +
         Δ * (xdot1 / (ra ^ 2 * D) * (dlp1 / (ra ^ 2 * D)) +
              xdot2 / (ra ^ 2 * D) * (dlp2 / (ra ^ 2 * D)) +
              xdot3 / (ra ^ 2 * D) * (dlp3 / (r * ra * D)) +
              ((r * γ s 1 - a * γ s 2) / ra * (pdot1 / (ra ^ 3 * D ^ 3)) +
               (r * γ s 2 + a * γ s 1) / ra * (pdot2 / (ra ^ 3 * D ^ 3)) +
               (γ s 3 / r) * (pdot3 / (ra ^ 3 * D ^ 3))))) -
         (-(r - M) * Kcart / (D / r ^ 2)) =
        ((2 * r - 2 * M) * ra * D * rdot_num * lp_num +
         Δ * D * (r * dlp1 * xdot1 + r * dlp2 * xdot2 + ra * dlp3 * xdot3) +
         Δ * (r * (r * γ s 1 - a * γ s 2) * pdot1 + r * (r * γ s 2 + a * γ s 1) * pdot2 +
           ra * γ s 3 * pdot3) +
         (r - M) * r ^ 3 * ra ^ 4 * D ^ 2 * Kcart) / (r * ra ^ 4 * D ^ 3) := by
      field_simp [hr_ne, hra_ne, hD_ne]; ring
    rw [hfrac, hpoly_R0, zero_div]
  rw [hR_val_eq] at hR_alt_hd
  have hev_R :
      (fun t => ((kerrSchildRadius4 a (γ t)) ^ 2 - 2 * M * kerrSchildRadius4 a (γ t) + a ^ 2) *
        ksNullPair4 a (γ t) (p t) - a * kerrSchildAxialMom4 (γ t) (p t)) =ᶠ[nhds s]
      (fun t => kerrSchildRadialMom4 a (γ t) (v t)) := by
    filter_upwards [hγ.open_interval.mem_nhds hs] with t ht
    have hxt : γ t ∈ kerrSchildRegDomain4 a := hU_reg (hγ.in_domain t ht)
    rcases hv_all t ht with ⟨hvt0, hvt1, hvt2, hvt3, _⟩
    have hveq : v t = mkVec4 (kerrSchildProfile4 M a (γ t) * ksNullPair4 a (γ t) (p t))
        (p t 1 - kerrSchildProfile4 M a (γ t) * kerrSchildNullCov4 a (γ t) 1 * ksNullPair4 a (γ t) (p t))
        (p t 2 - kerrSchildProfile4 M a (γ t) * kerrSchildNullCov4 a (γ t) 2 * ksNullPair4 a (γ t) (p t))
        (p t 3 - kerrSchildProfile4 M a (γ t) * kerrSchildNullCov4 a (γ t) 3 * ksNullPair4 a (γ t) (p t)) := by
      ext μ; fin_cases μ <;> simp [hvt0, hvt1, hvt2, hvt3]
    rw [hveq, (kerrSchild_radialMom_and_carter_sep (M := M) hxt).1]
  exact ⟨hp0_all s hs, hv0, hv1, hv2, hv3, hN0, hLz_hd, hK_hd,
    hR_alt_hd.congr_of_eventuallyEq hev_R.symm⟩

/-! ### 3. Unconditional orthogonal nontrapping (`NT`) on 4D extremal Kerr (`|a| = M > 0`) -/

private lemma eq_on_ordConnected_of_hasDerivAt_zero {I : Set ℝ} {f : ℝ → ℝ}
    (hI_conn : OrdConnected I) (hf : ∀ s ∈ I, HasDerivAt f 0 s)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    f s₁ = f s₂ := by
  have hlt_case : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a < b → f a = f b := by
    intro a b ha hb hab
    have hsub : Set.Icc a b ⊆ I := hI_conn.out ha hb
    have hcont : ContinuousOn f (Set.Icc a b) :=
      fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hab hcont
      (fun x hx => hf x (hsub ⟨le_of_lt hx.1, le_of_lt hx.2⟩)) with ⟨c, _, hc⟩
    have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    have h0 : f b - f a = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact hlt_case hs₁ hs₂ hlt
  · rfl
  · exact (hlt_case hs₂ hs₁ hgt).symm

private lemma extremalKerrExterior_sub_ambient {M : ℝ} :
    extremalKerrExterior3 M ⊆ extremalKerrAmbient3 M := by
  intro q hq
  change (3 / 4 : ℝ) < ((q 0) ^ 2 + (q 1) ^ 2) / (2 * M ^ 2) + (q 2) ^ 2 / M ^ 2
  have h1 : (1 : ℝ) < ((q 0) ^ 2 + (q 1) ^ 2) / (2 * M ^ 2) + (q 2) ^ 2 / M ^ 2 := hq
  linarith

private lemma isOpen_extremalKerrAmbient3 (M : ℝ) :
    IsOpen (extremalKerrAmbient3 M) := by
  unfold extremalKerrAmbient3
  have hc : Continuous (fun q : Vec3 => ((q 0) ^ 2 + (q 1) ^ 2) / (2 * M ^ 2) + (q 2) ^ 2 / M ^ 2) :=
    (((((coordCLM3 0).continuous).pow 2).add
      (((coordCLM3 1).continuous).pow 2)).div_const (2 * M ^ 2)).add
      ((((coordCLM3 2).continuous).pow 2).div_const (M ^ 2))
  exact isOpen_Ioi.preimage hc

private lemma isOpen_extremalKerrExterior3 (M : ℝ) :
    IsOpen (extremalKerrExterior3 M) := by
  unfold extremalKerrExterior3
  have hc : Continuous (fun q : Vec3 => ((q 0) ^ 2 + (q 1) ^ 2) / (2 * M ^ 2) + (q 2) ^ 2 / M ^ 2) :=
    (((((coordCLM3 0).continuous).pow 2).add
      (((coordCLM3 1).continuous).pow 2)).div_const (2 * M ^ 2)).add
      ((((coordCLM3 2).continuous).pow 2).div_const (M ^ 2))
  exact isOpen_Ioi.preimage hc

private lemma radius_gt_M_of_extremalKerrExterior {M a : ℝ}
    (hM : 0 < M) (ha : |a| = M) {x : Vec4}
    (hx : x ∈ stationaryCylinder4 (extremalKerrExterior3 M)) :
    x ∈ kerrSchildRegDomain4 a ∧ M < kerrSchildRadius4 a x := by
  have ha2 : a ^ 2 = M ^ 2 := by rw [← sq_abs, ha]
  have hamb : x ∈ stationaryCylinder4 (extremalKerrAmbient3 M) :=
    extremalKerrExterior_sub_ambient hx
  have hreg : x ∈ kerrSchildRegDomain4 a :=
    (extremalKerrAmbient_sub_kerrSchildRegDomain4 hM ha hamb).1
  have hcmp := (kerrSchildRadius4_cmp_ellipsoid hM hreg).2
  have hE : 1 < ((x 1) ^ 2 + (x 2) ^ 2) / (M ^ 2 + a ^ 2) + (x 3) ^ 2 / M ^ 2 := by
    rw [ha2, show M ^ 2 + M ^ 2 = 2 * M ^ 2 by ring]
    exact hx
  exact ⟨hreg, hcmp.mp hE⟩

private lemma continuous_spatialProj4 : Continuous spatialProj4 :=
  continuous_pi fun i : Fin 3 => (coordCLM4 i.succ).continuous

set_option maxHeartbeats 800000 in
/-- Every 4D extremal Kerr exterior (`M > 0`, `|a| = M`) unconditionally satisfies Radu's
orthogonal nontrapping property (`NT`, `arXiv:2609.23872v3`, Assumption `NT`, p. 5). -/
theorem extremal_kerr_orthogonal_nontrapping
    {M a : ℝ} (hM : 0 < M) (ha : |a| = M) :
    SatisfiesOrthogonalNontrapping4 (kerrSchildKerrMetric4 M a) (extremalKerrExterior3 M) := by
  have ha2 : a ^ 2 = M ^ 2 := by rw [← sq_abs, ha]
  intro I γ hγ ⟨K, hK_compact, hKQ, hγK⟩
  let E := stationaryCylinder4 (extremalKerrExterior3 M)
  have hE_open : IsOpen E :=
    (isOpen_extremalKerrExterior3 M).preimage continuous_spatialProj4
  have hE_reg : E ⊆ kerrSchildRegDomain4 a :=
    fun x hx => (radius_gt_M_of_extremalKerrExterior hM ha hx).1
  have hg_E : IsSmoothLorentzianMetric4 (kerrSchildKerrMetric4 M a) E :=
    (satisfiesEinsteinVacuum4_kerrSchild_on_open M a hE_open hE_reg).toIsSmoothLorentzianMetric4
  let v : ℝ → Vec4 := fun t μ => deriv (fun u => γ u μ) t
  let p : ℝ → Vec4 := fun t α => ∑ μ : Fin 4, kerrSchildKerrMetric4 M a (γ t) α μ * v t μ
  have hodes : ∀ s ∈ I,
      let r := kerrSchildRadius4 a (γ s)
      let H := kerrSchildProfile4 M a (γ s)
      let l := kerrSchildNullCov4 a (γ s)
      let lp := ksNullPair4 a (γ s) (p s)
      p s 0 = 0 ∧
      v s 0 = H * lp ∧
      v s 1 = p s 1 - H * l 1 * lp ∧
      v s 2 = p s 2 - H * l 2 * lp ∧
      v s 3 = p s 3 - H * l 3 * lp ∧
      (p s 1) ^ 2 + (p s 2) ^ 2 + (p s 3) ^ 2 = H * lp ^ 2 ∧
      HasDerivAt (fun t => kerrSchildAxialMom4 (γ t) (p t)) 0 s ∧
      HasDerivAt (fun t => kerrSchildCarterConst4 a (γ t) (p t)) 0 s ∧
      HasDerivAt (fun t => kerrSchildRadialMom4 a (γ t) (v t))
        (-(r - M) * kerrSchildCarterConst4 a (γ s) (p s) / kerrSchildSigma4 a (γ s)) s :=
    fun s hs => t_orthogonal_geodesic_odes_kerrSchild hE_open hE_reg hγ.maximal_geodesic.1
      hγ.null_tangent hγ.orthogonal_T hs
  rcases hγ.maximal_geodesic.1.nonconstant with ⟨s₀, hs₀, hv_ne⟩
  have hLz_const : ∀ s ∈ I, kerrSchildAxialMom4 (γ s) (p s) = kerrSchildAxialMom4 (γ s₀) (p s₀) :=
    fun s hs => eq_on_ordConnected_of_hasDerivAt_zero hγ.maximal_geodesic.1.connected_interval
      (fun t ht => (hodes t ht).2.2.2.2.2.2.1) hs hs₀
  have hK_const : ∀ s ∈ I,
      kerrSchildCarterConst4 a (γ s) (p s) = kerrSchildCarterConst4 a (γ s₀) (p s₀) :=
    fun s hs => eq_on_ordConnected_of_hasDerivAt_zero hγ.maximal_geodesic.1.connected_interval
      (fun t ht => (hodes t ht).2.2.2.2.2.2.2.1) hs hs₀
  let L₀ := kerrSchildAxialMom4 (γ s₀) (p s₀)
  let K₀ := kerrSchildCarterConst4 a (γ s₀) (p s₀)
  have hxs₀ : γ s₀ ∈ kerrSchildRegDomain4 a :=
    hE_reg (hγ.maximal_geodesic.1.in_domain s₀ hs₀)
  have hrM₀ : M < kerrSchildRadius4 a (γ s₀) :=
    (radius_gt_M_of_extremalKerrExterior hM ha (hγ.maximal_geodesic.1.in_domain s₀ hs₀)).2
  have hL₀_ne : L₀ ≠ 0 := by
    intro hL0
    rcases hodes s₀ hs₀ with ⟨hp0_0, hv0_0, hv1_0, hv2_0, hv3_0, hN_0, _, _, _⟩
    have hveq0 : v s₀ = mkVec4 (kerrSchildProfile4 M a (γ s₀) * ksNullPair4 a (γ s₀) (p s₀))
        (p s₀ 1 - kerrSchildProfile4 M a (γ s₀) * kerrSchildNullCov4 a (γ s₀) 1 * ksNullPair4 a (γ s₀) (p s₀))
        (p s₀ 2 - kerrSchildProfile4 M a (γ s₀) * kerrSchildNullCov4 a (γ s₀) 2 * ksNullPair4 a (γ s₀) (p s₀))
        (p s₀ 3 - kerrSchildProfile4 M a (γ s₀) * kerrSchildNullCov4 a (γ s₀) 3 * ksNullPair4 a (γ s₀) (p s₀)) := by
      ext μ; fin_cases μ <;> simp [hv0_0, hv1_0, hv2_0, hv3_0]
    rcases kerrSchild_radialMom_and_carter_sep (M := M) (p := p s₀) hxs₀ with ⟨_, hsep2, hsep3⟩
    rw [← hveq0] at hsep3
    have hN_sub : (p s₀ 1) ^ 2 + (p s₀ 2) ^ 2 + (p s₀ 3) ^ 2 -
        kerrSchildProfile4 M a (γ s₀) * (ksNullPair4 a (γ s₀) (p s₀)) ^ 2 = 0 := by linarith [hN_0]
    have hDelta0 : (kerrSchildRadius4 a (γ s₀)) ^ 2 - 2 * M * kerrSchildRadius4 a (γ s₀) + a ^ 2 =
        (kerrSchildRadius4 a (γ s₀) - M) ^ 2 := by rw [ha2]; ring
    rw [hN_sub, mul_zero, zero_add, hDelta0, show kerrSchildAxialMom4 (γ s₀) (p s₀) = L₀ from rfl,
      hL0, zero_pow two_ne_zero, mul_zero] at hsep3
    have hK_nn : 0 ≤ K₀ :=
      le_trans (sq_nonneg L₀) (kerrSchildAxialMom4_sq_le_carterConst4 hxs₀ (p s₀))
    have hd_pos : 0 < (kerrSchildRadius4 a (γ s₀) - M) ^ 2 := sq_pos_of_pos (by linarith)
    have hK0_z : K₀ = 0 := by
      dsimp only [K₀] at hK_nn ⊢
      nlinarith [sq_nonneg (kerrSchildRadialMom4 a (γ s₀) (v s₀))]
    rw [hN_sub, mul_zero, hDelta0, show kerrSchildCarterConst4 a (γ s₀) (p s₀) = K₀ from rfl,
      hK0_z, zero_add, show kerrSchildAxialMom4 (γ s₀) (p s₀) = L₀ from rfl, hL0, mul_zero,
      sub_zero] at hsep2
    have hlp0_z : ksNullPair4 a (γ s₀) (p s₀) = 0 := by
      have := (mul_eq_zero.mp hsep2).resolve_left (ne_of_gt hd_pos)
      exact sq_eq_zero_iff.mp this
    rw [hlp0_z] at hN_0 hv0_0 hv1_0 hv2_0 hv3_0
    simp only [zero_pow two_ne_zero, mul_zero, sub_zero] at hN_0 hv0_0 hv1_0 hv2_0 hv3_0
    have hp1_z : p s₀ 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p s₀ 2), sq_nonneg (p s₀ 3)]) (sq_nonneg _))
    have hp2_z : p s₀ 2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p s₀ 1), sq_nonneg (p s₀ 3)]) (sq_nonneg _))
    have hp3_z : p s₀ 3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p s₀ 1), sq_nonneg (p s₀ 2)]) (sq_nonneg _))
    apply hv_ne
    change v s₀ = 0
    ext μ; fin_cases μ <;> simp [hv0_0, hv1_0, hv2_0, hv3_0, hp1_z, hp2_z, hp3_z]
  have hK₀_pos : 0 < K₀ :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hL₀_ne) (kerrSchildAxialMom4_sq_le_carterConst4 hxs₀ (p s₀))
  -- Radial bounds r_min > M and r_max on the compact set K ⊆ extremalKerrExterior3 M:
  let r3 : Vec3 → ℝ := fun q => kerrSchildRadius4 a (spacetimePoint4 0 q)
  have hr3_eq : ∀ x : Vec4, r3 (spatialProj4 x) = kerrSchildRadius4 a x := by
    intro x
    unfold r3 kerrSchildRadius4 kerrSchildRadiusSq4 spacetimePoint4 spatialProj4
    rfl
  have hlift_cont : Continuous (spacetimePoint4 0) := by
    refine continuous_pi fun μ => ?_
    fin_cases μ
    · exact continuous_const
    · exact (coordCLM3 0).continuous
    · exact (coordCLM3 1).continuous
    · exact (coordCLM3 2).continuous
  have hr3_contOn : ContinuousOn r3 K := by
    refine (contDiffOn_kerrSchildRadius4 a).continuousOn.comp hlift_cont.continuousOn ?_
    intro q hq
    exact (radius_gt_M_of_extremalKerrExterior hM ha (show spacetimePoint4 0 q ∈ E by
      change spatialProj4 (spacetimePoint4 0 q) ∈ extremalKerrExterior3 M
      have hsp : spatialProj4 (spacetimePoint4 0 q) = q := by ext i; fin_cases i <;> rfl
      rw [hsp]; exact hKQ hq)).1
  have hK_ne : K.Nonempty := ⟨spatialProj4 (γ s₀), hγK s₀ hs₀⟩
  rcases hK_compact.exists_isMinOn hK_ne hr3_contOn with ⟨q_min, hq_min_K, hq_min⟩
  rcases hK_compact.exists_isMaxOn hK_ne hr3_contOn with ⟨q_max, hq_max_K, hq_max⟩
  let r_min := r3 q_min
  let r_max := r3 q_max
  have hr_min_gt_M : M < r_min := by
    dsimp only [r_min, r3]
    refine (radius_gt_M_of_extremalKerrExterior hM ha ?_).2
    change spatialProj4 (spacetimePoint4 0 q_min) ∈ extremalKerrExterior3 M
    have hsp : spatialProj4 (spacetimePoint4 0 q_min) = q_min := by ext i; fin_cases i <;> rfl
    rw [hsp]; exact hKQ hq_min_K
  have hr_bounds : ∀ s ∈ I, r_min ≤ kerrSchildRadius4 a (γ s) ∧ kerrSchildRadius4 a (γ s) ≤ r_max := by
    intro s hs
    rw [← hr3_eq (γ s)]
    exact ⟨hq_min (hγK s hs), hq_max (hγK s hs)⟩
  -- Uniform velocity bound on I:
  let C_lp : ℝ := 2 * M * |L₀| / (r_min - M) ^ 2
  have hClp_pos : 0 < C_lp := by
    dsimp only [C_lp]
    have h1 : 0 < |L₀| := abs_pos.mpr hL₀_ne
    have h2 : 0 < r_min - M := by linarith
    positivity
  have hR_bound : ∀ s ∈ I, |kerrSchildRadialMom4 a (γ s) (v s)| ≤ M * |L₀| := by
    intro s hs
    have hxs : γ s ∈ kerrSchildRegDomain4 a := hE_reg (hγ.maximal_geodesic.1.in_domain s hs)
    rcases hodes s hs with ⟨_, hv0_s, hv1_s, hv2_s, hv3_s, hN_s, _, _, _⟩
    have hveq : v s = mkVec4 (kerrSchildProfile4 M a (γ s) * ksNullPair4 a (γ s) (p s))
        (p s 1 - kerrSchildProfile4 M a (γ s) * kerrSchildNullCov4 a (γ s) 1 * ksNullPair4 a (γ s) (p s))
        (p s 2 - kerrSchildProfile4 M a (γ s) * kerrSchildNullCov4 a (γ s) 2 * ksNullPair4 a (γ s) (p s))
        (p s 3 - kerrSchildProfile4 M a (γ s) * kerrSchildNullCov4 a (γ s) 3 * ksNullPair4 a (γ s) (p s)) := by
      ext μ; fin_cases μ <;> simp [hv0_s, hv1_s, hv2_s, hv3_s]
    have hsep3 := (kerrSchild_radialMom_and_carter_sep (M := M) (p := p s) hxs).2.2
    rw [← hveq, show (p s 1) ^ 2 + (p s 2) ^ 2 + (p s 3) ^ 2 -
          kerrSchildProfile4 M a (γ s) * (ksNullPair4 a (γ s) (p s)) ^ 2 = 0 by linarith [hN_s],
        mul_zero, zero_add, hK_const s hs, hLz_const s hs,
        show (kerrSchildRadius4 a (γ s)) ^ 2 - 2 * M * kerrSchildRadius4 a (γ s) + a ^ 2 =
          (kerrSchildRadius4 a (γ s) - M) ^ 2 by rw [ha2]; ring, ha2] at hsep3
    have hsq_le : (kerrSchildRadialMom4 a (γ s) (v s)) ^ 2 ≤ (M * |L₀|) ^ 2 := by
      rw [mul_pow, sq_abs]
      have hnn : 0 ≤ (kerrSchildRadius4 a (γ s) - M) ^ 2 * K₀ :=
        mul_nonneg (sq_nonneg _) (le_of_lt hK₀_pos)
      dsimp only [K₀, L₀] at hsep3 hnn ⊢
      linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by positivity))
  have hvel_bound : ∀ s ∈ I, ∀ μ : Fin 4, |v s μ| ≤ 4 * C_lp := by
    intro s hs μ
    have hxs : γ s ∈ kerrSchildRegDomain4 a := hE_reg (hγ.maximal_geodesic.1.in_domain s hs)
    rcases hr_bounds s hs with ⟨hr_ge, _⟩
    have hrs_gt_M : M < kerrSchildRadius4 a (γ s) := lt_of_lt_of_le hr_min_gt_M hr_ge
    rcases hodes s hs with ⟨_, hv0_s, hv1_s, hv2_s, hv3_s, hN_s, _, _, _⟩
    have hveq : v s = mkVec4 (kerrSchildProfile4 M a (γ s) * ksNullPair4 a (γ s) (p s))
        (p s 1 - kerrSchildProfile4 M a (γ s) * kerrSchildNullCov4 a (γ s) 1 * ksNullPair4 a (γ s) (p s))
        (p s 2 - kerrSchildProfile4 M a (γ s) * kerrSchildNullCov4 a (γ s) 2 * ksNullPair4 a (γ s) (p s))
        (p s 3 - kerrSchildProfile4 M a (γ s) * kerrSchildNullCov4 a (γ s) 3 * ksNullPair4 a (γ s) (p s)) := by
      ext ν; fin_cases ν <;> simp [hv0_s, hv1_s, hv2_s, hv3_s]
    have hsep1 := (kerrSchild_radialMom_and_carter_sep (M := M) (p := p s) hxs).1
    rw [← hveq, hLz_const s hs,
        show (kerrSchildRadius4 a (γ s)) ^ 2 - 2 * M * kerrSchildRadius4 a (γ s) + a ^ 2 =
          (kerrSchildRadius4 a (γ s) - M) ^ 2 by rw [ha2]; ring] at hsep1
    have hlp_eq :
        ksNullPair4 a (γ s) (p s) =
          (kerrSchildRadialMom4 a (γ s) (v s) + a * L₀) /
            (kerrSchildRadius4 a (γ s) - M) ^ 2 := by
      have hd_ne : (kerrSchildRadius4 a (γ s) - M) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (ne_of_gt (by linarith))
      rw [eq_div_iff hd_ne]
      dsimp only [L₀] at hsep1 ⊢
      linear_combination -hsep1
    have hlp_le : |ksNullPair4 a (γ s) (p s)| ≤ C_lp := by
      rw [hlp_eq, abs_div, abs_of_pos (sq_pos_of_pos (sub_pos.mpr hrs_gt_M))]
      have hnum : |kerrSchildRadialMom4 a (γ s) (v s) + a * L₀| ≤ 2 * M * |L₀| := by
        calc |kerrSchildRadialMom4 a (γ s) (v s) + a * L₀|
            ≤ |kerrSchildRadialMom4 a (γ s) (v s)| + |a * L₀| := abs_add_le _ _
          _ = |kerrSchildRadialMom4 a (γ s) (v s)| + M * |L₀| := by rw [abs_mul, ha]
          _ ≤ M * |L₀| + M * |L₀| := by linarith [hR_bound s hs]
          _ = 2 * M * |L₀| := by ring
      have hden : (r_min - M) ^ 2 ≤ (kerrSchildRadius4 a (γ s) - M) ^ 2 := by
        nlinarith
      exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos (sub_pos.mpr hr_min_gt_M)) hden
    have hH_pos : 0 < kerrSchildProfile4 M a (γ s) := by
      unfold kerrSchildProfile4
      have hrp := kerrSchildRadius4_pos hxs
      have hdp := kerrSchildDenom_pos hxs
      positivity
    have hH_le_two : kerrSchildProfile4 M a (γ s) ≤ 2 := by
      unfold kerrSchildProfile4
      dsimp only
      rw [div_le_iff₀ (kerrSchildDenom_pos hxs)]
      have hrp : 0 < kerrSchildRadius4 a (γ s) := kerrSchildRadius4_pos hxs
      nlinarith [sq_nonneg (a * γ s 3), mul_pos (sq_pos_of_pos hrp) hrp]
    have hp_sq_le : (p s 1) ^ 2 + (p s 2) ^ 2 + (p s 3) ^ 2 ≤ (2 * C_lp) ^ 2 := by
      rw [hN_s]
      have h1 : (ksNullPair4 a (γ s) (p s)) ^ 2 ≤ C_lp ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (ksNullPair4 a (γ s) (p s))]
      nlinarith
    have hp1_le : |p s 1| ≤ 2 * C_lp :=
      abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (p s 2), sq_nonneg (p s 3)]) (by positivity))
    have hp2_le : |p s 2| ≤ 2 * C_lp :=
      abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (p s 1), sq_nonneg (p s 3)]) (by positivity))
    have hp3_le : |p s 3| ≤ 2 * C_lp :=
      abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (p s 1), sq_nonneg (p s 2)]) (by positivity))
    have hl_norm := kerrSchildNullCov4_spatial_normSq hxs
    have hl1_sq : (kerrSchildNullCov4 a (γ s) 1) ^ 2 ≤ 1 ^ 2 := by
      linarith [sq_nonneg (kerrSchildNullCov4 a (γ s) 2), sq_nonneg (kerrSchildNullCov4 a (γ s) 3)]
    have hl2_sq : (kerrSchildNullCov4 a (γ s) 2) ^ 2 ≤ 1 ^ 2 := by
      linarith [sq_nonneg (kerrSchildNullCov4 a (γ s) 1), sq_nonneg (kerrSchildNullCov4 a (γ s) 3)]
    have hl3_sq : (kerrSchildNullCov4 a (γ s) 3) ^ 2 ≤ 1 ^ 2 := by
      linarith [sq_nonneg (kerrSchildNullCov4 a (γ s) 1), sq_nonneg (kerrSchildNullCov4 a (γ s) 2)]
    have hl1_le : |kerrSchildNullCov4 a (γ s) 1| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' hl1_sq zero_le_one)
    have hl2_le : |kerrSchildNullCov4 a (γ s) 2| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' hl2_sq zero_le_one)
    have hl3_le : |kerrSchildNullCov4 a (γ s) 3| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' hl3_sq zero_le_one)
    have hHlp_le : |kerrSchildProfile4 M a (γ s) * ksNullPair4 a (γ s) (p s)| ≤ 2 * C_lp := by
      rw [abs_mul, abs_of_pos hH_pos]
      nlinarith [abs_nonneg (ksNullPair4 a (γ s) (p s))]
    fin_cases μ
    all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [hv0_s]; linarith
    · rw [hv1_s]
      calc |p s 1 - kerrSchildProfile4 M a (γ s) * kerrSchildNullCov4 a (γ s) 1 *
              ksNullPair4 a (γ s) (p s)|
          ≤ |p s 1| + |kerrSchildNullCov4 a (γ s) 1| *
              |kerrSchildProfile4 M a (γ s) * ksNullPair4 a (γ s) (p s)| := by
            convert abs_sub (p s 1) _ using 2; simp only [abs_mul]; ring
        _ ≤ 2 * C_lp + 1 * (2 * C_lp) := by nlinarith [abs_nonneg (kerrSchildNullCov4 a (γ s) 1)]
        _ = 4 * C_lp := by ring
    · rw [hv2_s]
      calc |p s 2 - kerrSchildProfile4 M a (γ s) * kerrSchildNullCov4 a (γ s) 2 *
              ksNullPair4 a (γ s) (p s)|
          ≤ |p s 2| + |kerrSchildNullCov4 a (γ s) 2| *
              |kerrSchildProfile4 M a (γ s) * ksNullPair4 a (γ s) (p s)| := by
            convert abs_sub (p s 2) _ using 2; simp only [abs_mul]; ring
        _ ≤ 2 * C_lp + 1 * (2 * C_lp) := by nlinarith [abs_nonneg (kerrSchildNullCov4 a (γ s) 2)]
        _ = 4 * C_lp := by ring
    · rw [hv3_s]
      calc |p s 3 - kerrSchildProfile4 M a (γ s) * kerrSchildNullCov4 a (γ s) 3 *
              ksNullPair4 a (γ s) (p s)|
          ≤ |p s 3| + |kerrSchildNullCov4 a (γ s) 3| *
              |kerrSchildProfile4 M a (γ s) * ksNullPair4 a (γ s) (p s)| := by
            convert abs_sub (p s 3) _ using 2; simp only [abs_mul]; ring
        _ ≤ 2 * C_lp + 1 * (2 * C_lp) := by nlinarith [abs_nonneg (kerrSchildNullCov4 a (γ s) 3)]
        _ = 4 * C_lp := by ring
  have hI_univ : I = Set.univ :=
    maximal_geodesic_eq_univ_of_compact_spatial_and_vel_bound hg_E hγ.maximal_geodesic
      hK_compact hKQ hγK (by positivity) hvel_bound
  have hmem : ∀ t : ℝ, t ∈ I := fun t => by rw [hI_univ]; trivial
  -- Strict negative upper bound on dR_mom / dt across ℝ:
  let c_rate : ℝ := (r_min - M) * K₀ / (r_max ^ 2 + M ^ 2)
  have hc_pos : 0 < c_rate := by
    dsimp only [c_rate]
    have : 0 < r_min - M := by linarith
    positivity
  have hR_deriv_le : ∀ s : ℝ,
      -(kerrSchildRadius4 a (γ s) - M) * kerrSchildCarterConst4 a (γ s) (p s) /
        kerrSchildSigma4 a (γ s) ≤ -c_rate := by
    intro s
    have hs : s ∈ I := hmem s
    have hxs : γ s ∈ kerrSchildRegDomain4 a := hE_reg (hγ.maximal_geodesic.1.in_domain s hs)
    rcases hr_bounds s hs with ⟨hr_ge, hr_le⟩
    have hr_pos : 0 < kerrSchildRadius4 a (γ s) := kerrSchildRadius4_pos hxs
    have hF := kerrSchildRadius4_ellipsoid_eq a (γ s) (le_of_lt hxs.2)
    have hx3_le : (γ s 3) ^ 2 ≤ (kerrSchildRadius4 a (γ s)) ^ 2 := by
      have hra_p : 0 < (kerrSchildRadius4 a (γ s)) ^ 2 + a ^ 2 := by positivity
      have h1 : ((kerrSchildRadius4 a (γ s)) ^ 2 + a ^ 2) * (γ s 3) ^ 2 ≤
          ((kerrSchildRadius4 a (γ s)) ^ 2 + a ^ 2) * (kerrSchildRadius4 a (γ s)) ^ 2 := by
        nlinarith [hF, sq_nonneg (γ s 1), sq_nonneg (γ s 2)]
      exact le_of_mul_le_mul_left h1 hra_p
    have hSig_pos : 0 < kerrSchildSigma4 a (γ s) := kerrSchildSigma4_pos hxs
    have hSig_le : kerrSchildSigma4 a (γ s) ≤ r_max ^ 2 + M ^ 2 := by
      unfold kerrSchildSigma4
      dsimp only
      rw [div_le_iff₀ (sq_pos_of_pos hr_pos), ha2]
      have hr2_le : (kerrSchildRadius4 a (γ s)) ^ 2 ≤ r_max ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hr_pos]
    rw [hK_const s hs]
    have hdiv_ge :
        c_rate ≤ (kerrSchildRadius4 a (γ s) - M) * K₀ / kerrSchildSigma4 a (γ s) := by
      dsimp only [c_rate]
      exact div_le_div₀ (mul_nonneg (by linarith) (le_of_lt hK₀_pos))
        (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hK₀_pos))
        hSig_pos hSig_le
    dsimp only [K₀] at hdiv_ge
    rw [neg_mul, neg_div]
    linarith [hdiv_ge]
  let T_esc : ℝ := (2 * M * |L₀| + 1) / c_rate
  have hT_pos : 0 < T_esc := by
    dsimp only [T_esc]; positivity
  let Rfn : ℝ → ℝ := fun t => kerrSchildRadialMom4 a (γ t) (v t)
  let Rfn' : ℝ → ℝ := fun t =>
    -(kerrSchildRadius4 a (γ t) - M) * kerrSchildCarterConst4 a (γ t) (p t) /
      kerrSchildSigma4 a (γ t)
  have hR_hd_all : ∀ t : ℝ, HasDerivAt Rfn (Rfn' t) t :=
    fun t => (hodes t (hmem t)).2.2.2.2.2.2.2.2
  have hR_cont : ContinuousOn Rfn (Set.Icc 0 T_esc) :=
    fun t _ => (hR_hd_all t).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope Rfn Rfn' hT_pos hR_cont
    (fun t _ => hR_hd_all t) with ⟨ξ, _, hslope⟩
  rw [sub_zero] at hslope
  have hdiff_eq : Rfn T_esc - Rfn 0 = T_esc * Rfn' ξ := by
    have := (eq_div_iff (ne_of_gt hT_pos)).mp hslope
    linarith
  have hupper : Rfn T_esc - Rfn 0 ≤ -(2 * M * |L₀| + 1) := by
    have h1 : T_esc * Rfn' ξ ≤ T_esc * (-c_rate) :=
      mul_le_mul_of_nonneg_left (hR_deriv_le ξ) (le_of_lt hT_pos)
    have h2 : T_esc * (-c_rate) = -(2 * M * |L₀| + 1) := by
      dsimp only [T_esc]; field_simp [ne_of_gt hc_pos]
    linarith
  have hlower : -(2 * M * |L₀|) ≤ Rfn T_esc - Rfn 0 := by
    have h0 := (abs_le.mp (hR_bound 0 (hmem 0))).2
    have hT := (abs_le.mp (hR_bound T_esc (hmem T_esc))).1
    dsimp only [Rfn]
    linarith
  linarith

/-! ### 4. Concrete `RotatingDegenerateVacuumExterior4` witness on 4D extremal Kerr (`|a| = M > 0`) -/

/-- General differentiation lemma: any `C¹` flow `Φ : ℝ → ℝ⁴ → ℝ⁴` on an open domain `U` with
`Φ 0 x = x`, `d/dθ (Φ θ x)|₀ = Z x`, `d/dθ (J(Φ θ) x)|₀ = J(Z) x`, and `(Φ θ)* g = g` on `U`
generates a Killing vector field `ℒ_Z g = 0` on `U`. -/
lemma lieDerivMetric4_eq_zero_of_pullback_flow_eq
    {g : Sym2Field4} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {U : Set Vec4}
    (hU : IsOpen U)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun x => g x μ ν) U)
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x)
    (hΦ_gen : ∀ x ∈ U, ∀ ρ : Fin 4, HasDerivAt (fun θ => Φ θ x ρ) (Z x ρ) 0)
    (hJ_zero : ∀ x ∈ U, jacobianMat4 (Φ 0) x = 1)
    (hJ_gen : ∀ x ∈ U, ∀ α μ : Fin 4,
      HasDerivAt (fun θ => jacobianMat4 (Φ θ) x α μ) (pderiv4 μ (fun y => Z y α) x) 0)
    (hpb : ∀ θ : ℝ, ∀ x ∈ U, pullbackSym2_4 (Φ θ) g x = g x)
    {x : Vec4} (hx : x ∈ U) (μ ν : Fin 4) :
    lieDerivMetric4 Z g x μ ν = 0 := by
  have hg_diff : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y => g y α β) (Φ 0 x) := by
    rw [hΦ_zero x hx]
    exact fun α β => ((hg α β).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hterm : ∀ α β : Fin 4,
      HasDerivAt
        (fun θ => jacobianMat4 (Φ θ) x α μ * g (Φ θ x) α β * jacobianMat4 (Φ θ) x β ν)
        ((pderiv4 μ (fun y => Z y α) x * g x α β +
          (if α = μ then 1 else 0) * (∑ ρ : Fin 4, Z x ρ * pderiv4 ρ (fun y => g y α β) x)) *
            (if β = ν then 1 else 0) +
         ((if α = μ then 1 else 0) * g x α β) * pderiv4 ν (fun y => Z y β) x) 0 := by
    intro α β
    have hg_θ : HasDerivAt (fun θ => g (Φ θ x) α β)
        (∑ ρ : Fin 4, Z x ρ * pderiv4 ρ (fun y => g y α β) x) 0 := by
      have h1 := hasDerivAt_comp_vec4_curve (hg_diff α β) (hΦ_gen x hx)
      rwa [hΦ_zero x hx] at h1
    have hJ0_α : jacobianMat4 (Φ 0) x α μ = if α = μ then 1 else 0 := by
      rw [hJ_zero x hx]; simp [Matrix.one_apply]
    have hJ0_β : jacobianMat4 (Φ 0) x β ν = if β = ν then 1 else 0 := by
      rw [hJ_zero x hx]; simp [Matrix.one_apply]
    have hprod := ((hJ_gen x hx α μ).fun_mul hg_θ).fun_mul (hJ_gen x hx β ν)
    simpa only [hΦ_zero x hx, hJ0_α, hJ0_β] using hprod
  have hsum_hd :
      HasDerivAt (fun θ => pullbackSym2_4 (Φ θ) g x μ ν)
        (∑ α : Fin 4, ∑ β : Fin 4,
          ((pderiv4 μ (fun y => Z y α) x * g x α β +
            (if α = μ then 1 else 0) * (∑ ρ : Fin 4, Z x ρ * pderiv4 ρ (fun y => g y α β) x)) *
              (if β = ν then 1 else 0) +
           ((if α = μ then 1 else 0) * g x α β) * pderiv4 ν (fun y => Z y β) x)) 0 := by
    have heq_pb : (fun θ => pullbackSym2_4 (Φ θ) g x μ ν) =
        fun θ => ∑ α : Fin 4, ∑ β : Fin 4,
          jacobianMat4 (Φ θ) x α μ * g (Φ θ x) α β * jacobianMat4 (Φ θ) x β ν := by
      ext θ; exact pullbackSym2_4_apply (Φ θ) g x μ ν
    rw [heq_pb]
    exact HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => hterm α β
  have hconst_hd : HasDerivAt (fun θ => pullbackSym2_4 (Φ θ) g x μ ν) 0 0 := by
    have heq : (fun θ => pullbackSym2_4 (Φ θ) g x μ ν) = fun _ => g x μ ν := by
      ext θ; exact congr_fun (congr_fun (hpb θ x hx) μ) ν
    rw [heq]; exact hasDerivAt_const (0 : ℝ) (g x μ ν)
  have h0 := hsum_hd.unique hconst_hd
  have hcollapse :
      (∑ α : Fin 4, ∑ β : Fin 4,
        ((pderiv4 μ (fun y => Z y α) x * g x α β +
          (if α = μ then 1 else 0) * (∑ ρ : Fin 4, Z x ρ * pderiv4 ρ (fun y => g y α β) x)) *
            (if β = ν then 1 else 0) +
         ((if α = μ then 1 else 0) * g x α β) * pderiv4 ν (fun y => Z y β) x)) =
      lieDerivMetric4 Z g x μ ν := by
    unfold lieDerivMetric4
    simp only [Fin.sum_univ_four]
    fin_cases μ <;> fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      ring
  linarith [h0, hcollapse]

private lemma isPathConnected_exteriorBall3 {c : ℝ} (hc : 0 ≤ c) :
    IsPathConnected (exteriorBall3 c) := by
  let R₀ : ℝ := 3 * (c + 1)
  let base : Vec3 := mkVec3 (2 * R₀) 0 0
  have hR₀_gt : c < R₀ := by dsimp [R₀]; linarith
  have hbase_mem : base ∈ exteriorBall3 c := by
    change c ^ 2 < euclidNormSq3 base
    unfold euclidNormSq3
    dsimp only [base, R₀]
    simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
    nlinarith
  refine ⟨base, hbase_mem, fun u hu => ?_⟩
  have hu_sq : c ^ 2 < euclidNormSq3 u := hu
  have hu_norm_pos : 0 < euclidNorm3 u :=
    Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg c) hu_sq)
  have hu_norm_gt : c < euclidNorm3 u := by
    rw [← Real.sqrt_sq hc]; exact Real.sqrt_lt_sqrt (sq_nonneg c) hu_sq
  -- Helper: straight segment [p, q] stays in exteriorBall3 c whenever ‖p‖² ≥ R², ‖q‖² ≥ 4 R²,
  -- p · q ≥ -R², and R > 2 c:
  have hseg : ∀ (p q : Vec3) (R : ℝ),
      2 * c < R →
      R ^ 2 ≤ euclidNormSq3 p →
      4 * R ^ 2 ≤ euclidNormSq3 q →
      -(R ^ 2) ≤ p 0 * q 0 + p 1 * q 1 + p 2 * q 2 →
      JoinedIn (exteriorBall3 c) p q := by
    intro p q R hR hp hq hpq
    refine ⟨{
      toFun := fun t i => (1 - (t : ℝ)) * p i + (t : ℝ) * q i
      continuous_toFun := continuous_pi fun i =>
        ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)
      source' := by ext i; simp
      target' := by ext i; simp }, ?_⟩
    intro t
    rcases t with ⟨t, ht0, ht1⟩
    change c ^ 2 < euclidNormSq3 (fun i => (1 - t) * p i + t * q i)
    unfold euclidNormSq3 at hp hq ⊢
    simp only [Fin.sum_univ_three] at hp hq ⊢
    have hpoly :
        ((1 - t) * p 0 + t * q 0) ^ 2 + ((1 - t) * p 1 + t * q 1) ^ 2 +
          ((1 - t) * p 2 + t * q 2) ^ 2 =
        (1 - t) ^ 2 * ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2) +
        2 * t * (1 - t) * (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) +
        t ^ 2 * ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2) := by ring
    rw [hpoly]
    have ht_nn : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
    have hquad : (3 / 7 : ℝ) * R ^ 2 ≤ ((1 - t) ^ 2 - 2 * t * (1 - t) + 4 * t ^ 2) * R ^ 2 := by
      have : (0 : ℝ) ≤ 7 * (t - 2 / 7) ^ 2 := by positivity
      nlinarith [sq_nonneg R]
    have hR2 : c ^ 2 < (3 / 7 : ℝ) * R ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.mpr hp),
               mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hq)]
  -- Step 1: radially scale u to w = (R / ‖u‖) • u with R = R₀ + ‖u‖ > 2 c:
  let R : ℝ := R₀ + euclidNorm3 u
  have hR_2c : 2 * c < R := by dsimp [R, R₀]; nlinarith [Real.sqrt_nonneg (euclidNormSq3 u)]
  let α : ℝ := R / euclidNorm3 u
  have hα_ge1 : 1 ≤ α := by
    dsimp only [α, R, R₀]
    rw [le_div_iff₀ hu_norm_pos]
    linarith
  let w : Vec3 := fun i => α * u i
  have hw_normSq : euclidNormSq3 w = R ^ 2 := by
    unfold euclidNormSq3
    dsimp only [w, α]
    have hsum : ∑ i : Fin 3, (R / euclidNorm3 u * u i) ^ 2 =
        (R / euclidNorm3 u) ^ 2 * euclidNormSq3 u := by
      unfold euclidNormSq3; simp only [Fin.sum_univ_three]; ring
    rw [hsum, div_pow, show (euclidNorm3 u) ^ 2 = euclidNormSq3 u from
      Real.sq_sqrt (by unfold euclidNormSq3; positivity)]
    exact div_mul_cancel₀ _ (ne_of_gt (lt_of_le_of_lt (sq_nonneg c) hu_sq))
  have hjoin_uw : JoinedIn (exteriorBall3 c) u w := by
    refine ⟨{
      toFun := fun t i => (1 + (t : ℝ) * (α - 1)) * u i
      continuous_toFun := continuous_pi fun i =>
        (continuous_const.add (continuous_subtype_val.mul continuous_const)).mul continuous_const
      source' := by ext i; simp
      target' := by ext i; dsimp [w]; ring }, ?_⟩
    intro ⟨t, ht0, ht1⟩
    change c ^ 2 < euclidNormSq3 (fun i => (1 + t * (α - 1)) * u i)
    have hscale : euclidNormSq3 (fun i => (1 + t * (α - 1)) * u i) =
        (1 + t * (α - 1)) ^ 2 * euclidNormSq3 u := by
      unfold euclidNormSq3; simp only [Fin.sum_univ_three]; ring
    rw [hscale]
    have hge1 : 1 ≤ 1 + t * (α - 1) := by nlinarith
    have hsq1 : 1 ≤ (1 + t * (α - 1)) ^ 2 := by nlinarith
    nlinarith
  -- Step 2: join w (‖w‖² = R²) to p_R := (2 R, 0, 0) (either directly or via (0, 2 R, 0)):
  let p_R : Vec3 := mkVec3 (2 * R) 0 0
  have hp_R_sq : euclidNormSq3 p_R = 4 * R ^ 2 := by
    unfold euclidNormSq3; dsimp only [p_R]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]; ring
  have hjoin_wpR : JoinedIn (exteriorBall3 c) w p_R := by
    by_cases hw0 : -(R / 2) ≤ w 0
    · refine hseg w p_R R hR_2c (by linarith [hw_normSq]) (by linarith [hp_R_sq]) ?_
      dsimp only [p_R]; simp only [mkVec3_zero, mkVec3_one, mkVec3_two, mul_zero, add_zero]
      nlinarith
    · push Not at hw0
      let q_mid : Vec3 := mkVec3 0 (2 * R) 0
      have hq_mid_sq : euclidNormSq3 q_mid = 4 * R ^ 2 := by
        unfold euclidNormSq3
        dsimp only [q_mid]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]; ring
      have hw1_abs : (w 1) ^ 2 ≤ R ^ 2 := by
        rw [← hw_normSq]; unfold euclidNormSq3; simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 2)]
      -- Join `w` to `(0, ±2 R, 0)` according to the sign of `w 1`, then to `(4 R, 0, 0)`:
      by_cases hw1 : 0 ≤ w 1
      · have hj1 : JoinedIn (exteriorBall3 c) w q_mid :=
          hseg w q_mid R hR_2c (by linarith [hw_normSq]) (by linarith [hq_mid_sq]) (by
            dsimp only [q_mid]; simp only [mkVec3_zero, mkVec3_one, mkVec3_two, mul_zero, zero_add, add_zero]
            nlinarith [sq_nonneg R])
        have hj2 : JoinedIn (exteriorBall3 c) q_mid (mkVec3 (4 * R) 0 0) :=
          hseg q_mid (mkVec3 (4 * R) 0 0) (2 * R) (by linarith) (by linarith [hq_mid_sq])
            (by unfold euclidNormSq3; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]; ring_nf; linarith)
            (by dsimp only [q_mid]; simp only [mkVec3_zero, mkVec3_one, mkVec3_two, mul_zero, add_zero]; nlinarith [sq_nonneg R])
        have hj3 : JoinedIn (exteriorBall3 c) p_R (mkVec3 (4 * R) 0 0) :=
          hseg p_R (mkVec3 (4 * R) 0 0) (2 * R) (by linarith) (by linarith [hp_R_sq])
            (by unfold euclidNormSq3; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]; ring_nf; linarith)
            (by dsimp only [p_R]; simp only [mkVec3_zero, mkVec3_one, mkVec3_two, mul_zero, add_zero]; nlinarith [sq_nonneg R])
        exact (hj1.trans hj2).trans hj3.symm
      · push Not at hw1
        let q_mid' : Vec3 := mkVec3 0 (-2 * R) 0
        have hq_mid'_sq : euclidNormSq3 q_mid' = 4 * R ^ 2 := by
          unfold euclidNormSq3
          dsimp only [q_mid']; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]; ring
        have hj1 : JoinedIn (exteriorBall3 c) w q_mid' :=
          hseg w q_mid' R hR_2c (by linarith [hw_normSq]) (by linarith [hq_mid'_sq]) (by
            dsimp only [q_mid']; simp only [mkVec3_zero, mkVec3_one, mkVec3_two, mul_zero, zero_add, add_zero]
            nlinarith [sq_nonneg R])
        have hj2 : JoinedIn (exteriorBall3 c) q_mid' (mkVec3 (4 * R) 0 0) :=
          hseg q_mid' (mkVec3 (4 * R) 0 0) (2 * R) (by linarith) (by linarith [hq_mid'_sq])
            (by unfold euclidNormSq3; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]; ring_nf; linarith)
            (by dsimp only [q_mid']; simp only [mkVec3_zero, mkVec3_one, mkVec3_two, mul_zero, add_zero]; nlinarith [sq_nonneg R])
        have hj3 : JoinedIn (exteriorBall3 c) p_R (mkVec3 (4 * R) 0 0) :=
          hseg p_R (mkVec3 (4 * R) 0 0) (2 * R) (by linarith) (by linarith [hp_R_sq])
            (by unfold euclidNormSq3; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]; ring_nf; linarith)
            (by dsimp only [p_R]; simp only [mkVec3_zero, mkVec3_one, mkVec3_two, mul_zero, add_zero]; nlinarith [sq_nonneg R])
        exact (hj1.trans hj2).trans hj3.symm
  -- Step 3: join base = (2 R₀, 0, 0) to p_R = (2 R, 0, 0) along positive x₀-axis:
  have hjoin_base_pR : JoinedIn (exteriorBall3 c) base p_R := by
    refine ⟨{
      toFun := fun t => mkVec3 ((1 - (t : ℝ)) * (2 * R₀) + (t : ℝ) * (2 * R)) 0 0
      continuous_toFun := continuous_pi fun i => by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mkVec3_zero, mkVec3_one, mkVec3_two]
        · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        · exact continuous_const
        · exact continuous_const
      source' := by ext i; fin_cases i <;> simp [base]
      target' := by ext i; fin_cases i <;> simp [p_R] }, ?_⟩
    intro ⟨t, ht0, ht1⟩
    change c ^ 2 < euclidNormSq3 (mkVec3 ((1 - t) * (2 * R₀) + t * (2 * R)) 0 0)
    unfold euclidNormSq3
    simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
    have hgt : c < (1 - t) * (2 * R₀) + t * (2 * R) := by
      have : R₀ ≤ R := by dsimp [R]; linarith [Real.sqrt_nonneg (euclidNormSq3 u)]
      nlinarith
    nlinarith
  exact (hjoin_base_pR.trans hjoin_wpR.symm).trans hjoin_uw.symm

/-- Spatial ellipsoid chart `Ψ₃` for 4D extremal Kerr (`|a| = M > 0`). -/
def ekPsi3 (M : ℝ) (u : Vec3) : Vec3 :=
  mkVec3 (Real.sqrt 2 * M * u 0) (Real.sqrt 2 * M * u 1) (M * u 2)

/-- Inverse spatial ellipsoid chart `Ψ₃⁻¹` for 4D extremal Kerr (`|a| = M > 0`). -/
def ekPsi3Inv (M : ℝ) (q : Vec3) : Vec3 :=
  mkVec3 (q 0 / (Real.sqrt 2 * M)) (q 1 / (Real.sqrt 2 * M)) (q 2 / M)

private lemma euclidNormSq3_ekPsi3Inv {M : ℝ} (hM : 0 < M) (q : Vec3) :
    euclidNormSq3 (ekPsi3Inv M q) =
      ((q 0) ^ 2 + (q 1) ^ 2) / (2 * M ^ 2) + (q 2) ^ 2 / M ^ 2 := by
  unfold euclidNormSq3 ekPsi3Inv
  simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hs_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hM_ne, hs_ne]
  rw [hs2]; ring

private lemma pullback_axialFlow4_kerrSchild (M a θ : ℝ) (x : Vec4) :
    pullbackSym2_4 (axialFlow4 θ) (kerrSchildKerrMetric4 M a) x =
      kerrSchildKerrMetric4 M a x := by
  have hcs : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hrho : (axialFlow4 θ x 1) ^ 2 + (axialFlow4 θ x 2) ^ 2 = (x 1) ^ 2 + (x 2) ^ 2 := by
    simp only [axialFlow4, mkVec4_one, mkVec4_two]
    linear_combination ((x 1) ^ 2 + (x 2) ^ 2) * hcs
  have hx3 : axialFlow4 θ x 3 = x 3 := rfl
  have hrsq : kerrSchildRadiusSq4 a (axialFlow4 θ x) = kerrSchildRadiusSq4 a x := by
    unfold kerrSchildRadiusSq4
    dsimp only
    rw [hrho, hx3]
  have hr : kerrSchildRadius4 a (axialFlow4 θ x) = kerrSchildRadius4 a x := by
    unfold kerrSchildRadius4; rw [hrsq]
  have hH : kerrSchildProfile4 M a (axialFlow4 θ x) = kerrSchildProfile4 M a x := by
    unfold kerrSchildProfile4; dsimp only; rw [hr, hx3]
  have hJ : jacobianMat4 (axialFlow4 θ) x =
      Matrix.of (tab4
        (tab4 1 0 0 0)
        (tab4 0 (Real.cos θ) (-Real.sin θ) 0)
        (tab4 0 (Real.sin θ) (Real.cos θ) 0)
        (tab4 0 0 0 1)) := by
    ext p q
    simp only [jacobianMat4, Matrix.of_apply]
    have h1 := differentiableAt_coord4 1 x
    have h2 := differentiableAt_coord4 2 x
    fin_cases p <;> fin_cases q <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, axialFlow4,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
        tab4_zero, tab4_one, tab4_two, tab4_three]
    · simpa using pderiv4_coord 0 0 x
    · simpa using pderiv4_coord 1 0 x
    · simpa using pderiv4_coord 2 0 x
    · simpa using pderiv4_coord 3 0 x
    · rw [pderiv4_sub (h1.const_mul _) (h2.const_mul _) 0,
          pderiv4_const_mul h1 _ 0, pderiv4_const_mul h2 _ 0,
          pderiv4_coord 0 1 x, pderiv4_coord 0 2 x]; simp
    · rw [pderiv4_sub (h1.const_mul _) (h2.const_mul _) 1,
          pderiv4_const_mul h1 _ 1, pderiv4_const_mul h2 _ 1,
          pderiv4_coord 1 1 x, pderiv4_coord 1 2 x]; simp
    · rw [pderiv4_sub (h1.const_mul _) (h2.const_mul _) 2,
          pderiv4_const_mul h1 _ 2, pderiv4_const_mul h2 _ 2,
          pderiv4_coord 2 1 x, pderiv4_coord 2 2 x]; simp
    · rw [pderiv4_sub (h1.const_mul _) (h2.const_mul _) 3,
          pderiv4_const_mul h1 _ 3, pderiv4_const_mul h2 _ 3,
          pderiv4_coord 3 1 x, pderiv4_coord 3 2 x]; simp
    · rw [pderiv4_add (h1.const_mul _) (h2.const_mul _) 0,
          pderiv4_const_mul h1 _ 0, pderiv4_const_mul h2 _ 0,
          pderiv4_coord 0 1 x, pderiv4_coord 0 2 x]; simp
    · rw [pderiv4_add (h1.const_mul _) (h2.const_mul _) 1,
          pderiv4_const_mul h1 _ 1, pderiv4_const_mul h2 _ 1,
          pderiv4_coord 1 1 x, pderiv4_coord 1 2 x]; simp
    · rw [pderiv4_add (h1.const_mul _) (h2.const_mul _) 2,
          pderiv4_const_mul h1 _ 2, pderiv4_const_mul h2 _ 2,
          pderiv4_coord 2 1 x, pderiv4_coord 2 2 x]; simp
    · rw [pderiv4_add (h1.const_mul _) (h2.const_mul _) 3,
          pderiv4_const_mul h1 _ 3, pderiv4_const_mul h2 _ 3,
          pderiv4_coord 3 1 x, pderiv4_coord 3 2 x]; simp
    · simpa using pderiv4_coord 0 3 x
    · simpa using pderiv4_coord 1 3 x
    · simpa using pderiv4_coord 2 3 x
    · simpa using pderiv4_coord 3 3 x
  have hJl : ∀ μ : Fin 4,
      (∑ α : Fin 4, jacobianMat4 (axialFlow4 θ) x α μ *
        kerrSchildNullCov4 a (axialFlow4 θ x) α) =
      kerrSchildNullCov4 a x μ := by
    intro μ
    rw [hJ]
    unfold kerrSchildNullCov4
    rw [hr]

    fin_cases μ <;>
      simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three,
        axialFlow4, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    · ring
    · calc (0 : ℝ) * 1 +
            Real.cos θ * ((kerrSchildRadius4 a x * (Real.cos θ * x 1 - Real.sin θ * x 2) -
              a * (Real.sin θ * x 1 + Real.cos θ * x 2)) / ((kerrSchildRadius4 a x) ^ 2 + a ^ 2)) +
            Real.sin θ * ((kerrSchildRadius4 a x * (Real.sin θ * x 1 + Real.cos θ * x 2) +
              a * (Real.cos θ * x 1 - Real.sin θ * x 2)) / ((kerrSchildRadius4 a x) ^ 2 + a ^ 2)) +
            0 * (x 3 / kerrSchildRadius4 a x)
          = ((Real.cos θ ^ 2 + Real.sin θ ^ 2) * (kerrSchildRadius4 a x * x 1 - a * x 2)) /
              ((kerrSchildRadius4 a x) ^ 2 + a ^ 2) := by ring
        _ = (kerrSchildRadius4 a x * x 1 - a * x 2) / ((kerrSchildRadius4 a x) ^ 2 + a ^ 2) := by
              rw [hcs, one_mul]
    · calc (0 : ℝ) * 1 +
            (-Real.sin θ) * ((kerrSchildRadius4 a x * (Real.cos θ * x 1 - Real.sin θ * x 2) -
              a * (Real.sin θ * x 1 + Real.cos θ * x 2)) / ((kerrSchildRadius4 a x) ^ 2 + a ^ 2)) +
            Real.cos θ * ((kerrSchildRadius4 a x * (Real.sin θ * x 1 + Real.cos θ * x 2) +
              a * (Real.cos θ * x 1 - Real.sin θ * x 2)) / ((kerrSchildRadius4 a x) ^ 2 + a ^ 2)) +
            0 * (x 3 / kerrSchildRadius4 a x)
          = ((Real.cos θ ^ 2 + Real.sin θ ^ 2) * (kerrSchildRadius4 a x * x 2 + a * x 1)) /
              ((kerrSchildRadius4 a x) ^ 2 + a ^ 2) := by ring
        _ = (kerrSchildRadius4 a x * x 2 + a * x 1) / ((kerrSchildRadius4 a x) ^ 2 + a ^ 2) := by
              rw [hcs, one_mul]
    · ring
  ext μ ν
  rw [pullbackSym2_4_apply]
  have hsplit :
      (∑ α : Fin 4, ∑ β : Fin 4,
        jacobianMat4 (axialFlow4 θ) x α μ *
          kerrSchildKerrMetric4 M a (axialFlow4 θ x) α β *
          jacobianMat4 (axialFlow4 θ) x β ν) =
      (∑ α : Fin 4, ∑ β : Fin 4,
        jacobianMat4 (axialFlow4 θ) x α μ * minkowskiMat4 α β *
          jacobianMat4 (axialFlow4 θ) x β ν) +
      kerrSchildProfile4 M a x *
        (∑ α : Fin 4, jacobianMat4 (axialFlow4 θ) x α μ *
          kerrSchildNullCov4 a (axialFlow4 θ x) α) *
        (∑ β : Fin 4, jacobianMat4 (axialFlow4 θ) x β ν *
          kerrSchildNullCov4 a (axialFlow4 θ x) β) := by
    simp only [kerrSchildKerrMetric4, Matrix.of_apply, hH, Fin.sum_univ_four]
    ring
  rw [hsplit, hJl μ, hJl ν, hJ]
  unfold kerrSchildKerrMetric4
  simp only [Fin.sum_univ_four, Matrix.of_apply, minkowskiMat4_eq_tab4', tab4_zero, tab4_one, tab4_two, tab4_three]
  fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      tab4_zero, tab4_one, tab4_two, tab4_three] <;>
    (try ring_nf) <;>
    (try simp only [hcs, show Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 by linarith [hcs]])

set_option maxHeartbeats 800000 in
/-- Joint verification of all `RotatingDegenerateVacuumExterior4` proof fields on 4D Kerr–Schild
extremal Kerr (`M > 0`, `|a| = M`). -/
theorem extremalKerrRotatingDegenerateExterior4_props
    (M a : ℝ) (hM : 0 < M) (ha : |a| = M) :
    let r_in : ℝ := Real.sqrt (3 / 4)
    let Ω₃ := extremalKerrAmbient3 M
    let Q := extremalKerrExterior3 M
    let Ψ₃ := ekPsi3 M
    let Ψ₃_inv := ekPsi3Inv M
    let g := kerrSchildKerrMetric4 M a
    let Ω_rot : ℝ := a / (2 * M ^ 2)
    (0 < r_in) ∧
    (r_in < 1) ∧
    (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => Ψ₃ u i) (exteriorBall3 r_in)) ∧
    (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ₃_inv q i) Ω₃) ∧
    Set.MapsTo Ψ₃ (exteriorBall3 r_in) Ω₃ ∧
    Set.MapsTo Ψ₃_inv Ω₃ (exteriorBall3 r_in) ∧
    (∀ u ∈ exteriorBall3 r_in, Ψ₃_inv (Ψ₃ u) = u) ∧
    (∀ q ∈ Ω₃, Ψ₃ (Ψ₃_inv q) = q) ∧
    (Q = Ψ₃ '' exteriorBall3 1) ∧
    SatisfiesEinsteinVacuum4 g (stationaryCylinder4 Ω₃) ∧
    IsKillingField4 stationaryVec4 g (stationaryCylinder4 Ω₃) ∧
    (∃ R_ergo > 1, ∀ x ∈ stationaryCylinder4 Q,
      R_ergo < euclidNorm3 (Ψ₃_inv (spatialProj4 x)) →
      killingNorm4 stationaryVec4 g x < 0) ∧
    SatisfiesOrthogonalNontrapping4 g Q ∧
    IsOpen Ω₃ ∧
    IsConnected Ω₃ ∧
    (Ψ₃ '' unitSphere3 ⊆ Ω₃) ∧
    IsEffectivePeriodicKillingFlow4 axialVec4 axialFlow4 g (stationaryCylinder4 Ω₃) ∧
    (∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 (Ψ₃ '' unitSphere3),
      axialFlow4 θ x ∈ stationaryCylinder4 (Ψ₃ '' unitSphere3)) ∧
    (Ω_rot ≠ 0) ∧
    (∀ x ∈ stationaryCylinder4 (Ψ₃ '' unitSphere3),
      stationaryVec4 x - Ω_rot • axialVec4 x ≠ 0) ∧
    (∀ x ∈ stationaryCylinder4 (Ψ₃ '' unitSphere3),
      quadForm4 (g x) (stationaryVec4 x - Ω_rot • axialVec4 x) = 0) ∧
    (∀ x ∈ stationaryCylinder4 (Ψ₃ '' unitSphere3), ∀ v : Vec4,
      dirDeriv4 (fun y => euclidNormSq3 (Ψ₃_inv (spatialProj4 y))) x v = 0 →
      bilinForm4 (g x) (stationaryVec4 x - Ω_rot • axialVec4 x) v = 0) ∧
    (∀ x ∈ stationaryCylinder4 (Ψ₃ '' unitSphere3),
      covDerivVec4 g
        (fun y => stationaryVec4 y - Ω_rot • axialVec4 y)
        (fun y => stationaryVec4 y - Ω_rot • axialVec4 y) x = 0) := by
  intro r_in Ω₃ Q Ψ₃ Ψ₃_inv g Ω_rot
  have ha2 : a ^ 2 = M ^ 2 := by rw [← sq_abs, ha]
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have ha_ne : a ≠ 0 := fun h0 => by rw [h0, abs_zero] at ha; linarith
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

  have hΩ₃_open : IsOpen (stationaryCylinder4 Ω₃) :=
    (isOpen_extremalKerrAmbient3 M).preimage continuous_spatialProj4
  have hΩ₃_reg : stationaryCylinder4 Ω₃ ⊆ kerrSchildRegDomain4 a :=
    fun _ hx => (extremalKerrAmbient_sub_kerrSchildRegDomain4 hM ha hx).1
  have hvac : SatisfiesEinsteinVacuum4 g (stationaryCylinder4 Ω₃) :=
    satisfiesEinsteinVacuum4_kerrSchild_on_open M a hΩ₃_open hΩ₃_reg
  have hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 Ω₃) := by
    refine ⟨fun μ => ?_, fun x hx μ ν => ?_⟩
    · unfold stationaryVec4; exact contDiffOn_const
    · unfold lieDerivMetric4 stationaryVec4
      have hg0 : pderiv4 0 (fun y => g y μ ν) x = 0 := by
        have hg_d : DifferentiableAt ℝ (fun y => g y μ ν) x :=
          (((hvac.smooth μ ν).contDiffAt (hΩ₃_open.mem_nhds hx)).of_le (by simp)).differentiableAt
            one_ne_zero
        refine pderiv4_eq_zero_of_indep hg_d fun t => ?_
        unfold g kerrSchildKerrMetric4 kerrSchildProfile4 kerrSchildNullCov4
          kerrSchildRadius4 kerrSchildRadiusSq4
        simp only [shift_basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
      simp [basisVec4, pderiv4_const, hg0]
  have hZ_kill : IsKillingField4 axialVec4 g (stationaryCylinder4 Ω₃) := by
    refine ⟨fun μ => ?_, fun x hx μ ν => ?_⟩
    · fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, axialVec4,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
      · exact contDiffOn_const
      · exact (contDiffOn_coord4 2 _).neg
      · exact contDiffOn_coord4 1 _
      · exact contDiffOn_const
    · refine lieDerivMetric4_eq_zero_of_pullback_flow_eq
        (Φ := axialFlow4) hΩ₃_open
        (fun p q => (hvac.smooth p q).of_le (by simp))
        (fun y _ => by ext p; fin_cases p <;> simp [axialFlow4])
        (fun y _ ρ => ?_)
        (fun y _ => ?_)
        (fun y _ α β => ?_)
        (fun θ y _ => pullback_axialFlow4_kerrSchild M a θ y)
        hx μ ν
      · fin_cases ρ <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, axialFlow4, axialVec4,
            mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
        · exact hasDerivAt_const (0 : ℝ) (y 0)
        · convert ((Real.hasDerivAt_cos 0).mul_const (y 1)).sub
            ((Real.hasDerivAt_sin 0).mul_const (y 2)) using 1; simp
        · convert ((Real.hasDerivAt_sin 0).mul_const (y 1)).add
            ((Real.hasDerivAt_cos 0).mul_const (y 2)) using 1; simp
        · exact hasDerivAt_const (0 : ℝ) (y 3)
      · ext p q
        have hJ0 : jacobianMat4 (axialFlow4 0) y =
            Matrix.of (tab4 (tab4 1 0 0 0) (tab4 0 1 0 0) (tab4 0 0 1 0) (tab4 0 0 0 1)) := by
          have h1 := differentiableAt_coord4 1 y
          have h2 := differentiableAt_coord4 2 y
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [jacobianMat4, axialFlow4, Real.cos_zero, Real.sin_zero, pderiv4_coord]
        rw [hJ0]
        fin_cases p <;> fin_cases q <;> simp
      · have hJθ : ∀ θ : ℝ, jacobianMat4 (axialFlow4 θ) y =
            Matrix.of (tab4
              (tab4 1 0 0 0)
              (tab4 0 (Real.cos θ) (-Real.sin θ) 0)
              (tab4 0 (Real.sin θ) (Real.cos θ) 0)
              (tab4 0 0 0 1)) := by
          intro θ
          have h1 := differentiableAt_coord4 1 y
          have h2 := differentiableAt_coord4 2 y
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, jacobianMat4, axialFlow4,
              mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, Matrix.of_apply,
              tab4_zero, tab4_one, tab4_two, tab4_three]
          all_goals
            try simp [pderiv4_coord]
            try (rw [pderiv4_sub (h1.const_mul _) (h2.const_mul _),
                     pderiv4_const_mul h1, pderiv4_const_mul h2,
                     pderiv4_coord _ 1 y, pderiv4_coord _ 2 y]; simp)
            try (rw [pderiv4_add (h1.const_mul _) (h2.const_mul _),
                     pderiv4_const_mul h1, pderiv4_const_mul h2,
                     pderiv4_coord _ 1 y, pderiv4_coord _ 2 y]; simp)
        simp_rw [fun θ => congr_fun (congr_fun (hJθ θ) α) β]
        fin_cases α <;> fin_cases β <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
            tab4_zero, tab4_one, tab4_two, tab4_three, axialVec4,
            mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, pderiv4_const,
            pderiv4_neg, pderiv4_coord, Fin.isValue, Fin.reduceEq, ↓reduceIte, neg_zero]
        · exact hasDerivAt_const (0 : ℝ) _
        · exact hasDerivAt_const (0 : ℝ) _
        · exact hasDerivAt_const (0 : ℝ) _
        · exact hasDerivAt_const (0 : ℝ) _
        · exact hasDerivAt_const (0 : ℝ) _
        · convert Real.hasDerivAt_cos (0 : ℝ) using 1; simp
        · convert (Real.hasDerivAt_sin (0 : ℝ)).neg using 1; simp
        · exact hasDerivAt_const (0 : ℝ) _
        · exact hasDerivAt_const (0 : ℝ) _
        · convert Real.hasDerivAt_sin (0 : ℝ) using 1; simp
        · convert Real.hasDerivAt_cos (0 : ℝ) using 1; simp
        · exact hasDerivAt_const (0 : ℝ) _
        · exact hasDerivAt_const (0 : ℝ) _
        · exact hasDerivAt_const (0 : ℝ) _
        · exact hasDerivAt_const (0 : ℝ) _
        · exact hasDerivAt_const (0 : ℝ) _
  have hΨ_left : ∀ u, ekPsi3Inv M (ekPsi3 M u) = u := by
    intro u; ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ekPsi3, ekPsi3Inv,
        mkVec3_zero, mkVec3_one, mkVec3_two] <;>
      field_simp [hM_ne, hs2_ne]
  have hΨ_right : ∀ q, ekPsi3 M (ekPsi3Inv M q) = q := by
    intro q; ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ekPsi3, ekPsi3Inv,
        mkVec3_zero, mkVec3_one, mkVec3_two] <;>
      field_simp [hM_ne, hs2_ne]
  have hΨ_maps : Set.MapsTo (ekPsi3 M) (exteriorBall3 r_in) Ω₃ := by
    intro u hu
    change (3 / 4 : ℝ) < (((ekPsi3 M u) 0) ^ 2 + ((ekPsi3 M u) 1) ^ 2) / (2 * M ^ 2) +
      ((ekPsi3 M u) 2) ^ 2 / M ^ 2
    rw [← euclidNormSq3_ekPsi3Inv hM (ekPsi3 M u), hΨ_left u]
    have hrin2 : r_in ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
    have h1 : r_in ^ 2 < euclidNormSq3 u := hu
    linarith
  have hΨ_inv_maps : Set.MapsTo (ekPsi3Inv M) Ω₃ (exteriorBall3 r_in) := by
    intro q hq
    change r_in ^ 2 < euclidNormSq3 (ekPsi3Inv M q)
    rw [Real.sq_sqrt (by norm_num), euclidNormSq3_ekPsi3Inv hM q]
    exact hq
  have hhor_eq : ∀ x : Vec4,
      x ∈ stationaryCylinder4 (ekPsi3 M '' unitSphere3) ↔
      ((x 1) ^ 2 + (x 2) ^ 2) / (2 * M ^ 2) + (x 3) ^ 2 / M ^ 2 = 1 := by
    intro x
    constructor
    · rintro ⟨u, hu, hux⟩
      have hinv : ekPsi3Inv M (spatialProj4 x) = u := by rw [← hux, hΨ_left u]
      have hsq : euclidNormSq3 (ekPsi3Inv M (spatialProj4 x)) = 1 := by rw [hinv]; exact hu
      rw [euclidNormSq3_ekPsi3Inv hM (spatialProj4 x)] at hsq
      exact hsq
    · intro hx1
      refine ⟨ekPsi3Inv M (spatialProj4 x), ?_, hΨ_right (spatialProj4 x)⟩
      change euclidNormSq3 (ekPsi3Inv M (spatialProj4 x)) = 1
      rw [euclidNormSq3_ekPsi3Inv hM (spatialProj4 x)]
      exact hx1
  have hhor_sub_W : ekPsi3 M '' unitSphere3 ⊆ Ω₃ := by
    rintro _ ⟨u, hu, rfl⟩
    change (3 / 4 : ℝ) < (((ekPsi3 M u) 0) ^ 2 + ((ekPsi3 M u) 1) ^ 2) / (2 * M ^ 2) +
      ((ekPsi3 M u) 2) ^ 2 / M ^ 2
    rw [← euclidNormSq3_ekPsi3Inv hM (ekPsi3 M u), hΨ_left u, hu]
    norm_num
  have hhor_r_eq_M : ∀ x ∈ stationaryCylinder4 (ekPsi3 M '' unitSphere3),
      x ∈ kerrSchildRegDomain4 a ∧ kerrSchildRadius4 a x = M := by
    intro x hx
    have hreg : x ∈ kerrSchildRegDomain4 a := hΩ₃_reg (hhor_sub_W hx)
    have h1 : ((x 1) ^ 2 + (x 2) ^ 2) / (M ^ 2 + a ^ 2) + (x 3) ^ 2 / M ^ 2 = 1 := by
      rw [ha2, show M ^ 2 + M ^ 2 = 2 * M ^ 2 by ring]
      exact (hhor_eq x).mp hx
    exact ⟨hreg, ((kerrSchildRadius4_cmp_ellipsoid hM hreg).1).mp h1⟩
  let K_gen : VecField4 := fun y => stationaryVec4 y - Ω_rot • axialVec4 y
  have hK_kill : IsKillingField4 K_gen g (stationaryCylinder4 Ω₃) := by
    refine ⟨fun μ => (hT_kill.smooth μ).sub (contDiffOn_const.mul (hZ_kill.smooth μ)),
      fun x hx μ ν => ?_⟩
    have hT0 := hT_kill.killing x hx μ ν
    have hZ0 := hZ_kill.killing x hx μ ν
    dsimp only [lieDerivMetric4, K_gen] at hT0 hZ0 ⊢
    have hZ_d : ∀ α ρ : Fin 4, DifferentiableAt ℝ (fun y => axialVec4 y ρ) x :=
      fun α ρ => (((hZ_kill.smooth ρ).contDiffAt (hΩ₃_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hdK : ∀ α ρ : Fin 4,
        pderiv4 α (fun y => stationaryVec4 y ρ - Ω_rot * axialVec4 y ρ) x =
          pderiv4 α (fun y => stationaryVec4 y ρ) x - Ω_rot * pderiv4 α (fun y => axialVec4 y ρ) x := by
      intro α ρ
      unfold stationaryVec4
      rw [pderiv4_sub (differentiableAt_const _) ((hZ_d α ρ).const_mul Ω_rot) α,
          pderiv4_const_mul (hZ_d α ρ) Ω_rot α]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hdK]
    simp only [Fin.sum_univ_four] at hT0 hZ0 ⊢
    linear_combination hT0 - Ω_rot * hZ0
  -- Exact (r - M)² factorization of g_x(K_gen, K_gen) on kerrSchildRegDomain4 a:
  let Φ_K : Vec4 → ℝ := fun y =>
    let r := kerrSchildRadius4 a y
    let u := (y 1) ^ 2 + (y 2) ^ 2
    (-(r ^ 2) * (4 * M ^ 6 + 8 * M ^ 4 * r ^ 2 + 4 * M ^ 2 * r ^ 4 -
      (5 * M ^ 4 + 2 * M ^ 3 * r + 6 * M ^ 2 * r ^ 2 + 2 * M * r ^ 3 + r ^ 4) * u +
      M ^ 2 * u ^ 2)) /
      (4 * M ^ 2 * (r ^ 2 + M ^ 2) ^ 2 * (r ^ 4 + M ^ 2 * (y 3) ^ 2))
  have hgKK_fac : ∀ y ∈ kerrSchildRegDomain4 a,
      killingNorm4 K_gen g y = (kerrSchildRadius4 a y - M) ^ 2 * Φ_K y := by
    intro y hy
    have hr : 0 < kerrSchildRadius4 a y := kerrSchildRadius4_pos hy
    have hr_ne : kerrSchildRadius4 a y ≠ 0 := ne_of_gt hr
    have hra_ne : (kerrSchildRadius4 a y) ^ 2 + M ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hD_ne : (kerrSchildRadius4 a y) ^ 4 + M ^ 2 * (y 3) ^ 2 ≠ 0 := by
      rw [← ha2]; exact ne_of_gt (kerrSchildDenom_pos hy)
    have hF : (kerrSchildRadius4 a y) ^ 2 * ((y 1) ^ 2 + (y 2) ^ 2) +
        ((kerrSchildRadius4 a y) ^ 2 + M ^ 2) * (y 3) ^ 2 =
        (kerrSchildRadius4 a y) ^ 2 * ((kerrSchildRadius4 a y) ^ 2 + M ^ 2) := by
      rw [← ha2]; exact kerrSchildRadius4_ellipsoid_eq a y (le_of_lt hy.2)
    unfold killingNorm4 quadForm4 bilinForm4 g kerrSchildKerrMetric4
    dsimp only [K_gen, Φ_K, Matrix.of_apply]
    have hK_sq : (a / (2 * M ^ 2) * y 2) ^ 2 + (-(a / (2 * M ^ 2) * y 1)) ^ 2 =
        ((y 1) ^ 2 + (y 2) ^ 2) / (4 * M ^ 2) := by
      field_simp [hM_ne]; rw [ha2]; ring
    have hlK :
        1 + (kerrSchildRadius4 a y * y 1 - a * y 2) / ((kerrSchildRadius4 a y) ^ 2 + a ^ 2) *
              (a / (2 * M ^ 2) * y 2) +
            (kerrSchildRadius4 a y * y 2 + a * y 1) / ((kerrSchildRadius4 a y) ^ 2 + a ^ 2) *
              (-(a / (2 * M ^ 2) * y 1)) =
        1 - ((y 1) ^ 2 + (y 2) ^ 2) / (2 * ((kerrSchildRadius4 a y) ^ 2 + M ^ 2)) := by
      have hra_a : (kerrSchildRadius4 a y) ^ 2 + a ^ 2 = (kerrSchildRadius4 a y) ^ 2 + M ^ 2 := by
        rw [ha2]
      rw [hra_a]
      field_simp [hM_ne, hra_ne]
      linear_combination -((y 1) ^ 2 + (y 2) ^ 2) * ha2

    -- Group quadratic form cleanly as `-1 + K₁² + K₂² + H * (1 + l₁ K₁ + l₂ K₂)²`:
    have hgroup :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          (stationaryVec4 y - Ω_rot • axialVec4 y) μ *
            (minkowskiMat4 μ ν +
              kerrSchildProfile4 M a y * kerrSchildNullCov4 a y μ * kerrSchildNullCov4 a y ν) *
            (stationaryVec4 y - Ω_rot • axialVec4 y) ν) =
        -1 + ((a / (2 * M ^ 2) * y 2) ^ 2 + (-(a / (2 * M ^ 2) * y 1)) ^ 2) +
        (2 * M * (kerrSchildRadius4 a y) ^ 3 / ((kerrSchildRadius4 a y) ^ 4 + M ^ 2 * (y 3) ^ 2)) *
          (1 + (kerrSchildRadius4 a y * y 1 - a * y 2) / ((kerrSchildRadius4 a y) ^ 2 + a ^ 2) *
                (a / (2 * M ^ 2) * y 2) +
              (kerrSchildRadius4 a y * y 2 + a * y 1) / ((kerrSchildRadius4 a y) ^ 2 + a ^ 2) *
                (-(a / (2 * M ^ 2) * y 1))) ^ 2 := by
      dsimp only [Ω_rot, stationaryVec4, axialVec4, kerrSchildProfile4, kerrSchildNullCov4]
      simp only [Fin.sum_univ_four, minkowskiMat4_eq_tab4', tab4_zero, tab4_one, tab4_two, tab4_three, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        basisVec4_apply, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
      rw [ha2]; ring
    change (∑ μ : Fin 4, ∑ ν : Fin 4,
      (stationaryVec4 y - Ω_rot • axialVec4 y) μ *
        (minkowskiMat4 μ ν +
          kerrSchildProfile4 M a y * kerrSchildNullCov4 a y μ * kerrSchildNullCov4 a y ν) *
        (stationaryVec4 y - Ω_rot • axialVec4 y) ν) = _
    rw [hgroup, hK_sq, hlK]
    let r0 := kerrSchildRadius4 a y
    let u0 := (y 1) ^ 2 + (y 2) ^ 2
    let Rg := r0 ^ 2 + M ^ 2
    let Dg := r0 ^ 4 + M ^ 2 * (y 3) ^ 2
    have hF_z : r0 ^ 2 * u0 + Rg * (y 3) ^ 2 - r0 ^ 2 * Rg = 0 := by
      dsimp only [r0, u0, Rg]; linarith [hF]
    have hpoly_gKK :
        (-4 * M ^ 2 * Rg ^ 2 * Dg + u0 * Rg ^ 2 * Dg +
          2 * M * r0 ^ 3 * M ^ 2 * (2 * Rg - u0) ^ 2) =
        (r0 - M) ^ 2 *
          (-(r0 ^ 2) * (4 * M ^ 6 + 8 * M ^ 4 * r0 ^ 2 + 4 * M ^ 2 * r0 ^ 4 -
            (5 * M ^ 4 + 2 * M ^ 3 * r0 + 6 * M ^ 2 * r0 ^ 2 + 2 * M * r0 ^ 3 + r0 ^ 4) * u0 +
            M ^ 2 * u0 ^ 2)) +
        M ^ 2 * Rg * (-4 * M ^ 2 + u0) * (r0 ^ 2 * u0 + Rg * (y 3) ^ 2 - r0 ^ 2 * Rg) := by
      dsimp only [Rg, Dg]; ring
    rw [hF_z, mul_zero, add_zero] at hpoly_gKK
    change -1 + u0 / (4 * M ^ 2) + 2 * M * r0 ^ 3 / Dg * (1 - u0 / (2 * Rg)) ^ 2 =
      (r0 - M) ^ 2 * (-(r0 ^ 2) * (4 * M ^ 6 + 8 * M ^ 4 * r0 ^ 2 + 4 * M ^ 2 * r0 ^ 4 -
        (5 * M ^ 4 + 2 * M ^ 3 * r0 + 6 * M ^ 2 * r0 ^ 2 + 2 * M * r0 ^ 3 + r0 ^ 4) * u0 +
        M ^ 2 * u0 ^ 2) / (4 * M ^ 2 * Rg ^ 2 * Dg))
    have hRg_ne : Rg ≠ 0 := hra_ne
    have hDg_ne : Dg ≠ 0 := hD_ne
    have hden_all : 4 * M ^ 2 * Rg ^ 2 * Dg ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hM_ne))
        (pow_ne_zero 2 hRg_ne)) hDg_ne
    have hlhs_div :
        -1 + u0 / (4 * M ^ 2) + 2 * M * r0 ^ 3 / Dg * (1 - u0 / (2 * Rg)) ^ 2 =
          (-4 * M ^ 2 * Rg ^ 2 * Dg + u0 * Rg ^ 2 * Dg +
            2 * M * r0 ^ 3 * M ^ 2 * (2 * Rg - u0) ^ 2) / (4 * M ^ 2 * Rg ^ 2 * Dg) := by
      rw [eq_div_iff hden_all]
      field_simp [hM_ne, hRg_ne, hDg_ne]
      ring
    rw [hlhs_div, hpoly_gKK, mul_div_assoc]
  have hflow_periodic : IsEffectivePeriodicKillingFlow4 axialVec4 axialFlow4 g (stationaryCylinder4 Ω₃) :=
    { killing := hZ_kill
      commutes_stationary := fun x _ => by
        ext σ
        unfold lieBracket4 stationaryVec4 axialVec4
        have h1 := differentiableAt_coord4 1 x
        have h2 := differentiableAt_coord4 2 x
        fin_cases σ <;>
          simp [basisVec4, pderiv4_const, pderiv4_neg, pderiv4_coord]
      flow_smooth := fun μ => by
        have hθ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1) := contDiff_fst
        have hx_p : ∀ ν : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 ν) :=
          fun ν => (contDiff_coord4 ν).comp contDiff_snd
        fin_cases μ <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, axialFlow4,
            mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
        · exact (hx_p 0).contDiffOn
        · exact (((Real.contDiff_cos.comp hθ).mul (hx_p 1)).sub
            ((Real.contDiff_sin.comp hθ).mul (hx_p 2))).contDiffOn
        · exact (((Real.contDiff_sin.comp hθ).mul (hx_p 1)).add
            ((Real.contDiff_cos.comp hθ).mul (hx_p 2))).contDiffOn
        · exact (hx_p 3).contDiffOn
      flow_maps := fun θ x hx => by
        change (3 / 4 : ℝ) < (((axialFlow4 θ x) 1) ^ 2 + ((axialFlow4 θ x) 2) ^ 2) / (2 * M ^ 2) +
          ((axialFlow4 θ x) 3) ^ 2 / M ^ 2
        have hcs := Real.cos_sq_add_sin_sq θ
        have hrho : ((axialFlow4 θ x) 1) ^ 2 + ((axialFlow4 θ x) 2) ^ 2 = (x 1) ^ 2 + (x 2) ^ 2 := by
          simp only [axialFlow4, mkVec4_one, mkVec4_two]
          linear_combination ((x 1) ^ 2 + (x 2) ^ 2) * hcs
        rw [hrho, show (axialFlow4 θ x) 3 = x 3 from rfl]
        exact hx
      flow_zero := fun x _ => by ext μ; fin_cases μ <;> simp [axialFlow4]
      flow_add := fun θ₁ θ₂ x _ => by
        ext μ; fin_cases μ <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, axialFlow4,
            mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
            Real.cos_add, Real.sin_add] <;> ring
      flow_stationary := fun θ s x _ => by
        ext μ; fin_cases μ <;> rfl
      flow_generator := fun x _ μ => by
        fin_cases μ <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, axialFlow4, axialVec4,
            mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
        · exact (hasDerivAt_const (0 : ℝ) (x 0)).deriv
        · exact (((Real.hasDerivAt_cos 0).mul_const (x 1)).sub
            ((Real.hasDerivAt_sin 0).mul_const (x 2))).deriv.trans (by simp)
        · exact (((Real.hasDerivAt_sin 0).mul_const (x 1)).add
            ((Real.hasDerivAt_cos 0).mul_const (x 2))).deriv.trans (by simp)
        · exact (hasDerivAt_const (0 : ℝ) (x 3)).deriv
      flow_period := fun x _ => by
        ext μ; fin_cases μ <;>
          simp [axialFlow4, Real.cos_two_pi, Real.sin_two_pi]
      effective_period := fun θ hθ0 hθ2pi => by
        let x_w : Vec4 := mkVec4 0 (2 * M) 0 0
        have hxw_mem : x_w ∈ stationaryCylinder4 Ω₃ := by
          change (3 / 4 : ℝ) < ((x_w 1) ^ 2 + (x_w 2) ^ 2) / (2 * M ^ 2) + (x_w 3) ^ 2 / M ^ 2
          simp only [x_w, mkVec4_one, mkVec4_two, mkVec4_three]
          field_simp [hM_ne]
          nlinarith [sq_pos_of_pos hM]
        refine ⟨x_w, hxw_mem, fun hfix => ?_⟩
        have h1 : axialFlow4 θ x_w 1 = x_w 1 := congr_fun hfix 1
        have h2 : axialFlow4 θ x_w 2 = x_w 2 := congr_fun hfix 2
        simp only [axialFlow4, x_w, mkVec4_one, mkVec4_two, mul_zero, sub_zero, add_zero] at h1 h2
        have hcos1 : Real.cos θ = 1 := by
          apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hM_ne)
          linarith
        have hhalf_pos : 0 < θ / 2 := by linarith
        have hhalf_lt : θ / 2 < Real.pi := by linarith
        have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
        have hdouble : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 :=
          calc Real.cos θ
              = Real.cos (2 * (θ / 2)) := by ring_nf
            _ = 2 * (Real.cos (θ / 2)) ^ 2 - 1 := Real.cos_two_mul (θ / 2)
            _ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
                linarith [Real.sin_sq_add_cos_sq (θ / 2)]
        nlinarith [sq_pos_of_pos hsin_pos] }
  refine ⟨
    Real.sqrt_pos.mpr (by norm_num),
    (by
        dsimp only [r_in]
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)),
    (fun i => by
        dsimp only [Ψ₃, ekPsi3]
        fin_cases i
        · simp only [Fin.zero_eta, mkVec3_zero]
          exact contDiffOn_const.mul ((coordCLM3 0).contDiff.contDiffOn)
        · simp only [Fin.mk_one, mkVec3_one]
          exact contDiffOn_const.mul ((coordCLM3 1).contDiff.contDiffOn)
        · simp only [Fin.reduceFinMk, mkVec3_two]
          exact contDiffOn_const.mul ((coordCLM3 2).contDiff.contDiffOn)),
    (fun i => by
        dsimp only [Ψ₃_inv, ekPsi3Inv]
        fin_cases i
        · simp only [Fin.zero_eta, mkVec3_zero]
          exact ((coordCLM3 0).contDiff.contDiffOn).div_const _
        · simp only [Fin.mk_one, mkVec3_one]
          exact ((coordCLM3 1).contDiff.contDiffOn).div_const _
        · simp only [Fin.reduceFinMk, mkVec3_two]
          exact ((coordCLM3 2).contDiff.contDiffOn).div_const _),
    hΨ_maps,
    hΨ_inv_maps,
    (fun u _ => hΨ_left u),
    (fun q _ => hΨ_right q),
    (by
        ext q
        constructor
        · intro hq
          refine ⟨ekPsi3Inv M q, ?_, hΨ_right q⟩
          change (1 : ℝ) ^ 2 < euclidNormSq3 (ekPsi3Inv M q)
          rw [one_pow, euclidNormSq3_ekPsi3Inv hM q]
          exact hq
        · rintro ⟨u, hu, rfl⟩
          change (1 : ℝ) < (((ekPsi3 M u) 0) ^ 2 + ((ekPsi3 M u) 1) ^ 2) / (2 * M ^ 2) +
            ((ekPsi3 M u) 2) ^ 2 / M ^ 2
          rw [← euclidNormSq3_ekPsi3Inv hM (ekPsi3 M u), hΨ_left u]
          have h1 : (1 : ℝ) ^ 2 < euclidNormSq3 u := hu
          linarith),
    hvac,
    hT_kill,
    (by
        refine ⟨3, by norm_num, fun x hx hnorm => ?_⟩
        have hreg : x ∈ kerrSchildRegDomain4 a :=
          (radius_gt_M_of_extremalKerrExterior hM ha hx).1
        have hsq : 9 < euclidNormSq3 (ekPsi3Inv M (spatialProj4 x)) := by
          have h9 : (3 : ℝ) ^ 2 < (euclidNorm3 (ekPsi3Inv M (spatialProj4 x))) ^ 2 := by
            dsimp only [Ψ₃_inv] at hnorm
            nlinarith [hnorm]
          unfold euclidNorm3 at h9
          rw [Real.sq_sqrt (by unfold euclidNormSq3; positivity)] at h9
          linarith
        rw [euclidNormSq3_ekPsi3Inv hM (spatialProj4 x)] at hsq
        have hsp0 : spatialProj4 x 0 = x 1 := rfl
        have hsp1 : spatialProj4 x 1 = x 2 := rfl
        have hsp2 : spatialProj4 x 2 = x 3 := rfl
        rw [hsp0, hsp1, hsp2] at hsq
        have hE3M : 1 < ((x 1) ^ 2 + (x 2) ^ 2) / ((3 * M) ^ 2 + a ^ 2) +
            (x 3) ^ 2 / (3 * M) ^ 2 := by
          rw [ha2]
          have h90 : (0 : ℝ) < 90 * M ^ 2 := by positivity
          have hmul : 9 * (90 * M ^ 2) <
              (((x 1) ^ 2 + (x 2) ^ 2) / (2 * M ^ 2) + (x 3) ^ 2 / M ^ 2) * (90 * M ^ 2) :=
            mul_lt_mul_of_pos_right hsq h90
          have hlhs : (((x 1) ^ 2 + (x 2) ^ 2) / (2 * M ^ 2) + (x 3) ^ 2 / M ^ 2) * (90 * M ^ 2) =
              45 * ((x 1) ^ 2 + (x 2) ^ 2) + 90 * (x 3) ^ 2 := by
            field_simp [hM_ne]; ring
          rw [hlhs] at hmul
          have hrhs : (((x 1) ^ 2 + (x 2) ^ 2) / ((3 * M) ^ 2 + M ^ 2) +
              (x 3) ^ 2 / (3 * M) ^ 2) * (90 * M ^ 2) =
              9 * ((x 1) ^ 2 + (x 2) ^ 2) + 10 * (x 3) ^ 2 := by
            field_simp [hM_ne]; ring
          have hgoal_mul : 1 * (90 * M ^ 2) <
              (((x 1) ^ 2 + (x 2) ^ 2) / ((3 * M) ^ 2 + M ^ 2) +
                (x 3) ^ 2 / (3 * M) ^ 2) * (90 * M ^ 2) := by
            rw [hrhs]
            nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
          exact lt_of_mul_lt_mul_right hgoal_mul (le_of_lt h90)
        have hr_gt_3M : 3 * M < kerrSchildRadius4 a x :=
          ((kerrSchildRadius4_cmp_ellipsoid (by positivity : 0 < 3 * M) hreg).2).mp hE3M
        unfold killingNorm4 quadForm4 bilinForm4 g kerrSchildKerrMetric4 stationaryVec4
        simp only [Fin.sum_univ_four, basisVec4_apply, Matrix.of_apply,
          minkowskiMat4_eq_tab4', tab4_zero, tab4_one, tab4_two, tab4_three,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, mul_one,
          zero_mul, mul_zero, add_zero]
        have hl0 : kerrSchildNullCov4 a x 0 = 1 := rfl
        rw [hl0, mul_one]
        unfold kerrSchildProfile4
        dsimp only
        have hden_pos := kerrSchildDenom_pos hreg
        have hlt1 : 2 * M * (kerrSchildRadius4 a x) ^ 3 /
            ((kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2) < 1 := by
          rw [div_lt_one hden_pos]
          have hr_pos := kerrSchildRadius4_pos hreg
          nlinarith [sq_nonneg (a * x 3), mul_pos (sq_pos_of_pos hr_pos) hr_pos]
        linarith),
    extremal_kerr_orthogonal_nontrapping hM ha,
    isOpen_extremalKerrAmbient3 M,
    (by
        have himg : Ω₃ = ekPsi3 M '' exteriorBall3 r_in := by
          ext q
          constructor
          · intro hq
            exact ⟨ekPsi3Inv M q, hΨ_inv_maps hq, hΨ_right q⟩
          · rintro ⟨u, hu, rfl⟩
            exact hΨ_maps hu
        rw [himg]
        have hΨ_cont : Continuous (ekPsi3 M) :=
          continuous_pi fun i => by
            fin_cases i <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ekPsi3,
                mkVec3_zero, mkVec3_one, mkVec3_two] <;>
              exact continuous_const.mul (continuous_apply _)
        exact (isPathConnected_exteriorBall3 (Real.sqrt_nonneg _)).isConnected.image
          (ekPsi3 M) hΨ_cont.continuousOn),
    hhor_sub_W,
    hflow_periodic,
    (fun θ x hx => by
        rw [hhor_eq] at hx ⊢
        have hcs := Real.cos_sq_add_sin_sq θ
        have hrho : ((axialFlow4 θ x) 1) ^ 2 + ((axialFlow4 θ x) 2) ^ 2 = (x 1) ^ 2 + (x 2) ^ 2 := by
          simp only [axialFlow4, mkVec4_one, mkVec4_two]
          linear_combination ((x 1) ^ 2 + (x 2) ^ 2) * hcs
        rw [hrho, show (axialFlow4 θ x) 3 = x 3 from rfl]
        exact hx),
    (div_ne_zero ha_ne (by positivity)),
    (fun x _ h0 => by
        have h00 := congr_fun h0 0
        simp [stationaryVec4, axialVec4, basisVec4] at h00),
    (fun x hx => by
        rcases hhor_r_eq_M x hx with ⟨hreg, hrM⟩
        change killingNorm4 K_gen g x = 0
        rw [hgKK_fac x hreg, hrM, sub_self, zero_pow two_ne_zero, zero_mul]),
    (fun x hx v hdir => by
        rcases hhor_r_eq_M x hx with ⟨hreg, hrM⟩
        have hE1 : ((x 1) ^ 2 + (x 2) ^ 2) / (2 * M ^ 2) + (x 3) ^ 2 / M ^ 2 = 1 :=
          (hhor_eq x).mp hx
        have hfn_eq : (fun y : Vec4 => euclidNormSq3 (ekPsi3Inv M (spatialProj4 y))) =
            fun y : Vec4 => ((y 1) ^ 2 + (y 2) ^ 2) / (2 * M ^ 2) + (y 3) ^ 2 / M ^ 2 := by
          ext y; exact euclidNormSq3_ekPsi3Inv hM (spatialProj4 y)
        rw [hfn_eq] at hdir
        have hc1 := differentiableAt_coord4 1 x
        have hc2 := differentiableAt_coord4 2 x
        have hc3 := differentiableAt_coord4 3 x
        have hc1_2 := (hc1.hasFDerivAt.pow 2).differentiableAt
        have hc2_2 := (hc2.hasFDerivAt.pow 2).differentiableAt
        have hc3_2 := (hc3.hasFDerivAt.pow 2).differentiableAt
        have hu_d : DifferentiableAt ℝ (fun y : Vec4 => ((y 1) ^ 2 + (y 2) ^ 2) / (2 * M ^ 2)) x :=
          differentiableAt_div4 (hc1_2.fun_add hc2_2) (differentiableAt_const _) (by positivity)
        have hv_d : DifferentiableAt ℝ (fun y : Vec4 => (y 3) ^ 2 / M ^ 2) x :=
          differentiableAt_div4 hc3_2 (differentiableAt_const _) (by positivity)
        have hpd : ∀ μ : Fin 4,
            pderiv4 μ (fun y : Vec4 => ((y 1) ^ 2 + (y 2) ^ 2) / (2 * M ^ 2) + (y 3) ^ 2 / M ^ 2) x =
              (2 * x 1 * pderiv4 μ (fun y : Vec4 => y 1) x +
               2 * x 2 * pderiv4 μ (fun y : Vec4 => y 2) x) / (2 * M ^ 2) +
              (2 * x 3 * pderiv4 μ (fun y : Vec4 => y 3) x) / M ^ 2 := by
          intro μ
          have hdiv1 : (fun y : Vec4 => ((y 1) ^ 2 + (y 2) ^ 2) / (2 * M ^ 2)) =
              fun y => (1 / (2 * M ^ 2)) * ((y 1) ^ 2 + (y 2) ^ 2) := by ext y; ring
          have hdiv2 : (fun y : Vec4 => (y 3) ^ 2 / M ^ 2) =
              fun y => (1 / M ^ 2) * (y 3) ^ 2 := by ext y; ring
          rw [pderiv4_add hu_d hv_d μ, hdiv1, hdiv2,
              pderiv4_const_mul (hc1_2.fun_add hc2_2) _ μ,
              pderiv4_const_mul hc3_2 _ μ,
              pderiv4_add hc1_2 hc2_2 μ,
              pderiv4_pow hc1 2 μ, pderiv4_pow hc2 2 μ, pderiv4_pow hc3 2 μ]
          norm_num; ring
        unfold dirDeriv4 at hdir
        simp_rw [hpd] at hdir
        simp only [Fin.sum_univ_four, pderiv4_coord, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hdir
        have hu_z : (x 1) ^ 2 + (x 2) ^ 2 - 2 * (M ^ 2 - (x 3) ^ 2) = 0 := by
          have hE1' := hE1
          field_simp [hM_ne] at hE1'
          linarith
        have hKlow :
            bilinForm4 (kerrSchildKerrMetric4 M a x) (K_gen x) v =
              v 1 * (x 1 / (2 * M)) + v 2 * (x 2 / (2 * M)) + v 3 * (x 3 / M) := by
          unfold bilinForm4 kerrSchildKerrMetric4 kerrSchildProfile4 kerrSchildNullCov4
          dsimp only [K_gen, Ω_rot, stationaryVec4, axialVec4]
          rw [hrM]
          simp only [Fin.sum_univ_four, Matrix.of_apply, minkowskiMat4_eq_tab4', tab4_zero, tab4_one, tab4_two, tab4_three,
            Fin.isValue, Fin.reduceEq, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            basisVec4_apply, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
          have ha2' : M ^ 2 + a ^ 2 = 2 * M ^ 2 := by rw [ha2]; ring
          have hDa' : M ^ 4 + a ^ 2 * (x 3) ^ 2 = M ^ 2 * (M ^ 2 + (x 3) ^ 2) := by rw [ha2]; ring
          have hMp_ne : M ^ 2 + (x 3) ^ 2 ≠ 0 := by positivity
          rw [ha2', hDa', ← sub_eq_zero]
          let num_Klow : ℝ :=
            -((x 1) ^ 2 + (x 2) ^ 2) *
              (2 * M ^ 2 * v 0 + M * v 1 * x 1 + M * v 2 * x 2 + 2 * M * v 3 * x 3 -
                a * v 1 * x 2 + a * v 2 * x 1) * (a ^ 2 - M ^ 2) -
            M ^ 2 *
              (2 * M ^ 2 * v 0 + M * v 1 * x 1 + M * v 2 * x 2 + 2 * M * v 3 * x 3 -
                a * v 1 * x 2 + a * v 2 * x 1) *
              ((x 1) ^ 2 + (x 2) ^ 2 - 2 * (M ^ 2 - (x 3) ^ 2))
          have hnum_z : num_Klow = 0 := by
            dsimp only [num_Klow]
            rw [show a ^ 2 - M ^ 2 = 0 by linarith [ha2], hu_z]
            ring
          trans num_Klow / (4 * M ^ 4 * (M ^ 2 + (x 3) ^ 2))
          · dsimp only [num_Klow]
            field_simp [hM_ne, hMp_ne]
            ring
          · rw [hnum_z, zero_div]
        change bilinForm4 (kerrSchildKerrMetric4 M a x) (K_gen x) v = 0
        rw [hKlow]
        field_simp [hM_ne] at hdir ⊢
        linarith),
    (fun x hx => by
        rcases hhor_r_eq_M x hx with ⟨hreg, hrM⟩
        have hx_amb : x ∈ stationaryCylinder4 Ω₃ := hhor_sub_W hx
        refine covDerivVec4_self_eq_zero_of_pderiv_killingNorm_zero
          hvac.toIsSmoothLorentzianMetric4 hK_kill hx_amb fun ν => ?_
        have hev : killingNorm4 K_gen g =ᶠ[nhds x]
            fun y => (kerrSchildRadius4 a y - M) ^ 2 * Φ_K y := by
          filter_upwards [(isOpen_kerrSchildRegDomain4 a).mem_nhds hreg] with y hy
          exact hgKK_fac y hy
        rw [pderiv4_eq_of_eventuallyEq hev ν]
        have hr_d : DifferentiableAt ℝ (kerrSchildRadius4 a) x :=
          (((contDiffOn_kerrSchildRadius4 a).contDiffAt
            ((isOpen_kerrSchildRegDomain4 a).mem_nhds hreg)).of_le (by simp)).differentiableAt one_ne_zero
        have hrm_d : DifferentiableAt ℝ (fun y => kerrSchildRadius4 a y - M) x :=
          hr_d.fun_sub (differentiableAt_const M)
        have hrm2_d : DifferentiableAt ℝ (fun y => (kerrSchildRadius4 a y - M) ^ 2) x :=
          (hrm_d.hasFDerivAt.pow 2).differentiableAt
        have hΦ_d : DifferentiableAt ℝ Φ_K x := by
          dsimp only [Φ_K]
          have hc1 := differentiableAt_coord4 1 x
          have hc2 := differentiableAt_coord4 2 x
          have hc3 := differentiableAt_coord4 3 x
          have hu : DifferentiableAt ℝ (fun y : Vec4 => (y 1) ^ 2 + (y 2) ^ 2) x :=
            ((hc1.hasFDerivAt.pow 2).differentiableAt).fun_add
              ((hc2.hasFDerivAt.pow 2).differentiableAt)
          have hr2 := (hr_d.hasFDerivAt.pow 2).differentiableAt
          have hr3 := (hr_d.hasFDerivAt.pow 3).differentiableAt
          have hr4 := (hr_d.hasFDerivAt.pow 4).differentiableAt
          have hp1 : DifferentiableAt ℝ
              (fun y => 4 * M ^ 6 + 8 * M ^ 4 * (kerrSchildRadius4 a y) ^ 2 +
                4 * M ^ 2 * (kerrSchildRadius4 a y) ^ 4) x :=
            ((differentiableAt_const _).fun_add (hr2.const_mul _)).fun_add (hr4.const_mul _)
          have hp2 : DifferentiableAt ℝ
              (fun y => (5 * M ^ 4 + 2 * M ^ 3 * kerrSchildRadius4 a y +
                6 * M ^ 2 * (kerrSchildRadius4 a y) ^ 2 +
                2 * M * (kerrSchildRadius4 a y) ^ 3 + (kerrSchildRadius4 a y) ^ 4) *
                ((y 1) ^ 2 + (y 2) ^ 2)) x :=
            ((((((differentiableAt_const _).fun_add (hr_d.const_mul _)).fun_add
              (hr2.const_mul _)).fun_add (hr3.const_mul _)).fun_add hr4).fun_mul hu)
          have hnum : DifferentiableAt ℝ
              (fun y => -(kerrSchildRadius4 a y) ^ 2 *
                (4 * M ^ 6 + 8 * M ^ 4 * (kerrSchildRadius4 a y) ^ 2 +
                  4 * M ^ 2 * (kerrSchildRadius4 a y) ^ 4 -
                  (5 * M ^ 4 + 2 * M ^ 3 * kerrSchildRadius4 a y +
                    6 * M ^ 2 * (kerrSchildRadius4 a y) ^ 2 +
                    2 * M * (kerrSchildRadius4 a y) ^ 3 + (kerrSchildRadius4 a y) ^ 4) *
                    ((y 1) ^ 2 + (y 2) ^ 2) +
                  M ^ 2 * ((y 1) ^ 2 + (y 2) ^ 2) ^ 2)) x :=
            hr2.neg.fun_mul ((hp1.fun_sub hp2).fun_add
              (((hu.hasFDerivAt.pow 2).differentiableAt).const_mul _))
          have hden : DifferentiableAt ℝ
              (fun y => 4 * M ^ 2 * ((kerrSchildRadius4 a y) ^ 2 + M ^ 2) ^ 2 *
                ((kerrSchildRadius4 a y) ^ 4 + M ^ 2 * (y 3) ^ 2)) x :=
            ((((hr2.fun_add (differentiableAt_const _)).hasFDerivAt.pow 2).differentiableAt).const_mul _).fun_mul
              (hr4.fun_add (((hc3.hasFDerivAt.pow 2).differentiableAt).const_mul _))
          have hden_ne : 4 * M ^ 2 * ((kerrSchildRadius4 a x) ^ 2 + M ^ 2) ^ 2 *
              ((kerrSchildRadius4 a x) ^ 4 + M ^ 2 * (x 3) ^ 2) ≠ 0 := by
            rw [hrM]; positivity
          exact differentiableAt_div4 hnum hden hden_ne
        rw [pderiv4_mul hrm2_d hΦ_d ν, pderiv4_pow hrm_d 2 ν, hrM, sub_self]
        norm_num)⟩

/-- Explicit construction of the `RotatingDegenerateVacuumExterior4` structure on 4D Kerr–Schild
extremal Kerr (`M > 0`, `|a| = M`), witnessing joint non-vacuity of all smooth Einstein vacuum,
orthogonal nontrapping (`NT`), and rotating degenerate (`κ = 0`) Killing horizon collar
hypotheses. -/
def extremalKerrRotatingDegenerateExterior4
    (M a : ℝ) (hM : 0 < M) (ha : |a| = M) :
    RotatingDegenerateVacuumExterior4 :=
  let hp := extremalKerrRotatingDegenerateExterior4_props M a hM ha
  { r_in := Real.sqrt (3 / 4)
    r_in_pos := hp.1
    r_in_lt_one := hp.2.1
    Ω₃ := extremalKerrAmbient3 M
    Q := extremalKerrExterior3 M
    Ψ₃ := ekPsi3 M
    Ψ₃_inv := ekPsi3Inv M
    Ψ₃_smooth := hp.2.2.1
    Ψ₃_inv_smooth := hp.2.2.2.1
    Ψ₃_maps_ambient := hp.2.2.2.2.1
    Ψ₃_inv_maps_ambient := hp.2.2.2.2.2.1
    Ψ₃_left_inv := hp.2.2.2.2.2.2.1
    Ψ₃_right_inv := hp.2.2.2.2.2.2.2.1
    Q_eq_image := hp.2.2.2.2.2.2.2.2.1
    g := kerrSchildKerrMetric4 M a
    vacuum := hp.2.2.2.2.2.2.2.2.2.1
    stationary_killing := hp.2.2.2.2.2.2.2.2.2.2.1
    asymptotically_timelike := hp.2.2.2.2.2.2.2.2.2.2.2.1
    temporal_function := by
      refine ⟨fun x => x 0, (contDiff_coord4 0).contDiffOn, ?_, ?_⟩
      · intro x _
        unfold dirDeriv4 stationaryVec4
        simp [basisVec4, pderiv4_coord]
      · intro x hx
        have hsub : extremalKerrExterior3 M ⊆ extremalKerrAmbient3 M := fun q hq => by
          change (1 : ℝ) < ((q 0) ^ 2 + (q 1) ^ 2) / (2 * M ^ 2) + (q 2) ^ 2 / M ^ 2 at hq
          change (3 / 4 : ℝ) < ((q 0) ^ 2 + (q 1) ^ 2) / (2 * M ^ 2) + (q 2) ^ 2 / M ^ 2
          linarith only [hq]
        have hx_reg : x ∈ kerrSchildRegDomain4 a :=
          (extremalKerrAmbient_sub_kerrSchildRegDomain4 hM ha (hsub hx)).1
        simp only [pderiv4_coord, Fin.sum_univ_four, Fin.isValue, ↓reduceIte,
          Fin.reduceEq, mul_one, mul_zero, add_zero]
        rw [inv_kerrSchildKerrMetric4 hx_reg]
        dsimp only [kerrSchildInvMat4, kerrSchildNullVec4, kerrSchildNullCov4]
        simp only [Matrix.of_apply, mkVec4_zero]
        have hm0 : minkowskiMat4 0 0 = -1 := rfl
        rw [hm0]
        have hr_pos : 0 < kerrSchildRadius4 a x := kerrSchildRadius4_pos hx_reg
        have hden_pos : 0 < (kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2 :=
          add_pos_of_pos_of_nonneg (pow_pos hr_pos 4) (by positivity)
        have hH_pos : 0 < kerrSchildProfile4 M a x := by
          unfold kerrSchildProfile4
          exact div_pos (mul_pos (mul_pos two_pos hM) (pow_pos hr_pos 3)) hden_pos
        linarith only [hH_pos]
    orthogonal_nontrapping := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
    W_col := extremalKerrAmbient3 M
    W_col_open := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    W_col_connected := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    W_col_sub := Subset.rfl
    horizon_sub_collar := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    Z_col := axialVec4
    Φ_col := axialFlow4
    periodic_collar_flow := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    flow_preserves_horizon := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    Ω_rot := a / (2 * M ^ 2)
    Ω_rot_ne_zero := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    generator_nonvanishing := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    generator_null_on_horizon := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    generator_normal_to_horizon := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    generator_degenerate_zero_gravity := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }

/-- Explicit field identifications certifying that `extremalKerrRotatingDegenerateExterior4 M a hM ha`
instantiates the global Kerr–Schild extremal Kerr metric, exterior domain, axial Killing field, and
horizon angular velocity `Ω_rot = a / (2 M²)`. -/
theorem extremalKerrRotatingDegenerateExterior4_fields
    (M a : ℝ) (hM : 0 < M) (ha : |a| = M) :
    let S := extremalKerrRotatingDegenerateExterior4 M a hM ha
    S.g = kerrSchildKerrMetric4 M a ∧
    S.Ω₃ = extremalKerrAmbient3 M ∧
    S.Q = extremalKerrExterior3 M ∧
    S.Z_col = axialVec4 ∧
    S.Φ_col = axialFlow4 ∧
    S.Ω_rot = a / (2 * M ^ 2) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end TruthMines.DegenerateErgoregionKillingExtension
