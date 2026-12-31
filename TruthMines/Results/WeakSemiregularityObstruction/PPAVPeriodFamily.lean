module

public import TruthMines.Results.WeakSemiregularityObstruction.Statement
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.Converse
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.Poincare
public import TruthMines.Core.AlgebraicGeometry.Hodge.HodgeCovectorWedge
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Principally Polarized Abelian Variety Siegel Period Family and Analytic Total Space (`g ≥ 3`)

Constructs the 1-parameter affine-linear symmetric Siegel period family
`ppavPeriodData g : PolarizedPeriodData g` over `B = Metric.ball (0 : ℂ) (1 / 8)` for the
principally polarized abelian threefold `Y₀ = (T³ / K)^hat` (`K` of order `8`,
`Ω_A(t) = i [[2, -2, 1], [-2, 4, -2], [1, -2, 3/2]] + t [[0, 0, 1], [0, 0, 0], [1, 0, 0]] ∈ ℌ₃`,
extended by `⊕ i I_{g-3}` for `g ≥ 3`), together with:
- its canonical `PrincipalMarking` on every fiber from `riemannPeriodConverse`,
- its Hausdorff Kodaira–Spencer complex-analytic total space
  `ppavAnalyticTotalSpace g : AnalyticTotalSpace (ppavPeriodData g) (PPAVTotalSpace g)`,
- the holomorphic zero-section slice `ppavSlice g : PPAVTotalSpace 3 → PPAVTotalSpace g` and
  central-fiber projection `ppavTorusProj g : ComplexTorus L₀(g) → ComplexTorus L₀(3)`, and
- horizontal Hodge `(p, p)`-purity and lattice integrality/rationality of all pulled-back powers of
  the foundational `3`-dimensional principal Riemann form across `B`.
-/

@[expose] public section

namespace TruthMines.Results.WeakSemiregularityObstruction

open Complex Set Filter
open scoped BigOperators ContDiff Manifold Matrix Topology
open TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral

noncomputable section

/-! ### 1. Exact `3 × 3` symmetric PPAV Siegel matrices -/

/-- Radius `ε = 1 / 8` of the analytic Siegel base disk `B = Metric.ball 0 (1 / 8)`. -/
def ppavRadius : ℝ := 1 / 8

theorem ppavRadius_pos : 0 < ppavRadius := by norm_num [ppavRadius]

/-- Central imaginary period matrix `Y_{A,0} = (1/2) P⁻¹ P⁻ᵀ` of the principally polarized
abelian threefold `Y₀ = (T³ / K)^hat`. -/
def ppavImZero3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(2 : ℝ), -2,  1;
     -2,       4, -2;
      1,      -2,  3 / 2]

/-- Exact rational inverse `Y_{A,0}⁻¹ = 2 Pᵀ P` of `ppavImZero3`. -/
def ppavImZeroInv3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 : ℝ), 1 / 2, 0;
      1 / 2,  1,     1;
      0,      1,     2]

/-- Symmetric Siegel velocity matrix `V_A = (1/2) P⁻¹ S P⁻ᵀ = E_{0,2} + E_{2,0}`. -/
def ppavVelReal3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(0 : ℝ), 0, 1;
      0,      0, 0;
      1,      0, 0]

/-- Complexified Siegel velocity matrix `V_A`. -/
def ppavVel3 : Matrix (Fin 3) (Fin 3) ℂ :=
  ppavVelReal3.map Complex.ofReal

theorem ppavImZero3_isSymm : ppavImZero3.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ppavImZero3]

theorem ppavVelReal3_isSymm : ppavVelReal3.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ppavVelReal3]

theorem ppavVel3_isSymm : ppavVel3.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ppavVel3, ppavVelReal3]

theorem ppavImZero3_mul_inv : ppavImZero3 * ppavImZeroInv3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [ppavImZero3, ppavImZeroInv3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

theorem ppavImZeroInv3_mul : ppavImZeroInv3 * ppavImZero3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [ppavImZero3, ppavImZeroInv3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

/-- Quadratic positivity bound `(3 / 8) (a² + b² + c²) ≤ uᵀ (Y_{A,0} + s V_A) u` for `|s| ≤ 1 / 8`,
where `a = 2 u₀ - 2 u₁ + u₂`, `b = 2 u₁ - u₂`, `c = u₂`. -/
theorem ppavIm3_posDef_of_abs_le {s : ℝ} (hs : |s| ≤ ppavRadius) :
    (ppavImZero3 + s • ppavVelReal3).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ppavImZero3, ppavVelReal3, star]
  · intro u hu
    have hs1 : -(1 / 8 : ℝ) ≤ s := by
      have h := (abs_le.mp hs).1; norm_num [ppavRadius] at h; exact h
    have hs2 : s ≤ (1 / 8 : ℝ) := by
      have h := (abs_le.mp hs).2; norm_num [ppavRadius] at h; exact h
    let a : ℝ := 2 * u 0 - 2 * u 1 + u 2
    let b : ℝ := 2 * u 1 - u 2
    let c : ℝ := u 2
    have hquad : dotProduct (star u) ((ppavImZero3 + s • ppavVelReal3) *ᵥ u) =
        (1 / 2 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) + s * (a + b) * c := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, star_trivial, Pi.star_apply,
        ppavImZero3, ppavVelReal3, a, b, c]
      norm_num
      ring
    have habc_ne : a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 := by
      intro h0
      apply hu
      have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
      have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
      have hc0 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
      have hu2 : u 2 = 0 := hc0
      have hu1 : u 1 = 0 := by dsimp [b, c] at hb0 hc0; linarith
      have hu0 : u 0 = 0 := by dsimp [a] at ha0; linarith
      ext i
      fin_cases i
      · simpa using hu0
      · simpa using hu1
      · simpa using hu2
    have habc_pos : 0 < a ^ 2 + b ^ 2 + c ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm habc_ne)
    have hbound : -(1 / 8 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) ≤ s * (a + b) * c := by
      by_cases hsc : 0 ≤ (a + b) * c
      · have h1 : -(1 / 8 : ℝ) * ((a + b) * c) ≤ s * ((a + b) * c) :=
          mul_le_mul_of_nonneg_right hs1 hsc
        have h2 : (a + b) * c ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
          nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - c)]
        nlinarith
      · have hsc' : (a + b) * c < 0 := lt_of_not_ge hsc
        have h1 : s * ((a + b) * c) ≥ (1 / 8 : ℝ) * ((a + b) * c) :=
          mul_le_mul_of_nonpos_right hs2 (le_of_lt hsc')
        have h2 : -(a ^ 2 + b ^ 2 + c ^ 2) ≤ (a + b) * c := by
          nlinarith [sq_nonneg (a - b), sq_nonneg (a + b + c)]
        nlinarith
    rw [hquad]
    linarith

/-! ### 2. Block-padded `g × g` symmetric Siegel period family `ppavOmega g t` -/

/-- Block-padded `g × g` central imaginary matrix `Y_{A,0} ⊕ I_{g-3}`. -/
def ppavImZero (g : ℕ) : Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun i j =>
    if hi : i.val < 3 then
      if hj : j.val < 3 then ppavImZero3 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0

/-- Block-padded `g × g` symmetric velocity matrix `V_A ⊕ 0_{g-3}` (for `3 ≤ g`, and `0` for `g < 3`). -/
def ppavVelMat (g : ℕ) : Matrix (Fin g) (Fin g) ℝ :=
  if 3 ≤ g then
    Matrix.of fun i j =>
      if hi : i.val < 3 then
        if hj : j.val < 3 then ppavVelReal3 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else 0
  else 0

/-- Central imaginary period matrix for general `g : ℕ`: `Y_{A,0} ⊕ I_{g-3}` when `3 ≤ g`,
and `I_g` when `g < 3`. -/
def ppavImBase (g : ℕ) : Matrix (Fin g) (Fin g) ℝ :=
  if 3 ≤ g then ppavImZero g else 1

/-- Explicit inverse of `ppavImBase g` for every `g : ℕ`. -/
def ppavImBaseInv (g : ℕ) : Matrix (Fin g) (Fin g) ℝ :=
  if 3 ≤ g then
    Matrix.of fun i j =>
      if hi : i.val < 3 then
        if hj : j.val < 3 then ppavImZeroInv3 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if i = j then 1 else 0
  else 1

theorem ppavImBase_mul_inv (g : ℕ) : ppavImBase g * ppavImBaseInv g = 1 := by
  unfold ppavImBase ppavImBaseInv
  split_ifs with hg
  · ext i j
    simp only [ppavImZero, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hi : i.val < 3
    · by_cases hj : j.val < 3
      · let emb : Fin 3 ↪ Fin g :=
          ⟨fun a => ⟨a.val, lt_of_lt_of_le a.isLt hg⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
        · rw [Finset.sum_map]
          have hsum : (∑ a : Fin 3,
              (if hi' : i.val < 3 then
                if ha' : (emb a).val < 3 then ppavImZero3 ⟨i.val, hi'⟩ ⟨(emb a).val, ha'⟩ else 0
               else if i = emb a then 1 else 0) *
              (if ha'' : (emb a).val < 3 then
                if hj' : j.val < 3 then ppavImZeroInv3 ⟨(emb a).val, ha''⟩ ⟨j.val, hj'⟩ else 0
               else if emb a = j then 1 else 0)) =
              (ppavImZero3 * ppavImZeroInv3) ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun a _ => ?_
            have ha : (emb a).val < 3 := a.isLt
            have hfa : (⟨(emb a).val, ha⟩ : Fin 3) = a := Fin.ext rfl
            simp [hi, hj, ha, hfa]
          rw [hsum, ppavImZero3_mul_inv]
          have heq : ((⟨i.val, hi⟩ : Fin 3) = ⟨j.val, hj⟩) ↔ (i = j) := by
            constructor
            · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro h; subst h; rfl
          simp [Matrix.one_apply, heq]
        · intro k _ hk_not
          have hk3 : ¬ k.val < 3 := fun hk3 =>
            hk_not (Finset.mem_map.mpr ⟨⟨k.val, hk3⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hi, hk3]
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp only [hij, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k.val < 3 <;> simp [hi, hj, hk]
    · by_cases hj : j.val < 3
      · have hij : i ≠ j := fun h => hi (h ▸ hj)
        simp only [hij, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k.val < 3
        · have hik : i ≠ k := fun h => hi (h ▸ hk)
          simp [hi, hj, hk, hik]
        · have hkj : k ≠ j := fun h => hk (h ▸ hj)
          simp [hi, hk, hkj]
      · rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro k _ hki
          have hik : i ≠ k := Ne.symm hki
          by_cases hk : k.val < 3 <;> simp [hi, hk, hik]
        · simp
  · exact Matrix.one_mul 1

/-- Affine-linear `g × g` period family on the whole complex plane (before disk clipping). -/
def ppavOmegaLinear (g : ℕ) (t : ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Complex.I • (ppavImBase g).map Complex.ofReal + t • (ppavVelMat g).map Complex.ofReal

/-- Symmetric Siegel period family `ppavOmega g t`: equals `ppavOmegaLinear g t` on
`Metric.ball 0 (1 / 8)` and `ppavOmegaLinear g 0` outside. -/
def ppavOmega (g : ℕ) (t : ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  if ‖t‖ < ppavRadius then ppavOmegaLinear g t else ppavOmegaLinear g 0

theorem ppavOmega_of_mem {g : ℕ} {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) ppavRadius) :
    ppavOmega g t = ppavOmegaLinear g t := by
  have hlt : ‖t‖ < ppavRadius := by simpa [Metric.mem_ball, dist_zero_right] using ht
  simp [ppavOmega, hlt]

theorem ppavOmega_zero (g : ℕ) :
    ppavOmega g 0 = Complex.I • (ppavImBase g).map Complex.ofReal := by
  simp [ppavOmega, ppavRadius_pos, ppavOmegaLinear]

theorem ppavOmega_holomorphic (g : ℕ) (i j : Fin g) :
    ContDiffOn ℂ ∞ (fun t : ℂ => ppavOmega g t i j) (Metric.ball (0 : ℂ) ppavRadius) := by
  have hlin : ContDiffOn ℂ ∞ (fun t : ℂ => ppavOmegaLinear g t i j)
      (Metric.ball (0 : ℂ) ppavRadius) := by
    dsimp only [ppavOmegaLinear, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    exact contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const)
  exact hlin.congr (fun t ht => by rw [ppavOmega_of_mem ht])

theorem ppavImBase_isSymm (g : ℕ) : (ppavImBase g).IsSymm := by
  unfold ppavImBase
  split_ifs with hg
  · ext i j
    simp only [Matrix.transpose_apply, ppavImZero, Matrix.of_apply]
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
    · simp only [hi, hj, ↓reduceDIte]
      have hs := congrFun (congrFun ppavImZero3_isSymm.eq ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simpa [Matrix.transpose_apply] using hs
    · have hji : j ≠ i := fun h => hj (h ▸ hi)
      simp [hi, hj, hji]
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp [hi, hj, hij]
    · simp [hi, hj, eq_comm]
  · exact Matrix.isSymm_one

theorem ppavVelMat_isSymm (g : ℕ) : (ppavVelMat g).IsSymm := by
  unfold ppavVelMat
  split_ifs with hg
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
    · simp only [hi, hj, ↓reduceDIte]
      have hs := congrFun (congrFun ppavVelReal3_isSymm.eq ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simpa [Matrix.transpose_apply] using hs
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  · exact Matrix.isSymm_zero

theorem ppavOmegaLinear_isSymm (g : ℕ) (t : ℂ) : (ppavOmegaLinear g t).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, ppavOmegaLinear, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply]
  have h1 : ppavImBase g j i = ppavImBase g i j :=
    congrFun (congrFun (ppavImBase_isSymm g).eq i) j
  have h2 : ppavVelMat g j i = ppavVelMat g i j :=
    congrFun (congrFun (ppavVelMat_isSymm g).eq i) j
  rw [h1, h2]

theorem ppavOmega_isSymm (g : ℕ) (t : ℂ) : (ppavOmega g t).IsSymm := by
  unfold ppavOmega
  split_ifs <;> exact ppavOmegaLinear_isSymm g _

theorem ppavOmega_im_eq (g : ℕ) (t : ℂ) :
    (ppavOmega g t).map Complex.im =
      ppavImBase g + (if ‖t‖ < ppavRadius then t.im else 0) • ppavVelMat g := by
  unfold ppavOmega
  split_ifs with ht
  · ext i j
    simp [ppavOmegaLinear]
  · ext i j
    simp [ppavOmegaLinear]

theorem ppavOmega_im_posDef (g : ℕ) (t : ℂ) : ((ppavOmega g t).map Complex.im).PosDef := by
  rw [ppavOmega_im_eq]
  let s : ℝ := if ‖t‖ < ppavRadius then t.im else 0
  have hs : |s| ≤ ppavRadius := by
    dsimp only [s]
    split_ifs with ht
    · exact le_trans (Complex.abs_im_le_norm t) (le_of_lt ht)
    · rw [abs_zero]; exact le_of_lt ppavRadius_pos
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply]
    have h1 : ppavImBase g j i = ppavImBase g i j :=
      congrFun (congrFun (ppavImBase_isSymm g).eq i) j
    have h2 : ppavVelMat g j i = ppavVelMat g i j :=
      congrFun (congrFun (ppavVelMat_isSymm g).eq i) j
    rw [h1, h2]
  · intro x hx
    have hx_sum : 0 < ∑ i : Fin g, x i ^ 2 := by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin g, x i₀ ≠ 0 := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun i _ => sq_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    by_cases hg : 3 ≤ g
    · let emb : Fin 3 ↪ Fin g :=
        ⟨fun a => ⟨a.val, lt_of_lt_of_le a.isLt hg⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
      let S3 : Finset (Fin g) := Finset.univ.map emb
      let u3 : Fin 3 → ℝ := fun a => x (emb a)
      have hdecomp : dotProduct (star x) ((ppavImBase g + s • ppavVelMat g) *ᵥ x) =
          dotProduct (star u3) ((ppavImZero3 + s • ppavVelReal3) *ᵥ u3) +
            ∑ i ∈ Finset.univ \ S3, x i ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Pi.star_apply]
        rw [← Finset.sum_sdiff (Finset.subset_univ S3)]
        rw [add_comm (∑ i ∈ Finset.univ \ S3, _)]
        congr 1
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          rw [← Finset.sum_sdiff (Finset.subset_univ S3)]
          have hcomp0 : ∑ j ∈ Finset.univ \ S3,
              (ppavImBase g + s • ppavVelMat g) (emb a) j * x j = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            have hj_not : j ∉ S3 := (Finset.mem_sdiff.mp hj).2
            have hj3 : ¬ j.val < 3 := fun hj3 =>
              hj_not (Finset.mem_map.mpr ⟨⟨j.val, hj3⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            have ha3 : (emb a).val < 3 := a.isLt
            simp [ppavImBase, ppavImZero, ppavVelMat, hg, ha3, hj3]
          rw [hcomp0, zero_add, Finset.sum_map]
          refine Finset.sum_congr rfl fun b _ => ?_
          have ha3 : (emb a).val < 3 := a.isLt
          have hb3 : (emb b).val < 3 := b.isLt
          have hfa : (⟨(emb a).val, ha3⟩ : Fin 3) = a := Fin.ext rfl
          have hfb : (⟨(emb b).val, hb3⟩ : Fin 3) = b := Fin.ext rfl
          simp [ppavImBase, ppavImZero, ppavVelMat, hg, ha3, hb3, hfa, hfb, u3]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hi_not : i ∉ S3 := (Finset.mem_sdiff.mp hi).2
          have hi3 : ¬ i.val < 3 := fun hi3 =>
            hi_not (Finset.mem_map.mpr ⟨⟨i.val, hi3⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          rw [Finset.sum_eq_single i]
          · simp [ppavImBase, ppavImZero, ppavVelMat, hg, hi3, sq]
          · intro j _ hji
            have hij : i ≠ j := Ne.symm hji
            simp [ppavImBase, ppavImZero, ppavVelMat, hg, hi3, hij]
          · simp
      rw [hdecomp]
      have htail_nn : 0 ≤ ∑ i ∈ Finset.univ \ S3, x i ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg (x i)
      by_cases hu3 : u3 = 0
      · have hhead0 : dotProduct (star u3) ((ppavImZero3 + s • ppavVelReal3) *ᵥ u3) = 0 := by
          simp [hu3]
        have hsum_split : (∑ i : Fin g, x i ^ 2) =
            (∑ a : Fin 3, u3 a ^ 2) + ∑ i ∈ Finset.univ \ S3, x i ^ 2 := by
          rw [← Finset.sum_sdiff (Finset.subset_univ S3), add_comm, Finset.sum_map]
        have hu3_sum0 : (∑ a : Fin 3, u3 a ^ 2) = 0 := by
          simp only [hu3, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero]
        linarith
      · have hhead_pos : 0 < dotProduct (star u3) ((ppavImZero3 + s • ppavVelReal3) *ᵥ u3) :=
          (Matrix.posDef_iff_dotProduct_mulVec.mp (ppavIm3_posDef_of_abs_le hs)).2 hu3
        linarith
    · have hbase1 : ppavImBase g + s • ppavVelMat g = 1 := by
        ext i j; simp [ppavImBase, ppavVelMat, hg]
      rw [hbase1, Matrix.one_mulVec]
      simpa [dotProduct, star_trivial, Pi.star_apply, sq] using hx_sum

/-! ### 3. Gauss–Manin transport and `PolarizedPeriodData g` with `PrincipalMarking` -/

/-- Forward Gauss–Manin real-linear map sending `w ∈ ℂ^g` to
`Re(w) + Ω_g(t) (Y_0(g)⁻¹ Im(w))`. -/
def ppavGMForward (g : ℕ) (t : ℂ) : AbelianCover g →ₗ[ℝ] AbelianCover g :=
  let Y0Inv : Matrix (Fin g) (Fin g) ℝ := ppavImBaseInv g
  { toFun := fun w i =>
      let q : Fin g → ℝ := Y0Inv *ᵥ fun m => (w m).im
      ((w i).re : ℂ) + ∑ j : Fin g, (q j : ℂ) * ppavOmega g t i j
    map_add' := fun u v => by
      funext i
      have him : (fun m => (u m + v m).im) = (fun m => (u m).im) + fun m => (v m).im := by
        funext m; simp
      dsimp only
      change ((u i + v i).re : ℂ) +
          ∑ j : Fin g, (((Y0Inv *ᵥ fun m => (u m + v m).im) j : ℝ) : ℂ) * ppavOmega g t i j = _
      rw [him, Matrix.mulVec_add]
      simp only [Pi.add_apply, Complex.add_re, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
      ring
    map_smul' := fun r u => by
      funext i
      have him : (fun m => ((r • u) m).im) = r • fun m => (u m).im := by
        funext m; simp [Complex.real_smul]
      have hre : ((r • u) i).re = r * (u i).re := by simp [Complex.real_smul]
      dsimp only
      change (((r • u) i).re : ℂ) +
          ∑ j : Fin g, (((Y0Inv *ᵥ fun m => ((r • u) m).im) j : ℝ) : ℂ) * ppavOmega g t i j = _
      rw [him, hre, Matrix.mulVec_smul]
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul,
        RingHom.id_apply, mul_assoc]
      rw [← Finset.mul_sum]
      ring }

/-- Inverse Gauss–Manin real-linear map sending `z ∈ ℂ^g` to
`(Re(z) - X(t) Y(t)⁻¹ Im(z)) + i (Y_0(g) Y(t)⁻¹ Im(z))`. -/
def ppavGMInverse (g : ℕ) (t : ℂ) : AbelianCover g →ₗ[ℝ] AbelianCover g :=
  let X : Matrix (Fin g) (Fin g) ℝ := (ppavOmega g t).map Complex.re
  let Y : Matrix (Fin g) (Fin g) ℝ := (ppavOmega g t).map Complex.im
  let Y0 : Matrix (Fin g) (Fin g) ℝ := ppavImBase g
  { toFun := fun z =>
      let q : Fin g → ℝ := Y⁻¹ *ᵥ fun k => (z k).im
      let p : Fin g → ℝ := fun k => (z k).re - (X *ᵥ q) k
      let y0q : Fin g → ℝ := Y0 *ᵥ q
      fun k => (p k : ℂ) + (y0q k : ℂ) * Complex.I
    map_add' := fun z₁ z₂ => by
      funext k
      have him : (fun m => (z₁ m + z₂ m).im) = (fun m => (z₁ m).im) + fun m => (z₂ m).im := by
        funext m; simp
      change (((z₁ k + z₂ k).re - (X *ᵥ (Y⁻¹ *ᵥ fun m => (z₁ m + z₂ m).im)) k : ℝ) : ℂ) +
          (((Y0 *ᵥ (Y⁻¹ *ᵥ fun m => (z₁ m + z₂ m).im)) k : ℝ) : ℂ) * Complex.I = _
      rw [him, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
      simp only [Pi.add_apply, Complex.add_re, Complex.ofReal_add, Complex.ofReal_sub]
      ring
    map_smul' := fun r z => by
      funext k
      have him : (fun m => ((r • z) m).im) = r • fun m => (z m).im := by
        funext m; simp [Complex.real_smul]
      have hre : ((r • z) k).re = r * (z k).re := by simp [Complex.real_smul]
      change ((((r • z) k).re - (X *ᵥ (Y⁻¹ *ᵥ fun m => ((r • z) m).im)) k : ℝ) : ℂ) +
          (((Y0 *ᵥ (Y⁻¹ *ᵥ fun m => ((r • z) m).im)) k : ℝ) : ℂ) * Complex.I = _
      rw [him, hre, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_sub,
        Complex.ofReal_mul, RingHom.id_apply]
      ring }

theorem ppavImBaseInv_mul (g : ℕ) : ppavImBaseInv g * ppavImBase g = 1 :=
  mul_eq_one_comm.mp (ppavImBase_mul_inv g)

theorem ppavGM_left_inv (g : ℕ) (t : ℂ) (w : AbelianCover g) :
    ppavGMInverse g t (ppavGMForward g t w) = w := by
  let Y : Matrix (Fin g) (Fin g) ℝ := (ppavOmega g t).map Complex.im
  let X : Matrix (Fin g) (Fin g) ℝ := (ppavOmega g t).map Complex.re
  let Y0 : Matrix (Fin g) (Fin g) ℝ := ppavImBase g
  let Y0Inv : Matrix (Fin g) (Fin g) ℝ := ppavImBaseInv g
  let q0 : Fin g → ℝ := Y0Inv *ᵥ fun m => (w m).im
  have hY : IsUnit Y.det :=
    (Matrix.isUnit_iff_isUnit_det Y).1 (ppavOmega_im_posDef g t).isUnit
  have him : (fun k => (ppavGMForward g t w k).im) = Y *ᵥ q0 := by
    funext k
    simp only [ppavGMForward, LinearMap.coe_mk, AddHom.coe_mk, Complex.add_im, Complex.ofReal_im,
      zero_add, Matrix.mulVec, dotProduct]
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((q0 j : ℂ) * ppavOmega g t k j).im = Y k j * q0 j
    simp [Y, mul_comm]
  have hre : (fun k => (ppavGMForward g t w k).re) = (fun k => (w k).re) + X *ᵥ q0 := by
    funext k
    simp only [ppavGMForward, LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re, Complex.ofReal_re,
      Pi.add_apply, Matrix.mulVec, dotProduct]
    congr 1
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((q0 j : ℂ) * ppavOmega g t k j).re = X k j * q0 j
    simp [X, mul_comm]
  have hq : Y⁻¹ *ᵥ (fun k => (ppavGMForward g t w k).im) = q0 := by
    rw [him, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Y hY, Matrix.one_mulVec]
  have hy0q : Y0 *ᵥ q0 = fun m => (w m).im := by
    dsimp only [Y0, Y0Inv, q0]
    rw [Matrix.mulVec_mulVec, ppavImBase_mul_inv g, Matrix.one_mulVec]
  funext k
  change (((ppavGMForward g t w k).re -
      (X *ᵥ (Y⁻¹ *ᵥ fun m => (ppavGMForward g t w m).im)) k : ℝ) : ℂ) +
    (((Y0 *ᵥ (Y⁻¹ *ᵥ fun m => (ppavGMForward g t w m).im)) k : ℝ) : ℂ) * Complex.I = w k
  rw [hq, hy0q, congrFun hre k]
  simp only [Pi.add_apply, add_sub_cancel_right, Complex.re_add_im]

theorem ppavGM_right_inv (g : ℕ) (t : ℂ) (z : AbelianCover g) :
    ppavGMForward g t (ppavGMInverse g t z) = z := by
  let Y : Matrix (Fin g) (Fin g) ℝ := (ppavOmega g t).map Complex.im
  let X : Matrix (Fin g) (Fin g) ℝ := (ppavOmega g t).map Complex.re
  let Y0 : Matrix (Fin g) (Fin g) ℝ := ppavImBase g
  let Y0Inv : Matrix (Fin g) (Fin g) ℝ := ppavImBaseInv g
  have hY : IsUnit Y.det :=
    (Matrix.isUnit_iff_isUnit_det Y).1 (ppavOmega_im_posDef g t).isUnit
  let q : Fin g → ℝ := Y⁻¹ *ᵥ fun k => (z k).im
  have hYq : Y *ᵥ q = fun k => (z k).im := by
    dsimp only [q]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Y hY, Matrix.one_mulVec]
  have hre_inv (k : Fin g) : (ppavGMInverse g t z k).re = (z k).re - (X *ᵥ q) k := by
    simp [ppavGMInverse, X, Y, q]
  have him_inv : (fun m => (ppavGMInverse g t z m).im) = Y0 *ᵥ q := by
    funext m; simp [ppavGMInverse, Y, Y0, q]
  have hY0Inv_im : Y0Inv *ᵥ (fun m => (ppavGMInverse g t z m).im) = q := by
    rw [him_inv, Matrix.mulVec_mulVec]
    dsimp only [Y0Inv, Y0]
    rw [ppavImBaseInv_mul g, Matrix.one_mulVec]
  funext i
  apply Complex.ext
  · simp only [ppavGMForward, LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re, Complex.ofReal_re]
    change (ppavGMInverse g t z i).re +
        (∑ j : Fin g, (((Y0Inv *ᵥ fun m => (ppavGMInverse g t z m).im) j : ℝ) : ℂ) *
          ppavOmega g t i j).re = (z i).re
    rw [hY0Inv_im, hre_inv]
    have hsum_re : (∑ j : Fin g, (q j : ℂ) * ppavOmega g t i j).re = (X *ᵥ q) i := by
      simp [X, Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum_re, sub_add_cancel]
  · simp only [ppavGMForward, LinearMap.coe_mk, AddHom.coe_mk, Complex.add_im, Complex.ofReal_im,
      zero_add]
    change (∑ j : Fin g, (((Y0Inv *ᵥ fun m => (ppavGMInverse g t z m).im) j : ℝ) : ℂ) *
        ppavOmega g t i j).im = (z i).im
    rw [hY0Inv_im]
    have hsum_im : (∑ j : Fin g, (q j : ℂ) * ppavOmega g t i j).im = (Y *ᵥ q) i := by
      simp [Y, Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum_im, congrFun hYq i]

/-- Gauss–Manin continuous real-linear equivalence `ℂ^g ≃L[ℝ] ℂ^g` at parameter `t`. -/
def ppavGMTransport (g : ℕ) (t : ℂ) : AbelianCover g ≃L[ℝ] AbelianCover g :=
  LinearEquiv.toContinuousLinearEquiv
    { ppavGMForward g t with
      invFun := ppavGMInverse g t
      left_inv := ppavGM_left_inv g t
      right_inv := ppavGM_right_inv g t }

theorem ppavGMTransport_apply (g : ℕ) (t : ℂ) (w : AbelianCover g) :
    ppavGMTransport g t w = ppavGMForward g t w := rfl

theorem ppavGMTransport_symm_apply (g : ℕ) (t : ℂ) (z : AbelianCover g) :
    (ppavGMTransport g t).symm z = ppavGMInverse g t z := rfl

theorem ppavGMTransport_zero (g : ℕ) :
    ppavGMTransport g 0 = ContinuousLinearEquiv.refl ℝ (AbelianCover g) := by
  ext w i
  rw [ppavGMTransport_apply, ContinuousLinearEquiv.refl_apply]
  let q0 : Fin g → ℝ := ppavImBaseInv g *ᵥ fun m => (w m).im
  change ((w i).re : ℂ) + ∑ j : Fin g, (q0 j : ℂ) * ppavOmega g 0 i j = w i
  rw [ppavOmega_zero]
  have hsum : (∑ j : Fin g, (q0 j : ℂ) * (Complex.I • (ppavImBase g).map Complex.ofReal) i j) =
      (((ppavImBase g *ᵥ q0) i : ℝ) : ℂ) * Complex.I := by
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  have hy0 : ppavImBase g *ᵥ q0 = fun m => (w m).im := by
    dsimp only [q0]
    rw [Matrix.mulVec_mulVec, ppavImBase_mul_inv g, Matrix.one_mulVec]
  rw [hy0, Complex.re_add_im]

theorem ppavGMTransport_inl (g : ℕ) (t : ℂ) (i : Fin g) :
    ppavGMTransport g t (Pi.single i (1 : ℂ)) = Pi.single i (1 : ℂ) := by
  rw [ppavGMTransport_apply]
  funext k
  have him : (fun m : Fin g => ((Pi.single i (1 : ℂ) : AbelianCover g) m).im) = 0 := by
    funext m; by_cases hm : m = i <;> simp [hm]
  change (((Pi.single i (1 : ℂ) : AbelianCover g) k).re : ℂ) +
      ∑ j : Fin g, (((ppavImBaseInv g *ᵥ fun m => ((Pi.single i (1 : ℂ) : AbelianCover g) m).im) j : ℝ) : ℂ) *
        ppavOmega g t k j = _
  rw [him, Matrix.mulVec_zero]
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
  by_cases hk : k = i <;> simp [hk]

theorem ppavGMTransport_inr (g : ℕ) (t : ℂ) (j : Fin g) :
    ppavGMTransport g t (fun i => ppavOmega g 0 i j) = fun i => ppavOmega g t i j := by
  rw [ppavGMTransport_apply]
  funext k
  have hre : (ppavOmega g 0 k j).re = 0 := by simp [ppavOmega_zero]
  have him : (fun m : Fin g => (ppavOmega g 0 m j).im) = fun m => ppavImBase g m j := by
    funext m; simp [ppavOmega_zero]
  have hq : ppavImBaseInv g *ᵥ (fun m : Fin g => (ppavOmega g 0 m j).im) =
      (Pi.single j (1 : ℝ) : Fin g → ℝ) := by
    rw [him]
    funext a
    change (ppavImBaseInv g * ppavImBase g) a j = (Pi.single j (1 : ℝ) : Fin g → ℝ) a
    rw [ppavImBaseInv_mul g]
    rcases eq_or_ne a j with rfl | haj
    · simp
    · simp [haj]
  change ((ppavOmega g 0 k j).re : ℂ) +
      ∑ a : Fin g, (((ppavImBaseInv g *ᵥ fun m => (ppavOmega g 0 m j).im) a : ℝ) : ℂ) *
        ppavOmega g t k a = ppavOmega g t k j
  rw [hre, hq, Complex.ofReal_zero, zero_add]
  rw [Finset.sum_eq_single j]
  · simp
  · intro a _ haj
    simp [Pi.single_eq_of_ne haj]
  · simp

/-- `ppavGMTransport g t` maps the central period lattice `L₀` bijectively onto `L_t`. -/
theorem ppavGMTransport_mem_lattice_iff (g : ℕ) (t : ℂ) (w : AbelianCover g) :
    ppavGMTransport g t w ∈ periodLattice (ppavOmega g t) ↔
      w ∈ periodLattice (ppavOmega g 0) := by
  let conv := fun s : ℂ =>
    riemannPeriodConverse (ι := Fin g) (ppavOmega g s)
      (ppavOmega_isSymm g s) (ppavOmega_im_posDef g s)
  let B_of (s : ℂ) := (conv s).choose_spec.choose_spec.choose_spec.choose
  have hBa (s : ℂ) (i : Fin g) : (B_of s).a i = Pi.single i (1 : ℂ) :=
    (conv s).choose_spec.choose_spec.choose_spec.choose_spec.1 i
  have hBb (s : ℂ) (j i : Fin g) : (B_of s).b j i = ppavOmega g s i j :=
    (conv s).choose_spec.choose_spec.choose_spec.choose_spec.2 j i
  have hmap_basis : ∀ idx : Fin g ⊕ Fin g,
      ppavGMTransport g t (((B_of 0).basis idx).val) = ((B_of t).basis idx).val := by
    intro idx
    cases idx with
    | inl i =>
      change ppavGMTransport g t ((B_of 0).a i) = (B_of t).a i
      rw [hBa 0 i, hBa t i, ppavGMTransport_inl]
    | inr j =>
      change ppavGMTransport g t ((B_of 0).b j) = (B_of t).b j
      have hb0 : (B_of 0).b j = fun i => ppavOmega g 0 i j := funext (hBb 0 j)
      have hbt : (B_of t).b j = fun i => ppavOmega g t i j := funext (hBb t j)
      rw [hb0, hbt, ppavGMTransport_inr]
  constructor
  · intro hmem
    let c := (B_of t).basis.repr ⟨ppavGMTransport g t w, hmem⟩
    have hexp : ppavGMTransport g t w = ∑ idx, c idx • ((B_of t).basis idx).val := by
      have h1 := congrArg Subtype.val ((B_of t).basis.sum_repr ⟨ppavGMTransport g t w, hmem⟩).symm
      rw [Submodule.coe_sum] at h1
      exact h1
    have hw_eq : w = ∑ idx, c idx • ((B_of 0).basis idx).val := by
      apply (ppavGMTransport g t).injective
      rw [hexp, map_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [map_zsmul, hmap_basis idx]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun idx _ =>
      Submodule.smul_mem _ (c idx) ((B_of 0).basis idx).property
  · intro hmem
    let c := (B_of 0).basis.repr ⟨w, hmem⟩
    have hexp : w = ∑ idx, c idx • ((B_of 0).basis idx).val := by
      have h1 := congrArg Subtype.val ((B_of 0).basis.sum_repr ⟨w, hmem⟩).symm
      rw [Submodule.coe_sum] at h1
      exact h1
    have htw : ppavGMTransport g t w = ∑ idx, c idx • ((B_of t).basis idx).val := by
      rw [hexp, map_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [map_zsmul, hmap_basis idx]
    rw [htw]
    exact Submodule.sum_mem _ fun idx _ =>
      Submodule.smul_mem _ (c idx) ((B_of t).basis idx).property

/-- Principally polarized Siegel period data `ppavPeriodData g : PolarizedPeriodData g` with
canonical `PrincipalMarking` on every fiber from `riemannPeriodConverse`. -/
def ppavPeriodData (g : ℕ) : PolarizedPeriodData g :=
  let conv := fun t : ℂ =>
    riemannPeriodConverse (ι := Fin g) (ppavOmega g t)
      (ppavOmega_isSymm g t) (ppavOmega_im_posDef g t)
  let hD : ∀ t : ℂ, DiscreteTopology (periodLattice (ppavOmega g t)) :=
    fun t => (conv t).choose
  let hL : ∀ t : ℂ, IsZLattice ℝ (periodLattice (ppavOmega g t)) :=
    fun t => (conv t).choose_spec.choose
  let R_of : ∀ t : ℂ, RiemannForm (periodLattice (ppavOmega g t)) :=
    fun t => (conv t).choose_spec.choose_spec.choose
  let B_of : ∀ t : ℂ, PrincipalMarking (R_of t) (Fin g) :=
    fun t => (conv t).choose_spec.choose_spec.choose_spec.choose
  have hBa : ∀ (t : ℂ) (i : Fin g), (B_of t).a i = Pi.single i (1 : ℂ) :=
    fun t => (conv t).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hBb : ∀ (t : ℂ) (j i : Fin g), (B_of t).b j i = ppavOmega g t i j :=
    fun t => (conv t).choose_spec.choose_spec.choose_spec.choose_spec.2
  { ε := ppavRadius
    ε_pos := ppavRadius_pos
    Ω := ppavOmega g
    holomorphic_Ω := ppavOmega_holomorphic g
    symm_Ω := fun t _ => ppavOmega_isSymm g t
    posDef_im := fun t _ => ppavOmega_im_posDef g t
    fiberDiscrete := hD
    fiberLattice := hL
    fiberT2 := fun t => by
      let _ : DiscreteTopology (periodLattice (ppavOmega g t)) := hD t
      let _ : DiscreteTopology (periodLattice (ppavOmega g t)).toAddSubgroup := hD t
      let _ : IsClosed ((periodLattice (ppavOmega g t)).toAddSubgroup : Set (AbelianCover g)) :=
        AddSubgroup.isClosed_of_discreteTopology
      infer_instance
    fiberCompact := fun t => by
      let _ : DiscreteTopology (periodLattice (ppavOmega g t)) := hD t
      let _ : IsZLattice ℝ (periodLattice (ppavOmega g t)) := hL t
      exact torus_compact (periodLattice (ppavOmega g t))
    gmTransport := ppavGMTransport g
    gmTransport_zero := ppavGMTransport_zero g
    gmTransport_inl := fun t _ i => ppavGMTransport_inl g t i
    gmTransport_inr := fun t _ j => ppavGMTransport_inr g t j
    R := R_of
    marking := B_of
    marking_a := fun t _ i => hBa t i
    marking_b := fun t _ j i => hBb t j i
    horizontal_R := by
      intro t _ u v
      let _ : DiscreteTopology (periodLattice (ppavOmega g t)) := hD t
      let _ : IsZLattice ℝ (periodLattice (ppavOmega g t)) := hL t
      let bR : Module.Basis (Fin g ⊕ Fin g) ℝ (AbelianCover g) :=
        (B_of t).basis.ofZLatticeBasis ℝ (periodLattice (ppavOmega g t))
      have hb_img : ∀ s : Fin g ⊕ Fin g,
          (ppavGMTransport g t).symm (bR s) = ((B_of 0).basis s).val := by
        intro s
        have hcoe : bR s = ((B_of t).basis s).val := by simp [bR]
        rw [hcoe]
        apply (ppavGMTransport g t).injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        cases s with
        | inl i =>
          change ((B_of t).a i) = ppavGMTransport g t ((B_of 0).a i)
          rw [hBa t i, hBa 0 i, ppavGMTransport_inl]
        | inr j =>
          change ((B_of t).b j) = ppavGMTransport g t ((B_of 0).b j)
          have hb0 : (B_of 0).b j = fun i => ppavOmega g 0 i j := funext (hBb 0 j)
          have hbt : (B_of t).b j = fun i => ppavOmega g t i j := funext (hBb t j)
          rw [hb0, hbt, ppavGMTransport_inr]
      have hbasis_eq : ∀ s₁ s₂ : Fin g ⊕ Fin g,
          (R_of t).bilin (bR s₁) (bR s₂) =
            (R_of 0).bilin ((ppavGMTransport g t).symm (bR s₁))
              ((ppavGMTransport g t).symm (bR s₂)) := by
        intro s₁ s₂
        rw [hb_img s₁, hb_img s₂]
        have hcoe1 : bR s₁ = ((B_of t).basis s₁).val := by simp [bR]
        have hcoe2 : bR s₂ = ((B_of t).basis s₂).val := by simp [bR]
        rw [hcoe1, hcoe2]
        cases s₁ with
        | inl i₁ =>
          cases s₂ with
          | inl i₂ => rw [(B_of t).aa, (B_of 0).aa]
          | inr j₂ => rw [(B_of t).ab, (B_of 0).ab]
        | inr j₁ =>
          cases s₂ with
          | inl i₂ =>
            rw [← (R_of t).alternating.neg_eq, ← (R_of 0).alternating.neg_eq,
              (B_of t).ab, (B_of 0).ab]
          | inr j₂ => rw [(B_of t).bb, (B_of 0).bb]
      conv_lhs => rw [← bR.sum_repr u, ← bR.sum_repr v]
      conv_rhs => rw [← bR.sum_repr u, ← bR.sum_repr v]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      rw [hbasis_eq s₂ s₁] }

/-! ### 4. Kodaira–Spencer complex-analytic total space `PPAVTotalSpace g` -/

theorem ppavPeriodData_base (g : ℕ) :
    (ppavPeriodData g).base = Metric.ball (0 : ℂ) ppavRadius := rfl

theorem ppavPeriodData_Ω (g : ℕ) :
    (ppavPeriodData g).Ω = ppavOmega g := rfl

theorem ppavPeriodData_gmTransport (g : ℕ) :
    (ppavPeriodData g).gmTransport = ppavGMTransport g := rfl

instance instPPAVFiberDiscrete (g : ℕ) (t : ℂ) :
    DiscreteTopology (periodLattice (ppavOmega g t)) :=
  (ppavPeriodData g).fiberDiscrete t

instance instPPAVPeriodFiberDiscrete (g : ℕ) (t : ℂ) :
    DiscreteTopology (periodLattice ((ppavPeriodData g).Ω t)) :=
  (ppavPeriodData g).fiberDiscrete t

instance instPPAVCentralDiscrete (g : ℕ) :
    DiscreteTopology (ppavPeriodData g).L₀ :=
  (ppavPeriodData g).fiberDiscrete 0

instance instPPAVFiberLattice (g : ℕ) (t : ℂ) :
    IsZLattice ℝ (periodLattice (ppavOmega g t)) :=
  (ppavPeriodData g).fiberLattice t

instance instPPAVCentralLattice (g : ℕ) :
    IsZLattice ℝ (ppavPeriodData g).L₀ :=
  (ppavPeriodData g).fiberLattice 0

instance instPPAVFiberT2 (g : ℕ) (t : ℂ) :
    T2Space (ComplexTorus (periodLattice (ppavOmega g t))) :=
  (ppavPeriodData g).fiberT2 t

instance instPPAVCentralT2 (g : ℕ) :
    T2Space (ComplexTorus (ppavPeriodData g).L₀) :=
  (ppavPeriodData g).fiberT2 0

instance instPPAVFiberCompact (g : ℕ) (t : ℂ) :
    CompactSpace (ComplexTorus (periodLattice (ppavOmega g t))) :=
  (ppavPeriodData g).fiberCompact t

instance instPPAVCentralCompact (g : ℕ) :
    CompactSpace (ComplexTorus (ppavPeriodData g).L₀) :=
  (ppavPeriodData g).fiberCompact 0

/-- Entrywise continuity of `(Im Ω_g(t))⁻¹` on the analytic base disk `B`. -/
theorem ppavOmega_im_inv_continuousOn (g : ℕ) (i j : Fin g) :
    ContinuousOn (fun t : ℂ => ((ppavOmega g t).map Complex.im)⁻¹ i j)
      (Metric.ball (0 : ℂ) ppavRadius) := by
  let B : Set ℂ := Metric.ball (0 : ℂ) ppavRadius
  let Y : ℂ → Matrix (Fin g) (Fin g) ℝ := fun t => (ppavOmega g t).map Complex.im
  have hY_cont : Continuous (B.domRestrict Y) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    have hab : ContinuousOn (fun t : ℂ => (ppavOmega g t a b).im) B :=
      Complex.continuous_im.comp_continuousOn (ppavOmega_holomorphic g a b).continuousOn
    exact continuousOn_iff_continuous_domRestrict.1 hab
  have hdet_cont : ContinuousOn (fun t : ℂ => (Y t).det) B :=
    continuousOn_iff_continuous_domRestrict.2 hY_cont.matrix_det
  have hadj_cont : ContinuousOn (fun t : ℂ => (Y t).adjugate i j) B :=
    continuousOn_iff_continuous_domRestrict.2
      ((continuous_apply j).comp ((continuous_apply i).comp hY_cont.matrix_adjugate))
  have hdet_ne : ∀ t ∈ B, (Y t).det ≠ 0 := fun t _ =>
    ((Matrix.isUnit_iff_isUnit_det (Y t)).1 (ppavOmega_im_posDef g t).isUnit).ne_zero
  have hformula : ∀ t : ℂ, (Y t)⁻¹ i j = ((Y t).det)⁻¹ * (Y t).adjugate i j := by
    intro t
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  exact ((hdet_cont.inv₀ hdet_ne).mul hadj_cont).congr (fun t _ => hformula t)

/-- Joint continuity of `(t, w) ↦ ppavGMTransport g t w` on `B × ℂ^g`. -/
theorem ppavGMTransport_continuousOn (g : ℕ) :
    ContinuousOn (fun p : ℂ × AbelianCover g => ppavGMTransport g p.1 p.2)
      (Metric.ball (0 : ℂ) ppavRadius ×ˢ (Set.univ : Set (AbelianCover g))) := by
  let S : Set (ℂ × AbelianCover g) :=
    Metric.ball (0 : ℂ) ppavRadius ×ˢ (Set.univ : Set (AbelianCover g))
  have hq : ∀ j : Fin g, ContinuousOn
      (fun p : ℂ × AbelianCover g =>
        ((ppavImBaseInv g *ᵥ fun m => (p.2 m).im) j : ℂ)) S := by
    intro j
    dsimp only [Matrix.mulVec, dotProduct]
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine continuousOn_finsetSum Finset.univ fun m _ => ?_
    exact continuousOn_const.mul
      (Complex.continuous_im.comp ((continuous_apply m).comp continuous_snd)).continuousOn
  rw [continuousOn_pi]
  intro i
  have hre : ContinuousOn (fun p : ℂ × AbelianCover g => ((p.2 i).re : ℂ)) S :=
    (Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp ((continuous_apply i).comp continuous_snd))).continuousOn
  have hsum : ContinuousOn
      (fun p : ℂ × AbelianCover g =>
        ∑ j : Fin g, ((ppavImBaseInv g *ᵥ fun m => (p.2 m).im) j : ℂ) * ppavOmega g p.1 i j) S := by
    refine continuousOn_finsetSum Finset.univ fun j _ => ?_
    have hΩ : ContinuousOn (fun p : ℂ × AbelianCover g => ppavOmega g p.1 i j) S :=
      (ppavOmega_holomorphic g i j).continuousOn.comp continuous_fst.continuousOn
        (fun p hp => hp.1)
    exact (hq j).mul hΩ
  exact hre.add hsum

/-- Joint continuity of `(t, z) ↦ (ppavGMTransport g t).symm z` on `B × ℂ^g`. -/
theorem ppavGMTransport_symm_continuousOn (g : ℕ) :
    ContinuousOn (fun p : ℂ × AbelianCover g => (ppavGMTransport g p.1).symm p.2)
      (Metric.ball (0 : ℂ) ppavRadius ×ˢ (Set.univ : Set (AbelianCover g))) := by
  let S : Set (ℂ × AbelianCover g) :=
    Metric.ball (0 : ℂ) ppavRadius ×ˢ (Set.univ : Set (AbelianCover g))
  have hq : ∀ m : Fin g, ContinuousOn
      (fun p : ℂ × AbelianCover g =>
        (((ppavOmega g p.1).map Complex.im)⁻¹ *ᵥ fun n => (p.2 n).im) m) S := by
    intro m
    dsimp only [Matrix.mulVec, dotProduct]
    refine continuousOn_finsetSum Finset.univ fun n _ => ?_
    have hinv : ContinuousOn
        (fun p : ℂ × AbelianCover g => ((ppavOmega g p.1).map Complex.im)⁻¹ m n) S :=
      (ppavOmega_im_inv_continuousOn g m n).comp continuous_fst.continuousOn (fun p hp => hp.1)
    have him : ContinuousOn (fun p : ℂ × AbelianCover g => (p.2 n).im) S :=
      (Complex.continuous_im.comp ((continuous_apply n).comp continuous_snd)).continuousOn
    exact hinv.mul him
  have hy0q : ∀ k : Fin g, ContinuousOn
      (fun p : ℂ × AbelianCover g =>
        (ppavImBase g *ᵥ (((ppavOmega g p.1).map Complex.im)⁻¹ *ᵥ fun n => (p.2 n).im)) k) S := by
    intro k
    dsimp only [Matrix.mulVec, dotProduct]
    refine continuousOn_finsetSum Finset.univ fun m _ => ?_
    exact continuousOn_const.mul (hq m)
  rw [continuousOn_pi]
  intro k
  have hre_z : ContinuousOn (fun p : ℂ × AbelianCover g => (p.2 k).re) S :=
    (Complex.continuous_re.comp ((continuous_apply k).comp continuous_snd)).continuousOn
  have hXq : ContinuousOn
      (fun p : ℂ × AbelianCover g =>
        (((ppavOmega g p.1).map Complex.re) *ᵥ
          (((ppavOmega g p.1).map Complex.im)⁻¹ *ᵥ fun n => (p.2 n).im)) k) S := by
    dsimp only [Matrix.mulVec, dotProduct]
    refine continuousOn_finsetSum Finset.univ fun m _ => ?_
    have hX : ContinuousOn
        (fun p : ℂ × AbelianCover g => ((ppavOmega g p.1).map Complex.re) k m) S :=
      (Complex.continuous_re.comp_continuousOn
        (ppavOmega_holomorphic g k m).continuousOn).comp continuous_fst.continuousOn
        (fun p hp => hp.1)
    exact hX.mul (hq m)
  have hp_re : ContinuousOn
      (fun p : ℂ × AbelianCover g =>
        (((p.2 k).re -
          (((ppavOmega g p.1).map Complex.re) *ᵥ
            (((ppavOmega g p.1).map Complex.im)⁻¹ *ᵥ fun n => (p.2 n).im)) k : ℝ) : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn (hre_z.sub hXq)
  have hq_im : ContinuousOn
      (fun p : ℂ × AbelianCover g =>
        ((((ppavImBase g *ᵥ
          (((ppavOmega g p.1).map Complex.im)⁻¹ *ᵥ fun n => (p.2 n).im)) k : ℝ) : ℂ) *
          Complex.I)) S :=
    (Complex.continuous_ofReal.comp_continuousOn (hy0q k)).mul continuousOn_const
  exact hp_re.add hq_im

/-- For any fixed `w ∈ ℂ^g`, `t ↦ ppavGMTransport g t w` is `ℂ`-smooth (`ContDiffOn ℂ ∞`) on `B`. -/
theorem ppavGMTransport_const_holomorphic (g : ℕ) (w : AbelianCover g) :
    ContDiffOn ℂ ∞ (fun t : ℂ => ppavGMTransport g t w)
      (Metric.ball (0 : ℂ) ppavRadius) := by
  rw [contDiffOn_pi]
  intro i
  refine contDiffOn_const.add ?_
  refine ContDiffOn.sum fun j _ => ?_
  exact contDiffOn_const.mul (ppavOmega_holomorphic g i j)

/-- Total space of the PPAV family over `(ppavPeriodData g).base`,
real-smoothly identified with `B × ComplexTorus L₀` via Gauss–Manin parallel transport,
and endowed below with its Kodaira–Spencer complex-analytic `ChartedSpace` structure. -/
@[ext]
structure PPAVTotalSpace (g : ℕ) : Type where
  t : ↥(ppavPeriodData g).base
  x : ComplexTorus (ppavPeriodData g).L₀

/-- Underlying set bijection `PPAVTotalSpace g ≃ B × ComplexTorus L₀`. -/
def ppavTotalProdEquiv (g : ℕ) :
    PPAVTotalSpace g ≃ ↥(ppavPeriodData g).base × ComplexTorus (ppavPeriodData g).L₀ where
  toFun y := (y.t, y.x)
  invFun p := ⟨p.1, p.2⟩
  left_inv y := by cases y; rfl
  right_inv p := by cases p; rfl

instance instPPAVTotalTopologicalSpace (g : ℕ) : TopologicalSpace (PPAVTotalSpace g) :=
  TopologicalSpace.induced (ppavTotalProdEquiv g) inferInstance

/-- Homeomorphism of the underlying real topology of `PPAVTotalSpace g` with
`B × ComplexTorus L₀`. -/
def ppavTotalHomeomorphProd (g : ℕ) :
    PPAVTotalSpace g ≃ₜ ↥(ppavPeriodData g).base × ComplexTorus (ppavPeriodData g).L₀ where
  toEquiv := ppavTotalProdEquiv g
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 (by
    change Continuous (id : ↥(ppavPeriodData g).base × ComplexTorus (ppavPeriodData g).L₀ → _)
    exact continuous_id)

instance instPPAVTotalT2Space (g : ℕ) : T2Space (PPAVTotalSpace g) :=
  (ppavTotalHomeomorphProd g).symm.t2Space

/-- Basepoint at `(0, 0)` in `PPAVTotalSpace g`. -/
def ppavTotalBasepoint (g : ℕ) : PPAVTotalSpace g :=
  ⟨⟨0, Metric.mem_ball_self ppavRadius_pos⟩, 0⟩

open Classical in
/-- Universal covering quotient `q : ℂ × ℂ^g → PPAVTotalSpace g` realizing `(B × ℂ^g) / L_t`. -/
def ppavQuotient (g : ℕ) (p : ℂ × AbelianCover g) : PPAVTotalSpace g :=
  if hp : p.1 ∈ (ppavPeriodData g).base then
    ⟨⟨p.1, hp⟩, QuotientAddGroup.mk ((ppavGMTransport g p.1).symm p.2)⟩
  else
    ppavTotalBasepoint g

open Classical in
theorem ppavQuotient_of_mem {g : ℕ} {t : ℂ} (ht : t ∈ (ppavPeriodData g).base)
    (z : AbelianCover g) :
    ppavQuotient g (t, z) =
      ⟨⟨t, ht⟩, QuotientAddGroup.mk ((ppavGMTransport g t).symm z)⟩ := by
  simp only [ppavQuotient, ht, ↓reduceDIte]

theorem ppavQuotient_continuousOn (g : ℕ) :
    ContinuousOn (ppavQuotient g)
      ((ppavPeriodData g).base ×ˢ (Set.univ : Set (AbelianCover g))) := by
  let S : Set (ℂ × AbelianCover g) :=
    (ppavPeriodData g).base ×ˢ (Set.univ : Set (AbelianCover g))
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous (fun p : S => (⟨p.val.1, p.property.1⟩ : ↥(ppavPeriodData g).base)) :=
    Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  have h2 : Continuous (fun p : S =>
      (QuotientAddGroup.mk ((ppavGMTransport g p.val.1).symm p.val.2) :
        ComplexTorus (ppavPeriodData g).L₀)) :=
    QuotientAddGroup.continuous_mk.comp
      (continuousOn_iff_continuous_domRestrict.1 (ppavGMTransport_symm_continuousOn g))
  have heq : S.domRestrict (ppavQuotient g) =
      fun p : S => (ppavTotalHomeomorphProd g).symm
        (⟨p.val.1, p.property.1⟩,
          QuotientAddGroup.mk ((ppavGMTransport g p.val.1).symm p.val.2)) := by
    funext p
    change ppavQuotient g (p.val.1, p.val.2) = _
    exact ppavQuotient_of_mem p.property.1 p.val.2
  rw [heq]
  exact (ppavTotalHomeomorphProd g).symm.continuous.comp (h1.prodMk h2)

attribute [local instance] torusChartedSpace

local instance instPPAVTorusManifold {g : ℕ} (L : Submodule ℤ (AbelianCover g))
    [DiscreteTopology L] : IsManifold 𝓘(ℂ, AbelianCover g) ∞ (ComplexTorus L) :=
  haveI : IsManifold 𝓘(ℂ, AbelianCover g) ω (ComplexTorus L) := torus_isManifold L
  IsManifold.of_le le_top

/-- Kodaira–Spencer local holomorphic chart on `PPAVTotalSpace g` centered at `y₀`. -/
def ppavChartAt (g : ℕ) (y₀ : PPAVTotalSpace g) :
    OpenPartialHomeomorph (PPAVTotalSpace g) (ℂ × AbelianCover g) :=
  let e₀ := chartAt (AbelianCover g) y₀.x
  let B_univ : Set (ℂ × AbelianCover g) :=
    (ppavPeriodData g).base ×ˢ (Set.univ : Set (AbelianCover g))
  { toFun := fun y => (y.t.val, ppavGMTransport g y.t.val (e₀ y.x))
    invFun := ppavQuotient g
    source := {y : PPAVTotalSpace g | y.x ∈ e₀.source}
    target := B_univ ∩ (fun p : ℂ × AbelianCover g => (ppavGMTransport g p.1).symm p.2) ⁻¹' e₀.target
    map_source' := by
      intro y hy
      refine ⟨⟨y.t.property, trivial⟩, ?_⟩
      change (ppavGMTransport g y.t.val).symm (ppavGMTransport g y.t.val (e₀ y.x)) ∈ e₀.target
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact e₀.map_source hy
    map_target' := by
      intro p ⟨hpB, hpT⟩
      change (ppavQuotient g (p.1, p.2)).x ∈ e₀.source
      rw [ppavQuotient_of_mem hpB.1]
      have hsymm := congrFun (torus_chartAt_symm (ppavPeriodData g).L₀ y₀.x)
        ((ppavGMTransport g p.1).symm p.2)
      change QuotientAddGroup.mk ((ppavGMTransport g p.1).symm p.2) ∈ e₀.source
      rw [← hsymm]
      have hpT' : (ppavGMTransport g p.1).symm p.2 ∈ e₀.target := hpT
      exact e₀.map_target hpT'
    left_inv' := by
      intro y hy
      rw [ppavQuotient_of_mem y.t.property, ContinuousLinearEquiv.symm_apply_apply]
      ext
      · rfl
      · have hsymm := congrFun (torus_chartAt_symm (ppavPeriodData g).L₀ y₀.x) (e₀ y.x)
        change QuotientAddGroup.mk (e₀ y.x) = y.x
        rw [← hsymm]
        exact e₀.left_inv hy
    right_inv' := by
      intro p ⟨hpB, hpT⟩
      change ((ppavQuotient g (p.1, p.2)).t.val,
        ppavGMTransport g (ppavQuotient g (p.1, p.2)).t.val
          (e₀ (ppavQuotient g (p.1, p.2)).x)) = p
      rw [ppavQuotient_of_mem hpB.1]
      have hsymm := congrFun (torus_chartAt_symm (ppavPeriodData g).L₀ y₀.x)
        ((ppavGMTransport g p.1).symm p.2)
      have hpT' : (ppavGMTransport g p.1).symm p.2 ∈ e₀.target := hpT
      change (p.1, ppavGMTransport g p.1
        (e₀ (QuotientAddGroup.mk ((ppavGMTransport g p.1).symm p.2)))) = (p.1, p.2)
      rw [← hsymm, e₀.right_inv hpT', ContinuousLinearEquiv.apply_symm_apply]
    open_source :=
      e₀.open_source.preimage (continuous_snd.comp (ppavTotalHomeomorphProd g).continuous)
    open_target :=
      (ppavGMTransport_symm_continuousOn g).isOpen_inter_preimage
        (Metric.isOpen_ball.prod isOpen_univ) e₀.open_target
    continuousOn_toFun := by
      have hy_t : Continuous (fun y : PPAVTotalSpace g => y.t.val) :=
        continuous_subtype_val.comp (continuous_fst.comp (ppavTotalHomeomorphProd g).continuous)
      have hy_x : Continuous (fun y : PPAVTotalSpace g => y.x) :=
        continuous_snd.comp (ppavTotalHomeomorphProd g).continuous
      have hpair : ContinuousOn (fun y : PPAVTotalSpace g => (y.t.val, e₀ y.x))
          {y : PPAVTotalSpace g | y.x ∈ e₀.source} :=
        hy_t.continuousOn.prodMk (e₀.continuousOn.comp hy_x.continuousOn (fun _ hy => hy))
      have hpost : ContinuousOn (fun p : ℂ × AbelianCover g => (p.1, ppavGMTransport g p.1 p.2))
          B_univ :=
        continuous_fst.continuousOn.prodMk (ppavGMTransport_continuousOn g)
      exact hpost.comp hpair (fun y _ => ⟨y.t.property, trivial⟩)
    continuousOn_invFun :=
      (ppavQuotient_continuousOn g).mono Set.inter_subset_left }

/-- In any chart `ppavChartAt g y₀`, the composition `ppavChartAt g y₀ ∘ ppavQuotient g`
is locally `(t, z) ↦ (t, z + G_t lam₀)` for a constant lattice vector `lam₀ ∈ L₀`, hence `ℂ`-smooth. -/
theorem ppavChartAt_comp_quotient_contDiffOn (g : ℕ) (y₀ : PPAVTotalSpace g) :
    ContDiffOn ℂ ∞ (ppavChartAt g y₀ ∘ ppavQuotient g)
      (((ppavPeriodData g).base ×ˢ (Set.univ : Set (AbelianCover g))) ∩
        ppavQuotient g ⁻¹' (ppavChartAt g y₀).source) := by
  let B_univ : Set (ℂ × AbelianCover g) :=
    (ppavPeriodData g).base ×ˢ (Set.univ : Set (AbelianCover g))
  let c := ppavChartAt g y₀
  let e₀ := chartAt (AbelianCover g) y₀.x
  let U : Set (ℂ × AbelianCover g) := B_univ ∩ ppavQuotient g ⁻¹' c.source
  have hU_open : IsOpen U :=
    (ppavQuotient_continuousOn g).isOpen_inter_preimage
      (Metric.isOpen_ball.prod isOpen_univ) c.open_source
  let f : ℂ × AbelianCover g → AbelianCover g := fun p => e₀ (ppavQuotient g p).x
  let g₀ : ℂ × AbelianCover g → AbelianCover g := fun p => (ppavGMTransport g p.1).symm p.2
  have hf_cont : ContinuousOn f U := by
    have hqx : ContinuousOn (fun p : ℂ × AbelianCover g => (ppavQuotient g p).x) B_univ :=
      (continuous_snd.comp (ppavTotalHomeomorphProd g).continuous).comp_continuousOn
        (ppavQuotient_continuousOn g)
    exact e₀.continuousOn.comp (hqx.mono Set.inter_subset_left) (fun p hp => hp.2)
  have hg₀_cont : ContinuousOn g₀ U :=
    (ppavGMTransport_symm_continuousOn g).mono Set.inter_subset_left
  have hL : ∀ p ∈ U, f p - g₀ p ∈ (ppavPeriodData g).L₀ := by
    intro p ⟨hpB, hpC⟩
    have hqx : (ppavQuotient g p).x = QuotientAddGroup.mk (g₀ p) := by
      rw [show p = (p.1, p.2) from rfl, ppavQuotient_of_mem hpB.1]
    change (e₀ (ppavQuotient g p).x - g₀ p) ∈ (ppavPeriodData g).L₀.toAddSubgroup
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero, hqx]
    have hsymm := congrFun (torus_chartAt_symm (ppavPeriodData g).L₀ y₀.x)
      (e₀ (QuotientAddGroup.mk (g₀ p)))
    rw [← hsymm]
    have hmem : QuotientAddGroup.mk (s := (ppavPeriodData g).L₀.toAddSubgroup) (g₀ p) ∈
        e₀.source := by
      rw [← hqx]; exact hpC
    exact e₀.left_inv hmem
  intro p₀ hp₀
  let lam₀ : AbelianCover g := f p₀ - g₀ p₀
  have hloc := eventually_eq_add_of_lattice_displacement (L := (ppavPeriodData g).L₀)
    hU_open hf_cont hg₀_cont hL hp₀
  have hev : (c ∘ ppavQuotient g) =ᶠ[𝓝 p₀]
      fun p : ℂ × AbelianCover g => (p.1, p.2 + ppavGMTransport g p.1 lam₀) := by
    filter_upwards [hloc, hU_open.mem_nhds hp₀] with p hp_eq hpU
    have hpB : p.1 ∈ (ppavPeriodData g).base := hpU.1.1
    change c (ppavQuotient g (p.1, p.2)) = (p.1, p.2 + ppavGMTransport g p.1 lam₀)
    have hqt : (ppavQuotient g (p.1, p.2)).t.val = p.1 := by
      rw [ppavQuotient_of_mem hpB]
    change ((ppavQuotient g p).t.val,
        ppavGMTransport g (ppavQuotient g p).t.val (f p)) =
      (p.1, p.2 + ppavGMTransport g p.1 lam₀)
    rw [show (ppavQuotient g p).t.val = p.1 from hqt, hp_eq, map_add]
    dsimp only [g₀]
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hholo : ContDiffOn ℂ ∞
      (fun p : ℂ × AbelianCover g => (p.1, p.2 + ppavGMTransport g p.1 lam₀)) U := by
    have hB : ContDiffOn ℂ ∞
        (fun p : ℂ × AbelianCover g => (p.1, p.2 + ppavGMTransport g p.1 lam₀)) B_univ :=
      contDiff_fst.contDiffOn.prodMk
        (contDiff_snd.contDiffOn.add
          ((ppavGMTransport_const_holomorphic g lam₀).comp contDiff_fst.contDiffOn
            (fun p hp => hp.1)))
    exact hB.mono Set.inter_subset_left
  exact (hholo p₀ hp₀).congr_of_eventuallyEq_of_mem (hev.filter_mono nhdsWithin_le_nhds) hp₀

instance instPPAVChartedSpace (g : ℕ) :
    ChartedSpace (ℂ × AbelianCover g) (PPAVTotalSpace g) where
  atlas := Set.range (ppavChartAt g)
  chartAt := ppavChartAt g
  mem_chart_source y := mem_chart_source (AbelianCover g) y.x
  chart_mem_atlas y := ⟨y, rfl⟩

instance instPPAVIsManifold (g : ℕ) :
    IsManifold 𝓘(ℂ, ℂ × AbelianCover g) ∞ (PPAVTotalSpace g) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
  have hsub : ((ppavChartAt g y₁).symm.trans (ppavChartAt g y₂)).source ⊆
      ((ppavPeriodData g).base ×ˢ (Set.univ : Set (AbelianCover g))) ∩
        ppavQuotient g ⁻¹' (ppavChartAt g y₂).source := by
    intro p ⟨hp1, hp2⟩
    exact ⟨hp1.1, hp2⟩
  have h := (ppavChartAt_comp_quotient_contDiffOn g y₂).mono hsub
  have hsymm : ((ppavChartAt g y₁).symm : ℂ × AbelianCover g → PPAVTotalSpace g) =
      ppavQuotient g := rfl
  simpa [Function.comp_def, hsymm, ModelWithCorners.Boundaryless.range_eq_univ] using h

/-- Holomorphic deck-shift `(t, z) ↦ (t, z + G_t w)` on `B × ℂ^g` for a fixed `w ∈ ℂ^g`. -/
def ppavDeckShift (g : ℕ) (w : AbelianCover g) :
    OpenPartialHomeomorph (ℂ × AbelianCover g) (ℂ × AbelianCover g) :=
  let B_univ : Set (ℂ × AbelianCover g) :=
    (ppavPeriodData g).base ×ˢ (Set.univ : Set (AbelianCover g))
  have hfwd : ContDiffOn ℂ ∞
      (fun p : ℂ × AbelianCover g => (p.1, p.2 + ppavGMTransport g p.1 w)) B_univ :=
    contDiff_fst.contDiffOn.prodMk
      (contDiff_snd.contDiffOn.add
        ((ppavGMTransport_const_holomorphic g w).comp contDiff_fst.contDiffOn
          (fun p hp => hp.1)))
  have hinv : ContDiffOn ℂ ∞
      (fun p : ℂ × AbelianCover g => (p.1, p.2 - ppavGMTransport g p.1 w)) B_univ :=
    contDiff_fst.contDiffOn.prodMk
      (contDiff_snd.contDiffOn.sub
        ((ppavGMTransport_const_holomorphic g w).comp contDiff_fst.contDiffOn
          (fun p hp => hp.1)))
  { toFun := fun p => (p.1, p.2 + ppavGMTransport g p.1 w)
    invFun := fun p => (p.1, p.2 - ppavGMTransport g p.1 w)
    source := B_univ
    target := B_univ
    map_source' := fun p hp => ⟨hp.1, trivial⟩
    map_target' := fun p hp => ⟨hp.1, trivial⟩
    left_inv' := fun p _ => by ext <;> simp
    right_inv' := fun p _ => by ext <;> simp
    open_source := Metric.isOpen_ball.prod isOpen_univ
    open_target := Metric.isOpen_ball.prod isOpen_univ
    continuousOn_toFun := hfwd.continuousOn
    continuousOn_invFun := hinv.continuousOn }

/-- Group homomorphism `ComplexTorus L_t →+ ComplexTorus L₀` induced by `(G_t)⁻¹`. -/
def ppavFiberToCentral (g : ℕ) (t : ℂ) :
    ComplexTorus (periodLattice ((ppavPeriodData g).Ω t)) →+
      ComplexTorus (ppavPeriodData g).L₀ :=
  QuotientAddGroup.map
    (periodLattice ((ppavPeriodData g).Ω t)).toAddSubgroup
    (ppavPeriodData g).L₀.toAddSubgroup
    (ppavGMTransport g t).symm.toLinearMap.toAddMonoidHom
    (by
      intro z hz
      change (ppavGMTransport g t).symm z ∈ periodLattice (ppavOmega g 0)
      rw [← ppavGMTransport_mem_lattice_iff g t, ContinuousLinearEquiv.apply_symm_apply]
      exact hz)

/-- Inverse group homomorphism `ComplexTorus L₀ →+ ComplexTorus L_t` induced by `G_t`. -/
def ppavCentralToFiber (g : ℕ) (t : ℂ) :
    ComplexTorus (ppavPeriodData g).L₀ →+
      ComplexTorus (periodLattice ((ppavPeriodData g).Ω t)) :=
  QuotientAddGroup.map
    (ppavPeriodData g).L₀.toAddSubgroup
    (periodLattice ((ppavPeriodData g).Ω t)).toAddSubgroup
    (ppavGMTransport g t).toLinearMap.toAddMonoidHom
    (by
      intro w hw
      change ppavGMTransport g t w ∈ periodLattice (ppavOmega g t)
      rw [ppavGMTransport_mem_lattice_iff g t]
      exact hw)

theorem ppavCentralToFiber_left_inv (g : ℕ) (t : ℂ)
    (x : ComplexTorus (periodLattice ((ppavPeriodData g).Ω t))) :
    ppavCentralToFiber g t (ppavFiberToCentral g t x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    change QuotientAddGroup.mk (ppavGMTransport g t ((ppavGMTransport g t).symm z)) =
      QuotientAddGroup.mk z
    rw [ContinuousLinearEquiv.apply_symm_apply]

theorem ppavFiberToCentral_right_inv (g : ℕ) (t : ℂ)
    (x₀ : ComplexTorus (ppavPeriodData g).L₀) :
    ppavFiberToCentral g t (ppavCentralToFiber g t x₀) = x₀ := by
  induction x₀ using QuotientAddGroup.induction_on with
  | H w =>
    change QuotientAddGroup.mk ((ppavGMTransport g t).symm (ppavGMTransport g t w)) =
      QuotientAddGroup.mk w
    rw [ContinuousLinearEquiv.symm_apply_apply]

open Classical in
/-- Holomorphic fiber inclusion `ι_t : ComplexTorus L_t → PPAVTotalSpace g`. -/
def ppavFiberInclusion (g : ℕ) (t : ℂ)
    (x : ComplexTorus (periodLattice ((ppavPeriodData g).Ω t))) : PPAVTotalSpace g :=
  if ht : t ∈ (ppavPeriodData g).base then
    ⟨⟨t, ht⟩, ppavFiberToCentral g t x⟩
  else
    ppavTotalBasepoint g

open Classical in
theorem ppavFiberInclusion_of_mem {g : ℕ} {t : ℂ} (ht : t ∈ (ppavPeriodData g).base)
    (x : ComplexTorus (periodLattice ((ppavPeriodData g).Ω t))) :
    ppavFiberInclusion g t x = ⟨⟨t, ht⟩, ppavFiberToCentral g t x⟩ := by
  simp only [ppavFiberInclusion, ht, ↓reduceDIte]

theorem ppavQuotient_holomorphic (g : ℕ) :
    ContMDiffOn 𝓘(ℂ, ℂ × AbelianCover g) 𝓘(ℂ, ℂ × AbelianCover g) ∞ (ppavQuotient g)
      ((ppavPeriodData g).base ×ˢ (Set.univ : Set (AbelianCover g))) := by
  rw [contMDiffOn_iff_target]
  refine ⟨ppavQuotient_continuousOn g, fun y₀ => ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl]
  rw [contMDiffOn_iff_contDiffOn]
  exact ppavChartAt_comp_quotient_contDiffOn g y₀

/-- Complete complex-analytic realization `AnalyticTotalSpace (ppavPeriodData g) (PPAVTotalSpace g)`. -/
def ppavAnalyticTotalSpace (g : ℕ) :
    AnalyticTotalSpace (ppavPeriodData g) (PPAVTotalSpace g) where
  q := ppavQuotient g
  proj y := y.t.val
  ι := ppavFiberInclusion g
  holomorphic_q := ppavQuotient_holomorphic g
  surj_q := by
    intro y _
    cases y with
    | mk tSub x₀ =>
      induction x₀ using QuotientAddGroup.induction_on with
      | H w =>
        refine ⟨(tSub.val, ppavGMTransport g tSub.val w), ⟨tSub.property, trivial⟩, ?_⟩
        rw [ppavQuotient_of_mem tSub.property, ContinuousLinearEquiv.symm_apply_apply]
  localBiholo_q := by
    intro t₀ ht₀ z₀
    let B_univ : Set (ℂ × AbelianCover g) :=
      (ppavPeriodData g).base ×ˢ (Set.univ : Set (AbelianCover g))
    let y₀ := ppavQuotient g (t₀, z₀)
    let c := ppavChartAt g y₀
    let e₀ := chartAt (AbelianCover g) y₀.x
    let lam₀ : AbelianCover g := e₀ y₀.x - (ppavGMTransport g t₀).symm z₀
    have hlam₀ : lam₀ ∈ (ppavPeriodData g).L₀ := by
      have hyx : y₀.x = QuotientAddGroup.mk ((ppavGMTransport g t₀).symm z₀) := by
        dsimp only [y₀]; rw [ppavQuotient_of_mem ht₀]
      change (e₀ y₀.x - (ppavGMTransport g t₀).symm z₀) ∈
        (ppavPeriodData g).L₀.toAddSubgroup
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero]
      have hsymm := congrFun (torus_chartAt_symm (ppavPeriodData g).L₀ y₀.x) (e₀ y₀.x)
      rw [← hsymm, e₀.left_inv (mem_chart_source (AbelianCover g) y₀.x), hyx]
    let τ := ppavDeckShift g lam₀
    let e := τ.trans c.symm
    refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨ht₀, trivial⟩, ?_⟩
      refine ⟨⟨ht₀, trivial⟩, ?_⟩
      change (ppavGMTransport g t₀).symm (z₀ + ppavGMTransport g t₀ lam₀) ∈ e₀.target
      rw [map_add, ContinuousLinearEquiv.symm_apply_apply]
      dsimp only [lam₀]
      rw [add_sub_cancel]
      exact e₀.map_source (mem_chart_source (AbelianCover g) y₀.x)
    · exact Set.inter_subset_left
    · intro p hp
      have hpB : p.1 ∈ (ppavPeriodData g).base := hp.1.1
      change ppavQuotient g (p.1, p.2 + ppavGMTransport g p.1 lam₀) =
        ppavQuotient g (p.1, p.2)
      rw [ppavQuotient_of_mem hpB, ppavQuotient_of_mem hpB]
      ext
      · rfl
      · dsimp only
        rw [map_add, ContinuousLinearEquiv.symm_apply_apply, QuotientAddGroup.mk_add,
          (QuotientAddGroup.eq_zero_iff lam₀).2 hlam₀, add_zero]
    · have hτ_holo : ContDiffOn ℂ ∞ τ B_univ :=
        contDiff_fst.contDiffOn.prodMk
          (contDiff_snd.contDiffOn.add
            ((ppavGMTransport_const_holomorphic g lam₀).comp contDiff_fst.contDiffOn
              (fun p hp => hp.1)))
      have hc_symm : ContMDiffOn 𝓘(ℂ, ℂ × AbelianCover g) 𝓘(ℂ, ℂ × AbelianCover g) ∞
          c.symm c.target :=
        @contMDiffOn_chart_symm ℂ _ (ℂ × AbelianCover g) _ _ (ℂ × AbelianCover g) _
          𝓘(ℂ, ℂ × AbelianCover g) (PPAVTotalSpace g) _ _ ∞ y₀ _
      exact hc_symm.comp (hτ_holo.contMDiffOn.mono Set.inter_subset_left) (fun _ hp => hp.2)
    · have hτ_inv : ContDiffOn ℂ ∞ τ.symm B_univ :=
        contDiff_fst.contDiffOn.prodMk
          (contDiff_snd.contDiffOn.sub
            ((ppavGMTransport_const_holomorphic g lam₀).comp contDiff_fst.contDiffOn
              (fun p hp => hp.1)))
      have hc_holo : ContMDiffOn 𝓘(ℂ, ℂ × AbelianCover g) 𝓘(ℂ, ℂ × AbelianCover g) ∞
          c c.source :=
        @contMDiffOn_chart ℂ _ (ℂ × AbelianCover g) _ _ (ℂ × AbelianCover g) _
          𝓘(ℂ, ℂ × AbelianCover g) (PPAVTotalSpace g) _ _ ∞ y₀ _
      exact hτ_inv.contMDiffOn.comp (hc_holo.mono Set.inter_subset_left) (fun _ hp => hp.2)
  kernel_q := by
    intro t₁ ht₁ t₂ ht₂ z₁ z₂
    rw [ppavQuotient_of_mem ht₁, ppavQuotient_of_mem ht₂]
    constructor
    · intro h
      have ht : t₁ = t₂ := congrArg (fun y : PPAVTotalSpace g => y.t.val) h
      subst ht
      refine ⟨rfl, ?_⟩
      have hx : QuotientAddGroup.mk (s := (ppavPeriodData g).L₀.toAddSubgroup)
          ((ppavGMTransport g t₁).symm z₁) =
        QuotientAddGroup.mk ((ppavGMTransport g t₁).symm z₂) :=
        congrArg PPAVTotalSpace.x h
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff, ← map_sub] at hx
      change (ppavGMTransport g t₁).symm (z₁ - z₂) ∈ periodLattice (ppavOmega g 0) at hx
      rw [← ppavGMTransport_mem_lattice_iff g t₁, ContinuousLinearEquiv.apply_symm_apply] at hx
      exact hx
    · rintro ⟨rfl, hmem⟩
      ext
      · rfl
      · dsimp only
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff, ← map_sub]
        change (ppavGMTransport g t₁).symm (z₁ - z₂) ∈ periodLattice (ppavOmega g 0)
        rw [← ppavGMTransport_mem_lattice_iff g t₁, ContinuousLinearEquiv.apply_symm_apply]
        exact hmem
  holomorphic_proj := by
    intro y₀
    let c := ppavChartAt g y₀
    have hc : ContMDiffOn 𝓘(ℂ, ℂ × AbelianCover g) 𝓘(ℂ, ℂ × AbelianCover g) ∞ c c.source :=
      @contMDiffOn_chart ℂ _ (ℂ × AbelianCover g) _ _ (ℂ × AbelianCover g) _
        𝓘(ℂ, ℂ × AbelianCover g) (PPAVTotalSpace g) _ _ ∞ y₀ _
    have hfst : ContMDiffOn 𝓘(ℂ, ℂ × AbelianCover g) 𝓘(ℂ, ℂ) ∞
        (Prod.fst : ℂ × AbelianCover g → ℂ) Set.univ :=
      contDiff_fst.contMDiff.contMDiffOn
    have heq : EqOn (Prod.fst ∘ c) (fun y : PPAVTotalSpace g => y.t.val) c.source :=
      fun _ _ => rfl
    exact ((hfst.comp hc (fun _ _ => trivial)).congr heq).contMDiffAt
      (c.open_source.mem_nhds (mem_chart_source (ℂ × AbelianCover g) y₀))
  range_proj := by
    ext t
    constructor
    · rintro ⟨y, rfl⟩
      exact y.t.property
    · intro ht
      exact ⟨⟨⟨t, ht⟩, 0⟩, rfl⟩
  proj_comp_q := by
    intro t ht z
    rw [ppavQuotient_of_mem ht]
  proper_proj := by
    intro K hK_sub hK
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    let incl : K → ↥(ppavPeriodData g).base := fun x => ⟨x.val, hK_sub x.property⟩
    have hincl : Continuous incl := Continuous.subtype_mk continuous_subtype_val _
    have hK_base : IsCompact (Set.range incl) := isCompact_range hincl
    have hprod : IsCompact
        ((Set.range incl) ×ˢ (Set.univ : Set (ComplexTorus (ppavPeriodData g).L₀))) :=
      hK_base.prod isCompact_univ
    have himg : (ppavTotalHomeomorphProd g).symm ''
        ((Set.range incl) ×ˢ (Set.univ : Set (ComplexTorus (ppavPeriodData g).L₀))) =
        (fun y : PPAVTotalSpace g => y.t.val) ⁻¹' K := by
      ext y
      constructor
      · rintro ⟨⟨⟨t, ht⟩, x₀⟩, ⟨⟨⟨t', ht'⟩, hk⟩, _⟩, rfl⟩
        have htt : t' = t := congrArg Subtype.val hk
        change t ∈ K
        rw [← htt]
        exact ht'
      · intro hyK
        refine ⟨(y.t, y.x), ⟨⟨⟨y.t.val, hyK⟩, ?_⟩, trivial⟩, ?_⟩
        · ext; rfl
        · cases y; rfl
    rw [← himg]
    exact hprod.image (ppavTotalHomeomorphProd g).symm.continuous
  ι_mk := by
    intro t ht z
    rw [ppavFiberInclusion_of_mem ht, ppavQuotient_of_mem ht]
    rfl
  ι_injective := by
    intro t ht x₁ x₂ h
    rw [ppavFiberInclusion_of_mem ht, ppavFiberInclusion_of_mem ht] at h
    have hx : ppavFiberToCentral g t x₁ = ppavFiberToCentral g t x₂ :=
      congrArg PPAVTotalSpace.x h
    have hinv := congrArg (ppavCentralToFiber g t) hx
    rwa [ppavCentralToFiber_left_inv, ppavCentralToFiber_left_inv] at hinv
  ι_range := by
    intro t ht
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [ppavFiberInclusion_of_mem ht]
      rfl
    · intro hy
      change y.t.val = t at hy
      refine ⟨ppavCentralToFiber g t y.x, ?_⟩
      rw [ppavFiberInclusion_of_mem ht, ppavFiberToCentral_right_inv]
      ext
      · exact hy.symm
      · rfl
  ι_holomorphic := by
    intro t ht x₀
    let c_t := chartAt (AbelianCover g) x₀
    have hc_t : ContMDiffOn 𝓘(ℂ, AbelianCover g) 𝓘(ℂ, AbelianCover g) ∞ c_t c_t.source :=
      @contMDiffOn_chart ℂ _ (AbelianCover g) _ _ (AbelianCover g) _
        𝓘(ℂ, AbelianCover g) (ComplexTorus (periodLattice (ppavOmega g t))) _ _ ∞ x₀ _
    have hslice : ContMDiffOn 𝓘(ℂ, AbelianCover g) 𝓘(ℂ, ℂ × AbelianCover g) ∞
        (fun z : AbelianCover g => (t, z)) Set.univ :=
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
    have hcomp : ContMDiffOn 𝓘(ℂ, AbelianCover g) 𝓘(ℂ, ℂ × AbelianCover g) ∞
        (fun x => ppavQuotient g (t, c_t x)) c_t.source :=
      (ppavQuotient_holomorphic g).comp (hslice.comp hc_t (fun _ _ => trivial))
        (fun _ _ => ⟨ht, trivial⟩)
    have hcongr : EqOn (fun x => ppavQuotient g (t, c_t x)) (ppavFiberInclusion g t)
        c_t.source := by
      intro x hx
      dsimp only
      have hmk : QuotientAddGroup.mk (s := (periodLattice (ppavOmega g t)).toAddSubgroup)
          (c_t x) = x := by
        have hsymm := congrFun (torus_chartAt_symm (periodLattice (ppavOmega g t)) x₀) (c_t x)
        rw [← hsymm]
        exact c_t.left_inv hx
      rw [ppavFiberInclusion_of_mem ht, ppavQuotient_of_mem ht]
      conv_rhs => rw [← hmk]
      rfl
    exact (hcomp.congr hcongr.symm).contMDiffAt
      (c_t.open_source.mem_nhds (mem_chart_source (AbelianCover g) x₀))


/-! ### 5. Holomorphic zero-section slice `g = 3 ↪ g` and central-fiber projection `g ↠ g = 3` -/

/-- Zero-padding complex-linear inclusion `ℂ^3 →L[ℂ] ℂ^g`. -/
def ppavSlicePad (g : ℕ) : AbelianCover 3 →L[ℂ] AbelianCover g :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z i => if hi : i.val < 3 then z ⟨i.val, hi⟩ else 0
      map_add' := fun u v => by
        funext i; by_cases hi : i.val < 3 <;> simp [hi]
      map_smul' := fun c u => by
        funext i; by_cases hi : i.val < 3 <;> simp [hi] }

@[simp] theorem ppavSlicePad_apply (g : ℕ) (z : AbelianCover 3) (i : Fin g) :
    ppavSlicePad g z i = if hi : i.val < 3 then z ⟨i.val, hi⟩ else 0 := rfl

/-- First-three-coordinates complex-linear projection `ℂ^g →L[ℂ] ℂ^3` (`3 ≤ g`). -/
def ppavCoverProj (g : ℕ) (hg : 3 ≤ g) : AbelianCover g →L[ℂ] AbelianCover 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w a => w ⟨a.val, lt_of_lt_of_le a.isLt hg⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem ppavCoverProj_apply (g : ℕ) (hg : 3 ≤ g) (w : AbelianCover g) (a : Fin 3) :
    ppavCoverProj g hg w a = w ⟨a.val, lt_of_lt_of_le a.isLt hg⟩ := rfl

theorem ppavCoverProj_comp_slicePad {g : ℕ} (hg : 3 ≤ g) (z : AbelianCover 3) :
    ppavCoverProj g hg (ppavSlicePad g z) = z := by
  funext a
  simp [a.isLt]

theorem ppavImBaseInv_slicePad {g : ℕ} (hg : 3 ≤ g) (u : Fin 3 → ℝ) (j : Fin g) :
    (ppavImBaseInv g *ᵥ fun m : Fin g => if hm : m.val < 3 then u ⟨m.val, hm⟩ else 0) j =
      if hj : j.val < 3 then (ppavImBaseInv 3 *ᵥ u) ⟨j.val, hj⟩ else 0 := by
  let emb : Fin 3 ↪ Fin g :=
    ⟨fun a => ⟨a.val, lt_of_lt_of_le a.isLt hg⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
  by_cases hj : j.val < 3
  · simp only [hj, ↓reduceDIte, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb : (emb b).val < 3 := b.isLt
      have hfb : (⟨(emb b).val, hb⟩ : Fin 3) = b := Fin.ext rfl
      simp [ppavImBaseInv, hg, hj, hb, hfb]
    · intro m _ hm_not
      have hm3 : ¬ m.val < 3 := fun hm3 =>
        hm_not (Finset.mem_map.mpr ⟨⟨m.val, hm3⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hm3]
  · simp only [hj, ↓reduceDIte, Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : m.val < 3
    · have hjm : j ≠ m := fun h => hj (h ▸ hm)
      simp [ppavImBaseInv, hg, hj, hm, hjm]
    · simp [hm]

theorem ppavOmega_block_topLeft {g : ℕ} (hg : 3 ≤ g) (t : ℂ)
    {i j : Fin g} (hi : i.val < 3) (hj : j.val < 3) :
    ppavOmega g t i j = ppavOmega 3 t ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  have hlin : ∀ s : ℂ, ppavOmegaLinear g s i j = ppavOmegaLinear 3 s ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
    intro s
    simp [ppavOmegaLinear, ppavImBase, ppavImZero, ppavVelMat, hg, hi, hj]
  unfold ppavOmega
  split_ifs <;> exact hlin _

theorem ppavOmega_block_offDiag_row {g : ℕ} (hg : 3 ≤ g) (t : ℂ)
    {i j : Fin g} (hi : ¬ i.val < 3) (hj : j.val < 3) :
    ppavOmega g t i j = 0 := by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  have hlin : ∀ s : ℂ, ppavOmegaLinear g s i j = 0 := by
    intro s
    simp [ppavOmegaLinear, ppavImBase, ppavImZero, ppavVelMat, hg, hi, hij]
  unfold ppavOmega
  split_ifs <;> exact hlin _

theorem ppavOmega_block_offDiag_col {g : ℕ} (hg : 3 ≤ g) (t : ℂ)
    {i j : Fin g} (hi : i.val < 3) (hj : ¬ j.val < 3) :
    ppavOmega g t i j = 0 := by
  rw [← (ppavOmega_isSymm g t).eq, Matrix.transpose_apply]
  exact ppavOmega_block_offDiag_row hg t hj hi

theorem ppavSlicePad_gmTransport {g : ℕ} (hg : 3 ≤ g) (t : ℂ) (w : AbelianCover 3) :
    ppavGMTransport g t (ppavSlicePad g w) =
      ppavSlicePad g (ppavGMTransport 3 t w) := by
  let emb : Fin 3 ↪ Fin g :=
    ⟨fun a => ⟨a.val, lt_of_lt_of_le a.isLt hg⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
  have hq_pad : ∀ j : Fin g,
      (ppavImBaseInv g *ᵥ fun m : Fin g => (ppavSlicePad g w m).im) j =
        if hj : j.val < 3 then (ppavImBaseInv 3 *ᵥ fun a : Fin 3 => (w a).im) ⟨j.val, hj⟩ else 0 := by
    intro j
    have him_pad : (fun m : Fin g => (ppavSlicePad g w m).im) =
        fun m : Fin g => if hm : m.val < 3 then (w ⟨m.val, hm⟩).im else 0 := by
      funext m
      by_cases hm : m.val < 3 <;> simp [ppavSlicePad_apply, hm]
    rw [him_pad]
    exact ppavImBaseInv_slicePad hg (fun a => (w a).im) j
  funext i
  by_cases hi : i.val < 3
  · have hlhs : ppavSlicePad g w i = w ⟨i.val, hi⟩ := by
      simp [ppavSlicePad_apply, hi]
    have hrhs : ppavSlicePad g (ppavGMTransport 3 t w) i = ppavGMTransport 3 t w ⟨i.val, hi⟩ := by
      simp [ppavSlicePad_apply, hi]
    rw [hrhs]
    change (((ppavSlicePad g w i).re : ℂ) +
        ∑ j : Fin g, (((ppavImBaseInv g *ᵥ fun m => (ppavSlicePad g w m).im) j : ℝ) : ℂ) *
          ppavOmega g t i j) =
      (((w ⟨i.val, hi⟩).re : ℂ) +
        ∑ b : Fin 3, (((ppavImBaseInv 3 *ᵥ fun a => (w a).im) b : ℝ) : ℂ) *
          ppavOmega 3 t ⟨i.val, hi⟩ b)
    rw [hlhs]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb : (emb b).val < 3 := b.isLt
      have hfb : (⟨(emb b).val, hb⟩ : Fin 3) = b := Fin.ext rfl
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [hq_pad (emb b)]
        simp [hb, hfb]
      · rw [ppavOmega_block_topLeft hg t hi hb, hfb]
    · intro j _ hj_not
      have hj3 : ¬ j.val < 3 := fun hj3 =>
        hj_not (Finset.mem_map.mpr ⟨⟨j.val, hj3⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      apply mul_eq_zero_of_left
      rw [hq_pad j]
      simp [hj3]
  · have hlhs : ppavSlicePad g w i = 0 := by
      simp [ppavSlicePad_apply, hi]
    have hrhs : ppavSlicePad g (ppavGMTransport 3 t w) i = 0 := by
      simp [ppavSlicePad_apply, hi]
    rw [hrhs]
    change (((ppavSlicePad g w i).re : ℂ) +
        ∑ j : Fin g, (((ppavImBaseInv g *ᵥ fun m => (ppavSlicePad g w m).im) j : ℝ) : ℂ) *
          ppavOmega g t i j) = 0
    rw [hlhs, Complex.zero_re, Complex.ofReal_zero, zero_add]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j.val < 3
    · apply mul_eq_zero_of_right
      exact ppavOmega_block_offDiag_row hg t hi hj
    · apply mul_eq_zero_of_left
      rw [hq_pad j]
      simp [hj]

theorem ppavSlicePad_gmTransport_symm {g : ℕ} (hg : 3 ≤ g) (t : ℂ) (z : AbelianCover 3) :
    (ppavGMTransport g t).symm (ppavSlicePad g z) =
      ppavSlicePad g ((ppavGMTransport 3 t).symm z) := by
  apply (ppavGMTransport g t).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, ppavSlicePad_gmTransport hg,
    ContinuousLinearEquiv.apply_symm_apply]

theorem ppavCoverProj_gmTransport {g : ℕ} (hg : 3 ≤ g) (t : ℂ) (w : AbelianCover g) :
    ppavCoverProj g hg (ppavGMTransport g t w) =
      ppavGMTransport 3 t (ppavCoverProj g hg w) := by
  let emb : Fin 3 ↪ Fin g :=
    ⟨fun a => ⟨a.val, lt_of_lt_of_le a.isLt hg⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
  have hY0Inv_proj : ∀ b : Fin 3,
      (ppavImBaseInv g *ᵥ fun m => (w m).im) (emb b) =
        (ppavImBaseInv 3 *ᵥ fun a => (ppavCoverProj g hg w a).im) b := by
    intro b
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hb : (emb b).val < 3 := b.isLt
      have hc : (emb c).val < 3 := c.isLt
      have hfb : (⟨(emb b).val, hb⟩ : Fin 3) = b := Fin.ext rfl
      have hfc : (⟨(emb c).val, hc⟩ : Fin 3) = c := Fin.ext rfl
      have hw_emb : (w (emb c)).im = (ppavCoverProj g hg w c).im := rfl
      rw [hw_emb]
      simp [ppavImBaseInv, hg, hb, hc, hfb, hfc]
    · intro m _ hm_not
      have hm3 : ¬ m.val < 3 := fun hm3 =>
        hm_not (Finset.mem_map.mpr ⟨⟨m.val, hm3⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hb : (emb b).val < 3 := b.isLt
      simp [ppavImBaseInv, hg, hb, hm3]
  funext a
  have ha : (emb a).val < 3 := a.isLt
  have hfa : (⟨(emb a).val, ha⟩ : Fin 3) = a := Fin.ext rfl
  simp only [ppavCoverProj_apply, ppavGMTransport_apply, ppavGMForward, LinearMap.coe_mk,
    AddHom.coe_mk]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb : (emb b).val < 3 := b.isLt
    have hfb : (⟨(emb b).val, hb⟩ : Fin 3) = b := Fin.ext rfl
    rw [hY0Inv_proj b]
    have hΩ := ppavOmega_block_topLeft hg t ha hb
    rw [hfa, hfb] at hΩ
    exact congrArg _ hΩ
  · intro j _ hj_not
    have hj3 : ¬ j.val < 3 := fun hj3 =>
      hj_not (Finset.mem_map.mpr ⟨⟨j.val, hj3⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hΩ0 : ppavOmega g t (emb a) j = 0 := ppavOmega_block_offDiag_col hg t ha hj3
    change _ * ppavOmega g t (emb a) j = 0
    rw [hΩ0, mul_zero]

theorem ppavCoverProj_gmTransport_symm {g : ℕ} (hg : 3 ≤ g) (t : ℂ) (z : AbelianCover g) :
    ppavCoverProj g hg ((ppavGMTransport g t).symm z) =
      (ppavGMTransport 3 t).symm (ppavCoverProj g hg z) := by
  have h := ppavCoverProj_gmTransport hg t ((ppavGMTransport g t).symm z)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact (ContinuousLinearEquiv.eq_symm_apply (ppavGMTransport 3 t)).mpr h.symm

theorem ppavSlicePad_mem_L0 {g : ℕ} (hg : 3 ≤ g) {w : AbelianCover 3}
    (hw : w ∈ (ppavPeriodData 3).L₀) :
    ppavSlicePad g w ∈ (ppavPeriodData g).L₀ := by
  change w ∈ periodLattice (ppavOmega 3 0) at hw
  change ppavSlicePad g w ∈ periodLattice (ppavOmega g 0)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro x (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · have hEq : ppavSlicePad g (Pi.single a (1 : ℂ)) =
          Pi.single (⟨a.val, lt_of_lt_of_le a.isLt hg⟩ : Fin g) (1 : ℂ) := by
        funext i
        rw [ppavSlicePad_apply]
        by_cases hi : i.val < 3
        · simp only [hi, ↓reduceDIte]
          by_cases hia : (⟨i.val, hi⟩ : Fin 3) = a
          · subst hia
            have hig : i = ⟨i.val, lt_of_lt_of_le hi hg⟩ := Fin.ext rfl
            rw [Pi.single_eq_same, ← hig, Pi.single_eq_same]
          · have hig : i ≠ ⟨a.val, lt_of_lt_of_le a.isLt hg⟩ := by
              intro h; apply hia; subst h; exact Fin.ext rfl
            rw [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hig]
        · have hig : i ≠ ⟨a.val, lt_of_lt_of_le a.isLt hg⟩ :=
            fun h => hi (h.symm ▸ a.isLt)
          simp only [hi, ↓reduceDIte]
          rw [Pi.single_eq_of_ne hig]
      rw [hEq]
      exact Submodule.subset_span (Or.inl ⟨_, rfl⟩)
    · let a' : Fin g := ⟨a.val, lt_of_lt_of_le a.isLt hg⟩
      have ha' : a'.val < 3 := a.isLt
      have ha_eq : (⟨a'.val, ha'⟩ : Fin 3) = a := Fin.ext rfl
      have hEq : ppavSlicePad g (fun b : Fin 3 => ppavOmega 3 0 b a) =
          fun i : Fin g => ppavOmega g 0 i a' := by
        funext i
        rw [ppavSlicePad_apply]
        by_cases hi : i.val < 3
        · simp only [hi, ↓reduceDIte]
          have h := ppavOmega_block_topLeft hg 0 hi ha'
          rw [ha_eq] at h
          exact h.symm
        · simp only [hi, ↓reduceDIte]
          exact (ppavOmega_block_offDiag_row hg 0 hi ha').symm
      rw [hEq]
      exact Submodule.subset_span (Or.inr ⟨a', rfl⟩)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro n x _ hx
    rw [map_zsmul]
    exact Submodule.smul_mem _ n hx

theorem ppavCoverProj_mem_L0 {g : ℕ} (hg : 3 ≤ g) {w : AbelianCover g}
    (hw : w ∈ (ppavPeriodData g).L₀) :
    ppavCoverProj g hg w ∈ (ppavPeriodData 3).L₀ := by
  change w ∈ periodLattice (ppavOmega g 0) at hw
  change ppavCoverProj g hg w ∈ periodLattice (ppavOmega 3 0)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · by_cases hj : j.val < 3
      · have hEq : ppavCoverProj g hg (Pi.single j (1 : ℂ)) =
            Pi.single (⟨j.val, hj⟩ : Fin 3) (1 : ℂ) := by
          funext a
          rw [ppavCoverProj_apply]
          by_cases hja : a = ⟨j.val, hj⟩
          · subst hja
            have hag : (⟨j.val, lt_of_lt_of_le hj hg⟩ : Fin g) = j := Fin.ext rfl
            rw [hag, Pi.single_eq_same, Pi.single_eq_same]
          · have hag : (⟨a.val, lt_of_lt_of_le a.isLt hg⟩ : Fin g) ≠ j := by
              intro h; apply hja; subst h; exact Fin.ext rfl
            rw [Pi.single_eq_of_ne hag, Pi.single_eq_of_ne hja]
        rw [hEq]
        exact Submodule.subset_span (Or.inl ⟨_, rfl⟩)
      · have hEq : ppavCoverProj g hg (Pi.single j (1 : ℂ)) = 0 := by
          funext a
          rw [ppavCoverProj_apply, Pi.zero_apply]
          have hag : (⟨a.val, lt_of_lt_of_le a.isLt hg⟩ : Fin g) ≠ j :=
            fun h => hj (h ▸ a.isLt)
          rw [Pi.single_eq_of_ne hag]
        rw [hEq]
        exact Submodule.zero_mem _
    · by_cases hj : j.val < 3
      · have hEq : ppavCoverProj g hg (fun i : Fin g => ppavOmega g 0 i j) =
            fun a : Fin 3 => ppavOmega 3 0 a ⟨j.val, hj⟩ := by
          funext a
          rw [ppavCoverProj_apply]
          let a' : Fin g := ⟨a.val, lt_of_lt_of_le a.isLt hg⟩
          have ha' : a'.val < 3 := a.isLt
          exact ppavOmega_block_topLeft hg 0 ha' hj
        rw [hEq]
        exact Submodule.subset_span (Or.inr ⟨_, rfl⟩)
      · have hEq : ppavCoverProj g hg (fun i : Fin g => ppavOmega g 0 i j) = 0 := by
          funext a
          rw [ppavCoverProj_apply, Pi.zero_apply]
          let a' : Fin g := ⟨a.val, lt_of_lt_of_le a.isLt hg⟩
          have ha' : a'.val < 3 := a.isLt
          exact ppavOmega_block_offDiag_col hg 0 ha' hj
        rw [hEq]
        exact Submodule.zero_mem _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro n x _ hx
    rw [map_zsmul]
    exact Submodule.smul_mem _ n hx

/-- Central-fiber torus zero-section inclusion `ComplexTorus L₀(3) →+ ComplexTorus L₀(g)`. -/
def ppavTorusSlice {g : ℕ} (hg : 3 ≤ g) :
    ComplexTorus (ppavPeriodData 3).L₀ →+ ComplexTorus (ppavPeriodData g).L₀ :=
  QuotientAddGroup.map
    (ppavPeriodData 3).L₀.toAddSubgroup
    (ppavPeriodData g).L₀.toAddSubgroup
    (ppavSlicePad g).toLinearMap.toAddMonoidHom
    (fun _ hw => ppavSlicePad_mem_L0 hg hw)

/-- Central-fiber torus projection `ComplexTorus L₀(g) →+ ComplexTorus L₀(3)`. -/
def ppavTorusProj {g : ℕ} (hg : 3 ≤ g) :
    ComplexTorus (ppavPeriodData g).L₀ →+ ComplexTorus (ppavPeriodData 3).L₀ :=
  QuotientAddGroup.map
    (ppavPeriodData g).L₀.toAddSubgroup
    (ppavPeriodData 3).L₀.toAddSubgroup
    (ppavCoverProj g hg).toLinearMap.toAddMonoidHom
    (fun _ hw => ppavCoverProj_mem_L0 hg hw)

theorem ppavTorusProj_comp_slice {g : ℕ} (hg : 3 ≤ g)
    (x : ComplexTorus (ppavPeriodData 3).L₀) :
    ppavTorusProj hg (ppavTorusSlice hg x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    change QuotientAddGroup.mk (ppavCoverProj g hg (ppavSlicePad g z)) =
      QuotientAddGroup.mk z
    rw [ppavCoverProj_comp_slicePad]

theorem ppavTorusSlice_holomorphic {g : ℕ} (hg : 3 ≤ g) :
    ContMDiff 𝓘(ℂ, AbelianCover 3) 𝓘(ℂ, AbelianCover g) ∞ (ppavTorusSlice hg) := by
  intro x₀
  let c₀ := chartAt (AbelianCover 3) x₀
  have hc₀ : ContMDiffOn 𝓘(ℂ, AbelianCover 3) 𝓘(ℂ, AbelianCover 3) ∞ c₀ c₀.source :=
    @contMDiffOn_chart ℂ _ (AbelianCover 3) _ _ (AbelianCover 3) _
      𝓘(ℂ, AbelianCover 3) (ComplexTorus (ppavPeriodData 3).L₀) _ _ ∞ x₀ _
  have hmk : ContMDiff 𝓘(ℂ, AbelianCover g) 𝓘(ℂ, AbelianCover g) ∞
      (QuotientAddGroup.mk (s := (ppavPeriodData g).L₀.toAddSubgroup)) :=
    (torus_projection_analytic (ppavPeriodData g).L₀).of_le le_top
  have hlin : ContMDiff 𝓘(ℂ, AbelianCover 3) 𝓘(ℂ, AbelianCover g) ∞ (ppavSlicePad g) :=
    (ppavSlicePad g).contDiff.contMDiff
  have hcomp : ContMDiffOn 𝓘(ℂ, AbelianCover 3) 𝓘(ℂ, AbelianCover g) ∞
      (fun x => QuotientAddGroup.mk (ppavSlicePad g (c₀ x))) c₀.source :=
    ((hmk.comp hlin).contMDiffOn (s := Set.univ)).comp hc₀ (fun _ _ => trivial)
  have hcongr : EqOn (fun x => QuotientAddGroup.mk (ppavSlicePad g (c₀ x)))
      (ppavTorusSlice hg) c₀.source := by
    intro x hx
    have hx_mk : QuotientAddGroup.mk (s := (ppavPeriodData 3).L₀.toAddSubgroup) (c₀ x) = x := by
      have hsymm := congrFun (torus_chartAt_symm (ppavPeriodData 3).L₀ x₀) (c₀ x)
      rw [← hsymm]
      exact c₀.left_inv hx
    conv_rhs => rw [← hx_mk]
    rfl
  exact (hcomp.congr hcongr.symm).contMDiffAt
    (c₀.open_source.mem_nhds (mem_chart_source (AbelianCover 3) x₀))

theorem ppavTorusProj_holomorphic {g : ℕ} (hg : 3 ≤ g) :
    ContMDiff 𝓘(ℂ, AbelianCover g) 𝓘(ℂ, AbelianCover 3) ∞ (ppavTorusProj hg) := by
  intro x₀
  let c₀ := chartAt (AbelianCover g) x₀
  have hc₀ : ContMDiffOn 𝓘(ℂ, AbelianCover g) 𝓘(ℂ, AbelianCover g) ∞ c₀ c₀.source :=
    @contMDiffOn_chart ℂ _ (AbelianCover g) _ _ (AbelianCover g) _
      𝓘(ℂ, AbelianCover g) (ComplexTorus (ppavPeriodData g).L₀) _ _ ∞ x₀ _
  have hmk : ContMDiff 𝓘(ℂ, AbelianCover 3) 𝓘(ℂ, AbelianCover 3) ∞
      (QuotientAddGroup.mk (s := (ppavPeriodData 3).L₀.toAddSubgroup)) :=
    (torus_projection_analytic (ppavPeriodData 3).L₀).of_le le_top
  have hlin : ContMDiff 𝓘(ℂ, AbelianCover g) 𝓘(ℂ, AbelianCover 3) ∞ (ppavCoverProj g hg) :=
    (ppavCoverProj g hg).contDiff.contMDiff
  have hcomp : ContMDiffOn 𝓘(ℂ, AbelianCover g) 𝓘(ℂ, AbelianCover 3) ∞
      (fun x => QuotientAddGroup.mk (ppavCoverProj g hg (c₀ x))) c₀.source :=
    ((hmk.comp hlin).contMDiffOn (s := Set.univ)).comp hc₀ (fun _ _ => trivial)
  have hcongr : EqOn (fun x => QuotientAddGroup.mk (ppavCoverProj g hg (c₀ x)))
      (ppavTorusProj hg) c₀.source := by
    intro x hx
    have hx_mk : QuotientAddGroup.mk (s := (ppavPeriodData g).L₀.toAddSubgroup) (c₀ x) = x := by
      have hsymm := congrFun (torus_chartAt_symm (ppavPeriodData g).L₀ x₀) (c₀ x)
      rw [← hsymm]
      exact c₀.left_inv hx
    conv_rhs => rw [← hx_mk]
    rfl
  exact (hcomp.congr hcongr.symm).contMDiffAt
    (c₀.open_source.mem_nhds (mem_chart_source (AbelianCover g) x₀))

/-- Relative zero-section holomorphic slice `PPAVTotalSpace 3 → PPAVTotalSpace g` (`3 ≤ g`). -/
def ppavSlice {g : ℕ} (hg : 3 ≤ g) (y : PPAVTotalSpace 3) : PPAVTotalSpace g :=
  ⟨⟨y.t.val, y.t.property⟩, ppavTorusSlice hg y.x⟩

theorem ppavSlice_proj {g : ℕ} (hg : 3 ≤ g) (y : PPAVTotalSpace 3) :
    (ppavAnalyticTotalSpace g).proj (ppavSlice hg y) =
      (ppavAnalyticTotalSpace 3).proj y := rfl

theorem ppavSlice_quotient {g : ℕ} (hg : 3 ≤ g) {t : ℂ}
    (ht : t ∈ (ppavPeriodData 3).base) (z : AbelianCover 3) :
    ppavSlice hg (ppavQuotient 3 (t, z)) =
      ppavQuotient g (t, ppavSlicePad g z) := by
  have htg : t ∈ (ppavPeriodData g).base := ht
  rw [ppavQuotient_of_mem ht, ppavQuotient_of_mem htg]
  dsimp only [ppavSlice]
  ext
  · rfl
  · change QuotientAddGroup.mk (ppavSlicePad g ((ppavGMTransport 3 t).symm z)) =
      QuotientAddGroup.mk ((ppavGMTransport g t).symm (ppavSlicePad g z))
    rw [ppavSlicePad_gmTransport_symm hg]

theorem ppavSlice_ι_zero {g : ℕ} (hg : 3 ≤ g)
    (x : ComplexTorus (ppavPeriodData 3).L₀) :
    ppavSlice hg ((ppavAnalyticTotalSpace 3).ι 0 x) =
      (ppavAnalyticTotalSpace g).ι 0 (ppavTorusSlice hg x) := by
  have h03 : (0 : ℂ) ∈ (ppavPeriodData 3).base := Metric.mem_ball_self ppavRadius_pos
  have h0g : (0 : ℂ) ∈ (ppavPeriodData g).base := Metric.mem_ball_self ppavRadius_pos
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [(ppavAnalyticTotalSpace 3).ι_mk 0 h03 z]
    change ppavSlice hg ((ppavAnalyticTotalSpace 3).q (0, z)) =
      (ppavAnalyticTotalSpace g).ι 0 (QuotientAddGroup.mk (ppavSlicePad g z))
    rw [(ppavAnalyticTotalSpace g).ι_mk 0 h0g (ppavSlicePad g z)]
    exact ppavSlice_quotient hg h03 z

theorem ppavSlice_holomorphic {g : ℕ} (hg : 3 ≤ g) :
    ContMDiff 𝓘(ℂ, ℂ × AbelianCover 3) 𝓘(ℂ, ℂ × AbelianCover g) ∞ (ppavSlice hg) := by
  intro y₀
  obtain ⟨⟨t₀, z₀⟩, hp₀, rfl⟩ :=
    (ppavAnalyticTotalSpace 3).surj_q (Set.mem_univ y₀)
  obtain ⟨e, hmem, hsub, heq_q, _, he_symm⟩ :=
    (ppavAnalyticTotalSpace 3).localBiholo_q t₀ hp₀.1 z₀
  have hy_target : (ppavAnalyticTotalSpace 3).q (t₀, z₀) ∈ e.target := by
    rw [← heq_q (t₀, z₀) hmem]
    exact e.map_source hmem
  have hpad_pair : ContMDiffOn 𝓘(ℂ, ℂ × AbelianCover 3) 𝓘(ℂ, ℂ × AbelianCover g) ∞
      (fun p : ℂ × AbelianCover 3 => (p.1, ppavSlicePad g p.2)) Set.univ :=
    ((contDiff_fst.prodMk ((ppavSlicePad g).contDiff.comp contDiff_snd)).contMDiff).contMDiffOn
  have hcomp : ContMDiffOn 𝓘(ℂ, ℂ × AbelianCover 3) 𝓘(ℂ, ℂ × AbelianCover g) ∞
      (fun y => ppavQuotient g ((e.symm y).1, ppavSlicePad g (e.symm y).2)) e.target := by
    have hmid : ContMDiffOn 𝓘(ℂ, ℂ × AbelianCover 3) 𝓘(ℂ, ℂ × AbelianCover g) ∞
        (fun y => ((e.symm y).1, ppavSlicePad g (e.symm y).2)) e.target :=
      hpad_pair.comp he_symm (fun _ _ => trivial)
    refine (ppavQuotient_holomorphic g).comp hmid ?_
    intro y hy
    have hsrc : e.symm y ∈ e.source := e.map_target hy
    exact ⟨(hsub hsrc).1, trivial⟩
  have hcongr : EqOn
      (fun y => ppavQuotient g ((e.symm y).1, ppavSlicePad g (e.symm y).2))
      (ppavSlice hg) e.target := by
    intro y hy
    have hsrc : e.symm y ∈ e.source := e.map_target hy
    have hy_eq : ppavQuotient 3 (e.symm y) = y :=
      (heq_q (e.symm y) hsrc).symm.trans (e.right_inv hy)
    conv_rhs => rw [← hy_eq]
    exact (ppavSlice_quotient hg (hsub hsrc).1 (e.symm y).2).symm
  exact (hcomp.congr hcongr.symm).contMDiffAt (e.open_target.mem_nhds hy_target)

/-! ### 6. Horizontal Hodge `(p, p)`-purity & rationality of pulled-back principal Riemann powers -/

/-- Foundational `3`-dimensional central principal Riemann `2`-covector `-R_3(0)` (representing
the Karoubi principal theta class `θ_3 = -[R_3(0)]`), pulled back along `ppavCoverProj g hg` to
`AbelianCover g`. -/
def ppavPulledThetaCovector {g : ℕ} (hg : 3 ≤ g) : Alt 2 (AbelianCover g) :=
  -((AppellHumbert.IntegralHodgeForm.ofRiemannForm ((ppavPeriodData 3).R 0)).covector.compContinuousLinearMap
    ((ppavCoverProj g hg).restrictScalars ℝ))

theorem ppavPulledThetaCovector_apply {g : ℕ} (hg : 3 ≤ g) (u v : AbelianCover g) :
    ppavPulledThetaCovector hg ![u, v] =
      -((((ppavPeriodData 3).R 0).bilin (ppavCoverProj g hg u) (ppavCoverProj g hg v) : ℝ) : ℂ) := by
  simp only [ppavPulledThetaCovector, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  have hpair : ((ppavCoverProj g hg).restrictScalars ℝ ∘ ![u, v]) =
      ![ppavCoverProj g hg u, ppavCoverProj g hg v] := by
    funext k; fin_cases k <;> rfl
  rw [hpair, AppellHumbert.IntegralHodgeForm.covector_apply]
  rfl

theorem ppavPulledThetaCovector_int_on_L0 {g : ℕ} (hg : 3 ≤ g)
    (u v : (ppavPeriodData g).L₀) :
    ∃ n : ℤ, ppavPulledThetaCovector hg ![u.val, v.val] = (n : ℂ) := by
  have hu3 : ppavCoverProj g hg u.val ∈ (ppavPeriodData 3).L₀ :=
    ppavCoverProj_mem_L0 hg u.property
  have hv3 : ppavCoverProj g hg v.val ∈ (ppavPeriodData 3).L₀ :=
    ppavCoverProj_mem_L0 hg v.property
  obtain ⟨m, hm⟩ := ((ppavPeriodData 3).R 0).integral ⟨_, hu3⟩ ⟨_, hv3⟩
  refine ⟨-m, ?_⟩
  rw [ppavPulledThetaCovector_apply, ← hm]
  push_cast
  ring

theorem riemannForm_rotate_invariant {g : ℕ} {L : Submodule ℤ (AbelianCover g)}
    (R : RiemannForm L) (u v : AbelianCover g) (θ : ℝ) :
    R.bilin (Complex.exp ((θ : ℂ) * Complex.I) • u) (Complex.exp ((θ : ℂ) * Complex.I) • v) =
      R.bilin u v := by
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsmul : ∀ w : AbelianCover g,
      Complex.exp ((θ : ℂ) * Complex.I) • w =
        Real.cos θ • w + Real.sin θ • (Complex.I • w) := by
    intro w
    funext i
    simp [hexp, add_mul, mul_assoc, Complex.real_smul]
  rw [hsmul u, hsmul v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have hII : R.bilin (Complex.I • u) (Complex.I • v) = R.bilin u v := R.compatible u v
  have h1 : R.bilin (Complex.I • u) v = -R.bilin u (Complex.I • v) := R.bilin_smul_I_left u v
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [hII, h1]
  linear_combination (R.bilin u v) * htrig

/-- Across every fiber `t ∈ (ppavPeriodData g).base`, the Gauss–Manin transport of
`ppavPulledThetaCovector hg` is invariant under simultaneous circle rotation `rotateSlots`. -/
theorem ppavPulledThetaCovector_gm_rotate {g : ℕ} (hg : 3 ≤ g)
    {t : ℂ} (ht : t ∈ (ppavPeriodData g).base)
    (v : Fin 2 → AbelianCover g) (θ : ℝ) :
    (ppavPulledThetaCovector hg).compContinuousLinearMap
        ((ppavPeriodData g).gmTransport t).symm.toContinuousLinearMap (rotateSlots v θ) =
      (ppavPulledThetaCovector hg).compContinuousLinearMap
        ((ppavPeriodData g).gmTransport t).symm.toContinuousLinearMap v := by
  have hv_eq : ∀ w : Fin 2 → AbelianCover g, w = ![w 0, w 1] := by
    intro w; funext k; fin_cases k <;> rfl
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hgm : ((ppavPeriodData g).gmTransport t).symm.toContinuousLinearMap =
      (ppavGMTransport g t).symm.toContinuousLinearMap := rfl
  rw [hgm]
  conv_lhs => rw [hv_eq ((ppavGMTransport g t).symm.toContinuousLinearMap ∘ rotateSlots v θ)]
  conv_rhs => rw [hv_eq ((ppavGMTransport g t).symm.toContinuousLinearMap ∘ v)]
  simp only [Function.comp_apply, ppavPulledThetaCovector_apply, neg_inj, Complex.ofReal_inj]
  change ((ppavPeriodData 3).R 0).bilin
      (ppavCoverProj g hg ((ppavGMTransport g t).symm (rotateSlots v θ 0)))
      (ppavCoverProj g hg ((ppavGMTransport g t).symm (rotateSlots v θ 1))) =
    ((ppavPeriodData 3).R 0).bilin
      (ppavCoverProj g hg ((ppavGMTransport g t).symm (v 0)))
      (ppavCoverProj g hg ((ppavGMTransport g t).symm (v 1)))
  rw [ppavCoverProj_gmTransport_symm hg t, ppavCoverProj_gmTransport_symm hg t,
    ppavCoverProj_gmTransport_symm hg t, ppavCoverProj_gmTransport_symm hg t]
  have ht3 : t ∈ Metric.ball (0 : ℂ) (ppavPeriodData 3).ε := ht
  have hgm3 : ((ppavPeriodData 3).gmTransport t).symm = (ppavGMTransport 3 t).symm := rfl
  rw [← hgm3, ← ((ppavPeriodData 3).horizontal_R t ht3), ← ((ppavPeriodData 3).horizontal_R t ht3)]
  have hrot0 : ppavCoverProj g hg (rotateSlots v θ 0) =
      Complex.exp ((θ : ℂ) * Complex.I) • ppavCoverProj g hg (v 0) :=
    (ppavCoverProj g hg).map_smul _ _
  have hrot1 : ppavCoverProj g hg (rotateSlots v θ 1) =
      Complex.exp ((θ : ℂ) * Complex.I) • ppavCoverProj g hg (v 1) :=
    (ppavCoverProj g hg).map_smul _ _
  rw [hrot0, hrot1]
  exact riemannForm_rotate_invariant ((ppavPeriodData 3).R t) _ _ θ

end

end TruthMines.Results.WeakSemiregularityObstruction
