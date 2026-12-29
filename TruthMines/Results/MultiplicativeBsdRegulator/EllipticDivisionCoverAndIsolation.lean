module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ShortAffineCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ShortModel
public import TruthMines.Results.MultiplicativeBsdRegulator.ArchimedeanHeightAndPeriods
public import TruthMines.Results.MultiplicativeBsdRegulator.VeluQuotientAndOpenImage
public import TruthMines.Core.NumberTheory.Transcendence.Curves.GM.Galois
public import TruthMines.Core.NumberTheory.Transcendence.Shared.DenseNF
public import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
public import TruthMines.Core.NumberTheory.Transcendence.Proofs.ZetaAndExponentials
public import TruthMines.Core.NumberTheory.Transcendence.Proofs.HoffmanBasis
public import TruthMines.Core.NumberTheory.Arith.Local.StdEmb

/-!
# Reduced `[m]`-Division Étale Cover Monodromy and Bashmakov–Sah Kummer Isolation

Establishes Sections 1 and 2 of the division-cover and Kummer isolation layer for arbitrary-rank
Birch–Swinnerton-Dyer regulator transcendence on elliptic curves over `ℚ` with multiplicative
reduction:

1. **Section 1 (`ReducedDivisionCoverAndMonodromy`)**:
   Coprime monic-normalized scalar-multiplication polynomials `(ellDivPhi, ellDivPsiSq)` from
   `shortMulPolys`, finite étale `[m]`-division cover `ellDivFinEt` over
   `puncturedEllipticCover k A B x_S` (`m ≥ 1`), algebraic `Y₁`-coordinate `ellDivYAlg`, and exact
   lattice-quotient covering path-lifting monodromy `ellDivFinEt_tr_of_map`.
2. **Section 2 (`GaussianFieldAndBashmakovSahIsolation`)**:
   Gaussian base field `K_gauss = ℚ⟮I⟯`, `derivedSeries GQ 1 ≤ GK K_gauss`, mod-`ℓ` linear
   independence in `E(K_gauss) / ℓ E(K_gauss)` via complex conjugation and Northcott finiteness,
   and Bashmakov–Sah Kummer isolation at all `ℓ^{n+1}`-levels (`g₁, g₀, σ₁, τ₁, τ₀, γ_heis ∈ GK K_gauss`).
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Matrix WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.Curves
open scoped Topology MatrixGroups

open TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace TruthMines.Results.MultiplicativeBsdRegulator

/-! ## Section 1: Reduced Division Cover and Lattice-Quotient Covering Monodromy -/

section ReducedDivisionCoverAndMonodromy

open Polynomial

/-- Canonical `ℚ →+* puncturedEllipticCover k A B x_S` for any characteristic-zero base field `k`. -/
abbrev ratToEllCover (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : ℚ) :
    ℚ →+* puncturedEllipticCover k A B x_S :=
  (algebraMap k (puncturedEllipticCover k A B x_S)).comp (Rat.castHom k)

/-- Unreduced numerator `U_m ∈ ℚ[X]` of `[m]* x` on `y² = x³ + A x + B`. -/
def ellRawNum (A B : ℤ) (m : ℕ) : ℚ[X] :=
  (shortMulPolys (A : ℚ) (B : ℚ) m).1

/-- Unreduced denominator `V_m ∈ ℚ[X]` of `[m]* x` on `y² = x³ + A x + B`. -/
def ellRawDen (A B : ℤ) (m : ℕ) : ℚ[X] :=
  (shortMulPolys (A : ℚ) (B : ℚ) m).2.1

/-- Greatest common divisor `gcd(U_m, V_m)` in `ℚ[X]`. -/
def ellRawGcd (A B : ℤ) (m : ℕ) : ℚ[X] :=
  EuclideanDomain.gcd (ellRawNum A B m) (ellRawDen A B m)

/-- Coprime numerator quotient `U_m / gcd(U_m, V_m)` in `ℚ[X]`. -/
def ellQuotNum (A B : ℤ) (m : ℕ) : ℚ[X] :=
  (EuclideanDomain.gcd_dvd_left (ellRawNum A B m) (ellRawDen A B m)).choose

/-- Coprime denominator quotient `V_m / gcd(U_m, V_m)` in `ℚ[X]`. -/
def ellQuotDen (A B : ℤ) (m : ℕ) : ℚ[X] :=
  (EuclideanDomain.gcd_dvd_right (ellRawNum A B m) (ellRawDen A B m)).choose

theorem ellRawNum_eq_mul_ellQuotNum (A B : ℤ) (m : ℕ) :
    ellRawNum A B m = ellRawGcd A B m * ellQuotNum A B m :=
  (EuclideanDomain.gcd_dvd_left (ellRawNum A B m) (ellRawDen A B m)).choose_spec

theorem ellRawDen_eq_mul_ellQuotDen (A B : ℤ) (m : ℕ) :
    ellRawDen A B m = ellRawGcd A B m * ellQuotDen A B m :=
  (EuclideanDomain.gcd_dvd_right (ellRawNum A B m) (ellRawDen A B m)).choose_spec

/-- Monic-normalized reduced numerator polynomial `Φ_m ∈ ℚ[X]` of `[m]* x`. -/
def ellDivPhi (A B : ℤ) (m : ℕ) : ℚ[X] :=
  C (ellQuotNum A B m).leadingCoeff⁻¹ * ellQuotNum A B m

/-- Corresponding reduced denominator polynomial `Ψ_{m,2} ∈ ℚ[X]` of `[m]* x`. -/
def ellDivPsiSq (A B : ℤ) (m : ℕ) : ℚ[X] :=
  C (ellQuotNum A B m).leadingCoeff⁻¹ * ellQuotDen A B m

theorem ellRawNum_eq_factor_mul_ellDivPhi {A B : ℤ} {m : ℕ}
    (hU : ellRawNum A B m ≠ 0) :
    ellRawNum A B m =
      (C (ellQuotNum A B m).leadingCoeff * ellRawGcd A B m) * ellDivPhi A B m := by
  have hQ_ne : ellQuotNum A B m ≠ 0 := by
    intro h0
    apply hU
    rw [ellRawNum_eq_mul_ellQuotNum, h0, mul_zero]
  have hlc : (ellQuotNum A B m).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ_ne
  unfold ellDivPhi
  calc ellRawNum A B m
      = ellRawGcd A B m * ellQuotNum A B m := ellRawNum_eq_mul_ellQuotNum A B m
    _ = ellRawGcd A B m * (C ((ellQuotNum A B m).leadingCoeff *
          (ellQuotNum A B m).leadingCoeff⁻¹) * ellQuotNum A B m) := by
          rw [mul_inv_cancel₀ hlc, C_1, one_mul]
    _ = (C (ellQuotNum A B m).leadingCoeff * ellRawGcd A B m) *
          (C (ellQuotNum A B m).leadingCoeff⁻¹ * ellQuotNum A B m) := by
          rw [map_mul]; ring

theorem ellRawDen_eq_factor_mul_ellDivPsiSq {A B : ℤ} {m : ℕ}
    (hU : ellRawNum A B m ≠ 0) :
    ellRawDen A B m =
      (C (ellQuotNum A B m).leadingCoeff * ellRawGcd A B m) * ellDivPsiSq A B m := by
  have hQ_ne : ellQuotNum A B m ≠ 0 := by
    intro h0
    apply hU
    rw [ellRawNum_eq_mul_ellQuotNum, h0, mul_zero]
  have hlc : (ellQuotNum A B m).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ_ne
  unfold ellDivPsiSq
  calc ellRawDen A B m
      = ellRawGcd A B m * ellQuotDen A B m := ellRawDen_eq_mul_ellQuotDen A B m
    _ = ellRawGcd A B m * (C ((ellQuotNum A B m).leadingCoeff *
          (ellQuotNum A B m).leadingCoeff⁻¹) * ellQuotDen A B m) := by
          rw [mul_inv_cancel₀ hlc, C_1, one_mul]
    _ = (C (ellQuotNum A B m).leadingCoeff * ellRawGcd A B m) *
          (C (ellQuotNum A B m).leadingCoeff⁻¹ * ellQuotDen A B m) := by
          rw [map_mul]; ring

theorem monic_ellDivPhi {A B : ℤ} {m : ℕ} (hU : ellRawNum A B m ≠ 0) :
    (ellDivPhi A B m).Monic := by
  have hQ_ne : ellQuotNum A B m ≠ 0 := by
    intro h0
    apply hU
    rw [ellRawNum_eq_mul_ellQuotNum, h0, mul_zero]
  have hlc : (ellQuotNum A B m).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ_ne
  rw [Monic.def, ellDivPhi, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]

theorem isCoprime_ellDivPhi_ellDivPsiSq {A B : ℤ} {m : ℕ} (hU : ellRawNum A B m ≠ 0) :
    IsCoprime (ellDivPhi A B m) (ellDivPsiSq A B m) := by
  set U := ellRawNum A B m
  set V := ellRawDen A B m
  set g := ellRawGcd A B m
  have hg_ne : g ≠ 0 := by
    intro hg0
    exact hU ((EuclideanDomain.gcd_eq_zero_iff.mp hg0).1)
  have hQ_ne : ellQuotNum A B m ≠ 0 := by
    intro h0; apply hU
    change ellRawNum A B m = 0
    rw [ellRawNum_eq_mul_ellQuotNum, h0, mul_zero]
  have hlc : (ellQuotNum A B m).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ_ne
  have hbez : g = U * EuclideanDomain.gcdA U V + V * EuclideanDomain.gcdB U V :=
    EuclideanDomain.gcd_eq_gcd_ab U V
  have hU_eq : U = g * ellQuotNum A B m := ellRawNum_eq_mul_ellQuotNum A B m
  have hV_eq : V = g * ellQuotDen A B m := ellRawDen_eq_mul_ellQuotDen A B m
  have hmul : g * 1 = g * (EuclideanDomain.gcdA U V * ellQuotNum A B m +
      EuclideanDomain.gcdB U V * ellQuotDen A B m) := by
    calc g * 1 = g := mul_one g
      _ = (g * ellQuotNum A B m) * EuclideanDomain.gcdA U V +
            (g * ellQuotDen A B m) * EuclideanDomain.gcdB U V := by
            rw [← hU_eq, ← hV_eq]; exact hbez
      _ = g * (EuclideanDomain.gcdA U V * ellQuotNum A B m +
            EuclideanDomain.gcdB U V * ellQuotDen A B m) := by ring
  have hcop1 : EuclideanDomain.gcdA U V * ellQuotNum A B m +
      EuclideanDomain.gcdB U V * ellQuotDen A B m = 1 :=
    (mul_left_cancel₀ hg_ne hmul).symm
  refine ⟨C (ellQuotNum A B m).leadingCoeff * EuclideanDomain.gcdA U V,
    C (ellQuotNum A B m).leadingCoeff * EuclideanDomain.gcdB U V, ?_⟩
  unfold ellDivPhi ellDivPsiSq
  have hcc : C (ellQuotNum A B m).leadingCoeff * C (ellQuotNum A B m).leadingCoeff⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hlc, C_1]
  calc (C (ellQuotNum A B m).leadingCoeff * EuclideanDomain.gcdA U V) *
          (C (ellQuotNum A B m).leadingCoeff⁻¹ * ellQuotNum A B m) +
        (C (ellQuotNum A B m).leadingCoeff * EuclideanDomain.gcdB U V) *
          (C (ellQuotNum A B m).leadingCoeff⁻¹ * ellQuotDen A B m)
      = (C (ellQuotNum A B m).leadingCoeff * C (ellQuotNum A B m).leadingCoeff⁻¹) *
          (EuclideanDomain.gcdA U V * ellQuotNum A B m +
            EuclideanDomain.gcdB U V * ellQuotDen A B m) := by ring
    _ = 1 := by rw [hcc, one_mul, hcop1]

/-- In `ℂ`, the complement of any countable set is dense. -/
theorem dense_compl_of_countable_complex {s : Set ℂ} (hs : s.Countable) :
    Dense sᶜ :=
  hs.dense_compl ℝ

/-- If `XE(z₁) = XE(z₂)` for `z₁, z₂ ∉ Λ`, then `z₁ - z₂ ∈ Λ ∨ z₁ + z₂ ∈ Λ`. -/
theorem sub_or_add_mem_periodLattice_of_XE_eq {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hz₂ : z₂ ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hX : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁ =
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₂) :
    z₁ - z₂ ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) ∨
      z₁ + z₂ ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hscale : tateShortX (uParam ω₁ z₁) q = tateShortX (uParam ω₁ z₂) q := by
    unfold XE at hX
    have h1 := mul_left_cancel₀ (pow_ne_zero 2 (scaleLam_ne_zero hω₁)) hX
    linear_combination h1
  have hu₁ : ∀ m : ℤ, q ^ m * uParam ω₁ z₁ ≠ 1 := fun m hm ↦
    hz₁ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z₁).mpr ⟨m, hm⟩)
  have hu₂ : ∀ m : ℤ, q ^ m * uParam ω₁ z₂ ≠ 1 := fun m hm ↦
    hz₂ ((mem_periodLattice_iff_pow_mul_uParam hω₁ τ z₂).mpr ⟨m, hm⟩)
  rcases complex_tateShortX_eq_of_eq hq0 hq1 (uParam_ne_zero ω₁ z₁) (uParam_ne_zero ω₁ z₂)
      hu₁ hu₂ hscale with ⟨n, hn⟩ | ⟨n, hn⟩
  · left
    rw [mem_periodLattice_iff_pow_mul_uParam hω₁ τ (z₁ - z₂)]
    refine ⟨n, ?_⟩
    rwa [uParam_sub hω₁]
  · right
    rw [mem_periodLattice_iff_pow_mul_uParam hω₁ τ (z₁ + z₂)]
    refine ⟨n, ?_⟩
    rwa [uParam_add hω₁]

/-- Exact analytic scalar-multiplication and derivative identities for `(ellDivPhi, ellDivPsiSq)`
across `{z : ℂ | z ∉ Λ ∧ (m : ℂ) * z ∉ Λ}` (`1 ≤ m`), together with nonvanishing, monicity, and
strict degree drop `(ellDivPsiSq A B m).natDegree < (ellDivPhi A B m).natDegree`. -/
theorem ellDivPhi_and_PsiSq_analytic_props {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {m : ℕ} (hm : 1 ≤ m) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
    let ΦC := (ellDivPhi A B m).map (algebraMap ℚ ℂ)
    let ΨC := (ellDivPsiSq A B m).map (algebraMap ℚ ℂ)
    ellRawNum A B m ≠ 0 ∧
    ellDivPsiSq A B m ≠ 0 ∧
    (ellDivPsiSq A B m).natDegree < (ellDivPhi A B m).natDegree ∧
    (∀ z : ℂ, z ∉ Λ → (m : ℂ) * z ∉ Λ →
      ΨC.eval (XE ω₁ q z) ≠ 0 ∧
      ΦC.eval (XE ω₁ q z) = XE ω₁ q ((m : ℂ) * z) * ΨC.eval (XE ω₁ q z) ∧
      ((ΦC.derivative * ΨC - ΦC * ΨC.derivative).eval (XE ω₁ q z)) * YE ω₁ q z =
        (m : ℂ) * (ΨC.eval (XE ω₁ q z)) ^ 2 * YE ω₁ q ((m : ℂ) * z)) := by
  classical
  dsimp only
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  let ΦC := (ellDivPhi A B m).map (algebraMap ℚ ℂ)
  let ΨC := (ellDivPsiSq A B m).map (algebraMap ℚ ℂ)
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hEllC : (shortWeierstrassCurve (A : ℂ) (B : ℂ)).IsElliptic := by
    have hΔQ := (inferInstance : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic).isUnit.ne_zero
    rw [shortWeierstrassCurve_Δ] at hΔQ
    refine ⟨IsUnit.mk0 _ ?_⟩
    rw [shortWeierstrassCurve_Δ]
    intro h0; apply hΔQ
    have hc : (((-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : ℂ)) = 0 := by push_cast; exact h0
    have hZ : 4 * A ^ 3 + 27 * B ^ 2 = 0 := by have := Int.cast_eq_zero.mp hc; omega
    have hQ : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hZ
    rw [hQ, mul_zero]
  -- Unreduced evaluation on the generic locus where `k * z ∉ Λ` for all `1 ≤ k ≤ 2 * m`:
  have hraw_on_gen : ∀ z : ℂ, (∀ k : ℕ, 1 ≤ k → k ≤ 2 * m → (k : ℂ) * z ∉ Λ) →
      ((ellRawDen A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z) ≠ 0 ∧
      ((ellRawNum A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z) =
        XE ω₁ q ((m : ℂ) * z) * ((ellRawDen A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z) := by
    intro z hgen
    have hz1 : z ∉ Λ := by simpa using hgen 1 le_rfl (by omega)
    have hz2 : 2 * z ∉ Λ := by simpa using hgen 2 (by omega) (by omega)
    have hzm : (m : ℂ) * z ∉ Λ := hgen m hm (by omega)
    obtain ⟨hns_z, hp_z⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz1
    obtain ⟨hns_mz, hp_mz⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hzm
    have hy_ne : YE ω₁ q z ≠ 0 := (hasDerivAt_YE hω₁ τ hA_τ hB_τ hz1 hz2).1
    have hdist : ∀ j : ℕ, 2 ≤ j → j < m →
        shortPointX (j • Point.some (XE ω₁ q z) (YE ω₁ q z) hns_z) ≠ XE ω₁ q z := by
      intro j hj2 hjlt heq
      have hzj : (j : ℂ) * z ∉ Λ := hgen j (by omega) (by omega)
      obtain ⟨hns_jz, hp_jz⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hzj
      have hmul_j : j • Point.some (XE ω₁ q z) (YE ω₁ q z) hns_z =
          Point.some (XE ω₁ q ((j : ℂ) * z)) (YE ω₁ q ((j : ℂ) * z)) hns_jz := by
        rw [← hp_z, ← ellipticParamPoint_nsmul, hp_jz]
      rw [hmul_j] at heq
      dsimp [shortPointX, LocalReduction.nativeAffineCoordinates] at heq
      rcases sub_or_add_mem_periodLattice_of_XE_eq hω₁ τ hzj hz1 heq with hsub | hadd
      · have hk : ((j - 1 : ℕ) : ℂ) * z ∈ Λ := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          convert hsub using 1; ring
        exact hgen (j - 1) (by omega) (by omega) hk
      · have hk : ((j + 1 : ℕ) : ℂ) * z ∈ Λ := by
          push_cast; convert hadd using 1; ring
        exact hgen (j + 1) (by omega) (by omega) hk
    obtain ⟨hVm_ne, _, hns_k, hk_eq⟩ :=
      shortMulPolys_eval_nsmul hns_z hm (fun _ ↦ hy_ne) hdist
    have hmap := shortMulPolys_map (algebraMap ℚ ℂ) (A : ℚ) (B : ℚ) m
    have hU_map : (shortMulPolys ((A : ℚ) : ℂ) ((B : ℚ) : ℂ) m).1 =
        (ellRawNum A B m).map (algebraMap ℚ ℂ) := by
      simpa [ellRawNum] using congrArg Prod.fst hmap
    have hV_map : (shortMulPolys ((A : ℚ) : ℂ) ((B : ℚ) : ℂ) m).2.1 =
        (ellRawDen A B m).map (algebraMap ℚ ℂ) := by
      simpa [ellRawDen] using congrArg (fun p ↦ p.2.1) hmap
    have hA_cast : ((A : ℚ) : ℂ) = (A : ℂ) := by norm_cast
    have hB_cast : ((B : ℚ) : ℂ) = (B : ℂ) := by norm_cast
    rw [hA_cast, hB_cast] at hU_map hV_map
    have hpt_eq : Point.some (XE ω₁ q ((m : ℂ) * z)) (YE ω₁ q ((m : ℂ) * z)) hns_mz =
        m • Point.some (XE ω₁ q z) (YE ω₁ q z) hns_z := by
      rw [← hp_mz, ← hp_z, ellipticParamPoint_nsmul]
    rw [hk_eq] at hpt_eq
    have hx_eq : XE ω₁ q ((m : ℂ) * z) =
        (shortMulPolys (A : ℂ) (B : ℂ) m).1.eval (XE ω₁ q z) /
          (shortMulPolys (A : ℂ) (B : ℂ) m).2.1.eval (XE ω₁ q z) :=
      (Point.some.inj hpt_eq).1
    rw [hU_map, hV_map] at hx_eq
    rw [hV_map] at hVm_ne
    exact ⟨hVm_ne, ((div_eq_iff hVm_ne).mp hx_eq.symm)⟩
  -- Pick a small punctured-neighborhood witness `z₀ ≠ 0` to prove `ellRawNum A B m ≠ 0`:
  have hm_ne0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hev_lat : ∀ k : ℕ, 1 ≤ k → ∀ᶠ z : ℂ in 𝓝[≠] 0, (k : ℂ) * z ∉ Λ := by
    intro k hk
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ht : Tendsto (fun z : ℂ ↦ (k : ℂ) * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun z : ℂ ↦ (k : ℂ) * z) := continuous_const.mul continuous_id
        simpa using (hc.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact mul_ne_zero hk_ne hz
    exact ht.eventually (eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ)
  have hev_all_lat : ∀ᶠ z : ℂ in 𝓝[≠] 0, ∀ k : ℕ, 1 ≤ k → k ≤ 2 * m → (k : ℂ) * z ∉ Λ := by
    have hfin : ∀ k ∈ Finset.Icc 1 (2 * m), ∀ᶠ z : ℂ in 𝓝[≠] 0, (k : ℂ) * z ∉ Λ :=
      fun k hk ↦ hev_lat k (Finset.mem_Icc.mp hk).1
    filter_upwards [(Filter.eventually_all_finset (Finset.Icc 1 (2 * m))).mpr hfin] with z hz k hk1 hk2
    exact hz k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
  have ht_mz_map : Tendsto (fun z : ℂ ↦ (m : ℂ) * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun z : ℂ ↦ (m : ℂ) * z) := continuous_const.mul continuous_id
      simpa using (hc.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_ne_zero hm_ne0 hz
  have ht_mz_XE : Tendsto (fun z : ℂ ↦ ((m : ℂ) * z) ^ 2 * XE ω₁ q ((m : ℂ) * z))
      (𝓝[≠] 0) (𝓝 1) :=
    (tendsto_sq_mul_XE_zero hω₁ hq1).comp ht_mz_map
  have hev_Xmz_ne0 : ∀ᶠ z : ℂ in 𝓝[≠] 0, XE ω₁ q ((m : ℂ) * z) ≠ 0 := by
    filter_upwards [ht_mz_XE.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))] with z hz h0
    rw [h0, mul_zero] at hz
    exact hz rfl
  obtain ⟨z₀, hz₀_gen, hz₀_Xne⟩ := (hev_all_lat.and hev_Xmz_ne0).exists
  have hU_ne0 : ellRawNum A B m ≠ 0 := by
    intro h0
    obtain ⟨hV0, hU0⟩ := hraw_on_gen z₀ hz₀_gen
    rw [h0, Polynomial.map_zero, eval_zero] at hU0
    exact mul_ne_zero hz₀_Xne hV0 hU0.symm
  -- Cancel the gcd factor on the generic locus:
  have hred_on_gen : ∀ z : ℂ, (∀ k : ℕ, 1 ≤ k → k ≤ 2 * m → (k : ℂ) * z ∉ Λ) →
      ΨC.eval (XE ω₁ q z) ≠ 0 ∧
      ΦC.eval (XE ω₁ q z) = XE ω₁ q ((m : ℂ) * z) * ΨC.eval (XE ω₁ q z) := by
    intro z hgen
    obtain ⟨hV_ne, hUV⟩ := hraw_on_gen z hgen
    let F_gcd := (C (ellQuotNum A B m).leadingCoeff * ellRawGcd A B m).map (algebraMap ℚ ℂ)
    have hU_fac : (ellRawNum A B m).map (algebraMap ℚ ℂ) = F_gcd * ΦC := by
      dsimp [F_gcd, ΦC]
      rw [ellRawNum_eq_factor_mul_ellDivPhi hU_ne0, Polynomial.map_mul]
    have hV_fac : (ellRawDen A B m).map (algebraMap ℚ ℂ) = F_gcd * ΨC := by
      dsimp [F_gcd, ΨC]
      rw [ellRawDen_eq_factor_mul_ellDivPsiSq hU_ne0, Polynomial.map_mul]
    rw [hV_fac, eval_mul] at hV_ne
    have hFg_ne : F_gcd.eval (XE ω₁ q z) ≠ 0 := left_ne_zero_of_mul hV_ne
    have hΨ_ne : ΨC.eval (XE ω₁ q z) ≠ 0 := right_ne_zero_of_mul hV_ne
    rw [hU_fac, hV_fac, eval_mul, eval_mul] at hUV
    refine ⟨hΨ_ne, mul_left_cancel₀ hFg_ne ?_⟩
    linear_combination hUV
  have hΨ_ne0 : ellDivPsiSq A B m ≠ 0 := by
    intro h0
    have h1 := (hred_on_gen z₀ hz₀_gen).1
    dsimp [ΨC] at h1
    rw [h0, Polynomial.map_zero, eval_zero] at h1
    exact h1 rfl
  -- Extend `ΦC(XE z) = XE(m z) * ΨC(XE z)` to all `U_m = {z | z ∉ Λ ∧ m * z ∉ Λ}` by density:
  let U_dom : Set ℂ := {z : ℂ | z ∉ Λ ∧ (m : ℂ) * z ∉ Λ}
  have hΛ_open : IsOpen Λᶜ := (isClosed_periodLattice hω₁ τ).isOpen_compl
  have hU_open : IsOpen U_dom :=
    hΛ_open.inter (hΛ_open.preimage (continuous_const.mul continuous_id))
  let S_bad : Set ℂ := ⋃ k ∈ Finset.Icc 1 (2 * m), {z : ℂ | (k : ℂ) * z ∈ Λ}
  have hS_bad_count : S_bad.Countable := by
    refine (Finset.countable_toSet _).biUnion fun k hk ↦ ?_
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    exact (countable_periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))).preimage
      (mul_right_injective₀ hk_ne)
  have hH_eq : ∀ z ∈ U_dom, ΦC.eval (XE ω₁ q z) =
      XE ω₁ q ((m : ℂ) * z) * ΨC.eval (XE ω₁ q z) := by
    let H_fn : ℂ → ℂ := fun w ↦
      ΦC.eval (XE ω₁ q w) - XE ω₁ q ((m : ℂ) * w) * ΨC.eval (XE ω₁ q w)
    have hXE_cont : ContinuousOn (XE ω₁ q) Λᶜ := (differentiableOn_XE hω₁ τ).continuousOn
    have hXE_m_cont : ContinuousOn (fun w : ℂ ↦ XE ω₁ q ((m : ℂ) * w)) U_dom :=
      hXE_cont.comp (continuous_const.mul continuous_id).continuousOn (fun _ hw ↦ hw.2)
    have hXE_u_cont : ContinuousOn (XE ω₁ q) U_dom :=
      hXE_cont.mono (fun _ hw ↦ hw.1)
    have hH_cont : ContinuousOn H_fn U_dom :=
      (ΦC.continuous.comp_continuousOn hXE_u_cont).sub
        (hXE_m_cont.mul (ΨC.continuous.comp_continuousOn hXE_u_cont))
    intro z hz
    suffices h0 : H_fn z = 0 from sub_eq_zero.mp h0
    have hH_zero_dense : ∀ w ∈ U_dom ∩ S_badᶜ, H_fn w = 0 := by
      intro w ⟨_, hws⟩
      have hgen : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * m → (k : ℂ) * w ∉ Λ := by
        intro k hk1 hk2 hmem
        apply hws
        exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hmem⟩
      exact sub_eq_zero.mpr (hred_on_gen w hgen).2
    have hcont_at : ContinuousAt H_fn z := hH_cont.continuousAt (hU_open.mem_nhds hz)
    by_contra hne0
    have hV_open : IsOpen (U_dom ∩ {w : ℂ | H_fn w ≠ 0}) := by
      rw [Metric.isOpen_iff]
      intro w ⟨hwU, hwH⟩
      have hc : ∀ᶠ y in 𝓝 w, H_fn y ≠ 0 :=
        (hH_cont.continuousAt (hU_open.mem_nhds hwU)).eventually (isOpen_ne.mem_nhds hwH)
      have hu_nhds : ∀ᶠ y in 𝓝 w, y ∈ U_dom := hU_open.mem_nhds hwU
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hu_nhds.and hc)
      exact ⟨r, hr, fun y hy ↦ hball y hy⟩
    obtain ⟨w, hw_mem, hw_compl⟩ :=
      (dense_compl_of_countable_complex hS_bad_count).inter_open_nonempty _ hV_open ⟨z, hz, hne0⟩
    exact hw_mem.2 (hH_zero_dense w ⟨hw_mem.1, hw_compl⟩)
  -- Nonvanishing of `ΨC(XE z)` on all of `U_dom` by coprimality of `(Φ_m, Ψ_{m,2})`:
  have hcopC : IsCoprime ΦC ΨC :=
    (isCoprime_ellDivPhi_ellDivPsiSq hU_ne0).map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
  have hΨ_ne_on_U : ∀ z ∈ U_dom, ΨC.eval (XE ω₁ q z) ≠ 0 := by
    intro z hz hΨ0
    have hΦ0 : ΦC.eval (XE ω₁ q z) = 0 := by rw [hH_eq z hz, hΨ0, mul_zero]
    obtain ⟨a, b, hab⟩ := hcopC
    have h1 := congrArg (Polynomial.eval (XE ω₁ q z)) hab
    rw [eval_add, eval_mul, eval_mul, eval_one, hΦ0, hΨ0, mul_zero, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  -- Exact unsquared derivative identity on all of `U_dom`:
  have hderiv_on_U : ∀ z ∈ U_dom,
      ((ΦC.derivative * ΨC - ΦC * ΨC.derivative).eval (XE ω₁ q z)) * YE ω₁ q z =
        (m : ℂ) * (ΨC.eval (XE ω₁ q z)) ^ 2 * YE ω₁ q ((m : ℂ) * z) := by
    intro z hz
    have hX_der : HasDerivAt (XE ω₁ q) (2 * YE ω₁ q z) z :=
      (hasDerivAt_ZE_and_XE hω₁ τ hz.1).2
    have hXm_der : HasDerivAt (fun w : ℂ ↦ XE ω₁ q ((m : ℂ) * w))
        (2 * YE ω₁ q ((m : ℂ) * z) * (m : ℂ)) z := by
      have h1 := (hasDerivAt_ZE_and_XE hω₁ τ hz.2).2
      have h2 : HasDerivAt (fun w : ℂ ↦ (m : ℂ) * w) (m : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (m : ℂ)
      exact h1.comp z h2
    have hΦ_der : HasDerivAt (fun w : ℂ ↦ ΦC.eval (XE ω₁ q w))
        (ΦC.derivative.eval (XE ω₁ q z) * (2 * YE ω₁ q z)) z :=
      (ΦC.hasDerivAt (XE ω₁ q z)).comp z hX_der
    have hΨ_der : HasDerivAt (fun w : ℂ ↦ ΨC.eval (XE ω₁ q w))
        (ΨC.derivative.eval (XE ω₁ q z) * (2 * YE ω₁ q z)) z :=
      (ΨC.hasDerivAt (XE ω₁ q z)).comp z hX_der
    have hΨz_ne : ΨC.eval (XE ω₁ q z) ≠ 0 := hΨ_ne_on_U z hz
    have hquot_der := hΦ_der.div hΨ_der hΨz_ne
    have hev_eq : (fun w : ℂ ↦ XE ω₁ q ((m : ℂ) * w)) =ᶠ[𝓝 z]
        (fun w : ℂ ↦ ΦC.eval (XE ω₁ q w) / ΨC.eval (XE ω₁ q w)) := by
      filter_upwards [hU_open.mem_nhds hz] with w hw
      exact ((div_eq_iff (hΨ_ne_on_U w hw)).mpr (hH_eq w hw)).symm
    have hd_eq : (ΦC.derivative.eval (XE ω₁ q z) * (2 * YE ω₁ q z) * ΨC.eval (XE ω₁ q z) -
          ΦC.eval (XE ω₁ q z) * (ΨC.derivative.eval (XE ω₁ q z) * (2 * YE ω₁ q z))) /
          (ΨC.eval (XE ω₁ q z)) ^ 2 =
        2 * YE ω₁ q ((m : ℂ) * z) * (m : ℂ) :=
      (hquot_der.congr_of_eventuallyEq hev_eq).unique hXm_der
    have hmul := (div_eq_iff (pow_ne_zero 2 hΨz_ne)).mp hd_eq
    simp only [eval_sub, eval_mul]
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    linear_combination hmul
  -- Strict degree inequality `Ψ.natDegree < Φ.natDegree` from `z² · XE(z) → 1` as `z → 0`:
  have hdeg_lt : (ellDivPsiSq A B m).natDegree < (ellDivPhi A B m).natDegree := by
    have hΦ_monic : ΦC.Monic := (monic_ellDivPhi hU_ne0).map (algebraMap ℚ ℂ)
    have hΨC_ne0 : ΨC ≠ 0 :=
      fun h0 ↦ hΨ_ne0 ((Polynomial.map_injective _ (algebraMap ℚ ℂ).injective)
        (by simpa [ΨC] using h0))
    have hdeg_Φ : ΦC.natDegree = (ellDivPhi A B m).natDegree :=
      natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective _
    have hdeg_Ψ : ΨC.natDegree = (ellDivPsiSq A B m).natDegree :=
      natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective _
    -- Compare `(XE z)⁻¹ * (ΦC(XE z) / ΨC(XE z)) = XE(m z) / XE(z) → 1 / m² ≠ 0` as `z → 0`:
    have ht_z_XE := tendsto_sq_mul_XE_zero hω₁ hq1
    have hev_XE_ne0 : ∀ᶠ z : ℂ in 𝓝[≠] 0, XE ω₁ q z ≠ 0 := by
      filter_upwards [ht_z_XE.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))] with z hz h0
      rw [h0, mul_zero] at hz; exact hz rfl
    have ht_inv_XE : Tendsto (fun z : ℂ ↦ (XE ω₁ q z)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
      have ht_z2 : Tendsto (fun z : ℂ ↦ z ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Continuous (fun z : ℂ ↦ z ^ 2) := continuous_id.pow 2
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hq_lim : Tendsto (fun z : ℂ ↦ z ^ 2 / (z ^ 2 * XE ω₁ q z)) (𝓝[≠] 0) (𝓝 (0 / 1)) :=
        ht_z2.div ht_z_XE one_ne_zero
      rw [zero_div] at hq_lim
      refine hq_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hev_XE_ne0] with z hz hXne
      have hz0 : z ≠ 0 := hz
      have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
      field_simp [hz0, hz2, hXne]
    -- For any `P : ℂ[X]`, `w ^ (-P.natDegree) * P.eval w → P.leadingCoeff` as `w⁻¹ → 0`:
    have hpoly_lead : ∀ P : ℂ[X],
        Tendsto (fun z : ℂ ↦ (XE ω₁ q z)⁻¹ ^ P.natDegree * P.eval (XE ω₁ q z))
          (𝓝[≠] 0) (𝓝 P.leadingCoeff) := by
      intro P
      have hsum_fn : ∀ᶠ z : ℂ in 𝓝[≠] 0,
          (XE ω₁ q z)⁻¹ ^ P.natDegree * P.eval (XE ω₁ q z) =
            ∑ i ∈ Finset.range (P.natDegree + 1),
              P.coeff i * ((XE ω₁ q z)⁻¹) ^ (P.natDegree - i) := by
        filter_upwards [hev_XE_ne0] with z hXne
        rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hle : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc (XE ω₁ q z)⁻¹ ^ P.natDegree * (P.coeff i * (XE ω₁ q z) ^ i)
            = P.coeff i * ((XE ω₁ q z)⁻¹ ^ (P.natDegree - i + i) * (XE ω₁ q z) ^ i) := by
                rw [Nat.sub_add_cancel hle]; ring
          _ = P.coeff i * ((XE ω₁ q z)⁻¹ ^ (P.natDegree - i) *
                ((XE ω₁ q z)⁻¹ * XE ω₁ q z) ^ i) := by
                rw [pow_add, mul_pow]; ring
          _ = P.coeff i * (XE ω₁ q z)⁻¹ ^ (P.natDegree - i) := by
                rw [inv_mul_cancel₀ hXne, one_pow, mul_one]
      have ht_sum : Tendsto
          (fun z : ℂ ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
            P.coeff i * ((XE ω₁ q z)⁻¹) ^ (P.natDegree - i))
          (𝓝[≠] 0)
          (𝓝 (∑ i ∈ Finset.range (P.natDegree + 1),
            if i = P.natDegree then P.coeff i else 0)) := by
        refine tendsto_finsetSum _ fun i hi ↦ ?_
        by_cases hieq : i = P.natDegree
        · subst hieq
          simp only [↓reduceIte, Nat.sub_self, pow_zero, mul_one]
          exact tendsto_const_nhds
        · simp only [hieq, ↓reduceIte]
          have hpos : P.natDegree - i ≠ 0 := by
            have hlt : i < P.natDegree :=
              lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hieq
            omega
          have h0 : Tendsto (fun z : ℂ ↦ ((XE ω₁ q z)⁻¹) ^ (P.natDegree - i)) (𝓝[≠] 0) (𝓝 0) := by
            simpa [zero_pow hpos] using (ht_inv_XE.pow (P.natDegree - i))
          simpa using h0.const_mul (P.coeff i)
      have hval : (∑ i ∈ Finset.range (P.natDegree + 1),
          if i = P.natDegree then P.coeff i else 0) = P.leadingCoeff := by
        rw [Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim,
          Polynomial.leadingCoeff]
      rw [hval] at ht_sum
      exact ht_sum.congr' (hsum_fn.mono fun _ h ↦ h.symm)
    have ht_Φ := hpoly_lead ΦC
    rw [hΦ_monic.leadingCoeff] at ht_Φ
    have ht_Ψ := hpoly_lead ΨC
    have hΨ_lc_ne : ΨC.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hΨC_ne0
    have ht_ratio_XE : Tendsto (fun z : ℂ ↦ XE ω₁ q ((m : ℂ) * z) / XE ω₁ q z)
        (𝓝[≠] 0) (𝓝 ((1 : ℂ) / ((m : ℂ) ^ 2))) := by
      have hq_lim : Tendsto
          (fun z : ℂ ↦ ((m : ℂ) * z) ^ 2 * XE ω₁ q ((m : ℂ) * z) /
            ((m : ℂ) ^ 2 * (z ^ 2 * XE ω₁ q z)))
          (𝓝[≠] 0) (𝓝 (1 / ((m : ℂ) ^ 2 * 1))) :=
        ht_mz_XE.div (ht_z_XE.const_mul ((m : ℂ) ^ 2))
          (by rw [mul_one]; exact pow_ne_zero 2 hm_ne0)
      rw [mul_one] at hq_lim
      refine hq_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : z ≠ 0 := hz
      have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
      have hm2 : (m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hm_ne0
      field_simp [hz0, hz2, hm2]
    -- Suppose for contradiction `ΦC.natDegree ≤ ΨC.natDegree`:
    by_contra hnot_lt
    rw [← hdeg_Ψ, ← hdeg_Φ] at hnot_lt
    have hle : ΦC.natDegree ≤ ΨC.natDegree := Nat.le_of_not_lt hnot_lt
    set d : ℕ := ΨC.natDegree - ΦC.natDegree
    have ht_rhs_pos : Tendsto
        (fun z : ℂ ↦ (XE ω₁ q ((m : ℂ) * z) / XE ω₁ q z) *
          ((XE ω₁ q z)⁻¹ ^ ΨC.natDegree * ΨC.eval (XE ω₁ q z)) /
          ((XE ω₁ q z)⁻¹ ^ ΦC.natDegree * ΦC.eval (XE ω₁ q z)))
        (𝓝[≠] 0) (𝓝 (((1 : ℂ) / ((m : ℂ) ^ 2)) * ΨC.leadingCoeff / 1)) :=
      (ht_ratio_XE.mul ht_Ψ).div ht_Φ one_ne_zero
    have ht_lhs_zero : Tendsto (fun z : ℂ ↦ (XE ω₁ q z)⁻¹ ^ (d + 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [zero_pow (Nat.succ_ne_zero d)] using (ht_inv_XE.pow (d + 1))
    have hev_congr : (fun z : ℂ ↦ (XE ω₁ q z)⁻¹ ^ (d + 1)) =ᶠ[𝓝[≠] 0]
        (fun z : ℂ ↦ (XE ω₁ q ((m : ℂ) * z) / XE ω₁ q z) *
          ((XE ω₁ q z)⁻¹ ^ ΨC.natDegree * ΨC.eval (XE ω₁ q z)) /
          ((XE ω₁ q z)⁻¹ ^ ΦC.natDegree * ΦC.eval (XE ω₁ q z))) := by
      filter_upwards [hev_all_lat, hev_XE_ne0, hev_Xmz_ne0] with z hgen hXne hXm_ne
      have hzU : z ∈ U_dom := ⟨by simpa using hgen 1 le_rfl (by omega), hgen m hm (by omega)⟩
      have hΨz := hΨ_ne_on_U z hzU
      have hΦz_eq := hH_eq z hzU
      have hdeg_sum : ΨC.natDegree = d + ΦC.natDegree := (Nat.sub_add_cancel hle).symm
      rw [hdeg_sum, hΦz_eq, pow_succ, pow_add]
      field_simp [hXne, hXm_ne, hΨz]
    have hlim_eq := tendsto_nhds_unique (ht_lhs_zero.congr' hev_congr) ht_rhs_pos
    rw [div_one] at hlim_eq
    exact mul_ne_zero (div_ne_zero one_ne_zero (pow_ne_zero 2 hm_ne0)) hΨ_lc_ne hlim_eq.symm
  exact ⟨hU_ne0, hΨ_ne0, hdeg_lt, fun z hz1 hzm ↦
    ⟨hΨ_ne_on_U z ⟨hz1, hzm⟩, hH_eq z ⟨hz1, hzm⟩, hderiv_on_U z ⟨hz1, hzm⟩⟩⟩

/-- Exact polynomial Wronskian-cubic identity in `ℚ[X]` for `(ellDivPhi A B m, ellDivPsiSq A B m)`:
`((Φ_m' Ψ_{m,2} - Φ_m Ψ_{m,2}')² (X³ + A X + B)) = m² Ψ_{m,2} (Φ_m³ + A Φ_m Ψ_{m,2}² + B Ψ_{m,2}³)`. -/
theorem ellDivPhi_wronskian_sq_cubic_eq {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {m : ℕ} (hm : 1 ≤ m) :
    let Φ := ellDivPhi A B m
    let Ψ := ellDivPsiSq A B m
    (Φ.derivative * Ψ - Φ * Ψ.derivative) ^ 2 * (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) =
      C ((m : ℚ) ^ 2) * Ψ *
        (Φ ^ 3 + C (A : ℚ) * Φ * Ψ ^ 2 + C (B : ℚ) * Ψ ^ 3) := by
  dsimp only
  let Φ := ellDivPhi A B m
  let Ψ := ellDivPsiSq A B m
  let P_diff : ℚ[X] :=
    (Φ.derivative * Ψ - Φ * Ψ.derivative) ^ 2 * (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) -
      C ((m : ℚ) ^ 2) * Ψ *
        (Φ ^ 3 + C (A : ℚ) * Φ * Ψ ^ 2 + C (B : ℚ) * Ψ ^ 3)
  suffices h0 : P_diff = 0 from sub_eq_zero.mp h0
  apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [Polynomial.map_zero]
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  obtain ⟨_, _, _, han⟩ := ellDivPhi_and_PsiSq_analytic_props hω₁ τ hA_τ hB_τ hm
  refine Polynomial.eq_zero_of_infinite_isRoot (p := P_diff.map (algebraMap ℚ ℂ)) ?_
  -- Show `{x : ℂ | (P_diff.map _).IsRoot x}` contains `{XE ω₁ q z | z ∉ Λ ∧ m * z ∉ Λ}`, which is infinite:
  have hsub : {x : ℂ | ∃ z : ℂ, z ∉ Λ ∧ (m : ℂ) * z ∉ Λ ∧ XE ω₁ q z = x} ⊆
      {x : ℂ | (P_diff.map (algebraMap ℚ ℂ)).IsRoot x} := by
    rintro _ ⟨z, hz1, hzm, rfl⟩
    obtain ⟨hΨ_ne, hΦ_eq, hder_eq⟩ := han z hz1 hzm
    let ΦC := Φ.map (algebraMap ℚ ℂ)
    let ΨC := Ψ.map (algebraMap ℚ ℂ)
    have hY_sq := YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hz1
    have hYm_sq := YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hzm
    have hder_sq := congrArg (fun u : ℂ ↦ u ^ 2) hder_eq
    have h1 : (((ΦC.derivative * ΨC - ΦC * ΨC.derivative).eval (XE ω₁ q z)) ^ 2) *
        (YE ω₁ q z ^ 2) =
        (m : ℂ) ^ 2 * ΨC.eval (XE ω₁ q z) *
          (ΨC.eval (XE ω₁ q z) ^ 3 * (YE ω₁ q ((m : ℂ) * z) ^ 2)) := by
      dsimp only [ΦC, ΨC, q] at hder_sq ⊢
      linear_combination hder_sq
    have hcubic_m : ΨC.eval (XE ω₁ q z) ^ 3 * (YE ω₁ q ((m : ℂ) * z) ^ 2) =
        ΦC.eval (XE ω₁ q z) ^ 3 + (A : ℂ) * ΦC.eval (XE ω₁ q z) * ΨC.eval (XE ω₁ q z) ^ 2 +
          (B : ℂ) * ΨC.eval (XE ω₁ q z) ^ 3 := by
      dsimp only [q] at hYm_sq ⊢
      rw [hYm_sq]
      calc ΨC.eval (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z) ^ 3 *
            (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) ((m : ℂ) * z) ^ 3 +
              (A : ℂ) * XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) ((m : ℂ) * z) + (B : ℂ))
          = (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) ((m : ℂ) * z) *
              ΨC.eval (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z)) ^ 3 +
            (A : ℂ) * (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) ((m : ℂ) * z) *
              ΨC.eval (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z)) *
              ΨC.eval (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z) ^ 2 +
            (B : ℂ) * ΨC.eval (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z) ^ 3 := by ring
        _ = _ := by
          dsimp only [ΦC, ΨC, q] at hΦ_eq ⊢
          rw [← hΦ_eq]
    rw [hY_sq, hcubic_m] at h1
    change (P_diff.map (algebraMap ℚ ℂ)).IsRoot (XE ω₁ q z)
    rw [Polynomial.IsRoot.def]
    dsimp only [P_diff]
    have hΦ_der_map : Φ.derivative.map (algebraMap ℚ ℂ) = ΦC.derivative :=
      (Polynomial.derivative_map Φ (algebraMap ℚ ℂ)).symm
    have hΨ_der_map : Ψ.derivative.map (algebraMap ℚ ℂ) = ΨC.derivative :=
      (Polynomial.derivative_map Ψ (algebraMap ℚ ℂ)).symm
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, hΦ_der_map, hΨ_der_map,
      eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X]
    have hA_c : algebraMap ℚ ℂ (A : ℚ) = (A : ℂ) := by norm_cast
    have hB_c : algebraMap ℚ ℂ (B : ℚ) = (B : ℂ) := by norm_cast
    have hm_c : algebraMap ℚ ℂ ((m : ℚ) ^ 2) = (m : ℂ) ^ 2 := by push_cast; rfl
    rw [hA_c, hB_c, hm_c]
    simp only [eval_sub, eval_mul] at h1
    dsimp only [ΦC, ΨC, q] at h1 ⊢
    linear_combination h1
  refine Set.Infinite.mono hsub ?_
  -- If `{XE z | z ∉ Λ ∧ m * z ∉ Λ}` were finite, `‖XE z‖` would be bounded near `0`, contradicting `z² XE z → 1`:
  intro hfin
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  set M_bnd : ℝ := (∑ x ∈ hfin.toFinset, ‖x‖) + 1
  have hM_pos : 0 < M_bnd := by
    have : 0 ≤ ∑ x ∈ hfin.toFinset, ‖x‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hm_ne0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht_mz : Tendsto (fun z : ℂ ↦ (m : ℂ) * z) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
        have hc : Continuous (fun z : ℂ ↦ (m : ℂ) * z) := continuous_const.mul continuous_id
        simpa using (hc.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with z hz; exact mul_ne_zero hm_ne0 hz⟩
  have hev1 := eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ
  have hev2 := ht_mz.eventually (eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ)
  have ht_norm : Tendsto (fun z : ℂ ↦ ‖z ^ 2 * XE ω₁ q z‖) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (tendsto_sq_mul_XE_zero hω₁ hq1).norm
  have hev_gt : ∀ᶠ z : ℂ in 𝓝[≠] 0, (1 / 2 : ℝ) < ‖z ^ 2 * XE ω₁ q z‖ :=
    ht_norm.eventually (Ioi_mem_nhds (by norm_num))
  have hev_small : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ ^ 2 * M_bnd < 1 / 2 := by
    have ht0 : Tendsto (fun z : ℂ ↦ ‖z‖ ^ 2 * M_bnd) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2 * M_bnd) :=
        (continuous_norm.pow 2).mul continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ht0.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨z, ⟨⟨hz1, hzm⟩, hgt⟩, hlt⟩ := ((hev1.and hev2).and hev_gt |>.and hev_small).exists
  have hmem : XE ω₁ q z ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ⟨z, hz1, hzm, rfl⟩
  have hle_M : ‖XE ω₁ q z‖ ≤ M_bnd :=
    (Finset.single_le_sum (fun x _ ↦ norm_nonneg x) hmem).trans (by linarith)
  rw [norm_mul, norm_pow] at hgt
  have hprod_le : ‖z‖ ^ 2 * ‖XE ω₁ q z‖ ≤ ‖z‖ ^ 2 * M_bnd :=
    mul_le_mul_of_nonneg_left hle_M (sq_nonneg _)
  linarith

/-- Defining polynomial `P_m(T) = Φ_m(T) - X · Ψ_{m,2}(T)` over `puncturedEllipticCover k A B x_S`. -/
def ellDivPoly (k : Type) [Field k] [CharZero k] (A B : ℤ) (x_S : ℚ) (m : ℕ) :
    (puncturedEllipticCover k A B x_S)[X] :=
  (ellDivPhi A B m).map (ratToEllCover k A B x_S) -
    C (ellCoordX k A B x_S) *
      (ellDivPsiSq A B m).map (ratToEllCover k A B x_S)

theorem monic_ellDivPoly (k : Type) [Field k] [CharZero k] {A B : ℤ} (x_S : ℚ) {m : ℕ}
    (hU : ellRawNum A B m ≠ 0)
    (hdeg : (ellDivPsiSq A B m).natDegree < (ellDivPhi A B m).natDegree) :
    (ellDivPoly k A B x_S m).Monic := by
  by_cases hnt : Nontrivial (puncturedEllipticCover k A B x_S)
  · have := hnt
    unfold ellDivPoly
    have hΦ_orig : (ellDivPhi A B m).Monic := monic_ellDivPhi hU
    have hΦ_mon : ((ellDivPhi A B m).map (ratToEllCover k A B x_S)).Monic :=
      hΦ_orig.map _
    refine hΦ_mon.sub_of_left ?_
    calc (C (ellCoordX k A B x_S) *
            (ellDivPsiSq A B m).map (ratToEllCover k A B x_S)).degree
        ≤ (C (ellCoordX k A B x_S)).degree +
            ((ellDivPsiSq A B m).map (ratToEllCover k A B x_S)).degree :=
            degree_mul_le _ _
      _ ≤ 0 + ((ellDivPsiSq A B m).natDegree : WithBot ℕ) :=
            add_le_add degree_C_le ((degree_map_le).trans degree_le_natDegree)
      _ = ((ellDivPsiSq A B m).natDegree : WithBot ℕ) := zero_add _
      _ < ((ellDivPhi A B m).natDegree : WithBot ℕ) := WithBot.coe_lt_coe.mpr hdeg
      _ = ((ellDivPhi A B m).map (ratToEllCover k A B x_S)).degree := by
            rw [Polynomial.degree_eq_natDegree hΦ_mon.ne_zero,
              Polynomial.Monic.natDegree_map hΦ_orig]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact @Subsingleton.elim _ hnt _ _

theorem isUnit_mk_ellDivPsiSq (k : Type) [Field k] [CharZero k] {A B : ℤ} (x_S : ℚ) {m : ℕ}
    (hU : ellRawNum A B m ≠ 0) :
    IsUnit (AdjoinRoot.mk (ellDivPoly k A B x_S m)
      ((ellDivPsiSq A B m).map (ratToEllCover k A B x_S))) := by
  let A_S := puncturedEllipticCover k A B x_S
  let P_m := ellDivPoly k A B x_S m
  let ΦA := (ellDivPhi A B m).map (ratToEllCover k A B x_S)
  let ΨA := (ellDivPsiSq A B m).map (ratToEllCover k A B x_S)
  obtain ⟨a, b, hab⟩ := (isCoprime_ellDivPhi_ellDivPsiSq hU).map
    (Polynomial.mapRingHom (ratToEllCover k A B x_S))
  change a * ΦA + b * ΨA = 1 at hab
  have hmk_Φ : AdjoinRoot.mk P_m ΦA =
      AdjoinRoot.of P_m (ellCoordX k A B x_S) * AdjoinRoot.mk P_m ΨA := by
    have h0 : AdjoinRoot.mk P_m (ΦA - C (ellCoordX k A B x_S) * ΨA) = 0 :=
      AdjoinRoot.mk_self
    rw [map_sub, map_mul, AdjoinRoot.mk_C] at h0
    exact sub_eq_zero.mp h0
  have h1 := congrArg (AdjoinRoot.mk P_m) hab
  rw [map_add, map_mul, map_mul, map_one, hmk_Φ] at h1
  exact isUnit_iff_exists_inv.mpr
    ⟨AdjoinRoot.mk P_m a * AdjoinRoot.of P_m (ellCoordX k A B x_S) + AdjoinRoot.mk P_m b,
      by linear_combination h1⟩

theorem isUnit_mk_derivative_ellDivPoly (k : Type) [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] (x_S : ℚ)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {m : ℕ} (hm : 1 ≤ m) :
    IsUnit (AdjoinRoot.mk (ellDivPoly k A B x_S m) (ellDivPoly k A B x_S m).derivative) := by
  let A_S := puncturedEllipticCover k A B x_S
  let P_m := ellDivPoly k A B x_S m
  obtain ⟨hU, _, _, _⟩ := ellDivPhi_and_PsiSq_analytic_props hω₁ τ hA_τ hB_τ hm
  have hwron := ellDivPhi_wronskian_sq_cubic_eq hω₁ τ hA_τ hB_τ hm
  let φQ := ratToEllCover k A B x_S
  let ΦA := (ellDivPhi A B m).map φQ
  let ΨA := (ellDivPsiSq A B m).map φQ
  have hmk_Φ : AdjoinRoot.mk P_m ΦA =
      AdjoinRoot.of P_m (ellCoordX k A B x_S) * AdjoinRoot.mk P_m ΨA := by
    have h0 : AdjoinRoot.mk P_m (ΦA - C (ellCoordX k A B x_S) * ΨA) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_mul, AdjoinRoot.mk_C] at h0
    exact sub_eq_zero.mp h0
  have hder_P : P_m.derivative = ΦA.derivative - C (ellCoordX k A B x_S) * ΨA.derivative := by
    dsimp [P_m, ellDivPoly, ΦA, ΨA]
    rw [derivative_sub, derivative_C_mul]
  have hmk_wron : AdjoinRoot.mk P_m ((ellDivPhi A B m).derivative * ellDivPsiSq A B m -
        ellDivPhi A B m * (ellDivPsiSq A B m).derivative |>.map φQ) =
      AdjoinRoot.mk P_m P_m.derivative * AdjoinRoot.mk P_m ΨA := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      ← Polynomial.derivative_map, ← Polynomial.derivative_map,
      map_sub, map_mul, map_mul]
    change AdjoinRoot.mk P_m ΦA.derivative * AdjoinRoot.mk P_m ΨA -
        AdjoinRoot.mk P_m ΦA * AdjoinRoot.mk P_m ΨA.derivative = _
    rw [hder_P, map_sub, map_mul, AdjoinRoot.mk_C, hmk_Φ]
    ring
  have hw_map := congrArg (fun p : ℚ[X] ↦ AdjoinRoot.mk P_m (p.map φQ)) hwron
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X] at hw_map
  rw [map_mul, map_pow, hmk_wron] at hw_map
  simp only [map_mul, map_pow, map_add, AdjoinRoot.mk_C] at hw_map
  have hφm_sq : (AdjoinRoot.of P_m (φQ (m : ℚ))) ^ 2 = AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) := by
    rw [← map_pow, ← map_pow]
  change (AdjoinRoot.mk P_m P_m.derivative * AdjoinRoot.mk P_m ΨA) ^ 2 *
      ((AdjoinRoot.mk P_m X) ^ 3 +
        AdjoinRoot.of P_m (φQ (A : ℚ)) * AdjoinRoot.mk P_m X +
        AdjoinRoot.of P_m (φQ (B : ℚ))) =
      (AdjoinRoot.of P_m (φQ (m : ℚ))) ^ 2 * AdjoinRoot.mk P_m ΨA *
        ((AdjoinRoot.mk P_m ΦA) ^ 3 +
          AdjoinRoot.of P_m (φQ (A : ℚ)) * AdjoinRoot.mk P_m ΦA * (AdjoinRoot.mk P_m ΨA) ^ 2 +
          AdjoinRoot.of P_m (φQ (B : ℚ)) * (AdjoinRoot.mk P_m ΨA) ^ 3) at hw_map
  rw [hφm_sq, hmk_Φ] at hw_map
  have hcubic_Y : (ellCoordX k A B x_S) ^ 3 + φQ (A : ℚ) * ellCoordX k A B x_S + φQ (B : ℚ) =
      (ellCoordY k A B x_S) ^ 2 := by
    simpa [φQ, ratToEllCover] using (ellCoordY_sq k A B x_S).symm
  have hrhs_eq : AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) * AdjoinRoot.mk P_m ΨA *
        ((AdjoinRoot.of P_m (ellCoordX k A B x_S) * AdjoinRoot.mk P_m ΨA) ^ 3 +
          AdjoinRoot.of P_m (φQ (A : ℚ)) *
            (AdjoinRoot.of P_m (ellCoordX k A B x_S) * AdjoinRoot.mk P_m ΨA) *
            (AdjoinRoot.mk P_m ΨA) ^ 2 +
          AdjoinRoot.of P_m (φQ (B : ℚ)) * (AdjoinRoot.mk P_m ΨA) ^ 3) =
      AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) * (AdjoinRoot.mk P_m ΨA) ^ 4 *
        AdjoinRoot.of P_m ((ellCoordY k A B x_S) ^ 2) := by
    have h1 := congrArg (AdjoinRoot.of P_m) hcubic_Y.symm
    rw [map_pow, map_add, map_add, map_pow, map_mul] at h1
    calc AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) * AdjoinRoot.mk P_m ΨA *
          ((AdjoinRoot.of P_m (ellCoordX k A B x_S) * AdjoinRoot.mk P_m ΨA) ^ 3 +
            AdjoinRoot.of P_m (φQ (A : ℚ)) *
              (AdjoinRoot.of P_m (ellCoordX k A B x_S) * AdjoinRoot.mk P_m ΨA) *
              (AdjoinRoot.mk P_m ΨA) ^ 2 +
            AdjoinRoot.of P_m (φQ (B : ℚ)) * (AdjoinRoot.mk P_m ΨA) ^ 3)
        = AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) * (AdjoinRoot.mk P_m ΨA) ^ 4 *
            ((AdjoinRoot.of P_m (ellCoordX k A B x_S)) ^ 3 +
              AdjoinRoot.of P_m (φQ (A : ℚ)) * AdjoinRoot.of P_m (ellCoordX k A B x_S) +
              AdjoinRoot.of P_m (φQ (B : ℚ))) := by ring
      _ = AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2)) * (AdjoinRoot.mk P_m ΨA) ^ 4 *
            AdjoinRoot.of P_m ((ellCoordY k A B x_S) ^ 2) := by
            rw [← h1, ← map_pow (AdjoinRoot.of P_m) (ellCoordY k A B x_S) 2]
  rw [hrhs_eq] at hw_map
  -- Every factor on the RHS of `hw_map` is a unit in `AdjoinRoot P_m`:
  have hu_m : IsUnit (AdjoinRoot.of P_m (φQ ((m : ℚ) ^ 2))) := by
    have hmQ : ((m : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    exact (IsUnit.mk0 _ hmQ).map ((AdjoinRoot.of P_m).comp φQ)
  have hu_Ψ : IsUnit ((AdjoinRoot.mk P_m ΨA) ^ 4) :=
    (isUnit_mk_ellDivPsiSq k x_S hU).pow 4
  have hu_Y : IsUnit (AdjoinRoot.of P_m ((ellCoordY k A B x_S) ^ 2)) := by
    have hY_unit : IsUnit (ellCoordY k A B x_S) :=
      isUnit_iff_exists_inv.mpr ⟨2 * ellInvTwoY k A B x_S, by
        linear_combination two_mul_ellCoordY_mul_ellInvTwoY k A B x_S⟩
    exact (hY_unit.pow 2).map (AdjoinRoot.of P_m)
  have hu_rhs : IsUnit ((AdjoinRoot.mk P_m P_m.derivative * AdjoinRoot.mk P_m ΨA) ^ 2 *
      ((AdjoinRoot.mk P_m X) ^ 3 +
        AdjoinRoot.of P_m (φQ (A : ℚ)) * AdjoinRoot.mk P_m X +
        AdjoinRoot.of P_m (φQ (B : ℚ)))) := by
    rw [hw_map]
    exact (hu_m.mul hu_Ψ).mul hu_Y
  have hu_sq : IsUnit ((AdjoinRoot.mk P_m P_m.derivative * AdjoinRoot.mk P_m ΨA) ^ 2) :=
    isUnit_of_mul_isUnit_left hu_rhs
  have hu_prod : IsUnit (AdjoinRoot.mk P_m P_m.derivative * AdjoinRoot.mk P_m ΨA) := by
    rw [sq] at hu_sq
    exact isUnit_of_mul_isUnit_left hu_sq
  exact isUnit_of_mul_isUnit_left hu_prod

theorem separable_of_isUnit_adjoinRoot_mk_derivative {R : Type*} [CommRing R] {f : R[X]}
    (hu : IsUnit (AdjoinRoot.mk f f.derivative)) :
    f.Separable := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective v
  have h0 : AdjoinRoot.mk f (f.derivative * b - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hv, sub_self]
  obtain ⟨a, ha⟩ := (AdjoinRoot.mk_eq_zero.mp h0)
  refine ⟨-a, b, ?_⟩
  linear_combination ha

/-- Finite étale `[m]`-division cover `AdjoinRoot P_m` over `puncturedEllipticCover k A B x_S`. -/
abbrev ellDivFinEt (k : Type) [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] (x_S : ℚ)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {m : ℕ} (hm : 1 ≤ m) :
    FinEt k (puncturedEllipticCover k A B x_S) :=
  let P_m := ellDivPoly k A B x_S m
  have hprops := ellDivPhi_and_PsiSq_analytic_props hω₁ τ hA_τ hB_τ hm
  have hmon : P_m.Monic := monic_ellDivPoly k x_S hprops.1 hprops.2.2.1
  have hsep : P_m.Separable :=
    separable_of_isUnit_adjoinRoot_mk_derivative
      (isUnit_mk_derivative_ellDivPoly k x_S hω₁ τ hA_τ hB_τ hm)
  letI : Algebra.Etale (puncturedEllipticCover k A B x_S) (AdjoinRoot P_m) :=
    EtRoot.etale_adjoinRoot P_m hmon hsep
  letI : Module.Finite (puncturedEllipticCover k A B x_S) (AdjoinRoot P_m) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' hmon).basis
  { carrier := AdjoinRoot P_m }

/-- Algebraic `[m]`-division `Y₁`-coordinate `m · Y · Ψ_{m,2}(X₁) · (P_m'(X₁))⁻¹` in
`ellDivFinEt`, which evaluates to `+YE(z₁)` at every `[m]`-division parameter `z₁`. -/
def ellDivYAlg (k : Type) [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] (x_S : ℚ)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {m : ℕ} (hm : 1 ≤ m) :
    AdjoinRoot (ellDivPoly k A B x_S m) :=
  let P_m := ellDivPoly k A B x_S m
  let hu := isUnit_mk_derivative_ellDivPoly k x_S hω₁ τ hA_τ hB_τ hm
  AdjoinRoot.of P_m ((m : puncturedEllipticCover k A B x_S) * ellCoordY k A B x_S) *
    AdjoinRoot.mk P_m
      ((ellDivPsiSq A B m).map (ratToEllCover k A B x_S)) *
    ((hu.unit⁻¹ : (AdjoinRoot P_m)ˣ) : AdjoinRoot P_m)

theorem ellDivPoly_eval₂_eq_zero {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    {m : ℕ} (hm : 1 ≤ m)
    (u : EllUniformDomain ω₁ τ z_S)
    {z₁ : ℂ} (hz₁ : (m : ℂ) * z₁ - u.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    Polynomial.eval₂ (ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom
      (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁) (ellDivPoly k A B x_S m) = 0 := by
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  let φu := ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u
  have hu_not_Λ : u.1 ∉ Λ := (mem_ellUniformDomain_iff.mp u.2).1
  have hmz₁_not_Λ : (m : ℂ) * z₁ ∉ Λ := fun hmem ↦
    hu_not_Λ (by
      have heq : u.1 = (m : ℂ) * z₁ - ((m : ℂ) * z₁ - u.1) := by ring
      rw [heq]; exact sub_mem_periodLattice hmem hz₁)
  have hz₁_not_Λ : z₁ ∉ Λ := by
    rintro ⟨a, b, hab⟩
    exact hmz₁_not_Λ ⟨(m : ℤ) * a, (m : ℤ) * b, by rw [hab]; push_cast; ring⟩
  have hXE_m : XE ω₁ q ((m : ℂ) * z₁) = XE ω₁ q u.1 := by
    have heq : (m : ℂ) * z₁ = u.1 + ((m : ℂ) * z₁ - u.1) := by ring
    conv_lhs => rw [heq]; exact XE_add_period hω₁ τ u.1 hz₁
  obtain ⟨_, _, _, han⟩ := ellDivPhi_and_PsiSq_analytic_props hω₁ τ hA_τ hB_τ hm
  obtain ⟨_, hΦ_eq, _⟩ := han z₁ hz₁_not_Λ hmz₁_not_Λ
  unfold ellDivPoly
  rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, eval₂_map]
  have hcomm : φu.toRingHom.comp (ratToEllCover k A B x_S) = algebraMap ℚ ℂ :=
    Subsingleton.elim _ _
  have hX_eval : φu.toRingHom (ellCoordX k A B x_S) = XE ω₁ q u.1 :=
    ellCoverMap_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S u
  rw [hcomm, ← Polynomial.eval_map, ← Polynomial.eval_map, hX_eval, ← hXE_m]
  exact sub_eq_zero.mpr hΦ_eq

/-- Analytic fiber point `v(u, z₁) ∈ (ellDivFinEt ...).Fiber (φ u)` associated to any parameter
`z₁ : ℂ` satisfying `(m : ℂ) * z₁ - u.1 ∈ Λ`. -/
def ellDivFiberPt {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    {m : ℕ} (hm : 1 ≤ m)
    (u : EllUniformDomain ω₁ τ z_S)
    {z₁ : ℂ} (hz₁ : (m : ℂ) * z₁ - u.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    (ellDivFinEt k x_S hω₁ τ hA_τ hB_τ hm).Fiber
      (ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u) where
  toRingHom := AdjoinRoot.lift (ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom
    (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁)
    (ellDivPoly_eval₂_eq_zero ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁)
  commutes' _ := AdjoinRoot.lift_of (ellDivPoly_eval₂_eq_zero ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁)

theorem ellDivFiberPt_root {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    {m : ℕ} (hm : 1 ≤ m)
    (u : EllUniformDomain ω₁ τ z_S)
    {z₁ : ℂ} (hz₁ : (m : ℂ) * z₁ - u.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁
      (AdjoinRoot.root (ellDivPoly k A B x_S m)) =
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁ :=
  AdjoinRoot.lift_root (ellDivPoly_eval₂_eq_zero ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁)

theorem ellDivFiberPt_yAlg {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    {m : ℕ} (hm : 1 ≤ m)
    (u : EllUniformDomain ω₁ τ z_S)
    {z₁ : ℂ} (hz₁ : (m : ℂ) * z₁ - u.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁
      (ellDivYAlg k x_S hω₁ τ hA_τ hB_τ hm) =
      YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁ := by
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  let v := ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁
  let P_m := ellDivPoly k A B x_S m
  let hu := isUnit_mk_derivative_ellDivPoly k x_S hω₁ τ hA_τ hB_τ hm
  have hu_not_Λ : u.1 ∉ Λ := (mem_ellUniformDomain_iff.mp u.2).1
  have hmz₁_not_Λ : (m : ℂ) * z₁ ∉ Λ := fun hmem ↦
    hu_not_Λ (by
      have heq : u.1 = (m : ℂ) * z₁ - ((m : ℂ) * z₁ - u.1) := by ring
      rw [heq]; exact sub_mem_periodLattice hmem hz₁)
  have hz₁_not_Λ : z₁ ∉ Λ := by
    rintro ⟨a, b, hab⟩
    exact hmz₁_not_Λ ⟨(m : ℤ) * a, (m : ℤ) * b, by rw [hab]; push_cast; ring⟩
  have hXE_m : XE ω₁ q ((m : ℂ) * z₁) = XE ω₁ q u.1 := by
    have heq : (m : ℂ) * z₁ = u.1 + ((m : ℂ) * z₁ - u.1) := by ring
    conv_lhs => rw [heq]; exact XE_add_period hω₁ τ u.1 hz₁
  have hYE_m : YE ω₁ q ((m : ℂ) * z₁) = YE ω₁ q u.1 := by
    have heq : (m : ℂ) * z₁ = u.1 + ((m : ℂ) * z₁ - u.1) := by ring
    conv_lhs => rw [heq]; exact YE_add_period hω₁ τ u.1 hz₁
  obtain ⟨_, _, _, han⟩ := ellDivPhi_and_PsiSq_analytic_props hω₁ τ hA_τ hB_τ hm
  obtain ⟨hΨ_ne, hΦ_eq, hder_eq⟩ := han z₁ hz₁_not_Λ hmz₁_not_Λ
  have hv_mk : ∀ Q : (puncturedEllipticCover k A B x_S)[X],
      v.toRingHom (AdjoinRoot.mk P_m Q) =
        Polynomial.eval₂ (ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom
          (XE ω₁ q z₁) Q := fun Q ↦
    AdjoinRoot.lift_mk (ellDivPoly_eval₂_eq_zero ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁) Q
  have hcomm : (ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom.comp
      (ratToEllCover k A B x_S) = algebraMap ℚ ℂ :=
    Subsingleton.elim _ _
  have hv_Ψ : v.toRingHom (AdjoinRoot.mk P_m
      ((ellDivPsiSq A B m).map (ratToEllCover k A B x_S))) =
      ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁) := by
    rw [hv_mk, eval₂_map, hcomm, Polynomial.eval_map]
  have hv_der : v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) =
      ((ellDivPhi A B m).map (algebraMap ℚ ℂ)).derivative.eval (XE ω₁ q z₁) -
        XE ω₁ q u.1 *
          ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).derivative.eval (XE ω₁ q z₁) := by
    rw [hv_mk]
    dsimp [P_m, ellDivPoly]
    have hX_eval : (ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom (ellCoordX k A B x_S) =
        XE ω₁ q u.1 := ellCoverMap_coordX ι hω₁ τ hA_τ hB_τ hz_S hx_S u
    rw [derivative_sub, derivative_C_mul, Polynomial.derivative_map, Polynomial.derivative_map,
      eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, eval₂_map, hcomm,
      ← Polynomial.eval_map, ← Polynomial.eval_map,
      Polynomial.derivative_map, Polynomial.derivative_map, hX_eval]
  have hv_der_inv : v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) *
      v.toRingHom (((hu.unit⁻¹ : (AdjoinRoot P_m)ˣ) : AdjoinRoot P_m)) = 1 := by
    rw [← map_mul v.toRingHom]
    change v.toRingHom ((hu.unit : AdjoinRoot P_m) * ((hu.unit⁻¹ : (AdjoinRoot P_m)ˣ) : AdjoinRoot P_m)) = 1
    rw [Units.mul_inv, map_one v.toRingHom]
  have hv_der_ne : v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) ≠ 0 :=
    left_ne_zero_of_mul_eq_one hv_der_inv
  apply mul_left_cancel₀ (mul_ne_zero hv_der_ne hΨ_ne)
  change v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) *
      ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁) *
      v.toRingHom (ellDivYAlg k x_S hω₁ τ hA_τ hB_τ hm) = _
  calc v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) *
        ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁) *
        v.toRingHom (ellDivYAlg k x_S hω₁ τ hA_τ hB_τ hm)
      = (v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) *
          v.toRingHom (((hu.unit⁻¹ : (AdjoinRoot P_m)ˣ) : AdjoinRoot P_m))) *
        v.toRingHom (AdjoinRoot.of P_m ((m : puncturedEllipticCover k A B x_S) * ellCoordY k A B x_S)) *
        v.toRingHom (AdjoinRoot.mk P_m
          ((ellDivPsiSq A B m).map (ratToEllCover k A B x_S))) *
        ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁) := by
          unfold ellDivYAlg
          rw [map_mul v.toRingHom, map_mul v.toRingHom]
          ring
    _ = (m : ℂ) * YE ω₁ q u.1 *
          (((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁)) ^ 2 := by
          rw [hv_der_inv, one_mul, hv_Ψ]
          have hof : v.toRingHom (AdjoinRoot.of P_m
              ((m : puncturedEllipticCover k A B x_S) * ellCoordY k A B x_S)) =
              (m : ℂ) * YE ω₁ q u.1 := by
            have hc := v.commutes' ((m : puncturedEllipticCover k A B x_S) * ellCoordY k A B x_S)
            change v.toRingHom (AdjoinRoot.of P_m _) =
              (ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom _ at hc
            have hY_eval : (ellCoverMap ι hω₁ τ hA_τ hB_τ hz_S hx_S u).toRingHom
                (ellCoordY k A B x_S) = YE ω₁ q u.1 :=
              ellCoverMap_coordY ι hω₁ τ hA_τ hB_τ hz_S hx_S u
            rw [hc, map_mul, map_natCast, hY_eval]
          rw [hof]; ring
    _ = v.toRingHom (AdjoinRoot.mk P_m P_m.derivative) *
          ((ellDivPsiSq A B m).map (algebraMap ℚ ℂ)).eval (XE ω₁ q z₁) *
          YE ω₁ q z₁ := by
          rw [← hYE_m, hv_der]
          simp only [eval_sub, eval_mul] at hder_eq
          rw [hΦ_eq, hXE_m] at hder_eq
          linear_combination -hder_eq

theorem ellDivPoint_ext {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : ℚ}
    {ι : k →+* ℂ} {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {m : ℕ} {hm : 1 ≤ m}
    {w₁ w₂ : Sol ι (ellDivFinEt k x_S hω₁ τ hA_τ hB_τ hm)}
    (hbase : (ellDivFinEt k x_S hω₁ τ hA_τ hB_τ hm).proj ι w₁ =
      (ellDivFinEt k x_S hω₁ τ hA_τ hB_τ hm).proj ι w₂)
    (hroot : w₁ (AdjoinRoot.root (ellDivPoly k A B x_S m)) =
      w₂ (AdjoinRoot.root (ellDivPoly k A B x_S m))) :
    w₁ = w₂ := by
  let P_m := ellDivPoly k A B x_S m
  refine Sol.ext fun b ↦ ?_
  induction b using AdjoinRoot.induction_on with
  | ih Q =>
    induction Q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      change w₁.toRingHom (AdjoinRoot.mk P_m (p₁ + p₂)) =
        w₂.toRingHom (AdjoinRoot.mk P_m (p₁ + p₂))
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) ih₁ ih₂
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      change w₁.toRingHom (AdjoinRoot.of P_m a * (AdjoinRoot.root P_m) ^ n) =
        w₂.toRingHom (AdjoinRoot.of P_m a * (AdjoinRoot.root P_m) ^ n)
      rw [map_mul, map_mul, map_pow, map_pow]
      have ha : w₁.toRingHom (AdjoinRoot.of P_m a) = w₂.toRingHom (AdjoinRoot.of P_m a) :=
        DFunLike.congr_fun hbase a
      have hr : w₁.toRingHom (AdjoinRoot.root P_m) = w₂.toRingHom (AdjoinRoot.root P_m) :=
        hroot
      rw [ha, hr]

/-- **Lattice-Quotient Covering Path-Lifting Monodromy of `ellDivFinEt`**:
Transporting `ellDivFiberPt ... u₀ hz₁₀` (`(m : ℂ) * z₁₀ - u₀.1 ∈ Λ`) along the image
`.of (δ.map ellCoverContMap)` of any homotopy class `δ : πpath u₀ u₁` in `EllUniformDomain`
produces `ellDivFiberPt ... u₁` at the linearly shifted parameter
`z₁₀ + (u₁.1 - u₀.1) / (m : ℂ)`. -/
theorem ellDivFinEt_tr_of_map {k : Type} [Field k] [CharZero k] {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] {x_S : ℚ}
    (ι : k →+* ℂ) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    {m : ℕ} (hm : 1 ≤ m)
    {u₀ u₁ : EllUniformDomain ω₁ τ z_S} (δ : πpath u₀ u₁)
    {z₁₀ : ℂ} (hz₁₀ : (m : ℂ) * z₁₀ - u₀.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    have hz₁₁ : (m : ℂ) * (z₁₀ + (u₁.1 - u₀.1) / (m : ℂ)) - u₁.1 ∈
        periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (m : ℂ) * (z₁₀ + (u₁.1 - u₀.1) / (m : ℂ)) - u₁.1 = (m : ℂ) * z₁₀ - u₀.1 := by
        field_simp [hm_ne]; ring
      rwa [heq]
    (ellDivFinEt k x_S hω₁ τ hA_τ hB_τ hm).tr
      (.of (δ.map (ellCoverContMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S)))
      (ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₀ hz₁₀) =
      ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₁ hz₁₁ := by
  intro hz₁₁
  let B_m := ellDivFinEt k x_S hω₁ τ hA_τ hB_τ hm
  let φ := ellCoverContMap (k := k) ι hω₁ τ hA_τ hB_τ hz_S hx_S
  let P_m := ellDivPoly k A B x_S m
  let q := cexp (2 * Real.pi * I * (τ : ℂ))
  let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction δ using Path.Homotopic.Quotient.ind with
  | _ p =>
    let zFn : unitInterval → ℂ := fun s ↦ z₁₀ + ((p s).1 - u₀.1) / (m : ℂ)
    have hzFn_lat : ∀ s : unitInterval, (m : ℂ) * zFn s - (p s).1 ∈ Λ := by
      intro s
      have heq : (m : ℂ) * zFn s - (p s).1 = (m : ℂ) * z₁₀ - u₀.1 := by
        dsimp [zFn]; field_simp [hm_ne]; ring
      rwa [heq]
    have hzFn_not_Λ : ∀ s : unitInterval, zFn s ∉ Λ := by
      intro s ⟨a, b, hab⟩
      have hmz_not : (m : ℂ) * zFn s ∉ Λ := fun hmem ↦
        (mem_ellUniformDomain_iff.mp (p s).2).1 (by
          have heq : (p s).1 = (m : ℂ) * zFn s - ((m : ℂ) * zFn s - (p s).1) := by ring
          rw [heq]; exact sub_mem_periodLattice hmem (hzFn_lat s))
      exact hmz_not ⟨(m : ℤ) * a, (m : ℤ) * b, by rw [hab]; push_cast; ring⟩
    let γ_top : unitInterval → Sol ι B_m := fun s ↦
      B_m.point (ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p s) (hzFn_lat s))
    have hγ_cont : Continuous γ_top := by
      rw [Sol.continuous_iff]
      intro b
      induction b using AdjoinRoot.induction_on with
      | ih Q =>
        induction Q using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          have heq : (fun s ↦ γ_top s (AdjoinRoot.mk P_m (p₁ + p₂))) =
              fun s ↦ γ_top s (AdjoinRoot.mk P_m p₁) + γ_top s (AdjoinRoot.mk P_m p₂) := by
            ext s
            change (γ_top s).toRingHom (AdjoinRoot.mk P_m (p₁ + p₂)) =
              (γ_top s).toRingHom (AdjoinRoot.mk P_m p₁) +
                (γ_top s).toRingHom (AdjoinRoot.mk P_m p₂)
            rw [map_add, map_add]
          rw [heq]; exact ih₁.add ih₂
        | monomial n a =>
          have heq : (fun s ↦ γ_top s (AdjoinRoot.mk P_m (monomial n a))) =
              fun s ↦ φ (p s) a * (XE ω₁ q (zFn s)) ^ n := by
            ext s
            rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
            let vs := ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p s) (hzFn_lat s)
            change vs.toRingHom (AdjoinRoot.of P_m a * (AdjoinRoot.root P_m) ^ n) = _
            have hvs_a : vs.toRingHom (AdjoinRoot.of P_m a) = φ (p s) a := vs.commutes' a
            have hvs_r : vs.toRingHom (AdjoinRoot.root P_m) = XE ω₁ q (zFn s) :=
              ellDivFiberPt_root ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p s) (hzFn_lat s)
            rw [map_mul, map_pow, hvs_a, hvs_r]
          rw [heq]
          have ha_cont : Continuous (fun s ↦ φ (p s) a) :=
            (Sol.continuous_apply a).comp (φ.continuous.comp p.continuous)
          have hz_cont : Continuous zFn :=
            continuous_const.add
              (((continuous_subtype_val.comp p.continuous).sub continuous_const).div_const _)
          have hXE_cont : Continuous (fun s ↦ XE ω₁ q (zFn s)) :=
            (differentiableOn_XE hω₁ τ).continuousOn.comp_continuous hz_cont hzFn_not_Λ
          exact ha_cont.mul (hXE_cont.pow n)
    have hγ0 : γ_top 0 =
        B_m.point (ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₀ hz₁₀) := by
      have hp0 : p 0 = u₀ := p.source
      have hz0 : zFn 0 = z₁₀ := by dsimp [zFn]; rw [hp0]; simp
      refine ellDivPoint_ext ?_ ?_
      · rw [B_m.proj_point, B_m.proj_point, hp0]
      · change ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p 0) (hzFn_lat 0) _ =
          ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₀ hz₁₀ _
        rw [ellDivFiberPt_root, ellDivFiberPt_root, hz0]
    have hγ1 : γ_top 1 =
        B_m.point (ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₁ hz₁₁) := by
      have hp1 : p 1 = u₁ := p.target
      have hz1 : zFn 1 = z₁₀ + (u₁.1 - u₀.1) / (m : ℂ) := by dsimp [zFn]; rw [hp1]
      refine ellDivPoint_ext ?_ ?_
      · rw [B_m.proj_point, B_m.proj_point, hp1]
      · change ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p 1) (hzFn_lat 1) _ =
          ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₁ hz₁₁ _
        rw [ellDivFiberPt_root, ellDivFiberPt_root, hz1]
    let p_up : Path
        (B_m.point (ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₀ hz₁₀))
        (B_m.point (ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₁ hz₁₁)) :=
      { toFun := γ_top
        continuous_toFun := hγ_cont
        source' := hγ0
        target' := hγ1 }
    refine (B_m.tr_eq_iff _ _ _).mpr ⟨.of (.mk p_up), ?_⟩
    rw [ProPath.map_of, ← ProPath.of_cast]
    refine congrArg ProPath.of ?_
    change Path.Homotopic.Quotient.mk (p_up.map (B_m.proj ι).continuous) =
      ((Path.Homotopic.Quotient.mk p).map φ).cast
        (B_m.proj_point (ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₀ hz₁₀))
        (B_m.proj_point (ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm u₁ hz₁₁))
    refine congrArg Path.Homotopic.Quotient.mk ?_
    exact _root_.Path.ext (funext fun s ↦
      B_m.proj_point (ellDivFiberPt ι hω₁ τ hA_τ hB_τ hz_S hx_S hm (p s) (hzFn_lat s)))

end ReducedDivisionCoverAndMonodromy

/-! ## Section 2: Gaussian Base Field, Mod-`ℓ` Independence, and Bashmakov–Sah Isolation -/

section GaussianFieldAndBashmakovSahIsolation

open Polynomial IntermediateField

/-- Gaussian number field `K_gauss = ℚ(i) ⊂ ℂ`. -/
abbrev K_gauss : IntermediateField ℚ ℂ := ℚ⟮I⟯

theorem I_mem_K_gauss : I ∈ K_gauss :=
  IntermediateField.mem_adjoin_simple_self ℚ I

theorem isIntegral_I_rat : IsIntegral ℚ (I : ℂ) :=
  ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by simp⟩

instance finiteDimensional_K_gauss : FiniteDimensional ℚ K_gauss :=
  IntermediateField.adjoin.finiteDimensional isIntegral_I_rat

instance numberField_K_gauss : NumberField K_gauss :=
  NumberField.of_module_finite ℚ K_gauss

theorem dense_K_gauss : Dense (K_gauss : Set ℂ) :=
  dense_of_I_mem I_mem_K_gauss

/-- Every element of `K_gauss = ℚ(i)` has the explicit form `(a : ℂ) + (b : ℂ) * I` (`a, b ∈ ℚ`). -/
theorem mem_K_gauss_iff (z : ℂ) :
    z ∈ K_gauss ↔ ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * I := by
  let F_alg : Subalgebra ℚ ℂ :=
    { carrier := {w : ℂ | ∃ a b : ℚ, w = (a : ℂ) + (b : ℂ) * I}
      algebraMap_mem' r := ⟨r, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
        push_cast
        calc ((a₁ : ℂ) + (b₁ : ℂ) * I) * ((a₂ : ℂ) + (b₂ : ℂ) * I)
            = (a₁ : ℂ) * (a₂ : ℂ) + (b₁ : ℂ) * (b₂ : ℂ) * (I ^ 2) +
                ((a₁ : ℂ) * (b₂ : ℂ) + (b₁ : ℂ) * (a₂ : ℂ)) * I := by ring
          _ = ((a₁ : ℂ) * (a₂ : ℂ) - (b₁ : ℂ) * (b₂ : ℂ)) +
                ((a₁ : ℂ) * (b₂ : ℂ) + (b₁ : ℂ) * (a₂ : ℂ)) * I := by
                rw [Complex.I_sq]; ring }
  let F_gauss : IntermediateField ℚ ℂ :=
    { F_alg with
      inv_mem' := by
        rintro _ ⟨a, b, rfl⟩
        by_cases hab : a = 0 ∧ b = 0
        · rw [hab.1, hab.2]; refine ⟨0, 0, by simp⟩
        · have hd_pos : (0 : ℚ) < a ^ 2 + b ^ 2 := by
            rcases not_and_or.mp hab with ha | hb
            · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
            · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
          set d : ℚ := a ^ 2 + b ^ 2
          have hd_ne : (d : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hd_pos.ne'
          have hmul : ((a : ℂ) + (b : ℂ) * I) *
              (((a / d : ℚ) : ℂ) + ((-b / d : ℚ) : ℂ) * I) = 1 := by
            push_cast
            calc ((a : ℂ) + (b : ℂ) * I) * ((a : ℂ) / (d : ℂ) + -(b : ℂ) / (d : ℂ) * I)
                = ((a : ℂ) ^ 2 - (b : ℂ) ^ 2 * (I ^ 2)) / (d : ℂ) := by ring
              _ = ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / (d : ℂ) := by rw [Complex.I_sq]; ring
              _ = (d : ℂ) / (d : ℂ) := by dsimp [d]; push_cast; rfl
              _ = 1 := div_self hd_ne
          have hz_ne : (a : ℂ) + (b : ℂ) * I ≠ 0 := left_ne_zero_of_mul_eq_one hmul
          refine ⟨a / d, -b / d, ?_⟩
          exact mul_left_cancel₀ hz_ne (by rw [mul_inv_cancel₀ hz_ne, hmul]) }
  have hle1 : K_gauss ≤ F_gauss :=
    IntermediateField.adjoin_simple_le_iff.mpr ⟨0, 1, by simp⟩
  have hle2 : F_gauss ≤ K_gauss := by
    rintro w ⟨a, b, rfl⟩
    exact K_gauss.add_mem (K_gauss.algebraMap_mem a)
      (K_gauss.mul_mem (K_gauss.algebraMap_mem b) I_mem_K_gauss)
  have heq : K_gauss = F_gauss := le_antisymm hle1 hle2
  exact Iff.of_eq (congrArg (z ∈ ·) heq)

/-- Complex conjugation as an involutive `ℚ`-algebra equivalence on `K_gauss = ℚ(i)`. -/
def gaussConj : K_gauss ≃ₐ[ℚ] K_gauss where
  toFun x := ⟨starRingEnd ℂ x.1, by
    obtain ⟨a, b, hx⟩ := (mem_K_gauss_iff x.1).mp x.2
    refine (mem_K_gauss_iff _).mpr ⟨a, -b, ?_⟩
    rw [hx, map_add, map_mul, Complex.conj_I]
    have ha : (starRingEnd ℂ) (a : ℂ) = (a : ℂ) := by simp
    have hb : (starRingEnd ℂ) (b : ℂ) = (b : ℂ) := by simp
    rw [ha, hb]; push_cast; ring⟩
  invFun x := ⟨starRingEnd ℂ x.1, by
    obtain ⟨a, b, hx⟩ := (mem_K_gauss_iff x.1).mp x.2
    refine (mem_K_gauss_iff _).mpr ⟨a, -b, ?_⟩
    rw [hx, map_add, map_mul, Complex.conj_I]
    have ha : (starRingEnd ℂ) (a : ℂ) = (a : ℂ) := by simp
    have hb : (starRingEnd ℂ) (b : ℂ) = (b : ℂ) := by simp
    rw [ha, hb]; push_cast; ring⟩
  left_inv x := Subtype.ext (Complex.conj_conj x.1)
  right_inv x := Subtype.ext (Complex.conj_conj x.1)
  map_mul' x y := Subtype.ext (map_mul (starRingEnd ℂ) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (starRingEnd ℂ) x.1 y.1)
  commutes' r := Subtype.ext (by change (starRingEnd ℂ) (r : ℂ) = (r : ℂ); simp)

theorem exists_rat_of_gaussConj_eq {x : K_gauss} (hx : gaussConj x = x) :
    ∃ q : ℚ, x = algebraMap ℚ K_gauss q := by
  obtain ⟨a, b, hab⟩ := (mem_K_gauss_iff x.1).mp x.2
  have hval : (starRingEnd ℂ) x.1 = x.1 := congrArg Subtype.val hx
  rw [hab, map_add, map_mul, Complex.conj_I] at hval
  have ha : (starRingEnd ℂ) (a : ℂ) = (a : ℂ) := by simp
  have hb : (starRingEnd ℂ) (b : ℂ) = (b : ℂ) := by simp
  rw [ha, hb] at hval
  have h2b : 2 * (b : ℂ) * I = 0 := by linear_combination -hval
  have hb0 : (b : ℂ) = 0 :=
    ((mul_eq_zero.mp ((mul_eq_zero.mp h2b).resolve_right Complex.I_ne_zero)).resolve_left
      two_ne_zero)
  refine ⟨a, Subtype.ext ?_⟩
  rw [hab, hb0, zero_mul, add_zero]
  rfl

/-- Every commutator in `GQ = Gal(qbar / ℚ)` fixes `K_gauss = ℚ(i)`. -/
theorem derivedSeries_one_le_GK_gauss : derivedSeries GQ 1 ≤ GK K_gauss := by
  let I_qb : qbar := inclQbar K_gauss ⟨I, I_mem_K_gauss⟩
  have hI_val : (I_qb : ℂ) = I := rfl
  have hI_sq : I_qb ^ 2 = -1 := by
    apply Subtype.ext
    change (I_qb : ℂ) ^ 2 = (-1 : ℂ)
    rw [hI_val, Complex.I_sq]
  have hpm : ∀ g : GQ, g I_qb = I_qb ∨ g I_qb = -I_qb := by
    intro g
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hI_sq, map_neg, map_one]
  have hinv_neg : ∀ g : GQ, g I_qb = -I_qb → g⁻¹ I_qb = -I_qb := by
    intro g hg
    have h1 : g⁻¹ (g I_qb) = g⁻¹ (-I_qb) := congrArg (fun x : qbar ↦ g⁻¹ x) hg
    have h2 : g⁻¹ (g I_qb) = I_qb := by change (g⁻¹ * g) I_qb = I_qb; simp
    rw [h2, map_neg] at h1
    exact neg_eq_iff_eq_neg.mp h1.symm
  have hinv_pos : ∀ g : GQ, g I_qb = I_qb → g⁻¹ I_qb = I_qb := by
    intro g hg
    have h1 : g⁻¹ (g I_qb) = g⁻¹ I_qb := congrArg (fun x : qbar ↦ g⁻¹ x) hg
    have h2 : g⁻¹ (g I_qb) = I_qb := by change (g⁻¹ * g) I_qb = I_qb; simp
    rw [h2] at h1
    exact h1.symm
  rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
  intro g _ h _
  rw [commutatorElement_def, mem_GK]
  have hcomm_I : (g * h * g⁻¹ * h⁻¹) I_qb = I_qb := by
    change g (h (g⁻¹ (h⁻¹ I_qb))) = I_qb
    rcases hpm g with hg | hg <;> rcases hpm h with hh | hh
    · rw [hinv_pos h hh, hinv_pos g hg, hh, hg]
    · rw [hinv_neg h hh, map_neg, hinv_pos g hg, map_neg, hh, neg_neg, hg]
    · rw [hinv_pos h hh, hinv_neg g hg, map_neg, hh, map_neg, hg, neg_neg]
    · rw [hinv_neg h hh, map_neg, hinv_neg g hg, neg_neg, hh, map_neg, hg, neg_neg]
  intro x hx
  obtain ⟨a, b, hab⟩ := (mem_K_gauss_iff (x : ℂ)).mp hx
  have hx_eq : x = algebraMap ℚ qbar a + algebraMap ℚ qbar b * I_qb := by
    apply Subtype.ext
    simpa [hI_val] using hab
  rw [hx_eq, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hcomm_I]

/-- Additive equivalence between points of equal affine Weierstrass curves. -/
def affineEqPointEquiv {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) :
    W₁.Point ≃+ W₂.Point :=
  h ▸ AddEquiv.refl _

@[simp] theorem affineEqPointEquiv_some {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) (x y : F) (hns : W₁.Nonsingular x y) :
    affineEqPointEquiv h (Point.some x y hns) = Point.some x y (h ▸ hns) := by
  subst h; rfl

@[simp] theorem affineEqPointEquiv_symm_some {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) (x y : F) (hns : W₂.Nonsingular x y) :
    (affineEqPointEquiv h).symm (Point.some x y hns) = Point.some x y (h.symm ▸ hns) := by
  subst h; rfl

/-- Canonical base-change additive homomorphism `E.toAffine.Point →+ (Affine.baseChange E.toAffine L).Point`. -/
def toBaseChangePoint (E : WeierstrassCurve ℚ) (L : Type*) [Field L] [DecidableEq L] [Algebra ℚ L] :
    E.toAffine.Point →+ (Affine.baseChange E.toAffine L).Point :=
  (Point.map (W' := E.toAffine) (Algebra.ofId ℚ L)).comp
    (affineEqPointEquiv (by
      ext <;> simp [Affine.baseChange] :
        Affine.baseChange E.toAffine ℚ = E.toAffine)).symm.toAddMonoidHom

theorem toBaseChangePoint_injective (E : WeierstrassCurve ℚ)
    (L : Type*) [Field L] [DecidableEq L] [Algebra ℚ L] :
    Function.Injective (toBaseChangePoint E L) :=
  (Point.map_injective (Algebra.ofId ℚ L)).comp (affineEqPointEquiv _).symm.injective

theorem point_map_toBaseChangePoint (E : WeierstrassCurve ℚ)
    {L M : Type*} [Field L] [DecidableEq L] [Algebra ℚ L]
    [Field M] [DecidableEq M] [Algebra ℚ M]
    (f : L →ₐ[ℚ] M) (P : E.toAffine.Point) :
    Point.map (W' := E.toAffine) f (toBaseChangePoint E L P) = toBaseChangePoint E M P := by
  dsimp [toBaseChangePoint]
  have hcomp : f.comp (Algebra.ofId ℚ L) = Algebra.ofId ℚ M := Subsingleton.elim _ _
  set P₀ := (affineEqPointEquiv (by
    ext <;> simp [Affine.baseChange] :
      Affine.baseChange E.toAffine ℚ = E.toAffine)).symm P
  cases P₀ with
  | zero =>
    change Point.map f (Point.map (Algebra.ofId ℚ L) 0) = Point.map (Algebra.ofId ℚ M) 0
    rw [Point.map_zero, Point.map_zero, Point.map_zero]
  | some x y hns =>
    rw [Point.map_some, Point.map_some, Point.map_some]
    congr 1 <;> exact DFunLike.congr_fun hcomp _

/-- **Mod-`ℓ` Linear Independence in `E(K_gauss) / ℓ E(K_gauss)` for Sufficiently Large Primes `ℓ`**
(via complex conjugation `1 + gaussConj` and Northcott finiteness on `E(ℚ)`):

For any `ℤ`-linearly independent tuple `Q : Fin r → E.toAffine.Point` on
`E = shortWeierstrassCurve (A : ℚ) (B : ℚ)`, there exists a finite prime cutoff `L_mw : ℕ`
such that for every prime `ℓ ≥ L_mw` and every `c : Fin r → ZMod ℓ`, if
`∑ i, (c i).val • map(Q i) ∈ ℓ • E(K_gauss)`, then `c = 0`. -/
theorem exists_prime_cutoff_mod_ell_indep_K_gauss {A B : ℤ}
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {r : ℕ} {Q : Fin r → (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (hQ : LinearIndependent ℤ Q) :
    let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
    ∃ L_mw : ℕ, ∀ (ℓ : ℕ), ℓ.Prime → L_mw ≤ ℓ →
      ∀ (c : Fin r → ZMod ℓ) (R_K : (Affine.baseChange E.toAffine K_gauss).Point),
        ∑ i : Fin r, (c i).val • toBaseChangePoint E K_gauss (Q i) = ℓ • R_K →
        c = 0 := by
  classical
  dsimp only
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let H := bsdHeightMatrix E Q
  set C_Q : ℝ := (1 / 2 : ℝ) * ∑ i : Fin r, ∑ j : Fin r, |H i j|
  obtain ⟨c_err, _, h_err⟩ := exists_naiveHeight_sub_two_neronTateHeight_le E
  have hfin_north : {R : E.toAffine.Point | Point.naiveHeight R ≤ 2 * C_Q + c_err}.Finite :=
    Northcott.finite_le (2 * C_Q + c_err)
  let depProp (R : E.toAffine.Point) : Prop :=
    ∃ m : ℕ, 1 ≤ m ∧ ∃ a : Fin r → ℤ, ∑ i : Fin r, a i • Q i = m • R
  let mOf (R : E.toAffine.Point) : ℕ :=
    if h : depProp R then h.choose else 1
  have hmOf_pos : ∀ R : E.toAffine.Point, 1 ≤ mOf R := by
    intro R; dsimp [mOf]
    split_ifs with h
    · exact h.choose_spec.1
    · exact le_rfl
  set M_prod : ℕ := ∏ R ∈ hfin_north.toFinset, mOf R
  have hM_prod_pos : 1 ≤ M_prod :=
    Finset.one_le_prod fun R _ ↦ hmOf_pos R
  refine ⟨2 * M_prod + 3, ?_⟩
  intro ℓ hℓ hL_le c R_K hrel
  by_contra hc_ne0
  -- Apply `1 + gaussConj` on `E(K_gauss)` to descend `R_K + conj(R_K)` to `E(ℚ)`:
  have hmap_conj_Q : ∀ P : E.toAffine.Point,
      Point.map (W' := E.toAffine) gaussConj.toAlgHom (toBaseChangePoint E K_gauss P) =
        toBaseChangePoint E K_gauss P :=
    fun P ↦ point_map_toBaseChangePoint E gaussConj.toAlgHom P
  have hrel_conj := congrArg (Point.map (W' := E.toAffine) gaussConj.toAlgHom) hrel
  rw [map_sum, map_nsmul] at hrel_conj
  have hlhs_fixed : (∑ x : Fin r, Point.map (W' := E.toAffine) gaussConj.toAlgHom
      ((c x).val • toBaseChangePoint E K_gauss (Q x))) =
      ∑ x : Fin r, (c x).val • toBaseChangePoint E K_gauss (Q x) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_nsmul, hmap_conj_Q]
  rw [hlhs_fixed] at hrel_conj
  set S_K := R_K + Point.map (W' := E.toAffine) gaussConj.toAlgHom R_K
  have hS_K_fixed : Point.map (W' := E.toAffine) gaussConj.toAlgHom S_K = S_K := by
    dsimp [S_K]
    rw [map_add]
    have hinv_pt : Point.map (W' := E.toAffine) gaussConj.toAlgHom
        (Point.map (W' := E.toAffine) gaussConj.toAlgHom R_K) = R_K := by
      cases R_K with
      | zero =>
        change Point.map gaussConj.toAlgHom (Point.map gaussConj.toAlgHom 0) = 0
        rw [Point.map_zero, Point.map_zero]
      | some x y hns =>
        rw [Point.map_some, Point.map_some]
        congr 1 <;> exact gaussConj.left_inv _
    rw [hinv_pt, add_comm]
  obtain ⟨R_0, hR_0_map⟩ : ∃ R_0 : E.toAffine.Point, toBaseChangePoint E K_gauss R_0 = S_K := by
    cases hSK : S_K with
    | zero => exact ⟨0, map_zero (toBaseChangePoint E K_gauss)⟩
    | some x y hns =>
      rw [hSK, Point.map_some, Point.some.injEq] at hS_K_fixed
      obtain ⟨xq, hxq⟩ := exists_rat_of_gaussConj_eq hS_K_fixed.1
      obtain ⟨yq, hyq⟩ := exists_rat_of_gaussConj_eq hS_K_fixed.2
      have hns_q : E.toAffine.Nonsingular xq yq := by
        rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff] at hns ⊢
        simp only [Affine.baseChange_a₁, Affine.baseChange_a₂, Affine.baseChange_a₃,
          Affine.baseChange_a₄, Affine.baseChange_a₆, E, shortWeierstrassCurve, map_zero,
          map_intCast] at hns ⊢
        subst hxq; subst hyq
        refine ⟨?_, ?_⟩
        · apply (algebraMap ℚ K_gauss).injective
          simpa only [map_sub, map_add, map_mul, map_pow, map_intCast, map_zero] using hns.1
        · rcases hns.2 with hdx | hdy
          · left; intro h0; apply hdx
            have hc := congrArg (algebraMap ℚ K_gauss) h0
            simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_intCast, map_zero] using hc
          · right; intro h0; apply hdy
            have hc := congrArg (algebraMap ℚ K_gauss) h0
            simpa only [map_add, map_mul, map_ofNat, map_zero] using hc
      refine ⟨Point.some xq yq hns_q, ?_⟩
      dsimp [toBaseChangePoint]
      rw [affineEqPointEquiv_symm_some, Point.map_some]
      congr 1
      · exact hxq.symm
      · exact hyq.symm
  have hsum_2 : toBaseChangePoint E K_gauss (∑ i : Fin r, (2 * (c i).val) • Q i) =
      toBaseChangePoint E K_gauss (ℓ • R_0) := by
    rw [map_nsmul, hR_0_map]
    dsimp [S_K]
    rw [nsmul_add, ← hrel, ← hrel_conj, ← two_nsmul, map_sum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_nsmul, mul_comm 2 (c i).val, mul_nsmul]
  have hrat_rel : ∑ i : Fin r, (2 * (c i).val) • Q i = ℓ • R_0 :=
    toBaseChangePoint_injective E K_gauss hsum_2
  -- Choose balanced integer representatives `d i ∈ (-ℓ/2, ℓ/2]` with `|2 * d i| ≤ ℓ`:
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let d : Fin r → ℤ := fun i ↦
    if 2 * (c i).val ≤ ℓ then ((c i).val : ℤ) else ((c i).val : ℤ) - (ℓ : ℤ)
  let k : Fin r → ℤ := fun i ↦ if 2 * (c i).val ≤ ℓ then 0 else 1
  have hd_mod : ∀ i : Fin r, (d i : ZMod ℓ) = c i := by
    intro i; dsimp [d]
    split_ifs <;> simp
  have hd_bound : ∀ i : Fin r, |(2 * d i : ℝ)| ≤ (ℓ : ℝ) := by
    intro i
    have hval_lt : (c i).val < ℓ := ZMod.val_lt (c i)
    dsimp [d]
    split_ifs with hle
    · have h1 : (0 : ℝ) ≤ 2 * ((c i).val : ℝ) := by positivity
      have h2 : 2 * ((c i).val : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hle
      push_cast; rw [abs_of_nonneg h1]; exact h2
    · have hgt : ℓ < 2 * (c i).val := Nat.lt_of_not_le hle
      have h1 : -(ℓ : ℝ) ≤ 2 * (((c i).val : ℝ) - (ℓ : ℝ)) := by
        have : (ℓ : ℝ) ≤ 2 * ((c i).val : ℝ) := by exact_mod_cast hgt.le
        linarith
      have h2 : 2 * (((c i).val : ℝ) - (ℓ : ℝ)) ≤ (ℓ : ℝ) := by
        have : ((c i).val : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hval_lt.le
        linarith
      push_cast; exact abs_le.mpr ⟨h1, h2⟩
  set R'_0 : E.toAffine.Point := R_0 - ∑ i : Fin r, (2 * k i) • Q i
  have hbal_rel : ∑ i : Fin r, (2 * d i) • Q i = ℓ • R'_0 := by
    have hsplit : ∀ i : Fin r, ((2 * (c i).val : ℕ) : ℤ) = 2 * d i + (ℓ : ℤ) * (2 * k i) := by
      intro i; dsimp [d, k]
      split_ifs <;> push_cast <;> ring
    have hR0_add : R_0 = R'_0 + ∑ i : Fin r, (2 * k i) • Q i := by
      dsimp [R'_0]; abel
    have h1 : (ℓ : ℤ) • R_0 = (ℓ : ℤ) • R'_0 + ∑ i : Fin r, ((ℓ : ℤ) * (2 * k i)) • Q i := by
      rw [hR0_add, zsmul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ (mul_smul (ℓ : ℤ) (2 * k i) (Q i)).symm
    have h2 : ∑ i : Fin r, (2 * (c i).val) • Q i =
        ∑ i : Fin r, (2 * d i) • Q i + ∑ i : Fin r, ((ℓ : ℤ) * (2 * k i)) • Q i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← natCast_zsmul, hsplit i, add_zsmul]
    rw [hrat_rel, ← natCast_zsmul R_0, h1, natCast_zsmul R'_0] at h2
    exact add_right_cancel h2.symm
  -- Bound `neronTateHeight E R'_0 ≤ C_Q` via `bsdHeightMatrix_quad_zsmul`:
  have hquad := bsdHeightMatrix_quad_zsmul E Q (fun i ↦ 2 * d i)
  rw [hbal_rel, neronTateHeight_nsmul] at hquad
  have hquad_le :
      ((fun i ↦ ((2 * d i : ℤ) : ℝ)) ⬝ᵥ H *ᵥ (fun i ↦ ((2 * d i : ℤ) : ℝ))) ≤
        (∑ i : Fin r, ∑ j : Fin r, |H i j|) * (ℓ : ℝ) ^ 2 := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    calc ((2 * d i : ℤ) : ℝ) * (H i j * ((2 * d j : ℤ) : ℝ))
        ≤ |((2 * d i : ℤ) : ℝ) * (H i j * ((2 * d j : ℤ) : ℝ))| := le_abs_self _
      _ = |H i j| * (|((2 * d i : ℤ) : ℝ)| * |((2 * d j : ℤ) : ℝ)|) := by
            rw [abs_mul, abs_mul]; ring
      _ ≤ |H i j| * ((ℓ : ℝ) * (ℓ : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hb1 : |((2 * d i : ℤ) : ℝ)| ≤ (ℓ : ℝ) := by simpa using hd_bound i
            have hb2 : |((2 * d j : ℤ) : ℝ)| ≤ (ℓ : ℝ) := by simpa using hd_bound j
            exact mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
      _ = |H i j| * (ℓ : ℝ) ^ 2 := by ring
  have hℓ_sq_pos : (0 : ℝ) < 2 * (ℓ : ℝ) ^ 2 := by
    have : 0 < ℓ := hℓ.pos
    positivity
  have hnt_le : neronTateHeight E R'_0 ≤ C_Q := by
    have h1 : 2 * ((ℓ : ℝ) ^ 2 * neronTateHeight E R'_0) ≤ 2 * C_Q * (ℓ : ℝ) ^ 2 := by
      dsimp [C_Q]
      linarith
    nlinarith
  have hnaive_le : Point.naiveHeight R'_0 ≤ 2 * C_Q + c_err := by
    have hb := (abs_le.mp (h_err R'_0)).2
    linarith
  have hmem_fin : R'_0 ∈ hfin_north.toFinset :=
    hfin_north.mem_toFinset.mpr hnaive_le
  have hdep_R' : depProp R'_0 := ⟨ℓ, hℓ.one_lt.le, fun i ↦ 2 * d i, hbal_rel⟩
  have hm_eq : mOf R'_0 = hdep_R'.choose := dite_eq_left hdep_R'
  obtain ⟨hm_ge1, a_R, ha_R⟩ := hdep_R'.choose_spec
  rw [← hm_eq] at hm_ge1 ha_R
  -- Cross-multiply `∑ (2 d_i) • Q_i = ℓ • R'_0` and `∑ a_i • Q_i = mOf R'_0 • R'_0`:
  have hcomb0 : ∑ i : Fin r,
      (((mOf R'_0 : ℤ) * (2 * d i) - (ℓ : ℤ) * a_R i)) • Q i = 0 := by
    have h1 : ∑ i : Fin r, ((mOf R'_0 : ℤ) * (2 * d i)) • Q i = (mOf R'_0 * ℓ) • R'_0 := by
      calc ∑ i : Fin r, ((mOf R'_0 : ℤ) * (2 * d i)) • Q i
          = (mOf R'_0 : ℤ) • ∑ i : Fin r, (2 * d i) • Q i := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
        _ = (mOf R'_0) • (ℓ • R'_0) := by rw [natCast_zsmul, hbal_rel]
        _ = (mOf R'_0 * ℓ) • R'_0 := (mul_nsmul' R'_0 (mOf R'_0) ℓ).symm
    have h2 : ∑ i : Fin r, ((ℓ : ℤ) * a_R i) • Q i = (mOf R'_0 * ℓ) • R'_0 := by
      calc ∑ i : Fin r, ((ℓ : ℤ) * a_R i) • Q i
          = (ℓ : ℤ) • ∑ i : Fin r, (a_R i) • Q i := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
        _ = ℓ • (mOf R'_0 • R'_0) := by rw [natCast_zsmul, ha_R]
        _ = (ℓ * mOf R'_0) • R'_0 := (mul_nsmul' R'_0 ℓ (mOf R'_0)).symm
        _ = (mOf R'_0 * ℓ) • R'_0 := by rw [mul_comm]
    calc ∑ i : Fin r, (((mOf R'_0 : ℤ) * (2 * d i) - (ℓ : ℤ) * a_R i)) • Q i
        = (∑ i : Fin r, ((mOf R'_0 : ℤ) * (2 * d i)) • Q i) -
            (∑ i : Fin r, ((ℓ : ℤ) * a_R i) • Q i) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ sub_zsmul _ _ _
      _ = 0 := by rw [h1, h2, sub_self]
  have hcoeff0 := Fintype.linearIndependent_iff.mp hQ _ hcomb0
  -- Deduce `ℓ ∣ d i` for all `i`, contradicting `c ≠ 0`:
  have hm_le_prod : mOf R'_0 ≤ M_prod :=
    Nat.le_of_dvd hM_prod_pos (Finset.dvd_prod_of_mem mOf hmem_fin)
  have h2m_lt_ℓ : 2 * mOf R'_0 < ℓ := by omega
  have hcop : IsCoprime (ℓ : ℤ) (2 * (mOf R'_0 : ℤ)) := by
    have hnat_cop : Nat.Coprime ℓ (2 * mOf R'_0) :=
      hℓ.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) h2m_lt_ℓ)
    simpa [Nat.cast_mul] using hnat_cop.isCoprime
  apply hc_ne0
  ext i
  have hi := sub_eq_zero.mp (hcoeff0 i)
  have hdvd_mul : (ℓ : ℤ) ∣ (2 * (mOf R'_0 : ℤ)) * d i :=
    ⟨a_R i, by linarith⟩
  have hdvd_d : (ℓ : ℤ) ∣ d i := hcop.dvd_of_dvd_mul_left hdvd_mul
  rw [← hd_mod i]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (d i) ℓ).mpr hdvd_d

/-! ### Section 2B: Analytic Division Points, Analytic Torsion Basis, and Bashmakov–Sah Isolation -/

theorem shortComplex_isElliptic (A B : ℤ)
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] :
    (shortWeierstrassCurve (A : ℂ) (B : ℂ)).IsElliptic := by
  have hΔQ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ ≠ 0 := hEll.isUnit.ne_zero
  rw [shortWeierstrassCurve_Δ] at hΔQ
  refine ⟨IsUnit.mk0 _ ?_⟩
  rw [shortWeierstrassCurve_Δ]
  intro h0; apply hΔQ
  have hZ : 4 * A ^ 3 + 27 * B ^ 2 = 0 := by
    have hc : (((-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : ℂ)) = 0 := by push_cast; exact h0
    have h16 := Int.cast_eq_zero.mp hc; omega
  have hQ : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hZ
  rw [hQ, mul_zero]

/-- Injective additive homomorphism `(E.toAffine⁄qbar).Point →+ E_ℂ.toAffine.Point`. -/
def qbarToComplexPoint (A B : ℤ) :
    (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point →+
      (shortWeierstrassCurve (A : ℂ) (B : ℂ)).toAffine.Point :=
  (affineEqPointEquiv (by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
      Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine ℂ =
        (shortWeierstrassCurve (A : ℂ) (B : ℂ)).toAffine)).toAddMonoidHom.comp
    (Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine) qbar.val)

theorem qbarToComplexPoint_injective (A B : ℤ) :
    Function.Injective (qbarToComplexPoint A B) :=
  (affineEqPointEquiv _).injective.comp (Point.map_injective qbar.val)

theorem qbarToComplexPoint_toBaseChangePoint (A B : ℤ)
    (P : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point) :
    qbarToComplexPoint A B
        (toBaseChangePoint (shortWeierstrassCurve (A : ℚ) (B : ℚ)) qbar P) =
      mapShortRatPoint A B ℂ P := by
  cases P with
  | zero =>
    change qbarToComplexPoint A B
        (toBaseChangePoint (shortWeierstrassCurve (A : ℚ) (B : ℚ)) qbar 0) =
      mapShortRatPoint A B ℂ 0
    rw [map_zero, map_zero, map_zero]
  | some x y hns =>
    dsimp [qbarToComplexPoint]
    rw [point_map_toBaseChangePoint _ qbar.val (Point.some x y hns)]
    obtain ⟨hnsC, hmap⟩ := mapShortRatPoint_some A B ℂ x y hns
    rw [hmap]
    dsimp [toBaseChangePoint]
    rw [affineEqPointEquiv_symm_some, Point.map_some, affineEqPointEquiv_some]
    rfl

theorem qbar_nonsingular_of_complex {A B : ℤ} {x y : qbar}
    (hnsC : (shortWeierstrassCurve (A : ℂ) (B : ℂ)).toAffine.Nonsingular (x : ℂ) (y : ℂ)) :
    (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff] at hnsC ⊢
  simp only [Affine.baseChange_a₁, Affine.baseChange_a₂, Affine.baseChange_a₃,
    Affine.baseChange_a₄, Affine.baseChange_a₆, shortWeierstrassCurve, map_zero,
    map_intCast] at hnsC ⊢
  have hx_val : qbar.val x = (x : ℂ) := rfl
  have hy_val : qbar.val y = (y : ℂ) := rfl
  refine ⟨?_, ?_⟩
  · apply qbar.val.injective
    simp only [map_add, map_mul, map_pow, map_intCast]
    exact hnsC.1
  · rcases hnsC.2 with hdx | hdy
    · left; intro h0; apply hdx
      have hc := congrArg qbar.val h0
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_intCast, map_zero,
        hx_val, hy_val] at hc
      exact hc
    · right; intro h0; apply hdy
      have hc := congrArg qbar.val h0
      simp only [map_add, map_mul, map_ofNat, map_zero, hx_val, hy_val] at hc
      exact hc

/-- Lift an analytic point `(XE z, YE z)` (`z ∉ Λ`) with algebraic coordinates into `E(qbar)`. -/
def liftAnalyticQbarPoint {A B : ℤ}
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z ∈ qbar)
    (hy : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z ∈ qbar) :
    (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point :=
  letI := shortComplex_isElliptic A B
  Point.some ⟨XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z, hx⟩
    ⟨YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z, hy⟩
    (qbar_nonsingular_of_complex (ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz).choose)

theorem qbarToComplexPoint_liftAnalyticQbarPoint {A B : ℤ}
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z ∈ qbar)
    (hy : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z ∈ qbar) :
    qbarToComplexPoint A B (liftAnalyticQbarPoint hω₁ τ hA_τ hB_τ hz hx hy) =
      ellipticParamPoint hω₁ τ hA_τ hB_τ z := by
  let _ := shortComplex_isElliptic A B
  obtain ⟨hnsC, hptC⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz
  rw [hptC]
  dsimp [qbarToComplexPoint, liftAnalyticQbarPoint]
  rw [Point.map_some, affineEqPointEquiv_some]
  rfl

theorem point_map_liftAnalyticQbarPoint_eq_iff {A B : ℤ}
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    (σ : GQ)
    {z z' : ℂ}
    (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z ∈ qbar)
    (hy : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z ∈ qbar)
    (hz' : z' ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx' : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z' ∈ qbar)
    (hy' : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z' ∈ qbar) :
    Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine) σ.toAlgHom
        (liftAnalyticQbarPoint hω₁ τ hA_τ hB_τ hz hx hy) =
      liftAnalyticQbarPoint hω₁ τ hA_τ hB_τ hz' hx' hy' ↔
      (σ ⟨XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z, hx⟩ : ℂ) =
          XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z' ∧
        (σ ⟨YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z, hy⟩ : ℂ) =
          YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z' := by
  dsimp [liftAnalyticQbarPoint]
  rw [Point.map_some, Point.some.injEq, Subtype.ext_iff, Subtype.ext_iff]
  rfl

/-- Algebraicity of `[m]`-division coordinates `(XE z₁, YE z₁)` via `FinEt.algebraic`. -/
theorem ellDiv_coords_mem_qbar {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {x_S : ℚ} {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {z_S : ℂ} (hz_S : z_S ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)))
    (hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z_S = (x_S : ℂ))
    (pt : Sol (RingHom.id K_gauss) (puncturedEllipticCover K_gauss A B x_S))
    (u : EllUniformDomain ω₁ τ z_S)
    (hφ : ellCoverMap (algebraMap K_gauss ℂ) hω₁ τ hA_τ hB_τ hz_S hx_S u =
      pt.extend (algebraMap K_gauss ℂ))
    {m : ℕ} (hm : 1 ≤ m)
    {z₁ : ℂ} (hz₁ : (m : ℂ) * z₁ - u.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    z₁ ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) ∧
      XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁ ∈ qbar ∧
      YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z₁ ∈ qbar := by
  let ι₀ := algebraMap K_gauss ℂ
  let B_m := ellDivFinEt K_gauss x_S hω₁ τ hA_τ hB_τ hm
  let v := ellDivFiberPt ι₀ hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁
  have hz₁_not : z₁ ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    intro ⟨a, b, hab⟩
    have hmz_not : (m : ℂ) * z₁ ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := fun hmem ↦
      (mem_ellUniformDomain_iff.mp u.2).1 (by
        have heq : u.1 = (m : ℂ) * z₁ - ((m : ℂ) * z₁ - u.1) := by ring
        rw [heq]; exact sub_mem_periodLattice hmem hz₁)
    exact hmz_not ⟨(m : ℤ) * a, (m : ℤ) * b, by rw [hab]; push_cast; ring⟩
  have hu_alg : (ellCoverMap ι₀ hω₁ τ hA_τ hB_τ hz_S hx_S u).Algebraic :=
    hφ.symm ▸ pt.algebraic_extend ι₀
  have hv_alg : v.Algebraic := B_m.algebraic hu_alg v
  refine ⟨hz₁_not, ?_, ?_⟩
  · rw [← ellDivFiberPt_root ι₀ hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁]
    exact hv_alg (AdjoinRoot.root _)
  · rw [← ellDivFiberPt_yAlg ι₀ hω₁ τ hA_τ hB_τ hz_S hx_S hm u hz₁]
    exact hv_alg (ellDivYAlg K_gauss x_S hω₁ τ hA_τ hB_τ hm)

/-- Closedness in Krull topology of `{g : GK K_gauss | g • P = Q₀}` for any fixed `P, Q₀ ∈ E(qbar)`. -/
theorem isClosed_galPoint_eq {E : WeierstrassCurve ℚ}
    (P Q₀ : (Affine.baseChange E.toAffine qbar).Point) :
    IsClosed {g : GK K_gauss | Point.map (W' := E.toAffine) (g : GQ).toAlgHom P = Q₀} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g₀ hg₀
  have hev : ∀ᶠ g : GK K_gauss in 𝓝 g₀,
      Point.map (W' := E.toAffine) (g : GQ).toAlgHom P =
        Point.map (W' := E.toAffine) (g₀ : GQ).toAlgHom P := by
    cases P with
    | zero =>
      refine Filter.Eventually.of_forall fun g ↦ ?_
      change Point.map (g : GQ).toAlgHom 0 = Point.map (g₀ : GQ).toAlgHom 0
      rw [Point.map_zero, Point.map_zero]
    | some x y hns =>
      have hx := (continuous_subtype_val.tendsto g₀).eventually
        (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) (g₀ : GQ))
      have hy := (continuous_subtype_val.tendsto g₀).eventually
        (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic y) (g₀ : GQ))
      filter_upwards [hx, hy] with g hgx hgy
      rw [Point.map_some, Point.map_some]
      congr 1
  filter_upwards [hev] with g hge
  change Point.map (W' := E.toAffine) (g : GQ).toAlgHom P ≠ Q₀
  rw [hge]
  exact hg₀

/-- Packaged analytic-period and cover-endpoint data attached to a non-torsion rational point `S`
on `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)` via `eight_mul_omega1_neronTateHeight_period_identity`. -/
structure AnalyticPointData (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    (S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point) where
  x_S : ℚ
  y_S : ℚ
  hns_S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x_S y_S
  hS_eq : S = Point.some x_S y_S hns_S
  z_S : ℝ
  hz_S : (z_S : ℂ) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (z_S : ℂ) = (x_S : ℂ)
  hS_param : ellipticParamPoint hω₁ τ hA_τ hB_τ (z_S : ℂ) = mapShortRatPoint A B ℂ S
  pt2 : Sol (RingHom.id K_gauss) (puncturedEllipticCover K_gauss A B x_S)
  pt3 : Sol (RingHom.id K_gauss) (puncturedEllipticCover K_gauss A B x_S)
  u₂ : EllUniformDomain ω₁ τ (z_S : ℂ)
  u₃ : EllUniformDomain ω₁ τ (z_S : ℂ)
  hφ_2 : ellCoverMap (algebraMap K_gauss ℂ) hω₁ τ hA_τ hB_τ hz_S hx_S u₂ =
    pt2.extend (algebraMap K_gauss ℂ)
  hφ_3 : ellCoverMap (algebraMap K_gauss ℂ) hω₁ τ hA_τ hB_τ hz_S hx_S u₃ =
    pt3.extend (algebraMap K_gauss ℂ)
  hu₂ : u₂.1 = 2 * (z_S : ℂ)
  hu₃ : u₃.1 = 3 * (z_S : ℂ)
  r_S : ℚ
  hr_S_pos : 0 < r_S
  lam_S : ℚ
  γ₁ : πpath (pt2.extend (algebraMap K_gauss ℂ)) (pt2.extend (algebraMap K_gauss ℂ))
  γ₂ : πpath (pt2.extend (algebraMap K_gauss ℂ)) (pt2.extend (algebraMap K_gauss ℂ))
  p_S : πpath (pt2.extend (algebraMap K_gauss ℂ)) (pt3.extend (algebraMap K_gauss ℂ))
  k_S : ℤ
  hp_S_lift : ∃ δ_p : πpath u₂ u₃,
    (δ_p.map (ellCoverContMap (algebraMap K_gauss ℂ) hω₁ τ hA_τ hB_τ hz_S hx_S)).cast
      hφ_2.symm hφ_3.symm = p_S
  hγ₁_inv : regularWord γ₁ [ellFormInv K_gauss A B x_S] = (ω₁ : ℂ)
  hγ₂_inv : regularWord γ₂ [ellFormInv K_gauss A B x_S] = (ω₁ : ℂ) * (τ : ℂ)
  hlegendre :
    regularWord γ₁ [ellFormInv K_gauss A B x_S] * regularWord γ₂ [ellFormX K_gauss A B x_S] -
      regularWord γ₂ [ellFormInv K_gauss A B x_S] * regularWord γ₁ [ellFormX K_gauss A B x_S] =
      2 * Real.pi * I
  hp_S_inv : regularWord p_S [ellFormInv K_gauss A B x_S] = (z_S : ℂ)
  hloops : ∀ γ : πpath (pt2.extend (algebraMap K_gauss ℂ)) (pt2.extend (algebraMap K_gauss ℂ)),
    ∃ (m : ℤ × ℤ) (w_S : ℤ),
      (∃ δ : πpath u₂ (m +ᵥ u₂),
        (δ.map (ellCoverContMap (algebraMap K_gauss ℂ) hω₁ τ hA_τ hB_τ hz_S hx_S)).cast
          hφ_2.symm
          (((isAddQuotientCoveringMap_ellCoverMap (algebraMap K_gauss ℂ) hω₁ τ hA_τ hB_τ
            hz_S hx_S).apply_eq_iff_mem_orbit.mpr ⟨m, rfl⟩).trans hφ_2).symm = γ) ∧
      regularWord γ [ellFormInv K_gauss A B x_S] =
        (m.1 : ℂ) * regularWord γ₁ [ellFormInv K_gauss A B x_S] +
          (m.2 : ℂ) * regularWord γ₂ [ellFormInv K_gauss A B x_S] ∧
      regularWord γ [ellFormX K_gauss A B x_S] =
        (m.1 : ℂ) * regularWord γ₁ [ellFormX K_gauss A B x_S] +
          (m.2 : ℂ) * regularWord γ₂ [ellFormX K_gauss A B x_S] ∧
      regularWord γ [ellFormThird K_gauss A B x_S y_S] =
        -2 * (regularWord p_S [ellFormX K_gauss A B x_S] + (lam_S : ℂ)) *
          regularWord γ [ellFormInv K_gauss A B x_S] +
          2 * regularWord p_S [ellFormInv K_gauss A B x_S] *
            regularWord γ [ellFormX K_gauss A B x_S] +
          (w_S : ℂ) * (2 * Real.pi * I)
  hheight :
    8 * (ω₁ : ℂ) * (neronTateHeight (shortWeierstrassCurve (A : ℚ) (B : ℚ)) S : ℂ) =
      2 * regularWord γ₁ [ellFormInv K_gauss A B x_S] *
          regularWord p_S [ellFormThird K_gauss A B x_S y_S] +
        4 * regularWord γ₁ [ellFormInv K_gauss A B x_S] *
          regularWord p_S [ellFormX K_gauss A B x_S] *
          regularWord p_S [ellFormInv K_gauss A B x_S] -
        4 * regularWord γ₁ [ellFormX K_gauss A B x_S] *
          (regularWord p_S [ellFormInv K_gauss A B x_S]) ^ 2 +
        4 * (lam_S : ℂ) * regularWord γ₁ [ellFormInv K_gauss A B x_S] *
          regularWord p_S [ellFormInv K_gauss A B x_S] +
        2 * regularWord γ₁ [ellFormInv K_gauss A B x_S] * (Real.log (r_S : ℝ) : ℂ) -
        (k_S : ℂ) * regularWord γ₁ [ellFormInv K_gauss A B x_S] * (2 * Real.pi * I)

local instance instCurveTopoAssembled : CurveTopo := CurveTopo.assembled
attribute [local instance] analyticCurve

/-- Construct `AnalyticPointData` for any non-torsion rational double `S = (2 : ℕ) • R` satisfying
the bad-prime formal-disk denominator condition `hbad`. -/
theorem exists_analyticPointData_of_two_nsmul {A B : ℤ}
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {τ : UpperHalfPlane} {q_r ω₁ : ℝ}
    (hq0 : 0 < |q_r|) (hq1 : |q_r| < 1)
    (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ))
    (hω₁ : 0 < ω₁)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {R : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (hS_inf : ¬ IsOfFinAddOrder ((2 : ℕ) • R))
    (hbad : ∀ q' : ℕ, q'.Prime → (q' : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) →
      q' ∣ shortDen A B ((2 : ℕ) • R)) :
    Nonempty (AnalyticPointData A B hω₁ τ hA_τ hB_τ ((2 : ℕ) • R)) := by
  let _ := shortComplex_isElliptic A B
  set S := (2 : ℕ) • R
  have hS_ne0 : S ≠ 0 := fun h0 ↦
    hS_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, by simpa using h0⟩)
  have h2S_ne0 : (2 : ℕ) • S ≠ 0 := fun h0 ↦
    hS_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by omega, h0⟩)
  have h3S_ne0 : (3 : ℕ) • S ≠ 0 := fun h0 ↦
    hS_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3, by omega, h0⟩)
  have hA_qr : scaleLam ω₁ ^ 4 * tateShortA (q_r : ℂ) = (A : ℂ) := by rwa [← hq_eq]
  have hB_qr : scaleLam ω₁ ^ 6 * tateShortB (q_r : ℂ) = (B : ℂ) := by rwa [← hq_eq]
  obtain ⟨z_S, _, hz_S, _, x_S, y_S, hns_S, hS_eq, hx_S_qr, hy_S_qr⟩ :=
    exists_real_uniformization_of_two_nsmul hq0 hq1 hq_eq hω₁ hA_qr hB_qr hS_ne0
  have hS_eq' : S = Point.some x_S y_S hns_S := hS_eq
  have hx_S : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (z_S : ℂ) = (x_S : ℂ) := by
    rwa [hq_eq]
  have hy_S : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (z_S : ℂ) = (y_S : ℂ) := by
    rwa [hq_eq]
  have hS_param : ellipticParamPoint hω₁ τ hA_τ hB_τ (z_S : ℂ) = mapShortRatPoint A B ℂ S := by
    obtain ⟨hnsC₁, hpt₁⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz_S
    obtain ⟨hnsC₂, hpt₂⟩ := mapShortRatPoint_some A B ℂ x_S y_S hns_S
    rw [hpt₁, hS_eq', hpt₂]
    congr 1
  rcases h2S : (2 : ℕ) • S with _ | ⟨x_2S, y_2S, hns_2S⟩
  · exact (h2S_ne0 h2S).elim
  rcases h3S : (3 : ℕ) • S with _ | ⟨x_3S, y_3S, hns_3S⟩
  · exact (h3S_ne0 h3S).elim
  obtain ⟨hr_S_pos, pt2, pt3, _, _, u₂, u₃, hφ_2, hφ_3, hu₂, hu₃,
      γ₁, γ₂, p_S, k_S, hp_S_lift, hγ₁_inv, hγ₂_inv, hlegendre, hp_S_inv, hloops, hheight⟩ :=
    eight_mul_omega1_neronTateHeight_period_identity (algebraMap K_gauss ℂ)
      hq1 hq_eq hω₁ hA_τ hB_τ hS_inf hbad hS_eq h2S h3S hS_param
  exact ⟨{
    x_S := x_S
    y_S := y_S
    hns_S := hns_S
    hS_eq := hS_eq
    z_S := z_S
    hz_S := hz_S
    hx_S := hx_S
    hS_param := hS_param
    pt2 := pt2
    pt3 := pt3
    u₂ := u₂
    u₃ := u₃
    hφ_2 := hφ_2
    hφ_3 := hφ_3
    hu₂ := hu₂
    hu₃ := hu₃
    r_S := heightRatFactor x_S y_S x_2S y_2S (shortDen A B S)
    hr_S_pos := hr_S_pos
    lam_S := (y_2S - y_S) / (x_2S - x_S)
    γ₁ := γ₁
    γ₂ := γ₂
    p_S := p_S
    k_S := k_S
    hp_S_lift := hp_S_lift
    hγ₁_inv := hγ₁_inv
    hγ₂_inv := hγ₂_inv
    hlegendre := hlegendre
    hp_S_inv := hp_S_inv
    hloops := hloops
    hheight := hheight }⟩

namespace AnalyticPointData

section DivisionAndTorsion

variable {A B : ℤ} [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
  {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
  {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
  {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
  {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}

theorem param2_mem_sub (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    (m : ℂ) *
        ((2 * (D.z_S : ℂ) + (a₁ : ℂ) * (ω₁ : ℂ) + (a₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ)) -
      D.u₂.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [D.hu₂]
  refine ⟨a₁, a₂, ?_⟩
  field_simp [hm_ne]; ring

theorem param3_mem_sub (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    (m : ℂ) *
        ((3 * (D.z_S : ℂ) + (a₁ : ℂ) * (ω₁ : ℂ) + (a₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ)) -
      D.u₃.1 ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [D.hu₃]
  refine ⟨a₁, a₂, ?_⟩
  field_simp [hm_ne]; ring

/-- Analytic `[m]`-division point of `2 • S` shifted by `(a₁ ω₁ + a₂ ω₂) / m`, in `E(qbar)`. -/
def divPt2 (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point :=
  let hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  let hq := ellDiv_coords_mem_qbar hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt2 D.u₂ D.hφ_2 hm
    (D.param2_mem_sub m a₁ a₂)
  liftAnalyticQbarPoint hω₁ τ hA_τ hB_τ hq.1 hq.2.1 hq.2.2

/-- Analytic `[m]`-division point of `3 • S` shifted by `(a₁ ω₁ + a₂ ω₂) / m`, in `E(qbar)`. -/
def divPt3 (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point :=
  let hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  let hq := ellDiv_coords_mem_qbar hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt3 D.u₃ D.hφ_3 hm
    (D.param3_mem_sub m a₁ a₂)
  liftAnalyticQbarPoint hω₁ τ hA_τ hB_τ hq.1 hq.2.1 hq.2.2

/-- Analytic `[m]`-division point of `S = 3 • S - 2 • S` at parameter `z_S / m`, in `E(qbar)`. -/
def divPt (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) (m : ℕ) [NeZero m] :
    (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point :=
  D.divPt3 m 0 0 - D.divPt2 m 0 0

theorem qbarToComplexPoint_divPt2 (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    qbarToComplexPoint A B (D.divPt2 m a₁ a₂) =
      ellipticParamPoint hω₁ τ hA_τ hB_τ
        ((2 * (D.z_S : ℂ) + (a₁ : ℂ) * (ω₁ : ℂ) + (a₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ)) := by
  dsimp [divPt2]
  exact qbarToComplexPoint_liftAnalyticQbarPoint hω₁ τ hA_τ hB_τ _ _ _

theorem qbarToComplexPoint_divPt3 (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    qbarToComplexPoint A B (D.divPt3 m a₁ a₂) =
      ellipticParamPoint hω₁ τ hA_τ hB_τ
        ((3 * (D.z_S : ℂ) + (a₁ : ℂ) * (ω₁ : ℂ) + (a₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ)) := by
  dsimp [divPt3]
  exact qbarToComplexPoint_liftAnalyticQbarPoint hω₁ τ hA_τ hB_τ _ _ _

theorem qbarToComplexPoint_divPt (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] :
    qbarToComplexPoint A B (D.divPt m) =
      ellipticParamPoint hω₁ τ hA_τ hB_τ ((D.z_S : ℂ) / (m : ℂ)) := by
  dsimp [divPt]
  rw [map_sub, D.qbarToComplexPoint_divPt3, D.qbarToComplexPoint_divPt2]
  change (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _ - (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _ =
    (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _
  rw [← map_sub]
  congr 1; push_cast; ring

theorem nsmul_divPt (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] :
    m • D.divPt m =
      toBaseChangePoint (shortWeierstrassCurve (A : ℚ) (B : ℚ)) qbar S := by
  apply qbarToComplexPoint_injective A B
  rw [map_nsmul, D.qbarToComplexPoint_divPt, qbarToComplexPoint_toBaseChangePoint,
    ← ellipticParamPoint_nsmul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m)),
    D.hS_param]

theorem div_nsmul_divPt (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hdvd : m₁ ∣ m₂) :
    (m₂ / m₁) • D.divPt m₂ = D.divPt m₁ := by
  apply qbarToComplexPoint_injective A B
  rw [map_nsmul, D.qbarToComplexPoint_divPt, D.qbarToComplexPoint_divPt,
    ← ellipticParamPoint_nsmul]
  have hm₁ : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₁)
  have hm₂ : (m₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₂)
  congr 1
  rw [Nat.cast_div hdvd hm₁]
  field_simp [hm₁, hm₂]

/-- Analytic `[m]`-torsion group homomorphism `(Fin 2 → ZMod m) →+ E(qbar)[m]` sending
`(v₀, v₁) ↦ ((v₀ ω₁ + v₁ ω₂) / m)`. -/
def torsionHom (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) (m : ℕ) [NeZero m] :
    (Fin 2 → ZMod m) →+
      torsionAddSubgroup
        (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar) m where
  toFun v := ⟨D.divPt2 m ((v 0).val : ℤ) ((v 1).val : ℤ) - D.divPt2 m 0 0, by
    change m • (D.divPt2 m ((v 0).val : ℤ) ((v 1).val : ℤ) - D.divPt2 m 0 0) = 0
    apply qbarToComplexPoint_injective A B
    rw [map_zero, map_nsmul, map_sub, D.qbarToComplexPoint_divPt2, D.qbarToComplexPoint_divPt2]
    change m • ((ellipticParamAddHom hω₁ τ hA_τ hB_τ) _ -
        (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _) = 0
    rw [← map_sub, ← map_nsmul]
    change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
    rw [ellipticParamPoint_eq_zero_iff]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    refine ⟨((v 0).val : ℤ), ((v 1).val : ℤ), ?_⟩
    rw [nsmul_eq_mul]
    field_simp [hm_ne]; ring⟩
  map_zero' := by
    apply Subtype.ext
    change D.divPt2 m ((0 : ZMod m).val : ℤ) ((0 : ZMod m).val : ℤ) - D.divPt2 m 0 0 = 0
    simp
  map_add' v w := by
    apply Subtype.ext
    apply qbarToComplexPoint_injective A B
    change qbarToComplexPoint A B (D.divPt2 m (((v + w) 0).val : ℤ) (((v + w) 1).val : ℤ) -
        D.divPt2 m 0 0) =
      qbarToComplexPoint A B ((D.divPt2 m ((v 0).val : ℤ) ((v 1).val : ℤ) - D.divPt2 m 0 0) +
        (D.divPt2 m ((w 0).val : ℤ) ((w 1).val : ℤ) - D.divPt2 m 0 0))
    simp only [map_add, map_sub, D.qbarToComplexPoint_divPt2]
    let φ := ellipticParamAddHom hω₁ τ hA_τ hB_τ
    change φ _ - φ _ = (φ _ - φ _) + (φ _ - φ _)
    rw [← map_sub, ← map_sub, ← map_sub, ← map_add, ← sub_eq_zero, ← map_sub]
    change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
    rw [ellipticParamPoint_eq_zero_iff]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hmod : ∀ j : Fin 2, ∃ qj : ℤ,
        (((v + w) j).val : ℤ) - ((v j).val : ℤ) - ((w j).val : ℤ) = (m : ℤ) * qj := by
      intro j
      have hdvd : (m : ℤ) ∣ (((v + w) j).val : ℤ) - (((v j).val : ℤ) + ((w j).val : ℤ)) := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
        push_cast; simp [Pi.add_apply]
      obtain ⟨qj, hqj⟩ := hdvd
      exact ⟨qj, by linarith⟩
    obtain ⟨q₀, hq₀⟩ := hmod 0
    obtain ⟨q₁, hq₁⟩ := hmod 1
    refine ⟨q₀, q₁, ?_⟩
    have hq₀C : ((((v + w) 0).val : ℤ) : ℂ) - (((v 0).val : ℤ) : ℂ) - (((w 0).val : ℤ) : ℂ) =
        (m : ℂ) * (q₀ : ℂ) := by exact_mod_cast hq₀
    have hq₁C : ((((v + w) 1).val : ℤ) : ℂ) - (((v 1).val : ℤ) : ℂ) - (((w 1).val : ℤ) : ℂ) =
        (m : ℂ) * (q₁ : ℂ) := by exact_mod_cast hq₁
    field_simp [hm_ne]
    linear_combination (ω₁ : ℂ) * hq₀C + ((ω₁ : ℂ) * (τ : ℂ)) * hq₁C

theorem qbarToComplexPoint_torsionHom (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] (v : Fin 2 → ZMod m) :
    qbarToComplexPoint A B (D.torsionHom m v).1 =
      ellipticParamPoint hω₁ τ hA_τ hB_τ
        ((((v 0).val : ℂ) * (ω₁ : ℂ) + ((v 1).val : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ)) := by
  change qbarToComplexPoint A B (D.divPt2 m ((v 0).val : ℤ) ((v 1).val : ℤ) - D.divPt2 m 0 0) = _
  rw [map_sub, D.qbarToComplexPoint_divPt2, D.qbarToComplexPoint_divPt2]
  change (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _ - (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _ =
    (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _
  rw [← map_sub]
  congr 1; push_cast; ring

theorem torsionHom_eq {S' : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (D' : AnalyticPointData A B hω₁ τ hA_τ hB_τ S')
    (m : ℕ) [NeZero m] :
    D.torsionHom m = D'.torsionHom m := by
  apply AddMonoidHom.ext
  intro v
  apply Subtype.ext
  apply qbarToComplexPoint_injective A B
  rw [D.qbarToComplexPoint_torsionHom, D'.qbarToComplexPoint_torsionHom]

theorem torsionHom_injective (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] :
    Function.Injective (D.torsionHom m) := by
  rw [injective_iff_map_eq_zero]
  intro v hv0
  have h0C : qbarToComplexPoint A B (D.torsionHom m v).1 = 0 := by
    rw [hv0]; exact map_zero (qbarToComplexPoint A B)
  rw [D.qbarToComplexPoint_torsionHom, ellipticParamPoint_eq_zero_iff] at h0C
  obtain ⟨k₁, k₂, hk⟩ := h0C
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmul : ((v 0).val : ℂ) * (ω₁ : ℂ) + ((v 1).val : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
      (m : ℂ) * ((k₁ : ℂ) * (ω₁ : ℂ) + (k₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) := by
    have hk' := (div_eq_iff hm_ne).mp hk
    linear_combination hk'
  have him := congrArg Complex.im hmul
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_im, Complex.natCast_re,
    Complex.intCast_im, Complex.intCast_re, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_mul, add_zero, zero_add] at him
  have hω₂_im : ω₁ * (τ : ℂ).im ≠ 0 := (mul_pos hω₁ τ.im_pos).ne'
  have hv₁_R : ((v 1).val : ℝ) = (m : ℝ) * (k₂ : ℝ) :=
    mul_right_cancel₀ hω₂_im (by linarith)
  have hv₁_Z : ((v 1).val : ℤ) = (m : ℤ) * k₂ := by exact_mod_cast hv₁_R
  have hv₁_C : ((v 1).val : ℂ) = (m : ℂ) * (k₂ : ℂ) := by exact_mod_cast hv₁_Z
  have hv₀_C : ((v 0).val : ℂ) * (ω₁ : ℂ) = (m : ℂ) * (k₁ : ℂ) * (ω₁ : ℂ) := by
    linear_combination hmul - ((ω₁ : ℂ) * (τ : ℂ)) * hv₁_C
  have hv₀_Z : ((v 0).val : ℤ) = (m : ℤ) * k₁ := by
    have hC := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hω₁.ne') hv₀_C
    exact_mod_cast hC
  ext j
  fin_cases j <;> dsimp
  · rw [← ZMod.natCast_zmod_val (v 0)]
    have : (((v 0).val : ℤ) : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr ⟨k₁, hv₀_Z⟩
    simpa using this
  · rw [← ZMod.natCast_zmod_val (v 1)]
    have : (((v 1).val : ℤ) : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr ⟨k₂, hv₁_Z⟩
    simpa using this

theorem div_nsmul_torsionHom (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hdvd : m₁ ∣ m₂) (v : Fin 2 → ZMod m₂) :
    (m₂ / m₁) • (D.torsionHom m₂ v).1 =
      (D.torsionHom m₁ (fun j ↦ (v j).cast)).1 := by
  apply qbarToComplexPoint_injective A B
  rw [map_nsmul, D.qbarToComplexPoint_torsionHom, D.qbarToComplexPoint_torsionHom,
    ← ellipticParamPoint_nsmul]
  let φ := ellipticParamAddHom hω₁ τ hA_τ hB_τ
  change φ _ = φ _
  rw [← sub_eq_zero, ← map_sub]
  change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
  rw [ellipticParamPoint_eq_zero_iff]
  have hm₁ : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₁)
  have hm₂ : (m₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₂)
  have hmod : ∀ j : Fin 2, ∃ qj : ℤ,
      ((v j).val : ℤ) - (((v j).cast : ZMod m₁).val : ℤ) = (m₁ : ℤ) * qj := by
    intro j
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₁).mp ?_
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.cast_eq_val, ZMod.natCast_val, sub_self]
  obtain ⟨q₀, hq₀⟩ := hmod 0
  obtain ⟨q₁, hq₁⟩ := hmod 1
  refine ⟨q₀, q₁, ?_⟩
  have hq₀C : ((v 0).val : ℂ) - (((v 0).cast : ZMod m₁).val : ℂ) = (m₁ : ℂ) * (q₀ : ℂ) := by
    exact_mod_cast hq₀
  have hq₁C : ((v 1).val : ℂ) - (((v 1).cast : ZMod m₁).val : ℂ) = (m₁ : ℂ) * (q₁ : ℂ) := by
    exact_mod_cast hq₁
  rw [Nat.cast_div hdvd hm₁]
  field_simp [hm₁, hm₂]
  linear_combination (ω₁ : ℂ) * hq₀C + ((ω₁ : ℂ) * (τ : ℂ)) * hq₁C

theorem torsionHom_mul_quot (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hdvd : m₁ ∣ m₂) (u : Fin 2 → ZMod m₁) :
    (D.torsionHom m₂
        (fun j ↦ ((m₂ / m₁ : ℕ) : ZMod m₂) * ((u j).val : ZMod m₂))).1 =
      (D.torsionHom m₁ u).1 := by
  have hsmul : (fun j : Fin 2 ↦ ((m₂ / m₁ : ℕ) : ZMod m₂) * ((u j).val : ZMod m₂)) =
      (m₂ / m₁) • (fun j : Fin 2 ↦ ((u j).val : ZMod m₂)) := by
    ext j; simp [Pi.smul_apply, nsmul_eq_mul]
  rw [hsmul, map_nsmul, AddSubgroup.coe_nsmul, D.div_nsmul_torsionHom hdvd]
  congr 2
  ext j
  rw [ZMod.cast_natCast hdvd, ZMod.natCast_zmod_val]

theorem divPt2_eq_add_torsionHom (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    D.divPt2 m a₁ a₂ =
      D.divPt2 m 0 0 + (D.torsionHom m ![(a₁ : ZMod m), (a₂ : ZMod m)]).1 := by
  apply qbarToComplexPoint_injective A B
  rw [map_add, D.qbarToComplexPoint_divPt2, D.qbarToComplexPoint_divPt2,
    D.qbarToComplexPoint_torsionHom]
  let φ := ellipticParamAddHom hω₁ τ hA_τ hB_τ
  change φ _ = φ _ + φ _
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
  rw [ellipticParamPoint_eq_zero_iff]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  obtain ⟨q₀, hq₀⟩ : (m : ℤ) ∣ a₁ - ((a₁ : ZMod m).val : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
    push_cast; simp
  obtain ⟨q₁, hq₁⟩ : (m : ℤ) ∣ a₂ - ((a₂ : ZMod m).val : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
    push_cast; simp
  refine ⟨q₀, q₁, ?_⟩
  have hq₀C : (a₁ : ℂ) - ((a₁ : ZMod m).val : ℂ) = (m : ℂ) * (q₀ : ℂ) := by exact_mod_cast hq₀
  have hq₁C : (a₂ : ℂ) - ((a₂ : ZMod m).val : ℂ) = (m : ℂ) * (q₁ : ℂ) := by exact_mod_cast hq₁
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hm]
  linear_combination (ω₁ : ℂ) * hq₀C + ((ω₁ : ℂ) * (τ : ℂ)) * hq₁C

theorem divPt3_eq_add_torsionHom (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] (a₁ a₂ : ℤ) :
    D.divPt3 m a₁ a₂ =
      D.divPt3 m 0 0 + (D.torsionHom m ![(a₁ : ZMod m), (a₂ : ZMod m)]).1 := by
  apply qbarToComplexPoint_injective A B
  rw [map_add, D.qbarToComplexPoint_divPt3, D.qbarToComplexPoint_divPt3,
    D.qbarToComplexPoint_torsionHom]
  let φ := ellipticParamAddHom hω₁ τ hA_τ hB_τ
  change φ _ = φ _ + φ _
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
  rw [ellipticParamPoint_eq_zero_iff]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  obtain ⟨q₀, hq₀⟩ : (m : ℤ) ∣ a₁ - ((a₁ : ZMod m).val : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
    push_cast; simp
  obtain ⟨q₁, hq₁⟩ : (m : ℤ) ∣ a₂ - ((a₂ : ZMod m).val : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
    push_cast; simp
  refine ⟨q₀, q₁, ?_⟩
  have hq₀C : (a₁ : ℂ) - ((a₁ : ZMod m).val : ℂ) = (m : ℂ) * (q₀ : ℂ) := by exact_mod_cast hq₀
  have hq₁C : (a₂ : ℂ) - ((a₂ : ZMod m).val : ℂ) = (m : ℂ) * (q₁ : ℂ) := by exact_mod_cast hq₁
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hm]
  linear_combination (ω₁ : ℂ) * hq₀C + ((ω₁ : ℂ) * (τ : ℂ)) * hq₁C

end DivisionAndTorsion

end AnalyticPointData
theorem neg_one_add_sq_zero_pow {R : Type*} [Ring R] {C : R} (hC2 : C * C = 0) :
    ∀ m : ℕ, (-1 + C) ^ m = (-1 : R) ^ m * (1 - (m : R) * C)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, neg_one_add_sq_zero_pow hC2 m, mul_assoc]
    have hstep : (1 - (m : R) * C) * (-1 + C) = (-1 : R) * (1 - ((m + 1 : ℕ) : R) * C) := by
      rw [mul_add, mul_neg, mul_one, sub_mul, one_mul, mul_assoc, hC2, mul_zero, sub_zero,
        neg_one_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      abel
    rw [hstep, ← mul_assoc, ← pow_succ]

theorem matrix_map_pow_ringHom {ι R₁ R₂ : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R₁] [CommRing R₂] (φ : R₁ →+* R₂) (A : Matrix ι ι R₁) :
    ∀ m : ℕ, (A ^ m).map φ = (A.map φ) ^ m
  | 0 => by ext i j; by_cases h : i = j <;> simp [h]
  | m + 1 => by
    rw [pow_succ, Matrix.map_mul, matrix_map_pow_ringHom φ A m, pow_succ]

/-- Prime-power level `ellLvl ℓ 0 = ℓ` (definitionally!), `ellLvl ℓ (n + 1) = ellLvl ℓ n * ℓ`. -/
abbrev ellLvl (ℓ : ℕ) : ℕ → ℕ
  | 0 => ℓ
  | n + 1 => ellLvl ℓ n * ℓ

@[simp] theorem ellLvl_zero (ℓ : ℕ) : ellLvl ℓ 0 = ℓ := rfl

@[simp] theorem ellLvl_succ (ℓ n : ℕ) : ellLvl ℓ (n + 1) = ellLvl ℓ n * ℓ := rfl

theorem ellLvl_eq_pow (ℓ : ℕ) : ∀ n : ℕ, ellLvl ℓ n = ℓ ^ (n + 1)
  | 0 => by simp [ellLvl]
  | n + 1 => by rw [ellLvl_succ, ellLvl_eq_pow ℓ n, ← pow_succ]

theorem ellLvl_ne_zero {ℓ : ℕ} (h : ℓ ≠ 0) : ∀ n : ℕ, ellLvl ℓ n ≠ 0
  | 0 => h
  | n + 1 => mul_ne_zero (ellLvl_ne_zero h n) h

instance instNeZeroEllLvl {ℓ : ℕ} [NeZero ℓ] (n : ℕ) : NeZero (ellLvl ℓ n) :=
  ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩

theorem ellLvl_pos {ℓ : ℕ} (h : 0 < ℓ) (n : ℕ) : 0 < ellLvl ℓ n := by
  rw [ellLvl_eq_pow]; exact pow_pos h (n + 1)

theorem ellLvl_dvd_succ (ℓ n : ℕ) : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) :=
  dvd_mul_right _ _

theorem ellLvl_dvd_zero (ℓ : ℕ) : ∀ n : ℕ, ℓ ∣ ellLvl ℓ n
  | 0 => dvd_rfl
  | n + 1 => dvd_mul_of_dvd_left (ellLvl_dvd_zero ℓ n) ℓ

theorem ellLvl_dvd_sq (ℓ n : ℕ) : ellLvl ℓ (n + 1) ∣ ellLvl ℓ n * ellLvl ℓ n := by
  rw [ellLvl_succ]
  exact Nat.mul_dvd_mul_left (ellLvl ℓ n) (ellLvl_dvd_zero ℓ n)

/-- Odd-prime-power `-I₂` lift in `Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ n))`:
if `M 0 = -1` mod `ℓ` and `M (n + 1)` reduces to `M n` mod `ellLvl ℓ n`, then
`(M n) ^ (ℓ ^ n) = -1` for every `n : ℕ`. -/
theorem neg_one_pow_lift_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : 2 < ℓ)
    (M : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ n)))
    (hM0 : M 0 = -1)
    (hM_compat : ∀ n : ℕ,
      (M (n + 1)).map (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) = M n) :
    ∀ n : ℕ, (M n) ^ (ℓ ^ n) = -1
  | 0 => by rw [pow_zero, pow_one, hM0]
  | n + 1 => by
    have ih := neg_one_pow_lift_prime_pow hℓ hℓ_odd M hM0 hM_compat n
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let φ := ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))
    set B : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ (n + 1))) := (M (n + 1)) ^ (ℓ ^ n)
    set C : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ (n + 1))) := B + 1
    have hB_map : B.map φ = -1 := by
      dsimp [B]
      rw [matrix_map_pow_ringHom φ (M (n + 1)) (ℓ ^ n), hM_compat n, ih]
    have hC_map : C.map φ = 0 := by
      ext i j
      have hb : φ (B i j) = (-1 : Matrix (Fin 2) (Fin 2) _) i j :=
        congrFun (congrFun hB_map i) j
      change φ (B i j + (1 : Matrix (Fin 2) (Fin 2) _) i j) = 0
      rw [map_add, hb]
      fin_cases i <;> fin_cases j <;> simp
    have hC_factor : ∃ D : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ (n + 1))),
        C = ((ellLvl ℓ n : ℕ) : ZMod (ellLvl ℓ (n + 1))) • D := by
      have hdvd : ∀ i j : Fin 2, ellLvl ℓ n ∣ (C i j).val := by
        intro i j
        have hij : φ (C i j) = 0 := congrFun (congrFun hC_map i) j
        change (C i j).cast = (0 : ZMod (ellLvl ℓ n)) at hij
        rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hij
        exact hij
      refine ⟨fun i j ↦ (((C i j).val / ellLvl ℓ n : ℕ) : ZMod (ellLvl ℓ (n + 1))), ?_⟩
      ext i j
      change C i j = ((ellLvl ℓ n : ℕ) : ZMod (ellLvl ℓ (n + 1))) *
        (((C i j).val / ellLvl ℓ n : ℕ) : ZMod (ellLvl ℓ (n + 1)))
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (hdvd i j), ZMod.natCast_zmod_val]
    obtain ⟨D, hCD⟩ := hC_factor
    have hC2 : C * C = 0 := by
      rw [hCD, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Nat.cast_mul]
      have hzero : ((ellLvl ℓ n * ellLvl ℓ n : ℕ) : ZMod (ellLvl ℓ (n + 1))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (ellLvl_dvd_sq ℓ n)
      rw [hzero, zero_smul]
    have hℓC : ((ℓ : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ (n + 1)))) * C = 0 := by
      have hnat_eq : ∀ k : ℕ, ((k : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ (n + 1)))) =
          (k : ZMod (ellLvl ℓ (n + 1))) •
            (1 : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ (n + 1)))) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.cast_succ, ih, Nat.cast_succ, add_smul, one_smul]
      rw [hnat_eq ℓ, Matrix.smul_mul, one_mul, hCD, smul_smul, ← Nat.cast_mul,
        mul_comm ℓ (ellLvl ℓ n), ← ellLvl_succ]
      have hzero : ((ellLvl ℓ (n + 1) : ℕ) : ZMod (ellLvl ℓ (n + 1))) = 0 := ZMod.natCast_self _
      rw [hzero, zero_smul]
    have hB_eq : B = -1 + C := by dsimp [C]; abel
    have hpow_split : (M (n + 1)) ^ (ℓ ^ (n + 1)) = B ^ ℓ := by
      dsimp [B]
      rw [pow_succ, pow_mul]
    rw [hpow_split, hB_eq, neg_one_add_sq_zero_pow hC2 ℓ, hℓC, sub_zero, mul_one]
    exact (hℓ.odd_of_ne_two (by omega)).neg_one_pow

theorem shortBaseChange_nonsingular_of_algHom_injective {A B : ℤ}
    {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (f : K →ₐ[ℚ] L) {xK yK : K} {xL yL : L}
    (hx : f xK = xL) (hy : f yK = yL)
    (hnsL :
      (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine L).Nonsingular xL yL) :
    (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine K).Nonsingular xK yK := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff] at hnsL ⊢
  simp only [Affine.baseChange_a₁, Affine.baseChange_a₂, Affine.baseChange_a₃,
    Affine.baseChange_a₄, Affine.baseChange_a₆, shortWeierstrassCurve, map_zero,
    map_intCast] at hnsL ⊢
  rw [← hx, ← hy] at hnsL
  refine ⟨?_, ?_⟩
  · apply f.injective
    simp only [map_add, map_mul, map_pow, map_intCast, map_zero]
    exact hnsL.1
  · rcases hnsL.2 with hdx | hdy
    · left; intro h0; apply hdx
      have hc := congrArg f h0
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_intCast, map_zero] at hc
      exact hc
    · right; intro h0; apply hdy
      have hc := congrArg f h0
      simp only [map_add, map_mul, map_ofNat, map_zero] at hc
      exact hc

/-- Analytic torsion bases `Ψ_an n` across all levels `ellLvl ℓ n = ℓ ^ (n + 1)` (`n : ℕ`),
transferred `SL(2, ZMod ℓ)` realization over `GK K_gauss`, level-reduction compatibility, and
`-I₂` power lift `σ₁ ^ (ℓ ^ n)` from an `SL(2, ZMod ℓ)`-open `p`-adic torsion basis `Ψ_p`. -/
theorem analyticTorsionEquiv_of_sl2
    {A B : ℤ} [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {S₀ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D₀ : AnalyticPointData A B hω₁ τ hA_τ hB_τ S₀)
    {ℓ : ℕ} (hℓ : ℓ.Prime) [NeZero ℓ] (hℓ_odd : 2 < ℓ)
    (Ψ_p : (Fin 2 → ZMod ℓ) ≃+
      torsionAddSubgroup
        (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar) ℓ)
    (hΨ_p_sl2 : ∀ s : SL(2, ZMod ℓ), ∃ σ ∈ GK K_gauss, galoisTorsionRep Ψ_p σ = sl2ToGL s) :
    ∃ (Ψ_an : ∀ n : ℕ,
        (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
          torsionAddSubgroup
            (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
            (ellLvl ℓ n)),
      (∀ n : ℕ, (Ψ_an n).toAddMonoidHom = D₀.torsionHom (ellLvl ℓ n)) ∧
      (∀ s : SL(2, ZMod ℓ), ∃ σ ∈ GK K_gauss, galoisTorsionRep (Ψ_an 0) σ = sl2ToGL s) ∧
      (∀ (σ : GQ) (n : ℕ),
        (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
          (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
        (galoisTorsionRep (Ψ_an n) σ).val) ∧
      ∃ σ₁ : GK K_gauss,
        (galoisTorsionRep (Ψ_an 0) (σ₁ : GQ)).val = -1 ∧
        ∀ n : ℕ, (galoisTorsionRep (Ψ_an n) ((σ₁ ^ (ℓ ^ n) : GK K_gauss) : GQ)).val = -1 := by
  classical
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  -- Step 1: Bijectivity of `D₀.torsionHom (ellLvl ℓ n)` for all `n : ℕ`.
  have hbij_1 : Function.Bijective (D₀.torsionHom ℓ) := by
    have hinj_comp : Function.Injective (Ψ_p.symm.toAddMonoidHom.comp (D₀.torsionHom ℓ)) :=
      Ψ_p.symm.injective.comp (D₀.torsionHom_injective ℓ)
    have hbij_comp : Function.Bijective (Ψ_p.symm.toAddMonoidHom.comp (D₀.torsionHom ℓ)) :=
      Finite.injective_iff_bijective.mp hinj_comp
    refine ⟨D₀.torsionHom_injective ℓ, fun P ↦ ?_⟩
    obtain ⟨v, hv⟩ := hbij_comp.2 (Ψ_p.symm P)
    exact ⟨v, Ψ_p.symm.injective hv⟩
  have hbij_all : ∀ n : ℕ, Function.Bijective (D₀.torsionHom (ellLvl ℓ n)) := by
    intro n
    induction n with
    | zero => exact hbij_1
    | succ n ih =>
      refine ⟨D₀.torsionHom_injective (ellLvl ℓ (n + 1)), ?_⟩
      rintro ⟨P, hP⟩
      have hℓP_tors : ℓ • P ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar)
          (ellLvl ℓ n) := by
        change (ellLvl ℓ n) • (ℓ • P) = 0
        rw [← mul_nsmul', ← ellLvl_succ]
        exact hP
      obtain ⟨v, hv⟩ := ih.2 ⟨ℓ • P, hℓP_tors⟩
      let w : Fin 2 → ZMod (ellLvl ℓ (n + 1)) := fun j ↦ ((v j).val : ZMod (ellLvl ℓ (n + 1)))
      have hdvd_n : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
      have hquot_n : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
        Nat.mul_div_right ℓ (ellLvl_pos hℓ.pos n)
      have hℓw : ℓ • (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1 = ℓ • P := by
        have h1 := D₀.div_nsmul_torsionHom hdvd_n w
        rw [hquot_n] at h1
        rw [h1]
        have hcast_w : (fun j : Fin 2 ↦ (w j).cast) = v := by
          ext j; dsimp [w]; rw [ZMod.cast_natCast hdvd_n, ZMod.natCast_zmod_val]
        rw [hcast_w, hv]
      have hdiff_tors : P - (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1 ∈
          torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ := by
        change ℓ • (P - (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1) = 0
        have hsub_add : P = (P - (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1) +
            (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1 := by abel
        have hadd := congrArg (fun X ↦ ℓ • X) hsub_add
        rw [nsmul_add, ← hℓw] at hadd
        exact add_right_cancel (hadd.symm.trans (zero_add _).symm)
      obtain ⟨u, hu⟩ := hbij_1.2 ⟨P - (D₀.torsionHom (ellLvl ℓ (n + 1)) w).1, hdiff_tors⟩
      have hdvd_1 : ℓ ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_zero ℓ (n + 1)
      let w' : Fin 2 → ZMod (ellLvl ℓ (n + 1)) :=
        fun j ↦ ((ellLvl ℓ (n + 1) / ℓ : ℕ) : ZMod (ellLvl ℓ (n + 1))) *
          ((u j).val : ZMod (ellLvl ℓ (n + 1)))
      refine ⟨w + w', Subtype.ext ?_⟩
      rw [map_add, AddSubgroup.coe_add, D₀.torsionHom_mul_quot hdvd_1 u, hu]
      dsimp; abel
  let Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) :=
    fun n ↦ AddEquiv.ofBijective (D₀.torsionHom (ellLvl ℓ n)) (hbij_all n)
  have hΨ_an_hom : ∀ n : ℕ, (Ψ_an n).toAddMonoidHom = D₀.torsionHom (ellLvl ℓ n) :=
    fun _ ↦ rfl
  -- Step 2: Transfer `SL(2, ZMod ℓ)` from `Ψ_p` to `Ψ_an 0`.
  have hΨ_an0_sl2 : ∀ s : SL(2, ZMod ℓ),
      ∃ σ ∈ GK K_gauss, galoisTorsionRep (Ψ_an 0) σ = sl2ToGL s := by
    intro s
    let e_chg : (Fin 2 → ZMod ℓ) ≃+ (Fin 2 → ZMod ℓ) :=
      Ψ_p.trans (Ψ_an 0).symm
    let C_gl : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) := addEquivToGL e_chg
    have hconj_rep : ∀ σ : GQ,
        (galoisTorsionRep (Ψ_an 0) σ).val =
          C_gl.val * (galoisTorsionRep Ψ_p σ).val * (C_gl⁻¹).val := by
      intro σ
      ext a b
      have hmv1 : (galoisTorsionRep (Ψ_an 0) σ).val.mulVec (Pi.single b 1) =
          (C_gl.val * (galoisTorsionRep Ψ_p σ).val * (C_gl⁻¹).val).mulVec (Pi.single b 1) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hC_inv : (C_gl⁻¹).val.mulVec (Pi.single b 1) = e_chg.symm (Pi.single b 1) :=
          addEndToMatrix_mulVec e_chg.symm.toAddMonoidHom (Pi.single b 1)
        rw [hC_inv]
        set w₀ := e_chg.symm (Pi.single b 1)
        have hΨp_w₀ : (Ψ_p w₀).1 = (Ψ_an 0 (Pi.single b 1)).1 := by
          dsimp [w₀, e_chg]
          rw [Ψ_p.apply_symm_apply]
        set w₁ := (galoisTorsionRep Ψ_p σ).val.mulVec w₀
        have hw₁ : Point.map σ.toAlgHom (Ψ_p w₀).1 = (Ψ_p w₁).1 :=
          (galoisTorsionRep_mulVec_iff Ψ_p σ w₀ w₁).mp rfl
        have hC_w₁ : C_gl.val.mulVec w₁ = (Ψ_an 0).symm (Ψ_p w₁) :=
          addEndToMatrix_mulVec e_chg.toAddMonoidHom w₁
        rw [hC_w₁]
        apply (galoisTorsionRep_mulVec_iff (Ψ_an 0) σ (Pi.single b 1) _).mpr
        rw [(Ψ_an 0).apply_symm_apply]
        change Point.map σ.toAlgHom (Ψ_an 0 (Pi.single b 1)).1 = (Ψ_p w₁).1
        rwa [← hΨp_w₀]
      simpa [Matrix.mulVec_single_one] using congrFun hmv1 a
    let s' : SL(2, ZMod ℓ) :=
      ⟨(C_gl⁻¹).val * s.1 * C_gl.val, by
        rw [Matrix.det_mul, Matrix.det_mul, s.2, mul_one, ← Matrix.det_mul,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]⟩
    obtain ⟨σ, hσ_GK, hσ_rep⟩ := hΨ_p_sl2 s'
    refine ⟨σ, hσ_GK, Units.ext ?_⟩
    rw [hconj_rep σ, hσ_rep]
    change C_gl.val * ((C_gl⁻¹).val * s.1 * C_gl.val) * (C_gl⁻¹).val = s.1
    have hCC : C_gl.val * (C_gl⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc C_gl.val * ((C_gl⁻¹).val * s.1 * C_gl.val) * (C_gl⁻¹).val
        = (C_gl.val * (C_gl⁻¹).val) * s.1 * (C_gl.val * (C_gl⁻¹).val) := by
            simp only [Matrix.mul_assoc]
      _ = s.1 := by rw [hCC, Matrix.one_mul, Matrix.mul_one]
  -- Pick `σ₁ ∈ GK K_gauss` acting as `-I₂` on `E[ℓ]`:
  let negI_sl2 : SL(2, ZMod ℓ) := ⟨-1, by
    have hneg : (-1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = !![(-1 : ZMod ℓ), 0; 0, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hneg, Matrix.det_fin_two]
    simp⟩
  obtain ⟨σ₁_gq, hσ₁_mem, hσ₁_rep0⟩ := hΨ_an0_sl2 negI_sl2
  let σ₁ : GK K_gauss := ⟨σ₁_gq, hσ₁_mem⟩
  have hσ₁_0 : (galoisTorsionRep (Ψ_an 0) (σ₁ : GQ)).val = -1 := by
    change (galoisTorsionRep (Ψ_an 0) σ₁_gq).val = -1
    rw [hσ₁_rep0]; rfl
  -- Compatibility of `galoisTorsionRep (Ψ_an n)` across levels `n + 1 → n`:
  have hrep_compat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val := by
    intro σ n
    let φ := ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))
    have hdvd : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
    have hquot : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
      Nat.mul_div_right ℓ (ellLvl_pos hℓ.pos n)
    ext a b
    set col_b := (galoisTorsionRep (Ψ_an (n + 1)) σ).val.mulVec (Pi.single b 1)
    have hpt_hi : Point.map σ.toAlgHom (Ψ_an (n + 1) (Pi.single b 1)).1 =
        (Ψ_an (n + 1) col_b).1 :=
      (galoisTorsionRep_mulVec_iff (Ψ_an (n + 1)) σ (Pi.single b 1) col_b).mp rfl
    have hpt_lo := congrArg (fun P ↦ ℓ • P) hpt_hi
    rw [← map_nsmul] at hpt_lo
    have hlhs : ℓ • (Ψ_an (n + 1) (Pi.single b 1)).1 = (Ψ_an n (Pi.single b 1)).1 := by
      have h1 := D₀.div_nsmul_torsionHom hdvd (Pi.single b (1 : ZMod (ellLvl ℓ (n + 1))))
      rw [hquot] at h1
      refine h1.trans (congrArg Subtype.val (congrArg (D₀.torsionHom (ellLvl ℓ n)) ?_))
      ext j; by_cases hj : j = b <;> simp [hj]
    have hrhs : ℓ • (Ψ_an (n + 1) col_b).1 = (Ψ_an n (fun j ↦ φ (col_b j))).1 := by
      have h1 := D₀.div_nsmul_torsionHom hdvd col_b
      rwa [hquot] at h1
    rw [hlhs, hrhs] at hpt_lo
    have hmv_lo := (galoisTorsionRep_mulVec_iff (Ψ_an n) σ (Pi.single b 1)
      (fun j ↦ φ (col_b j))).mpr hpt_lo
    have ha := congrFun hmv_lo a
    rw [Matrix.mulVec_single_one] at ha
    have hcol_a : col_b a = (galoisTorsionRep (Ψ_an (n + 1)) σ).val a b := by
      dsimp [col_b]; rw [Matrix.mulVec_single_one]; rfl
    change φ ((galoisTorsionRep (Ψ_an (n + 1)) σ).val a b) =
      (galoisTorsionRep (Ψ_an n) σ).val a b
    rw [← hcol_a]
    exact ha.symm
  have hσ₁_pow_negI : ∀ n : ℕ,
      (galoisTorsionRep (Ψ_an n) ((σ₁ ^ (ℓ ^ n) : GK K_gauss) : GQ)).val = -1 := by
    intro n
    have hpow := neg_one_pow_lift_prime_pow hℓ hℓ_odd
      (fun k ↦ (galoisTorsionRep (Ψ_an k) (σ₁ : GQ)).val)
      hσ₁_0 (hrep_compat (σ₁ : GQ)) n
    rw [Subgroup.coe_pow, map_pow, Units.val_pow_eq_pow_val]
    exact hpow
  exact ⟨Ψ_an, hΨ_an_hom, hΨ_an0_sl2, hrep_compat, σ₁, hσ₁_0, hσ₁_pow_negI⟩

/-- **Bashmakov–Sah Arbitrary-Level Kummer Target Realization Over `K_gauss = ℚ(i)`**:
Given analytic torsion bases `Ψ_an n` (`n : ℕ`), `SL(2, ZMod ℓ)` realization at level `0`,
level-reduction compatibility, `-I₂` power lifts `σ₁ ^ (ℓ ^ n)` (`ℓ ≥ 5` prime), and mod-`ℓ`
linear independence of `Q` in `E(K_gauss) / ℓ E(K_gauss)`, every torsion-shift tuple
`target : Fin r → (Fin 2 → ZMod (ellLvl ℓ n))` at level `ellLvl ℓ n = ℓ ^ (n + 1)` is realized by
some `h ∈ GK K_gauss` acting trivially on `E(qbar)[ellLvl ℓ n]`. -/
theorem bashmakov_sah_target_exists
    {A B : ℤ} [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {r : ℕ} (hr : 0 < r)
    {Q : Fin r → (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : ∀ i : Fin r, AnalyticPointData A B hω₁ τ hA_τ hB_τ (Q i))
    {ℓ : ℕ} (hℓ : ℓ.Prime) [NeZero ℓ] (hℓ_ge5 : 5 ≤ ℓ)
    (hQ_mod : ∀ (c : Fin r → ZMod ℓ)
        (R_K : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine K_gauss).Point),
        ∑ i : Fin r,
          (c i).val • toBaseChangePoint (shortWeierstrassCurve (A : ℚ) (B : ℚ)) K_gauss (Q i) =
          ℓ • R_K → c = 0)
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hΨ_an_hom : ∀ n : ℕ, (Ψ_an n).toAddMonoidHom = (D ⟨0, hr⟩).torsionHom (ellLvl ℓ n))
    (hΨ_an0_sl2 : ∀ s : SL(2, ZMod ℓ), ∃ σ ∈ GK K_gauss, galoisTorsionRep (Ψ_an 0) σ = sl2ToGL s)
    (hrep_compat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val)
    (σ₁ : GK K_gauss)
    (hσ₁_pow_negI : ∀ n : ℕ,
      (galoisTorsionRep (Ψ_an n) ((σ₁ ^ (ℓ ^ n) : GK K_gauss) : GQ)).val = -1) :
    ∀ (n : ℕ) (target : Fin r → (Fin 2 → ZMod (ellLvl ℓ n))),
      ∃ h : GK K_gauss,
        (∀ T ∈ torsionAddSubgroup
            (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
            (ellLvl ℓ n),
          Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
            (h : GQ).toAlgHom T = T) ∧
        (∀ i : Fin r,
          Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
              (h : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
            (D i).divPt (ellLvl ℓ n) + (Ψ_an n (target i)).1) := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let D₀ := D ⟨0, hr⟩
  have hΨ_apply : ∀ (m : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ m)),
      Ψ_an m v = D₀.torsionHom (ellLvl ℓ m) v :=
    fun m v ↦ DFunLike.congr_fun (hΨ_an_hom m) v
  -- Step 3: Kummer cocycle vector `kumVec n g : Fin r → (Fin 2 → ZMod (ellLvl ℓ n))`
  -- and subgroup `H_n = ker(ρ_{E, ellLvl ℓ n}) ≤ GK K_gauss`.
  let H_sub : ∀ n : ℕ, Subgroup (GK K_gauss) := fun n ↦
    ((galoisTorsionRep (Ψ_an n)).comp (GK K_gauss).subtype).ker
  have hdiv_shift_tors : ∀ (n : ℕ) (g : GQ) (i : Fin r),
      Point.map (W' := E.toAffine) g.toAlgHom ((D i).divPt (ellLvl ℓ n)) -
        (D i).divPt (ellLvl ℓ n) ∈
      torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) := by
    intro n g i
    change (ellLvl ℓ n) • (Point.map g.toAlgHom ((D i).divPt (ellLvl ℓ n)) -
      (D i).divPt (ellLvl ℓ n)) = 0
    have h1 : (ellLvl ℓ n) • Point.map g.toAlgHom ((D i).divPt (ellLvl ℓ n)) =
        (ellLvl ℓ n) • (D i).divPt (ellLvl ℓ n) := by
      rw [← map_nsmul, (D i).nsmul_divPt, point_map_toBaseChangePoint E g.toAlgHom (Q i)]
    have hsub_add : Point.map g.toAlgHom ((D i).divPt (ellLvl ℓ n)) =
        (Point.map g.toAlgHom ((D i).divPt (ellLvl ℓ n)) - (D i).divPt (ellLvl ℓ n)) +
          (D i).divPt (ellLvl ℓ n) := by abel
    have h2 := congrArg (fun X ↦ (ellLvl ℓ n) • X) hsub_add
    rw [nsmul_add, h1] at h2
    exact add_right_cancel (h2.symm.trans (zero_add _).symm)
  let kumVec : ∀ (n : ℕ), GK K_gauss → Fin r → (Fin 2 → ZMod (ellLvl ℓ n)) :=
    fun n g i ↦
      (Ψ_an n).symm ⟨Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) -
        (D i).divPt (ellLvl ℓ n), hdiv_shift_tors n (g : GQ) i⟩
  have hkumVec_spec : ∀ (n : ℕ) (g : GK K_gauss) (i : Fin r),
      Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
        (D i).divPt (ellLvl ℓ n) + (Ψ_an n (kumVec n g i)).1 := by
    intro n g i
    dsimp [kumVec]
    rw [(Ψ_an n).apply_symm_apply]
    dsimp; abel
  have hH_fix_tors : ∀ (n : ℕ) {h : GK K_gauss}, h ∈ H_sub n →
      ∀ T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n),
        Point.map (W' := E.toAffine) (h : GQ).toAlgHom T = T := by
    intro n h hh T hT
    obtain ⟨v, hv⟩ := (Ψ_an n).surjective ⟨T, hT⟩
    have hv1 : (Ψ_an n v).1 = T := congrArg Subtype.val hv
    rw [← hv1]
    apply (galoisTorsionRep_mulVec_iff (Ψ_an n) (h : GQ) v v).mp
    have hrep1 : galoisTorsionRep (Ψ_an n) (h : GQ) = 1 := hh
    rw [hrep1]; simp
  have hH_desc : ∀ {k m : ℕ}, k ≤ m → ∀ {g : GK K_gauss}, g ∈ H_sub m → g ∈ H_sub k := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact fun hg ↦ hg
    | succ m _ ihm =>
      intro g hg
      apply ihm
      change galoisTorsionRep (Ψ_an m) (g : GQ) = 1
      apply Units.ext
      rw [← hrep_compat (g : GQ) m]
      have hm1 : (galoisTorsionRep (Ψ_an (m + 1)) (g : GQ)).val = 1 :=
        congrArg Units.val (hg : galoisTorsionRep (Ψ_an (m + 1)) (g : GQ) = 1)
      rw [hm1]
      ext a' b'
      let φ := ZMod.castHom (ellLvl_dvd_succ ℓ m) (ZMod (ellLvl ℓ m))
      change φ ((1 : Matrix (Fin 2) (Fin 2) _) a' b') = (1 : Matrix (Fin 2) (Fin 2) _) a' b'
      by_cases hab : a' = b'
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
  have hH_le_0 : ∀ (n : ℕ) {h : GK K_gauss}, h ∈ H_sub n → h ∈ H_sub 0 :=
    fun n _ hh ↦ hH_desc (Nat.zero_le n) hh
  have hkumVec_cocycle : ∀ (n : ℕ) (g₁' g₂' : GK K_gauss) (i : Fin r),
      kumVec n (g₁' * g₂') i =
        kumVec n g₁' i +
          (galoisTorsionRep (Ψ_an n) (g₁' : GQ)).val.mulVec (kumVec n g₂' i) := by
    intro n g₁' g₂' i
    apply (Ψ_an n).injective
    apply Subtype.ext
    rw [map_add, AddSubgroup.coe_add]
    have hact : Point.map (W' := E.toAffine) ((g₁' * g₂' : GK K_gauss) : GQ).toAlgHom
        ((D i).divPt (ellLvl ℓ n)) =
        Point.map (g₁' : GQ).toAlgHom
          (Point.map (g₂' : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n))) := by
      set P₀ := (D i).divPt (ellLvl ℓ n)
      cases P₀ with
      | zero =>
        change Point.map ((g₁' * g₂' : GK K_gauss) : GQ).toAlgHom 0 =
          Point.map (g₁' : GQ).toAlgHom (Point.map (g₂' : GQ).toAlgHom 0)
        rw [Point.map_zero, Point.map_zero, Point.map_zero]
      | some x y hns =>
        rw [Point.map_some, Point.map_some, Point.map_some]; rfl
    have hmv : Point.map (g₁' : GQ).toAlgHom (Ψ_an n (kumVec n g₂' i)).1 =
        (Ψ_an n ((galoisTorsionRep (Ψ_an n) (g₁' : GQ)).val.mulVec (kumVec n g₂' i))).1 :=
      (galoisTorsionRep_mulVec_iff (Ψ_an n) (g₁' : GQ) (kumVec n g₂' i) _).mp rfl
    have h1 := hkumVec_spec n (g₁' * g₂') i
    rw [hact, hkumVec_spec n g₂' i, map_add, hkumVec_spec n g₁' i, hmv] at h1
    calc (Ψ_an n (kumVec n (g₁' * g₂') i)).1
        = ((D i).divPt (ellLvl ℓ n) + (Ψ_an n (kumVec n (g₁' * g₂') i)).1) -
            (D i).divPt (ellLvl ℓ n) := by abel
      _ = ((D i).divPt (ellLvl ℓ n) + (Ψ_an n (kumVec n g₁' i)).1 +
            (Ψ_an n ((galoisTorsionRep (Ψ_an n) (g₁' : GQ)).val.mulVec (kumVec n g₂' i))).1) -
            (D i).divPt (ellLvl ℓ n) := by rw [← h1]
      _ = _ := by abel
  have hkumVec_H_add : ∀ (n : ℕ) {h₁ : GK K_gauss} (h₂ : GK K_gauss), h₁ ∈ H_sub n →
      kumVec n (h₁ * h₂) = kumVec n h₁ + kumVec n h₂ := by
    intro n h₁ h₂ hh₁
    ext i j
    have hc := hkumVec_cocycle n h₁ h₂ i
    have hr1 : (galoisTorsionRep (Ψ_an n) (h₁ : GQ)).val = 1 :=
      congrArg Units.val (hh₁ : galoisTorsionRep (Ψ_an n) (h₁ : GQ) = 1)
    rw [hr1, Matrix.one_mulVec] at hc
    exact congrFun hc j
  have hkumVec_one : ∀ n : ℕ, kumVec n 1 = 0 := by
    intro n
    have h := hkumVec_H_add n 1 (H_sub n).one_mem
    rw [mul_one] at h
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  have hkumVec_H_pow : ∀ (n : ℕ) {h : GK K_gauss}, h ∈ H_sub n → ∀ m : ℕ,
      kumVec n (h ^ m) = m • kumVec n h := by
    intro n h hh m
    induction m with
    | zero => rw [pow_zero, zero_nsmul, hkumVec_one]
    | succ m ihm =>
      rw [pow_succ', hkumVec_H_add n (h ^ m) hh, ihm, succ_nsmul']
  have hkumVec_compat : ∀ (n : ℕ) (g : GK K_gauss) (i : Fin r) (j : Fin 2),
      (kumVec (n + 1) g i j).cast = kumVec n g i j := by
    intro n g i j
    have hdvd : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
    have hquot : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
      Nat.mul_div_right ℓ (ellLvl_pos hℓ.pos n)
    have hhi := congrArg (fun P ↦ ℓ • P) (hkumVec_spec (n + 1) g i)
    have hdiv_lo : ℓ • (D i).divPt (ellLvl ℓ (n + 1)) = (D i).divPt (ellLvl ℓ n) := by
      have h1 := (D i).div_nsmul_divPt hdvd
      rwa [hquot] at h1
    have htors_lo : ℓ • (Ψ_an (n + 1) (kumVec (n + 1) g i)).1 =
        (Ψ_an n (fun b ↦ (kumVec (n + 1) g i b).cast)).1 := by
      have h1 := D₀.div_nsmul_torsionHom hdvd (kumVec (n + 1) g i)
      rw [hquot] at h1
      rwa [hΨ_apply (n + 1), hΨ_apply n]
    rw [← map_nsmul, nsmul_add, hdiv_lo, htors_lo, hkumVec_spec n g i] at hhi
    have heq_pt : (Ψ_an n (kumVec n g i)).1 =
        (Ψ_an n (fun b ↦ (kumVec (n + 1) g i b).cast)).1 :=
      add_left_cancel hhi
    have heq_vec : kumVec n g i = fun b ↦ (kumVec (n + 1) g i b).cast :=
      (Ψ_an n).injective (Subtype.ext heq_pt)
    exact (congrFun heq_vec j).symm
  -- Step 4: Level-1 surjectivity `kumVec 0 '' H_sub n = Set.univ` for EVERY `n : ℕ`.
  have hsurj_level0 : ∀ n : ℕ,
      ∀ target : Fin r → (Fin 2 → ZMod ℓ), ∃ h ∈ H_sub n, kumVec 0 h = target := by
    intro n
    let W_n : Submodule (ZMod ℓ) (Fin r → Fin 2 → ZMod ℓ) :=
      { carrier := kumVec 0 '' (H_sub n : Set (GK K_gauss))
        zero_mem' := ⟨1, (H_sub n).one_mem, hkumVec_one 0⟩
        add_mem' := by
          rintro _ _ ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, rfl⟩
          exact ⟨h₁ * h₂, (H_sub n).mul_mem hh₁ hh₂,
            hkumVec_H_add 0 h₂ (hH_le_0 n hh₁)⟩
        smul_mem' := by
          rintro c _ ⟨h, hh, rfl⟩
          refine ⟨h ^ c.val, (H_sub n).pow_mem hh c.val, ?_⟩
          rw [hkumVec_H_pow 0 (hH_le_0 n hh) c.val]
          ext i j
          simp [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] }
    have hW_sl2 : ∀ (s : SL(2, ZMod ℓ)) {w : Fin r → Fin 2 → ZMod ℓ}, w ∈ W_n →
        (fun i ↦ s.1.mulVec (w i)) ∈ W_n := by
      rintro s _ ⟨h, hh, rfl⟩
      obtain ⟨σ_gq, hσ_mem, hσ_rep⟩ := hΨ_an0_sl2 s
      let σ : GK K_gauss := ⟨σ_gq, hσ_mem⟩
      have hconj_mem : σ * h * σ⁻¹ ∈ H_sub n := by
        change galoisTorsionRep (Ψ_an n) (((σ * h * σ⁻¹ : GK K_gauss) : GQ)) = 1
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv]
        have hh1 : galoisTorsionRep (Ψ_an n) (h : GQ) = 1 := hh
        rw [hh1, mul_one, mul_inv_cancel]
      refine ⟨σ * h * σ⁻¹, hconj_mem, ?_⟩
      ext i j
      have hc1 := hkumVec_cocycle 0 (σ * h) (σ⁻¹) i
      have hc2 := hkumVec_cocycle 0 σ h i
      have hh0 : (galoisTorsionRep (Ψ_an 0) (h : GQ)).val = 1 :=
        congrArg Units.val (hH_le_0 n hh : galoisTorsionRep (Ψ_an 0) (h : GQ) = 1)
      have hc_inv := hkumVec_cocycle 0 σ (σ⁻¹) i
      rw [mul_inv_cancel, hkumVec_one 0] at hc_inv
      have hsum0 : kumVec 0 σ i +
          (galoisTorsionRep (Ψ_an 0) (σ : GQ)).val.mulVec (kumVec 0 (σ⁻¹) i) = 0 := hc_inv.symm
      rw [Subgroup.coe_mul, map_mul, Units.val_mul, hh0, Matrix.mul_one, hc2,
        add_right_comm, hsum0, zero_add] at hc1
      have hs_eq : (galoisTorsionRep (Ψ_an 0) (σ : GQ)).val = s.1 := by
        change (galoisTorsionRep (Ψ_an 0) σ_gq).val = s.1
        rw [hσ_rep]; rfl
      rw [hs_eq] at hc1
      exact congrFun hc1 j
    suffices htop : W_n = ⊤ by
      intro target
      have hmem : target ∈ W_n := htop ▸ Submodule.mem_top
      exact hmem
    by_contra hne_top
    have hnt : Nontrivial ((Fin r → Fin 2 → ZMod ℓ) ⧸ W_n) :=
      Submodule.Quotient.nontrivial_iff.mpr hne_top
    obtain ⟨x_q, hx_q⟩ := exists_ne (0 : (Fin r → Fin 2 → ZMod ℓ) ⧸ W_n)
    let b_q := Module.Free.chooseBasis (ZMod ℓ) ((Fin r → Fin 2 → ZMod ℓ) ⧸ W_n)
    have hrepr_ne0 : b_q.repr x_q ≠ 0 := fun h0 ↦
      hx_q (b_q.repr.injective (h0.trans (map_zero _).symm))
    obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hrepr_ne0
    let φ_quot : ((Fin r → Fin 2 → ZMod ℓ) ⧸ W_n) →ₗ[ZMod ℓ] ZMod ℓ :=
      (Finsupp.lapply idx).comp b_q.repr.toLinearMap
    let φ_lin : (Fin r → Fin 2 → ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := φ_quot.comp (Submodule.mkQ W_n)
    obtain ⟨v₀, hv₀_mk⟩ := Submodule.Quotient.mk_surjective W_n x_q
    have hφ_v₀ : φ_lin v₀ ≠ 0 := by
      change (b_q.repr (Submodule.Quotient.mk v₀)) idx ≠ 0
      rw [hv₀_mk]; exact hidx
    have hφ_W : ∀ w ∈ W_n, φ_lin w = 0 := by
      intro w hw
      change φ_quot (Submodule.Quotient.mk w) = 0
      rw [(Submodule.Quotient.mk_eq_zero W_n).mpr hw, map_zero]
    let e_basis (i : Fin r) (b : Fin 2) : Fin r → Fin 2 → ZMod ℓ :=
      fun i' b' ↦ if i' = i ∧ b' = b then 1 else 0
    let a : Fin r → (Fin 2 → ZMod ℓ) := fun i b ↦ φ_lin (e_basis i b)
    have hφ_expand : ∀ w : Fin r → Fin 2 → ZMod ℓ,
        φ_lin w = ∑ i : Fin r, (a i 0 * w i 0 + a i 1 * w i 1) := by
      intro w
      have hw_eq : w = ∑ i : Fin r,
          (w i 0 • e_basis i 0 + w i 1 • e_basis i 1) := by
        ext i b
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · fin_cases b <;> simp [e_basis]
        · intro i' _ hi'; simp [e_basis, hi'.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      conv_lhs => rw [hw_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (w i 0),
        mul_comm (w i 1)]
    have ha_ne0 : ∃ i : Fin r, a i 0 ≠ 0 ∨ a i 1 ≠ 0 := by
      by_contra h_all0
      simp only [not_exists, not_or, Classical.not_not] at h_all0
      apply hφ_v₀
      rw [hφ_expand]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [(h_all0 i).1, (h_all0 i).2, zero_mul, zero_mul, add_zero]
    have h2_ne0 : (2 : ZMod ℓ) ≠ 0 := by
      change ((2 : ℕ) : ZMod ℓ) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have h3_ne0 : (3 : ZMod ℓ) ≠ 0 := by
      change ((3 : ℕ) : ZMod ℓ) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    let t_2 : SL(2, ZMod ℓ) := ⟨!![(2 : ZMod ℓ), 0; 0, (2 : ZMod ℓ)⁻¹], by
      rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ h2_ne0]⟩
    let u_swap : SL(2, ZMod ℓ) := ⟨!![(0 : ZMod ℓ), -1; 1, 0], by
      rw [Matrix.det_fin_two]; simp⟩
    have hsplit_W : ∀ w ∈ W_n,
        (∑ i : Fin r, a i 0 * w i 0 = 0) ∧ (∑ i : Fin r, a i 1 * w i 1 = 0) := by
      intro w hw
      have hw0 := hφ_W w hw
      rw [hφ_expand] at hw0
      have htw := hφ_W _ (hW_sl2 t_2 hw)
      rw [hφ_expand] at htw
      have htw_simp : (∑ i : Fin r,
          (a i 0 * (t_2.1.mulVec (w i) 0) + a i 1 * (t_2.1.mulVec (w i) 1))) =
          (2 : ZMod ℓ) * (∑ i : Fin r, a i 0 * w i 0) +
            (2 : ZMod ℓ)⁻¹ * (∑ i : Fin r, a i 1 * w i 1) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [t_2]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [htw_simp] at htw
      have hsum_add : (∑ i : Fin r, a i 0 * w i 0) + (∑ i : Fin r, a i 1 * w i 1) = 0 := by
        rw [← Finset.sum_add_distrib]; exact hw0
      have h3 : (3 : ZMod ℓ) * (∑ i : Fin r, a i 0 * w i 0) = 0 := by
        have hmul2 : (2 : ZMod ℓ) * ((2 : ZMod ℓ) * (∑ i : Fin r, a i 0 * w i 0) +
            (2 : ZMod ℓ)⁻¹ * (∑ i : Fin r, a i 1 * w i 1)) = 0 := by
          rw [htw, mul_zero]
        have h2inv : (2 : ZMod ℓ) * ((2 : ZMod ℓ)⁻¹ * (∑ i : Fin r, a i 1 * w i 1)) =
            ∑ i : Fin r, a i 1 * w i 1 := by
          rw [← mul_assoc, mul_inv_cancel₀ h2_ne0, one_mul]
        rw [mul_add, h2inv] at hmul2
        have hsub : (2 : ZMod ℓ) * ((2 : ZMod ℓ) * ∑ i : Fin r, a i 0 * w i 0) -
            ∑ i : Fin r, a i 0 * w i 0 = 0 := by
          linear_combination hmul2 - hsum_add
        have h3_eq : (2 : ZMod ℓ) * ((2 : ZMod ℓ) * ∑ i : Fin r, a i 0 * w i 0) -
            ∑ i : Fin r, a i 0 * w i 0 = (3 : ZMod ℓ) * ∑ i : Fin r, a i 0 * w i 0 := by ring
        rwa [← h3_eq]
      have hs0 : ∑ i : Fin r, a i 0 * w i 0 = 0 := (mul_eq_zero.mp h3).resolve_left h3_ne0
      have hs1 : ∑ i : Fin r, a i 1 * w i 1 = 0 := by linear_combination hsum_add - hs0
      exact ⟨hs0, hs1⟩
    obtain ⟨c, hc_ne0, hc_orth⟩ : ∃ c : Fin r → ZMod ℓ, c ≠ 0 ∧
        ∀ w ∈ W_n, ∑ i : Fin r, c i • w i = 0 := by
      obtain ⟨i_nz, hi_nz⟩ := ha_ne0
      rcases hi_nz with ha0 | ha1
      · refine ⟨fun i ↦ a i 0, fun h0 ↦ ha0 (congrFun h0 i_nz), fun w hw ↦ ?_⟩
        have hs0 := (hsplit_W w hw).1
        have hsw := (hsplit_W _ (hW_sl2 u_swap hw)).1
        have hsw_eq : (∑ i : Fin r, a i 0 * (u_swap.1.mulVec (w i) 0)) =
            -(∑ i : Fin r, a i 0 * w i 1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [u_swap]
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        rw [hsw_eq, neg_eq_zero] at hsw
        ext b
        rw [Finset.sum_apply]
        fin_cases b
        · simpa [Pi.smul_apply] using hs0
        · simpa [Pi.smul_apply] using hsw
      · refine ⟨fun i ↦ a i 1, fun h0 ↦ ha1 (congrFun h0 i_nz), fun w hw ↦ ?_⟩
        have hs1 := (hsplit_W w hw).2
        have hsw := (hsplit_W _ (hW_sl2 u_swap hw)).2
        have hsw_eq : (∑ i : Fin r, a i 1 * (u_swap.1.mulVec (w i) 1)) =
            ∑ i : Fin r, a i 1 * w i 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [u_swap]
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        rw [hsw_eq] at hsw
        ext b
        rw [Finset.sum_apply]
        fin_cases b
        · simpa [Pi.smul_apply] using hsw
        · simpa [Pi.smul_apply] using hs1
    set P_c : (Affine.baseChange E.toAffine qbar).Point :=
      ∑ i : Fin r, (c i).val • (D i).divPt ℓ
    have hℓ_Pc : ℓ • P_c =
        toBaseChangePoint E qbar (∑ i : Fin r, (c i).val • Q i) := by
      dsimp [P_c]
      rw [Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_nsmul', mul_comm, mul_nsmul', (D i).nsmul_divPt, map_nsmul]
    have hPc_H_fixed : ∀ {h : GK K_gauss}, h ∈ H_sub n →
        Point.map (W' := E.toAffine) (h : GQ).toAlgHom P_c = P_c := by
      intro h hh
      dsimp [P_c]
      rw [map_sum]
      have hdiff : (∑ i : Fin r, Point.map (W' := E.toAffine) (h : GQ).toAlgHom
          ((c i).val • (D i).divPt ℓ)) =
          (∑ i : Fin r, (c i).val • (D i).divPt ℓ) +
            (Ψ_an 0 (∑ i : Fin r, c i • kumVec 0 h i)).1 := by
        have hsmul_eq : (∑ i : Fin r, c i • kumVec 0 h i) =
            ∑ i : Fin r, (c i).val • kumVec 0 h i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ext b; simp [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
        have hcoe_sum : (Ψ_an 0 (∑ i : Fin r, c i • kumVec 0 h i)).1 =
            ∑ i : Fin r, (Ψ_an 0 ((c i).val • kumVec 0 h i)).1 := by
          rw [hsmul_eq, map_sum (Ψ_an 0)]
          exact map_sum (AddSubgroup.subtype _) _ _
        rw [hcoe_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_nsmul, hkumVec_spec 0 h i, nsmul_add, map_nsmul, AddSubgroup.coe_nsmul]
      have horth0 : ∑ i : Fin r, c i • kumVec 0 h i = 0 :=
        hc_orth (kumVec 0 h) ⟨h, hh, rfl⟩
      rw [hdiff, horth0, map_zero, AddSubgroup.coe_zero, add_zero]
    set σ_n : GK K_gauss := σ₁ ^ (ℓ ^ n)
    have hσ_n_negI_n : (galoisTorsionRep (Ψ_an n) (σ_n : GQ)).val = -1 := hσ₁_pow_negI n
    have hσ_n_negI_0 : (galoisTorsionRep (Ψ_an 0) (σ_n : GQ)).val = -1 := by
      have hdesc : ∀ k : ℕ,
          (galoisTorsionRep (Ψ_an k) (σ_n : GQ)).val = -1 →
          (galoisTorsionRep (Ψ_an 0) (σ_n : GQ)).val = -1 := by
        intro k
        induction k with
        | zero => exact id
        | succ k ih =>
          intro hk1
          apply ih
          rw [← hrep_compat (σ_n : GQ) k, hk1]
          ext a' b'
          let φ := ZMod.castHom (ellLvl_dvd_succ ℓ k) (ZMod (ellLvl ℓ k))
          change φ ((-1 : Matrix (Fin 2) (Fin 2) _) a' b') = (-1 : Matrix (Fin 2) (Fin 2) _) a' b'
          by_cases hab : a' = b' <;> simp [hab]
      exact hdesc n hσ_n_negI_n
    have hσ_n_act_tors0 : ∀ T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ,
        Point.map (W' := E.toAffine) (σ_n : GQ).toAlgHom T = -T := by
      intro T hT
      obtain ⟨v, hv⟩ := (Ψ_an 0).surjective ⟨T, hT⟩
      have hv1 : (Ψ_an 0 v).1 = T := congrArg Subtype.val hv
      have hneg1 : (Ψ_an 0 (-v)).1 = -(Ψ_an 0 v).1 := by
        rw [map_neg, AddSubgroup.coe_neg]
      rw [← hv1, ← hneg1]
      apply (galoisTorsionRep_mulVec_iff (Ψ_an 0) (σ_n : GQ) v (-v)).mp
      rw [hσ_n_negI_0]
      ext b; fin_cases b <;> simp
    have hPc_shift_tors : ∀ g : GK K_gauss,
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom P_c - P_c ∈
          torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ := by
      intro g
      change ℓ • (Point.map (g : GQ).toAlgHom P_c - P_c) = 0
      have h1 : ℓ • Point.map (g : GQ).toAlgHom P_c = ℓ • P_c := by
        rw [← map_nsmul, hℓ_Pc, point_map_toBaseChangePoint E (g : GQ).toAlgHom _]
      have hsub_add : Point.map (g : GQ).toAlgHom P_c =
          (Point.map (g : GQ).toAlgHom P_c - P_c) + P_c := by abel
      have h2 := congrArg (fun X ↦ ℓ • X) hsub_add
      rw [nsmul_add, h1] at h2
      exact add_right_cancel (h2.symm.trans (zero_add _).symm)
    set m_half : ℕ := (ℓ + 1) / 2
    have hm_half_eq : 2 * m_half = ℓ + 1 := by
      have hodd : Odd ℓ := hℓ.odd_of_ne_two (by omega)
      obtain ⟨k, hk⟩ := hodd
      dsimp [m_half]; omega
    set T₁ : (Affine.baseChange E.toAffine qbar).Point :=
      Point.map (W' := E.toAffine) (σ_n : GQ).toAlgHom P_c - P_c
    have hT₁_tors : T₁ ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ :=
      hPc_shift_tors σ_n
    set R₀ : (Affine.baseChange E.toAffine qbar).Point := P_c + m_half • T₁
    have hℓ_R₀ : ℓ • R₀ =
        toBaseChangePoint E qbar (∑ i : Fin r, (c i).val • Q i) := by
      dsimp [R₀]
      have hℓ_T₁ : ℓ • T₁ = 0 := hT₁_tors
      rw [nsmul_add, ← mul_nsmul', mul_comm, mul_nsmul', hℓ_T₁, smul_zero, add_zero, hℓ_Pc]
    have hR₀_GK_fixed : ∀ g : GK K_gauss,
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom R₀ = R₀ := by
      intro g
      set h_g : GK K_gauss := g * σ_n * g⁻¹ * σ_n⁻¹
      have hh_g_mem : h_g ∈ H_sub n := by
        change galoisTorsionRep (Ψ_an n) (h_g : GQ) = 1
        apply Units.ext
        dsimp [h_g]
        rw [map_mul, map_mul, map_mul, map_inv, map_inv,
          Units.val_mul, Units.val_mul, Units.val_mul]
        have hinv_σ : ((galoisTorsionRep (Ψ_an n) (σ_n : GQ))⁻¹).val = -1 := by
          have hsq : galoisTorsionRep (Ψ_an n) (σ_n : GQ) *
              galoisTorsionRep (Ψ_an n) (σ_n : GQ) = 1 :=
            Units.ext (by rw [Units.val_mul, hσ_n_negI_n, neg_mul_neg, one_mul, Units.val_one])
          rw [inv_eq_of_mul_eq_one_right hsq, hσ_n_negI_n]
        rw [hσ_n_negI_n, hinv_σ]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg]
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hmul_rel : g * σ_n = h_g * (σ_n * g) := by
        dsimp [h_g]; group
      have hact_comp : ∀ (u v : GK K_gauss) (P : (Affine.baseChange E.toAffine qbar).Point),
          Point.map (W' := E.toAffine) ((u * v : GK K_gauss) : GQ).toAlgHom P =
            Point.map (u : GQ).toAlgHom (Point.map (v : GQ).toAlgHom P) := by
        intro u v P
        cases P with
        | zero =>
          change Point.map ((u * v : GK K_gauss) : GQ).toAlgHom 0 =
            Point.map (u : GQ).toAlgHom (Point.map (v : GQ).toAlgHom 0)
          rw [Point.map_zero, Point.map_zero, Point.map_zero]
        | some x y hns =>
          rw [Point.map_some, Point.map_some, Point.map_some]; rfl
      set U_g := Point.map (W' := E.toAffine) (g : GQ).toAlgHom P_c - P_c
      have hUg_tors : U_g ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ :=
        hPc_shift_tors g
      have hg_Pc : Point.map (W' := E.toAffine) (g : GQ).toAlgHom P_c = P_c + U_g := by
        dsimp [U_g]; abel
      have hσn_g_Pc : Point.map (W' := E.toAffine) ((g * σ_n : GK K_gauss) : GQ).toAlgHom P_c =
          P_c + T₁ - U_g := by
        rw [hmul_rel, hact_comp h_g (σ_n * g), hact_comp σ_n g, hg_Pc, map_add,
          hσ_n_act_tors0 U_g hUg_tors]
        have hσ_Pc : Point.map (W' := E.toAffine) (σ_n : GQ).toAlgHom P_c = P_c + T₁ := by
          dsimp [T₁]; abel
        rw [hσ_Pc, map_add, map_add, hPc_H_fixed hh_g_mem,
          hH_fix_tors 0 (hH_le_0 n hh_g_mem) T₁ hT₁_tors, map_neg,
          hH_fix_tors 0 (hH_le_0 n hh_g_mem) U_g hUg_tors]
        abel
      have hg_T₁ : Point.map (W' := E.toAffine) (g : GQ).toAlgHom T₁ = T₁ - (2 : ℕ) • U_g := by
        change Point.map (W' := E.toAffine) (g : GQ).toAlgHom
          (Point.map (σ_n : GQ).toAlgHom P_c - P_c) = T₁ - (2 : ℕ) • U_g
        rw [map_sub, ← hact_comp g σ_n P_c, hσn_g_Pc, hg_Pc, two_nsmul]
        abel
      have hT₁_split : T₁ = (T₁ - (2 : ℕ) • U_g) + (2 : ℕ) • U_g := by abel
      have hm_T₁ : m_half • T₁ =
          m_half • (T₁ - (2 : ℕ) • U_g) + (ℓ + 1) • U_g := by
        conv_lhs => rhs; rw [hT₁_split]
        rw [nsmul_add, ← mul_nsmul', mul_comm m_half 2, hm_half_eq]
      have hℓ_Ug : ℓ • U_g = 0 := hUg_tors
      rw [add_nsmul, one_nsmul, hℓ_Ug, zero_add] at hm_T₁
      dsimp [R₀]
      rw [map_add, map_nsmul, hg_Pc, hg_T₁, hm_T₁]
      abel
    obtain ⟨R_K, hR_K⟩ : ∃ R_K : (Affine.baseChange E.toAffine K_gauss).Point,
        Point.map (W' := E.toAffine) (inclQbar K_gauss) R_K = R₀ := by
      cases hR₀ : R₀ with
      | zero => exact ⟨0, Point.map_zero _⟩
      | some x_qb y_qb hns_qb =>
        have hx_fix : ∀ g ∈ GK K_gauss, g x_qb = x_qb := by
          intro g hg
          have hpt := hR₀_GK_fixed ⟨g, hg⟩
          rw [hR₀, Point.map_some, Point.some.injEq] at hpt
          exact hpt.1
        have hy_fix : ∀ g ∈ GK K_gauss, g y_qb = y_qb := by
          intro g hg
          have hpt := hR₀_GK_fixed ⟨g, hg⟩
          rw [hR₀, Point.map_some, Point.some.injEq] at hpt
          exact hpt.2
        have hx_K : (x_qb : ℂ) ∈ K_gauss := (forall_GK_apply_eq_iff K_gauss).mp hx_fix
        have hy_K : (y_qb : ℂ) ∈ K_gauss := (forall_GK_apply_eq_iff K_gauss).mp hy_fix
        let xK : K_gauss := ⟨(x_qb : ℂ), hx_K⟩
        let yK : K_gauss := ⟨(y_qb : ℂ), hy_K⟩
        have hxK_incl : inclQbar K_gauss xK = x_qb := Subtype.ext rfl
        have hyK_incl : inclQbar K_gauss yK = y_qb := Subtype.ext rfl
        have hns_K : (Affine.baseChange E.toAffine K_gauss).Nonsingular xK yK :=
          shortBaseChange_nonsingular_of_algHom_injective (inclQbar K_gauss)
            hxK_incl hyK_incl hns_qb
        refine ⟨Point.some xK yK hns_K, ?_⟩
        rw [Point.map_some]
        congr 1
    have hrel_K : ∑ i : Fin r, (c i).val • toBaseChangePoint E K_gauss (Q i) = ℓ • R_K := by
      apply Point.map_injective (inclQbar K_gauss)
      rw [map_sum, map_nsmul, hR_K, hℓ_R₀, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_nsmul, map_nsmul, point_map_toBaseChangePoint E (inclQbar K_gauss) (Q i)]
    exact hc_ne0 (hQ_mod c R_K hrel_K)
  -- Step 5: Nakayama induction on `k ≤ n` giving `kumVec n '' H_sub n = Set.univ` for all `n : ℕ`.
  have hsurj_all : ∀ n : ℕ,
      ∀ target : Fin r → (Fin 2 → ZMod (ellLvl ℓ n)),
        ∃ h ∈ H_sub n, kumVec n h = target := by
    intro n
    have hstep : ∀ (k : ℕ), k ≤ n →
        ∀ target : Fin r → (Fin 2 → ZMod (ellLvl ℓ k)),
          ∃ h ∈ H_sub n, kumVec k h = target := by
      intro k hk_le
      induction k with
      | zero => exact hsurj_level0 n
      | succ k ih =>
        intro target
        have hk_le' : k ≤ n := Nat.le_of_succ_le hk_le
        let target_lo : Fin r → (Fin 2 → ZMod (ellLvl ℓ k)) :=
          fun i b ↦ (target i b).cast
        obtain ⟨h₀, hh₀_mem, hh₀_eq⟩ := ih hk_le' target_lo
        let diff_hi : Fin r → (Fin 2 → ZMod (ellLvl ℓ (k + 1))) :=
          target - kumVec (k + 1) h₀
        have hdiff_cast0 : ∀ (i : Fin r) (b : Fin 2),
            ((diff_hi i b).cast : ZMod (ellLvl ℓ k)) = 0 := by
          intro i b
          dsimp [diff_hi]
          have hcast_sub : ((target i b - kumVec (k + 1) h₀ i b).cast : ZMod (ellLvl ℓ k)) =
              (target i b).cast - (kumVec (k + 1) h₀ i b).cast := by
            let φ := ZMod.castHom (ellLvl_dvd_succ ℓ k) (ZMod (ellLvl ℓ k))
            exact map_sub φ (target i b) (kumVec (k + 1) h₀ i b)
          rw [hcast_sub, hkumVec_compat k h₀ i b]
          have hlo := congrFun (congrFun hh₀_eq i) b
          dsimp [target_lo] at hlo
          rw [hlo, sub_self]
        have hdiff_dvd : ∀ (i : Fin r) (b : Fin 2), ellLvl ℓ k ∣ (diff_hi i b).val := by
          intro i b
          have hc0 := hdiff_cast0 i b
          rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hc0
          exact hc0
        let u : Fin r → (Fin 2 → ZMod ℓ) :=
          fun i b ↦ (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ZMod ℓ)
        obtain ⟨h₁, hh₁_mem, hh₁_eq⟩ := hsurj_level0 n u
        have hh₀_k1 : h₀ ∈ H_sub (k + 1) := hH_desc hk_le hh₀_mem
        have hh₁_k1 : h₁ ∈ H_sub (k + 1) := hH_desc hk_le hh₁_mem
        refine ⟨h₀ * h₁ ^ (ellLvl ℓ k),
          (H_sub n).mul_mem hh₀_mem ((H_sub n).pow_mem hh₁_mem _), ?_⟩
        rw [hkumVec_H_add (k + 1) _ hh₀_k1, hkumVec_H_pow (k + 1) hh₁_k1]
        have hcast_0 : ∀ (i : Fin r) (b : Fin 2),
            ((kumVec (k + 1) h₁ i b).cast : ZMod ℓ) = u i b := by
          have hdesc_kum : ∀ (m : ℕ) (i : Fin r) (b : Fin 2),
              ((kumVec m h₁ i b).cast : ZMod ℓ) = kumVec 0 h₁ i b := by
            intro m
            induction m with
            | zero => intro i b; exact ZMod.cast_id ℓ (kumVec 0 h₁ i b)
            | succ m ihm =>
              intro i b
              have hcomp : ((kumVec (m + 1) h₁ i b).cast : ZMod ℓ) =
                  (((kumVec (m + 1) h₁ i b).cast : ZMod (ellLvl ℓ m)).cast : ZMod ℓ) := by
                simp only [ZMod.cast_eq_val, ZMod.val_natCast]
                conv_lhs => rw [← Nat.div_add_mod (kumVec (m + 1) h₁ i b).val (ellLvl ℓ m)]
                push_cast
                have hm0 : ((ellLvl ℓ m : ℕ) : ZMod ℓ) = 0 :=
                  (ZMod.natCast_eq_zero_iff _ _).mpr (ellLvl_dvd_zero ℓ m)
                rw [hm0, zero_mul, zero_add]
              rw [hcomp, hkumVec_compat m h₁ i b, ihm i b]
          intro i b
          rw [hdesc_kum (k + 1) i b, hh₁_eq]
        have hpow_eq : (ellLvl ℓ k) • kumVec (k + 1) h₁ = diff_hi := by
          ext i b
          simp only [Pi.smul_apply, nsmul_eq_mul]
          have hc_eq := hcast_0 i b
          dsimp [u] at hc_eq
          rw [ZMod.cast_eq_val] at hc_eq
          have hdvd_ell : (ℓ : ℤ) ∣
              (((kumVec (k + 1) h₁ i b).val : ℤ) -
                (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ℤ)) := by
            refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp ?_
            rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
            exact sub_eq_zero.mpr hc_eq
          obtain ⟨q_z, hq_z⟩ := hdvd_ell
          have hmul_z : ((ellLvl ℓ k : ℕ) : ℤ) * ((kumVec (k + 1) h₁ i b).val : ℤ) -
              ((diff_hi i b).val : ℤ) = ((ellLvl ℓ (k + 1) : ℕ) : ℤ) * q_z := by
            have hdiv_z : ((ellLvl ℓ k : ℕ) : ℤ) *
                (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ℤ) = ((diff_hi i b).val : ℤ) := by
              exact_mod_cast Nat.mul_div_cancel' (hdiff_dvd i b)
            have hpow_z : ((ellLvl ℓ k : ℕ) : ℤ) * (ℓ : ℤ) = ((ellLvl ℓ (k + 1) : ℕ) : ℤ) := by
              exact_mod_cast (ellLvl_succ ℓ k).symm
            calc ((ellLvl ℓ k : ℕ) : ℤ) * ((kumVec (k + 1) h₁ i b).val : ℤ) -
                  ((diff_hi i b).val : ℤ)
                = ((ellLvl ℓ k : ℕ) : ℤ) *
                    (((kumVec (k + 1) h₁ i b).val : ℤ) -
                      (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ℤ)) := by
                    rw [mul_sub, hdiv_z]
              _ = ((ellLvl ℓ (k + 1) : ℕ) : ℤ) * q_z := by
                    rw [hq_z, ← mul_assoc, hpow_z]
          have hzero_zmod : (((ellLvl ℓ k : ℕ) : ZMod (ellLvl ℓ (k + 1))) *
              kumVec (k + 1) h₁ i b) - diff_hi i b = 0 := by
            have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (ellLvl ℓ (k + 1))).mpr ⟨q_z, hmul_z⟩
            push_cast at hz
            simpa only [ZMod.natCast_zmod_val] using hz
          exact sub_eq_zero.mp hzero_zmod
        rw [hpow_eq]
        dsimp [diff_hi]
        abel
    exact hstep n le_rfl
  intro n target
  obtain ⟨h, hh_H, hh_kum⟩ := hsurj_all n target
  exact ⟨h, hH_fix_tors n hh_H, fun i ↦ by rw [hkumVec_spec n h i, hh_kum]⟩

/-- **Bashmakov–Sah Kummer Isolation and Heisenberg Commutator Construction Over `K_gauss = ℚ(i)`**:

Given an integral short Weierstrass curve `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)` with
multiplicative reduction at `p` (`1 < ‖(E.map (algebraMap ℚ ℚ_[p])).j‖`), real-`q` Tate parameters
`(ω₁, τ)`, a `ℤ`-linearly independent `r`-tuple `Q : Fin r → E.toAffine.Point` (`0 < r`) equipped
with `D : ∀ i : Fin r, AnalyticPointData A B hω₁ τ hA_τ hB_τ (Q i)`, and any cutoff `L_extra : ℕ`,
there exist a prime `ℓ ≥ max 5 L_extra`, analytic torsion isomorphisms `Ψ_an n` at all levels
`ellLvl ℓ n = ℓ ^ (n + 1)` (`n : ℕ`), and Galois elements `g₁, g₀, σ₁, τ₁, τ₀, γ_heis ∈ GK K_gauss`
such that:
1. `τ₁ = g₁ * σ₁ * g₁⁻¹ * σ₁⁻¹`, `τ₀ = g₀ * σ₁ * g₀⁻¹ * σ₁⁻¹`, and
   `γ_heis = τ₁ * τ₀ * τ₁⁻¹ * τ₀⁻¹`;
2. `τ₁` and `τ₀` act trivially on `E(qbar)[ellLvl ℓ n]` for **every** `n : ℕ`;
3. `τ₁` and `τ₀` fix `(D i).divPt (ellLvl ℓ n)` for **every** `n : ℕ` and **every** `i` with
   `i.1 ≠ 0`;
4. At index `0` and level `ℓ` (`n = 0`), `τ₁` shifts `(D ⟨0, hr⟩).divPt ℓ` by `Ψ_an 0 ![2, 0]`
   and `τ₀` shifts `(D ⟨0, hr⟩).divPt ℓ` by `Ψ_an 0 ![0, 2]`. -/
theorem exists_bashmakov_sah_heisenberg_elements
    {A B : ℤ} [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (p : ℕ) [Fact p.Prime]
    (hE_mult : 1 < ‖((shortWeierstrassCurve (A : ℚ) (B : ℚ)).map (algebraMap ℚ ℚ_[p])).j‖)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {r : ℕ} (hr : 0 < r)
    {Q : Fin r → (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (hQ : LinearIndependent ℤ Q)
    (D : ∀ i : Fin r, AnalyticPointData A B hω₁ τ hA_τ hB_τ (Q i))
    (L_extra : ℕ) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : NeZero ℓ),
      5 ≤ ℓ ∧ L_extra ≤ ℓ ∧
      ∃ (Ψ_an : ∀ n : ℕ,
          (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
            torsionAddSubgroup
              (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
              (ellLvl ℓ n)),
        (∀ n : ℕ, (Ψ_an n).toAddMonoidHom = (D ⟨0, hr⟩).torsionHom (ellLvl ℓ n)) ∧
        ∃ (g₁ g₀ σ₁ τ₁ τ₀ γ_heis : GK K_gauss),
          τ₁ = g₁ * σ₁ * g₁⁻¹ * σ₁⁻¹ ∧
          τ₀ = g₀ * σ₁ * g₀⁻¹ * σ₁⁻¹ ∧
          γ_heis = τ₁ * τ₀ * τ₁⁻¹ * τ₀⁻¹ ∧
          (∀ n : ℕ,
            galoisTorsionRep (Ψ_an n) (τ₁ : GQ) = 1 ∧
              galoisTorsionRep (Ψ_an n) (τ₀ : GQ) = 1) ∧
          (∀ (n : ℕ) (i : Fin r), i.1 ≠ 0 →
            Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
                (τ₁ : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
              (D i).divPt (ellLvl ℓ n) ∧
            Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
                (τ₀ : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
              (D i).divPt (ellLvl ℓ n)) ∧
          (Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
              (τ₁ : GQ).toAlgHom ((D ⟨0, hr⟩).divPt ℓ) =
            (D ⟨0, hr⟩).divPt ℓ + (Ψ_an 0 ![(2 : ZMod ℓ), 0]).1 ∧
           Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
              (τ₀ : GQ).toAlgHom ((D ⟨0, hr⟩).divPt ℓ) =
            (D ⟨0, hr⟩).divPt ℓ + (Ψ_an 0 ![0, (2 : ZMod ℓ)]).1) := by
  classical
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let i₀ : Fin r := ⟨0, hr⟩
  let D₀ := D i₀
  obtain ⟨ι_p⟩ := (inferInstance :
    Nonempty (qbar →+* TruthMines.Core.NumberTheory.Arith.Local.Qpbar p))
  obtain ⟨L₀, hL₀_open⟩ := multiplicative_sl2_open_image E p hE_mult ι_p
  obtain ⟨L_mw, hL_mw⟩ := exists_prime_cutoff_mod_ell_indep_K_gauss hQ
  obtain ⟨ℓ, hℓ_ge, hℓ⟩ := Nat.exists_infinite_primes (max (max L₀ L_mw) (max 5 L_extra))
  have hℓ_L₀ : L₀ ≤ ℓ := ((le_max_left L₀ L_mw).trans (le_max_left _ _)).trans hℓ_ge
  have hℓ_mw : L_mw ≤ ℓ := ((le_max_right L₀ L_mw).trans (le_max_left _ _)).trans hℓ_ge
  have hℓ_ge5 : 5 ≤ ℓ := ((le_max_left 5 L_extra).trans (le_max_right _ _)).trans hℓ_ge
  have hℓ_extra : L_extra ≤ ℓ := ((le_max_right 5 L_extra).trans (le_max_right _ _)).trans hℓ_ge
  have hℓ_odd : 2 < ℓ := by omega
  have hℓ_fact : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ_ne : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨Ψ_p, hΨ_p_solv⟩ := hL₀_open ℓ hℓ_L₀
  have hΨ_p_sl2 : ∀ s : SL(2, ZMod ℓ), ∃ σ ∈ GK K_gauss, galoisTorsionRep Ψ_p σ = sl2ToGL s :=
    hΨ_p_solv 1 (GK K_gauss) derivedSeries_one_le_GK_gauss
  obtain ⟨Ψ_an, hΨ_an_hom, hΨ_an0_sl2, hrep_compat, σ₁, hσ₁_0, hσ₁_pow_negI⟩ :=
    analyticTorsionEquiv_of_sl2 hω₁ τ hA_τ hB_τ D₀ hℓ hℓ_odd Ψ_p hΨ_p_sl2
  have hΨ_apply : ∀ (m : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ m)),
      Ψ_an m v = D₀.torsionHom (ellLvl ℓ m) v :=
    fun m v ↦ DFunLike.congr_fun (hΨ_an_hom m) v
  have hsurj := bashmakov_sah_target_exists hω₁ τ hA_τ hB_τ hr D hℓ hℓ_ge5
    (hL_mw ℓ hℓ hℓ_mw) Ψ_an hΨ_an_hom hΨ_an0_sl2 hrep_compat σ₁ hσ₁_pow_negI
  -- Compactness extraction of `g₁, g₀ ∈ GK K_gauss`:
  let mkTargetSet (b_nat : Fin 2 → ℕ) (n : ℕ) : Set (GK K_gauss) :=
    (⋂ v : Fin 2 → ZMod (ellLvl ℓ n),
      {g : GK K_gauss |
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom (Ψ_an n v).1 = (Ψ_an n v).1}) ∩
    (⋂ i : Fin r,
      {g : GK K_gauss |
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
          (D i).divPt (ellLvl ℓ n) +
            (Ψ_an n (if i.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ n)) else 0)).1})
  have hClosed_target : ∀ (b_nat : Fin 2 → ℕ) (n : ℕ), IsClosed (mkTargetSet b_nat n) := by
    intro b_nat n
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun v ↦ isClosed_galPoint_eq _ _
    · exact isClosed_iInter fun i ↦ isClosed_galPoint_eq _ _
  have hNonempty_target : ∀ (b_nat : Fin 2 → ℕ) (n : ℕ), (mkTargetSet b_nat n).Nonempty := by
    intro b_nat n
    let t_n : Fin r → (Fin 2 → ZMod (ellLvl ℓ n)) :=
      fun i ↦ if i.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ n)) else 0
    obtain ⟨h, hh_tors, hh_div⟩ := hsurj n t_n
    exact ⟨h, Set.mem_inter
      (Set.mem_iInter.mpr fun v ↦ hh_tors (Ψ_an n v).1 (Ψ_an n v).2)
      (Set.mem_iInter.mpr fun i ↦ hh_div i)⟩
  have hStep_target : ∀ (b_nat : Fin 2 → ℕ) (n : ℕ),
      mkTargetSet b_nat (n + 1) ⊆ mkTargetSet b_nat n := by
    intro b_nat n g ⟨hg_tors, hg_div⟩
    have hdvd : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
    have hquot : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
      Nat.mul_div_right ℓ (ellLvl_pos hℓ.pos n)
    refine Set.mem_inter ?_ ?_
    · refine Set.mem_iInter.mpr fun v ↦ ?_
      let w : Fin 2 → ZMod (ellLvl ℓ (n + 1)) := fun b ↦ ((v b).val : ZMod (ellLvl ℓ (n + 1)))
      have hw : Point.map (W' := E.toAffine) (g : GQ).toAlgHom (Ψ_an (n + 1) w).1 =
          (Ψ_an (n + 1) w).1 := Set.mem_iInter.mp hg_tors w
      have hℓw := congrArg (fun P ↦ ℓ • P) hw
      have h1 := D₀.div_nsmul_torsionHom hdvd w
      rw [hquot] at h1
      have hcast_w : (fun b : Fin 2 ↦ (w b).cast) = v := by
        ext b; dsimp [w]; rw [ZMod.cast_natCast hdvd, ZMod.natCast_zmod_val]
      rw [hcast_w, ← hΨ_apply (n + 1), ← hΨ_apply n] at h1
      change Point.map (g : GQ).toAlgHom (Ψ_an n v).1 = (Ψ_an n v).1
      rw [← h1, map_nsmul]
      exact hℓw
    · refine Set.mem_iInter.mpr fun i ↦ ?_
      have hi : Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ (n + 1))) =
          (D i).divPt (ellLvl ℓ (n + 1)) +
            (Ψ_an (n + 1) (if i.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ (n + 1))) else 0)).1 :=
        Set.mem_iInter.mp hg_div i
      have hℓi := congrArg (fun P ↦ ℓ • P) hi
      have hdiv_lo : ℓ • (D i).divPt (ellLvl ℓ (n + 1)) = (D i).divPt (ellLvl ℓ n) := by
        have h1 := (D i).div_nsmul_divPt hdvd
        rwa [hquot] at h1
      rw [← map_nsmul, nsmul_add, hdiv_lo] at hℓi
      have htors_lo : ℓ • (Ψ_an (n + 1)
          (if i.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ (n + 1))) else 0)).1 =
          (Ψ_an n (if i.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ n)) else 0)).1 := by
        have h1 := D₀.div_nsmul_torsionHom hdvd
          (if i.1 = 0 then fun b ↦ (b_nat b : ZMod (ellLvl ℓ (n + 1))) else 0)
        rw [hquot, ← hΨ_apply (n + 1)] at h1
        refine h1.trans ?_
        rw [← hΨ_apply n]
        refine congrArg Subtype.val (congrArg (Ψ_an n) ?_)
        ext b
        split_ifs <;> simp [ZMod.cast_natCast hdvd]
      rw [htors_lo] at hℓi
      exact hℓi
  obtain ⟨g₁, hg₁_all⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (mkTargetSet ![1, 0]) (hStep_target ![1, 0]) (hNonempty_target ![1, 0])
    (hClosed_target ![1, 0] 0).isCompact (hClosed_target ![1, 0])
  obtain ⟨g₀, hg₀_all⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (mkTargetSet ![0, 1]) (hStep_target ![0, 1]) (hNonempty_target ![0, 1])
    (hClosed_target ![0, 1] 0).isCompact (hClosed_target ![0, 1])
  have hact_comp : ∀ (u v : GQ) (P : (Affine.baseChange E.toAffine qbar).Point),
      Point.map (W' := E.toAffine) (u * v).toAlgHom P =
        Point.map u.toAlgHom (Point.map v.toAlgHom P) := by
    intro u v P
    cases P with
    | zero =>
      change Point.map (u * v).toAlgHom 0 = Point.map u.toAlgHom (Point.map v.toAlgHom 0)
      rw [Point.map_zero, Point.map_zero, Point.map_zero]
    | some x y hns =>
      rw [Point.map_some, Point.map_some, Point.map_some]; rfl
  have hact_one : ∀ P : (Affine.baseChange E.toAffine qbar).Point,
      Point.map (W' := E.toAffine) (1 : GQ).toAlgHom P = P := by
    intro P
    cases P with
    | zero => change Point.map (1 : GQ).toAlgHom 0 = 0; rw [Point.map_zero]
    | some x y hns => rw [Point.map_some]; rfl
  let τ₁ : GK K_gauss := g₁ * σ₁ * g₁⁻¹ * σ₁⁻¹
  let τ₀ : GK K_gauss := g₀ * σ₁ * g₀⁻¹ * σ₁⁻¹
  let γ_heis : GK K_gauss := τ₁ * τ₀ * τ₁⁻¹ * τ₀⁻¹
  have hcomm_props : ∀ {b_nat : Fin 2 → ℕ} {g : GK K_gauss}
      (hg : g ∈ ⋂ n : ℕ, mkTargetSet b_nat n),
      let τ_g : GK K_gauss := g * σ₁ * g⁻¹ * σ₁⁻¹
      (∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_g : GQ) = 1) ∧
      (∀ (n : ℕ) (i : Fin r), i.1 ≠ 0 →
        Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
          (D i).divPt (ellLvl ℓ n)) ∧
      (Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom ((D i₀).divPt ℓ) =
        (D i₀).divPt ℓ + (Ψ_an 0 (fun b ↦ (2 : ZMod ℓ) * (b_nat b : ZMod ℓ))).1) := by
    intro b_nat g hg τ_g
    have hg_rep1 : ∀ n : ℕ, galoisTorsionRep (Ψ_an n) (g : GQ) = 1 := by
      intro n
      obtain ⟨hg_tors, _⟩ := Set.mem_iInter.mp hg n
      apply Units.ext; ext a' b'
      have hv := Set.mem_iInter.mp hg_tors (Pi.single b' 1)
      have hmv := (galoisTorsionRep_mulVec_iff (Ψ_an n) (g : GQ) (Pi.single b' 1)
        (Pi.single b' 1)).mpr hv
      simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using
        congrFun hmv a'
    have hg_fix_tors : ∀ (n : ℕ) {T : (Affine.baseChange E.toAffine qbar).Point},
        T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) →
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom T = T ∧
          Point.map (W' := E.toAffine) ((g⁻¹ : GK K_gauss) : GQ).toAlgHom T = T := by
      intro n T hT
      obtain ⟨hg_tors, _⟩ := Set.mem_iInter.mp hg n
      obtain ⟨v, hv⟩ := (Ψ_an n).surjective ⟨T, hT⟩
      have hv1 : (Ψ_an n v).1 = T := congrArg Subtype.val hv
      have h1 : Point.map (W' := E.toAffine) (g : GQ).toAlgHom T = T := by
        rw [← hv1]; exact Set.mem_iInter.mp hg_tors v
      refine ⟨h1, ?_⟩
      have h2 := congrArg (Point.map (W' := E.toAffine) ((g⁻¹ : GK K_gauss) : GQ).toAlgHom) h1
      rw [← hact_comp, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, hact_one] at h2
      exact h2.symm
    have hshift_tors : ∀ (n : ℕ) (u : GQ) (i : Fin r),
        Point.map (W' := E.toAffine) u.toAlgHom ((D i).divPt (ellLvl ℓ n)) -
          (D i).divPt (ellLvl ℓ n) ∈
        torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) := by
      intro n u i
      change (ellLvl ℓ n) • (Point.map u.toAlgHom ((D i).divPt (ellLvl ℓ n)) -
        (D i).divPt (ellLvl ℓ n)) = 0
      have h1 : (ellLvl ℓ n) • Point.map u.toAlgHom ((D i).divPt (ellLvl ℓ n)) =
          (ellLvl ℓ n) • (D i).divPt (ellLvl ℓ n) := by
        rw [← map_nsmul, (D i).nsmul_divPt, point_map_toBaseChangePoint E u.toAlgHom (Q i)]
      have hsub_add : Point.map u.toAlgHom ((D i).divPt (ellLvl ℓ n)) =
          (Point.map u.toAlgHom ((D i).divPt (ellLvl ℓ n)) - (D i).divPt (ellLvl ℓ n)) +
            (D i).divPt (ellLvl ℓ n) := by abel
      have h2 := congrArg (fun X ↦ (ellLvl ℓ n) • X) hsub_add
      rw [nsmul_add, h1] at h2
      exact add_right_cancel (h2.symm.trans (zero_add _).symm)
    have hτ_rep1 : ∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_g : GQ) = 1 := by
      intro n
      dsimp [τ_g]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hg_rep1 n, one_mul, inv_one, mul_one,
        mul_inv_cancel]
    refine ⟨hτ_rep1, ?_, ?_⟩
    · intro n i hi0
      obtain ⟨_, hg_div⟩ := Set.mem_iInter.mp hg n
      have hgi : Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
          (D i).divPt (ellLvl ℓ n) := by
        have h := Set.mem_iInter.mp hg_div i
        change Point.map (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) = _ at h
        simpa [hi0] using h
      have hginv_i : Point.map (W' := E.toAffine) ((g⁻¹ : GK K_gauss) : GQ).toAlgHom
          ((D i).divPt (ellLvl ℓ n)) = (D i).divPt (ellLvl ℓ n) := by
        have h2 := congrArg
          (Point.map (W' := E.toAffine) ((g⁻¹ : GK K_gauss) : GQ).toAlgHom) hgi
        rw [← hact_comp, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, hact_one] at h2
        exact h2.symm
      set T_σ := Point.map (W' := E.toAffine) ((σ₁⁻¹ : GK K_gauss) : GQ).toAlgHom
        ((D i).divPt (ellLvl ℓ n)) - (D i).divPt (ellLvl ℓ n)
      have hT_σ_tors := hshift_tors n ((σ₁⁻¹ : GK K_gauss) : GQ) i
      have hσinv_eq : Point.map (W' := E.toAffine) ((σ₁⁻¹ : GK K_gauss) : GQ).toAlgHom
          ((D i).divPt (ellLvl ℓ n)) = (D i).divPt (ellLvl ℓ n) + T_σ := by
        dsimp [T_σ]; abel
      have h1 : Point.map (W' := E.toAffine) ((g⁻¹ : GK K_gauss) : GQ).toAlgHom
          (Point.map ((σ₁⁻¹ : GK K_gauss) : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n))) =
          Point.map ((σ₁⁻¹ : GK K_gauss) : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) := by
        rw [hσinv_eq, map_add, hginv_i, (hg_fix_tors n hT_σ_tors).2]
      have hmul_τ : (τ_g : GQ) = (g : GQ) * ((σ₁ : GQ) * (((g⁻¹ : GK K_gauss) : GQ) *
          ((σ₁⁻¹ : GK K_gauss) : GQ))) := by
        dsimp [τ_g]; simp [mul_assoc]
      rw [hmul_τ, hact_comp, hact_comp, hact_comp, h1,
        ← hact_comp (σ₁ : GQ) ((σ₁⁻¹ : GK K_gauss) : GQ), ← Subgroup.coe_mul,
        mul_inv_cancel, Subgroup.coe_one, hact_one, hgi]
    · obtain ⟨_, hg_div0⟩ := Set.mem_iInter.mp hg 0
      set v_b : Fin 2 → ZMod ℓ := fun b ↦ (b_nat b : ZMod ℓ)
      set T_b := (Ψ_an 0 v_b).1
      have hTb_tors : T_b ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ :=
        (Ψ_an 0 v_b).2
      have hgi0 : Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i₀).divPt ℓ) =
          (D i₀).divPt ℓ + T_b := by
        have h := Set.mem_iInter.mp hg_div0 i₀
        change Point.map (g : GQ).toAlgHom ((D i₀).divPt ℓ) = _ at h
        simpa [i₀, T_b, v_b] using h
      have hginv0 : Point.map (W' := E.toAffine) ((g⁻¹ : GK K_gauss) : GQ).toAlgHom
          ((D i₀).divPt ℓ) = (D i₀).divPt ℓ - T_b := by
        have h2 := congrArg
          (Point.map (W' := E.toAffine) ((g⁻¹ : GK K_gauss) : GQ).toAlgHom) hgi0
        rw [← hact_comp, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, hact_one,
          map_add, (hg_fix_tors 0 hTb_tors).2] at h2
        have hsub : Point.map (W' := E.toAffine) ((g⁻¹ : GK K_gauss) : GQ).toAlgHom
            ((D i₀).divPt ℓ) =
            (Point.map ((g⁻¹ : GK K_gauss) : GQ).toAlgHom ((D i₀).divPt ℓ) + T_b) - T_b := by
          abel
        rw [hsub, ← h2]
      have hσ₁_Tb : Point.map (W' := E.toAffine) (σ₁ : GQ).toAlgHom T_b = -T_b := by
        have hneg1 : (Ψ_an 0 (-v_b)).1 = -T_b := by rw [map_neg, AddSubgroup.coe_neg]
        dsimp [T_b]
        rw [← hneg1]
        apply (galoisTorsionRep_mulVec_iff (Ψ_an 0) (σ₁ : GQ) v_b (-v_b)).mp
        rw [hσ₁_0]
        ext b; fin_cases b <;> simp
      set T_σ := Point.map (W' := E.toAffine) ((σ₁⁻¹ : GK K_gauss) : GQ).toAlgHom
        ((D i₀).divPt ℓ) - (D i₀).divPt ℓ
      have hT_σ_tors : T_σ ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ :=
        hshift_tors 0 ((σ₁⁻¹ : GK K_gauss) : GQ) i₀
      have hσinv0 : Point.map (W' := E.toAffine) ((σ₁⁻¹ : GK K_gauss) : GQ).toAlgHom
          ((D i₀).divPt ℓ) = (D i₀).divPt ℓ + T_σ := by
        dsimp [T_σ]; abel
      have h1 : Point.map (W' := E.toAffine) ((g⁻¹ : GK K_gauss) : GQ).toAlgHom
          (Point.map ((σ₁⁻¹ : GK K_gauss) : GQ).toAlgHom ((D i₀).divPt ℓ)) =
          Point.map ((σ₁⁻¹ : GK K_gauss) : GQ).toAlgHom ((D i₀).divPt ℓ) - T_b := by
        rw [hσinv0, map_add, hginv0, (hg_fix_tors 0 hT_σ_tors).2]
        abel
      have hmul_τ : (τ_g : GQ) = (g : GQ) * ((σ₁ : GQ) * (((g⁻¹ : GK K_gauss) : GQ) *
          ((σ₁⁻¹ : GK K_gauss) : GQ))) := by
        dsimp [τ_g]; simp [mul_assoc]
      rw [hmul_τ, hact_comp, hact_comp, hact_comp, h1, map_sub,
        ← hact_comp (σ₁ : GQ) ((σ₁⁻¹ : GK K_gauss) : GQ),
        ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, hact_one, hσ₁_Tb, sub_neg_eq_add,
        map_add, hgi0, (hg_fix_tors 0 hTb_tors).1]
      have h2Tb : T_b + T_b = (Ψ_an 0 (fun b ↦ (2 : ZMod ℓ) * (b_nat b : ZMod ℓ))).1 := by
        dsimp [T_b, v_b]
        rw [← AddSubgroup.coe_add, ← map_add]
        refine congrArg Subtype.val (congrArg (Ψ_an 0) ?_)
        ext b; simp [two_mul]
      rw [add_assoc, h2Tb]
  have hp1 := hcomm_props hg₁_all
  have hp0 := hcomm_props hg₀_all
  refine ⟨ℓ, hℓ_fact, hℓ_ne, hℓ_ge5, hℓ_extra, Ψ_an, hΨ_an_hom,
    g₁, g₀, σ₁, τ₁, τ₀, γ_heis, rfl, rfl, rfl,
    fun n ↦ ⟨hp1.1 n, hp0.1 n⟩,
    fun n i hi ↦ ⟨hp1.2.1 n i hi, hp0.2.1 n i hi⟩,
    ?_, ?_⟩
  · refine hp1.2.2.trans (congrArg ((D i₀).divPt ℓ + ·) (congrArg Subtype.val (congrArg (Ψ_an 0) ?_)))
    ext b; fin_cases b <;> simp
  · refine hp0.2.2.trans (congrArg ((D i₀).divPt ℓ + ·) (congrArg Subtype.val (congrArg (Ψ_an 0) ?_)))
    ext b; fin_cases b <;> simp

end GaussianFieldAndBashmakovSahIsolation

end TruthMines.Results.MultiplicativeBsdRegulator

end
