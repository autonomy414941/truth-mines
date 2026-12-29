module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ShortAffineCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ShortModel

public import TruthMines.Results.UniversalBsdRegulatorAndPeriods.RealPeriodAndTwist
public import TruthMines.Results.MultiplicativeBsdRegulator.EllipticCoverKummerAndHeisenberg
public import TruthMines.Core.NumberTheory.Arith.Local.Frob
public import TruthMines.Core.NumberTheory.Arith.Local.ModCyc
public import TruthMines.Core.NumberTheory.Arith.Local.Unramified
public import TruthMines.Core.NumberTheory.Arith.ArchCyc
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
public import Mathlib.GroupTheory.Sylow

/-!
# Division-Polynomial Valuations, Analytic Torsion Towers, Weil Determinants, and the Mod-`ℓ` Supersingular/Ordinary Inertia Dichotomy

Establishes the universal analytic `ℓ^{n+1}`-torsion basis tower, the exact `ℓ`-adic and mod-`ℓ`
Weil-pairing determinant identity `det ρ_{E, ℓ^∞}(σ) = χ_ℓ(σ)` (via `LoopD.DQual.assembled` on the
combined elliptic + `𝔾_m` period frame), and the local `ℓ`-adic formal-disk and division-polynomial
inertia analysis at good primes `ℓ ≥ 5` (`ℓ ∤ 6 (4 A³ + 27 B²)`) for arbitrary integral short
Weierstrass elliptic curves `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)` (`4 A³ + 27 B² ≠ 0`):

* `AnalyticPointData.analyticTorsionEquiv` & `padicTorsionMat`: unconditional `ℓ^{n+1}`-torsion
  isomorphisms `(Fin 2 → ZMod (ellLvl ℓ n)) ≃+ E(qbar)[ellLvl ℓ n]`, complex-conjugation reflection
  matrix `!![1, k₂; 0, -1]`, and `ℓ`-adic matrix representation `GQ →* GL (Fin 2) ℤ_[ℓ]`.
* `GHom_topLeft_and_det_eq_cycQ` & `exists_compatible_torsion_tower_and_det_ellLvl`: general `4 × 4`
  Betti-to-de Rham period-frame Galois action for arbitrary `σ ∈ GK K_gauss` and exact Weil
  determinant identity `(galoisTorsionRep Ψ_n σ).val.det = (modCyc (ellLvl ℓ n) σ).val` at every
  level `ℓ^{n+1}`.
* `supersingular_inertia_and_matrix_span`: at every good supersingular prime `ℓ ≥ 5`, local inertia
  acts transitively on `E(qbar)[ℓ] \ {0}` inside `GK K_gauss`, yielding
  `Span_{𝔽_ℓ}(ρ_{E, ℓ}(GQ)) = Mat₂(𝔽_ℓ)`, `-I₂ ∈ ρ_{E, ℓ}(GK K_gauss)` with `ℓ^n`-power lifts to
  every level `ℓ^{n+1}`, and an explicit infinite-order hyperbolic pro-`ℓ` `SL₂(ℤ_ℓ)` element
  `σ_hyp ∈ GK K_gauss` (`R_∞(σ_hyp) ≡ I₂ (mod ℓ)`, `det = 1`, `trace ∉ {2, -2}`).
* `ordinary_adic_tower_and_diag` & `irreducible_ordinary_criterion`: at every good ordinary prime
  `ℓ ≥ 5` and local place `ι`, constructs a compatible `ℓ^{n+1}`-torsion tower `Ψ_ord` in which
  every mod-`ℓ` diagonal matrix `!![u.val, 0; 0, 1]` (`u : (ZMod ℓ)ˣ`) lies in the mod-`ℓ` image of
  `GK K_gauss` and local `inertia ℓ` acts on the `ℓ`-adic Tate module by upper-triangular matrices
  `!![(cyc ℓ g).val, b; 0, 1]` (`b : ℤ_[ℓ]`), and deduces full mod-`ℓ` matrix-algebra span,
  `-I₂ ∈ ρ_{E, ℓ}(GK K_gauss)`, and an infinite-order hyperbolic pro-`ℓ` `SL₂(ℤ_ℓ)` element
  `σ_hyp ∈ GK K_gauss` whenever neither coordinate line in `𝔽_ℓ²` is `GQ`-invariant.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix WeierstrassCurve WeierstrassCurve.Affine Complex MvPolynomial
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.Curves
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Results.MultiplicativeBsdRegulator

open TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace TruthMines.Results.UniversalBsdRegulatorAndPeriods

/-! ## Section 1: Universal Analytic Torsion Tower, Complex Conjugation, and Weil Determinant -/

section AnalyticTorsionTowerAndWeilDet

local instance instCurveTopoDPN : CurveTopo := CurveTopo.assembled
local instance instDriveClosureDPN : Drive.Closure := Drive.Closure.assembled
local instance instPerfectDPN : Perfect := Perfect.assembled
local instance instFreeLineDPN : FreeLine := FreeLine.assembled
local instance instProGaloisDPN : ProGalois := ProGalois.assembled
local instance instCoverReadyQualDPN : CoverReadyQual := CoverReadyQual.assembled
attribute [local instance] analyticCurve

/-- Surjectivity of `ellipticParamPoint hω₁ τ hA hB` onto all complex affine points of
`shortWeierstrassCurve A B`. -/
theorem ellipticParamPoint_surjective {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    [(shortWeierstrassCurve A B).IsElliptic]
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B)
    (P : (shortWeierstrassCurve A B).toAffine.Point) :
    ∃ z : ℂ, ellipticParamPoint hω₁ τ hA hB z = P := by
  cases P with
  | zero =>
    exact ⟨0, (ellipticParamPoint_eq_zero_iff hω₁ τ hA hB 0).mpr (zero_mem_periodLattice _ _)⟩
  | some x₀ y₀ hns₀ =>
    set q := cexp (2 * Real.pi * I * (τ : ℂ))
    set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
    have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
    obtain ⟨z, hz_not, hXz⟩ := exists_XE_eq_of_not_mem hω₁ τ x₀
    have hYz_sq : YE ω₁ q z ^ 2 = y₀ ^ 2 := by
      rw [YE_sq_eq_cubic hω₁ τ hA hB hz_not, hXz, shortCurve_eq_of_affine hns₀.1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hYz_sq with hY | hYneg
    · refine ⟨z, ?_⟩
      obtain ⟨_, hpt⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA hB hz_not
      rw [hpt]
      dsimp [q] at hY
      simp [hXz, hY]
    · have hnz_not : -z ∉ Λ := fun hmem ↦ hz_not (by simpa using neg_mem_periodLattice hmem)
      refine ⟨-z, ?_⟩
      obtain ⟨_, hpt⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA hB hnz_not
      rw [hpt]
      have hXn : XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (-z) = x₀ := by rw [XE_neg, hXz]
      have hYn : YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (-z) = y₀ := by
        dsimp [q] at hq1 hYneg
        rw [YE_neg ω₁ hq1 z, hYneg, neg_neg]
      simp [hXn, hYn]

/-- Unconditional bijectivity of `D.torsionHom m` for every `m ≥ 1` (`[NeZero m]`). -/
theorem torsionHom_bijective
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (m : ℕ) [NeZero m] :
    Function.Bijective (D.torsionHom m) := by
  refine ⟨D.torsionHom_injective m, ?_⟩
  rintro ⟨P, hP⟩
  let _ := shortComplex_isElliptic A B
  have hPC_tors : m • qbarToComplexPoint A B P = 0 := by
    rw [← map_nsmul, hP, map_zero]
  obtain ⟨z, hz⟩ := ellipticParamPoint_surjective hω₁ τ hA_τ hB_τ (qbarToComplexPoint A B P)
  have hmz_Λ : (m : ℂ) * z ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    rw [← ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ,
      ellipticParamPoint_nsmul hω₁ τ hA_τ hB_τ m z, hz]
    exact hPC_tors
  obtain ⟨a₁, a₂, hmz_eq⟩ := hmz_Λ
  let v : Fin 2 → ZMod m := ![(a₁ : ZMod m), (a₂ : ZMod m)]
  refine ⟨v, Subtype.ext (qbarToComplexPoint_injective A B ?_)⟩
  rw [D.qbarToComplexPoint_torsionHom m v, ← hz]
  let φ := ellipticParamAddHom hω₁ τ hA_τ hB_τ
  change φ _ = φ z
  rw [← sub_eq_zero, ← map_sub]
  change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
  rw [ellipticParamPoint_eq_zero_iff]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hdvd0 : (m : ℤ) ∣ (((v 0).val : ℤ) - a₁) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
    dsimp [v]; simp
  have hdvd1 : (m : ℤ) ∣ (((v 1).val : ℤ) - a₂) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
    dsimp [v]; simp
  obtain ⟨q₀, hq₀⟩ := hdvd0
  obtain ⟨q₁, hq₁⟩ := hdvd1
  refine ⟨q₀, q₁, ?_⟩
  have hq₀C : (((v 0).val : ℂ) - (a₁ : ℂ)) = (m : ℂ) * (q₀ : ℂ) := by exact_mod_cast hq₀
  have hq₁C : (((v 1).val : ℂ) - (a₂ : ℂ)) = (m : ℂ) * (q₁ : ℂ) := by exact_mod_cast hq₁
  have hz_eq : z = ((a₁ : ℂ) * (ω₁ : ℂ) + (a₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ) := by
    rw [eq_div_iff hm_ne]
    linear_combination hmz_eq
  rw [hz_eq]
  field_simp [hm_ne]
  linear_combination (ω₁ : ℂ) * hq₀C + ((ω₁ : ℂ) * (τ : ℂ)) * hq₁C

/-- Unconditional analytic torsion equivalence tower across all levels `ellLvl ℓ n = ℓ ^ (n + 1)`. -/
def analyticTorsionEquiv
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (ℓ : ℕ) [NeZero ℓ] (n : ℕ) :
    (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
      torsionAddSubgroup
        (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
        (ellLvl ℓ n) :=
  haveI : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
  AddEquiv.ofBijective (D.torsionHom (ellLvl ℓ n)) (torsionHom_bijective D (ellLvl ℓ n))

theorem analyticTorsionEquiv_toAddMonoidHom
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (ℓ : ℕ) [NeZero ℓ] (n : ℕ) :
    have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
    (analyticTorsionEquiv D ℓ n).toAddMonoidHom = D.torsionHom (ellLvl ℓ n) :=
  rfl

theorem analyticTorsionEquiv_compat
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (ℓ : ℕ) [NeZero ℓ] (σ : GQ) (n : ℕ) :
    have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
    have : NeZero (ellLvl ℓ (n + 1)) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) (n + 1)⟩
    (galoisTorsionRep (analyticTorsionEquiv D ℓ (n + 1)) σ).val.map
      (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
    (galoisTorsionRep (analyticTorsionEquiv D ℓ n) σ).val := by
  have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
  have : NeZero (ellLvl ℓ (n + 1)) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) (n + 1)⟩
  let Ψ_an := analyticTorsionEquiv D ℓ
  let φ := ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))
  have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hdvd : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
  have hquot : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
    Nat.mul_div_right ℓ (ellLvl_pos hℓ_pos n)
  ext a b
  set col_b := (galoisTorsionRep (Ψ_an (n + 1)) σ).val.mulVec (Pi.single b 1)
  have hpt_hi : Point.map σ.toAlgHom (Ψ_an (n + 1) (Pi.single b 1)).1 =
      (Ψ_an (n + 1) col_b).1 :=
    (galoisTorsionRep_mulVec_iff (Ψ_an (n + 1)) σ (Pi.single b 1) col_b).mp rfl
  have hpt_lo := congrArg (fun P ↦ ℓ • P) hpt_hi
  rw [← map_nsmul] at hpt_lo
  have hlhs : ℓ • (Ψ_an (n + 1) (Pi.single b 1)).1 = (Ψ_an n (Pi.single b 1)).1 := by
    have h1 := D.div_nsmul_torsionHom hdvd (Pi.single b (1 : ZMod (ellLvl ℓ (n + 1))))
    rw [hquot] at h1
    refine h1.trans (congrArg Subtype.val (congrArg (D.torsionHom (ellLvl ℓ n)) ?_))
    ext j; by_cases hj : j = b <;> simp [hj]
  have hrhs : ℓ • (Ψ_an (n + 1) col_b).1 = (Ψ_an n (fun j ↦ φ (col_b j))).1 := by
    have h1 := D.div_nsmul_torsionHom hdvd col_b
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

/-- Explicit action of standard complex conjugation `conjQ : GQ` on `D.analyticTorsionEquiv ℓ n`
whenever `cexp (2 * π * I * τ) = q_r ∈ ℝ \ {0}` (`|q_r| < 1`): there exists `k₂ : ℤ` (`2 * τ.re = k₂`)
such that `(galoisTorsionRep (D.analyticTorsionEquiv ℓ n) conjQ).val = !![1, k₂; 0, -1]` for every
`n : ℕ`. -/
theorem galoisTorsionRep_conjQ
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ q_r : ℝ} {hω₁ : 0 < ω₁} (hq0 : 0 < |q_r|) (hq1 : |q_r| < 1)
    {τ : UpperHalfPlane} (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ))
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S)
    (ℓ : ℕ) [NeZero ℓ] :
    ∃ k₂ : ℤ, ∀ n : ℕ,
      have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
      (galoisTorsionRep (analyticTorsionEquiv D ℓ n) conjQ).val =
        !![(1 : ZMod (ellLvl ℓ n)), (k₂ : ZMod (ellLvl ℓ n)); 0, -1] := by
  let _ := shortComplex_isElliptic A B
  have hq_ne0 : q_r ≠ 0 := abs_pos.mp hq0
  have hq2_pos : 0 < q_r ^ 2 := sq_pos_of_ne_zero hq_ne0
  have hqC1 : ‖(q_r : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq1
  -- Deduce `2 * (τ : ℂ).re = k₂` for an integer `k₂ : ℤ` from `cexp (4 * π * I * τ) = q_r ^ 2 > 0`:
  have hexp2 : cexp (2 * (Real.pi : ℂ) * I * (2 * (τ : ℂ))) = ((q_r ^ 2 : ℝ) : ℂ) := by
    have hmul : 2 * (Real.pi : ℂ) * I * (2 * (τ : ℂ)) = (2 : ℕ) * (2 * (Real.pi : ℂ) * I * (τ : ℂ)) := by
      push_cast; ring
    rw [hmul, Complex.exp_nat_mul, hq_eq]
    push_cast; rfl
  have hexp_re_im :
      2 * (Real.pi : ℂ) * I * (2 * (τ : ℂ)) =
        ((-4 * Real.pi * (τ : ℂ).im : ℝ) : ℂ) + ((4 * Real.pi * (τ : ℂ).re : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp <;> ring
  have hnorm_q2 : Real.exp (-4 * Real.pi * (τ : ℂ).im) = q_r ^ 2 := by
    have hn := congrArg norm hexp2
    rw [hexp_re_im, Complex.norm_exp, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq2_pos] at hn
    exact hn
  have hexp_phase : cexp (((4 * Real.pi * (τ : ℂ).re : ℝ) : ℂ) * I) = 1 := by
    have hmul : cexp (((-4 * Real.pi * (τ : ℂ).im : ℝ) : ℂ)) *
        cexp (((4 * Real.pi * (τ : ℂ).re : ℝ) : ℂ) * I) = ((q_r ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.exp_add, ← hexp_re_im, hexp2]
    rw [← Complex.ofReal_exp, hnorm_q2] at hmul
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hq2_pos.ne')
      (hmul.trans (mul_one _).symm)
  obtain ⟨k₂, hk₂_raw⟩ := Complex.exp_eq_one_iff.mp hexp_phase
  have hk₂_tau : starRingEnd ℂ (τ : ℂ) = (k₂ : ℂ) - (τ : ℂ) := by
    have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hc : ((2 * (τ : ℂ).re : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * I) =
        (k₂ : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      push_cast at hk₂_raw ⊢
      linear_combination hk₂_raw
    have h2re : 2 * τ.re = (k₂ : ℝ) := by
      simpa using (show 2 * (τ : ℂ).re = (k₂ : ℝ) from by exact_mod_cast mul_right_cancel₀ h2pi_ne hc)
    apply Complex.ext
    · simp; linarith
    · simp
  -- Complex conjugation commutes with `ellipticParamPoint`:
  have hconj_X : ∀ z : ℂ,
      starRingEnd ℂ (XE ω₁ (q_r : ℂ) z) = XE ω₁ (q_r : ℂ) (starRingEnd ℂ z) := by
    intro z
    have hconj_u : starRingEnd ℂ (uParam ω₁ z) = (uParam ω₁ (starRingEnd ℂ z))⁻¹ := by
      unfold uParam
      rw [← Complex.exp_conj, ← Complex.exp_neg]
      congr 1
      simp [map_div₀, map_ofNat]
      ring
    have hconj_q : starRingEnd ℂ (q_r : ℂ) = (q_r : ℂ) := Complex.conj_ofReal q_r
    have hconj_XK : ∀ v : ℂ, starRingEnd ℂ (tateXKernel v) = tateXKernel (starRingEnd ℂ v) := by
      intro v; unfold tateXKernel; simp
    have hconj_s1 : starRingEnd ℂ (tateS 1 (q_r : ℂ)) = tateS 1 (q_r : ℂ) :=
      Complex.conj_eq_iff_im.mpr (im_tateS_ofReal hq1 1)
    have hconj_tx : starRingEnd ℂ (tateShortX (uParam ω₁ z) (q_r : ℂ)) =
        tateShortX (uParam ω₁ (starRingEnd ℂ z)) (q_r : ℂ) := by
      have h1 : starRingEnd ℂ (tateShortX (uParam ω₁ z) (q_r : ℂ)) =
          tateShortX (starRingEnd ℂ (uParam ω₁ z)) (q_r : ℂ) := by
        unfold tateShortX
        rw [tateX_eq_series (uParam ω₁ z) (q_r : ℂ),
          tateX_eq_series (starRingEnd ℂ (uParam ω₁ z)) (q_r : ℂ)]
        simp only [map_add, map_sub, map_mul, map_div₀, map_ofNat, map_one, map_pow, map_inv₀,
          hconj_s1, hconj_XK, hconj_q, Complex.conj_tsum]
      rw [h1, hconj_u, tateShortX_inv]
    have hconj_lam : starRingEnd ℂ (scaleLam ω₁) = -scaleLam ω₁ := by
      unfold scaleLam; simp [map_div₀, map_ofNat]; ring
    unfold XE
    rw [map_mul, map_pow, hconj_lam, hconj_tx]
    ring
  have hconj_Y : ∀ z : ℂ,
      starRingEnd ℂ (YE ω₁ (q_r : ℂ) z) = YE ω₁ (q_r : ℂ) (starRingEnd ℂ z) := by
    intro z
    have hconj_u : starRingEnd ℂ (uParam ω₁ z) = (uParam ω₁ (starRingEnd ℂ z))⁻¹ := by
      unfold uParam
      rw [← Complex.exp_conj, ← Complex.exp_neg]
      congr 1
      simp [map_div₀, map_ofNat]
      ring
    have hconj_q : starRingEnd ℂ (q_r : ℂ) = (q_r : ℂ) := Complex.conj_ofReal q_r
    have hconj_XK : ∀ v : ℂ, starRingEnd ℂ (tateXKernel v) = tateXKernel (starRingEnd ℂ v) := by
      intro v; unfold tateXKernel; simp
    have hconj_YK : ∀ v : ℂ, starRingEnd ℂ (tateYKernel v) = tateYKernel (starRingEnd ℂ v) := by
      intro v; unfold tateYKernel; simp
    have hconj_s1 : starRingEnd ℂ (tateS 1 (q_r : ℂ)) = tateS 1 (q_r : ℂ) :=
      Complex.conj_eq_iff_im.mpr (im_tateS_ofReal hq1 1)
    have hconj_ty : starRingEnd ℂ (tateShortY (uParam ω₁ z) (q_r : ℂ)) =
        -tateShortY (uParam ω₁ (starRingEnd ℂ z)) (q_r : ℂ) := by
      have h1 : starRingEnd ℂ (tateShortY (uParam ω₁ z) (q_r : ℂ)) =
          tateShortY (starRingEnd ℂ (uParam ω₁ z)) (q_r : ℂ) := by
        unfold tateShortY tateY tateX bilateralTateSum
        simp only [map_add, map_sub, map_mul, map_div₀, map_ofNat, map_pow, map_inv₀,
          hconj_s1, hconj_YK, hconj_XK, hconj_q, Complex.conj_tsum]
      rw [h1, hconj_u, complex_tateShortY_inv hqC1]
    have hconj_lam : starRingEnd ℂ (scaleLam ω₁) = -scaleLam ω₁ := by
      unfold scaleLam; simp [map_div₀, map_ofNat]; ring
    unfold YE
    rw [map_mul, map_pow, hconj_lam, hconj_ty]
    ring
  have hconj_Λ : ∀ {z : ℂ}, z ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) ↔
      starRingEnd ℂ z ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    have himp : ∀ {w : ℂ}, w ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) →
        starRingEnd ℂ w ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
      rintro w ⟨m₁, m₂, rfl⟩
      refine ⟨m₁ + m₂ * k₂, -m₂, ?_⟩
      simp only [map_add, map_mul, map_intCast, Complex.conj_ofReal, hk₂_tau]
      push_cast; ring
    intro z
    exact ⟨himp, fun h ↦ by simpa using himp h⟩
  have hconj_qbarPt : ∀ (P : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point)
      (z : ℂ),
      qbarToComplexPoint A B P = ellipticParamPoint hω₁ τ hA_τ hB_τ z →
      qbarToComplexPoint A B (Point.map conjQ.toAlgHom P) =
        ellipticParamPoint hω₁ τ hA_τ hB_τ (starRingEnd ℂ z) := by
    intro P z hPz
    cases P with
    | zero =>
      change qbarToComplexPoint A B 0 = ellipticParamPoint hω₁ τ hA_τ hB_τ z at hPz
      rw [map_zero] at hPz
      have hz_Λ : z ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) :=
        (ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ z).mp hPz.symm
      change qbarToComplexPoint A B (Point.map conjQ.toAlgHom 0) = _
      rw [Point.map_zero, map_zero,
        (ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ (starRingEnd ℂ z)).mpr (hconj_Λ.mp hz_Λ)]
    | some x y hns =>
      have hz_not : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
        intro hmem
        rw [(ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ z).mpr hmem] at hPz
        dsimp [qbarToComplexPoint] at hPz
        rw [Point.map_some, affineEqPointEquiv_some] at hPz
        nomatch hPz
      have hcz_not : starRingEnd ℂ z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) :=
        mt hconj_Λ.mpr hz_not
      obtain ⟨_, hpt_z⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz_not
      obtain ⟨_, hpt_cz⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hcz_not
      rw [hpt_z] at hPz
      dsimp [qbarToComplexPoint] at hPz
      rw [Point.map_some, affineEqPointEquiv_some] at hPz
      have hinj := Affine.Point.some.inj hPz
      rw [Point.map_some, hpt_cz]
      dsimp [qbarToComplexPoint]
      erw [Point.map_some, affineEqPointEquiv_some]
      congr 1
      · have hx_eq : (x : ℂ) = XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z := hinj.1
        change (conjQ x : ℂ) = XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (starRingEnd ℂ z)
        rw [coe_conjQ, hx_eq, hq_eq, hconj_X]
      · have hy_eq : (y : ℂ) = YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z := hinj.2
        change (conjQ y : ℂ) = YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (starRingEnd ℂ z)
        rw [coe_conjQ, hy_eq, hq_eq, hconj_Y]
  refine ⟨k₂, fun n ↦ ?_⟩
  have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
  let M := ellLvl ℓ n
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  let Ψ := analyticTorsionEquiv D ℓ n
  let R_mat : Matrix (Fin 2) (Fin 2) (ZMod M) := !![1, (k₂ : ZMod M); 0, -1]
  have hcol : ∀ b : Fin 2,
      (galoisTorsionRep Ψ conjQ).val.mulVec (Pi.single b 1) = R_mat.mulVec (Pi.single b 1) := by
    intro b
    apply (galoisTorsionRep_mulVec_iff Ψ conjQ (Pi.single b 1) _).mpr
    apply qbarToComplexPoint_injective A B
    have h1 := hconj_qbarPt (Ψ (Pi.single b 1)).1 _
      (D.qbarToComplexPoint_torsionHom M (Pi.single b 1))
    rw [h1]
    change _ = qbarToComplexPoint A B (D.torsionHom M (R_mat.mulVec (Pi.single b 1))).1
    rw [D.qbarToComplexPoint_torsionHom M]
    let φ := ellipticParamAddHom hω₁ τ hA_τ hB_τ
    change φ _ = φ _
    rw [← sub_eq_zero, ← map_sub]
    change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
    rw [ellipticParamPoint_eq_zero_iff]
    fin_cases b
    · dsimp only
      refine ⟨0, 0, ?_⟩
      have h0 : Pi.single (0 : Fin 2) (1 : ZMod M) = ![1, 0] := by
        ext i; fin_cases i <;> rfl
      have hR0 : R_mat.mulVec ![1, 0] = ![(1 : ZMod M), 0] := by
        ext i; fin_cases i <;> simp [R_mat, Matrix.mulVec, dotProduct]
      erw [h0, hR0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ZMod.val_zero,
        Nat.cast_zero, zero_mul, add_zero, map_div₀, map_mul,
        Complex.conj_ofReal, Complex.conj_natCast, sub_self]
      ring
    · dsimp only
      have h1_vec : Pi.single (1 : Fin 2) (1 : ZMod M) = ![0, 1] := by
        ext i; fin_cases i <;> rfl
      have hR1 : R_mat.mulVec ![0, 1] = ![(k₂ : ZMod M), -1] := by
        ext i; fin_cases i <;> simp [R_mat, Matrix.mulVec, dotProduct]
      erw [h1_vec, hR1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ZMod.val_zero]
      have hd0 : (M : ℤ) ∣ (((1 : ZMod M).val : ℤ) * k₂ - (((k₂ : ZMod M).val : ℤ))) := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp ?_
        simp
      have hd1 : (M : ℤ) ∣ (-(((1 : ZMod M).val : ℤ)) - (((-1 : ZMod M).val : ℤ))) := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp ?_
        simp
      obtain ⟨q₀, hq₀⟩ := hd0
      obtain ⟨q₁, hq₁⟩ := hd1
      refine ⟨q₀, q₁, ?_⟩
      have hq₀C : (((1 : ZMod M).val : ℂ) * (k₂ : ℂ) - (((k₂ : ZMod M).val : ℂ))) =
          (M : ℂ) * (q₀ : ℂ) := by exact_mod_cast hq₀
      have hq₁C : (-(((1 : ZMod M).val : ℂ)) - (((-1 : ZMod M).val : ℂ))) =
          (M : ℂ) * (q₁ : ℂ) := by exact_mod_cast hq₁
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_natCast,
        hk₂_tau, Nat.cast_zero, zero_mul, zero_add]
      field_simp [hM_ne]
      linear_combination (ω₁ : ℂ) * hq₀C + ((ω₁ : ℂ) * (τ : ℂ)) * hq₁C
  ext a b
  simpa [Ψ, R_mat, Matrix.mulVec_single_one] using congrFun (hcol b) a

theorem exists_padicInt_of_ellLvl_seq {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [NeZero ℓ]
    (x : ∀ n : ℕ, ZMod (ellLvl ℓ n))
    (hx : ∀ n : ℕ, ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n)) (x (n + 1)) = x n) :
    ∃ z : ℤ_[ℓ], ∀ n : ℕ, toZModEllLvl ℓ n z = x n := by
  let p_ℓ : Nat.Primes := ⟨ℓ, hℓ.out⟩
  let s (n : ℕ) : Set ℤ_[ℓ] := {z | toZModEllLvl ℓ n z = x n}
  have hc (n : ℕ) : IsClosed (s n) := by
    have hcont : Continuous (toZModEllLvl ℓ n) := by
      have heq : (toZModEllLvl ℓ n : ℤ_[ℓ] → ZMod (ellLvl ℓ n)) =
          fun z ↦ ZHat.mod (ellLvl ℓ n) (Function.update (0 : ZHat) p_ℓ z) := by
        ext z
        have hcomp := DFunLike.congr_fun (toZModEllLvl_comp_proj ℓ n)
          (Function.update (0 : ZHat) p_ℓ z)
        have hproj : ZHat.proj p_ℓ (Function.update (0 : ZHat) p_ℓ z) = z := by
          change Function.update (0 : ZHat) p_ℓ z p_ℓ = z
          exact @Function.update_self Nat.Primes (fun p ↦ ℤ_[p.1]) _ p_ℓ z (0 : ZHat)
        change toZModEllLvl ℓ n (ZHat.proj p_ℓ (Function.update (0 : ZHat) p_ℓ z)) = _ at hcomp
        rwa [hproj] at hcomp
      have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
      rw [heq]
      exact (ZHat.continuous_mod (ellLvl ℓ n)).comp (continuous_const.update p_ℓ continuous_id)
    exact isClosed_eq hcont continuous_const
  have hne (n : ℕ) : (s n).Nonempty :=
    ⟨((x n).val : ℤ_[ℓ]), by simp [s]⟩
  have hd (n : ℕ) : s (n + 1) ⊆ s n := by
    intro z hz
    dsimp [s] at hz ⊢
    rw [← hx n, ← hz]
    have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
    have : NeZero (ellLvl ℓ (n + 1)) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) (n + 1)⟩
    let y : ZHat := Function.update (0 : ZHat) p_ℓ z
    have hproj : ZHat.proj p_ℓ y = z :=
      @Function.update_self Nat.Primes (fun p ↦ ℤ_[p.1]) _ p_ℓ z (0 : ZHat)
    have hy1 : toZModEllLvl ℓ (n + 1) z = ZHat.mod (ellLvl ℓ (n + 1)) y := by
      have h1 := DFunLike.congr_fun (toZModEllLvl_comp_proj ℓ (n + 1)) y
      change toZModEllLvl ℓ (n + 1) (ZHat.proj p_ℓ y) = _ at h1
      rwa [hproj] at h1
    have hy0 : toZModEllLvl ℓ n z = ZHat.mod (ellLvl ℓ n) y := by
      have h0 := DFunLike.congr_fun (toZModEllLvl_comp_proj ℓ n) y
      change toZModEllLvl ℓ n (ZHat.proj p_ℓ y) = _ at h0
      rwa [hproj] at h0
    rw [hy1, hy0, ZMod.castHom_apply]
    exact (ZHat.cast_mod (ellLvl_dvd_succ ℓ n) y).symm
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s hd hne (hc 0).isCompact hc |> fun ⟨z, hz⟩ ↦ ⟨z, Set.mem_iInter.mp hz⟩

/-- Projective-limit `ℓ`-adic torsion matrix `padicTorsionMat Ψ_an hcompat σ : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]`
built from any compatible `ℓ^{n+1}`-torsion basis tower `Ψ_an`. -/
def padicTorsionMat
    {W : WeierstrassCurve ℚ} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup (Affine.baseChange W.toAffine qbar) (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val)
    (σ : GQ) : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] :=
  fun i j ↦
    (exists_padicInt_of_ellLvl_seq
      (fun n ↦
        haveI : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
        (galoisTorsionRep (Ψ_an n) σ).val i j)
      (fun n ↦ congrFun (congrFun (hcompat σ n) i) j)).choose

@[simp]
theorem toZModEllLvl_padicTorsionMat
    {W : WeierstrassCurve ℚ} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup (Affine.baseChange W.toAffine qbar) (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val)
    (σ : GQ) (n : ℕ) (i j : Fin 2) :
    have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
    toZModEllLvl ℓ n (padicTorsionMat Ψ_an hcompat σ i j) =
      (galoisTorsionRep (Ψ_an n) σ).val i j := by
  dsimp [padicTorsionMat]
  exact (exists_padicInt_of_ellLvl_seq
    (fun m ↦
      have : NeZero (ellLvl ℓ m) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) m⟩
      (galoisTorsionRep (Ψ_an m) σ).val i j)
    (fun m ↦ congrFun (congrFun (hcompat σ m) i) j)).choose_spec n

theorem padicTorsionMat_map_toZModEllLvl
    {W : WeierstrassCurve ℚ} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup (Affine.baseChange W.toAffine qbar) (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val)
    (σ : GQ) (n : ℕ) :
    have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
    (padicTorsionMat Ψ_an hcompat σ).map (toZModEllLvl ℓ n) =
      (galoisTorsionRep (Ψ_an n) σ).val := by
  ext i j
  exact toZModEllLvl_padicTorsionMat Ψ_an hcompat σ n i j

@[simp]
theorem padicTorsionMat_one
    {W : WeierstrassCurve ℚ} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup (Affine.baseChange W.toAffine qbar) (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val) :
    padicTorsionMat Ψ_an hcompat 1 = 1 := by
  refine Matrix.ext fun i j ↦ padicInt_ext_of_toZModEllLvl (ℓ := ℓ) fun n ↦ ?_
  have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
  rw [toZModEllLvl_padicTorsionMat, map_one, Units.val_one]
  fin_cases i <;> fin_cases j <;> simp

theorem padicTorsionMat_mul
    {W : WeierstrassCurve ℚ} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup (Affine.baseChange W.toAffine qbar) (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val)
    (σ τ_g : GQ) :
    padicTorsionMat Ψ_an hcompat (σ * τ_g) =
      padicTorsionMat Ψ_an hcompat σ * padicTorsionMat Ψ_an hcompat τ_g := by
  refine Matrix.ext fun i j ↦ padicInt_ext_of_toZModEllLvl (ℓ := ℓ) fun n ↦ ?_
  have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
  rw [toZModEllLvl_padicTorsionMat, map_mul, Units.val_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul,
    toZModEllLvl_padicTorsionMat]

/-- General affine monodromy action of arbitrary `σ : GK K_gauss` on `EF.cVec M (.of q_path)`:
without assuming `σ` fixes `M`-torsion, `EF.cVec M (ProPath.galK D.pt2 D.pt3 σ (.of q_path)) =
(galoisTorsionRep Ψ_M (σ : GQ)).val *ᵥ EF.cVec M (.of q_path) + u_kum`. -/
theorem cVec_galK_general
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    {D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S}
    (EF : EllipticPeriodFrame D) (M : ℕ) [NeZero M]
    (Ψ_M : (Fin 2 → ZMod M) ≃+
      torsionAddSubgroup
        (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar) M)
    (hΨ_M : Ψ_M.toAddMonoidHom = D.torsionHom M)
    (σ : GK K_gauss)
    (u_kum : Fin 2 → ZMod M)
    (hdiv_shift : Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
        (σ : GQ).toAlgHom (D.divPt M) = D.divPt M + (D.torsionHom M u_kum).1)
    (q_path : πpath (D.pt2.extend (algebraMap K_gauss ℂ))
      (D.pt3.extend (algebraMap K_gauss ℂ))) :
    EF.cVec M (ProPath.galK D.pt2 D.pt3 σ (.of q_path)) =
      (galoisTorsionRep Ψ_M (σ : GQ)).val.mulVec (EF.cVec M (.of q_path)) + u_kum := by
  have hΨ_apply : ∀ v : Fin 2 → ZMod M, Ψ_M v = D.torsionHom M v :=
    fun v ↦ DFunLike.congr_fun hΨ_M v
  let hm : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  let B_M := ellDivFinEt K_gauss D.x_S hω₁ τ hA_τ hB_τ hm
  let hrel := ProPath.galK_rel D.pt2 D.pt3 σ (.of q_path) (galRes_liftGQ (σ : GQ))
  have hconj2 : Sol.conj (liftGQ (σ : GQ)) hrel.source (EF.fiberPt2 M 0) =
      EF.fiberPt2 M ((2 : ZMod M) • u_kum) := by
    refine ellDivFiber_ext ?_
    change liftGQ (σ : GQ) (EF.fiberPt2 M 0 _) = _
    dsimp [EllipticPeriodFrame.fiberPt2]
    rw [ellDivFiberPt_root, ellDivFiberPt_root]
    have hq_0 := ellDiv_coords_mem_qbar hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt2 D.u₂ D.hφ_2 hm
      (D.param2_mem_sub M ((0 : ZMod M).val : ℤ) ((0 : ZMod M).val : ℤ))
    have hq_2 := ellDiv_coords_mem_qbar hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt2 D.u₂ D.hφ_2 hm
      (D.param2_mem_sub M ((((2 : ZMod M) • u_kum) 0).val : ℤ)
        ((((2 : ZMod M) • u_kum) 1).val : ℤ))
    have hpt_map : Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
        (σ : GQ).toAlgHom (D.divPt2 M 0 0) =
        D.divPt2 M ((((2 : ZMod M) • u_kum) 0).val : ℤ)
          ((((2 : ZMod M) • u_kum) 1).val : ℤ) := by
      rw [D.divPt2_eq_add_torsionHom M ((((2 : ZMod M) • u_kum) 0).val : ℤ)
          ((((2 : ZMod M) • u_kum) 1).val : ℤ),
        D.divPt2_zero_eq_two_nsmul M, map_nsmul, hdiv_shift, nsmul_add]
      congr 1
      have h2t : (2 : ℕ) • (D.torsionHom M u_kum).1 =
          (D.torsionHom M ((2 : ℕ) • u_kum)).1 := by
        rw [map_nsmul, AddSubgroup.coe_nsmul]
      rw [h2t]
      refine congrArg Subtype.val (congrArg (D.torsionHom M) ?_)
      ext b; fin_cases b <;> simp [two_smul] <;> ring
    have h0_zero : ((0 : ZMod M).val : ℤ) = 0 := by simp
    have hpt_iff := (point_map_liftAnalyticQbarPoint_eq_iff hω₁ τ hA_τ hB_τ (σ : GQ)
      hq_0.1 hq_0.2.1 hq_0.2.2 hq_2.1 hq_2.2.1 hq_2.2.2).mp (by
        simpa only [AnalyticPointData.divPt2, h0_zero] using hpt_map)
    rw [← liftGQ_apply (σ : GQ) ⟨_, hq_0.2.1⟩] at hpt_iff
    exact hpt_iff.1
  have hconj3 : ∀ w : Fin 2 → ZMod M,
      Sol.conj (liftGQ (σ : GQ)) hrel.target (EF.fiberPt3 M w) =
        EF.fiberPt3 M ((3 : ZMod M) • u_kum + (galoisTorsionRep Ψ_M (σ : GQ)).val.mulVec w) := by
    intro w
    refine ellDivFiber_ext ?_
    change liftGQ (σ : GQ) (EF.fiberPt3 M w _) = _
    dsimp [EllipticPeriodFrame.fiberPt3]
    rw [ellDivFiberPt_root, ellDivFiberPt_root]
    have hq_w := ellDiv_coords_mem_qbar hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt3 D.u₃ D.hφ_3 hm
      (D.param3_mem_sub M ((w 0).val : ℤ) ((w 1).val : ℤ))
    let w_rep := (galoisTorsionRep Ψ_M (σ : GQ)).val.mulVec w
    let w' := (3 : ZMod M) • u_kum + w_rep
    have hq_w' := ellDiv_coords_mem_qbar hω₁ τ hA_τ hB_τ D.hz_S D.hx_S D.pt3 D.u₃ D.hφ_3 hm
      (D.param3_mem_sub M ((w' 0).val : ℤ) ((w' 1).val : ℤ))
    have hw_cast : (![(((w 0).val : ℤ) : ZMod M), (((w 1).val : ℤ) : ZMod M)] : Fin 2 → ZMod M) = w := by
      ext b; fin_cases b <;> simp
    have hσ_tors : Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
        (σ : GQ).toAlgHom (D.torsionHom M w).1 = (D.torsionHom M w_rep).1 := by
      rw [← hΨ_apply w, ← hΨ_apply w_rep]
      exact (galoisTorsionRep_mulVec_iff Ψ_M (σ : GQ) w w_rep).mp rfl
    have hpt_map : Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
        (σ : GQ).toAlgHom (D.divPt3 M ((w 0).val : ℤ) ((w 1).val : ℤ)) =
        D.divPt3 M ((w' 0).val : ℤ) ((w' 1).val : ℤ) := by
      rw [D.divPt3_eq_add_torsionHom M ((w 0).val : ℤ) ((w 1).val : ℤ),
        D.divPt3_eq_add_torsionHom M ((w' 0).val : ℤ) ((w' 1).val : ℤ),
        hw_cast, D.divPt3_zero_eq_three_nsmul M, map_add, map_nsmul, hdiv_shift,
        hσ_tors, nsmul_add, add_assoc]
      congr 1
      have h3t : (3 : ℕ) • (D.torsionHom M u_kum).1 + (D.torsionHom M w_rep).1 =
          (D.torsionHom M ((3 : ℕ) • u_kum + w_rep)).1 := by
        rw [map_add, map_nsmul, AddSubgroup.coe_add, AddSubgroup.coe_nsmul]
      rw [h3t]
      refine congrArg Subtype.val (congrArg (D.torsionHom M) ?_)
      ext b; fin_cases b <;> dsimp [w'] <;> simp [nsmul_eq_mul]
    have hpt_iff := (point_map_liftAnalyticQbarPoint_eq_iff hω₁ τ hA_τ hB_τ (σ : GQ)
      hq_w.1 hq_w.2.1 hq_w.2.2 hq_w'.1 hq_w'.2.1 hq_w'.2.2).mp (by
        simpa only [AnalyticPointData.divPt3] using hpt_map)
    rw [← liftGQ_apply (σ : GQ) ⟨_, hq_w.2.1⟩] at hpt_iff
    exact hpt_iff.1
  have htr_eq := hrel.tr_conj B_M (EF.fiberPt2 M 0)
  rw [hconj2, EF.proPath_tr_fiberPt2 M (.of q_path) 0, zero_add,
    EF.proPath_tr_fiberPt2 M (ProPath.galK D.pt2 D.pt3 σ (.of q_path)) ((2 : ZMod M) • u_kum),
    hconj3 (EF.cVec M (.of q_path))] at htr_eq
  have hinj := EF.fiberPt3_injective M htr_eq
  ext b
  have hb := congrFun hinj b
  dsimp at hb ⊢
  linear_combination hb

private theorem GHom_topLeft_and_row3
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    {D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S}
    (EF : EllipticPeriodFrame D)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hΨ_hom : ∀ n : ℕ,
      have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
      (Ψ_an n).toAddMonoidHom = D.torsionHom (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val)
    (σ : GK K_gauss) :
    (∀ a b : Fin 2,
      EF.GHom ℓ σ ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ =
        padicTorsionMat Ψ_an hcompat (σ : GQ) a b) ∧
    EF.GHom ℓ σ 0 2 = 0 ∧
    EF.GHom ℓ σ 1 2 = 0 ∧
    (∀ j : Fin 4, EF.GHom ℓ σ 3 j = (![0, 0, 0, 1] : Fin 4 → ℤ_[ℓ]) j) := by
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let p_ℓ : Nat.Primes := ⟨ℓ, hℓ.out⟩
  -- Existence of Kummer vector `u_n` at every level `n`:
  have hex_kum : ∀ n : ℕ,
      have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
      ∃ u_n : Fin 2 → ZMod (ellLvl ℓ n),
        Point.map (W' := E.toAffine) (σ : GQ).toAlgHom (D.divPt (ellLvl ℓ n)) =
          D.divPt (ellLvl ℓ n) + (D.torsionHom (ellLvl ℓ n) u_n).1 := by
    intro n
    have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
    let T_n := Point.map (W' := E.toAffine) (σ : GQ).toAlgHom (D.divPt (ellLvl ℓ n)) -
      D.divPt (ellLvl ℓ n)
    have hTn : T_n ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) := by
      change (ellLvl ℓ n) • T_n = 0
      have h1 : (ellLvl ℓ n) • Point.map (W' := E.toAffine) (σ : GQ).toAlgHom
          (D.divPt (ellLvl ℓ n)) = (ellLvl ℓ n) • D.divPt (ellLvl ℓ n) := by
        rw [← map_nsmul, D.nsmul_divPt, point_map_toBaseChangePoint E (σ : GQ).toAlgHom S]
      have hsplit : Point.map (W' := E.toAffine) (σ : GQ).toAlgHom (D.divPt (ellLvl ℓ n)) =
          T_n + D.divPt (ellLvl ℓ n) := by dsimp [T_n]; abel
      have h2 := congrArg (fun X ↦ (ellLvl ℓ n) • X) hsplit
      rw [nsmul_add, h1] at h2
      exact add_right_cancel (h2.symm.trans (zero_add _).symm)
    let u_n := (Ψ_an n).symm ⟨T_n, hTn⟩
    refine ⟨u_n, ?_⟩
    have hΨu : (D.torsionHom (ellLvl ℓ n) u_n).1 = T_n := by
      have hc : Ψ_an n u_n = D.torsionHom (ellLvl ℓ n) u_n :=
        DFunLike.congr_fun (hΨ_hom n) u_n
      rw [← hc]
      exact congrArg Subtype.val ((Ψ_an n).apply_symm_apply ⟨T_n, hTn⟩)
    rw [hΨu]; dsimp [T_n]; abel
  -- Mod-`ellLvl ℓ n` evaluation of rows `0` and `1` on columns `0, 1, 2`:
  have hmod_rows01 : ∀ (n : ℕ) (a : Fin 2),
      have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
      toZModEllLvl ℓ n (EF.GHom ℓ σ ⟨a.1, by omega⟩ 0) =
        (galoisTorsionRep (Ψ_an n) (σ : GQ)).val a 0 ∧
      toZModEllLvl ℓ n (EF.GHom ℓ σ ⟨a.1, by omega⟩ 1) =
        (galoisTorsionRep (Ψ_an n) (σ : GQ)).val a 1 ∧
      toZModEllLvl ℓ n (EF.GHom ℓ σ ⟨a.1, by omega⟩ 2) = 0 := by
    intro n a
    have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
    obtain ⟨u_n, hu_n⟩ := hex_kum n
    let M := ellLvl ℓ n
    let R_n := (galoisTorsionRep (Ψ_an n) (σ : GQ)).val
    have hmap_G : (EF.GHom ℓ σ).map (toZModEllLvl ℓ n) =
        (EF.Z_mat.map (Int.cast : ℤ → ZMod M)) *
          (GeneralLinearGroup.map (ZHat.mod M) ((EF.frame.vertex 1).gal σ)).val *
          (EF.W_mat.map (Int.cast : ℤ → ZMod M)) := by
      rw [EllipticPeriodFrame.GHom_apply, EllipticPeriodFrame.GMat, Matrix.map_mul, Matrix.map_mul]
      congr 1
      · congr 1
        · ext r w; simp
        · ext u v
          change toZModEllLvl ℓ n (ZHat.proj p_ℓ (((EF.frame.vertex 1).gal σ).val u v)) =
            ZHat.mod M (((EF.frame.vertex 1).gal σ).val u v)
          exact DFunLike.congr_fun (toZModEllLvl_comp_proj ℓ n) _
      · ext w j; simp
    let N_mod := (GeneralLinearGroup.map (ZHat.mod M) ((EF.frame.vertex 1).gal σ)).val
    let Z_mod := EF.Z_mat.map (Int.cast : ℤ → ZMod M)
    have hpath_row : ∀ (q_path : πpath (D.pt2.extend (algebraMap K_gauss ℂ))
          (D.pt3.extend (algebraMap K_gauss ℂ))) (a₀ a₁ a₂ : ℤ),
        EF.Z_mat *ᵥ (EF.b.betti ℤ 1 q_path).coeff = ![a₀, a₁, a₂, 1] →
        (Z_mod *ᵥ (N_mod *ᵥ (Int.cast ∘ (EF.b.betti ℤ 1 q_path).coeff))) ⟨a.1, by omega⟩ =
          (R_n.mulVec ![(a₀ : ZMod M), (a₁ : ZMod M)]) a + u_n a := by
      intro q_path a₀ a₁ a₂ hZq
      have hfn_eq : (Int.cast ∘ (EF.b.betti ℤ 1 q_path).coeff : Word EF.α 1 → ZMod M) =
          (EF.b.proBetti (ZMod M) 1 (.of q_path)).coeff := by
        rw [EF.b.proBetti_of]
        ext w
        rw [Function.comp_apply, Series.coeff_eq, Series.coeff_eq,
          ← EF.b.map_betti (Int.castRingHom (ZMod M)) q_path, Series.map_apply]
        rfl
      have hN_act : N_mod *ᵥ (EF.b.proBetti (ZMod M) 1 (.of q_path)).coeff =
          (EF.b.proBetti (ZMod M) 1 (ProPath.galK D.pt2 D.pt3 σ (.of q_path))).coeff :=
        EF.b.map_gal_proBetti 1 D.pt2 D.pt3 (ZHat.continuous_mod M) σ (.of q_path)
      rw [hfn_eq, hN_act]
      have hc_gal := congrFun (cVec_galK_general EF M (Ψ_an n) (hΨ_hom n) σ u_n hu_n q_path) a
      dsimp [EllipticPeriodFrame.cVec] at hc_gal
      rw [hc_gal]
      congr 1
      have hc_vec : EF.cVec M (.of q_path) = ![(a₀ : ZMod M), (a₁ : ZMod M)] := by
        ext b
        dsimp [EllipticPeriodFrame.cVec]
        rw [← hfn_eq]
        have hmap_Z : (Z_mod *ᵥ (Int.cast ∘ (EF.b.betti ℤ 1 q_path).coeff)) =
            (Int.castRingHom (ZMod M)) ∘ (EF.Z_mat *ᵥ (EF.b.betti ℤ 1 q_path).coeff) := by
          ext r
          exact (RingHom.map_mulVec (Int.castRingHom (ZMod M)) EF.Z_mat
            (EF.b.betti ℤ 1 q_path).coeff r).symm
        rw [hmap_Z, Function.comp_apply, hZq]
        fin_cases b <;> simp
      rw [hc_vec]
    have hp := hpath_row D.p_S 0 0 0 EF.hZ_betti_p
    have hres := hpath_row (EF.γ_res.trans D.p_S) 0 0 1 EF.hZ_betti_res
    have hγ₁ := hpath_row (D.γ₁.trans D.p_S) 1 0 EF.w₁ EF.hZ_betti_γ₁
    have hγ₂ := hpath_row (D.γ₂.trans D.p_S) 0 1 EF.w₂ EF.hZ_betti_γ₂
    have hcol_eval : ∀ j : Fin 4,
        toZModEllLvl ℓ n (EF.GHom ℓ σ ⟨a.1, by omega⟩ j) =
          (Z_mod *ᵥ (N_mod *ᵥ (fun w ↦ (EF.W_mat w j : ZMod M)))) ⟨a.1, by omega⟩ := by
      intro j
      have h := congrFun (congrFun hmap_G ⟨a.1, by omega⟩) j
      rw [Matrix.map_apply] at h
      rw [h]
      dsimp [Z_mod, N_mod, Matrix.mulVec, dotProduct]
      simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have hR00 : R_n.mulVec ![(0 : ZMod M), 0] = 0 := by
      have hz : (![(0 : ZMod M), 0] : Fin 2 → ZMod M) = 0 := by ext b; fin_cases b <;> rfl
      rw [hz, Matrix.mulVec_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [hcol_eval 0]
      have hw0 : (fun w ↦ (EF.W_mat w 0 : ZMod M)) =
          ((Int.cast ∘ (EF.b.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) -
          (EF.w₁ : ZMod M) •
            ((Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
              (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) := by
        ext w; simp [EF.hW_col0 w]
      rw [hw0, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      erw [hγ₁, hp, hres]
      simp only [Int.cast_zero, Int.cast_one, hR00, Pi.zero_apply, zero_add, add_sub_cancel_right,
        sub_self, mul_zero, sub_zero]
      fin_cases a <;> simp [R_n, Matrix.mulVec, dotProduct]
    · rw [hcol_eval 1]
      have hw1 : (fun w ↦ (EF.W_mat w 1 : ZMod M)) =
          ((Int.cast ∘ (EF.b.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) -
          (EF.w₂ : ZMod M) •
            ((Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
              (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) := by
        ext w; simp [EF.hW_col1 w]
      rw [hw1, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      erw [hγ₂, hp, hres]
      simp only [Int.cast_zero, Int.cast_one, hR00, Pi.zero_apply, zero_add, add_sub_cancel_right,
        sub_self, mul_zero, sub_zero]
      fin_cases a <;> simp [R_n, Matrix.mulVec, dotProduct]
    · rw [hcol_eval 2]
      have hw2 : (fun w ↦ (EF.W_mat w 2 : ZMod M)) =
          (Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff) := by
        ext w; simp [EF.hW_col2 w]
      rw [hw2, Matrix.mulVec_sub, Matrix.mulVec_sub]
      simp only [Pi.sub_apply]
      erw [hres, hp]
      simp [hR00]
  have htopLeft : ∀ a b : Fin 2,
      EF.GHom ℓ σ ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ =
        padicTorsionMat Ψ_an hcompat (σ : GQ) a b := by
    intro a b
    refine padicInt_ext_of_toZModEllLvl (ℓ := ℓ) fun n ↦ ?_
    have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
    rw [toZModEllLvl_padicTorsionMat]
    fin_cases b
    · exact (hmod_rows01 n a).1
    · exact (hmod_rows01 n a).2.1
  have hG02 : EF.GHom ℓ σ 0 2 = 0 :=
    padicInt_ext_of_toZModEllLvl (ℓ := ℓ) fun n ↦ by simpa using (hmod_rows01 n 0).2.2
  have hG12 : EF.GHom ℓ σ 1 2 = 0 :=
    padicInt_ext_of_toZModEllLvl (ℓ := ℓ) fun n ↦ by simpa using (hmod_rows01 n 1).2.2
  -- Row `3` by augmentation invariance:
  have hrow3_path : ∀ q_path : πpath (D.pt2.extend (algebraMap K_gauss ℂ))
        (D.pt3.extend (algebraMap K_gauss ℂ)),
      ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
        (EF.galPadic ℓ σ *ᵥ (Int.cast ∘ (EF.b.betti ℤ 1 q_path).coeff))) 3 = 1 := by
    intro q_path
    have hfn : (Int.cast ∘ (EF.b.betti ℤ 1 q_path).coeff : Word EF.α 1 → ℤ_[ℓ]) =
        (EF.b.proBetti ℤ_[ℓ] 1 (.of q_path)).coeff := by
      rw [EF.b.proBetti_of]
      ext w
      rw [Function.comp_apply, Series.coeff_eq, Series.coeff_eq,
        ← EF.b.map_betti (Int.castRingHom ℤ_[ℓ]) q_path, Series.map_apply]
      rfl
    rw [hfn]
    have hact : EF.galPadic ℓ σ *ᵥ (EF.b.proBetti ℤ_[ℓ] 1 (.of q_path)).coeff =
        (EF.b.proBetti ℤ_[ℓ] 1 (ProPath.galK D.pt2 D.pt3 σ (.of q_path))).coeff :=
      EF.b.map_gal_proBetti 1 D.pt2 D.pt3 (ZHat.continuous_proj p_ℓ) σ (.of q_path)
    rw [hact]
    dsimp [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (wordEmpty EF.α)]
    · rw [EF.hZ_row3 (wordEmpty EF.α), word1Elim_empty, Int.cast_one, one_mul, Series.coeff_eq]
      exact EF.b.aug_proBetti (R := ℤ_[ℓ]) (n := 1) _
    · intro w _ hw_ne
      rcases word1_cases w with rfl | ⟨i, rfl⟩
      · exact (hw_ne rfl).elim
      · simp [EF.hZ_row3 (wordSingle i)]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hG3 : ∀ j : Fin 4, EF.GHom ℓ σ 3 j = (![0, 0, 0, 1] : Fin 4 → ℤ_[ℓ]) j := by
    intro j
    have hcol : EF.GHom ℓ σ 3 j =
        ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
          (EF.galPadic ℓ σ *ᵥ (fun w ↦ (EF.W_mat w j : ℤ_[ℓ])))) 3 := by
      rw [EllipticPeriodFrame.GHom_apply, EllipticPeriodFrame.GMat]
      dsimp [Matrix.mulVec, dotProduct]
      simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hcol]
    fin_cases j
    · change ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
          (EF.galPadic ℓ σ *ᵥ (fun w ↦ (EF.W_mat w 0 : ℤ_[ℓ])))) 3 = 0
      have hw0 : (fun w ↦ (EF.W_mat w 0 : ℤ_[ℓ])) =
          ((Int.cast ∘ (EF.b.betti ℤ 1 (D.γ₁.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) -
          (EF.w₁ : ℤ_[ℓ]) •
            ((Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
              (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) := by
        ext w; simp [EF.hW_col0 w]
      rw [hw0, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hrow3_path]
      ring
    · change ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
          (EF.galPadic ℓ σ *ᵥ (fun w ↦ (EF.W_mat w 1 : ℤ_[ℓ])))) 3 = 0
      have hw1 : (fun w ↦ (EF.W_mat w 1 : ℤ_[ℓ])) =
          ((Int.cast ∘ (EF.b.betti ℤ 1 (D.γ₂.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) -
          (EF.w₂ : ℤ_[ℓ]) •
            ((Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
              (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff)) := by
        ext w; simp [EF.hW_col1 w]
      rw [hw1, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hrow3_path]
      ring
    · change ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
          (EF.galPadic ℓ σ *ᵥ (fun w ↦ (EF.W_mat w 2 : ℤ_[ℓ])))) 3 = 0
      have hw2 : (fun w ↦ (EF.W_mat w 2 : ℤ_[ℓ])) =
          (Int.cast ∘ (EF.b.betti ℤ 1 (EF.γ_res.trans D.p_S)).coeff) -
            (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff) := by
        ext w; simp [EF.hW_col2 w]
      rw [hw2, Matrix.mulVec_sub, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, hrow3_path, sub_self]
    · change ((EF.Z_mat.map (Int.cast : ℤ → ℤ_[ℓ])) *ᵥ
          (EF.galPadic ℓ σ *ᵥ (fun w ↦ (EF.W_mat w 3 : ℤ_[ℓ])))) 3 = 1
      have hw3 : (fun w ↦ (EF.W_mat w 3 : ℤ_[ℓ])) =
          (Int.cast ∘ (EF.b.betti ℤ 1 D.p_S).coeff) := by
        ext w; simp [EF.hW_col3 w]
      rw [hw3]; exact hrow3_path D.p_S
  exact ⟨htopLeft, hG02, hG12, hG3⟩

/-- **General `4 × 4` Period-Frame Action & Weil Determinant Identity Over `K_gauss`**:
For **every** `σ : GK K_gauss`, every prime `ℓ` (`[Fact ℓ.Prime]`, `[NeZero ℓ]`), and every
compatible `ℓ^{n+1}`-torsion tower `Ψ_an` with `(Ψ_an n).toAddMonoidHom = D.torsionHom (ellLvl ℓ n)`:
1. The top-left `2 × 2` block of `EF.GHom ℓ σ` equals `padicTorsionMat Ψ_an hcompat (σ : GQ)`;
2. `EF.GHom ℓ σ 0 2 = 0` and `EF.GHom ℓ σ 1 2 = 0`;
3. Row `3` of `EF.GHom ℓ σ` is `![0, 0, 0, 1]`;
4. `EF.GHom ℓ σ 2 2 = (padicTorsionMat Ψ_an hcompat (σ : GQ)).det` (by Legendre via `LoopD.DQual.assembled`);
5. `(padicTorsionMat Ψ_an hcompat (σ : GQ)).det = (cycQ ℓ (σ : GQ)).val` (by comparing `(EF.YPoly 2 2)` with the `𝔾_m` Tate period entry `tatePeriod = 2 * π * I` via `LoopD.DQual.assembled`). -/
theorem GHom_topLeft_and_det_eq_cycQ
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    {D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S}
    (EF : EllipticPeriodFrame D)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_an : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hΨ_hom : ∀ n : ℕ,
      have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
      (Ψ_an n).toAddMonoidHom = D.torsionHom (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_an (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_an n) σ).val)
    (σ : GK K_gauss) :
    (∀ a b : Fin 2,
      EF.GHom ℓ σ ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ =
        padicTorsionMat Ψ_an hcompat (σ : GQ) a b) ∧
    EF.GHom ℓ σ 0 2 = 0 ∧
    EF.GHom ℓ σ 1 2 = 0 ∧
    (∀ j : Fin 4, EF.GHom ℓ σ 3 j = (![0, 0, 0, 1] : Fin 4 → ℤ_[ℓ]) j) ∧
    EF.GHom ℓ σ 2 2 = (padicTorsionMat Ψ_an hcompat (σ : GQ)).det ∧
    (padicTorsionMat Ψ_an hcompat (σ : GQ)).det = (cycQ ℓ (σ : GQ)).val := by
  let p_ℓ : Nat.Primes := ⟨ℓ, hℓ.out⟩
  let e_ℓ := stdEmbInt ℓ
  obtain ⟨htopLeft, hG02, hG12, hG3⟩ := GHom_topLeft_and_row3 EF ℓ Ψ_an hΨ_hom hcompat σ
  -- Legendre relation via `LoopD.DQual.assembled` gives `EF.GHom ℓ σ 2 2 = det`:
  have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let F_leg : MvPolynomial (Word EF.α 1 × Word EF.α 1) K_gauss :=
    EF.YPoly 0 0 * EF.YPoly 1 1 - EF.YPoly 0 1 * EF.YPoly 1 0 - EF.YPoly 2 2
  have hF_leg0 : aeval (fun ij ↦ (EF.frame.vertex 1).P.val ij.1 ij.2) F_leg = 0 := by
    dsimp [F_leg]
    simp only [map_sub, map_mul, EF.aeval_YPoly_P]
    simp only [AnalyticPointData.periodMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [D.hlegendre, sub_self]
  have hF_leg_gal :
      aeval (fun ij ↦
        ((EF.frame.vertex 1).P *
          GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ))
            ((EF.frame.vertex 1).gal σ)).val ij.1 ij.2)
        (EF.YPoly 0 0 * EF.YPoly 1 1 - EF.YPoly 0 1 * EF.YPoly 1 0 - EF.YPoly 2 2) = 0 :=
    LoopD.DQual.assembled
      (EF.frame.vertex 1) EF.ready_qual EF.continuous_gal F_leg hF_leg0 p_ℓ e_ℓ σ
  rw [map_sub, map_sub, map_mul, map_mul,
    EF.aeval_YPoly_gal ℓ σ 0 0, EF.aeval_YPoly_gal ℓ σ 1 1,
    EF.aeval_YPoly_gal ℓ σ 0 1, EF.aeval_YPoly_gal ℓ σ 1 0,
    EF.aeval_YPoly_gal ℓ σ 2 2] at hF_leg_gal
  have hG00 : EF.GHom ℓ σ 0 0 = padicTorsionMat Ψ_an hcompat (σ : GQ) 0 0 := htopLeft 0 0
  have hG01 : EF.GHom ℓ σ 0 1 = padicTorsionMat Ψ_an hcompat (σ : GQ) 0 1 := htopLeft 0 1
  have hG10 : EF.GHom ℓ σ 1 0 = padicTorsionMat Ψ_an hcompat (σ : GQ) 1 0 := htopLeft 1 0
  have hG11 : EF.GHom ℓ σ 1 1 = padicTorsionMat Ψ_an hcompat (σ : GQ) 1 1 := htopLeft 1 1
  have hG22_eq_det : EF.GHom ℓ σ 2 2 = (padicTorsionMat Ψ_an hcompat (σ : GQ)).det := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply,
      AnalyticPointData.periodMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hF_leg_gal
    rw [hG00, hG01, hG02, hG10, hG11, hG12, hG3 0, hG3 1, hG3 2] at hF_leg_gal
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, mul_zero, zero_mul, add_zero, zero_add] at hF_leg_gal
    have h1 : (2 * Real.pi * I) *
        (e_ℓ (padicTorsionMat Ψ_an hcompat (σ : GQ) 0 0) *
            e_ℓ (padicTorsionMat Ψ_an hcompat (σ : GQ) 1 1) -
          e_ℓ (padicTorsionMat Ψ_an hcompat (σ : GQ) 0 1) *
            e_ℓ (padicTorsionMat Ψ_an hcompat (σ : GQ) 1 0) -
          e_ℓ (EF.GHom ℓ σ 2 2)) = 0 := by
      have hleg := D.hlegendre
      linear_combination hF_leg_gal -
        (e_ℓ (padicTorsionMat Ψ_an hcompat (σ : GQ) 0 0) *
            e_ℓ (padicTorsionMat Ψ_an hcompat (σ : GQ) 1 1) -
          e_ℓ (padicTorsionMat Ψ_an hcompat (σ : GQ) 0 1) *
            e_ℓ (padicTorsionMat Ψ_an hcompat (σ : GQ) 1 0)) * hleg
    have h0 := (mul_eq_zero.mp h1).resolve_left h2pi_ne
    apply stdEmbInt_injective ℓ
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul]
    linear_combination -h0
  -- Compare `EF.YPoly 2 2` with the trivial `𝔾_m` vertex (`alpha = 1, ell = 0`):
  let L_gm0 : PadicLogarithms.LogData K_gauss Unit :=
    { alpha := fun _ ↦ 1
      mem := fun _ ↦ by simp
      ell := fun _ ↦ 0
      exp_ell := fun _ ↦ by simp }
  obtain ⟨F_gm0, _, _, _, hP_gm0, hgal_gm0⟩ := GM.exists_frame L_gm0 () (fun _ ↦ rfl)
  let V_gm0 : Drive.Vertex K_gauss (Word Unit 1) := F_gm0.vertex 1
  have hV_gm0_ready : V_gm0.Ready False :=
    CoverReady.ready dense_K_gauss (Cover.unit (GM.line K_gauss)) F_gm0 1
  have hV_gm0_cont : Continuous V_gm0.gal :=
    F_gm0.b.continuous_gal 1 F_gm0.x F_gm0.y
  have hV_gm0_P : V_gm0.P.val GM.letter GM.letter = 2 * Real.pi * I := by
    dsimp [V_gm0]
    rw [hP_gm0, GM.matrix_apply, GM.wordEquiv_symm_letter]
    rfl
  have hV_gm0_gal_entry :
      (V_gm0.P * GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ)) (V_gm0.gal σ)).val
        GM.letter GM.letter =
      (2 * Real.pi * I) * e_ℓ (cycQ ℓ (σ : GQ)).val := by
    have hcol0 : ∀ u : Word Unit 1,
        ZHat.proj p_ℓ ((V_gm0.gal σ).val u GM.letter) =
          if u = GM.letter then (cycQ ℓ (σ : GQ)).val else 0 := by
      intro u
      refine PadicInt.ext_of_toZModPow.mp fun k ↦ ?_
      have : NeZero (ℓ ^ k) := ⟨pow_ne_zero k (NeZero.ne ℓ)⟩
      have hmod : PadicInt.toZModPow k (ZHat.proj p_ℓ ((V_gm0.gal σ).val u GM.letter)) =
          ZHat.mod (ℓ ^ k) ((V_gm0.gal σ).val u GM.letter) :=
        (ZHat.mod_prime_pow p_ℓ k _).symm
      rw [hmod]
      have hmat := congrFun (congrFun (hgal_gm0 (ℓ ^ k) σ) u) GM.letter
      change ZHat.mod (ℓ ^ k) ((V_gm0.gal σ).val u GM.letter) = _ at hmat
      rw [hmat]
      cases u using GM.casesWord
      · simp only [Matrix.reindex_apply, ↓reduceIte]
        exact (cycQ_toZModPow ℓ (σ : GQ) k).symm
      · simp [Matrix.reindex_apply, show GM.empty ≠ GM.letter by decide]
    change (V_gm0.P.val * ((V_gm0.gal σ).val.map (e_ℓ.comp (ZHat.proj p_ℓ))))
        GM.letter GM.letter = _
    rw [Matrix.mul_apply]
    have hsum : (∑ x : Word Unit 1,
        V_gm0.P.val GM.letter x *
          e_ℓ (ZHat.proj p_ℓ ((V_gm0.gal σ).val x GM.letter))) =
        V_gm0.P.val GM.letter GM.letter * e_ℓ (cycQ ℓ (σ : GQ)).val := by
      rw [Finset.sum_eq_single GM.letter]
      · simp [hcol0 GM.letter]
      · intro x _ hx; simp [hcol0 x, hx]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hV_gm0_P] at hsum
    exact hsum
  let δ_pair : Bool → Type
    | false => Word EF.α 1
    | true => Word Unit 1
  let _ : ∀ b : Bool, Fintype (δ_pair b) := fun b ↦ by cases b <;> dsimp [δ_pair] <;> infer_instance
  let _ : ∀ b : Bool, DecidableEq (δ_pair b) := fun b ↦ by cases b <;> dsimp [δ_pair] <;> infer_instance
  let V_pair_comp : ∀ b : Bool, Drive.Vertex K_gauss (δ_pair b)
    | false => EF.frame.vertex 1
    | true => V_gm0
  let ι_pair := Σ b : Bool, δ_pair b
  let V_pair : Drive.Vertex K_gauss ι_pair := Drive.Vertex.sigma V_pair_comp
  have hV_pair_ready : V_pair.Ready False :=
    Drive.Vertex.Ready.sigma fun b ↦ by cases b; exact EF.ready_qual; exact hV_gm0_ready
  have hV_pair_cont : Continuous V_pair.gal :=
    Drive.Vertex.continuous_gal_sigma fun b ↦ by cases b; exact EF.continuous_gal; exact hV_gm0_cont
  have haeval_ren : ∀ {σ_v τ_v : Type} (f : σ_v → τ_v) (g : τ_v → ℂ)
      (p : MvPolynomial σ_v K_gauss),
      MvPolynomial.aeval g (MvPolynomial.rename f p) = MvPolynomial.aeval (g ∘ f) p := by
    intro σ_v τ_v f g p
    have h : (MvPolynomial.aeval g).comp (MvPolynomial.rename (R := K_gauss) f) =
        MvPolynomial.aeval (g ∘ f) := by
      apply MvPolynomial.algHom_ext; intro x; simp
    exact DFunLike.congr_fun h p
  let f_false : Word EF.α 1 × Word EF.α 1 → ι_pair × ι_pair :=
    fun uv ↦ ((⟨false, uv.1⟩ : ι_pair), (⟨false, uv.2⟩ : ι_pair))
  let F_weil : MvPolynomial (ι_pair × ι_pair) K_gauss :=
    MvPolynomial.rename f_false (EF.YPoly 2 2) -
      MvPolynomial.X ((⟨true, GM.letter⟩ : ι_pair), (⟨true, GM.letter⟩ : ι_pair))
  let evalPairP : ι_pair × ι_pair → ℂ := fun ij ↦ (V_pair.P : Matrix ι_pair ι_pair ℂ) ij.1 ij.2
  have hF_weil0 : MvPolynomial.aeval evalPairP F_weil = 0 := by
    dsimp only [F_weil]
    rw [map_sub, haeval_ren f_false evalPairP (EF.YPoly 2 2), MvPolynomial.aeval_X]
    have hl : MvPolynomial.aeval (evalPairP ∘ f_false) (EF.YPoly 2 2) = 2 * Real.pi * I := by
      have hfn : (evalPairP ∘ f_false) =
          fun uv ↦ (EF.frame.vertex 1).P.val uv.1 uv.2 := by
        ext uv
        change (Drive.Vertex.sigma V_pair_comp).P.val ⟨false, uv.1⟩ ⟨false, uv.2⟩ = _
        rw [Drive.Vertex.sigma_P, Groups.glBlock_val, Matrix.blockDiagonal'_apply_eq]
      rw [hfn, EF.aeval_YPoly_P 2 2]
      simp [AnalyticPointData.periodMat]
    have hr : evalPairP (⟨true, GM.letter⟩, ⟨true, GM.letter⟩) = 2 * Real.pi * I := by
      change (Drive.Vertex.sigma V_pair_comp).P.val ⟨true, GM.letter⟩ ⟨true, GM.letter⟩ = _
      rw [Drive.Vertex.sigma_P, Groups.glBlock_val, Matrix.blockDiagonal'_apply_eq]
      exact hV_gm0_P
    rw [hl, hr, sub_self]
  have hF_weil_gal :=
    LoopD.DQual.assembled V_pair hV_pair_ready hV_pair_cont F_weil hF_weil0 p_ℓ e_ℓ σ
  let evalPairGal : ι_pair × ι_pair → ℂ := fun ij ↦
    ((V_pair.P * GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ)) (V_pair.gal σ)).val :
      Matrix ι_pair ι_pair ℂ) ij.1 ij.2
  change MvPolynomial.aeval evalPairGal F_weil = 0 at hF_weil_gal
  dsimp only [F_weil] at hF_weil_gal
  rw [map_sub, haeval_ren f_false evalPairGal (EF.YPoly 2 2), MvPolynomial.aeval_X] at hF_weil_gal
  have hl_gal :
      MvPolynomial.aeval (evalPairGal ∘ f_false)
        (EF.YPoly 2 2) = (2 * Real.pi * I) * e_ℓ (EF.GHom ℓ σ 2 2) := by
    have hfn : (evalPairGal ∘ f_false) =
        fun uv ↦ ((EF.frame.vertex 1).P *
          GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ)) ((EF.frame.vertex 1).gal σ)).val uv.1 uv.2 := by
      ext uv
      change ((Drive.Vertex.sigma V_pair_comp).P *
        GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ))
          ((Drive.Vertex.sigma V_pair_comp).gal σ)).val ⟨false, uv.1⟩ ⟨false, uv.2⟩ = _
      rw [Drive.Vertex.sigma_P, Drive.Vertex.sigma_gal, Groups.map_glBlock,
        ← map_mul Groups.glBlock, Groups.glBlock_val, Matrix.blockDiagonal'_apply_eq]; rfl
    rw [hfn, EF.aeval_YPoly_gal ℓ σ 2 2]
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.map_apply,
      AnalyticPointData.periodMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hG02, hG12, hG3 2]
    simp; rfl
  have hr_gal :
      evalPairGal (⟨true, GM.letter⟩, ⟨true, GM.letter⟩) =
      (2 * Real.pi * I) * e_ℓ (cycQ ℓ (σ : GQ)).val := by
    change ((Drive.Vertex.sigma V_pair_comp).P *
      GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ))
        ((Drive.Vertex.sigma V_pair_comp).gal σ)).val ⟨true, GM.letter⟩ ⟨true, GM.letter⟩ = _
    rw [Drive.Vertex.sigma_P, Drive.Vertex.sigma_gal, Groups.map_glBlock,
      ← map_mul Groups.glBlock, Groups.glBlock_val, Matrix.blockDiagonal'_apply_eq]
    exact hV_gm0_gal_entry
  rw [hl_gal, hr_gal, ← mul_sub] at hF_weil_gal
  have hdet_cyc : (padicTorsionMat Ψ_an hcompat (σ : GQ)).det = (cycQ ℓ (σ : GQ)).val := by
    rw [← hG22_eq_det]
    exact stdEmbInt_injective ℓ (sub_eq_zero.mp ((mul_eq_zero.mp hF_weil_gal).resolve_left h2pi_ne))
  exact ⟨htopLeft, hG02, hG12, hG3, hG22_eq_det, hdet_cyc⟩

/-- Every `σ : GQ` either belongs to `GK K_gauss` or satisfies `conjQ * σ ∈ GK K_gauss`, and
`GK K_gauss` is normal in `GQ`. -/
theorem mem_GK_gauss_or_conjQ_mul_mem (σ : GQ) :
    σ ∈ GK K_gauss ∨ conjQ * σ ∈ GK K_gauss := by
  let i_qb : qbar := ⟨I, mem_algebraicClosure_iff.mpr isIntegral_I_rat.isAlgebraic⟩
  have hi_sq : (σ i_qb : ℂ) ^ 2 = -1 := by
    have h1 : i_qb ^ 2 = -1 := Subtype.ext (by change I ^ 2 = -1; exact Complex.I_sq)
    have h2 := congrArg (fun x : qbar ↦ (σ x : ℂ)) h1
    rw [map_pow, map_neg, map_one] at h2
    exact h2
  have hpm : (σ i_qb : ℂ) = I ∨ (σ i_qb : ℂ) = -I := by
    have hfac : ((σ i_qb : ℂ) - I) * ((σ i_qb : ℂ) + I) = 0 := by
      calc ((σ i_qb : ℂ) - I) * ((σ i_qb : ℂ) + I)
          = (σ i_qb : ℂ) ^ 2 - I ^ 2 := by ring
        _ = -1 - (-1) := by rw [hi_sq, Complex.I_sq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hmem_of_fix_I : ∀ g : GQ, (g i_qb : ℂ) = I → g ∈ GK K_gauss := by
    intro g hgI
    rw [mem_GK]
    intro x hx
    obtain ⟨a, b, hEq⟩ := (mem_K_gauss_iff (x : ℂ)).mp hx
    have hx_eq : x = algebraMap ℚ qbar a + algebraMap ℚ qbar b * i_qb :=
      Subtype.ext (by rw [hEq]; push_cast; rfl)
    have hgi : g i_qb = i_qb := Subtype.ext hgI
    rw [hx_eq, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hgi]
  rcases hpm with hpos | hneg
  · exact Or.inl (hmem_of_fix_I σ hpos)
  · right
    refine hmem_of_fix_I (conjQ * σ) ?_
    change (conjQ (σ i_qb) : ℂ) = I
    rw [coe_conjQ, hneg, map_neg, Complex.conj_I, neg_neg]

theorem normal_GK_gauss : (GK K_gauss).Normal := by
  constructor
  intro h hh g
  have hi_qb_mem :
      (⟨I, mem_algebraicClosure_iff.mpr isIntegral_I_rat.isAlgebraic⟩ : qbar).1 ∈ K_gauss :=
    I_mem_K_gauss
  let i_qb : qbar := ⟨I, mem_algebraicClosure_iff.mpr isIntegral_I_rat.isAlgebraic⟩
  have hh_I : h i_qb = i_qb := (mem_GK K_gauss).mp hh i_qb hi_qb_mem
  have hg_inv_I : g⁻¹ i_qb = i_qb ∨ g⁻¹ i_qb = -i_qb := by
    rcases mem_GK_gauss_or_conjQ_mul_mem g⁻¹ with h1 | h2
    · exact Or.inl ((mem_GK K_gauss).mp h1 i_qb hi_qb_mem)
    · right
      have hc := (mem_GK K_gauss).mp h2 i_qb hi_qb_mem
      apply Subtype.ext
      have hcC : (conjQ (g⁻¹ i_qb) : ℂ) = I := congrArg Subtype.val hc
      rw [coe_conjQ] at hcC
      have hcc := congrArg (starRingEnd ℂ) hcC
      simpa using hcc
  have hconj_I : (g * h * g⁻¹) i_qb = i_qb := by
    change g (h (g⁻¹ i_qb)) = i_qb
    rcases hg_inv_I with hpos | hneg
    · rw [hpos, hh_I]
      have happ := congrArg g hpos
      simpa using happ.symm
    · rw [hneg, map_neg, hh_I, map_neg]
      have happ := congrArg g hneg
      rw [map_neg] at happ
      have hgi : g i_qb = -i_qb := by
        have h1 : i_qb = -(g i_qb) := by simpa using happ
        have h2 := congrArg Neg.neg h1
        simpa using h2.symm
      rw [hgi, neg_neg]
  rw [mem_GK]
  intro x hx
  obtain ⟨a, b, hEq⟩ := (mem_K_gauss_iff (x : ℂ)).mp hx
  have hx_eq : x = algebraMap ℚ qbar a + algebraMap ℚ qbar b * i_qb :=
    Subtype.ext (by rw [hEq]; push_cast; rfl)
  rw [hx_eq, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hconj_I]

/-- Common denominator-clearing multiple for finite families of non-torsion rational points on
`shortWeierstrassCurve (A : ℚ) (B : ℚ)`: produces `M ≥ 1` such that every prime
`q' ∣ 2 (4 A³ + 27 B²)` divides `shortDen A B ((2 : ℕ) • (M • P i))` and
`shortDen A B ((2 : ℕ) • (M • P i + M • P j))`. -/
theorem exists_common_shortDen_clearing_multiple_all (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {n : ℕ}
    {P : Fin n → (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (hP_inf : ∀ i : Fin n, ¬ IsOfFinAddOrder (P i)) :
    ∃ M : ℕ, 1 ≤ M ∧
      (∀ (i : Fin n) (q' : ℕ), q'.Prime → (q' : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) →
        (2 : ℕ) • (M • P i) = 0 ∨ q' ∣ shortDen A B ((2 : ℕ) • (M • P i))) ∧
      (∀ (i j : Fin n) (q' : ℕ), q'.Prime → (q' : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) →
        (2 : ℕ) • (M • P i + M • P j) = 0 ∨
          q' ∣ shortDen A B ((2 : ℕ) • (M • P i + M • P j))) := by
  classical
  let B_int : ℤ := 2 * (4 * A ^ 3 + 27 * B ^ 2)
  have hB_ne0 : B_int ≠ 0 := mul_ne_zero two_ne_zero hΔ
  have hB_nat_ne0 : B_int.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB_ne0
  let mFactor (q' : ℕ) (i : Fin n) : ℕ :=
    if hq' : q'.Prime then
      letI : Fact q'.Prime := ⟨hq'⟩
      (exists_nsmul_mem_shortDenPrimeSubgroup A B q' (hP_inf i)).choose
    else 1
  have hmFactor_ge1 : ∀ (q' : ℕ) (i : Fin n), 1 ≤ mFactor q' i := by
    intro q' i
    dsimp [mFactor]
    split_ifs with hq'
    · let _ : Fact q'.Prime := ⟨hq'⟩
      exact (exists_nsmul_mem_shortDenPrimeSubgroup A B q' (hP_inf i)).choose_spec.1
    · exact le_rfl
  let M : ℕ := ∏ q' ∈ B_int.natAbs.primeFactors, ∏ i : Fin n, mFactor q' i
  have hM_ge1 : 1 ≤ M :=
    Finset.one_le_prod fun q' _ ↦ Finset.one_le_prod fun i _ ↦ hmFactor_ge1 q' i
  have hM_mem : ∀ (q' : ℕ) (hq' : q'.Prime), (q' : ℤ) ∣ B_int →
      letI : Fact q'.Prime := ⟨hq'⟩
      ∀ i : Fin n, M • P i ∈ shortDenPrimeSubgroup A B q' := by
    intro q' hq' hdvd
    let _ : Fact q'.Prime := ⟨hq'⟩
    intro i
    have hdvd_nat : q' ∣ B_int.natAbs := Int.ofNat_dvd_left.mp hdvd
    have hq'_mem : q' ∈ B_int.natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq', hdvd_nat, hB_nat_ne0⟩
    have hdvd_M : mFactor q' i ∣ M :=
      dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
        (Finset.dvd_prod_of_mem _ hq'_mem)
    obtain ⟨k, hk⟩ := hdvd_M
    have hbase : mFactor q' i • P i ∈ shortDenPrimeSubgroup A B q' := by
      have hm_eq : mFactor q' i =
          (exists_nsmul_mem_shortDenPrimeSubgroup A B q' (hP_inf i)).choose := by
        simp [mFactor, hq']
      rw [hm_eq]
      exact (exists_nsmul_mem_shortDenPrimeSubgroup A B q' (hP_inf i)).choose_spec.2
    rw [hk, mul_nsmul]
    exact (shortDenPrimeSubgroup A B q').nsmul_mem hbase k
  refine ⟨M, hM_ge1, ?_, ?_⟩
  · intro i q' hq' hdvd
    let _ : Fact q'.Prime := ⟨hq'⟩
    exact (shortDenPrimeSubgroup A B q').nsmul_mem (hM_mem q' hq' hdvd i) 2
  · intro i j q' hq' hdvd
    let _ : Fact q'.Prime := ⟨hq'⟩
    exact (shortDenPrimeSubgroup A B q').nsmul_mem
      ((shortDenPrimeSubgroup A B q').add_mem (hM_mem q' hq' hdvd i) (hM_mem q' hq' hdvd j)) 2

local instance instNeZeroEllLvl (ℓ : ℕ) [NeZero ℓ] (n : ℕ) : NeZero (ellLvl ℓ n) :=
  ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩

/-- Unconditional existence of a compatible `ℓ^{n+1}`-torsion basis tower `Ψ_ref` on **every**
integral short Weierstrass elliptic curve `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)`
(`[(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]`, including rank-`0` curves), together with
the exact Weil determinant `(galoisTorsionRep Ψ_M σ).val.det = (modCyc (ellLvl ℓ n) σ).val` at
every level `n : ℕ`. -/
theorem exists_compatible_torsion_tower_and_det_ellLvl
    (A B : ℤ) [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [NeZero ℓ] :
    (∃ (Ψ_ref : ∀ n : ℕ,
        (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
          torsionAddSubgroup
            (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
            (ellLvl ℓ n)),
      (∀ (n : ℕ) (b : Fin 2),
        ℓ • (Ψ_ref (n + 1) (Pi.single b 1)).1 = (Ψ_ref n (Pi.single b 1)).1) ∧
      (∀ (σ : GQ) (n : ℕ),
        (galoisTorsionRep (Ψ_ref (n + 1)) σ).val.map
          (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
        (galoisTorsionRep (Ψ_ref n) σ).val)) ∧
    (∀ (n : ℕ)
      (Ψ_n : (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
      (σ : GQ),
      (galoisTorsionRep Ψ_n σ).val.det = (modCyc (ellLvl ℓ n) σ).val) := by
  have hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    have hΔE : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ =
        -16 * ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) := by
      simp only [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      push_cast; ring
    rw [h0, Int.cast_zero, mul_zero] at hΔE
    exact hEll.1.ne_zero hΔE
  obtain ⟨d, hd_pos, hEllD, P_d, hPd_inf⟩ := exists_positive_quadratic_twist_nonTorsion A B hΔ
  let A_d : ℤ := A * d ^ 2
  let B_d : ℤ := B * d ^ 3
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let E_d := shortWeierstrassCurve (A_d : ℚ) (B_d : ℚ)
  let _ : E_d.IsElliptic := hEllD
  have hΔ_d : 4 * A_d ^ 3 + 27 * B_d ^ 2 ≠ 0 := by
    intro h0
    have hΔE : E_d.Δ = -16 * ((4 * A_d ^ 3 + 27 * B_d ^ 2 : ℤ) : ℚ) := by
      simp only [E_d, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      push_cast; ring
    rw [h0, Int.cast_zero, mul_zero] at hΔE
    exact hEllD.1.ne_zero hΔE
  obtain ⟨τ_d, q_rd, ω₁_d, hqd0, hqd1, hω₁_d, hqd_eq, hAd_qr, hBd_qr⟩ :=
    exists_real_tate_uniformization_params_all A_d B_d hΔ_d
  have hAd_τ : scaleLam ω₁_d ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ_d : ℂ))) = (A_d : ℂ) := by
    rw [hqd_eq]; unfold scaleLam; exact hAd_qr
  have hBd_τ : scaleLam ω₁_d ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ_d : ℂ))) = (B_d : ℂ) := by
    rw [hqd_eq]; unfold scaleLam; exact hBd_qr
  obtain ⟨M_clr, hM_ge1, hM_bad1, _⟩ :=
    exists_common_shortDen_clearing_multiple_all A_d B_d hΔ_d (P := fun _ : Fin 1 ↦ P_d)
      (fun _ ↦ hPd_inf)
  let R_d : E_d.toAffine.Point := M_clr • P_d
  have h2Rd_inf : ¬ IsOfFinAddOrder ((2 : ℕ) • R_d) := by
    intro hfin
    obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    exact hPd_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨k * 2 * M_clr, Nat.mul_pos (Nat.mul_pos hk_pos two_pos) hM_ge1, by
        dsimp [R_d] at hk0; rwa [← mul_nsmul', ← mul_nsmul'] at hk0⟩)
  have h2Rd_bad : ∀ q' : ℕ, q'.Prime → (q' : ℤ) ∣ 2 * (4 * A_d ^ 3 + 27 * B_d ^ 2) →
      q' ∣ shortDen A_d B_d ((2 : ℕ) • R_d) := by
    intro q' hq' hdvd
    have hne0 : (2 : ℕ) • R_d ≠ 0 := fun h0 ↦
      h2Rd_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, by simpa using h0⟩)
    exact (hM_bad1 0 q' hq' hdvd).resolve_left hne0
  let D_d : AnalyticPointData A_d B_d hω₁_d τ_d hAd_τ hBd_τ ((2 : ℕ) • R_d) :=
    (exists_analyticPointData_of_two_nsmul hqd0 hqd1 hqd_eq hω₁_d hAd_τ hBd_τ
      h2Rd_inf h2Rd_bad).some
  let EF_d : EllipticPeriodFrame D_d := D_d.exists_periodFrame.some
  let Ψ_d := analyticTorsionEquiv D_d ℓ
  have hcompat_d := analyticTorsionEquiv_compat D_d ℓ
  have hdet_Ψdn : ∀ (n : ℕ) (g : GQ),
      (galoisTorsionRep (Ψ_d n) g).val.det = (modCyc (ellLvl ℓ n) g).val := by
    intro n
    have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
    have hdet_GK : ∀ g_k : GK K_gauss,
        (galoisTorsionRep (Ψ_d n) (g_k : GQ)).val.det = (modCyc (ellLvl ℓ n) (g_k : GQ)).val := by
      intro g_k
      have hpadic := (GHom_topLeft_and_det_eq_cycQ EF_d ℓ Ψ_d
        (analyticTorsionEquiv_toAddMonoidHom D_d ℓ) hcompat_d g_k).2.2.2.2.2
      have hmap := congrArg (toZModEllLvl ℓ n) hpadic
      simp only [Matrix.det_fin_two, map_sub, map_mul,
        toZModEllLvl_padicTorsionMat Ψ_d hcompat_d (g_k : GQ) n] at hmap
      have hrhs : toZModEllLvl ℓ n (cycQ ℓ (g_k : GQ)).val = (modCyc (ellLvl ℓ n) (g_k : GQ)).val := by
        unfold toZModEllLvl
        simp only [RingHom.comp_apply, cycQ_toZModPow, ZMod.castHom_apply]
        exact cast_modCyc (dvd_of_eq (ellLvl_eq_pow ℓ n)) (g_k : GQ)
      rw [Matrix.det_fin_two]
      exact hmap.trans hrhs
    have hdet_conjQ : (galoisTorsionRep (Ψ_d n) conjQ).val.det = (modCyc (ellLvl ℓ n) conjQ).val := by
      obtain ⟨k₂, hk₂⟩ := galoisTorsionRep_conjQ hqd0 hqd1 hqd_eq D_d ℓ
      rw [hk₂ n, Matrix.det_fin_two, modCyc_conjQ]
      simp
    intro g
    rcases mem_GK_gauss_or_conjQ_mul_mem g with hg | hcg
    · exact hdet_GK ⟨g, hg⟩
    · have h1 : g = conjQ * (conjQ * g) := by rw [← mul_assoc, conjQ_mul_self, one_mul]
      rw [h1, map_mul, Units.val_mul, Matrix.det_mul, hdet_conjQ,
        hdet_GK ⟨conjQ * g, hcg⟩, ← Units.val_mul, ← map_mul]
  let u_c : ℂ := (Real.sqrt (d : ℝ) : ℂ)
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd_pos
  have huc_sq : u_c ^ 2 = (d : ℂ) := by
    dsimp [u_c]; rw [← Complex.ofReal_pow, Real.sq_sqrt hd_real_pos.le]; push_cast; rfl
  have huc_alg : IsAlgebraic ℚ u_c := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (d : ℚ), ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) h0
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
        Polynomial.coeff_zero] at hc
      norm_num at hc
    · simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, huc_sq, eq_ratCast, Rat.cast_intCast, sub_self]
  let u_qb : qbar := ⟨u_c, mem_algebraicClosure_iff.mpr huc_alg⟩
  have huqb_sq : u_qb ^ 2 = (d : qbar) := Subtype.ext huc_sq
  have huqb_ne0 : u_qb ≠ 0 := by
    intro h0
    have hd0 : (d : qbar) = 0 := by rw [← huqb_sq, h0, zero_pow (by norm_num)]
    have hdZ : d = 0 := Int.cast_eq_zero.mp hd0
    omega
  let u_unit : qbarˣ := Units.mk0 u_qb huqb_ne0
  have hu4 : (u_unit : qbar) ^ 4 * (A : qbar) = (A_d : qbar) := by
    change u_qb ^ 4 * (A : qbar) = (A_d : qbar)
    have h4 : u_qb ^ 4 = (d : qbar) ^ 2 := by
      calc u_qb ^ 4 = (u_qb ^ 2) ^ 2 := by ring
        _ = (d : qbar) ^ 2 := by rw [huqb_sq]
    rw [h4]; dsimp [A_d]; push_cast; ring
  have hu6 : (u_unit : qbar) ^ 6 * (B : qbar) = (B_d : qbar) := by
    change u_qb ^ 6 * (B : qbar) = (B_d : qbar)
    have h6 : u_qb ^ 6 = (d : qbar) ^ 3 := by
      calc u_qb ^ 6 = (u_qb ^ 2) ^ 3 := by ring
        _ = (d : qbar) ^ 3 := by rw [huqb_sq]
    rw [h6]; dsimp [B_d]; push_cast; ring
  have heq_Ed : Affine.baseChange E_d.toAffine qbar =
      (shortWeierstrassCurve (A_d : qbar) (B_d : qbar)).toAffine := by
    ext <;> simp [E_d, shortWeierstrassCurve]
  have heq_E : (shortWeierstrassCurve (A : qbar) (B : qbar)).toAffine =
      Affine.baseChange E.toAffine qbar := by
    ext <;> simp [E, shortWeierstrassCurve]
  let ptMap : (Affine.baseChange E_d.toAffine qbar).Point ≃+
      (Affine.baseChange E.toAffine qbar).Point :=
    (affineCurveEqPointEquiv heq_Ed).trans
      ((shortHomothetyEquiv u_unit hu4.symm hu6.symm).trans
        (affineCurveEqPointEquiv heq_E))
  let torsMap (n : ℕ) :
      torsionAddSubgroup (Affine.baseChange E_d.toAffine qbar) (ellLvl ℓ n) ≃+
        torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) :=
    { toFun := fun ⟨P, hP⟩ ↦ ⟨ptMap P, by
        change (ellLvl ℓ n) • ptMap P = 0; rw [← map_nsmul, hP, map_zero]⟩
      invFun := fun ⟨Q, hQ⟩ ↦ ⟨ptMap.symm Q, by
        change (ellLvl ℓ n) • ptMap.symm Q = 0; rw [← map_nsmul, hQ, map_zero]⟩
      left_inv := fun ⟨P, _⟩ ↦ Subtype.ext (ptMap.symm_apply_apply P)
      right_inv := fun ⟨Q, _⟩ ↦ Subtype.ext (ptMap.apply_symm_apply Q)
      map_add' := fun ⟨P₁, _⟩ ⟨P₂, _⟩ ↦ Subtype.ext (ptMap.map_add P₁ P₂) }
  let Ψ_ref (n : ℕ) : (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
      torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) :=
    (Ψ_d n).trans (torsMap n)
  have hΨ_ref_step : ∀ (n : ℕ) (b : Fin 2),
      ℓ • (Ψ_ref (n + 1) (Pi.single b 1)).1 = (Ψ_ref n (Pi.single b 1)).1 := by
    intro n b
    have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
    have hdvd : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
    have hquot : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
      Nat.mul_div_right ℓ (ellLvl_pos hℓ_pos n)
    change ℓ • ptMap (Ψ_d (n + 1) (Pi.single b 1)).1 = ptMap (Ψ_d n (Pi.single b 1)).1
    rw [← map_nsmul]
    refine congrArg ptMap ?_
    have h1 := D_d.div_nsmul_torsionHom hdvd (Pi.single b (1 : ZMod (ellLvl ℓ (n + 1))))
    rw [hquot] at h1
    refine h1.trans (congrArg Subtype.val (congrArg (D_d.torsionHom (ellLvl ℓ n)) ?_))
    ext j; by_cases hj : j = b <;> simp [hj]
  have hΨ_ref_compat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_ref (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_ref n) σ).val := by
    intro σ n
    have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
    have : NeZero (ellLvl ℓ (n + 1)) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) (n + 1)⟩
    let φ := ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))
    ext a b
    set col_b := (galoisTorsionRep (Ψ_ref (n + 1)) σ).val.mulVec (Pi.single b 1)
    have hpt_hi : Point.map σ.toAlgHom (Ψ_ref (n + 1) (Pi.single b 1)).1 =
        (Ψ_ref (n + 1) col_b).1 :=
      (galoisTorsionRep_mulVec_iff (Ψ_ref (n + 1)) σ (Pi.single b 1) col_b).mp rfl
    have hpt_lo := congrArg (fun P ↦ ℓ • P) hpt_hi
    rw [← map_nsmul, hΨ_ref_step n b] at hpt_lo
    have hrhs : ℓ • (Ψ_ref (n + 1) col_b).1 = (Ψ_ref n (fun j ↦ φ (col_b j))).1 := by
      have hv_hi : col_b = col_b 0 • Pi.single 0 1 + col_b 1 • Pi.single 1 1 := by
        ext j; fin_cases j <;> simp
      have hv_lo : (fun j ↦ φ (col_b j)) =
          φ (col_b 0) • Pi.single 0 1 + φ (col_b 1) • Pi.single 1 1 := by
        ext j; fin_cases j <;> simp
      conv_lhs => rw [hv_hi]
      rw [map_add, AddSubgroup.coe_add, nsmul_add,
        show col_b 0 • (Pi.single (0 : Fin 2) (1 : ZMod (ellLvl ℓ (n + 1)))) =
          (col_b 0).val • Pi.single 0 1 by ext j; simp [nsmul_eq_mul],
        show col_b 1 • (Pi.single (1 : Fin 2) (1 : ZMod (ellLvl ℓ (n + 1)))) =
          (col_b 1).val • Pi.single 1 1 by ext j; simp [nsmul_eq_mul],
        map_nsmul, map_nsmul, AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul,
        smul_comm ℓ (col_b 0).val, smul_comm ℓ (col_b 1).val,
        hΨ_ref_step n 0, hΨ_ref_step n 1]
      conv_rhs => rw [hv_lo]
      rw [map_add, AddSubgroup.coe_add,
        show φ (col_b 0) • (Pi.single (0 : Fin 2) (1 : ZMod (ellLvl ℓ n))) =
          ((col_b 0).val : ZMod (ellLvl ℓ n)) • Pi.single 0 1 by
            ext j; simp [φ, ZMod.castHom_apply],
        show φ (col_b 1) • (Pi.single (1 : Fin 2) (1 : ZMod (ellLvl ℓ n))) =
          ((col_b 1).val : ZMod (ellLvl ℓ n)) • Pi.single 1 1 by
            ext j; simp [φ, ZMod.castHom_apply]]
      have hns : ∀ (m : ℕ),
          (Ψ_ref n ((m : ZMod (ellLvl ℓ n)) • Pi.single 0 1)).1 =
            m • (Ψ_ref n (Pi.single 0 1)).1 ∧
          (Ψ_ref n ((m : ZMod (ellLvl ℓ n)) • Pi.single 1 1)).1 =
            m • (Ψ_ref n (Pi.single 1 1)).1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have ih' := ih
          simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, map_add,
            AddSubgroup.coe_add, ih'.1, ih'.2, and_self]
      rw [(hns (col_b 0).val).1, (hns (col_b 1).val).2]
    rw [hrhs] at hpt_lo
    have hmv_lo := (galoisTorsionRep_mulVec_iff (Ψ_ref n) σ (Pi.single b 1)
      (fun j ↦ φ (col_b j))).mpr hpt_lo
    have ha := congrFun hmv_lo a
    rw [Matrix.mulVec_single_one] at ha
    have hcol_a : col_b a = (galoisTorsionRep (Ψ_ref (n + 1)) σ).val a b := by
      dsimp [col_b]; rw [Matrix.mulVec_single_one]; rfl
    change φ ((galoisTorsionRep (Ψ_ref (n + 1)) σ).val a b) =
      (galoisTorsionRep (Ψ_ref n) σ).val a b
    rw [← hcol_a]; exact ha.symm
  refine ⟨⟨Ψ_ref, hΨ_ref_step, hΨ_ref_compat⟩, fun n Ψ_n σ ↦ ?_⟩
  have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
  have hσ_u : σ u_qb = u_qb ∨ σ u_qb = -u_qb :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, huqb_sq, map_intCast])
  have hptMap_gal :
      (∀ P, Point.map σ.toAlgHom (ptMap P) = ptMap (Point.map σ.toAlgHom P)) ∨
      (∀ P, Point.map σ.toAlgHom (ptMap P) = -ptMap (Point.map σ.toAlgHom P)) := by
    rcases hσ_u with hpos | hneg
    · left; intro P; cases P with
      | zero => rfl
      | some x y hns =>
        dsimp only [ptMap, AddEquiv.trans_apply, affineCurveEqPointEquiv, shortHomothetyEquiv,
          variableChangePointEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, variableChangePointFun]
        change Point.map σ.toAlgHom (Point.some _ _ _) = Point.some _ _ _
        rw [Point.map_some, Point.some.injEq]
        change σ (variableChangeX ⟨u_unit⁻¹, 0, 0, 0⟩ x) =
            variableChangeX ⟨u_unit⁻¹, 0, 0, 0⟩ (σ x) ∧
          σ (variableChangeY ⟨u_unit⁻¹, 0, 0, 0⟩ x y) =
            variableChangeY ⟨u_unit⁻¹, 0, 0, 0⟩ (σ x) (σ y)
        simp only [variableChangeX, variableChangeY, u_unit, Units.val_inv_eq_inv_val,
          Units.val_mk0, map_add, map_mul, map_pow, map_inv₀, map_zero, hpos]
        exact ⟨trivial, trivial⟩
    · right; intro P; cases P with
      | zero =>
        change Point.map σ.toAlgHom 0 = -ptMap (Point.map σ.toAlgHom 0)
        rw [Point.map_zero, Point.map_zero, map_zero, neg_zero]
      | some x y hns =>
        dsimp only [ptMap, AddEquiv.trans_apply, affineCurveEqPointEquiv, shortHomothetyEquiv,
          variableChangePointEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, variableChangePointFun]
        change Point.map σ.toAlgHom (Point.some _ _ _) = -(Point.some _ _ _)
        rw [Point.map_some, Point.neg_some, Point.some.injEq]
        simp only [Affine.negY, E, shortWeierstrassCurve, Affine.baseChange_a₁,
          Affine.baseChange_a₃, map_zero, zero_mul, sub_zero]
        change σ (variableChangeX ⟨u_unit⁻¹, 0, 0, 0⟩ x) =
            variableChangeX ⟨u_unit⁻¹, 0, 0, 0⟩ (σ x) ∧
          σ (variableChangeY ⟨u_unit⁻¹, 0, 0, 0⟩ x y) =
            -variableChangeY ⟨u_unit⁻¹, 0, 0, 0⟩ (σ x) (σ y)
        simp only [variableChangeX, variableChangeY, u_unit, Units.val_inv_eq_inv_val,
          Units.val_mk0, map_add, map_mul, map_pow, map_inv₀, map_zero, hneg, inv_neg]
        exact ⟨by ring, by ring⟩
  have hdet_ref : (galoisTorsionRep (Ψ_ref n) σ).val.det = (modCyc (ellLvl ℓ n) σ).val := by
    rcases hptMap_gal with hpos_pt | hneg_pt
    · have hrep_eq : (galoisTorsionRep (Ψ_ref n) σ).val = (galoisTorsionRep (Ψ_d n) σ).val := by
        ext a b
        have hmv : (galoisTorsionRep (Ψ_ref n) σ).val.mulVec (Pi.single b 1) =
            (galoisTorsionRep (Ψ_d n) σ).val.mulVec (Pi.single b 1) := by
          apply (galoisTorsionRep_mulVec_iff (Ψ_ref n) σ (Pi.single b 1) _).mpr
          have h1 : Point.map σ.toAlgHom (Ψ_d n (Pi.single b 1)).1 =
              (Ψ_d n ((galoisTorsionRep (Ψ_d n) σ).val.mulVec (Pi.single b 1))).1 :=
            (galoisTorsionRep_mulVec_iff (Ψ_d n) σ (Pi.single b 1) _).mp rfl
          change Point.map σ.toAlgHom (ptMap (Ψ_d n (Pi.single b 1)).1) =
            ptMap (Ψ_d n ((galoisTorsionRep (Ψ_d n) σ).val.mulVec (Pi.single b 1))).1
          rw [hpos_pt, h1]
        simpa [Matrix.mulVec_single_one] using congrFun hmv a
      rw [hrep_eq, hdet_Ψdn n σ]
    · have hrep_neg : (galoisTorsionRep (Ψ_ref n) σ).val = -(galoisTorsionRep (Ψ_d n) σ).val := by
        ext a b
        have hmv : (galoisTorsionRep (Ψ_ref n) σ).val.mulVec (Pi.single b 1) =
            (-(galoisTorsionRep (Ψ_d n) σ).val).mulVec (Pi.single b 1) := by
          apply (galoisTorsionRep_mulVec_iff (Ψ_ref n) σ (Pi.single b 1) _).mpr
          have h1 : Point.map σ.toAlgHom (Ψ_d n (Pi.single b 1)).1 =
              (Ψ_d n ((galoisTorsionRep (Ψ_d n) σ).val.mulVec (Pi.single b 1))).1 :=
            (galoisTorsionRep_mulVec_iff (Ψ_d n) σ (Pi.single b 1) _).mp rfl
          change Point.map σ.toAlgHom (ptMap (Ψ_d n (Pi.single b 1)).1) =
            (Ψ_ref n ((-(galoisTorsionRep (Ψ_d n) σ).val).mulVec (Pi.single b 1))).1
          rw [Matrix.neg_mulVec, map_neg, AddSubgroup.coe_neg]
          change Point.map σ.toAlgHom (ptMap (Ψ_d n (Pi.single b 1)).1) =
            -ptMap (Ψ_d n ((galoisTorsionRep (Ψ_d n) σ).val.mulVec (Pi.single b 1))).1
          rw [hneg_pt, h1]
        simpa [Matrix.mulVec_single_one] using congrFun hmv a
      rw [hrep_neg, Matrix.det_neg, Fintype.card_fin, pow_two, neg_one_mul, neg_neg,
        one_mul, hdet_Ψdn n σ]
  let e_chg : (Fin 2 → ZMod (ellLvl ℓ n)) ≃+ (Fin 2 → ZMod (ellLvl ℓ n)) :=
    (Ψ_ref n).trans Ψ_n.symm
  let C_gl : Matrix.GeneralLinearGroup (Fin 2) (ZMod (ellLvl ℓ n)) := addEquivToGL e_chg
  have hconj : (galoisTorsionRep Ψ_n σ).val =
      C_gl.val * (galoisTorsionRep (Ψ_ref n) σ).val * (C_gl⁻¹).val := by
    ext a b
    have hmv : (galoisTorsionRep Ψ_n σ).val.mulVec (Pi.single b 1) =
        (C_gl.val * (galoisTorsionRep (Ψ_ref n) σ).val * (C_gl⁻¹).val).mulVec (Pi.single b 1) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hC_inv : (C_gl⁻¹).val.mulVec (Pi.single b 1) = e_chg.symm (Pi.single b 1) :=
        addEndToMatrix_mulVec e_chg.symm.toAddMonoidHom (Pi.single b 1)
      rw [hC_inv]
      set w₀ := e_chg.symm (Pi.single b 1)
      have hΨref_w₀ : (Ψ_ref n w₀).1 = (Ψ_n (Pi.single b 1)).1 := by
        dsimp [w₀, e_chg]; rw [(Ψ_ref n).apply_symm_apply]
      set w₁ := (galoisTorsionRep (Ψ_ref n) σ).val.mulVec w₀
      have hw₁ : Point.map σ.toAlgHom (Ψ_ref n w₀).1 = (Ψ_ref n w₁).1 :=
        (galoisTorsionRep_mulVec_iff (Ψ_ref n) σ w₀ w₁).mp rfl
      have hC_w₁ : C_gl.val.mulVec w₁ = Ψ_n.symm (Ψ_ref n w₁) :=
        addEndToMatrix_mulVec e_chg.toAddMonoidHom w₁
      rw [hC_w₁]
      apply (galoisTorsionRep_mulVec_iff Ψ_n σ (Pi.single b 1) _).mpr
      rw [Ψ_n.apply_symm_apply]
      change Point.map σ.toAlgHom (Ψ_n (Pi.single b 1)).1 = (Ψ_ref n w₁).1
      rwa [← hΨref_w₀]
    simpa [Matrix.mulVec_single_one] using congrFun hmv a
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_comm (C_gl.val.det), mul_assoc,
    ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one,
    mul_one, hdet_ref]

/-- Determinant `(padicTorsionMat Ψ hcompat σ).det = (cycQ ℓ σ).val` and basis-independence of
`Matrix.trace (padicTorsionMat Ψ hcompat σ)` for arbitrary compatible torsion towers on any
integral short Weierstrass elliptic curve. -/
theorem det_and_trace_padicTorsionMat
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ₁ Ψ₂ : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hcompat₁ : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ₁ (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ₁ n) σ).val)
    (hcompat₂ : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ₂ (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ₂ n) σ).val)
    (σ : GQ) :
    (padicTorsionMat Ψ₁ hcompat₁ σ).det = (cycQ ℓ σ).val ∧
    (padicTorsionMat Ψ₁ hcompat₁ σ).trace = (padicTorsionMat Ψ₂ hcompat₂ σ).trace := by
  refine ⟨?_, ?_⟩
  · refine padicInt_ext_of_toZModEllLvl (ℓ := ℓ) fun n ↦ ?_
    have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
    have hdet_n := (exists_compatible_torsion_tower_and_det_ellLvl A B ℓ).2 n (Ψ₁ n) σ
    simp only [Matrix.det_fin_two, map_sub, map_mul,
      toZModEllLvl_padicTorsionMat Ψ₁ hcompat₁ σ n]
    rw [Matrix.det_fin_two] at hdet_n
    rw [hdet_n]
    unfold toZModEllLvl
    simp only [RingHom.comp_apply, cycQ_toZModPow, ZMod.castHom_apply]
    exact (cast_modCyc (dvd_of_eq (ellLvl_eq_pow ℓ n)) σ).symm
  · refine padicInt_ext_of_toZModEllLvl (ℓ := ℓ) fun n ↦ ?_
    have : NeZero (ellLvl ℓ n) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
    let e_chg : (Fin 2 → ZMod (ellLvl ℓ n)) ≃+ (Fin 2 → ZMod (ellLvl ℓ n)) :=
      (Ψ₂ n).trans (Ψ₁ n).symm
    let C_gl : Matrix.GeneralLinearGroup (Fin 2) (ZMod (ellLvl ℓ n)) := addEquivToGL e_chg
    have hconj : (galoisTorsionRep (Ψ₁ n) σ).val =
        C_gl.val * (galoisTorsionRep (Ψ₂ n) σ).val * (C_gl⁻¹).val := by
      ext a b
      have hmv : (galoisTorsionRep (Ψ₁ n) σ).val.mulVec (Pi.single b 1) =
          (C_gl.val * (galoisTorsionRep (Ψ₂ n) σ).val * (C_gl⁻¹).val).mulVec (Pi.single b 1) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hC_inv : (C_gl⁻¹).val.mulVec (Pi.single b 1) = e_chg.symm (Pi.single b 1) :=
          addEndToMatrix_mulVec e_chg.symm.toAddMonoidHom (Pi.single b 1)
        rw [hC_inv]
        set w₀ := e_chg.symm (Pi.single b 1)
        have hΨ2_w₀ : (Ψ₂ n w₀).1 = (Ψ₁ n (Pi.single b 1)).1 := by
          dsimp [w₀, e_chg]; rw [(Ψ₂ n).apply_symm_apply]
        set w₁ := (galoisTorsionRep (Ψ₂ n) σ).val.mulVec w₀
        have hw₁ : Point.map σ.toAlgHom (Ψ₂ n w₀).1 = (Ψ₂ n w₁).1 :=
          (galoisTorsionRep_mulVec_iff (Ψ₂ n) σ w₀ w₁).mp rfl
        have hC_w₁ : C_gl.val.mulVec w₁ = (Ψ₁ n).symm (Ψ₂ n w₁) :=
          addEndToMatrix_mulVec e_chg.toAddMonoidHom w₁
        rw [hC_w₁]
        apply (galoisTorsionRep_mulVec_iff (Ψ₁ n) σ (Pi.single b 1) _).mpr
        rw [(Ψ₁ n).apply_symm_apply]
        change Point.map σ.toAlgHom (Ψ₁ n (Pi.single b 1)).1 = (Ψ₂ n w₁).1
        rwa [← hΨ2_w₀]
      simpa [Matrix.mulVec_single_one] using congrFun hmv a
    have htr : (galoisTorsionRep (Ψ₁ n) σ).val.trace = (galoisTorsionRep (Ψ₂ n) σ).val.trace := by
      rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.one_mul]
    simpa only [Matrix.trace_fin_two, map_add,
      toZModEllLvl_padicTorsionMat Ψ₁ hcompat₁ σ n,
      toZModEllLvl_padicTorsionMat Ψ₂ hcompat₂ σ n] using htr

end AnalyticTorsionTowerAndWeilDet

/-! ## Section 2: Universal Ultrametric Formal-Disk Subgroup, Good-Reduction Inertia, and the Ordinary Irreducibility Criterion -/

section FormalDiskAndOrdinaryCriterion

open scoped TruthMines.Core.NumberTheory.Arith.Local

local instance instNeZeroEllLvl2 (ℓ : ℕ) [NeZero ℓ] (n : ℕ) : NeZero (ellLvl ℓ n) :=
  ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩

local instance instDecidableEqQpbar2 (p : ℕ) [Fact p.Prime] : DecidableEq (Qpbar p) :=
  Classical.decEq _

/-- Integral-coefficient predicate for a Weierstrass curve over an ultrametric normed field. -/
def IsIntegralWeierstrass {K : Type*} [NormedField K] (W : WeierstrassCurve K) : Prop :=
  ‖W.a₁‖ ≤ 1 ∧ ‖W.a₂‖ ≤ 1 ∧ ‖W.a₃‖ ≤ 1 ∧ ‖W.a₄‖ ≤ 1 ∧ ‖W.a₆‖ ≤ 1

private lemma ultra_sub_le {K : Type*} [NormedField K] [IsUltrametricDist K] (x y : K) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma ultra_add_eq_of_lt {K : Type*} [NormedField K] [IsUltrametricDist K] {x y : K}
    (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max x y).trans (max_eq_left h.le).le
  · have h1 : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by
      simpa only [add_sub_cancel_right] using ultra_sub_le (x + y) y
    rcases le_max_iff.mp h1 with hle | hlt
    · exact hle
    · linarith

private lemma ultra_sub_eq_of_lt {K : Type*} [NormedField K] [IsUltrametricDist K] {x y : K}
    (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  rw [sub_eq_add_neg]; exact ultra_add_eq_of_lt (by simpa only [norm_neg] using h)

private lemma ultra_one_add_eq_one {K : Type*} [NormedField K] [IsUltrametricDist K] {x : K}
    (h : ‖x‖ < 1) : ‖(1 : K) + x‖ = 1 := by
  simpa only [norm_one] using ultra_add_eq_of_lt (x := (1 : K)) (by simpa only [norm_one] using h)

private lemma ultra_one_sub_eq_one {K : Type*} [NormedField K] [IsUltrametricDist K] {x : K}
    (h : ‖x‖ < 1) : ‖(1 : K) - x‖ = 1 := by
  simpa only [norm_one] using ultra_sub_eq_of_lt (x := (1 : K)) (by simpa only [norm_one] using h)

private lemma mul_le_of_le_of_le {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  mul_le_mul hab hcd hc (ha.trans hab)

private lemma integral_or_pole_of_equation {K : Type*} [NormedField K] [IsUltrametricDist K]
    {W : WeierstrassCurve K} (hW : IsIntegralWeierstrass W) {x y : K}
    (heq : W.toAffine.Equation x y) :
    (‖x‖ ≤ 1 → ‖y‖ ≤ 1) ∧ (1 < ‖x‖ → 1 < ‖y‖ ∧ ‖y‖ ^ 2 = ‖x‖ ^ 3) := by
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := hW
  have hEq := (W.toAffine.equation_iff x y).mp heq
  constructor
  · intro hx
    by_contra! hy
    have h_rhs_le : ‖x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆‖ ≤ 1 := by
      have hx2 : ‖x ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg x) hx
      have hx3 : ‖x ^ 3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg x) hx
      have h2 : ‖W.a₂ * x ^ 2‖ ≤ 1 := by
        rw [norm_mul]; simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) ha₂ hx2
      have h4 : ‖W.a₄ * x‖ ≤ 1 := by
        rw [norm_mul]; simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) ha₄ hx
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
          ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx3 h2)) h4)) ha₆)
    have h_lin_lt : ‖W.a₁ * x * y + W.a₃ * y‖ < ‖y ^ 2‖ := by
      have hy0 : 0 < ‖y‖ := zero_lt_one.trans hy
      have h1 : ‖W.a₁ * x * y‖ ≤ ‖y‖ := by
        rw [norm_mul, norm_mul]
        have ha1x : ‖W.a₁‖ * ‖x‖ ≤ 1 := by
          simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) ha₁ hx
        exact mul_le_of_le_one_left (norm_nonneg y) ha1x
      have h3 : ‖W.a₃ * y‖ ≤ ‖y‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg y) ha₃
      have hle : ‖W.a₁ * x * y + W.a₃ * y‖ ≤ ‖y‖ :=
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h3)
      rw [norm_pow]
      have hlt : ‖y‖ < ‖y‖ ^ 2 := by
        calc ‖y‖ = 1 * ‖y‖ := (one_mul _).symm
          _ < ‖y‖ * ‖y‖ := mul_lt_mul_of_pos_right hy hy0
          _ = ‖y‖ ^ 2 := (sq _).symm
      exact hle.trans_lt hlt
    have h_lhs_eq : ‖y ^ 2 + W.a₁ * x * y + W.a₃ * y‖ = ‖y‖ ^ 2 := by
      rw [add_assoc, ultra_add_eq_of_lt h_lin_lt, norm_pow]
    rw [hEq] at h_lhs_eq
    have hy2 : 1 < ‖y‖ ^ 2 := one_lt_pow₀ hy (by decide)
    linarith
  · intro hx
    have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx
    have hx_lt_x2 : ‖x‖ < ‖x‖ ^ 2 := by
      calc ‖x‖ = 1 * ‖x‖ := (one_mul _).symm
        _ < ‖x‖ * ‖x‖ := mul_lt_mul_of_pos_right hx hx0
        _ = ‖x‖ ^ 2 := (sq _).symm
    have hx2_lt_x3 : ‖x‖ ^ 2 < ‖x‖ ^ 3 := by
      calc ‖x‖ ^ 2 = 1 * ‖x‖ ^ 2 := (one_mul _).symm
        _ < ‖x‖ * ‖x‖ ^ 2 := mul_lt_mul_of_pos_right hx (pow_pos hx0 2)
        _ = ‖x‖ ^ 3 := by ring
    have h_sub_x3 : ‖W.a₂ * x ^ 2 + W.a₄ * x + W.a₆‖ < ‖x ^ 3‖ := by
      have h2 : ‖W.a₂ * x ^ 2‖ ≤ ‖x‖ ^ 2 := by
        rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) 2) ha₂
      have h4 : ‖W.a₄ * x‖ ≤ ‖x‖ ^ 2 := by
        have : ‖W.a₄ * x‖ ≤ ‖x‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg x) ha₄
        exact this.trans hx_lt_x2.le
      have h6 : ‖W.a₆‖ ≤ ‖x‖ ^ 2 := ha₆.trans (hx.le.trans hx_lt_x2.le)
      have hle : ‖W.a₂ * x ^ 2 + W.a₄ * x + W.a₆‖ ≤ ‖x‖ ^ 2 :=
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
          ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 h4)) h6)
      rw [norm_pow]; exact hle.trans_lt hx2_lt_x3
    have h_rhs_eq : ‖x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆‖ = ‖x‖ ^ 3 := by
      have h1 : x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ =
          x ^ 3 + (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by ring
      rw [h1, ultra_add_eq_of_lt h_sub_x3, norm_pow]
    have hy_gt1 : 1 < ‖y‖ := by
      by_contra! hy_le
      have hy2 : ‖y ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg y) hy_le
      have h1 : ‖W.a₁ * x * y‖ ≤ ‖x‖ := by
        rw [norm_mul, norm_mul]
        calc ‖W.a₁‖ * ‖x‖ * ‖y‖
            ≤ (1 * ‖x‖) * 1 :=
              mul_le_of_le_of_le (by positivity) (norm_nonneg y)
                (mul_le_mul_of_nonneg_right ha₁ hx0.le) hy_le
          _ = ‖x‖ := by ring
      have h3 : ‖W.a₃ * y‖ ≤ 1 := by
        rw [norm_mul]; simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) ha₃ hy_le
      have hlhs : ‖y ^ 2 + W.a₁ * x * y + W.a₃ * y‖ ≤ ‖x‖ :=
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
          ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hy2.trans hx.le) h1))
          (h3.trans hx.le))
      rw [hEq, h_rhs_eq] at hlhs
      linarith [hx_lt_x2.trans hx2_lt_x3]
    have hy2_eq : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
      have h_lin_lt : ‖W.a₁ * x * y + W.a₃ * y‖ < ‖y ^ 2‖ := by
        by_contra! hge
        have h3_lt : ‖W.a₃ * y‖ < ‖y ^ 2‖ := by
          have h3 : ‖W.a₃ * y‖ ≤ ‖y‖ := by
            rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg y) ha₃
          rw [norm_pow]
          calc ‖W.a₃ * y‖ ≤ ‖y‖ := h3
            _ = 1 * ‖y‖ := (one_mul _).symm
            _ < ‖y‖ * ‖y‖ := mul_lt_mul_of_pos_right hy_gt1 (zero_lt_one.trans hy_gt1)
            _ = ‖y‖ ^ 2 := (sq _).symm
        have h1_ge : ‖y ^ 2‖ ≤ ‖W.a₁ * x * y‖ := by
          have hmax := (IsUltrametricDist.norm_add_le_max (W.a₁ * x * y) (W.a₃ * y)).trans' hge
          rcases le_max_iff.mp hmax with hle | hle
          · exact hle
          · linarith
        have hy_le_x : ‖y‖ ≤ ‖x‖ := by
          have hy0 : 0 < ‖y‖ := zero_lt_one.trans hy_gt1
          have : ‖y‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
            calc ‖y‖ ^ 2 = ‖y ^ 2‖ := (norm_pow y 2).symm
              _ ≤ ‖W.a₁ * x * y‖ := h1_ge
              _ = ‖W.a₁‖ * ‖x‖ * ‖y‖ := by rw [norm_mul, norm_mul]
              _ ≤ 1 * ‖x‖ * ‖y‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha₁ hx0.le) hy0.le
              _ = ‖x‖ * ‖y‖ := by ring
          exact le_of_mul_le_mul_right (by simpa only [sq] using this) hy0
        have hlhs : ‖y ^ 2 + W.a₁ * x * y + W.a₃ * y‖ ≤ ‖x‖ ^ 2 := by
          have ha : ‖y ^ 2‖ ≤ ‖x‖ ^ 2 := by
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg y) hy_le_x 2
          have hb : ‖W.a₁ * x * y‖ ≤ ‖x‖ ^ 2 := by
            rw [norm_mul, norm_mul]
            calc ‖W.a₁‖ * ‖x‖ * ‖y‖
                ≤ (1 * ‖x‖) * ‖x‖ :=
                  mul_le_of_le_of_le (by positivity) (norm_nonneg y)
                    (mul_le_mul_of_nonneg_right ha₁ hx0.le) hy_le_x
              _ = ‖x‖ ^ 2 := by ring
          have hc : ‖W.a₃ * y‖ ≤ ‖x‖ ^ 2 := by
            rw [norm_mul]
            calc ‖W.a₃‖ * ‖y‖ ≤ 1 * ‖x‖ :=
                  mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) ha₃ hy_le_x
              _ = ‖x‖ := one_mul _
              _ ≤ ‖x‖ ^ 2 := hx_lt_x2.le
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
            ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)) hc)
        rw [hEq, h_rhs_eq] at hlhs
        linarith
      have hlhs_eq : ‖y ^ 2 + W.a₁ * x * y + W.a₃ * y‖ = ‖y‖ ^ 2 := by
        rw [add_assoc, ultra_add_eq_of_lt h_lin_lt, norm_pow]
      rw [← hlhs_eq, hEq, h_rhs_eq]
    exact ⟨hy_gt1, hy2_eq⟩

/-- The formal parameter `t(P) = -x / y` (`0 ↦ 0`) on affine points of `W`. -/
def formalParam {K : Type*} [Field K] (W : WeierstrassCurve K) : W.toAffine.Point → K
  | .zero => 0
  | .some x y _ => -x / y

private lemma formalDisk_t_w_props {K : Type*} [NormedField K] [IsUltrametricDist K]
    {W : WeierstrassCurve K} (hW : IsIntegralWeierstrass W) {x y : K}
    (heq : W.toAffine.Equation x y) (hx : 1 < ‖x‖) :
    let t := -x / y
    let w := -1 / y
    x ≠ 0 ∧ y ≠ 0 ∧ t ≠ 0 ∧ w ≠ 0 ∧ ‖t‖ < 1 ∧ ‖w‖ = ‖t‖ ^ 3 ∧
      x = t / w ∧ y = -1 / w ∧
      w = t ^ 3 + W.a₁ * t * w + W.a₂ * t ^ 2 * w + W.a₃ * w ^ 2 +
          W.a₄ * t * w ^ 2 + W.a₆ * w ^ 3 := by
  obtain ⟨hy, hy2⟩ := (integral_or_pole_of_equation hW heq).2 hx
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx; linarith
  have hy0 : y ≠ 0 := fun h ↦ by rw [h, norm_zero] at hy; linarith
  dsimp only
  set t := -x / y
  set w := -1 / y
  have ht0 : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0) hy0
  have hw0 : w ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy0
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  have ht_sq : ‖t‖ ^ 2 = (‖x‖)⁻¹ := by
    dsimp [t]
    rw [norm_div, norm_neg, div_pow, hy2]
    field_simp [hx_pos.ne']
  have ht_lt1 : ‖t‖ < 1 := by
    by_contra! hge
    have h1 : 1 ≤ ‖t‖ ^ 2 := one_le_pow₀ hge
    rw [ht_sq] at h1
    have : ‖x‖ ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 hx_pos.le
      rwa [inv_mul_cancel₀ hx_pos.ne', one_mul] at this
    linarith
  have hw_eq : ‖w‖ = ‖t‖ ^ 3 := by
    have hsq : ‖w‖ ^ 2 = (‖t‖ ^ 3) ^ 2 := by
      dsimp [w]
      rw [norm_div, norm_neg, norm_one, div_pow, one_pow, hy2]
      calc 1 / ‖x‖ ^ 3 = ((‖x‖)⁻¹) ^ 3 := by field_simp [hx_pos.ne']
        _ = (‖t‖ ^ 2) ^ 3 := by rw [ht_sq]
        _ = (‖t‖ ^ 3) ^ 2 := by ring
    exact (sq_eq_sq₀ (norm_nonneg w) (pow_nonneg (norm_nonneg t) 3)).mp hsq
  have hx_tw : x = t / w := by dsimp [t, w]; field_simp [hy0]
  have hy_tw : y = -1 / w := by dsimp [w]; field_simp [hy0]
  have hw_rel : w = t ^ 3 + W.a₁ * t * w + W.a₂ * t ^ 2 * w + W.a₃ * w ^ 2 +
      W.a₄ * t * w ^ 2 + W.a₆ * w ^ 3 := by
    have hEq := (W.toAffine.equation_iff x y).mp heq
    dsimp [t, w]
    field_simp [hy0]
    linear_combination -hEq
  exact ⟨hx0, hy0, ht0, hw0, ht_lt1, hw_eq, hx_tw, hy_tw, hw_rel⟩

private lemma formalDisk_norm_w_sub_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {W : WeierstrassCurve K} (hW : IsIntegralWeierstrass W)
    {x₁ y₁ x₂ y₂ : K} (heq₁ : W.toAffine.Equation x₁ y₁) (heq₂ : W.toAffine.Equation x₂ y₂)
    (hx₁ : 1 < ‖x₁‖) (hx₂ : 1 < ‖x₂‖) :
    ‖(-1 / y₁) - (-1 / y₂)‖ ≤
      max ‖-x₁ / y₁‖ ‖-x₂ / y₂‖ ^ 2 * ‖(-x₁ / y₁) - (-x₂ / y₂)‖ := by
  obtain ⟨_, _, _, _, ht₁_lt1, hw₁_eq, _, _, hw₁_rel⟩ := formalDisk_t_w_props hW heq₁ hx₁
  obtain ⟨_, _, _, _, ht₂_lt1, hw₂_eq, _, _, hw₂_rel⟩ := formalDisk_t_w_props hW heq₂ hx₂
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := hW
  set t₁ := -x₁ / y₁
  set w₁ := -1 / y₁
  set t₂ := -x₂ / y₂
  set w₂ := -1 / y₂
  set δ := max ‖t₁‖ ‖t₂‖
  have hδ_nn : 0 ≤ δ := le_max_of_le_left (norm_nonneg t₁)
  have hδ_lt1 : δ < 1 := max_lt ht₁_lt1 ht₂_lt1
  have ht₁_δ : ‖t₁‖ ≤ δ := le_max_left _ _
  have ht₂_δ : ‖t₂‖ ≤ δ := le_max_right _ _
  have hδ2_le_δ : δ ^ 2 ≤ δ := by
    calc δ ^ 2 = δ * δ := sq δ
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hδ_lt1.le hδ_nn
      _ = δ := one_mul _
  have hw₁_δ : ‖w₁‖ ≤ δ ^ 2 := by
    rw [hw₁_eq]
    calc ‖t₁‖ ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (norm_nonneg _) ht₁_δ 3
      _ = δ * δ ^ 2 := by ring
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right hδ_lt1.le (sq_nonneg δ)
      _ = δ ^ 2 := one_mul _
  have hw₂_δ : ‖w₂‖ ≤ δ ^ 2 := by
    rw [hw₂_eq]
    calc ‖t₂‖ ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (norm_nonneg _) ht₂_δ 3
      _ = δ * δ ^ 2 := by ring
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right hδ_lt1.le (sq_nonneg δ)
      _ = δ ^ 2 := one_mul _
  let A_t := (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) + W.a₁ * w₁ + W.a₂ * (t₁ + t₂) * w₁ + W.a₄ * w₁ ^ 2
  let B_w := W.a₁ * t₂ + W.a₂ * t₂ ^ 2 + W.a₃ * (w₁ + w₂) + W.a₄ * t₂ * (w₁ + w₂) +
      W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)
  have hlin : (w₁ - w₂) * (1 - B_w) = (t₁ - t₂) * A_t := by
    dsimp [A_t, B_w]
    linear_combination hw₁_rel - hw₂_rel
  have hBw_lt1 : ‖B_w‖ < 1 := by
    have hw12 : ‖w₁ + w₂‖ ≤ δ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hw₁_δ.trans hδ2_le_δ) (hw₂_δ.trans hδ2_le_δ))
    have hb1 : ‖W.a₁ * t₂‖ ≤ δ := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha₁).trans ht₂_δ
    have hb2 : ‖W.a₂ * t₂ ^ 2‖ ≤ δ := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) ha₂).trans
        ((pow_le_pow_left₀ (norm_nonneg _) ht₂_δ 2).trans hδ2_le_δ)
    have hb3 : ‖W.a₃ * (w₁ + w₂)‖ ≤ δ := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha₃).trans hw12
    have hb4 : ‖W.a₄ * t₂ * (w₁ + w₂)‖ ≤ δ := by
      rw [norm_mul, norm_mul]
      calc ‖W.a₄‖ * ‖t₂‖ * ‖w₁ + w₂‖
          ≤ (1 * 1) * δ :=
            mul_le_of_le_of_le (by positivity) (norm_nonneg _)
              (mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) ha₄ (ht₂_δ.trans hδ_lt1.le))
              hw12
        _ = δ := by ring
    have hb6 : ‖W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖ ≤ δ := by
      have hw1_1 : ‖w₁‖ ≤ 1 := hw₁_δ.trans (hδ2_le_δ.trans hδ_lt1.le)
      have hw2_1 : ‖w₂‖ ≤ 1 := hw₂_δ.trans (hδ2_le_δ.trans hδ_lt1.le)
      have h1 : ‖w₁ ^ 2‖ ≤ δ := by
        rw [norm_pow, sq]
        simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) hw1_1 (hw₁_δ.trans hδ2_le_δ)
      have h2 : ‖w₁ * w₂‖ ≤ δ := by
        rw [norm_mul]
        simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) hw1_1 (hw₂_δ.trans hδ2_le_δ)
      have h3 : ‖w₂ ^ 2‖ ≤ δ := by
        rw [norm_pow, sq]
        simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) hw2_1 (hw₂_δ.trans hδ2_le_δ)
      have hw_sq : ‖w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2‖ ≤ δ :=
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
          ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha₆).trans hw_sq
    have hle : ‖B_w‖ ≤ δ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
          ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
            ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb1 hb2)) hb3)) hb4)) hb6)
    exact hle.trans_lt hδ_lt1
  have hAt_le : ‖A_t‖ ≤ δ ^ 2 := by
    have ha : ‖t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2‖ ≤ δ ^ 2 := by
      have h1 : ‖t₁ ^ 2‖ ≤ δ ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ht₁_δ 2
      have h2 : ‖t₁ * t₂‖ ≤ δ ^ 2 := by
        rw [norm_mul, sq]; exact mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) ht₁_δ ht₂_δ
      have h3 : ‖t₂ ^ 2‖ ≤ δ ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ht₂_δ 2
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)
    have hb : ‖W.a₁ * w₁‖ ≤ δ ^ 2 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha₁).trans hw₁_δ
    have hc : ‖W.a₂ * (t₁ + t₂) * w₁‖ ≤ δ ^ 2 := by
      have ht12 : ‖t₁ + t₂‖ ≤ 1 :=
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht₁_δ ht₂_δ)).trans hδ_lt1.le
      rw [norm_mul, norm_mul]
      calc ‖W.a₂‖ * ‖t₁ + t₂‖ * ‖w₁‖
          ≤ (1 * 1) * δ ^ 2 :=
            mul_le_of_le_of_le (by positivity) (norm_nonneg _)
              (mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) ha₂ ht12) hw₁_δ
        _ = δ ^ 2 := by ring
    have hd : ‖W.a₄ * w₁ ^ 2‖ ≤ δ ^ 2 := by
      have hw1_1 : ‖w₁‖ ≤ 1 := hw₁_δ.trans (hδ2_le_δ.trans hδ_lt1.le)
      rw [norm_mul, norm_pow, sq]
      calc ‖W.a₄‖ * (‖w₁‖ * ‖w₁‖)
          ≤ 1 * (1 * δ ^ 2) :=
            mul_le_of_le_of_le (norm_nonneg _) (by positivity) ha₄
              (mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) hw1_1 hw₁_δ)
        _ = δ ^ 2 := by ring
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)) hc)) hd)
  have h1Bw : ‖(1 : K) - B_w‖ = 1 := ultra_one_sub_eq_one hBw_lt1
  have hnorm := congrArg norm hlin
  rw [norm_mul, norm_mul, h1Bw, mul_one] at hnorm
  rw [hnorm, mul_comm ‖t₁ - t₂‖]
  exact mul_le_mul_of_nonneg_right hAt_le (norm_nonneg _)

private lemma formalParam_neg_approx {K : Type*} [NormedField K] [IsUltrametricDist K]
    {W : WeierstrassCurve K} (hW : IsIntegralWeierstrass W) {x y : K}
    (hns : W.toAffine.Nonsingular x y) (hx : 1 < ‖x‖) :
    ‖formalParam W (-Point.some x y hns) + formalParam W (Point.some x y hns)‖ ≤
      ‖formalParam W (Point.some x y hns)‖ ^ 2 := by
  obtain ⟨_, hy0, _, _, ht_lt1, hw_eq, _, _, _⟩ := formalDisk_t_w_props hW hns.1 hx
  obtain ⟨ha₁, _, ha₃, _, _⟩ := hW
  rw [Point.neg_some]
  dsimp only [formalParam]
  set t := -x / y
  set w := -1 / y
  let err := W.a₁ * t + W.a₃ * w
  have herr_le : ‖err‖ ≤ ‖t‖ := by
    have h1 : ‖W.a₁ * t‖ ≤ ‖t‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg t) ha₁
    have h2 : ‖W.a₃ * w‖ ≤ ‖t‖ := by
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg w) ha₃).trans ?_
      rw [hw_eq]
      calc ‖t‖ ^ 3 = ‖t‖ ^ 2 * ‖t‖ := by ring
        _ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg t) ht_lt1.le) (norm_nonneg t)
        _ = ‖t‖ := one_mul _
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  have hu_norm : ‖(1 : K) - err‖ = 1 := ultra_one_sub_eq_one (herr_le.trans_lt ht_lt1)
  have hu_ne : (1 : K) - err ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  have hnegY : W.toAffine.negY x y = -y * (1 - err) := by
    dsimp [Affine.negY, err, t, w]
    field_simp [hy0]
    ring
  have hsum : -x / W.toAffine.negY x y + t = -t * err / (1 - err) := by
    rw [hnegY]
    have hny : -y ≠ 0 := neg_ne_zero.mpr hy0
    dsimp [t]
    field_simp [hy0, hny, hu_ne]
    ring
  rw [hsum, norm_div, hu_norm, div_one, norm_mul, norm_neg, sq]
  exact mul_le_mul_of_nonneg_left herr_le (norm_nonneg t)

private lemma formalDisk_chord_or_tangent_line {K : Type*} [NormedField K] [DecidableEq K]
    [IsUltrametricDist K]
    {W : WeierstrassCurve K} (hW : IsIntegralWeierstrass W)
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : 1 < ‖x₁‖) (hx₂ : 1 < ‖x₂‖) (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    let t₁ := -x₁ / y₁
    let w₁ := -1 / y₁
    let t₂ := -x₂ / y₂
    let w₂ := -1 / y₂
    let δ := max ‖t₁‖ ‖t₂‖
    ∃ α β : K,
      ‖α‖ ≤ δ ^ 2 ∧ ‖β‖ ≤ δ ^ 3 ∧ β ≠ 0 ∧
      w₁ = α * t₁ + β ∧ w₂ = α * t₂ + β ∧
      W.toAffine.slope x₁ x₂ y₁ y₂ = α / β := by
  obtain ⟨_, _, _, hw₁0, ht₁_lt1, hw₁_eq, hx₁_tw, hy₁_tw, hw₁_rel⟩ :=
    formalDisk_t_w_props hW h₁.1 hx₁
  obtain ⟨_, _, _, hw₂0, ht₂_lt1, hw₂_eq, hx₂_tw, hy₂_tw, _⟩ :=
    formalDisk_t_w_props hW h₂.1 hx₂
  have ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := hW
  dsimp only
  set t₁ := -x₁ / y₁
  set w₁ := -1 / y₁
  set t₂ := -x₂ / y₂
  set w₂ := -1 / y₂
  set δ := max ‖t₁‖ ‖t₂‖
  have ht₁_δ : ‖t₁‖ ≤ δ := le_max_left _ _
  have ht₂_δ : ‖t₂‖ ≤ δ := le_max_right _ _
  have hδ_lt1 : δ < 1 := max_lt ht₁_lt1 ht₂_lt1
  by_cases hx : x₁ = x₂
  · have hy_ne : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h ↦ hxy ⟨hx, h⟩
    have hy_eq : y₁ = y₂ := W.toAffine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hy_ne
    subst hx; subst hy_eq
    have h2y : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
      intro h0
      apply hy_ne
      dsimp [Affine.negY]
      linear_combination h0
    let num_α := 3 * t₁ ^ 2 + W.a₁ * w₁ + 2 * W.a₂ * t₁ * w₁ + W.a₄ * w₁ ^ 2
    let err_d := W.a₁ * t₁ + W.a₂ * t₁ ^ 2 + 2 * W.a₃ * w₁ +
        2 * W.a₄ * t₁ * w₁ + 3 * W.a₆ * w₁ ^ 2
    let denom := (1 : K) - err_d
    have hn2 : ‖(2 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 2
    have hn3 : ‖(3 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 3
    have hw₁_lt1 : ‖w₁‖ < 1 := by
      rw [hw₁_eq]; exact pow_lt_one₀ (norm_nonneg t₁) ht₁_lt1 (by decide)
    have hw₁_le_t₁ : ‖w₁‖ ≤ ‖t₁‖ := by
      rw [hw₁_eq]
      calc ‖t₁‖ ^ 3 = ‖t₁‖ ^ 2 * ‖t₁‖ := by ring
        _ ≤ 1 * ‖t₁‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) ht₁_lt1.le) (norm_nonneg _)
        _ = ‖t₁‖ := one_mul _
    have herr_lt1 : ‖err_d‖ < 1 := by
      have h1 : ‖W.a₁ * t₁‖ ≤ ‖t₁‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) ha₁
      have h2 : ‖W.a₂ * t₁ ^ 2‖ ≤ ‖t₁‖ := by
        rw [norm_mul, norm_pow, sq]
        calc ‖W.a₂‖ * (‖t₁‖ * ‖t₁‖)
            ≤ 1 * (1 * ‖t₁‖) :=
              mul_le_of_le_of_le (norm_nonneg _) (by positivity) ha₂
                (mul_le_mul_of_nonneg_right ht₁_lt1.le (norm_nonneg _))
          _ = ‖t₁‖ := by ring
      have h3 : ‖2 * W.a₃ * w₁‖ ≤ ‖t₁‖ := by
        rw [norm_mul, norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hw₁_le_t₁
        simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) hn2 ha₃
      have h4 : ‖2 * W.a₄ * t₁ * w₁‖ ≤ ‖t₁‖ := by
        rw [norm_mul, norm_mul, norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hw₁_le_t₁
        have h2a4 : ‖(2 : K)‖ * ‖W.a₄‖ ≤ 1 := by
          simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) hn2 ha₄
        simpa using mul_le_of_le_of_le (by positivity) (norm_nonneg _) h2a4 ht₁_lt1.le
      have h5 : ‖3 * W.a₆ * w₁ ^ 2‖ ≤ ‖t₁‖ := by
        rw [norm_mul, norm_mul, norm_pow, sq]
        have h3a6 : ‖(3 : K)‖ * ‖W.a₆‖ ≤ 1 := by
          simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) hn3 ha₆
        have hw2 : ‖w₁‖ * ‖w₁‖ ≤ ‖w₁‖ := by
          simpa using mul_le_mul_of_nonneg_right hw₁_lt1.le (norm_nonneg _)
        exact ((mul_le_of_le_one_left (by positivity) h3a6).trans hw2).trans hw₁_le_t₁
      exact ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
          ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
            ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)) h4)) h5)).trans_lt
        ht₁_lt1
    have hdenom_norm : ‖denom‖ = 1 := ultra_one_sub_eq_one herr_lt1
    have hdenom_ne : denom ≠ 0 := fun h0 ↦ by simp [h0] at hdenom_norm
    let α := num_α / denom
    let β := w₁ - α * t₁
    have hnum_le : ‖num_α‖ ≤ δ ^ 2 := by
      have hw₁_δ2 : ‖w₁‖ ≤ δ ^ 2 := by
        rw [hw₁_eq]
        calc ‖t₁‖ ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (norm_nonneg _) ht₁_δ 3
          _ = δ * δ ^ 2 := by ring
          _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right hδ_lt1.le (sq_nonneg δ)
          _ = δ ^ 2 := one_mul _
      have ha : ‖3 * t₁ ^ 2‖ ≤ δ ^ 2 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (by positivity) hn3).trans
          (pow_le_pow_left₀ (norm_nonneg _) ht₁_δ 2)
      have hb : ‖W.a₁ * w₁‖ ≤ δ ^ 2 := by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha₁).trans hw₁_δ2
      have hc : ‖2 * W.a₂ * t₁ * w₁‖ ≤ δ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul]
        have h2a2t : ‖(2 : K)‖ * ‖W.a₂‖ * ‖t₁‖ ≤ 1 := by
          have h2a2 : ‖(2 : K)‖ * ‖W.a₂‖ ≤ 1 := by
            simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) hn2 ha₂
          simpa using mul_le_of_le_of_le (by positivity) (norm_nonneg _) h2a2 ht₁_lt1.le
        exact (mul_le_of_le_one_left (norm_nonneg _) h2a2t).trans hw₁_δ2
      have hd : ‖W.a₄ * w₁ ^ 2‖ ≤ δ ^ 2 := by
        rw [norm_mul, norm_pow, sq]
        have hw_sq : ‖w₁‖ * ‖w₁‖ ≤ δ ^ 2 := by
          simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) hw₁_lt1.le hw₁_δ2
        exact (mul_le_of_le_one_left (by positivity) ha₄).trans hw_sq
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
          ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)) hc)) hd)
    have hα_le : ‖α‖ ≤ δ ^ 2 := by
      dsimp [α]; rw [norm_div, hdenom_norm, div_one]; exact hnum_le
    have hβ_le : ‖β‖ ≤ δ ^ 3 := by
      dsimp [β]
      refine (ultra_sub_le w₁ (α * t₁)).trans (max_le ?_ ?_)
      · rw [hw₁_eq]; exact pow_le_pow_left₀ (norm_nonneg _) ht₁_δ 3
      · rw [norm_mul]
        calc ‖α‖ * ‖t₁‖ ≤ δ ^ 2 * δ :=
              mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) hα_le ht₁_δ
          _ = δ ^ 3 := by ring
    have hβ_denom : β * denom = w₁ ^ 2 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
      have hαd : α * denom = num_α := div_mul_cancel₀ num_α hdenom_ne
      calc β * denom = w₁ * denom - (α * denom) * t₁ := by dsimp [β]; ring
        _ = w₁ * denom - num_α * t₁ := by rw [hαd]
        _ = -2 * w₁ + W.a₁ * t₁ * w₁ + W.a₃ * w₁ ^ 2 := by
            dsimp [denom, err_d, num_α]
            linear_combination 3 * hw₁_rel
        _ = w₁ ^ 2 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
            rw [hx₁_tw, hy₁_tw]; field_simp [hw₁0]
    have hβ_ne : β ≠ 0 := by
      intro h0
      have : w₁ ^ 2 * (2 * y₁ + W.a₁ * x₁ + W.a₃) = 0 := by rw [← hβ_denom, h0, zero_mul]
      exact mul_ne_zero (pow_ne_zero 2 hw₁0) h2y this
    have hnum_xy : num_α = w₁ ^ 2 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) := by
      dsimp [num_α]; rw [hx₁_tw, hy₁_tw]; field_simp [hw₁0]; ring
    have hslope : W.toAffine.slope x₁ x₁ y₁ y₁ = α / β := by
      rw [W.toAffine.slope_of_Y_ne rfl hy_ne]
      have hy_diff : y₁ - W.toAffine.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
        dsimp [Affine.negY]; ring
      rw [hy_diff]
      dsimp [α]
      rw [div_div, mul_comm denom β, hβ_denom, hnum_xy,
        mul_div_mul_left _ _ (pow_ne_zero 2 hw₁0)]
    exact ⟨α, β, hα_le, hβ_le, hβ_ne, by dsimp [β]; ring, by dsimp [β]; ring, hslope⟩
  · have ht_ne : t₁ ≠ t₂ := by
      intro hteq
      have hw_diff := formalDisk_norm_w_sub_le hW h₁.1 h₂.1 hx₁ hx₂
      change ‖w₁ - w₂‖ ≤ δ ^ 2 * ‖t₁ - t₂‖ at hw_diff
      rw [hteq, sub_self, norm_zero, mul_zero] at hw_diff
      have hweq : w₁ = w₂ := sub_eq_zero.mp (norm_le_zero_iff.mp hw_diff)
      exact hx (by rw [hx₁_tw, hx₂_tw, hteq, hweq])
    let α := (w₁ - w₂) / (t₁ - t₂)
    let β := w₁ - α * t₁
    have hα_le : ‖α‖ ≤ δ ^ 2 := by
      dsimp [α]
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ht_ne))]
      exact formalDisk_norm_w_sub_le hW h₁.1 h₂.1 hx₁ hx₂
    have hβ_le : ‖β‖ ≤ δ ^ 3 := by
      dsimp [β]
      refine (ultra_sub_le w₁ (α * t₁)).trans (max_le ?_ ?_)
      · rw [hw₁_eq]; exact pow_le_pow_left₀ (norm_nonneg _) ht₁_δ 3
      · rw [norm_mul]
        calc ‖α‖ * ‖t₁‖ ≤ δ ^ 2 * δ :=
              mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) hα_le ht₁_δ
          _ = δ ^ 3 := by ring
    have hht : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr ht_ne
    have hβ_prod : (t₁ - t₂) * β = w₁ * w₂ * (x₁ - x₂) := by
      dsimp [β, α]
      rw [hx₁_tw, hx₂_tw]
      field_simp [hht, hw₁0, hw₂0]
      ring
    have hβ_ne : β ≠ 0 := by
      intro h0
      have : w₁ * w₂ * (x₁ - x₂) = 0 := by rw [← hβ_prod, h0, mul_zero]
      exact mul_ne_zero (mul_ne_zero hw₁0 hw₂0) (sub_ne_zero.mpr hx) this
    have hw₂_αβ : w₂ = α * t₂ + β := by
      dsimp [β, α]; field_simp [hht]; ring
    have hslope : W.toAffine.slope x₁ x₂ y₁ y₂ = α / β := by
      rw [W.toAffine.slope_of_X_ne hx]
      have hy_diff : y₁ - y₂ = (w₁ - w₂) / (w₁ * w₂) := by
        rw [hy₁_tw, hy₂_tw]; field_simp [hw₁0, hw₂0]; ring
      have hx_diff : x₁ - x₂ = (t₁ - t₂) * β / (w₁ * w₂) := by
        rw [hβ_prod, mul_div_cancel_left₀ _ (mul_ne_zero hw₁0 hw₂0)]
      rw [hy_diff, hx_diff, div_div_div_cancel_right₀ (mul_ne_zero hw₁0 hw₂0)]
      dsimp [α]
      rw [div_div]
    exact ⟨α, β, hα_le, hβ_le, hβ_ne, by dsimp [β]; ring, hw₂_αβ, hslope⟩

private lemma formalDisk_add_closed_and_approx {K : Type*} [NormedField K] [DecidableEq K]
    [IsUltrametricDist K]
    {W : WeierstrassCurve K} (hW : IsIntegralWeierstrass W)
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : 1 < ‖x₁‖) (hx₂ : 1 < ‖x₂‖) :
    (match Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ with
      | Point.zero => True
      | Point.some x₃ _ _ => 1 < ‖x₃‖) ∧
    ‖formalParam W (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) -
        (formalParam W (Point.some x₁ y₁ h₁) + formalParam W (Point.some x₂ y₂ h₂))‖ ≤
      max ‖formalParam W (Point.some x₁ y₁ h₁)‖ ‖formalParam W (Point.some x₂ y₂ h₂)‖ ^ 2 := by
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    refine ⟨trivial, ?_⟩
    have hP₁ : Point.some x₁ y₁ h₁ = -Point.some x₂ y₂ h₂ := by
      rw [Point.neg_some, Point.some.injEq]; exact ⟨hxy.1, hxy.2⟩
    rw [show formalParam W 0 = 0 from rfl, zero_sub, norm_neg, hP₁]
    exact (formalParam_neg_approx hW h₂ hx₂).trans
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2)
  · rw [Point.add_some hxy]
    obtain ⟨_, _, _, hw₁0, ht₁_lt1, _, hx₁_tw, hy₁_tw, _⟩ :=
      formalDisk_t_w_props hW h₁.1 hx₁
    obtain ⟨_, _, _, hw₂0, ht₂_lt1, _, hx₂_tw, _, _⟩ :=
      formalDisk_t_w_props hW h₂.1 hx₂
    obtain ⟨α, β, hα_le, hβ_le, hβ_ne, hw₁_αβ, hw₂_αβ, hslope⟩ :=
      formalDisk_chord_or_tangent_line hW h₁ h₂ hx₁ hx₂ hxy
    have ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := hW
    set s := W.toAffine.slope x₁ x₂ y₁ y₂
    set x₃ := W.toAffine.addX x₁ x₂ s
    set y₃' := W.toAffine.negAddY x₁ x₂ y₁ s
    set t₁ := -x₁ / y₁
    set w₁ := -1 / y₁
    set t₂ := -x₂ / y₂
    set w₂ := -1 / y₂
    set δ := max ‖t₁‖ ‖t₂‖
    have hδ_lt1 : δ < 1 := max_lt ht₁_lt1 ht₂_lt1
    have hδ_nn : 0 ≤ δ := le_max_of_le_left (norm_nonneg t₁)
    have hδ2_lt1 : δ ^ 2 < 1 := pow_lt_one₀ hδ_nn hδ_lt1 (by decide)
    have hδ3_le_δ2 : δ ^ 3 ≤ δ ^ 2 := by
      calc δ ^ 3 = δ * δ ^ 2 := by ring
        _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right hδ_lt1.le (sq_nonneg δ)
        _ = δ ^ 2 := one_mul _
    have hxw₁ : x₁ * w₁ = t₁ := by rw [hx₁_tw, div_mul_cancel₀ _ hw₁0]
    have hyw₁ : y₁ * w₁ = -1 := by rw [hy₁_tw, div_mul_cancel₀ _ hw₁0]
    have hxw₂ : x₂ * w₂ = t₂ := by rw [hx₂_tw, div_mul_cancel₀ _ hw₂0]
    have hy₁_line : β * y₁ = α * x₁ - 1 := by
      apply mul_right_cancel₀ hw₁0
      calc (β * y₁) * w₁ = β * (y₁ * w₁) := by ring
        _ = -β := by rw [hyw₁]; ring
        _ = α * t₁ - w₁ := by rw [hw₁_αβ]; ring
        _ = (α * x₁ - 1) * w₁ := by rw [← hxw₁]; ring
    have hy₃'_line : β * y₃' = α * x₃ - 1 := by
      have hy3_def : y₃' = s * (x₃ - x₁) + y₁ := rfl
      rw [hy3_def, show s = α / β from hslope]
      calc β * (α / β * (x₃ - x₁) + y₁)
          = (α / β * β) * (x₃ - x₁) + β * y₁ := by ring
        _ = α * (x₃ - x₁) + β * y₁ := by rw [div_mul_cancel₀ _ hβ_ne]
        _ = α * x₃ - 1 := by rw [hy₁_line]; ring
    have heq₃' : W.toAffine.Equation x₃ y₃' := W.toAffine.equation_negAdd h₁.1 h₂.1 hxy
    have hx₃ : 1 < ‖x₃‖ := by
      by_contra! hx₃_le
      have hy₃'_le : ‖y₃'‖ ≤ 1 := (integral_or_pole_of_equation hW heq₃').1 hx₃_le
      have h1 : (1 : K) = α * x₃ - β * y₃' := by rw [hy₃'_line]; ring
      have hn1 : ‖(1 : K)‖ ≤ δ ^ 2 := by
        rw [h1]
        refine (ultra_sub_le _ _).trans (max_le ?_ ?_)
        · rw [norm_mul]
          simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) hα_le hx₃_le
        · rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) hy₃'_le).trans (hβ_le.trans hδ3_le_δ2)
      rw [norm_one] at hn1
      linarith
    refine ⟨hx₃, ?_⟩
    obtain ⟨_, hy₃'0, _, hw₃'0, _, _, hx₃_tw, _, _⟩ :=
      formalDisk_t_w_props hW heq₃' hx₃
    set t₃' := -x₃ / y₃'
    set w₃' := -1 / y₃'
    have hxw₃' : x₃ * w₃' = t₃' := by rw [hx₃_tw, div_mul_cancel₀ _ hw₃'0]
    have hw₃'_αβ : w₃' = α * t₃' + β := by
      have hw3y : w₃' * y₃' = -1 := by dsimp [w₃']; exact div_mul_cancel₀ (-1) hy₃'0
      have ht3y : t₃' * y₃' = -x₃ := by dsimp [t₃']; exact div_mul_cancel₀ (-x₃) hy₃'0
      apply mul_right_cancel₀ hy₃'0
      calc w₃' * y₃' = -1 := hw3y
        _ = α * (-x₃) + β * y₃' := by rw [hy₃'_line]; ring
        _ = (α * t₃' + β) * y₃' := by rw [← ht3y]; ring
    have h1w : (1 - α * x₁) * w₁ = β := by
      calc (1 - α * x₁) * w₁ = w₁ - α * (x₁ * w₁) := by ring
        _ = w₁ - α * t₁ := by rw [hxw₁]
        _ = β := by rw [hw₁_αβ]; ring
    have h2w : (1 - α * x₂) * w₂ = β := by
      calc (1 - α * x₂) * w₂ = w₂ - α * (x₂ * w₂) := by ring
        _ = w₂ - α * t₂ := by rw [hxw₂]
        _ = β := by rw [hw₂_αβ]; ring
    have h3w : (1 - α * x₃) * w₃' = β := by
      calc (1 - α * x₃) * w₃' = w₃' - α * (x₃ * w₃') := by ring
        _ = w₃' - α * t₃' := by rw [hxw₃']
        _ = β := by rw [hw₃'_αβ]; ring
    have h1_ne : 1 - α * x₁ ≠ 0 := fun h0 ↦ hβ_ne (by rw [← h1w, h0, zero_mul])
    have h2_ne : 1 - α * x₂ ≠ 0 := fun h0 ↦ hβ_ne (by rw [← h2w, h0, zero_mul])
    have h3_ne : 1 - α * x₃ ≠ 0 := fun h0 ↦ hβ_ne (by rw [← h3w, h0, zero_mul])
    have ht₁_x : t₁ = β * x₁ / (1 - α * x₁) := by
      rw [eq_div_iff h1_ne]
      calc t₁ * (1 - α * x₁) = (x₁ * w₁) * (1 - α * x₁) := by rw [hxw₁]
        _ = ((1 - α * x₁) * w₁) * x₁ := by ring
        _ = β * x₁ := by rw [h1w]
    have ht₂_x : t₂ = β * x₂ / (1 - α * x₂) := by
      rw [eq_div_iff h2_ne]
      calc t₂ * (1 - α * x₂) = (x₂ * w₂) * (1 - α * x₂) := by rw [hxw₂]
        _ = ((1 - α * x₂) * w₂) * x₂ := by ring
        _ = β * x₂ := by rw [h2w]
    have ht₃'_x : t₃' = β * x₃ / (1 - α * x₃) := by
      rw [eq_div_iff h3_ne]
      calc t₃' * (1 - α * x₃) = (x₃ * w₃') * (1 - α * x₃) := by rw [hxw₃']
        _ = ((1 - α * x₃) * w₃') * x₃ := by ring
        _ = β * x₃ := by rw [h3w]
    have hcubic : Cubic.toPoly
        ⟨1, -s ^ 2 - W.a₁ * s + W.a₂,
          2 * x₁ * s ^ 2 + (W.a₁ * x₁ - 2 * y₁ - W.a₃) * s + (-W.a₁ * y₁ + W.a₄),
          -x₁ ^ 2 * s ^ 2 + (2 * x₁ * y₁ + W.a₃ * x₁) * s - (y₁ ^ 2 + W.a₃ * y₁ - W.a₆)⟩ =
        Cubic.toPoly ⟨1, -(x₁ + x₂ + x₃), x₁ * x₂ + x₁ * x₃ + x₂ * x₃, -(x₁ * x₂ * x₃)⟩ := by
      have hp := W.toAffine.addPolynomial_slope h₁.1 h₂.1 hxy
      rw [W.toAffine.addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq] at hp
      exact hp
    have hcub_inj := (Cubic.toPoly_injective _ _).mp hcubic
    have he₁ : x₁ + x₂ + x₃ = s ^ 2 + W.a₁ * s - W.a₂ := by
      have h := congrArg Cubic.b hcub_inj; dsimp at h
      exact neg_inj.mp (by rw [← h]; ring)
    have he₂ : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ =
        2 * x₁ * s ^ 2 + (W.a₁ * x₁ - 2 * y₁ - W.a₃) * s + (-W.a₁ * y₁ + W.a₄) := by
      have h := congrArg Cubic.c hcub_inj; dsimp at h; exact h.symm
    have he₃ : x₁ * x₂ * x₃ =
        x₁ ^ 2 * s ^ 2 - (2 * x₁ * y₁ + W.a₃ * x₁) * s + (y₁ ^ 2 + W.a₃ * y₁ - W.a₆) := by
      have h := congrArg Cubic.d hcub_inj; dsimp at h
      exact neg_inj.mp (by rw [← h]; ring)
    have hy₁_div : y₁ = (α * x₁ - 1) / β := by
      rw [eq_div_iff hβ_ne, mul_comm]; exact hy₁_line
    have hprod_denom : (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃) =
        1 + W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3 := by
      calc (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃)
          = 1 - α * (x₁ + x₂ + x₃) + α ^ 2 * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) -
              α ^ 3 * (x₁ * x₂ * x₃) := by ring
        _ = 1 + W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3 := by
            rw [he₁, he₂, he₃, show s = α / β from hslope, hy₁_div]
            field_simp [hβ_ne]
            ring
    have hnum_sym : β * ((x₁ + x₂ + x₃) - 2 * α * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) +
          3 * α ^ 2 * (x₁ * x₂ * x₃)) =
        -(W.a₁ * α + W.a₂ * β + W.a₃ * α ^ 2 + 2 * W.a₄ * α * β + 3 * W.a₆ * α ^ 2 * β) := by
      rw [he₁, he₂, he₃, show s = α / β from hslope, hy₁_div]
      field_simp [hβ_ne]
      ring
    have htsum_eq : (t₁ + t₂ + t₃') * (1 + W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3) =
        -(W.a₁ * α + W.a₂ * β + W.a₃ * α ^ 2 + 2 * W.a₄ * α * β + 3 * W.a₆ * α ^ 2 * β) := by
      rw [← hprod_denom, ← hnum_sym, ht₁_x, ht₂_x, ht₃'_x]
      have hc1 : (β * x₁ / (1 - α * x₁)) * ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃)) =
          β * x₁ * (1 - α * x₂) * (1 - α * x₃) := by
        calc (β * x₁ / (1 - α * x₁)) * ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃))
            = (β * x₁ / (1 - α * x₁) * (1 - α * x₁)) * (1 - α * x₂) * (1 - α * x₃) := by ring
          _ = β * x₁ * (1 - α * x₂) * (1 - α * x₃) := by rw [div_mul_cancel₀ _ h1_ne]
      have hc2 : (β * x₂ / (1 - α * x₂)) * ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃)) =
          β * x₂ * (1 - α * x₁) * (1 - α * x₃) := by
        calc (β * x₂ / (1 - α * x₂)) * ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃))
            = (β * x₂ / (1 - α * x₂) * (1 - α * x₂)) * (1 - α * x₁) * (1 - α * x₃) := by ring
          _ = β * x₂ * (1 - α * x₁) * (1 - α * x₃) := by rw [div_mul_cancel₀ _ h2_ne]
      have hc3 : (β * x₃ / (1 - α * x₃)) * ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃)) =
          β * x₃ * (1 - α * x₁) * (1 - α * x₂) := by
        calc (β * x₃ / (1 - α * x₃)) * ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃))
            = (β * x₃ / (1 - α * x₃) * (1 - α * x₃)) * (1 - α * x₁) * (1 - α * x₂) := by ring
          _ = β * x₃ * (1 - α * x₁) * (1 - α * x₂) := by rw [div_mul_cancel₀ _ h3_ne]
      rw [add_mul, add_mul, hc1, hc2, hc3]
      ring
    have hα_le1 : ‖α‖ ≤ 1 := hα_le.trans hδ2_lt1.le
    have hd_unit : ‖(1 : K) + (W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3)‖ = 1 := by
      apply ultra_one_add_eq_one
      have h1 : ‖W.a₂ * α‖ ≤ δ ^ 2 := by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha₂).trans hα_le
      have h2 : ‖W.a₄ * α ^ 2‖ ≤ δ ^ 2 := by
        rw [norm_mul, norm_pow, sq]
        exact (mul_le_of_le_one_left (by positivity) ha₄).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hα_le1).trans hα_le)
      have h3 : ‖W.a₆ * α ^ 3‖ ≤ δ ^ 2 := by
        rw [norm_mul, norm_pow]
        have hα3 : ‖α‖ ^ 3 ≤ δ ^ 2 := by
          calc ‖α‖ ^ 3 = ‖α‖ ^ 2 * ‖α‖ := by ring
            _ ≤ 1 * δ ^ 2 :=
                mul_le_of_le_of_le (by positivity) (norm_nonneg _)
                  (pow_le_one₀ (norm_nonneg _) hα_le1) hα_le
            _ = δ ^ 2 := one_mul _
        exact (mul_le_of_le_one_left (by positivity) ha₆).trans hα3
      exact ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)).trans_lt hδ2_lt1
    have htsum_norm : ‖t₁ + t₂ + t₃'‖ ≤ δ ^ 2 := by
      have hn := congrArg norm htsum_eq
      rw [norm_mul, show 1 + W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3 =
        1 + (W.a₂ * α + W.a₄ * α ^ 2 + W.a₆ * α ^ 3) by ring, hd_unit, mul_one, norm_neg] at hn
      rw [hn]
      have hn2 : ‖(2 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 2
      have hn3 : ‖(3 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 3
      have h1 : ‖W.a₁ * α‖ ≤ δ ^ 2 := by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha₁).trans hα_le
      have h2 : ‖W.a₂ * β‖ ≤ δ ^ 2 := by
        rw [norm_mul]; exact ((mul_le_of_le_one_left (norm_nonneg _) ha₂).trans hβ_le).trans hδ3_le_δ2
      have h3 : ‖W.a₃ * α ^ 2‖ ≤ δ ^ 2 := by
        rw [norm_mul, norm_pow, sq]
        exact (mul_le_of_le_one_left (by positivity) ha₃).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hα_le1).trans hα_le)
      have h4 : ‖2 * W.a₄ * α * β‖ ≤ δ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul]
        have h2a4α : ‖(2 : K)‖ * ‖W.a₄‖ * ‖α‖ ≤ 1 := by
          have h2a4 : ‖(2 : K)‖ * ‖W.a₄‖ ≤ 1 := by
            simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) hn2 ha₄
          simpa using mul_le_of_le_of_le (by positivity) (norm_nonneg _) h2a4 hα_le1
        exact (mul_le_of_le_one_left (norm_nonneg _) h2a4α).trans (hβ_le.trans hδ3_le_δ2)
      have h5 : ‖3 * W.a₆ * α ^ 2 * β‖ ≤ δ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow]
        have h3a6α2 : ‖(3 : K)‖ * ‖W.a₆‖ * ‖α‖ ^ 2 ≤ 1 := by
          have h3a6 : ‖(3 : K)‖ * ‖W.a₆‖ ≤ 1 := by
            simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) hn3 ha₆
          simpa using mul_le_of_le_of_le (by positivity) (by positivity) h3a6
            (pow_le_one₀ (norm_nonneg _) hα_le1)
        exact (mul_le_of_le_one_left (norm_nonneg _) h3a6α2).trans (hβ_le.trans hδ3_le_δ2)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
          ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
            ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)) h4)) h5)
    have ht₃'_le_δ : ‖t₃'‖ ≤ δ := by
      have heq_t3 : t₃' = (t₁ + t₂ + t₃') - (t₁ + t₂) := by ring
      rw [heq_t3]
      refine (ultra_sub_le _ _).trans (max_le ?_ ?_)
      · refine htsum_norm.trans ?_
        calc δ ^ 2 = δ * δ := sq δ
          _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hδ_lt1.le hδ_nn
          _ = δ := one_mul _
      · exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (le_max_left _ _) (le_max_right _ _))
    have hns₃' : W.toAffine.Nonsingular x₃ y₃' := W.toAffine.nonsingular_negAdd h₁ h₂ hxy
    have hneg_t3 : ‖formalParam W (-Point.some x₃ y₃' hns₃') + t₃'‖ ≤ δ ^ 2 := by
      have h1 := formalParam_neg_approx hW hns₃' hx₃
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) ht₃'_le_δ 2)
    have hsum_pt : Point.some x₃ (W.toAffine.addY x₁ x₂ y₁ s)
        (W.toAffine.nonsingular_add h₁ h₂ hxy) = -Point.some x₃ y₃' hns₃' := rfl
    rw [hsum_pt]
    change ‖formalParam W (-Point.some x₃ y₃' hns₃') - (t₁ + t₂)‖ ≤ δ ^ 2
    have hsplit : formalParam W (-Point.some x₃ y₃' hns₃') - (t₁ + t₂) =
        (formalParam W (-Point.some x₃ y₃' hns₃') + t₃') - (t₁ + t₂ + t₃') := by ring
    rw [hsplit]
    exact (ultra_sub_le _ _).trans (max_le hneg_t3 htsum_norm)

/-- The formal-disk subgroup `W₁(K) = {0} ∪ {(x, y) ∈ W(K) | 1 < ‖x‖}` of an integral Weierstrass
curve over an ultrametric normed field. -/
def formalDiskSubgroup {K : Type*} [NormedField K] [DecidableEq K] [IsUltrametricDist K]
    (W : WeierstrassCurve K) (hW : IsIntegralWeierstrass W) : AddSubgroup W.toAffine.Point where
  carrier := {P | match P with | Point.zero => True | Point.some x _ _ => 1 < ‖x‖}
  zero_mem' := trivial
  add_mem' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) hx₁ hx₂
    · exact trivial
    · exact hx₂
    · rw [show Point.zero = (0 : W.toAffine.Point) from rfl, add_zero]
      exact hx₁
    · exact (formalDisk_add_closed_and_approx hW h₁ h₂ hx₁ hx₂).1
  neg_mem' := by
    rintro (_ | ⟨x, y, h⟩) hx
    · exact trivial
    · rw [Point.neg_some]; exact hx

/-- Basic norm bound and injectivity at `0` of `formalParam W` on `formalDiskSubgroup W hW`. -/
theorem norm_formalParam_lt_one_and_eq_zero_iff {K : Type*} [NormedField K] [DecidableEq K]
    [IsUltrametricDist K]
    {W : WeierstrassCurve K} (hW : IsIntegralWeierstrass W) {P : W.toAffine.Point}
    (hP : P ∈ formalDiskSubgroup W hW) :
    ‖formalParam W P‖ < 1 ∧ (formalParam W P = 0 ↔ P = 0) := by
  cases P with
  | zero => simp [formalParam, Point.zero_def]
  | some x y hns =>
    obtain ⟨_, _, ht0, _, ht_lt1, _, _, _, _⟩ := formalDisk_t_w_props hW hns.1 hP
    exact ⟨ht_lt1, ⟨fun h0 ↦ (ht0 h0).elim, fun h0 ↦ (Point.some_ne_zero hns h0).elim⟩⟩

/-- Formal-group addition approximation `‖t(P + Q) - (t(P) + t(Q))‖ ≤ max(‖t(P)‖, ‖t(Q)‖)²`. -/
theorem formalParam_add_approx {K : Type*} [NormedField K] [DecidableEq K] [IsUltrametricDist K]
    {W : WeierstrassCurve K} (hW : IsIntegralWeierstrass W) {P Q : W.toAffine.Point}
    (hP : P ∈ formalDiskSubgroup W hW) (hQ : Q ∈ formalDiskSubgroup W hW) :
    ‖formalParam W (P + Q) - (formalParam W P + formalParam W Q)‖ ≤
      max ‖formalParam W P‖ ‖formalParam W Q‖ ^ 2 := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change ‖formalParam W ((0 : W.toAffine.Point) + 0) - (0 + 0)‖ ≤ _
    rw [zero_add, zero_add, show formalParam W 0 = 0 from rfl, sub_self, norm_zero]
    positivity
  · change ‖formalParam W ((0 : W.toAffine.Point) + Point.some x₂ y₂ h₂) -
        (0 + formalParam W (Point.some x₂ y₂ h₂))‖ ≤ _
    rw [zero_add, zero_add, sub_self, norm_zero]
    positivity
  · change ‖formalParam W (Point.some x₁ y₁ h₁ + (0 : W.toAffine.Point)) -
        (formalParam W (Point.some x₁ y₁ h₁) + 0)‖ ≤ _
    rw [add_zero, add_zero, sub_self, norm_zero]
    positivity
  · exact (formalDisk_add_closed_and_approx hW h₁ h₂ hP hQ).2

/-- Formal-group scalar multiplication approximation `‖t(m • P) - m t(P)‖ ≤ ‖t(P)‖²` for every
`m : ℕ` and `P ∈ formalDiskSubgroup W hW`. -/
theorem formalParam_nsmul_approx {K : Type*} [NormedField K] [DecidableEq K] [IsUltrametricDist K]
    {W : WeierstrassCurve K} (hW : IsIntegralWeierstrass W) {P : W.toAffine.Point}
    (hP : P ∈ formalDiskSubgroup W hW) (m : ℕ) :
    ‖formalParam W (m • P) - (m : K) * formalParam W P‖ ≤ ‖formalParam W P‖ ^ 2 ∧
      ‖formalParam W (m • P)‖ ≤ ‖formalParam W P‖ := by
  have ht_lt1 : ‖formalParam W P‖ < 1 := (norm_formalParam_lt_one_and_eq_zero_iff hW hP).1
  induction m with
  | zero =>
    rw [zero_nsmul, Nat.cast_zero, zero_mul, sub_zero, show formalParam W 0 = 0 from rfl, norm_zero]
    exact ⟨sq_nonneg _, norm_nonneg _⟩
  | succ m ih =>
    have hmP : m • P ∈ formalDiskSubgroup W hW := (formalDiskSubgroup W hW).nsmul_mem hP m
    have hadd := formalParam_add_approx hW hmP hP
    rw [max_eq_right ih.2] at hadd
    have h1 : ‖formalParam W ((m + 1) • P) - ((m + 1 : ℕ) : K) * formalParam W P‖ ≤
        ‖formalParam W P‖ ^ 2 := by
      rw [add_nsmul, one_nsmul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hsplit : formalParam W (m • P + P) - ((m : K) * formalParam W P + formalParam W P) =
          (formalParam W (m • P + P) - (formalParam W (m • P) + formalParam W P)) +
          (formalParam W (m • P) - (m : K) * formalParam W P) := by ring
      rw [hsplit]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hadd ih.1)
    refine ⟨h1, ?_⟩
    have h2 : formalParam W ((m + 1) • P) =
        (formalParam W ((m + 1) • P) - ((m + 1 : ℕ) : K) * formalParam W P) +
          ((m + 1 : ℕ) : K) * formalParam W P := by ring
    rw [h2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans ?_) ?_)
    · calc ‖formalParam W P‖ ^ 2 = ‖formalParam W P‖ * ‖formalParam W P‖ := sq _
        _ ≤ 1 * ‖formalParam W P‖ := mul_le_mul_of_nonneg_right ht_lt1.le (norm_nonneg _)
        _ = ‖formalParam W P‖ := one_mul _
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one K (m + 1))

/-- Prime-to-characteristic torsion inside `formalDiskSubgroup W hW` is trivial: if `‖(m : K)‖ = 1`
and `m • P = 0` for `P ∈ formalDiskSubgroup W hW`, then `P = 0`. -/
theorem formalDiskSubgroup_torsion_trivial {K : Type*} [NormedField K] [DecidableEq K]
    [IsUltrametricDist K]
    {W : WeierstrassCurve K} (hW : IsIntegralWeierstrass W) {m : ℕ} (hm : ‖(m : K)‖ = 1)
    {P : W.toAffine.Point} (hP : P ∈ formalDiskSubgroup W hW) (htors : m • P = 0) :
    P = 0 := by
  by_contra hne
  obtain ⟨ht_lt1, ht_zero_iff⟩ := norm_formalParam_lt_one_and_eq_zero_iff hW hP
  have ht_pos : 0 < ‖formalParam W P‖ :=
    norm_pos_iff.mpr (fun h0 ↦ hne (ht_zero_iff.mp h0))
  have happrox := (formalParam_nsmul_approx hW hP m).1
  rw [htors, show formalParam W 0 = 0 from rfl, zero_sub, norm_neg, norm_mul, hm, one_mul] at happrox
  have hlt : ‖formalParam W P‖ ^ 2 < ‖formalParam W P‖ := by
    calc ‖formalParam W P‖ ^ 2 = ‖formalParam W P‖ * ‖formalParam W P‖ := sq _
      _ < 1 * ‖formalParam W P‖ := mul_lt_mul_of_pos_right ht_lt1 ht_pos
      _ = ‖formalParam W P‖ := one_mul _
  linarith

/-- Good-reduction formal-disk kernel characterization: on an integral Weierstrass curve with
`‖W.Δ‖ = 1`, two integral points congruent modulo the maximal ideal differ by an element of
`formalDiskSubgroup W hW`. -/
theorem sub_mem_formalDiskSubgroup_of_good_reduction
    {K : Type*} [NormedField K] [DecidableEq K] [IsUltrametricDist K]
    {W : WeierstrassCurve K} (hW : IsIntegralWeierstrass W) (hΔ : ‖W.Δ‖ = 1)
    {x₁ y₁ x₂ y₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx₁ : ‖x₁‖ ≤ 1) (hx₂ : ‖x₂‖ ≤ 1) (hdx : ‖x₁ - x₂‖ < 1) (hdy : ‖y₁ - y₂‖ < 1) :
    Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂ ∈ formalDiskSubgroup W hW := by
  have hy₁ : ‖y₁‖ ≤ 1 := (integral_or_pole_of_equation hW h₁.1).1 hx₁
  have hy₂ : ‖y₂‖ ≤ 1 := (integral_or_pole_of_equation hW h₂.1).1 hx₂
  have ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := hW
  rw [sub_eq_add_neg, Point.neg_some]
  set y₂' := W.toAffine.negY x₂ y₂
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂'
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    exact (formalDiskSubgroup W hW).zero_mem
  · rw [Point.add_some hxy]
    change 1 < ‖W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂')‖
    set s := W.toAffine.slope x₁ x₂ y₁ y₂'
    suffices hs : 1 < ‖s‖ by
      dsimp [Affine.addX]
      have hs0 : 0 < ‖s‖ := zero_lt_one.trans hs
      have hs_lt_s2 : ‖s‖ < ‖s‖ ^ 2 := by
        calc ‖s‖ = 1 * ‖s‖ := (one_mul _).symm
          _ < ‖s‖ * ‖s‖ := mul_lt_mul_of_pos_right hs hs0
          _ = ‖s‖ ^ 2 := (sq _).symm
      have hrest_lt : ‖W.a₁ * s - W.a₂ - x₁ - x₂‖ < ‖s ^ 2‖ := by
        have h1 : ‖W.a₁ * s‖ ≤ ‖s‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_left hs0.le ha₁
        have hle : ‖W.a₁ * s - W.a₂ - x₁ - x₂‖ ≤ ‖s‖ :=
          (ultra_sub_le _ _).trans (max_le
            ((ultra_sub_le _ _).trans (max_le
              ((ultra_sub_le _ _).trans (max_le h1 (ha₂.trans hs.le)))
              (hx₁.trans hs.le)))
            (hx₂.trans hs.le))
        rw [norm_pow]; exact hle.trans_lt hs_lt_s2
      have hsplit : s ^ 2 + W.a₁ * s - W.a₂ - x₁ - x₂ =
          s ^ 2 + (W.a₁ * s - W.a₂ - x₁ - x₂) := by ring
      rw [hsplit, ultra_add_eq_of_lt hrest_lt, norm_pow]
      exact hs.trans hs_lt_s2
    by_contra! hs_le
    let W_int : WeierstrassCurve (integers K) :=
      { a₁ := ⟨W.a₁, ha₁⟩, a₂ := ⟨W.a₂, ha₂⟩, a₃ := ⟨W.a₃, ha₃⟩,
        a₄ := ⟨W.a₄, ha₄⟩, a₆ := ⟨W.a₆, ha₆⟩ }
    let W_res : WeierstrassCurve (res K) := W_int.map (IsLocalRing.residue (integers K))
    have hW_int_Δ : (W_int.Δ : K) = W.Δ := by
      simp only [W_int, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      rfl
    have hΔ_unit : IsUnit W_int.Δ :=
      isUnit_iff_norm.mpr (by change ‖(W_int.Δ : K)‖ = 1; rwa [hW_int_Δ])
    have hW_res_Δ : W_res.Δ ≠ 0 := by
      have hmapΔ : W_res.Δ = IsLocalRing.residue (integers K) W_int.Δ := by
        dsimp [W_res]; exact WeierstrassCurve.map_Δ W_int (IsLocalRing.residue (integers K))
      rw [hmapΔ]
      exact (hΔ_unit.map (IsLocalRing.residue (integers K))).ne_zero
    let x1_res : res K := IsLocalRing.residue (integers K) ⟨x₁, hx₁⟩
    let y1_res : res K := IsLocalRing.residue (integers K) ⟨y₁, hy₁⟩
    have heq_int : W_int.toAffine.Equation ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ := by
      rw [Affine.equation_iff]
      ext
      exact (W.toAffine.equation_iff x₁ y₁).mp h₁.1
    have heq_res : W_res.toAffine.Equation x1_res y1_res :=
      heq_int.map (IsLocalRing.residue (integers K))
    have hns_res : W_res.toAffine.Nonsingular x1_res y1_res :=
      (W_res.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hW_res_Δ).mp heq_res
    have hWY_lt : ‖2 * y₁ + W.a₁ * x₁ + W.a₃‖ < 1 ∧
        ‖W.a₁ * y₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄)‖ < 1 := by
      by_cases hx : x₁ = x₂
      · subst hx
        have hy_ne' : y₁ ≠ W.toAffine.negY x₁ y₂' := fun h ↦ hxy ⟨rfl, h⟩
        have hy_neg2 : W.toAffine.Nonsingular x₁ y₂' := (W.toAffine.nonsingular_neg x₁ y₂).mpr h₂
        have hy_eq' : y₁ = y₂' := W.toAffine.Y_eq_of_Y_ne h₁.1 hy_neg2.1 rfl hy_ne'
        have h2y_eq : 2 * y₁ + W.a₁ * x₁ + W.a₃ = y₁ - y₂ := by
          have : y₁ = -y₂ - W.a₁ * x₁ - W.a₃ := hy_eq'
          linear_combination this
        have hWY : ‖2 * y₁ + W.a₁ * x₁ + W.a₃‖ < 1 := by rwa [h2y_eq]
        have hy_ne_self : y₁ ≠ W.toAffine.negY x₁ y₁ := by
          intro hself
          apply hy_ne'
          rwa [← hy_eq']
        have hs_eq : s = (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) /
            (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
          dsimp [s]
          have h2 : y₁ - W.toAffine.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
            dsimp [Affine.negY]; ring
          have hx_s : W.toAffine.slope x₁ x₁ y₁ y₂' = W.toAffine.slope x₁ x₁ y₁ y₁ := by
            rw [hy_eq']
          rw [hx_s, W.toAffine.slope_of_Y_ne rfl hy_ne_self, h2]
        have hdenom_ne : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
          rw [h2y_eq]; refine sub_ne_zero.mpr fun hy12 ↦ hy_ne' ?_
          rw [hy12]; exact (W.toAffine.negY_negY x₁ y₂).symm
        have hWX_prod : -(W.a₁ * y₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄)) =
            s * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
          rw [hs_eq, div_mul_cancel₀ _ hdenom_ne]; ring
        have hWX : ‖W.a₁ * y₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄)‖ < 1 := by
          rw [← norm_neg, hWX_prod, norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hs_le).trans_lt hWY
        exact ⟨hWY, hWX⟩
      · have hs_eq : s = (y₁ - y₂') / (x₁ - x₂) := W.toAffine.slope_of_X_ne hx
        have hy_diff_prod : y₁ - y₂' = s * (x₁ - x₂) := by
          rw [hs_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
        have hy_diff_lt : ‖y₁ - y₂'‖ < 1 := by
          rw [hy_diff_prod, norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hs_le).trans_lt hdx
        have hWY : ‖2 * y₁ + W.a₁ * x₁ + W.a₃‖ < 1 := by
          have hsplit : 2 * y₁ + W.a₁ * x₁ + W.a₃ =
              (y₁ - y₂') + (y₁ - y₂) + W.a₁ * (x₁ - x₂) := by
            dsimp [y₂', Affine.negY]; ring
          rw [hsplit]
          have ha1_dx : ‖W.a₁ * (x₁ - x₂)‖ < 1 := by
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) ha₁).trans_lt hdx
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
            ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hy_diff_lt hdy)) ha1_dx)
        have hsec : (y₁ - y₂) * s =
            x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁ := by
          have heq1 := (W.toAffine.equation_iff x₁ y₁).mp h₁.1
          have heq2 := (W.toAffine.equation_iff x₂ y₂).mp h₂.1
          have hdiff : ((y₁ - y₂) * (y₁ - y₂')) =
              (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) * (x₁ - x₂) := by
            dsimp [y₂', Affine.negY]
            linear_combination heq1 - heq2
          rw [hs_eq, mul_div_assoc']
          exact (div_eq_iff (sub_ne_zero.mpr hx)).mpr hdiff
        have hsec_lt : ‖x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁‖ < 1 := by
          rw [← hsec, norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) hs_le).trans_lt hdy
        have hWX : ‖W.a₁ * y₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄)‖ < 1 := by
          have hsplit : -(W.a₁ * y₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄)) =
              (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) +
                (x₁ - x₂) * (2 * x₁ + x₂ + W.a₂) := by ring
          rw [← norm_neg, hsplit]
          have hn2 : ‖(2 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 2
          have hfac_le : ‖2 * x₁ + x₂ + W.a₂‖ ≤ 1 := by
            have h2x : ‖2 * x₁‖ ≤ 1 := by
              rw [norm_mul]; simpa using mul_le_of_le_of_le (norm_nonneg _) (norm_nonneg _) hn2 hx₁
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
              ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2x hx₂)) ha₂)
          have hrem_lt : ‖(x₁ - x₂) * (2 * x₁ + x₂ + W.a₂)‖ < 1 := by
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) hfac_le).trans_lt hdx
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hsec_lt hrem_lt)
        exact ⟨hWY, hWX⟩
    have hWY_int : 2 * y₁ + W.a₁ * x₁ + W.a₃ ∈ integers K := hWY_lt.1.le
    have hWX_int : W.a₁ * y₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄) ∈ integers K := hWY_lt.2.le
    have hWY_res0 : W_res.a₁ * x1_res + W_res.a₃ + 2 * y1_res = 0 := by
      have h0 : IsLocalRing.residue (integers K) ⟨2 * y₁ + W.a₁ * x₁ + W.a₃, hWY_int⟩ = 0 :=
        residue_eq_zero_iff_norm.mpr hWY_lt.1
      have heq_el : (⟨2 * y₁ + W.a₁ * x₁ + W.a₃, hWY_int⟩ : integers K) =
          2 * (⟨y₁, hy₁⟩ : integers K) + W_int.a₁ * ⟨x₁, hx₁⟩ + W_int.a₃ := by
        have hcoe : ∀ z : integers K, (z : K) = (integers K).subtype z := fun _ ↦ rfl
        apply Subtype.ext
        rw [hcoe, hcoe]
        simp only [map_add, map_mul, map_ofNat]
        rfl
      rw [heq_el] at h0
      simp only [map_add, map_mul, map_ofNat] at h0
      change IsLocalRing.residue (integers K) W_int.a₁ *
          IsLocalRing.residue (integers K) ⟨x₁, hx₁⟩ +
        IsLocalRing.residue (integers K) W_int.a₃ +
        2 * IsLocalRing.residue (integers K) ⟨y₁, hy₁⟩ = 0
      linear_combination h0
    have hWX_res0 : W_res.a₁ * y1_res - (3 * x1_res ^ 2 + 2 * W_res.a₂ * x1_res + W_res.a₄) = 0 := by
      have h0 : IsLocalRing.residue (integers K)
          ⟨W.a₁ * y₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄), hWX_int⟩ = 0 :=
        residue_eq_zero_iff_norm.mpr hWY_lt.2
      have heq_el : (⟨W.a₁ * y₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄), hWX_int⟩ : integers K) =
          W_int.a₁ * (⟨y₁, hy₁⟩ : integers K) -
            (3 * (⟨x₁, hx₁⟩ : integers K) ^ 2 + 2 * W_int.a₂ * ⟨x₁, hx₁⟩ + W_int.a₄) := by
        have hcoe : ∀ z : integers K, (z : K) = (integers K).subtype z := fun _ ↦ rfl
        apply Subtype.ext
        rw [hcoe, hcoe]
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
        rfl
      rw [heq_el] at h0
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at h0
      change IsLocalRing.residue (integers K) W_int.a₁ *
          IsLocalRing.residue (integers K) ⟨y₁, hy₁⟩ -
        (3 * IsLocalRing.residue (integers K) ⟨x₁, hx₁⟩ ^ 2 +
          2 * IsLocalRing.residue (integers K) W_int.a₂ *
            IsLocalRing.residue (integers K) ⟨x₁, hx₁⟩ +
          IsLocalRing.residue (integers K) W_int.a₄) = 0
      exact h0
    rcases (W_res.toAffine.nonsingular_iff' x1_res y1_res).mp hns_res with ⟨_, hWX_ne | hWY_ne⟩
    · exact hWX_ne hWX_res0
    · exact hWY_ne (by linear_combination hWY_res0)

/-- Group homomorphism on affine points induced by a field homomorphism `f : F →+* K`. -/
def ringHomPointMap {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) :
    W.toAffine.Point →+ (W.map f).toAffine.Point where
  toFun P := match P with
    | 0 => 0
    | Point.some x y h =>
        Point.some (f x) (f y) ((W.toAffine.map_nonsingular f.injective x y).mpr h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
    · rw [Point.add_of_Y_eq hxy.1 hxy.2,
        Point.add_of_Y_eq (congrArg f hxy.1) (by rw [hxy.2, W.toAffine.map_negY])]
    · have hxy' : ¬(f x₁ = f x₂ ∧ f y₁ = (W.map f).toAffine.negY (f x₂) (f y₂)) := by
        rintro ⟨hx', hy'⟩
        rw [W.toAffine.map_negY] at hy'
        exact hxy ⟨f.injective hx', f.injective hy'⟩
      simp only [Point.add_some hxy, Point.add_some hxy',
        W.toAffine.map_addX, W.toAffine.map_addY, W.toAffine.map_slope]

/-- Injectivity of `ringHomPointMap W f`. -/
theorem ringHomPointMap_injective {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) :
    Function.Injective (ringHomPointMap W f) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · exact (Point.some_ne_zero _ h.symm).elim
  · exact (Point.some_ne_zero _ h).elim
  · rw [ringHomPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Point.some.injEq] at h
    rw [Point.some.injEq]
    exact ⟨f.injective h.1, f.injective h.2⟩

private lemma padicInt_isUnit_of_toZModEllLvl_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    {x : ℤ_[ℓ]} (hx : toZModEllLvl ℓ 0 x ≠ 0) : IsUnit x := by
  by_contra hnu
  apply hx
  unfold toZModEllLvl
  rw [RingHom.comp_apply]
  have hmem1 : x ∈ RingHom.ker (PadicInt.toZModPow 1 : ℤ_[ℓ] →+* ZMod (ℓ ^ 1)) := by
    rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact hnu
  rw [RingHom.mem_ker] at hmem1
  simp [hmem1]

private lemma norm_intCast_qpbar_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] {z : ℤ}
    (hz : ¬ (p : ℤ) ∣ z) : ‖(z : Qpbar p)‖ = 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmod : toZModEllLvl p 0 (z : ℤ_[p]) ≠ 0 := by
    unfold toZModEllLvl
    rw [RingHom.comp_apply, map_intCast, map_intCast]
    exact fun h0 ↦ hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h0)
  have hu : IsUnit (z : ℤ_[p]) := padicInt_isUnit_of_toZModEllLvl_ne_zero hmod
  have hu_int : IsUnit (equivZp p (z : ℤ_[p])) := hu.map (equivZp p)
  have hnorm_qp : ‖((z : ℤ_[p]) : ℚ_[p])‖ = 1 := by
    simpa [coe_equivZp] using isUnit_iff_norm.mp hu_int
  have hcast : (z : Qpbar p) = algebraMap ℚ_[p] (Qpbar p) ((z : ℤ_[p]) : ℚ_[p]) := by simp
  rw [hcast, norm_algebraMap', hnorm_qp]

/-- **Néron–Ogg–Shafarevich Local Inertia Triviality on Coprime Torsion via Potential Good Model**:
If `C_good • W_good = shortWeierstrassCurve (A : qbar) (B : qbar)` where `W_good.map ι` has
integral `p`-adic coefficients and unit discriminant `‖(W_good.map ι).Δ‖ = 1` (`ι : qbar →+* Qpbar p`),
then every `g ∈ inertia p` whose restriction `σ = resQ ι g` fixes the coefficients of `W_good` and
`C_good` acts trivially on `E(qbar)[m]` for every `m : ℕ` with `¬ p ∣ m`. -/
theorem good_model_inertia_fixes_coprime_torsion
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    {A B : ℤ} {W_good : WeierstrassCurve qbar} {C_good : VariableChange qbar}
    (hC : C_good • W_good = shortWeierstrassCurve (A : qbar) (B : qbar))
    (hW_int : IsIntegralWeierstrass (W_good.map ι))
    (hW_Δ : ‖(W_good.map ι).Δ‖ = 1)
    {g : GQp p} (hg : g ∈ inertia p)
    (hfixW : resQ ι g W_good.a₁ = W_good.a₁ ∧ resQ ι g W_good.a₂ = W_good.a₂ ∧
      resQ ι g W_good.a₃ = W_good.a₃ ∧ resQ ι g W_good.a₄ = W_good.a₄ ∧
      resQ ι g W_good.a₆ = W_good.a₆)
    (hfixC : resQ ι g (C_good.u : qbar) = (C_good.u : qbar) ∧
      resQ ι g C_good.r = C_good.r ∧ resQ ι g C_good.s = C_good.s ∧
      resQ ι g C_good.t = C_good.t)
    {m : ℕ} (hm : ¬ p ∣ m)
    {P : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point}
    (hPtors : m • P = 0) :
    Point.map (resQ ι g).toAlgHom P = P := by
  set σ := resQ ι g
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have heq_E : Affine.baseChange E.toAffine qbar =
      (shortWeierstrassCurve (A : qbar) (B : qbar)).toAffine := by
    ext <;> simp [E, shortWeierstrassCurve]
  let e_chg : W_good.toAffine.Point ≃+ (Affine.baseChange E.toAffine qbar).Point :=
    (variableChangePointEquiv C_good W_good).symm.trans
      ((affineCurveEqPointEquiv hC).trans (affineCurveEqPointEquiv heq_E.symm))
  have hW_map_σ : W_good.map σ.toRingHom = W_good := by
    cases W_good
    dsimp [WeierstrassCurve.map] at hfixW ⊢
    rw [hfixW.1, hfixW.2.1, hfixW.2.2.1, hfixW.2.2.2.1, hfixW.2.2.2.2]
  let σ_W : W_good.toAffine.Point →+ W_good.toAffine.Point :=
    (affineCurveEqPointEquiv hW_map_σ).toAddMonoidHom.comp (ringHomPointMap W_good σ.toRingHom)
  have he_comm : ∀ Q : W_good.toAffine.Point,
      Point.map σ.toAlgHom (e_chg Q) = e_chg (σ_W Q) := by
    intro Q
    cases Q with
    | zero =>
      change Point.map σ.toAlgHom (e_chg 0) = e_chg (σ_W 0)
      rw [map_zero, map_zero, map_zero, map_zero]
    | some x y hns =>
      dsimp only [e_chg, σ_W, AddEquiv.trans_apply, AddMonoidHom.comp_apply,
        AddEquiv.coe_toAddMonoidHom, ringHomPointMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        affineCurveEqPointEquiv, variableChangePointEquiv, AddEquiv.symm_mk,
        AddEquiv.coe_mk, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, variableChangePointFun]
      change Point.map σ.toAlgHom (Point.some _ _ _) = Point.some _ _ _
      rw [Point.map_some, Point.some.injEq]
      change σ (variableChangeXInv C_good x) = variableChangeXInv C_good (σ x) ∧
        σ (variableChangeYInv C_good x y) = variableChangeYInv C_good (σ x) (σ y)
      simp only [variableChangeXInv, variableChangeYInv,
        map_sub, map_mul, map_pow, map_inv₀,
        hfixC.1, hfixC.2.1, hfixC.2.2.1, hfixC.2.2.2]
      exact ⟨trivial, trivial⟩
  set Q₀ := e_chg.symm P
  have hQ₀_tors : m • Q₀ = 0 := by
    apply e_chg.injective; rw [map_nsmul, e_chg.apply_symm_apply, hPtors, map_zero]
  suffices hfixQ : σ_W Q₀ = Q₀ by
    have hP_eq : P = e_chg Q₀ := (e_chg.apply_symm_apply P).symm
    rw [hP_eq, he_comm, hfixQ]
  have hm_unit : ‖(m : Qpbar p)‖ = 1 := by
    simpa only [Int.cast_natCast] using
      norm_intCast_qpbar_eq_one_of_not_dvd (p := p) (z := (m : ℤ))
        (fun hdvd ↦ hm (Int.natCast_dvd_natCast.mp hdvd))
  cases hQ₀ : Q₀ with
  | zero => exact map_zero σ_W
  | some x y hns =>
    rw [hQ₀] at hQ₀_tors
    let φ_p : W_good.toAffine.Point →+ (W_good.map ι).toAffine.Point := ringHomPointMap W_good ι
    let R₁ : (W_good.map ι).toAffine.Point := φ_p (Point.some x y hns)
    let R₂ : (W_good.map ι).toAffine.Point := φ_p (σ_W (Point.some x y hns))
    have hR₁_tors : m • R₁ = 0 := by
      dsimp [R₁]; rw [← map_nsmul φ_p, hQ₀_tors, map_zero]
    have hR₂_tors : m • R₂ = 0 := by
      dsimp [R₂]; rw [← map_nsmul φ_p, ← map_nsmul σ_W, hQ₀_tors, map_zero, map_zero]
    have hx_le1 : ‖ι x‖ ≤ 1 := by
      by_contra! hx_gt1
      have hmem : R₁ ∈ formalDiskSubgroup (W_good.map ι) hW_int := hx_gt1
      have hR10 := formalDiskSubgroup_torsion_trivial hW_int hm_unit hmem hR₁_tors
      exact Point.some_ne_zero _ hR10
    have hy_le1 : ‖ι y‖ ≤ 1 :=
      (integral_or_pole_of_equation hW_int
        ((W_good.toAffine.map_nonsingular ι.injective x y).mpr hns).1).1 hx_le1
    have hσx_le1 : ‖ι (σ x)‖ ≤ 1 := by rw [resQ_apply, norm_gqp_apply]; exact hx_le1
    have hdx : ‖ι (σ x) - ι x‖ < 1 := by
      rw [resQ_apply]; exact mem_inertia_iff_norm.mp hg (ι x) hx_le1
    have hdy : ‖ι (σ y) - ι y‖ < 1 := by
      rw [resQ_apply]; exact mem_inertia_iff_norm.mp hg (ι y) hy_le1
    have hns_σ : W_good.toAffine.Nonsingular (σ x) (σ y) := by
      have hm_ns := (W_good.toAffine.map_nonsingular σ.toRingHom.injective x y).mpr hns
      have heq_aff : (W_good.map σ.toRingHom).toAffine = W_good.toAffine :=
        congrArg WeierstrassCurve.toAffine hW_map_σ
      exact heq_aff ▸ hm_ns
    have hσW_eq : σ_W (Point.some x y hns) = Point.some (σ x) (σ y) hns_σ := rfl
    have hR₂_eq : R₂ = Point.some (ι (σ x)) (ι (σ y))
        ((W_good.toAffine.map_nonsingular ι.injective (σ x) (σ y)).mpr hns_σ) := by
      dsimp [R₂, φ_p]; rw [hσW_eq]; rfl
    have hsub_mem : R₂ - R₁ ∈ formalDiskSubgroup (W_good.map ι) hW_int := by
      rw [hR₂_eq]
      exact sub_mem_formalDiskSubgroup_of_good_reduction hW_int hW_Δ _ _ hσx_le1 hx_le1 hdx hdy
    have hsub_tors : m • (R₂ - R₁) = 0 := by rw [nsmul_sub, hR₂_tors, hR₁_tors, sub_self]
    have hsub0 : R₂ - R₁ = 0 :=
      formalDiskSubgroup_torsion_trivial hW_int hm_unit hsub_mem hsub_tors
    exact ringHomPointMap_injective W_good ι (sub_eq_zero.mp hsub0)

/-- At every odd prime `ℓ ≠ 2`, local inertia `inertia ℓ` maps into `GK K_gauss` under `resQ ι`. -/
theorem resQ_inertia_mem_GK_gauss {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (ι : qbar →+* Qpbar ℓ) {g : GQp ℓ} (hg : g ∈ inertia ℓ) :
    resQ ι g ∈ GK K_gauss := by
  let I_qb : qbar := inclQbar K_gauss ⟨I, I_mem_K_gauss⟩
  have hI_coe : (I_qb : ℂ) = I := rfl
  have hI4 : (ι I_qb) ^ 4 = 1 := by
    rw [← map_pow]
    suffices h4 : I_qb ^ 4 = 1 by rw [h4, map_one]
    apply Subtype.ext
    change (I_qb : ℂ) ^ 4 = 1
    rw [hI_coe]
    calc I ^ 4 = (I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  have hnot_dvd4 : ¬ ℓ ∣ 4 := by
    intro hdvd
    have hℓp : ℓ.Prime := Fact.out
    have hdvd2 : ℓ ∣ 2 := hℓp.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 by simpa using hdvd)
    exact hℓ2 ((Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hℓp.ne_one)
  have hunram : ι I_qb ∈ unram ℓ := root_mem_unram hnot_dvd4 hI4
  have hfixI : resQ ι g I_qb = I_qb :=
    ι.injective ((resQ_apply ι g I_qb).trans ((mem_unram ℓ).mp hunram g hg))
  refine (mem_GK K_gauss).mpr fun x hx ↦ ?_
  obtain ⟨a, b, hab⟩ := (mem_K_gauss_iff (x : ℂ)).mp hx
  have hx_eq : x = (a : qbar) + (b : qbar) * I_qb := Subtype.ext hab
  rw [hx_eq, map_add, map_mul, map_ratCast, map_ratCast, hfixI]

/-- Ordinary-reduction predicate at `(ℓ, ι)` for `shortWeierstrassCurve (A : ℚ) (B : ℚ)`:
existence of a nonzero `ℓ`-torsion point whose `x`-coordinate is `ℓ`-adically integral (`‖ι x‖ ≤ 1`),
i.e., outside `formalDiskSubgroup`. -/
def HasNonFormalEllTorsion (A B : ℤ) (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) : Prop :=
  ∃ P : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point,
    ℓ • P = 0 ∧ P ≠ 0 ∧ ∀ x y h, P = Point.some x y h → ‖ι x‖ ≤ 1

private def mat2Adj {R : Type*} [CommRing R] (C : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then C 1 1 else -C 0 1)
    else (if j = 0 then -C 1 0 else C 0 0)

private lemma mat2_mul_smul_adj {R : Type*} [CommRing R] (C : Matrix (Fin 2) (Fin 2) R)
    (d_inv : R) (hd : d_inv * C.det = 1) :
    C * (d_inv • mat2Adj C) = 1 := by
  rw [Matrix.mul_smul]
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    simp only [mat2Adj, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, smul_eq_mul, ite_true, ite_false,
      (by decide : (1 : Fin 2) ≠ 0)]
  · rw [Matrix.one_apply_eq]; linear_combination hd
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · rw [Matrix.one_apply_eq]; linear_combination hd

private lemma mat2_smul_adj_mul {R : Type*} [CommRing R] (C : Matrix (Fin 2) (Fin 2) R)
    (d_inv : R) (hd : d_inv * C.det = 1) :
    (d_inv • mat2Adj C) * C = 1 := by
  rw [Matrix.smul_mul]
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    simp only [mat2Adj, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, smul_eq_mul, ite_true, ite_false,
      (by decide : (1 : Fin 2) ≠ 0)]
  · rw [Matrix.one_apply_eq]; linear_combination hd
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · rw [Matrix.one_apply_eq]; linear_combination hd

private lemma mat2Adj_unip_conj {R : Type*} [CommRing R] (b : R) (M : Matrix (Fin 2) (Fin 2) R)
    (h10 : M 1 0 = 0) (h11 : M 1 1 = 1) :
    mat2Adj !![1, -b; 0, 1] * M * !![1, -b; 0, 1] =
      !![M 0 0, M 0 1 + b * (1 - M 0 0); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    simp only [mat2Adj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ite_true, ite_false, (by decide : (1 : Fin 2) ≠ 0),
      h10, h11] <;> ring

private lemma zmod_castHom_toZModEllLvl (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [NeZero ℓ] (n : ℕ) (x : ℤ_[ℓ]) :
    ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n)) (toZModEllLvl ℓ (n + 1) x) =
      toZModEllLvl ℓ n x := by
  let p_ℓ : Nat.Primes := ⟨ℓ, hℓ.out⟩
  let y : ZHat := Function.update (0 : ZHat) p_ℓ x
  have hproj : ZHat.proj p_ℓ y = x :=
    @Function.update_self Nat.Primes (fun p ↦ ℤ_[p.1]) _ p_ℓ x (0 : ZHat)
  have hy1 : toZModEllLvl ℓ (n + 1) x = ZHat.mod (ellLvl ℓ (n + 1)) y := by
    have h1 := DFunLike.congr_fun (toZModEllLvl_comp_proj ℓ (n + 1)) y
    change toZModEllLvl ℓ (n + 1) (ZHat.proj p_ℓ y) = _ at h1
    rwa [hproj] at h1
  have hy0 : toZModEllLvl ℓ n x = ZHat.mod (ellLvl ℓ n) y := by
    have h0 := DFunLike.congr_fun (toZModEllLvl_comp_proj ℓ n) y
    change toZModEllLvl ℓ n (ZHat.proj p_ℓ y) = _ at h0
    rwa [hproj] at h0
  rw [hy1, hy0, ZMod.castHom_apply]
  exact ZHat.cast_mod (ellLvl_dvd_succ ℓ n) y

private def mat2UnitsEquiv {R : Type*} [CommRing R] (C : Matrix (Fin 2) (Fin 2) R)
    (u : Rˣ) (hu : (u : R) = C.det) :
    (Fin 2 → R) ≃+ (Fin 2 → R) :=
  let C_inv : Matrix (Fin 2) (Fin 2) R := ((u⁻¹ : Rˣ) : R) • mat2Adj C
  have hd : ((u⁻¹ : Rˣ) : R) * C.det = 1 := by rw [← hu]; exact Units.inv_mul u
  have hmul_right : C * C_inv = 1 := mat2_mul_smul_adj C _ hd
  have hmul_left : C_inv * C = 1 := mat2_smul_adj_mul C _ hd
  { toFun := fun v ↦ C.mulVec v
    invFun := fun w ↦ C_inv.mulVec w
    left_inv := fun v ↦ by dsimp; rw [Matrix.mulVec_mulVec, hmul_left, Matrix.one_mulVec]
    right_inv := fun w ↦ by dsimp; rw [Matrix.mulVec_mulVec, hmul_right, Matrix.one_mulVec]
    map_add' := fun v₁ v₂ ↦ Matrix.mulVec_add C v₁ v₂ }

private lemma padicConjugateTower
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hstep : ∀ (n : ℕ) (b : Fin 2),
      ℓ • (Ψ (n + 1) (Pi.single b 1)).1 = (Ψ n (Pi.single b 1)).1)
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ n) σ).val)
    (C : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) (u : ℤ_[ℓ]ˣ) (hu : (u : ℤ_[ℓ]) = C.det) :
    let C_inv : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] := ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • mat2Adj C
    ∃ (Ψ' : ∀ n : ℕ,
        (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
          torsionAddSubgroup
            (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
            (ellLvl ℓ n))
      (hcompat' : ∀ (σ : GQ) (n : ℕ),
        (galoisTorsionRep (Ψ' (n + 1)) σ).val.map
          (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
        (galoisTorsionRep (Ψ' n) σ).val),
      (∀ (n : ℕ) (b : Fin 2),
        ℓ • (Ψ' (n + 1) (Pi.single b 1)).1 = (Ψ' n (Pi.single b 1)).1) ∧
      (∀ (n : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ n)),
        Ψ' n v = Ψ n ((C.map (toZModEllLvl ℓ n)).mulVec v)) ∧
      (∀ σ : GQ,
        padicTorsionMat Ψ' hcompat' σ = C_inv * padicTorsionMat Ψ hcompat σ * C) := by
  dsimp only
  set C_inv : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] := ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • mat2Adj C
  have hd_C : ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * C.det = 1 := by rw [← hu]; exact Units.inv_mul u
  have hC_Cinv : C * C_inv = 1 := mat2_mul_smul_adj C _ hd_C
  let C_n (n : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ n)) := C.map (toZModEllLvl ℓ n)
  let u_n (n : ℕ) : (ZMod (ellLvl ℓ n))ˣ := Units.map (toZModEllLvl ℓ n).toMonoidHom u
  have hu_n : ∀ n : ℕ, (u_n n : ZMod (ellLvl ℓ n)) = (C_n n).det := by
    intro n
    change toZModEllLvl ℓ n (u : ℤ_[ℓ]) = (C_n n).det
    simp only [C_n, hu, Matrix.det_fin_two, map_sub, map_mul, Matrix.map_apply]
  let e_n (n : ℕ) : (Fin 2 → ZMod (ellLvl ℓ n)) ≃+ (Fin 2 → ZMod (ellLvl ℓ n)) :=
    mat2UnitsEquiv (C_n n) (u_n n) (hu_n n)
  let Ψ' (n : ℕ) := (e_n n).trans (Ψ n)
  have hΨ'_apply : ∀ (n : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ n)),
      Ψ' n v = Ψ n ((C_n n).mulVec v) := fun _ _ ↦ rfl
  have hlin : ∀ (n : ℕ) (w : Fin 2 → ZMod (ellLvl ℓ n)),
      (Ψ n w).1 = (w 0).val • (Ψ n (Pi.single 0 1)).1 + (w 1).val • (Ψ n (Pi.single 1 1)).1 := by
    intro n w
    have hw : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 := by
      ext j; fin_cases j <;> simp
    conv_lhs => rw [hw]
    rw [map_add, AddSubgroup.coe_add,
      show w 0 • (Pi.single (0 : Fin 2) (1 : ZMod (ellLvl ℓ n))) =
        (w 0).val • Pi.single 0 1 by ext j; simp [nsmul_eq_mul],
      show w 1 • (Pi.single (1 : Fin 2) (1 : ZMod (ellLvl ℓ n))) =
        (w 1).val • Pi.single 1 1 by ext j; simp [nsmul_eq_mul],
      map_nsmul, map_nsmul, AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul]
  have hnat_smul : ∀ (n : ℕ) (m : ℕ) (b : Fin 2),
      m • (Ψ n (Pi.single (M := fun _ : Fin 2 ↦ ZMod (ellLvl ℓ n)) b 1)).1 =
        (Ψ n (Pi.single (M := fun _ : Fin 2 ↦ ZMod (ellLvl ℓ n)) b (m : ZMod (ellLvl ℓ n)))).1 := by
    intro n m b
    induction m with
    | zero =>
      rw [zero_nsmul, Nat.cast_zero, Pi.single_zero, map_zero, AddSubgroup.coe_zero]
    | succ m ih =>
      have hsingle : Pi.single (M := fun _ : Fin 2 ↦ ZMod (ellLvl ℓ n)) b
            ((m + 1 : ℕ) : ZMod (ellLvl ℓ n)) =
          Pi.single b (m : ZMod (ellLvl ℓ n)) + Pi.single b (1 : ZMod (ellLvl ℓ n)) := by
        rw [Nat.cast_add, Nat.cast_one, Pi.single_add]
      rw [add_nsmul, one_nsmul, ih, hsingle, map_add, AddSubgroup.coe_add]
  have hstep' : ∀ (n : ℕ) (b : Fin 2),
      ℓ • (Ψ' (n + 1) (Pi.single b 1)).1 = (Ψ' n (Pi.single b 1)).1 := by
    intro n b
    rw [hΨ'_apply, hΨ'_apply]
    set w_hi := (C_n (n + 1)).mulVec (Pi.single b 1)
    set w_lo := (C_n n).mulVec (Pi.single b 1)
    rw [hlin (n + 1) w_hi, nsmul_add,
      smul_comm ℓ (w_hi 0).val, smul_comm ℓ (w_hi 1).val,
      hstep n 0, hstep n 1, hnat_smul n (w_hi 0).val 0, hnat_smul n (w_hi 1).val 1]
    have hcast_w : ∀ j : Fin 2, ((w_hi j).val : ZMod (ellLvl ℓ n)) = w_lo j := by
      intro j
      have h1 : ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n)) (w_hi j) = w_lo j := by
        dsimp [w_hi, w_lo, C_n]
        rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
        change ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))
          (toZModEllLvl ℓ (n + 1) (C j b)) = toZModEllLvl ℓ n (C j b)
        exact zmod_castHom_toZModEllLvl ℓ n (C j b)
      rw [← h1, ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [hcast_w 0, hcast_w 1, ← AddSubgroup.coe_add, ← map_add]
    refine congrArg (fun u ↦ (Ψ n u).1) ?_
    ext j; fin_cases j <;> simp
  have hrep_n : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ' n) σ).val =
        (C_inv.map (toZModEllLvl ℓ n)) * (galoisTorsionRep (Ψ n) σ).val * C_n n := by
    intro σ n
    ext a b
    set rhs_col := ((C_inv.map (toZModEllLvl ℓ n)) *
      (galoisTorsionRep (Ψ n) σ).val * C_n n).mulVec (Pi.single b 1)
    have hmv : (galoisTorsionRep (Ψ' n) σ).val.mulVec (Pi.single b 1) = rhs_col := by
      apply (galoisTorsionRep_mulVec_iff (Ψ' n) σ (Pi.single b 1) rhs_col).mpr
      rw [hΨ'_apply, hΨ'_apply]
      set v₀ := (C_n n).mulVec (Pi.single b 1)
      set v₁ := (galoisTorsionRep (Ψ n) σ).val.mulVec v₀
      have hv₁ : Point.map σ.toAlgHom (Ψ n v₀).1 = (Ψ n v₁).1 :=
        (galoisTorsionRep_mulVec_iff (Ψ n) σ v₀ v₁).mp rfl
      rw [hv₁]
      refine congrArg (fun u ↦ (Ψ n u).1) ?_
      dsimp [rhs_col, v₁, v₀]
      have hCC : C_n n * C_inv.map (toZModEllLvl ℓ n) = 1 := by
        dsimp [C_n]
        have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] ↦ M.map (toZModEllLvl ℓ n)) hC_Cinv
        ext i j
        have hij := congrFun (congrFun hm i) j
        fin_cases i <;> fin_cases j <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hij ⊢
        · rw [Matrix.one_apply_eq]
          simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] using hij
        · rw [Matrix.one_apply_ne (by decide)]
          simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] using hij
        · rw [Matrix.one_apply_ne (by decide)]
          simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] using hij
        · rw [Matrix.one_apply_eq]
          simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] using hij
      calc (galoisTorsionRep (Ψ n) σ).val.mulVec ((C_n n).mulVec (Pi.single b 1))
          = (1 * ((galoisTorsionRep (Ψ n) σ).val * C_n n)).mulVec (Pi.single b 1) := by
            rw [Matrix.one_mul, Matrix.mulVec_mulVec]
        _ = ((C_n n * C_inv.map (toZModEllLvl ℓ n)) *
              ((galoisTorsionRep (Ψ n) σ).val * C_n n)).mulVec (Pi.single b 1) := by
            rw [hCC]
        _ = (C_n n).mulVec (((C_inv.map (toZModEllLvl ℓ n) *
              (galoisTorsionRep (Ψ n) σ).val * C_n n)).mulVec (Pi.single b 1)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    simpa [rhs_col, Matrix.mulVec_single_one] using congrFun hmv a
  have hcompat' : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ' (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ' n) σ).val := by
    intro σ n
    let φ := ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))
    rw [hrep_n σ (n + 1), hrep_n σ n]
    have hmap_mul : ∀ (M N : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ (n + 1)))),
        (M * N).map φ = M.map φ * N.map φ := by
      intro M N; ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmap_mul, hmap_mul, hcompat σ n]
    have hmap_C : (C_n (n + 1)).map φ = C_n n := by
      ext i j; exact zmod_castHom_toZModEllLvl ℓ n (C i j)
    have hmap_Cinv : (C_inv.map (toZModEllLvl ℓ (n + 1))).map φ =
        C_inv.map (toZModEllLvl ℓ n) := by
      ext i j; exact zmod_castHom_toZModEllLvl ℓ n (C_inv i j)
    rw [hmap_C, hmap_Cinv]
  refine ⟨Ψ', hcompat', hstep', hΨ'_apply, fun σ ↦ ?_⟩
  refine Matrix.ext fun i j ↦ padicInt_ext_of_toZModEllLvl (ℓ := ℓ) fun n ↦ ?_
  rw [toZModEllLvl_padicTorsionMat Ψ' hcompat' σ n, hrep_n σ n]
  dsimp only [C_n]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, map_add, map_mul,
    toZModEllLvl_padicTorsionMat Ψ hcompat σ n]

/-- **Ordinary `ℓ`-Adic Torsion Tower and Local Inertia Action**:
At any good ordinary prime `ℓ ≥ 5` (`¬ (ℓ : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2`,
`HasNonFormalEllTorsion A B ℓ ι`), there exists a compatible `ℓ^{n+1}`-torsion basis tower `Ψ_ord`
such that:
1. every diagonal matrix `!![u.val, 0; 0, 1]` (`u : (ZMod ℓ)ˣ`) lies in the mod-`ℓ` image of
   `GK K_gauss`; and
2. every `g ∈ inertia ℓ` acts on the full `ℓ`-adic Tate module by an upper-triangular matrix
   `!![(cyc ℓ g).val, b; 0, 1]` (`b : ℤ_[ℓ]`). -/
theorem ordinary_adic_tower_and_diag
    (A B : ℤ) [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓ5 : 5 ≤ ℓ)
    (hgood : ¬ (ℓ : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2)
    (ι : qbar →+* Qpbar ℓ) (hord : HasNonFormalEllTorsion A B ℓ ι) :
    ∃ (Ψ_ord : ∀ n : ℕ,
        (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
          torsionAddSubgroup
            (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
            (ellLvl ℓ n))
      (hcompat : ∀ (σ : GQ) (n : ℕ),
        (galoisTorsionRep (Ψ_ord (n + 1)) σ).val.map
          (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
        (galoisTorsionRep (Ψ_ord n) σ).val),
      (∀ (n : ℕ) (b : Fin 2),
        ℓ • (Ψ_ord (n + 1) (Pi.single b 1)).1 = (Ψ_ord n (Pi.single b 1)).1) ∧
      (∀ u : (ZMod ℓ)ˣ, ∃ σ ∈ GK K_gauss,
        (galoisTorsionRep (Ψ_ord 0) σ).val = !![u.val, 0; 0, 1]) ∧
      (∀ g ∈ inertia ℓ, ∃ b : ℤ_[ℓ],
        padicTorsionMat Ψ_ord hcompat (resQ ι g) = !![(cyc ℓ g).val, b; 0, 1]) := by
  have hℓp : ℓ.Prime := Fact.out
  have hℓ2 : ℓ ≠ 2 := by omega
  obtain ⟨⟨Ψ_ref, hstep_ref, hcompat_ref⟩, hdet_all⟩ :=
    exists_compatible_torsion_tower_and_det_ellLvl A B ℓ
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let E_qb := shortWeierstrassCurve (A : qbar) (B : qbar)
  have heq_E : Affine.baseChange E.toAffine qbar = E_qb.toAffine := by
    ext <;> simp [E, E_qb, shortWeierstrassCurve]
  let E_p : WeierstrassCurve (Qpbar ℓ) := E_qb.map ι
  have hEp_int : IsIntegralWeierstrass E_p := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change ‖ι 0‖ ≤ 1; simp
    · change ‖ι 0‖ ≤ 1; simp
    · change ‖ι 0‖ ≤ 1; simp
    · change ‖ι (A : qbar)‖ ≤ 1; rw [map_intCast]; exact IsUltrametricDist.norm_intCast_le_one _ A
    · change ‖ι (B : qbar)‖ ≤ 1; rw [map_intCast]; exact IsUltrametricDist.norm_intCast_le_one _ B
  have hEp_Δ : ‖E_p.Δ‖ = 1 := by
    have hΔ_eq : E_p.Δ = ((-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : Qpbar ℓ) := by
      dsimp [E_p, E_qb, shortWeierstrassCurve]
      simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_intCast,
        WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      push_cast; ring
    rw [hΔ_eq]
    refine norm_intCast_qpbar_eq_one_of_not_dvd fun hdvd ↦ ?_
    have hℓ_int_p : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓp
    rcases hℓ_int_p.dvd_or_dvd hdvd with h16 | hdisc
    · have h16_nat : ℓ ∣ 16 := Int.natCast_dvd_natCast.mp (dvd_neg.mp h16)
      have h2_nat : ℓ ∣ 2 := hℓp.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 4 by simpa using h16_nat)
      have : ℓ ≤ 2 := Nat.le_of_dvd two_pos h2_nat
      omega
    · exact hgood hdisc
  let ι_E : (Affine.baseChange E.toAffine qbar).Point →+ (E_qb.map ι).toAffine.Point :=
    (ringHomPointMap E_qb ι).comp (affineCurveEqPointEquiv heq_E).toAddMonoidHom
  have hι_E_some : ∀ (x y : qbar) (hns : (Affine.baseChange E.toAffine qbar).Nonsingular x y),
      ι_E (Point.some x y hns) =
        Point.some (ι x) (ι y)
          ((E_qb.toAffine.map_nonsingular ι.injective x y).mpr (heq_E ▸ hns)) :=
    fun _ _ _ ↦ rfl
  let K_sub (n : ℕ) : AddSubgroup (Fin 2 → ZMod (ellLvl ℓ n)) :=
    (formalDiskSubgroup (E_qb.map ι) hEp_int).comap
      (ι_E.comp ((torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n)).subtype.comp
        (Ψ_ref n).toAddMonoidHom))
  have hmem_Ksub : ∀ (n : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ n)),
      v ∈ K_sub n ↔ ι_E (Ψ_ref n v).1 ∈ formalDiskSubgroup (E_qb.map ι) hEp_int :=
    fun _ _ ↦ Iff.rfl
  have hinertia_sub : ∀ (n : ℕ) (g : GQp ℓ), g ∈ inertia ℓ →
      ∀ v : Fin 2 → ZMod (ellLvl ℓ n),
        (galoisTorsionRep (Ψ_ref n) (resQ ι g)).val.mulVec v - v ∈ K_sub n := by
    intro n g hg v
    rw [hmem_Ksub, map_sub, AddSubgroup.coe_sub, map_sub]
    set P := (Ψ_ref n v).1
    have hact : (Ψ_ref n ((galoisTorsionRep (Ψ_ref n) (resQ ι g)).val.mulVec v)).1 =
        Point.map (resQ ι g).toAlgHom P :=
      ((galoisTorsionRep_mulVec_iff (Ψ_ref n) (resQ ι g) v _).mp rfl).symm
    rw [hact]
    cases P with
    | zero =>
      change ι_E (Point.map (resQ ι g).toAlgHom 0) - ι_E 0 ∈ _
      rw [map_zero, map_zero, sub_zero]
      exact (formalDiskSubgroup (E_qb.map ι) hEp_int).zero_mem
    | some x y hns =>
      by_cases hx : 1 < ‖ι x‖
      · have h1 : ι_E (Point.some x y hns) ∈ formalDiskSubgroup (E_qb.map ι) hEp_int := by
          rw [hι_E_some]; exact hx
        have h2 : ι_E (Point.map (resQ ι g).toAlgHom (Point.some x y hns)) ∈
            formalDiskSubgroup (E_qb.map ι) hEp_int := by
          rw [Point.map_some, hι_E_some]
          change 1 < ‖ι (resQ ι g x)‖
          rw [resQ_apply, norm_gqp_apply]
          exact hx
        exact (formalDiskSubgroup (E_qb.map ι) hEp_int).sub_mem h2 h1
      · push Not at hx
        have hns_qb : E_qb.toAffine.Nonsingular x y := heq_E ▸ hns
        have hns_p : (E_qb.map ι).toAffine.Nonsingular (ι x) (ι y) :=
          (E_qb.toAffine.map_nonsingular ι.injective x y).mpr hns_qb
        have hy : ‖ι y‖ ≤ 1 := (integral_or_pole_of_equation hEp_int hns_p.1).1 hx
        have hgx : ‖ι (resQ ι g x)‖ ≤ 1 := by rw [resQ_apply, norm_gqp_apply]; exact hx
        have hdx : ‖ι (resQ ι g x) - ι x‖ < 1 := by
          rw [resQ_apply]; exact mem_inertia_iff_norm.mp hg (ι x) hx
        have hdy : ‖ι (resQ ι g y) - ι y‖ < 1 := by
          rw [resQ_apply]; exact mem_inertia_iff_norm.mp hg (ι y) hy
        rw [Point.map_some, hι_E_some, hι_E_some]
        exact sub_mem_formalDiskSubgroup_of_good_reduction hEp_int hEp_Δ _ _ hgx hx hdx hdy
  have h2_zmod_ne0 : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
    have : ℓ ≤ 2 := Nat.le_of_dvd two_pos hdvd
    omega
  have h2_zmod_ne1 : (2 : ZMod ℓ) ≠ 1 := by
    intro h1
    have h0 : (1 : ZMod ℓ) = 0 := by linear_combination h1
    exact one_ne_zero h0
  have htoZ2 : toZModEllLvl ℓ 0 (2 : ℤ_[ℓ]) = (2 : ZMod (ellLvl ℓ 0)) := by
    unfold toZModEllLvl; rw [RingHom.comp_apply, map_ofNat, map_ofNat]
  have h2_unit_zp : IsUnit (2 : ℤ_[ℓ]) :=
    padicInt_isUnit_of_toZModEllLvl_ne_zero (ℓ := ℓ) (by rw [htoZ2]; exact h2_zmod_ne0)
  obtain ⟨g₂, hg₂_in, hg₂_cyc⟩ := cyc_inertia_surjective ℓ h2_unit_zp.unit
  let τ₂ : GQ := resQ ι g₂
  have hτ₂_GK : τ₂ ∈ GK K_gauss := resQ_inertia_mem_GK_gauss hℓ2 ι hg₂_in
  let M₂ : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] := padicTorsionMat Ψ_ref hcompat_ref τ₂
  have hM₂_det0 : (galoisTorsionRep (Ψ_ref 0) τ₂).val.det = 2 := by
    rw [hdet_all 0 (Ψ_ref 0) τ₂]
    have hc : toZModEllLvl ℓ 0 (cycQ ℓ τ₂).val = (modCyc (ellLvl ℓ 0) τ₂).val := by
      unfold toZModEllLvl
      simp only [RingHom.comp_apply, cycQ_toZModPow, ZMod.castHom_apply]
      exact cast_modCyc (dvd_of_eq (ellLvl_eq_pow ℓ 0)) τ₂
    rw [← hc]
    dsimp [τ₂]
    rw [cycQ_resQ, hg₂_cyc]
    exact htoZ2
  have hex_b₁ : ∃ b₁ : Fin 2,
      (galoisTorsionRep (Ψ_ref 0) τ₂).val.mulVec (Pi.single b₁ 1) - Pi.single b₁ 1 ≠ 0 := by
    by_contra! hall0
    have hR_eq1 : (galoisTorsionRep (Ψ_ref 0) τ₂).val = 1 := by
      ext i j
      have hj := congrFun (sub_eq_zero.mp (hall0 j)) i
      fin_cases i <;> fin_cases j <;> simpa [Matrix.mulVec_single_one] using hj
    rw [hR_eq1, Matrix.det_one] at hM₂_det0
    exact h2_zmod_ne1 hM₂_det0.symm
  obtain ⟨b₁, hb₁⟩ := hex_b₁
  let v₁_padic : Fin 2 → ℤ_[ℓ] := ![if b₁ = 0 then 1 else 0, if b₁ = 1 then 1 else 0]
  let e₁_hat : Fin 2 → ℤ_[ℓ] := M₂.mulVec v₁_padic - v₁_padic
  have he₁_mod : ∀ n : ℕ, (fun i ↦ toZModEllLvl ℓ n (e₁_hat i)) =
      (galoisTorsionRep (Ψ_ref n) τ₂).val.mulVec (Pi.single b₁ 1) - Pi.single b₁ 1 := by
    intro n; ext i
    dsimp [e₁_hat, v₁_padic, M₂]
    fin_cases b₁ <;> fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        toZModEllLvl_padicTorsionMat Ψ_ref hcompat_ref τ₂ n]
  have he₁_in_Ksub : ∀ n : ℕ, (fun i ↦ toZModEllLvl ℓ n (e₁_hat i)) ∈ K_sub n := by
    intro n; rw [he₁_mod n]; exact hinertia_sub n g₂ hg₂_in (Pi.single b₁ 1)
  set e₁_0 := fun i ↦ toZModEllLvl ℓ 0 (e₁_hat i)
  have he₁_0_ne0 : e₁_0 ≠ 0 := by dsimp [e₁_0]; rw [he₁_mod 0]; exact hb₁
  obtain ⟨P_out, hP_out_tors, hP_out_ne0, hP_out_int⟩ := hord
  let w_out : Fin 2 → ZMod (ellLvl ℓ 0) :=
    (Ψ_ref 0).symm ⟨P_out, show ellLvl ℓ 0 • P_out = 0 from hP_out_tors⟩
  have hw_out_not_Ksub : w_out ∉ K_sub 0 := by
    rw [hmem_Ksub]
    have hΨw : (Ψ_ref 0 w_out).1 = P_out :=
      congrArg Subtype.val
        ((Ψ_ref 0).apply_symm_apply ⟨P_out, show ellLvl ℓ 0 • P_out = 0 from hP_out_tors⟩)
    rw [hΨw]
    cases P_out with
    | zero => exact (hP_out_ne0 rfl).elim
    | some x y hns =>
      have hx := hP_out_int x y hns rfl
      rw [hι_E_some]
      change ¬ (1 < ‖ι x‖)
      linarith
  let b₂ : Fin 2 := if e₁_0 0 ≠ 0 then 1 else 0
  have he₁_0_alt : e₁_0 0 ≠ 0 ∨ e₁_0 1 ≠ 0 := by
    by_contra! hboth
    apply he₁_0_ne0; ext j; fin_cases j <;> simp [hboth.1, hboth.2]
  let v₂_padic : Fin 2 → ℤ_[ℓ] := ![if b₂ = 0 then 1 else 0, if b₂ = 1 then 1 else 0]
  let C₁ : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] :=
    Matrix.of fun i j ↦ if j = 0 then e₁_hat i else v₂_padic i
  have hC₁_det0 : toZModEllLvl ℓ 0 C₁.det ≠ 0 := by
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul]
    dsimp [C₁, v₂_padic, b₂]
    by_cases h0 : e₁_0 0 ≠ 0
    · simp [h0]; exact h0
    · have h1 : e₁_0 1 ≠ 0 := he₁_0_alt.resolve_left h0
      simp [h0]; exact h1
  let u₁ : ℤ_[ℓ]ˣ := (padicInt_isUnit_of_toZModEllLvl_ne_zero hC₁_det0).unit
  obtain ⟨Ψ₁, hcompat₁, hstep₁, hΨ₁_apply, _⟩ :=
    padicConjugateTower Ψ_ref hstep_ref hcompat_ref C₁ u₁ rfl
  have hΨ₁_e1_formal : ∀ n : ℕ,
      ι_E (Ψ₁ n (Pi.single 0 1)).1 ∈ formalDiskSubgroup (E_qb.map ι) hEp_int := by
    intro n
    rw [hΨ₁_apply]
    have hcol : (C₁.map (toZModEllLvl ℓ n)).mulVec (Pi.single 0 1) =
        fun i ↦ toZModEllLvl ℓ n (e₁_hat i) := by
      ext i; rw [Matrix.mulVec_single_one]; simp [C₁]
    rw [hcol]
    exact (hmem_Ksub n _).mp (he₁_in_Ksub n)
  have hvec_decomp : ∀ (n : ℕ) (w : Fin 2 → ZMod (ellLvl ℓ n)),
      w = (w 0).val • Pi.single (M := fun _ : Fin 2 ↦ ZMod (ellLvl ℓ n)) 0 1 +
          (w 1).val • Pi.single (M := fun _ : Fin 2 ↦ ZMod (ellLvl ℓ n)) 1 1 := by
    intro n w; ext j
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> simp
  have hΨ₁_e2_not_formal0 :
      ι_E (Ψ₁ 0 (Pi.single 1 1)).1 ∉ formalDiskSubgroup (E_qb.map ι) hEp_int := by
    intro hmem2
    apply hw_out_not_Ksub
    rw [hmem_Ksub]
    let v_ord : Fin 2 → ZMod (ellLvl ℓ 0) := (Ψ₁ 0).symm (Ψ_ref 0 w_out)
    have hv_eq : (Ψ_ref 0 w_out).1 = (Ψ₁ 0 v_ord).1 :=
      congrArg Subtype.val ((Ψ₁ 0).apply_symm_apply _).symm
    rw [hv_eq]
    have hv_decomp := hvec_decomp 0 v_ord
    rw [hv_decomp, map_add, AddSubgroup.coe_add, map_add,
      map_nsmul, map_nsmul, AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul,
      map_nsmul, map_nsmul]
    exact (formalDiskSubgroup (E_qb.map ι) hEp_int).add_mem
      ((formalDiskSubgroup (E_qb.map ι) hEp_int).nsmul_mem (hΨ₁_e1_formal 0) _)
      ((formalDiskSubgroup (E_qb.map ι) hEp_int).nsmul_mem hmem2 _)
  have hnat_smul₁ : ∀ (n : ℕ) (m : ℕ),
      m • (Ψ₁ n (Pi.single (M := fun _ : Fin 2 ↦ ZMod (ellLvl ℓ n)) 1 1)).1 =
        (Ψ₁ n (Pi.single (M := fun _ : Fin 2 ↦ ZMod (ellLvl ℓ n)) 1 (m : ZMod (ellLvl ℓ n)))).1 := by
    intro n m; induction m with
    | zero => rw [zero_nsmul, Nat.cast_zero, Pi.single_zero, map_zero, AddSubgroup.coe_zero]
    | succ m ihm =>
      have hs : Pi.single (M := fun _ : Fin 2 ↦ ZMod (ellLvl ℓ n)) (1 : Fin 2)
            ((m + 1 : ℕ) : ZMod (ellLvl ℓ n)) =
          Pi.single 1 (m : ZMod (ellLvl ℓ n)) + Pi.single 1 (1 : ZMod (ellLvl ℓ n)) := by
        rw [Nat.cast_add, Nat.cast_one, Pi.single_add]
      rw [add_nsmul, one_nsmul, ihm, hs, map_add, AddSubgroup.coe_add]
  have hΨ₁_formal_iff : ∀ (n : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ n)),
      ι_E (Ψ₁ n v).1 ∈ formalDiskSubgroup (E_qb.map ι) hEp_int → v 1 = 0 := by
    have h0_case : ∀ v : Fin 2 → ZMod (ellLvl ℓ 0),
        ι_E (Ψ₁ 0 v).1 ∈ formalDiskSubgroup (E_qb.map ι) hEp_int → v 1 = 0 := by
      intro v hv
      by_contra hv1
      have hv_decomp := hvec_decomp 0 v
      have h2_mem : ι_E (Ψ₁ 0 ((v 1).val • Pi.single 1 1)).1 ∈
          formalDiskSubgroup (E_qb.map ι) hEp_int := by
        rw [hv_decomp, map_add, AddSubgroup.coe_add, map_add] at hv
        have h1_mem : ι_E (Ψ₁ 0 ((v 0).val • Pi.single 0 1)).1 ∈
            formalDiskSubgroup (E_qb.map ι) hEp_int := by
          rw [map_nsmul, AddSubgroup.coe_nsmul, map_nsmul]
          exact (formalDiskSubgroup (E_qb.map ι) hEp_int).nsmul_mem (hΨ₁_e1_formal 0) _
        have hsub := (formalDiskSubgroup (E_qb.map ι) hEp_int).sub_mem hv h1_mem
        rwa [add_sub_cancel_left] at hsub
      let v1_z : ZMod ℓ := v 1
      have hv1_z_ne : v1_z ≠ 0 := hv1
      let c_inv : ZMod ℓ := v1_z⁻¹
      have hmul1 : c_inv.val • ((v 1).val •
            (Pi.single (M := fun _ : Fin 2 ↦ ZMod (ellLvl ℓ 0)) (1 : Fin 2) 1)) =
          Pi.single 1 1 := by
        ext j
        fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
        · simp
        · rw [Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same,
            nsmul_eq_mul, nsmul_eq_mul, mul_one]
          change (c_inv.val : ZMod ℓ) * (v1_z.val : ZMod ℓ) = (1 : ZMod ℓ)
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          exact inv_mul_cancel₀ hv1_z_ne
      apply hΨ₁_e2_not_formal0
      rw [← hmul1, map_nsmul, AddSubgroup.coe_nsmul, map_nsmul]
      exact (formalDiskSubgroup (E_qb.map ι) hEp_int).nsmul_mem h2_mem _
    intro n
    induction n with
    | zero => exact h0_case
    | succ n ih =>
      intro v hv
      have hv_decomp := hvec_decomp (n + 1) v
      have h2_mem : ι_E ((v 1).val • (Ψ₁ (n + 1) (Pi.single 1 1)).1) ∈
          formalDiskSubgroup (E_qb.map ι) hEp_int := by
        rw [hv_decomp, map_add, AddSubgroup.coe_add, map_add,
          map_nsmul, map_nsmul, AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul] at hv
        have h1_mem : ι_E ((v 0).val • (Ψ₁ (n + 1) (Pi.single 0 1)).1) ∈
            formalDiskSubgroup (E_qb.map ι) hEp_int := by
          rw [map_nsmul]
          exact (formalDiskSubgroup (E_qb.map ι) hEp_int).nsmul_mem (hΨ₁_e1_formal (n + 1)) _
        have hsub := (formalDiskSubgroup (E_qb.map ι) hEp_int).sub_mem hv h1_mem
        rwa [add_sub_cancel_left] at hsub
      have hlo_mem : ι_E (Ψ₁ n (Pi.single 1 ((v 1).val : ZMod (ellLvl ℓ n)))).1 ∈
          formalDiskSubgroup (E_qb.map ι) hEp_int := by
        have hmul_ell := (formalDiskSubgroup (E_qb.map ι) hEp_int).nsmul_mem h2_mem ℓ
        rw [← map_nsmul, smul_comm ℓ (v 1).val, hstep₁ n 1, hnat_smul₁ n (v 1).val] at hmul_ell
        exact hmul_ell
      have hlo_zero : (Pi.single (M := fun _ : Fin 2 ↦ ZMod (ellLvl ℓ n)) (1 : Fin 2)
          ((v 1).val : ZMod (ellLvl ℓ n))) 1 = 0 := ih _ hlo_mem
      simp only [Pi.single_eq_same] at hlo_zero
      obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (v 1).val (ellLvl ℓ n)).mp hlo_zero
      have hstep_to0 : ∀ m : ℕ, (ellLvl ℓ m) • (Ψ₁ (m + 1) (Pi.single 1 1)).1 =
          (Ψ₁ 0 (Pi.single 1 1)).1 := by
        intro m; induction m with
        | zero => exact hstep₁ 0 1
        | succ m ihm =>
          change (ellLvl ℓ m * ℓ) • (Ψ₁ (m + 2) (Pi.single 1 1)).1 = _
          rw [mul_nsmul', hstep₁ (m + 1) 1, ihm]
      rw [hk, mul_comm (ellLvl ℓ n) k, mul_nsmul', hstep_to0 n, hnat_smul₁ 0 k] at h2_mem
      have hk0 := h0_case _ h2_mem
      simp only [Pi.single_eq_same] at hk0
      obtain ⟨q, rfl⟩ := (ZMod.natCast_eq_zero_iff k ℓ).mp hk0
      have hdvd_hi : ellLvl ℓ (n + 1) ∣ (v 1).val := ⟨q, by rw [hk]; dsimp [ellLvl]; ring⟩
      have hval0 : (v 1).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_hi (ZMod.val_lt (v 1))
      exact ZMod.val_injective _ (by simpa using hval0)
  have hinertia_Ψ₁ : ∀ g ∈ inertia ℓ,
      (padicTorsionMat Ψ₁ hcompat₁ (resQ ι g)) 1 0 = 0 ∧
      (padicTorsionMat Ψ₁ hcompat₁ (resQ ι g)) 1 1 = 1 ∧
      (padicTorsionMat Ψ₁ hcompat₁ (resQ ι g)) 0 0 = (cyc ℓ g).val := by
    intro g hg
    have hrow1 : ∀ (n : ℕ) (b : Fin 2),
        (((galoisTorsionRep (Ψ₁ n) (resQ ι g)).val.mulVec
          (Pi.single (M := fun _ : Fin 2 ↦ ZMod (ellLvl ℓ n)) b 1) -
          Pi.single (M := fun _ : Fin 2 ↦ ZMod (ellLvl ℓ n)) b 1) :
          Fin 2 → ZMod (ellLvl ℓ n)) 1 = 0 := by
      intro n b
      apply hΨ₁_formal_iff n
      rw [map_sub, AddSubgroup.coe_sub, map_sub]
      have hact : (Ψ₁ n ((galoisTorsionRep (Ψ₁ n) (resQ ι g)).val.mulVec (Pi.single b 1))).1 =
          Point.map (resQ ι g).toAlgHom (Ψ₁ n (Pi.single b 1)).1 :=
        ((galoisTorsionRep_mulVec_iff (Ψ₁ n) (resQ ι g) (Pi.single b 1) _).mp rfl).symm
      rw [hact]
      let w_ref := (Ψ_ref n).symm (Ψ₁ n (Pi.single b 1))
      have hw : (Ψ₁ n (Pi.single b 1)).1 = (Ψ_ref n w_ref).1 :=
        congrArg Subtype.val ((Ψ_ref n).apply_symm_apply _).symm
      rw [hw]
      have hsub_ref := (hmem_Ksub n _).mp (hinertia_sub n g hg w_ref)
      rw [map_sub, AddSubgroup.coe_sub, map_sub] at hsub_ref
      have hact_ref : (Ψ_ref n ((galoisTorsionRep (Ψ_ref n) (resQ ι g)).val.mulVec w_ref)).1 =
          Point.map (resQ ι g).toAlgHom (Ψ_ref n w_ref).1 :=
        ((galoisTorsionRep_mulVec_iff (Ψ_ref n) (resQ ι g) w_ref _).mp rfl).symm
      rwa [hact_ref] at hsub_ref
    have h10 : (padicTorsionMat Ψ₁ hcompat₁ (resQ ι g)) 1 0 = 0 := by
      refine padicInt_ext_of_toZModEllLvl (ℓ := ℓ) fun n ↦ ?_
      rw [toZModEllLvl_padicTorsionMat Ψ₁ hcompat₁ (resQ ι g) n, map_zero]
      have h := hrow1 n 0
      simp only [Pi.sub_apply, Matrix.mulVec_single_one] at h
      have hp0 : (Pi.single (M := fun _ : Fin 2 ↦ ZMod (ellLvl ℓ n)) (0 : Fin 2) 1) 1 = 0 := rfl
      rw [hp0, sub_zero] at h
      exact h
    have h11 : (padicTorsionMat Ψ₁ hcompat₁ (resQ ι g)) 1 1 = 1 := by
      refine padicInt_ext_of_toZModEllLvl (ℓ := ℓ) fun n ↦ ?_
      rw [toZModEllLvl_padicTorsionMat Ψ₁ hcompat₁ (resQ ι g) n, map_one]
      have h := hrow1 n 1
      simp only [Pi.sub_apply, Matrix.mulVec_single_one, Pi.single_eq_same] at h
      exact sub_eq_zero.mp h
    have hdet := (det_and_trace_padicTorsionMat Ψ₁ Ψ₁ hcompat₁ hcompat₁ (resQ ι g)).1
    rw [Matrix.det_fin_two, h10, h11, mul_one, mul_zero, sub_zero, cycQ_resQ] at hdet
    exact ⟨h10, h11, hdet⟩
  let b_τ₂ : ℤ_[ℓ] := (padicTorsionMat Ψ₁ hcompat₁ τ₂) 0 1
  let C₂ : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] := !![1, -b_τ₂; 0, 1]
  have hC₂_det : ((1 : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = C₂.det := by simp [C₂, Matrix.det_fin_two]
  obtain ⟨Ψ_ord, hcompat_ord, hstep_ord, _, hpadic_ord⟩ :=
    padicConjugateTower Ψ₁ hstep₁ hcompat₁ C₂ 1 hC₂_det
  have hinertia_ord : ∀ g ∈ inertia ℓ, ∃ b : ℤ_[ℓ],
      padicTorsionMat Ψ_ord hcompat_ord (resQ ι g) = !![(cyc ℓ g).val, b; 0, 1] := by
    intro g hg
    obtain ⟨h10, h11, h00⟩ := hinertia_Ψ₁ g hg
    set b_g := (padicTorsionMat Ψ₁ hcompat₁ (resQ ι g)) 0 1
    refine ⟨b_g + b_τ₂ * (1 - (cyc ℓ g).val), ?_⟩
    rw [hpadic_ord (resQ ι g)]
    have h1inv : (((1 : ℤ_[ℓ]ˣ)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 := rfl
    rw [h1inv, one_smul]
    change mat2Adj !![1, -b_τ₂; 0, 1] * padicTorsionMat Ψ₁ hcompat₁ (resQ ι g) *
      !![1, -b_τ₂; 0, 1] = _
    rw [mat2Adj_unip_conj b_τ₂ _ h10 h11, h00]
  have hτ₂_ord : padicTorsionMat Ψ_ord hcompat_ord τ₂ = !![2, 0; 0, 1] := by
    obtain ⟨h10, h11, h00⟩ := hinertia_Ψ₁ g₂ hg₂_in
    have hcyc2 : (cyc ℓ g₂).val = 2 := by rw [hg₂_cyc]; rfl
    rw [hpadic_ord τ₂]
    have h1inv : (((1 : ℤ_[ℓ]ˣ)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 := rfl
    rw [h1inv, one_smul]
    change mat2Adj !![1, -b_τ₂; 0, 1] * padicTorsionMat Ψ₁ hcompat₁ (resQ ι g₂) *
      !![1, -b_τ₂; 0, 1] = !![2, 0; 0, 1]
    rw [mat2Adj_unip_conj b_τ₂ _ h10 h11, h00, hcyc2]
    have h01 : padicTorsionMat Ψ₁ hcompat₁ (resQ ι g₂) 0 1 + b_τ₂ * (1 - 2) = 0 := by
      change b_τ₂ + b_τ₂ * (1 - 2) = 0; ring
    rw [h01]
  have hd₂_mod : (galoisTorsionRep (Ψ_ord 0) τ₂).val = !![2, 0; 0, 1] := by
    ext i j
    rw [← toZModEllLvl_padicTorsionMat Ψ_ord hcompat_ord τ₂ 0, hτ₂_ord]
    fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> simp [htoZ2]
  have hdiag_all : ∀ u : (ZMod ℓ)ˣ, ∃ σ ∈ GK K_gauss,
      (galoisTorsionRep (Ψ_ord 0) σ).val = !![u.val, 0; 0, 1] := by
    let H_img : Set (Matrix (Fin 2) (Fin 2) (ZMod ℓ)) :=
      {M | ∃ σ ∈ GK K_gauss, (galoisTorsionRep (Ψ_ord 0) σ).val = M}
    have hH_mul : ∀ {M N}, M ∈ H_img → N ∈ H_img → M * N ∈ H_img := by
      rintro M N ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
      exact ⟨σ * τ, (GK K_gauss).mul_mem hσ hτ, by rw [map_mul, Units.val_mul]⟩
    have hd₂_H : (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img :=
      ⟨τ₂, hτ₂_GK, hd₂_mod⟩
    have hd₂_inv_H : (!![(2 : ZMod ℓ)⁻¹, 0; 0, 1] :
        Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img := by
      refine ⟨τ₂⁻¹, (GK K_gauss).inv_mem hτ₂_GK, ?_⟩
      have hmul : (galoisTorsionRep (Ψ_ord 0) τ₂).val *
          (galoisTorsionRep (Ψ_ord 0) τ₂⁻¹).val = 1 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      have hleft : (!![(2 : ZMod ℓ)⁻¹, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
          !![2, 0; 0, 1] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        · rw [Matrix.one_apply_eq]; simpa using inv_mul_cancel₀ h2_zmod_ne0
        · rw [Matrix.one_apply_ne (by decide)]; ring
        · rw [Matrix.one_apply_ne (by decide)]; ring
        · rw [Matrix.one_apply_eq]; ring
      rw [hd₂_mod] at hmul
      calc (galoisTorsionRep (Ψ_ord 0) τ₂⁻¹).val
          = (!![(2 : ZMod ℓ)⁻¹, 0; 0, 1] * !![2, 0; 0, 1]) *
              (galoisTorsionRep (Ψ_ord 0) τ₂⁻¹).val := by rw [hleft, Matrix.one_mul]
        _ = !![(2 : ZMod ℓ)⁻¹, 0; 0, 1] := by
            rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
    intro u
    obtain ⟨g_u, hg_u_in, hg_u_cyc⟩ := modCyc_inertia_prime_surjective ι u
    obtain ⟨b_u, hb_u_padic⟩ := hinertia_ord g_u hg_u_in
    let σ_u := resQ ι g_u
    have hσ_u_GK : σ_u ∈ GK K_gauss := resQ_inertia_mem_GK_gauss hℓ2 ι hg_u_in
    set bu_mod : ZMod ℓ := toZModEllLvl ℓ 0 b_u
    have hσ_u_mat : (galoisTorsionRep (Ψ_ord 0) σ_u).val = !![u.val, bu_mod; 0, 1] := by
      ext i j
      rw [← toZModEllLvl_padicTorsionMat Ψ_ord hcompat_ord σ_u 0, hb_u_padic]
      have hu_eq : toZModEllLvl ℓ 0 (cyc ℓ g_u).val = u.val := by
        rw [← cycQ_resQ ι g_u]
        unfold toZModEllLvl
        rw [RingHom.comp_apply, cycQ_toZModPow, ZMod.castHom_apply]
        have hc := cast_modCyc (dvd_of_eq (pow_one ℓ).symm) σ_u
        rw [hc, hg_u_cyc]
      fin_cases i <;> fin_cases j <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
        simp [bu_mod, hu_eq]
    have hσ_u_inv : (galoisTorsionRep (Ψ_ord 0) σ_u⁻¹).val =
        !![(u⁻¹ : (ZMod ℓ)ˣ).val, -(u⁻¹ : (ZMod ℓ)ˣ).val * bu_mod; 0, 1] := by
      have hmul : (galoisTorsionRep (Ψ_ord 0) σ_u).val *
          (galoisTorsionRep (Ψ_ord 0) σ_u⁻¹).val = 1 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      have hleft : (!![(u⁻¹ : (ZMod ℓ)ˣ).val, -(u⁻¹ : (ZMod ℓ)ˣ).val * bu_mod; 0, 1] :
          Matrix (Fin 2) (Fin 2) (ZMod ℓ)) * !![u.val, bu_mod; 0, 1] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        · rw [Matrix.one_apply_eq]
          have huv : (u⁻¹ : (ZMod ℓ)ˣ).val * u.val = 1 := Units.inv_mul u
          linear_combination huv
        · rw [Matrix.one_apply_ne (by decide)]; ring
        · rw [Matrix.one_apply_ne (by decide)]; ring
        · rw [Matrix.one_apply_eq]; ring
      rw [hσ_u_mat] at hmul
      calc (galoisTorsionRep (Ψ_ord 0) σ_u⁻¹).val
          = (!![(u⁻¹ : (ZMod ℓ)ˣ).val, -(u⁻¹ : (ZMod ℓ)ˣ).val * bu_mod; 0, 1] *
              !![u.val, bu_mod; 0, 1]) * (galoisTorsionRep (Ψ_ord 0) σ_u⁻¹).val := by
            rw [hleft, Matrix.one_mul]
        _ = !![(u⁻¹ : (ZMod ℓ)ˣ).val, -(u⁻¹ : (ZMod ℓ)ˣ).val * bu_mod; 0, 1] := by
            rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
    have hkill_H : (!![1, -bu_mod; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img := by
      have hcomm := hH_mul (hH_mul (hH_mul ⟨σ_u, hσ_u_GK, hσ_u_mat⟩ hd₂_H)
        ⟨σ_u⁻¹, (GK K_gauss).inv_mem hσ_u_GK, hσ_u_inv⟩) hd₂_inv_H
      have hcomm_eq : ((!![u.val, bu_mod; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
          !![2, 0; 0, 1] * !![(u⁻¹ : (ZMod ℓ)ˣ).val, -(u⁻¹ : (ZMod ℓ)ˣ).val * bu_mod; 0, 1] *
          !![(2 : ZMod ℓ)⁻¹, 0; 0, 1]) = !![1, -bu_mod; 0, 1] := by
        have h2inv : (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ = 1 := mul_inv_cancel₀ h2_zmod_ne0
        have huinv : u.val * (u⁻¹ : (ZMod ℓ)ˣ).val = 1 := Units.mul_inv u
        ext i j; fin_cases i <;> fin_cases j <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        · calc (((u.val * 2 + bu_mod * 0) * (u⁻¹ : (ZMod ℓ)ˣ).val +
                (u.val * 0 + bu_mod * 1) * 0) * (2 : ZMod ℓ)⁻¹ +
              ((u.val * 2 + bu_mod * 0) * (-(u⁻¹ : (ZMod ℓ)ˣ).val * bu_mod) +
                (u.val * 0 + bu_mod * 1) * 1) * 0)
              = (u.val * (u⁻¹ : (ZMod ℓ)ˣ).val) * ((2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹) := by ring
            _ = 1 := by rw [huinv, h2inv, mul_one]
        · calc (((u.val * 2 + bu_mod * 0) * (u⁻¹ : (ZMod ℓ)ˣ).val +
                (u.val * 0 + bu_mod * 1) * 0) * 0 +
              ((u.val * 2 + bu_mod * 0) * (-(u⁻¹ : (ZMod ℓ)ˣ).val * bu_mod) +
                (u.val * 0 + bu_mod * 1) * 1) * 1)
              = -((2 : ZMod ℓ) * (u.val * (u⁻¹ : (ZMod ℓ)ˣ).val) * bu_mod) + bu_mod := by ring
            _ = -((2 : ZMod ℓ) * 1 * bu_mod) + bu_mod := by rw [huinv]
            _ = -bu_mod := by ring
        · ring
        · ring
      rwa [hcomm_eq] at hcomm
    have hres := hH_mul hkill_H ⟨σ_u, hσ_u_GK, hσ_u_mat⟩
    have hprod_eq : (!![1, -bu_mod; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
        !![u.val, bu_mod; 0, 1] = !![u.val, 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring
    rwa [hprod_eq] at hres
  exact ⟨Ψ_ord, hcompat_ord, hstep_ord, hdiag_all, hinertia_ord⟩

private lemma exists_group_elem_quad_ne_zero {G R : Type*} [Group G] [CommRing R] [IsDomain R]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) (c : R)
    {τ₂ σ₁ σ₂ : G}
    (hτ₂ : (ρ τ₂).val = !![2, 0; 0, 1])
    (hσ₁ : (ρ σ₁).val 1 0 ≠ 0)
    (hσ₂ : (ρ σ₂).val 0 1 ≠ 0) :
    ∃ σ_S : G, (ρ σ_S).val 1 0 ≠ 0 ∧
      c ^ 2 * (ρ σ_S).val 1 0 - c * ((ρ σ_S).val 1 1 - (ρ σ_S).val 0 0) -
        (ρ σ_S).val 0 1 ≠ 0 := by
  let U : Matrix (Fin 2) (Fin 2) R := !![1, c; 0, 1]
  let U_inv : Matrix (Fin 2) (Fin 2) R := !![1, -c; 0, 1]
  let conjU (g : G) : Matrix (Fin 2) (Fin 2) R := U * (ρ g).val * U_inv
  have hU_mul : U_inv * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, U, U_inv] <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · rw [Matrix.one_apply_eq]; ring
    · rw [Matrix.one_apply_ne (by decide)]; ring
    · rw [Matrix.one_apply_ne (by decide)]; ring
    · rw [Matrix.one_apply_eq]; ring
  have hconjU_mul : ∀ g₁ g₂ : G, conjU (g₁ * g₂) = conjU g₁ * conjU g₂ := by
    intro g₁ g₂
    dsimp only [conjU]
    rw [map_mul, Units.val_mul]
    calc U * ((ρ g₁).val * (ρ g₂).val) * U_inv
        = (U * (ρ g₁).val) * 1 * ((ρ g₂).val * U_inv) := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (U * (ρ g₁).val * U_inv) * (U * (ρ g₂).val * U_inv) := by
          rw [← hU_mul]; simp only [Matrix.mul_assoc]
  have hconjU_det : ∀ g : G, (conjU g).det ≠ 0 := by
    intro g
    dsimp only [conjU]
    rw [Matrix.det_mul, Matrix.det_mul]
    have h1 : U.det = 1 := by simp [U, Matrix.det_fin_two]
    have h2 : U_inv.det = 1 := by simp [U_inv, Matrix.det_fin_two]
    rw [h1, h2, one_mul, mul_one]
    exact (ρ g).det.ne_zero
  have h10_eq : ∀ g : G, (conjU g) 1 0 = (ρ g).val 1 0 := by
    intro g
    dsimp only [conjU, U, U_inv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h01_eq : ∀ g : G, (conjU g) 0 1 =
      -(c ^ 2 * (ρ g).val 1 0 - c * ((ρ g).val 1 1 - (ρ g).val 0 0) - (ρ g).val 0 1) := by
    intro g
    dsimp only [conjU, U, U_inv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hex_S01 : ∃ σ' : G, (conjU σ') 0 1 ≠ 0 := by
    by_cases hc0 : c = 0
    · refine ⟨σ₂, ?_⟩
      rw [h01_eq, hc0]; simpa using hσ₂
    · refine ⟨τ₂, ?_⟩
      rw [h01_eq, hτ₂]
      have hval : -(c ^ 2 * (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) 1 0 -
          c * ((!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) 1 1 -
            (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) 0 0) -
          (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) 0 1) = -c := by
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
      rw [hval]
      exact neg_ne_zero.mpr hc0
  obtain ⟨σ'₂, h2_01⟩ := hex_S01
  have h1_10 : (conjU σ₁) 1 0 ≠ 0 := by rw [h10_eq]; exact hσ₁
  suffices hex : ∃ σ_S : G, (conjU σ_S) 1 0 ≠ 0 ∧ (conjU σ_S) 0 1 ≠ 0 by
    obtain ⟨σ_S, ha, hb⟩ := hex
    rw [h10_eq] at ha
    rw [h01_eq, neg_ne_zero] at hb
    exact ⟨σ_S, ha, hb⟩
  by_cases h1_01 : (conjU σ₁) 0 1 ≠ 0
  · exact ⟨σ₁, h1_10, h1_01⟩
  · push Not at h1_01
    by_cases h2_10 : (conjU σ'₂) 1 0 ≠ 0
    · exact ⟨σ'₂, h2_10, h2_01⟩
    · push Not at h2_10
      have h1_00 : (conjU σ₁) 0 0 ≠ 0 := fun h0 ↦
        hconjU_det σ₁ (by rw [Matrix.det_fin_two, h0, h1_01, zero_mul, zero_mul, sub_self])
      have h2_00 : (conjU σ'₂) 0 0 ≠ 0 := fun h0 ↦
        hconjU_det σ'₂ (by rw [Matrix.det_fin_two, h0, h2_10, zero_mul, mul_zero, sub_self])
      refine ⟨σ₁ * σ'₂, ?_, ?_⟩
      · rw [hconjU_mul, Matrix.mul_apply, Fin.sum_univ_two, h2_10, mul_zero, add_zero]
        exact mul_ne_zero h1_10 h2_00
      · rw [hconjU_mul, Matrix.mul_apply, Fin.sum_univ_two, h1_01, zero_mul, add_zero]
        exact mul_ne_zero h1_00 h2_01

private lemma padicTorsionMat_quad_ne_zero_of_mod
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ_ord : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_ord (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_ord n) σ).val)
    (σ_S : GQ) (b'_c : ℤ_[ℓ])
    (hM10 : (galoisTorsionRep (Ψ_ord 0) σ_S).val 1 0 ≠ 0)
    (hM_quad : (toZModEllLvl ℓ 0 b'_c) ^ 2 * (galoisTorsionRep (Ψ_ord 0) σ_S).val 1 0 -
      (toZModEllLvl ℓ 0 b'_c) * ((galoisTorsionRep (Ψ_ord 0) σ_S).val 1 1 -
        (galoisTorsionRep (Ψ_ord 0) σ_S).val 0 0) -
      (galoisTorsionRep (Ψ_ord 0) σ_S).val 0 1 ≠ 0) :
    let S := padicTorsionMat Ψ_ord hcompat σ_S
    S 1 0 * (b'_c ^ 2 * S 1 0 - b'_c * (S 1 1 - S 0 0) - S 0 1) ≠ 0 := by
  have : IsDomain (ZMod (ellLvl ℓ 0)) := inferInstanceAs (IsDomain (ZMod ℓ))
  intro S h0
  have hm := congrArg (toZModEllLvl ℓ 0) h0
  simp only [S, map_mul, map_sub, map_pow, map_zero,
    toZModEllLvl_padicTorsionMat Ψ_ord hcompat σ_S 0] at hm
  exact mul_ne_zero hM10 hM_quad hm

private lemma padicTorsionMat_trace_ne_neg_two_of_mod_one
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hℓ5 : 5 ≤ ℓ)
    (Ψ : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ n) σ).val)
    {γ : GQ} (hγ_mod1 : (galoisTorsionRep (Ψ 0) γ).val = 1) :
    (padicTorsionMat Ψ hcompat γ).trace ≠ -2 := by
  intro htrm2
  have hsum4 : (padicTorsionMat Ψ hcompat γ).trace + 2 = 0 := by
    rw [htrm2, neg_add_cancel]
  have hmod := congrArg (toZModEllLvl ℓ 0) hsum4
  rw [Matrix.trace_fin_two, map_add, map_add, map_zero,
    toZModEllLvl_padicTorsionMat Ψ hcompat γ 0 0 0,
    toZModEllLvl_padicTorsionMat Ψ hcompat γ 0 1 1,
    hγ_mod1] at hmod
  have h2_mod : toZModEllLvl ℓ 0 (2 : ℤ_[ℓ]) = (2 : ZMod (ellLvl ℓ 0)) := by
    unfold toZModEllLvl; rw [RingHom.comp_apply, map_ofNat, map_ofNat]
  rw [h2_mod] at hmod
  have h11 : ((1 : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0))) 0 0 +
      (1 : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0))) 1 1) + 2 = (4 : ZMod (ellLvl ℓ 0)) := by
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq]; norm_num
  rw [h11] at hmod
  have h4 : ((4 : ℕ) : ZMod ℓ) = 0 := by exact hmod
  have hdvd4 : ℓ ∣ 4 := (ZMod.natCast_eq_zero_iff 4 ℓ).mp h4
  have : ℓ ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  omega

/-- **Irreducible Ordinary Single-Prime Criterion**:
Whenever a compatible `ℓ^{n+1}`-torsion tower `Ψ_ord` at a prime `ℓ ≥ 5` has all mod-`ℓ` diagonal
matrices `!![u.val, 0; 0, 1]` (`u : (ZMod ℓ)ˣ`) in the image of `GK K_gauss`, upper-triangular
local inertia `!![(cyc ℓ g).val, b; 0, 1]` (`g ∈ inertia ℓ`), and neither coordinate line in
`𝔽_ℓ²` is `GQ`-invariant (`∃ σ₁, ρ₀(σ₁) 1 0 ≠ 0` and `∃ σ₂, ρ₀(σ₂) 0 1 ≠ 0`), `Ψ_ord` satisfies:
1. full mod-`ℓ` matrix-algebra span `Span_{𝔽_ℓ}(ρ₀(GQ)) = Mat₂(𝔽_ℓ)`;
2. `-I₂ ∈ ρ₀(GK K_gauss)`; and
3. an infinite-order hyperbolic pro-`ℓ` element `σ_hyp ∈ GK K_gauss` (`ρ₀(σ_hyp) = I₂`,
   `det = 1`, `trace ∉ {2, -2}`). -/
theorem irreducible_ordinary_criterion
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hℓ5 : 5 ≤ ℓ)
    (ι : qbar →+* Qpbar ℓ)
    (Ψ_ord : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ_ord (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ_ord n) σ).val)
    (hdiag : ∀ u : (ZMod ℓ)ˣ, ∃ σ ∈ GK K_gauss,
      (galoisTorsionRep (Ψ_ord 0) σ).val = !![u.val, 0; 0, 1])
    (hinertia : ∀ g ∈ inertia ℓ, ∃ b : ℤ_[ℓ],
      padicTorsionMat Ψ_ord hcompat (resQ ι g) = !![(cyc ℓ g).val, b; 0, 1])
    (hirr10 : ∃ σ₁ : GQ, (galoisTorsionRep (Ψ_ord 0) σ₁).val 1 0 ≠ 0)
    (hirr01 : ∃ σ₂ : GQ, (galoisTorsionRep (Ψ_ord 0) σ₂).val 0 1 ≠ 0) :
    (∀ M : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)),
      ∃ (S : Finset GQ) (c : GQ → ZMod (ellLvl ℓ 0)),
        M = ∑ σ ∈ S, c σ • (galoisTorsionRep (Ψ_ord 0) σ).val) ∧
    (∃ σ_neg ∈ GK K_gauss, (galoisTorsionRep (Ψ_ord 0) σ_neg).val = -1) ∧
    (∃ σ_hyp ∈ GK K_gauss,
      (galoisTorsionRep (Ψ_ord 0) σ_hyp).val = 1 ∧
      (padicTorsionMat Ψ_ord hcompat σ_hyp).det = 1 ∧
      (padicTorsionMat Ψ_ord hcompat σ_hyp).trace ≠ 2 ∧
      (padicTorsionMat Ψ_ord hcompat σ_hyp).trace ≠ -2) := by
  have hℓp : ℓ.Prime := Fact.out
  have hℓ2 : ℓ ≠ 2 := by omega
  have h2_ne0 : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
    have : ℓ ≤ 2 := Nat.le_of_dvd two_pos hdvd
    omega
  let u2 : (ZMod ℓ)ˣ := Units.mk0 2 h2_ne0
  have hu2_val : (u2 : ZMod ℓ) = 2 := rfl
  let um1 : (ZMod ℓ)ˣ := -1
  have hum1_val : (um1 : ZMod ℓ) = -1 := rfl
  obtain ⟨τ₂, hτ₂_GK, hτ₂_mat⟩ := hdiag u2
  rw [hu2_val] at hτ₂_mat
  obtain ⟨σ₁, hσ₁_10⟩ := hirr10
  obtain ⟨σ₂, hσ₂_01⟩ := hirr01
  have hspan_all : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)),
      ∃ (S : Finset GQ) (c : GQ → ZMod (ellLvl ℓ 0)),
        M = ∑ σ ∈ S, c σ • (galoisTorsionRep (Ψ_ord 0) σ).val := by
    let sp : Submodule (ZMod (ellLvl ℓ 0)) (Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0))) :=
      Submodule.span (ZMod (ellLvl ℓ 0))
        (Set.range fun σ : GQ ↦ (galoisTorsionRep (Ψ_ord 0) σ).val)
    have hmem_sp : ∀ σ : GQ, (galoisTorsionRep (Ψ_ord 0) σ).val ∈ sp := fun σ ↦
      Submodule.subset_span ⟨σ, rfl⟩
    have h1_sp : (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ sp := by
      simpa only [map_one, Units.val_one] using hmem_sp 1
    have hd2_sp : (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ sp := by
      simpa only [← hτ₂_mat] using hmem_sp τ₂
    have hE00 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ sp := by
      have hsub := sp.sub_mem hd2_sp h1_sp
      convert hsub using 1
      ext i j; fin_cases i <;> fin_cases j <;> (simp; try norm_num)
    have hE11 : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ sp := by
      have hsub := sp.sub_mem h1_sp hE00
      convert hsub using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hmul_right : ∀ {X}, X ∈ sp → ∀ σ : GQ,
        X * (galoisTorsionRep (Ψ_ord 0) σ).val ∈ sp := by
      intro X hX σ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
      · rintro _ ⟨τ, rfl⟩; rw [← Units.val_mul, ← map_mul]; exact hmem_sp (τ * σ)
      · rw [Matrix.zero_mul]; exact sp.zero_mem
      · intro Y Z _ _ hY hZ; rw [Matrix.add_mul]; exact sp.add_mem hY hZ
      · intro a Y _ hY; rw [Matrix.smul_mul]; exact sp.smul_mem a hY
    have hmul_sp : ∀ {X Y}, X ∈ sp → Y ∈ sp → X * Y ∈ sp := by
      intro X Y hX hY
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
      · rintro _ ⟨σ, rfl⟩; exact hmul_right hX σ
      · rw [Matrix.mul_zero]; exact sp.zero_mem
      · intro Z W _ _ hZ hW; rw [Matrix.mul_add]; exact sp.add_mem hZ hW
      · intro a Z _ hZ; rw [Matrix.mul_smul]; exact sp.smul_mem a hZ
    have hE10 : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ sp := by
      set M₁ := (galoisTorsionRep (Ψ_ord 0) σ₁).val
      have hprod : !![0, 0; 0, 1] * M₁ * !![1, 0; 0, 0] = !![0, 0; M₁ 1 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring
      have hmem := sp.smul_mem (M₁ 1 0)⁻¹ (hmul_sp (hmul_sp hE11 (hmem_sp σ₁)) hE00)
      rw [hprod] at hmem
      have hsc : (M₁ 1 0)⁻¹ • (!![0, 0; M₁ 1 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) =
          !![0, 0; 1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          simp [inv_mul_cancel₀ hσ₁_10]
      rwa [hsc] at hmem
    have hE01 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ sp := by
      set M₂ := (galoisTorsionRep (Ψ_ord 0) σ₂).val
      have hprod : !![1, 0; 0, 0] * M₂ * !![0, 0; 0, 1] = !![0, M₂ 0 1; 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring
      have hmem := sp.smul_mem (M₂ 0 1)⁻¹ (hmul_sp (hmul_sp hE00 (hmem_sp σ₂)) hE11)
      rw [hprod] at hmem
      have hsc : (M₂ 0 1)⁻¹ • (!![0, M₂ 0 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) =
          !![0, 1; 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          simp [inv_mul_cancel₀ hσ₂_01]
      rwa [hsc] at hmem
    intro M
    have hM_sp : M ∈ sp := by
      have hM_eq : M = M 0 0 • !![1, 0; 0, 0] + M 0 1 • !![0, 1; 0, 0] +
          M 1 0 • !![0, 0; 1, 0] + M 1 1 • !![0, 0; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hM_eq]
      exact sp.add_mem (sp.add_mem (sp.add_mem (sp.smul_mem _ hE00) (sp.smul_mem _ hE01))
        (sp.smul_mem _ hE10)) (sp.smul_mem _ hE11)
    obtain ⟨f, hf_sum⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hM_sp
    refine ⟨f.support, fun σ ↦ f σ, ?_⟩
    rw [← hf_sum]
    simp [Finsupp.sum]
  have hneg1_GK : ∃ σ_neg ∈ GK K_gauss, (galoisTorsionRep (Ψ_ord 0) σ_neg).val = -1 := by
    let H_img : Set (Matrix (Fin 2) (Fin 2) (ZMod ℓ)) :=
      {M | ∃ σ ∈ GK K_gauss, (galoisTorsionRep (Ψ_ord 0) σ).val = M}
    have hH_mul : ∀ {M N}, M ∈ H_img → N ∈ H_img → M * N ∈ H_img := by
      rintro M N ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
      exact ⟨σ * τ, (GK K_gauss).mul_mem hσ hτ, by rw [map_mul, Units.val_mul]⟩
    have hH_inv : ∀ {M : (Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ))},
        M.val ∈ H_img → (M⁻¹).val ∈ H_img := by
      rintro M ⟨σ, hσ, hM⟩
      have hMeq : galoisTorsionRep (Ψ_ord 0) σ = M := Units.ext hM
      exact ⟨σ⁻¹, (GK K_gauss).inv_mem hσ, by rw [map_inv, hMeq]⟩
    have hH_conj_GQ : ∀ (g : GQ) {N}, N ∈ H_img →
        (galoisTorsionRep (Ψ_ord 0) g).val * N * (galoisTorsionRep (Ψ_ord 0) g⁻¹).val ∈ H_img := by
      rintro g N ⟨τ, hτ, rfl⟩
      refine ⟨g * τ * g⁻¹, normal_GK_gauss.conj_mem τ hτ g, ?_⟩
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
    have hdiag_H : ∀ u : (ZMod ℓ)ˣ, (!![u.val, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img :=
      hdiag
    have hex_mix : ∃ g : GQ,
        (galoisTorsionRep (Ψ_ord 0) g).val 0 1 ≠ 0 ∧
        (galoisTorsionRep (Ψ_ord 0) g).val 1 0 ≠ 0 := by
      let M₁ := (galoisTorsionRep (Ψ_ord 0) σ₁).val
      let M₂ := (galoisTorsionRep (Ψ_ord 0) σ₂).val
      by_cases h1 : M₁ 0 1 ≠ 0
      · exact ⟨σ₁, h1, hσ₁_10⟩
      · push Not at h1
        by_cases h2 : M₂ 1 0 ≠ 0
        · exact ⟨σ₂, hσ₂_01, h2⟩
        · push Not at h2
          have hM1_00 : M₁ 0 0 ≠ 0 := by
            intro h0
            have hdet : M₁.det = 0 := by simp [Matrix.det_fin_two, h0, h1]
            exact (galoisTorsionRep (Ψ_ord 0) σ₁).det.ne_zero hdet
          have hM2_00 : M₂ 0 0 ≠ 0 := by
            intro h0
            have hdet : M₂.det = 0 := by simp [Matrix.det_fin_two, h0, h2]
            exact (galoisTorsionRep (Ψ_ord 0) σ₂).det.ne_zero hdet
          refine ⟨σ₁ * σ₂, ?_, ?_⟩
          · rw [map_mul, Units.val_mul]
            change (M₁ * M₂) 0 1 ≠ 0
            rw [Matrix.mul_apply, Fin.sum_univ_two, h1, zero_mul, add_zero]
            exact mul_ne_zero hM1_00 hσ₂_01
          · rw [map_mul, Units.val_mul]
            change (M₁ * M₂) 1 0 ≠ 0
            rw [Matrix.mul_apply, Fin.sum_univ_two, h2, mul_zero, add_zero]
            exact mul_ne_zero hσ₁_10 hM2_00
    obtain ⟨g_mix, hg01, hg10⟩ := hex_mix
    have hGL_inv : ∀ S : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ),
        (S⁻¹).val = (S.det⁻¹ : (ZMod ℓ)ˣ).val • mat2Adj S.val := by
      intro S
      have hd : (S.det⁻¹ : (ZMod ℓ)ˣ).val * S.val.det = 1 := Units.inv_mul S.det
      have hmul := mat2_mul_smul_adj S.val (S.det⁻¹ : (ZMod ℓ)ˣ).val hd
      calc (S⁻¹).val = (S⁻¹).val * (S.val * ((S.det⁻¹ : (ZMod ℓ)ˣ).val • mat2Adj S.val)) := by
            rw [hmul, Matrix.mul_one]
        _ = (S.det⁻¹ : (ZMod ℓ)ˣ).val • mat2Adj S.val := by
            rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hconj_formula : ∀ (S : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) (u : (ZMod ℓ)ˣ),
        S.val * !![u.val, 0; 0, 1] * (S⁻¹).val =
          Matrix.of fun i j ↦
            (S.det⁻¹ : (ZMod ℓ)ˣ).val *
              if i = 0 then
                (if j = 0 then S.val 0 0 * S.val 1 1 * u.val - S.val 0 1 * S.val 1 0
                 else -S.val 0 0 * S.val 0 1 * (u.val - 1))
              else
                (if j = 0 then S.val 1 0 * S.val 1 1 * (u.val - 1)
                 else -S.val 0 1 * S.val 1 0 * u.val + S.val 0 0 * S.val 1 1) := by
      intro S u
      rw [hGL_inv S, Matrix.mul_smul]
      ext i j; fin_cases i <;> fin_cases j <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
        simp only [mat2Adj, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          smul_eq_mul, ite_true, ite_false,
          (by decide : (1 : Fin 2) ≠ 0)] <;> ring
    have hfrom_delta_zero : ∀ (S : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)),
        (∀ u : (ZMod ℓ)ˣ, S.val * !![u.val, 0; 0, 1] * (S⁻¹).val ∈ H_img) →
        S.val 0 1 ≠ 0 → S.val 1 0 ≠ 0 → S.val 1 1 = 0 →
        (-1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img := by
      intro S hSH hS01 hS10 hS11
      have hSdet : (S.det : ZMod ℓ) = -(S.val 0 1 * S.val 1 0) := by
        rw [show (S.det : ZMod ℓ) = S.val.det from rfl, Matrix.det_fin_two, hS11, mul_zero, zero_sub]
      have hSdet_inv : (S.det⁻¹ : (ZMod ℓ)ˣ).val = -(S.val 0 1 * S.val 1 0)⁻¹ := by
        have h1 : (S.det : ZMod ℓ) * (-(S.val 0 1 * S.val 1 0)⁻¹) = 1 := by
          rw [hSdet, neg_mul_neg, mul_inv_cancel₀ (mul_ne_zero hS01 hS10)]
        calc (S.det⁻¹ : (ZMod ℓ)ˣ).val
            = (S.det⁻¹ : (ZMod ℓ)ˣ).val * ((S.det : ZMod ℓ) * (-(S.val 0 1 * S.val 1 0)⁻¹)) := by
              rw [h1, mul_one]
          _ = ((S.det⁻¹ : (ZMod ℓ)ˣ).val * (S.det : ZMod ℓ)) * (-(S.val 0 1 * S.val 1 0)⁻¹) := by
              ring
          _ = -(S.val 0 1 * S.val 1 0)⁻¹ := by rw [Units.inv_mul, one_mul]
      have hN_u : ∀ u : (ZMod ℓ)ˣ,
          (!![1, (S.val 0 0 * (S.val 1 0)⁻¹) * (u.val - 1); 0, u.val] :
            Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img := by
        intro u
        have hmem := hSH u
        rw [hconj_formula S u, hS11, hSdet_inv] at hmem
        have heq_Nu : (Matrix.of fun i j : Fin 2 ↦
            -(S.val 0 1 * S.val 1 0)⁻¹ *
              if i = 0 then
                if j = 0 then S.val 0 0 * 0 * u.val - S.val 0 1 * S.val 1 0
                else -S.val 0 0 * S.val 0 1 * (u.val - 1)
              else
                if j = 0 then S.val 1 0 * 0 * (u.val - 1)
                else -S.val 0 1 * S.val 1 0 * u.val + S.val 0 0 * 0) =
            !![1, (S.val 0 0 * (S.val 1 0)⁻¹) * (u.val - 1); 0, u.val] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, ite_true, ite_false,
              (by decide : (1 : Fin 2) ≠ 0)]
          · field_simp [hS01, hS10]; ring
          · field_simp [hS01, hS10]
          · ring
          · field_simp [hS01, hS10]; ring
        rwa [heq_Nu] at hmem
      set q := S.val 0 0 * (S.val 1 0)⁻¹
      have hN2 : (!![1, q; 0, 2] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img := by
        have h := hN_u u2
        rw [hu2_val] at h
        have heq2 : (!![1, q * ((2 : ZMod ℓ) - 1); 0, 2] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) =
            !![1, q; 0, 2] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> (simp; try ring)
        rwa [heq2] at h
      have hN2_inv : (!![1, -q * (2 : ZMod ℓ)⁻¹; 0, (2 : ZMod ℓ)⁻¹] :
          Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img := by
        let G2 : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) :=
          Matrix.GeneralLinearGroup.mk'' !![1, q; 0, 2] (by
            rw [Matrix.det_fin_two]; simp [isUnit_iff_ne_zero, h2_ne0])
        have hinv := hH_inv (M := G2) hN2
        have hmul : (!![1, q; 0, 2] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
            !![1, -q * (2 : ZMod ℓ)⁻¹; 0, (2 : ZMod ℓ)⁻¹] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          · rw [Matrix.one_apply_eq]; ring
          · rw [Matrix.one_apply_ne (by decide)]; ring
          · rw [Matrix.one_apply_ne (by decide)]; ring
          · rw [Matrix.one_apply_eq]; simpa using mul_inv_cancel₀ h2_ne0
        have hG2_val : G2.val = !![1, q; 0, 2] := rfl
        have hG2_inv_eq : (G2⁻¹).val = !![1, -q * (2 : ZMod ℓ)⁻¹; 0, (2 : ZMod ℓ)⁻¹] := by
          calc (G2⁻¹).val = (G2⁻¹).val * (G2.val * !![1, -q * (2 : ZMod ℓ)⁻¹; 0, (2 : ZMod ℓ)⁻¹]) := by
                rw [hG2_val, hmul, Matrix.mul_one]
            _ = !![1, -q * (2 : ZMod ℓ)⁻¹; 0, (2 : ZMod ℓ)⁻¹] := by
                rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
        rwa [hG2_inv_eq] at hinv
      have hd2_H : (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img := by
        have h := hdiag_H u2; rwa [hu2_val] at h
      have hd2_inv : (!![(2 : ZMod ℓ)⁻¹, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img := by
        have h := hdiag_H u2⁻¹
        have hv : ((u2⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) = (2 : ZMod ℓ)⁻¹ := by
          rw [Units.val_inv_eq_inv_val, hu2_val]
        rwa [hv] at h
      have hunip_hq : (!![1, (2 : ZMod ℓ)⁻¹ * q; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img := by
        have hc := hH_mul (hH_mul (hH_mul hd2_H hN2) hd2_inv) hN2_inv
        have hc_eq : ((!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) * !![1, q; 0, 2] *
            !![(2 : ZMod ℓ)⁻¹, 0; 0, 1] * !![1, -q * (2 : ZMod ℓ)⁻¹; 0, (2 : ZMod ℓ)⁻¹]) =
            !![1, (2 : ZMod ℓ)⁻¹ * q; 0, 1] := by
          have h2i : (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ = 1 := mul_inv_cancel₀ h2_ne0
          ext i j; fin_cases i <;> fin_cases j <;>
            dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          · calc (((2 * 1 + 0 * 0) * (2 : ZMod ℓ)⁻¹ + (2 * q + 0 * 2) * 0) * 1 +
                  ((2 * 1 + 0 * 0) * 0 + (2 * q + 0 * 2) * 1) * 0)
                = (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ := by ring
              _ = 1 := h2i
          · calc (((2 * 1 + 0 * 0) * (2 : ZMod ℓ)⁻¹ + (2 * q + 0 * 2) * 0) * (-q * (2 : ZMod ℓ)⁻¹) +
                  ((2 * 1 + 0 * 0) * 0 + (2 * q + 0 * 2) * 1) * (2 : ZMod ℓ)⁻¹)
                = ((2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹) * (q - (2 : ZMod ℓ)⁻¹ * q) := by ring
              _ = q - (2 : ZMod ℓ)⁻¹ * q := by rw [h2i, one_mul]
              _ = ((2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹) * q - (2 : ZMod ℓ)⁻¹ * q := by rw [h2i, one_mul]
              _ = (2 : ZMod ℓ)⁻¹ * q := by ring
          · ring
          · calc (((0 * 1 + 1 * 0) * (2 : ZMod ℓ)⁻¹ + (0 * q + 1 * 2) * 0) * (-q * (2 : ZMod ℓ)⁻¹) +
                  ((0 * 1 + 1 * 0) * 0 + (0 * q + 1 * 2) * 1) * (2 : ZMod ℓ)⁻¹)
                = (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ := by ring
              _ = 1 := h2i
        rwa [hc_eq] at hc
      have hunip_q : (!![1, q; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img := by
        have hsq := hH_mul hunip_hq hunip_hq
        have h2i : (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ = 1 := mul_inv_cancel₀ h2_ne0
        have hsq_eq : ((!![1, (2 : ZMod ℓ)⁻¹ * q; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *
            !![1, (2 : ZMod ℓ)⁻¹ * q; 0, 1]) = !![1, q; 0, 1] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          · ring
          · calc 1 * ((2 : ZMod ℓ)⁻¹ * q) + (2 : ZMod ℓ)⁻¹ * q * 1
                = ((2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹) * q := by ring
              _ = q := by rw [h2i, one_mul]
          · ring
          · ring
        rwa [hsq_eq] at hsq
      have hunip_nq : (!![1, -q; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img := by
        let Gq : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) :=
          Matrix.GeneralLinearGroup.mk'' !![1, q; 0, 1] (by
            rw [Matrix.det_fin_two]; simp)
        have hinv := hH_inv (M := Gq) hunip_q
        have hmul : (!![1, q; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) * !![1, -q; 0, 1] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          · rw [Matrix.one_apply_eq]; ring
          · rw [Matrix.one_apply_ne (by decide)]; ring
          · rw [Matrix.one_apply_ne (by decide)]; ring
          · rw [Matrix.one_apply_eq]; ring
        have hGq_val : Gq.val = !![1, q; 0, 1] := rfl
        have hGq_inv_eq : (Gq⁻¹).val = !![1, -q; 0, 1] := by
          calc (Gq⁻¹).val = (Gq⁻¹).val * (Gq.val * !![1, -q; 0, 1]) := by
                rw [hGq_val, hmul, Matrix.mul_one]
            _ = !![1, -q; 0, 1] := by
                rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
        rwa [hGq_inv_eq] at hinv
      have hNm1 : (!![1, -2 * q; 0, -1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img := by
        have h := hN_u um1
        rw [hum1_val] at h
        have heqm1 : (!![1, q * ((-1 : ZMod ℓ) - 1); 0, -1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) =
            !![1, -2 * q; 0, -1] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> (simp; try ring)
        rwa [heqm1] at h
      have hdiag_1_m1 : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img := by
        have hp := hH_mul (hH_mul hunip_nq hunip_nq) hNm1
        have hp_eq : ((!![1, -q; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) * !![1, -q; 0, 1] *
            !![1, -2 * q; 0, -1]) = !![1, 0; 0, -1] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring
        rwa [hp_eq] at hp
      have hm1_H : (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ∈ H_img := by
        have h := hdiag_H um1; rwa [hum1_val] at h
      have hnegI := hH_mul hm1_H hdiag_1_m1
      have hnegI_eq : ((!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) * !![1, 0; 0, -1]) = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
      rwa [hnegI_eq] at hnegI
    let S₀ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) := galoisTorsionRep (Ψ_ord 0) g_mix
    by_cases hS11 : S₀.val 1 1 = 0
    · exact hfrom_delta_zero S₀ (fun u ↦ by
        have : (S₀⁻¹).val = (galoisTorsionRep (Ψ_ord 0) g_mix⁻¹).val := by
          dsimp [S₀]; rw [map_inv]
        rw [this]; exact hH_conj_GQ g_mix (hdiag_H u)) hg01 hg10 hS11
    · by_cases hS00 : S₀.val 0 0 = 0
      · let S_inv : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) := galoisTorsionRep (Ψ_ord 0) g_mix⁻¹
        have hSinv_eq : S_inv.val = (S₀.det⁻¹ : (ZMod ℓ)ˣ).val • mat2Adj S₀.val := by
          have : S_inv = S₀⁻¹ := map_inv _ g_mix
          rw [this]; exact hGL_inv S₀
        exact hfrom_delta_zero S_inv
          (fun u ↦ by
            have : (S_inv⁻¹).val = (galoisTorsionRep (Ψ_ord 0) (g_mix⁻¹)⁻¹).val := by
              rw [show S_inv = galoisTorsionRep (Ψ_ord 0) g_mix⁻¹ from rfl, ← map_inv]
            rw [this]; exact hH_conj_GQ g_mix⁻¹ (hdiag_H u))
          (by
            rw [hSinv_eq]
            simp only [mat2Adj, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue,
              ite_true]
            exact mul_ne_zero (Units.ne_zero _) (neg_ne_zero.mpr hg01))
          (by
            rw [hSinv_eq]
            simp only [mat2Adj, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
              ite_true, ite_false, (by decide : (1 : Fin 2) ≠ 0)]
            exact mul_ne_zero (Units.ne_zero _) (neg_ne_zero.mpr hg10))
          (by
            rw [hSinv_eq]
            simp only [mat2Adj, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
              ite_false, (by decide : (1 : Fin 2) ≠ 0), hS00, mul_zero])
      · have hu_star_ne0 : (S₀.val 0 0 * S₀.val 1 1) * (S₀.val 0 1 * S₀.val 1 0)⁻¹ ≠ 0 :=
          mul_ne_zero (mul_ne_zero hS00 hS11) (inv_ne_zero (mul_ne_zero hg01 hg10))
        let u_star : (ZMod ℓ)ˣ := Units.mk0 _ hu_star_ne0
        have hu_star_ne1 : u_star.val - 1 ≠ 0 := by
          intro h0
          have heq1 : u_star.val = 1 := sub_eq_zero.mp h0
          dsimp [u_star] at heq1
          have hdet0 : S₀.val.det = 0 := by
            rw [Matrix.det_fin_two]
            have := (mul_inv_eq_one₀ (mul_ne_zero hg01 hg10)).mp heq1
            exact sub_eq_zero.mpr this
          exact S₀.det.ne_zero hdet0
        obtain ⟨τ_star, hτ_star_GK, hτ_star_mat⟩ := hdiag u_star
        let g₁ : GQ := g_mix * τ_star * g_mix⁻¹
        let S₁ : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) := galoisTorsionRep (Ψ_ord 0) g₁
        have hS₁_form : S₁.val = S₀.val * !![u_star.val, 0; 0, 1] * (S₀⁻¹).val := by
          dsimp [S₁, g₁, S₀]
          rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, hτ_star_mat]
        rw [hconj_formula S₀ u_star] at hS₁_form
        exact hfrom_delta_zero S₁
          (fun u ↦ by
            have : (S₁⁻¹).val = (galoisTorsionRep (Ψ_ord 0) g₁⁻¹).val := by
              dsimp [S₁]; rw [map_inv]
            rw [this]; exact hH_conj_GQ g₁ (hdiag_H u))
          (by
            rw [hS₁_form]
            simp only [Matrix.of_apply, Fin.isValue, ite_true]
            exact mul_ne_zero (Units.ne_zero _)
              (mul_ne_zero (by simpa using mul_ne_zero hS00 hg01) hu_star_ne1))
          (by
            rw [hS₁_form]
            simp only [Matrix.of_apply, ite_true, ite_false, (by decide : (1 : Fin 2) ≠ 0)]
            exact mul_ne_zero (Units.ne_zero _)
              (mul_ne_zero (mul_ne_zero hg10 hS11) hu_star_ne1))
          (by
            rw [hS₁_form]
            simp only [Matrix.of_apply, ite_false, (by decide : (1 : Fin 2) ≠ 0)]
            have hz : -S₀.val 0 1 * S₀.val 1 0 * u_star.val + S₀.val 0 0 * S₀.val 1 1 = 0 := by
              change -S₀.val 0 1 * S₀.val 1 0 *
                  ((S₀.val 0 0 * S₀.val 1 1) * (S₀.val 0 1 * S₀.val 1 0)⁻¹) +
                  S₀.val 0 0 * S₀.val 1 1 = 0
              have hp : S₀.val 0 1 * S₀.val 1 0 * (S₀.val 0 1 * S₀.val 1 0)⁻¹ = 1 :=
                mul_inv_cancel₀ (mul_ne_zero hg01 hg10)
              calc -S₀.val 0 1 * S₀.val 1 0 *
                    ((S₀.val 0 0 * S₀.val 1 1) * (S₀.val 0 1 * S₀.val 1 0)⁻¹) +
                    S₀.val 0 0 * S₀.val 1 1
                  = -(S₀.val 0 0 * S₀.val 1 1) *
                      (S₀.val 0 1 * S₀.val 1 0 * (S₀.val 0 1 * S₀.val 1 0)⁻¹) +
                    S₀.val 0 0 * S₀.val 1 1 := by ring
                _ = 0 := by rw [hp]; ring
            rw [hz, mul_zero])
  refine ⟨hspan_all, hneg1_GK, ?_⟩
  have h1p_unit : IsUnit ((1 : ℤ_[ℓ]) + (ℓ : ℤ_[ℓ])) :=
    padicInt_isUnit_of_toZModEllLvl_ne_zero (ℓ := ℓ) (by
      unfold toZModEllLvl; simp)
  obtain ⟨g_c, hg_c_in, hg_c_cyc⟩ := cyc_inertia_surjective ℓ h1p_unit.unit
  let τ_c : GQ := resQ ι g_c
  have hτ_c_GK : τ_c ∈ GK K_gauss := resQ_inertia_mem_GK_gauss hℓ2 ι hg_c_in
  obtain ⟨b_c, hb_c_mat⟩ := hinertia g_c hg_c_in
  have hcyc_gc : (cyc ℓ g_c).val = 1 + (ℓ : ℤ_[ℓ]) := by rw [hg_c_cyc]; rfl
  rw [hcyc_gc] at hb_c_mat
  have hrank1_comm : ∀ (τ : GQ) (m b : ℤ_[ℓ]) (hu_m : IsUnit (1 + m))
      (hτ_mat : padicTorsionMat Ψ_ord hcompat τ = !![1 + m, b; 0, 1]) (σ : GQ),
      let S := padicTorsionMat Ψ_ord hcompat σ
      let γ := τ * σ * τ⁻¹ * σ⁻¹
      (padicTorsionMat Ψ_ord hcompat γ).det = 1 ∧
      ((padicTorsionMat Ψ_ord hcompat γ).trace - 2) * ((1 + m) * S.det) =
        b ^ 2 * (S 1 0) ^ 2 - m * b * (S 1 1 - S 0 0) * (S 1 0) - m ^ 2 * (S 0 1) * (S 1 0) := by
    intro τ m b hu_m hτ_mat σ S γ
    have hdet_γ : (padicTorsionMat Ψ_ord hcompat γ).det = 1 := by
      rw [(det_and_trace_padicTorsionMat Ψ_ord Ψ_ord hcompat hcompat γ).1]
      dsimp [γ]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      have hcomm_u : cycQ ℓ τ * cycQ ℓ σ * (cycQ ℓ τ)⁻¹ * (cycQ ℓ σ)⁻¹ = 1 := by
        rw [mul_right_comm (cycQ ℓ τ) (cycQ ℓ σ) (cycQ ℓ τ)⁻¹, mul_inv_cancel,
          one_mul, mul_inv_cancel]
      rw [hcomm_u, Units.val_one]
    refine ⟨hdet_γ, ?_⟩
    have hS_det_unit : IsUnit S.det := by
      dsimp [S]
      rw [(det_and_trace_padicTorsionMat Ψ_ord Ψ_ord hcompat hcompat σ).1]
      exact (cycQ ℓ σ).isUnit
    let u_m : ℤ_[ℓ]ˣ := hu_m.unit
    let u_S : ℤ_[ℓ]ˣ := hS_det_unit.unit
    have hu_m_val : (u_m : ℤ_[ℓ]) = 1 + m := IsUnit.unit_spec hu_m
    have hu_S_val : (u_S : ℤ_[ℓ]) = S.det := IsUnit.unit_spec hS_det_unit
    have hum_mul : ((u_m⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (1 + m) = 1 := by
      rw [← hu_m_val]; exact Units.inv_mul u_m
    have huS_mul : ((u_S⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * S.det = 1 := by
      rw [← hu_S_val]; exact Units.inv_mul u_S
    have hτ_inv : padicTorsionMat Ψ_ord hcompat τ⁻¹ =
        ((u_m⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • mat2Adj !![1 + m, b; 0, 1] := by
      have hmul : padicTorsionMat Ψ_ord hcompat τ * padicTorsionMat Ψ_ord hcompat τ⁻¹ = 1 := by
        rw [← padicTorsionMat_mul, mul_inv_cancel, padicTorsionMat_one]
      have hd_τ : ((u_m⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (!![1 + m, b; 0, 1] :
          Matrix (Fin 2) (Fin 2) ℤ_[ℓ]).det = 1 := by
        rw [Matrix.det_fin_two]; simpa using hum_mul
      have hleft := mat2_smul_adj_mul !![1 + m, b; 0, 1] _ hd_τ
      rw [hτ_mat] at hmul
      calc padicTorsionMat Ψ_ord hcompat τ⁻¹
          = ((((u_m⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • mat2Adj !![1 + m, b; 0, 1]) * !![1 + m, b; 0, 1]) *
              padicTorsionMat Ψ_ord hcompat τ⁻¹ := by rw [hleft, Matrix.one_mul]
        _ = ((u_m⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • mat2Adj !![1 + m, b; 0, 1] := by
            rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
    have hσ_inv : padicTorsionMat Ψ_ord hcompat σ⁻¹ =
        ((u_S⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • mat2Adj S := by
      have hmul : S * padicTorsionMat Ψ_ord hcompat σ⁻¹ = 1 := by
        dsimp [S]; rw [← padicTorsionMat_mul, mul_inv_cancel, padicTorsionMat_one]
      have hleft := mat2_smul_adj_mul S _ huS_mul
      calc padicTorsionMat Ψ_ord hcompat σ⁻¹
          = ((((u_S⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • mat2Adj S) * S) *
              padicTorsionMat Ψ_ord hcompat σ⁻¹ := by rw [hleft, Matrix.one_mul]
        _ = ((u_S⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • mat2Adj S := by
            rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
    have hγ_mat : padicTorsionMat Ψ_ord hcompat γ =
        !![1 + m, b; 0, 1] * S * (((u_m⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • mat2Adj !![1 + m, b; 0, 1]) *
          (((u_S⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • mat2Adj S) := by
      dsimp [γ, S]
      rw [padicTorsionMat_mul, padicTorsionMat_mul, padicTorsionMat_mul,
        hτ_mat, hτ_inv, hσ_inv]
    have hS_det_exp : S.det = S 0 0 * S 1 1 - S 0 1 * S 1 0 := Matrix.det_fin_two S
    let tr_num : ℤ_[ℓ] :=
      (((1 + m) * S 0 0 + b * S 1 0) * S 1 1 +
       (((1 + m) * S 0 0 + b * S 1 0) * -b + ((1 + m) * S 0 1 + b * S 1 1) * (1 + m)) * -S 1 0) +
      (S 1 0 * -S 0 1 + (S 1 0 * -b + S 1 1 * (1 + m)) * S 0 0)
    have htr_eq : (padicTorsionMat Ψ_ord hcompat γ).trace =
        ((u_S⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (((u_m⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * tr_num) := by
      rw [hγ_mat, Matrix.trace_fin_two]
      simp only [tr_num, mat2Adj, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ite_true, ite_false,
        (by decide : (1 : Fin 2) ≠ 0)]
      ring
    rw [htr_eq]
    calc ((((u_S⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (((u_m⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * tr_num)) - 2) *
          ((1 + m) * S.det)
        = (((u_m⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (1 + m)) * (((u_S⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * S.det) * tr_num -
          2 * ((1 + m) * S.det) := by ring
      _ = b ^ 2 * (S 1 0) ^ 2 - m * b * (S 1 1 - S 0 0) * (S 1 0) - m ^ 2 * (S 0 1) * (S 1 0) := by
          rw [hum_mul, huS_mul, one_mul, one_mul, hS_det_exp]
          dsimp [tr_num]
          ring
  by_cases hbc0 : toZModEllLvl ℓ 0 b_c ≠ 0
  · let geom_s : ℕ → ℤ_[ℓ] := fun k ↦ ∑ j ∈ Finset.range k, (1 + (ℓ : ℤ_[ℓ])) ^ j
    have hpow_mat : ∀ k : ℕ, padicTorsionMat Ψ_ord hcompat (τ_c ^ k) =
        !![(1 + (ℓ : ℤ_[ℓ])) ^ k, b_c * geom_s k; 0, 1] := by
      intro k; induction k with
      | zero =>
        rw [pow_zero, padicTorsionMat_one]
        ext i j; fin_cases i <;> fin_cases j <;> simp [geom_s]
      | succ k ih =>
        rw [pow_succ, padicTorsionMat_mul, ih, hb_c_mat]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [geom_s, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, Finset.sum_range_succ]
        ring
    have hgeom_mod_ell2 : ∃ g₁ : ℤ_[ℓ], geom_s ℓ = (ℓ : ℤ_[ℓ]) * g₁ ∧
        toZModEllLvl ℓ 0 g₁ = 1 := by
      have hterm : ∀ j : ℕ, ∃ r_j : ℤ_[ℓ],
          (1 + (ℓ : ℤ_[ℓ])) ^ j = 1 + (j : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) + (ℓ : ℤ_[ℓ]) ^ 2 * r_j := by
        intro j; induction j with
        | zero => exact ⟨0, by simp⟩
        | succ j ih =>
          obtain ⟨r_j, hr_j⟩ := ih
          refine ⟨(j : ℤ_[ℓ]) + r_j * (1 + (ℓ : ℤ_[ℓ])), ?_⟩
          rw [pow_succ, hr_j, Nat.cast_add, Nat.cast_one]; ring
      choose r_fn hr_fn using hterm
      have hsum_j : 2 * (∑ j ∈ Finset.range ℓ, j) = ℓ * (ℓ - 1) := by
        have := Finset.sum_range_id_mul_two ℓ
        omega
      obtain ⟨h_half, hh_half⟩ : 2 ∣ ℓ - 1 := by
        rcases Nat.even_or_odd' ℓ with ⟨k, rfl | rfl⟩
        · exfalso; exact hℓ2 (hℓp.even_iff.mp (even_two_mul k))
        · exact ⟨k, by omega⟩
      have hsum_j_eq : ∑ j ∈ Finset.range ℓ, j = ℓ * h_half := by
        have : 2 * (∑ j ∈ Finset.range ℓ, j) = 2 * (ℓ * h_half) := by
          rw [hsum_j, hh_half]; ring
        omega
      refine ⟨1 + (ℓ : ℤ_[ℓ]) * ((h_half : ℤ_[ℓ]) + ∑ j ∈ Finset.range ℓ, r_fn j), ?_, ?_⟩
      · dsimp [geom_s]
        calc ∑ j ∈ Finset.range ℓ, (1 + (ℓ : ℤ_[ℓ])) ^ j
            = ∑ j ∈ Finset.range ℓ,
                (1 + (j : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) + (ℓ : ℤ_[ℓ]) ^ 2 * r_fn j) :=
              Finset.sum_congr rfl fun j _ ↦ hr_fn j
          _ = (ℓ : ℤ_[ℓ]) + (↑(∑ j ∈ Finset.range ℓ, j) : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) +
                (ℓ : ℤ_[ℓ]) ^ 2 * ∑ j ∈ Finset.range ℓ, r_fn j := by
              simp [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          _ = (ℓ : ℤ_[ℓ]) * (1 + (ℓ : ℤ_[ℓ]) * ((h_half : ℤ_[ℓ]) + ∑ j ∈ Finset.range ℓ, r_fn j)) := by
              rw [hsum_j_eq, Nat.cast_mul]; ring
      · unfold toZModEllLvl
        simp
    obtain ⟨g₁, hg₁_eq, hg₁_mod⟩ := hgeom_mod_ell2
    let m_ℓ : ℤ_[ℓ] := (1 + (ℓ : ℤ_[ℓ])) ^ ℓ - 1
    let b_ℓ : ℤ_[ℓ] := b_c * geom_s ℓ
    have hm_ℓ_eq : m_ℓ = (ℓ : ℤ_[ℓ]) ^ 2 * g₁ := by
      have hmul : geom_s ℓ * ((1 + (ℓ : ℤ_[ℓ])) - 1) = (1 + (ℓ : ℤ_[ℓ])) ^ ℓ - 1 :=
        geom_sum_mul (1 + (ℓ : ℤ_[ℓ])) ℓ
      dsimp [m_ℓ]
      rw [← hmul, add_sub_cancel_left, hg₁_eq]
      ring
    have hb_ℓ_eq : b_ℓ = (ℓ : ℤ_[ℓ]) * (b_c * g₁) := by
      dsimp [b_ℓ]; rw [hg₁_eq]; ring
    let γ_hyp : GQ := (τ_c ^ ℓ) * σ₁ * (τ_c ^ ℓ)⁻¹ * σ₁⁻¹
    have hγ_GK : γ_hyp ∈ GK K_gauss := by
      have hassoc_γ : γ_hyp = (τ_c ^ ℓ) * (σ₁ * (τ_c ^ ℓ)⁻¹ * σ₁⁻¹) := by
        dsimp [γ_hyp]; simp only [mul_assoc]
      rw [hassoc_γ]
      exact (GK K_gauss).mul_mem ((GK K_gauss).pow_mem hτ_c_GK ℓ)
        (normal_GK_gauss.conj_mem (τ_c ^ ℓ)⁻¹ ((GK K_gauss).inv_mem ((GK K_gauss).pow_mem hτ_c_GK ℓ)) σ₁)
    have hτℓ_mod1 : (galoisTorsionRep (Ψ_ord 0) (τ_c ^ ℓ)).val = 1 := by
      ext i j
      rw [← toZModEllLvl_padicTorsionMat Ψ_ord hcompat (τ_c ^ ℓ) 0, hpow_mat ℓ]
      have hm0 : toZModEllLvl ℓ 0 (1 + m_ℓ) = 1 := by
        rw [hm_ℓ_eq]; unfold toZModEllLvl; simp
      have hb0 : toZModEllLvl ℓ 0 b_ℓ = 0 := by
        rw [hb_ℓ_eq]; unfold toZModEllLvl; simp
      have h1m : (1 + (ℓ : ℤ_[ℓ])) ^ ℓ = 1 + m_ℓ := by dsimp [m_ℓ]; ring
      rw [h1m]
      fin_cases i <;> fin_cases j <;> simp [hm0, hb0, b_ℓ]
    have hγ_mod1 : (galoisTorsionRep (Ψ_ord 0) γ_hyp).val = 1 := by
      dsimp [γ_hyp]
      have hτℓ_unit1 : galoisTorsionRep (Ψ_ord 0) (τ_c ^ ℓ) = 1 := Units.ext hτℓ_mod1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hτℓ_unit1, inv_one, one_mul, mul_one,
        mul_inv_cancel]
      rfl
    have h1mℓ_unit : IsUnit (1 + m_ℓ) := by
      have : 1 + m_ℓ = (1 + (ℓ : ℤ_[ℓ])) ^ ℓ := by dsimp [m_ℓ]; ring
      rw [this]; exact h1p_unit.pow ℓ
    have hτℓ_mat' : padicTorsionMat Ψ_ord hcompat (τ_c ^ ℓ) = !![1 + m_ℓ, b_ℓ; 0, 1] := by
      rw [hpow_mat ℓ]; congr 1; dsimp [m_ℓ, b_ℓ]; ext i j; fin_cases i <;> fin_cases j <;> simp
    obtain ⟨hγ_det1, hγ_tr_eq⟩ := hrank1_comm (τ_c ^ ℓ) m_ℓ b_ℓ h1mℓ_unit hτℓ_mat' σ₁
    have hγ_tr_ne2 : (padicTorsionMat Ψ_ord hcompat γ_hyp).trace ≠ 2 := by
      intro htr2
      rw [htr2, sub_self, zero_mul] at hγ_tr_eq
      set S₁ := padicTorsionMat Ψ_ord hcompat σ₁
      have hfac : b_ℓ ^ 2 * (S₁ 1 0) ^ 2 - m_ℓ * b_ℓ * (S₁ 1 1 - S₁ 0 0) * (S₁ 1 0) -
          m_ℓ ^ 2 * (S₁ 0 1) * (S₁ 1 0) =
          (ℓ : ℤ_[ℓ]) ^ 2 * ((b_c * g₁ * S₁ 1 0) ^ 2 -
            (ℓ : ℤ_[ℓ]) * (g₁ ^ 2 * b_c * (S₁ 1 1 - S₁ 0 0) * S₁ 1 0 +
              (ℓ : ℤ_[ℓ]) * g₁ ^ 2 * S₁ 0 1 * S₁ 1 0)) := by
        rw [hm_ℓ_eq, hb_ℓ_eq]; ring
      rw [hfac] at hγ_tr_eq
      have hℓ_ne0_zp : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.ne_zero
      have hinner0 : (b_c * g₁ * S₁ 1 0) ^ 2 -
          (ℓ : ℤ_[ℓ]) * (g₁ ^ 2 * b_c * (S₁ 1 1 - S₁ 0 0) * S₁ 1 0 +
            (ℓ : ℤ_[ℓ]) * g₁ ^ 2 * S₁ 0 1 * S₁ 1 0) = 0 :=
        (mul_eq_zero.mp hγ_tr_eq.symm).resolve_left (pow_ne_zero 2 hℓ_ne0_zp)
      have hmod0 := congrArg (toZModEllLvl ℓ 0) hinner0
      have hℓ_mod0 : toZModEllLvl ℓ 0 (ℓ : ℤ_[ℓ]) = 0 := by unfold toZModEllLvl; simp
      have hS10_mod : toZModEllLvl ℓ 0 (S₁ 1 0) =
          (galoisTorsionRep (Ψ_ord 0) σ₁).val 1 0 :=
        toZModEllLvl_padicTorsionMat Ψ_ord hcompat σ₁ 0 1 0
      simp only [map_sub, map_pow, map_mul, map_zero, hg₁_mod, mul_one, hℓ_mod0, zero_mul,
        sub_zero, hS10_mod] at hmod0
      exact pow_ne_zero 2 (mul_ne_zero hbc0 hσ₁_10) hmod0
    exact ⟨γ_hyp, hγ_GK, hγ_mod1, hγ_det1, hγ_tr_ne2,
      padicTorsionMat_trace_ne_neg_two_of_mod_one hℓ5 Ψ_ord hcompat hγ_mod1⟩
  · push Not at hbc0
    have hbc_dvd : ∃ b'_c : ℤ_[ℓ], b_c = (ℓ : ℤ_[ℓ]) * b'_c := by
      have hker : b_c ∈ RingHom.ker (PadicInt.toZModPow 1 : ℤ_[ℓ] →+* ZMod (ℓ ^ 1)) := by
        rw [RingHom.mem_ker]
        have h0' : ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ 0)) (ZMod (ellLvl ℓ 0))
            (PadicInt.toZModPow 1 b_c) = 0 := hbc0
        have hinj : Function.Injective
            (ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ 0)) (ZMod (ellLvl ℓ 0))) := by
          intro x y hxy
          have hback := congrArg (ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ 0).symm) (ZMod (ℓ ^ 1))) hxy
          simpa only [← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_self,
            RingHom.id_apply] using hback
        exact hinj (h0'.trans (map_zero _).symm)
      rw [PadicInt.ker_toZModPow 1, pow_one, Ideal.mem_span_singleton] at hker
      exact hker
    obtain ⟨b'_c, hb'_c⟩ := hbc_dvd
    have : IsDomain (ZMod (ellLvl ℓ 0)) := inferInstanceAs (IsDomain (ZMod ℓ))
    obtain ⟨σ_S, hM10, hM_quad⟩ :=
      exists_group_elem_quad_ne_zero (R := ZMod (ellLvl ℓ 0)) (galoisTorsionRep (Ψ_ord 0))
        (toZModEllLvl ℓ 0 b'_c) hτ₂_mat hσ₁_10 hσ₂_01
    let γ_hyp : GQ := τ_c * σ_S * τ_c⁻¹ * σ_S⁻¹
    have hγ_GK : γ_hyp ∈ GK K_gauss := by
      have hassoc_γ : γ_hyp = τ_c * (σ_S * τ_c⁻¹ * σ_S⁻¹) := by
        dsimp [γ_hyp]; simp only [mul_assoc]
      rw [hassoc_γ]
      exact (GK K_gauss).mul_mem hτ_c_GK
        (normal_GK_gauss.conj_mem τ_c⁻¹ ((GK K_gauss).inv_mem hτ_c_GK) σ_S)
    have hτc_mod1 : (galoisTorsionRep (Ψ_ord 0) τ_c).val = 1 := by
      ext i j
      rw [← toZModEllLvl_padicTorsionMat Ψ_ord hcompat τ_c 0, hb_c_mat]
      have h1p0 : toZModEllLvl ℓ 0 (1 + (ℓ : ℤ_[ℓ])) = 1 := by
        unfold toZModEllLvl
        rw [RingHom.comp_apply, map_add, map_one, map_natCast,
          show (ℓ : ZMod (ℓ ^ 1)) = 0 by rw [pow_one, ZMod.natCast_self], add_zero, map_one]
      fin_cases i <;> fin_cases j <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      · rw [Matrix.one_apply_eq]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, h1p0]
      · rw [Matrix.one_apply_ne (by decide)]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, hbc0]
      · rw [Matrix.one_apply_ne (by decide)]
        simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, map_zero]
      · rw [Matrix.one_apply_eq]
        simp only [Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, map_one]
    have hγ_mod1 : (galoisTorsionRep (Ψ_ord 0) γ_hyp).val = 1 := by
      dsimp [γ_hyp]
      have hτc_unit1 : galoisTorsionRep (Ψ_ord 0) τ_c = 1 := Units.ext hτc_mod1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hτc_unit1, inv_one, one_mul, mul_one,
        mul_inv_cancel]
      rfl
    obtain ⟨hγ_det1, hγ_tr_eq⟩ := hrank1_comm τ_c (ℓ : ℤ_[ℓ]) b_c h1p_unit hb_c_mat σ_S
    have hγ_tr_ne2 : (padicTorsionMat Ψ_ord hcompat γ_hyp).trace ≠ 2 := by
      intro htr2
      rw [htr2, sub_self, zero_mul] at hγ_tr_eq
      let S := padicTorsionMat Ψ_ord hcompat σ_S
      have hfac : b_c ^ 2 * (S 1 0) ^ 2 - (ℓ : ℤ_[ℓ]) * b_c * (S 1 1 - S 0 0) * (S 1 0) -
          (ℓ : ℤ_[ℓ]) ^ 2 * (S 0 1) * (S 1 0) =
          (ℓ : ℤ_[ℓ]) ^ 2 * (S 1 0 * (b'_c ^ 2 * S 1 0 - b'_c * (S 1 1 - S 0 0) - S 0 1)) := by
        dsimp only [S]; rw [hb'_c]; ring
      change 0 = b_c ^ 2 * (S 1 0) ^ 2 - (ℓ : ℤ_[ℓ]) * b_c * (S 1 1 - S 0 0) * (S 1 0) -
          (ℓ : ℤ_[ℓ]) ^ 2 * (S 0 1) * (S 1 0) at hγ_tr_eq
      rw [hfac] at hγ_tr_eq
      have hℓ_ne0_zp : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.ne_zero
      have hinner0 : S 1 0 * (b'_c ^ 2 * S 1 0 - b'_c * (S 1 1 - S 0 0) - S 0 1) = 0 :=
        (mul_eq_zero.mp hγ_tr_eq.symm).resolve_left (pow_ne_zero 2 hℓ_ne0_zp)
      exact padicTorsionMat_quad_ne_zero_of_mod Ψ_ord hcompat σ_S b'_c hM10 hM_quad hinner0
    exact ⟨γ_hyp, hγ_GK, hγ_mod1, hγ_det1, hγ_tr_ne2,
      padicTorsionMat_trace_ne_neg_two_of_mod_one hℓ5 Ψ_ord hcompat hγ_mod1⟩

end FormalDiskAndOrdinaryCriterion

/-! ## Section 3: Analytic Division-Polynomial Bridge and Supersingular Local Inertia -/

section AnalyticDivisionPolynomialBridge

private lemma not_mem_periodLattice_real_small {ω₁ : ℝ} (hω₁ : 0 < ω₁)
    (τ : UpperHalfPlane) {r : ℝ} (hr0 : r ≠ 0) (hr1 : |r| < 1) :
    (r : ℂ) * (ω₁ : ℂ) ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
  rintro ⟨a₁, a₂, heq⟩
  have him := congrArg Complex.im heq
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
    Complex.ofReal_im, Complex.ofReal_re, mul_zero, add_zero, zero_mul, zero_add] at him
  have hτ_im : (τ : ℂ).im = τ.im := rfl
  rw [hτ_im] at him
  have ha₂0 : (a₂ : ℝ) = 0 :=
    (mul_eq_zero.mp him.symm).resolve_right (mul_pos hω₁ τ.im_pos).ne'
  have ha₂ : a₂ = 0 := Int.cast_eq_zero.mp ha₂0
  subst ha₂
  have hre := congrArg Complex.re heq
  simp only [Int.cast_zero, zero_mul, add_zero, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero] at hre
  have hr_eq : r = (a₁ : ℝ) := mul_right_cancel₀ hω₁.ne' hre
  rw [hr_eq] at hr0 hr1
  have ha₁_ne : a₁ ≠ 0 := fun h ↦ hr0 (by simp [h])
  have hk1 : (1 : ℝ) ≤ |(a₁ : ℝ)| := by
    have hk_abs : 1 ≤ a₁.natAbs := Int.natAbs_pos.mpr ha₁_ne
    have hcast : ((a₁.natAbs : ℕ) : ℝ) = |(a₁ : ℝ)| := by simp
    rw [← hcast]; exact_mod_cast hk_abs
  linarith

/-- **Unconditional Riemann–Weierstrass Three-Term Sigma Identity**:
For every `u, v, w : ℂ`,
`σ(u + v) σ(u - v) σ(w)² - σ(u + w) σ(u - w) σ(v)² + σ(v + w) σ(v - w) σ(u)² = 0`. -/
theorem riemann_sigmaE_three_term {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (u v w : ℂ) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    sigmaE ω₁ q (u + v) * sigmaE ω₁ q (u - v) * sigmaE ω₁ q w ^ 2 -
      sigmaE ω₁ q (u + w) * sigmaE ω₁ q (u - w) * sigmaE ω₁ q v ^ 2 +
      sigmaE ω₁ q (v + w) * sigmaE ω₁ q (v - w) * sigmaE ω₁ q u ^ 2 = 0 := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hgen : ∀ (u' v' w' : ℂ),
      u' ∉ Λ → v' ∉ Λ → w' ∉ Λ →
      u' + v' ∉ Λ → u' - v' ∉ Λ →
      u' + w' ∉ Λ → u' - w' ∉ Λ →
      v' + w' ∉ Λ → v' - w' ∉ Λ →
      sigmaE ω₁ q (u' + v') * sigmaE ω₁ q (u' - v') * sigmaE ω₁ q w' ^ 2 -
        sigmaE ω₁ q (u' + w') * sigmaE ω₁ q (u' - w') * sigmaE ω₁ q v' ^ 2 +
        sigmaE ω₁ q (v' + w') * sigmaE ω₁ q (v' - w') * sigmaE ω₁ q u' ^ 2 = 0 := by
    intro u' v' w' hu hv hw huv_a huv_s huw_a huw_s hvw_a hvw_s
    have h1 := sigmaE_add_mul_sub hω₁ τ hu hv huv_a huv_s
    have h2 := sigmaE_add_mul_sub hω₁ τ hu hw huw_a huw_s
    have h3 := sigmaE_add_mul_sub hω₁ τ hv hw hvw_a hvw_s
    dsimp only at h1 h2 h3
    change _ = -(XE ω₁ q u' - XE ω₁ q v') * sigmaE ω₁ q u' ^ 2 * sigmaE ω₁ q v' ^ 2 at h1
    change _ = -(XE ω₁ q u' - XE ω₁ q w') * sigmaE ω₁ q u' ^ 2 * sigmaE ω₁ q w' ^ 2 at h2
    change _ = -(XE ω₁ q v' - XE ω₁ q w') * sigmaE ω₁ q v' ^ 2 * sigmaE ω₁ q w' ^ 2 at h3
    rw [h1, h2, h3]
    ring
  let base : Fin 9 → ℂ := ![u, v, w, u + v, u - v, u + w, u - w, v + w, v - w]
  let slope : Fin 9 → ℤ := ![1, 2, 5, 3, -1, 6, -4, 7, -3]
  have hslope_ne : ∀ i : Fin 9, slope i ≠ 0 := by
    intro i; fin_cases i <;> decide
  have hslope_bdd : ∀ i : Fin 9, |(slope i : ℝ)| ≤ 7 := by
    intro i; fin_cases i <;> norm_num [slope]
  have hex_good : ∀ k : ℕ, ∃ j : Fin 10,
      ∀ i : Fin 9,
        base i +
          (((slope i : ℝ) * (((j.1 + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * 100)) : ℝ) : ℂ) *
            (ω₁ : ℂ) ∉ Λ := by
    intro k
    let δ : ℝ := 1 / (((k + 1 : ℕ) : ℝ) * 100)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 100 := by
      dsimp [δ]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    by_contra! hbad
    choose f_bad hf_bad using hbad
    have hnot_inj : ¬ Function.Injective f_bad := fun hinj ↦ by
      have hle := Fintype.card_le_of_injective f_bad hinj
      simp at hle
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨j₁, j₂, hfeq, hj_ne⟩ := hnot_inj
    set i₀ := f_bad j₁
    have hmem₁ : base i₀ + (((slope i₀ : ℝ) * (((j₁.1 + 1 : ℕ) : ℝ) * δ) : ℝ) : ℂ) * (ω₁ : ℂ) ∈ Λ := by
      simpa [δ, div_eq_mul_inv, mul_assoc] using hf_bad j₁
    have hmem₂ : base i₀ + (((slope i₀ : ℝ) * (((j₂.1 + 1 : ℕ) : ℝ) * δ) : ℝ) : ℂ) * (ω₁ : ℂ) ∈ Λ := by
      have h := hf_bad j₂
      rw [← hfeq] at h
      simpa [δ, div_eq_mul_inv, mul_assoc] using h
    have hdiff_Λ := sub_mem_periodLattice hmem₁ hmem₂
    let r : ℝ := (slope i₀ : ℝ) * (((j₁.1 : ℝ) - (j₂.1 : ℝ)) * δ)
    have hdiff_eq : (base i₀ + (((slope i₀ : ℝ) * (((j₁.1 + 1 : ℕ) : ℝ) * δ) : ℝ) : ℂ) * (ω₁ : ℂ)) -
        (base i₀ + (((slope i₀ : ℝ) * (((j₂.1 + 1 : ℕ) : ℝ) * δ) : ℝ) : ℂ) * (ω₁ : ℂ)) =
        (r : ℂ) * (ω₁ : ℂ) := by
      dsimp [r]; push_cast; ring
    rw [hdiff_eq] at hdiff_Λ
    have hr0 : r ≠ 0 := by
      dsimp [r]
      refine mul_ne_zero (Int.cast_ne_zero.mpr (hslope_ne i₀)) (mul_ne_zero ?_ hδ_pos.ne')
      intro h0
      apply hj_ne
      apply Fin.ext
      have : (j₁.1 : ℝ) = (j₂.1 : ℝ) := sub_eq_zero.mp h0
      exact_mod_cast this
    have hr1 : |r| < 1 := by
      dsimp [r]
      rw [abs_mul, abs_mul, abs_of_pos hδ_pos]
      have hj_diff : |(j₁.1 : ℝ) - (j₂.1 : ℝ)| ≤ 9 := by
        have h1 : (j₁.1 : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ j₁.2
        have h2 : (j₂.1 : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ j₂.2
        have h3 : (0 : ℝ) ≤ (j₁.1 : ℝ) := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ (j₂.1 : ℝ) := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> linarith
      calc |(slope i₀ : ℝ)| * (|(j₁.1 : ℝ) - (j₂.1 : ℝ)| * δ)
          ≤ 7 * (9 * (1 / 100)) :=
            mul_le_of_le_of_le (abs_nonneg _) (by positivity) (hslope_bdd i₀)
              (mul_le_of_le_of_le (abs_nonneg _) hδ_pos.le hj_diff hδ_le)
        _ < 1 := by norm_num
    exact not_mem_periodLattice_real_small hω₁ τ hr0 hr1 hdiff_Λ
  choose j_seq hj_seq using hex_good
  let t_seq (k : ℕ) : ℝ := (((j_seq k).1 + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * 100)
  have ht_lim : Filter.Tendsto (fun k : ℕ ↦ (t_seq k : ℂ)) Filter.atTop (nhds 0) := by
    have hr_lim : Filter.Tendsto t_seq Filter.atTop (nhds 0) := by
      refine squeeze_zero (g := fun k : ℕ ↦ (10 : ℝ) / (((k + 1 : ℕ) : ℝ) * 100))
        (fun k ↦ by dsimp [t_seq]; positivity) (fun k ↦ ?_) ?_
      · dsimp [t_seq]
        have hj_le : (((j_seq k).1 + 1 : ℕ) : ℝ) ≤ 10 := by
          exact_mod_cast (j_seq k).2
        exact div_le_div_of_nonneg_right hj_le (by positivity)
      · have h1 : Filter.Tendsto (fun k : ℕ ↦ (10 : ℝ) / (((k + 1 : ℕ) : ℝ) * 100))
            Filter.atTop (nhds 0) := by
          have hinv : Filter.Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹)
              Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
          have hconst := hinv.const_mul ((10 : ℝ) / 100)
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hconst
        exact h1
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hr_lim
  let u_seq (k : ℕ) : ℂ := u + (t_seq k : ℂ) * (ω₁ : ℂ)
  let v_seq (k : ℕ) : ℂ := v + 2 * (t_seq k : ℂ) * (ω₁ : ℂ)
  let w_seq (k : ℕ) : ℂ := w + 5 * (t_seq k : ℂ) * (ω₁ : ℂ)
  let F_lhs (u' v' w' : ℂ) : ℂ :=
    sigmaE ω₁ q (u' + v') * sigmaE ω₁ q (u' - v') * sigmaE ω₁ q w' ^ 2 -
      sigmaE ω₁ q (u' + w') * sigmaE ω₁ q (u' - w') * sigmaE ω₁ q v' ^ 2 +
      sigmaE ω₁ q (v' + w') * sigmaE ω₁ q (v' - w') * sigmaE ω₁ q u' ^ 2
  have hzero_seq : ∀ k : ℕ, F_lhs (u_seq k) (v_seq k) (w_seq k) = 0 := by
    intro k
    have hk := hj_seq k
    refine hgen (u_seq k) (v_seq k) (w_seq k) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have he : u_seq k = base 0 + (((slope 0 : ℝ) * t_seq k : ℝ) : ℂ) * (ω₁ : ℂ) := by
        dsimp [u_seq, base, slope]; push_cast; ring
      rw [he]; exact hk 0
    · have he : v_seq k = base 1 + (((slope 1 : ℝ) * t_seq k : ℝ) : ℂ) * (ω₁ : ℂ) := by
        dsimp [v_seq, base, slope]; push_cast; ring
      rw [he]; exact hk 1
    · have he : w_seq k = base 2 + (((slope 2 : ℝ) * t_seq k : ℝ) : ℂ) * (ω₁ : ℂ) := by
        dsimp [w_seq, base, slope]; push_cast; ring
      rw [he]; exact hk 2
    · have he : u_seq k + v_seq k = base 3 + (((slope 3 : ℝ) * t_seq k : ℝ) : ℂ) * (ω₁ : ℂ) := by
        dsimp [u_seq, v_seq, base, slope]; push_cast; ring
      rw [he]; exact hk 3
    · have he : u_seq k - v_seq k = base 4 + (((slope 4 : ℝ) * t_seq k : ℝ) : ℂ) * (ω₁ : ℂ) := by
        dsimp [u_seq, v_seq, base, slope]; push_cast; ring
      rw [he]; exact hk 4
    · have he : u_seq k + w_seq k = base 5 + (((slope 5 : ℝ) * t_seq k : ℝ) : ℂ) * (ω₁ : ℂ) := by
        dsimp [u_seq, w_seq, base, slope]; push_cast; ring
      rw [he]; exact hk 5
    · have he : u_seq k - w_seq k = base 6 + (((slope 6 : ℝ) * t_seq k : ℝ) : ℂ) * (ω₁ : ℂ) := by
        dsimp [u_seq, w_seq, base, slope]; push_cast; ring
      rw [he]; exact hk 6
    · have he : v_seq k + w_seq k = base 7 + (((slope 7 : ℝ) * t_seq k : ℝ) : ℂ) * (ω₁ : ℂ) := by
        dsimp [v_seq, w_seq, base, slope]; push_cast; ring
      rw [he]; exact hk 7
    · have he : v_seq k - w_seq k = base 8 + (((slope 8 : ℝ) * t_seq k : ℝ) : ℂ) * (ω₁ : ℂ) := by
        dsimp [v_seq, w_seq, base, slope]; push_cast; ring
      rw [he]; exact hk 8
  have hsig_cont : Continuous (sigmaE ω₁ q) := (differentiable_sigmaE ω₁ hq1).continuous
  have hcont_t : Continuous (fun z : ℂ ↦
      F_lhs (u + z * (ω₁ : ℂ)) (v + 2 * z * (ω₁ : ℂ)) (w + 5 * z * (ω₁ : ℂ))) := by
    dsimp only [F_lhs]
    fun_prop
  have hlim : Filter.Tendsto (fun k : ℕ ↦ F_lhs (u_seq k) (v_seq k) (w_seq k))
      Filter.atTop (nhds (F_lhs u v w)) := by
    have hc := (hcont_t.tendsto 0).comp ht_lim
    simpa [Function.comp_def, u_seq, v_seq, w_seq] using hc
  have hlim0 : Filter.Tendsto (fun k : ℕ ↦ F_lhs (u_seq k) (v_seq k) (w_seq k))
      Filter.atTop (nhds 0) := by
    simpa only [hzero_seq] using tendsto_const_nhds
  exact tendsto_nhds_unique hlim hlim0

/-- Pointwise duplication coordinates `(XE(2z), YE(2z))` and vanishings at `2`-torsion points. -/
private lemma analytic_double_coords_and_two_torsion
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
    [(shortWeierstrassCurve A B).IsElliptic]
    (hA : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
    (hB : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B)
    {z : ℂ} (hz : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    (2 * z ∈ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) → YE ω₁ q z = 0) ∧
    (2 * z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) →
      YE ω₁ q z ≠ 0 ∧
      XE ω₁ q (2 * z) = ((3 * XE ω₁ q z ^ 2 + A) / (2 * YE ω₁ q z)) ^ 2 - 2 * XE ω₁ q z ∧
      YE ω₁ q (2 * z) =
        -(((3 * XE ω₁ q z ^ 2 + A) / (2 * YE ω₁ q z)) * (XE ω₁ q (2 * z) - XE ω₁ q z) +
          YE ω₁ q z)) := by
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  obtain ⟨hns₁, hpt₁⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA hB hz
  refine ⟨fun h2z ↦ ?_, fun h2z ↦ ?_⟩
  · have h2pt : ellipticParamPoint hω₁ τ hA hB ((2 : ℕ) * z) = 0 := by
      rw [Nat.cast_ofNat]; exact (ellipticParamPoint_eq_zero_iff hω₁ τ hA hB (2 * z)).mpr h2z
    rw [ellipticParamPoint_nsmul hω₁ τ hA hB 2 z, two_nsmul, hpt₁] at h2pt
    have hneg_eq : Point.some _ _ hns₁ = -Point.some _ _ hns₁ :=
      eq_neg_of_add_eq_zero_left h2pt
    rw [Point.neg_some, Point.some.injEq] at hneg_eq
    have hy_neg : YE ω₁ q z = -YE ω₁ q z := by
      simpa [Affine.negY, shortWeierstrassCurve] using hneg_eq.2
    linear_combination hy_neg / 2
  · have hy_ne : YE ω₁ q z ≠ 0 := (hasDerivAt_YE hω₁ τ hA hB hz h2z).1
    obtain ⟨hns₂, hpt₂⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA hB h2z
    have hadd_pt : ellipticParamPoint hω₁ τ hA hB (2 * z) =
        ellipticParamPoint hω₁ τ hA hB z + ellipticParamPoint hω₁ τ hA hB z := by
      simpa only [two_mul] using ellipticParamPoint_add hω₁ τ hA hB z z
    rw [hpt₂, hpt₁] at hadd_pt
    have hnot_neg : ¬(XE ω₁ q z = XE ω₁ q z ∧
        YE ω₁ q z = (shortWeierstrassCurve A B).toAffine.negY (XE ω₁ q z) (YE ω₁ q z)) := by
      rintro ⟨_, hy⟩
      have : YE ω₁ q z = -YE ω₁ q z := by simpa [Affine.negY, shortWeierstrassCurve] using hy
      exact hy_ne (by linear_combination this / 2)
    rw [Point.add_some hnot_neg, Point.some.injEq] at hadd_pt
    have hslope_eq : (shortWeierstrassCurve A B).toAffine.slope
        (XE ω₁ q z) (XE ω₁ q z) (YE ω₁ q z) (YE ω₁ q z) =
        (3 * XE ω₁ q z ^ 2 + A) / (2 * YE ω₁ q z) := by
      rw [Affine.slope_of_Y_ne rfl (by
        simp only [Affine.negY, shortWeierstrassCurve, zero_mul, sub_zero]
        intro h; exact hy_ne (by linear_combination h / 2))]
      dsimp [Affine.negY, shortWeierstrassCurve]
      ring
    obtain ⟨hx₂, hy₂⟩ := hadd_pt
    change XE ω₁ q (2 * z) = _ at hx₂
    change YE ω₁ q (2 * z) = _ at hy₂
    rw [hslope_eq] at hx₂ hy₂
    refine ⟨hy_ne, ?_, ?_⟩
    · rw [hx₂]
      dsimp [Affine.addX, shortWeierstrassCurve]
      ring
    · rw [hy₂, hx₂]
      dsimp [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, shortWeierstrassCurve]
      ring

/-- **Universal Zero-Division Analytic Division-Polynomial Identity**:
For every `n : ℕ` and every `z ∉ periodLattice ω₁ (ω₁ * τ)`,
`eval_{XE(z)}(preΨ'_n) * (if Even n then 2 * YE(z) else 1) * sigmaE(z)^{n²} =
  (if Even n then C_doub / 2 else 1) * sigmaE(n * z)`. -/
theorem analytic_preΨ'_sigmaE_identity
    (A B : ℤ) [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {C_doub : ℂ} (hC2 : C_doub ^ 2 = 4)
    (hDoub : ∀ {w : ℂ}, 2 * w ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) →
      sigmaE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) (2 * w) =
        C_doub * (YE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) w *
          sigmaE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) w ^ 4))
    (n : ℕ) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    let E_ℤ := shortWeierstrassCurve A B
    let s_Y := C_doub / 2
    ∀ {z : ℂ}, z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) →
      ((E_ℤ.preΨ' n).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
          (if Even n then 2 * YE ω₁ q z else 1) *
          sigmaE ω₁ q z ^ (n ^ 2) =
        (if Even n then s_Y else 1) * sigmaE ω₁ q ((n : ℂ) * z) := by
  let _ := shortComplex_isElliptic A B
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  set E_ℤ := shortWeierstrassCurve A B
  set s_Y := C_doub / 2
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hsY_sq : s_Y ^ 2 = 1 := by dsimp [s_Y]; linear_combination hC2 / 4
  have hsY_mul_C : s_Y * C_doub = 2 := by dsimp [s_Y]; linear_combination hC2 / 2
  have hΨ₂Sq_eval : ∀ {w : ℂ}, w ∉ Λ →
      ((E_ℤ.Ψ₂Sq).map (algebraMap ℤ ℂ)).eval (XE ω₁ q w) = (2 * YE ω₁ q w) ^ 2 := by
    intro w hw
    have hcub : YE ω₁ q w ^ 2 = XE ω₁ q w ^ 3 + (A : ℂ) * XE ω₁ q w + (B : ℂ) :=
      YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hw
    simp [E_ℤ, shortWeierstrassCurve, WeierstrassCurve.Ψ₂Sq,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination -4 * hcub
  induction n using normEDSRec with
  | zero =>
    intro z _
    simp [sigmaE_zero]
  | one =>
    intro z _
    simp [Nat.not_even_one]
  | two =>
    intro z hz
    have hev2 : Even (2 : ℕ) := even_two
    simp only [WeierstrassCurve.preΨ'_two, Polynomial.map_one, Polynomial.eval_one, one_mul,
      hev2, ↓reduceIte, Nat.cast_ofNat]
    by_cases h2z : 2 * z ∈ Λ
    · have hy0 := (analytic_double_coords_and_two_torsion hω₁ τ hA_τ hB_τ hz).1 h2z
      have hs2 : sigmaE ω₁ q (2 * z) = 0 := (sigmaE_eq_zero_iff hω₁ τ (2 * z)).mpr h2z
      rw [hy0, hs2]; ring
    · rw [hDoub h2z]
      calc 2 * YE ω₁ q z * sigmaE ω₁ q z ^ (2 ^ 2)
          = (s_Y * C_doub) * (YE ω₁ q z * sigmaE ω₁ q z ^ 4) := by rw [hsY_mul_C]; ring
        _ = s_Y * (C_doub * (YE ω₁ q z * sigmaE ω₁ q z ^ 4)) := by ring
  | three =>
    have h3_not_even : ¬ Even (3 : ℕ) := by decide
    have hΨ₃_eval : ∀ x : ℂ,
        ((E_ℤ.Ψ₃).map (algebraMap ℤ ℂ)).eval x =
          3 * x ^ 4 + 6 * (A : ℂ) * x ^ 2 + 12 * (B : ℂ) * x - (A : ℂ) ^ 2 := by
      intro x
      simp [E_ℤ, shortWeierstrassCurve, WeierstrassCurve.Ψ₃,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have hcase_2not : ∀ {w : ℂ}, w ∉ Λ → 2 * w ∉ Λ →
        ((E_ℤ.preΨ' 3).map (algebraMap ℤ ℂ)).eval (XE ω₁ q w) * sigmaE ω₁ q w ^ 9 =
          sigmaE ω₁ q (3 * w) := by
      intro w hw h2w
      rw [WeierstrassCurve.preΨ'_three, hΨ₃_eval]
      obtain ⟨hy_ne, hx2, _⟩ := (analytic_double_coords_and_two_torsion hω₁ τ hA_τ hB_τ hw).2 h2w
      change YE ω₁ q w ≠ 0 at hy_ne
      change XE ω₁ q (2 * w) = ((3 * XE ω₁ q w ^ 2 + (A : ℂ)) / (2 * YE ω₁ q w)) ^ 2 -
        2 * XE ω₁ q w at hx2
      have hcub : YE ω₁ q w ^ 2 = XE ω₁ q w ^ 3 + (A : ℂ) * XE ω₁ q w + (B : ℂ) :=
        YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hw
      have hΨ3_doub : 3 * XE ω₁ q w ^ 4 + 6 * (A : ℂ) * XE ω₁ q w ^ 2 +
            12 * (B : ℂ) * XE ω₁ q w - (A : ℂ) ^ 2 =
          -4 * (XE ω₁ q (2 * w) - XE ω₁ q w) * YE ω₁ q w ^ 2 := by
        rw [hx2]
        have h2y_ne : 2 * YE ω₁ q w ≠ 0 := mul_ne_zero two_ne_zero hy_ne
        field_simp [h2y_ne]
        rw [hcub]
        ring
      by_cases h3w : 3 * w ∈ Λ
      · have hs3 : sigmaE ω₁ q (3 * w) = 0 := (sigmaE_eq_zero_iff hω₁ τ (3 * w)).mpr h3w
        have hX2_eq : XE ω₁ q (2 * w) = XE ω₁ q w := by
          have h2eq : 2 * w = -w + 3 * w := by ring
          rw [h2eq, XE_add_period hω₁ τ (-w) h3w, XE_neg]
        rw [hΨ3_doub, hX2_eq, sub_self, mul_zero, zero_mul, zero_mul, hs3]
      · have hadd_w : 2 * w + w = 3 * w := by ring
        have hsub_w : 2 * w - w = w := by ring
        have h3t := sigmaE_add_mul_sub hω₁ τ h2w hw (by rwa [hadd_w]) (by rwa [hsub_w])
        dsimp only at h3t
        rw [hadd_w, hsub_w] at h3t
        change sigmaE ω₁ q (3 * w) * sigmaE ω₁ q w =
          -(XE ω₁ q (2 * w) - XE ω₁ q w) * sigmaE ω₁ q (2 * w) ^ 2 * sigmaE ω₁ q w ^ 2 at h3t
        have hs1_ne : sigmaE ω₁ q w ≠ 0 := fun h0 ↦
          hw ((sigmaE_eq_zero_iff hω₁ τ w).mp h0)
        apply mul_right_cancel₀ hs1_ne
        calc (3 * XE ω₁ q w ^ 4 + 6 * (A : ℂ) * XE ω₁ q w ^ 2 +
                12 * (B : ℂ) * XE ω₁ q w - (A : ℂ) ^ 2) * sigmaE ω₁ q w ^ 9 * sigmaE ω₁ q w
            = (-4 * (XE ω₁ q (2 * w) - XE ω₁ q w) * YE ω₁ q w ^ 2) * sigmaE ω₁ q w ^ 10 := by
              rw [hΨ3_doub]; ring
          _ = -(XE ω₁ q (2 * w) - XE ω₁ q w) * (C_doub * (YE ω₁ q w * sigmaE ω₁ q w ^ 4)) ^ 2 *
                sigmaE ω₁ q w ^ 2 := by
              linear_combination (XE ω₁ q (2 * w) - XE ω₁ q w) * YE ω₁ q w ^ 2 *
                sigmaE ω₁ q w ^ 10 * hC2
          _ = sigmaE ω₁ q (3 * w) * sigmaE ω₁ q w := by
              rw [← hDoub h2w, ← h3t]
    intro z hz
    simp only [h3_not_even, ↓reduceIte, mul_one, one_mul, Nat.cast_ofNat]
    change ((E_ℤ.preΨ' 3).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) * sigmaE ω₁ q z ^ 9 =
      sigmaE ω₁ q (3 * z)
    by_cases h2z : 2 * z ∉ Λ
    · exact hcase_2not hz h2z
    · push Not at h2z
      let z_seq (k : ℕ) : ℂ := z + ((1 / ((k + 3 : ℕ) : ℝ) : ℝ) : ℂ) * (ω₁ : ℂ)
      have hz_seq_not : ∀ k : ℕ, z_seq k ∉ Λ ∧ 2 * z_seq k ∉ Λ := by
        intro k
        have h2not : 2 * z_seq k ∉ Λ := by
          intro hm
          have hdiff := sub_mem_periodLattice hm h2z
          let r : ℝ := 2 / ((k + 3 : ℕ) : ℝ)
          have heq : 2 * z_seq k - 2 * z = (r : ℂ) * (ω₁ : ℂ) := by
            dsimp [z_seq, r]; push_cast; ring
          rw [heq] at hdiff
          have hr_pos : 0 < r := by dsimp [r]; positivity
          have hr_lt1 : |r| < 1 := by
            rw [abs_of_pos hr_pos]; dsimp [r]
            rw [div_lt_one (by positivity)]
            have : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 k
            linarith
          exact not_mem_periodLattice_real_small hω₁ τ hr_pos.ne' hr_lt1 hdiff
        refine ⟨fun hm ↦ h2not (by rw [two_mul]; exact add_mem_periodLattice hm hm), h2not⟩
      have hseq_eq : ∀ k : ℕ,
          ((E_ℤ.preΨ' 3).map (algebraMap ℤ ℂ)).eval (XE ω₁ q (z_seq k)) *
            sigmaE ω₁ q (z_seq k) ^ 9 - sigmaE ω₁ q (3 * z_seq k) = 0 := fun k ↦
        sub_eq_zero.mpr (hcase_2not (hz_seq_not k).1 (hz_seq_not k).2)
      have hzin_lim : Filter.Tendsto z_seq Filter.atTop (nhds z) := by
        have hr : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 3 : ℕ) : ℝ))
            Filter.atTop (nhds 0) := by
          have hcomp := tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop (R := ℝ).comp (Filter.tendsto_add_atTop_nat 3))
          simpa only [Function.comp_def, one_div] using hcomp
        have hc := ((Complex.continuous_ofReal.tendsto 0).comp hr).mul_const (ω₁ : ℂ)
        have hadd := tendsto_const_nhds (x := z).add hc
        simpa [z_seq, Function.comp_def] using hadd
      have hX_cont : ContinuousAt (XE ω₁ q) z :=
        (hasDerivAt_ZE_and_XE hω₁ τ hz).2.continuousAt
      have hsig_cont : Continuous (sigmaE ω₁ q) := (differentiable_sigmaE ω₁ hq1).continuous
      let G₃ (w : ℂ) : ℂ :=
        ((E_ℤ.preΨ' 3).map (algebraMap ℤ ℂ)).eval (XE ω₁ q w) * sigmaE ω₁ q w ^ 9 -
          sigmaE ω₁ q (3 * w)
      have hG3_cont : ContinuousAt G₃ z := by
        have hp_cont : Continuous (fun x : ℂ ↦ ((E_ℤ.preΨ' 3).map (algebraMap ℤ ℂ)).eval x) :=
          ((E_ℤ.preΨ' 3).map (algebraMap ℤ ℂ)).continuous
        exact ((hp_cont.continuousAt.comp hX_cont).mul
          (hsig_cont.continuousAt.pow 9)).sub
          (hsig_cont.continuousAt.comp (by fun_prop : Continuous fun w : ℂ ↦ 3 * w).continuousAt)
      have hlim1 : Filter.Tendsto (G₃ ∘ z_seq) Filter.atTop (nhds (G₃ z)) :=
        hG3_cont.tendsto.comp hzin_lim
      have hlim0 : Filter.Tendsto (G₃ ∘ z_seq) Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, G₃, hseq_eq] using tendsto_const_nhds
      exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim0)
  | four =>
    intro z hz
    have hev4 : Even (4 : ℕ) := by decide
    simp only [WeierstrassCurve.preΨ'_four, hev4, ↓reduceIte, Nat.cast_ofNat]
    change ((E_ℤ.preΨ₄).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) * (2 * YE ω₁ q z) *
        sigmaE ω₁ q z ^ 16 = s_Y * sigmaE ω₁ q (4 * z)
    have hpreΨ4_eval : ∀ x : ℂ,
        ((E_ℤ.preΨ₄).map (algebraMap ℤ ℂ)).eval x =
          2 * x ^ 6 + 10 * (A : ℂ) * x ^ 4 + 40 * (B : ℂ) * x ^ 3 -
            10 * (A : ℂ) ^ 2 * x ^ 2 - 8 * (A : ℂ) * (B : ℂ) * x -
            (2 * (A : ℂ) ^ 3 + 16 * (B : ℂ) ^ 2) := by
      intro x
      simp [E_ℤ, shortWeierstrassCurve, WeierstrassCurve.preΨ₄,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    by_cases h2z : 2 * z ∈ Λ
    · have hy0 := (analytic_double_coords_and_two_torsion hω₁ τ hA_τ hB_τ hz).1 h2z
      have h4z : 4 * z ∈ Λ := by
        rw [show (4 : ℂ) * z = 2 * z + 2 * z by ring]
        exact add_mem_periodLattice h2z h2z
      have hs4 : sigmaE ω₁ q (4 * z) = 0 := (sigmaE_eq_zero_iff hω₁ τ (4 * z)).mpr h4z
      rw [hy0, hs4]; ring
    · obtain ⟨hy_ne, hx2, hy2⟩ := (analytic_double_coords_and_two_torsion hω₁ τ hA_τ hB_τ hz).2 h2z
      change YE ω₁ q z ≠ 0 at hy_ne
      change XE ω₁ q (2 * z) = ((3 * XE ω₁ q z ^ 2 + (A : ℂ)) / (2 * YE ω₁ q z)) ^ 2 -
        2 * XE ω₁ q z at hx2
      change YE ω₁ q (2 * z) =
        -(((3 * XE ω₁ q z ^ 2 + (A : ℂ)) / (2 * YE ω₁ q z)) * (XE ω₁ q (2 * z) - XE ω₁ q z) +
          YE ω₁ q z) at hy2
      have hcub : YE ω₁ q z ^ 2 = XE ω₁ q z ^ 3 + (A : ℂ) * XE ω₁ q z + (B : ℂ) :=
        YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hz
      have hpoly4 : ((E_ℤ.preΨ₄).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) * (2 * YE ω₁ q z) =
          32 * YE ω₁ q z ^ 4 * YE ω₁ q (2 * z) := by
        rw [hpreΨ4_eval, hy2, hx2]
        have h2y_ne : 2 * YE ω₁ q z ≠ 0 := mul_ne_zero two_ne_zero hy_ne
        field_simp [h2y_ne]
        have hY4 : YE ω₁ q z ^ 4 = (XE ω₁ q z ^ 3 + (A : ℂ) * XE ω₁ q z + (B : ℂ)) ^ 2 := by
          calc YE ω₁ q z ^ 4 = (YE ω₁ q z ^ 2) ^ 2 := by ring
            _ = _ := by rw [hcub]
        rw [hY4, hcub]
        ring
      by_cases h4z : 4 * z ∈ Λ
      · have h2_2z : 2 * (2 * z) ∈ Λ := by rwa [show (2 : ℂ) * (2 * z) = 4 * z by ring]
        have hy2_0 := (analytic_double_coords_and_two_torsion hω₁ τ hA_τ hB_τ h2z).1 h2_2z
        have hs4 : sigmaE ω₁ q (4 * z) = 0 := (sigmaE_eq_zero_iff hω₁ τ (4 * z)).mpr h4z
        rw [hpoly4, hy2_0, hs4]; ring
      · have h2_2z : 2 * (2 * z) ∉ Λ := by rwa [show (2 : ℂ) * (2 * z) = 4 * z by ring]
        have hd4 := hDoub h2_2z
        rw [show (2 : ℂ) * (2 * z) = 4 * z by ring] at hd4
        have hd2 := hDoub h2z
        rw [hpoly4, hd4, hd2]
        have hC4 : C_doub ^ 4 = 16 := by
          calc C_doub ^ 4 = (C_doub ^ 2) ^ 2 := by ring
            _ = 16 := by rw [hC2]; norm_num
        calc 32 * YE ω₁ q z ^ 4 * YE ω₁ q (2 * z) * sigmaE ω₁ q z ^ 16
            = (s_Y * C_doub) * C_doub ^ 4 * YE ω₁ q (2 * z) * YE ω₁ q z ^ 4 *
                sigmaE ω₁ q z ^ 16 := by rw [hsY_mul_C, hC4]; ring
          _ = s_Y * (C_doub * (YE ω₁ q (2 * z) *
                (C_doub * (YE ω₁ q z * sigmaE ω₁ q z ^ 4)) ^ 4)) := by ring
  | even m ih1 ih2 ih3 ih4 ih5 =>
    intro z hz
    have hev_n : Even (2 * (m + 3)) := even_two_mul (m + 3)
    simp only [WeierstrassCurve.preΨ'_even, hev_n, ↓reduceIte]
    by_cases h2z : 2 * z ∈ Λ
    · have hy0 := (analytic_double_coords_and_two_torsion hω₁ τ hA_τ hB_τ hz).1 h2z
      have hnz : ((2 * (m + 3) : ℕ) : ℂ) * z ∈ Λ := by
        have hnsmul : (m + 3) • (2 * z) ∈ Λ := by
          clear ih1 ih2 ih3 ih4 ih5
          induction (m + 3) with
          | zero => simpa using zero_mem_periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
          | succ k ihk => rw [succ_nsmul]; exact add_mem_periodLattice ihk h2z
        convert hnsmul using 1; push_cast; ring
      have hsn : sigmaE ω₁ q (((2 * (m + 3) : ℕ) : ℂ) * z) = 0 :=
        (sigmaE_eq_zero_iff hω₁ τ _).mpr hnz
      rw [hy0, hsn]; ring
    · have hy_ne : YE ω₁ q z ≠ 0 :=
        ((analytic_double_coords_and_two_torsion hω₁ τ hA_τ hB_τ hz).2 h2z).1
      have h2y_ne : 2 * YE ω₁ q z ≠ 0 := mul_ne_zero two_ne_zero hy_ne
      have hriem := riemann_sigmaE_three_term hω₁ τ (((m + 4 : ℕ) : ℂ) * z)
        (((m + 2 : ℕ) : ℂ) * z) z
      dsimp only at hriem
      have hu_add_v : ((m + 4 : ℕ) : ℂ) * z + ((m + 2 : ℕ) : ℂ) * z =
          ((2 * (m + 3) : ℕ) : ℂ) * z := by push_cast; ring
      have hu_sub_v : ((m + 4 : ℕ) : ℂ) * z - ((m + 2 : ℕ) : ℂ) * z = 2 * z := by push_cast; ring
      have hu_add_w : ((m + 4 : ℕ) : ℂ) * z + z = ((m + 5 : ℕ) : ℂ) * z := by push_cast; ring
      have hu_sub_w : ((m + 4 : ℕ) : ℂ) * z - z = ((m + 3 : ℕ) : ℂ) * z := by push_cast; ring
      have hv_add_w : ((m + 2 : ℕ) : ℂ) * z + z = ((m + 3 : ℕ) : ℂ) * z := by push_cast; ring
      have hv_sub_w : ((m + 2 : ℕ) : ℂ) * z - z = ((m + 1 : ℕ) : ℂ) * z := by push_cast; ring
      rw [hu_add_v, hu_sub_v, hu_add_w, hu_sub_w, hv_add_w, hv_sub_w] at hriem
      have hd2 : s_Y * sigmaE ω₁ q (2 * z) = (2 * YE ω₁ q z) * sigmaE ω₁ q z ^ 4 := by
        rw [hDoub h2z]
        calc s_Y * (C_doub * (YE ω₁ q z * sigmaE ω₁ q z ^ 4))
            = (s_Y * C_doub) * YE ω₁ q z * sigmaE ω₁ q z ^ 4 := by ring
          _ = 2 * YE ω₁ q z * sigmaE ω₁ q z ^ 4 := by rw [hsY_mul_C]
      have hs1_ne : sigmaE ω₁ q z ≠ 0 := fun h0 ↦
        hz ((sigmaE_eq_zero_iff hω₁ τ z).mp h0)
      apply mul_right_cancel₀ (mul_ne_zero h2y_ne (pow_ne_zero 6 hs1_ne))
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
      set p1 := ((E_ℤ.preΨ' (m + 1)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z)
      set p2 := ((E_ℤ.preΨ' (m + 2)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z)
      set p3 := ((E_ℤ.preΨ' (m + 3)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z)
      set p4 := ((E_ℤ.preΨ' (m + 4)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z)
      set p5 := ((E_ℤ.preΨ' (m + 5)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z)
      have h1 := ih1 hz; have h2 := ih2 hz; have h3 := ih3 hz
      have h4 := ih4 hz; have h5 := ih5 hz
      rcases Nat.even_or_odd m with hm_ev | hm_odd
      · have he1 : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm_ev
        have he2 : Even (m + 2) := hm_ev.add even_two
        have he3 : ¬ Even (m + 3) := by
          rw [show m + 3 = (m + 2) + 1 by omega, Nat.even_add_one, not_not]; exact he2
        have he4 : Even (m + 4) := he2.add even_two
        have he5 : ¬ Even (m + 5) := by
          rw [show m + 5 = (m + 4) + 1 by omega, Nat.even_add_one, not_not]; exact he4
        simp only [he1, he2, he3, he4, he5, ↓reduceIte, mul_one, one_mul] at h1 h2 h3 h4 h5
        have htermA : (p2 ^ 2 * p3 * p5) * (2 * YE ω₁ q z) *
              (sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6)) =
            s_Y ^ 2 * (sigmaE ω₁ q (((m + 5 : ℕ) : ℂ) * z) *
              sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) *
              sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) ^ 2) := by
          calc (p2 ^ 2 * p3 * p5) * (2 * YE ω₁ q z) *
                (sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6))
              = (p2 * (2 * YE ω₁ q z) * sigmaE ω₁ q z ^ ((m + 2) ^ 2)) ^ 2 *
                  (p3 * sigmaE ω₁ q z ^ ((m + 3) ^ 2)) *
                  (p5 * sigmaE ω₁ q z ^ ((m + 5) ^ 2)) := by
                have hp : sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * sigmaE ω₁ q z ^ 6 =
                    (sigmaE ω₁ q z ^ ((m + 2) ^ 2)) ^ 2 * sigmaE ω₁ q z ^ ((m + 3) ^ 2) *
                      sigmaE ω₁ q z ^ ((m + 5) ^ 2) := by
                  simp only [← pow_mul, ← pow_add]; congr 1; ring
                linear_combination (p2 ^ 2 * p3 * p5) * (2 * YE ω₁ q z) ^ 2 * hp
            _ = s_Y ^ 2 * (sigmaE ω₁ q (((m + 5 : ℕ) : ℂ) * z) *
                  sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) *
                  sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) ^ 2) := by
                rw [h2, h3, h5]; ring
        have htermB : (p1 * p3 * p4 ^ 2) * (2 * YE ω₁ q z) *
              (sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6)) =
            s_Y ^ 2 * (sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) *
              sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
              sigmaE ω₁ q (((m + 4 : ℕ) : ℂ) * z) ^ 2) := by
          calc (p1 * p3 * p4 ^ 2) * (2 * YE ω₁ q z) *
                (sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6))
              = (p1 * sigmaE ω₁ q z ^ ((m + 1) ^ 2)) *
                  (p3 * sigmaE ω₁ q z ^ ((m + 3) ^ 2)) *
                  (p4 * (2 * YE ω₁ q z) * sigmaE ω₁ q z ^ ((m + 4) ^ 2)) ^ 2 := by
                have hp : sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * sigmaE ω₁ q z ^ 6 =
                    sigmaE ω₁ q z ^ ((m + 1) ^ 2) * sigmaE ω₁ q z ^ ((m + 3) ^ 2) *
                      (sigmaE ω₁ q z ^ ((m + 4) ^ 2)) ^ 2 := by
                  simp only [← pow_mul, ← pow_add]; congr 1; ring
                linear_combination (p1 * p3 * p4 ^ 2) * (2 * YE ω₁ q z) ^ 2 * hp
            _ = s_Y ^ 2 * (sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) *
                  sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
                  sigmaE ω₁ q (((m + 4 : ℕ) : ℂ) * z) ^ 2) := by
                rw [h1, h3, h4]; ring
        rw [hsY_sq, one_mul] at htermA htermB
        have hriem' : sigmaE ω₁ q (((2 * (m + 3) : ℕ) : ℂ) * z) * sigmaE ω₁ q (2 * z) *
              sigmaE ω₁ q z ^ 2 -
            sigmaE ω₁ q (((m + 5 : ℕ) : ℂ) * z) * sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) *
              sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) ^ 2 +
            sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) * sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
              sigmaE ω₁ q (((m + 4 : ℕ) : ℂ) * z) ^ 2 = 0 := hriem
        calc (p2 ^ 2 * p3 * p5 - p1 * p3 * p4 ^ 2) * (2 * YE ω₁ q z) *
              sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6)
            = (p2 ^ 2 * p3 * p5) * (2 * YE ω₁ q z) *
                (sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6)) -
              (p1 * p3 * p4 ^ 2) * (2 * YE ω₁ q z) *
                (sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6)) := by
              ring
          _ = sigmaE ω₁ q (((2 * (m + 3) : ℕ) : ℂ) * z) *
                (s_Y ^ 2 * sigmaE ω₁ q (2 * z)) * sigmaE ω₁ q z ^ 2 := by
              rw [htermA, htermB, hsY_sq, one_mul]
              linear_combination -hriem'
          _ = s_Y * sigmaE ω₁ q (((2 * (m + 3) : ℕ) : ℂ) * z) *
                (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6) := by
              rw [sq, mul_assoc s_Y s_Y, hd2]; ring
      · have he1 : Even (m + 1) := hm_odd.add_odd odd_one
        have he2 : ¬ Even (m + 2) := by
          rw [show m + 2 = (m + 1) + 1 by omega, Nat.even_add_one, not_not]; exact he1
        have he3 : Even (m + 3) := he1.add even_two
        have he4 : ¬ Even (m + 4) := by
          rw [show m + 4 = (m + 3) + 1 by omega, Nat.even_add_one, not_not]; exact he3
        have he5 : Even (m + 5) := he3.add even_two
        simp only [he1, he2, he3, he4, he5, ↓reduceIte, mul_one, one_mul] at h1 h2 h3 h4 h5
        have htermA : (p2 ^ 2 * p3 * p5) * (2 * YE ω₁ q z) *
              (sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6)) =
            s_Y ^ 2 * (sigmaE ω₁ q (((m + 5 : ℕ) : ℂ) * z) *
              sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) *
              sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) ^ 2) := by
          calc (p2 ^ 2 * p3 * p5) * (2 * YE ω₁ q z) *
                (sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6))
              = (p2 * sigmaE ω₁ q z ^ ((m + 2) ^ 2)) ^ 2 *
                  (p3 * (2 * YE ω₁ q z) * sigmaE ω₁ q z ^ ((m + 3) ^ 2)) *
                  (p5 * (2 * YE ω₁ q z) * sigmaE ω₁ q z ^ ((m + 5) ^ 2)) := by
                have hp : sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * sigmaE ω₁ q z ^ 6 =
                    (sigmaE ω₁ q z ^ ((m + 2) ^ 2)) ^ 2 * sigmaE ω₁ q z ^ ((m + 3) ^ 2) *
                      sigmaE ω₁ q z ^ ((m + 5) ^ 2) := by
                  simp only [← pow_mul, ← pow_add]; congr 1; ring
                linear_combination (p2 ^ 2 * p3 * p5) * (2 * YE ω₁ q z) ^ 2 * hp
            _ = s_Y ^ 2 * (sigmaE ω₁ q (((m + 5 : ℕ) : ℂ) * z) *
                  sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) *
                  sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) ^ 2) := by
                rw [h2, h3, h5]; ring
        have htermB : (p1 * p3 * p4 ^ 2) * (2 * YE ω₁ q z) *
              (sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6)) =
            s_Y ^ 2 * (sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) *
              sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
              sigmaE ω₁ q (((m + 4 : ℕ) : ℂ) * z) ^ 2) := by
          calc (p1 * p3 * p4 ^ 2) * (2 * YE ω₁ q z) *
                (sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6))
              = (p1 * (2 * YE ω₁ q z) * sigmaE ω₁ q z ^ ((m + 1) ^ 2)) *
                  (p3 * (2 * YE ω₁ q z) * sigmaE ω₁ q z ^ ((m + 3) ^ 2)) *
                  (p4 * sigmaE ω₁ q z ^ ((m + 4) ^ 2)) ^ 2 := by
                have hp : sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * sigmaE ω₁ q z ^ 6 =
                    sigmaE ω₁ q z ^ ((m + 1) ^ 2) * sigmaE ω₁ q z ^ ((m + 3) ^ 2) *
                      (sigmaE ω₁ q z ^ ((m + 4) ^ 2)) ^ 2 := by
                  simp only [← pow_mul, ← pow_add]; congr 1; ring
                linear_combination (p1 * p3 * p4 ^ 2) * (2 * YE ω₁ q z) ^ 2 * hp
            _ = s_Y ^ 2 * (sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) *
                  sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
                  sigmaE ω₁ q (((m + 4 : ℕ) : ℂ) * z) ^ 2) := by
                rw [h1, h3, h4]; ring
        rw [hsY_sq, one_mul] at htermA htermB
        have hriem' : sigmaE ω₁ q (((2 * (m + 3) : ℕ) : ℂ) * z) * sigmaE ω₁ q (2 * z) *
              sigmaE ω₁ q z ^ 2 -
            sigmaE ω₁ q (((m + 5 : ℕ) : ℂ) * z) * sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) *
              sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) ^ 2 +
            sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) * sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
              sigmaE ω₁ q (((m + 4 : ℕ) : ℂ) * z) ^ 2 = 0 := hriem
        calc (p2 ^ 2 * p3 * p5 - p1 * p3 * p4 ^ 2) * (2 * YE ω₁ q z) *
              sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6)
            = (p2 ^ 2 * p3 * p5) * (2 * YE ω₁ q z) *
                (sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6)) -
              (p1 * p3 * p4 ^ 2) * (2 * YE ω₁ q z) *
                (sigmaE ω₁ q z ^ ((2 * (m + 3)) ^ 2) * (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6)) := by
              ring
          _ = sigmaE ω₁ q (((2 * (m + 3) : ℕ) : ℂ) * z) *
                (s_Y ^ 2 * sigmaE ω₁ q (2 * z)) * sigmaE ω₁ q z ^ 2 := by
              rw [htermA, htermB, hsY_sq, one_mul]
              linear_combination -hriem'
          _ = s_Y * sigmaE ω₁ q (((2 * (m + 3) : ℕ) : ℂ) * z) *
                (2 * YE ω₁ q z * sigmaE ω₁ q z ^ 6) := by
              rw [sq, mul_assoc s_Y s_Y, hd2]; ring
  | odd m ih1 ih2 ih3 ih4 =>
    intro z hz
    have hnot_ev : ¬ Even (2 * (m + 2) + 1) := (m + 2).not_even_two_mul_add_one
    simp only [WeierstrassCurve.preΨ'_odd, hnot_ev, ↓reduceIte, mul_one, one_mul]
    have hriem := riemann_sigmaE_three_term hω₁ τ (((m + 3 : ℕ) : ℂ) * z)
      (((m + 2 : ℕ) : ℂ) * z) z
    dsimp only at hriem
    have hu_add_v : ((m + 3 : ℕ) : ℂ) * z + ((m + 2 : ℕ) : ℂ) * z =
        ((2 * (m + 2) + 1 : ℕ) : ℂ) * z := by push_cast; ring
    have hu_sub_v : ((m + 3 : ℕ) : ℂ) * z - ((m + 2 : ℕ) : ℂ) * z = z := by push_cast; ring
    have hu_add_w : ((m + 3 : ℕ) : ℂ) * z + z = ((m + 4 : ℕ) : ℂ) * z := by push_cast; ring
    have hu_sub_w : ((m + 3 : ℕ) : ℂ) * z - z = ((m + 2 : ℕ) : ℂ) * z := by push_cast; ring
    have hv_add_w : ((m + 2 : ℕ) : ℂ) * z + z = ((m + 3 : ℕ) : ℂ) * z := by push_cast; ring
    have hv_sub_w : ((m + 2 : ℕ) : ℂ) * z - z = ((m + 1 : ℕ) : ℂ) * z := by push_cast; ring
    rw [hu_add_v, hu_sub_v, hu_add_w, hu_sub_w, hv_add_w, hv_sub_w] at hriem
    have hs1_ne : sigmaE ω₁ q z ≠ 0 := fun h0 ↦
      hz ((sigmaE_eq_zero_iff hω₁ τ z).mp h0)
    apply mul_right_cancel₀ (pow_ne_zero 3 hs1_ne)
    set p1 := ((E_ℤ.preΨ' (m + 1)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z)
    set p2 := ((E_ℤ.preΨ' (m + 2)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z)
    set p3 := ((E_ℤ.preΨ' (m + 3)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z)
    set p4 := ((E_ℤ.preΨ' (m + 4)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z)
    have h1 := ih1 hz; have h2 := ih2 hz; have h3 := ih3 hz; have h4 := ih4 hz
    have hΨ₂ := hΨ₂Sq_eval hz
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · have he1 : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm_ev
      have he2 : Even (m + 2) := hm_ev.add even_two
      have he3 : ¬ Even (m + 3) := by
        rw [show m + 3 = (m + 2) + 1 by omega, Nat.even_add_one, not_not]; exact he2
      have he4 : Even (m + 4) := he2.add even_two
      simp only [hm_ev, ↓reduceIte, mul_one, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, hΨ₂]
      simp only [he1, he2, he3, he4, ↓reduceIte, mul_one, one_mul] at h1 h2 h3 h4
      have hsY4 : s_Y ^ 4 = 1 := by
        calc s_Y ^ 4 = (s_Y ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hsY_sq]; norm_num
      have htermA : p4 * p2 ^ 3 * ((2 * YE ω₁ q z) ^ 2) ^ 2 *
            (sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3) =
          sigmaE ω₁ q (((m + 4 : ℕ) : ℂ) * z) *
            sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) ^ 3 := by
        calc p4 * p2 ^ 3 * ((2 * YE ω₁ q z) ^ 2) ^ 2 *
              (sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3)
            = (p4 * (2 * YE ω₁ q z) * sigmaE ω₁ q z ^ ((m + 4) ^ 2)) *
                (p2 * (2 * YE ω₁ q z) * sigmaE ω₁ q z ^ ((m + 2) ^ 2)) ^ 3 := by
              have hp : sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3 =
                  sigmaE ω₁ q z ^ ((m + 4) ^ 2) * (sigmaE ω₁ q z ^ ((m + 2) ^ 2)) ^ 3 := by
                simp only [← pow_mul, ← pow_add]; congr 1; ring
              linear_combination p4 * p2 ^ 3 * (2 * YE ω₁ q z) ^ 4 * hp
          _ = s_Y ^ 4 * (sigmaE ω₁ q (((m + 4 : ℕ) : ℂ) * z) *
                sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) ^ 3) := by
              rw [h4, h2]; ring
          _ = sigmaE ω₁ q (((m + 4 : ℕ) : ℂ) * z) *
                sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) ^ 3 := by rw [hsY4, one_mul]
      have htermB : p1 * p3 ^ 3 *
            (sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3) =
          sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
            sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) ^ 3 := by
        calc p1 * p3 ^ 3 *
              (sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3)
            = (p1 * sigmaE ω₁ q z ^ ((m + 1) ^ 2)) *
                (p3 * sigmaE ω₁ q z ^ ((m + 3) ^ 2)) ^ 3 := by
              have hp : sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3 =
                  sigmaE ω₁ q z ^ ((m + 1) ^ 2) * (sigmaE ω₁ q z ^ ((m + 3) ^ 2)) ^ 3 := by
                simp only [← pow_mul, ← pow_add]; congr 1; ring
              linear_combination p1 * p3 ^ 3 * hp
          _ = sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
                sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) ^ 3 := by rw [h1, h3]
      have hriem' : sigmaE ω₁ q (((2 * (m + 2) + 1 : ℕ) : ℂ) * z) * sigmaE ω₁ q z *
            sigmaE ω₁ q z ^ 2 -
          sigmaE ω₁ q (((m + 4 : ℕ) : ℂ) * z) * sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) *
            sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) ^ 2 +
          sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) * sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
            sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) ^ 2 = 0 := hriem
      calc (p4 * p2 ^ 3 * ((2 * YE ω₁ q z) ^ 2) ^ 2 - p1 * p3 ^ 3) *
            sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3
          = p4 * p2 ^ 3 * ((2 * YE ω₁ q z) ^ 2) ^ 2 *
              (sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3) -
            p1 * p3 ^ 3 *
              (sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3) := by ring
        _ = sigmaE ω₁ q (((2 * (m + 2) + 1 : ℕ) : ℂ) * z) * sigmaE ω₁ q z ^ 3 := by
            rw [htermA, htermB]; linear_combination -hriem'
    · have hm_not_ev : ¬ Even m := Nat.not_even_iff_odd.mpr hm_odd
      have he1 : Even (m + 1) := hm_odd.add_odd odd_one
      have he2 : ¬ Even (m + 2) := by
        rw [show m + 2 = (m + 1) + 1 by omega, Nat.even_add_one, not_not]; exact he1
      have he3 : Even (m + 3) := he1.add even_two
      have he4 : ¬ Even (m + 4) := by
        rw [show m + 4 = (m + 3) + 1 by omega, Nat.even_add_one, not_not]; exact he3
      simp only [hm_not_ev, ↓reduceIte, mul_one, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, hΨ₂]
      simp only [he1, he2, he3, he4, ↓reduceIte, mul_one, one_mul] at h1 h2 h3 h4
      have hsY4 : s_Y ^ 4 = 1 := by
        calc s_Y ^ 4 = (s_Y ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hsY_sq]; norm_num
      have htermA : p4 * p2 ^ 3 *
            (sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3) =
          sigmaE ω₁ q (((m + 4 : ℕ) : ℂ) * z) *
            sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) ^ 3 := by
        calc p4 * p2 ^ 3 *
              (sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3)
            = (p4 * sigmaE ω₁ q z ^ ((m + 4) ^ 2)) *
                (p2 * sigmaE ω₁ q z ^ ((m + 2) ^ 2)) ^ 3 := by
              have hp : sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3 =
                  sigmaE ω₁ q z ^ ((m + 4) ^ 2) * (sigmaE ω₁ q z ^ ((m + 2) ^ 2)) ^ 3 := by
                simp only [← pow_mul, ← pow_add]; congr 1; ring
              linear_combination p4 * p2 ^ 3 * hp
          _ = sigmaE ω₁ q (((m + 4 : ℕ) : ℂ) * z) *
                sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) ^ 3 := by rw [h4, h2]
      have htermB : p1 * p3 ^ 3 * ((2 * YE ω₁ q z) ^ 2) ^ 2 *
            (sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3) =
          sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
            sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) ^ 3 := by
        calc p1 * p3 ^ 3 * ((2 * YE ω₁ q z) ^ 2) ^ 2 *
              (sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3)
            = (p1 * (2 * YE ω₁ q z) * sigmaE ω₁ q z ^ ((m + 1) ^ 2)) *
                (p3 * (2 * YE ω₁ q z) * sigmaE ω₁ q z ^ ((m + 3) ^ 2)) ^ 3 := by
              have hp : sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3 =
                  sigmaE ω₁ q z ^ ((m + 1) ^ 2) * (sigmaE ω₁ q z ^ ((m + 3) ^ 2)) ^ 3 := by
                simp only [← pow_mul, ← pow_add]; congr 1; ring
              linear_combination p1 * p3 ^ 3 * (2 * YE ω₁ q z) ^ 4 * hp
          _ = s_Y ^ 4 * (sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
                sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) ^ 3) := by
              rw [h1, h3]; ring
          _ = sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
                sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) ^ 3 := by rw [hsY4, one_mul]
      have hriem' : sigmaE ω₁ q (((2 * (m + 2) + 1 : ℕ) : ℂ) * z) * sigmaE ω₁ q z *
            sigmaE ω₁ q z ^ 2 -
          sigmaE ω₁ q (((m + 4 : ℕ) : ℂ) * z) * sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) *
            sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) ^ 2 +
          sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) * sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
            sigmaE ω₁ q (((m + 3 : ℕ) : ℂ) * z) ^ 2 = 0 := hriem
      calc (p4 * p2 ^ 3 - p1 * p3 ^ 3 * ((2 * YE ω₁ q z) ^ 2) ^ 2) *
            sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3
          = p4 * p2 ^ 3 *
              (sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3) -
            p1 * p3 ^ 3 * ((2 * YE ω₁ q z) ^ 2) ^ 2 *
              (sigmaE ω₁ q z ^ ((2 * (m + 2) + 1) ^ 2) * sigmaE ω₁ q z ^ 3) := by ring
        _ = sigmaE ω₁ q (((2 * (m + 2) + 1 : ℕ) : ℂ) * z) * sigmaE ω₁ q z ^ 3 := by
            rw [htermA, htermB]; linear_combination -hriem'

/-- **Odd Torsion Root Theorem and Scalar-Multiplication `x`-Coordinate Law Over `qbar`**:
For every integral short Weierstrass elliptic curve `E_ℤ = shortWeierstrassCurve A B`
(`[(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]`):
1. At every nonzero `n`-torsion point `P = Point.some x y hns` (`Odd n`, `n • P = 0`), `x` is a
   root of `(E_ℤ.preΨ' n).map (algebraMap ℤ qbar)`.
2. For every `n ≥ 1` and every `P = Point.some x y hns` with `n • P = Point.some x_n y_n hns_n`,
   `x_n * ((E_ℤ.ΨSq n).map (algebraMap ℤ qbar)).eval x = ((E_ℤ.Φ n).map (algebraMap ℤ qbar)).eval x`. -/
theorem shortWeierstrass_divPoly_eval_qbar
    (A B : ℤ) [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic] :
    let E_ℤ := shortWeierstrassCurve A B
    let E_qb := Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar
    (∀ {n : ℕ}, Odd n → ∀ {x y : qbar} (hns : E_qb.Nonsingular x y),
      n • (Point.some x y hns : E_qb.Point) = 0 →
        ((E_ℤ.preΨ' n).map (algebraMap ℤ qbar)).eval x = 0) ∧
    (∀ (n : ℕ) {x y x_n y_n : qbar} (hns : E_qb.Nonsingular x y)
      (hns_n : E_qb.Nonsingular x_n y_n),
      n • (Point.some x y hns : E_qb.Point) = Point.some x_n y_n hns_n →
        x_n * ((E_ℤ.ΨSq n).map (algebraMap ℤ qbar)).eval x =
          ((E_ℤ.Φ n).map (algebraMap ℤ qbar)).eval x) := by
  let _ := shortComplex_isElliptic A B
  dsimp only
  set E_ℤ := shortWeierstrassCurve A B
  set E_qb := Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar
  have hΔ_ne : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have hΔQ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ ≠ 0 :=
      (shortWeierstrassCurve (A : ℚ) (B : ℚ)).coe_Δ' ▸
        (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ'.ne_zero
    intro h0
    apply hΔQ
    have hcalc : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).Δ =
        ((-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : ℚ) := by
      dsimp [shortWeierstrassCurve, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      push_cast; ring
    rw [hcalc, h0, mul_zero, Int.cast_zero]
  obtain ⟨τ, q_r, ω₁, _, _, hω₁, hq_eq, hA_qr, hB_qr⟩ :=
    exists_real_tate_uniformization_params_all A B hΔ_ne
  have hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ) := by
    rw [hq_eq]; exact hA_qr
  have hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ) := by
    rw [hq_eq]; exact hB_qr
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  obtain ⟨C_doub, hC2, hDoub⟩ := exists_sigmaE_two_mul hω₁ τ hA_τ hB_τ
  set s_Y := C_doub / 2
  have hsY_sq : s_Y ^ 2 = 1 := by dsimp [s_Y]; linear_combination hC2 / 4
  have hId (n : ℕ) {z : ℂ} (hz : z ∉ Λ) :
      ((E_ℤ.preΨ' n).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
          (if Even n then 2 * YE ω₁ q z else 1) *
          sigmaE ω₁ q z ^ (n ^ 2) =
        (if Even n then s_Y else 1) * sigmaE ω₁ q ((n : ℂ) * z) :=
    analytic_preΨ'_sigmaE_identity A B hω₁ τ hA_τ hB_τ hC2 hDoub n hz
  have hqbar_some_coords : ∀ {x y : qbar} (hns : E_qb.Nonsingular x y),
      ∃ z : ℂ, z ∉ Λ ∧
        ellipticParamPoint hω₁ τ hA_τ hB_τ z = qbarToComplexPoint A B (Point.some x y hns) ∧
        XE ω₁ q z = (x : ℂ) ∧ YE ω₁ q z = (y : ℂ) := by
    intro x y hns
    obtain ⟨z, hz_eq⟩ :=
      ellipticParamPoint_surjective hω₁ τ hA_τ hB_τ (qbarToComplexPoint A B (Point.some x y hns))
    have hPC_some : ∃ hnsC, qbarToComplexPoint A B (Point.some x y hns) =
        Point.some (x : ℂ) (y : ℂ) hnsC := by
      dsimp [qbarToComplexPoint]
      rw [Point.map_some, affineEqPointEquiv_some]
      exact ⟨_, rfl⟩
    obtain ⟨hnsC, hPC_eq⟩ := hPC_some
    have hz_not : z ∉ Λ := by
      intro hm
      have h0 := (ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ z).mpr hm
      rw [hz_eq, hPC_eq] at h0
      nomatch h0
    obtain ⟨_, hpt_z⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz_not
    have hinj := Affine.Point.some.inj (hpt_z.symm.trans (hz_eq.trans hPC_eq))
    exact ⟨z, hz_not, hz_eq, hinj.1, hinj.2⟩
  have hmap_eval_C : ∀ (P_Z : Polynomial ℤ) (x : qbar),
      ((P_Z.map (algebraMap ℤ qbar)).eval x).1 =
        (P_Z.map (algebraMap ℤ ℂ)).eval (x : ℂ) := by
    intro P_Z x
    refine Polynomial.induction_on' P_Z (fun p₁ p₂ ih₁ ih₂ ↦ ?_) (fun k a ↦ ?_)
    · simp only [Polynomial.map_add, Polynomial.eval_add]
      change ((p₁.map (algebraMap ℤ qbar)).eval x).1 +
        ((p₂.map (algebraMap ℤ qbar)).eval x).1 = _
      rw [ih₁, ih₂]
    · simp only [Polynomial.map_monomial, Polynomial.eval_monomial]
      change ((algebraMap ℤ qbar) a).1 * (x : ℂ) ^ k = (algebraMap ℤ ℂ) a * (x : ℂ) ^ k
      simp
  refine ⟨?_, ?_⟩
  · intro n hn x y hns htors
    obtain ⟨z, hz_not, hz_pt, hXz, _⟩ := hqbar_some_coords hns
    have hnz_Λ : (n : ℂ) * z ∈ Λ := by
      apply (ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ ((n : ℂ) * z)).mp
      rw [ellipticParamPoint_nsmul hω₁ τ hA_τ hB_τ n z, hz_pt, ← map_nsmul, htors, map_zero]
    have hsn0 : sigmaE ω₁ q ((n : ℂ) * z) = 0 := (sigmaE_eq_zero_iff hω₁ τ _).mpr hnz_Λ
    have hs1_ne : sigmaE ω₁ q z ≠ 0 := fun h0 ↦ hz_not ((sigmaE_eq_zero_iff hω₁ τ z).mp h0)
    have hnot_ev : ¬ Even n := Nat.not_even_iff_odd.mpr hn
    have hid_n := hId n hz_not
    simp only [hnot_ev, ↓reduceIte, mul_one, one_mul] at hid_n
    rw [hsn0, hXz] at hid_n
    have hevC : ((E_ℤ.preΨ' n).map (algebraMap ℤ ℂ)).eval (x : ℂ) = 0 :=
      (mul_eq_zero.mp hid_n).resolve_right (pow_ne_zero (n ^ 2) hs1_ne)
    apply Subtype.ext
    rw [hmap_eval_C]
    exact hevC
  · intro n x y x_n y_n hns hns_n hnsmul
    rcases n with _ | m
    · rw [zero_nsmul] at hnsmul
      nomatch hnsmul
    obtain ⟨z, hz_not, hz_pt, hXz, hYz⟩ := hqbar_some_coords hns
    obtain ⟨z_n, hzn_not, hzn_pt, hXzn, _⟩ := hqbar_some_coords hns_n
    have hpt_eq : ellipticParamPoint hω₁ τ hA_τ hB_τ (((m + 1 : ℕ) : ℂ) * z) =
        ellipticParamPoint hω₁ τ hA_τ hB_τ z_n := by
      rw [ellipticParamPoint_nsmul hω₁ τ hA_τ hB_τ (m + 1) z, hz_pt, ← map_nsmul, hnsmul, ← hzn_pt]
    have hmz_not : ((m + 1 : ℕ) : ℂ) * z ∉ Λ := by
      intro hm
      have h0 := (ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ _).mpr hm
      rw [hpt_eq] at h0
      exact hzn_not ((ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ z_n).mp h0)
    have hX_mz : XE ω₁ q (((m + 1 : ℕ) : ℂ) * z) = (x_n : ℂ) := by
      obtain ⟨_, hp1⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hmz_not
      obtain ⟨_, hp2⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hzn_not
      have hinj := Affine.Point.some.inj (hp1.symm.trans (hpt_eq.trans hp2))
      exact hinj.1.trans hXzn
    apply Subtype.ext
    change (x_n : ℂ) * (((E_ℤ.ΨSq (m + 1 : ℕ)).map (algebraMap ℤ qbar)).eval x).1 =
      (((E_ℤ.Φ (m + 1 : ℕ)).map (algebraMap ℤ qbar)).eval x).1
    rw [hmap_eval_C, hmap_eval_C, ← hXz, ← hX_mz]
    have hΨ₂Sq_z : ((E_ℤ.Ψ₂Sq).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) = (2 * YE ω₁ q z) ^ 2 := by
      have hcub : YE ω₁ q z ^ 2 = XE ω₁ q z ^ 3 + (A : ℂ) * XE ω₁ q z + (B : ℂ) :=
        YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hz_not
      simp [E_ℤ, shortWeierstrassCurve, WeierstrassCurve.Ψ₂Sq,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      linear_combination -4 * hcub
    have hs1_ne : sigmaE ω₁ q z ≠ 0 := fun h0 ↦ hz_not ((sigmaE_eq_zero_iff hω₁ τ z).mp h0)
    have hΨSq_eq : ((E_ℤ.ΨSq (m + 1 : ℕ)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
        sigmaE ω₁ q z ^ (2 * (m + 1) ^ 2) =
        sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) ^ 2 := by
      rw [WeierstrassCurve.ΨSq_ofNat]
      have hid := hId (m + 1) hz_not
      have hsq := congrArg (fun u : ℂ ↦ u ^ 2) hid
      by_cases hev : Even (m + 1)
      · simp only [hev, ↓reduceIte, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.eval_mul, Polynomial.eval_pow, hΨ₂Sq_z] at hsq ⊢
        calc ((E_ℤ.preΨ' (m + 1)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) ^ 2 *
              (2 * YE ω₁ q z) ^ 2 * sigmaE ω₁ q z ^ (2 * (m + 1) ^ 2)
            = (((E_ℤ.preΨ' (m + 1)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
                (2 * YE ω₁ q z) * sigmaE ω₁ q z ^ ((m + 1) ^ 2)) ^ 2 := by
              have hp : sigmaE ω₁ q z ^ (2 * (m + 1) ^ 2) =
                  (sigmaE ω₁ q z ^ ((m + 1) ^ 2)) ^ 2 := by rw [← pow_mul, mul_comm]
              rw [hp]; ring
          _ = (s_Y * sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z)) ^ 2 := hsq
          _ = sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) ^ 2 := by
              linear_combination sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) ^ 2 * hsY_sq
      · simp only [hev, ↓reduceIte, Polynomial.map_pow,
          Polynomial.eval_pow, mul_one, one_mul] at hsq ⊢
        calc ((E_ℤ.preΨ' (m + 1)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) ^ 2 *
              sigmaE ω₁ q z ^ (2 * (m + 1) ^ 2)
            = (((E_ℤ.preΨ' (m + 1)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
                sigmaE ω₁ q z ^ ((m + 1) ^ 2)) ^ 2 := by
              have hp : sigmaE ω₁ q z ^ (2 * (m + 1) ^ 2) =
                  (sigmaE ω₁ q z ^ ((m + 1) ^ 2)) ^ 2 := by rw [← pow_mul, mul_comm]
              rw [hp]; ring
          _ = sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) ^ 2 := hsq
    have hprod_adj :
        (((E_ℤ.preΨ' (m + 2) * E_ℤ.preΨ' m * (if Even m then E_ℤ.Ψ₂Sq else 1)).map
            (algebraMap ℤ ℂ)).eval (XE ω₁ q z)) *
          sigmaE ω₁ q z ^ (2 * (m + 1) ^ 2 + 2) =
        sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) * sigmaE ω₁ q ((m : ℂ) * z) := by
      have hid_hi := hId (m + 2) hz_not
      have hid_lo := hId m hz_not
      have hexp : 2 * (m + 1) ^ 2 + 2 = (m + 2) ^ 2 + m ^ 2 := by ring
      by_cases hevm : Even m
      · have hev_hi : Even (m + 2) := hevm.add even_two
        simp only [hevm, hev_hi, ↓reduceIte] at hid_hi hid_lo ⊢
        simp only [Polynomial.map_mul, Polynomial.eval_mul, hΨ₂Sq_z]
        calc ((E_ℤ.preΨ' (m + 2)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
              ((E_ℤ.preΨ' m).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
              (2 * YE ω₁ q z) ^ 2 * sigmaE ω₁ q z ^ (2 * (m + 1) ^ 2 + 2)
            = (((E_ℤ.preΨ' (m + 2)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
                (2 * YE ω₁ q z) * sigmaE ω₁ q z ^ ((m + 2) ^ 2)) *
              (((E_ℤ.preΨ' m).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
                (2 * YE ω₁ q z) * sigmaE ω₁ q z ^ (m ^ 2)) := by
              rw [hexp, pow_add]; ring
          _ = (s_Y * sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z)) *
                (s_Y * sigmaE ω₁ q ((m : ℂ) * z)) := by rw [hid_hi, hid_lo]
          _ = sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) * sigmaE ω₁ q ((m : ℂ) * z) := by
              linear_combination sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) *
                sigmaE ω₁ q ((m : ℂ) * z) * hsY_sq
      · have hnot_hi : ¬ Even (m + 2) := by
          intro hh; exact hevm ((Nat.even_add.mp hh).mpr even_two)
        simp only [hevm, hnot_hi, ↓reduceIte, mul_one, one_mul] at hid_hi hid_lo ⊢
        simp only [Polynomial.map_mul, Polynomial.eval_mul]
        calc ((E_ℤ.preΨ' (m + 2)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
              ((E_ℤ.preΨ' m).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
              sigmaE ω₁ q z ^ (2 * (m + 1) ^ 2 + 2)
            = (((E_ℤ.preΨ' (m + 2)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
                sigmaE ω₁ q z ^ ((m + 2) ^ 2)) *
              (((E_ℤ.preΨ' m).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
                sigmaE ω₁ q z ^ (m ^ 2)) := by
              rw [hexp, pow_add]; ring
          _ = sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) * sigmaE ω₁ q ((m : ℂ) * z) := by
              rw [hid_hi, hid_lo]
    have hΦ_split : ((E_ℤ.Φ (m + 1 : ℕ)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) =
        XE ω₁ q z * ((E_ℤ.ΨSq (m + 1 : ℕ)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) -
          ((E_ℤ.preΨ' (m + 2) * E_ℤ.preΨ' m * (if Even m then E_ℤ.Ψ₂Sq else 1)).map
            (algebraMap ℤ ℂ)).eval (XE ω₁ q z) := by
      have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
      rw [hcast, WeierstrassCurve.Φ_ofNat, ← hcast, WeierstrassCurve.ΨSq_ofNat]
      have hev_iff : (Even (m + 1) ↔ ¬ Even m) := Nat.even_add_one
      by_cases hevm : Even m
      · have hnot1 : ¬ Even (m + 1) := fun h ↦ (hev_iff.mp h) hevm
        simp [hevm, hnot1, mul_assoc]
      · have hev1 : Even (m + 1) := hev_iff.mpr hevm
        simp [hevm, hev1, mul_assoc]
    apply mul_right_cancel₀ (pow_ne_zero (2 * (m + 1) ^ 2 + 2) hs1_ne)
    have hsig_3t : sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) * sigmaE ω₁ q ((m : ℂ) * z) =
        -(XE ω₁ q (((m + 1 : ℕ) : ℂ) * z) - XE ω₁ q z) *
          sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) ^ 2 * sigmaE ω₁ q z ^ 2 := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [sigmaE_zero]
      · have hadd_z : ((m + 1 : ℕ) : ℂ) * z + z = ((m + 2 : ℕ) : ℂ) * z := by push_cast; ring
        have hsub_z : ((m + 1 : ℕ) : ℂ) * z - z = (m : ℂ) * z := by push_cast; ring
        by_cases hhi_Λ : ((m + 2 : ℕ) : ℂ) * z ∈ Λ
        · have hs0 : sigmaE ω₁ q (((m + 2 : ℕ) : ℂ) * z) = 0 :=
            (sigmaE_eq_zero_iff hω₁ τ _).mpr hhi_Λ
          have hXeq : XE ω₁ q (((m + 1 : ℕ) : ℂ) * z) = XE ω₁ q z := by
            have heq : ((m + 1 : ℕ) : ℂ) * z = -z + ((m + 2 : ℕ) : ℂ) * z := by push_cast; ring
            rw [heq, XE_add_period hω₁ τ (-z) hhi_Λ, XE_neg]
          rw [hs0, hXeq, sub_self]; ring
        · by_cases hlo_Λ : (m : ℂ) * z ∈ Λ
          · have hs0 : sigmaE ω₁ q ((m : ℂ) * z) = 0 :=
              (sigmaE_eq_zero_iff hω₁ τ _).mpr hlo_Λ
            have hXeq : XE ω₁ q (((m + 1 : ℕ) : ℂ) * z) = XE ω₁ q z := by
              have heq : ((m + 1 : ℕ) : ℂ) * z = z + (m : ℂ) * z := by push_cast; ring
              rw [heq, XE_add_period hω₁ τ z hlo_Λ]
            rw [hs0, hXeq, sub_self]; ring
          · have h := sigmaE_add_mul_sub hω₁ τ hmz_not hz_not
              (by rwa [hadd_z]) (by rwa [hsub_z])
            dsimp only at h
            rwa [hadd_z, hsub_z] at h
    rw [hΦ_split, sub_mul, hprod_adj, hsig_3t]
    have hΨSq_p2 : ((E_ℤ.ΨSq (m + 1 : ℕ)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
        sigmaE ω₁ q z ^ (2 * (m + 1) ^ 2 + 2) =
        sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) ^ 2 * sigmaE ω₁ q z ^ 2 := by
      rw [pow_add, ← mul_assoc, hΨSq_eq]
    calc XE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
          ((E_ℤ.ΨSq (m + 1 : ℕ)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
          sigmaE ω₁ q z ^ (2 * (m + 1) ^ 2 + 2)
        = XE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
            (((E_ℤ.ΨSq (m + 1 : ℕ)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
              sigmaE ω₁ q z ^ (2 * (m + 1) ^ 2 + 2)) := by ring
      _ = XE ω₁ q (((m + 1 : ℕ) : ℂ) * z) *
            (sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) ^ 2 * sigmaE ω₁ q z ^ 2) := by rw [hΨSq_p2]
      _ = XE ω₁ q z * ((E_ℤ.ΨSq (m + 1 : ℕ)).map (algebraMap ℤ ℂ)).eval (XE ω₁ q z) *
            sigmaE ω₁ q z ^ (2 * (m + 1) ^ 2 + 2) -
          -(XE ω₁ q (((m + 1 : ℕ) : ℂ) * z) - XE ω₁ q z) *
            sigmaE ω₁ q (((m + 1 : ℕ) : ℂ) * z) ^ 2 * sigmaE ω₁ q z ^ 2 := by
          linear_combination -XE ω₁ q z * hΨSq_p2

end AnalyticDivisionPolynomialBridge

section SupersingularInertiaAndMatrixSpan

local instance instNeZeroEllLvl3 (ℓ : ℕ) [NeZero ℓ] (n : ℕ) : NeZero (ellLvl ℓ n) :=
  ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩

private lemma poly_prod_X_sub_C_dvd_of_roots {F : Type*} [Field F]
    (S : Finset F) :
    ∀ {g : Polynomial F}, (∀ r ∈ S, g.eval r = 0) →
      (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) ∣ g := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro g _
    simp
  | @insert a s ha ih =>
    intro g hg
    have ha0 : g.IsRoot a := hg a (Finset.mem_insert_self a s)
    obtain ⟨q, hgk⟩ := Polynomial.dvd_iff_isRoot.mpr ha0
    have hq : ∀ r ∈ s, q.eval r = 0 := by
      intro r hr
      have hra : r - a ≠ 0 := sub_ne_zero.mpr (fun heq ↦ ha (heq ▸ hr))
      have hev := congrArg (Polynomial.eval r) hgk
      rw [hg r (Finset.mem_insert_of_mem hr), Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left hra
    obtain ⟨q₂, hqq₂⟩ := ih hq
    refine ⟨q₂, ?_⟩
    rw [Finset.prod_insert ha, hgk, hqq₂, mul_assoc]

private lemma poly_eq_C_leadingCoeff_mul_prod_of_roots {F : Type*} [Field F]
    {f : Polynomial F} (S : Finset F) (hf0 : f ≠ 0)
    (hdeg : f.natDegree ≤ S.card) (hroots : ∀ r ∈ S, f.eval r = 0) :
    f = Polynomial.C f.leadingCoeff * ∏ r ∈ S, (Polynomial.X - Polynomial.C r) := by
  obtain ⟨q, hfq⟩ := poly_prod_X_sub_C_dvd_of_roots S hroots
  set P_S : Polynomial F := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  have hPS_monic : P_S.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r
  have hPS_ne0 : P_S ≠ 0 := hPS_monic.ne_zero
  have hPS_deg : P_S.natDegree = S.card := by
    dsimp [P_S]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r]
    simp
  have hq0 : q ≠ 0 := fun h0 ↦ hf0 (by rw [hfq, h0, mul_zero])
  have hf_deg_eq : f.natDegree = S.card + q.natDegree := by
    rw [hfq, Polynomial.natDegree_mul hPS_ne0 hq0, hPS_deg]
  have hq_deg0 : q.natDegree = 0 := by omega
  have hq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
  have hlead : f.leadingCoeff = q.coeff 0 := by
    conv_lhs => rw [hfq, hq_C]
    rw [Polynomial.leadingCoeff_mul, hPS_monic.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C]
  calc f = P_S * Polynomial.C (q.coeff 0) := by rw [hfq, ← hq_C]
    _ = Polynomial.C f.leadingCoeff * P_S := by rw [hlead, mul_comm]

private lemma padicInt_toZModEllLvl_eq_zero_iff_dvd {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (m : ℕ) (x : ℤ_[ℓ]) :
    toZModEllLvl ℓ m x = 0 ↔ (ℓ : ℤ_[ℓ]) ^ (m + 1) ∣ x := by
  have hinj : Function.Injective
      (ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ m)) (ZMod (ellLvl ℓ m))) := by
    intro a b hab
    have hback := congrArg
      (ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ m).symm) (ZMod (ℓ ^ (m + 1)))) hab
    simpa only [← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_self,
      RingHom.id_apply] using hback
  unfold toZModEllLvl
  rw [RingHom.comp_apply]
  have hiff : ZMod.castHom (dvd_of_eq (ellLvl_eq_pow ℓ m)) (ZMod (ellLvl ℓ m))
      (PadicInt.toZModPow (m + 1) x) = 0 ↔ PadicInt.toZModPow (m + 1) x = 0 :=
    ⟨fun h ↦ hinj (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩
  rw [hiff, ← RingHom.mem_ker, PadicInt.ker_toZModPow (m + 1), Ideal.mem_span_singleton]

private lemma mat2_nilpotent_conj_trace_identity {R : Type*} [CommRing R]
    (N T : Matrix (Fin 2) (Fin 2) R) (htr : N.trace = 0) (hdet : N.det = 0) :
    (N * T * N * mat2Adj T).trace = -((N * T).trace) ^ 2 := by
  rw [Matrix.trace_fin_two] at htr
  have hN11 : N 1 1 = -N 0 0 := eq_neg_of_add_eq_zero_right htr
  rw [Matrix.det_fin_two, hN11] at hdet
  simp only [Matrix.trace_fin_two, mat2Adj, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Fin.isValue, ite_true, ite_false, (by decide : (1 : Fin 2) ≠ 0), hN11]
  linear_combination -((T 0 0) ^ 2 + (T 1 1) ^ 2 + 2 * T 0 1 * T 1 0) * hdet

private lemma reflection_eigenbasis_over_zmod {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hℓ5 : 5 ≤ ℓ)
    (Z : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)))
    (hZ_sq : Z * Z = 1) (hZ_ne1 : Z ≠ 1) (hZ_nem1 : Z ≠ -1) :
    ∃ (C C_inv : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)))
      (vp vm : Fin 2 → ZMod (ellLvl ℓ 0)),
      vp ≠ 0 ∧ vm ≠ 0 ∧
      C = !![vp 0, vm 0; vp 1, vm 1] ∧
      C * C_inv = 1 ∧ C_inv * C = 1 ∧
      C_inv * Z * C = !![1, 0; 0, -1] := by
  have h2_ne0 : (2 : ZMod (ellLvl ℓ 0)) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
    have : ℓ ≤ 2 := Nat.le_of_dvd two_pos hdvd
    omega
  have hex_plus : ∃ vp : Fin 2 → ZMod (ellLvl ℓ 0), vp ≠ 0 ∧ Z.mulVec vp = vp := by
    by_contra! hall
    apply hZ_nem1
    have hall_neg : ∀ w : Fin 2 → ZMod (ellLvl ℓ 0), Z.mulVec w = -w := by
      intro w
      have hsum_fix : Z.mulVec (w + Z.mulVec w) = w + Z.mulVec w := by
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hZ_sq, Matrix.one_mulVec, add_comm]
      have h0 : w + Z.mulVec w = 0 := by
        by_contra hne
        exact hall (w + Z.mulVec w) hne hsum_fix
      exact eq_neg_of_add_eq_zero_right h0
    ext i j
    have hj := congrFun (hall_neg (Pi.single j 1)) i
    rw [Matrix.mulVec_single_one] at hj
    change Z i j = -(Pi.single (M := fun _ : Fin 2 ↦ ZMod (ellLvl ℓ 0)) j 1 i) at hj
    rw [hj]
    by_cases hij : i = j <;> simp [hij]
  have hex_minus : ∃ vm : Fin 2 → ZMod (ellLvl ℓ 0), vm ≠ 0 ∧ Z.mulVec vm = -vm := by
    by_contra! hall
    apply hZ_ne1
    have hall_pos : ∀ w : Fin 2 → ZMod (ellLvl ℓ 0), Z.mulVec w = w := by
      intro w
      have hsub_neg : Z.mulVec (w - Z.mulVec w) = -(w - Z.mulVec w) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hZ_sq, Matrix.one_mulVec, neg_sub]
      have h0 : w - Z.mulVec w = 0 := by
        by_contra hne
        exact hall (w - Z.mulVec w) hne hsub_neg
      exact (sub_eq_zero.mp h0).symm
    ext i j
    have hj := congrFun (hall_pos (Pi.single j 1)) i
    rw [Matrix.mulVec_single_one] at hj
    change Z i j = Pi.single (M := fun _ : Fin 2 ↦ ZMod (ellLvl ℓ 0)) j 1 i at hj
    rw [hj]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  obtain ⟨vp, hvp0, hvp⟩ := hex_plus
  obtain ⟨vm, hvm0, hvm⟩ := hex_minus
  let C : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)) := !![vp 0, vm 0; vp 1, vm 1]
  have hC_det : C.det ≠ 0 := by
    intro hdet0
    rw [Matrix.det_fin_two] at hdet0
    dsimp [C] at hdet0
    by_cases hvm0_0 : vm 0 ≠ 0
    · let c : ZMod (ellLvl ℓ 0) := vp 0 * (vm 0)⁻¹
      have hvp_eq : vp = c • vm := by
        ext i; fin_cases i
        · change vp 0 = (vp 0 * (vm 0)⁻¹) * vm 0
          rw [mul_assoc, inv_mul_cancel₀ hvm0_0, mul_one]
        · change vp 1 = (vp 0 * (vm 0)⁻¹) * vm 1
          apply mul_right_cancel₀ hvm0_0
          calc vp 1 * vm 0 = vp 0 * vm 1 := by linear_combination -hdet0
            _ = (vp 0 * (vm 0)⁻¹) * vm 1 * vm 0 := by
                have : (vm 0)⁻¹ * vm 0 = 1 := inv_mul_cancel₀ hvm0_0
                linear_combination -(vp 0 * vm 1) * this
      have h1 : Z.mulVec vp = c • vm := by rw [hvp, hvp_eq]
      have h2 : Z.mulVec vp = -(c • vm) := by
        rw [hvp_eq, Matrix.mulVec_smul, hvm, smul_neg]
      have heq : c • vm = -(c • vm) := h1.symm.trans h2
      have hcv0 : c • vm = 0 := by
        ext i
        have hi : (c • vm) i = -((c • vm) i) := congrFun heq i
        have h2i : (2 : ZMod (ellLvl ℓ 0)) * ((c • vm) i) = 0 := by linear_combination hi
        exact (mul_eq_zero.mp h2i).resolve_left h2_ne0
      exact hvp0 (hvp_eq.trans hcv0)
    · push Not at hvm0_0
      have hvm1_0 : vm 1 ≠ 0 := fun h1 ↦ hvm0 (by ext i; fin_cases i <;> assumption)
      rw [hvm0_0, zero_mul, sub_zero] at hdet0
      have hvp0_0 : vp 0 = 0 := (mul_eq_zero.mp hdet0).resolve_right hvm1_0
      let c : ZMod (ellLvl ℓ 0) := vp 1 * (vm 1)⁻¹
      have hvp_eq : vp = c • vm := by
        ext i; fin_cases i
        · change vp 0 = c * vm 0; simp [hvp0_0, hvm0_0]
        · change vp 1 = (vp 1 * (vm 1)⁻¹) * vm 1
          rw [mul_assoc, inv_mul_cancel₀ hvm1_0, mul_one]
      have h1 : Z.mulVec vp = c • vm := by rw [hvp, hvp_eq]
      have h2 : Z.mulVec vp = -(c • vm) := by
        rw [hvp_eq, Matrix.mulVec_smul, hvm, smul_neg]
      have heq : c • vm = -(c • vm) := h1.symm.trans h2
      have hcv0 : c • vm = 0 := by
        ext i
        have hi : (c • vm) i = -((c • vm) i) := congrFun heq i
        have h2i : (2 : ZMod (ellLvl ℓ 0)) * ((c • vm) i) = 0 := by linear_combination hi
        exact (mul_eq_zero.mp h2i).resolve_left h2_ne0
      exact hvp0 (hvp_eq.trans hcv0)
  let C_inv : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)) := (C.det)⁻¹ • mat2Adj C
  have hd : (C.det)⁻¹ * C.det = 1 := inv_mul_cancel₀ hC_det
  have hCCi : C * C_inv = 1 := mat2_mul_smul_adj C _ hd
  have hCiC : C_inv * C = 1 := mat2_smul_adj_mul C _ hd
  have hZC : Z * C = C * !![1, 0; 0, -1] := by
    have hp0 := congrFun hvp 0
    have hp1 := congrFun hvp 1
    have hm0 := congrFun hvm 0
    have hm1 := congrFun hvm 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply] at hp0 hp1 hm0 hm1
    ext i j; fin_cases i <;> fin_cases j <;>
      dsimp only [C, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · linear_combination hp0
    · linear_combination hm0
    · linear_combination hp1
    · linear_combination hm1
  refine ⟨C, C_inv, vp, vm, hvp0, hvm0, rfl, hCCi, hCiC, ?_⟩
  rw [Matrix.mul_assoc, hZC, ← Matrix.mul_assoc, hCiC, Matrix.one_mul]

private lemma transitive_subgroup_contains_neg_one_and_spans
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hℓ5 : 5 ≤ ℓ)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod (ellLvl ℓ 0))))
    (htrans : ∀ v w : Fin 2 → ZMod (ellLvl ℓ 0), v ≠ 0 → w ≠ 0 →
      ∃ h ∈ H, h.val.mulVec v = w)
    (ρ₀ : GQ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod (ellLvl ℓ 0)))
    (hH_le : ∀ h ∈ H, ∃ σ ∈ GK K_gauss, ρ₀ σ = h)
    (hR_conj_sq : (ρ₀ conjQ).val * (ρ₀ conjQ).val = 1)
    (hR_conj_det : (ρ₀ conjQ).val.det = -1) :
    (∀ M : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)),
      ∃ (S : Finset GQ) (c : GQ → ZMod (ellLvl ℓ 0)),
        M = ∑ σ ∈ S, c σ • (ρ₀ σ).val) ∧
    (∃ σ_neg ∈ GK K_gauss, (ρ₀ σ_neg).val = -1) := by
  classical
  have hℓp : ℓ.Prime := Fact.out
  have hF_card : Fintype.card (ZMod (ellLvl ℓ 0)) = ℓ := ZMod.card ℓ
  have h2_ne0 : (2 : ZMod (ellLvl ℓ 0)) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
    have : ℓ ≤ 2 := Nat.le_of_dvd two_pos hdvd
    omega
  have : IsDomain (ZMod (ellLvl ℓ 0)) := inferInstanceAs (IsDomain (ZMod ℓ))
  -- Part A: `Span_{𝔽_ℓ}(ρ₀(GQ)) = Mat₂(𝔽_ℓ)` via `conjQ` reflection eigenbasis + transitivity
  have hspan_all : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)),
      ∃ (S : Finset GQ) (c : GQ → ZMod (ellLvl ℓ 0)), M = ∑ σ ∈ S, c σ • (ρ₀ σ).val := by
    set R_c : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)) := (ρ₀ conjQ).val
    have hRc_ne1 : R_c ≠ 1 := by
      intro h1
      have hd : R_c.det = 1 := by rw [h1, Matrix.det_one]
      rw [hR_conj_det] at hd
      have h20 : (2 : ZMod (ellLvl ℓ 0)) = 0 := by linear_combination -hd
      exact h2_ne0 h20
    have hRc_nem1 : R_c ≠ -1 := by
      intro hm1
      have hd : R_c.det = 1 := by
        rw [hm1, Matrix.det_fin_two]
        norm_num
      rw [hR_conj_det] at hd
      have h20 : (2 : ZMod (ellLvl ℓ 0)) = 0 := by linear_combination -hd
      exact h2_ne0 h20
    obtain ⟨C, C_inv, vp, vm, hvp0, hvm0, hC_def, hCCi, hCiC, hRc_diag⟩ :=
      reflection_eigenbasis_over_zmod hℓ5 R_c hR_conj_sq hRc_ne1 hRc_nem1
    let sp : Submodule (ZMod (ellLvl ℓ 0)) (Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0))) :=
      Submodule.span (ZMod (ellLvl ℓ 0)) (Set.range fun σ : GQ ↦ C_inv * (ρ₀ σ).val * C)
    have hmem_sp : ∀ σ : GQ, C_inv * (ρ₀ σ).val * C ∈ sp :=
      fun σ ↦ Submodule.subset_span ⟨σ, rfl⟩
    have hmul_right : ∀ {X}, X ∈ sp → ∀ σ : GQ, X * (C_inv * (ρ₀ σ).val * C) ∈ sp := by
      intro X hX σ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
      · rintro _ ⟨τ, rfl⟩
        have heq : (C_inv * (ρ₀ τ).val * C) * (C_inv * (ρ₀ σ).val * C) =
            C_inv * (ρ₀ (τ * σ)).val * C := by
          rw [map_mul, Units.val_mul]
          calc (C_inv * (ρ₀ τ).val * C) * (C_inv * (ρ₀ σ).val * C)
              = C_inv * (ρ₀ τ).val * (C * C_inv) * (ρ₀ σ).val * C := by
                simp only [Matrix.mul_assoc]
            _ = C_inv * ((ρ₀ τ).val * (ρ₀ σ).val) * C := by
                rw [hCCi, Matrix.mul_one, Matrix.mul_assoc C_inv (ρ₀ τ).val (ρ₀ σ).val]
        rw [heq]; exact hmem_sp (τ * σ)
      · rw [Matrix.zero_mul]; exact sp.zero_mem
      · intro Y Z _ _ hY hZ; rw [Matrix.add_mul]; exact sp.add_mem hY hZ
      · intro a Y _ hY; rw [Matrix.smul_mul]; exact sp.smul_mem a hY
    have hmul_sp : ∀ {X Y}, X ∈ sp → Y ∈ sp → X * Y ∈ sp := by
      intro X Y hX hY
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
      · rintro _ ⟨σ, rfl⟩; exact hmul_right hX σ
      · rw [Matrix.mul_zero]; exact sp.zero_mem
      · intro Z W _ _ hZ hW; rw [Matrix.mul_add]; exact sp.add_mem hZ hW
      · intro a Z _ hZ; rw [Matrix.mul_smul]; exact sp.smul_mem a hZ
    have h1_sp : (1 : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0))) ∈ sp := by
      have h := hmem_sp 1
      rwa [map_one, Units.val_one, Matrix.mul_one, hCiC] at h
    have hdiag_sp : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0))) ∈ sp := by
      simpa only [← hRc_diag] using hmem_sp conjQ
    have hE00 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0))) ∈ sp := by
      have hm := sp.smul_mem (2 : ZMod (ellLvl ℓ 0))⁻¹ (sp.add_mem h1_sp hdiag_sp)
      have h2i : (2 : ZMod (ellLvl ℓ 0))⁻¹ * 2 = 1 := inv_mul_cancel₀ h2_ne0
      have heq : (2 : ZMod (ellLvl ℓ 0))⁻¹ •
          ((1 : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0))) + !![1, 0; 0, -1]) = !![1, 0; 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          simp [h2i, show (1 : ZMod (ellLvl ℓ 0)) + 1 = 2 by norm_num]
      rwa [heq] at hm
    have hE11 : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0))) ∈ sp := by
      have hm := sp.sub_mem h1_sp hE00
      have heq : (1 : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0))) - !![1, 0; 0, 0] =
          !![0, 0; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rwa [heq] at hm
    have hCe0 : C.mulVec ![1, 0] = vp := by
      rw [hC_def]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    have hCe1 : C.mulVec ![0, 1] = vm := by
      rw [hC_def]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    obtain ⟨h₁, hh₁_H, hh₁_mv⟩ := htrans vp vm hvp0 hvm0
    obtain ⟨σ₁, _, hσ₁_eq⟩ := hH_le h₁ hh₁_H
    obtain ⟨h₂, hh₂_H, hh₂_mv⟩ := htrans vm vp hvm0 hvp0
    obtain ⟨σ₂, _, hσ₂_eq⟩ := hH_le h₂ hh₂_H
    let M₁ := C_inv * (ρ₀ σ₁).val * C
    have hM₁_e0 : M₁.mulVec ![1, 0] = ![0, 1] := by
      dsimp [M₁]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCe0, hσ₁_eq, hh₁_mv, ← hCe1,
        Matrix.mulVec_mulVec, hCiC, Matrix.one_mulVec]
    have hM₁_10 : M₁ 1 0 = 1 := by
      have h := congrFun hM₁_e0 1
      simpa [Matrix.mulVec, dotProduct] using h
    let M₂ := C_inv * (ρ₀ σ₂).val * C
    have hM₂_e1 : M₂.mulVec ![0, 1] = ![1, 0] := by
      dsimp [M₂]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCe1, hσ₂_eq, hh₂_mv, ← hCe0,
        Matrix.mulVec_mulVec, hCiC, Matrix.one_mulVec]
    have hM₂_01 : M₂ 0 1 = 1 := by
      have h := congrFun hM₂_e1 0
      simpa [Matrix.mulVec, dotProduct] using h
    have hE10 : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0))) ∈ sp := by
      have hm := hmul_sp (hmul_sp hE11 (hmem_sp σ₁)) hE00
      have heq : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0))) * M₁ *
          !![1, 0; 0, 0] = !![0, 0; 1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
          (try rw [hM₁_10]) <;> ring
      rwa [heq] at hm
    have hE01 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0))) ∈ sp := by
      have hm := hmul_sp (hmul_sp hE00 (hmem_sp σ₂)) hE11
      have heq : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0))) * M₂ *
          !![0, 0; 0, 1] = !![0, 1; 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
          (try rw [hM₂_01]) <;> ring
      rwa [heq] at hm
    intro M
    let N := C_inv * M * C
    have hN_sp : N ∈ sp := by
      have hN_eq : N = N 0 0 • !![1, 0; 0, 0] + N 0 1 • !![0, 1; 0, 0] +
          N 1 0 • !![0, 0; 1, 0] + N 1 1 • !![0, 0; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hN_eq]
      exact sp.add_mem (sp.add_mem (sp.add_mem (sp.smul_mem _ hE00) (sp.smul_mem _ hE01))
        (sp.smul_mem _ hE10)) (sp.smul_mem _ hE11)
    obtain ⟨f, hf_sum⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hN_sp
    refine ⟨f.support, fun σ ↦ f σ, ?_⟩
    have hsum_conj : ∑ σ ∈ f.support, f σ • (C_inv * (ρ₀ σ).val * C) = C_inv * M * C := by
      simpa [Finsupp.sum, N] using hf_sum
    calc M = C * (C_inv * M * C) * C_inv := by
          calc M = (C * C_inv) * M * (C * C_inv) := by rw [hCCi, Matrix.one_mul, Matrix.mul_one]
            _ = C * (C_inv * M * C) * C_inv := by simp only [Matrix.mul_assoc]
      _ = C * (∑ σ ∈ f.support, f σ • (C_inv * (ρ₀ σ).val * C)) * C_inv := by rw [← hsum_conj]
      _ = ∑ σ ∈ f.support, f σ • (ρ₀ σ).val := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          calc C * (C_inv * (ρ₀ σ).val * C) * C_inv
              = (C * C_inv) * (ρ₀ σ).val * (C * C_inv) := by simp only [Matrix.mul_assoc]
            _ = (ρ₀ σ).val := by rw [hCCi, Matrix.one_mul, Matrix.mul_one]
  -- Part B: `-1 ∈ H` via Sylow 2-subgroup of `H`
  refine ⟨hspan_all, ?_⟩
  suffices hneg_H : ∃ h ∈ H, h.val = -1 by
    obtain ⟨h, hhH, hh_neg⟩ := hneg_H
    obtain ⟨σ_neg, hσ_GK, hσ_eq⟩ := hH_le h hhH
    exact ⟨σ_neg, hσ_GK, by rw [hσ_eq, hh_neg]⟩
  let V_nz : Finset (Fin 2 → ZMod (ellLvl ℓ 0)) := Finset.univ.erase 0
  have hV_card : V_nz.card = ℓ ^ 2 - 1 := by
    dsimp [V_nz]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi,
      Fin.prod_univ_two, hF_card]
    ring_nf
  let e0 : Fin 2 → ZMod (ellLvl ℓ 0) := ![1, 0]
  have he0_ne : e0 ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [e0] at this
  let act0 : H → (Fin 2 → ZMod (ellLvl ℓ 0)) := fun h ↦ h.1.val.mulVec e0
  have hact0_mem : ∀ h : H, act0 h ∈ V_nz := by
    intro h
    rw [Finset.mem_erase]
    refine ⟨fun h0 ↦ he0_ne ?_, Finset.mem_univ _⟩
    have hinv : (h.1⁻¹).val.mulVec (act0 h) = e0 := by
      dsimp [act0]
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at hinv
    exact hinv.symm
  let Stab : Finset H := Finset.univ.filter (fun h : H ↦ act0 h = e0)
  have hfiber_card : ∀ v ∈ V_nz, (Finset.univ.filter (fun h : H ↦ act0 h = v)).card = Stab.card := by
    intro v hv
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    obtain ⟨h_v, hh_v, hmv_v⟩ := htrans e0 v he0_ne hv0
    let g_v : H := ⟨h_v, hh_v⟩
    refine (Finset.card_bij (fun (s : H) (_ : s ∈ Stab) ↦ g_v * s) ?_ ?_ ?_).symm
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp [act0] at hs ⊢
      change (g_v.1.val * s.1.val).mulVec e0 = v
      rw [← Matrix.mulVec_mulVec, hs.2]
      exact hmv_v
    · intro s₁ _ s₂ _ heq
      exact mul_left_cancel heq
    · intro h hh
      rw [Finset.mem_filter] at hh
      refine ⟨g_v⁻¹ * h, ?_, mul_inv_cancel_left g_v h⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hh2 : h.1.val.mulVec e0 = v := hh.2
      dsimp [act0]
      change ((g_v⁻¹ : H).1.val * h.1.val).mulVec e0 = e0
      have hmul : (g_v⁻¹ : H).1.val * g_v.1.val = 1 := by
        change ((g_v⁻¹ * g_v : H).1).val = 1; rw [inv_mul_cancel]; rfl
      rw [← Matrix.mulVec_mulVec, hh2, ← hmv_v, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hdvd_H : (ℓ ^ 2 - 1) ∣ Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    have hsum : Fintype.card H = ∑ v ∈ V_nz, (Finset.univ.filter (fun h : H ↦ act0 h = v)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun h _ ↦ hact0_mem h)
    rw [hsum, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, hV_card]
    exact dvd_mul_right _ _
  have hF_units_card : Nat.card (ZMod (ellLvl ℓ 0))ˣ = ℓ - 1 := by
    rw [Nat.card_eq_fintype_card]
    let nz_set : Finset (ZMod (ellLvl ℓ 0)) := Finset.univ.erase 0
    let e_u : (ZMod (ellLvl ℓ 0))ˣ ≃ nz_set :=
      { toFun := fun u ↦ ⟨u.val, Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩⟩
        invFun := fun x ↦ Units.mk0 x.1 (Finset.mem_erase.mp x.2).1
        left_inv := fun u ↦ Units.ext rfl
        right_inv := fun x ↦ Subtype.ext rfl }
    rw [Fintype.card_congr e_u, Fintype.card_coe]
    dsimp [nz_set]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hF_card]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 H := Classical.arbitrary (Sylow 2 H)
  let P_sub : Subgroup H := P.toSubgroup
  have hP_is2 : IsPGroup 2 P_sub := P.isPGroup'
  have hP_noninj : ∀ φ : P_sub →* (ZMod (ellLvl ℓ 0))ˣ, ∃ g : P_sub, g ≠ 1 ∧ φ g = 1 := by
    intro φ
    have hP_img : IsPGroup 2 φ.range := by
      rintro ⟨_, g, rfl⟩
      obtain ⟨k, hk⟩ := hP_is2 g
      exact ⟨k, Subtype.ext (by change (φ g) ^ (2 ^ k) = 1; rw [← map_pow, hk, map_one])⟩
    obtain ⟨j, hj⟩ := (IsPGroup.iff_card (p := 2)).mp hP_img
    have hdvd_u : 2 ^ j ∣ ℓ - 1 := by
      rw [← hj, ← hF_units_card]
      exact Subgroup.card_subgroup_dvd_card φ.range
    have h2_lp1 : 2 ∣ ℓ + 1 := by
      rcases hℓp.odd_of_ne_two (by omega) with ⟨k, rfl⟩
      exact ⟨k + 1, by ring⟩
    have hdvd_l2 : 2 ^ (j + 1) ∣ ℓ ^ 2 - 1 := by
      have hfac : ℓ ^ 2 - 1 = (ℓ - 1) * (ℓ + 1) := by
        zify [show 1 ≤ ℓ by omega, show 1 ≤ ℓ ^ 2 by nlinarith]; ring
      rw [pow_succ, hfac]
      exact mul_dvd_mul hdvd_u h2_lp1
    have hdvd_H' : 2 ^ (j + 1) ∣ Nat.card P_sub * P_sub.index := by
      rw [Subgroup.card_mul_index P_sub]
      exact hdvd_l2.trans hdvd_H
    have hcop : Nat.Coprime (2 ^ (j + 1)) P_sub.index :=
      (Nat.prime_two.coprime_pow_of_not_dvd P.not_dvd_index).symm
    have hdvd_P : 2 ^ (j + 1) ∣ Nat.card P_sub :=
      hcop.dvd_of_dvd_mul_right hdvd_H'
    have hP_pos : 0 < Nat.card P_sub := Nat.card_pos
    have hlt_card : Nat.card φ.range < Nat.card P_sub := by
      have hle : 2 ^ (j + 1) ≤ Nat.card P_sub := Nat.le_of_dvd hP_pos hdvd_P
      rw [hj, pow_succ] at *
      have : 0 < 2 ^ j := pow_pos two_pos j
      omega
    by_contra! hall
    have hinj : Function.Injective φ.rangeRestrict := by
      intro a b hab
      have h1 : φ (a * b⁻¹) = 1 := by
        rw [map_mul, map_inv]
        have hv : φ a = φ b := congrArg Subtype.val hab
        rw [hv, mul_inv_cancel]
      have hab1 : a * b⁻¹ = 1 := by
        by_contra hne
        exact hall (a * b⁻¹) hne h1
      exact mul_inv_eq_one.mp hab1
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlt_card
    exact (not_le_of_gt hlt_card) (Fintype.card_le_of_injective φ.rangeRestrict hinj)
  have h_inv_of_ne1 : ∀ x : P_sub, x ≠ 1 →
      ∃ m : ℕ, x ^ (2 ^ m) ≠ 1 ∧ (x ^ (2 ^ m)) ^ 2 = 1 := by
    intro x hx
    have hex : ∃ k : ℕ, x ^ (2 ^ k) = 1 := hP_is2 x
    have hk_spec : x ^ (2 ^ Nat.find hex) = 1 := Nat.find_spec hex
    rcases hk : Nat.find hex with _ | m
    · exfalso
      rw [hk] at hk_spec
      exact hx (by simpa using hk_spec)
    · refine ⟨m, ?_, ?_⟩
      · exact Nat.find_min hex (hk ▸ Nat.lt_succ_self m)
      · rw [← pow_mul, ← pow_succ, ← hk]
        exact hk_spec
  obtain ⟨g₀, hg₀_ne1, _⟩ := hP_noninj (1 : P_sub →* (ZMod (ellLvl ℓ 0))ˣ)
  have : Nontrivial P_sub := ⟨⟨g₀, 1, hg₀_ne1⟩⟩
  have : Nontrivial (Subgroup.center P_sub) := hP_is2.center_nontrivial
  obtain ⟨z_c, hz_c_ne1⟩ := exists_ne (1 : Subgroup.center P_sub)
  have hzc_val_ne1 : (z_c : P_sub) ≠ 1 :=
    fun h1 ↦ hz_c_ne1 (Subtype.ext h1)
  obtain ⟨m_z, hzm_ne1, hzm_sq⟩ := h_inv_of_ne1 z_c.1 hzc_val_ne1
  let z : P_sub := z_c.1 ^ (2 ^ m_z)
  have hz_center : z ∈ Subgroup.center P_sub := Subgroup.pow_mem _ z_c.2 _
  set Z : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)) := z.1.1.val
  have hZ_sq : Z * Z = 1 := by
    have hv : (z ^ 2 : P_sub).1.1.val = (1 : P_sub).1.1.val :=
      congrArg (fun u : P_sub ↦ u.1.1.val) hzm_sq
    simpa [Z, sq] using hv
  have hZ_ne1 : Z ≠ 1 := by
    intro h1
    apply hzm_ne1
    exact Subtype.ext (Subtype.ext (Units.ext h1))
  by_cases hZ_m1 : Z = -1
  · exact ⟨z.1.1, z.1.2, hZ_m1⟩
  · obtain ⟨C, C_inv, _, _, _, _, _, hCCi, hCiC, hZ_diag⟩ :=
      reflection_eigenbasis_over_zmod hℓ5 Z hZ_sq hZ_ne1 hZ_m1
    let D : ↥P_sub → Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)) :=
      fun g ↦ C_inv * g.1.1.val * C
    have hD_one : D 1 = 1 := by dsimp [D]; simp [hCiC]
    have hD_mul : ∀ g₁ g₂ : ↥P_sub, D (g₁ * g₂) = D g₁ * D g₂ := by
      intro g₁ g₂
      change C_inv * (g₁.1.1.val * g₂.1.1.val) * C = (C_inv * g₁.1.1.val * C) * (C_inv * g₂.1.1.val * C)
      calc C_inv * (g₁.1.1.val * g₂.1.1.val) * C
          = C_inv * g₁.1.1.val * (C * C_inv) * g₂.1.1.val * C := by
            rw [hCCi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (C_inv * g₁.1.1.val * C) * (C_inv * g₂.1.1.val * C) := by
            simp only [Matrix.mul_assoc]
    have hD_diag : ∀ g : ↥P_sub, D g 0 1 = 0 ∧ D g 1 0 = 0 := by
      intro g
      have hcomm_P : g * z = z * g := Subgroup.mem_center_iff.mp hz_center g
      have hcomm_D : D g * D z = D z * D g := by rw [← hD_mul, hcomm_P, hD_mul]
      have hDz : D z = !![1, 0; 0, -1] := hZ_diag
      rw [hDz] at hcomm_D
      have h01 := congrFun (congrFun hcomm_D 0) 1
      have h10 := congrFun (congrFun hcomm_D 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.isValue] at h01 h10
      have h2_01 : (2 : ZMod (ellLvl ℓ 0)) * D g 0 1 = 0 := by linear_combination -h01
      have h2_10 : (2 : ZMod (ellLvl ℓ 0)) * D g 1 0 = 0 := by linear_combination h10
      exact ⟨(mul_eq_zero.mp h2_01).resolve_left h2_ne0,
        (mul_eq_zero.mp h2_10).resolve_left h2_ne0⟩
    have hD_form : ∀ g : ↥P_sub, D g = !![D g 0 0, 0; 0, D g 1 1] := by
      intro g
      obtain ⟨h01, h10⟩ := hD_diag g
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10]
    have hD_entry_mul : ∀ g₁ g₂ : ↥P_sub,
        D (g₁ * g₂) 0 0 = D g₁ 0 0 * D g₂ 0 0 ∧
        D (g₁ * g₂) 1 1 = D g₁ 1 1 * D g₂ 1 1 := by
      intro g₁ g₂
      rw [hD_mul, hD_form g₁, hD_form g₂]
      constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    let φ₀ : ↥P_sub →* (ZMod (ellLvl ℓ 0))ˣ :=
      { toFun := fun g ↦
          { val := D g 0 0
            inv := D g⁻¹ 0 0
            val_inv := by rw [← (hD_entry_mul g g⁻¹).1, mul_inv_cancel, hD_one]; rfl
            inv_val := by rw [← (hD_entry_mul g⁻¹ g).1, inv_mul_cancel, hD_one]; rfl }
        map_one' := by ext; change D 1 0 0 = 1; rw [hD_one]; rfl
        map_mul' := fun g₁ g₂ ↦ Units.ext (hD_entry_mul g₁ g₂).1 }
    let φ₁ : ↥P_sub →* (ZMod (ellLvl ℓ 0))ˣ :=
      { toFun := fun g ↦
          { val := D g 1 1
            inv := D g⁻¹ 1 1
            val_inv := by rw [← (hD_entry_mul g g⁻¹).2, mul_inv_cancel, hD_one]; rfl
            inv_val := by rw [← (hD_entry_mul g⁻¹ g).2, inv_mul_cancel, hD_one]; rfl }
        map_one' := by ext; change D 1 1 1 = 1; rw [hD_one]; rfl
        map_mul' := fun g₁ g₂ ↦ Units.ext (hD_entry_mul g₁ g₂).2 }
    obtain ⟨g₁, hg₁_ne1, hφ₀_g₁⟩ := hP_noninj φ₀
    obtain ⟨m₁, hr₁_ne1, hr₁_sq⟩ := h_inv_of_ne1 g₁ hg₁_ne1
    let r₁ : ↥P_sub := g₁ ^ (2 ^ m₁)
    have hφ₀_r₁ : D r₁ 0 0 = 1 := by
      change (φ₀ r₁ : ZMod (ellLvl ℓ 0)) = 1
      dsimp [r₁]; rw [map_pow, hφ₀_g₁, one_pow, Units.val_one]
    have hDr₁_sq : (D r₁ 1 1) ^ 2 = 1 := by
      have hsq1 : D (r₁ * r₁) 1 1 = 1 := by
        have hr1_mul : r₁ * r₁ = 1 := by simpa [r₁, sq] using hr₁_sq
        rw [hr1_mul, hD_one]; rfl
      simpa [sq, (hD_entry_mul r₁ r₁).2] using hsq1
    have hDr₁_ne1 : D r₁ 1 1 ≠ 1 := by
      intro h1
      have hDr₁_eq1 : D r₁ = 1 := by
        rw [hD_form r₁, hφ₀_r₁, h1]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hr₁_val1 : r₁.1.1.val = 1 := by
        calc r₁.1.1.val = (C * C_inv) * r₁.1.1.val * (C * C_inv) := by
              rw [hCCi, Matrix.one_mul, Matrix.mul_one]
          _ = C * D r₁ * C_inv := by dsimp [D]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hDr₁_eq1, Matrix.mul_one, hCCi]
      exact hr₁_ne1 (Subtype.ext (Subtype.ext (Units.ext hr₁_val1)))
    have hDr₁_m1 : D r₁ 1 1 = -1 := (sq_eq_one_iff.mp hDr₁_sq).resolve_left hDr₁_ne1
    obtain ⟨g₂, hg₂_ne1, hφ₁_g₂⟩ := hP_noninj φ₁
    obtain ⟨m₂, hr₂_ne1, hr₂_sq⟩ := h_inv_of_ne1 g₂ hg₂_ne1
    let r₂ : ↥P_sub := g₂ ^ (2 ^ m₂)
    have hφ₁_r₂ : D r₂ 1 1 = 1 := by
      change (φ₁ r₂ : ZMod (ellLvl ℓ 0)) = 1
      dsimp [r₂]; rw [map_pow, hφ₁_g₂, one_pow, Units.val_one]
    have hDr₂_sq : (D r₂ 0 0) ^ 2 = 1 := by
      have hsq2 : D (r₂ * r₂) 0 0 = 1 := by
        have hr2_mul : r₂ * r₂ = 1 := by simpa [r₂, sq] using hr₂_sq
        rw [hr2_mul, hD_one]; rfl
      simpa [sq, (hD_entry_mul r₂ r₂).1] using hsq2
    have hDr₂_ne1 : D r₂ 0 0 ≠ 1 := by
      intro h1
      have hDr₂_eq1 : D r₂ = 1 := by
        rw [hD_form r₂, h1, hφ₁_r₂]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hr₂_val1 : r₂.1.1.val = 1 := by
        calc r₂.1.1.val = (C * C_inv) * r₂.1.1.val * (C * C_inv) := by
              rw [hCCi, Matrix.one_mul, Matrix.mul_one]
          _ = C * D r₂ * C_inv := by dsimp [D]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hDr₂_eq1, Matrix.mul_one, hCCi]
      exact hr₂_ne1 (Subtype.ext (Subtype.ext (Units.ext hr₂_val1)))
    have hDr₂_m1 : D r₂ 0 0 = -1 := (sq_eq_one_iff.mp hDr₂_sq).resolve_left hDr₂_ne1
    have hD_prod : D (r₁ * r₂) = -1 := by
      rw [hD_form (r₁ * r₂), (hD_entry_mul r₁ r₂).1, (hD_entry_mul r₁ r₂).2,
        hφ₀_r₁, hDr₂_m1, hDr₁_m1, hφ₁_r₂, one_mul, mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    refine ⟨(r₁ * r₂).1.1, (r₁ * r₂).1.2, ?_⟩
    calc (r₁ * r₂).1.1.val
        = (C * C_inv) * (r₁ * r₂).1.1.val * (C * C_inv) := by
            rw [hCCi, Matrix.one_mul, Matrix.mul_one]
      _ = C * D (r₁ * r₂) * C_inv := by dsimp [D]; simp only [Matrix.mul_assoc]
      _ = -1 := by rw [hD_prod, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hCCi]

private lemma pro_ell_hyperbolic_from_nontrivial_mod_ell5
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hℓ5 : 5 ≤ ℓ)
    (Ψ : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ n) σ).val)
    (hspan : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)),
      ∃ (S : Finset GQ) (c : GQ → ZMod (ellLvl ℓ 0)),
        M = ∑ σ ∈ S, c σ • (galoisTorsionRep (Ψ 0) σ).val)
    {γ₁ : GQ} (hγ₁_GK : γ₁ ∈ GK K_gauss)
    (hγ₁_mod0 : (galoisTorsionRep (Ψ 0) γ₁).val = 1)
    (hγ₁_mod4_ne1 : (galoisTorsionRep (Ψ 4) γ₁).val ≠ 1)
    (hγ₁_det4 : (galoisTorsionRep (Ψ 4) γ₁).val.det = 1) :
    ∃ σ_hyp ∈ GK K_gauss,
      (galoisTorsionRep (Ψ 0) σ_hyp).val = 1 ∧
      (padicTorsionMat Ψ hcompat σ_hyp).det = 1 ∧
      (padicTorsionMat Ψ hcompat σ_hyp).trace ≠ 2 ∧
      (padicTorsionMat Ψ hcompat σ_hyp).trace ≠ -2 := by
  classical
  have hℓp : ℓ.Prime := Fact.out
  have hℓ_ne0_zp : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.ne_zero
  have h2_ne0 : (2 : ZMod (ellLvl ℓ 0)) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
    have : ℓ ≤ 2 := Nat.le_of_dvd two_pos hdvd
    omega
  obtain ⟨M₁, hM₁_def⟩ : ∃ X, padicTorsionMat Ψ hcompat γ₁ = X := ⟨_, rfl⟩
  have hex_lvl : ∃ n : ℕ, n ≤ 4 ∧ (galoisTorsionRep (Ψ n) γ₁).val ≠ 1 :=
    ⟨4, le_rfl, hγ₁_mod4_ne1⟩
  obtain ⟨hr_le4, hr_ne1⟩ := Nat.find_spec hex_lvl
  obtain ⟨r₀, hr_eq⟩ : ∃ r₀ : ℕ, Nat.find hex_lvl = r₀ + 1 := by
    rcases hk : Nat.find hex_lvl with _ | r₀
    · exfalso; rw [hk] at hr_ne1; exact hr_ne1 hγ₁_mod0
    · exact ⟨r₀, rfl⟩
  let r : ℕ := r₀ + 1
  have hr_find : Nat.find hex_lvl = r := hr_eq
  rw [hr_find] at hr_le4 hr_ne1
  have hr_ge1 : 1 ≤ r := by omega
  have hr₀_eq1 : (galoisTorsionRep (Ψ r₀) γ₁).val = 1 := by
    by_contra hne
    exact Nat.find_min hex_lvl (hr_eq ▸ Nat.lt_succ_self r₀) ⟨by omega, hne⟩
  have hM₁_sub_dvd : ∀ i j : Fin 2,
      (ℓ : ℤ_[ℓ]) ^ r ∣ (M₁ - 1) i j := by
    intro i j
    have : NeZero (ellLvl ℓ r₀) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) r₀⟩
    rw [show r = r₀ + 1 from rfl, ← padicInt_toZModEllLvl_eq_zero_iff_dvd r₀,
      Matrix.sub_apply, map_sub, ← hM₁_def,
      toZModEllLvl_padicTorsionMat Ψ hcompat γ₁ r₀ i j, hr₀_eq1]
    fin_cases i <;> fin_cases j <;> simp
  choose B_fn hB_fn using hM₁_sub_dvd
  obtain ⟨B, hB_def⟩ : ∃ X : Matrix (Fin 2) (Fin 2) ℤ_[ℓ], Matrix.of B_fn = X := ⟨_, rfl⟩
  have hB_entry : ∀ i j, (M₁ - 1) i j = (ℓ : ℤ_[ℓ]) ^ r * B i j := by
    intro i j; rw [← hB_def]; exact hB_fn i j
  have hM₁_eq : M₁ = 1 + (ℓ : ℤ_[ℓ]) ^ r • B := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hB_entry i j,
      Matrix.sub_apply, add_sub_cancel]
  obtain ⟨B_bar, hB_bar_def⟩ :
      ∃ X : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)), B.map (toZModEllLvl ℓ 0) = X := ⟨_, rfl⟩
  have hB_bar_ne0 : B_bar ≠ 0 := by
    intro hB0
    apply hr_ne1
    have : NeZero (ellLvl ℓ r) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) r⟩
    rw [← padicTorsionMat_map_toZModEllLvl Ψ hcompat γ₁ r, hM₁_def]
    ext i j
    rw [Matrix.map_apply]
    have h0_ij : toZModEllLvl ℓ 0 (B i j) = 0 := by
      have := congrFun (congrFun (hB_bar_def.trans hB0) i) j
      simpa using this
    obtain ⟨b', hb'⟩ := (padicInt_toZModEllLvl_eq_zero_iff_dvd 0 (B i j)).mp h0_ij
    rw [pow_one] at hb'
    have hdvd_r1 : (ℓ : ℤ_[ℓ]) ^ (r + 1) ∣ (M₁ - 1) i j := by
      refine ⟨b', ?_⟩
      rw [hB_entry i j, hb', pow_succ]; ring
    have hmod_r0 : toZModEllLvl ℓ r ((M₁ - 1) i j) = 0 :=
      (padicInt_toZModEllLvl_eq_zero_iff_dvd r ((M₁ - 1) i j)).mpr hdvd_r1
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at hmod_r0
    rw [hmod_r0]
    fin_cases i <;> fin_cases j <;> simp
  have hB_bar_tr0 : B_bar.trace = 0 := by
    have : NeZero (ellLvl ℓ 4) := ⟨ellLvl_ne_zero (NeZero.ne ℓ) 4⟩
    have hdet4_mod : toZModEllLvl ℓ 4 (M₁.det - 1) = 0 := by
      rw [← hM₁_def, map_sub, map_one, Matrix.det_fin_two, map_sub, map_mul, map_mul,
        toZModEllLvl_padicTorsionMat Ψ hcompat γ₁ 4,
        toZModEllLvl_padicTorsionMat Ψ hcompat γ₁ 4,
        toZModEllLvl_padicTorsionMat Ψ hcompat γ₁ 4,
        toZModEllLvl_padicTorsionMat Ψ hcompat γ₁ 4,
        ← Matrix.det_fin_two, hγ₁_det4, sub_self]
    have hdvd5 : (ℓ : ℤ_[ℓ]) ^ 5 ∣ (M₁.det - 1) :=
      (padicInt_toZModEllLvl_eq_zero_iff_dvd 4 (M₁.det - 1)).mp hdet4_mod
    have hdvd_r1_det : (ℓ : ℤ_[ℓ]) ^ (r + 1) ∣ (M₁.det - 1) :=
      (pow_dvd_pow (ℓ : ℤ_[ℓ]) (by omega : r + 1 ≤ 5)).trans hdvd5
    have hdet_exp : M₁.det - 1 =
        (ℓ : ℤ_[ℓ]) ^ r * B.trace + (ℓ : ℤ_[ℓ]) ^ (2 * r) * B.det := by
      rw [hM₁_eq, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, pow_mul]
      ring
    have hdvd_2r : (ℓ : ℤ_[ℓ]) ^ (r + 1) ∣ (ℓ : ℤ_[ℓ]) ^ (2 * r) * B.det :=
      dvd_mul_of_dvd_left (pow_dvd_pow (ℓ : ℤ_[ℓ]) (by omega : r + 1 ≤ 2 * r)) _
    have hdvd_tr_r : (ℓ : ℤ_[ℓ]) ^ (r + 1) ∣ (ℓ : ℤ_[ℓ]) ^ r * B.trace := by
      rw [hdet_exp] at hdvd_r1_det
      simpa using dvd_sub hdvd_r1_det hdvd_2r
    obtain ⟨q_tr, hq_tr⟩ := hdvd_tr_r
    have htr_dvd1 : (ℓ : ℤ_[ℓ]) ^ 1 ∣ B.trace := by
      refine ⟨q_tr, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero r hℓ_ne0_zp)
      rw [hq_tr, pow_succ, pow_one]; ring
    have htr_mod0 : toZModEllLvl ℓ 0 B.trace = 0 :=
      (padicInt_toZModEllLvl_eq_zero_iff_dvd 0 B.trace).mpr htr_dvd1
    rw [← hB_bar_def]
    simpa [Matrix.trace_fin_two] using htr_mod0
  have hex_nc_mat : ∃ E : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)),
      B_bar * E ≠ E * B_bar := by
    by_contra! hcomm_all
    have h01_eq := hcomm_all !![1, 0; 0, 0]
    have hB01 : B_bar 0 1 = 0 := by
      have h := congrFun (congrFun h01_eq 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h.symm
    have hB10 : B_bar 1 0 = 0 := by
      have h := congrFun (congrFun h01_eq 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    have hswap_eq := hcomm_all !![0, 1; 0, 0]
    have hB_diag_eq : B_bar 0 0 = B_bar 1 1 := by
      have h := congrFun (congrFun hswap_eq 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.isValue] at h
      linear_combination h
    rw [Matrix.trace_fin_two, ← hB_diag_eq] at hB_bar_tr0
    have h2B : (2 : ZMod (ellLvl ℓ 0)) * B_bar 0 0 = 0 := by linear_combination hB_bar_tr0
    have hB00 : B_bar 0 0 = 0 := (mul_eq_zero.mp h2B).resolve_left h2_ne0
    have hB11 : B_bar 1 1 = 0 := hB_diag_eq.symm.trans hB00
    apply hB_bar_ne0
    ext i j; fin_cases i <;> fin_cases j <;> assumption
  obtain ⟨E_nc, hE_nc⟩ := hex_nc_mat
  have hex_gnc : ∃ g_nc : GQ,
      B_bar * (galoisTorsionRep (Ψ 0) g_nc).val ≠ (galoisTorsionRep (Ψ 0) g_nc).val * B_bar := by
    by_contra! hall_comm
    obtain ⟨S, c, hE_sum⟩ := hspan E_nc
    apply hE_nc
    rw [hE_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hall_comm σ]
  obtain ⟨g_nc, hg_nc⟩ := hex_gnc
  let γ₀ : GQ := γ₁ * g_nc * γ₁⁻¹ * g_nc⁻¹
  have hγ₀_GK : γ₀ ∈ GK K_gauss := by
    have hassoc : γ₀ = γ₁ * (g_nc * γ₁⁻¹ * g_nc⁻¹) := by dsimp [γ₀]; simp only [mul_assoc]
    rw [hassoc]
    exact (GK K_gauss).mul_mem hγ₁_GK
      (normal_GK_gauss.conj_mem γ₁⁻¹ ((GK K_gauss).inv_mem hγ₁_GK) g_nc)
  have hγ₀_mod0 : (galoisTorsionRep (Ψ 0) γ₀).val = 1 := by
    dsimp [γ₀]
    have hγ₁_u1 : galoisTorsionRep (Ψ 0) γ₁ = 1 := Units.ext hγ₁_mod0
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hγ₁_u1, inv_one, one_mul, mul_one,
      mul_inv_cancel]
    rfl
  have hγ₀_det1 : (padicTorsionMat Ψ hcompat γ₀).det = 1 := by
    rw [(det_and_trace_padicTorsionMat Ψ Ψ hcompat hcompat γ₀).1]
    dsimp [γ₀]
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    have hcomm_u : cycQ ℓ γ₁ * cycQ ℓ g_nc * (cycQ ℓ γ₁)⁻¹ * (cycQ ℓ g_nc)⁻¹ = 1 := by
      rw [mul_right_comm (cycQ ℓ γ₁) (cycQ ℓ g_nc) (cycQ ℓ γ₁)⁻¹, mul_inv_cancel,
        one_mul, mul_inv_cancel]
    rw [hcomm_u, Units.val_one]
  obtain ⟨M₀, hM₀_def⟩ : ∃ X, padicTorsionMat Ψ hcompat γ₀ = X := ⟨_, rfl⟩
  by_cases hM₀_tr2 : M₀.trace ≠ 2
  · refine ⟨γ₀, hγ₀_GK, hγ₀_mod0, hγ₀_det1, ?_,
      padicTorsionMat_trace_ne_neg_two_of_mod_one hℓ5 Ψ hcompat hγ₀_mod0⟩
    rwa [hM₀_def]
  · push Not at hM₀_tr2
    obtain ⟨S_nc, hS_nc_def⟩ : ∃ X, padicTorsionMat Ψ hcompat g_nc = X := ⟨_, rfl⟩
    obtain ⟨M₁_inv, hM₁_inv_def⟩ : ∃ X, padicTorsionMat Ψ hcompat γ₁⁻¹ = X := ⟨_, rfl⟩
    obtain ⟨S_nc_inv, hS_nc_inv_def⟩ : ∃ X, padicTorsionMat Ψ hcompat g_nc⁻¹ = X := ⟨_, rfl⟩
    have hM₁_mul_inv : M₁ * M₁_inv = 1 := by
      rw [← hM₁_def, ← hM₁_inv_def, ← padicTorsionMat_mul, mul_inv_cancel, padicTorsionMat_one]
    have hS_mul_inv : S_nc * S_nc_inv = 1 := by
      rw [← hS_nc_def, ← hS_nc_inv_def, ← padicTorsionMat_mul, mul_inv_cancel, padicTorsionMat_one]
    obtain ⟨C₀, hC₀_def⟩ :
        ∃ X : Matrix (Fin 2) (Fin 2) ℤ_[ℓ], (B * S_nc - S_nc * B) * M₁_inv * S_nc_inv = X :=
      ⟨_, rfl⟩
    have hM₀_eq : M₀ = 1 + (ℓ : ℤ_[ℓ]) ^ r • C₀ := by
      have hM₀_prod : M₀ = M₁ * S_nc * M₁_inv * S_nc_inv := by
        rw [← hM₀_def, ← hM₁_def, ← hS_nc_def, ← hM₁_inv_def, ← hS_nc_inv_def]
        dsimp [γ₀]
        rw [padicTorsionMat_mul, padicTorsionMat_mul, padicTorsionMat_mul]
      have h1_prod : (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) = S_nc * M₁ * M₁_inv * S_nc_inv := by
        calc (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ])
            = S_nc * (M₁ * M₁_inv) * S_nc_inv := by rw [hM₁_mul_inv, Matrix.mul_one, hS_mul_inv]
          _ = S_nc * M₁ * M₁_inv * S_nc_inv := by simp only [Matrix.mul_assoc]
      have hcomm_diff : M₁ * S_nc - S_nc * M₁ = (ℓ : ℤ_[ℓ]) ^ r • (B * S_nc - S_nc * B) := by
        rw [hM₁_eq, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_sub]
        abel
      calc M₀ = 1 + (M₀ - 1) := by abel
        _ = 1 + ((M₁ * S_nc - S_nc * M₁) * M₁_inv * S_nc_inv) := by
            rw [hM₀_prod]; nth_rw 2 [h1_prod]
            rw [Matrix.sub_mul, Matrix.sub_mul]
        _ = 1 + (ℓ : ℤ_[ℓ]) ^ r • C₀ := by
            rw [hcomm_diff, Matrix.smul_mul, Matrix.smul_mul, hC₀_def]
    obtain ⟨C₀_bar, hC₀_bar_def⟩ :
        ∃ X : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)), C₀.map (toZModEllLvl ℓ 0) = X := ⟨_, rfl⟩
    have hC₀_bar_ne0 : C₀_bar ≠ 0 := by
      intro hC0
      have hM₁_inv_bar : M₁_inv.map (toZModEllLvl ℓ 0) = 1 := by
        rw [← hM₁_inv_def, padicTorsionMat_map_toZModEllLvl Ψ hcompat γ₁⁻¹ 0, map_inv]
        have hu1 : galoisTorsionRep (Ψ 0) γ₁ = 1 := Units.ext hγ₁_mod0
        rw [hu1, inv_one, Units.val_one]
      have hS_bar : S_nc.map (toZModEllLvl ℓ 0) = (galoisTorsionRep (Ψ 0) g_nc).val := by
        rw [← hS_nc_def]; exact padicTorsionMat_map_toZModEllLvl Ψ hcompat g_nc 0
      have hS_inv_bar : S_nc_inv.map (toZModEllLvl ℓ 0) =
          ((galoisTorsionRep (Ψ 0) g_nc)⁻¹).val := by
        rw [← hS_nc_inv_def, padicTorsionMat_map_toZModEllLvl Ψ hcompat g_nc⁻¹ 0, map_inv]
      have hmap_mul : ∀ X Y : Matrix (Fin 2) (Fin 2) ℤ_[ℓ],
          (X * Y).map (toZModEllLvl ℓ 0) =
            X.map (toZModEllLvl ℓ 0) * Y.map (toZModEllLvl ℓ 0) := by
        intro X Y
        ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hmap_sub : ∀ X Y : Matrix (Fin 2) (Fin 2) ℤ_[ℓ],
          (X - Y).map (toZModEllLvl ℓ 0) =
            X.map (toZModEllLvl ℓ 0) - Y.map (toZModEllLvl ℓ 0) := by
        intro X Y
        ext i j; simp
      have hC_exp : C₀_bar =
          (B_bar * (galoisTorsionRep (Ψ 0) g_nc).val -
            (galoisTorsionRep (Ψ 0) g_nc).val * B_bar) *
          ((galoisTorsionRep (Ψ 0) g_nc)⁻¹).val := by
        rw [← hC₀_bar_def, ← hC₀_def, hmap_mul, hmap_mul, hmap_sub, hmap_mul, hmap_mul,
          hB_bar_def, hM₁_inv_bar, Matrix.mul_one, hS_bar, hS_inv_bar]
      rw [hC0] at hC_exp
      have hdiff0 : B_bar * (galoisTorsionRep (Ψ 0) g_nc).val -
          (galoisTorsionRep (Ψ 0) g_nc).val * B_bar = 0 := by
        calc B_bar * (galoisTorsionRep (Ψ 0) g_nc).val -
              (galoisTorsionRep (Ψ 0) g_nc).val * B_bar
            = (B_bar * (galoisTorsionRep (Ψ 0) g_nc).val -
                (galoisTorsionRep (Ψ 0) g_nc).val * B_bar) *
              (((galoisTorsionRep (Ψ 0) g_nc)⁻¹).val * (galoisTorsionRep (Ψ 0) g_nc).val) := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
          _ = 0 := by rw [← Matrix.mul_assoc, ← hC_exp, Matrix.zero_mul]
      exact hg_nc (sub_eq_zero.mp hdiff0)
    have hC₀_tr0 : C₀.trace = 0 := by
      have htr : M₀.trace = 2 + (ℓ : ℤ_[ℓ]) ^ r * C₀.trace := by
        rw [hM₀_eq, Matrix.trace_fin_two, Matrix.trace_fin_two]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
        ring
      rw [hM₀_tr2] at htr
      have h0 : (ℓ : ℤ_[ℓ]) ^ r * C₀.trace = 0 := by linear_combination -htr
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero r hℓ_ne0_zp)
    have hC₀_det0 : C₀.det = 0 := by
      have hdet : M₀.det =
          1 + (ℓ : ℤ_[ℓ]) ^ r * C₀.trace + (ℓ : ℤ_[ℓ]) ^ (2 * r) * C₀.det := by
        rw [hM₀_eq, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, pow_mul]
        ring
      have hM₀_det1 : M₀.det = 1 := by rwa [← hM₀_def]
      rw [hM₀_det1, hC₀_tr0, mul_zero, add_zero] at hdet
      have h0 : (ℓ : ℤ_[ℓ]) ^ (2 * r) * C₀.det = 0 := by linear_combination -hdet
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero (2 * r) hℓ_ne0_zp)
    have hex_E_tr : ∃ E : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)),
        (C₀_bar * E).trace ≠ 0 := by
      by_contra! hall0
      apply hC₀_bar_ne0
      have h00 : C₀_bar 0 0 = 0 := by
        have h := hall0 !![1, 0; 0, 0]
        simpa [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using h
      have h01 : C₀_bar 0 1 = 0 := by
        have h := hall0 !![0, 0; 1, 0]
        simpa [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using h
      have h10 : C₀_bar 1 0 = 0 := by
        have h := hall0 !![0, 1; 0, 0]
        simpa [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using h
      have h11 : C₀_bar 1 1 = 0 := by
        have h := hall0 !![0, 0; 0, 1]
        simpa [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] using h
      ext i j; fin_cases i <;> fin_cases j <;> assumption
    obtain ⟨E_tr, hE_tr⟩ := hex_E_tr
    have hex_h_tr : ∃ h : GQ, (C₀_bar * (galoisTorsionRep (Ψ 0) h).val).trace ≠ 0 := by
      by_contra! hall0
      obtain ⟨S, c, hE_sum⟩ := hspan E_tr
      apply hE_tr
      rw [hE_sum, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, hall0 σ, smul_zero]
    obtain ⟨h, hh_tr⟩ := hex_h_tr
    let σ_hyp : GQ := γ₀ * (h * γ₀ * h⁻¹)
    have hσ_GK : σ_hyp ∈ GK K_gauss :=
      (GK K_gauss).mul_mem hγ₀_GK (normal_GK_gauss.conj_mem γ₀ hγ₀_GK h)
    have hσ_eq_γ₀ : σ_hyp = γ₀ * (h * γ₀ * h⁻¹) := rfl
    have hσ_mod0 : (galoisTorsionRep (Ψ 0) σ_hyp).val = 1 := by
      have hγ₀_u1 : galoisTorsionRep (Ψ 0) γ₀ = 1 := Units.ext hγ₀_mod0
      rw [hσ_eq_γ₀, map_mul (galoisTorsionRep (Ψ 0)) γ₀,
        map_mul (galoisTorsionRep (Ψ 0)) (h * γ₀), map_mul (galoisTorsionRep (Ψ 0)) h,
        map_inv, hγ₀_u1, one_mul, mul_one, mul_inv_cancel]
      rfl
    have hσ_det1 : (padicTorsionMat Ψ hcompat σ_hyp).det = 1 := by
      rw [hσ_eq_γ₀, padicTorsionMat_mul Ψ hcompat γ₀,
        padicTorsionMat_mul Ψ hcompat (h * γ₀), padicTorsionMat_mul Ψ hcompat h,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hγ₀_det1, one_mul, mul_one]
      rw [← Matrix.det_mul, ← padicTorsionMat_mul, mul_inv_cancel, padicTorsionMat_one,
        Matrix.det_one]
    have hσ_tr_ne2 : (padicTorsionMat Ψ hcompat σ_hyp).trace ≠ 2 := by
      intro htr2
      obtain ⟨T, hT_def⟩ : ∃ X, padicTorsionMat Ψ hcompat h = X := ⟨_, rfl⟩
      have hT_det_unit : IsUnit T.det := by
        rw [← hT_def, (det_and_trace_padicTorsionMat Ψ Ψ hcompat hcompat h).1]
        exact (cycQ ℓ h).isUnit
      let u_T : ℤ_[ℓ]ˣ := hT_det_unit.unit
      have hu_T_val : (u_T : ℤ_[ℓ]) = T.det := IsUnit.unit_spec hT_det_unit
      have huT_mul : ((u_T⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * T.det = 1 := by
        rw [← hu_T_val]; exact Units.inv_mul u_T
      have hT_inv : padicTorsionMat Ψ hcompat h⁻¹ =
          ((u_T⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • mat2Adj T := by
        have hmul : T * padicTorsionMat Ψ hcompat h⁻¹ = 1 := by
          rw [← hT_def, ← padicTorsionMat_mul, mul_inv_cancel, padicTorsionMat_one]
        have hleft := mat2_smul_adj_mul T _ huT_mul
        calc padicTorsionMat Ψ hcompat h⁻¹
            = ((((u_T⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • mat2Adj T) * T) *
                padicTorsionMat Ψ hcompat h⁻¹ := by rw [hleft, Matrix.one_mul]
          _ = ((u_T⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • mat2Adj T := by
              rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
      obtain ⟨T_inv, hT_inv_def⟩ :
          ∃ X, ((u_T⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • mat2Adj T = X := ⟨_, rfl⟩
      rw [hT_inv_def] at hT_inv
      have hTTi : T * T_inv = 1 := hT_inv_def ▸ mat2_mul_smul_adj T _ huT_mul
      have hTiT : T_inv * T = 1 := hT_inv_def ▸ mat2_smul_adj_mul T _ huT_mul
      have hM_hyp : padicTorsionMat Ψ hcompat σ_hyp =
          1 + (ℓ : ℤ_[ℓ]) ^ r • (C₀ + T * C₀ * T_inv) +
          (ℓ : ℤ_[ℓ]) ^ (2 * r) • (C₀ * T * C₀ * T_inv) := by
        rw [hσ_eq_γ₀, padicTorsionMat_mul Ψ hcompat γ₀,
          padicTorsionMat_mul Ψ hcompat (h * γ₀), padicTorsionMat_mul Ψ hcompat h,
          hM₀_def, hT_def, hT_inv]
        have hconj_M₀ : T * M₀ * T_inv = 1 + (ℓ : ℤ_[ℓ]) ^ r • (T * C₀ * T_inv) := by
          rw [hM₀_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hTTi,
            Matrix.mul_smul, Matrix.smul_mul]
        rw [hconj_M₀, hM₀_eq, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
          smul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add,
          two_mul]
        simp only [Matrix.mul_assoc]
        abel
      have htr_conj0 : (T * C₀ * T_inv).trace = 0 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hTiT, Matrix.one_mul, hC₀_tr0]
      have htr_hyp : (padicTorsionMat Ψ hcompat σ_hyp).trace - 2 =
          (ℓ : ℤ_[ℓ]) ^ (2 * r) * (C₀ * T * C₀ * T_inv).trace := by
        rw [hM_hyp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
          Matrix.trace_add, hC₀_tr0, htr_conj0, add_zero, smul_zero, add_zero, smul_eq_mul]
        have h1_tr : (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]).trace = 2 := by
          rw [Matrix.trace_fin_two]; norm_num
        rw [h1_tr, add_sub_cancel_left]
      rw [htr2, sub_self] at htr_hyp
      have hmul_uT :
          (ℓ : ℤ_[ℓ]) ^ (2 * r) * (C₀ * T * C₀ * T_inv).trace * T.det = 0 := by
        rw [← htr_hyp, zero_mul]
      have hrhs_simp : (ℓ : ℤ_[ℓ]) ^ (2 * r) * (C₀ * T * C₀ * T_inv).trace * T.det =
          (ℓ : ℤ_[ℓ]) ^ (2 * r) * (-((C₀ * T).trace) ^ 2) := by
        rw [← hT_inv_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          mat2_nilpotent_conj_trace_identity C₀ T hC₀_tr0 hC₀_det0]
        calc (ℓ : ℤ_[ℓ]) ^ (2 * r) * (((u_T⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * -((C₀ * T).trace) ^ 2) * T.det
            = (ℓ : ℤ_[ℓ]) ^ (2 * r) * (-((C₀ * T).trace) ^ 2) *
                (((u_T⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * T.det) := by ring
          _ = (ℓ : ℤ_[ℓ]) ^ (2 * r) * (-((C₀ * T).trace) ^ 2) := by rw [huT_mul, mul_one]
      rw [hrhs_simp] at hmul_uT
      have hsq0 : ((C₀ * T).trace) ^ 2 = 0 :=
        neg_eq_zero.mp ((mul_eq_zero.mp hmul_uT).resolve_left (pow_ne_zero (2 * r) hℓ_ne0_zp))
      have htr0 : (C₀ * T).trace = 0 := sq_eq_zero_iff.mp hsq0
      have hmod0 := congrArg (toZModEllLvl ℓ 0) htr0
      rw [map_zero] at hmod0
      have hmod_lhs : toZModEllLvl ℓ 0 ((C₀ * T).trace) =
          (C₀_bar * (galoisTorsionRep (Ψ 0) h).val).trace := by
        have hT_bar : T.map (toZModEllLvl ℓ 0) = (galoisTorsionRep (Ψ 0) h).val := by
          rw [← hT_def]; exact padicTorsionMat_map_toZModEllLvl Ψ hcompat h 0
        rw [← hT_bar, ← hC₀_bar_def]
        simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmod_lhs] at hmod0
      exact hh_tr hmod0
    exact ⟨σ_hyp, hσ_GK, hσ_mod0, hσ_det1, hσ_tr_ne2,
      padicTorsionMat_trace_ne_neg_two_of_mod_one hℓ5 Ψ hcompat hσ_mod0⟩

private def affinePtX {F : Type*} [CommRing F] {W : WeierstrassCurve.Affine F} : W.Point → F
  | 0 => 0
  | Point.some x _ _ => x

private lemma affinePtX_neg {F : Type*} [CommRing F] {W : WeierstrassCurve.Affine F}
    (P : W.Point) : affinePtX (-P) = affinePtX P := by
  cases P with
  | zero => rfl
  | some x y h => rw [Point.neg_some]; rfl

private def mod0EllLvl (ℓ n : ℕ) [NeZero ℓ] (v : Fin 2 → ZMod (ellLvl ℓ n)) :
    Fin 2 → ZMod (ellLvl ℓ 0) :=
  fun i ↦ ZMod.castHom (ellLvl_dvd_zero ℓ n) (ZMod (ellLvl ℓ 0)) (v i)

private def primTorsFinset (ℓ n : ℕ) [NeZero ℓ] : Finset (Fin 2 → ZMod (ellLvl ℓ n)) :=
  haveI := Classical.decEq (Fin 2 → ZMod (ellLvl ℓ 0))
  Finset.univ.filter (fun v ↦ mod0EllLvl ℓ n v ≠ 0)

private lemma supersingular_formalDisk_and_prim_prod
    (A B : ℤ) [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓ5 : 5 ≤ ℓ)
    (ι : qbar →+* Qpbar ℓ) (hss : ¬ HasNonFormalEllTorsion A B ℓ ι)
    (Ψ : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hstep : ∀ (n : ℕ) (b : Fin 2),
      ℓ • (Ψ (n + 1) (Pi.single b 1)).1 = (Ψ n (Pi.single b 1)).1) :
    (∀ (n : ℕ) {P : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point},
      (ellLvl ℓ n) • P = 0 → P ≠ 0 →
      ∃ x y hns, P = Point.some x y hns ∧ 1 < ‖ι x‖) ∧
    (∀ n : ℕ,
      ∏ v ∈ primTorsFinset ℓ n, ‖ι (affinePtX (Ψ n v).1)‖ = (ℓ : ℝ) ^ 2) := by
  classical
  have hℓp : ℓ.Prime := Fact.out
  have hℓ2 : ℓ ≠ 2 := by omega
  have hℓ_odd : Odd ℓ := hℓp.odd_of_ne_two hℓ2
  have hℓ_even_false : ¬ Even ℓ := Nat.not_even_iff_odd.mpr hℓ_odd
  have hℓ_pos_real : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓp.pos
  let E_ℤ := shortWeierstrassCurve A B
  let E_ℚ := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let E_qb := Affine.baseChange E_ℚ.toAffine qbar
  let E_qbW := shortWeierstrassCurve (A : qbar) (B : qbar)
  obtain ⟨hdiv_root, hdiv_scalar⟩ := shortWeierstrass_divPoly_eval_qbar A B
  have hpt_eq_or_neg_of_x : ∀ {x₁ y₁ x₂ y₂ : qbar}
      (h₁ : E_qb.Nonsingular x₁ y₁) (h₂ : E_qb.Nonsingular x₂ y₂),
      x₁ = x₂ →
      (Point.some x₁ y₁ h₁ : E_qb.Point) = Point.some x₂ y₂ h₂ ∨
      (Point.some x₁ y₁ h₁ : E_qb.Point) = -Point.some x₂ y₂ h₂ := by
    intro x₁ y₁ x₂ y₂ h₁ h₂ hx
    subst hx
    by_cases hy : y₁ = E_qb.negY x₁ y₂
    · right; rw [Point.neg_some, Point.some.injEq]; exact ⟨rfl, hy⟩
    · left
      have hy_eq : y₁ = y₂ := E_qb.Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy
      subst hy_eq; rfl
  have hss_pt : ∀ {P : E_qb.Point}, ℓ • P = 0 → P ≠ 0 →
      ∃ x y hns, P = Point.some x y hns ∧ 1 < ‖ι x‖ := by
    intro P hPt hP0
    cases P with
    | zero => exact (hP0 rfl).elim
    | some x y hns =>
      refine ⟨x, y, hns, rfl, ?_⟩
      by_contra! hx_le1
      exact hss ⟨Point.some x y hns, hPt, Point.some_ne_zero _,
        fun x' y' h' heq ↦ by injection heq with hxx _; rwa [← hxx]⟩
  let T₀ : Finset (Fin 2 → ZMod (ellLvl ℓ 0)) := Finset.univ.erase 0
  have hT₀_card : T₀.card = ℓ ^ 2 - 1 := by
    dsimp [T₀]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi,
      Fin.prod_univ_two, ZMod.card ℓ]
    ring_nf
  let S₀ : Finset qbar := T₀.image (fun v ↦ affinePtX (Ψ 0 v).1)
  have h2_zmod0_ne0 : (2 : ZMod (ellLvl ℓ 0)) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
    have : ℓ ≤ 2 := Nat.le_of_dvd two_pos hdvd
    omega
  have hT₀_fiber : ∀ r ∈ S₀,
      ∃ vr ∈ T₀, T₀.filter (fun v ↦ affinePtX (Ψ 0 v).1 = r) = {vr, -vr} ∧ vr ≠ -vr := by
    intro r hr
    obtain ⟨vr, hvr_T₀, hvr_r⟩ := Finset.mem_image.mp hr
    have hvr0 : vr ≠ 0 := (Finset.mem_erase.mp hvr_T₀).1
    have hvr_ne_neg : vr ≠ -vr := by
      intro heq
      apply hvr0
      ext i
      have hi : vr i = -(vr i) := congrFun heq i
      have h2i : (2 : ZMod (ellLvl ℓ 0)) * vr i = 0 := by linear_combination hi
      exact (mul_eq_zero.mp h2i).resolve_left h2_zmod0_ne0
    refine ⟨vr, hvr_T₀, ?_, hvr_ne_neg⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv_T₀, hv_r⟩
      have hv0 : (Ψ 0 v).1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hv_T₀).1
        ((Ψ 0).injective (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero (Ψ 0))).symm)))
      have hvr_pt0 : (Ψ 0 vr).1 ≠ 0 := fun h0 ↦ hvr0
        ((Ψ 0).injective (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero (Ψ 0))).symm)))
      obtain ⟨xv, yv, hnsv, hPv, _⟩ := hss_pt (Ψ 0 v).2 hv0
      obtain ⟨xvr, yvr, hnsvr, hPvr, _⟩ := hss_pt (Ψ 0 vr).2 hvr_pt0
      rw [hPv] at hv_r
      rw [hPvr] at hvr_r
      dsimp [affinePtX] at hv_r hvr_r
      rcases hpt_eq_or_neg_of_x hnsv hnsvr (hv_r.trans hvr_r.symm) with hpeq | hpneg
      · left; exact (Ψ 0).injective (Subtype.ext (hPv.trans (hpeq.trans hPvr.symm)))
      · right
        apply (Ψ 0).injective
        apply Subtype.ext
        rw [map_neg, AddSubgroup.coe_neg, hPv, hpneg, hPvr]
    · rintro (rfl | rfl)
      · exact ⟨hvr_T₀, hvr_r⟩
      · refine ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hvr0, Finset.mem_univ _⟩, ?_⟩
        rw [map_neg, AddSubgroup.coe_neg, affinePtX_neg, hvr_r]
  have hS₀_card : S₀.card = (ℓ ^ 2 - 1) / 2 := by
    have hsum : T₀.card = ∑ r ∈ S₀, (T₀.filter (fun v ↦ affinePtX (Ψ 0 v).1 = r)).card :=
      Finset.card_eq_sum_card_fiberwise (fun v hv ↦ Finset.mem_image_of_mem _ hv)
    have hfib2 : ∀ r ∈ S₀, (T₀.filter (fun v ↦ affinePtX (Ψ 0 v).1 = r)).card = 2 := by
      intro r hr
      obtain ⟨vr, _, hset, hne⟩ := hT₀_fiber r hr
      rw [hset, Finset.card_pair hne]
    rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, hT₀_card] at hsum
    omega
  have hS₀_gt1 : ∀ r ∈ S₀, 1 < ‖ι r‖ := by
    intro r hr
    obtain ⟨v, hv_T₀, rfl⟩ := Finset.mem_image.mp hr
    have hv0 : (Ψ 0 v).1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hv_T₀).1
      ((Ψ 0).injective (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero (Ψ 0))).symm)))
    obtain ⟨x, y, hns, hPv, hx_gt1⟩ := hss_pt (Ψ 0 v).2 hv0
    rw [hPv]; exact hx_gt1
  have hS₀_roots : ∀ r ∈ S₀, ((E_ℤ.preΨ' ℓ).map (algebraMap ℤ qbar)).eval r = 0 := by
    intro r hr
    obtain ⟨v, hv_T₀, rfl⟩ := Finset.mem_image.mp hr
    have hv0 : (Ψ 0 v).1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hv_T₀).1
      ((Ψ 0).injective (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero (Ψ 0))).symm)))
    obtain ⟨x, y, hns, hPv, _⟩ := hss_pt (Ψ 0 v).2 hv0
    have hPt : ℓ • (Point.some x y hns : E_qb.Point) = 0 := by
      rw [← hPv]; exact (Ψ 0 v).2
    rw [hPv]; dsimp [affinePtX]
    exact hdiv_root hℓ_odd hns hPt
  have hE_qbW_map : E_ℤ.map (Int.castRingHom qbar) = E_qbW := by
    ext <;> simp [E_ℤ, E_qbW, shortWeierstrassCurve]
  have halg_eq_int : (algebraMap ℤ qbar) = Int.castRingHom qbar := rfl
  set P_pre : Polynomial qbar := (E_ℤ.preΨ' ℓ).map (algebraMap ℤ qbar)
  have hP_pre_eq : P_pre = E_qbW.preΨ' ℓ := by
    change (E_ℤ.preΨ' ℓ).map (Int.castRingHom qbar) = E_qbW.preΨ' ℓ
    rw [← WeierstrassCurve.map_preΨ', hE_qbW_map]
  have hℓ_qb_ne0 : (ℓ : qbar) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.ne_zero
  have hP_pre_ne0 : P_pre ≠ 0 := by
    rw [hP_pre_eq]; exact E_qbW.preΨ'_ne_zero hℓ_qb_ne0
  have hP_pre_deg : P_pre.natDegree ≤ S₀.card := by
    rw [hP_pre_eq, E_qbW.natDegree_preΨ' hℓ_qb_ne0, hS₀_card]
    simp [hℓ_even_false]
  have hP_pre_lead : P_pre.leadingCoeff = (ℓ : qbar) := by
    rw [hP_pre_eq, E_qbW.leadingCoeff_preΨ' hℓ_qb_ne0]
    simp [hℓ_even_false]
  have hP_pre_split : P_pre = Polynomial.C (ℓ : qbar) * ∏ r ∈ S₀, (Polynomial.X - Polynomial.C r) := by
    rw [← hP_pre_lead]
    exact poly_eq_C_leadingCoeff_mul_prod_of_roots S₀ hP_pre_ne0 hP_pre_deg hS₀_roots
  have hnorm_ell_qp : ‖(ℓ : Qpbar ℓ)‖ = (ℓ : ℝ)⁻¹ := by
    have hcast : (ℓ : Qpbar ℓ) = algebraMap ℚ_[ℓ] (Qpbar ℓ) (ℓ : ℚ_[ℓ]) := by simp
    rw [hcast, norm_algebraMap', Padic.norm_p (p := ℓ)]
  have hS₀_nonempty : S₀.Nonempty := by
    rw [← Finset.card_pos, hS₀_card]
    have : 25 ≤ ℓ ^ 2 := by nlinarith
    omega
  have hprod_S₀_gt1 : 1 < ∏ r ∈ S₀, ‖ι r‖ := by
    obtain ⟨r₀, hr₀⟩ := hS₀_nonempty
    rw [← Finset.mul_prod_erase S₀ _ hr₀]
    have hone_le_prod : ∀ (T : Finset qbar), (∀ r ∈ T, 1 ≤ ‖ι r‖) → 1 ≤ ∏ r ∈ T, ‖ι r‖ := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ihs =>
        intro hT
        rw [Finset.prod_insert ha]
        simpa using mul_le_of_le_of_le zero_le_one zero_le_one
          (hT a (Finset.mem_insert_self a s))
          (ihs fun r hr ↦ hT r (Finset.mem_insert_of_mem hr))
    have hrest : 1 ≤ ∏ r ∈ S₀.erase r₀, ‖ι r‖ :=
      hone_le_prod _ fun r hr ↦ (hS₀_gt1 r (Finset.mem_of_mem_erase hr)).le
    calc (1 : ℝ) < ‖ι r₀‖ := hS₀_gt1 r₀ hr₀
      _ = ‖ι r₀‖ * 1 := (mul_one _).symm
      _ ≤ ‖ι r₀‖ * ∏ r ∈ S₀.erase r₀, ‖ι r‖ :=
          mul_le_of_le_of_le (norm_nonneg _) zero_le_one le_rfl hrest
  have map_int_poly_eval0 : ∀ p : Polynomial ℤ,
      ι ((p.map (algebraMap ℤ qbar)).eval 0) = ((p.eval 0 : ℤ) : Qpbar ℓ) := by
    intro p
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
    simp
  let c₀_int : ℤ := (E_ℤ.preΨ' ℓ).eval 0
  have hc₀_eval : ι (P_pre.eval 0) = (c₀_int : Qpbar ℓ) := map_int_poly_eval0 (E_ℤ.preΨ' ℓ)
  have hc₀_prod : ‖(c₀_int : Qpbar ℓ)‖ = (ℓ : ℝ)⁻¹ * ∏ r ∈ S₀, ‖ι r‖ := by
    rw [← hc₀_eval, hP_pre_split, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      map_mul, map_natCast, map_prod, norm_mul, hnorm_ell_qp, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp
  have hc₀_not_dvd : ¬ (ℓ : ℤ) ∣ c₀_int := by
    rintro ⟨k_c, hk_c⟩
    have hle : ‖(c₀_int : Qpbar ℓ)‖ ≤ (ℓ : ℝ)⁻¹ := by
      rw [hk_c, Int.cast_mul, Int.cast_natCast, norm_mul, hnorm_ell_qp]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hℓ_pos_real.le)
        (IsUltrametricDist.norm_intCast_le_one _ k_c)
    have hgt : (ℓ : ℝ)⁻¹ < ‖(c₀_int : Qpbar ℓ)‖ := by
      rw [hc₀_prod]
      calc (ℓ : ℝ)⁻¹ = (ℓ : ℝ)⁻¹ * 1 := (mul_one _).symm
        _ < (ℓ : ℝ)⁻¹ * ∏ r ∈ S₀, ‖ι r‖ :=
            mul_lt_mul_of_pos_left hprod_S₀_gt1 (inv_pos.mpr hℓ_pos_real)
    linarith
  have hc₀_norm1 : ‖(c₀_int : Qpbar ℓ)‖ = 1 :=
    norm_intCast_qpbar_eq_one_of_not_dvd hc₀_not_dvd
  have hprod_S₀_eq_ell : ∏ r ∈ S₀, ‖ι r‖ = (ℓ : ℝ) := by
    have h1 := hc₀_norm1.symm.trans hc₀_prod
    have hmul := congrArg (fun u : ℝ ↦ (ℓ : ℝ) * u) h1
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hℓ_pos_real.ne', one_mul] at hmul
    exact hmul.symm
  have hpre_norm_eq1 : ∀ x : qbar, ‖ι x‖ ≤ 1 → ‖ι (P_pre.eval x)‖ = 1 := by
    intro x hx
    rw [hP_pre_split, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      map_mul, map_natCast, map_prod, norm_mul, hnorm_ell_qp, norm_prod]
    have hfac : ∀ r ∈ S₀, ‖ι (Polynomial.eval x (Polynomial.X - Polynomial.C r))‖ = ‖ι r‖ := by
      intro r hr
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_sub]
      have hlt : ‖ι x‖ < ‖-ι r‖ := by rw [norm_neg]; exact hx.trans_lt (hS₀_gt1 r hr)
      calc ‖ι x - ι r‖ = ‖(-ι r) + ι x‖ := by congr 1; ring
        _ = ‖-ι r‖ := ultra_add_eq_of_lt hlt
        _ = ‖ι r‖ := norm_neg _
    rw [Finset.prod_congr rfl hfac, hprod_S₀_eq_ell, inv_mul_cancel₀ hℓ_pos_real.ne']
  have hΨSq_norm_eq1 : ∀ x : qbar, ‖ι x‖ ≤ 1 →
      ‖ι (((E_ℤ.ΨSq ℓ).map (algebraMap ℤ qbar)).eval x)‖ = 1 := by
    intro x hx
    have hΨSq_odd : E_ℤ.ΨSq ℓ = E_ℤ.preΨ' ℓ ^ 2 := by
      rw [WeierstrassCurve.ΨSq_ofNat]; simp [hℓ_even_false]
    rw [hΨSq_odd, Polynomial.map_pow, Polynomial.eval_pow, map_pow, norm_pow,
      hpre_norm_eq1 x hx, one_pow]
  have hT_prim0 : primTorsFinset ℓ 0 = T₀ := by
    ext v
    simp only [primTorsFinset, T₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true]
    have hid : mod0EllLvl ℓ 0 v = v := by ext i; dsimp [mod0EllLvl]; simp
    rw [hid]
  let proj_succ : ∀ n : ℕ, (Fin 2 → ZMod (ellLvl ℓ (n + 1))) → (Fin 2 → ZMod (ellLvl ℓ n)) :=
    fun n w i ↦ ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n)) (w i)
  have hmod0_proj : ∀ (n : ℕ) (w : Fin 2 → ZMod (ellLvl ℓ (n + 1))),
      mod0EllLvl ℓ n (proj_succ n w) = mod0EllLvl ℓ (n + 1) w := by
    intro n w
    ext i
    change ZMod.castHom (ellLvl_dvd_zero ℓ n) (ZMod (ellLvl ℓ 0))
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n)) (w i)) =
      ZMod.castHom (ellLvl_dvd_zero ℓ (n + 1)) (ZMod (ellLvl ℓ 0)) (w i)
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  have hstep_vec : ∀ (n : ℕ) (w : Fin 2 → ZMod (ellLvl ℓ (n + 1))),
      ℓ • (Ψ (n + 1) w).1 = (Ψ n (proj_succ n w)).1 := by
    intro n w
    have hdecomp : ∀ (M : ℕ) [NeZero M] (u : Fin 2 → ZMod M),
        u = (u 0).val • Pi.single (M := fun _ : Fin 2 ↦ ZMod M) 0 (1 : ZMod M) +
            (u 1).val • Pi.single (M := fun _ : Fin 2 ↦ ZMod M) 1 (1 : ZMod M) := by
      intro M _ u
      ext j
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      fin_cases j <;> simp [nsmul_eq_mul]
    have hw_cast : ∀ b : Fin 2,
        ((w b).val : ZMod (ellLvl ℓ n)) = proj_succ n w b := by
      intro b
      change ((w b).val : ZMod (ellLvl ℓ n)) =
        ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n)) (w b)
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    conv_lhs => rw [hdecomp (ellLvl ℓ (n + 1)) w]
    rw [map_add, AddSubgroup.coe_add, map_nsmul, map_nsmul, AddSubgroup.coe_nsmul,
      AddSubgroup.coe_nsmul, nsmul_add, smul_comm ℓ (w 0).val, smul_comm ℓ (w 1).val,
      hstep n 0, hstep n 1]
    conv_rhs => rw [hdecomp (ellLvl ℓ n) (proj_succ n w)]
    rw [map_add, AddSubgroup.coe_add, map_nsmul, map_nsmul, AddSubgroup.coe_nsmul,
      AddSubgroup.coe_nsmul]
    have hnsmul_mod : ∀ (k : ℕ) (b : Fin 2),
        k • (Ψ n (Pi.single b (1 : ZMod (ellLvl ℓ n)))).1 =
          ((k : ZMod (ellLvl ℓ n)).val) • (Ψ n (Pi.single b (1 : ZMod (ellLvl ℓ n)))).1 := by
      intro k b
      rw [← AddSubgroup.coe_nsmul, ← map_nsmul, ← AddSubgroup.coe_nsmul, ← map_nsmul]
      congr 2
      ext j; simp [nsmul_eq_mul]
    rw [hnsmul_mod (w 0).val 0, hnsmul_mod (w 1).val 1, hw_cast 0, hw_cast 1]
  have hall_formal : ∀ (n : ℕ) {P : E_qb.Point},
      (ellLvl ℓ n) • P = 0 → P ≠ 0 →
      ∃ x y hns, P = Point.some x y hns ∧ 1 < ‖ι x‖ := by
    intro n
    induction n with
    | zero => exact fun hPt hP0 ↦ hss_pt hPt hP0
    | succ n ih =>
      intro P hPt hP0
      by_cases hℓP0 : ℓ • P = 0
      · exact hss_pt hℓP0 hP0
      · have hQ_tors : (ellLvl ℓ n) • (ℓ • P) = 0 := by
          rwa [← mul_nsmul', show ellLvl ℓ n * ℓ = ellLvl ℓ (n + 1) from rfl]
        obtain ⟨x_Q, y_Q, hns_Q, hQ_eq, hxQ_gt1⟩ := ih hQ_tors hℓP0
        cases P with
        | zero => exact (hP0 rfl).elim
        | some x y hns =>
          refine ⟨x, y, hns, rfl, ?_⟩
          by_contra! hx_le1
          have hrel := hdiv_scalar ℓ hns hns_Q hQ_eq
          have hnorm_rel := congrArg (fun u : qbar ↦ ‖ι u‖) hrel
          rw [map_mul, norm_mul, hΨSq_norm_eq1 x hx_le1, mul_one] at hnorm_rel
          have hΦ_le1 : ‖ι (((E_ℤ.Φ ℓ).map (algebraMap ℤ qbar)).eval x)‖ ≤ 1 := by
            rw [Polynomial.eval_map]
            induction (E_ℤ.Φ ℓ) using Polynomial.induction_on' with
            | add p q hp hq =>
              rw [Polynomial.eval₂_add, map_add]
              exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp hq)
            | monomial d a =>
              rw [Polynomial.eval₂_monomial, map_mul, map_pow, norm_mul, norm_pow]
              have ha : ‖ι (algebraMap ℤ qbar a)‖ ≤ 1 := by
                simp only [eq_intCast, map_intCast]
                exact IsUltrametricDist.norm_intCast_le_one _ a
              simpa using mul_le_of_le_of_le (norm_nonneg _) (by positivity) ha (pow_le_one₀ (norm_nonneg _) hx_le1)
          linarith
  refine ⟨hall_formal, ?_⟩
  intro n
  induction n with
  | zero =>
    rw [hT_prim0]
    have hfib_prod :=
      (Finset.prod_fiberwise_of_maps_to (s := T₀) (t := S₀)
        (g := fun v ↦ affinePtX (Ψ 0 v).1)
        (fun v hv ↦ Finset.mem_image_of_mem _ hv)
        (fun v ↦ ‖ι (affinePtX (Ψ 0 v).1)‖)).symm
    rw [hfib_prod]
    have hfib_eq : ∀ r ∈ S₀,
        ∏ v ∈ T₀.filter (fun v ↦ affinePtX (Ψ 0 v).1 = r), ‖ι (affinePtX (Ψ 0 v).1)‖ =
          ‖ι r‖ ^ 2 := by
      intro r hr
      obtain ⟨vr, _, hset, hne⟩ := hT₀_fiber r hr
      have hcongr : ∏ v ∈ T₀.filter (fun v ↦ affinePtX (Ψ 0 v).1 = r),
            ‖ι (affinePtX (Ψ 0 v).1)‖ =
          ∏ v ∈ T₀.filter (fun v ↦ affinePtX (Ψ 0 v).1 = r), ‖ι r‖ :=
        Finset.prod_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
      rw [hcongr, hset, Finset.prod_pair hne, sq]
    rw [Finset.prod_congr rfl hfib_eq, Finset.prod_pow, hprod_S₀_eq_ell]
  | succ n ih =>
    have hmaps : ∀ w ∈ primTorsFinset ℓ (n + 1), proj_succ n w ∈ primTorsFinset ℓ n := by
      intro w hw
      simp only [primTorsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rwa [hmod0_proj]
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    suffices hfib_n : ∀ v ∈ primTorsFinset ℓ n,
        ∏ w ∈ (primTorsFinset ℓ (n + 1)).filter (fun w ↦ proj_succ n w = v),
          ‖ι (affinePtX (Ψ (n + 1) w).1)‖ = ‖ι (affinePtX (Ψ n v).1)‖ by
      rw [Finset.prod_congr rfl hfib_n, ih]
    intro v hv
    have hv_mod0 : mod0EllLvl ℓ n v ≠ 0 := by
      simpa [primTorsFinset] using hv
    have hv_ne0 : v ≠ 0 := by
      intro h0; apply hv_mod0; ext i; simp [mod0EllLvl, h0]
    have hQv_ne0 : (Ψ n v).1 ≠ 0 := fun h0 ↦ hv_ne0
      ((Ψ n).injective (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero (Ψ n))).symm)))
    obtain ⟨x_Q, y_Q, hns_Q, hQv_eq, hxQ_gt1⟩ := hall_formal n (Ψ n v).2 hQv_ne0
    have h2Qv_ne0 : (2 : ℕ) • (Ψ n v).1 ≠ 0 := by
      intro h20
      have hm_odd : Odd (ellLvl ℓ n) := by rw [ellLvl_eq_pow]; exact hℓ_odd.pow
      obtain ⟨k_m, hk_m⟩ := hm_odd
      have h10 : (Ψ n v).1 = 0 := by
        calc (Ψ n v).1 = (1 : ℕ) • (Ψ n v).1 := (one_nsmul _).symm
          _ = (2 * k_m + 1) • (Ψ n v).1 - (k_m • ((2 : ℕ) • (Ψ n v).1)) := by
              rw [← mul_nsmul', mul_comm k_m 2, add_nsmul, one_nsmul, add_sub_cancel_left]
          _ = (ellLvl ℓ n) • (Ψ n v).1 - (k_m • 0) := by rw [← hk_m, h20]
          _ = 0 := by rw [(Ψ n v).2, nsmul_zero, sub_zero]
      exact hQv_ne0 h10
    let w₀ : Fin 2 → ZMod (ellLvl ℓ (n + 1)) := fun i ↦ ((v i).val : ZMod (ellLvl ℓ (n + 1)))
    have hw₀_proj : proj_succ n w₀ = v := by
      ext i
      change ZMod.cast (((v i).val : ZMod (ellLvl ℓ (n + 1)))) = v i
      rw [ZMod.cast_natCast (ellLvl_dvd_succ ℓ n), ZMod.natCast_zmod_val]
    let P₀ : E_qb.Point := (Ψ (n + 1) w₀).1
    have hℓP₀ : ℓ • P₀ = (Ψ n v).1 := by
      dsimp [P₀]; rw [hstep_vec n w₀, hw₀_proj]
    let Pt_of (t : Fin 2 → ZMod (ellLvl ℓ 0)) :
        torsionAddSubgroup E_qb (ellLvl ℓ (n + 1)) :=
      ⟨P₀ + (Ψ 0 t).1, by
        change (ellLvl ℓ n * ℓ) • (P₀ + (Ψ 0 t).1) = 0
        rw [mul_nsmul', nsmul_add, hℓP₀, (Ψ 0 t).2, add_zero, (Ψ n v).2]⟩
    let φ_fib (t : Fin 2 → ZMod (ellLvl ℓ 0)) : Fin 2 → ZMod (ellLvl ℓ (n + 1)) :=
      (Ψ (n + 1)).symm (Pt_of t)
    have hφ_Pt : ∀ t, (Ψ (n + 1) (φ_fib t)).1 = P₀ + (Ψ 0 t).1 := by
      intro t; dsimp [φ_fib]; rw [(Ψ (n + 1)).apply_symm_apply]
    have hφ_mem : ∀ t, φ_fib t ∈ (primTorsFinset ℓ (n + 1)).filter (fun w ↦ proj_succ n w = v) := by
      intro t
      have hpr : proj_succ n (φ_fib t) = v := by
        apply (Ψ n).injective
        apply Subtype.ext
        rw [← hstep_vec n (φ_fib t), hφ_Pt, nsmul_add, hℓP₀, (Ψ 0 t).2, add_zero]
      simp only [primTorsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [← hmod0_proj, hpr]; exact hv_mod0, hpr⟩
    have hbij_prod :
        ∏ w ∈ (primTorsFinset ℓ (n + 1)).filter (fun w ↦ proj_succ n w = v),
          ‖ι (affinePtX (Ψ (n + 1) w).1)‖ =
        ∏ t : Fin 2 → ZMod (ellLvl ℓ 0), ‖ι (affinePtX (P₀ + (Ψ 0 t).1))‖ := by
      refine (Finset.prod_bij (fun t _ ↦ φ_fib t) (fun t _ ↦ hφ_mem t) ?_ ?_ ?_).symm
      · intro t₁ _ t₂ _ heq
        have hpt := congrArg (fun w ↦ (Ψ (n + 1) w).1) heq
        rw [hφ_Pt, hφ_Pt] at hpt
        exact (Ψ 0).injective (Subtype.ext (add_left_cancel hpt))
      · intro w hw
        have hpr : proj_succ n w = v := (Finset.mem_filter.mp hw).2
        have hdiff_tors : ℓ • ((Ψ (n + 1) w).1 - P₀) = 0 := by
          rw [nsmul_sub, hstep_vec n w, hpr, hℓP₀, sub_self]
        let t : Fin 2 → ZMod (ellLvl ℓ 0) :=
          (Ψ 0).symm ⟨(Ψ (n + 1) w).1 - P₀, hdiff_tors⟩
        refine ⟨t, Finset.mem_univ _, ?_⟩
        apply (Ψ (n + 1)).injective
        apply Subtype.ext
        rw [hφ_Pt]
        have ht_eq : (Ψ 0 t).1 = (Ψ (n + 1) w).1 - P₀ := by
          dsimp [t]; rw [(Ψ 0).apply_symm_apply]
        rw [ht_eq, add_sub_cancel]
      · intro t _
        rw [hφ_Pt]
    have hQv_ptX : affinePtX (Ψ n v).1 = x_Q := by rw [hQv_eq]; rfl
    rw [hbij_prod, hQv_ptX]
    have hPt_coords : ∀ t : Fin 2 → ZMod (ellLvl ℓ 0),
        ∃ xt yt hnst, P₀ + (Ψ 0 t).1 = Point.some xt yt hnst ∧
          x_Q * ((E_ℤ.ΨSq ℓ).map (algebraMap ℤ qbar)).eval xt =
            ((E_ℤ.Φ ℓ).map (algebraMap ℤ qbar)).eval xt := by
      intro t
      have hℓ_Pt : ℓ • (P₀ + (Ψ 0 t).1) = Point.some x_Q y_Q hns_Q := by
        rw [nsmul_add, hℓP₀, (Ψ 0 t).2, add_zero, hQv_eq]
      have hPt_ne0 : P₀ + (Ψ 0 t).1 ≠ 0 := by
        intro h0
        rw [h0, nsmul_zero] at hℓ_Pt
        exact Point.some_ne_zero _ hℓ_Pt.symm
      obtain ⟨xt, yt, hnst, hPt_eq, _⟩ := hall_formal (n + 1) (Pt_of t).2 hPt_ne0
      have hPt_eq' : P₀ + (Ψ 0 t).1 = Point.some xt yt hnst := hPt_eq
      rw [hPt_eq'] at hℓ_Pt
      exact ⟨xt, yt, hnst, hPt_eq', hdiv_scalar ℓ hnst hns_Q hℓ_Pt⟩
    have hx_inj : Function.Injective
        (fun t : Fin 2 → ZMod (ellLvl ℓ 0) ↦ affinePtX (P₀ + (Ψ 0 t).1)) := by
      intro t₁ t₂ hxeq
      change affinePtX (P₀ + (Ψ 0 t₁).1) = affinePtX (P₀ + (Ψ 0 t₂).1) at hxeq
      obtain ⟨x₁, y₁, h₁, hP₁, _⟩ := hPt_coords t₁
      obtain ⟨x₂, y₂, h₂, hP₂, _⟩ := hPt_coords t₂
      rw [hP₁, hP₂] at hxeq
      dsimp [affinePtX] at hxeq
      rcases hpt_eq_or_neg_of_x h₁ h₂ hxeq with hpeq | hpneg
      · have heq_pt : P₀ + (Ψ 0 t₁).1 = P₀ + (Ψ 0 t₂).1 :=
          hP₁.trans (hpeq.trans hP₂.symm)
        exact (Ψ 0).injective (Subtype.ext (add_left_cancel heq_pt))
      · exfalso
        have hsum0 : (P₀ + (Ψ 0 t₁).1) + (P₀ + (Ψ 0 t₂).1) = 0 := by
          rw [hP₁, hP₂, hpneg, neg_add_cancel]
        have h2Q0 : (2 : ℕ) • (Ψ n v).1 = 0 := by
          calc (2 : ℕ) • (Ψ n v).1 = (Ψ n v).1 + (Ψ n v).1 := two_nsmul _
            _ = ℓ • (P₀ + (Ψ 0 t₁).1) + ℓ • (P₀ + (Ψ 0 t₂).1) := by
                rw [nsmul_add, nsmul_add, hℓP₀, (Ψ 0 t₁).2, (Ψ 0 t₂).2, add_zero]
            _ = ℓ • ((P₀ + (Ψ 0 t₁).1) + (P₀ + (Ψ 0 t₂).1)) := (nsmul_add _ _ _).symm
            _ = 0 := by rw [hsum0, nsmul_zero]
        exact h2Qv_ne0 h2Q0
    let S_Q : Finset qbar :=
      Finset.univ.image (fun t : Fin 2 → ZMod (ellLvl ℓ 0) ↦ affinePtX (P₀ + (Ψ 0 t).1))
    have hSQ_card : S_Q.card = ℓ ^ 2 := by
      dsimp [S_Q]
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_pi,
        Fin.prod_univ_two, ZMod.card ℓ]
      ring_nf
    let Φ_qb : Polynomial qbar := (E_ℤ.Φ ℓ).map (algebraMap ℤ qbar)
    let ΨSq_qb : Polynomial qbar := (E_ℤ.ΨSq ℓ).map (algebraMap ℤ qbar)
    let G_Q : Polynomial qbar := Φ_qb - Polynomial.C x_Q * ΨSq_qb
    have hΦ_qb_eq : Φ_qb = E_qbW.Φ ℓ := by
      change (E_ℤ.Φ ℓ).map (Int.castRingHom qbar) = E_qbW.Φ ℓ
      rw [← WeierstrassCurve.map_Φ, hE_qbW_map]
    have hΨSq_qb_eq : ΨSq_qb = E_qbW.ΨSq ℓ := by
      change (E_ℤ.ΨSq ℓ).map (Int.castRingHom qbar) = E_qbW.ΨSq ℓ
      rw [← WeierstrassCurve.map_ΨSq, hE_qbW_map]
    have hΦ_monic : Φ_qb.Monic := by
      rw [hΦ_qb_eq]; exact E_qbW.leadingCoeff_Φ (ℓ : ℤ)
    have hΦ_deg : Φ_qb.natDegree = ℓ ^ 2 := by
      rw [hΦ_qb_eq]; simp
    have hsub_deg_lt : (Polynomial.C x_Q * ΨSq_qb).natDegree < Φ_qb.natDegree := by
      rw [hΦ_deg, hΨSq_qb_eq]
      refine (Polynomial.natDegree_mul_le).trans_lt ?_
      rw [Polynomial.natDegree_C, zero_add]
      have hle := E_qbW.natDegree_ΨSq_le (ℓ : ℤ)
      have hpos : 1 ≤ ℓ ^ 2 := by nlinarith
      simp only [Int.natAbs_natCast] at hle
      omega
    have hGQ_monic : G_Q.Monic :=
      hΦ_monic.sub_of_left (Polynomial.degree_lt_degree hsub_deg_lt)
    have hGQ_deg : G_Q.natDegree = ℓ ^ 2 := by
      dsimp only [G_Q]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hsub_deg_lt, hΦ_deg]
    have hSQ_roots : ∀ r ∈ S_Q, G_Q.eval r = 0 := by
      intro r hr
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨xt, yt, hnst, hPt_eq, hrel⟩ := hPt_coords t
      have hrel' : x_Q * ΨSq_qb.eval xt = Φ_qb.eval xt := hrel
      rw [hPt_eq]; dsimp only [affinePtX, G_Q]
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hrel', sub_self]
    have hGQ_split : G_Q = ∏ r ∈ S_Q, (Polynomial.X - Polynomial.C r) := by
      have h := poly_eq_C_leadingCoeff_mul_prod_of_roots S_Q hGQ_monic.ne_zero
        (by rw [hGQ_deg, hSQ_card]) hSQ_roots
      rwa [hGQ_monic.leadingCoeff, Polynomial.C_1, one_mul] at h
    have hGQ_eval0_norm : ‖ι (G_Q.eval 0)‖ = ‖ι x_Q‖ := by
      dsimp only [G_Q]
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, map_sub, map_mul]
      have ha₀_le1 : ‖ι (Φ_qb.eval 0)‖ ≤ 1 := by
        have heq : ι (Φ_qb.eval 0) = (((E_ℤ.Φ ℓ).eval 0 : ℤ) : Qpbar ℓ) :=
          map_int_poly_eval0 (E_ℤ.Φ ℓ)
        rw [heq]; exact IsUltrametricDist.norm_intCast_le_one _ _
      have hb₀_norm : ‖ι x_Q * ι (ΨSq_qb.eval 0)‖ = ‖ι x_Q‖ := by
        rw [norm_mul, show ‖ι (ΨSq_qb.eval 0)‖ = 1 from hΨSq_norm_eq1 0 (by simp), mul_one]
      have hlt : ‖ι (Φ_qb.eval 0)‖ < ‖-(ι x_Q * ι (ΨSq_qb.eval 0))‖ := by
        rw [norm_neg, hb₀_norm]; exact ha₀_le1.trans_lt hxQ_gt1
      calc ‖ι (Φ_qb.eval 0) - ι x_Q * ι (ΨSq_qb.eval 0)‖
          = ‖-(ι x_Q * ι (ΨSq_qb.eval 0)) + ι (Φ_qb.eval 0)‖ := by congr 1; ring
        _ = ‖-(ι x_Q * ι (ΨSq_qb.eval 0))‖ := ultra_add_eq_of_lt hlt
        _ = ‖ι x_Q‖ := by rw [norm_neg, hb₀_norm]
    have hprod_SQ : ∏ r ∈ S_Q, ‖ι r‖ = ‖ι (G_Q.eval 0)‖ := by
      rw [hGQ_split, Polynomial.eval_prod, map_prod, norm_prod]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp
    have himg_prod : ∏ r ∈ S_Q, ‖ι r‖ =
        ∏ t : Fin 2 → ZMod (ellLvl ℓ 0), ‖ι (affinePtX (P₀ + (Ψ 0 t).1))‖ :=
      Finset.prod_image (f := fun r ↦ ‖ι r‖) (fun a _ b _ h ↦ hx_inj h)
    exact himg_prod.symm.trans (hprod_SQ.trans hGQ_eval0_norm)

private lemma supersingular_inertia_transitive
    (A B : ℤ) [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓ5 : 5 ≤ ℓ)
    (ι : qbar →+* Qpbar ℓ) (hss : ¬ HasNonFormalEllTorsion A B ℓ ι)
    (Ψ : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hstep : ∀ (n : ℕ) (b : Fin 2),
      ℓ • (Ψ (n + 1) (Pi.single b 1)).1 = (Ψ n (Pi.single b 1)).1)
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ n) σ).val)
    (n : ℕ) (v₀ w₀ : Fin 2 → ZMod (ellLvl ℓ n))
    (hv₀ : v₀ ∈ primTorsFinset ℓ n) (hw₀ : w₀ ∈ primTorsFinset ℓ n) :
    ∃ g ∈ inertia ℓ, (galoisTorsionRep (Ψ n) (resQ ι g)).val.mulVec v₀ = w₀ := by
  classical
  have hℓp : ℓ.Prime := Fact.out
  have hℓ_pos_real : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓp.pos
  obtain ⟨hall_formal, hprod_prim_x⟩ :=
    supersingular_formalDisk_and_prim_prod A B ℓ hℓ5 ι hss Ψ hstep
  let E_ℚ := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let E_qb := Affine.baseChange E_ℚ.toAffine qbar
  let E_qbW := shortWeierstrassCurve (A : qbar) (B : qbar)
  have heq_E : E_qb = E_qbW.toAffine := by
    ext <;> simp [E_qb, E_ℚ, E_qbW, shortWeierstrassCurve]
  let E_p : WeierstrassCurve (Qpbar ℓ) := E_qbW.map ι
  have hEp_int : IsIntegralWeierstrass E_p := by
    refine ⟨by change ‖ι 0‖ ≤ 1; simp, by change ‖ι 0‖ ≤ 1; simp, by change ‖ι 0‖ ≤ 1; simp,
      by change ‖ι (A : qbar)‖ ≤ 1; rw [map_intCast]; exact IsUltrametricDist.norm_intCast_le_one _ A,
      by change ‖ι (B : qbar)‖ ≤ 1; rw [map_intCast]; exact IsUltrametricDist.norm_intCast_le_one _ B⟩
  let ι_E : E_qb.Point →+ E_p.toAffine.Point :=
    (ringHomPointMap E_qbW ι).comp (affineCurveEqPointEquiv heq_E).toAddMonoidHom
  have hι_E_some : ∀ (x y : qbar) (hns : E_qb.Nonsingular x y),
      ι_E (Point.some x y hns) =
        Point.some (ι x) (ι y)
          ((E_qbW.toAffine.map_nonsingular ι.injective x y).mpr (heq_E ▸ hns)) :=
    fun _ _ _ ↦ rfl
  obtain ⟨tFn, htFn_def⟩ : ∃ F : (Fin 2 → ZMod (ellLvl ℓ n)) → Qpbar ℓ,
      (fun v ↦ formalParam E_p (ι_E (Ψ n v).1)) = F := ⟨_, rfl⟩
  have htFn_eq : ∀ v, tFn v = formalParam E_p (ι_E (Ψ n v).1) :=
    fun v ↦ (congrFun htFn_def v).symm
  have hv_pt_ne0 : ∀ v ∈ primTorsFinset ℓ n, (Ψ n v).1 ≠ 0 := by
    intro v hv h0
    have hv_mod0 : mod0EllLvl ℓ n v ≠ 0 := by simpa [primTorsFinset] using hv
    have hv0 : v = 0 := (Ψ n).injective
      (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero (Ψ n))).symm))
    apply hv_mod0; ext i; simp [mod0EllLvl, hv0]
  have ht_props : ∀ v ∈ primTorsFinset ℓ n,
      0 < ‖tFn v‖ ∧ ‖tFn v‖ < 1 ∧ ‖tFn v‖ ^ 2 = (‖ι (affinePtX (Ψ n v).1)‖)⁻¹ := by
    intro v hv
    rw [htFn_eq v]
    obtain ⟨x, y, hns, hPv, hx_gt1⟩ := hall_formal n (Ψ n v).2 (hv_pt_ne0 v hv)
    rw [hPv, hι_E_some]
    dsimp [affinePtX, formalParam]
    have hns_p := (E_qbW.toAffine.map_nonsingular ι.injective x y).mpr (heq_E ▸ hns)
    obtain ⟨_, _, ht0, _, ht_lt1, _, _, _, _⟩ := formalDisk_t_w_props hEp_int hns_p.1 hx_gt1
    obtain ⟨_, hy_norm2⟩ := (integral_or_pole_of_equation hEp_int hns_p.1).2 hx_gt1
    have hx_pos : 0 < ‖ι x‖ := zero_lt_one.trans hx_gt1
    refine ⟨norm_pos_iff.mpr ht0, ht_lt1, ?_⟩
    rw [norm_div, norm_neg, div_pow, hy_norm2]
    field_simp [hx_pos.ne']
  have hprod_t : ∏ v ∈ primTorsFinset ℓ n, ‖tFn v‖ = (ℓ : ℝ)⁻¹ := by
    have hsq : (∏ v ∈ primTorsFinset ℓ n, ‖tFn v‖) ^ 2 = ((ℓ : ℝ)⁻¹) ^ 2 := by
      rw [← Finset.prod_pow,
        Finset.prod_congr rfl (fun v hv ↦ (ht_props v hv).2.2),
        Finset.prod_inv_distrib, hprod_prim_x n, inv_pow]
    exact (sq_eq_sq₀
      (Finset.prod_nonneg fun v hv ↦ (ht_props v hv).1.le)
      (inv_nonneg.mpr hℓ_pos_real.le)).mp hsq
  let actG (g : GQp ℓ) (w : Fin 2 → ZMod (ellLvl ℓ n)) : Fin 2 → ZMod (ellLvl ℓ n) :=
    (galoisTorsionRep (Ψ n) (resQ ι g)).val.mulVec w
  have hactG_one : ∀ w, actG 1 w = w := by
    intro w; dsimp [actG]
    rw [show resQ ι 1 = 1 from map_one (resQ ι), map_one, Units.val_one, Matrix.one_mulVec]
  have hactG_mul : ∀ g₁ g₂ w, actG (g₁ * g₂) w = actG g₁ (actG g₂ w) := by
    intro g₁ g₂ w; dsimp [actG]
    rw [map_mul, map_mul, Units.val_mul, Matrix.mulVec_mulVec]
  let Orb : Finset (Fin 2 → ZMod (ellLvl ℓ n)) :=
    Finset.univ.filter (fun w ↦ ∃ g ∈ inertia ℓ, actG g v₀ = w)
  have hv₀_Orb : v₀ ∈ Orb := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, 1, (inertia ℓ).one_mem, hactG_one v₀⟩
  have hcompat_0 : ∀ (m : ℕ) (σ : GQ),
      (galoisTorsionRep (Ψ m) σ).val.map
        (ZMod.castHom (ellLvl_dvd_zero ℓ m) (ZMod (ellLvl ℓ 0))) =
      (galoisTorsionRep (Ψ 0) σ).val := by
    intro m
    induction m with
    | zero => intro σ; ext i j; simp
    | succ m ihm =>
      intro σ
      rw [← ihm σ, ← hcompat σ m]
      ext i j
      simp only [Matrix.map_apply, ← RingHom.comp_apply, ZMod.castHom_comp]
  have hmod0_compat : ∀ (σ : GQ) (u : Fin 2 → ZMod (ellLvl ℓ n)),
      mod0EllLvl ℓ n ((galoisTorsionRep (Ψ n) σ).val.mulVec u) =
        (galoisTorsionRep (Ψ 0) σ).val.mulVec (mod0EllLvl ℓ n u) := by
    intro σ u
    rw [← hcompat_0 n σ]
    ext i
    simp only [mod0EllLvl, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      map_add, map_mul]
  have hOrb_sub : Orb ⊆ primTorsFinset ℓ n := by
    intro w hw
    obtain ⟨_, g, _, rfl⟩ := Finset.mem_filter.mp hw
    simp only [primTorsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [actG]
    rw [hmod0_compat]
    intro h0
    have hv₀_mod0 : mod0EllLvl ℓ n v₀ ≠ 0 := by simpa [primTorsFinset] using hv₀
    apply hv₀_mod0
    have hinv := congrArg ((galoisTorsionRep (Ψ 0) (resQ ι g⁻¹)).val.mulVec) h0
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul,
      ← map_mul, inv_mul_cancel, map_one, map_one, Units.val_one, Matrix.one_mulVec] at hinv
    exact hinv
  have hg_t_eq : ∀ (g : GQp ℓ) (w : Fin 2 → ZMod (ellLvl ℓ n)), w ∈ primTorsFinset ℓ n →
      g (tFn w) = tFn (actG g w) := by
    intro g w hw
    rw [htFn_eq w, htFn_eq (actG g w)]
    obtain ⟨x, y, hns, hPw, _⟩ := hall_formal n (Ψ n w).2 (hv_pt_ne0 w hw)
    have hact : (Ψ n (actG g w)).1 = Point.map (resQ ι g).toAlgHom (Ψ n w).1 :=
      ((galoisTorsionRep_mulVec_iff (Ψ n) (resQ ι g) w _).mp rfl).symm
    rw [hact, hPw, Point.map_some, hι_E_some, hι_E_some]
    dsimp [formalParam]
    rw [map_div₀, map_neg, ← resQ_apply, ← resQ_apply]
  let z_Orb : Qpbar ℓ := ∏ w ∈ Orb, tFn w
  have hz_unram : z_Orb ∈ unram ℓ := by
    refine (mem_unram ℓ).mpr fun g hg ↦ ?_
    dsimp only [z_Orb]
    rw [map_prod, Finset.prod_congr rfl (fun w hw ↦ hg_t_eq g w (hOrb_sub hw))]
    refine Finset.prod_bij (fun w _ ↦ actG g w) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro w hw
      obtain ⟨_, h, hh_in, rfl⟩ := Finset.mem_filter.mp hw
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, g * h, (inertia ℓ).mul_mem hg hh_in, hactG_mul g h v₀⟩
    · intro w₁ _ w₂ _ heq
      have hinv := congrArg (actG g⁻¹) heq
      rwa [← hactG_mul, ← hactG_mul, inv_mul_cancel, hactG_one, hactG_one] at hinv
    · intro u hu
      obtain ⟨_, h, hh_in, rfl⟩ := Finset.mem_filter.mp hu
      refine ⟨actG (g⁻¹ * h) v₀, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, g⁻¹ * h,
          (inertia ℓ).mul_mem ((inertia ℓ).inv_mem hg) hh_in, rfl⟩
      · rw [← hactG_mul, mul_inv_cancel_left]
  have hz_pos : 0 < ‖z_Orb‖ := by
    dsimp only [z_Orb]; rw [norm_prod]
    exact Finset.prod_pos fun w hw ↦ (ht_props w (hOrb_sub hw)).1
  have hprod_le_one : ∀ (S : Finset (Fin 2 → ZMod (ellLvl ℓ n))),
      (∀ v ∈ S, 0 ≤ ‖tFn v‖ ∧ ‖tFn v‖ ≤ 1) → ∏ v ∈ S, ‖tFn v‖ ≤ 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ihs =>
      intro hS
      rw [Finset.prod_insert ha]
      have ha_prop := hS a (Finset.mem_insert_self a s)
      have hs_le := ihs (fun v hv ↦ hS v (Finset.mem_insert_of_mem hv))
      simpa using mul_le_of_le_of_le ha_prop.1 (Finset.prod_nonneg fun v hv ↦ (hS v (Finset.mem_insert_of_mem hv)).1) ha_prop.2 hs_le
  have hz_lt1 : ‖z_Orb‖ < 1 := by
    dsimp only [z_Orb]; rw [norm_prod, ← Finset.mul_prod_erase Orb _ hv₀_Orb]
    have hrest : ∏ w ∈ Orb.erase v₀, ‖tFn w‖ ≤ 1 :=
      hprod_le_one _ fun w hw ↦
        ⟨(ht_props w (hOrb_sub (Finset.mem_of_mem_erase hw))).1.le,
         (ht_props w (hOrb_sub (Finset.mem_of_mem_erase hw))).2.1.le⟩
    calc ‖tFn v₀‖ * ∏ w ∈ Orb.erase v₀, ‖tFn w‖
        ≤ ‖tFn v₀‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact (ht_props v₀ hv₀).2.1
  have hz_le_inv : ‖z_Orb‖ ≤ (ℓ : ℝ)⁻¹ := by
    simpa using norm_le_zpow_of_mem_unram hz_unram (-1) (by simpa using hz_lt1)
  by_contra hnot_mem
  have hw₀_not : w₀ ∉ Orb := fun hmem ↦ hnot_mem (Finset.mem_filter.mp hmem).2
  have hsplit : ∏ v ∈ primTorsFinset ℓ n, ‖tFn v‖ =
      ‖z_Orb‖ * ∏ v ∈ primTorsFinset ℓ n \ Orb, ‖tFn v‖ := by
    dsimp only [z_Orb]; rw [norm_prod, ← Finset.prod_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hOrb_sub]
  have hw₀_sdiff : w₀ ∈ primTorsFinset ℓ n \ Orb := Finset.mem_sdiff.mpr ⟨hw₀, hw₀_not⟩
  have hsdiff_lt1 : ∏ v ∈ primTorsFinset ℓ n \ Orb, ‖tFn v‖ < 1 := by
    rw [← Finset.mul_prod_erase (primTorsFinset ℓ n \ Orb) _ hw₀_sdiff]
    have hrest : ∏ v ∈ (primTorsFinset ℓ n \ Orb).erase w₀, ‖tFn v‖ ≤ 1 :=
      hprod_le_one _ fun v hv ↦
        ⟨(ht_props v (Finset.sdiff_subset (Finset.mem_of_mem_erase hv))).1.le,
         (ht_props v (Finset.sdiff_subset (Finset.mem_of_mem_erase hv))).2.1.le⟩
    calc ‖tFn w₀‖ * ∏ v ∈ (primTorsFinset ℓ n \ Orb).erase w₀, ‖tFn v‖
        ≤ ‖tFn w₀‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact (ht_props w₀ hw₀).2.1
  have hlt_self : (ℓ : ℝ)⁻¹ < (ℓ : ℝ)⁻¹ := by
    calc (ℓ : ℝ)⁻¹ = ‖z_Orb‖ * ∏ v ∈ primTorsFinset ℓ n \ Orb, ‖tFn v‖ :=
          hprod_t.symm.trans hsplit
      _ < ‖z_Orb‖ * 1 := mul_lt_mul_of_pos_left hsdiff_lt1 hz_pos
      _ = ‖z_Orb‖ := mul_one _
      _ ≤ (ℓ : ℝ)⁻¹ := hz_le_inv
  exact lt_irrefl _ hlt_self

/-- **Supersingular `ℓ`-Adic Local Inertia Transitivity, Full Mod-`ℓ` Matrix Span, `-I₂ ∈ GK K_gauss`,
and Hyperbolic Pro-`ℓ` Monodromy**:
At any good supersingular prime `ℓ ≥ 5` (`¬ (ℓ : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2`,
`¬ HasNonFormalEllTorsion A B ℓ ι`), for **every** compatible `ℓ^{n+1}`-torsion basis tower
`(Ψ, hstep, hcompat)`:
1. `Span_{𝔽_ℓ}(ρ_{E, ℓ}(GQ)) = Mat₂(𝔽_ℓ)`;
2. `-I₂ ∈ ρ_{E, ℓ}(GK K_gauss)`; and
3. there exists an infinite-order hyperbolic pro-`ℓ` element `σ_hyp ∈ GK K_gauss`
   (`ρ_{E, ℓ}(σ_hyp) = I₂`, `det = 1`, `trace ∉ {2, -2}`). -/
theorem supersingular_inertia_and_matrix_span
    (A B : ℤ) [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓ5 : 5 ≤ ℓ)
    (_hgood : ¬ (ℓ : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2)
    (ι : qbar →+* Qpbar ℓ) (hss : ¬ HasNonFormalEllTorsion A B ℓ ι)
    (Ψ : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hstep : ∀ (n : ℕ) (b : Fin 2),
      ℓ • (Ψ (n + 1) (Pi.single b 1)).1 = (Ψ n (Pi.single b 1)).1)
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ n) σ).val) :
    (∀ M : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)),
      ∃ (S : Finset GQ) (c : GQ → ZMod (ellLvl ℓ 0)),
        M = ∑ σ ∈ S, c σ • (galoisTorsionRep (Ψ 0) σ).val) ∧
    (∃ σ_neg ∈ GK K_gauss, (galoisTorsionRep (Ψ 0) σ_neg).val = -1) ∧
    (∃ σ_hyp ∈ GK K_gauss,
      (galoisTorsionRep (Ψ 0) σ_hyp).val = 1 ∧
      (padicTorsionMat Ψ hcompat σ_hyp).det = 1 ∧
      (padicTorsionMat Ψ hcompat σ_hyp).trace ≠ 2 ∧
      (padicTorsionMat Ψ hcompat σ_hyp).trace ≠ -2) := by
  classical
  have hℓp : ℓ.Prime := Fact.out
  have hℓ2 : ℓ ≠ 2 := by omega
  have hdet_all := (exists_compatible_torsion_tower_and_det_ellLvl A B ℓ).2
  let H₀ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod (ellLvl ℓ 0))) :=
    ((galoisTorsionRep (Ψ 0)).comp (GK K_gauss).subtype).range
  have hH₀_trans : ∀ v w : Fin 2 → ZMod (ellLvl ℓ 0), v ≠ 0 → w ≠ 0 →
      ∃ h ∈ H₀, h.val.mulVec v = w := by
    intro v w hv hw
    have hid : ∀ u : Fin 2 → ZMod (ellLvl ℓ 0), mod0EllLvl ℓ 0 u = u := by
      intro u; ext i; dsimp [mod0EllLvl]; simp
    have hv_T : v ∈ primTorsFinset ℓ 0 := by
      simp [primTorsFinset, hid, hv]
    have hw_T : w ∈ primTorsFinset ℓ 0 := by
      simp [primTorsFinset, hid, hw]
    obtain ⟨g, hg_in, hmv⟩ :=
      supersingular_inertia_transitive A B ℓ hℓ5 ι hss Ψ hstep hcompat 0 v w hv_T hw_T
    refine ⟨galoisTorsionRep (Ψ 0) (resQ ι g), ?_, hmv⟩
    exact ⟨⟨resQ ι g, resQ_inertia_mem_GK_gauss hℓ2 ι hg_in⟩, rfl⟩
  have hH₀_le : ∀ h ∈ H₀, ∃ σ ∈ GK K_gauss, galoisTorsionRep (Ψ 0) σ = h := by
    rintro h ⟨⟨σ, hσ⟩, rfl⟩
    exact ⟨σ, hσ, rfl⟩
  have hR_conj_sq : (galoisTorsionRep (Ψ 0) conjQ).val * (galoisTorsionRep (Ψ 0) conjQ).val = 1 := by
    rw [← Units.val_mul, ← map_mul, conjQ_mul_self, map_one, Units.val_one]
  have hR_conj_det : (galoisTorsionRep (Ψ 0) conjQ).val.det = -1 := by
    rw [hdet_all 0 (Ψ 0) conjQ, modCyc_conjQ, Units.val_neg, Units.val_one]
  obtain ⟨hspan_all, hneg1_GK⟩ :=
    transitive_subgroup_contains_neg_one_and_spans hℓ5 H₀ hH₀_trans
      (galoisTorsionRep (Ψ 0)) hH₀_le hR_conj_sq hR_conj_det
  refine ⟨hspan_all, hneg1_GK, ?_⟩
  let v_base4 : Fin 2 → ZMod (ellLvl ℓ 4) := ![1, 0]
  have hv_base4_mem : v_base4 ∈ primTorsFinset ℓ 4 := by
    simp only [primTorsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h0
    have h00 := congrFun h0 0
    simp [mod0EllLvl, v_base4] at h00
  have hex_g4 : ∀ w : primTorsFinset ℓ 4,
      ∃ g ∈ inertia ℓ, (galoisTorsionRep (Ψ 4) (resQ ι g)).val.mulVec v_base4 = w.1 :=
    fun w ↦ supersingular_inertia_transitive A B ℓ hℓ5 ι hss Ψ hstep hcompat 4
      v_base4 w.1 hv_base4_mem w.2
  choose g4_fn hg4_in hg4_mv using hex_g4
  have hT_prim4_card : Fintype.card (primTorsFinset ℓ 4) = ℓ ^ 10 - ℓ ^ 8 := by
    rw [Fintype.card_coe]
    have hcompl : (primTorsFinset ℓ 4).card +
        (Finset.univ.filter (fun v : Fin 2 → ZMod (ellLvl ℓ 4) ↦
          mod0EllLvl ℓ 4 v = 0)).card =
        Fintype.card (Fin 2 → ZMod (ellLvl ℓ 4)) := by
      have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun v : Fin 2 → ZMod (ellLvl ℓ 4) ↦ mod0EllLvl ℓ 4 v ≠ 0)
      rw [Finset.card_univ] at hc
      rw [← hc]
      congr 1
      · congr 1; ext v; simp [primTorsFinset]
      · congr 1; ext v; simp
    have hfull : Fintype.card (Fin 2 → ZMod (ellLvl ℓ 4)) = ℓ ^ 10 := by
      rw [Fintype.card_pi, Fin.prod_univ_two, ZMod.card (ellLvl ℓ 4), ellLvl_eq_pow ℓ 4]
      ring
    let ker1 : Finset (ZMod (ellLvl ℓ 4)) :=
      Finset.univ.filter (fun x : ZMod (ellLvl ℓ 4) ↦
        ZMod.castHom (ellLvl_dvd_zero ℓ 4) (ZMod (ellLvl ℓ 0)) x = 0)
    have hker1_card : ker1.card = ℓ ^ 4 := by
      let φ1 : ZMod (ellLvl ℓ 3) → ZMod (ellLvl ℓ 4) :=
        fun y ↦ (ℓ : ZMod (ellLvl ℓ 4)) * (y.val : ZMod (ellLvl ℓ 4))
      have h3 : ellLvl ℓ 3 = ℓ ^ 4 := ellLvl_eq_pow ℓ 3
      have h4 : ellLvl ℓ 4 = ℓ ^ 5 := ellLvl_eq_pow ℓ 4
      have hbij1 : ker1.card = (Finset.univ : Finset (ZMod (ellLvl ℓ 3))).card := by
        refine (Finset.card_bij (fun y _ ↦ φ1 y) ?_ ?_ ?_).symm
        · intro y _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          change ZMod.castHom (ellLvl_dvd_zero ℓ 4) (ZMod (ellLvl ℓ 0))
              ((ℓ : ZMod (ellLvl ℓ 4)) * (y.val : ZMod (ellLvl ℓ 4))) = 0
          rw [map_mul, map_natCast, show (ℓ : ZMod (ellLvl ℓ 0)) = 0 from ZMod.natCast_self ℓ,
            zero_mul]
        · intro y₁ _ y₂ _ heq
          dsimp [φ1] at heq
          have hval_eq := congrArg ZMod.val heq
          have hy1_lt : y₁.val < ℓ ^ 4 := h3 ▸ y₁.val_lt
          have hy2_lt : y₂.val < ℓ ^ 4 := h3 ▸ y₂.val_lt
          have hmul1 : ((ℓ : ZMod (ellLvl ℓ 4)) * (y₁.val : ZMod (ellLvl ℓ 4))).val =
              ℓ * y₁.val := by
            rw [← Nat.cast_mul, ZMod.val_natCast_of_lt (by rw [h4]; nlinarith)]
          have hmul2 : ((ℓ : ZMod (ellLvl ℓ 4)) * (y₂.val : ZMod (ellLvl ℓ 4))).val =
              ℓ * y₂.val := by
            rw [← Nat.cast_mul, ZMod.val_natCast_of_lt (by rw [h4]; nlinarith)]
          rw [hmul1, hmul2] at hval_eq
          exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hℓp.pos hval_eq)
        · intro x hx
          rw [Finset.mem_filter] at hx
          have hmod0 : (x.val : ZMod ℓ) = 0 := by
            have hx_eq : ((x.val : ZMod (ellLvl ℓ 4))) = x := ZMod.natCast_zmod_val x
            have := hx.2
            rw [← hx_eq, map_natCast] at this
            exact this
          obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff x.val ℓ).mp hmod0
          have hq_lt : q < ellLvl ℓ 3 := by
            have hx_lt : x.val < ℓ ^ 5 := h4 ▸ x.val_lt
            rw [h3]; nlinarith
          let y : ZMod (ellLvl ℓ 3) := (q : ZMod (ellLvl ℓ 3))
          refine ⟨y, Finset.mem_univ _, ?_⟩
          dsimp [φ1, y]
          rw [ZMod.val_natCast_of_lt hq_lt, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]
      rw [hbij1, Finset.card_univ, ZMod.card (ellLvl ℓ 3), h3]
    have hker2_card : (Finset.univ.filter (fun v : Fin 2 → ZMod (ellLvl ℓ 4) ↦
        mod0EllLvl ℓ 4 v = 0)).card = ℓ ^ 8 := by
      let e_k : ZMod (ellLvl ℓ 4) × ZMod (ellLvl ℓ 4) → (Fin 2 → ZMod (ellLvl ℓ 4)) :=
        fun ab ↦ ![ab.1, ab.2]
      have hbij2 : (Finset.univ.filter (fun v : Fin 2 → ZMod (ellLvl ℓ 4) ↦
          mod0EllLvl ℓ 4 v = 0)).card = (ker1 ×ˢ ker1).card := by
        refine (Finset.card_bij (fun ab _ ↦ e_k ab) ?_ ?_ ?_).symm
        · rintro ⟨a, b⟩ hab
          rw [Finset.mem_product] at hab
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          ext i; fin_cases i
          · exact (Finset.mem_filter.mp hab.1).2
          · exact (Finset.mem_filter.mp hab.2).2
        · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
          have h0 := congrFun heq 0
          have h1 := congrFun heq 1
          dsimp [e_k] at h0 h1
          exact Prod.ext h0 h1
        · intro v hv
          rw [Finset.mem_filter] at hv
          refine ⟨(v 0, v 1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
          · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, congrFun hv.2 0⟩
          · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, congrFun hv.2 1⟩
          · ext i; fin_cases i <;> rfl
      rw [hbij2, Finset.card_product, hker1_card]; ring
    rw [hfull, hker2_card] at hcompl
    omega
  let Cod := Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)) × ZMod (ellLvl ℓ 4)
  have hCod_card : Fintype.card Cod = ℓ ^ 9 := by
    dsimp [Cod]
    rw [Fintype.card_prod, ← Fintype.card_congr Matrix.of,
      Fintype.card_pi, Fin.prod_univ_two, Fintype.card_pi, Fin.prod_univ_two,
      ZMod.card ℓ, ZMod.card (ellLvl ℓ 4), ellLvl_eq_pow ℓ 4]
    ring
  have hcard_lt : Fintype.card Cod < Fintype.card (primTorsFinset ℓ 4) := by
    rw [hCod_card, hT_prim4_card]
    have h8_pos : 0 < ℓ ^ 8 := pow_pos hℓp.pos 8
    have hsub : ℓ ^ 10 - ℓ ^ 8 = ℓ ^ 8 * (ℓ ^ 2 - 1) := by
      zify [show ℓ ^ 8 ≤ ℓ ^ 10 by nlinarith, show 1 ≤ ℓ ^ 2 by nlinarith]; ring
    rw [hsub, show ℓ ^ 9 = ℓ ^ 8 * ℓ by ring]
    have hlt2 : ℓ < ℓ ^ 2 - 1 := by
      have : 5 * ℓ ≤ ℓ ^ 2 := by nlinarith
      omega
    exact Nat.mul_lt_mul_of_pos_left hlt2 h8_pos
  let f_pig : primTorsFinset ℓ 4 → Cod := fun w ↦
    ( (galoisTorsionRep (Ψ 0) (resQ ι (g4_fn w))).val,
      (modCyc (ellLvl ℓ 4) (resQ ι (g4_fn w))).val )
  obtain ⟨w₁, w₂, hw_ne, hfw_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f_pig hcard_lt
  let γ₁ : GQ := resQ ι (g4_fn w₁ * (g4_fn w₂)⁻¹)
  have hγ₁_GK : γ₁ ∈ GK K_gauss :=
    resQ_inertia_mem_GK_gauss hℓ2 ι
      ((inertia ℓ).mul_mem (hg4_in w₁) ((inertia ℓ).inv_mem (hg4_in w₂)))
  have hγ₁_split : γ₁ = resQ ι (g4_fn w₁) * (resQ ι (g4_fn w₂))⁻¹ := by
    dsimp [γ₁]; rw [map_mul, map_inv]
  have hγ₁_mod0 : (galoisTorsionRep (Ψ 0) γ₁).val = 1 := by
    have heq0 : (galoisTorsionRep (Ψ 0) (resQ ι (g4_fn w₁))).val =
        (galoisTorsionRep (Ψ 0) (resQ ι (g4_fn w₂))).val := (Prod.mk.inj hfw_eq).1
    have hu0 : galoisTorsionRep (Ψ 0) (resQ ι (g4_fn w₁)) =
        galoisTorsionRep (Ψ 0) (resQ ι (g4_fn w₂)) := Units.ext heq0
    rw [hγ₁_split, map_mul, map_inv, hu0, mul_inv_cancel, Units.val_one]
  have hγ₁_mod4_ne1 : (galoisTorsionRep (Ψ 4) γ₁).val ≠ 1 := by
    intro h1
    apply hw_ne
    apply Subtype.ext
    have hu4 : galoisTorsionRep (Ψ 4) (resQ ι (g4_fn w₁)) =
        galoisTorsionRep (Ψ 4) (resQ ι (g4_fn w₂)) := by
      have hmul1 : galoisTorsionRep (Ψ 4) γ₁ = 1 := Units.ext h1
      rw [hγ₁_split, map_mul, map_inv] at hmul1
      exact mul_inv_eq_one.mp hmul1
    rw [← hg4_mv w₁, ← hg4_mv w₂, hu4]
  have hγ₁_det4 : (galoisTorsionRep (Ψ 4) γ₁).val.det = 1 := by
    have heq_cyc : (modCyc (ellLvl ℓ 4) (resQ ι (g4_fn w₁))).val =
        (modCyc (ellLvl ℓ 4) (resQ ι (g4_fn w₂))).val := (Prod.mk.inj hfw_eq).2
    have hu_cyc : modCyc (ellLvl ℓ 4) (resQ ι (g4_fn w₁)) =
        modCyc (ellLvl ℓ 4) (resQ ι (g4_fn w₂)) := Units.ext heq_cyc
    rw [hdet_all 4 (Ψ 4) γ₁, hγ₁_split, map_mul, map_inv, hu_cyc, mul_inv_cancel, Units.val_one]
  exact pro_ell_hyperbolic_from_nontrivial_mod_ell5 hℓ5 Ψ hcompat hspan_all
    hγ₁_GK hγ₁_mod0 hγ₁_mod4_ne1 hγ₁_det4

end SupersingularInertiaAndMatrixSpan

end TruthMines.Results.UniversalBsdRegulatorAndPeriods

end
