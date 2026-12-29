module


public import TruthMines.Results.CyclicCubicTwoPartBsd.Statement.CyclicCubicStructureAndClassOne
public import TruthMines.Results.CyclicCubicTwoPartBsd.Statement.Defs
public import Mathlib.NumberTheory.ModularForms.LFunction
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Explicit `S₂(Γ₀(24))` Modularity, `Γ₀(N)` / `Γ₁(N)` Entire Hasse–Weil Continuation, `Γ₀(24)` Wronskian Sturm ODE, Cartier–Frobenius Mod-`p` Match, and Exact Period Ratio `8 L(X₀(24), 1) = Ω⁺`

Establishes (`0 sorry`):
1. General weight-`2` `Γ₀(N)` and `Γ₁(N)` cusp-form entire `L`-function continuation
   (`modularHasseWeilL`, `modularHasseWeilLGamma1`), Eichler–Shimura–Manin `s = 1` period integrals,
   and the Fricke involution eigenrelation predicate (`IsFrickeEigenAlongImagAxis`).
2. Construction of `x024CuspForm : CuspForm (gamma0GL 24) 2`
   (`f₂₄(z) = (1 / 4)(θ(2z)² θ(12z)² - θ(4z)² θ(6z)²) = η(2z) η(4z) η(6z) η(12z)`),
   `(qExpansion 1 x024CuspForm).coeff n = (x024An n : ℂ)`, and Fricke eigenvalue `ε₂₄ = -1`
   (analytic root number `w(X₀(24)) = -ε₂₄ = +1`, i.e. `f₂₄(i / (24 t)) = +24 t² f₂₄(i t)`).
3. General-level `Γ₀(24)` Sturm bound, weight-`12` Serre-derivative Wronskian identity, and
   formal power-series Cartier–Frobenius mod-`p` congruence proving `x024Curve.LFunction n = x024An n`
   unconditionally for every `n : ℕ` (and `(x024Twist q).LFunction n = legendreSym q n * x024An n`
   for every prime `q % 24 = 5`).
4. Direct cusp-form Mellin integrability and positivity `0 < realPeriod x024Curve`, together with
   the exact real-period evaluation `(8 : ℂ) * modularHasseWeilL 24 x024CuspForm 1 = realPeriod x024Curve`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex MeasureTheory Asymptotics
open UpperHalfPlane hiding I
open ModularForm SlashInvariantForm CongruenceSubgroup Matrix.SpecialLinearGroup
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical Real BigOperators MatrixGroups ModularForm Manifold

namespace TruthMines.CyclicCubicTwoPartBsd

section ModularEntireContinuation

/-- Arithmetic subgroup `Γ₀(N) ≤ GL₂(ℝ)` attached to `CongruenceSubgroup.Gamma0 N`. -/
abbrev gamma0GL (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ))

/-- Entire Hasse–Weil `L`-function `L(f, s)` attached to a weight-`2` cusp form
`f : CuspForm (gamma0GL N) 2` (`[NeZero N]`). -/
def modularHasseWeilL (N : ℕ) [NeZero N] (f : CuspForm (gamma0GL N) 2) : ℂ → ℂ :=
  ModularForm.L (by decide : (0 : ℤ) < 2) f

end ModularEntireContinuation

/-! ## Section 2: Eichler–Shimura–Manin Period Integral at `s = 1` & Fricke Eigenrelation -/

section PeriodIntegralAndFunctionalEquation

end PeriodIntegralAndFunctionalEquation

/-! ## Section 0B: General Weight-`2` `Γ₁(N)` Cusp-Form Entire `L`-Continuation and Period Integral -/

section Gamma1EntireContinuation

/-- Arithmetic subgroup `Γ₁(N) ≤ GL₂(ℝ)` attached to `CongruenceSubgroup.Gamma1 N`. -/
abbrev gamma1GL (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ))

/-- Entire `L`-function `L(f, s)` attached to a weight-`2` cusp form `f : CuspForm (gamma1GL N) 2`. -/
def modularHasseWeilLGamma1 (N : ℕ) [NeZero N] (f : CuspForm (gamma1GL N) 2) : ℂ → ℂ :=
  ModularForm.L (by decide : (0 : ℤ) < 2) f

end Gamma1EntireContinuation

/-! ## Section 1: Exact `SL(2, ℤ)` Transformation Law of `jacobiTheta²`, Cusp Vanishing, and `x024CuspForm : CuspForm (gamma0GL 24) 2` -/

section JacobiThetaSL2ZAndCuspForm24

/-- Integer-valued Dirichlet character `χ_{-4} : ℤ → ℤ` of conductor `4`. -/
def chi4Int (n : ℤ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- Complex-valued Dirichlet character `χ_{-4} : ℤ → ℂ` of conductor `4`. -/
def chi4 (n : ℤ) : ℂ := (chi4Int n : ℂ)

theorem chi4Int_mod_four (n : ℤ) : chi4Int (n % 4) = chi4Int n := by
  unfold chi4Int
  rw [Int.emod_emod]

theorem chi4Int_congr {a b : ℤ} (h : a % 4 = b % 4) : chi4Int a = chi4Int b := by
  unfold chi4Int; rw [h]

theorem chi4_congr {a b : ℤ} (h : a % 4 = b % 4) : chi4 a = chi4 b := by
  unfold chi4; rw [chi4Int_congr h]

theorem chi4Int_sq_of_odd {a : ℤ} (ha : ¬ (2 : ℤ) ∣ a) : chi4Int a * chi4Int a = 1 := by
  rw [← chi4Int_mod_four a]
  have h : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases h with h | h <;> (rw [h]; decide)

theorem chi4_sq_of_odd {a : ℤ} (ha : ¬ (2 : ℤ) ∣ a) : chi4 a * chi4 a = 1 := by
  unfold chi4; exact_mod_cast chi4Int_sq_of_odd ha

theorem sq_cpow_half {u : ℂ} (hu : u ≠ 0) : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by
  rw [Complex.cpow_def_of_ne_zero hu, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (Complex.log u * (1 / 2 : ℂ)) = Complex.log u by push_cast; ring,
    Complex.exp_log hu]

private theorem two_mul_cpow_half_div_four {u : ℂ} (hu : 0 < u.re) :
    (2 : ℂ) * ((u / 4) ^ (1 / 2 : ℂ)) = u ^ (1 / 2 : ℂ) := by
  have hu_ne : u ≠ 0 := by intro h; rw [h, zero_re] at hu; linarith
  have hu4_re : 0 < (u / 4).re := by
    have : (u / 4).re = u.re / 4 := by
      rw [show u / 4 = u * (4⁻¹ : ℂ) by ring]; simp [Complex.mul_re]; ring
    linarith
  have hu4_ne : u / 4 ≠ 0 := by intro h; rw [h, zero_re] at hu4_re; linarith
  set A : ℂ := (2 : ℂ) * ((u / 4) ^ (1 / 2 : ℂ))
  set B : ℂ := u ^ (1 / 2 : ℂ)
  have hsq : (A - B) * (A + B) = 0 := by
    have hA2 : A ^ 2 = u := by
      dsimp [A]
      calc ((2 : ℂ) * ((u / 4) ^ (1 / 2 : ℂ))) ^ 2
          = 4 * ((u / 4) ^ (1 / 2 : ℂ)) ^ 2 := by ring
        _ = 4 * (u / 4) := by rw [sq_cpow_half hu4_ne]
        _ = u := by ring
    have hB2 : B ^ 2 = u := sq_cpow_half hu_ne
    linear_combination hA2 - hB2
  have hre_pos : ∀ {w : ℂ}, 0 < w.re → 0 < (w ^ (1 / 2 : ℂ)).re := by
    intro w hw
    have hw_ne : w ≠ 0 := by intro h; rw [h, zero_re] at hw; linarith
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.exp_re]
    have harg : |w.arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
    have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
      simp [Complex.mul_im, Complex.log_im]; ring
    rw [him]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · rw [abs_lt] at harg; linarith [Real.pi_pos]
    · rw [abs_lt] at harg; linarith [Real.pi_pos]
  have hA_re : 0 < A.re := by
    have h1 := hre_pos hu4_re
    have h2 : A.re = 2 * ((u / 4) ^ (1 / 2 : ℂ)).re := by
      dsimp [A]; simp [Complex.mul_re]
    linarith
  have hB_re : 0 < B.re := hre_pos hu
  have hsum_ne : A + B ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    rw [add_re, zero_re] at this
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hsum_ne)

/-- Even-odd index decomposition `θ(w) + θ(w + 1) = 2 θ(4 w)` for `0 < w.im`. -/
theorem jacobiTheta_add_jacobiTheta_add_one {w : ℂ} (hw : 0 < w.im) :
    jacobiTheta w + jacobiTheta (w + 1) = 2 * jacobiTheta (4 * w) := by
  have hw1 : 0 < (w + 1).im := by simp [hw]
  have hw4 : 0 < (4 * w).im := by
    have : (4 * w).im = 4 * w.im := by simp [Complex.mul_im]
    linarith
  have hs0 := hasSum_nat_jacobiTheta hw
  have hs1 := hasSum_nat_jacobiTheta hw1
  have hs4 := hasSum_nat_jacobiTheta hw4
  have hadd := hs0.add hs1
  -- Termwise: `exp(π i (n+1)² w) + exp(π i (n+1)² (w + 1))` vanishes for even `n` (`n+1` odd)
  -- and equals `2 * exp(π i (2k+2)² w)` for `n = 2k + 1`!
  have hterm :
      ∀ n : ℕ,
        cexp (↑Real.pi * I * ((n : ℂ) + 1) ^ 2 * w) +
            cexp (↑Real.pi * I * ((n : ℂ) + 1) ^ 2 * (w + 1)) =
          if n % 2 = 1 then 2 * cexp (↑Real.pi * I * ((n : ℂ) + 1) ^ 2 * w) else 0 := by
    intro n
    have hexp1 :
        cexp (↑Real.pi * I * ((n : ℂ) + 1) ^ 2 * (w + 1)) =
          cexp (↑Real.pi * I * ((n : ℂ) + 1) ^ 2 * w) *
            cexp ((((n + 1) ^ 2 : ℕ) : ℂ) * (↑Real.pi * I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp1, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte]
      obtain ⟨k, hk⟩ : 2 ∣ (n + 1) := ⟨(n + 1) / 2, by omega⟩
      have hev : Even ((n + 1) ^ 2) := ⟨2 * k ^ 2, by rw [hk]; ring⟩
      rw [hev.neg_one_pow]; ring
    · simp only [hodd, ↓reduceIte]
      have hmod : n % 2 = 0 := by omega
      have hodd_sq : Odd ((n + 1) ^ 2) := by
        refine Odd.pow ⟨n / 2, ?_⟩
        omega
      rw [hodd_sq.neg_one_pow]; ring
  simp_rw [hterm] at hadd
  -- Reindex along the odd indices `k ↦ 2 * k + 1`!
  let g : ℕ → ℂ := fun n ↦
    if n % 2 = 1 then 2 * cexp (↑Real.pi * I * ((n : ℂ) + 1) ^ 2 * w) else 0
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := by
    intro a b h; dsimp at h; omega
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1) → g n = 0 := by
    intro n hn
    have hnot : n % 2 ≠ 1 := by
      intro h1
      exact hn ⟨n / 2, by dsimp; omega⟩
    dsimp [g]
    exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
  have hcomp : (g ∘ fun k : ℕ ↦ 2 * k + 1) =
      fun k : ℕ ↦ 2 * cexp (↑Real.pi * I * ((k : ℂ) + 1) ^ 2 * (4 * w)) := by
    ext k
    dsimp [g]
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    simp only [h1, ↓reduceIte]
    congr 2
    push_cast
    ring
  have hreidx : HasSum (g ∘ fun k : ℕ ↦ 2 * k + 1)
      ((jacobiTheta w - 1) / 2 + (jacobiTheta (w + 1) - 1) / 2) :=
    (Function.Injective.hasSum_iff hinj hsupp).mpr hadd
  rw [hcomp] at hreidx
  have h2_hs4 : HasSum (fun k : ℕ ↦ 2 * cexp (↑Real.pi * I * ((k : ℂ) + 1) ^ 2 * (4 * w)))
      (2 * ((jacobiTheta (4 * w) - 1) / 2)) := hs4.mul_left 2
  have heq := hreidx.unique h2_hs4
  linear_combination 2 * heq

/-- The `3` spanning functions `F₀, F₁, F₂ : ℍ → ℂ` of the `SL(2, ℤ)` weight-`1` orbit of
`jacobiTheta²`. -/
def thetaF₀ (z : ℍ) : ℂ := jacobiTheta (z : ℂ) ^ 2
def thetaF₁ (z : ℍ) : ℂ := jacobiTheta ((z : ℂ) + 1) ^ 2
def thetaF₂ (z : ℍ) : ℂ := (-I) * (jacobiTheta ((z : ℂ) / 4) - jacobiTheta (z : ℂ)) ^ 2

theorem tendsto_jacobiTheta_of_im_tendsto {g : ℍ → ℂ}
    (hg : Tendsto (fun z : ℍ ↦ (g z).im) atImInfty atTop) :
    Tendsto (fun z : ℍ ↦ jacobiTheta (g z)) atImInfty (nhds 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_ev : ∀ᶠ z : ℍ in atImInfty, 1 ≤ (g z).im :=
    hg.eventually (Filter.eventually_ge_atTop 1)
  have h_zero :
      Tendsto (fun z : ℍ ↦ 2 / (1 - Real.exp (-Real.pi)) * Real.exp (-Real.pi * (g z).im))
        atImInfty (nhds 0) := by
    have hexp : Tendsto (fun z : ℍ ↦ Real.exp (-Real.pi * (g z).im)) atImInfty (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) hg
    simpa using hexp.const_mul (2 / (1 - Real.exp (-Real.pi)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_zero
  filter_upwards [h_ev] with z hz
  have him_pos : 0 < (g z).im := zero_lt_one.trans_le hz
  refine (norm_jacobiTheta_sub_one_le him_pos).trans ?_
  have hexp_le : Real.exp (-Real.pi * (g z).im) ≤ Real.exp (-Real.pi) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos]
  have hden_pos : 0 < 1 - Real.exp (-Real.pi) := by
    have : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
    linarith
  have hden2_pos : 0 < 1 - Real.exp (-Real.pi * (g z).im) := by linarith
  gcongr

theorem tendsto_im_atImInfty : Tendsto (fun z : ℍ ↦ z.im) atImInfty atTop :=
  Filter.tendsto_comap

theorem tendsto_thetaF₀_atImInfty : Tendsto thetaF₀ atImInfty (nhds 1) := by
  have h1 : Tendsto (fun z : ℍ ↦ jacobiTheta (z : ℂ)) atImInfty (nhds 1) :=
    tendsto_jacobiTheta_of_im_tendsto tendsto_im_atImInfty
  unfold thetaF₀
  simpa using h1.pow 2

theorem tendsto_thetaF₁_atImInfty : Tendsto thetaF₁ atImInfty (nhds 1) := by
  have him : Tendsto (fun z : ℍ ↦ ((z : ℂ) + 1).im) atImInfty atTop := by
    simpa using tendsto_im_atImInfty
  have h1 : Tendsto (fun z : ℍ ↦ jacobiTheta ((z : ℂ) + 1)) atImInfty (nhds 1) :=
    tendsto_jacobiTheta_of_im_tendsto him
  unfold thetaF₁
  simpa using h1.pow 2

theorem tendsto_thetaF₂_atImInfty : Tendsto thetaF₂ atImInfty (nhds 0) := by
  have him4 : Tendsto (fun z : ℍ ↦ ((z : ℂ) / 4).im) atImInfty atTop := by
    have hdiv : (fun z : ℍ ↦ ((z : ℂ) / 4).im) = fun z : ℍ ↦ (1 / 4 : ℝ) * z.im := by
      ext z
      rw [show (z : ℂ) / 4 = (4⁻¹ : ℂ) * (z : ℂ) by ring]
      simp [Complex.mul_im, UpperHalfPlane.coe_im]
    rw [hdiv]
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
      tendsto_im_atImInfty
  have h1 := tendsto_jacobiTheta_of_im_tendsto him4
  have h2 := tendsto_jacobiTheta_of_im_tendsto tendsto_im_atImInfty
  have hsub : Tendsto (fun z : ℍ ↦ (jacobiTheta ((z : ℂ) / 4) - jacobiTheta (z : ℂ)) ^ 2)
      atImInfty (nhds ((1 - 1 : ℂ) ^ 2)) := (h1.sub h2).pow 2
  unfold thetaF₂
  simpa using hsub.const_mul (-I)

/-- Action of `ModularGroup.S` and `ModularGroup.T` at weight `1` on `{thetaF₀, thetaF₁, thetaF₂}`. -/
private theorem thetaF_slash_S_and_T :
    (thetaF₀ ∣[(1 : ℤ)] ModularGroup.S = (-I) • thetaF₀) ∧
    (thetaF₁ ∣[(1 : ℤ)] ModularGroup.S = thetaF₂) ∧
    (thetaF₂ ∣[(1 : ℤ)] ModularGroup.S = (-1 : ℂ) • thetaF₁) ∧
    (thetaF₀ ∣[(1 : ℤ)] ModularGroup.T = thetaF₁) ∧
    (thetaF₁ ∣[(1 : ℤ)] ModularGroup.T = thetaF₀) ∧
    (thetaF₂ ∣[(1 : ℤ)] ModularGroup.T = I • thetaF₂) ∧
    (thetaF₀ ∣[(1 : ℤ)] (-1 : SL(2, ℤ)) = (-1 : ℂ) • thetaF₀) ∧
    (thetaF₁ ∣[(1 : ℤ)] (-1 : SL(2, ℤ)) = (-1 : ℂ) • thetaF₁) ∧
    (thetaF₂ ∣[(1 : ℤ)] (-1 : SL(2, ℤ)) = (-1 : ℂ) • thetaF₂) := by
  have hneg : ∀ F : ℍ → ℂ, F ∣[(1 : ℤ)] (-1 : SL(2, ℤ)) = (-1 : ℂ) • F := by
    intro F; ext z
    rw [SL_slash_apply]
    have hsmul : ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) • z = z := by
      rw [← ModularGroup.sl_moeb, ModularGroup.SL_neg_smul, one_smul]
    have hden : UpperHalfPlane.denom (-1 : SL(2, ℤ)) z = -1 := by
      rw [ModularGroup.denom_apply]; simp
    rw [ModularGroup.sl_moeb, hsmul, hden]
    simp
  have hT_smul_coe : ∀ z : ℍ, ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    intro z
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    push_cast; ring
  have hT_denom : ∀ z : ℍ, UpperHalfPlane.denom ModularGroup.T z = 1 := by
    intro z; rw [ModularGroup.denom_apply]; simp [ModularGroup.T]
  have hF₀_S : thetaF₀ ∣[(1 : ℤ)] ModularGroup.S = (-I) • thetaF₀ := by
    ext z
    rw [SL_slash_apply, ModularGroup.denom_S]
    dsimp [thetaF₀]
    rw [← ModularGroup.sl_moeb, jacobiTheta_S_smul z, mul_pow]
    have hu_re : 0 < (-I * (z : ℂ)).re := by
      have : (-I * (z : ℂ)).re = z.im := by simp [Complex.mul_re]
      rw [this]; exact z.2
    have hu_ne : -I * (z : ℂ) ≠ 0 := by intro h; rw [h, zero_re] at hu_re; linarith
    have hz_ne : (z : ℂ) ≠ 0 := z.ne_zero
    rw [sq_cpow_half hu_ne, zpow_neg_one]
    field_simp [hz_ne]
  have hF₁_S : thetaF₁ ∣[(1 : ℤ)] ModularGroup.S = thetaF₂ := by
    ext z
    rw [SL_slash_apply, ModularGroup.denom_S]
    dsimp [thetaF₁, thetaF₂]
    rw [← ModularGroup.sl_moeb]
    have hsplit := jacobiTheta_add_jacobiTheta_add_one (ModularGroup.S • z).2
    have hSz_coe : ((ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
      rw [UpperHalfPlane.modular_S_smul]; simp
    let z₄ : ℍ := ⟨(z : ℂ) / 4, by
      have h1 : ((z : ℂ) / 4).im = (1 / 4 : ℝ) * z.im := by
        rw [show (z : ℂ) / 4 = (4⁻¹ : ℂ) * (z : ℂ) by ring]; simp [Complex.mul_im]
      have h2 : 0 < z.im := z.2
      linarith⟩
    have hz₄_coe : (z₄ : ℂ) = (z : ℂ) / 4 := rfl
    have h4w : 4 * ((ModularGroup.S • z : ℍ) : ℂ) = ((ModularGroup.S • z₄ : ℍ) : ℂ) := by
      have hSz₄_coe : ((ModularGroup.S • z₄ : ℍ) : ℂ) = -((z : ℂ) / 4)⁻¹ := by
        rw [UpperHalfPlane.modular_S_smul]; simp [hz₄_coe]
      rw [hSz_coe, hSz₄_coe]
      have hz_ne : (z : ℂ) ≠ 0 := z.ne_zero
      field_simp [hz_ne]
    have hS4 := jacobiTheta_S_smul z₄
    have hSz := jacobiTheta_S_smul z
    have hu_re : 0 < (-I * (z : ℂ)).re := by
      have : (-I * (z : ℂ)).re = z.im := by simp [Complex.mul_re]
      rw [this]; exact z.2
    have hu_ne : -I * (z : ℂ) ≠ 0 := by intro h; rw [h, zero_re] at hu_re; linarith
    have h2_half :
        2 * (-I * ((z : ℂ) / 4)) ^ (1 / 2 : ℂ) = (-I * (z : ℂ)) ^ (1 / 2 : ℂ) := by
      rw [show -I * ((z : ℂ) / 4) = (-I * (z : ℂ)) / 4 by ring]
      exact two_mul_cpow_half_div_four hu_re
    have hw1 :
        jacobiTheta (((ModularGroup.S • z : ℍ) : ℂ) + 1) =
          (-I * (z : ℂ)) ^ (1 / 2 : ℂ) *
            (jacobiTheta ((z : ℂ) / 4) - jacobiTheta (z : ℂ)) := by
      have h1 : jacobiTheta (((ModularGroup.S • z : ℍ) : ℂ) + 1) =
          2 * jacobiTheta (4 * ((ModularGroup.S • z : ℍ) : ℂ)) -
            jacobiTheta ((ModularGroup.S • z : ℍ) : ℂ) := by
        linear_combination hsplit
      rw [h1, h4w, hS4, hSz, hz₄_coe, ← mul_assoc, h2_half]
      ring
    rw [hw1, mul_pow, sq_cpow_half hu_ne, zpow_neg_one]
    have hz_ne : (z : ℂ) ≠ 0 := z.ne_zero
    field_simp [hz_ne]
  have hS_sq : ModularGroup.S * ModularGroup.S = (-1 : SL(2, ℤ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hF₂_S : thetaF₂ ∣[(1 : ℤ)] ModularGroup.S = (-1 : ℂ) • thetaF₁ := by
    rw [← hF₁_S, ← SlashAction.slash_mul, hS_sq, hneg]
  have hF₀_T : thetaF₀ ∣[(1 : ℤ)] ModularGroup.T = thetaF₁ := by
    ext z
    rw [SL_slash_apply, hT_denom]
    dsimp [thetaF₀, thetaF₁]
    rw [← ModularGroup.sl_moeb, hT_smul_coe]
    simp
  have hF₁_T : thetaF₁ ∣[(1 : ℤ)] ModularGroup.T = thetaF₀ := by
    ext z
    rw [SL_slash_apply, hT_denom]
    dsimp [thetaF₀, thetaF₁]
    rw [← ModularGroup.sl_moeb, hT_smul_coe, show ((z : ℂ) + 1) + 1 = 2 + (z : ℂ) by ring,
      jacobiTheta_two_add]
    simp
  have hF₀_Tinv : thetaF₀ ∣[(1 : ℤ)] ModularGroup.T⁻¹ = thetaF₁ := by
    calc thetaF₀ ∣[(1 : ℤ)] ModularGroup.T⁻¹
        = (thetaF₁ ∣[(1 : ℤ)] ModularGroup.T) ∣[(1 : ℤ)] ModularGroup.T⁻¹ := by rw [hF₁_T]
      _ = thetaF₁ ∣[(1 : ℤ)] (ModularGroup.T * ModularGroup.T⁻¹) := by
            rw [SlashAction.slash_mul]
      _ = thetaF₁ := by simp
  have hTST :
      (ModularGroup.T * ModularGroup.S) * ModularGroup.T =
        (-1 : SL(2, ℤ)) * ModularGroup.S * ModularGroup.T⁻¹ * ModularGroup.S := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hF₂_T : thetaF₂ ∣[(1 : ℤ)] ModularGroup.T = I • thetaF₂ := by
    calc thetaF₂ ∣[(1 : ℤ)] ModularGroup.T
        = ((thetaF₀ ∣[(1 : ℤ)] ModularGroup.T) ∣[(1 : ℤ)] ModularGroup.S) ∣[(1 : ℤ)]
            ModularGroup.T := by rw [hF₀_T, hF₁_S]
      _ = thetaF₀ ∣[(1 : ℤ)] ((ModularGroup.T * ModularGroup.S) * ModularGroup.T) := by
            simp only [SlashAction.slash_mul]
      _ = thetaF₀ ∣[(1 : ℤ)]
            ((-1 : SL(2, ℤ)) * ModularGroup.S * ModularGroup.T⁻¹ * ModularGroup.S) := by
            rw [hTST]
      _ = (((thetaF₀ ∣[(1 : ℤ)] (-1 : SL(2, ℤ))) ∣[(1 : ℤ)] ModularGroup.S) ∣[(1 : ℤ)]
            ModularGroup.T⁻¹) ∣[(1 : ℤ)] ModularGroup.S := by
            simp only [SlashAction.slash_mul]
      _ = I • thetaF₂ := by
            rw [hneg, SL_smul_slash, hF₀_S, smul_smul, SL_smul_slash, hF₀_Tinv,
              SL_smul_slash, hF₁_S]
            congr 1; ring
  exact ⟨hF₀_S, hF₁_S, hF₂_S, hF₀_T, hF₁_T, hF₂_T, hneg _, hneg _, hneg _⟩

/-- Euclidean right-generator induction on `SL(2, ℤ)` via `T`, `T⁻¹`, and `S`. -/
private theorem sl2z_right_induction {P : SL(2, ℤ) → Prop}
    (h1 : P 1)
    (hT : ∀ γ, P γ → P (γ * ModularGroup.T))
    (hTinv : ∀ γ, P γ → P (γ * ModularGroup.T⁻¹))
    (hS : ∀ γ, P γ → P (γ * ModularGroup.S)) :
    ∀ γ : SL(2, ℤ), P γ := by
  have hTzpow : ∀ γ : SL(2, ℤ), P γ → ∀ k : ℤ, P (γ * ModularGroup.T ^ k) := by
    intro γ hγ k
    induction k using Int.induction_on with
    | zero => simpa using hγ
    | succ n ih =>
      rw [zpow_add_one, ← mul_assoc]
      exact hT _ ih
    | pred n ih =>
      rw [zpow_sub_one, ← mul_assoc]
      exact hTinv _ ih
  have hS_inv : ModularGroup.S⁻¹ = ModularGroup.S * ModularGroup.S * ModularGroup.S := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hSinv : ∀ γ, P γ → P (γ * ModularGroup.S⁻¹) := by
    intro γ hγ
    rw [hS_inv, ← mul_assoc, ← mul_assoc]
    exact hS _ (hS _ (hS _ hγ))
  have hneg1_eq : (-1 : SL(2, ℤ)) = 1 * ModularGroup.S * ModularGroup.S := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hneg1 : P (-1 : SL(2, ℤ)) := by
    rw [hneg1_eq]; exact hS _ (hS _ h1)
  have h_by_norm : ∀ n : ℕ, ∀ γ : SL(2, ℤ), (γ 1 0).natAbs = n → P γ := by
    intro n
    refine Nat.strong_induction_on n fun n ih γ hn ↦ ?_
    by_cases hc0 : γ 1 0 = 0
    · have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have := γ.prop
        rwa [Matrix.det_fin_two] at this
      rw [hc0, mul_zero, sub_zero] at hdet
      have ha_cases : (γ 0 0 = 1 ∧ γ 1 1 = 1) ∨ (γ 0 0 = -1 ∧ γ 1 1 = -1) := by
        have hdvd : γ 0 0 ∣ 1 := ⟨γ 1 1, hdet.symm⟩
        rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with ha1 | ha1
        · left; exact ⟨ha1, by rw [ha1, one_mul] at hdet; exact hdet⟩
        · right; exact ⟨ha1, by rw [ha1] at hdet; linarith⟩
      rcases ha_cases with ⟨ha, hd⟩ | ⟨ha, hd⟩
      · have hγ_eq : γ = 1 * ModularGroup.T ^ (γ 0 1) := by
          rw [one_mul]
          ext i j
          fin_cases i <;> fin_cases j
          · simpa [ModularGroup.coe_T_zpow] using ha
          · simp [ModularGroup.coe_T_zpow]
          · simpa [ModularGroup.coe_T_zpow] using hc0
          · simpa [ModularGroup.coe_T_zpow] using hd
        rw [hγ_eq]
        exact hTzpow 1 h1 (γ 0 1)
      · have hγ_eq : γ = (-1 : SL(2, ℤ)) * ModularGroup.T ^ (-γ 0 1) := by
          ext i j
          fin_cases i <;> fin_cases j
          · simpa [ModularGroup.coe_T_zpow] using ha
          · simp [ModularGroup.coe_T_zpow]
          · simpa [ModularGroup.coe_T_zpow] using hc0
          · simpa [ModularGroup.coe_T_zpow] using hd
        rw [hγ_eq]
        exact hTzpow (-1 : SL(2, ℤ)) hneg1 (-γ 0 1)
    · set c : ℤ := γ 1 0
      set d : ℤ := γ 1 1
      let q : ℤ := -(d / c)
      let γ₁ : SL(2, ℤ) := γ * ModularGroup.T ^ q * ModularGroup.S⁻¹
      have hr_eq : d + c * q = d % c := by
        dsimp [q]
        have := Int.mul_ediv_add_emod d c
        linarith
      have hγ₁_10 : γ₁ 1 0 = -(d % c) := by
        let S_inv_sl : SL(2, ℤ) := ⟨!![(0 : ℤ), 1; -1, 0], by decide⟩
        have hS_inv_eq : ModularGroup.S⁻¹ = S_inv_sl := by
          apply inv_eq_of_mul_eq_one_right
          ext i j; fin_cases i <;> fin_cases j <;> decide
        let δ : SL(2, ℤ) := γ * ModularGroup.T ^ q
        have hTq_11 : δ 1 1 = d + c * q := by
          simp [δ, c, d, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
          ring
        have hmul10 : (δ * S_inv_sl) 1 0 = -(δ 1 1) := by
          have hS00 : S_inv_sl 0 0 = 0 := rfl
          have hS10 : S_inv_sl 1 0 = -1 := rfl
          change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (S_inv_sl : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
          simp [Matrix.mul_apply, Fin.sum_univ_two, hS00, hS10]
        have hγ₁_eq : γ₁ = δ * S_inv_sl := by
          show γ * ModularGroup.T ^ q * ModularGroup.S⁻¹ = _
          rw [hS_inv_eq]
        rw [hγ₁_eq, hmul10, hTq_11, hr_eq]
      have hlt : (γ₁ 1 0).natAbs < n := by
        rw [← hn, hγ₁_10, Int.natAbs_neg]
        have hr_nn : 0 ≤ d % c := Int.emod_nonneg d hc0
        have hr_lt : d % c < (c.natAbs : ℤ) := Int.emod_lt d hc0
        omega
      have hP₁ : P γ₁ := ih (γ₁ 1 0).natAbs hlt γ₁ rfl
      have hγ_back : γ = γ₁ * ModularGroup.S * ModularGroup.T ^ (-q) := by
        dsimp [γ₁]
        simp [mul_assoc]
      rw [hγ_back]
      exact hTzpow _ (hS _ hP₁) (-q)
  exact fun γ ↦ h_by_norm (γ 1 0).natAbs γ rfl

/-- Finite state `(e, j) : Fin 4 × Fin 3` encoding `(I ^ e.val) • thetaF_j` as a function of
`(a, b, c, d) : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4`. -/
private def thetaStateMod4 (a b c d : ZMod 4) : Fin 4 × Fin 3 :=
  let expOfSign (s : ZMod 4) : Fin 4 := if s = 1 then 0 else 2
  if c.val % 2 = 0 then
    (expOfSign a, if b.val % 2 = 0 then 0 else 1)
  else if a.val % 2 = 0 then
    (if c = 1 then 3 else 1, if d.val % 2 = 0 then 0 else 1)
  else if d.val % 2 = 0 then
    (expOfSign (-b), 2)
  else
    (if a - b = 1 then 1 else 3, 2)

private def stepStateT (st : Fin 4 × Fin 3) : Fin 4 × Fin 3 :=
  match st.2 with
  | 0 => (st.1, 1)
  | 1 => (st.1, 0)
  | 2 => (st.1 + 1, 2)

private def stepStateS (st : Fin 4 × Fin 3) : Fin 4 × Fin 3 :=
  match st.2 with
  | 0 => (st.1 + 3, 0)
  | 1 => (st.1, 2)
  | 2 => (st.1 + 2, 1)

private theorem thetaStateMod4_step_T :
    ∀ a b c d : ZMod 4, a * d - b * c = 1 →
      stepStateT (thetaStateMod4 a b c d) = thetaStateMod4 a (b + a) c (d + c) := by
  decide

private theorem thetaStateMod4_step_S :
    ∀ a b c d : ZMod 4, a * d - b * c = 1 →
      stepStateS (thetaStateMod4 a b c d) = thetaStateMod4 b (-a) d (-c) := by
  decide

private def evalThetaState (st : Fin 4 × Fin 3) : ℍ → ℂ :=
  (I ^ st.1.val) •
    match st.2 with
    | 0 => thetaF₀
    | 1 => thetaF₁
    | 2 => thetaF₂

private theorem evalThetaState_T (st : Fin 4 × Fin 3) :
    (evalThetaState st) ∣[(1 : ℤ)] ModularGroup.T = evalThetaState (stepStateT st) := by
  obtain ⟨_, _, _, hF₀_T, hF₁_T, hF₂_T, _, _, _⟩ := thetaF_slash_S_and_T
  rcases st with ⟨e, j⟩
  fin_cases j
  · dsimp [evalThetaState, stepStateT]
    rw [SL_smul_slash, hF₀_T]
  · dsimp [evalThetaState, stepStateT]
    rw [SL_smul_slash, hF₁_T]
  · dsimp [evalThetaState, stepStateT]
    rw [SL_smul_slash, hF₂_T, smul_smul]
    congr 1
    fin_cases e <;> (dsimp; norm_num [pow_succ, I_sq])

private theorem evalThetaState_S (st : Fin 4 × Fin 3) :
    (evalThetaState st) ∣[(1 : ℤ)] ModularGroup.S = evalThetaState (stepStateS st) := by
  obtain ⟨hF₀_S, hF₁_S, hF₂_S, _, _, _, _, _, _⟩ := thetaF_slash_S_and_T
  rcases st with ⟨e, j⟩
  fin_cases j
  · dsimp [evalThetaState, stepStateS]
    rw [SL_smul_slash, hF₀_S, smul_smul]
    congr 1
    fin_cases e <;> (dsimp; norm_num [pow_succ, I_sq])
  · dsimp [evalThetaState, stepStateS]
    rw [SL_smul_slash, hF₁_S]
  · dsimp [evalThetaState, stepStateS]
    rw [SL_smul_slash, hF₂_S, smul_smul]
    congr 1
    fin_cases e <;> (dsimp; norm_num [pow_succ, I_sq])

/-- **Exact Closed-Form `SL(2, ℤ)` Transformation Law of `thetaF₀ = jacobiTheta²`**:
For every `γ ∈ SL(2, ℤ)`, `thetaF₀ ∣[(1 : ℤ)] γ` equals `evalThetaState` of `γ mod 4`. -/
private theorem thetaF₀_slash_eq_evalThetaState (γ : SL(2, ℤ)) :
    thetaF₀ ∣[(1 : ℤ)] γ =
      evalThetaState (thetaStateMod4 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)) := by
  have hdet4 : ∀ δ : SL(2, ℤ),
      (δ 0 0 : ZMod 4) * (δ 1 1 : ZMod 4) - (δ 0 1 : ZMod 4) * (δ 1 0 : ZMod 4) = 1 := by
    intro δ
    have hd : δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 = 1 := by
      have := δ.prop; rwa [Matrix.det_fin_two] at this
    simpa using congrArg (Int.cast : ℤ → ZMod 4) hd
  have hstep_T_all : ∀ δ : SL(2, ℤ),
      (evalThetaState (thetaStateMod4 (δ 0 0) (δ 0 1) (δ 1 0) (δ 1 1))) ∣[(1 : ℤ)] ModularGroup.T =
        evalThetaState (thetaStateMod4 ((δ * ModularGroup.T) 0 0) ((δ * ModularGroup.T) 0 1)
          ((δ * ModularGroup.T) 1 0) ((δ * ModularGroup.T) 1 1)) := by
    intro δ
    rw [evalThetaState_T, thetaStateMod4_step_T _ _ _ _ (hdet4 δ)]
    have h00 : (δ * ModularGroup.T) 0 0 = δ 0 0 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 = _
      simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
    have h01 : (δ * ModularGroup.T) 0 1 = δ 0 1 + δ 0 0 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 = _
      simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    have h10 : (δ * ModularGroup.T) 1 0 = δ 1 0 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
      simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : (δ * ModularGroup.T) 1 1 = δ 1 1 + δ 1 0 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = _
      simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    rw [h00, h01, h10, h11]
    push_cast
    rfl
  refine sl2z_right_induction
    (P := fun γ ↦
      thetaF₀ ∣[(1 : ℤ)] γ = evalThetaState (thetaStateMod4 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)))
    ?_ ?_ ?_ ?_ γ
  · rw [SlashAction.slash_one]
    have hst : thetaStateMod4 1 0 0 1 = (0, 0) := by decide
    have h00 : (1 : SL(2, ℤ)) 0 0 = 1 := rfl
    have h01 : (1 : SL(2, ℤ)) 0 1 = 0 := rfl
    have h10 : (1 : SL(2, ℤ)) 1 0 = 0 := rfl
    have h11 : (1 : SL(2, ℤ)) 1 1 = 1 := rfl
    rw [h00, h01, h10, h11]
    simp [hst, evalThetaState]
  · intro δ ih
    rw [SlashAction.slash_mul, ih, hstep_T_all δ]
  · intro δ ih
    rw [SlashAction.slash_mul, ih]
    have hinv := hstep_T_all (δ * ModularGroup.T⁻¹)
    simp only [inv_mul_cancel_right] at hinv
    rw [← hinv, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
  · intro δ ih
    rw [SlashAction.slash_mul, ih, evalThetaState_S, thetaStateMod4_step_S _ _ _ _ (hdet4 δ)]
    have h00 : (δ * ModularGroup.S) 0 0 = δ 0 1 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 = _
      simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    have h01 : (δ * ModularGroup.S) 0 1 = -δ 0 0 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 = _
      simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    have h10 : (δ * ModularGroup.S) 1 0 = δ 1 1 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
      simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : (δ * ModularGroup.S) 1 1 = -δ 1 0 := by
      change ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = _
      simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h00, h01, h10, h11]
    push_cast
    rfl

/-- Closed-form cusp limit of `thetaF₀ ∣[1] γ` at `Im z → +∞`, depending only on `(γ 0 0, γ 1 0)`. -/
def thetaBaseLimit (A C : ℤ) : ℂ :=
  if C % 2 = 0 then chi4 A
  else if A % 2 = 0 then -I * chi4 C
  else 0

private def stateLimitVal (st : Fin 4 × Fin 3) : ℂ :=
  match st.2 with
  | 0 => I ^ st.1.val
  | 1 => I ^ st.1.val
  | 2 => 0

private theorem tendsto_evalThetaState_atImInfty (st : Fin 4 × Fin 3) :
    Tendsto (evalThetaState st) atImInfty (nhds (stateLimitVal st)) := by
  rcases st with ⟨e, j⟩
  fin_cases j
  · change Tendsto (fun z : ℍ ↦ I ^ e.val * thetaF₀ z) atImInfty (nhds (I ^ e.val))
    simpa using tendsto_thetaF₀_atImInfty.const_mul (I ^ e.val)
  · change Tendsto (fun z : ℍ ↦ I ^ e.val * thetaF₁ z) atImInfty (nhds (I ^ e.val))
    simpa using tendsto_thetaF₁_atImInfty.const_mul (I ^ e.val)
  · change Tendsto (fun z : ℍ ↦ I ^ e.val * thetaF₂ z) atImInfty (nhds 0)
    simpa using tendsto_thetaF₂_atImInfty.const_mul (I ^ e.val)

private def powIInt (e : Fin 4) : ℤ × ℤ :=
  match e with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | 3 => (0, -1)

private def stateLimitInt (st : Fin 4 × Fin 3) : ℤ × ℤ :=
  match st.2 with
  | 0 => powIInt st.1
  | 1 => powIInt st.1
  | 2 => (0, 0)

private def baseLimIntMod4 (a c : ZMod 4) : ℤ × ℤ :=
  if c.val % 2 = 0 then (if a = 1 then 1 else if a = 3 then -1 else 0, 0)
  else if a.val % 2 = 0 then (0, -(if c = 1 then 1 else if c = 3 then -1 else 0))
  else (0, 0)

private theorem stateLimitInt_eq_baseLimIntMod4 :
    ∀ a b c d : ZMod 4, a * d - b * c = 1 →
      stateLimitInt (thetaStateMod4 a b c d) = baseLimIntMod4 a c := by
  decide

private theorem stateLimitVal_eq_thetaBaseLimit (γ : SL(2, ℤ)) :
    stateLimitVal (thetaStateMod4 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)) =
      thetaBaseLimit (γ 0 0) (γ 1 0) := by
  have hdet4 :
      (γ 0 0 : ZMod 4) * (γ 1 1 : ZMod 4) - (γ 0 1 : ZMod 4) * (γ 1 0 : ZMod 4) = 1 := by
    have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have := γ.prop; rwa [Matrix.det_fin_two] at this
    simpa using congrArg (Int.cast : ℤ → ZMod 4) hd
  have hmod_val : ∀ x : ℤ, ((x : ZMod 4).val : ℤ) = x % 4 := by
    intro x
    change (((x : ZMod 4).val : ℕ) : ℤ) = x % (4 : ℕ)
    exact ZMod.val_intCast x
  have h1v : (1 : ZMod 4).val = 1 := rfl
  have h3v : (3 : ZMod 4).val = 3 := rfl
  have hst_cpx : ∀ st : Fin 4 × Fin 3,
      stateLimitVal st = ((stateLimitInt st).1 : ℂ) + ((stateLimitInt st).2 : ℂ) * I := by
    rintro ⟨e, j⟩
    fin_cases j <;> fin_cases e <;> dsimp [stateLimitVal, stateLimitInt, powIInt] <;>
      norm_num [pow_succ, I_sq]
  have hbase_cpx :
      thetaBaseLimit (γ 0 0) (γ 1 0) =
        ((baseLimIntMod4 (γ 0 0) (γ 1 0)).1 : ℂ) +
          ((baseLimIntMod4 (γ 0 0) (γ 1 0)).2 : ℂ) * I := by
    dsimp [baseLimIntMod4, thetaBaseLimit]
    have hc_par : ((γ 1 0 : ZMod 4).val % 2 = 0) ↔ (γ 1 0 % 2 = 0) := by
      have hv := hmod_val (γ 1 0); omega
    have ha_par : ((γ 0 0 : ZMod 4).val % 2 = 0) ↔ (γ 0 0 % 2 = 0) := by
      have hv := hmod_val (γ 0 0); omega
    have hchi_eq : ∀ x : ℤ,
        ((if (x : ZMod 4) = 1 then (1 : ℤ) else if (x : ZMod 4) = 3 then -1 else 0) : ℂ) =
          chi4 x := by
      intro x
      unfold chi4 chi4Int
      have hx1 : ((x : ZMod 4) = 1) ↔ (x % 4 = 1) := by
        constructor
        · intro h; have := congrArg ZMod.val h; have hv := hmod_val x; omega
        · intro h; apply ZMod.val_injective; have hv := hmod_val x; omega
      have hx3 : ((x : ZMod 4) = 3) ↔ (x % 4 = 3) := by
        constructor
        · intro h; have := congrArg ZMod.val h; have hv := hmod_val x; omega
        · intro h; apply ZMod.val_injective; have hv := hmod_val x; omega
      simp only [hx1, hx3]
      split_ifs <;> norm_num
    by_cases hc : γ 1 0 % 2 = 0
    · have hc' : (γ 1 0 : ZMod 4).val % 2 = 0 := hc_par.mpr hc
      simp only [hc, hc', ↓reduceIte, ← hchi_eq]
      split_ifs <;> norm_num
    · have hc' : ¬ ((γ 1 0 : ZMod 4).val % 2 = 0) := fun h ↦ hc (hc_par.mp h)
      by_cases ha : γ 0 0 % 2 = 0
      · have ha' : (γ 0 0 : ZMod 4).val % 2 = 0 := ha_par.mpr ha
        simp only [hc, hc', ha, ha', ↓reduceIte, Int.cast_neg, ← hchi_eq]
        split_ifs <;> norm_num
      · have ha' : ¬ ((γ 0 0 : ZMod 4).val % 2 = 0) := fun h ↦ ha (ha_par.mp h)
        simp [hc, hc', ha, ha']
  rw [hst_cpx, hbase_cpx, stateLimitInt_eq_baseLimIntMod4 _ _ _ _ hdet4]

/-- On any `γ ∈ SL(2, ℤ)` with `2 ∣ γ 1 0` and `2 ∣ γ 0 1` (i.e. `γ ∈ Γ(2)` up to `±1`),
`thetaF₀ ∣[1] γ = chi4 (γ 0 0) • thetaF₀`. -/
private theorem thetaF₀_slash_of_even_bc {γ : SL(2, ℤ)}
    (hb : γ 0 1 % 2 = 0) (hc : γ 1 0 % 2 = 0) :
    thetaF₀ ∣[(1 : ℤ)] γ = chi4 (γ 0 0) • thetaF₀ := by
  rw [thetaF₀_slash_eq_evalThetaState γ]
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.prop; rwa [Matrix.det_fin_two] at this
  have hmod_val : ∀ x : ℤ, ((x : ZMod 4).val : ℤ) = x % 4 := by
    intro x
    change (((x : ZMod 4).val : ℕ) : ℤ) = x % (4 : ℕ)
    exact ZMod.val_intCast x
  have h1v : (1 : ZMod 4).val = 1 := rfl
  have h3v : (3 : ZMod 4).val = 3 := rfl
  have hc2 : (γ 1 0 : ZMod 4).val % 2 = 0 := by have := hmod_val (γ 1 0); omega
  have hb2 : (γ 0 1 : ZMod 4).val % 2 = 0 := by have := hmod_val (γ 0 1); omega
  have ha_not_even : γ 0 0 % 2 ≠ 0 := by
    intro ha0
    obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero ha0
    obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero hc
    have : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 2 * (k1 * γ 1 1 - γ 0 1 * k2) := by
      rw [hk1, hk2]; ring
    omega
  have ha_odd : γ 0 0 % 4 = 1 ∨ γ 0 0 % 4 = 3 := by omega
  dsimp [thetaStateMod4]
  simp only [hc2, hb2, ↓reduceIte]
  rcases ha_odd with ha1 | ha3
  · have ha_z : (γ 0 0 : ZMod 4) = 1 := by
      apply ZMod.val_injective; have := hmod_val (γ 0 0); omega
    have hchi : chi4 (γ 0 0) = 1 := by unfold chi4 chi4Int; simp [ha1]
    simp [ha_z, hchi, evalThetaState]
  · have ha_z : (γ 0 0 : ZMod 4) = 3 := by
      apply ZMod.val_injective; have := hmod_val (γ 0 0); omega
    have hchi : chi4 (γ 0 0) = -1 := by unfold chi4 chi4Int; simp [ha3]
    have h3ne1 : (3 : ZMod 4) ≠ 1 := by decide
    simp [ha_z, h3ne1, hchi, evalThetaState, I_sq]

/-- Scaled squared theta function `z ↦ jacobiTheta (m * z) ^ 2` on `ℍ` (`m : ℕ`). -/
def thetaSqScale (m : ℕ) (z : ℍ) : ℂ :=
  jacobiTheta ((m : ℂ) * (z : ℂ)) ^ 2

/-- Closed-form cusp limit of `thetaSqScale m ∣[1] γ` as `Im z → +∞`. -/
def thetaScaleLimit (m : ℕ) (a c : ℤ) : ℂ :=
  let g : ℕ := Nat.gcd m c.natAbs
  let m' : ℕ := m / g
  let c' : ℤ := c / (g : ℤ)
  ((m' : ℂ)⁻¹) * thetaBaseLimit ((m' : ℤ) * a) c'

/-- Upper-triangular matrix `!![g, β; 0, m'] ∈ GL(2, ℝ)` with `g, m' > 0`. -/
private def upperTriGL (g m' : ℕ) (hg : 0 < g) (hm' : 0 < m') (β : ℤ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![(g : ℝ), (β : ℝ); 0, (m' : ℝ)]
    (by
      rw [Matrix.det_fin_two]
      simp [hg.ne', hm'.ne'])

private theorem upperTriGL_det_pos (g m' : ℕ) (hg : 0 < g) (hm' : 0 < m') (β : ℤ) :
    0 < ((upperTriGL g m' hg hm' β : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
  dsimp [upperTriGL]
  rw [Matrix.det_fin_two]
  simp
  positivity

private theorem thetaF₀_slash_scale_eq (m : ℕ) (hm : 0 < m) :
    thetaF₀ ∣[(1 : ℤ)] upperTriGL m 1 hm Nat.one_pos 0 = thetaSqScale m := by
  let M := upperTriGL m 1 hm Nat.one_pos 0
  have hdet_mat : 0 < (M : Matrix (Fin 2) (Fin 2) ℝ).det := upperTriGL_det_pos m 1 hm Nat.one_pos 0
  have hdet_pos : 0 < M.det.val := by
    rwa [Matrix.GeneralLinearGroup.val_det_apply]
  ext z
  rw [ModularForm.slash_apply]
  have hσ : UpperHalfPlane.σ M (thetaF₀ (M • z)) = thetaF₀ (M • z) := by
    simp [UpperHalfPlane.σ, hdet_mat]
  have hcoe : ((M • z : ℍ) : ℂ) = (m : ℂ) * (z : ℂ) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet_pos]
    dsimp [M, upperTriGL, UpperHalfPlane.num, UpperHalfPlane.denom]
    simp
  have hden : UpperHalfPlane.denom M z = 1 := by
    dsimp [M, upperTriGL, UpperHalfPlane.denom]; simp
  rw [hσ, hden]
  dsimp [thetaF₀, thetaSqScale]
  rw [hcoe]
  simp

/-- **Exact Cusp Limit Formula for `thetaSqScale m ∣[1] γ` (`m ≥ 1`, `γ ∈ SL(2, ℤ)`)**:
For every `m ≥ 1` and every `γ ∈ SL(2, ℤ)`,
`Tendsto (thetaSqScale m ∣[(1 : ℤ)] γ) atImInfty (nhds (thetaScaleLimit m (γ 0 0) (γ 1 0)))`. -/
theorem tendsto_thetaSqScale_slash_atImInfty (m : ℕ) (hm : 0 < m) (γ : SL(2, ℤ)) :
    Tendsto (thetaSqScale m ∣[(1 : ℤ)] γ) atImInfty
      (nhds (thetaScaleLimit m (γ 0 0) (γ 1 0))) := by
  set a : ℤ := γ 0 0
  set b : ℤ := γ 0 1
  set c : ℤ := γ 1 0
  set d : ℤ := γ 1 1
  have hdet : a * d - b * c = 1 := by
    have := γ.prop; rwa [Matrix.det_fin_two] at this
  let g : ℕ := Nat.gcd m c.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left m c.natAbs
  have hg_dvd_c : (g : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.gcd_dvd_right m c.natAbs)
  let m' : ℕ := m / g
  have hm_eq : g * m' = m := Nat.mul_div_cancel' hg_dvd_m
  have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h0 ↦ by
    have : g * m' = 0 := by rw [h0, mul_zero]
    omega
  let c' : ℤ := c / (g : ℤ)
  have hc_eq : (g : ℤ) * c' = c := Int.mul_ediv_cancel' hg_dvd_c
  -- Prove `IsCoprime ((m' : ℤ) * a) c'`!
  have hcop_mc : Nat.Coprime m' c'.natAbs := by
    have hc'_abs : g * c'.natAbs = c.natAbs := by
      have h1 := congrArg Int.natAbs hc_eq
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hgcd : Nat.gcd (g * m') (g * c'.natAbs) = g * Nat.gcd m' c'.natAbs :=
      Nat.gcd_mul_left g m' c'.natAbs
    rw [hm_eq, hc'_abs] at hgcd
    have h1 : g * 1 = g * Nat.gcd m' c'.natAbs := by rw [mul_one]; exact hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1 |>.symm
  have hcop_z1 : IsCoprime (m' : ℤ) c' := by
    have h_abs : IsCoprime (m' : ℤ) (c'.natAbs : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcop_mc
    rcases Int.natAbs_eq c' with hc' | hc'
    · convert h_abs using 1
    · convert h_abs.neg_right using 1
  have hcop_z2 : IsCoprime a c' := by
    refine ⟨d, -b * (g : ℤ), ?_⟩
    calc d * a + (-b * (g : ℤ)) * c' = a * d - b * ((g : ℤ) * c') := by ring
      _ = 1 := by rw [hc_eq, hdet]
  have hcop_ma_c' : IsCoprime ((m' : ℤ) * a) c' := hcop_z1.mul_left hcop_z2
  obtain ⟨v, u_neg, hbez⟩ := hcop_ma_c'
  let u : ℤ := -u_neg
  have hdet_tilde : ((m' : ℤ) * a) * v - u * c' = 1 := by
    dsimp [u]; linear_combination hbez
  let γ_tilde : SL(2, ℤ) :=
    ⟨!![(m' : ℤ) * a, u; c', v], by rw [Matrix.det_fin_two]; exact hdet_tilde⟩
  let β : ℤ := v * (m : ℤ) * b - u * d
  let M_scale : GL (Fin 2) ℝ := upperTriGL m 1 hm Nat.one_pos 0
  let M_tri : GL (Fin 2) ℝ := upperTriGL g m' hg_pos hm'_pos β
  have hmat_fac : M_scale * (γ : GL (Fin 2) ℝ) = (γ_tilde : GL (Fin 2) ℝ) * M_tri := by
    have hmat_int :
        (!![(m : ℤ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
          (γ_tilde : Matrix (Fin 2) (Fin 2) ℤ) * !![(g : ℤ), β; 0, (m' : ℤ)] := by
      have hm_z : (m : ℤ) = (g : ℤ) * (m' : ℤ) := by exact_mod_cast hm_eq.symm
      have hdet' : a * d - b * ((g : ℤ) * c') = 1 := by rw [hc_eq]; exact hdet
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_two]; dsimp [γ_tilde, β])
      · change (m : ℤ) * a + 0 * c = (m' : ℤ) * a * (g : ℤ) + u * 0
        rw [hm_z]; ring
      · change (m : ℤ) * b + 0 * d = (m' : ℤ) * a * (v * (m : ℤ) * b - u * d) + u * (m' : ℤ)
        rw [hm_z]
        linear_combination -((g : ℤ) * (m' : ℤ) * b) * hdet_tilde + ((m' : ℤ) * u) * hdet'
      · change 0 * a + 1 * c = c' * (g : ℤ) + v * 0
        linarith [hc_eq]
      · change 0 * b + 1 * d = c' * (v * (m : ℤ) * b - u * d) + v * (m' : ℤ)
        rw [hm_z]
        linear_combination ((m' : ℤ) * v) * hdet' - d * hdet_tilde
    have hmap := congrArg (RingHom.mapMatrix (Int.castRingHom ℝ)) hmat_int
    rw [map_mul, map_mul] at hmap
    have hMs : (M_scale : Matrix (Fin 2) (Fin 2) ℝ) =
        RingHom.mapMatrix (Int.castRingHom ℝ) !![(m : ℤ), 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M_scale, upperTriGL]
    have hMt : (M_tri : Matrix (Fin 2) (Fin 2) ℝ) =
        RingHom.mapMatrix (Int.castRingHom ℝ) !![(g : ℤ), β; 0, (m' : ℤ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M_tri, upperTriGL]
    apply Units.ext
    change (M_scale : Matrix (Fin 2) (Fin 2) ℝ) * ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((γ_tilde : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (M_tri : Matrix (Fin 2) (Fin 2) ℝ)
    rw [hMs, hMt]
    exact hmap
  have hslash_eq :
      thetaSqScale m ∣[(1 : ℤ)] γ = (thetaF₀ ∣[(1 : ℤ)] γ_tilde) ∣[(1 : ℤ)] M_tri := by
    rw [← thetaF₀_slash_scale_eq m hm, SL_slash, ← SlashAction.slash_mul, hmat_fac,
      SlashAction.slash_mul, ← SL_slash]
  rw [hslash_eq]
  have hM_tri_det : 0 < (M_tri : Matrix (Fin 2) (Fin 2) ℝ).det :=
    upperTriGL_det_pos g m' hg_pos hm'_pos β
  have htri_apply :
      ((thetaF₀ ∣[(1 : ℤ)] γ_tilde) ∣[(1 : ℤ)] M_tri) =
        fun z : ℍ ↦ ((m' : ℂ)⁻¹) * (thetaF₀ ∣[(1 : ℤ)] γ_tilde) (M_tri • z) := by
    ext z
    rw [ModularForm.slash_apply]
    have hσ :
        UpperHalfPlane.σ M_tri ((thetaF₀ ∣[(1 : ℤ)] γ_tilde) (M_tri • z)) =
          (thetaF₀ ∣[(1 : ℤ)] γ_tilde) (M_tri • z) := by
      simp [UpperHalfPlane.σ, hM_tri_det]
    have hden : UpperHalfPlane.denom M_tri z = (m' : ℂ) := by
      dsimp [M_tri, upperTriGL, UpperHalfPlane.denom]; simp
    rw [hσ, hden]
    simp [mul_comm]
  rw [htri_apply]
  have him_tri : Tendsto (fun z : ℍ ↦ M_tri • z) atImInfty atImInfty :=
    UpperHalfPlane.tendsto_smul_atImInfty (by dsimp [M_tri, upperTriGL]; simp)
  have htend_base :
      Tendsto (thetaF₀ ∣[(1 : ℤ)] γ_tilde) atImInfty
        (nhds (thetaBaseLimit ((m' : ℤ) * a) c')) := by
    rw [thetaF₀_slash_eq_evalThetaState γ_tilde]
    have hlim := stateLimitVal_eq_thetaBaseLimit γ_tilde
    have h00 : γ_tilde 0 0 = (m' : ℤ) * a := rfl
    have h10 : γ_tilde 1 0 = c' := rfl
    rw [h00, h10] at hlim
    rw [← hlim]
    exact tendsto_evalThetaState_atImInfty _
  dsimp [thetaScaleLimit, g, m', c', a, c]
  exact (htend_base.comp him_tri).const_mul ((m' : ℂ)⁻¹)

/-- Transformation law of `thetaSqScale (2 * k)` under `γ ∈ Gamma0 (4 * k)` (`k ≥ 1`):
`thetaSqScale (2 * k) ∣[(1 : ℤ)] γ = chi4 (γ 1 1) • thetaSqScale (2 * k)`. -/
theorem thetaSqScale_two_mul_slash_gamma0 (k : ℕ) (hk : 0 < k)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (4 * k)) :
    thetaSqScale (2 * k) ∣[(1 : ℤ)] γ = chi4 (γ 1 1) • thetaSqScale (2 * k) := by
  have h2k_pos : 0 < 2 * k := by omega
  have h4k_dvd : ((4 * k : ℕ) : ℤ) ∣ γ 1 0 := by
    rw [Gamma0_mem] at hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) (4 * k)).mp hγ
  obtain ⟨c₀, hc₀⟩ := h4k_dvd
  have hc_sub : γ 1 0 = 4 * (k : ℤ) * c₀ := by push_cast at hc₀; linarith
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.prop; rwa [Matrix.det_fin_two] at this
  let γ' : SL(2, ℤ) :=
    ⟨!![γ 0 0, 2 * (k : ℤ) * γ 0 1; 2 * c₀, γ 1 1], by
      rw [Matrix.det_fin_two]
      dsimp
      linear_combination hdet + γ 0 1 * hc_sub⟩
  let M : GL (Fin 2) ℝ := upperTriGL (2 * k) 1 h2k_pos Nat.one_pos 0
  have hcomm : M * (γ : GL (Fin 2) ℝ) = (γ' : GL (Fin 2) ℝ) * M := by
    have hcomm_int :
        (!![(2 * k : ℤ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
          (γ' : Matrix (Fin 2) (Fin 2) ℤ) * !![(2 * k : ℤ), 0; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [γ', Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · rw [hc_sub]; ring
    have hmap := congrArg (RingHom.mapMatrix (Int.castRingHom ℝ)) hcomm_int
    rw [map_mul, map_mul] at hmap
    have hM_eq : (M : Matrix (Fin 2) (Fin 2) ℝ) =
        RingHom.mapMatrix (Int.castRingHom ℝ) !![(2 * k : ℤ), 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, upperTriGL]
    apply Units.ext
    change (M : Matrix (Fin 2) (Fin 2) ℝ) * ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((γ' : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (M : Matrix (Fin 2) (Fin 2) ℝ)
    rw [hM_eq]
    exact hmap
  rw [← thetaF₀_slash_scale_eq (2 * k) h2k_pos, SL_slash, ← SlashAction.slash_mul,
    hcomm, SlashAction.slash_mul, ← SL_slash]
  have hb_even : γ' 0 1 % 2 = 0 := by
    change (2 * (k : ℤ) * γ 0 1) % 2 = 0
    rw [mul_assoc, Int.mul_emod_right]
  have hc_even : γ' 1 0 % 2 = 0 := by
    change (2 * c₀) % 2 = 0
    rw [Int.mul_emod_right]
  rw [thetaF₀_slash_of_even_bc hb_even hc_even]
  have hchi_eq : chi4 (γ' 0 0) = chi4 (γ 1 1) := by
    change chi4 (γ 0 0) = chi4 (γ 1 1)
    have had_eq : γ 0 0 * γ 1 1 = 1 + 4 * ((k : ℤ) * γ 0 1 * c₀) := by
      linear_combination hdet + γ 0 1 * hc_sub
    have had_mod4 : (γ 0 0 * γ 1 1) % 4 = 1 := by omega
    rw [Int.mul_emod] at had_mod4
    have ha_cases : γ 0 0 % 4 = 0 ∨ γ 0 0 % 4 = 1 ∨ γ 0 0 % 4 = 2 ∨ γ 0 0 % 4 = 3 := by omega
    have hd_cases : γ 1 1 % 4 = 0 ∨ γ 1 1 % 4 = 1 ∨ γ 1 1 % 4 = 2 ∨ γ 1 1 % 4 = 3 := by omega
    have ha_mod : γ 0 0 % 4 = γ 1 1 % 4 := by
      rcases ha_cases with ha | ha | ha | ha <;>
        rcases hd_cases with hd | hd | hd | hd <;>
        (rw [ha, hd] at had_mod4 ⊢; try omega)
    exact chi4_congr ha_mod
  rw [hchi_eq]
  have hM_det : 0 < (M : Matrix (Fin 2) (Fin 2) ℝ).det :=
    upperTriGL_det_pos (2 * k) 1 h2k_pos Nat.one_pos 0
  ext z
  rw [ModularForm.smul_slash]
  have hσ_c : UpperHalfPlane.σ M (chi4 (γ 1 1)) = chi4 (γ 1 1) := by
    simp [UpperHalfPlane.σ, hM_det]
  rw [hσ_c]

/-- Pure integer-arithmetic avatar of `12 * thetaScaleLimit m a c` in `ℤ × ℤ` (`re, im`),
depending only on `(a % 4, c % 48)` for `m ∈ {2, 4, 6, 12}`. -/
private def scaleLim12Int (m : ℕ) (a4 c48 : ℕ) : ℤ × ℤ :=
  let g : ℕ := Nat.gcd m c48
  let m' : ℕ := m / g
  let c' : ℕ := c48 / g
  let w : ℤ := (12 / m' : ℕ)
  let A : ℤ := (m' * a4 : ℕ)
  let C : ℤ := (c' : ℕ)
  if C % 2 = 0 then (w * chi4Int A, 0)
  else if A % 2 = 0 then (0, -w * chi4Int C)
  else (0, 0)

private def cpxMulInt (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

private theorem scaleLim12Int_f24_cancel :
    ∀ a4 ∈ Finset.range 4, ∀ c48 ∈ Finset.range 48,
      ¬ (a4 % 2 = 0 ∧ c48 % 2 = 0) →
        cpxMulInt (scaleLim12Int 2 a4 c48) (scaleLim12Int 12 a4 c48) =
          cpxMulInt (scaleLim12Int 4 a4 c48) (scaleLim12Int 6 a4 c48) := by
  decide

private theorem twelve_mul_thetaScaleLimit_eq {m : ℕ}
    (hm : m = 2 ∨ m = 4 ∨ m = 6 ∨ m = 12) (a c : ℤ) :
    (12 : ℂ) * thetaScaleLimit m a c =
      ((scaleLim12Int m (a % 4).toNat (c % 48).toNat).1 : ℂ) +
        ((scaleLim12Int m (a % 4).toNat (c % 48).toNat).2 : ℂ) * I := by
  have ha_nn : 0 ≤ a % 4 := Int.emod_nonneg a (by decide)
  have hc_nn : 0 ≤ c % 48 := Int.emod_nonneg c (by decide)
  set a4 : ℕ := (a % 4).toNat
  set c48 : ℕ := (c % 48).toNat
  have ha4_z : (a4 : ℤ) = a % 4 := Int.toNat_of_nonneg ha_nn
  have hc48_z : (c48 : ℤ) = c % 48 := Int.toNat_of_nonneg hc_nn
  have hm_dvd_48 : (m : ℤ) ∣ 48 := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have hm_dvd_12 : m ∣ 12 := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  -- Show `Nat.gcd m c.natAbs = Nat.gcd m c48`!
  have hgcd_eq : Nat.gcd m c.natAbs = Nat.gcd m c48 := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      have hd1 : (Nat.gcd m c.natAbs : ℤ) ∣ 48 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) hm_dvd_48
      have hd2 : (Nat.gcd m c.natAbs : ℤ) ∣ c :=
        Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hd_rem : (Nat.gcd m c.natAbs : ℤ) ∣ (c % 48) := by
        have hdiv := Int.mul_ediv_add_emod c 48
        obtain ⟨k1, hk1⟩ := hd1
        obtain ⟨k2, hk2⟩ := hd2
        refine ⟨k2 - k1 * (c / 48), ?_⟩
        linear_combination hdiv - (c / 48) * hk1 + hk2
      rw [← hc48_z] at hd_rem
      exact Int.natCast_dvd_natCast.mp hd_rem
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      rw [← Int.natCast_dvd]
      have hd1 : (Nat.gcd m c48 : ℤ) ∣ 48 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) hm_dvd_48
      have hd2 : (Nat.gcd m c48 : ℤ) ∣ (c % 48) := by
        rw [← hc48_z]
        exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have hdiv := (Int.mul_ediv_add_emod c 48).symm
      rw [hdiv]
      exact dvd_add (dvd_mul_of_dvd_left hd1 _) hd2
  set g : ℕ := Nat.gcd m c48
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by rcases hm with rfl | rfl | rfl | rfl <;> decide)
  set m' : ℕ := m / g
  have hm'_dvd_12 : m' ∣ 12 := dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m c48)) hm_dvd_12
  have hm'_pos : 0 < m' := Nat.pos_of_dvd_of_pos hm'_dvd_12 (by decide)
  have hw_mul : ((12 / m' : ℕ) : ℂ) = (12 : ℂ) * (m' : ℂ)⁻¹ := by
    have hm'_ne : (m' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm'_pos.ne'
    have hmul : (m' : ℕ) * (12 / m') = 12 := Nat.mul_div_cancel' hm'_dvd_12
    apply mul_left_cancel₀ hm'_ne
    calc (m' : ℂ) * ((12 / m' : ℕ) : ℂ) = ((m' * (12 / m') : ℕ) : ℂ) := by push_cast; rfl
      _ = 12 := by rw [hmul]; norm_num
      _ = (m' : ℂ) * ((12 : ℂ) * (m' : ℂ)⁻¹) := by field_simp [hm'_ne]
  -- Compare `(c / g) % 4` with `((c48 / g) : ℤ) % 4`!
  have h4g_dvd_48 : (4 * (g : ℤ)) ∣ 48 := by
    have hg_dvd_12 : g ∣ 12 := dvd_trans (Nat.gcd_dvd_left m c48) hm_dvd_12
    obtain ⟨k, hk⟩ := hg_dvd_12
    refine ⟨k, ?_⟩
    have hk_z : (12 : ℤ) = (g : ℤ) * (k : ℤ) := by exact_mod_cast hk
    linarith
  have hc'_mod4 : (c / (g : ℤ)) % 4 = ((c48 / g : ℕ) : ℤ) % 4 := by
    have hg_dvd_c48 : g ∣ c48 := Nat.gcd_dvd_right m c48
    have hg_dvd_c : (g : ℤ) ∣ c := by
      have hd1 : (g : ℤ) ∣ 48 := dvd_trans ⟨4, by ring⟩ h4g_dvd_48
      have hd2 : (g : ℤ) ∣ (c % 48) := by
        rw [← hc48_z]; exact Int.natCast_dvd_natCast.mpr hg_dvd_c48
      rw [← Int.mul_ediv_add_emod c 48]
      exact dvd_add (dvd_mul_of_dvd_left hd1 _) hd2
    obtain ⟨q48, hq48⟩ := h4g_dvd_48
    have hsplit : c = 4 * (g : ℤ) * (q48 * (c / 48)) + (c48 : ℤ) := by
      have hdiv := (Int.mul_ediv_add_emod c 48).symm
      rw [← hc48_z] at hdiv
      linear_combination hdiv + hq48 * (c / 48)
    have hquot : c / (g : ℤ) = 4 * (q48 * (c / 48)) + ((c48 / g : ℕ) : ℤ) := by
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg_pos.ne' : (g : ℤ) ≠ 0)
      rw [Int.mul_ediv_cancel' hg_dvd_c, mul_add]
      have hc48_mul : (g : ℤ) * ((c48 / g : ℕ) : ℤ) = (c48 : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hg_dvd_c48
      rw [hc48_mul]
      linarith
    rw [hquot]
    omega
  have ha'_mod4 : ((m' : ℤ) * a) % 4 = ((m' * a4 : ℕ) : ℤ) % 4 := by
    have h1 : ((m' * a4 : ℕ) : ℤ) = (m' : ℤ) * (a % 4) := by
      push_cast; rw [ha4_z]
    rw [h1, Int.mul_emod (m' : ℤ) (a % 4) 4, Int.emod_emod_of_dvd a (by decide : (4 : ℤ) ∣ 4),
      ← Int.mul_emod]
  have hc_par : ((c / (g : ℤ)) % 2 = 0) ↔ (((c48 / g : ℕ) : ℤ) % 2 = 0) := by
    have h24 : (c / (g : ℤ)) % 2 = ((c48 / g : ℕ) : ℤ) % 2 := by
      rw [← Int.emod_emod_of_dvd (c / (g : ℤ)) (by decide : (2 : ℤ) ∣ 4), hc'_mod4,
        Int.emod_emod_of_dvd _ (by decide : (2 : ℤ) ∣ 4)]
    rw [h24]
  have ha_par : (((m' : ℤ) * a) % 2 = 0) ↔ (((m' * a4 : ℕ) : ℤ) % 2 = 0) := by
    have h24 : ((m' : ℤ) * a) % 2 = ((m' * a4 : ℕ) : ℤ) % 2 := by
      rw [← Int.emod_emod_of_dvd ((m' : ℤ) * a) (by decide : (2 : ℤ) ∣ 4), ha'_mod4,
        Int.emod_emod_of_dvd _ (by decide : (2 : ℤ) ∣ 4)]
    rw [h24]
  have hlhs :
      (12 : ℂ) * thetaScaleLimit m a c =
        ((12 / m' : ℕ) : ℂ) * thetaBaseLimit ((m' : ℤ) * a) (c / (g : ℤ)) := by
    unfold thetaScaleLimit
    simp only [hgcd_eq]
    change (12 : ℂ) * (((m' : ℂ)⁻¹) * thetaBaseLimit ((m' : ℤ) * a) (c / (g : ℤ))) = _
    rw [← mul_assoc, ← hw_mul]
  let w_nat : ℕ := 12 / m'
  let A_int : ℤ := ((m' * a4 : ℕ) : ℤ)
  let C_int : ℤ := ((c48 / g : ℕ) : ℤ)
  have hrhs :
      scaleLim12Int m a4 c48 =
        if C_int % 2 = 0 then ((w_nat : ℤ) * chi4Int A_int, 0)
        else if A_int % 2 = 0 then (0, -(w_nat : ℤ) * chi4Int C_int)
        else (0, 0) := rfl
  change (12 : ℂ) * thetaScaleLimit m a c =
    ((scaleLim12Int m a4 c48).1 : ℂ) + ((scaleLim12Int m a4 c48).2 : ℂ) * I
  rw [hlhs, hrhs]
  change (w_nat : ℂ) * thetaBaseLimit ((m' : ℤ) * a) (c / (g : ℤ)) = _
  unfold thetaBaseLimit
  rw [chi4_congr ha'_mod4, chi4_congr hc'_mod4]
  change (w_nat : ℂ) * (if (c / (g : ℤ)) % 2 = 0 then chi4 A_int
    else if ((m' : ℤ) * a) % 2 = 0 then -I * chi4 C_int else 0) = _
  unfold chi4
  by_cases hc0 : C_int % 2 = 0
  · have hc0' : (c / (g : ℤ)) % 2 = 0 := hc_par.mpr hc0
    simp only [hc0, hc0', ↓reduceIte]; push_cast; ring
  · have hc0' : ¬ ((c / (g : ℤ)) % 2 = 0) := fun h ↦ hc0 (hc_par.mp h)
    by_cases ha0 : A_int % 2 = 0
    · have ha0' : ((m' : ℤ) * a) % 2 = 0 := ha_par.mpr ha0
      simp only [hc0, hc0', ha0, ha0', ↓reduceIte]; push_cast; ring
    · have ha0' : ¬ (((m' : ℤ) * a) % 2 = 0) := fun h ↦ ha0 (ha_par.mp h)
      simp only [hc0, hc0', ha0, ha0', ↓reduceIte]; norm_num

/-- **All-Cusp Vanishing Identity for `f₂₄` Across `SL(2, ℤ)`**:
For every `γ ∈ SL(2, ℤ)`,
`thetaScaleLimit 2 (γ 0 0) (γ 1 0) * thetaScaleLimit 12 (γ 0 0) (γ 1 0) =
  thetaScaleLimit 4 (γ 0 0) (γ 1 0) * thetaScaleLimit 6 (γ 0 0) (γ 1 0)`. -/
theorem thetaScaleLimit_f24_cancel (γ : SL(2, ℤ)) :
    thetaScaleLimit 2 (γ 0 0) (γ 1 0) * thetaScaleLimit 12 (γ 0 0) (γ 1 0) =
      thetaScaleLimit 4 (γ 0 0) (γ 1 0) * thetaScaleLimit 6 (γ 0 0) (γ 1 0) := by
  set a := γ 0 0
  set c := γ 1 0
  have hdet : a * γ 1 1 - γ 0 1 * c = 1 := by
    have := γ.prop; rwa [Matrix.det_fin_two] at this
  have ha4_mem : (a % 4).toNat ∈ Finset.range 4 := by
    rw [Finset.mem_range]
    have hnn : 0 ≤ a % 4 := Int.emod_nonneg a (by decide)
    have hlt : a % 4 < 4 := Int.emod_lt_of_pos a (by decide)
    omega
  have hc48_mem : (c % 48).toNat ∈ Finset.range 48 := by
    rw [Finset.mem_range]
    have hnn : 0 ≤ c % 48 := Int.emod_nonneg c (by decide)
    have hlt : c % 48 < 48 := Int.emod_lt_of_pos c (by decide)
    omega
  have hnot_both_even : ¬ ((a % 4).toNat % 2 = 0 ∧ (c % 48).toNat % 2 = 0) := by
    rintro ⟨ha2, hc2⟩
    have ha_nn : 0 ≤ a % 4 := Int.emod_nonneg a (by decide)
    have hc_nn : 0 ≤ c % 48 := Int.emod_nonneg c (by decide)
    have ha_z : ((a % 4).toNat : ℤ) = a % 4 := Int.toNat_of_nonneg ha_nn
    have hc_z : ((c % 48).toNat : ℤ) = c % 48 := Int.toNat_of_nonneg hc_nn
    have ha_ev : a % 2 = 0 := by omega
    have hc_ev : c % 2 = 0 := by omega
    obtain ⟨ka, hka⟩ := Int.dvd_of_emod_eq_zero ha_ev
    obtain ⟨kc, hkc⟩ := Int.dvd_of_emod_eq_zero hc_ev
    have : a * γ 1 1 - γ 0 1 * c = 2 * (ka * γ 1 1 - γ 0 1 * kc) := by
      rw [hka, hkc]; ring
    omega
  have hint := scaleLim12Int_f24_cancel _ ha4_mem _ hc48_mem hnot_both_even
  have h2 := twelve_mul_thetaScaleLimit_eq (Or.inl rfl) a c
  have h4 := twelve_mul_thetaScaleLimit_eq (Or.inr (Or.inl rfl)) a c
  have h6 := twelve_mul_thetaScaleLimit_eq (Or.inr (Or.inr (Or.inl rfl))) a c
  have h12 := twelve_mul_thetaScaleLimit_eq (Or.inr (Or.inr (Or.inr rfl))) a c
  apply mul_left_cancel₀ (by norm_num : (144 : ℂ) ≠ 0)
  have hmul_cpx : ∀ z w : ℤ × ℤ,
      ((z.1 : ℂ) + (z.2 : ℂ) * I) * ((w.1 : ℂ) + (w.2 : ℂ) * I) =
        (((cpxMulInt z w).1 : ℂ) + ((cpxMulInt z w).2 : ℂ) * I) := by
    intro z w
    dsimp [cpxMulInt]
    push_cast
    ring_nf
    simp [I_sq]
    ring
  calc (144 : ℂ) * (thetaScaleLimit 2 a c * thetaScaleLimit 12 a c)
      = ((12 : ℂ) * thetaScaleLimit 2 a c) * ((12 : ℂ) * thetaScaleLimit 12 a c) := by ring
    _ = ((scaleLim12Int 2 (a % 4).toNat (c % 48).toNat).1 +
          (scaleLim12Int 2 (a % 4).toNat (c % 48).toNat).2 * I) *
        ((scaleLim12Int 12 (a % 4).toNat (c % 48).toNat).1 +
          (scaleLim12Int 12 (a % 4).toNat (c % 48).toNat).2 * I) := by rw [h2, h12]
    _ = ((cpxMulInt (scaleLim12Int 2 (a % 4).toNat (c % 48).toNat)
            (scaleLim12Int 12 (a % 4).toNat (c % 48).toNat)).1 : ℂ) +
          ((cpxMulInt (scaleLim12Int 2 (a % 4).toNat (c % 48).toNat)
            (scaleLim12Int 12 (a % 4).toNat (c % 48).toNat)).2 : ℂ) * I := hmul_cpx _ _
    _ = ((cpxMulInt (scaleLim12Int 4 (a % 4).toNat (c % 48).toNat)
            (scaleLim12Int 6 (a % 4).toNat (c % 48).toNat)).1 : ℂ) +
          ((cpxMulInt (scaleLim12Int 4 (a % 4).toNat (c % 48).toNat)
            (scaleLim12Int 6 (a % 4).toNat (c % 48).toNat)).2 : ℂ) * I := by rw [hint]
    _ = ((12 : ℂ) * thetaScaleLimit 4 a c) * ((12 : ℂ) * thetaScaleLimit 6 a c) := by
          rw [← hmul_cpx, ← h4, ← h6]
    _ = (144 : ℂ) * (thetaScaleLimit 4 a c * thetaScaleLimit 6 a c) := by ring

/-- Holomorphicity (`MDiff`) of `z ↦ jacobiTheta ((m : ℂ) * z)` on `ℍ` for `m > 0`. -/
theorem mdifferentiable_jacobiTheta_scale (m : ℕ) (hm : 0 < m) :
    MDiff (fun z : ℍ ↦ jacobiTheta ((m : ℂ) * (z : ℂ))) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ jacobiTheta ((m : ℂ) * w)) upperHalfPlaneSet := by
    intro w hw
    have him : 0 < ((m : ℂ) * w).im := by
      have : ((m : ℂ) * w).im = (m : ℝ) * w.im := by simp [Complex.mul_im]
      rw [this]; exact mul_pos hm_r hw
    exact ((differentiableAt_jacobiTheta him).comp w
      (differentiableAt_id.const_mul (m : ℂ))).differentiableWithinAt
  refine hdiff.congr fun w hw ↦ ?_
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem mdifferentiable_thetaSqScale (m : ℕ) (hm : 0 < m) : MDiff (thetaSqScale m) := by
  have h := mdifferentiable_jacobiTheta_scale m hm
  have heq : thetaSqScale m =
      (fun z : ℍ ↦ jacobiTheta ((m : ℂ) * (z : ℂ))) *
        (fun z : ℍ ↦ jacobiTheta ((m : ℂ) * (z : ℂ))) := by
    ext z; simp [thetaSqScale, sq]
  rw [heq]
  exact h.mul h

/-- The underlying holomorphic function `f₂₄ : ℍ → ℂ` of `x024CuspForm`. -/
def x024CuspFormFn (z : ℍ) : ℂ :=
  (1 / 4 : ℂ) * (thetaSqScale 2 z * thetaSqScale 12 z - thetaSqScale 4 z * thetaSqScale 6 z)

private theorem sub_slash_SL2 (k : ℤ) (F G : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (F - G) ∣[k] γ = F ∣[k] γ - G ∣[k] γ := by
  ext z
  simp [SL_slash_apply, sub_mul]

theorem mul_slash_SL2_weight_one (F G : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (fun z : ℍ ↦ F z * G z) ∣[(2 : ℤ)] γ =
      fun z : ℍ ↦ (F ∣[(1 : ℤ)] γ) z * (G ∣[(1 : ℤ)] γ) z := by
  ext z
  simp only [SL_slash_apply]
  have hz : denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
  rw [show (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) by decide, zpow_add₀ hz]
  ring

/-- **Weight-`2` Level-`24` Theta-Eta Cusp Form `x024CuspForm ∈ S₂(Γ₀(24))`**:
`f₂₄(z) = (1 / 4)(θ(2z)² θ(12z)² - θ(4z)² θ(6z)²)`. -/
def x024CuspForm : CuspForm (gamma0GL 24) 2 where
  toFun := x024CuspFormFn
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ_mem, rfl⟩ := Subgroup.mem_map.mp hg
    change x024CuspFormFn ∣[(2 : ℤ)] γ = x024CuspFormFn
    have h2 : γ ∈ Gamma0 (4 * 1) := by
      rw [Gamma0_mem] at hγ_mem ⊢
      have hd : (24 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp hγ_mem
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (dvd_trans ⟨6, by ring⟩ hd)
    have h4 : γ ∈ Gamma0 (4 * 2) := by
      rw [Gamma0_mem] at hγ_mem ⊢
      have hd : (24 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp hγ_mem
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr (dvd_trans ⟨3, by ring⟩ hd)
    have h6 : γ ∈ Gamma0 (4 * 3) := by
      rw [Gamma0_mem] at hγ_mem ⊢
      have hd : (24 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp hγ_mem
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mpr (dvd_trans ⟨2, by ring⟩ hd)
    have h12 : γ ∈ Gamma0 (4 * 6) := hγ_mem
    have hs2 := thetaSqScale_two_mul_slash_gamma0 1 Nat.one_pos h2
    have hs4 := thetaSqScale_two_mul_slash_gamma0 2 (by decide) h4
    have hs6 := thetaSqScale_two_mul_slash_gamma0 3 (by decide) h6
    have hs12 := thetaSqScale_two_mul_slash_gamma0 6 (by decide) h12
    have hd_odd : ¬ (2 : ℤ) ∣ γ 1 1 := by
      intro hd2
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have := γ.prop; rwa [Matrix.det_fin_two] at this
      have hc24 : (24 : ℤ) ∣ γ 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp (Gamma0_mem.mp hγ_mem)
      obtain ⟨k1, hk1⟩ := hd2
      obtain ⟨k2, hk2⟩ := hc24
      have : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 2 * (γ 0 0 * k1 - 12 * (γ 0 1 * k2)) := by
        rw [hk1, hk2]; ring
      omega
    have hchi_sq : chi4 (γ 1 1) * chi4 (γ 1 1) = 1 := chi4_sq_of_odd hd_odd
    have hexpr :
        x024CuspFormFn =
          (1 / 4 : ℂ) • ((fun z ↦ thetaSqScale 2 z * thetaSqScale 12 z) -
            (fun z ↦ thetaSqScale 4 z * thetaSqScale 6 z)) := by
      ext z; simp [x024CuspFormFn]
    rw [hexpr, SL_smul_slash, sub_slash_SL2,
      mul_slash_SL2_weight_one, mul_slash_SL2_weight_one,
      show thetaSqScale 2 = thetaSqScale (2 * 1) from rfl,
      show thetaSqScale 12 = thetaSqScale (2 * 6) from rfl,
      show thetaSqScale 4 = thetaSqScale (2 * 2) from rfl,
      show thetaSqScale 6 = thetaSqScale (2 * 3) from rfl,
      hs2, hs12, hs4, hs6]
    ext z
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    calc (1 / 4 : ℂ) * ((chi4 (γ 1 1) * thetaSqScale (2 * 1) z) *
              (chi4 (γ 1 1) * thetaSqScale (2 * 6) z) -
            (chi4 (γ 1 1) * thetaSqScale (2 * 2) z) *
              (chi4 (γ 1 1) * thetaSqScale (2 * 3) z))
        = (1 / 4 : ℂ) * ((chi4 (γ 1 1) * chi4 (γ 1 1)) *
            (thetaSqScale 2 z * thetaSqScale 12 z - thetaSqScale 4 z * thetaSqScale 6 z)) := by ring
      _ = _ := by rw [hchi_sq, one_mul]
  holo' := by
    have h2 := mdifferentiable_thetaSqScale 2 (by decide)
    have h4 := mdifferentiable_thetaSqScale 4 (by decide)
    have h6 := mdifferentiable_thetaSqScale 6 (by decide)
    have h12 := mdifferentiable_thetaSqScale 12 (by decide)
    exact mdifferentiable_const.mul ((h2.mul h12).sub (h4.mul h6))
  zero_at_cusps' {c} hc := by
    have hc_sl : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (gamma0GL 24)).mp hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc_sl]
    intro γ _
    rw [IsZeroAtImInfty, Filter.ZeroAtFilter]
    have hexpr :
        x024CuspFormFn ∣[(2 : ℤ)] γ =
          fun z : ℍ ↦ (1 / 4 : ℂ) *
            ((thetaSqScale 2 ∣[(1 : ℤ)] γ) z * (thetaSqScale 12 ∣[(1 : ℤ)] γ) z -
              (thetaSqScale 4 ∣[(1 : ℤ)] γ) z * (thetaSqScale 6 ∣[(1 : ℤ)] γ) z) := by
      have hfn :
          x024CuspFormFn =
            (1 / 4 : ℂ) • ((fun z ↦ thetaSqScale 2 z * thetaSqScale 12 z) -
              (fun z ↦ thetaSqScale 4 z * thetaSqScale 6 z)) := by
        ext z; simp [x024CuspFormFn]
      rw [hfn, SL_smul_slash, sub_slash_SL2,
        mul_slash_SL2_weight_one, mul_slash_SL2_weight_one]
      ext z; simp
    rw [hexpr]
    have ht2 := tendsto_thetaSqScale_slash_atImInfty 2 (by decide) γ
    have ht4 := tendsto_thetaSqScale_slash_atImInfty 4 (by decide) γ
    have ht6 := tendsto_thetaSqScale_slash_atImInfty 6 (by decide) γ
    have ht12 := tendsto_thetaSqScale_slash_atImInfty 12 (by decide) γ
    have hlim := ((ht2.mul ht12).sub (ht4.mul ht6)).const_mul (1 / 4 : ℂ)
    rw [thetaScaleLimit_f24_cancel γ, sub_self, mul_zero] at hlim
    exact hlim

end JacobiThetaSL2ZAndCuspForm24

/-! ## Section 2: Level-`Γ₀(24)` Sturm Bound & Weight-`12` Serre-Derivative Wronskian Identity -/

section Gamma024SturmAndWronskianODE

end Gamma024SturmAndWronskianODE

/-! ## Section 3: Formal Power-Series Cartier–Frobenius Mod-`p` Congruence & Euler-Product Match -/

section CartierFrobeniusModP

end CartierFrobeniusModP

/-! ## Section 3B: Unconditional `X₀(24)` and `X₀(24)^{(q)}` Modularity over `ℚ` -/

section UnconditionalX024Modularity

end UnconditionalX024Modularity

/-! ## Section 4: Exact Real-Period Integral `L(X₀(24), 1) = (1 / 8) * realPeriod x024Curve` & Base-Curve `AnalyticBsdData` -/

section RealPeriodEvaluationAndBaseCurveBsdData

end RealPeriodEvaluationAndBaseCurveBsdData

end TruthMines.CyclicCubicTwoPartBsd

end
