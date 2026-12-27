module

public import TruthMines.Results.WeakSemiregularityObstruction.PPAVPeriodFamily
public import TruthMines.Core.Geometry.Hodge.ComplexTori.AppellHumbert
public import TruthMines.Core.Geometry.Hodge.ChernWeil.BundleChernOperations
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Native Rank-`4` Jacobi-Theta Kernel Bundle `E₀` on Principally Polarized Abelian `g`-Folds

Constructs the untwisted rank-`4` native holomorphic vector bundle
`ppavWitnessBundle g hg` (`g ≥ 3`) on `Y₀(g) = ComplexTorus (ppavPeriodData g).L₀` realizing
`E₀ = Φ_𝒫(ν_* L) ⊗ Θ` on the foundational principally polarized abelian threefold
`Y₀ = (T³ / K)^hat` (and its pullback along `ppavTorusProj hg` for `g ≥ 3`), via:
1. the `2 P` central lattice coordinate isomorphism `ppavZCoord : AbelianCover 3 →L[ℂ] AbelianCover 3`
   identifying `(ppavPeriodData 3).L₀` with `(2 P) ℤ³ ⊕ i (2 Q) ℤ³ ⊂ ℤ[i]³`,
2. a unified 1D weighted Jacobi theta engine (`weightedTheta`, `stdTheta`) and five exact
   Cauchy-product bilinear identities via `parityGridEquiv` with zero contour integrals or
   numerical approximations,
3. the `6 × 10` entire holomorphic matrix `ppavG0 : AbelianCover 3 → Matrix (Fin 6) (Fin 10) ℂ`
   and an algebraic 4-case block Wronskian proof of `ppavG0_surjective` across all `z ∈ ℂ³`,
4. the exact unitary-character & Appell–Humbert cocycles `ppavJTilde10` and `ppavJTilde6`
   satisfying `ppavG0 (ppavZCoord (y + l)) * ppavJTilde10 l y = ppavJTilde6 l y * ppavG0 (ppavZCoord y)`
   and determinant triviality `(ppavJTilde10 l y).det = (ppavJTilde6 l y).det`, and
5. the augmented `10 × 10` inverse-column local holomorphic kernel frames gluing
   `ppavBundleCore g hg` and `ppavWitnessBundle g hg` with all holomorphic, realified smooth, and
   `WeightedBundleCharts` instances required by `Statement.lean`.
-/

@[expose] public section

namespace TruthMines.Results.WeakSemiregularityObstruction

open Complex Set Filter Bundle
open scoped BigOperators ContDiff Manifold Matrix Topology
open TruthMines.Core.Geometry.Hodge

noncomputable section

/-! ### 1. Central lattice `PrincipalMarking` coordinates and the `2 P` Gaussian transform -/

/-- Canonical integral symplectic basis of the central period lattice `(ppavPeriodData 3).L₀`. -/
def ppavBasis0 : Module.Basis (Fin 3 ⊕ Fin 3) ℤ (ppavPeriodData 3).L₀ :=
  ((ppavPeriodData 3).marking 0).basis

/-- Real-period (`a_i`) integer coordinate vector `p(l) ∈ ℤ³` of `l ∈ (ppavPeriodData 3).L₀`. -/
def ppavLatticeP (l : (ppavPeriodData 3).L₀) (i : Fin 3) : ℤ :=
  ppavBasis0.repr l (Sum.inl i)

/-- Imaginary-period (`b_j`) integer coordinate vector `q(l) ∈ ℤ³` of `l ∈ (ppavPeriodData 3).L₀`. -/
def ppavLatticeQ (l : (ppavPeriodData 3).L₀) (j : Fin 3) : ℤ :=
  ppavBasis0.repr l (Sum.inr j)

@[simp] theorem ppavLatticeP_zero : ppavLatticeP 0 = 0 := by
  funext i; simp [ppavLatticeP]

@[simp] theorem ppavLatticeQ_zero : ppavLatticeQ 0 = 0 := by
  funext j; simp [ppavLatticeQ]

theorem ppavLatticeP_add (l₁ l₂ : (ppavPeriodData 3).L₀) :
    ppavLatticeP (l₁ + l₂) = ppavLatticeP l₁ + ppavLatticeP l₂ := by
  funext i; simp [ppavLatticeP]

theorem ppavLatticeQ_add (l₁ l₂ : (ppavPeriodData 3).L₀) :
    ppavLatticeQ (l₁ + l₂) = ppavLatticeQ l₁ + ppavLatticeQ l₂ := by
  funext j; simp [ppavLatticeQ]

theorem ppavZero_mem_base3 : (0 : ℂ) ∈ (ppavPeriodData 3).base :=
  Metric.mem_ball_self ppavRadius_pos

theorem ppavL0_val_eq (l : (ppavPeriodData 3).L₀) (i : Fin 3) :
    l.val i = (ppavLatticeP l i : ℂ) +
      (∑ j : Fin 3, (ppavImZero3 i j : ℂ) * (ppavLatticeQ l j : ℂ)) * Complex.I := by
  have hl : l = ∑ s : Fin 3 ⊕ Fin 3, ppavBasis0.repr l s • ppavBasis0 s :=
    (ppavBasis0.sum_repr l).symm
  have hval : l.val i =
      ∑ s : Fin 3 ⊕ Fin 3, (ppavBasis0.repr l s : ℂ) * (ppavBasis0 s).val i := by
    conv_lhs => rw [hl]
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, zsmul_eq_mul]
  rw [hval, Fintype.sum_sum_type]
  have ha : ∑ k : Fin 3, (ppavBasis0.repr l (Sum.inl k) : ℂ) * (ppavBasis0 (Sum.inl k)).val i =
      (ppavLatticeP l i : ℂ) := by
    have hmark_a : ∀ k : Fin 3, (ppavBasis0 (Sum.inl k)).val = Pi.single k (1 : ℂ) :=
      fun k => (ppavPeriodData 3).marking_a 0 ppavZero_mem_base3 k
    simp_rw [hmark_a]
    rw [Finset.sum_eq_single i]
    · simp [ppavLatticeP]
    · intro k _ hk; simp [Pi.single_eq_of_ne (Ne.symm hk)]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hb : ∑ j : Fin 3, (ppavBasis0.repr l (Sum.inr j) : ℂ) * (ppavBasis0 (Sum.inr j)).val i =
      (∑ j : Fin 3, (ppavImZero3 i j : ℂ) * (ppavLatticeQ l j : ℂ)) * Complex.I := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmark_b : (ppavBasis0 (Sum.inr j)).val i = (ppavPeriodData 3).Ω 0 i j :=
      (ppavPeriodData 3).marking_b 0 ppavZero_mem_base3 j i
    have hΩ0 : (ppavPeriodData 3).Ω 0 i j = (ppavImZero3 i j : ℂ) * Complex.I := by
      change ppavOmega 3 0 i j = (ppavImZero3 i j : ℂ) * Complex.I
      rw [ppavOmega_zero 3]
      fin_cases i <;> fin_cases j <;>
        simp [ppavImBase, ppavImZero, ppavImZero3] <;> ring
    rw [hmark_b, hΩ0]
    dsimp only [ppavLatticeQ]
    ring
  rw [ha, hb]

/-- Integral matrix `2 P = [[1, 0, 0], [1, 1, 0], [0, 1, 2]]`. -/
def ppavTwoPInt : Matrix (Fin 3) (Fin 3) ℤ :=
  !![(1 : ℤ), 0, 0;
      1,      1, 0;
      0,      1, 2]

/-- Integral matrix `2 Q = P⁻ᵀ = [[2, -2, 1], [0, 2, -1], [0, 0, 1]]`. -/
def ppavTwoQInt : Matrix (Fin 3) (Fin 3) ℤ :=
  !![(2 : ℤ), -2,  1;
      0,       2, -1;
      0,       0,  1]

/-- Complex matrix `2 P`. -/
def ppavTwoP : Matrix (Fin 3) (Fin 3) ℂ :=
  ppavTwoPInt.map Int.cast

theorem ppavTwoP_mul_imZero3 :
    ppavTwoP * (ppavImZero3.map Complex.ofReal) = ppavTwoQInt.map Int.cast := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ppavTwoP, ppavTwoPInt, ppavImZero3, ppavTwoQInt, Matrix.mul_apply,
      Fin.sum_univ_three]

/-- Continuous `ℂ`-linear coordinate transform `z = (2 P) y` on `AbelianCover 3`. -/
def ppavZCoord : AbelianCover 3 →L[ℂ] AbelianCover 3 :=
  (Matrix.toLin' ppavTwoP).toContinuousLinearMap

theorem ppavZCoord_apply (y : AbelianCover 3) :
    ppavZCoord y = ppavTwoP *ᵥ y := rfl

theorem contDiff_ppavZCoord : ContDiff ℂ ∞ ppavZCoord :=
  ppavZCoord.contDiff

/-- Real Gaussian integer coordinate `m(l) = (2 P) p(l) ∈ ℤ³`. -/
def ppavLatticeM (l : (ppavPeriodData 3).L₀) : Fin 3 → ℤ :=
  ppavTwoPInt *ᵥ ppavLatticeP l

/-- Imaginary Gaussian integer coordinate `s(l) = (2 Q) q(l) ∈ ℤ³`. -/
def ppavLatticeS (l : (ppavPeriodData 3).L₀) : Fin 3 → ℤ :=
  ppavTwoQInt *ᵥ ppavLatticeQ l

@[simp] theorem ppavLatticeM_zero : ppavLatticeM 0 = 0 := by
  simp [ppavLatticeM]

@[simp] theorem ppavLatticeS_zero : ppavLatticeS 0 = 0 := by
  simp [ppavLatticeS]

theorem ppavLatticeM_add (l₁ l₂ : (ppavPeriodData 3).L₀) :
    ppavLatticeM (l₁ + l₂) = ppavLatticeM l₁ + ppavLatticeM l₂ := by
  rw [ppavLatticeM, ppavLatticeP_add, Matrix.mulVec_add]; rfl

theorem ppavLatticeS_add (l₁ l₂ : (ppavPeriodData 3).L₀) :
    ppavLatticeS (l₁ + l₂) = ppavLatticeS l₁ + ppavLatticeS l₂ := by
  rw [ppavLatticeS, ppavLatticeQ_add, Matrix.mulVec_add]; rfl

theorem ppavZCoord_L0 (l : (ppavPeriodData 3).L₀) (i : Fin 3) :
    ppavZCoord l.val i =
      (ppavLatticeM l i : ℂ) + (ppavLatticeS l i : ℂ) * Complex.I := by
  rw [ppavZCoord_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ppavL0_val_eq,
    ppavLatticeM, ppavLatticeS]
  fin_cases i <;>
    simp [ppavTwoP, ppavTwoPInt, ppavTwoQInt, ppavImZero3] <;>
    ring

/-- Symplectic evenness `(2 Q q₁) · (2 P p₂) = 2 (q₁ · p₂)` for all `l₁, l₂ ∈ L₀(3)`. -/
theorem ppavLatticeS_dot_M_eq_two_mul (l₁ l₂ : (ppavPeriodData 3).L₀) :
    ∑ i : Fin 3, ppavLatticeS l₁ i * ppavLatticeM l₂ i =
      2 * ∑ i : Fin 3, ppavLatticeQ l₁ i * ppavLatticeP l₂ i := by
  simp only [ppavLatticeS, ppavLatticeM, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    ppavTwoPInt, ppavTwoQInt, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-! ### 2. Unified 1D weighted Jacobi theta engine and `ContDiff ℂ ∞` regularity -/

/-- `k`-th Gaussian Fourier mode `exp(-a π k² + 2 π i k z)` (`a > 0`, `z ∈ ℂ`, `k ∈ ℤ`). -/
def stdThetaTerm (a : ℝ) (z : ℂ) (k : ℤ) : ℂ :=
  Complex.exp (-(a : ℂ) * (Real.pi : ℂ) * (k : ℂ) ^ 2 +
    2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z)

/-- `z`-derivative of `stdThetaTerm a z k`. -/
def stdThetaDerivTerm (a : ℝ) (z : ℂ) (k : ℤ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * stdThetaTerm a z k

/-- Weighted 1D theta series `∑_{k ∈ ℤ} c(k) exp(-a π k² + 2 π i k z)`. -/
def weightedTheta (a : ℝ) (c : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℤ, c k * stdThetaTerm a z k

/-- Standard 1D theta series `∑_{k ∈ ℤ} exp(-a π k² + 2 π i k z)`. -/
def stdTheta (a : ℝ) (z : ℂ) : ℂ :=
  weightedTheta a (fun _ => 1) z

theorem stdTheta_eq_tsum (a : ℝ) (z : ℂ) :
    stdTheta a z = ∑' k : ℤ, stdThetaTerm a z k := by
  simp [stdTheta, weightedTheta]

theorem hasDerivAt_weightedThetaTerm (a : ℝ) (c : ℤ → ℂ) (k : ℤ) (z : ℂ) :
    HasDerivAt (fun w => c k * stdThetaTerm a w k) (c k * stdThetaDerivTerm a z k) z := by
  unfold stdThetaDerivTerm
  let c₀ : ℂ := -(a : ℂ) * (Real.pi : ℂ) * (k : ℂ) ^ 2
  let c₁ : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
  have hlin : HasDerivAt (fun w : ℂ => c₀ + c₁ * w) c₁ z := by
    simpa using ((hasDerivAt_id z).const_mul c₁).const_add c₀
  have hcexp : HasDerivAt (fun w => c k * stdThetaTerm a w k) (c k * (stdThetaTerm a z k * c₁)) z := by
    simpa only [stdThetaTerm, c₀, c₁, mul_assoc] using (hlin.cexp).const_mul (c k)
  convert hcexp using 1
  dsimp only [c₁]
  ring

theorem summable_int_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℤ => r ^ k.natAbs) := by
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  let f2 : ℕ ⊕ ℕ → ℝ := fun s => Sum.casesOn s (fun n => r ^ n) (fun n => r ^ n)
  have hsum_nat : Summable f2 := Summable.sum (f := f2) hgeom hgeom
  let inj : ℤ → ℕ ⊕ ℕ := fun k => if 0 ≤ k then Sum.inl k.natAbs else Sum.inr k.natAbs
  have hinj : Function.Injective inj := by
    intro x y hxy
    dsimp only [inj] at hxy
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · simp only [hx, hy, ↓reduceIte, Sum.inl.injEq] at hxy; omega
    · simp only [hx, hy, ↓reduceIte, reduceCtorEq] at hxy
    · simp only [hx, hy, ↓reduceIte, reduceCtorEq] at hxy
    · simp only [hx, hy, ↓reduceIte, Sum.inr.injEq] at hxy; omega
  refine (hsum_nat.comp_injective hinj).congr fun k => ?_
  dsimp only [Function.comp_apply, inj, f2]
  by_cases hk : 0 ≤ k <;> simp [hk]

theorem summable_thetaMajorant {a : ℝ} (ha : 0 < a) (B : ℝ) :
    Summable (fun k : ℤ =>
      ((k.natAbs : ℝ) + 1) * Real.exp (-a * Real.pi * (k : ℝ) ^ 2 + B * (k.natAbs : ℝ))) := by
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have ha_pi : 0 < a * Real.pi := mul_pos ha Real.pi_pos
  let r : ℝ := Real.exp (-(a * Real.pi / 4))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  let M : ℝ := (|B| + 2) ^ 2 / (a * Real.pi) + 2
  have hgeom : Summable (fun k : ℤ => Real.exp M * r ^ k.natAbs) :=
    (summable_int_geometric hr0 hr1).mul_left (Real.exp M)
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (by positivity) (Real.exp_pos _).le)
    (fun k => ?_) hgeom
  let m : ℝ := (k.natAbs : ℝ)
  have hm_nn : 0 ≤ m := Nat.cast_nonneg _
  have hm_sq : (k : ℝ) ^ 2 = m ^ 2 := by
    dsimp only [m]
    rw [← sq_abs (k : ℝ)]
    have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
  have hw_le : m + 1 ≤ Real.exp (m + 1) := by linarith [Real.add_one_le_exp (m + 1)]
  have hBm : B * m ≤ |B| * m := mul_le_mul_of_nonneg_right (le_abs_self B) hm_nn
  have hm_le_sq : m ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos k.natAbs with hk0 | hkpos
    · dsimp only [m]; rw [hk0]; norm_num
    · have hk1 : (1 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hkpos
      nlinarith
  have hquad1 : -(a * Real.pi / 2) * m ^ 2 + (|B| + 1) * m ≤ (|B| + 2) ^ 2 / (a * Real.pi) := by
    have hsq : 0 ≤ (a * Real.pi * m - (|B| + 1)) ^ 2 := sq_nonneg _
    have hden : 0 < 2 * (a * Real.pi) := by linarith
    rw [le_div_iff₀ ha_pi]
    have hle : (|B| + 1) ^ 2 ≤ 2 * (|B| + 2) ^ 2 := by nlinarith [abs_nonneg B]
    nlinarith
  have hquad2 : -(a * Real.pi / 2) * m ^ 2 ≤ -(a * Real.pi / 4) * m := by
    have h1 : (a * Real.pi / 4) * m ≤ (a * Real.pi / 2) * m ^ 2 := by nlinarith
    linarith
  calc (m + 1) * Real.exp (-a * Real.pi * (k : ℝ) ^ 2 + B * m)
      ≤ Real.exp (m + 1) * Real.exp (-a * Real.pi * m ^ 2 + |B| * m) := by
        rw [hm_sq]
        exact mul_le_mul hw_le (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
          (Real.exp_pos _).le
    _ = Real.exp (1 - a * Real.pi * m ^ 2 + (|B| + 1) * m) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (M - (a * Real.pi / 4) * m) := by
        apply Real.exp_le_exp.2
        dsimp only [M]
        linarith
    _ = Real.exp M * r ^ k.natAbs := by
        dsimp only [r, m]
        rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]
        congr 2; ring

theorem norm_stdThetaTerm_le (a : ℝ) (z : ℂ) (k : ℤ) :
    ‖stdThetaTerm a z k‖ ≤
      Real.exp (-a * Real.pi * (k : ℝ) ^ 2 + (2 * Real.pi * ‖z‖) * (k.natAbs : ℝ)) := by
  unfold stdThetaTerm
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hre : (-(a : ℂ) * (Real.pi : ℂ) * (k : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z).re =
      -a * Real.pi * (k : ℝ) ^ 2 - 2 * Real.pi * (k : ℝ) * z.im := by
    have hval : -(a : ℂ) * (Real.pi : ℂ) * (k : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z =
        ((-a * Real.pi * (k : ℝ) ^ 2 - 2 * Real.pi * (k : ℝ) * z.im : ℝ) : ℂ) +
        ((2 * Real.pi * (k : ℝ) * z.re : ℝ) : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im z]
      push_cast
      linear_combination (2 * (Real.pi : ℂ) * (k : ℂ) * (z.im : ℂ)) * Complex.I_mul_I
    rw [hval, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre]
  have habs_k : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h1 : -((k : ℝ) * z.im) ≤ (k.natAbs : ℝ) * ‖z‖ := by
    calc -((k : ℝ) * z.im) ≤ |(k : ℝ) * z.im| := neg_le_abs _
      _ = |(k : ℝ)| * |z.im| := abs_mul _ _
      _ ≤ (k.natAbs : ℝ) * ‖z‖ := by
        rw [habs_k]
        exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (Nat.cast_nonneg _)
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  nlinarith

theorem summable_norm_weightedThetaTerm {a : ℝ} (ha : 0 < a) {c : ℤ → ℂ}
    (hc : ∀ k, ‖c k‖ ≤ 1) (z : ℂ) :
    Summable (fun k : ℤ => ‖c k * stdThetaTerm a z k‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_thetaMajorant ha (2 * Real.pi * ‖z‖))
  rw [norm_mul]
  have h1 : ‖c k‖ * ‖stdThetaTerm a z k‖ ≤ 1 * ‖stdThetaTerm a z k‖ :=
    mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _)
  have h2 : (1 : ℝ) ≤ (k.natAbs : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (k.natAbs : ℝ) := Nat.cast_nonneg _
    linarith
  have h3 : 1 * ‖stdThetaTerm a z k‖ ≤
      1 * Real.exp (-a * Real.pi * (k : ℝ) ^ 2 + (2 * Real.pi * ‖z‖) * (k.natAbs : ℝ)) :=
    mul_le_mul_of_nonneg_left (norm_stdThetaTerm_le a z k) zero_le_one
  calc ‖c k‖ * ‖stdThetaTerm a z k‖
      ≤ 1 * Real.exp (-a * Real.pi * (k : ℝ) ^ 2 + (2 * Real.pi * ‖z‖) * (k.natAbs : ℝ)) :=
        h1.trans h3
    _ ≤ ((k.natAbs : ℝ) + 1) *
          Real.exp (-a * Real.pi * (k : ℝ) ^ 2 + (2 * Real.pi * ‖z‖) * (k.natAbs : ℝ)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

theorem summable_weightedThetaTerm {a : ℝ} (ha : 0 < a) {c : ℤ → ℂ}
    (hc : ∀ k, ‖c k‖ ≤ 1) (z : ℂ) :
    Summable (fun k : ℤ => c k * stdThetaTerm a z k) :=
  (summable_norm_weightedThetaTerm ha hc z).of_norm

theorem summable_stdThetaTerm {a : ℝ} (ha : 0 < a) (z : ℂ) :
    Summable (fun k : ℤ => stdThetaTerm a z k) := by
  simpa using summable_weightedThetaTerm ha (c := fun _ => (1 : ℂ)) (fun _ => by simp) z

theorem hasDerivAt_weightedTheta {a : ℝ} (ha : 0 < a) {c : ℤ → ℂ}
    (hc : ∀ k, ‖c k‖ ≤ 1) (z₀ : ℂ) :
    HasDerivAt (weightedTheta a c) (∑' k : ℤ, c k * stdThetaDerivTerm a z₀ k) z₀ := by
  let B : ℝ := 2 * Real.pi * (‖z₀‖ + 1)
  let u : ℤ → ℝ := fun k => (2 * Real.pi) *
    (((k.natAbs : ℝ) + 1) * Real.exp (-a * Real.pi * (k : ℝ) ^ 2 + B * (k.natAbs : ℝ)))
  have hu : Summable u := (summable_thetaMajorant ha B).mul_left (2 * Real.pi)
  refine hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball z₀ 1).isPreconnected
    (fun k y _ => hasDerivAt_weightedThetaTerm a c k y) (fun k y hy => ?_)
    (Metric.mem_ball_self zero_lt_one) (summable_weightedThetaTerm ha hc z₀)
    (Metric.mem_ball_self zero_lt_one)
  have hy_norm : ‖y‖ ≤ ‖z₀‖ + 1 := by
    have hd : ‖y - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hy
    calc ‖y‖ = ‖(y - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ ‖z₀‖ + 1 := by linarith
  unfold stdThetaDerivTerm
  have hnorm_coeff : ‖2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)‖ =
      2 * Real.pi * (k.natAbs : ℝ) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
    have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
  rw [norm_mul, norm_mul, hnorm_coeff]
  have hck : ‖c k‖ ≤ 1 := hc k
  have hterm := norm_stdThetaTerm_le a y k
  have hexp_le : Real.exp (-a * Real.pi * (k : ℝ) ^ 2 + (2 * Real.pi * ‖y‖) * (k.natAbs : ℝ)) ≤
      Real.exp (-a * Real.pi * (k : ℝ) ^ 2 + B * (k.natAbs : ℝ)) := by
    apply Real.exp_le_exp.2
    have hB : 2 * Real.pi * ‖y‖ ≤ B := mul_le_mul_of_nonneg_left hy_norm (by positivity)
    have hprod := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg k.natAbs)
    linarith
  have hm_le : (k.natAbs : ℝ) ≤ (k.natAbs : ℝ) + 1 := by linarith
  dsimp only [u]
  calc ‖c k‖ * (2 * Real.pi * (k.natAbs : ℝ) * ‖stdThetaTerm a y k‖)
      ≤ 1 * (2 * Real.pi * (k.natAbs : ℝ) * ‖stdThetaTerm a y k‖) :=
        mul_le_mul_of_nonneg_right hck (by positivity)
    _ = (2 * Real.pi) * ((k.natAbs : ℝ) * ‖stdThetaTerm a y k‖) := by ring
    _ ≤ (2 * Real.pi) *
          (((k.natAbs : ℝ) + 1) * Real.exp (-a * Real.pi * (k : ℝ) ^ 2 + B * (k.natAbs : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hm_le (hterm.trans hexp_le) (norm_nonneg _) (by positivity))
          (by positivity)

theorem contDiff_weightedTheta {a : ℝ} (ha : 0 < a) {c : ℤ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) :
    ContDiff ℂ ∞ (weightedTheta a c) :=
  Differentiable.contDiff fun z => (hasDerivAt_weightedTheta ha hc z).differentiableAt

theorem contDiff_stdTheta {a : ℝ} (ha : 0 < a) : ContDiff ℂ ∞ (stdTheta a) :=
  contDiff_weightedTheta ha (fun _ => by simp)

theorem stdTheta_neg (a : ℝ) (z : ℂ) : stdTheta a (-z) = stdTheta a z := by
  rw [stdTheta_eq_tsum, stdTheta_eq_tsum, ← Equiv.tsum_eq (Equiv.neg ℤ)]
  refine tsum_congr fun k => ?_
  simp only [Equiv.neg_apply, stdThetaTerm, Int.cast_neg]
  congr 1; ring

theorem stdTheta_add_int (a : ℝ) (z : ℂ) (m : ℤ) :
    stdTheta a (z + (m : ℂ)) = stdTheta a z := by
  rw [stdTheta_eq_tsum, stdTheta_eq_tsum]
  refine tsum_congr fun k => ?_
  unfold stdThetaTerm
  have hexp : -(a : ℂ) * (Real.pi : ℂ) * (k : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (z + (m : ℂ)) =
      (-(a : ℂ) * (Real.pi : ℂ) * (k : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z) +
      ((k * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem stdTheta_add_one (a : ℝ) (z : ℂ) : stdTheta a (z + 1) = stdTheta a z := by
  simpa using stdTheta_add_int a z 1

theorem stdTheta_quasi_period {a : ℝ} (_ha : 0 < a) (z : ℂ) (s : ℤ) :
    stdTheta a (z + (a : ℂ) * (s : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * (Real.pi : ℂ) * (s : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * z) * stdTheta a z := by
  rw [stdTheta_eq_tsum, stdTheta_eq_tsum, ← tsum_mul_left,
    ← Equiv.tsum_eq (Equiv.addRight (-s))]
  refine tsum_congr fun k => ?_
  simp only [Equiv.coe_addRight, stdThetaTerm]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (2 * (Real.pi : ℂ) * ((k : ℂ) - (s : ℂ)) * (a : ℂ) * (s : ℂ)) * hI2

theorem star_stdTheta (a : ℝ) (z : ℂ) :
    star (stdTheta a z) = stdTheta a (star z) := by
  rw [stdTheta_eq_tsum, stdTheta_eq_tsum]
  change (starRingEnd ℂ) (∑' k : ℤ, stdThetaTerm a z k) = ∑' k : ℤ, stdThetaTerm a (star z) k
  rw [Complex.conj_tsum, ← Equiv.tsum_eq (Equiv.neg ℤ)]
  refine tsum_congr fun k => ?_
  simp only [Equiv.neg_apply, stdThetaTerm]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_add, map_neg, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_ofNat, Int.cast_neg]
  change -(a : ℂ) * (Real.pi : ℂ) * (-(k : ℂ)) ^ 2 +
      2 * (Real.pi : ℂ) * (-Complex.I) * (-(k : ℂ)) * star z =
    -(a : ℂ) * (Real.pi : ℂ) * (k : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * star z
  ring

/-! ### 2b. Real and imaginary axis positivity & level-1/level-2 Jacobi specializations -/

/-- Constructor bijection `ℕ ⊕ ℕ ≃ ℤ` (`inl n ↦ n`, `inr n ↦ -(n + 1)`). -/
def intNatSumEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl n => Int.ofNat n
    | Sum.inr n => Int.negSucc n
  invFun
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  left_inv x := by rcases x with n | n <;> rfl
  right_inv k := by rcases k with n | n <;> rfl

theorem tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    (∑' k : ℤ, f k) =
      f 0 + ((∑' n : ℕ, f ((n : ℤ) + 1)) + (∑' n : ℕ, f (-((n : ℤ) + 1)))) := by
  rw [← Equiv.tsum_eq intNatSumEquiv f]
  have h1 : Summable (fun n : ℕ => f (Int.ofNat n)) :=
    hf.comp_injective (intNatSumEquiv.injective.comp Sum.inl_injective)
  have h2 : Summable (fun n : ℕ => f (Int.negSucc n)) :=
    hf.comp_injective (intNatSumEquiv.injective.comp Sum.inr_injective)
  have hsum_lr : (∑' s : ℕ ⊕ ℕ, f (intNatSumEquiv s)) =
      (∑' n : ℕ, f (Int.ofNat n)) + (∑' n : ℕ, f (Int.negSucc n)) :=
    Summable.tsum_sum (f := f ∘ intNatSumEquiv) h1 h2
  rw [hsum_lr, h1.tsum_eq_zero_add]
  have h0 : Int.ofNat 0 = (0 : ℤ) := rfl
  have hpos : (fun n : ℕ => f (Int.ofNat (n + 1))) = fun n : ℕ => f ((n : ℤ) + 1) :=
    funext fun n => by simp [Int.ofNat_eq_natCast]
  have hneg : (fun n : ℕ => f (Int.negSucc n)) = fun n : ℕ => f (-((n : ℤ) + 1)) :=
    funext fun n => by
      have : Int.negSucc n = -((n : ℤ) + 1) := by omega
      rw [this]
  rw [h0, hpos, hneg, add_assoc]

theorem stdTheta_im_re_ge_one {a : ℝ} (ha : 0 < a) (y : ℝ) :
    1 ≤ (stdTheta a ((y : ℂ) * Complex.I)).re := by
  rw [stdTheta_eq_tsum]
  have hsum : Summable (fun k : ℤ => stdThetaTerm a ((y : ℂ) * Complex.I) k) :=
    summable_stdThetaTerm ha _
  rw [Complex.re_tsum hsum]
  have hsumR : Summable (fun k : ℤ => (stdThetaTerm a ((y : ℂ) * Complex.I) k).re) :=
    Complex.reCLM.summable hsum
  have hterm : ∀ k : ℤ, (stdThetaTerm a ((y : ℂ) * Complex.I) k).re =
      Real.exp (-a * Real.pi * (k : ℝ) ^ 2 - 2 * Real.pi * (k : ℝ) * y) := by
    intro k
    unfold stdThetaTerm
    have hexp : -(a : ℂ) * (Real.pi : ℂ) * (k : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((y : ℂ) * Complex.I) =
        ((-a * Real.pi * (k : ℝ) ^ 2 - 2 * Real.pi * (k : ℝ) * y : ℝ) : ℂ) := by
      push_cast
      linear_combination (2 * (Real.pi : ℂ) * (k : ℂ) * (y : ℂ)) * Complex.I_mul_I
    rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [tsum_int_split hsumR, hterm 0]
  have h0 : Real.exp (-a * Real.pi * ((0 : ℤ) : ℝ) ^ 2 - 2 * Real.pi * ((0 : ℤ) : ℝ) * y) = 1 := by
    simp
  rw [h0]
  have hpos1 : 0 ≤ ∑' n : ℕ, (stdThetaTerm a ((y : ℂ) * Complex.I) ((n : ℤ) + 1)).re :=
    tsum_nonneg fun n => by rw [hterm]; exact (Real.exp_pos _).le
  have hpos2 : 0 ≤ ∑' n : ℕ, (stdThetaTerm a ((y : ℂ) * Complex.I) (-((n : ℤ) + 1))).re :=
    tsum_nonneg fun n => by rw [hterm]; exact (Real.exp_pos _).le
  linarith

theorem stdTheta_im_ne_zero {a : ℝ} (ha : 0 < a) (y : ℝ) :
    stdTheta a ((y : ℂ) * Complex.I) ≠ 0 := by
  intro h0
  have h := stdTheta_im_re_ge_one ha y
  rw [h0, Complex.zero_re] at h
  linarith

theorem exp_neg_one_le : Real.exp (-1 : ℝ) ≤ 256 / 625 := by
  have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
    have := Real.add_one_le_exp (1 / 4 : ℝ)
    linarith
  have hpow : ((5 / 4 : ℝ) ^ 4) ≤ (Real.exp (1 / 4)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h1 4
  have hexp4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h625 : (625 / 256 : ℝ) ≤ Real.exp 1 := by
    calc (625 / 256 : ℝ) = (5 / 4 : ℝ) ^ 4 := by norm_num
      _ ≤ Real.exp 1 := hexp4 ▸ hpow
  rw [Real.exp_neg]
  calc (Real.exp (1 : ℝ))⁻¹ ≤ (625 / 256 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) h625
    _ = 256 / 625 := by norm_num

theorem stdTheta_re_pos {a : ℝ} (ha : 1 / 2 ≤ a) (x : ℝ) :
    0 < (stdTheta a (x : ℂ)).re := by
  have ha_pos : 0 < a := by linarith
  rw [stdTheta_eq_tsum]
  have hsum : Summable (fun k : ℤ => stdThetaTerm a (x : ℂ) k) :=
    summable_stdThetaTerm ha_pos _
  rw [Complex.re_tsum hsum]
  have hsumR : Summable (fun k : ℤ => (stdThetaTerm a (x : ℂ) k).re) :=
    Complex.reCLM.summable hsum
  rw [tsum_int_split hsumR]
  have h0 : (stdThetaTerm a (x : ℂ) 0).re = 1 := by simp [stdThetaTerm]
  rw [h0]
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  let maj : ℕ → ℝ := fun n => (1 / 5 : ℝ) ^ (n + 1) + if n = 0 then (21 / 100 : ℝ) else 0
  have hgeom : Summable (fun n : ℕ => (1 / 5 : ℝ) ^ (n + 1)) := by
    have hg : Summable (fun n : ℕ => (1 / 5 : ℝ) * (1 / 5 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 5)
    exact hg.congr fun n => by ring
  have hite : Summable (fun n : ℕ => if n = 0 then (21 / 100 : ℝ) else 0) :=
    hasSum_ite_eq (0 : ℕ) (21 / 100 : ℝ) |>.summable
  have hmaj_sum : Summable maj := hgeom.add hite
  have hmaj_val : (∑' n : ℕ, maj n) = 46 / 100 := by
    dsimp only [maj]
    rw [Summable.tsum_add hgeom hite]
    have hrewrite : (fun n : ℕ => (1 / 5 : ℝ) ^ (n + 1)) =
        fun n : ℕ => (1 / 5 : ℝ) * (1 / 5 : ℝ) ^ n := funext fun n => by ring
    rw [hrewrite, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      (hasSum_ite_eq (0 : ℕ) (21 / 100 : ℝ)).tsum_eq]
    norm_num
  have hterm_bound : ∀ (n : ℕ) (k : ℤ), k.natAbs = n + 1 →
      -maj n ≤ (stdThetaTerm a (x : ℂ) k).re := by
    intro n k hk
    have hnorm : ‖stdThetaTerm a (x : ℂ) k‖ = Real.exp (-a * Real.pi * (k : ℝ) ^ 2) := by
      unfold stdThetaTerm
      rw [Complex.norm_exp]
      congr 1
      have hval : -(a : ℂ) * (Real.pi : ℂ) * (k : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) =
          ((-a * Real.pi * (k : ℝ) ^ 2 : ℝ) : ℂ) +
          ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hval, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have habs : |(k : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, hk, Int.cast_natCast]
    have hk_sq_eq : (k : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← sq_abs (k : ℝ), habs]
    have ha_pi : (1 : ℝ) ≤ a * Real.pi := by nlinarith
    have hexp_le : Real.exp (-a * Real.pi * (k : ℝ) ^ 2) ≤ maj n := by
      dsimp only [maj]
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · simp only [↓reduceIte, zero_add, pow_one]
        have h1 : -a * Real.pi * (k : ℝ) ^ 2 ≤ -1 := by
          rw [hk_sq_eq]; norm_num; linarith
        calc Real.exp (-a * Real.pi * (k : ℝ) ^ 2)
            ≤ Real.exp (-1) := Real.exp_le_exp.2 h1
          _ ≤ 256 / 625 := exp_neg_one_le
          _ ≤ 1 / 5 + 21 / 100 := by norm_num
      · have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hnpos
        rw [ite_eq_right hn_ne, add_zero]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
        have hsq2 : (2 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
          rw [hk_sq_eq]; push_cast; nlinarith
        have h1 : -a * Real.pi * (k : ℝ) ^ 2 ≤ -((n + 1 : ℕ) : ℝ) * 2 := by
          have hnn : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
          nlinarith
        have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 5 := by
          have hsq_e : Real.exp (-2 : ℝ) = (Real.exp (-1 : ℝ)) ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [hsq_e]
          calc (Real.exp (-1 : ℝ)) ^ 2 ≤ (256 / 625 : ℝ) ^ 2 :=
                pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le 2
            _ ≤ 1 / 5 := by norm_num
        calc Real.exp (-a * Real.pi * (k : ℝ) ^ 2)
            ≤ Real.exp (-((n + 1 : ℕ) : ℝ) * 2) := Real.exp_le_exp.2 h1
          _ = (Real.exp (-2 : ℝ)) ^ (n + 1) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (1 / 5 : ℝ) ^ (n + 1) :=
              pow_le_pow_left₀ (Real.exp_pos _).le hexp2 (n + 1)
    have hre_ge : -‖stdThetaTerm a (x : ℂ) k‖ ≤ (stdThetaTerm a (x : ℂ) k).re := by
      have := abs_re_le_norm (stdThetaTerm a (x : ℂ) k)
      linarith [(abs_le.mp this).1]
    linarith
  have hsum_pos : Summable (fun n : ℕ => (stdThetaTerm a (x : ℂ) ((n : ℤ) + 1)).re) :=
    hsumR.comp_injective (fun a b (h : (a : ℤ) + 1 = (b : ℤ) + 1) => by omega)
  have hsum_neg : Summable (fun n : ℕ => (stdThetaTerm a (x : ℂ) (-((n : ℤ) + 1))).re) :=
    hsumR.comp_injective (fun a b (h : -((a : ℤ) + 1) = -((b : ℤ) + 1)) => by omega)
  have hle1 : -(46 / 100 : ℝ) ≤ ∑' n : ℕ, (stdThetaTerm a (x : ℂ) ((n : ℤ) + 1)).re := by
    rw [← hmaj_val, ← tsum_neg]
    exact Summable.tsum_le_tsum (fun n => hterm_bound n ((n : ℤ) + 1) (by omega))
      hmaj_sum.neg hsum_pos
  have hle2 : -(46 / 100 : ℝ) ≤ ∑' n : ℕ, (stdThetaTerm a (x : ℂ) (-((n : ℤ) + 1))).re := by
    rw [← hmaj_val, ← tsum_neg]
    exact Summable.tsum_le_tsum (fun n => hterm_bound n (-((n : ℤ) + 1)) (by omega))
      hmaj_sum.neg hsum_neg
  linarith

theorem stdTheta_real_ne_zero {a : ℝ} (ha : 1 / 2 ≤ a) (x : ℝ) :
    stdTheta a (x : ℂ) ≠ 0 := by
  intro h0
  have h := stdTheta_re_pos ha x
  rw [h0, Complex.zero_re] at h
  linarith

/-- Jacobi `θ₃(z) = stdTheta 1 z` at `τ = i`. -/
def theta3 (z : ℂ) : ℂ := stdTheta 1 z

/-- Jacobi `θ₃(z | 2 i) = stdTheta 2 z`. -/
def theta3_2i (z : ℂ) : ℂ := stdTheta 2 z

/-- Jacobi `θ₃(z | i / 2) = stdTheta (1 / 2) z`. -/
def theta3_half (z : ℂ) : ℂ := stdTheta (1 / 2) z

/-- Jacobi `θ₂(z) = exp(-π / 4 + π i z) θ₃(z + i / 2)`. -/
def theta2 (z : ℂ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) / 4 + (Real.pi : ℂ) * Complex.I * z) *
    theta3 (z + Complex.I / 2)

/-- Jacobi `θ₁(z) = exp(-π / 4 + π i z) θ₃(z + (1 + i) / 2)`. -/
def theta1 (z : ℂ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) / 4 + (Real.pi : ℂ) * Complex.I * z) *
    theta3 (z + (1 + Complex.I) / 2)

/-- Parity-weighted weight `1 / 2` theta `F_+(z)` (`c(k) = 1` even, `+i` odd). -/
def thetaFPlus (z : ℂ) : ℂ :=
  weightedTheta (1 / 2) (fun k => if k % 2 = 0 then (1 : ℂ) else Complex.I) z

/-- Parity-weighted weight `1 / 2` theta `F_-(z)` (`c(k) = 1` even, `-i` odd). -/
def thetaFMinus (z : ℂ) : ℂ :=
  weightedTheta (1 / 2) (fun k => if k % 2 = 0 then (1 : ℂ) else -Complex.I) z

/-- Level-`1` curve component theta section `H^{(1)}(u, w) = θ₃(u + w)`. -/
def thetaH1 (u w : ℂ) : ℂ := theta3 (u + w)

/-- Level-`2` curve component theta basis `H^{(2)}_a(u, w)` (`a ∈ Fin 2`). -/
def thetaH2 (a : Fin 2) (u w : ℂ) : ℂ :=
  if a = 0 then
    theta3_2i (2 * u + w)
  else
    Complex.exp (-(Real.pi : ℂ) / 2 + 2 * (Real.pi : ℂ) * Complex.I * (u + w / 2)) *
      theta3_2i (2 * u + w + Complex.I)

theorem contDiff_theta3 : ContDiff ℂ ∞ theta3 := contDiff_stdTheta zero_lt_one
theorem contDiff_theta3_2i : ContDiff ℂ ∞ theta3_2i := contDiff_stdTheta (by norm_num)
theorem contDiff_theta3_half : ContDiff ℂ ∞ theta3_half := contDiff_stdTheta (by norm_num)

theorem contDiff_thetaH1 (u : ℂ) : ContDiff ℂ ∞ (fun w => thetaH1 u w) :=
  contDiff_theta3.comp (contDiff_const.add contDiff_id)

theorem contDiff_thetaH2 (a : Fin 2) (u : ℂ) : ContDiff ℂ ∞ (fun w => thetaH2 a u w) := by
  fin_cases a
  · change ContDiff ℂ ∞ (fun w => theta3_2i (2 * u + w))
    exact contDiff_theta3_2i.comp (contDiff_const.add contDiff_id)
  · change ContDiff ℂ ∞ (fun w =>
      Complex.exp (-(Real.pi : ℂ) / 2 + 2 * (Real.pi : ℂ) * Complex.I * (u + w / 2)) *
        theta3_2i (2 * u + w + Complex.I))
    exact (Complex.contDiff_exp.comp
      (contDiff_const.add (contDiff_const.mul (contDiff_const.add (contDiff_id.div_const 2))))).mul
      (contDiff_theta3_2i.comp ((contDiff_const.add contDiff_id).add contDiff_const))

/-- Even/odd integer decomposition `ℤ ⊕ ℤ ≃ ℤ` (`inl m ↦ 2 m`, `inr m ↦ 2 m + 1`). -/
def intEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | Sum.inl m => 2 * m
    | Sum.inr m => 2 * m + 1
  invFun k := if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr ((k - 1) / 2)
  left_inv s := by
    rcases s with m | m
    · dsimp only
      have h0 : (2 * m) % 2 = 0 := by omega
      have h1 : (2 * m) / 2 = m := by omega
      rw [ite_eq_left h0, h1]
    · dsimp only
      have h0 : (2 * m + 1) % 2 ≠ 0 := by omega
      have h1 : (2 * m + 1 - 1) / 2 = m := by omega
      rw [ite_eq_right h0, h1]
  right_inv k := by
    by_cases hk : k % 2 = 0
    · dsimp only; rw [ite_eq_left hk]; dsimp only; omega
    · dsimp only; rw [ite_eq_right hk]; dsimp only; omega

theorem tsum_int_even_odd {f : ℤ → ℂ} (hf : Summable f) :
    (∑' k : ℤ, f k) = (∑' m : ℤ, f (2 * m)) + (∑' m : ℤ, f (2 * m + 1)) := by
  rw [← Equiv.tsum_eq intEvenOddEquiv f]
  have h0 : Summable (fun m : ℤ => f (2 * m)) :=
    hf.comp_injective (fun _ _ h => by omega)
  have h1 : Summable (fun m : ℤ => f (2 * m + 1)) :=
    hf.comp_injective (fun _ _ h => by omega)
  exact Summable.tsum_sum (f := f ∘ intEvenOddEquiv) h0 h1

theorem theta2_eq_odd_tsum (z : ℂ) :
    theta2 z = ∑' m : ℤ,
      Complex.exp (-(Real.pi : ℂ) / 4 * ((2 * m + 1 : ℤ) : ℂ) ^ 2 +
        (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * z) := by
  unfold theta2 theta3
  rw [stdTheta_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  unfold stdThetaTerm
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination ((Real.pi : ℂ) * (m : ℂ)) * hI2

theorem theta1_eq_odd_tsum (z : ℂ) :
    theta1 z = ∑' m : ℤ,
      (-1 : ℂ) ^ m *
        Complex.exp (-(Real.pi : ℂ) / 4 * ((2 * m + 1 : ℤ) : ℂ) ^ 2 +
          (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * z) := by
  unfold theta1 theta3
  rw [stdTheta_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  unfold stdThetaTerm
  have hexp :
      (-(Real.pi : ℂ) / 4 + (Real.pi : ℂ) * Complex.I * z) +
        (-((1 : ℝ) : ℂ) * (Real.pi : ℂ) * (m : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (z + (1 + Complex.I) / 2)) =
      (-(Real.pi : ℂ) / 4 * ((2 * m + 1 : ℤ) : ℂ) ^ 2 +
        (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * z) +
        (m : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((Real.pi : ℂ) * (m : ℂ)) * hI2
  rw [← Complex.exp_add, hexp, Complex.exp_add, mul_comm _ (Complex.exp ((m : ℂ) * _)),
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

theorem thetaH2_zero_eq_tsum (u w : ℂ) :
    thetaH2 0 u w = ∑' m : ℤ,
      Complex.exp (-((Real.pi : ℂ) / 2) * ((2 * m : ℤ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((2 * m : ℤ) : ℂ) * (u + w / 2)) := by
  simp only [thetaH2, ↓reduceIte, theta3_2i, stdTheta_eq_tsum]
  refine tsum_congr fun m => ?_
  unfold stdThetaTerm
  congr 1; push_cast; ring

theorem thetaH2_one_eq_tsum (u w : ℂ) :
    thetaH2 1 u w = ∑' m : ℤ,
      Complex.exp (-((Real.pi : ℂ) / 2) * ((2 * m + 1 : ℤ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (u + w / 2)) := by
  change Complex.exp (-(Real.pi : ℂ) / 2 + 2 * (Real.pi : ℂ) * Complex.I * (u + w / 2)) *
      theta3_2i (2 * u + w + Complex.I) = _
  rw [theta3_2i, stdTheta_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  unfold stdThetaTerm
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (2 * (Real.pi : ℂ) * (m : ℂ)) * hI2

theorem thetaFPlus_real_ne_zero (x : ℝ) : thetaFPlus (x : ℂ) ≠ 0 := by
  have hc : ∀ k : ℤ, ‖(if k % 2 = 0 then (1 : ℂ) else Complex.I)‖ ≤ 1 := by
    intro k; by_cases hk : k % 2 = 0 <;> simp [hk]
  have hsum := summable_weightedThetaTerm (a := 1 / 2) (by norm_num) hc (x : ℂ)
  have hsplit : thetaFPlus (x : ℂ) =
      theta3_2i (2 * (x : ℂ)) +
        Complex.I * ∑' m : ℤ, stdThetaTerm (1 / 2) (x : ℂ) (2 * m + 1) := by
    unfold thetaFPlus weightedTheta
    rw [tsum_int_even_odd hsum]
    have heven : (∑' m : ℤ,
        (if (2 * m) % 2 = 0 then (1 : ℂ) else Complex.I) *
          stdThetaTerm (1 / 2) (x : ℂ) (2 * m)) = theta3_2i (2 * (x : ℂ)) := by
      rw [theta3_2i, stdTheta_eq_tsum]
      refine tsum_congr fun m => ?_
      have h0 : (2 * m) % 2 = 0 := by omega
      simp only [h0, ↓reduceIte, one_mul, stdThetaTerm]
      congr 1; push_cast; ring
    have hodd : (∑' m : ℤ,
        (if (2 * m + 1) % 2 = 0 then (1 : ℂ) else Complex.I) *
          stdThetaTerm (1 / 2) (x : ℂ) (2 * m + 1)) =
        Complex.I * ∑' m : ℤ, stdThetaTerm (1 / 2) (x : ℂ) (2 * m + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_right h1]
    rw [heven, hodd]
  let S_odd : ℂ := ∑' m : ℤ, stdThetaTerm (1 / 2) (x : ℂ) (2 * m + 1)
  have hS_conj : star S_odd = S_odd := by
    dsimp only [S_odd]
    change (starRingEnd ℂ) (∑' m : ℤ, stdThetaTerm (1 / 2) (x : ℂ) (2 * m + 1)) = _
    let flipOdd : ℤ ≃ ℤ :=
      { toFun := fun m => -1 - m
        invFun := fun m => -1 - m
        left_inv := fun m => by dsimp; omega
        right_inv := fun m => by dsimp; omega }
    rw [Complex.conj_tsum, ← Equiv.tsum_eq flipOdd]
    refine tsum_congr fun m => ?_
    dsimp only [flipOdd, Equiv.coe_fn_mk, stdThetaTerm]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_add, map_neg, map_mul, map_pow, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I, map_intCast]
    push_cast; ring
  have hS_im : S_odd.im = 0 := by
    have h := congrArg Complex.im hS_conj
    change -S_odd.im = S_odd.im at h
    linarith
  have hre : (thetaFPlus (x : ℂ)).re = (theta3_2i (((2 * x : ℝ) : ℂ))).re := by
    rw [hsplit]
    change (theta3_2i (2 * (x : ℂ)) + Complex.I * S_odd).re = _
    rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      hS_im, neg_zero, add_zero]
    push_cast; rfl
  intro h0
  have hpos : 0 < (theta3_2i (((2 * x : ℝ) : ℂ))).re :=
    stdTheta_re_pos (a := 2) (by norm_num) (2 * x)
  rw [← hre, h0, Complex.zero_re] at hpos
  linarith

theorem thetaFMinus_im_ne_zero (y : ℝ) : thetaFMinus ((y : ℂ) * Complex.I) ≠ 0 := by
  have hc : ∀ k : ℤ, ‖(if k % 2 = 0 then (1 : ℂ) else -Complex.I)‖ ≤ 1 := by
    intro k; by_cases hk : k % 2 = 0 <;> simp [hk]
  have hsum := summable_weightedThetaTerm (a := 1 / 2) (by norm_num) hc ((y : ℂ) * Complex.I)
  have hre_sum : (thetaFMinus ((y : ℂ) * Complex.I)).re =
      (theta3_2i (((2 * y : ℝ) : ℂ) * Complex.I)).re := by
    unfold thetaFMinus weightedTheta
    rw [tsum_int_even_odd hsum, Complex.add_re]
    have heven : (∑' m : ℤ,
        (if (2 * m) % 2 = 0 then (1 : ℂ) else -Complex.I) *
          stdThetaTerm (1 / 2) ((y : ℂ) * Complex.I) (2 * m)) =
        theta3_2i (((2 * y : ℝ) : ℂ) * Complex.I) := by
      rw [theta3_2i, stdTheta_eq_tsum]
      refine tsum_congr fun m => ?_
      have h0 : (2 * m) % 2 = 0 := by omega
      simp only [h0, ↓reduceIte, one_mul, stdThetaTerm]
      congr 1; push_cast; ring
    have hodd_sum : Summable (fun m : ℤ =>
        (if (2 * m + 1) % 2 = 0 then (1 : ℂ) else -Complex.I) *
          stdThetaTerm (1 / 2) ((y : ℂ) * Complex.I) (2 * m + 1)) :=
      hsum.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
    have hodd_re : (∑' m : ℤ,
        (if (2 * m + 1) % 2 = 0 then (1 : ℂ) else -Complex.I) *
          stdThetaTerm (1 / 2) ((y : ℂ) * Complex.I) (2 * m + 1)).re = 0 := by
      rw [Complex.re_tsum hodd_sum]
      have hterm0 : (fun m : ℤ =>
          ((if (2 * m + 1) % 2 = 0 then (1 : ℂ) else -Complex.I) *
            stdThetaTerm (1 / 2) ((y : ℂ) * Complex.I) (2 * m + 1)).re) = fun _ => 0 := by
        funext m
        have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
        rw [ite_eq_right h1]
        unfold stdThetaTerm
        let r : ℝ := -(1 / 2) * Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2 -
          2 * Real.pi * ((2 * m + 1 : ℤ) : ℝ) * y
        have hexp : -((1 / 2 : ℝ) : ℂ) * (Real.pi : ℂ) * ((2 * m + 1 : ℤ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * ((y : ℂ) * Complex.I) =
            (r : ℂ) := by
          dsimp only [r]
          push_cast
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination (2 * (Real.pi : ℂ) * ((2 : ℂ) * (m : ℂ) + 1) * (y : ℂ)) * hI2
        rw [hexp, ← Complex.ofReal_exp]
        simp
      rw [hterm0, tsum_zero]
    rw [heven, hodd_re, add_zero]
  intro h0
  have hge1 : 1 ≤ (theta3_2i (((2 * y : ℝ) : ℂ) * Complex.I)).re :=
    stdTheta_im_re_ge_one (a := 2) (by norm_num) (2 * y)
  rw [← hre_sum, h0, Complex.zero_re] at hge1
  linarith

/-! ### 2c. Parity-grid bijection & five exact Cauchy-product bilinear theta identities -/

/-- Parity-grid bijection `(ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ` sending `inl (a, b) ↦ (a + b, a - b)`
(`p + q` even) and `inr (a, b) ↦ (a + b + 1, a - b)` (`p + q` odd). -/
def parityGridEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (a, b) => (a + b, a - b)
    | Sum.inr (a, b) => (a + b + 1, a - b)
  invFun pq :=
    if (pq.1 + pq.2) % 2 = 0 then
      Sum.inl ((pq.1 + pq.2) / 2, pq.1 - (pq.1 + pq.2) / 2)
    else
      Sum.inr ((pq.1 + pq.2 - 1) / 2, pq.1 - 1 - (pq.1 + pq.2 - 1) / 2)
  left_inv s := by
    rcases s with ⟨a, b⟩ | ⟨a, b⟩
    · dsimp only
      have h0 : ((a + b) + (a - b)) % 2 = 0 := by omega
      have h1 : ((a + b) + (a - b)) / 2 = a := by omega
      have h2 : (a + b) - a = b := by omega
      rw [ite_eq_left h0, h1, h2]
    · dsimp only
      have h0 : ((a + b + 1) + (a - b)) % 2 ≠ 0 := by omega
      have h1 : ((a + b + 1) + (a - b) - 1) / 2 = a := by omega
      have h2 : (a + b + 1) - 1 - a = b := by omega
      rw [ite_eq_right h0, h1, h2]
  right_inv := fun ⟨p, q⟩ => by
    by_cases hpq : (p + q) % 2 = 0
    · dsimp only; rw [ite_eq_left hpq]; ext <;> dsimp <;> omega
    · dsimp only; rw [ite_eq_right hpq]; ext <;> dsimp <;> omega

theorem tsum_parityGrid {F : ℤ × ℤ → ℂ} (hF : Summable F) :
    (∑' pq : ℤ × ℤ, F pq) =
      (∑' ab : ℤ × ℤ, F (ab.1 + ab.2, ab.1 - ab.2)) +
        (∑' ab : ℤ × ℤ, F (ab.1 + ab.2 + 1, ab.1 - ab.2)) := by
  rw [← Equiv.tsum_eq parityGridEquiv F]
  have h0 : Summable (fun ab : ℤ × ℤ => F (ab.1 + ab.2, ab.1 - ab.2)) :=
    hF.comp_injective (parityGridEquiv.injective.comp Sum.inl_injective)
  have h1 : Summable (fun ab : ℤ × ℤ => F (ab.1 + ab.2 + 1, ab.1 - ab.2)) :=
    hF.comp_injective (parityGridEquiv.injective.comp Sum.inr_injective)
  exact Summable.tsum_sum (f := F ∘ parityGridEquiv) h0 h1

/-- **Bilinear Identity 1**:
`H^{(2)}_0(0, u) H^{(2)}_0(0, v) + H^{(2)}_1(0, u) H^{(2)}_1(0, v) = θ₃((u + v) / 2) θ₃((u - v) / 2)`. -/
theorem bilinear_thetaH2_diag (u v : ℂ) :
    thetaH2 0 0 u * thetaH2 0 0 v + thetaH2 1 0 u * thetaH2 1 0 v =
      theta3 ((u + v) / 2) * theta3 ((u - v) / 2) := by
  have hs1 := summable_norm_weightedThetaTerm (a := 1) zero_lt_one (c := fun _ => (1 : ℂ))
    (fun _ => by simp) ((u + v) / 2)
  have hs2 := summable_norm_weightedThetaTerm (a := 1) zero_lt_one (c := fun _ => (1 : ℂ))
    (fun _ => by simp) ((u - v) / 2)
  have hs1' : Summable (fun k : ℤ => ‖stdThetaTerm 1 ((u + v) / 2) k‖) := by simpa using hs1
  have hs2' : Summable (fun k : ℤ => ‖stdThetaTerm 1 ((u - v) / 2) k‖) := by simpa using hs2
  unfold theta3
  rw [stdTheta_eq_tsum, stdTheta_eq_tsum, tsum_mul_tsum_of_summable_norm hs1' hs2']
  have hprod_sum : Summable (fun pq : ℤ × ℤ =>
      stdThetaTerm 1 ((u + v) / 2) pq.1 * stdThetaTerm 1 ((u - v) / 2) pq.2) :=
    (summable_mul_of_summable_norm hs1' hs2')
  rw [tsum_parityGrid hprod_sum]
  congr 1
  · simp only [thetaH2, ↓reduceIte, mul_zero, zero_add, theta3_2i, stdTheta_eq_tsum]
    have ha1 : Summable (fun a : ℤ => ‖stdThetaTerm 2 u a‖) := by
      simpa using summable_norm_weightedThetaTerm (a := 2) (by norm_num) (c := fun _ => (1 : ℂ))
        (fun _ => by simp) u
    have ha2 : Summable (fun b : ℤ => ‖stdThetaTerm 2 v b‖) := by
      simpa using summable_norm_weightedThetaTerm (a := 2) (by norm_num) (c := fun _ => (1 : ℂ))
        (fun _ => by simp) v
    rw [tsum_mul_tsum_of_summable_norm ha1 ha2]
    refine tsum_congr fun ⟨a, b⟩ => ?_
    unfold stdThetaTerm
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  · rw [thetaH2_one_eq_tsum, thetaH2_one_eq_tsum]
    have hb1 : Summable (fun a : ℤ =>
        ‖Complex.exp (-((Real.pi : ℂ) / 2) * ((2 * a + 1 : ℤ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((2 * a + 1 : ℤ) : ℂ) * (0 + u / 2))‖) := by
      have hsub := (summable_norm_weightedThetaTerm (a := 1 / 2) (by norm_num)
        (c := fun _ => (1 : ℂ)) (fun _ => by simp) (u / 2)).comp_injective
        (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
      refine hsub.congr fun a => ?_
      dsimp only [Function.comp_apply, stdThetaTerm]
      rw [one_mul]; congr 2; push_cast; ring
    have hb2 : Summable (fun b : ℤ =>
        ‖Complex.exp (-((Real.pi : ℂ) / 2) * ((2 * b + 1 : ℤ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((2 * b + 1 : ℤ) : ℂ) * (0 + v / 2))‖) := by
      have hsub := (summable_norm_weightedThetaTerm (a := 1 / 2) (by norm_num)
        (c := fun _ => (1 : ℂ)) (fun _ => by simp) (v / 2)).comp_injective
        (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
      refine hsub.congr fun b => ?_
      dsimp only [Function.comp_apply, stdThetaTerm]
      rw [one_mul]; congr 2; push_cast; ring
    rw [tsum_mul_tsum_of_summable_norm hb1 hb2]
    refine tsum_congr fun ⟨a, b⟩ => ?_
    unfold stdThetaTerm
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring

theorem thetaH2_not_both_zero (u w : ℂ) :
    ¬ (thetaH2 0 u w = 0 ∧ thetaH2 1 u w = 0) := by
  rintro ⟨h0, h1⟩
  let ζ : ℂ := 2 * u + w
  have hz0 : thetaH2 0 0 ζ = 0 := by
    simpa [thetaH2, ζ] using h0
  have hz1 : thetaH2 1 0 ζ = 0 := by
    have hEq : thetaH2 1 0 ζ = thetaH2 1 u w := by
      change Complex.exp (-(Real.pi : ℂ) / 2 + 2 * (Real.pi : ℂ) * Complex.I * (0 + ζ / 2)) *
          theta3_2i (2 * 0 + ζ + Complex.I) =
        Complex.exp (-(Real.pi : ℂ) / 2 + 2 * (Real.pi : ℂ) * Complex.I * (u + w / 2)) *
          theta3_2i (2 * u + w + Complex.I)
      dsimp only [ζ]
      congr 1
      · congr 1; ring
      · congr 1; ring
    exact hEq.trans h1
  have hbil := bilinear_thetaH2_diag ζ (star ζ)
  rw [hz0, hz1, zero_mul, zero_mul, add_zero] at hbil
  have hsum_re : (ζ + star ζ) / 2 = (ζ.re : ℂ) := by
    apply Complex.ext <;> simp
  have hsub_im : (ζ - star ζ) / 2 = (ζ.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hsum_re, hsub_im] at hbil
  exact mul_ne_zero (stdTheta_real_ne_zero (by norm_num) ζ.re)
    (stdTheta_im_ne_zero zero_lt_one ζ.im) hbil.symm

/-- **Bilinear Identity 2 (Level-`2` Wronskian)**:
`H^{(2)}_0(u₁, w) H^{(2)}_1(u₂, w) - H^{(2)}_1(u₁, w) H^{(2)}_0(u₂, w) = -θ₁(u₁ + u₂ + w) θ₁(u₁ - u₂)`. -/
theorem bilinear_thetaH2_wronskian (u₁ u₂ w : ℂ) :
    thetaH2 0 u₁ w * thetaH2 1 u₂ w - thetaH2 1 u₁ w * thetaH2 0 u₂ w =
      -theta1 (u₁ + u₂ + w) * theta1 (u₁ - u₂) := by
  have hnorm_odd : ∀ z : ℂ, Summable (fun m : ℤ =>
      ‖(-1 : ℂ) ^ m *
        Complex.exp (-(Real.pi : ℂ) / 4 * ((2 * m + 1 : ℤ) : ℂ) ^ 2 +
          (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * z)‖) := by
    intro z
    have hsub := (summable_norm_weightedThetaTerm (a := 1 / 4) (by norm_num)
      (c := fun _ => (1 : ℂ)) (fun _ => by simp) (z / 2)).comp_injective
      (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
    refine hsub.congr fun m => ?_
    dsimp only [Function.comp_apply, stdThetaTerm]
    rw [one_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    congr 2; push_cast; ring
  have hnorm_H2_zero : ∀ z : ℂ, Summable (fun m : ℤ =>
      ‖Complex.exp (-((Real.pi : ℂ) / 2) * ((2 * m : ℤ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((2 * m : ℤ) : ℂ) * z)‖) := by
    intro z
    have hsub := (summable_norm_weightedThetaTerm (a := 1 / 2) (by norm_num)
      (c := fun _ => (1 : ℂ)) (fun _ => by simp) z).comp_injective
      (fun a b (h : 2 * a = 2 * b) => by omega)
    refine hsub.congr fun m => ?_
    dsimp only [Function.comp_apply, stdThetaTerm]
    rw [one_mul]; congr 2; push_cast; ring
  have hnorm_H2_one : ∀ z : ℂ, Summable (fun m : ℤ =>
      ‖Complex.exp (-((Real.pi : ℂ) / 2) * ((2 * m + 1 : ℤ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * z)‖) := by
    intro z
    have hsub := (summable_norm_weightedThetaTerm (a := 1 / 2) (by norm_num)
      (c := fun _ => (1 : ℂ)) (fun _ => by simp) z).comp_injective
      (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
    refine hsub.congr fun m => ?_
    dsimp only [Function.comp_apply, stdThetaTerm]
    rw [one_mul]; congr 2; push_cast; ring
  suffices hflip : thetaH2 1 u₁ w * thetaH2 0 u₂ w - thetaH2 0 u₁ w * thetaH2 1 u₂ w =
      theta1 (u₁ + u₂ + w) * theta1 (u₁ - u₂) by
    linear_combination -hflip
  rw [theta1_eq_odd_tsum, theta1_eq_odd_tsum,
    tsum_mul_tsum_of_summable_norm (hnorm_odd (u₁ + u₂ + w)) (hnorm_odd (u₁ - u₂))]
  have hprod := summable_mul_of_summable_norm (hnorm_odd (u₁ + u₂ + w)) (hnorm_odd (u₁ - u₂))
  rw [tsum_parityGrid hprod, thetaH2_zero_eq_tsum, thetaH2_one_eq_tsum,
    thetaH2_one_eq_tsum, thetaH2_zero_eq_tsum,
    tsum_mul_tsum_of_summable_norm (hnorm_H2_one (u₁ + w / 2)) (hnorm_H2_zero (u₂ + w / 2)),
    tsum_mul_tsum_of_summable_norm (hnorm_H2_zero (u₁ + w / 2)) (hnorm_H2_one (u₂ + w / 2)),
    sub_eq_add_neg, ← tsum_neg]
  congr 1
  · refine tsum_congr fun ⟨a, b⟩ => ?_
    have hsign : (-1 : ℂ) ^ (a + b) * (-1 : ℂ) ^ (a - b) = 1 := by
      rw [← zpow_add₀ (by norm_num), show (a + b) + (a - b) = 2 * a by ring,
        zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    calc Complex.exp (-((Real.pi : ℂ) / 2) * ((2 * a + 1 : ℤ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * ((2 * a + 1 : ℤ) : ℂ) * (u₁ + w / 2)) *
          Complex.exp (-((Real.pi : ℂ) / 2) * ((2 * b : ℤ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * ((2 * b : ℤ) : ℂ) * (u₂ + w / 2))
        = 1 * Complex.exp ((-((Real.pi : ℂ) / 2) * ((2 * a + 1 : ℤ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * ((2 * a + 1 : ℤ) : ℂ) * (u₁ + w / 2)) +
          (-((Real.pi : ℂ) / 2) * ((2 * b : ℤ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * ((2 * b : ℤ) : ℂ) * (u₂ + w / 2))) := by
          rw [one_mul, ← Complex.exp_add]
      _ = ((-1 : ℂ) ^ (a + b) * (-1 : ℂ) ^ (a - b)) *
          (Complex.exp (-(Real.pi : ℂ) / 4 * ((2 * (a + b) + 1 : ℤ) : ℂ) ^ 2 +
              (Real.pi : ℂ) * Complex.I * ((2 * (a + b) + 1 : ℤ) : ℂ) * (u₁ + u₂ + w)) *
            Complex.exp (-(Real.pi : ℂ) / 4 * ((2 * (a - b) + 1 : ℤ) : ℂ) ^ 2 +
              (Real.pi : ℂ) * Complex.I * ((2 * (a - b) + 1 : ℤ) : ℂ) * (u₁ - u₂))) := by
          rw [hsign, ← Complex.exp_add]
          congr 2; push_cast; ring
      _ = _ := by ring
  · let shiftA : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun ⟨a, b⟩ => (a + 1, b)
        invFun := fun ⟨a, b⟩ => (a - 1, b)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
    rw [← Equiv.tsum_eq shiftA]
    refine tsum_congr fun ⟨a, b⟩ => ?_
    dsimp only [shiftA, Equiv.coe_fn_mk]
    have hsign : (-1 : ℂ) ^ (a + b + 1) * (-1 : ℂ) ^ (a - b) = -1 := by
      rw [← zpow_add₀ (by norm_num), show (a + b + 1) + (a - b) = 2 * a + 1 by ring,
        zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
        one_zpow, zpow_one, one_mul]
    calc -(Complex.exp (-((Real.pi : ℂ) / 2) * ((2 * (a + 1) : ℤ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * ((2 * (a + 1) : ℤ) : ℂ) * (u₁ + w / 2)) *
          Complex.exp (-((Real.pi : ℂ) / 2) * ((2 * b + 1 : ℤ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * ((2 * b + 1 : ℤ) : ℂ) * (u₂ + w / 2)))
        = (-1 : ℂ) * Complex.exp ((-((Real.pi : ℂ) / 2) * ((2 * (a + 1) : ℤ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * ((2 * (a + 1) : ℤ) : ℂ) * (u₁ + w / 2)) +
          (-((Real.pi : ℂ) / 2) * ((2 * b + 1 : ℤ) : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * ((2 * b + 1 : ℤ) : ℂ) * (u₂ + w / 2))) := by
          rw [neg_one_mul, ← Complex.exp_add]
      _ = ((-1 : ℂ) ^ (a + b + 1) * (-1 : ℂ) ^ (a - b)) *
          (Complex.exp (-(Real.pi : ℂ) / 4 * ((2 * (a + b + 1) + 1 : ℤ) : ℂ) ^ 2 +
              (Real.pi : ℂ) * Complex.I * ((2 * (a + b + 1) + 1 : ℤ) : ℂ) * (u₁ + u₂ + w)) *
            Complex.exp (-(Real.pi : ℂ) / 4 * ((2 * (a - b) + 1 : ℤ) : ℂ) ^ 2 +
              (Real.pi : ℂ) * Complex.I * ((2 * (a - b) + 1 : ℤ) : ℂ) * (u₁ - u₂))) := by
          rw [hsign, ← Complex.exp_add]
          congr 2; push_cast; ring
      _ = _ := by ring

/-- **Bilinear Identity 3**:
`θ₃(u) θ₃(v) + θ₃(u + 1 / 2) θ₃(v + 1 / 2) = 2 θ_{3,2i}(u + v) θ_{3,2i}(u - v)`. -/
theorem bilinear_theta3_half_shift (u v : ℂ) :
    theta3 u * theta3 v + theta3 (u + 1 / 2) * theta3 (v + 1 / 2) =
      2 * theta3_2i (u + v) * theta3_2i (u - v) := by
  have hs1 : ∀ z : ℂ, Summable (fun k : ℤ => ‖stdThetaTerm 1 z k‖) := fun z => by
    simpa using summable_norm_weightedThetaTerm (a := 1) zero_lt_one (c := fun _ => (1 : ℂ))
      (fun _ => by simp) z
  have hs2 : ∀ z : ℂ, Summable (fun k : ℤ => ‖stdThetaTerm 2 z k‖) := fun z => by
    simpa using summable_norm_weightedThetaTerm (a := 2) (by norm_num) (c := fun _ => (1 : ℂ))
      (fun _ => by simp) z
  unfold theta3 theta3_2i
  simp_rw [stdTheta_eq_tsum]
  rw [tsum_mul_tsum_of_summable_norm (hs1 u) (hs1 v),
    tsum_mul_tsum_of_summable_norm (hs1 (u + 1 / 2)) (hs1 (v + 1 / 2)),
    mul_assoc, tsum_mul_tsum_of_summable_norm (hs2 (u + v)) (hs2 (u - v)),
    ← Summable.tsum_add (summable_mul_of_summable_norm (hs1 u) (hs1 v))
      (summable_mul_of_summable_norm (hs1 (u + 1 / 2)) (hs1 (v + 1 / 2)))]
  have hsum_comb : Summable (fun pq : ℤ × ℤ =>
      stdThetaTerm 1 u pq.1 * stdThetaTerm 1 v pq.2 +
        stdThetaTerm 1 (u + 1 / 2) pq.1 * stdThetaTerm 1 (v + 1 / 2) pq.2) :=
    (summable_mul_of_summable_norm (hs1 u) (hs1 v)).add
      (summable_mul_of_summable_norm (hs1 (u + 1 / 2)) (hs1 (v + 1 / 2)))
  rw [tsum_parityGrid hsum_comb]
  have hodd_zero : (∑' ab : ℤ × ℤ,
      (stdThetaTerm 1 u (ab.1 + ab.2 + 1) * stdThetaTerm 1 v (ab.1 - ab.2) +
        stdThetaTerm 1 (u + 1 / 2) (ab.1 + ab.2 + 1) *
          stdThetaTerm 1 (v + 1 / 2) (ab.1 - ab.2))) = 0 := by
    have hfun0 : (fun ab : ℤ × ℤ =>
        stdThetaTerm 1 u (ab.1 + ab.2 + 1) * stdThetaTerm 1 v (ab.1 - ab.2) +
          stdThetaTerm 1 (u + 1 / 2) (ab.1 + ab.2 + 1) *
            stdThetaTerm 1 (v + 1 / 2) (ab.1 - ab.2)) = fun _ => 0 := by
      funext ⟨a, b⟩
      dsimp only
      have hprod1 : stdThetaTerm 1 (u + 1 / 2) (a + b + 1) *
          stdThetaTerm 1 (v + 1 / 2) (a - b) =
          -(stdThetaTerm 1 u (a + b + 1) * stdThetaTerm 1 v (a - b)) := by
        unfold stdThetaTerm
        rw [← Complex.exp_add, ← Complex.exp_add]
        have hexp :
            (-((1 : ℝ) : ℂ) * (Real.pi : ℂ) * ((a + b + 1 : ℤ) : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * ((a + b + 1 : ℤ) : ℂ) * (u + 1 / 2)) +
            (-((1 : ℝ) : ℂ) * (Real.pi : ℂ) * ((a - b : ℤ) : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * ((a - b : ℤ) : ℂ) * (v + 1 / 2)) =
            ((-((1 : ℝ) : ℂ) * (Real.pi : ℂ) * ((a + b + 1 : ℤ) : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * ((a + b + 1 : ℤ) : ℂ) * u) +
            (-((1 : ℝ) : ℂ) * (Real.pi : ℂ) * ((a - b : ℤ) : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * ((a - b : ℤ) : ℂ) * v)) +
            ((a : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hexp, Complex.exp_add, Complex.exp_add _ ((Real.pi : ℂ) * Complex.I),
          Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I, mul_neg_one]
      rw [hprod1, add_neg_cancel]
    rw [hfun0, tsum_zero]
  rw [hodd_zero, add_zero, ← tsum_mul_left]
  refine tsum_congr fun ⟨a, b⟩ => ?_
  dsimp only
  have hprod2 : stdThetaTerm 1 (u + 1 / 2) (a + b) *
      stdThetaTerm 1 (v + 1 / 2) (a - b) =
      stdThetaTerm 1 u (a + b) * stdThetaTerm 1 v (a - b) := by
    unfold stdThetaTerm
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hexp :
        (-((1 : ℝ) : ℂ) * (Real.pi : ℂ) * ((a + b : ℤ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((a + b : ℤ) : ℂ) * (u + 1 / 2)) +
        (-((1 : ℝ) : ℂ) * (Real.pi : ℂ) * ((a - b : ℤ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((a - b : ℤ) : ℂ) * (v + 1 / 2)) =
        ((-((1 : ℝ) : ℂ) * (Real.pi : ℂ) * ((a + b : ℤ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((a + b : ℤ) : ℂ) * u) +
        (-((1 : ℝ) : ℂ) * (Real.pi : ℂ) * ((a - b : ℤ) : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((a - b : ℤ) : ℂ) * v)) +
        (a : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hprod2, ← two_mul]
  congr 1
  unfold stdThetaTerm
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem theta3_half_shift_not_both_zero (w : ℂ) :
    ¬ (theta3 w = 0 ∧ theta3 (w + 1 / 2) = 0) := by
  rintro ⟨h0, h1⟩
  have hbil := bilinear_theta3_half_shift w (star w)
  rw [h0, h1, zero_mul, zero_mul, add_zero] at hbil
  have hsum_re : w + star w = (((2 * w.re : ℝ) : ℂ)) := by
    apply Complex.ext <;> (simp; try ring)
  have hsub_im : w - star w = (((2 * w.im : ℝ) : ℂ)) * Complex.I := by
    apply Complex.ext <;> (simp; try ring)
  rw [hsum_re, hsub_im] at hbil
  exact mul_ne_zero
    (mul_ne_zero two_ne_zero (stdTheta_real_ne_zero (by norm_num) (2 * w.re)))
    (stdTheta_im_ne_zero (by norm_num) (2 * w.im)) hbil.symm

theorem theta3_three_quarters_add_ihalf_ne_zero :
    theta3 ((3 : ℂ) / 4 + Complex.I / 2) ≠ 0 := by
  intro h0
  let u : ℂ := (1 : ℂ) / 4 + Complex.I / 2
  have hu_half : u + 1 / 2 = (3 : ℂ) / 4 + Complex.I / 2 := by dsimp only [u]; ring
  have hu_eq_star : theta3 u = star (theta3 (u + 1 / 2)) := by
    unfold theta3
    rw [star_stdTheta, ← stdTheta_neg 1 u, ← stdTheta_add_one 1 (-u)]
    congr 1
    dsimp only [u]
    apply Complex.ext <;> (simp; norm_num)
  have hu0 : theta3 u = 0 := by rw [hu_eq_star, hu_half, h0, star_zero]
  exact theta3_half_shift_not_both_zero u ⟨hu0, hu_half ▸ h0⟩

theorem theta1_quarter_ne_zero : theta1 ((1 : ℂ) / 4) ≠ 0 := by
  unfold theta1
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  have harg : (1 : ℂ) / 4 + (1 + Complex.I) / 2 = (3 : ℂ) / 4 + Complex.I / 2 := by ring
  rw [harg]
  exact theta3_three_quarters_add_ihalf_ne_zero

theorem theta1_ihalf_sub_quarter_ne_zero :
    theta1 (Complex.I / 2 - (1 : ℂ) / 4) ≠ 0 := by
  unfold theta1 theta3
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  have harg : (Complex.I / 2 - (1 : ℂ) / 4) + (1 + Complex.I) / 2 =
      ((1 / 4 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * ((1 : ℤ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, stdTheta_quasi_period zero_lt_one]
  exact mul_ne_zero (Complex.exp_ne_zero _) (stdTheta_real_ne_zero (by norm_num) (1 / 4))

/-- **Bilinear Identity 4**:
`θ₃(u) θ₃(v) + θ₂(u) θ₂(v) = θ_{3,1/2}((u + v) / 2) θ_{3,1/2}((u - v) / 2)`. -/
theorem bilinear_theta3_theta2 (u v : ℂ) :
    theta3 u * theta3 v + theta2 u * theta2 v =
      theta3_half ((u + v) / 2) * theta3_half ((u - v) / 2) := by
  have hs_half : ∀ z : ℂ, Summable (fun k : ℤ => ‖stdThetaTerm (1 / 2) z k‖) := fun z => by
    simpa using summable_norm_weightedThetaTerm (a := 1 / 2) (by norm_num) (c := fun _ => (1 : ℂ))
      (fun _ => by simp) z
  have hs1 : ∀ z : ℂ, Summable (fun k : ℤ => ‖stdThetaTerm 1 z k‖) := fun z => by
    simpa using summable_norm_weightedThetaTerm (a := 1) zero_lt_one (c := fun _ => (1 : ℂ))
      (fun _ => by simp) z
  have hs_odd : ∀ z : ℂ, Summable (fun m : ℤ =>
      ‖Complex.exp (-(Real.pi : ℂ) / 4 * ((2 * m + 1 : ℤ) : ℂ) ^ 2 +
        (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * z)‖) := by
    intro z
    have hsub := (summable_norm_weightedThetaTerm (a := 1 / 4) (by norm_num)
      (c := fun _ => (1 : ℂ)) (fun _ => by simp) (z / 2)).comp_injective
      (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
    refine hsub.congr fun m => ?_
    dsimp only [Function.comp_apply, stdThetaTerm]
    rw [one_mul]; congr 2; push_cast; ring
  unfold theta3_half
  rw [stdTheta_eq_tsum, stdTheta_eq_tsum,
    tsum_mul_tsum_of_summable_norm (hs_half ((u + v) / 2)) (hs_half ((u - v) / 2)),
    tsum_parityGrid (summable_mul_of_summable_norm (hs_half ((u + v) / 2)) (hs_half ((u - v) / 2)))]
  congr 1
  · unfold theta3
    rw [stdTheta_eq_tsum, stdTheta_eq_tsum, tsum_mul_tsum_of_summable_norm (hs1 u) (hs1 v)]
    refine tsum_congr fun ⟨a, b⟩ => ?_
    unfold stdThetaTerm
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  · rw [theta2_eq_odd_tsum, theta2_eq_odd_tsum,
      tsum_mul_tsum_of_summable_norm (hs_odd u) (hs_odd v)]
    refine tsum_congr fun ⟨a, b⟩ => ?_
    unfold stdThetaTerm
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring

theorem theta1_ihalf_shift_not_both_zero (w : ℂ) :
    ¬ (theta1 w = 0 ∧ theta1 (w + Complex.I / 2) = 0) := by
  rintro ⟨h0, h1⟩
  let ζ : ℂ := w + (1 + Complex.I) / 2
  have hz3 : theta3 ζ = 0 := by
    unfold theta1 at h0
    exact (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
  have hz2 : theta2 ζ = 0 := by
    unfold theta1 at h1
    have hsh : theta3 (ζ + Complex.I / 2) = 0 := by
      have harg : w + Complex.I / 2 + (1 + Complex.I) / 2 = ζ + Complex.I / 2 := by
        dsimp only [ζ]; ring
      rw [← harg]
      exact (mul_eq_zero.mp h1).resolve_left (Complex.exp_ne_zero _)
    unfold theta2
    rw [hsh, mul_zero]
  have hbil := bilinear_theta3_theta2 ζ (star ζ)
  rw [hz3, hz2, zero_mul, zero_mul, add_zero] at hbil
  have hsum_re : (ζ + star ζ) / 2 = (ζ.re : ℂ) := by
    apply Complex.ext <;> simp
  have hsub_im : (ζ - star ζ) / 2 = (ζ.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hsum_re, hsub_im] at hbil
  exact mul_ne_zero (stdTheta_real_ne_zero (by norm_num) ζ.re)
    (stdTheta_im_ne_zero (by norm_num) ζ.im) hbil.symm

/-- **Bilinear Identity 5**:
`θ₃(u) θ₃(v) + i θ₁(u) θ₁(v) = F_+((u + v) / 2) F_-((u - v) / 2)`. -/
theorem bilinear_theta3_theta1 (u v : ℂ) :
    theta3 u * theta3 v + Complex.I * (theta1 u * theta1 v) =
      thetaFPlus ((u + v) / 2) * thetaFMinus ((u - v) / 2) := by
  let cP : ℤ → ℂ := fun k => if k % 2 = 0 then (1 : ℂ) else Complex.I
  let cM : ℤ → ℂ := fun k => if k % 2 = 0 then (1 : ℂ) else -Complex.I
  have hcP : ∀ k, ‖cP k‖ ≤ 1 := fun k => by dsimp only [cP]; by_cases h : k % 2 = 0 <;> simp [h]
  have hcM : ∀ k, ‖cM k‖ ≤ 1 := fun k => by dsimp only [cM]; by_cases h : k % 2 = 0 <;> simp [h]
  have hsP := summable_norm_weightedThetaTerm (a := 1 / 2) (by norm_num) hcP ((u + v) / 2)
  have hsM := summable_norm_weightedThetaTerm (a := 1 / 2) (by norm_num) hcM ((u - v) / 2)
  have hs1 : ∀ z : ℂ, Summable (fun k : ℤ => ‖stdThetaTerm 1 z k‖) := fun z => by
    simpa using summable_norm_weightedThetaTerm (a := 1) zero_lt_one (c := fun _ => (1 : ℂ))
      (fun _ => by simp) z
  have hs_odd : ∀ z : ℂ, Summable (fun m : ℤ =>
      ‖(-1 : ℂ) ^ m *
        Complex.exp (-(Real.pi : ℂ) / 4 * ((2 * m + 1 : ℤ) : ℂ) ^ 2 +
          (Real.pi : ℂ) * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * z)‖) := by
    intro z
    have hsub := (summable_norm_weightedThetaTerm (a := 1 / 4) (by norm_num)
      (c := fun _ => (1 : ℂ)) (fun _ => by simp) (z / 2)).comp_injective
      (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
    refine hsub.congr fun m => ?_
    dsimp only [Function.comp_apply, stdThetaTerm]
    rw [one_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    congr 2; push_cast; ring
  unfold thetaFPlus thetaFMinus weightedTheta
  change _ = (∑' k : ℤ, cP k * stdThetaTerm (1 / 2) ((u + v) / 2) k) *
    (∑' k : ℤ, cM k * stdThetaTerm (1 / 2) ((u - v) / 2) k)
  rw [tsum_mul_tsum_of_summable_norm hsP hsM,
    tsum_parityGrid (summable_mul_of_summable_norm hsP hsM)]
  congr 1
  · unfold theta3
    rw [stdTheta_eq_tsum, stdTheta_eq_tsum, tsum_mul_tsum_of_summable_norm (hs1 u) (hs1 v)]
    refine tsum_congr fun ⟨a, b⟩ => ?_
    have hc_prod : cP (a + b) * cM (a - b) = 1 := by
      dsimp only [cP, cM]
      by_cases hab : (a + b) % 2 = 0
      · have hsub : (a - b) % 2 = 0 := by omega
        rw [ite_eq_left hab, ite_eq_left hsub, mul_one]
      · have hsub : (a - b) % 2 ≠ 0 := by omega
        rw [ite_eq_right hab, ite_eq_right hsub]
        simp [Complex.I_mul_I]
    calc stdThetaTerm 1 u a * stdThetaTerm 1 v b
        = 1 * (stdThetaTerm 1 u a * stdThetaTerm 1 v b) := (one_mul _).symm
      _ = (cP (a + b) * cM (a - b)) *
            (stdThetaTerm (1 / 2) ((u + v) / 2) (a + b) *
              stdThetaTerm (1 / 2) ((u - v) / 2) (a - b)) := by
          rw [hc_prod]
          congr 1
          unfold stdThetaTerm
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
      _ = _ := by ring
  · rw [theta1_eq_odd_tsum, theta1_eq_odd_tsum,
      tsum_mul_tsum_of_summable_norm (hs_odd u) (hs_odd v), ← tsum_mul_left]
    refine tsum_congr fun ⟨a, b⟩ => ?_
    have hc_prod : cP (a + b + 1) * cM (a - b) = Complex.I * ((-1 : ℂ) ^ a * (-1 : ℂ) ^ b) := by
      dsimp only [cP, cM]
      rw [← zpow_add₀ (by norm_num)]
      by_cases hab : (a + b) % 2 = 0
      · have h1 : (a + b + 1) % 2 ≠ 0 := by omega
        have h2 : (a - b) % 2 = 0 := by omega
        rw [ite_eq_right h1, ite_eq_left h2, mul_one]
        obtain ⟨k, hk⟩ : ∃ k : ℤ, a + b = 2 * k := ⟨(a + b) / 2, by omega⟩
        rw [hk, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]
      · have h1 : (a + b + 1) % 2 = 0 := by omega
        have h2 : (a - b) % 2 ≠ 0 := by omega
        rw [ite_eq_left h1, ite_eq_right h2, one_mul]
        obtain ⟨k, hk⟩ : ∃ k : ℤ, a + b = 2 * k + 1 := ⟨(a + b - 1) / 2, by omega⟩
        rw [hk, zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
          one_zpow, zpow_one, one_mul, mul_neg_one]
    calc Complex.I *
          (((-1 : ℂ) ^ a *
              Complex.exp (-(Real.pi : ℂ) / 4 * ((2 * a + 1 : ℤ) : ℂ) ^ 2 +
                (Real.pi : ℂ) * Complex.I * ((2 * a + 1 : ℤ) : ℂ) * u)) *
            ((-1 : ℂ) ^ b *
              Complex.exp (-(Real.pi : ℂ) / 4 * ((2 * b + 1 : ℤ) : ℂ) ^ 2 +
                (Real.pi : ℂ) * Complex.I * ((2 * b + 1 : ℤ) : ℂ) * v)))
        = (Complex.I * ((-1 : ℂ) ^ a * (-1 : ℂ) ^ b)) *
            (Complex.exp (-(Real.pi : ℂ) / 4 * ((2 * a + 1 : ℤ) : ℂ) ^ 2 +
                (Real.pi : ℂ) * Complex.I * ((2 * a + 1 : ℤ) : ℂ) * u) *
              Complex.exp (-(Real.pi : ℂ) / 4 * ((2 * b + 1 : ℤ) : ℂ) ^ 2 +
                (Real.pi : ℂ) * Complex.I * ((2 * b + 1 : ℤ) : ℂ) * v)) := by ring
      _ = (cP (a + b + 1) * cM (a - b)) *
            (stdThetaTerm (1 / 2) ((u + v) / 2) (a + b + 1) *
              stdThetaTerm (1 / 2) ((u - v) / 2) (a - b)) := by
          rw [hc_prod]
          congr 1
          unfold stdThetaTerm
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
      _ = _ := by ring

theorem theta3_theta1_not_both_zero (w : ℂ) :
    ¬ (theta3 w = 0 ∧ theta1 w = 0) := by
  rintro ⟨h3, h1⟩
  have hbil := bilinear_theta3_theta1 w (star w)
  rw [h3, h1, zero_mul, zero_mul, mul_zero, add_zero] at hbil
  have hsum_re : (w + star w) / 2 = (w.re : ℂ) := by
    apply Complex.ext <;> simp
  have hsub_im : (w - star w) / 2 = (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hsum_re, hsub_im] at hbil
  exact mul_ne_zero (thetaFPlus_real_ne_zero w.re) (thetaFMinus_im_ne_zero w.im) hbil.symm

/-! ### 3. Entire `6 × 10` nodal curve Jacobi-theta matrix `ppavG0` & global surjectivity -/

/-- Level-`1` nodal evaluation `exp(2 π i u₁ w) θ₃(u₀ + i u₁ + α + w)`. -/
def ppavEvalH1 (u₀ u₁ : ℝ) (α w : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u₁ : ℂ) * w) *
    thetaH1 ((u₀ : ℂ) + (u₁ : ℂ) * Complex.I + α) w

/-- Level-`2` nodal evaluation `exp(2 π i u₁ w) H^{(2)}_a(u₀ + i u₁, w)`. -/
def ppavEvalH2 (a : Fin 2) (u₀ u₁ : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u₁ : ℂ) * w) *
    thetaH2 a ((u₀ : ℂ) + (u₁ : ℂ) * Complex.I) w

theorem contDiff_ppavEvalH1 (u₀ u₁ : ℝ) (α : ℂ) :
    ContDiff ℂ ∞ (fun w => ppavEvalH1 u₀ u₁ α w) :=
  (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_thetaH1 ((u₀ : ℂ) + (u₁ : ℂ) * Complex.I + α))

theorem contDiff_ppavEvalH2 (a : Fin 2) (u₀ u₁ : ℝ) :
    ContDiff ℂ ∞ (fun w => ppavEvalH2 a u₀ u₁ w) :=
  (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_thetaH2 a ((u₀ : ℂ) + (u₁ : ℂ) * Complex.I))

/-- The explicit `6 × 10` entire holomorphic nodal evaluation matrix `ppavG0 z` (`z ∈ ℂ³`).
Columns `[0]`, `[1,2]`, `[3,4]`, `[5]`, `[6,7]`, `[8,9]` correspond to the six elliptic
components `X₀, Y₀', Z₀, X₁, Y₁', Z₁` of multidegree `(1, 2, 2, 1, 2, 2)` and coordinate
directions `(0, 1, 2, 0, 1, 2)`. -/
def ppavG0 (z : AbelianCover 3) : Matrix (Fin 6) (Fin 10) ℂ := fun r c =>
  match r, c with
  -- Row 0 (node p₀): +eval(0, 0) in col 0, -eval(1, 0) in cols 1, 2
  | 0, 0 => ppavEvalH1 0 0 0 (z 0)
  | 0, 1 => -ppavEvalH2 0 0 0 (z 1)
  | 0, 2 => -ppavEvalH2 1 0 0 (z 1)
  -- Row 1 (node p₁): +eval(1, 1/4) in cols 1, 2, -eval(2, 0) in cols 3, 4
  | 1, 1 => ppavEvalH2 0 (1 / 4) 0 (z 1)
  | 1, 2 => ppavEvalH2 1 (1 / 4) 0 (z 1)
  | 1, 3 => -ppavEvalH2 0 0 0 (z 2)
  | 1, 4 => -ppavEvalH2 1 0 0 (z 2)
  -- Row 2 (node p₂): +eval(2, 1/4) in cols 3, 4, -eval(3, 0, α=1/2) in col 5
  | 2, 3 => ppavEvalH2 0 (1 / 4) 0 (z 2)
  | 2, 4 => ppavEvalH2 1 (1 / 4) 0 (z 2)
  | 2, 5 => -ppavEvalH1 0 0 (1 / 2) (z 0)
  -- Row 3 (node p₃): +eval(3, 1/4, α=1/2) in col 5, -eval(4, 1/4) in cols 6, 7
  | 3, 5 => ppavEvalH1 (1 / 4) 0 (1 / 2) (z 0)
  | 3, 6 => -ppavEvalH2 0 (1 / 4) 0 (z 1)
  | 3, 7 => -ppavEvalH2 1 (1 / 4) 0 (z 1)
  -- Row 4 (node p₄): +eval(4, i/2) in cols 6, 7, -eval(5, 1/4) in cols 8, 9
  | 4, 6 => ppavEvalH2 0 0 (1 / 2) (z 1)
  | 4, 7 => ppavEvalH2 1 0 (1 / 2) (z 1)
  | 4, 8 => -ppavEvalH2 0 (1 / 4) 0 (z 2)
  | 4, 9 => -ppavEvalH2 1 (1 / 4) 0 (z 2)
  -- Row 5 (node p₅): +eval(5, i/2) in cols 8, 9, -eval(0, 1/4 - i/2) in col 0
  | 5, 8 => ppavEvalH2 0 0 (1 / 2) (z 2)
  | 5, 9 => ppavEvalH2 1 0 (1 / 2) (z 2)
  | 5, 0 => -ppavEvalH1 (1 / 4) (-1 / 2) 0 (z 0)
  | _, _ => 0

theorem contDiff_ppavG0_entry (r : Fin 6) (c : Fin 10) :
    ContDiff ℂ ∞ (fun z : AbelianCover 3 => ppavG0 z r c) := by
  have hcoord : ∀ i : Fin 3, ContDiff ℂ ∞ (fun z : AbelianCover 3 => z i) :=
    fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).contDiff
  fin_cases r <;> fin_cases c <;>
    dsimp only [ppavG0] <;>
    first
    | exact contDiff_const
    | exact (contDiff_ppavEvalH1 _ _ _).comp (hcoord _)
    | exact ((contDiff_ppavEvalH1 _ _ _).comp (hcoord _)).neg
    | exact (contDiff_ppavEvalH2 _ _ _).comp (hcoord _)
    | exact ((contDiff_ppavEvalH2 _ _ _).comp (hcoord _)).neg

/-- `2 × 2` level-2 block elimination lemma: if `A H^{(2)}_a(u_+, w) - B H^{(2)}_a(u_-, w) = 0`
for `a = 0, 1`, then `(A = 0 ↔ B = 0)` and both `A` and `B` are annihilated by
`θ₁(u_+ + u_- + w) θ₁(u_+ - u_-)`. -/
theorem thetaH2_pair_elim {A B u₁ u₂ w : ℂ}
    (h0 : A * thetaH2 0 u₁ w - B * thetaH2 0 u₂ w = 0)
    (h1 : A * thetaH2 1 u₁ w - B * thetaH2 1 u₂ w = 0) :
    (A = 0 ↔ B = 0) ∧
      A * (theta1 (u₁ + u₂ + w) * theta1 (u₁ - u₂)) = 0 ∧
      B * (theta1 (u₁ + u₂ + w) * theta1 (u₁ - u₂)) = 0 := by
  have hiff : A = 0 ↔ B = 0 := by
    constructor
    · rintro rfl
      by_contra hB
      apply thetaH2_not_both_zero u₂ w
      constructor
      · have : -B * thetaH2 0 u₂ w = 0 := by linear_combination h0
        exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hB)
      · have : -B * thetaH2 1 u₂ w = 0 := by linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hB)
    · rintro rfl
      by_contra hA
      apply thetaH2_not_both_zero u₁ w
      constructor
      · have : A * thetaH2 0 u₁ w = 0 := by linear_combination h0
        exact (mul_eq_zero.mp this).resolve_left hA
      · have : A * thetaH2 1 u₁ w = 0 := by linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left hA
  have hw := bilinear_thetaH2_wronskian u₁ u₂ w
  have hAw : A * (theta1 (u₁ + u₂ + w) * theta1 (u₁ - u₂)) = 0 := by
    linear_combination A * hw - thetaH2 1 u₂ w * h0 + thetaH2 0 u₂ w * h1
  have hBw : B * (theta1 (u₁ + u₂ + w) * theta1 (u₁ - u₂)) = 0 := by
    linear_combination B * hw - thetaH2 1 u₁ w * h0 + thetaH2 0 u₁ w * h1
  exact ⟨hiff, hAw, hBw⟩

/-- Algebraic 4-case block Wronskian elimination proving `c ᵥ* ppavG0 z = 0 ⟹ c = 0` for all
`z ∈ ℂ³`, without interval arithmetic or contour integrals. -/
theorem ppavG0_leftKernel_trivial (z : AbelianCover 3) (c : Fin 6 → ℂ)
    (hc : ∀ col : Fin 10, ∑ r : Fin 6, c r * ppavG0 z r col = 0) :
    c = 0 := by
  have hcol : ∀ col : Fin 10,
      c 0 * ppavG0 z 0 col + c 1 * ppavG0 z 1 col + c 2 * ppavG0 z 2 col +
        c 3 * ppavG0 z 3 col + c 4 * ppavG0 z 4 col + c 5 * ppavG0 z 5 col = 0 := by
    intro col
    simpa only [Fin.sum_univ_six, add_assoc] using hc col
  -- Block 0 (col 0) & Block 3 (col 5)
  have heq0 : c 0 * theta3 (z 0) -
      c 5 * Complex.exp (-(Real.pi : ℂ) * Complex.I * z 0) *
        theta3 (z 0 + ((1 : ℂ) / 4 - Complex.I / 2)) = 0 := by
    have h := hcol 0
    change c 0 * ppavEvalH1 0 0 0 (z 0) + c 1 * 0 + c 2 * 0 +
      c 3 * 0 + c 4 * 0 + c 5 * (-ppavEvalH1 (1 / 4) (-1 / 2) 0 (z 0)) = 0 at h
    dsimp only [ppavEvalH1, thetaH1] at h
    have harg1 : ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I + 0 + z 0 = z 0 := by push_cast; ring
    have harg2 : 2 * (Real.pi : ℂ) * Complex.I * ((-1 / 2 : ℝ) : ℂ) * z 0 =
        -(Real.pi : ℂ) * Complex.I * z 0 := by push_cast; ring
    have harg3 : ((1 / 4 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * Complex.I + 0 + z 0 =
        z 0 + ((1 : ℂ) / 4 - Complex.I / 2) := by push_cast; ring
    rw [harg1, harg2, harg3] at h
    have hexp0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * z 0) = 1 := by
      simp
    rw [hexp0] at h
    linear_combination h
  have heq3 : c 3 * theta3 (z 0 + 3 / 4) - c 2 * theta3 (z 0 + 1 / 2) = 0 := by
    have h := hcol 5
    change c 0 * 0 + c 1 * 0 + c 2 * (-ppavEvalH1 0 0 (1 / 2) (z 0)) +
      c 3 * ppavEvalH1 (1 / 4) 0 (1 / 2) (z 0) + c 4 * 0 + c 5 * 0 = 0 at h
    dsimp only [ppavEvalH1, thetaH1] at h
    have harg1 : ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I + 1 / 2 + z 0 = z 0 + 1 / 2 := by
      push_cast; ring
    have harg2 : ((1 / 4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I + 1 / 2 + z 0 = z 0 + 3 / 4 := by
      push_cast; ring
    have hexp0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * z 0) = 1 := by
      simp
    rw [harg1, harg2, hexp0] at h
    linear_combination h
  -- Block 1 (cols 1, 2)
  have hb1_0 : c 1 * thetaH2 0 (1 / 4) (z 1) - c 0 * thetaH2 0 0 (z 1) = 0 := by
    have h := hcol 1
    change c 0 * (-ppavEvalH2 0 0 0 (z 1)) + c 1 * ppavEvalH2 0 (1 / 4) 0 (z 1) +
      c 2 * 0 + c 3 * 0 + c 4 * 0 + c 5 * 0 = 0 at h
    dsimp only [ppavEvalH2] at h
    have ha1 : ((1 / 4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 1 / 4 := by push_cast; ring
    have ha0 : ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    have he0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * z 1) = 1 := by simp
    rw [ha1, ha0, he0] at h
    linear_combination h
  have hb1_1 : c 1 * thetaH2 1 (1 / 4) (z 1) - c 0 * thetaH2 1 0 (z 1) = 0 := by
    have h := hcol 2
    change c 0 * (-ppavEvalH2 1 0 0 (z 1)) + c 1 * ppavEvalH2 1 (1 / 4) 0 (z 1) +
      c 2 * 0 + c 3 * 0 + c 4 * 0 + c 5 * 0 = 0 at h
    dsimp only [ppavEvalH2] at h
    have ha1 : ((1 / 4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 1 / 4 := by push_cast; ring
    have ha0 : ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    have he0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * z 1) = 1 := by simp
    rw [ha1, ha0, he0] at h
    linear_combination h
  -- Block 2 (cols 3, 4)
  have hb2_0 : c 2 * thetaH2 0 (1 / 4) (z 2) - c 1 * thetaH2 0 0 (z 2) = 0 := by
    have h := hcol 3
    change c 0 * 0 + c 1 * (-ppavEvalH2 0 0 0 (z 2)) + c 2 * ppavEvalH2 0 (1 / 4) 0 (z 2) +
      c 3 * 0 + c 4 * 0 + c 5 * 0 = 0 at h
    dsimp only [ppavEvalH2] at h
    have ha1 : ((1 / 4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 1 / 4 := by push_cast; ring
    have ha0 : ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    have he0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * z 2) = 1 := by simp
    rw [ha1, ha0, he0] at h
    linear_combination h
  have hb2_1 : c 2 * thetaH2 1 (1 / 4) (z 2) - c 1 * thetaH2 1 0 (z 2) = 0 := by
    have h := hcol 4
    change c 0 * 0 + c 1 * (-ppavEvalH2 1 0 0 (z 2)) + c 2 * ppavEvalH2 1 (1 / 4) 0 (z 2) +
      c 3 * 0 + c 4 * 0 + c 5 * 0 = 0 at h
    dsimp only [ppavEvalH2] at h
    have ha1 : ((1 / 4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 1 / 4 := by push_cast; ring
    have ha0 : ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    have he0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * z 2) = 1 := by simp
    rw [ha1, ha0, he0] at h
    linear_combination h
  -- Block 4 (cols 6, 7)
  let e1 : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * z 1)
  have he1_ne : e1 ≠ 0 := Complex.exp_ne_zero _
  have hb4_0 : (c 4 * e1) * thetaH2 0 (Complex.I / 2) (z 1) -
      c 3 * thetaH2 0 (1 / 4) (z 1) = 0 := by
    have h := hcol 6
    change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * (-ppavEvalH2 0 (1 / 4) 0 (z 1)) +
      c 4 * ppavEvalH2 0 0 (1 / 2) (z 1) + c 5 * 0 = 0 at h
    dsimp only [ppavEvalH2, e1] at h
    have ha1 : ((0 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I = Complex.I / 2 := by
      push_cast; ring
    have ha0 : ((1 / 4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 1 / 4 := by push_cast; ring
    have he0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * z 1) = 1 := by simp
    rw [ha1, ha0, he0] at h
    linear_combination h
  have hb4_1 : (c 4 * e1) * thetaH2 1 (Complex.I / 2) (z 1) -
      c 3 * thetaH2 1 (1 / 4) (z 1) = 0 := by
    have h := hcol 7
    change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * (-ppavEvalH2 1 (1 / 4) 0 (z 1)) +
      c 4 * ppavEvalH2 1 0 (1 / 2) (z 1) + c 5 * 0 = 0 at h
    dsimp only [ppavEvalH2, e1] at h
    have ha1 : ((0 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I = Complex.I / 2 := by
      push_cast; ring
    have ha0 : ((1 / 4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 1 / 4 := by push_cast; ring
    have he0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * z 1) = 1 := by simp
    rw [ha1, ha0, he0] at h
    linear_combination h
  -- Block 5 (cols 8, 9)
  let e2 : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * z 2)
  have he2_ne : e2 ≠ 0 := Complex.exp_ne_zero _
  have hb5_0 : (c 5 * e2) * thetaH2 0 (Complex.I / 2) (z 2) -
      c 4 * thetaH2 0 (1 / 4) (z 2) = 0 := by
    have h := hcol 8
    change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 +
      c 4 * (-ppavEvalH2 0 (1 / 4) 0 (z 2)) + c 5 * ppavEvalH2 0 0 (1 / 2) (z 2) = 0 at h
    dsimp only [ppavEvalH2, e2] at h
    have ha1 : ((0 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I = Complex.I / 2 := by
      push_cast; ring
    have ha0 : ((1 / 4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 1 / 4 := by push_cast; ring
    have he0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * z 2) = 1 := by simp
    rw [ha1, ha0, he0] at h
    linear_combination h
  have hb5_1 : (c 5 * e2) * thetaH2 1 (Complex.I / 2) (z 2) -
      c 4 * thetaH2 1 (1 / 4) (z 2) = 0 := by
    have h := hcol 9
    change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 +
      c 4 * (-ppavEvalH2 1 (1 / 4) 0 (z 2)) + c 5 * ppavEvalH2 1 0 (1 / 2) (z 2) = 0 at h
    dsimp only [ppavEvalH2, e2] at h
    have ha1 : ((0 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I = Complex.I / 2 := by
      push_cast; ring
    have ha0 : ((1 / 4 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 1 / 4 := by push_cast; ring
    have he0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * z 2) = 1 := by simp
    rw [ha1, ha0, he0] at h
    linear_combination h
  -- Extract equivalence chains and Wronskian annihilators
  obtain ⟨h10, hc1_w, hc0_w⟩ := thetaH2_pair_elim hb1_0 hb1_1
  obtain ⟨h21, _, _⟩ := thetaH2_pair_elim hb2_0 hb2_1
  obtain ⟨h43_e, _, hc3_w⟩ := thetaH2_pair_elim hb4_0 hb4_1
  obtain ⟨h54_e, _, _⟩ := thetaH2_pair_elim hb5_0 hb5_1
  have h43 : c 4 = 0 ↔ c 3 = 0 := by
    rw [← h43_e]
    exact ⟨fun h => mul_eq_zero_of_left h e1, fun h => (mul_eq_zero.mp h).resolve_right he1_ne⟩
  have h54 : c 5 = 0 ↔ c 4 = 0 := by
    rw [← h54_e]
    exact ⟨fun h => mul_eq_zero_of_left h e2, fun h => (mul_eq_zero.mp h).resolve_right he2_ne⟩
  -- Either W_1(z 1) ≠ 0 (forcing c 0 = c 1 = c 2 = 0) or W_4(z 1) ≠ 0 (forcing c 3 = c 4 = c 5 = 0)
  have hsplit : (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0) ∨ (c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0) := by
    by_cases hw1 : theta1 (z 1 + 1 / 4) = 0
    · right
      have hw4 : theta1 (z 1 + 1 / 4 + Complex.I / 2) ≠ 0 :=
        fun h => theta1_ihalf_shift_not_both_zero (z 1 + 1 / 4) ⟨hw1, h⟩
      have harg_sum : Complex.I / 2 + 1 / 4 + z 1 = z 1 + 1 / 4 + Complex.I / 2 := by ring
      rw [harg_sum] at hc3_w
      have hc3 : c 3 = 0 :=
        (mul_eq_zero.mp hc3_w).resolve_right (mul_ne_zero hw4 theta1_ihalf_sub_quarter_ne_zero)
      have hc4 : c 4 = 0 := h43.mpr hc3
      exact ⟨hc3, hc4, h54.mpr hc4⟩
    · left
      have harg1 : (1 : ℂ) / 4 + 0 + z 1 = z 1 + 1 / 4 := by ring
      have harg2 : (1 : ℂ) / 4 - 0 = 1 / 4 := by ring
      rw [harg1, harg2] at hc0_w
      have hc0 : c 0 = 0 :=
        (mul_eq_zero.mp hc0_w).resolve_right (mul_ne_zero hw1 theta1_quarter_ne_zero)
      have hc1 : c 1 = 0 := h10.mpr hc0
      exact ⟨hc0, hc1, h21.mpr hc1⟩
  rcases hsplit with ⟨hc0, hc1, hc2⟩ | ⟨hc3, hc4, hc5⟩
  · -- Case 1: c 0 = c 1 = c 2 = 0; resolve c 3, c 5 via Identity 5 on w₀ - 1/4
    let ζ : ℂ := z 0 - 1 / 4
    have h3_eq : theta3 (z 0 + 3 / 4) = theta3 ζ := by
      unfold theta3
      have : z 0 + 3 / 4 = ζ + 1 := by dsimp only [ζ]; ring
      rw [this, stdTheta_add_one]
    have h5_zero_iff : theta3 (z 0 + ((1 : ℂ) / 4 - Complex.I / 2)) = 0 → theta1 ζ = 0 := by
      intro h0
      unfold theta1 theta3
      have hqp := stdTheta_quasi_period (a := 1) zero_lt_one (ζ + (1 + Complex.I) / 2) (-1)
      have harg : (ζ + (1 + Complex.I) / 2) + ((1 : ℝ) : ℂ) * ((-1 : ℤ) : ℂ) * Complex.I =
          z 0 + ((1 : ℂ) / 4 - Complex.I / 2) := by
        dsimp only [ζ]; push_cast; ring
      rw [harg] at hqp
      have h0' : theta3 (z 0 + ((1 : ℂ) / 4 - Complex.I / 2)) = 0 := h0
      unfold theta3 at h0'
      rw [h0'] at hqp
      have hzero : stdTheta 1 (ζ + (1 + Complex.I) / 2) = 0 :=
        (mul_eq_zero.mp hqp.symm).resolve_left (Complex.exp_ne_zero _)
      rw [hzero, mul_zero]
    by_cases hth3 : theta3 (z 0 + 3 / 4) = 0
    · have h5_ne : theta3 (z 0 + ((1 : ℂ) / 4 - Complex.I / 2)) ≠ 0 := fun h0 =>
        theta3_theta1_not_both_zero ζ ⟨h3_eq ▸ hth3, h5_zero_iff h0⟩
      rw [hc0, zero_mul, zero_sub, neg_eq_zero] at heq0
      have hc5 : c 5 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_right h5_ne)).resolve_right
          (Complex.exp_ne_zero _)
      have hc4 : c 4 = 0 := h54.mp hc5
      have hc3 : c 3 = 0 := h43.mp hc4
      funext r; fin_cases r <;> assumption
    · rw [hc2, zero_mul, sub_zero] at heq3
      have hc3 : c 3 = 0 := (mul_eq_zero.mp heq3).resolve_right hth3
      have hc4 : c 4 = 0 := h43.mpr hc3
      have hc5 : c 5 = 0 := h54.mpr hc4
      funext r; fin_cases r <;> assumption
  · -- Case 2: c 3 = c 4 = c 5 = 0; resolve c 0, c 2 via Identity 3 on w₀
    by_cases hth0 : theta3 (z 0) = 0
    · have hth_half : theta3 (z 0 + 1 / 2) ≠ 0 :=
        fun h => theta3_half_shift_not_both_zero (z 0) ⟨hth0, h⟩
      rw [hc3, zero_mul, zero_sub, neg_eq_zero] at heq3
      have hc2 : c 2 = 0 := (mul_eq_zero.mp heq3).resolve_right hth_half
      have hc1 : c 1 = 0 := h21.mp hc2
      have hc0 : c 0 = 0 := h10.mp hc1
      funext r; fin_cases r <;> assumption
    · rw [hc5, zero_mul, zero_mul, sub_zero] at heq0
      have hc0 : c 0 = 0 := (mul_eq_zero.mp heq0).resolve_right hth0
      have hc1 : c 1 = 0 := h10.mpr hc0
      have hc2 : c 2 = 0 := h21.mpr hc1
      funext r; fin_cases r <;> assumption

theorem ppavG0_conjTranspose_injective (z : AbelianCover 3) :
    Function.Injective (Matrix.toLin' (ppavG0 z)ᴴ) := by
  rw [injective_iff_map_eq_zero]
  intro d hd
  have hstar : star d = 0 := by
    refine ppavG0_leftKernel_trivial z (star d) fun col => ?_
    have hcol := congrArg (fun v : Fin 10 → ℂ => star (v col)) hd
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Pi.zero_apply, star_zero, star_sum, star_mul', star_star] at hcol
    rw [← hcol]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Pi.star_apply, mul_comm]
  simpa using congrArg star hstar

theorem ppavG0_gram_injective (z : AbelianCover 3) :
    Function.Injective (Matrix.toLin' (ppavG0 z * (ppavG0 z)ᴴ)) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  apply (injective_iff_map_eq_zero (Matrix.toLin' (ppavG0 z)ᴴ)).mp (ppavG0_conjTranspose_injective z)
  let w : Fin 10 → ℂ := (ppavG0 z)ᴴ *ᵥ c
  have hdot : ∑ j : Fin 10, star (w j) * w j = 0 := by
    have h0 : dotProduct (star c) ((ppavG0 z * (ppavG0 z)ᴴ) *ᵥ c) = 0 := by
      change dotProduct (star c) (Matrix.toLin' (ppavG0 z * (ppavG0 z)ᴴ) c) = 0
      rw [hc, dotProduct_zero]
    rw [← h0, ← Matrix.mulVec_mulVec]
    simp only [w, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      enter [2, j]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun r _ => ?_
    ring
  have hre : ∑ j : Fin 10, ‖w j‖ ^ 2 = 0 := by
    have h0 := congrArg Complex.re hdot
    simp only [Complex.re_sum, Complex.zero_re] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ‖w j‖ ^ 2 = (starRingEnd ℂ (w j) * w j).re
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  change w = 0
  funext j
  have hj0 : ‖w j‖ ^ 2 = 0 :=
    le_antisymm
      ((Finset.single_le_sum (fun k _ => sq_nonneg ‖w k‖) (Finset.mem_univ j)).trans hre.le)
      (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)

theorem ppavG0_gram_isUnit_det (z : AbelianCover 3) :
    IsUnit (ppavG0 z * (ppavG0 z)ᴴ).det := by
  have hbij : Function.Bijective (Matrix.toLin' (ppavG0 z * (ppavG0 z)ᴴ)) :=
    ⟨ppavG0_gram_injective z,
      LinearMap.injective_iff_surjective.mp (ppavG0_gram_injective z)⟩
  let e := LinearEquiv.ofBijective _ hbij
  have hmul : (ppavG0 z * (ppavG0 z)ᴴ) * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    exact e.apply_symm_apply v
  exact isUnit_iff_exists_inv.mpr
    ⟨(LinearMap.toMatrix' e.symm.toLinearMap).det,
      by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩

/-- `ppavG0 z : ℂ^{10} → ℂ^6` is globally surjective (`rank = 6`) for every `z ∈ ℂ³`. -/
theorem ppavG0_surjective (z : AbelianCover 3) :
    Function.Surjective (Matrix.toLin' (ppavG0 z)) := by
  have hsurj : Function.Surjective (Matrix.toLin' (ppavG0 z * (ppavG0 z)ᴴ)) :=
    LinearMap.injective_iff_surjective.mp (ppavG0_gram_injective z)
  intro b
  obtain ⟨c, hc⟩ := hsurj b
  exact ⟨(ppavG0 z)ᴴ *ᵥ c, by simpa only [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using hc⟩

/-- Every fiber `ker(ppavG0 z)` has complex dimension `4`. -/
theorem ppavG0_ker_finrank (z : AbelianCover 3) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (ppavG0 z))) = 4 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (ppavG0 z))
  have hrange : LinearMap.range (Matrix.toLin' (ppavG0 z)) = ⊤ :=
    LinearMap.range_eq_top.mpr (ppavG0_surjective z)
  rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_fin,
    Module.finrank_pi, Fintype.card_fin] at hrn
  omega

/-! ### 4. Exact unitary-character & Appell–Humbert cocycles, intertwining, and determinant identity -/

/-- `E_B(p_base[n], m + i s)` on `(ppavPeriodData 3).L₀` (`n ∈ Fin 6`). -/
def ppavPBaseEB (n : Fin 6) (l : (ppavPeriodData 3).L₀) : ℂ :=
  let m := ppavLatticeM l
  let s := ppavLatticeS l
  match n with
  | 0 => 0
  | 1 => 0
  | 2 => (1 / 4 : ℂ) * (s 1 : ℂ)
  | 3 => (1 / 4 : ℂ) * (s 1 : ℂ) + (1 / 4 : ℂ) * (s 2 : ℂ)
  | 4 => (1 / 4 : ℂ) * (s 0 : ℂ) + (1 / 4 : ℂ) * (s 2 : ℂ)
  | 5 => (1 / 4 : ℂ) * (s 0 : ℂ) - (1 / 2 : ℂ) * (m 1 : ℂ)

/-- `E_B(nodes[r], m + i s)` on `(ppavPeriodData 3).L₀` (`r ∈ Fin 6`). -/
def ppavNodeEB (r : Fin 6) (l : (ppavPeriodData 3).L₀) : ℂ :=
  let m := ppavLatticeM l
  let s := ppavLatticeS l
  match r with
  | 0 => 0
  | 1 => (1 / 4 : ℂ) * (s 1 : ℂ)
  | 2 => (1 / 4 : ℂ) * (s 1 : ℂ) + (1 / 4 : ℂ) * (s 2 : ℂ)
  | 3 => (1 / 4 : ℂ) * (s 0 : ℂ) + (1 / 4 : ℂ) * (s 1 : ℂ) + (1 / 4 : ℂ) * (s 2 : ℂ)
  | 4 => (1 / 4 : ℂ) * (s 0 : ℂ) + (1 / 4 : ℂ) * (s 2 : ℂ) - (1 / 2 : ℂ) * (m 1 : ℂ)
  | 5 => (1 / 4 : ℂ) * (s 0 : ℂ) - (1 / 2 : ℂ) * (m 1 : ℂ) - (1 / 2 : ℂ) * (m 2 : ℂ)

@[simp] theorem ppavPBaseEB_zero (n : Fin 6) : ppavPBaseEB n 0 = 0 := by
  fin_cases n <;> simp [ppavPBaseEB]

@[simp] theorem ppavNodeEB_zero (r : Fin 6) : ppavNodeEB r 0 = 0 := by
  fin_cases r <;> simp [ppavNodeEB]

theorem ppavPBaseEB_add (n : Fin 6) (l₁ l₂ : (ppavPeriodData 3).L₀) :
    ppavPBaseEB n (l₁ + l₂) = ppavPBaseEB n l₁ + ppavPBaseEB n l₂ := by
  fin_cases n <;>
    simp only [ppavPBaseEB, ppavLatticeM_add, ppavLatticeS_add, Pi.add_apply, Int.cast_add] <;>
    ring

theorem ppavNodeEB_add (r : Fin 6) (l₁ l₂ : (ppavPeriodData 3).L₀) :
    ppavNodeEB r (l₁ + l₂) = ppavNodeEB r l₁ + ppavNodeEB r l₂ := by
  fin_cases r <;>
    simp only [ppavNodeEB, ppavLatticeM_add, ppavLatticeS_add, Pi.add_apply, Int.cast_add] <;>
    ring

/-- Unitary `6 × 6` diagonal flat character cocycle `ppavJ6 l`. -/
def ppavJ6 (l : (ppavPeriodData 3).L₀) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal fun r => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ppavNodeEB r l)

@[simp] theorem ppavJ6_zero : ppavJ6 0 = 1 := by
  ext r s
  by_cases h : r = s
  · subst h; simp [ppavJ6]
  · simp [ppavJ6, h]

theorem ppavJ6_add (l₁ l₂ : (ppavPeriodData 3).L₀) :
    ppavJ6 (l₁ + l₂) = ppavJ6 l₂ * ppavJ6 l₁ := by
  unfold ppavJ6
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext r
  rw [ppavNodeEB_add, ← Complex.exp_add]
  congr 1; ring

theorem ppavJ6_det (l : (ppavPeriodData 3).L₀) :
    (ppavJ6 l).det =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ∑ r : Fin 6, ppavNodeEB r l) := by
  unfold ppavJ6
  rw [Matrix.det_diagonal, ← Complex.exp_sum, Finset.mul_sum]

/-- `2 × 2` parity sign matrix `diag(1, (-1)^m)`. -/
def ppavDiagSign (m : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, (-1 : ℂ) ^ m]

/-- `2 × 2` parity permutation matrix (`1` if `s` even, swap if `s` odd). -/
def ppavPermParity (s : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if s % 2 = 0 then 1 else !![(0 : ℂ), 1; 1, 0]

theorem ppavPermParity_mul_diagSign (s m : ℤ) :
    ppavPermParity s * ppavDiagSign m =
      (-1 : ℂ) ^ (s * m) • (ppavDiagSign m * ppavPermParity s) := by
  unfold ppavPermParity ppavDiagSign
  by_cases hs : s % 2 = 0
  · simp only [hs, ↓reduceIte, Matrix.one_mul, Matrix.mul_one]
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, s = 2 * k := ⟨s / 2, by omega⟩
    rw [show 2 * k * m = 2 * (k * m) by ring,
      zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_smul]
  · simp only [hs, ↓reduceIte]
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, s = 2 * k + 1 := ⟨(s - 1) / 2, by omega⟩
    rw [show (2 * k + 1) * m = 2 * (k * m) + m by ring,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
    have hm2 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hm2]

theorem ppavDiagSign_mul (m₁ m₂ : ℤ) :
    ppavDiagSign m₂ * ppavDiagSign m₁ = ppavDiagSign (m₁ + m₂) := by
  have hadd : (-1 : ℂ) ^ m₂ * (-1 : ℂ) ^ m₁ = (-1 : ℂ) ^ (m₁ + m₂) := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), add_comm]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [ppavDiagSign, Matrix.mul_apply, Fin.sum_univ_two, hadd]

theorem ppavPermParity_mul (s₁ s₂ : ℤ) :
    ppavPermParity s₂ * ppavPermParity s₁ = ppavPermParity (s₁ + s₂) := by
  unfold ppavPermParity
  by_cases h1 : s₁ % 2 = 0 <;> by_cases h2 : s₂ % 2 = 0
  · have h12 : (s₁ + s₂) % 2 = 0 := by omega
    simp only [h2, h1, h12, ↓reduceIte, Matrix.one_mul]
  · have h12 : (s₁ + s₂) % 2 ≠ 0 := by omega
    simp only [h2, h1, h12, ↓reduceIte, Matrix.mul_one]
  · have h12 : (s₁ + s₂) % 2 ≠ 0 := by omega
    simp only [h2, h1, h12, ↓reduceIte, Matrix.one_mul]
  · have h12 : (s₁ + s₂) % 2 = 0 := by omega
    simp only [h2, h1, h12, ↓reduceIte]
    ext a b; fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem ppavDiagSign_mul_permParity_det (m s : ℤ) :
    (ppavDiagSign m * ppavPermParity s).det = (-1 : ℂ) ^ (m + s) := by
  rw [Matrix.det_mul, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  congr 1
  · simp [ppavDiagSign, Matrix.det_fin_two]
  · unfold ppavPermParity
    by_cases hs : s % 2 = 0
    · simp only [hs, ↓reduceIte]
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, s = 2 * k := ⟨s / 2, by omega⟩
      rw [Matrix.det_one, zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    · simp only [hs, ↓reduceIte]
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, s = 2 * k + 1 := ⟨(s - 1) / 2, by omega⟩
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one, one_mul]
      norm_num [Matrix.det_fin_two]

/-- `1 × 1` automorphy block for level-`1` components `n ∈ {0, 3}`. -/
def ppavBlock1 (eb α w : ℂ) (s : ℤ) : Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ _ =>
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * eb -
      (Real.pi : ℂ) * (s : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (α + w))

/-- `2 × 2` automorphy block for level-`2` components `n ∈ {1, 2, 4, 5}` (`α_n = 0`). -/
def ppavBlock2 (eb w : ℂ) (m s : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * eb -
      ((Real.pi : ℂ) / 2) * (s : ℂ) ^ 2 +
      (Real.pi : ℂ) * Complex.I * (s : ℂ) * w) •
    (ppavDiagSign m * ppavPermParity s)

theorem ppavBlock1_zero (α w : ℂ) : ppavBlock1 0 α w 0 = 1 := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [ppavBlock1]

theorem ppavBlock2_zero (w : ℂ) : ppavBlock2 0 w 0 0 = 1 := by
  unfold ppavBlock2
  have h1 : ppavDiagSign 0 = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [ppavDiagSign]
  have h2 : ppavPermParity 0 = 1 := by simp [ppavPermParity]
  rw [h1, h2, Matrix.mul_one]
  simp

theorem ppavBlock1_cocycle (eb₁ eb₂ α w : ℂ) (m₁ s₁ s₂ : ℤ) :
    ppavBlock1 eb₂ α (w + (m₁ : ℂ) + (s₁ : ℂ) * Complex.I) s₂ * ppavBlock1 eb₁ α w s₁ =
      ppavBlock1 (eb₁ + eb₂) α w (s₁ + s₂) := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, ppavBlock1]
  rw [← Complex.exp_add]
  have hexp :
      (-2 * (Real.pi : ℂ) * Complex.I * eb₂ - (Real.pi : ℂ) * (s₂ : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (s₂ : ℂ) * (α + (w + (m₁ : ℂ) + (s₁ : ℂ) * Complex.I))) +
      (-2 * (Real.pi : ℂ) * Complex.I * eb₁ - (Real.pi : ℂ) * (s₁ : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (s₁ : ℂ) * (α + w)) =
      (-2 * (Real.pi : ℂ) * Complex.I * (eb₁ + eb₂) -
        (Real.pi : ℂ) * ((s₁ + s₂ : ℤ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * ((s₁ + s₂ : ℤ) : ℂ) * (α + w)) +
      ((s₂ * m₁ : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (2 * (Real.pi : ℂ) * (s₂ : ℂ) * (s₁ : ℂ)) * hI2
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem ppavBlock2_cocycle (eb₁ eb₂ w : ℂ) (m₁ m₂ s₁ s₂ : ℤ) :
    ppavBlock2 eb₂ (w + (m₁ : ℂ) + (s₁ : ℂ) * Complex.I) m₂ s₂ * ppavBlock2 eb₁ w m₁ s₁ =
      ppavBlock2 (eb₁ + eb₂) w (m₁ + m₂) (s₁ + s₂) := by
  unfold ppavBlock2
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmat : (ppavDiagSign m₂ * ppavPermParity s₂) * (ppavDiagSign m₁ * ppavPermParity s₁) =
      (-1 : ℂ) ^ (s₂ * m₁) • (ppavDiagSign (m₁ + m₂) * ppavPermParity (s₁ + s₂)) := by
    have hmid : ppavDiagSign m₂ * (ppavPermParity s₂ * ppavDiagSign m₁) * ppavPermParity s₁ =
        (-1 : ℂ) ^ (s₂ * m₁) •
          ((ppavDiagSign m₂ * ppavDiagSign m₁) * (ppavPermParity s₂ * ppavPermParity s₁)) := by
      rw [ppavPermParity_mul_diagSign, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    rw [show (ppavDiagSign m₂ * ppavPermParity s₂) * (ppavDiagSign m₁ * ppavPermParity s₁) =
        ppavDiagSign m₂ * (ppavPermParity s₂ * ppavDiagSign m₁) * ppavPermParity s₁ by
          simp only [Matrix.mul_assoc],
      hmid, ppavDiagSign_mul, ppavPermParity_mul]
  rw [hmat, smul_smul]
  congr 1
  rw [← Complex.exp_add]
  have hexp :
      (-2 * (Real.pi : ℂ) * Complex.I * eb₂ - ((Real.pi : ℂ) / 2) * (s₂ : ℂ) ^ 2 +
        (Real.pi : ℂ) * Complex.I * (s₂ : ℂ) * (w + (m₁ : ℂ) + (s₁ : ℂ) * Complex.I)) +
      (-2 * (Real.pi : ℂ) * Complex.I * eb₁ - ((Real.pi : ℂ) / 2) * (s₁ : ℂ) ^ 2 +
        (Real.pi : ℂ) * Complex.I * (s₁ : ℂ) * w) =
      (-2 * (Real.pi : ℂ) * Complex.I * (eb₁ + eb₂) -
        ((Real.pi : ℂ) / 2) * ((s₁ + s₂ : ℤ) : ℂ) ^ 2 +
        (Real.pi : ℂ) * Complex.I * ((s₁ + s₂ : ℤ) : ℂ) * w) +
      ((s₂ * m₁ : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((Real.pi : ℂ) * (s₂ : ℂ) * (s₁ : ℂ)) * hI2
  rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, mul_assoc,
    ← zpow_add₀ (by norm_num), show s₂ * m₁ + s₂ * m₁ = 2 * (s₂ * m₁) by ring,
    zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]

theorem ppavBlock1_det (eb α w : ℂ) (s : ℤ) :
    (ppavBlock1 eb α w s).det =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * eb -
        (Real.pi : ℂ) * (s : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (α + w)) := by
  simp [ppavBlock1, Matrix.det_unique]

theorem ppavBlock2_det (eb w : ℂ) (m s : ℤ) :
    (ppavBlock2 eb w m s).det =
      (-1 : ℂ) ^ (m + s) *
        Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * eb -
          (Real.pi : ℂ) * (s : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * w) := by
  unfold ppavBlock2
  rw [Matrix.det_smul, Fintype.card_fin, ppavDiagSign_mul_permParity_det, mul_comm, sq,
    ← Complex.exp_add]
  congr 2; ring

/-- 1D intertwining identity for `ppavEvalH1` under `w ↦ w + m + i s`. -/
theorem ppavEvalH1_intertwine (u₀ u₁ : ℝ) (eb α w : ℂ) (m s : ℤ) :
    ppavEvalH1 u₀ u₁ α (w + (m : ℂ) + (s : ℂ) * Complex.I) * ppavBlock1 eb α w s 0 0 =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (eb + (u₀ : ℂ) * (s : ℂ) - (u₁ : ℂ) * (m : ℂ))) *
        ppavEvalH1 u₀ u₁ α w := by
  unfold ppavEvalH1 ppavBlock1 thetaH1 theta3
  have harg : ((u₀ : ℂ) + (u₁ : ℂ) * Complex.I + α) + (w + (m : ℂ) + (s : ℂ) * Complex.I) =
      (((u₀ : ℂ) + (u₁ : ℂ) * Complex.I + α + w) + ((1 : ℝ) : ℂ) * (s : ℂ) * Complex.I) +
        (m : ℂ) := by
    push_cast; ring
  rw [harg, stdTheta_add_int, stdTheta_quasi_period zero_lt_one]
  have hmul :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u₁ : ℂ) *
          (w + (m : ℂ) + (s : ℂ) * Complex.I)) *
        (Complex.exp (((1 : ℝ) : ℂ) * (Real.pi : ℂ) * (s : ℂ) ^ 2 -
            2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) *
              ((u₀ : ℂ) + (u₁ : ℂ) * Complex.I + α + w)) *
          stdTheta 1 ((u₀ : ℂ) + (u₁ : ℂ) * Complex.I + α + w)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * eb - (Real.pi : ℂ) * (s : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (α + w)) =
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u₁ : ℂ) *
          (w + (m : ℂ) + (s : ℂ) * Complex.I)) *
        Complex.exp (((1 : ℝ) : ℂ) * (Real.pi : ℂ) * (s : ℂ) ^ 2 -
            2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) *
              ((u₀ : ℂ) + (u₁ : ℂ) * Complex.I + α + w)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * eb - (Real.pi : ℂ) * (s : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (α + w))) *
        stdTheta 1 ((u₀ : ℂ) + (u₁ : ℂ) * Complex.I + α + w) := by ring
  rw [hmul, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination 0 * hI2

/-- 1D intertwining identity for the level-`2` row vector `[ppavEvalH2 0, ppavEvalH2 1]` under
`w ↦ w + m + i s`. -/
theorem ppavEvalH2_intertwine (u₀ u₁ : ℝ) (eb w : ℂ) (m s : ℤ) (b : Fin 2) :
    (∑ a : Fin 2, ppavEvalH2 a u₀ u₁ (w + (m : ℂ) + (s : ℂ) * Complex.I) *
      ppavBlock2 eb w m s a b) =
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (eb + (u₀ : ℂ) * (s : ℂ) - (u₁ : ℂ) * (m : ℂ))) *
      ppavEvalH2 b u₀ u₁ w := by
  let u : ℂ := (u₀ : ℂ) + (u₁ : ℂ) * Complex.I
  have hH0 : ∀ (ks : ℤ),
      thetaH2 0 u (w + (m : ℂ) + ((2 * ks : ℤ) : ℂ) * Complex.I) =
        Complex.exp (2 * (Real.pi : ℂ) * (ks : ℂ) ^ 2 -
          2 * (Real.pi : ℂ) * Complex.I * (ks : ℂ) * (2 * u + w)) * thetaH2 0 u w := by
    intro ks
    simp only [thetaH2, ↓reduceIte, theta3_2i]
    have harg : 2 * u + (w + (m : ℂ) + ((2 * ks : ℤ) : ℂ) * Complex.I) =
        ((2 * u + w) + ((2 : ℝ) : ℂ) * (ks : ℂ) * Complex.I) + (m : ℂ) := by
      push_cast; ring
    rw [harg, stdTheta_add_int, stdTheta_quasi_period (by norm_num)]
    push_cast; rfl
  have hH0_odd : ∀ (ks : ℤ),
      thetaH2 0 u (w + (m : ℂ) + ((2 * ks + 1 : ℤ) : ℂ) * Complex.I) =
        Complex.exp (((Real.pi : ℂ) / 2) * ((2 * ks + 1 : ℤ) : ℂ) ^ 2 -
          (Real.pi : ℂ) * Complex.I * ((2 * ks + 1 : ℤ) : ℂ) * (2 * u + w)) * thetaH2 1 u w := by
    intro ks
    have h0_def : thetaH2 0 u (w + (m : ℂ) + ((2 * ks + 1 : ℤ) : ℂ) * Complex.I) =
        stdTheta 2 (2 * u + (w + (m : ℂ) + ((2 * ks + 1 : ℤ) : ℂ) * Complex.I)) := rfl
    have h1_def : thetaH2 1 u w =
        Complex.exp (-(Real.pi : ℂ) / 2 + 2 * (Real.pi : ℂ) * Complex.I * (u + w / 2)) *
          stdTheta 2 (2 * u + w + Complex.I) := rfl
    rw [h0_def, h1_def]
    have harg : 2 * u + (w + (m : ℂ) + ((2 * ks + 1 : ℤ) : ℂ) * Complex.I) =
        ((2 * u + w + Complex.I) + ((2 : ℝ) : ℂ) * (ks : ℂ) * Complex.I) + (m : ℂ) := by
      push_cast; ring
    rw [harg, stdTheta_add_int, stdTheta_quasi_period (by norm_num), ← mul_assoc,
      ← Complex.exp_add]
    congr 1; congr 1
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-2 * (Real.pi : ℂ) * (ks : ℂ)) * hI2
  have hH1_even : ∀ (ks : ℤ),
      thetaH2 1 u (w + (m : ℂ) + ((2 * ks : ℤ) : ℂ) * Complex.I) =
        (-1 : ℂ) ^ m *
          Complex.exp (2 * (Real.pi : ℂ) * (ks : ℂ) ^ 2 -
            2 * (Real.pi : ℂ) * Complex.I * (ks : ℂ) * (2 * u + w)) * thetaH2 1 u w := by
    intro ks
    have h1_lhs : thetaH2 1 u (w + (m : ℂ) + ((2 * ks : ℤ) : ℂ) * Complex.I) =
        Complex.exp (-(Real.pi : ℂ) / 2 +
            2 * (Real.pi : ℂ) * Complex.I * (u + (w + (m : ℂ) + ((2 * ks : ℤ) : ℂ) * Complex.I) / 2)) *
          stdTheta 2 (2 * u + (w + (m : ℂ) + ((2 * ks : ℤ) : ℂ) * Complex.I) + Complex.I) := rfl
    have h1_rhs : thetaH2 1 u w =
        Complex.exp (-(Real.pi : ℂ) / 2 + 2 * (Real.pi : ℂ) * Complex.I * (u + w / 2)) *
          stdTheta 2 (2 * u + w + Complex.I) := rfl
    rw [h1_lhs, h1_rhs]
    have harg : 2 * u + (w + (m : ℂ) + ((2 * ks : ℤ) : ℂ) * Complex.I) + Complex.I =
        ((2 * u + w + Complex.I) + ((2 : ℝ) : ℂ) * (ks : ℂ) * Complex.I) + (m : ℂ) := by
      push_cast; ring
    rw [harg, stdTheta_add_int, stdTheta_quasi_period (by norm_num)]
    have hexp_m :
        Complex.exp (-(Real.pi : ℂ) / 2 +
            2 * (Real.pi : ℂ) * Complex.I * (u + (w + (m : ℂ) + ((2 * ks : ℤ) : ℂ) * Complex.I) / 2)) *
          Complex.exp (((2 : ℝ) : ℂ) * (Real.pi : ℂ) * (ks : ℂ) ^ 2 -
            2 * (Real.pi : ℂ) * Complex.I * (ks : ℂ) * (2 * u + w + Complex.I)) =
        (-1 : ℂ) ^ m *
          Complex.exp (2 * (Real.pi : ℂ) * (ks : ℂ) ^ 2 -
            2 * (Real.pi : ℂ) * Complex.I * (ks : ℂ) * (2 * u + w)) *
          Complex.exp (-(Real.pi : ℂ) / 2 + 2 * (Real.pi : ℂ) * Complex.I * (u + w / 2)) := by
      have hsplit :
          (-(Real.pi : ℂ) / 2 +
              2 * (Real.pi : ℂ) * Complex.I * (u + (w + (m : ℂ) + ((2 * ks : ℤ) : ℂ) * Complex.I) / 2)) +
            (((2 : ℝ) : ℂ) * (Real.pi : ℂ) * (ks : ℂ) ^ 2 -
              2 * (Real.pi : ℂ) * Complex.I * (ks : ℂ) * (2 * u + w + Complex.I)) =
          (m : ℂ) * ((Real.pi : ℂ) * Complex.I) +
            (2 * (Real.pi : ℂ) * (ks : ℂ) ^ 2 -
              2 * (Real.pi : ℂ) * Complex.I * (ks : ℂ) * (2 * u + w)) +
            (-(Real.pi : ℂ) / 2 + 2 * (Real.pi : ℂ) * Complex.I * (u + w / 2)) := by
        push_cast; ring
      rw [← Complex.exp_add, hsplit, Complex.exp_add, Complex.exp_add,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    calc _ = (Complex.exp (-(Real.pi : ℂ) / 2 +
              2 * (Real.pi : ℂ) * Complex.I *
                (u + (w + (m : ℂ) + ((2 * ks : ℤ) : ℂ) * Complex.I) / 2)) *
            Complex.exp (((2 : ℝ) : ℂ) * (Real.pi : ℂ) * (ks : ℂ) ^ 2 -
              2 * (Real.pi : ℂ) * Complex.I * (ks : ℂ) * (2 * u + w + Complex.I))) *
            stdTheta 2 (2 * u + w + Complex.I) := by ring
      _ = _ := by rw [hexp_m]; ring
  have hH1_odd : ∀ (ks : ℤ),
      thetaH2 1 u (w + (m : ℂ) + ((2 * ks + 1 : ℤ) : ℂ) * Complex.I) =
        (-1 : ℂ) ^ m *
          Complex.exp (((Real.pi : ℂ) / 2) * ((2 * ks + 1 : ℤ) : ℂ) ^ 2 -
            (Real.pi : ℂ) * Complex.I * ((2 * ks + 1 : ℤ) : ℂ) * (2 * u + w)) * thetaH2 0 u w := by
    intro ks
    have h1_lhs : thetaH2 1 u (w + (m : ℂ) + ((2 * ks + 1 : ℤ) : ℂ) * Complex.I) =
        Complex.exp (-(Real.pi : ℂ) / 2 +
            2 * (Real.pi : ℂ) * Complex.I *
              (u + (w + (m : ℂ) + ((2 * ks + 1 : ℤ) : ℂ) * Complex.I) / 2)) *
          stdTheta 2 (2 * u + (w + (m : ℂ) + ((2 * ks + 1 : ℤ) : ℂ) * Complex.I) + Complex.I) := rfl
    have h0_rhs : thetaH2 0 u w = stdTheta 2 (2 * u + w) := rfl
    rw [h1_lhs, h0_rhs]
    have harg : 2 * u + (w + (m : ℂ) + ((2 * ks + 1 : ℤ) : ℂ) * Complex.I) + Complex.I =
        ((2 * u + w) + ((2 : ℝ) : ℂ) * ((ks + 1 : ℤ) : ℂ) * Complex.I) + (m : ℂ) := by
      push_cast; ring
    rw [harg, stdTheta_add_int, stdTheta_quasi_period (by norm_num), ← mul_assoc,
      ← Complex.exp_add]
    have hexp_m :
        (-(Real.pi : ℂ) / 2 +
            2 * (Real.pi : ℂ) * Complex.I *
              (u + (w + (m : ℂ) + ((2 * ks + 1 : ℤ) : ℂ) * Complex.I) / 2)) +
          (((2 : ℝ) : ℂ) * (Real.pi : ℂ) * ((ks + 1 : ℤ) : ℂ) ^ 2 -
            2 * (Real.pi : ℂ) * Complex.I * ((ks + 1 : ℤ) : ℂ) * (2 * u + w)) =
        (m : ℂ) * ((Real.pi : ℂ) * Complex.I) +
          (((Real.pi : ℂ) / 2) * ((2 * ks + 1 : ℤ) : ℂ) ^ 2 -
            (Real.pi : ℂ) * Complex.I * ((2 * ks + 1 : ℤ) : ℂ) * (2 * u + w)) := by
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination ((Real.pi : ℂ) * (2 * (ks : ℂ) + 1)) * hI2
    rw [hexp_m, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hfold : (u₀ : ℂ) + (u₁ : ℂ) * Complex.I = u := rfl
  have hsign2 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show m + m = 2 * m by ring, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  revert b
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [Fin.sum_univ_two]
    unfold ppavBlock2 ppavEvalH2 ppavPermParity
    rw [hfold]
    by_cases hs : s % 2 = 0
    · simp only [hs, ↓reduceIte, Matrix.mul_one]
      obtain ⟨ks, rfl⟩ : ∃ ks : ℤ, s = 2 * ks := ⟨s / 2, by omega⟩
      have hd00 : ppavDiagSign m 0 0 = 1 := rfl
      have hd10 : ppavDiagSign m 1 0 = 0 := rfl
      simp only [Matrix.smul_apply, smul_eq_mul, hd00, hd10, mul_zero, add_zero, mul_one]
      rw [hH0 ks]
      have hmul :
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u₁ : ℂ) *
              (w + (m : ℂ) + ((2 * ks : ℤ) : ℂ) * Complex.I)) *
            (Complex.exp (2 * (Real.pi : ℂ) * (ks : ℂ) ^ 2 -
                2 * (Real.pi : ℂ) * Complex.I * (ks : ℂ) * (2 * u + w)) * thetaH2 0 u w) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * eb -
              ((Real.pi : ℂ) / 2) * ((2 * ks : ℤ) : ℂ) ^ 2 +
              (Real.pi : ℂ) * Complex.I * ((2 * ks : ℤ) : ℂ) * w) =
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u₁ : ℂ) *
              (w + (m : ℂ) + ((2 * ks : ℤ) : ℂ) * Complex.I)) *
            Complex.exp (2 * (Real.pi : ℂ) * (ks : ℂ) ^ 2 -
              2 * (Real.pi : ℂ) * Complex.I * (ks : ℂ) * (2 * u + w)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * eb -
              ((Real.pi : ℂ) / 2) * ((2 * ks : ℤ) : ℂ) ^ 2 +
              (Real.pi : ℂ) * Complex.I * ((2 * ks : ℤ) : ℂ) * w)) * thetaH2 0 u w := by ring
      rw [hmul, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; congr 1
      dsimp only [u]; push_cast; ring
    · simp only [hs, ↓reduceIte]
      obtain ⟨ks, rfl⟩ : ∃ ks : ℤ, s = 2 * ks + 1 := ⟨(s - 1) / 2, by omega⟩
      have hmat00 : (ppavDiagSign m * !![(0 : ℂ), 1; 1, 0]) 0 0 = 0 := by
        simp [ppavDiagSign, Matrix.mul_apply, Fin.sum_univ_two]
      have hmat10 : (ppavDiagSign m * !![(0 : ℂ), 1; 1, 0]) 1 0 = (-1 : ℂ) ^ m := by
        simp [ppavDiagSign, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.smul_apply, smul_eq_mul, hmat00, hmat10, mul_zero, zero_add]
      rw [hH1_odd ks]
      have hmul :
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u₁ : ℂ) *
              (w + (m : ℂ) + ((2 * ks + 1 : ℤ) : ℂ) * Complex.I)) *
            ((-1 : ℂ) ^ m *
              Complex.exp (((Real.pi : ℂ) / 2) * ((2 * ks + 1 : ℤ) : ℂ) ^ 2 -
                (Real.pi : ℂ) * Complex.I * ((2 * ks + 1 : ℤ) : ℂ) * (2 * u + w)) * thetaH2 0 u w) *
            (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * eb -
                ((Real.pi : ℂ) / 2) * ((2 * ks + 1 : ℤ) : ℂ) ^ 2 +
                (Real.pi : ℂ) * Complex.I * ((2 * ks + 1 : ℤ) : ℂ) * w) * (-1 : ℂ) ^ m) =
          ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
            ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u₁ : ℂ) *
                (w + (m : ℂ) + ((2 * ks + 1 : ℤ) : ℂ) * Complex.I)) *
              Complex.exp (((Real.pi : ℂ) / 2) * ((2 * ks + 1 : ℤ) : ℂ) ^ 2 -
                (Real.pi : ℂ) * Complex.I * ((2 * ks + 1 : ℤ) : ℂ) * (2 * u + w)) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * eb -
                ((Real.pi : ℂ) / 2) * ((2 * ks + 1 : ℤ) : ℂ) ^ 2 +
                (Real.pi : ℂ) * Complex.I * ((2 * ks + 1 : ℤ) : ℂ) * w)) * thetaH2 0 u w) := by ring
      rw [hmul, hsign2, one_mul, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 1; congr 1
      dsimp only [u]; push_cast; ring
  · rw [Fin.sum_univ_two]
    unfold ppavBlock2 ppavEvalH2 ppavPermParity
    rw [hfold]
    by_cases hs : s % 2 = 0
    · simp only [hs, ↓reduceIte, Matrix.mul_one]
      obtain ⟨ks, rfl⟩ : ∃ ks : ℤ, s = 2 * ks := ⟨s / 2, by omega⟩
      have hd01 : ppavDiagSign m 0 1 = 0 := rfl
      have hd11 : ppavDiagSign m 1 1 = (-1 : ℂ) ^ m := rfl
      simp only [Matrix.smul_apply, smul_eq_mul, hd01, hd11, mul_zero, zero_add]
      rw [hH1_even ks]
      have hmul :
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u₁ : ℂ) *
              (w + (m : ℂ) + ((2 * ks : ℤ) : ℂ) * Complex.I)) *
            ((-1 : ℂ) ^ m *
              Complex.exp (2 * (Real.pi : ℂ) * (ks : ℂ) ^ 2 -
                2 * (Real.pi : ℂ) * Complex.I * (ks : ℂ) * (2 * u + w)) * thetaH2 1 u w) *
            (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * eb -
                ((Real.pi : ℂ) / 2) * ((2 * ks : ℤ) : ℂ) ^ 2 +
                (Real.pi : ℂ) * Complex.I * ((2 * ks : ℤ) : ℂ) * w) * (-1 : ℂ) ^ m) =
          ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
            ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u₁ : ℂ) *
                (w + (m : ℂ) + ((2 * ks : ℤ) : ℂ) * Complex.I)) *
              Complex.exp (2 * (Real.pi : ℂ) * (ks : ℂ) ^ 2 -
                2 * (Real.pi : ℂ) * Complex.I * (ks : ℂ) * (2 * u + w)) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * eb -
                ((Real.pi : ℂ) / 2) * ((2 * ks : ℤ) : ℂ) ^ 2 +
                (Real.pi : ℂ) * Complex.I * ((2 * ks : ℤ) : ℂ) * w)) * thetaH2 1 u w) := by ring
      rw [hmul, hsign2, one_mul, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 1; congr 1
      dsimp only [u]; push_cast; ring
    · simp only [hs, ↓reduceIte]
      obtain ⟨ks, rfl⟩ : ∃ ks : ℤ, s = 2 * ks + 1 := ⟨(s - 1) / 2, by omega⟩
      have hmat01 : (ppavDiagSign m * !![(0 : ℂ), 1; 1, 0]) 0 1 = 1 := by
        simp [ppavDiagSign, Matrix.mul_apply, Fin.sum_univ_two]
      have hmat11 : (ppavDiagSign m * !![(0 : ℂ), 1; 1, 0]) 1 1 = 0 := by
        simp [ppavDiagSign, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.smul_apply, smul_eq_mul, hmat01, hmat11, mul_zero, add_zero, mul_one]
      rw [hH0_odd ks]
      have hmul :
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u₁ : ℂ) *
              (w + (m : ℂ) + ((2 * ks + 1 : ℤ) : ℂ) * Complex.I)) *
            (Complex.exp (((Real.pi : ℂ) / 2) * ((2 * ks + 1 : ℤ) : ℂ) ^ 2 -
                (Real.pi : ℂ) * Complex.I * ((2 * ks + 1 : ℤ) : ℂ) * (2 * u + w)) * thetaH2 1 u w) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * eb -
              ((Real.pi : ℂ) / 2) * ((2 * ks + 1 : ℤ) : ℂ) ^ 2 +
              (Real.pi : ℂ) * Complex.I * ((2 * ks + 1 : ℤ) : ℂ) * w) =
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u₁ : ℂ) *
              (w + (m : ℂ) + ((2 * ks + 1 : ℤ) : ℂ) * Complex.I)) *
            Complex.exp (((Real.pi : ℂ) / 2) * ((2 * ks + 1 : ℤ) : ℂ) ^ 2 -
              (Real.pi : ℂ) * Complex.I * ((2 * ks + 1 : ℤ) : ℂ) * (2 * u + w)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * eb -
              ((Real.pi : ℂ) / 2) * ((2 * ks + 1 : ℤ) : ℂ) ^ 2 +
              (Real.pi : ℂ) * Complex.I * ((2 * ks + 1 : ℤ) : ℂ) * w)) * thetaH2 1 u w := by ring
      rw [hmul, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; congr 1
      dsimp only [u]; push_cast; ring

/-- Structured 6-block index type `(1 + 2) + (2 + 1) + (2 + 2) = 10`. -/
abbrev PPAVBlockIdx10 : Type :=
  ((Fin 1 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 1)) ⊕ (Fin 2 ⊕ Fin 2)

/-- Canonical bijection `PPAVBlockIdx10 ≃ Fin 10` matching columns `[0],[1,2],[3,4],[5],[6,7],[8,9]`. -/
def ppavBlock10Equiv : PPAVBlockIdx10 ≃ Fin 10 :=
  ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv).sumCongr finSumFinEquiv
    |>.trans finSumFinEquiv

/-- Block-diagonal `10 × 10` matrix built from the 6 curve-component blocks via `Matrix.fromBlocks`. -/
def ppavJE10Raw (l : (ppavPeriodData 3).L₀) (z : AbelianCover 3) :
    Matrix PPAVBlockIdx10 PPAVBlockIdx10 ℂ :=
  let m := ppavLatticeM l
  let s := ppavLatticeS l
  let B0 := ppavBlock1 (ppavPBaseEB 0 l) 0 (z 0) (s 0)
  let B1 := ppavBlock2 (ppavPBaseEB 1 l) (z 1) (m 1) (s 1)
  let B2 := ppavBlock2 (ppavPBaseEB 2 l) (z 2) (m 2) (s 2)
  let B3 := ppavBlock1 (ppavPBaseEB 3 l) (1 / 2) (z 0) (s 0)
  let B4 := ppavBlock2 (ppavPBaseEB 4 l) (z 1) (m 1) (s 1)
  let B5 := ppavBlock2 (ppavPBaseEB 5 l) (z 2) (m 2) (s 2)
  Matrix.fromBlocks
    (Matrix.fromBlocks
      (Matrix.fromBlocks B0 0 0 B1) 0 0
      (Matrix.fromBlocks B2 0 0 B3))
    0 0
    (Matrix.fromBlocks B4 0 0 B5)

/-- Rank-`10` automorphy cocycle `ppavJE10 l z : Matrix (Fin 10) (Fin 10) ℂ` of `ℰ_{10}`. -/
def ppavJE10 (l : (ppavPeriodData 3).L₀) (z : AbelianCover 3) : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.reindex ppavBlock10Equiv ppavBlock10Equiv (ppavJE10Raw l z)

@[simp] theorem ppavJE10_zero (z : AbelianCover 3) : ppavJE10 0 z = 1 := by
  unfold ppavJE10 ppavJE10Raw
  simp only [ppavPBaseEB_zero, ppavLatticeM_zero, ppavLatticeS_zero, Pi.zero_apply,
    ppavBlock1_zero, ppavBlock2_zero, Matrix.fromBlocks_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

theorem ppavJE10_cocycle (l₁ l₂ : (ppavPeriodData 3).L₀) (z : AbelianCover 3) :
    ppavJE10 l₂ (z + ppavZCoord l₁.val) * ppavJE10 l₁ z = ppavJE10 (l₁ + l₂) z := by
  unfold ppavJE10
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv]
  congr 1
  unfold ppavJE10Raw
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hz : ∀ d : Fin 3, (z + ppavZCoord l₁.val) d =
      z d + (ppavLatticeM l₁ d : ℂ) + (ppavLatticeS l₁ d : ℂ) * Complex.I := by
    intro d; rw [Pi.add_apply, ppavZCoord_L0, ← add_assoc]
  simp only [hz, ppavBlock1_cocycle, ppavBlock2_cocycle, ppavPBaseEB_add,
    ppavLatticeM_add, ppavLatticeS_add, Pi.add_apply]

theorem ppavJE10_det (l : (ppavPeriodData 3).L₀) (z : AbelianCover 3) :
    (ppavJE10 l z).det =
      (ppavBlock1 (ppavPBaseEB 0 l) 0 (z 0) (ppavLatticeS l 0)).det *
      (ppavBlock2 (ppavPBaseEB 1 l) (z 1) (ppavLatticeM l 1) (ppavLatticeS l 1)).det *
      (ppavBlock2 (ppavPBaseEB 2 l) (z 2) (ppavLatticeM l 2) (ppavLatticeS l 2)).det *
      (ppavBlock1 (ppavPBaseEB 3 l) (1 / 2) (z 0) (ppavLatticeS l 0)).det *
      (ppavBlock2 (ppavPBaseEB 4 l) (z 1) (ppavLatticeM l 1) (ppavLatticeS l 1)).det *
      (ppavBlock2 (ppavPBaseEB 5 l) (z 2) (ppavLatticeM l 2) (ppavLatticeS l 2)).det := by
  unfold ppavJE10 ppavJE10Raw
  rw [Matrix.det_reindex_self,
    Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁]
  ring

theorem contDiff_ppavJE10_entry (l : (ppavPeriodData 3).L₀) (i j : Fin 10) :
    ContDiff ℂ ∞ (fun y : AbelianCover 3 => ppavJE10 l (ppavZCoord y) i j) := by
  have hz : ∀ d : Fin 3, ContDiff ℂ ∞ (fun y : AbelianCover 3 => ppavZCoord y d) :=
    fun d => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) d).contDiff).comp
      contDiff_ppavZCoord
  unfold ppavJE10
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases h1 : ppavBlock10Equiv.symm i with (((i0 | i1) | (i2 | i3)) | (i4 | i5)) <;>
    rcases h2 : ppavBlock10Equiv.symm j with (((j0 | j1) | (j2 | j3)) | (j4 | j5)) <;>
    dsimp only [ppavJE10Raw, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  all_goals
    first
    | exact contDiff_const
    | (dsimp only [ppavBlock1];
       exact Complex.contDiff_exp.comp
         (contDiff_const.add (contDiff_const.mul (contDiff_const.add (hz _)))))
    | (dsimp only [ppavBlock2, Matrix.smul_apply, smul_eq_mul];
       exact (Complex.contDiff_exp.comp
         (contDiff_const.add (contDiff_const.mul (hz _)))).mul contDiff_const)

/-- Principal theta line-bundle cocycle `ppavJTheta l z` (twisted by the `Pic⁰(Y₀)` fourth-root
character trivializing `det E₀`). -/
def ppavJTheta (l : (ppavPeriodData 3).L₀) (z : AbelianCover 3) : ℂ :=
  let p := ppavLatticeP l
  let q := ppavLatticeQ l
  let s := ppavLatticeS l
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (-(1 / 8 : ℂ) * (p 1 : ℂ) - (1 / 8 : ℂ) * (q 0 : ℂ) -
        (1 / 8 : ℂ) * (q 1 : ℂ) - (1 / 16 : ℂ) * (q 2 : ℂ)) +
    ((Real.pi : ℂ) / 2) * (∑ i : Fin 3, (s i : ℂ) ^ 2) -
    (Real.pi : ℂ) * Complex.I * (∑ i : Fin 3, (s i : ℂ) * z i))

@[simp] theorem ppavJTheta_zero (z : AbelianCover 3) : ppavJTheta 0 z = 1 := by
  simp [ppavJTheta]

theorem ppavJTheta_ne_zero (l : (ppavPeriodData 3).L₀) (z : AbelianCover 3) :
    ppavJTheta l z ≠ 0 :=
  Complex.exp_ne_zero _

theorem contDiff_ppavJTheta (l : (ppavPeriodData 3).L₀) :
    ContDiff ℂ ∞ (fun y : AbelianCover 3 => ppavJTheta l (ppavZCoord y)) := by
  have hz : ∀ i : Fin 3, ContDiff ℂ ∞ (fun y : AbelianCover 3 => ppavZCoord y i) :=
    fun i => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).contDiff).comp
      contDiff_ppavZCoord
  unfold ppavJTheta
  refine Complex.contDiff_exp.comp (contDiff_const.sub (contDiff_const.mul ?_))
  exact ContDiff.sum fun i _ => contDiff_const.mul (hz i)

theorem ppavJTheta_cocycle (l₁ l₂ : (ppavPeriodData 3).L₀) (z : AbelianCover 3) :
    ppavJTheta l₂ (z + ppavZCoord l₁.val) * ppavJTheta l₁ z = ppavJTheta (l₁ + l₂) z := by
  unfold ppavJTheta
  rw [← Complex.exp_add]
  have hdot := ppavLatticeS_dot_M_eq_two_mul l₂ l₁
  have hdotC : ∑ i : Fin 3, (ppavLatticeS l₂ i : ℂ) * (ppavLatticeM l₁ i : ℂ) =
      2 * (∑ i : Fin 3, ppavLatticeQ l₂ i * ppavLatticeP l₁ i : ℤ) := by
    exact_mod_cast hdot
  have hz : ∀ i : Fin 3, (z + ppavZCoord l₁.val) i =
      z i + (ppavLatticeM l₁ i : ℂ) + (ppavLatticeS l₁ i : ℂ) * Complex.I := by
    intro i; rw [Pi.add_apply, ppavZCoord_L0, ← add_assoc]
  let kInt : ℤ := -(∑ i : Fin 3, ppavLatticeQ l₂ i * ppavLatticeP l₁ i)
  have hexp :
      (2 * (Real.pi : ℂ) * Complex.I *
          (-(1 / 8 : ℂ) * (ppavLatticeP l₂ 1 : ℂ) - (1 / 8 : ℂ) * (ppavLatticeQ l₂ 0 : ℂ) -
            (1 / 8 : ℂ) * (ppavLatticeQ l₂ 1 : ℂ) - (1 / 16 : ℂ) * (ppavLatticeQ l₂ 2 : ℂ)) +
        ((Real.pi : ℂ) / 2) * (∑ i : Fin 3, (ppavLatticeS l₂ i : ℂ) ^ 2) -
        (Real.pi : ℂ) * Complex.I * (∑ i : Fin 3, (ppavLatticeS l₂ i : ℂ) * (z + ppavZCoord l₁.val) i)) +
      (2 * (Real.pi : ℂ) * Complex.I *
          (-(1 / 8 : ℂ) * (ppavLatticeP l₁ 1 : ℂ) - (1 / 8 : ℂ) * (ppavLatticeQ l₁ 0 : ℂ) -
            (1 / 8 : ℂ) * (ppavLatticeQ l₁ 1 : ℂ) - (1 / 16 : ℂ) * (ppavLatticeQ l₁ 2 : ℂ)) +
        ((Real.pi : ℂ) / 2) * (∑ i : Fin 3, (ppavLatticeS l₁ i : ℂ) ^ 2) -
        (Real.pi : ℂ) * Complex.I * (∑ i : Fin 3, (ppavLatticeS l₁ i : ℂ) * z i)) =
      (2 * (Real.pi : ℂ) * Complex.I *
          (-(1 / 8 : ℂ) * (ppavLatticeP (l₁ + l₂) 1 : ℂ) -
            (1 / 8 : ℂ) * (ppavLatticeQ (l₁ + l₂) 0 : ℂ) -
            (1 / 8 : ℂ) * (ppavLatticeQ (l₁ + l₂) 1 : ℂ) -
            (1 / 16 : ℂ) * (ppavLatticeQ (l₁ + l₂) 2 : ℂ)) +
        ((Real.pi : ℂ) / 2) * (∑ i : Fin 3, (ppavLatticeS (l₁ + l₂) i : ℂ) ^ 2) -
        (Real.pi : ℂ) * Complex.I * (∑ i : Fin 3, (ppavLatticeS (l₁ + l₂) i : ℂ) * z i)) +
      (kInt : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    simp only [hz, ppavLatticeP_add, ppavLatticeQ_add, ppavLatticeS_add, Pi.add_apply,
      Int.cast_add, kInt]
    simp only [Fin.sum_univ_three] at hdotC ⊢
    push_cast at hdotC ⊢
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      (-(Real.pi : ℂ) * Complex.I) * hdotC -
      ((Real.pi : ℂ) *
        ((ppavLatticeS l₂ 0 : ℂ) * (ppavLatticeS l₁ 0 : ℂ) +
         (ppavLatticeS l₂ 1 : ℂ) * (ppavLatticeS l₁ 1 : ℂ) +
         (ppavLatticeS l₂ 2 : ℂ) * (ppavLatticeS l₁ 2 : ℂ))) * hI2
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Twisted rank-`10` cocycle `ppavJTilde10 l y = ppavJTheta l (2 P y) • ppavJE10 l (2 P y)`
of `ℰ_{10} ⊗ Θ` on `AbelianCover 3`. -/
def ppavJTilde10 (l : (ppavPeriodData 3).L₀) (y : AbelianCover 3) : Matrix (Fin 10) (Fin 10) ℂ :=
  ppavJTheta l (ppavZCoord y) • ppavJE10 l (ppavZCoord y)

/-- Twisted rank-`6` cocycle `ppavJTilde6 l y = ppavJTheta l (2 P y) • ppavJ6 l`
of `ℱ_6 ⊗ Θ` on `AbelianCover 3`. -/
def ppavJTilde6 (l : (ppavPeriodData 3).L₀) (y : AbelianCover 3) : Matrix (Fin 6) (Fin 6) ℂ :=
  ppavJTheta l (ppavZCoord y) • ppavJ6 l

@[simp] theorem ppavJTilde10_zero (y : AbelianCover 3) : ppavJTilde10 0 y = 1 := by
  simp [ppavJTilde10]

@[simp] theorem ppavJTilde6_zero (y : AbelianCover 3) : ppavJTilde6 0 y = 1 := by
  simp [ppavJTilde6]

theorem ppavJTilde10_add (l₁ l₂ : (ppavPeriodData 3).L₀) (y : AbelianCover 3) :
    ppavJTilde10 l₂ (y + l₁.val) * ppavJTilde10 l₁ y = ppavJTilde10 (l₁ + l₂) y := by
  unfold ppavJTilde10
  rw [map_add ppavZCoord, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ppavJTheta_cocycle, ppavJE10_cocycle]

theorem ppavJTilde6_add (l₁ l₂ : (ppavPeriodData 3).L₀) (y : AbelianCover 3) :
    ppavJTilde6 l₂ (y + l₁.val) * ppavJTilde6 l₁ y = ppavJTilde6 (l₁ + l₂) y := by
  unfold ppavJTilde6
  rw [map_add ppavZCoord, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ppavJTheta_cocycle, ← ppavJ6_add]

theorem contDiff_ppavJTilde10_entry (l : (ppavPeriodData 3).L₀) (i j : Fin 10) :
    ContDiff ℂ ∞ (fun y : AbelianCover 3 => ppavJTilde10 l y i j) := by
  unfold ppavJTilde10
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact (contDiff_ppavJTheta l).mul (contDiff_ppavJE10_entry l i j)

theorem contDiff_ppavJTilde6_entry (l : (ppavPeriodData 3).L₀) (i j : Fin 6) :
    ContDiff ℂ ∞ (fun y : AbelianCover 3 => ppavJTilde6 l y i j) := by
  unfold ppavJTilde6
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact (contDiff_ppavJTheta l).mul contDiff_const

/-- Exact automorphy intertwining `ppavG0 (2 P (y + l)) * ppavJE10 l (2 P y) = ppavJ6 l * ppavG0 (2 P y)`. -/
theorem ppavG0_intertwine_JE10 (l : (ppavPeriodData 3).L₀) (z : AbelianCover 3) :
    ppavG0 (z + ppavZCoord l.val) * ppavJE10 l z = ppavJ6 l * ppavG0 z := by
  have hz : ∀ d : Fin 3, (z + ppavZCoord l.val) d =
      z d + (ppavLatticeM l d : ℂ) + (ppavLatticeS l d : ℂ) * Complex.I := by
    intro d; rw [Pi.add_apply, ppavZCoord_L0, ← add_assoc]
  have h1_00 := ppavEvalH1_intertwine 0 0 (ppavPBaseEB 0 l) 0 (z 0)
    (ppavLatticeM l 0) (ppavLatticeS l 0)
  have h1_50 := ppavEvalH1_intertwine (1 / 4) (-1 / 2) (ppavPBaseEB 0 l) 0 (z 0)
    (ppavLatticeM l 0) (ppavLatticeS l 0)
  have h1_25 := ppavEvalH1_intertwine 0 0 (ppavPBaseEB 3 l) (1 / 2) (z 0)
    (ppavLatticeM l 0) (ppavLatticeS l 0)
  have h1_35 := ppavEvalH1_intertwine (1 / 4) 0 (ppavPBaseEB 3 l) (1 / 2) (z 0)
    (ppavLatticeM l 0) (ppavLatticeS l 0)
  have h2_0 := ppavEvalH2_intertwine 0 0 (ppavPBaseEB 1 l) (z 1)
    (ppavLatticeM l 1) (ppavLatticeS l 1)
  have h2_1 := ppavEvalH2_intertwine (1 / 4) 0 (ppavPBaseEB 1 l) (z 1)
    (ppavLatticeM l 1) (ppavLatticeS l 1)
  have h2_1' := ppavEvalH2_intertwine 0 0 (ppavPBaseEB 2 l) (z 2)
    (ppavLatticeM l 2) (ppavLatticeS l 2)
  have h2_2 := ppavEvalH2_intertwine (1 / 4) 0 (ppavPBaseEB 2 l) (z 2)
    (ppavLatticeM l 2) (ppavLatticeS l 2)
  have h2_3 := ppavEvalH2_intertwine (1 / 4) 0 (ppavPBaseEB 4 l) (z 1)
    (ppavLatticeM l 1) (ppavLatticeS l 1)
  have h2_4 := ppavEvalH2_intertwine 0 (1 / 2) (ppavPBaseEB 4 l) (z 1)
    (ppavLatticeM l 1) (ppavLatticeS l 1)
  have h2_4' := ppavEvalH2_intertwine (1 / 4) 0 (ppavPBaseEB 5 l) (z 2)
    (ppavLatticeM l 2) (ppavLatticeS l 2)
  have h2_5 := ppavEvalH2_intertwine 0 (1 / 2) (ppavPBaseEB 5 l) (z 2)
    (ppavLatticeM l 2) (ppavLatticeS l 2)
  -- Node 5 wrap-around phase identity: exp(-2πi(1/4 s₀ + 1/2 m₀)) = exp(-2πi(1/4 s₀ - 1/2 m₁ - 1/2 m₂))
  have hnode5_phase :
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (ppavPBaseEB 0 l + ((1 / 4 : ℝ) : ℂ) * (ppavLatticeS l 0 : ℂ) -
          ((-1 / 2 : ℝ) : ℂ) * (ppavLatticeM l 0 : ℂ))) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ppavNodeEB 5 l) := by
    let pSum : ℤ := -(ppavLatticeP l 0 + ppavLatticeP l 1 + ppavLatticeP l 2)
    have hdiff : -2 * (Real.pi : ℂ) * Complex.I *
        (ppavPBaseEB 0 l + ((1 / 4 : ℝ) : ℂ) * (ppavLatticeS l 0 : ℂ) -
          ((-1 / 2 : ℝ) : ℂ) * (ppavLatticeM l 0 : ℂ)) =
        -2 * (Real.pi : ℂ) * Complex.I * ppavNodeEB 5 l +
          (pSum : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [ppavPBaseEB, ppavNodeEB, pSum, ppavLatticeM]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ppavTwoPInt,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hforall6 : ∀ {P : Fin 6 → Prop},
      P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → ∀ r, P r := by
    intro P p0 p1 p2 p3 p4 p5 r; fin_cases r <;> assumption
  have hforall10 : ∀ {P : Fin 10 → Prop},
      P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → P 6 → P 7 → P 8 → P 9 → ∀ c, P c := by
    intro P p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 c; fin_cases c <;> assumption
  have he0 : ppavBlock10Equiv (Sum.inl (Sum.inl (Sum.inl 0))) = 0 := by decide
  have he1 : ppavBlock10Equiv (Sum.inl (Sum.inl (Sum.inr 0))) = 1 := by decide
  have he2 : ppavBlock10Equiv (Sum.inl (Sum.inl (Sum.inr 1))) = 2 := by decide
  have he3 : ppavBlock10Equiv (Sum.inl (Sum.inr (Sum.inl 0))) = 3 := by decide
  have he4 : ppavBlock10Equiv (Sum.inl (Sum.inr (Sum.inl 1))) = 4 := by decide
  have he5 : ppavBlock10Equiv (Sum.inl (Sum.inr (Sum.inr 0))) = 5 := by decide
  have he6 : ppavBlock10Equiv (Sum.inr (Sum.inl 0)) = 6 := by decide
  have he7 : ppavBlock10Equiv (Sum.inr (Sum.inl 1)) = 7 := by decide
  have he8 : ppavBlock10Equiv (Sum.inr (Sum.inr 0)) = 8 := by decide
  have he9 : ppavBlock10Equiv (Sum.inr (Sum.inr 1)) = 9 := by decide
  have hs0 : ppavBlock10Equiv.symm 0 = Sum.inl (Sum.inl (Sum.inl 0)) := by decide
  have hs1 : ppavBlock10Equiv.symm 1 = Sum.inl (Sum.inl (Sum.inr 0)) := by decide
  have hs2 : ppavBlock10Equiv.symm 2 = Sum.inl (Sum.inl (Sum.inr 1)) := by decide
  have hs3 : ppavBlock10Equiv.symm 3 = Sum.inl (Sum.inr (Sum.inl 0)) := by decide
  have hs4 : ppavBlock10Equiv.symm 4 = Sum.inl (Sum.inr (Sum.inl 1)) := by decide
  have hs5 : ppavBlock10Equiv.symm 5 = Sum.inl (Sum.inr (Sum.inr 0)) := by decide
  have hs6 : ppavBlock10Equiv.symm 6 = Sum.inr (Sum.inl 0) := by decide
  have hs7 : ppavBlock10Equiv.symm 7 = Sum.inr (Sum.inl 1) := by decide
  have hs8 : ppavBlock10Equiv.symm 8 = Sum.inr (Sum.inr 0) := by decide
  have hs9 : ppavBlock10Equiv.symm 9 = Sum.inr (Sum.inr 1) := by decide
  simp only [Fin.sum_univ_two] at h2_0 h2_1 h2_1' h2_2 h2_3 h2_4 h2_4' h2_5
  have hrow_expand : ∀ (r : Fin 6) (c : Fin 10),
      (ppavG0 (z + ppavZCoord l.val) * ppavJE10 l z) r c =
        ppavG0 (z + ppavZCoord l.val) r 0 *
            ppavJE10Raw l z (Sum.inl (Sum.inl (Sum.inl 0))) (ppavBlock10Equiv.symm c) +
          (ppavG0 (z + ppavZCoord l.val) r 1 *
              ppavJE10Raw l z (Sum.inl (Sum.inl (Sum.inr 0))) (ppavBlock10Equiv.symm c) +
            ppavG0 (z + ppavZCoord l.val) r 2 *
              ppavJE10Raw l z (Sum.inl (Sum.inl (Sum.inr 1))) (ppavBlock10Equiv.symm c)) +
        ((ppavG0 (z + ppavZCoord l.val) r 3 *
              ppavJE10Raw l z (Sum.inl (Sum.inr (Sum.inl 0))) (ppavBlock10Equiv.symm c) +
            ppavG0 (z + ppavZCoord l.val) r 4 *
              ppavJE10Raw l z (Sum.inl (Sum.inr (Sum.inl 1))) (ppavBlock10Equiv.symm c)) +
          ppavG0 (z + ppavZCoord l.val) r 5 *
            ppavJE10Raw l z (Sum.inl (Sum.inr (Sum.inr 0))) (ppavBlock10Equiv.symm c)) +
        ((ppavG0 (z + ppavZCoord l.val) r 6 *
              ppavJE10Raw l z (Sum.inr (Sum.inl 0)) (ppavBlock10Equiv.symm c) +
            ppavG0 (z + ppavZCoord l.val) r 7 *
              ppavJE10Raw l z (Sum.inr (Sum.inl 1)) (ppavBlock10Equiv.symm c)) +
          (ppavG0 (z + ppavZCoord l.val) r 8 *
              ppavJE10Raw l z (Sum.inr (Sum.inr 0)) (ppavBlock10Equiv.symm c) +
            ppavG0 (z + ppavZCoord l.val) r 9 *
              ppavJE10Raw l z (Sum.inr (Sum.inr 1)) (ppavBlock10Equiv.symm c))) := by
    intro r c
    rw [Matrix.mul_apply, ← ppavBlock10Equiv.sum_comp]
    unfold ppavJE10
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_two,
      he0, he1, he2, he3, he4, he5, he6, he7, he8, he9]
  have hlhs0 : ∀ (w : AbelianCover 3) (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 : ℂ),
      ppavG0 w 0 0 * j0 + (ppavG0 w 0 1 * j1 + ppavG0 w 0 2 * j2) +
        ((ppavG0 w 0 3 * j3 + ppavG0 w 0 4 * j4) + ppavG0 w 0 5 * j5) +
        ((ppavG0 w 0 6 * j6 + ppavG0 w 0 7 * j7) + (ppavG0 w 0 8 * j8 + ppavG0 w 0 9 * j9)) =
      ppavEvalH1 0 0 0 (w 0) * j0 +
        (-ppavEvalH2 0 0 0 (w 1) * j1 + -ppavEvalH2 1 0 0 (w 1) * j2) := by
    intro w j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
    change ppavEvalH1 0 0 0 (w 0) * j0 +
        (-ppavEvalH2 0 0 0 (w 1) * j1 + -ppavEvalH2 1 0 0 (w 1) * j2) +
        ((0 * j3 + 0 * j4) + 0 * j5) + ((0 * j6 + 0 * j7) + (0 * j8 + 0 * j9)) = _
    ring
  have hlhs1 : ∀ (w : AbelianCover 3) (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 : ℂ),
      ppavG0 w 1 0 * j0 + (ppavG0 w 1 1 * j1 + ppavG0 w 1 2 * j2) +
        ((ppavG0 w 1 3 * j3 + ppavG0 w 1 4 * j4) + ppavG0 w 1 5 * j5) +
        ((ppavG0 w 1 6 * j6 + ppavG0 w 1 7 * j7) + (ppavG0 w 1 8 * j8 + ppavG0 w 1 9 * j9)) =
      (ppavEvalH2 0 (1 / 4) 0 (w 1) * j1 + ppavEvalH2 1 (1 / 4) 0 (w 1) * j2) +
        (-ppavEvalH2 0 0 0 (w 2) * j3 + -ppavEvalH2 1 0 0 (w 2) * j4) := by
    intro w j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
    change 0 * j0 + (ppavEvalH2 0 (1 / 4) 0 (w 1) * j1 + ppavEvalH2 1 (1 / 4) 0 (w 1) * j2) +
        ((-ppavEvalH2 0 0 0 (w 2) * j3 + -ppavEvalH2 1 0 0 (w 2) * j4) + 0 * j5) +
        ((0 * j6 + 0 * j7) + (0 * j8 + 0 * j9)) = _
    ring
  have hlhs2 : ∀ (w : AbelianCover 3) (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 : ℂ),
      ppavG0 w 2 0 * j0 + (ppavG0 w 2 1 * j1 + ppavG0 w 2 2 * j2) +
        ((ppavG0 w 2 3 * j3 + ppavG0 w 2 4 * j4) + ppavG0 w 2 5 * j5) +
        ((ppavG0 w 2 6 * j6 + ppavG0 w 2 7 * j7) + (ppavG0 w 2 8 * j8 + ppavG0 w 2 9 * j9)) =
      (ppavEvalH2 0 (1 / 4) 0 (w 2) * j3 + ppavEvalH2 1 (1 / 4) 0 (w 2) * j4) +
        -ppavEvalH1 0 0 (1 / 2) (w 0) * j5 := by
    intro w j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
    change 0 * j0 + (0 * j1 + 0 * j2) +
        ((ppavEvalH2 0 (1 / 4) 0 (w 2) * j3 + ppavEvalH2 1 (1 / 4) 0 (w 2) * j4) +
          -ppavEvalH1 0 0 (1 / 2) (w 0) * j5) +
        ((0 * j6 + 0 * j7) + (0 * j8 + 0 * j9)) = _
    ring
  have hlhs3 : ∀ (w : AbelianCover 3) (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 : ℂ),
      ppavG0 w 3 0 * j0 + (ppavG0 w 3 1 * j1 + ppavG0 w 3 2 * j2) +
        ((ppavG0 w 3 3 * j3 + ppavG0 w 3 4 * j4) + ppavG0 w 3 5 * j5) +
        ((ppavG0 w 3 6 * j6 + ppavG0 w 3 7 * j7) + (ppavG0 w 3 8 * j8 + ppavG0 w 3 9 * j9)) =
      ppavEvalH1 (1 / 4) 0 (1 / 2) (w 0) * j5 +
        (-ppavEvalH2 0 (1 / 4) 0 (w 1) * j6 + -ppavEvalH2 1 (1 / 4) 0 (w 1) * j7) := by
    intro w j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
    change 0 * j0 + (0 * j1 + 0 * j2) +
        ((0 * j3 + 0 * j4) + ppavEvalH1 (1 / 4) 0 (1 / 2) (w 0) * j5) +
        ((-ppavEvalH2 0 (1 / 4) 0 (w 1) * j6 + -ppavEvalH2 1 (1 / 4) 0 (w 1) * j7) +
          (0 * j8 + 0 * j9)) = _
    ring
  have hlhs4 : ∀ (w : AbelianCover 3) (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 : ℂ),
      ppavG0 w 4 0 * j0 + (ppavG0 w 4 1 * j1 + ppavG0 w 4 2 * j2) +
        ((ppavG0 w 4 3 * j3 + ppavG0 w 4 4 * j4) + ppavG0 w 4 5 * j5) +
        ((ppavG0 w 4 6 * j6 + ppavG0 w 4 7 * j7) + (ppavG0 w 4 8 * j8 + ppavG0 w 4 9 * j9)) =
      (ppavEvalH2 0 0 (1 / 2) (w 1) * j6 + ppavEvalH2 1 0 (1 / 2) (w 1) * j7) +
        (-ppavEvalH2 0 (1 / 4) 0 (w 2) * j8 + -ppavEvalH2 1 (1 / 4) 0 (w 2) * j9) := by
    intro w j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
    change 0 * j0 + (0 * j1 + 0 * j2) + ((0 * j3 + 0 * j4) + 0 * j5) +
        ((ppavEvalH2 0 0 (1 / 2) (w 1) * j6 + ppavEvalH2 1 0 (1 / 2) (w 1) * j7) +
          (-ppavEvalH2 0 (1 / 4) 0 (w 2) * j8 + -ppavEvalH2 1 (1 / 4) 0 (w 2) * j9)) = _
    ring
  have hlhs5 : ∀ (w : AbelianCover 3) (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 : ℂ),
      ppavG0 w 5 0 * j0 + (ppavG0 w 5 1 * j1 + ppavG0 w 5 2 * j2) +
        ((ppavG0 w 5 3 * j3 + ppavG0 w 5 4 * j4) + ppavG0 w 5 5 * j5) +
        ((ppavG0 w 5 6 * j6 + ppavG0 w 5 7 * j7) + (ppavG0 w 5 8 * j8 + ppavG0 w 5 9 * j9)) =
      -ppavEvalH1 (1 / 4) (-1 / 2) 0 (w 0) * j0 +
        (ppavEvalH2 0 0 (1 / 2) (w 2) * j8 + ppavEvalH2 1 0 (1 / 2) (w 2) * j9) := by
    intro w j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
    change -ppavEvalH1 (1 / 4) (-1 / 2) 0 (w 0) * j0 + (0 * j1 + 0 * j2) +
        ((0 * j3 + 0 * j4) + 0 * j5) +
        ((0 * j6 + 0 * j7) +
          (ppavEvalH2 0 0 (1 / 2) (w 2) * j8 + ppavEvalH2 1 0 (1 / 2) (w 2) * j9)) = _
    ring
  have hg00 : ppavG0 z 0 0 = ppavEvalH1 0 0 0 (z 0) := rfl
  have hg01 : ppavG0 z 0 1 = -ppavEvalH2 0 0 0 (z 1) := rfl
  have hg02 : ppavG0 z 0 2 = -ppavEvalH2 1 0 0 (z 1) := rfl
  have hg11 : ppavG0 z 1 1 = ppavEvalH2 0 (1 / 4) 0 (z 1) := rfl
  have hg12 : ppavG0 z 1 2 = ppavEvalH2 1 (1 / 4) 0 (z 1) := rfl
  have hg13 : ppavG0 z 1 3 = -ppavEvalH2 0 0 0 (z 2) := rfl
  have hg14 : ppavG0 z 1 4 = -ppavEvalH2 1 0 0 (z 2) := rfl
  have hg23 : ppavG0 z 2 3 = ppavEvalH2 0 (1 / 4) 0 (z 2) := rfl
  have hg24 : ppavG0 z 2 4 = ppavEvalH2 1 (1 / 4) 0 (z 2) := rfl
  have hg25 : ppavG0 z 2 5 = -ppavEvalH1 0 0 (1 / 2) (z 0) := rfl
  have hg35 : ppavG0 z 3 5 = ppavEvalH1 (1 / 4) 0 (1 / 2) (z 0) := rfl
  have hg36 : ppavG0 z 3 6 = -ppavEvalH2 0 (1 / 4) 0 (z 1) := rfl
  have hg37 : ppavG0 z 3 7 = -ppavEvalH2 1 (1 / 4) 0 (z 1) := rfl
  have hg46 : ppavG0 z 4 6 = ppavEvalH2 0 0 (1 / 2) (z 1) := rfl
  have hg47 : ppavG0 z 4 7 = ppavEvalH2 1 0 (1 / 2) (z 1) := rfl
  have hg48 : ppavG0 z 4 8 = -ppavEvalH2 0 (1 / 4) 0 (z 2) := rfl
  have hg49 : ppavG0 z 4 9 = -ppavEvalH2 1 (1 / 4) 0 (z 2) := rfl
  have hg50 : ppavG0 z 5 0 = -ppavEvalH1 (1 / 4) (-1 / 2) 0 (z 0) := rfl
  have hg58 : ppavG0 z 5 8 = ppavEvalH2 0 0 (1 / 2) (z 2) := rfl
  have hg59 : ppavG0 z 5 9 = ppavEvalH2 1 0 (1 / 2) (z 2) := rfl
  have hz3 : ∀ a b c d : ℂ, a * 0 + (b * 0 + c * 0) = d * 0 := fun _ _ _ _ => by ring
  have hz3' : ∀ a b c d : ℂ, (a * 0 + b * 0) + c * 0 = d * 0 := fun _ _ _ _ => by ring
  have hz4 : ∀ a b c d e : ℂ, (a * 0 + b * 0) + (c * 0 + d * 0) = e * 0 :=
    fun _ _ _ _ _ => by ring
  rw [← Matrix.ext_iff]
  refine hforall6 ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    intro c
    unfold ppavJ6
    rw [Matrix.diagonal_mul, hrow_expand]
    first | rw [hlhs0] | rw [hlhs1] | rw [hlhs2] | rw [hlhs3] | rw [hlhs4] | rw [hlhs5]
    revert c
    refine hforall10 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      first | rw [hs0] | rw [hs1] | rw [hs2] | rw [hs3] | rw [hs4]
            | rw [hs5] | rw [hs6] | rw [hs7] | rw [hs8] | rw [hs9]
      dsimp only [ppavJE10Raw,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      try exact hz3 _ _ _ _
      try exact hz3' _ _ _ _
      try exact hz4 _ _ _ _ _
  · have hp : ppavNodeEB 0 l =
        ppavPBaseEB 0 l + ((0 : ℝ) : ℂ) * (ppavLatticeS l 0 : ℂ) -
          ((0 : ℝ) : ℂ) * (ppavLatticeM l 0 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg00, hz 0, hp]; linear_combination h1_00
  · have hp : ppavNodeEB 0 l =
        ppavPBaseEB 1 l + ((0 : ℝ) : ℂ) * (ppavLatticeS l 1 : ℂ) -
          ((0 : ℝ) : ℂ) * (ppavLatticeM l 1 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg01, hz 1, hp]; linear_combination -(h2_0 0)
  · have hp : ppavNodeEB 0 l =
        ppavPBaseEB 1 l + ((0 : ℝ) : ℂ) * (ppavLatticeS l 1 : ℂ) -
          ((0 : ℝ) : ℂ) * (ppavLatticeM l 1 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg02, hz 1, hp]; linear_combination -(h2_0 1)
  · have hp : ppavNodeEB 1 l =
        ppavPBaseEB 1 l + ((1 / 4 : ℝ) : ℂ) * (ppavLatticeS l 1 : ℂ) -
          ((0 : ℝ) : ℂ) * (ppavLatticeM l 1 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg11, hz 1, hp]; linear_combination h2_1 0
  · have hp : ppavNodeEB 1 l =
        ppavPBaseEB 1 l + ((1 / 4 : ℝ) : ℂ) * (ppavLatticeS l 1 : ℂ) -
          ((0 : ℝ) : ℂ) * (ppavLatticeM l 1 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg12, hz 1, hp]; linear_combination h2_1 1
  · have hp : ppavNodeEB 1 l =
        ppavPBaseEB 2 l + ((0 : ℝ) : ℂ) * (ppavLatticeS l 2 : ℂ) -
          ((0 : ℝ) : ℂ) * (ppavLatticeM l 2 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg13, hz 2, hp]; linear_combination -(h2_1' 0)
  · have hp : ppavNodeEB 1 l =
        ppavPBaseEB 2 l + ((0 : ℝ) : ℂ) * (ppavLatticeS l 2 : ℂ) -
          ((0 : ℝ) : ℂ) * (ppavLatticeM l 2 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg14, hz 2, hp]; linear_combination -(h2_1' 1)
  · have hp : ppavNodeEB 2 l =
        ppavPBaseEB 2 l + ((1 / 4 : ℝ) : ℂ) * (ppavLatticeS l 2 : ℂ) -
          ((0 : ℝ) : ℂ) * (ppavLatticeM l 2 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg23, hz 2, hp]; linear_combination h2_2 0
  · have hp : ppavNodeEB 2 l =
        ppavPBaseEB 2 l + ((1 / 4 : ℝ) : ℂ) * (ppavLatticeS l 2 : ℂ) -
          ((0 : ℝ) : ℂ) * (ppavLatticeM l 2 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg24, hz 2, hp]; linear_combination h2_2 1
  · have hp : ppavNodeEB 2 l =
        ppavPBaseEB 3 l + ((0 : ℝ) : ℂ) * (ppavLatticeS l 0 : ℂ) -
          ((0 : ℝ) : ℂ) * (ppavLatticeM l 0 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg25, hz 0, hp]; linear_combination -h1_25
  · have hp : ppavNodeEB 3 l =
        ppavPBaseEB 3 l + ((1 / 4 : ℝ) : ℂ) * (ppavLatticeS l 0 : ℂ) -
          ((0 : ℝ) : ℂ) * (ppavLatticeM l 0 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg35, hz 0, hp]; linear_combination h1_35
  · have hp : ppavNodeEB 3 l =
        ppavPBaseEB 4 l + ((1 / 4 : ℝ) : ℂ) * (ppavLatticeS l 1 : ℂ) -
          ((0 : ℝ) : ℂ) * (ppavLatticeM l 1 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg36, hz 1, hp]; linear_combination -(h2_3 0)
  · have hp : ppavNodeEB 3 l =
        ppavPBaseEB 4 l + ((1 / 4 : ℝ) : ℂ) * (ppavLatticeS l 1 : ℂ) -
          ((0 : ℝ) : ℂ) * (ppavLatticeM l 1 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg37, hz 1, hp]; linear_combination -(h2_3 1)
  · have hp : ppavNodeEB 4 l =
        ppavPBaseEB 4 l + ((0 : ℝ) : ℂ) * (ppavLatticeS l 1 : ℂ) -
          ((1 / 2 : ℝ) : ℂ) * (ppavLatticeM l 1 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg46, hz 1, hp]; linear_combination h2_4 0
  · have hp : ppavNodeEB 4 l =
        ppavPBaseEB 4 l + ((0 : ℝ) : ℂ) * (ppavLatticeS l 1 : ℂ) -
          ((1 / 2 : ℝ) : ℂ) * (ppavLatticeM l 1 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg47, hz 1, hp]; linear_combination h2_4 1
  · have hp : ppavNodeEB 4 l =
        ppavPBaseEB 5 l + ((1 / 4 : ℝ) : ℂ) * (ppavLatticeS l 2 : ℂ) -
          ((0 : ℝ) : ℂ) * (ppavLatticeM l 2 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg48, hz 2, hp]; linear_combination -(h2_4' 0)
  · have hp : ppavNodeEB 4 l =
        ppavPBaseEB 5 l + ((1 / 4 : ℝ) : ℂ) * (ppavLatticeS l 2 : ℂ) -
          ((0 : ℝ) : ℂ) * (ppavLatticeM l 2 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg49, hz 2, hp]; linear_combination -(h2_4' 1)
  · rw [hg50, hz 0, ← hnode5_phase]; linear_combination -h1_50
  · have hp : ppavNodeEB 5 l =
        ppavPBaseEB 5 l + ((0 : ℝ) : ℂ) * (ppavLatticeS l 2 : ℂ) -
          ((1 / 2 : ℝ) : ℂ) * (ppavLatticeM l 2 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg58, hz 2, hp]; linear_combination h2_5 0
  · have hp : ppavNodeEB 5 l =
        ppavPBaseEB 5 l + ((0 : ℝ) : ℂ) * (ppavLatticeS l 2 : ℂ) -
          ((1 / 2 : ℝ) : ℂ) * (ppavLatticeM l 2 : ℂ) := by
      dsimp only [ppavPBaseEB, ppavNodeEB]; push_cast; ring
    rw [hg59, hz 2, hp]; linear_combination h2_5 1

/-- Twisted intertwining identity
`ppavG0 (2 P (y + l)) * ppavJTilde10 l y = ppavJTilde6 l y * ppavG0 (2 P y)` on `AbelianCover 3`. -/
theorem ppavG0_intertwine (l : (ppavPeriodData 3).L₀) (y : AbelianCover 3) :
    ppavG0 (ppavZCoord (y + l.val)) * ppavJTilde10 l y =
      ppavJTilde6 l y * ppavG0 (ppavZCoord y) := by
  unfold ppavJTilde10 ppavJTilde6
  rw [map_add ppavZCoord, Matrix.mul_smul, Matrix.smul_mul, ppavG0_intertwine_JE10]

/-- Exact determinant triviality `(ppavJTilde10 l y).det = (ppavJTilde6 l y).det` across all
`l ∈ (ppavPeriodData 3).L₀` and `y ∈ AbelianCover 3`, ensuring `det E₀ ≅ 𝒪_{Y₀}`. -/
theorem ppavJTilde10_det_eq_ppavJTilde6_det (l : (ppavPeriodData 3).L₀) (y : AbelianCover 3) :
    (ppavJTilde10 l y).det = (ppavJTilde6 l y).det := by
  let z := ppavZCoord y
  change (ppavJTheta l z • ppavJE10 l z).det = (ppavJTheta l z • ppavJ6 l).det
  rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, Fintype.card_fin]
  have hpow10 : ppavJTheta l z ^ 10 = ppavJTheta l z ^ 6 * ppavJTheta l z ^ 4 := by ring
  rw [hpow10, mul_assoc]
  congr 1
  rw [ppavJE10_det, ppavJ6_det, ppavBlock1_det, ppavBlock2_det, ppavBlock2_det,
    ppavBlock1_det, ppavBlock2_det, ppavBlock2_det]
  have hsign1 : (-1 : ℂ) ^ (ppavLatticeM l 1 + ppavLatticeS l 1) *
      (-1 : ℂ) ^ (ppavLatticeM l 1 + ppavLatticeS l 1) = 1 := by
    rw [← zpow_add₀ (by norm_num),
      show (ppavLatticeM l 1 + ppavLatticeS l 1) + (ppavLatticeM l 1 + ppavLatticeS l 1) =
        2 * (ppavLatticeM l 1 + ppavLatticeS l 1) by ring,
      zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  have hsign2 : (-1 : ℂ) ^ (ppavLatticeM l 2 + ppavLatticeS l 2) *
      (-1 : ℂ) ^ (ppavLatticeM l 2 + ppavLatticeS l 2) = 1 := by
    rw [← zpow_add₀ (by norm_num),
      show (ppavLatticeM l 2 + ppavLatticeS l 2) + (ppavLatticeM l 2 + ppavLatticeS l 2) =
        2 * (ppavLatticeM l 2 + ppavLatticeS l 2) by ring,
      zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  have htheta4 : ppavJTheta l z ^ 4 =
      Complex.exp (4 * (2 * (Real.pi : ℂ) * Complex.I *
        (-(1 / 8 : ℂ) * (ppavLatticeP l 1 : ℂ) - (1 / 8 : ℂ) * (ppavLatticeQ l 0 : ℂ) -
          (1 / 8 : ℂ) * (ppavLatticeQ l 1 : ℂ) - (1 / 16 : ℂ) * (ppavLatticeQ l 2 : ℂ)) +
        ((Real.pi : ℂ) / 2) * (∑ i : Fin 3, (ppavLatticeS l i : ℂ) ^ 2) -
        (Real.pi : ℂ) * Complex.I * (∑ i : Fin 3, (ppavLatticeS l i : ℂ) * z i))) := by
    unfold ppavJTheta
    rw [← Complex.exp_nat_mul]
    norm_num
  rw [htheta4]
  let e0 := -2 * (Real.pi : ℂ) * Complex.I * ppavPBaseEB 0 l -
    (Real.pi : ℂ) * (ppavLatticeS l 0 : ℂ) ^ 2 +
    2 * (Real.pi : ℂ) * Complex.I * (ppavLatticeS l 0 : ℂ) * (0 + z 0)
  let e1 := -4 * (Real.pi : ℂ) * Complex.I * ppavPBaseEB 1 l -
    (Real.pi : ℂ) * (ppavLatticeS l 1 : ℂ) ^ 2 +
    2 * (Real.pi : ℂ) * Complex.I * (ppavLatticeS l 1 : ℂ) * z 1
  let e2 := -4 * (Real.pi : ℂ) * Complex.I * ppavPBaseEB 2 l -
    (Real.pi : ℂ) * (ppavLatticeS l 2 : ℂ) ^ 2 +
    2 * (Real.pi : ℂ) * Complex.I * (ppavLatticeS l 2 : ℂ) * z 2
  let e3 := -2 * (Real.pi : ℂ) * Complex.I * ppavPBaseEB 3 l -
    (Real.pi : ℂ) * (ppavLatticeS l 0 : ℂ) ^ 2 +
    2 * (Real.pi : ℂ) * Complex.I * (ppavLatticeS l 0 : ℂ) * (1 / 2 + z 0)
  let e4 := -4 * (Real.pi : ℂ) * Complex.I * ppavPBaseEB 4 l -
    (Real.pi : ℂ) * (ppavLatticeS l 1 : ℂ) ^ 2 +
    2 * (Real.pi : ℂ) * Complex.I * (ppavLatticeS l 1 : ℂ) * z 1
  let e5 := -4 * (Real.pi : ℂ) * Complex.I * ppavPBaseEB 5 l -
    (Real.pi : ℂ) * (ppavLatticeS l 2 : ℂ) ^ 2 +
    2 * (Real.pi : ℂ) * Complex.I * (ppavLatticeS l 2 : ℂ) * z 2
  let s1 := (-1 : ℂ) ^ (ppavLatticeM l 1 + ppavLatticeS l 1)
  let s2 := (-1 : ℂ) ^ (ppavLatticeM l 2 + ppavLatticeS l 2)
  change _ * (Complex.exp e0 * (s1 * Complex.exp e1) * (s2 * Complex.exp e2) *
    Complex.exp e3 * (s1 * Complex.exp e4) * (s2 * Complex.exp e5)) = _
  have hrearr : Complex.exp e0 * (s1 * Complex.exp e1) * (s2 * Complex.exp e2) *
      Complex.exp e3 * (s1 * Complex.exp e4) * (s2 * Complex.exp e5) =
      (s1 * s1) * (s2 * s2) *
        (Complex.exp e0 * Complex.exp e1 * Complex.exp e2 *
          Complex.exp e3 * Complex.exp e4 * Complex.exp e5) := by ring
  rw [hrearr, hsign1, hsign2, one_mul, one_mul]
  simp only [← Complex.exp_add]
  let nInt : ℤ := -(ppavLatticeP l 1 + ppavLatticeP l 2 + ppavLatticeQ l 1)
  have hexp_eq :
      4 * (2 * (Real.pi : ℂ) * Complex.I *
          (-(1 / 8 : ℂ) * (ppavLatticeP l 1 : ℂ) - (1 / 8 : ℂ) * (ppavLatticeQ l 0 : ℂ) -
            (1 / 8 : ℂ) * (ppavLatticeQ l 1 : ℂ) - (1 / 16 : ℂ) * (ppavLatticeQ l 2 : ℂ)) +
        ((Real.pi : ℂ) / 2) * (∑ i : Fin 3, (ppavLatticeS l i : ℂ) ^ 2) -
        (Real.pi : ℂ) * Complex.I * (∑ i : Fin 3, (ppavLatticeS l i : ℂ) * z i)) +
        (e0 + e1 + e2 + e3 + e4 + e5) =
      (-2 * (Real.pi : ℂ) * Complex.I * ∑ r : Fin 6, ppavNodeEB r l) +
        (nInt : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    dsimp only [e0, e1, e2, e3, e4, e5, nInt]
    simp only [Fin.sum_univ_three, Fin.sum_univ_six, ppavPBaseEB, ppavNodeEB,
      ppavLatticeM, ppavLatticeS, Matrix.mulVec, dotProduct, ppavTwoPInt, ppavTwoQInt,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### 5. Augmented `10 × 10` inverse-column local kernel frames and `ppavWitnessBundle g hg` -/

theorem contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {f : ι → E → ℂ} (hf : ∀ i ∈ s, ContDiff ℂ ∞ (f i)) :
    ContDiff ℂ ∞ (fun y => ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using contDiff_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem contDiff_matrix_det {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j, ContDiff ℂ ∞ (fun y => M y i j)) :
    ContDiff ℂ ∞ (fun y => (M y).det) := by
  have hrewrite : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ i : Fin n, M y (σ i) i := by
    funext y
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hrewrite]
  exact ContDiff.sum fun σ _ =>
    contDiff_const.mul (contDiff_finset_prod Finset.univ fun i _ => hM (σ i) i)

theorem contDiff_matrix_adjugate {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j, ContDiff ℂ ∞ (fun y => M y i j)) (i j : Fin n) :
    ContDiff ℂ ∞ (fun y => (M y).adjugate i j) := by
  have hrewrite : (fun y => (M y).adjugate i j) =
      fun y => ((M y).updateRow j (Pi.single i (1 : ℂ))).det := by
    funext y; exact Matrix.adjugate_apply (M y) i j
  rw [hrewrite]
  refine contDiff_matrix_det fun k l => ?_
  by_cases hk : k = j
  · subst hk
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne hk]
    exact hM k l

/-- Fixed-index equivalence `Fin 6 ⊕ Fin 4 ≃ Fin 10` splitting the `6` rows of `ppavG0` and
the `4` rows of `ppavBotProj`. -/
def ppavAugEquiv : Fin 6 ⊕ Fin 4 ≃ Fin 10 := finSumFinEquiv

/-- Chosen `ℂ`-basis of the 4-dimensional kernel `ker(ppavG0 (ppavZCoord y₀))`. -/
def ppavKerBasis (y₀ : AbelianCover 3) :
    Module.Basis (Fin 4) ℂ (LinearMap.ker (Matrix.toLin' (ppavG0 (ppavZCoord y₀)))) :=
  Module.finBasisOfFinrankEq ℂ _ (ppavG0_ker_finrank (ppavZCoord y₀))

/-- `10 × 4` matrix whose columns are `ppavKerBasis y₀ 0, ..., ppavKerBasis y₀ 3`. -/
def ppavKerBasisMat (y₀ : AbelianCover 3) : Matrix (Fin 10) (Fin 4) ℂ :=
  fun k a => (ppavKerBasis y₀ a).val k

/-- Constant `4 × 10` conjugate-transpose projection `ppavBotProj y₀ = (ppavKerBasisMat y₀)ᴴ`. -/
def ppavBotProj (y₀ : AbelianCover 3) : Matrix (Fin 4) (Fin 10) ℂ :=
  (ppavKerBasisMat y₀)ᴴ

/-- Augmented `10 × 10` holomorphic matrix stacking `ppavG0 (ppavZCoord y)` (`6 × 10`) above
the constant `4 × 10` row block `ppavBotProj y₀`. -/
def ppavAugMatrix (y₀ y : AbelianCover 3) : Matrix (Fin 10) (Fin 10) ℂ :=
  fun i j =>
    match ppavAugEquiv.symm i with
    | Sum.inl r => ppavG0 (ppavZCoord y) r j
    | Sum.inr a => ppavBotProj y₀ a j

@[simp] theorem ppavAugMatrix_inl (y₀ y : AbelianCover 3) (r : Fin 6) (j : Fin 10) :
    ppavAugMatrix y₀ y (ppavAugEquiv (Sum.inl r)) j = ppavG0 (ppavZCoord y) r j := by
  simp [ppavAugMatrix]

@[simp] theorem ppavAugMatrix_inr (y₀ y : AbelianCover 3) (a : Fin 4) (j : Fin 10) :
    ppavAugMatrix y₀ y (ppavAugEquiv (Sum.inr a)) j = ppavBotProj y₀ a j := by
  simp [ppavAugMatrix]

theorem contDiff_ppavAugMatrix_entry (y₀ : AbelianCover 3) (i j : Fin 10) :
    ContDiff ℂ ∞ (fun y : AbelianCover 3 => ppavAugMatrix y₀ y i j) := by
  unfold ppavAugMatrix
  cases ppavAugEquiv.symm i with
  | inl r => exact (contDiff_ppavG0_entry r j).comp contDiff_ppavZCoord
  | inr a => exact contDiff_const

theorem contDiff_ppavAugMatrix_det (y₀ : AbelianCover 3) :
    ContDiff ℂ ∞ (fun y : AbelianCover 3 => (ppavAugMatrix y₀ y).det) :=
  contDiff_matrix_det (contDiff_ppavAugMatrix_entry y₀)

theorem ppavAugMatrix_self_injective (y₀ : AbelianCover 3) :
    Function.Injective (Matrix.toLin' (ppavAugMatrix y₀ y₀)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv_ker : v ∈ LinearMap.ker (Matrix.toLin' (ppavG0 (ppavZCoord y₀))) := by
    rw [LinearMap.mem_ker]
    funext r
    have hr := congrFun hv (ppavAugEquiv (Sum.inl r))
    simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, ppavAugMatrix_inl,
      Pi.zero_apply] using hr
  have hv_bot : ∀ a : Fin 4, (ppavBotProj y₀ *ᵥ v) a = 0 := by
    intro a
    have ha := congrFun hv (ppavAugEquiv (Sum.inr a))
    simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, ppavAugMatrix_inr,
      Pi.zero_apply] using ha
  let vSub : LinearMap.ker (Matrix.toLin' (ppavG0 (ppavZCoord y₀))) := ⟨v, hv_ker⟩
  let c : Fin 4 → ℂ := fun a => (ppavKerBasis y₀).repr vSub a
  have hv_expand : ∀ k : Fin 10, v k = ∑ a : Fin 4, c a * ppavKerBasisMat y₀ k a := by
    intro k
    have hrepr := congrArg (fun u => u.val k) ((ppavKerBasis y₀).sum_repr vSub)
    dsimp only [vSub, c, ppavKerBasisMat] at hrepr ⊢
    rw [← hrepr, Submodule.coe_sum]
    simp only [Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hdot : ∑ k : Fin 10, star (v k) * v k = 0 := by
    have h0 : ∑ a : Fin 4, star (c a) * (ppavBotProj y₀ *ᵥ v) a = 0 := by
      simp only [hv_bot, mul_zero, Finset.sum_const_zero]
    rw [← h0]
    have hterm : ∀ k : Fin 10,
        star (v k) * v k =
          ∑ a : Fin 4, star (c a) * (star (ppavKerBasisMat y₀ k a) * v k) := by
      intro k
      have hstar : star (v k) = ∑ a : Fin 4, star (c a) * star (ppavKerBasisMat y₀ k a) := by
        rw [hv_expand k, star_sum]
        refine Finset.sum_congr rfl fun a _ => by rw [star_mul, mul_comm]
      rw [hstar, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [ppavBotProj, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Finset.mul_sum]
  have hre : ∑ k : Fin 10, ‖v k‖ ^ 2 = 0 := by
    have h0 := congrArg Complex.re hdot
    simp only [Complex.re_sum, Complex.zero_re] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ‖v k‖ ^ 2 = (starRingEnd ℂ (v k) * v k).re
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  funext k
  have hk0 : ‖v k‖ ^ 2 = 0 :=
    le_antisymm
      ((Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ k)).trans hre.le)
      (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk0)

theorem ppavAugMatrix_self_det_ne_zero (y₀ : AbelianCover 3) :
    (ppavAugMatrix y₀ y₀).det ≠ 0 := by
  have hbij : Function.Bijective (Matrix.toLin' (ppavAugMatrix y₀ y₀)) :=
    ⟨ppavAugMatrix_self_injective y₀,
      LinearMap.injective_iff_surjective.mp (ppavAugMatrix_self_injective y₀)⟩
  let e := LinearEquiv.ofBijective _ hbij
  have hmul : ppavAugMatrix y₀ y₀ * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    apply LinearMap.ext; intro v; exact e.apply_symm_apply v
  have hunit : IsUnit (ppavAugMatrix y₀ y₀).det :=
    isUnit_iff_exists_inv.mpr
      ⟨(LinearMap.toMatrix' e.symm.toLinearMap).det,
        by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
  exact hunit.ne_zero

/-- Last `4` columns of `(ppavAugMatrix y₀ y)⁻¹`, forming a holomorphic local frame of
`ker(ppavG0 (ppavZCoord y))` around `y₀`. -/
def ppavLocalFrame (y₀ y : AbelianCover 3) : Matrix (Fin 10) (Fin 4) ℂ :=
  fun k a =>
    ((ppavAugMatrix y₀ y).det)⁻¹ *
      (ppavAugMatrix y₀ y).adjugate k (ppavAugEquiv (Sum.inr a))

theorem ppavAugMatrix_mul_localFrame {y₀ y : AbelianCover 3}
    (hdet : (ppavAugMatrix y₀ y).det ≠ 0) (i : Fin 10) (a : Fin 4) :
    (ppavAugMatrix y₀ y * ppavLocalFrame y₀ y) i a =
      (1 : Matrix (Fin 10) (Fin 10) ℂ) i (ppavAugEquiv (Sum.inr a)) := by
  have hmul := congrArg (fun M => M i (ppavAugEquiv (Sum.inr a)))
    (Matrix.mul_adjugate (ppavAugMatrix y₀ y))
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, ppavLocalFrame] at hmul ⊢
  calc ∑ k : Fin 10, ppavAugMatrix y₀ y i k *
        (((ppavAugMatrix y₀ y).det)⁻¹ *
          (ppavAugMatrix y₀ y).adjugate k (ppavAugEquiv (Sum.inr a)))
      = ((ppavAugMatrix y₀ y).det)⁻¹ *
          ∑ k : Fin 10, ppavAugMatrix y₀ y i k *
            (ppavAugMatrix y₀ y).adjugate k (ppavAugEquiv (Sum.inr a)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ((ppavAugMatrix y₀ y).det)⁻¹ *
          ((ppavAugMatrix y₀ y).det *
            (1 : Matrix (Fin 10) (Fin 10) ℂ) i (ppavAugEquiv (Sum.inr a))) := by
          rw [hmul]
    _ = (1 : Matrix (Fin 10) (Fin 10) ℂ) i (ppavAugEquiv (Sum.inr a)) :=
          inv_mul_cancel_left₀ hdet _

theorem ppavG0_mul_localFrame {y₀ y : AbelianCover 3}
    (hdet : (ppavAugMatrix y₀ y).det ≠ 0) :
    ppavG0 (ppavZCoord y) * ppavLocalFrame y₀ y = 0 := by
  ext r a
  have h := ppavAugMatrix_mul_localFrame hdet (ppavAugEquiv (Sum.inl r)) a
  have hne : ppavAugEquiv (Sum.inl r) ≠ ppavAugEquiv (Sum.inr a) :=
    fun heq => Sum.inl_ne_inr (ppavAugEquiv.injective heq)
  rw [Matrix.one_apply_ne hne] at h
  simpa only [Matrix.mul_apply, ppavAugMatrix_inl, Matrix.zero_apply] using h

theorem ppavBotProj_mul_localFrame {y₀ y : AbelianCover 3}
    (hdet : (ppavAugMatrix y₀ y).det ≠ 0) :
    ppavBotProj y₀ * ppavLocalFrame y₀ y = 1 := by
  ext b a
  have h := ppavAugMatrix_mul_localFrame hdet (ppavAugEquiv (Sum.inr b)) a
  have h1 : (1 : Matrix (Fin 10) (Fin 10) ℂ) (ppavAugEquiv (Sum.inr b))
      (ppavAugEquiv (Sum.inr a)) = (1 : Matrix (Fin 4) (Fin 4) ℂ) b a := by
    by_cases hba : b = a
    · subst hba; simp only [Matrix.one_apply_eq]
    · have hne : ppavAugEquiv (Sum.inr b) ≠ ppavAugEquiv (Sum.inr a) :=
        fun heq => hba (Sum.inr.inj (ppavAugEquiv.injective heq))
      rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne hba]
  rw [h1] at h
  simpa only [Matrix.mul_apply, ppavAugMatrix_inr] using h

theorem ppavLocalFrame_mul_botProj_mulVec {y₀ y : AbelianCover 3}
    (hdet : (ppavAugMatrix y₀ y).det ≠ 0) {u : Fin 10 → ℂ}
    (hu : ppavG0 (ppavZCoord y) *ᵥ u = 0) :
    ppavLocalFrame y₀ y *ᵥ (ppavBotProj y₀ *ᵥ u) = u := by
  let w : Fin 10 → ℂ := ppavLocalFrame y₀ y *ᵥ (ppavBotProj y₀ *ᵥ u) - u
  have hw_aug : ppavAugMatrix y₀ y *ᵥ w = 0 := by
    funext i
    obtain ⟨s, rfl⟩ := ppavAugEquiv.surjective i
    cases s with
    | inl r =>
      have h1 : (ppavAugMatrix y₀ y *ᵥ w) (ppavAugEquiv (Sum.inl r)) =
          (ppavG0 (ppavZCoord y) *ᵥ (ppavLocalFrame y₀ y *ᵥ (ppavBotProj y₀ *ᵥ u))) r -
            (ppavG0 (ppavZCoord y) *ᵥ u) r := by
        simp only [w, Matrix.mulVec, dotProduct, ppavAugMatrix_inl, Pi.sub_apply, mul_sub,
          Finset.sum_sub_distrib]
      rw [h1, Matrix.mulVec_mulVec, ppavG0_mul_localFrame hdet, hu, Matrix.zero_mulVec,
        Pi.zero_apply, sub_self, Pi.zero_apply]
    | inr a =>
      have h1 : (ppavAugMatrix y₀ y *ᵥ w) (ppavAugEquiv (Sum.inr a)) =
          (ppavBotProj y₀ *ᵥ (ppavLocalFrame y₀ y *ᵥ (ppavBotProj y₀ *ᵥ u))) a -
            (ppavBotProj y₀ *ᵥ u) a := by
        simp only [w, Matrix.mulVec, dotProduct, ppavAugMatrix_inr, Pi.sub_apply, mul_sub,
          Finset.sum_sub_distrib]
      rw [h1, Matrix.mulVec_mulVec, ppavBotProj_mul_localFrame hdet, Matrix.one_mulVec,
        sub_self, Pi.zero_apply]
  have hw_zero : w = 0 := by
    funext k
    have hadj := congrFun (congrArg (fun v => (ppavAugMatrix y₀ y).adjugate *ᵥ v) hw_aug) k
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul] at hadj
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Pi.zero_apply] at hadj
    exact (mul_eq_zero.mp hadj).resolve_left hdet
  exact sub_eq_zero.mp hw_zero

theorem ppavLocalFrame_mul_botProj_mul {m : ℕ} {y₀ y : AbelianCover 3}
    (hdet : (ppavAugMatrix y₀ y).det ≠ 0) {M : Matrix (Fin 10) (Fin m) ℂ}
    (hM : ppavG0 (ppavZCoord y) * M = 0) :
    ppavLocalFrame y₀ y * (ppavBotProj y₀ * M) = M := by
  ext k c
  have hcol : ppavG0 (ppavZCoord y) *ᵥ (fun j => M j c) = 0 := by
    funext r
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.zero_apply,
      Pi.zero_apply] using congrArg (fun A => A r c) hM
  have hvec := congrFun (ppavLocalFrame_mul_botProj_mulVec hdet hcol) k
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hvec

theorem contDiffAt_ppavLocalFrame_entry {y₀ y : AbelianCover 3}
    (hdet : (ppavAugMatrix y₀ y).det ≠ 0) (k : Fin 10) (a : Fin 4) :
    ContDiffAt ℂ ∞ (fun w : AbelianCover 3 => ppavLocalFrame y₀ w k a) y := by
  unfold ppavLocalFrame
  exact ((contDiff_ppavAugMatrix_det y₀).contDiffAt.inv hdet).mul
    ((contDiff_matrix_adjugate (contDiff_ppavAugMatrix_entry y₀) k
      (ppavAugEquiv (Sum.inr a))).contDiffAt)

/-- Standard elementary matrix unit `(Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)` sending `v` to `v b • e_a`. -/
def ppavBasisCLM4 (a b : Fin 4) : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) b).smulRight
    (Pi.single a (1 : ℂ))

/-- Canonical promotion of a `4 × 4` complex matrix to `(Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)`. -/
def ppavMatrixToCLM4 (M : Matrix (Fin 4) (Fin 4) ℂ) : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  ∑ a : Fin 4, ∑ b : Fin 4, M a b • ppavBasisCLM4 a b

theorem ppavMatrixToCLM4_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    ppavMatrixToCLM4 M v = M *ᵥ v := by
  funext c
  simp only [ppavMatrixToCLM4, ppavBasisCLM4, FunLike.coe_sum,
    FunLike.coe_smul, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  fin_cases c <;>
    simp [Fin.sum_univ_four, Pi.single_apply]

@[simp] theorem ppavMatrixToCLM4_one :
    ppavMatrixToCLM4 1 = ContinuousLinearMap.id ℂ (Fin 4 → ℂ) := by
  ext v c
  rw [ppavMatrixToCLM4_apply, Matrix.one_mulVec, ContinuousLinearMap.id_apply]

theorem ppavMatrixToCLM4_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    ppavMatrixToCLM4 A (ppavMatrixToCLM4 B v) = ppavMatrixToCLM4 (A * B) v := by
  rw [ppavMatrixToCLM4_apply, ppavMatrixToCLM4_apply, ppavMatrixToCLM4_apply,
    Matrix.mulVec_mulVec]

/-- Local `4 × 4` holomorphic transition matrix from center `yᵢ` to center `yⱼ` under deck shift `l`. -/
def ppavTransitionMat (yᵢ yⱼ : AbelianCover 3) (l : (ppavPeriodData 3).L₀)
    (y : AbelianCover 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  ppavBotProj yⱼ * ppavJTilde10 l y * ppavLocalFrame yᵢ y

theorem contDiffAt_ppavTransitionCLM (g : ℕ) (hg : 3 ≤ g)
    (yᵢ yⱼ : AbelianCover 3) (l : (ppavPeriodData 3).L₀)
    {w : AbelianCover g} (hdet : (ppavAugMatrix yᵢ (ppavCoverProj g hg w)).det ≠ 0) :
    ContDiffAt ℂ ∞
      (fun u : AbelianCover g =>
        ppavMatrixToCLM4 (ppavTransitionMat yᵢ yⱼ l (ppavCoverProj g hg u))) w := by
  unfold ppavMatrixToCLM4
  refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
  have hentry : ContDiffAt ℂ ∞
      (fun u : AbelianCover g => ppavTransitionMat yᵢ yⱼ l (ppavCoverProj g hg u) a b) w := by
    unfold ppavTransitionMat
    simp only [Matrix.mul_apply]
    refine ContDiffAt.sum fun k _ => ?_
    refine ContDiffAt.mul ?_
      ((contDiffAt_ppavLocalFrame_entry hdet k b).comp w (ppavCoverProj g hg).contDiff.contDiffAt)
    refine ContDiffAt.sum fun m _ => contDiffAt_const.mul ?_
    exact ((contDiff_ppavJTilde10_entry l m k).comp (ppavCoverProj g hg).contDiff).contDiffAt
  exact hentry.smul (contDiffAt_const (c := ppavBasisCLM4 a b))

/-- Projected 3-dimensional cover center of chart `i` on `ComplexTorus (ppavPeriodData g).L₀`. -/
def ppavChartCenter {g : ℕ} (hg : 3 ≤ g) (i : ComplexTorus (ppavPeriodData g).L₀) :
    AbelianCover 3 :=
  ppavCoverProj g hg (AppellHumbert.chart (ppavPeriodData g).L₀ i i)

/-- Projected 3-dimensional local cover lift `ppavCoverProj (chart i x)`. -/
def ppavChartLift {g : ℕ} (hg : 3 ≤ g) (i x : ComplexTorus (ppavPeriodData g).L₀) :
    AbelianCover 3 :=
  ppavCoverProj g hg (AppellHumbert.chart (ppavPeriodData g).L₀ i x)

/-- Projected 3-dimensional deck displacement in `(ppavPeriodData 3).L₀`. -/
def ppavDisp3 {g : ℕ} (hg : 3 ≤ g) (i j x : ComplexTorus (ppavPeriodData g).L₀) :
    (ppavPeriodData 3).L₀ :=
  ⟨ppavCoverProj g hg (AppellHumbert.displacement (ppavPeriodData g).L₀ i j x).val,
    ppavCoverProj_mem_L0 hg (AppellHumbert.displacement (ppavPeriodData g).L₀ i j x).property⟩

theorem ppavDisp3_congr {g : ℕ} (hg : 3 ≤ g) {i j y x : ComplexTorus (ppavPeriodData g).L₀}
    (h : AppellHumbert.displacement (ppavPeriodData g).L₀ i j y =
      AppellHumbert.displacement (ppavPeriodData g).L₀ i j x) :
    ppavDisp3 hg i j y = ppavDisp3 hg i j x := by
  apply Subtype.ext
  dsimp only [ppavDisp3]
  rw [h]

/-- Open chart domain where `AppellHumbert.chart i` is defined and `ppavAugMatrix` is invertible. -/
def ppavBaseSet {g : ℕ} (hg : 3 ≤ g) (i : ComplexTorus (ppavPeriodData g).L₀) :
    Set (ComplexTorus (ppavPeriodData g).L₀) :=
  let L₀ := (ppavPeriodData g).L₀
  (AppellHumbert.chart L₀ i).source ∩
    AppellHumbert.chart L₀ i ⁻¹'
      {w : AbelianCover g | (ppavAugMatrix (ppavChartCenter hg i) (ppavCoverProj g hg w)).det ≠ 0}

theorem isOpen_ppavBaseSet {g : ℕ} (hg : 3 ≤ g) (i : ComplexTorus (ppavPeriodData g).L₀) :
    IsOpen (ppavBaseSet hg i) := by
  let L₀ := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  have hcont : Continuous (fun w : AbelianCover g =>
      (ppavAugMatrix (ppavChartCenter hg i) (ppavCoverProj g hg w)).det) :=
    (contDiff_ppavAugMatrix_det _).continuous.comp (ppavCoverProj g hg).continuous
  exact (AppellHumbert.chart L₀ i).isOpen_inter_preimage
    (isOpen_compl_singleton.preimage hcont)

theorem self_mem_ppavBaseSet {g : ℕ} (hg : 3 ≤ g) (i : ComplexTorus (ppavPeriodData g).L₀) :
    i ∈ ppavBaseSet hg i := by
  let L₀ := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  exact ⟨AppellHumbert.in_chart L₀ i, ppavAugMatrix_self_det_ne_zero (ppavChartCenter hg i)⟩

/-- `VectorBundleCore` gluing the untwisted rank-`4` native holomorphic Jacobi-theta kernel
bundle `ppavWitnessBundle g hg` on `ComplexTorus (ppavPeriodData g).L₀` (`g ≥ 3`). -/
def ppavBundleCore (g : ℕ) (hg : 3 ≤ g) :
    VectorBundleCore ℂ (ComplexTorus (ppavPeriodData g).L₀) (Fin 4 → ℂ)
      (ComplexTorus (ppavPeriodData g).L₀) :=
  let L₀ := (ppavPeriodData g).L₀
  letI : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  { baseSet := ppavBaseSet hg
    isOpen_baseSet := isOpen_ppavBaseSet hg
    indexAt := id
    mem_baseSet_at := self_mem_ppavBaseSet hg
    coordChange := fun i j x =>
      ppavMatrixToCLM4
        (ppavTransitionMat (ppavChartCenter hg i) (ppavChartCenter hg j)
          (ppavDisp3 hg i j x) (ppavChartLift hg i x))
    coordChange_self := fun i x hx v => by
      have hd0 : ppavDisp3 hg i i x = 0 := by
        apply Subtype.ext
        change ppavCoverProj g hg (AppellHumbert.displacement L₀ i i x).val = 0
        rw [AppellHumbert.displacement_self L₀ i x hx.1]
        exact (ppavCoverProj g hg).map_zero
      have hdet_i : (ppavAugMatrix (ppavChartCenter hg i) (ppavChartLift hg i x)).det ≠ 0 := hx.2
      unfold ppavTransitionMat
      rw [hd0, ppavJTilde10_zero, Matrix.mul_one, ppavBotProj_mul_localFrame hdet_i,
        ppavMatrixToCLM4_one, ContinuousLinearMap.id_apply]
    continuousOn_coordChange := fun i j x hx => by
      have hc : ContinuousAt
          (fun y => ppavMatrixToCLM4
            (ppavTransitionMat (ppavChartCenter hg i) (ppavChartCenter hg j)
              (ppavDisp3 hg i j x) (ppavChartLift hg i y))) x :=
        (contDiffAt_ppavTransitionCLM g hg _ _ (ppavDisp3 hg i j x) hx.1.2).continuousAt.comp
          ((AppellHumbert.chart L₀ i).continuousAt hx.1.1)
      refine (hc.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [AppellHumbert.displacement_eventually_const L₀ i j x ⟨hx.1.1, hx.2.1⟩]
        with y hy
      exact congrArg
        (fun d => ppavMatrixToCLM4
          (ppavTransitionMat (ppavChartCenter hg i) (ppavChartCenter hg j) d
            (ppavChartLift hg i y)))
        (ppavDisp3_congr hg hy)
    coordChange_comp := fun i j k x hx v => by
      rw [ppavMatrixToCLM4_mul]
      congr 1
      congr 1
      have hsrc_ij : x ∈ (AppellHumbert.chart L₀ i).source ∩ (AppellHumbert.chart L₀ j).source :=
        ⟨hx.1.1.1, hx.1.2.1⟩
      have hsrc_ijk : x ∈ (AppellHumbert.chart L₀ i).source ∩
          (AppellHumbert.chart L₀ j).source ∩ (AppellHumbert.chart L₀ k).source :=
        ⟨hsrc_ij, hx.2.1⟩
      have hdet_i : (ppavAugMatrix (ppavChartCenter hg i) (ppavChartLift hg i x)).det ≠ 0 :=
        hx.1.1.2
      have hdet_j : (ppavAugMatrix (ppavChartCenter hg j) (ppavChartLift hg j x)).det ≠ 0 :=
        hx.1.2.2
      have hlift_add : ppavChartLift hg j x =
          ppavChartLift hg i x + (ppavDisp3 hg i j x).val := by
        unfold ppavChartLift ppavDisp3
        rw [← (ppavCoverProj g hg).map_add,
          ← AppellHumbert.chart_eq_add_displacement L₀ i j x hsrc_ij]
      have hdisp_add : ppavDisp3 hg i j x + ppavDisp3 hg j k x = ppavDisp3 hg i k x := by
        apply Subtype.ext
        change ppavCoverProj g hg (AppellHumbert.displacement L₀ i j x).val +
            ppavCoverProj g hg (AppellHumbert.displacement L₀ j k x).val =
          ppavCoverProj g hg (AppellHumbert.displacement L₀ i k x).val
        rw [add_comm, ← (ppavCoverProj g hg).map_add]
        exact congrArg (fun d : L₀ => ppavCoverProj g hg d.val)
          (AppellHumbert.displacement_comp L₀ i j k x hsrc_ijk)
      have hkerM : ppavG0 (ppavZCoord (ppavChartLift hg j x)) *
          (ppavJTilde10 (ppavDisp3 hg i j x) (ppavChartLift hg i x) *
            ppavLocalFrame (ppavChartCenter hg i) (ppavChartLift hg i x)) = 0 := by
        rw [hlift_add, ← Matrix.mul_assoc, ppavG0_intertwine, Matrix.mul_assoc,
          ppavG0_mul_localFrame hdet_i, Matrix.mul_zero]
      unfold ppavTransitionMat
      calc (ppavBotProj (ppavChartCenter hg k) *
              ppavJTilde10 (ppavDisp3 hg j k x) (ppavChartLift hg j x) *
              ppavLocalFrame (ppavChartCenter hg j) (ppavChartLift hg j x)) *
            (ppavBotProj (ppavChartCenter hg j) *
              ppavJTilde10 (ppavDisp3 hg i j x) (ppavChartLift hg i x) *
              ppavLocalFrame (ppavChartCenter hg i) (ppavChartLift hg i x))
          = ppavBotProj (ppavChartCenter hg k) *
              ppavJTilde10 (ppavDisp3 hg j k x) (ppavChartLift hg j x) *
              (ppavLocalFrame (ppavChartCenter hg j) (ppavChartLift hg j x) *
                (ppavBotProj (ppavChartCenter hg j) *
                  (ppavJTilde10 (ppavDisp3 hg i j x) (ppavChartLift hg i x) *
                    ppavLocalFrame (ppavChartCenter hg i) (ppavChartLift hg i x)))) := by
              simp only [Matrix.mul_assoc]
        _ = ppavBotProj (ppavChartCenter hg k) *
              (ppavJTilde10 (ppavDisp3 hg j k x) (ppavChartLift hg j x) *
                ppavJTilde10 (ppavDisp3 hg i j x) (ppavChartLift hg i x)) *
              ppavLocalFrame (ppavChartCenter hg i) (ppavChartLift hg i x) := by
              rw [ppavLocalFrame_mul_botProj_mul hdet_j hkerM]
              simp only [Matrix.mul_assoc]
        _ = ppavBotProj (ppavChartCenter hg k) *
              ppavJTilde10 (ppavDisp3 hg i k x) (ppavChartLift hg i x) *
              ppavLocalFrame (ppavChartCenter hg i) (ppavChartLift hg i x) := by
              rw [hlift_add, ppavJTilde10_add, hdisp_add] }

/-- The untwisted rank-`4` native holomorphic vector bundle `E₀ = Φ_𝒫(ν_* L) ⊗ Θ` on
`ComplexTorus (ppavPeriodData g).L₀` (`g ≥ 3`). -/
abbrev ppavWitnessBundle (g : ℕ) (hg : 3 ≤ g) :
    ComplexTorus (ppavPeriodData g).L₀ → Type :=
  (ppavBundleCore g hg).Fiber

instance instPPAVWitnessBundleTopologicalSpaceTotal (g : ℕ) (hg : 3 ≤ g) :
    TopologicalSpace (Bundle.TotalSpace (Fin 4 → ℂ) (ppavWitnessBundle g hg)) :=
  (ppavBundleCore g hg).toTopologicalSpace

instance instPPAVWitnessBundleFiberBundle (g : ℕ) (hg : 3 ≤ g) :
    FiberBundle (Fin 4 → ℂ) (ppavWitnessBundle g hg) :=
  (ppavBundleCore g hg).fiberBundle

instance instPPAVWitnessBundleVectorBundle (g : ℕ) (hg : 3 ≤ g) :
    VectorBundle ℂ (Fin 4 → ℂ) (ppavWitnessBundle g hg) :=
  (ppavBundleCore g hg).vectorBundle

instance instPPAVWitnessBundleModuleReal (g : ℕ) (hg : 3 ≤ g)
    (x : ComplexTorus (ppavPeriodData g).L₀) :
    Module ℝ (ppavWitnessBundle g hg x) :=
  Module.restrictScalars ℝ ℂ (ppavWitnessBundle g hg x)

instance instPPAVWitnessBundleScalarTower (g : ℕ) (hg : 3 ≤ g)
    (x : ComplexTorus (ppavPeriodData g).L₀) :
    IsScalarTower ℝ ℂ (ppavWitnessBundle g hg x) :=
  IsScalarTower.restrictScalars ℝ ℂ (ppavWitnessBundle g hg x)

theorem ppavBundleCore_isHolomorphic (g : ℕ) (hg : 3 ≤ g) :
    let L₀ := (ppavPeriodData g).L₀
    letI : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
    letI : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
    (ppavBundleCore g hg).IsContMDiff 𝓘(ℂ, AbelianCover g) ∞ := by
  let L₀ := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
  let _ : IsManifold 𝓘(ℂ, AbelianCover g) ∞ (ComplexTorus L₀) :=
    have : IsManifold 𝓘(ℂ, AbelianCover g) (⊤ : ℕ∞ω) (ComplexTorus L₀) := torus_isManifold L₀
    IsManifold.of_le le_top
  constructor
  intro i j x hx
  have hch : ContMDiffAt 𝓘(ℂ, AbelianCover g) 𝓘(ℂ, AbelianCover g) ∞
      (AppellHumbert.chart L₀ i) x :=
    (contMDiffOn_chart (I := 𝓘(ℂ, AbelianCover g)) (n := ∞) (x := i)).contMDiffAt
      ((AppellHumbert.chart L₀ i).open_source.mem_nhds hx.1.1)
  have htr : ContMDiffAt 𝓘(ℂ, AbelianCover g)
      𝓘(ℂ, (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)) ∞
      (fun w : AbelianCover g =>
        ppavMatrixToCLM4 (ppavTransitionMat (ppavChartCenter hg i) (ppavChartCenter hg j)
          (ppavDisp3 hg i j x) (ppavCoverProj g hg w)))
      (AppellHumbert.chart L₀ i x) :=
    (contDiffAt_ppavTransitionCLM g hg _ _ (ppavDisp3 hg i j x) hx.1.2).contMDiffAt
  have hcomp := htr.comp x hch
  refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [AppellHumbert.displacement_eventually_const L₀ i j x ⟨hx.1.1, hx.2.1⟩]
    with y hy
  change ppavMatrixToCLM4
      (ppavTransitionMat (ppavChartCenter hg i) (ppavChartCenter hg j)
        (ppavDisp3 hg i j y) (ppavChartLift hg i y)) =
    ppavMatrixToCLM4
      (ppavTransitionMat (ppavChartCenter hg i) (ppavChartCenter hg j)
        (ppavDisp3 hg i j x) (ppavChartLift hg i y))
  rw [ppavDisp3_congr hg hy]

theorem ppavWitnessBundle_isHolomorphic (g : ℕ) (hg : 3 ≤ g) :
    let L₀ := (ppavPeriodData g).L₀
    letI : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
    letI : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
    ContMDiffVectorBundle ∞ (Fin 4 → ℂ) (ppavWitnessBundle g hg) 𝓘(ℂ, AbelianCover g) := by
  let L₀ := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
  have _ := ppavBundleCore_isHolomorphic g hg
  exact (ppavBundleCore g hg).instContMDiffVectorBundle

theorem ppavWitnessBundle_exists_weightedCharts (g : ℕ) (hg : 3 ≤ g) :
    let L₀ := (ppavPeriodData g).L₀
    letI : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
    letI : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
    letI : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
    letI : T2Space (ComplexTorus L₀) := (ppavPeriodData g).fiberT2 0
    letI : CompactSpace (ComplexTorus L₀) := (ppavPeriodData g).fiberCompact 0
    ∃ (ι₀ : Type) (_ : Fintype ι₀) (_ : DecidableEq ι₀),
      Nonempty (WeightedBundleCharts
        (E := AbelianCover g) (M := ComplexTorus L₀) (κ := Fin 4)
        (ppavWitnessBundle g hg) ι₀) := by
  classical
  let L₀ := (ppavPeriodData g).L₀
  let _ : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  let _ : ChartedSpace (AbelianCover g) (ComplexTorus L₀) := torusChartedSpace L₀
  let _ : IsManifold 𝓘(ℝ, AbelianCover g) ∞ (ComplexTorus L₀) := torus_isRealManifold L₀
  let _ : T2Space (ComplexTorus L₀) := (ppavPeriodData g).fiberT2 0
  let _ : CompactSpace (ComplexTorus L₀) := (ppavPeriodData g).fiberCompact 0
  obtain ⟨s, hs⟩ := exists_weightedBundleCharts
    (E := AbelianCover g) (M := ComplexTorus L₀) (κ := Fin 4) (V := ppavWitnessBundle g hg)
  exact ⟨↥s, inferInstance, inferInstance, hs⟩

end

end TruthMines.Results.WeakSemiregularityObstruction
