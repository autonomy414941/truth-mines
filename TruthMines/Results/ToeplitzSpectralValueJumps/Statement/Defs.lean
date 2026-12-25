module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import TruthMines.Core.OperatorTheory.Resolvent

/-!
# Statement Definitions: Toeplitz Spectral Value Jumps

Self-contained public definitions for the half-line banded Toeplitz operator, Böttcher–Grudsky
transfer operator and spectral value sets, and the cubic counterexample channels.
-/

set_option autoImplicit false

@[expose] public section

open scoped ComplexInnerProductSpace ENNReal InnerProductSpace Real
open Filter MeasureTheory Topology

namespace TruthMines.Results.ToeplitzSpectralValueJumps

/-- The complex Hilbert space `ℓ²(ℕ)`, identified with the Hardy space `H²(𝔻)`. -/
abbrev Ell2Nat : Type := lp (fun _ : ℕ => ℂ) 2

/-- The first standard basis vector `e₀ ∈ ℓ²(ℕ)`, corresponding to `1 ∈ H²(𝔻)`. -/
noncomputable def e0 : Ell2Nat := lp.single 2 (0 : ℕ) (1 : ℂ)

/-- Underlying sequence map of the unilateral shift: `(S f) 0 = 0`, `(S f) (n + 1) = f n`. -/
def shiftFun (f : Ell2Nat) : Ell2Nat :=
  ⟨fun n => match n with | 0 => 0 | n + 1 => f n, by
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hiff : ∀ g : ℕ → ℂ, Memℓp g 2 ↔ Summable fun n : ℕ => ‖g n‖ ^ 2 := fun g => by
      rw [memℓp_gen_iff h2]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hf : Summable fun n : ℕ => ‖f n‖ ^ 2 := (hiff _).1 (lp.memℓp f)
    exact (hiff _).2 ((summable_nat_add_iff 1).1 (by simpa using hf))⟩

/-- The unilateral shift `S : ℓ²(ℕ) →L[ℂ] ℓ²(ℕ)` (multiplication by `z` on `H²(𝔻)`). -/
noncomputable def shiftOp : Ell2Nat →L[ℂ] Ell2Nat :=
  LinearMap.mkContinuous
    { toFun := shiftFun
      map_add' := fun f g => lp.ext <| funext fun n => by
        change shiftFun (f + g) n = shiftFun f n + shiftFun g n
        cases n <;> simp [shiftFun]
      map_smul' := fun c f => lp.ext <| funext fun n => by
        change shiftFun (c • f) n = c * shiftFun f n
        cases n <;> simp [shiftFun] }
    1 (fun f => by
      change ‖shiftFun f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hnorm_sq : ∀ g : Ell2Nat, ‖g‖ ^ 2 = ∑' n : ℕ, ‖g n‖ ^ 2 := fun g => by
        rw [lp.norm_eq_tsum_rpow h2]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have hnn : 0 ≤ ∑' n : ℕ, ‖g n‖ ^ 2 := tsum_nonneg fun n => sq_nonneg _
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
        norm_num
      have hsq : ‖shiftFun f‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [hnorm_sq, hnorm_sq]
        have hs : Summable fun n : ℕ => ‖shiftFun f n‖ ^ 2 := by
          have := (memℓp_gen_iff h2).1 (lp.memℓp (shiftFun f))
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this
        rw [hs.tsum_eq_zero_add]
        simp [shiftFun]
      nlinarith [norm_nonneg (shiftFun f), norm_nonneg f])

/-- Underlying sequence map of the backward shift: `(S† f) n = f (n + 1)`. -/
def backShiftFun (f : Ell2Nat) : Ell2Nat :=
  ⟨fun n => f (n + 1), by
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hiff : ∀ g : ℕ → ℂ, Memℓp g 2 ↔ Summable fun n : ℕ => ‖g n‖ ^ 2 := fun g => by
      rw [memℓp_gen_iff h2]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hf : Summable fun n : ℕ => ‖f n‖ ^ 2 := (hiff _).1 (lp.memℓp f)
    exact (hiff _).2 ((summable_nat_add_iff 1).2 hf)⟩

/-- The backward shift `S† : ℓ²(ℕ) →L[ℂ] ℓ²(ℕ)`. -/
noncomputable def backShiftOp : Ell2Nat →L[ℂ] Ell2Nat :=
  LinearMap.mkContinuous
    { toFun := backShiftFun
      map_add' := fun _ _ => lp.ext <| funext fun _ => rfl
      map_smul' := fun _ _ => lp.ext <| funext fun _ => rfl }
    1 (fun f => by
      change ‖backShiftFun f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hnorm_sq : ∀ g : Ell2Nat, ‖g‖ ^ 2 = ∑' n : ℕ, ‖g n‖ ^ 2 := fun g => by
        rw [lp.norm_eq_tsum_rpow h2]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have hnn : 0 ≤ ∑' n : ℕ, ‖g n‖ ^ 2 := tsum_nonneg fun n => sq_nonneg _
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
        norm_num
      have hsq : ‖backShiftFun f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [hnorm_sq, hnorm_sq]
        have hf : Summable fun n : ℕ => ‖f n‖ ^ 2 := by
          have := (memℓp_gen_iff h2).1 (lp.memℓp f)
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this
        rw [hf.tsum_eq_zero_add]
        exact le_add_of_nonneg_left (sq_nonneg _)
      nlinarith [norm_nonneg (backShiftFun f), norm_nonneg f])

/-- Integer shift powers for half-line Toeplitz operators: `S^k` for `k ≥ 0` and `(S†)^(-k)` for
`k < 0`. -/
noncomputable def shiftPow (k : ℤ) : Ell2Nat →L[ℂ] Ell2Nat :=
  if 0 ≤ k then shiftOp ^ k.toNat else backShiftOp ^ (-k).toNat

/-- The half-line banded Toeplitz operator `T(a) = ∑ₖ aₖ S^{(k)}` attached to a Laurent polynomial
symbol `a : ℤ →₀ ℂ`. Its matrix entry `(m, n)` is `a(m - n)`. -/
noncomputable def toeplitzOp (a : ℤ →₀ ℂ) : Ell2Nat →L[ℂ] Ell2Nat :=
  a.sum fun k c => c • shiftPow k

/-- Bandwidth bound: the Laurent symbol `a` is supported in `[-p, q]`, giving band span `p + q`. -/
def laurentBandBound (a : ℤ →₀ ℂ) (p q : ℕ) : Prop :=
  ∀ k ∈ a.support, -(p : ℤ) ≤ k ∧ k ≤ (q : ℤ)

/-- Embed an analytic polynomial `p : Polynomial ℂ` as a Laurent symbol supported on `ℕ ⊆ ℤ`. -/
noncomputable def laurentOfPoly (p : Polynomial ℂ) : ℤ →₀ ℂ :=
  p.sum fun n c => Finsupp.single (n : ℤ) c

/-- The analytic Toeplitz operator `a(S)` for a polynomial symbol `a : Polynomial ℂ`. -/
noncomputable def toeplitzPolyOp (p : Polynomial ℂ) : Ell2Nat →L[ℂ] Ell2Nat :=
  Polynomial.aeval shiftOp p

/-- Hardy space evaluation `f(z) = ∑' n, f n * z ^ n`. -/
noncomputable def evalH2 (f : Ell2Nat) (z : ℂ) : ℂ :=
  ∑' n : ℕ, f n * z ^ n

section HilbertGeneral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Böttcher–Grudsky transfer operator `C (A - λI)⁻¹ B`, using Mathlib's sign convention
`resolvent A λ = (λI - A)⁻¹ʳ = -(A - λI)⁻¹ʳ`. -/
noncomputable def transferOp (A B C : H →L[ℂ] H) (lam : ℂ) : H →L[ℂ] H :=
  C.comp ((-resolvent A lam).comp B)

/-- Open-ball structured spectral value set `U_<(ε) = ⋃_{‖Δ‖ < ε} σ(A + B Δ C)`. -/
def spectralValueSetOpen (A B C : H →L[ℂ] H) (ε : ℝ) : Set ℂ :=
  ⋃ (Δ : H →L[ℂ] H) (_ : ‖Δ‖ < ε), spectrum ℂ (A + B.comp (Δ.comp C))

/-- Closed-ball structured spectral value set `U_≤(ε) = ⋃_{‖Δ‖ ≤ ε} σ(A + B Δ C)`. -/
def spectralValueSetClosed (A B C : H →L[ℂ] H) (ε : ℝ) : Set ℂ :=
  ⋃ (Δ : H →L[ℂ] H) (_ : ‖Δ‖ ≤ ε), spectrum ℂ (A + B.comp (Δ.comp C))

/-- Böttcher–Grudsky Conjecture 2.3 property for a triple `(A, B, C)`: on every connected
component of the resolvent set `(σ(A))ᶜ`, if `λ ↦ ‖C (A - λI)⁻¹ B‖` is constant on some nonempty
open disk in that component, then `C (A - λI)⁻¹ B` vanishes identically on that component. -/
def SatisfiesBGConjecture23 (A B C : H →L[ℂ] H) : Prop :=
  ∀ (lam₀ : ℂ) (r : ℝ), 0 < r → Metric.ball lam₀ r ⊆ (spectrum ℂ A)ᶜ →
    (∃ M : ℝ, ∀ lam ∈ Metric.ball lam₀ r, ‖transferOp A B C lam‖ = M) →
    ∀ lam ∈ connectedComponentIn (spectrum ℂ A)ᶜ lam₀, transferOp A B C lam = 0

/-- Rank-one operator `f ↦ L(f) • u`. -/
noncomputable def rankOneOp (u : H) (L : H →L[ℂ] ℂ) : H →L[ℂ] H :=
  L.smulRight u

/-- Orthogonal projection onto the line `ℂ ∙ v` (`0` if `v = 0`). -/
noncomputable def projOnVec [CompleteSpace H] (v : H) : H →L[ℂ] H :=
  rankOneOp v ((‖v‖ ^ 2 : ℂ)⁻¹ • InnerProductSpace.toDual ℂ H v)

end HilbertGeneral

/-- Orthogonal projection onto `ℂ ∙ e₀` in `ℓ²(ℕ)`: `projE0 f = f 0 • e₀`. -/
noncomputable def projE0 : Ell2Nat →L[ℂ] Ell2Nat :=
  projOnVec e0

/-- The cubic analytic polynomial `a(z) = (z + 11/10)^3 + (z + 11/10)/16`. -/
noncomputable def cubicPoly : Polynomial ℂ :=
  (Polynomial.X + Polynomial.C (11 / 10 : ℂ)) ^ 3 +
    Polynomial.C (1 / 16 : ℂ) * (Polynomial.X + Polynomial.C (11 / 10 : ℂ))

/-- The spectrum `K = σ(a(S)) = a(closedBall 0 1)` of the cubic Toeplitz operator. -/
def cubicSpec : Set ℂ :=
  spectrum ℂ (toeplitzPolyOp cubicPoly)

/-- The vertical segment `γ(t) = -17/20 + i t` inside the open unit disk. -/
noncomputable def gammaSeg (t : ℝ) : ℂ :=
  (-17 / 20 : ℂ) + (t : ℂ) * Complex.I

/-- The velocity `g'(t) = a'(γ(t)) * i`. -/
noncomputable def loopCurveDeriv (t : ℝ) : ℂ :=
  cubicPoly.derivative.eval (gammaSeg t) * Complex.I

/-- Upper-envelope profile `y² = loopProfile(x)` of the loop `J` on `[-5/32, 1/32]`. -/
noncomputable def loopProfile (x : ℝ) : ℝ :=
  (4 / 3 * (1 / 32 - x)) * (1 / 4 - 4 / 3 * (1 / 32 - x)) ^ 2

/-- The bounded interior `D_J` of the loop `J`. -/
def loopInterior : Set ℂ :=
  {w : ℂ | -5 / 32 < w.re ∧ w.re < 1 / 32 ∧ w.im ^ 2 < loopProfile w.re}

/-- Underlying map of the output functional `L(f) = (2πi)⁻¹ ∫_{-1/2}^{1/2} f(γ(t)) g'(t) dt`. -/
noncomputable def cubicFunctionalFun (f : Ell2Nat) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evalH2 f (gammaSeg t) * loopCurveDeriv t

/-- The bounded complex-linear output functional `L : ℓ²(ℕ) →L[ℂ] ℂ`. -/
noncomputable def cubicFunctional : Ell2Nat →L[ℂ] ℂ :=
  let hcont_gamma : Continuous gammaSeg := by unfold gammaSeg; fun_prop
  let hcont_deriv : Continuous loopCurveDeriv := by
    unfold loopCurveDeriv
    exact (cubicPoly.derivative.continuous.comp hcont_gamma).mul continuous_const
  let hsq_gamma : ∀ {t : ℝ}, t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) → ‖gammaSeg t‖ ^ 2 ≤ 389 / 400 := by
    intro t ht
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (gammaSeg t).re = -17 / 20 := by simp [gammaSeg]
    have him : (gammaSeg t).im = t := by simp [gammaSeg]
    rw [hre, him]
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
    nlinarith
  let hlt_gamma : ∀ {t : ℝ}, t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) → ‖gammaSeg t‖ < 1 := fun {t} ht => by
    have hsq := hsq_gamma ht
    nlinarith [norm_nonneg (gammaSeg t)]
  let h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let hszego : ∀ (z : ℂ), ‖z‖ < 1 → Ell2Nat := fun z hz =>
    ⟨fun n => (star z) ^ n, by
      have hlt : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      have hsum : Summable fun n : ℕ => (‖z‖ ^ 2) ^ n :=
        summable_geometric_of_lt_one (sq_nonneg _) hlt
      have hiff : ∀ g : ℕ → ℂ, Memℓp g 2 ↔ Summable fun n : ℕ => ‖g n‖ ^ 2 := fun g => by
        rw [memℓp_gen_iff h2]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      exact (hiff _).2 <| hsum.congr fun n => by rw [norm_pow, norm_star, ← pow_mul, mul_comm, pow_mul]⟩
  let heval_inner : ∀ (f : Ell2Nat) {z : ℂ} (hz : ‖z‖ < 1),
      evalH2 f z = ⟪hszego z hz, f⟫_ℂ := fun f z hz => by
    rw [lp.inner_eq_tsum]
    unfold evalH2
    refine tsum_congr fun n => ?_
    simp [hszego, mul_comm]
  let hint_eval : ∀ (f : Ell2Nat),
      IntervalIntegrable (fun t : ℝ => evalH2 f (gammaSeg t) * loopCurveDeriv t)
        volume (-1 / 2) (1 / 2) := fun f => by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    refine ContinuousOn.mul ?_ hcont_deriv.continuousOn
    unfold evalH2
    refine continuousOn_tsum (u := fun n : ℕ => ‖f‖ * (99 / 100 : ℝ) ^ n) ?_ ?_ ?_
    · intro n
      exact continuousOn_const.mul ((hcont_gamma.pow n).continuousOn)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ‖f‖
    · intro n t ht
      rw [norm_mul, norm_pow]
      have hfn : ‖f n‖ ≤ ‖f‖ := lp.norm_apply_le_norm (by norm_num) f n
      have hgt : ‖gammaSeg t‖ ≤ 99 / 100 := by
        have hsq := hsq_gamma ht
        nlinarith [norm_nonneg (gammaSeg t)]
      exact mul_le_mul hfn (pow_le_pow_left₀ (norm_nonneg _) hgt n)
        (pow_nonneg (norm_nonneg _) _) (norm_nonneg f)
  LinearMap.mkContinuous
    { toFun := cubicFunctionalFun
      map_add' := fun f g => by
        unfold cubicFunctionalFun
        rw [← mul_add]
        congr 1
        have hcongr :
            ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evalH2 (f + g) (gammaSeg t) * loopCurveDeriv t =
              ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
                (evalH2 f (gammaSeg t) * loopCurveDeriv t +
                  evalH2 g (gammaSeg t) * loopCurveDeriv t) :=
          intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
            have hz := hlt_gamma ht
            rw [heval_inner _ hz, heval_inner _ hz, heval_inner _ hz, inner_add_right, add_mul]
        rw [hcongr]
        exact intervalIntegral.integral_add (hint_eval f) (hint_eval g)
      map_smul' := fun c f => by
        unfold cubicFunctionalFun
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [mul_left_comm]
        congr 1
        have hcongr :
            ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evalH2 (c • f) (gammaSeg t) * loopCurveDeriv t =
              ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
                c * (evalH2 f (gammaSeg t) * loopCurveDeriv t) :=
          intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
            have hz := hlt_gamma ht
            rw [heval_inner _ hz, heval_inner _ hz, inner_smul_right, mul_assoc]
        rw [hcongr]
        exact intervalIntegral.integral_const_mul c _ }
    10 (fun f => by
      change ‖cubicFunctionalFun f‖ ≤ 10 * ‖f‖
      unfold cubicFunctionalFun
      have h2c : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
        h2c, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hderiv_eq : ∀ t : ℝ,
          loopCurveDeriv t = ((-3 / 2 * t : ℝ) : ℂ) + ((1 / 4 - 3 * t ^ 2 : ℝ) : ℂ) * Complex.I := by
        intro t
        unfold loopCurveDeriv cubicPoly
        simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_mul,
          Polynomial.derivative_X, Polynomial.derivative_C, zero_mul, add_zero, zero_add, mul_one,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, Nat.cast_ofNat, gammaSeg]
        have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
        have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
        push_cast
        linear_combination ((3 / 2 : ℂ) * (t : ℂ)) * hI2 + (3 * (t : ℂ) ^ 2) * hI3
      have hint :
          ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evalH2 f (gammaSeg t) * loopCurveDeriv t‖ ≤
            (10 * ‖f‖) * |(1 / 2 : ℝ) - (-1 / 2)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
        rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
        have ht_icc : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2⟩
        have hlt : ‖gammaSeg t‖ < 1 := hlt_gamma ht_icc
        have hsq := hsq_gamma ht_icc
        have hsqrt_ge : (1 / 10 : ℝ) ≤ Real.sqrt (1 - ‖gammaSeg t‖ ^ 2) := by
          have h1 : (1 / 10 : ℝ) ^ 2 ≤ 1 - ‖gammaSeg t‖ ^ 2 := by linarith
          simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)] using Real.sqrt_le_sqrt h1
        have hnorm_szego : ‖hszego (gammaSeg t) hlt‖ = (Real.sqrt (1 - ‖gammaSeg t‖ ^ 2))⁻¹ := by
          have hpos : 0 < 1 - ‖gammaSeg t‖ ^ 2 := by nlinarith [norm_nonneg (gammaSeg t)]
          have hsqk : ‖hszego (gammaSeg t) hlt‖ ^ 2 = (1 - ‖gammaSeg t‖ ^ 2)⁻¹ := by
            rw [lp.norm_eq_tsum_rpow h2]
            simp only [ENNReal.toReal_ofNat, Real.rpow_two]
            have hnn : 0 ≤ ∑' n : ℕ, ‖hszego (gammaSeg t) hlt n‖ ^ 2 := tsum_nonneg fun n => sq_nonneg _
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
            norm_num
            have hcongr : (fun n : ℕ => ‖hszego (gammaSeg t) hlt n‖ ^ 2) =
                fun n : ℕ => (‖gammaSeg t‖ ^ 2) ^ n := by
              ext n
              change ‖(star (gammaSeg t)) ^ n‖ ^ 2 = (‖gammaSeg t‖ ^ 2) ^ n
              rw [norm_pow, norm_star, ← pow_mul, mul_comm, pow_mul]
            rw [hcongr, tsum_geometric_of_lt_one (sq_nonneg _) (by nlinarith [norm_nonneg (gammaSeg t)])]
          have hsq' : ‖hszego (gammaSeg t) hlt‖ ^ 2 = ((Real.sqrt (1 - ‖gammaSeg t‖ ^ 2))⁻¹) ^ 2 := by
            rw [hsqk, inv_pow, Real.sq_sqrt hpos.le]
          have hrhs : 0 ≤ (Real.sqrt (1 - ‖gammaSeg t‖ ^ 2))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
          nlinarith [norm_nonneg (hszego (gammaSeg t) hlt), hrhs]
        have hev : ‖evalH2 f (gammaSeg t)‖ ≤ 10 * ‖f‖ := by
          calc
            ‖evalH2 f (gammaSeg t)‖ ≤ ‖f‖ / Real.sqrt (1 - ‖gammaSeg t‖ ^ 2) := by
              rw [heval_inner f hlt, div_eq_inv_mul, ← hnorm_szego]
              exact norm_inner_le_norm (hszego (gammaSeg t) hlt) f
            _ ≤ ‖f‖ / (1 / 10) := div_le_div_of_nonneg_left (norm_nonneg f) (by norm_num) hsqrt_ge
            _ = 10 * ‖f‖ := by ring
        have hd : ‖loopCurveDeriv t‖ ≤ 1 := by
          have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht_icc.1, ht_icc.2]
          have hsqd : ‖loopCurveDeriv t‖ ^ 2 ≤ 1 := by
            rw [hderiv_eq, Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
              Complex.mul_im, zero_add]
            nlinarith
          nlinarith [norm_nonneg (loopCurveDeriv t)]
        rw [norm_mul]
        calc
          ‖evalH2 f (gammaSeg t)‖ * ‖loopCurveDeriv t‖ ≤ (10 * ‖f‖) * 1 :=
            mul_le_mul hev hd (norm_nonneg _) (by positivity)
          _ = 10 * ‖f‖ := mul_one _
      have hlen : |(1 / 2 : ℝ) - (-1 / 2)| = 1 := by norm_num
      rw [hlen, mul_one] at hint
      have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have hinv_le : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
      calc
        (2 * Real.pi)⁻¹ *
            ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evalH2 f (gammaSeg t) * loopCurveDeriv t‖
            ≤ (2 * Real.pi)⁻¹ * (10 * ‖f‖) := mul_le_mul_of_nonneg_left hint (by positivity)
        _ ≤ 1 * (10 * ‖f‖) := mul_le_mul_of_nonneg_right hinv_le (by positivity)
        _ = 10 * ‖f‖ := one_mul _)

/-- Input channel `B = P_{e₀}` (`f ↦ f 0 • e₀`). -/
noncomputable def cubicB : Ell2Nat →L[ℂ] Ell2Nat := projE0

/-- Output channel `C f = L(f) • e₀`. -/
noncomputable def cubicC : Ell2Nat →L[ℂ] Ell2Nat := rankOneOp e0 cubicFunctional

/-- The Riesz vector `v ∈ ℓ²(ℕ)` representing `cubicFunctional`: `⟪v, f⟫_ℂ = L(f)`. -/
noncomputable def cubicRieszVec : Ell2Nat :=
  (InnerProductSpace.toDual ℂ Ell2Nat).symm cubicFunctional

/-- Orthogonal projection output channel `C_proj = P_v`. -/
noncomputable def cubicCProj : Ell2Nat →L[ℂ] Ell2Nat := projOnVec cubicRieszVec

end TruthMines.Results.ToeplitzSpectralValueJumps
