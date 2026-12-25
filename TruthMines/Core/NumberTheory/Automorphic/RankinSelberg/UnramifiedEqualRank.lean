/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.CauchySchur
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaQuotientIntegral
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.LocalZetaKernel
public import TruthMines.Core.NumberTheory.Automorphic.BaseChange
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanShalika
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.SchwartzBruhat
public import TruthMines.Core.NumberTheory.Arith.Thesis.Psi
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unramified equal-rank local Rankin–Selberg integral

We evaluate the unramified equal-rank Rankin–Selberg integral over the genuine
left-unipotent quotient `N_{n+1}(F_v) \ GL_{n+1}(F_v)` with the arithmetic Haar
normalization `leftUnipotentQuotientMeasure (n + 1) v` and the integral row
test `basicVec (Fin (n + 1)) v`, for all ranks `n + 1 ≥ 1`, all finite places
`v`, all conductor-zero additive characters `ψ`, and all unramified Satake
tuples `α, β : Fin (n + 1) → ℂˣ` (including repeated eigenvalues) in the sharp
convergence chamber `∀ i j, ‖α i * β j * q_v^{-s}‖ < 1`.

Combining the arithmetic Iwasawa orbit sum
(`hasSum_integral_leftUnipotentQuotient_iwasawa_arithmetic`), the Haar-normalized
Casselman–Shalika formula (`casselmanShalika`), and the analytic Cauchy identity
(`cauchy_schur_hasSum`), we obtain the classical formula of Jacquet–Shalika
(1981, I, Prop. 2.3; Shintani 1976; JPSS 1981, §2.7) and connect it directly
to `SatakeParameter.tensor` and its inverse Euler polynomial.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Filter Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped ENNReal BigOperators Matrix

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

variable {K : Type*} [Field K] [NumberField K]

section ConductorZero

variable {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Nv" =>
  Intertwining.inversionUnipotent Fv (Fin.revPerm (n := n))

/-- The inverse of a conductor-zero generic character is again conductor-zero. -/
theorem isConductorZero_inv {ψ : Nv →* ℂˣ} (hψ : IsConductorZero v ψ) :
    IsConductorZero v ψ⁻¹ := by
  refine ⟨⟨?_, fun i j h => ?_⟩, fun u hu => ?_, fun i j h => ?_⟩
  · have hker : (ψ⁻¹).ker = ψ.ker := by
      ext u
      simp [MonoidHom.mem_ker]
    rw [hker]
    exact hψ.smoothGeneric.1
  · obtain ⟨x, hx⟩ := hψ.smoothGeneric.2 i j h
    exact ⟨x, fun h1 => hx (inv_eq_one.mp h1)⟩
  · change (ψ u)⁻¹ = 1
    rw [hψ.trivial_integral u hu, inv_one]
  · obtain ⟨x, hx1, hx2⟩ := hψ.simple_witness i j h
    exact ⟨x, hx1, fun h1 => hx2 (inv_eq_one.mp h1)⟩

/-- Whenever the dual ball at `v` is the ring of integers, the standard finite-place
generic character has conductor zero. -/
theorem isConductorZero_standardGeneric_of_dualBall
    (hv : Place.dualBall (Place.fin v) = Metric.closedBall 0 1) :
    IsConductorZero v (StandardCharacter.standardGenericCharacter (n := n) v) := by
  have heq : StandardCharacter.standardGenericCharacter (n := n) v =
      conductorScaledCharacter (n := n) v 1 := by
    ext u
    simp [StandardCharacter.standardGenericCharacter, conductorScaledCharacter]
  rw [heq]
  apply conductorScaledCharacter_isConductorZero v 1
  simpa using hv

/-- At cofinitely many finite places of any number field, the standard generic
character (matching the restriction of `globalGenericChar`) has conductor zero. -/
theorem eventually_isConductorZero_standardGeneric :
    ∀ᶠ v : FinPlace K in cofinite,
      IsConductorZero v (StandardCharacter.standardGenericCharacter (n := n) v) := by
  filter_upwards [Place.eventually_dualBall (K := K)] with v hv
  exact isConductorZero_standardGeneric_of_dualBall v hv

/-- Compatibility between `StandardCharacter.standardGenericCharacter` (used by
`casselmanShalika`) and `upperUnipotentWhittakerCharacter` (used by `equalRankZeta`
and `globalGenericChar`). -/
theorem standardGenericCharacter_eq_upperUnipotent_comp_inclusion (u : Nv) :
    StandardCharacter.standardGenericCharacter (n := n) v u =
      upperUnipotentWhittakerCharacter v n
        (Subgroup.inclusion
          (Exhaustion.longestInversion_eq_upperUnipotent (F := Fv) (n := n)).le u) := by
  apply Units.ext
  rw [upperUnipotentWhittakerCharacter_apply]
  change (Place.fin v).psi (StandardCharacter.simpleRootSum u) =
    (Place.fin v).psi (globalSimpleRootSum _)
  exact congrArg (Place.fin v).psi (globalSimpleRootSum_eq_simpleRootSum u).symm

end ConductorZero

section Helpers

variable {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL (n + 1) v
local notation "Kv" => finitePlaceIntegralSubgroup (n + 1) v
local notation "Nv" =>
  Intertwining.inversionUnipotent Fv (Fin.revPerm (n := n + 1))

private theorem lastMatrixRow_mul (g h : Gv) :
    lastMatrixRow (g * h) = lastMatrixRow g ᵥ* h.val := by
  funext j
  change (g.val * h.val) (Fin.last n) j = ∑ i, g.val (Fin.last n) i * h.val i j
  exact Matrix.mul_apply

private theorem lastMatrixRow_unipotent_mul (u : Gn.N (n + 1) Fv) (g : Gv) :
    lastMatrixRow (u.val * g) = lastMatrixRow g := by
  funext j
  change (u.val.val * g.val) (Fin.last n) j = g.val (Fin.last n) j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
  · have hdiag : u.val.val (Fin.last n) (Fin.last n) = 1 := by
      simpa using u.property (i := Fin.last n) (j := Fin.last n) (by simp [Pattern.full])
    rw [hdiag, one_mul]
  · intro i _ hi
    have hlt : i < Fin.last n := lt_of_le_of_ne (Fin.le_last i) hi
    have h0 : u.val.val (Fin.last n) i = 0 := by
      simpa [hlt.ne'] using u.property (i := Fin.last n) (j := i) (not_lt_of_gt hlt)
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem basicVec_lastMatrixRow_right_integral (g : Gv) (k : Kv) :
    basicVec (Fin (n + 1)) v (lastMatrixRow (g * k.val)) =
      basicVec (Fin (n + 1)) v (lastMatrixRow g) := by
  have hmem : ∀ (x : Fin (n + 1) → Fv) (h : Kv),
      x ∈ integerVec (Fin (n + 1)) K (Place.fin v) →
      x ᵥ* h.val.val ∈ integerVec (Fin (n + 1)) K (Place.fin v) := by
    intro x h hx
    unfold integerVec; rw [AddSubgroup.mem_pi]
    intro j _
    change (∑ i, x i * h.val.val i j) ∈ (Place.fin v).subring
    exact (Place.fin v).subring.sum_mem fun i _ =>
      (Place.fin v).subring.mul_mem ((AddSubgroup.mem_pi _).mp hx i (Set.mem_univ _))
        ((Place.mem_subring_fin v _).mpr (finitePlaceIntegralEntryNorm v h.property i j))
  have hiff : lastMatrixRow (g * k.val) ∈ integerVec (Fin (n + 1)) K (Place.fin v) ↔
      lastMatrixRow g ∈ integerVec (Fin (n + 1)) K (Place.fin v) := by
    rw [lastMatrixRow_mul]
    refine ⟨fun h => ?_, hmem _ k⟩
    have h' := hmem _ k⁻¹ h
    have hcancel : (lastMatrixRow g ᵥ* k.val.val) ᵥ* (k⁻¹ : Kv).val.val = lastMatrixRow g := by
      rw [Matrix.vecMul_vecMul]
      have hk : k.val.val * (k⁻¹ : Kv).val.val = 1 := by
        change (k.val * k.val⁻¹).val = 1
        rw [mul_inv_cancel]; rfl
      rw [hk, Matrix.vecMul_one]
    rwa [hcancel] at h'
  unfold basicVec
  by_cases h : lastMatrixRow g ∈ integerVec (Fin (n + 1)) K (Place.fin v)
  · simp [h, hiff.mpr h]
  · simp [h, hiff]

private theorem basicVec_lastMatrixRow_iwasawaDiagonal (m : Fin (n + 1) → ℤ) :
    basicVec (Fin (n + 1)) v (lastMatrixRow (iwasawaDiagonal v m)) =
      if 0 ≤ m (Fin.last n) then 1 else 0 := by
  have hrow : lastMatrixRow (iwasawaDiagonal v m) =
      fun j => if j = Fin.last n then (v.uniformizer ^ m (Fin.last n) : Fvˣ).val else 0 := by
    funext j
    change (Gn.diag (fun i => v.uniformizer ^ m i)).val (Fin.last n) j = _
    rw [Gn.val_diag, Matrix.diagonal_apply]
    by_cases hj : Fin.last n = j
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have hmem_iff : lastMatrixRow (iwasawaDiagonal v m) ∈ integerVec (Fin (n + 1)) K (Place.fin v) ↔
      0 ≤ m (Fin.last n) := by
    rw [hrow]; unfold integerVec; rw [AddSubgroup.mem_pi]
    constructor
    · intro h
      have hl := h (Fin.last n) (Set.mem_univ _)
      simp only [ite_true] at hl
      change (v.uniformizer ^ m (Fin.last n) : Fvˣ).val ∈ (Place.fin v).subring at hl
      rw [Place.mem_subring_fin v, Units.val_zpow_eq_zpow_val, norm_zpow, Exhaustion.uniformizer_norm v, inv_zpow,
        ← zpow_neg] at hl
      have hstep : 1 < v.step := v.one_lt_step
      by_contra hneg
      push Not at hneg
      have hpos : (0 : ℤ) < -m (Fin.last n) := by omega
      have hgt : 1 < v.step ^ (-m (Fin.last n)) := one_lt_zpow₀ hstep hpos
      exact (not_le_of_gt hgt) hl
    · intro h0 j _
      by_cases hj : j = Fin.last n
      · subst hj
        simp only [ite_true]
        change (v.uniformizer ^ m (Fin.last n) : Fvˣ).val ∈ (Place.fin v).subring
        rw [Place.mem_subring_fin v, Units.val_zpow_eq_zpow_val, norm_zpow, Exhaustion.uniformizer_norm v, inv_zpow,
          ← zpow_neg]
        exact zpow_le_one_of_nonpos₀ v.one_lt_step.le (by omega)
      · simp only [ite_eq_right hj]
        exact (Place.fin v).subring.zero_mem
  unfold basicVec
  by_cases h0 : 0 ≤ m (Fin.last n)
  · simp [h0, hmem_iff.mpr h0]
  · simp [h0, hmem_iff]

private theorem finitePlaceDetModule_iwasawaDiagonal_cpow (m : Fin (n + 1) → ℤ) (s : ℂ) :
    (finitePlaceDetModule v (iwasawaDiagonal v m) : ℂ) ^ s =
      (spectralUnit v s : ℂ) ^ (∑ i : Fin (n + 1), m i) := by
  have hdet : (iwasawaDiagonal v m).val.det =
      ((v.uniformizer ^ (∑ i : Fin (n + 1), m i) : Fvˣ) : Fv) := by
    change (Matrix.diagonal fun i => (v.uniformizer ^ m i : Fvˣ).val).det = _
    rw [Matrix.det_diagonal]
    have hprod : ∀ S : Finset (Fin (n + 1)),
        ∏ i ∈ S, (v.uniformizer ^ m i : Fvˣ) = v.uniformizer ^ (∑ i ∈ S, m i) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a T ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]
    simpa only [map_prod, Units.coeHom_apply] using congrArg (Units.coeHom Fv) (hprod Finset.univ)
  have hmod : finitePlaceDetModule v (iwasawaDiagonal v m) =
      (v.asIdeal.absNorm : ℝ) ^ (-(∑ i : Fin (n + 1), m i)) := by
    rw [finitePlaceDetModule, hdet, moduleCharacter_uniformizer_zpow]
  have hq_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  rw [hmod, spectralUnit_val]
  have hL' : (((v.asIdeal.absNorm : ℝ) ^ (-(∑ i : Fin (n + 1), m i)) : ℝ) : ℂ) ^ s =
      Complex.exp (((-(∑ i : Fin (n + 1), m i) : ℤ) : ℂ) * s *
        Complex.log (v.asIdeal.absNorm : ℂ)) := by
    have hq_ne : (v.asIdeal.absNorm : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (zpow_pos hq_pos _).ne')]
    congr 1
    have hlog : Complex.log (((v.asIdeal.absNorm : ℝ) ^ (-(∑ i : Fin (n + 1), m i)) : ℝ) : ℂ) =
        ((-(∑ i : Fin (n + 1), m i) : ℤ) : ℂ) * Complex.log (v.asIdeal.absNorm : ℂ) := by
      rw [← Complex.ofReal_log (zpow_pos hq_pos _).le, Real.log_zpow,
        Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_log hq_pos.le,
        Complex.ofReal_natCast]
    rw [hlog]; ring
  have hR' : ((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ (∑ i : Fin (n + 1), m i) =
      Complex.exp (((-(∑ i : Fin (n + 1), m i) : ℤ) : ℂ) * s *
        Complex.log (v.asIdeal.absNorm : ℂ)) := by
    have hq_ne : (v.asIdeal.absNorm : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    rw [Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_int_mul]
    congr 1
    push_cast; ring
  rw [hL', hR']

private theorem torusHalf_sq_mul_orbitWeight (m : Fin (n + 1) → ℤ) :
    (((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum m) : ℝ) : ℂ) *
      (torusHalf v m * torusHalf v m) = 1 := by
  have hq_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  have hhalf : torusHalf v m = (residueCardSqrt v : ℂ) ^ positiveRootOrderSum m := by
    unfold torusHalf
    have hb := borelHalfModulus_eq_zpow v (diagonalInBorel (torusUnits v m))
    have hord : (fun i => v.ord (upperBorelDiagonal (n + 1)
        (diagonalInBorel (torusUnits v m)) i)) = m := by
      funext i
      rw [upperBorelDiagonal_diagonalInBorel]
      simp [torusUnits, v.ord_zpow, v.ord_uniformizer]
    rw [hord] at hb
    simpa only [Units.val_zpow_eq_zpow_val] using congrArg Units.val hb
  have hsq : torusHalf v m * torusHalf v m =
      (v.asIdeal.absNorm : ℂ) ^ positiveRootOrderSum m := by
    rw [hhalf, ← sq, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      residueCardSqrt_sq]
  rw [hsq]
  have hcast : (((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum m) : ℝ) : ℂ) =
      (v.asIdeal.absNorm : ℂ) ^ (-positiveRootOrderSum m) := by
    push_cast; rfl
  rw [hcast, ← zpow_add₀ (by exact_mod_cast hq_pos.ne'), neg_add_cancel, zpow_zero]

private theorem castShape_antitone' (s : Fin (n + 1) → ℕ) :
    Antitone (castShape s) ↔ Antitone s :=
  ⟨fun h _ _ hij => Int.ofNat_le.mp (h hij), fun h _ _ hij => Int.ofNat_le.mpr (h hij)⟩

private theorem integralSchur_castShape (α : Fin (n + 1) → ℂˣ) (s : SchurPartition (n + 1)) :
    integralSchur α (castShape s.val) ((castShape_antitone' s.val).mpr s.property) =
      MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial s) := by
  have hm : Antitone (castShape s.val) := (castShape_antitone' s.val).mpr s.property
  let c : ℕ := (castShape s.val (Fin.last n)).toNat
  have hc_eq : centralShift (castShape s.val) = (c : ℤ) := by
    change castShape s.val (Fin.last n) = ((castShape s.val (Fin.last n)).toNat : ℤ)
    symm
    exact Int.toNat_of_nonneg (Int.natCast_nonneg _)
  have hs_eq : s.val = fun i => (shiftedPartition (castShape s.val) hm).val i + c := by
    funext i
    have h := congrFun (castShape_shiftedPartition_add (castShape s.val) hm) i
    change ((shiftedPartition (castShape s.val) hm).val i : ℤ) + centralShift (castShape s.val) =
      (s.val i : ℤ) at h
    rw [hc_eq] at h
    exact_mod_cast h.symm
  have hshift_eval (p : SchurPartition (n + 1)) (k : ℕ) :
      MvPolynomial.eval (fun i => (α i : ℂ))
        (schurPolynomial ⟨fun i => p.val i + k, fun i j hij => Nat.add_le_add_right (p.property hij) k⟩) =
      (∏ i : Fin (n + 1), (α i : ℂ)) ^ k *
        MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial p) := by
    have hshift_poly :
        polynomialAlternant (fun i => p.val i + k) =
          (∏ i : Fin (n + 1), MvPolynomial.X i) ^ k * polynomialAlternant p.val := by
      unfold polynomialAlternant
      have hM : (Matrix.of fun i j : Fin (n + 1) =>
            (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ^ (p.val j + k + descentExponents j)) =
          Matrix.diagonal (fun i : Fin (n + 1) => (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ^ k) *
            Matrix.of fun i j : Fin (n + 1) => (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ^ (p.val j + descentExponents j) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.diagonal_mul]
        rw [← pow_add]; congr 2; ring
      rw [hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow]
    let pk : SchurPartition (n + 1) :=
      ⟨fun i => p.val i + k, fun i j hij => Nat.add_le_add_right (p.property hij) k⟩
    have hbi : polynomialAlternant (0 : Fin (n + 1) → ℕ) * schurPolynomial pk =
        polynomialAlternant (0 : Fin (n + 1) → ℕ) *
          ((∏ i : Fin (n + 1), MvPolynomial.X i) ^ k * schurPolynomial p) := by
      rw [← schurPolynomial_bialternant pk, hshift_poly, schurPolynomial_bialternant p]
      ring
    have hΔ_ne : polynomialAlternant (0 : Fin (n + 1) → ℕ) ≠ 0 := by
      intro h0
      have hM : (Matrix.of fun i j : Fin (n + 1) =>
            (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ^
              ((0 : Fin (n + 1) → ℕ) j + descentExponents j)) =
          (Matrix.vandermonde (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)).submatrix
            id Fin.revPerm := by
        ext i j
        simp [Matrix.vandermonde, descentExponents, Fin.val_rev]
      rw [polynomialAlternant, hM, Matrix.det_permute'] at h0
      exact mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign (Fin.revPerm (n := n + 1))).ne_zero)
        (Matrix.det_vandermonde_ne_zero_iff.mpr MvPolynomial.X_injective) h0
    have hp_eq : schurPolynomial pk = (∏ i : Fin (n + 1), MvPolynomial.X i) ^ k * schurPolynomial p :=
      mul_left_cancel₀ hΔ_ne hbi
    rw [hp_eq, map_mul, map_pow, map_prod]
    simp [MvPolynomial.eval_X]
  have hs_sub : s = ⟨fun i => (shiftedPartition (castShape s.val) hm).val i + c,
      fun i j hij => Nat.add_le_add_right ((shiftedPartition (castShape s.val) hm).property hij) c⟩ :=
    Subtype.ext hs_eq
  unfold integralSchur
  conv_rhs => rw [hs_sub, hshift_eval (shiftedPartition (castShape s.val) hm) c]
  rw [hc_eq]
  congr 1
  unfold centralMonomial
  simp_rw [zpow_natCast]
  exact Finset.prod_pow _ _ _

end Helpers

section MainEvaluation

variable {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL (n + 1) v
local notation "Kv" => finitePlaceIntegralSubgroup (n + 1) v
local notation "Nv" =>
  Intertwining.inversionUnipotent Fv (Fin.revPerm (n := n + 1))

/-- The actual equal-rank unramified zeta kernel for any pair of
spherical Whittaker Hecke eigenfunctions, without a principal-series model. -/
def intrinsicEqualRankIntegrand
    (W V : Gv→ℂ) (s : ℂ) (q : LeftUnipotentQuotient (n + 1) v) : ℂ :=
  let g:=q.out⁻¹
  W g * V g * basicVec (Fin (n+1)) v (lastMatrixRow g) *
    (finitePlaceDetModule v g : ℂ)^s

/-- The unramified equal-rank Rankin–Selberg integrand on the genuine left-unipotent
quotient `N_{n+1}(F_v) \ GL_{n+1}(F_v)` with standard integral row test
`basicVec (Fin (n + 1)) v`. -/
def equalRankUnramifiedIntegrand
    (α β : Fin (n + 1) → ℂˣ) (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (s : ℂ) (q : LeftUnipotentQuotient (n + 1) v) : ℂ :=
  intrinsicEqualRankIntegrand v (sphericalWhittaker v α ψ hψ.smoothGeneric)
    (sphericalWhittaker v β ψ⁻¹ (isConductorZero_inv v hψ).smoothGeneric) s q

/-- Because the integrand is left `N_{n+1}(F_v)`-invariant, it evaluates at every
actual matrix `g` without dependence on the quotient representative. -/
theorem intrinsicEqualRankIntegrand_projection
    {ψ : Nv→*ℂˣ} {W V : Gv→ℂ}
    (hW : IsSphericalWhittaker v ψ W) (hV : IsSphericalWhittaker v ψ⁻¹ V)
    (s : ℂ) (g : Gv) :
    intrinsicEqualRankIntegrand v W V s (leftUnipotentProjection v g) =
      W g *
        V g *
        basicVec (Fin (n + 1)) v (lastMatrixRow g) *
        (finitePlaceDetModule v g : ℂ) ^ s := by
  have hcos : (leftUnipotentProjection v g).out⁻¹ ∈ Set.range (fun u : Gn.N (n + 1) Fv => u.val * g) := by
    have hq : leftUnipotentProjection v g =
        leftUnipotentProjection v (leftUnipotentProjection v g).out⁻¹ := by
      unfold leftUnipotentProjection
      rw [inverseCoset_out_inv]
    obtain ⟨u, hu⟩ := (inverseCoset_eq_iff (Gn.N (n + 1) Fv) g _).mp hq
    exact ⟨u, hu.symm⟩
  obtain ⟨u, hu⟩ := hcos
  let u' : Nv := Subgroup.inclusion
    (Exhaustion.longestInversion_eq_upperUnipotent (F := Fv) (n := n + 1)).ge u
  change W ((leftUnipotentProjection v g).out⁻¹) *
      V
        ((leftUnipotentProjection v g).out⁻¹) *
      basicVec (Fin (n + 1)) v (lastMatrixRow (leftUnipotentProjection v g).out⁻¹) *
      (finitePlaceDetModule v (leftUnipotentProjection v g).out⁻¹ : ℂ) ^ s = _
  rw [← hu]
  have hW₁ : W (u.val * g) =
      (ψ u' : ℂ) * W g :=
    hW.left u' g
  have hW₂ : V (u.val * g) =
      ((ψ u')⁻¹ : ℂ) * V g := by
    change V (u'.val * g) = _
    simpa [MonoidHom.inv_apply] using
      hV.left u' g
  have hrow : lastMatrixRow (u.val * g) = lastMatrixRow g := lastMatrixRow_unipotent_mul v u g
  have hdet_u : u.val.val.det = 1 := by
    have hup : u.val.val.BlockTriangular id := fun i j hij => by
      simpa [show i ≠ j from ne_of_gt hij] using
        u.property (i := i) (j := j) (not_lt_of_gt hij)
    rw [Matrix.det_of_isUpperTriangular hup]
    apply Finset.prod_eq_one
    intro i _
    simpa using u.property (i := i) (j := i) (by simp [Pattern.full])
  have hdet : finitePlaceDetModule v (u.val * g) = finitePlaceDetModule v g := by
    rw [finitePlaceDetModule_mul,
      show finitePlaceDetModule v u.val = 1 by
        rw [finitePlaceDetModule, hdet_u, map_one],
      one_mul]
  rw [hW₁, hW₂, hrow, hdet]
  have hψne : (ψ u' : ℂ) ≠ 0 := (ψ u').ne_zero
  calc ((ψ u' : ℂ) * W g) *
        ((ψ u' : ℂ)⁻¹ * V g) *
        basicVec (Fin (n + 1)) v (lastMatrixRow g) * (finitePlaceDetModule v g : ℂ) ^ s
      = ((ψ u' : ℂ) * (ψ u' : ℂ)⁻¹) *
          (W g *
            V g *
            basicVec (Fin (n + 1)) v (lastMatrixRow g) * (finitePlaceDetModule v g : ℂ) ^ s) := by
        ring
    _ = _ := by rw [mul_inv_cancel₀ hψne, one_mul]

/-- Because the integrand is left `N_{n+1}(F_v)`-invariant, it evaluates at every
actual matrix `g` without dependence on the quotient representative. -/
theorem equalRankUnramifiedIntegrand_projection
    (α β : Fin (n + 1) → ℂˣ) (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (s : ℂ) (g : Gv) :
    equalRankUnramifiedIntegrand v α β ψ hψ s (leftUnipotentProjection v g) =
      sphericalWhittaker v α ψ hψ.smoothGeneric g *
        sphericalWhittaker v β ψ⁻¹ (isConductorZero_inv v hψ).smoothGeneric g *
        basicVec (Fin (n + 1)) v (lastMatrixRow g) *
        (finitePlaceDetModule v g : ℂ) ^ s :=
  intrinsicEqualRankIntegrand_projection v (sphericalWhittaker_isSpherical v α ψ hψ.smoothGeneric)
    (sphericalWhittaker_isSpherical v β ψ⁻¹ (isConductorZero_inv v hψ).smoothGeneric) s g

/-- Right `GL_{n+1}(O_v)`-invariance of the unramified integrand. -/
theorem intrinsicEqualRankIntegrand_right_integral
    {ψ : Nv→*ℂˣ} {W V : Gv→ℂ}
    (hW : IsSphericalWhittaker v ψ W) (hV : IsSphericalWhittaker v ψ⁻¹ V)
    (s : ℂ) (g : Gv) (k : Kv) :
    intrinsicEqualRankIntegrand v W V s (leftUnipotentProjection v (g * k.val)) =
      intrinsicEqualRankIntegrand v W V s (leftUnipotentProjection v g) := by
  rw [intrinsicEqualRankIntegrand_projection v hW hV, intrinsicEqualRankIntegrand_projection v hW hV,
    hW.right k g,
    hV.right k g,
    basicVec_lastMatrixRow_right_integral v g k,
    finitePlaceDetModule_mul, finitePlaceDetModule_eq_one_of_integral v k.property, mul_one]

/-- Right `GL_{n+1}(O_v)`-invariance of the unramified integrand. -/
theorem equalRankUnramifiedIntegrand_right_integral
    (α β : Fin (n + 1) → ℂˣ) (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (s : ℂ) (g : Gv) (k : Kv) :
    equalRankUnramifiedIntegrand v α β ψ hψ s (leftUnipotentProjection v (g * k.val)) =
      equalRankUnramifiedIntegrand v α β ψ hψ s (leftUnipotentProjection v g) :=
  intrinsicEqualRankIntegrand_right_integral v (sphericalWhittaker_isSpherical v α ψ hψ.smoothGeneric)
    (sphericalWhittaker_isSpherical v β ψ⁻¹ (isConductorZero_inv v hψ).smoothGeneric) s g k

/-- Because the integrand is constant on every open Iwasawa orbit, it is measurable. -/
theorem measurable_intrinsicEqualRankIntegrand
    {ψ : Nv→*ℂˣ} {W V : Gv→ℂ}
    (hW : IsSphericalWhittaker v ψ W) (hV : IsSphericalWhittaker v ψ⁻¹ V) (s : ℂ) :
    Measurable (intrinsicEqualRankIntegrand v W V s) := by
  refine Continuous.measurable (continuous_iff_continuousAt.mpr fun q => ?_)
  obtain ⟨_, hcover⟩ := iwasawaQuotientOrbit_partition (n := n + 1) v
  have hmem : q ∈ ⋃ ell : Fin (n + 1) → ℤ, iwasawaQuotientOrbit v ell := hcover ▸ Set.mem_univ q
  obtain ⟨ell, hell⟩ := Set.mem_iUnion.mp hmem
  have hconst : ∀ y ∈ iwasawaQuotientOrbit v ell,
      intrinsicEqualRankIntegrand v W V s y =
        intrinsicEqualRankIntegrand v W V s (leftUnipotentProjection v (iwasawaDiagonal v ell)) := by
    intro y hy
    obtain ⟨k, rfl⟩ := (mem_iwasawaQuotientOrbit_iff v ell y).mp hy
    exact intrinsicEqualRankIntegrand_right_integral v hW hV s (iwasawaDiagonal v ell) k
  have hev : intrinsicEqualRankIntegrand v W V s =ᶠ[𝓝 q]
      fun _ => intrinsicEqualRankIntegrand v W V s
        (leftUnipotentProjection v (iwasawaDiagonal v ell)) :=
    Filter.eventually_of_mem ((isOpen_iwasawaQuotientOrbit (n := n + 1) v ell).mem_nhds hell) hconst
  exact continuousAt_const.congr hev.symm

/-- Because the integrand is constant on every open Iwasawa orbit, it is measurable. -/
theorem measurable_equalRankUnramifiedIntegrand
    (α β : Fin (n + 1) → ℂˣ) (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ) (s : ℂ) :
    Measurable (equalRankUnramifiedIntegrand v α β ψ hψ s) :=
  measurable_intrinsicEqualRankIntegrand v (sphericalWhittaker_isSpherical v α ψ hψ.smoothGeneric)
    (sphericalWhittaker_isSpherical v β ψ⁻¹ (isConductorZero_inv v hψ).smoothGeneric) s

private theorem intrinsic_weighted_iwasawa_term
    {ψ : Nv→*ℂˣ} {W V : Gv→ℂ}
    (hW : IsSphericalWhittaker v ψ W) (hV : IsSphericalWhittaker v ψ⁻¹ V)
    (hψ : IsConductorZero v ψ) (α β : Fin (n+1)→ℂˣ)
    (hWE : HasMinusculeEigenvalues v α W) (hVE : HasMinusculeEigenvalues v β V)
    (s : ℂ) (m : Fin (n + 1) → ℤ) :
    ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum m)) •
      intrinsicEqualRankIntegrand v W V s (leftUnipotentProjection v (iwasawaDiagonal v m)) =
      if hm : Antitone m ∧ 0 ≤ m (Fin.last n) then
        (W 1 * V 1) *
          (MvPolynomial.eval (fun i => (α i : ℂ))
              (schurPolynomial ⟨fun i => (m i).toNat,
                fun _ _ hij => Int.toNat_le_toNat (hm.1 hij)⟩) *
            MvPolynomial.eval (fun i => (β i : ℂ))
              (schurPolynomial ⟨fun i => (m i).toNat,
                fun _ _ hij => Int.toNat_le_toNat (hm.1 hij)⟩) *
            (spectralUnit v s : ℂ) ^ (∑ i : Fin (n + 1), (m i).toNat))
      else 0 := by
  rw [intrinsicEqualRankIntegrand_projection v hW hV,
    hW.casselmanShalika v hψ α hWE m,
    hV.casselmanShalika v (isConductorZero_inv v hψ) β hVE m,
    basicVec_lastMatrixRow_iwasawaDiagonal v m,
    finitePlaceDetModule_iwasawaDiagonal_cpow v m s]
  by_cases hm : Antitone m ∧ 0 ≤ m (Fin.last n)
  · rw [dite_eq_left hm, dite_eq_left hm.1, dite_eq_left hm.1, ite_eq_left hm.2, Complex.real_smul]
    let p : SchurPartition (n + 1) :=
      ⟨fun i => (m i).toNat, fun i j hij => Int.toNat_le_toNat (hm.1 hij)⟩
    have hm_eq : m = castShape p.val := by
      funext i
      change m i = ((m i).toNat : ℤ)
      symm
      exact Int.toNat_of_nonneg (hm.2.trans (hm.1 (Fin.le_last i)))
    have hsum_eq : (∑ i : Fin (n + 1), m i) = ((∑ i : Fin (n + 1), p.val i : ℕ) : ℤ) := by
      rw [hm_eq]; simp [castShape]
    rw [hsum_eq, zpow_natCast]
    have hS1 : integralSchur α m hm.1 =
        MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial p) := by
      have := integralSchur_castShape α p
      simpa only [hm_eq] using this
    have hS2 : integralSchur β m hm.1 =
        MvPolynomial.eval (fun i => (β i : ℂ)) (schurPolynomial p) := by
      have := integralSchur_castShape β p
      simpa only [hm_eq] using this
    rw [hS1, hS2]
    have hcancel := torusHalf_sq_mul_orbitWeight v m
    calc (((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum m) : ℝ) : ℂ) *
          ((torusHalf v m * W 1 *
              MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial p)) *
            (torusHalf v m * V 1 *
              MvPolynomial.eval (fun i => (β i : ℂ)) (schurPolynomial p)) * 1 *
            (spectralUnit v s : ℂ) ^ (∑ i : Fin (n + 1), p.val i))
        = ((((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum m) : ℝ) : ℂ) *
            (torusHalf v m * torusHalf v m)) *
          ((W 1 * V 1) *
            (MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial p) *
              MvPolynomial.eval (fun i => (β i : ℂ)) (schurPolynomial p) *
              (spectralUnit v s : ℂ) ^ (∑ i : Fin (n + 1), p.val i))) := by ring
      _ = _ := by rw [hcancel, one_mul]
  · rw [dite_eq_right hm]
    by_cases ha : Antitone m
    · have hl : ¬ 0 ≤ m (Fin.last n) := fun h => hm ⟨ha, h⟩
      rw [ite_eq_right hl]; simp
    · rw [dite_eq_right ha]; simp

/-- Absolute integrability of the unramified equal-rank Rankin–Selberg integral on
the sharp chamber `∀ i j, ‖α i * β j * q_v^{-s}‖ < 1`. -/
theorem intrinsicEqualRankZeta_integrable
    {ψ : Nv→*ℂˣ} {W V : Gv→ℂ}
    (hW : IsSphericalWhittaker v ψ W) (hV : IsSphericalWhittaker v ψ⁻¹ V)
    (hψ : IsConductorZero v ψ) (α β : Fin (n+1)→ℂˣ)
    (hWE : HasMinusculeEigenvalues v α W) (hVE : HasMinusculeEigenvalues v β V) (s : ℂ)
    (hs : ∀ i j : Fin (n + 1), ‖(α i : ℂ) * (β j : ℂ) * (spectralUnit v s : ℂ)‖ < 1) :
    Integrable (intrinsicEqualRankIntegrand v W V s)
      (leftUnipotentQuotientMeasure (n + 1) v) := by
  have hm := measurable_intrinsicEqualRankIntegrand v hW hV s
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  rw [lintegral_leftUnipotentQuotient_iwasawa_arithmetic v hm.enorm]
  have horbit (ell : Fin (n + 1) → ℤ) :
      ENNReal.ofReal ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell)) *
        ∫⁻ k in Kv, ‖intrinsicEqualRankIntegrand v W V s
            (leftUnipotentProjection v (iwasawaDiagonal v ell * k))‖ₑ
          ∂finitePlaceSphericalHaar (n + 1) v =
      ‖((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell)) •
        intrinsicEqualRankIntegrand v W V s
          (leftUnipotentProjection v (iwasawaDiagonal v ell))‖ₑ := by
    have hconst : ∀ k ∈ (Kv : Set Gv),
        ‖intrinsicEqualRankIntegrand v W V s
            (leftUnipotentProjection v (iwasawaDiagonal v ell * k))‖ₑ =
        ‖intrinsicEqualRankIntegrand v W V s
            (leftUnipotentProjection v (iwasawaDiagonal v ell))‖ₑ := fun k hk => by
      rw [intrinsicEqualRankIntegrand_right_integral v hW hV s _ ⟨k, hk⟩]
    rw [setLIntegral_congr_fun
      (finitePlaceIntegralSubgroup_isOpen (n + 1) v).measurableSet hconst,
      setLIntegral_const, finitePlaceSphericalHaar_unitMass, mul_one]
    have hpos : 0 ≤ (v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell) :=
      zpow_nonneg (Nat.cast_nonneg _) _
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hpos,
      norm_smul, Real.norm_of_nonneg hpos]
  simp_rw [horbit]
  let f (p : SchurPartition (n + 1)) : ℂ :=
    (W 1 * V 1) *
      (MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial p) *
        MvPolynomial.eval (fun i => (β i : ℂ)) (schurPolynomial p) *
        (spectralUnit v s : ℂ) ^ (∑ i : Fin (n + 1), p.val i))
  let dom : Set (Fin (n + 1) → ℤ) := {m | Antitone m ∧ 0 ≤ m (Fin.last n)}
  have htsum_sub :
      (∑' m : Fin (n + 1) → ℤ,
        ‖((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum m)) •
          intrinsicEqualRankIntegrand v W V s
            (leftUnipotentProjection v (iwasawaDiagonal v m))‖ₑ) =
      ∑' p : SchurPartition (n + 1), ‖f p‖ₑ := by
    have hsupp : Function.support (fun m : Fin (n + 1) → ℤ =>
        ‖((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum m)) •
          intrinsicEqualRankIntegrand v W V s
            (leftUnipotentProjection v (iwasawaDiagonal v m))‖ₑ) ⊆ dom := by
      intro m hm'
      by_contra hnot
      apply hm'
      have hw := intrinsic_weighted_iwasawa_term v hW hV hψ α β hWE hVE s m
      rw [dite_eq_right (show ¬ (Antitone m ∧ 0 ≤ m (Fin.last n)) from hnot)] at hw
      change ‖((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum m)) •
        intrinsicEqualRankIntegrand v W V s (leftUnipotentProjection v (iwasawaDiagonal v m))‖ₑ = 0
      rw [hw, enorm_zero]
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    let e : SchurPartition (n + 1) ≃ dom :=
      { toFun := fun p => ⟨castShape p.val,
          ⟨(castShape_antitone' p.val).mpr p.property, Int.natCast_nonneg _⟩⟩
        invFun := fun m => ⟨fun i => (m.val i).toNat,
          fun i j hij => Int.toNat_le_toNat (m.property.1 hij)⟩
        left_inv := fun p => Subtype.ext (funext fun i => Int.toNat_natCast (p.val i))
        right_inv := fun m => Subtype.ext (funext fun i =>
          Int.toNat_of_nonneg (m.property.2.trans (m.property.1 (Fin.le_last i)))) }
    rw [← e.tsum_eq]
    apply tsum_congr
    intro p
    have hw := intrinsic_weighted_iwasawa_term v hW hV hψ α β hWE hVE s (e p).val
    rw [dite_eq_left (show Antitone (e p).val ∧ 0 ≤ (e p).val (Fin.last n) from (e p).property)] at hw
    rw [hw]
    have hp_eq : (⟨fun i => ((e p).val i).toNat,
        fun i j hij => Int.toNat_le_toNat ((e p).property.1 hij)⟩ : SchurPartition (n + 1)) = p :=
      e.left_inv p
    have hsum_nat : (∑ i : Fin (n + 1), ((e p).val i).toNat) = ∑ i : Fin (n + 1), p.val i :=
      Finset.sum_congr rfl fun i _ => Int.toNat_natCast (p.val i)
    simp [f, hp_eq, hsum_nat]
  rw [htsum_sub]
  have hsum : Summable (fun p : SchurPartition (n + 1) => ‖f p‖) := by
    have h := (cauchy_schur_summable_norm (fun i => (α i : ℂ)) (fun i => (β i : ℂ))
      (spectralUnit v s : ℂ) hs).mul_left ‖W 1 * V 1‖
    simpa only [f, norm_mul] using h
  have heq : (∑' p : SchurPartition (n + 1), ‖f p‖ₑ) =
      ENNReal.ofReal (∑' p : SchurPartition (n + 1), ‖f p‖) := by
    simp_rw [← ofReal_norm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum).symm
  rw [heq]
  exact ENNReal.ofReal_lt_top

/-- Absolute integrability of the unramified equal-rank Rankin–Selberg integral on
the sharp chamber `∀ i j, ‖α i * β j * q_v^{-s}‖ < 1`. -/
theorem equalRankZeta_unramified_integrable
    (α β : Fin (n + 1) → ℂˣ) (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ) (s : ℂ)
    (hs : ∀ i j : Fin (n + 1), ‖(α i : ℂ) * (β j : ℂ) * (spectralUnit v s : ℂ)‖ < 1) :
    Integrable (equalRankUnramifiedIntegrand v α β ψ hψ s)
      (leftUnipotentQuotientMeasure (n + 1) v) :=
  intrinsicEqualRankZeta_integrable v (sphericalWhittaker_isSpherical v α ψ hψ.smoothGeneric)
    (sphericalWhittaker_isSpherical v β ψ⁻¹ (isConductorZero_inv v hψ).smoothGeneric) hψ α β (sphericalWhittaker_hasMinusculeEigenvalues v α ψ hψ.smoothGeneric)
    (sphericalWhittaker_hasMinusculeEigenvalues v β ψ⁻¹ (isConductorZero_inv v hψ).smoothGeneric) s hs

/-- **Unramified equal-rank Rankin–Selberg evaluation** (Jacquet–Shalika 1981, I, Prop. 2.3;
Shintani 1976; JPSS 1981, §2.7). Holds for every rank `n + 1 ≥ 1`, every finite place `v`,
every conductor-zero character `ψ`, and all Satake tuples `α, β : Fin (n + 1) → ℂˣ`
(including repeated eigenvalues) in the sharp open chamber `∀ i j, ‖α i * β j * q_v^{-s}‖ < 1`. -/
theorem intrinsicEqualRankZeta
    {ψ : Nv→*ℂˣ} {W V : Gv→ℂ}
    (hW : IsSphericalWhittaker v ψ W) (hV : IsSphericalWhittaker v ψ⁻¹ V)
    (hψ : IsConductorZero v ψ) (α β : Fin (n+1)→ℂˣ)
    (hWE : HasMinusculeEigenvalues v α W) (hVE : HasMinusculeEigenvalues v β V) (s : ℂ)
    (hs : ∀ i j : Fin (n + 1), ‖(α i : ℂ) * (β j : ℂ) * (spectralUnit v s : ℂ)‖ < 1) :
    ∫ q, intrinsicEqualRankIntegrand v W V s q
        ∂leftUnipotentQuotientMeasure (n + 1) v =
      W 1 * V 1 *
        ∏ i : Fin (n + 1), ∏ j : Fin (n + 1),
          (1 - (α i : ℂ) * (β j : ℂ) * (spectralUnit v s : ℂ))⁻¹ := by
  have hi := intrinsicEqualRankZeta_integrable v hW hV hψ α β hWE hVE s hs
  have hhas := hasSum_integral_leftUnipotentQuotient_iwasawa_arithmetic v
    (measurable_intrinsicEqualRankIntegrand v hW hV s) hi
  have horbit (ell : Fin (n + 1) → ℤ) :
      ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell)) •
        ∫ k in Kv, intrinsicEqualRankIntegrand v W V s
            (leftUnipotentProjection v (iwasawaDiagonal v ell * k))
          ∂finitePlaceSphericalHaar (n + 1) v =
      ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell)) •
        intrinsicEqualRankIntegrand v W V s
          (leftUnipotentProjection v (iwasawaDiagonal v ell)) := by
    have hconst : ∀ k ∈ (Kv : Set Gv),
        intrinsicEqualRankIntegrand v W V s
            (leftUnipotentProjection v (iwasawaDiagonal v ell * k)) =
        intrinsicEqualRankIntegrand v W V s
            (leftUnipotentProjection v (iwasawaDiagonal v ell)) := fun k hk =>
      intrinsicEqualRankIntegrand_right_integral v hW hV s _ ⟨k, hk⟩
    rw [setIntegral_congr_fun
      (finitePlaceIntegralSubgroup_isOpen (n + 1) v).measurableSet hconst,
      setIntegral_const, Measure.real_def, finitePlaceSphericalHaar_unitMass,
      ENNReal.toReal_one, one_smul]
  rw [← hhas.tsum_eq]
  simp_rw [horbit]
  let f (p : SchurPartition (n + 1)) : ℂ :=
    (W 1 * V 1) *
      (MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial p) *
        MvPolynomial.eval (fun i => (β i : ℂ)) (schurPolynomial p) *
        (spectralUnit v s : ℂ) ^ (∑ i : Fin (n + 1), p.val i))
  let dom : Set (Fin (n + 1) → ℤ) := {m | Antitone m ∧ 0 ≤ m (Fin.last n)}
  have hsupp : Function.support (fun m : Fin (n + 1) → ℤ =>
      ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum m)) •
        intrinsicEqualRankIntegrand v W V s
          (leftUnipotentProjection v (iwasawaDiagonal v m))) ⊆ dom := by
    intro m hm'
    by_contra hnot
    apply hm'
    have hw := intrinsic_weighted_iwasawa_term v hW hV hψ α β hWE hVE s m
    rw [dite_eq_right (show ¬ (Antitone m ∧ 0 ≤ m (Fin.last n)) from hnot)] at hw
    exact hw
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  let e : SchurPartition (n + 1) ≃ dom :=
    { toFun := fun p => ⟨castShape p.val,
        ⟨(castShape_antitone' p.val).mpr p.property, Int.natCast_nonneg _⟩⟩
      invFun := fun m => ⟨fun i => (m.val i).toNat,
        fun i j hij => Int.toNat_le_toNat (m.property.1 hij)⟩
      left_inv := fun p => Subtype.ext (funext fun i => Int.toNat_natCast (p.val i))
      right_inv := fun m => Subtype.ext (funext fun i =>
        Int.toNat_of_nonneg (m.property.2.trans (m.property.1 (Fin.le_last i)))) }
  rw [← e.tsum_eq]
  have hterm : (fun p : SchurPartition (n + 1) =>
      ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum (e p).val)) •
        intrinsicEqualRankIntegrand v W V s
          (leftUnipotentProjection v (iwasawaDiagonal v (e p).val))) = f := by
    funext p
    have hw := intrinsic_weighted_iwasawa_term v hW hV hψ α β hWE hVE s (e p).val
    rw [dite_eq_left (show Antitone (e p).val ∧ 0 ≤ (e p).val (Fin.last n) from (e p).property)] at hw
    have hp_eq : (⟨fun i => ((e p).val i).toNat,
        fun i j hij => Int.toNat_le_toNat ((e p).property.1 hij)⟩ : SchurPartition (n + 1)) = p :=
      e.left_inv p
    have hsum_nat : (∑ i : Fin (n + 1), ((e p).val i).toNat) = ∑ i : Fin (n + 1), p.val i :=
      Finset.sum_congr rfl fun i _ => Int.toNat_natCast (p.val i)
    simpa [f, hp_eq, hsum_nat] using hw
  rw [hterm]
  exact ((cauchy_schur_hasSum (fun i => (α i : ℂ)) (fun i => (β i : ℂ))
    (spectralUnit v s : ℂ) hs).mul_left
    (W 1 * V 1)).tsum_eq

/-- **Unramified equal-rank Rankin–Selberg evaluation** (Jacquet–Shalika 1981, I, Prop. 2.3;
Shintani 1976; JPSS 1981, §2.7). Holds for every rank `n + 1 ≥ 1`, every finite place `v`,
every conductor-zero character `ψ`, and all Satake tuples `α, β : Fin (n + 1) → ℂˣ`
(including repeated eigenvalues) in the sharp open chamber `∀ i j, ‖α i * β j * q_v^{-s}‖ < 1`. -/
theorem equalRankZeta_unramified
    (α β : Fin (n + 1) → ℂˣ) (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ) (s : ℂ)
    (hs : ∀ i j : Fin (n + 1), ‖(α i : ℂ) * (β j : ℂ) * (spectralUnit v s : ℂ)‖ < 1) :
    ∫ q, equalRankUnramifiedIntegrand v α β ψ hψ s q
        ∂leftUnipotentQuotientMeasure (n + 1) v =
      casselmanShalikaEuler v α * casselmanShalikaEuler v β *
        ∏ i : Fin (n + 1), ∏ j : Fin (n + 1),
          (1 - (α i : ℂ) * (β j : ℂ) * (spectralUnit v s : ℂ))⁻¹ := by
  have h := intrinsicEqualRankZeta v (sphericalWhittaker_isSpherical v α ψ hψ.smoothGeneric)
    (sphericalWhittaker_isSpherical v β ψ⁻¹ (isConductorZero_inv v hψ).smoothGeneric) hψ α β (sphericalWhittaker_hasMinusculeEigenvalues v α ψ hψ.smoothGeneric)
    (sphericalWhittaker_hasMinusculeEigenvalues v β ψ⁻¹ (isConductorZero_inv v hψ).smoothGeneric) s hs
  rw [sphericalWhittaker_at_one v α ψ hψ,
    sphericalWhittaker_at_one v β ψ⁻¹ (isConductorZero_inv v hψ)] at h
  exact h

/-- Bridge identifying `equalRankUnramifiedIntegrand` for the standard generic
character directly with `RankinSelberg.equalRankZetaKernel` on the genuine
unramified principal-series representations, their Casselman–Shalika Whittaker
functionals, and their normalized spherical vectors. -/
theorem equalRankUnramifiedIntegrand_eq_equalRankZetaKernel
    (α β : Fin (n + 1) → ℂˣ)
    (hψ : IsConductorZero v (StandardCharacter.standardGenericCharacter v))
    (s : ℂ) (q : LeftUnipotentQuotient (n + 1) v) :
    equalRankUnramifiedIntegrand v α β (StandardCharacter.standardGenericCharacter v) hψ s q =
      equalRankZetaKernel v
        (unramifiedPrincipalSeries v α)
        (whittakerFunctional v α (StandardCharacter.standardGenericCharacter v) hψ.smoothGeneric)
        (unramifiedPrincipalSeries v β)
        (whittakerFunctional v β (StandardCharacter.standardGenericCharacter v)⁻¹
          (isConductorZero_inv v hψ).smoothGeneric)
        (normalizedSphericalVector v α).val
        (normalizedSphericalVector v β).val
        (basicVec (Fin (n + 1)) v) s q :=
  rfl

/-- Evaluation of the genuine local quotient zeta integral `RankinSelberg.equalRankZeta`
on unramified principal-series representations and normalized spherical vectors in
the sharp chamber `∀ i j, ‖α i * β j * q_v^{-s}‖ < 1`. -/
theorem equalRankZeta_unramified_eq_localZeta
    (α β : Fin (n + 1) → ℂˣ)
    (hψ : IsConductorZero v (StandardCharacter.standardGenericCharacter v))
    (s : ℂ)
    (hs : ∀ i j : Fin (n + 1), ‖(α i : ℂ) * (β j : ℂ) * (spectralUnit v s : ℂ)‖ < 1) :
    equalRankZeta v
      (unramifiedPrincipalSeries v α)
      (whittakerFunctional v α (StandardCharacter.standardGenericCharacter v) hψ.smoothGeneric)
      (unramifiedPrincipalSeries v β)
      (whittakerFunctional v β (StandardCharacter.standardGenericCharacter v)⁻¹
        (isConductorZero_inv v hψ).smoothGeneric)
      (leftUnipotentQuotientMeasure (n + 1) v)
      (normalizedSphericalVector v α).val
      (normalizedSphericalVector v β).val
      (basicVec (Fin (n + 1)) v) s =
    casselmanShalikaEuler v α * casselmanShalikaEuler v β *
      ∏ i : Fin (n + 1), ∏ j : Fin (n + 1),
        (1 - (α i : ℂ) * (β j : ℂ) * (spectralUnit v s : ℂ))⁻¹ := by
  unfold equalRankZeta
  have hcongr : (fun q => equalRankZetaKernel v
        (unramifiedPrincipalSeries v α)
        (whittakerFunctional v α (StandardCharacter.standardGenericCharacter v) hψ.smoothGeneric)
        (unramifiedPrincipalSeries v β)
        (whittakerFunctional v β (StandardCharacter.standardGenericCharacter v)⁻¹
          (isConductorZero_inv v hψ).smoothGeneric)
        (normalizedSphericalVector v α).val
        (normalizedSphericalVector v β).val
        (basicVec (Fin (n + 1)) v) s q) =
      equalRankUnramifiedIntegrand v α β (StandardCharacter.standardGenericCharacter v) hψ s :=
    funext fun q => (equalRankUnramifiedIntegrand_eq_equalRankZetaKernel v α β hψ s q).symm
  rw [hcongr]
  exact equalRankZeta_unramified v α β (StandardCharacter.standardGenericCharacter v) hψ s hs

/-- Under the Jacquet–Shalika generic unitary bound `q_v^{-1/2} < ‖α i‖ < q_v^{1/2}`,
the Casselman–Shalika normalization factor `W_{α, ψ}(1)` is nonzero. -/
theorem casselmanShalikaEuler_ne_zero_of_jsBound {m : ℕ} (α : Fin m → ℂˣ)
    (hα : ∀ i : Fin m,
      (v.asIdeal.absNorm : ℝ) ^ (-(1 / 2 : ℝ)) < ‖(α i : ℂ)‖ ∧
        ‖(α i : ℂ)‖ < (v.asIdeal.absNorm : ℝ) ^ (1 / 2 : ℝ)) :
    casselmanShalikaEuler v α ≠ 0 := by
  have hq_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  rw [casselmanShalikaEuler_eq_denominator, CasselmanAlgebra.denominator]
  apply Finset.prod_ne_zero_iff.mpr
  intro p _
  rw [CasselmanAlgebra.rootFactor]
  intro h0
  have h1 : (v.asIdeal.absNorm : ℂ)⁻¹ * ((α p.1 : ℂ) / (α p.2 : ℂ)) = 1 :=
    (sub_eq_zero.mp h0).symm
  have hnorm : ‖(v.asIdeal.absNorm : ℂ)⁻¹ * ((α p.1 : ℂ) / (α p.2 : ℂ))‖ < 1 := by
    rw [norm_mul, norm_div, norm_inv, Complex.norm_natCast, mul_div_assoc']
    have hhi : ‖(α p.1 : ℂ)‖ < (v.asIdeal.absNorm : ℝ) ^ (1 / 2 : ℝ) := (hα p.1).2
    have hlow : (v.asIdeal.absNorm : ℝ) ^ (-(1 / 2 : ℝ)) < ‖(α p.2 : ℂ)‖ := (hα p.2).1
    have hα2_pos : 0 < ‖(α p.2 : ℂ)‖ := lt_trans (Real.rpow_pos_of_pos hq_pos _) hlow
    have hpow : (v.asIdeal.absNorm : ℝ)⁻¹ * (v.asIdeal.absNorm : ℝ) ^ (1 / 2 : ℝ) =
        (v.asIdeal.absNorm : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hq_pos]
      norm_num
    rw [div_lt_one hα2_pos]
    calc (v.asIdeal.absNorm : ℝ)⁻¹ * ‖(α p.1 : ℂ)‖
        < (v.asIdeal.absNorm : ℝ)⁻¹ * (v.asIdeal.absNorm : ℝ) ^ (1 / 2 : ℝ) :=
          mul_lt_mul_of_pos_left hhi (inv_pos.mpr hq_pos)
      _ = (v.asIdeal.absNorm : ℝ) ^ (-(1 / 2 : ℝ)) := hpow
      _ < ‖(α p.2 : ℂ)‖ := hlow
  rw [h1, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- The normalized spherical Whittaker function `W°(g) = W(1)⁻¹ * W(g)`. -/
def normalizedSphericalWhittaker {m : ℕ} (α : Fin m → ℂˣ) (ψ : Intertwining.inversionUnipotent
      (Place.Completion (Place.fin v)) (Fin.revPerm (n := m)) →* ℂˣ)
    (hψ : IsConductorZero v ψ) (g : FinitePlaceGL m v) : ℂ :=
  (casselmanShalikaEuler v α)⁻¹ * sphericalWhittaker v α ψ hψ.smoothGeneric g

theorem normalizedSphericalWhittaker_one {m : ℕ} (α : Fin m → ℂˣ)
    (ψ : Intertwining.inversionUnipotent (Place.Completion (Place.fin v))
      (Fin.revPerm (n := m)) →* ℂˣ)
    (hψ : IsConductorZero v ψ) (hα : casselmanShalikaEuler v α ≠ 0) :
    normalizedSphericalWhittaker v α ψ hψ 1 = 1 := by
  rw [normalizedSphericalWhittaker, sphericalWhittaker_at_one v α ψ hψ, inv_mul_cancel₀ hα]

/-- Normalized unramified equal-rank Rankin–Selberg integral: when both
Casselman–Shalika factors are nonzero (e.g. under `casselmanShalikaEuler_ne_zero_of_jsBound`),
the integral of `W°_{α, ψ} · W°_{β, ψ⁻¹} · 1_{O_v^{n+1}} · |det|^s` equals the exact
local Rankin–Selberg Euler factor `∏ i j, (1 - α i * β j * q_v^{-s})⁻¹`. -/
theorem equalRankZeta_unramified_normalized
    (α β : Fin (n + 1) → ℂˣ) (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ) (s : ℂ)
    (hα : casselmanShalikaEuler v α ≠ 0) (hβ : casselmanShalikaEuler v β ≠ 0)
    (hs : ∀ i j : Fin (n + 1), ‖(α i : ℂ) * (β j : ℂ) * (spectralUnit v s : ℂ)‖ < 1) :
    ∫ q, normalizedSphericalWhittaker v α ψ hψ q.out⁻¹ *
        normalizedSphericalWhittaker v β ψ⁻¹ (isConductorZero_inv v hψ) q.out⁻¹ *
        basicVec (Fin (n + 1)) v (lastMatrixRow q.out⁻¹) *
        (finitePlaceDetModule v q.out⁻¹ : ℂ) ^ s
        ∂leftUnipotentQuotientMeasure (n + 1) v =
      ∏ i : Fin (n + 1), ∏ j : Fin (n + 1),
        (1 - (α i : ℂ) * (β j : ℂ) * (spectralUnit v s : ℂ))⁻¹ := by
  have heq : (fun q : LeftUnipotentQuotient (n + 1) v =>
      normalizedSphericalWhittaker v α ψ hψ q.out⁻¹ *
        normalizedSphericalWhittaker v β ψ⁻¹ (isConductorZero_inv v hψ) q.out⁻¹ *
        basicVec (Fin (n + 1)) v (lastMatrixRow q.out⁻¹) *
        (finitePlaceDetModule v q.out⁻¹ : ℂ) ^ s) =
      fun q => (casselmanShalikaEuler v α * casselmanShalikaEuler v β)⁻¹ *
        equalRankUnramifiedIntegrand v α β ψ hψ s q := by
    funext q
    simp only [normalizedSphericalWhittaker, equalRankUnramifiedIntegrand, intrinsicEqualRankIntegrand, mul_inv]
    ring
  rw [heq, integral_const_mul, equalRankZeta_unramified v α β ψ hψ s hs,
    inv_mul_cancel_left₀ (mul_ne_zero hα hβ)]

/-- Exact inverse Euler polynomial at a pair of enumerations of the
native unordered Satake parameters, with repeated eigenvalues retained. -/
theorem tensor_eulerPolynomial_eval_of_enumeration
    (a d : SatakeParameter (n+1)) (α β : Fin (n+1)→ℂˣ)
    (hα_eq : Multiset.ofList (List.ofFn α)=a.eigenvalues)
    (hβ_eq : Multiset.ofList (List.ofFn β)=d.eigenvalues) (z : ℂ) :
    (SatakeParameter.tensor a d).eulerPolynomial.eval z =
      ∏ i : Fin (n+1), ∏ j : Fin (n+1), (1-(α i : ℂ)*(β j : ℂ)*z) := by
  unfold SatakeParameter.eulerPolynomial SatakeParameter.tensor SatakeParameter.eigenvalues
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  change (((a.eigenvalues ×ˢ d.eigenvalues).map fun p => p.1 * p.2).map _).prod = _
  rw [← hα_eq, ← hβ_eq]
  have hofFn (γ : Fin (n + 1) → ℂˣ) :
      Multiset.ofList (List.ofFn γ) = (Finset.univ : Finset (Fin (n + 1))).val.map γ := by
    change Multiset.ofList (List.ofFn γ) = Multiset.map γ (Multiset.ofList (List.finRange (n + 1)))
    rw [List.ofFn_eq_map]; rfl
  have hmap_prod_ms : ∀ (m₁ m₂ : Multiset (Fin (n + 1))),
      (m₁.map α) ×ˢ (m₂.map β) = (m₁ ×ˢ m₂).map (fun ij => (α ij.1, β ij.2)) := by
    intro m₁ m₂
    induction m₁ using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.cons_product, Multiset.cons_product,
        Multiset.map_add, Multiset.map_map, Multiset.map_map, ih]; rfl
  have hprod_ms :
      ∀ (S T : Finset (Fin (n + 1))),
        (((S.val.map α) ×ˢ (T.val.map β)).map fun p : ℂˣ × ℂˣ =>
          Polynomial.eval z
            (1 - Polynomial.C ((p.1 * p.2 : ℂˣ) : ℂ) * Polynomial.X)).prod =
        ∏ i ∈ S, ∏ j ∈ T, (1 - (α i : ℂ) * (β j : ℂ) * z) := by
    intro S T
    rw [hmap_prod_ms S.val T.val]
    rw [Multiset.map_map]
    change ∏ ij ∈ S ×ˢ T, Polynomial.eval z
      (1 - Polynomial.C ((α ij.1 * β ij.2 : ℂˣ) : ℂ) * Polynomial.X) = _
    rw [Finset.prod_product]
    simp [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Units.val_mul]
  have h1 := hprod_ms Finset.univ Finset.univ
  rw [hofFn α, hofFn β]
  simpa [Multiset.map_map, Function.comp_def] using h1

/-- Arbitrary genuine spherical Whittaker eigenfunctions integrate to
their identity values times the reciprocal of the native tensor Euler
denominator. No nonvanishing of an induced Jacquet integral is needed. -/
theorem intrinsicEqualRankZeta_tensor
    {ψ : Nv→*ℂˣ} {W V : Gv→ℂ}
    (hW : IsSphericalWhittaker v ψ W) (hV : IsSphericalWhittaker v ψ⁻¹ V)
    (hψ : IsConductorZero v ψ) (α β : Fin (n+1)→ℂˣ)
    (hWE : HasMinusculeEigenvalues v α W) (hVE : HasMinusculeEigenvalues v β V)
    (a d : SatakeParameter (n+1))
    (hα_eq : Multiset.ofList (List.ofFn α)=a.eigenvalues)
    (hβ_eq : Multiset.ofList (List.ofFn β)=d.eigenvalues)
    (s : ℂ) (hs : ∀ i j : Fin (n+1), ‖(α i : ℂ)*(β j : ℂ)*(spectralUnit v s : ℂ)‖<1) :
    ∫ q,intrinsicEqualRankIntegrand v W V s q ∂leftUnipotentQuotientMeasure (n+1) v =
      W 1*V 1*((a.tensor d).eulerDen v s)⁻¹ := by
  rw [intrinsicEqualRankZeta v hW hV hψ α β hWE hVE s hs,
    SatakeParameter.eulerDen,←spectralUnit_val,tensor_eulerPolynomial_eval_of_enumeration a d α β hα_eq hβ_eq]
  simp only [Finset.prod_inv_distrib]


/-- The reciprocal of the normalized unramified Rankin–Selberg integral is literally
the local inverse Euler polynomial `(a.tensor d).eulerPolynomial` evaluated at `q_v^{-s}`. -/
theorem equalRankZeta_unramified_mul_eulerPolynomial
    (a d : SatakeParameter (n + 1)) (α β : Fin (n + 1) → ℂˣ)
    (hα_eq : Multiset.ofList (List.ofFn α) = a.eigenvalues)
    (hβ_eq : Multiset.ofList (List.ofFn β) = d.eigenvalues)
    (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ) (s : ℂ)
    (hα_ne : casselmanShalikaEuler v α ≠ 0) (hβ_ne : casselmanShalikaEuler v β ≠ 0)
    (hs : ∀ i j : Fin (n + 1), ‖(α i : ℂ) * (β j : ℂ) * (spectralUnit v s : ℂ)‖ < 1) :
    (∫ q, normalizedSphericalWhittaker v α ψ hψ q.out⁻¹ *
        normalizedSphericalWhittaker v β ψ⁻¹ (isConductorZero_inv v hψ) q.out⁻¹ *
        basicVec (Fin (n + 1)) v (lastMatrixRow q.out⁻¹) *
        (finitePlaceDetModule v q.out⁻¹ : ℂ) ^ s
        ∂leftUnipotentQuotientMeasure (n + 1) v) *
      (SatakeParameter.tensor a d).eulerPolynomial.eval (spectralUnit v s : ℂ) = 1 := by
  rw [equalRankZeta_unramified_normalized v α β ψ hψ s hα_ne hβ_ne hs]
  have heval := tensor_eulerPolynomial_eval_of_enumeration a d α β hα_eq hβ_eq (spectralUnit v s : ℂ)
  rw [heval, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  have hne : 1 - (α i : ℂ) * (β j : ℂ) * (spectralUnit v s : ℂ) ≠ 0 := by
    intro h0
    have := hs i j
    rw [(sub_eq_zero.mp h0).symm, norm_one] at this
    exact lt_irrefl 1 this
  exact inv_mul_cancel₀ hne

end MainEvaluation

section Witnesses

variable (v : FinPlace K)

private theorem trivial_jsBound (m : ℕ) :
    ∀ _ : Fin m,
      (v.asIdeal.absNorm : ℝ) ^ (-(1 / 2 : ℝ)) < ‖((1 : ℂˣ) : ℂ)‖ ∧
        ‖((1 : ℂˣ) : ℂ)‖ < (v.asIdeal.absNorm : ℝ) ^ (1 / 2 : ℝ) := by
  intro _
  have hq : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  simp only [Units.val_one, norm_one]
  exact ⟨Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num),
    Real.one_lt_rpow hq (by norm_num)⟩

/-- Non-vacuous rank-one witness at every finite place `v` of every number field:
the normalized spherical Whittaker integral at `α = β = 1`, `s = 2` equals `(1 - q_v^{-2})⁻¹`. -/
theorem equalRankZeta_unramified_witness_rankOne :
    ∃ ψ : Intertwining.inversionUnipotent (Place.Completion (Place.fin v))
        (Fin.revPerm (n := 1)) →* ℂˣ,
      ∃ hψ : IsConductorZero v ψ,
        casselmanShalikaEuler v (fun _ : Fin 1 => (1 : ℂˣ)) ≠ 0 ∧
        ∫ q, normalizedSphericalWhittaker v (fun _ : Fin 1 => (1 : ℂˣ)) ψ hψ q.out⁻¹ *
            normalizedSphericalWhittaker v (fun _ : Fin 1 => (1 : ℂˣ)) ψ⁻¹
              (isConductorZero_inv v hψ) q.out⁻¹ *
            basicVec (Fin 1) v (lastMatrixRow q.out⁻¹) *
            (finitePlaceDetModule v q.out⁻¹ : ℂ) ^ (2 : ℂ)
            ∂leftUnipotentQuotientMeasure 1 v =
          (1 - (v.asIdeal.absNorm : ℂ) ^ (-2 : ℂ))⁻¹ := by
  obtain ⟨ψ, hψ⟩ := exists_conductorZero_character (n := 1) v
  have hne : casselmanShalikaEuler v (fun _ : Fin 1 => (1 : ℂˣ)) ≠ 0 :=
    casselmanShalikaEuler_ne_zero_of_jsBound v _ (trivial_jsBound v 1)
  have hq : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hs : ∀ i j : Fin 1,
      ‖((1 : ℂˣ) : ℂ) * ((1 : ℂˣ) : ℂ) * (spectralUnit v (2 : ℂ) : ℂ)‖ < 1 := by
    intro _ _
    simp only [Units.val_one, one_mul, finitePlaceSpectralUnit_norm, Complex.re_ofNat]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num)
  refine ⟨ψ, hψ, hne, ?_⟩
  have hev := equalRankZeta_unramified_normalized (n := 0) v
    (fun _ => 1) (fun _ => 1) ψ hψ (2 : ℂ) hne hne hs
  simpa [spectralUnit_val] using hev

/-- Non-vacuous rank-two witness at every finite place `v` of every number field:
the normalized spherical Whittaker integral at `α = β = 1`, `s = 2` equals `(1 - q_v^{-2})^{-4}`. -/
theorem equalRankZeta_unramified_witness_rankTwo :
    ∃ ψ : Intertwining.inversionUnipotent (Place.Completion (Place.fin v))
        (Fin.revPerm (n := 2)) →* ℂˣ,
      ∃ hψ : IsConductorZero v ψ,
        casselmanShalikaEuler v (fun _ : Fin 2 => (1 : ℂˣ)) ≠ 0 ∧
        ∫ q, normalizedSphericalWhittaker v (fun _ : Fin 2 => (1 : ℂˣ)) ψ hψ q.out⁻¹ *
            normalizedSphericalWhittaker v (fun _ : Fin 2 => (1 : ℂˣ)) ψ⁻¹
              (isConductorZero_inv v hψ) q.out⁻¹ *
            basicVec (Fin 2) v (lastMatrixRow q.out⁻¹) *
            (finitePlaceDetModule v q.out⁻¹ : ℂ) ^ (2 : ℂ)
            ∂leftUnipotentQuotientMeasure 2 v =
          ((1 - (v.asIdeal.absNorm : ℂ) ^ (-2 : ℂ))⁻¹) ^ 4 := by
  obtain ⟨ψ, hψ⟩ := exists_conductorZero_character (n := 2) v
  have hne : casselmanShalikaEuler v (fun _ : Fin 2 => (1 : ℂˣ)) ≠ 0 :=
    casselmanShalikaEuler_ne_zero_of_jsBound v _ (trivial_jsBound v 2)
  have hq : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hs : ∀ i j : Fin 2,
      ‖((1 : ℂˣ) : ℂ) * ((1 : ℂˣ) : ℂ) * (spectralUnit v (2 : ℂ) : ℂ)‖ < 1 := by
    intro _ _
    simp only [Units.val_one, one_mul, finitePlaceSpectralUnit_norm, Complex.re_ofNat]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num)
  refine ⟨ψ, hψ, hne, ?_⟩
  have hev := equalRankZeta_unramified_normalized (n := 1) v
    (fun _ => 1) (fun _ => 1) ψ hψ (2 : ℂ) hne hne hs
  rw [hev]
  simp only [Units.val_one, one_mul, spectralUnit_val, Finset.prod_const, Finset.card_fin]
  ring

end Witnesses

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
