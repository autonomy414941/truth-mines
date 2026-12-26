module

public import TruthMines.Results.MarkmanWeilSecantHochschild.OrlovCoordinateBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourfold Classification: Secant Hochschild Stratification and Arbitrary-Rank Bundle Obstruction

Proves `Claim.markmanRealMultSecantHochschildClassification`:
1. Unconditional non-vacuity for every non-square `t ≥ 2` (`exists_polarized_real_mult_witness`).
2. Coordinate factorization `markmanSecantClass_coord` of Markman's `[K : ℚ] = 4` secant class
   `γ(v)` in any `R`-orthonormal RM-eigenbasis `B` as a `2 × 2` tensor in `P_+ ⊗ P_-`.
3. Basis independence `γ(v) = 0 ↔ v = 0` and arbitrary-rank positive-weight Appell–Humbert /
   semihomogeneous bundle exclusion from `markmanSecantSet`.
4. Universal degree-`1` Hochschild contraction injectivity (`rk₁ = 8` for all `v ≠ 0`) and exact
   four-stratum degree-`2` Hochschild polyvector stratification (`0 / 12 / 18 / 20`) with rational
   witnesses for all four strata.
-/

@[expose] public section

namespace TruthMines.Results.MarkmanWeilSecantHochschild

open Complex Set
open scoped BigOperators DirectSum ExteriorAlgebra
open TruthMines.Core.Geometry.Hodge
open TruthMines.QuarticCMHochschildRank

noncomputable section

/-! ### 1. Even-degree nilpotent binomial algebra and coordinate secant factorization -/

section SecantCoordFactorization

lemma normOmega_central {d : ℕ} (a : Fin d) (z : DolbeaultCohomology ℂ d) :
    normOmega d a * z = z * normOmega d a := by
  unfold normOmega normHolo normAnti
  rw [smul_mul_assoc, smul_mul_assoc, exterior_pair_central, mul_smul_comm]

lemma normOmega_comm {d : ℕ} (a b : Fin d) :
    normOmega d a * normOmega d b = normOmega d b * normOmega d a :=
  normOmega_central a (normOmega d b)

lemma normOmega_sq_zero {d : ℕ} (a : Fin d) :
    normOmega d a * normOmega d a = 0 := by
  unfold normOmega normHolo normAnti
  let u : DolbeaultCohomology ℂ d := ExteriorAlgebra.ι ℂ (Pi.single a (1 : ℂ), (0 : Fin d → ℂ))
  let v : DolbeaultCohomology ℂ d := ExteriorAlgebra.ι ℂ ((0 : Fin d → ℂ), Pi.single a (1 : ℂ))
  change ((Complex.I / 2) • u * v) * ((Complex.I / 2) • u * v) = 0
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  have huv : (u * v) * (u * v) = 0 := by
    calc (u * v) * (u * v) = u * ((v * u) * v) := by simp [mul_assoc]
      _ = u * (-(u * v) * v) := by
        have hvu : v * u = -(u * v) := exterior_ι_anticomm
          ((0 : Fin d → ℂ), Pi.single a (1 : ℂ)) (Pi.single a (1 : ℂ), (0 : Fin d → ℂ))
        rw [hvu]
      _ = -((u * u) * (v * v)) := by simp [mul_assoc]
      _ = 0 := by simp [u, v]
  rw [huv, smul_zero]

lemma even_nilpotent_pow_two {A : Type*} [Ring A] [Algebra ℂ A]
    (a b : A) (hcomm : a * b = b * a) :
    (a + b) ^ 2 = a * a + (2 : ℂ) • (a * b) + b * b := by
  rw [sq, mul_add, add_mul, add_mul, ← hcomm, two_smul]
  abel

lemma c_smul_pow {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) (x : A) :
    ∀ n : ℕ, (c • x) ^ n = (c ^ n) • (x ^ n)
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ' (c • x) n, pow_succ' c n, pow_succ' x n,
        c_smul_pow c x n, smul_mul_assoc, mul_smul_comm, smul_smul]

lemma even_nilpotent_pow_three {A : Type*} [Ring A] [Algebra ℂ A]
    (a b : A) (hcomm : a * b = b * a)
    (ha3 : a * (a * a) = 0) (hb3 : b * (b * b) = 0) :
    (a + b) ^ 3 = (3 : ℂ) • ((a * a) * b + a * (b * b)) := by
  have ht2 : a * ((2 : ℂ) • (a * b)) = (2 : ℂ) • ((a * a) * b) := by
    rw [mul_smul_comm, mul_assoc]
  have ht4 : b * (a * a) = (a * a) * b := by
    rw [← mul_assoc, ← hcomm, mul_assoc, ← hcomm, ← mul_assoc]
  have ht5 : b * ((2 : ℂ) • (a * b)) = (2 : ℂ) • (a * (b * b)) := by
    rw [mul_smul_comm, ← mul_assoc, ← hcomm, mul_assoc]
  calc (a + b) ^ 3
      = (a + b) * (a * a + (2 : ℂ) • (a * b) + b * b) := by
          rw [pow_succ', even_nilpotent_pow_two a b hcomm]
    _ = (a * (a * a) + a * ((2 : ℂ) • (a * b)) + a * (b * b)) +
          (b * (a * a) + b * ((2 : ℂ) • (a * b)) + b * (b * b)) := by
          simp only [add_mul, mul_add]; abel
    _ = (3 : ℂ) • ((a * a) * b + a * (b * b)) := by
          rw [ha3, hb3, ht2, ht4, ht5]
          module

lemma even_nilpotent_pow_four {A : Type*} [Ring A] [Algebra ℂ A]
    (a b : A) (hcomm : a * b = b * a)
    (ha3 : a * (a * a) = 0) (hb3 : b * (b * b) = 0) :
    (a + b) ^ 4 = (6 : ℂ) • ((a * a) * (b * b)) := by
  have h1 : a * ((a * a) * b) = 0 := by rw [← mul_assoc, ha3, zero_mul]
  have h2 : a * (a * (b * b)) = (a * a) * (b * b) := (mul_assoc a a (b * b)).symm
  have h3 : b * ((a * a) * b) = (a * a) * (b * b) := by
    have hcomm_aa_b : b * (a * a) = (a * a) * b := by
      rw [← mul_assoc, ← hcomm, mul_assoc, ← hcomm, ← mul_assoc]
    rw [← mul_assoc b (a * a) b, hcomm_aa_b, mul_assoc]
  have h4 : b * (a * (b * b)) = 0 := by
    rw [← mul_assoc, ← hcomm, mul_assoc, hb3, mul_zero]
  calc (a + b) ^ 4
      = (a + b) * ((a + b) ^ 3) := pow_succ' (a + b) 3
    _ = (3 : ℂ) • ((a * ((a * a) * b) + a * (a * (b * b))) +
          (b * ((a * a) * b) + b * (a * (b * b)))) := by
          rw [even_nilpotent_pow_three a b hcomm ha3 hb3,
            mul_smul_comm, add_mul, mul_add, mul_add]
    _ = (6 : ℂ) • ((a * a) * (b * b)) := by
          rw [h1, h2, h3, h4]
          module

/-- Coordinate `P_+` and `P_-` generators on `DolbeaultCohomology ℂ 4`. -/
def secOmegaPlus : DolbeaultCohomology ℂ 4 := normOmega 4 0 + normOmega 4 1
def secOmegaMinus : DolbeaultCohomology ℂ 4 := normOmega 4 2 + normOmega 4 3
def secPiPlus : DolbeaultCohomology ℂ 4 := normOmega 4 0 * normOmega 4 1
def secPiMinus : DolbeaultCohomology ℂ 4 := normOmega 4 2 * normOmega 4 3

def secAPlus (q : ℚ) : DolbeaultCohomology ℂ 4 := 1 - (q : ℂ) • secPiPlus
def secAMinus (q : ℚ) : DolbeaultCohomology ℂ 4 := 1 - (q : ℂ) • secPiMinus

/-- Entries of Markman's `2 × 2` secant coefficient matrix `C(v)` on `P_+ ⊗ P_-`. -/
def secC00 (v : Fin 4 → ℝ) : ℂ := ((v 0 + v 2 : ℝ) : ℂ)
def secC10 (t : ℕ) (v : Fin 4 → ℝ) : ℂ := ((v 1 + Real.sqrt (t : ℝ) * v 3 : ℝ) : ℂ)
def secC01 (t : ℕ) (v : Fin 4 → ℝ) : ℂ := ((v 1 - Real.sqrt (t : ℝ) * v 3 : ℝ) : ℂ)
def secC11 (q : ℚ) (v : Fin 4 → ℝ) : ℂ := ((-(q : ℝ) * (v 0 - v 2) : ℝ) : ℂ)

/-- Coordinate representation of `markmanSecantClass L R t Φ q v` in `DolbeaultCohomology ℂ 4`. -/
def secantCoordClass (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) : DolbeaultCohomology ℂ 4 :=
  secC00 v • (secAPlus q * secAMinus q) +
  secC10 t v • (secOmegaPlus * secAMinus q) +
  secC01 t v • (secAPlus q * secOmegaMinus) +
  secC11 q v • (secOmegaPlus * secOmegaMinus)

lemma secOmegaPlus_sq : secOmegaPlus * secOmegaPlus = (2 : ℂ) • secPiPlus := by
  unfold secOmegaPlus secPiPlus
  rw [mul_add, add_mul, add_mul, normOmega_sq_zero, normOmega_sq_zero, zero_add, add_zero,
    normOmega_comm 1 0, two_smul]

lemma secOmegaMinus_sq : secOmegaMinus * secOmegaMinus = (2 : ℂ) • secPiMinus := by
  unfold secOmegaMinus secPiMinus
  rw [mul_add, add_mul, add_mul, normOmega_sq_zero, normOmega_sq_zero, zero_add, add_zero,
    normOmega_comm 3 2, two_smul]

lemma secOmegaPlus_mul_piPlus : secOmegaPlus * secPiPlus = 0 := by
  unfold secOmegaPlus secPiPlus
  rw [add_mul, ← mul_assoc, normOmega_sq_zero, zero_mul, zero_add,
    normOmega_comm 0 1, ← mul_assoc, normOmega_sq_zero, zero_mul]

lemma secOmegaMinus_mul_piMinus : secOmegaMinus * secPiMinus = 0 := by
  unfold secOmegaMinus secPiMinus
  rw [add_mul, ← mul_assoc, normOmega_sq_zero, zero_mul, zero_add,
    normOmega_comm 2 3, ← mul_assoc, normOmega_sq_zero, zero_mul]

lemma secOmegaPlus_cube : secOmegaPlus * (secOmegaPlus * secOmegaPlus) = 0 := by
  rw [secOmegaPlus_sq, mul_smul_comm, secOmegaPlus_mul_piPlus, smul_zero]

lemma secOmegaMinus_cube : secOmegaMinus * (secOmegaMinus * secOmegaMinus) = 0 := by
  rw [secOmegaMinus_sq, mul_smul_comm, secOmegaMinus_mul_piMinus, smul_zero]

lemma secOmegaPlus_comm_minus : secOmegaPlus * secOmegaMinus = secOmegaMinus * secOmegaPlus := by
  unfold secOmegaPlus secOmegaMinus
  simp only [add_mul, mul_add]
  rw [normOmega_central 0 (normOmega 4 2), normOmega_central 0 (normOmega 4 3),
    normOmega_central 1 (normOmega 4 2), normOmega_central 1 (normOmega 4 3)]
  abel

lemma secPiPlus_comm_omegaMinus : secPiPlus * secOmegaMinus = secOmegaMinus * secPiPlus := by
  unfold secPiPlus
  rw [mul_assoc, normOmega_central 1 secOmegaMinus, ← mul_assoc,
    normOmega_central 0 secOmegaMinus, mul_assoc]

lemma secantCoordClass_expanded (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    secantCoordClass t q v =
      secC00 v • (1 : DolbeaultCohomology ℂ 4) +
      secC10 t v • secOmegaPlus +
      secC01 t v • secOmegaMinus +
      (-(q : ℂ) * secC00 v) • secPiPlus +
      secC11 q v • (secOmegaPlus * secOmegaMinus) +
      (-(q : ℂ) * secC00 v) • secPiMinus +
      (-(q : ℂ) * secC01 t v) • (secPiPlus * secOmegaMinus) +
      (-(q : ℂ) * secC10 t v) • (secOmegaPlus * secPiMinus) +
      ((q : ℂ) ^ 2 * secC00 v) • (secPiPlus * secPiMinus) := by
  unfold secantCoordClass secAPlus secAMinus
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_smul]
  have h1 : (q : ℂ) * ((q : ℂ) * secC00 v) = (q : ℂ) ^ 2 * secC00 v := by ring
  have h2 : secC00 v * ((q : ℂ) * (q : ℂ)) = (q : ℂ) ^ 2 * secC00 v := by ring
  module

/-- Exact coordinate formula for `markmanSecantClass L R t Φ q v` in any `R`-orthonormal
RM-eigenbasis `B`. -/
theorem markmanSecantClass_coord {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (t : ℕ) (Φ : V →L[ℂ] V) (q : ℚ)
    (hRM : IsPolarizedRealMult L R t Φ)
    (B : Module.Basis (Fin 4) ℂ V)
    (hB : ∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0)
    (hEig : ∀ i : Fin 4,
      Φ (B i) = (if i.val < 2 then (Real.sqrt (t : ℝ) : ℂ) else -(Real.sqrt (t : ℝ) : ℂ)) • B i)
    (v : Fin 4 → ℝ) :
    markmanSecantClass L R t Φ q v =
      coordDolbeaultEquiv L B (secantCoordClass t q v) := by
  have ht2 : 2 ≤ t := hRM.1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) ht2)
  have htC_ne : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let s : ℝ := Real.sqrt (t : ℝ)
  have hs_sq : s ^ 2 = (t : ℝ) := Real.sq_sqrt (le_of_lt ht_pos)
  let sC : ℂ := (s : ℂ)
  have hsC_sq : sC ^ 2 = (t : ℂ) := by dsimp [sC]; exact_mod_cast hs_sq
  have hΘ : thetaDolbeault L R = coordDolbeaultEquiv L B (secOmegaPlus + secOmegaMinus) := by
    rw [thetaDolbeault_coord L R B hB, Fin.sum_univ_four]
    unfold secOmegaPlus secOmegaMinus
    congr 1; abel
  have hΞ : rmThetaDolbeault L R Φ =
      coordDolbeaultEquiv L B (sC • (secOmegaPlus + (-secOmegaMinus))) := by
    rw [rmThetaDolbeault_coord L R t Φ hRM B hB hEig]
    unfold secOmegaPlus secOmegaMinus
    congr 2; abel
  unfold markmanSecantClass secantAlpha secantBeta secantAlphaTilde secantSqrtTBetaTilde
  dsimp only
  rw [hΘ, hΞ, ← coordDolbeaultEquiv_one L B,
    ← coordDolbeaultEquiv_pow, ← coordDolbeaultEquiv_pow, ← coordDolbeaultEquiv_pow,
    ← coordDolbeaultEquiv_pow, ← coordDolbeaultEquiv_pow, ← coordDolbeaultEquiv_pow]
  simp only [← map_smul, ← map_sub, ← map_add]
  congr 1
  have hneg_comm : secOmegaPlus * (-secOmegaMinus) = (-secOmegaMinus) * secOmegaPlus := by
    rw [mul_neg, neg_mul, secOmegaPlus_comm_minus]
  have hneg_sq : (-secOmegaMinus) * (-secOmegaMinus) = (2 : ℂ) • secPiMinus := by
    rw [neg_mul_neg, secOmegaMinus_sq]
  have hneg_cube : (-secOmegaMinus) * ((-secOmegaMinus) * (-secOmegaMinus)) = 0 := by
    rw [neg_mul_neg, neg_mul, secOmegaMinus_cube, neg_zero]
  have hΘ2 : (secOmegaPlus + secOmegaMinus) ^ 2 =
      (2 : ℂ) • secPiPlus + (2 : ℂ) • (secOmegaPlus * secOmegaMinus) + (2 : ℂ) • secPiMinus := by
    rw [even_nilpotent_pow_two _ _ secOmegaPlus_comm_minus, secOmegaPlus_sq, secOmegaMinus_sq]
  have hΘ3 : (secOmegaPlus + secOmegaMinus) ^ 3 =
      (6 : ℂ) • (secPiPlus * secOmegaMinus) + (6 : ℂ) • (secOmegaPlus * secPiMinus) := by
    rw [even_nilpotent_pow_three _ _ secOmegaPlus_comm_minus secOmegaPlus_cube secOmegaMinus_cube,
      secOmegaPlus_sq, secOmegaMinus_sq, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul, smul_smul]
    norm_num
  have hΘ4 : (secOmegaPlus + secOmegaMinus) ^ 4 =
      (24 : ℂ) • (secPiPlus * secPiMinus) := by
    rw [even_nilpotent_pow_four _ _ secOmegaPlus_comm_minus secOmegaPlus_cube secOmegaMinus_cube,
      secOmegaPlus_sq, secOmegaMinus_sq, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    norm_num
  have hΞ2 : (sC • (secOmegaPlus + (-secOmegaMinus))) ^ 2 =
      ((2 : ℂ) * (t : ℂ)) • secPiPlus + (-(2 : ℂ) * (t : ℂ)) • (secOmegaPlus * secOmegaMinus) +
        ((2 : ℂ) * (t : ℂ)) • secPiMinus := by
    rw [c_smul_pow, hsC_sq, even_nilpotent_pow_two _ _ hneg_comm, secOmegaPlus_sq, hneg_sq,
      mul_neg, smul_neg]
    module
  have hΞ3 : (sC • (secOmegaPlus + (-secOmegaMinus))) ^ 3 =
      (-(6 : ℂ) * (t : ℂ) * sC) • (secPiPlus * secOmegaMinus) +
        ((6 : ℂ) * (t : ℂ) * sC) • (secOmegaPlus * secPiMinus) := by
    have hs3 : sC ^ 3 = (t : ℂ) * sC := by rw [pow_succ', mul_comm, hsC_sq]
    rw [c_smul_pow, hs3, even_nilpotent_pow_three _ _ hneg_comm secOmegaPlus_cube hneg_cube,
      secOmegaPlus_sq, hneg_sq, mul_neg, smul_mul_assoc, mul_smul_comm]
    simp only [smul_add, smul_neg, smul_smul]
    module
  have hΞ4 : (sC • (secOmegaPlus + (-secOmegaMinus))) ^ 4 =
      ((24 : ℂ) * ((t : ℂ) ^ 2)) • (secPiPlus * secPiMinus) := by
    have hs4 : sC ^ 4 = (t : ℂ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsC_sq]
    rw [c_smul_pow, hs4, even_nilpotent_pow_four _ _ hneg_comm secOmegaPlus_cube hneg_cube,
      secOmegaPlus_sq, hneg_sq, smul_mul_assoc, mul_smul_comm]
    module
  have hΞ2' : ((q : ℂ) / (2 * (t : ℂ))) •
      (((2 : ℂ) * (t : ℂ)) • secPiPlus + (-(2 : ℂ) * (t : ℂ)) • (secOmegaPlus * secOmegaMinus) +
        ((2 : ℂ) * (t : ℂ)) • secPiMinus) =
      (q : ℂ) • secPiPlus - (q : ℂ) • (secOmegaPlus * secOmegaMinus) + (q : ℂ) • secPiMinus := by
    have e1 : (q : ℂ) / (2 * (t : ℂ)) * ((2 : ℂ) * (t : ℂ)) = (q : ℂ) := by field_simp [htC_ne]
    have e2 : (q : ℂ) / (2 * (t : ℂ)) * (-(2 : ℂ) * (t : ℂ)) = -(q : ℂ) := by field_simp [htC_ne]
    simp only [smul_add, smul_smul, e1, e2]
    module
  have hΞ4' : ((q : ℂ) ^ 2 / (24 * (t : ℂ) ^ 2)) •
      (((24 : ℂ) * ((t : ℂ) ^ 2)) • (secPiPlus * secPiMinus)) =
      ((q : ℂ) ^ 2) • (secPiPlus * secPiMinus) := by
    have e3 : (q : ℂ) ^ 2 / (24 * (t : ℂ) ^ 2) * ((24 : ℂ) * ((t : ℂ) ^ 2)) = (q : ℂ) ^ 2 := by
      field_simp [htC_ne]
    rw [smul_smul, e3]
  have hΞ3' : ((q : ℂ) / (6 * (t : ℂ))) •
      ((-(6 : ℂ) * (t : ℂ) * sC) • (secPiPlus * secOmegaMinus) +
        ((6 : ℂ) * (t : ℂ) * sC) • (secOmegaPlus * secPiMinus)) =
      (-(q : ℂ) * sC) • (secPiPlus * secOmegaMinus) +
        ((q : ℂ) * sC) • (secOmegaPlus * secPiMinus) := by
    have e4 : (q : ℂ) / (6 * (t : ℂ)) * (-(6 : ℂ) * (t : ℂ) * sC) = -(q : ℂ) * sC := by
      field_simp [htC_ne]
    have e5 : (q : ℂ) / (6 * (t : ℂ)) * ((6 : ℂ) * (t : ℂ) * sC) = (q : ℂ) * sC := by
      field_simp [htC_ne]
    simp only [smul_add, smul_smul, e4, e5]
  rw [hΘ2, hΘ3, hΘ4, hΞ2, hΞ3, hΞ4, hΞ2', hΞ3', hΞ4', secantCoordClass_expanded]
  unfold secC00 secC10 secC01 secC11
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ratCast]
  dsimp only [sC, s]
  module

end SecantCoordFactorization

/-! ### 2. Concrete `BitMask 8` Grassmann evaluation, basis independence, and bundle exclusion -/

section ConcreteMask8AndBundleObstruction

/-- Concrete `8`-bit mask `Fin 8 → Bool` encoded by the low `8` bits of `n : ℕ`. -/
def mask8 (n : ℕ) : BitMask 8 := fun k => Nat.testBit n k.val

lemma mask8_ne (n₁ n₂ : ℕ)
    (h : ¬ ∀ k : Fin 8, (mask8 n₁) k = (mask8 n₂) k := by decide) :
    mask8 n₁ ≠ mask8 n₂ :=
  fun heq => h (fun k => congrFun heq k)

lemma grassBasis_mask8_self (n : ℕ) :
    (grassBasis ℂ (mask8 n)) (mask8 n) = 1 := by
  simp [grassBasis]

lemma grassBasis_mask8_of_ne (n₁ n₂ : ℕ)
    (h : ¬ ∀ k : Fin 8, (mask8 n₂) k = (mask8 n₁) k := by decide) :
    (grassBasis ℂ (mask8 n₁)) (mask8 n₂) = 0 := by
  have hne : mask8 n₂ ≠ mask8 n₁ := mask8_ne n₂ n₁ h
  simp [grassBasis, hne]

lemma grassCreate_mask8 (i : Fin 8) (n n' sgnExp : ℕ)
    (hfalse : (mask8 n) i = false := by decide)
    (hcnt : countBelow i (mask8 n) = sgnExp := by decide)
    (hupd : ∀ k : Fin 8, Function.update (mask8 n) i true k = (mask8 n') k := by decide) :
    grassCreate (K := ℂ) i (grassBasis ℂ (mask8 n)) =
      ((-1 : ℂ) ^ sgnExp) • grassBasis ℂ (mask8 n') := by
  rw [grassCreate_grassBasis, hfalse, hcnt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 2
  funext k; exact hupd k

lemma grassCreate_mask8_zero (i : Fin 8) (n : ℕ)
    (htrue : (mask8 n) i = true := by decide) :
    grassCreate (K := ℂ) i (grassBasis ℂ (mask8 n)) = 0 := by
  rw [grassCreate_grassBasis, htrue]
  simp

lemma grassAnnihilate_grassBasis {N : ℕ} (i : Fin N) (s : BitMask N) :
    grassAnnihilate (K := ℂ) i (grassBasis ℂ s) =
      if s i = true then
        ((-1 : ℂ) ^ countBelow i s) • grassBasis ℂ (Function.update s i false)
      else 0 := by
  funext m
  rw [grassAnnihilate_apply]
  cases hsi : s i <;> cases hmi : m i
  · have hne : Function.update m i true ≠ s := by
      intro h; have := congrFun h i; simp [hsi] at this
    simp [grassBasis, hne]
  · simp
  · have heq : (Function.update m i true = s) ↔ (m = Function.update s i false) := by
      constructor <;> intro h <;> funext k
      · by_cases hki : k = i
        · subst hki; simp [hmi]
        · have hk := congrFun h k
          simpa [Function.update_of_ne hki] using hk
      · by_cases hki : k = i
        · subst hki; simp [hsi]
        · have hk := congrFun h k
          simpa [Function.update_of_ne hki] using hk
    by_cases h2 : m = Function.update s i false
    · have h1 : Function.update m i true = s := heq.mpr h2
      rw [h1]
      simp [grassBasis, h2, countBelow_update_self]
    · have h1 : Function.update m i true ≠ s := fun h => h2 (heq.mp h)
      simp [grassBasis, h1, h2]
  · have hne : m ≠ Function.update s i false := by
      intro h; have := congrFun h i; simp [hmi] at this
    simp [grassBasis, hne]

lemma grassAnnihilate_mask8 (i : Fin 8) (n n' sgnExp : ℕ)
    (htrue : (mask8 n) i = true := by decide)
    (hcnt : countBelow i (mask8 n) = sgnExp := by decide)
    (hupd : ∀ k : Fin 8, Function.update (mask8 n) i false k = (mask8 n') k := by decide) :
    grassAnnihilate (K := ℂ) i (grassBasis ℂ (mask8 n)) =
      ((-1 : ℂ) ^ sgnExp) • grassBasis ℂ (mask8 n') := by
  rw [grassAnnihilate_grassBasis, htrue, hcnt]
  simp only [↓reduceIte]
  congr 2
  funext k; exact hupd k

lemma grassAnnihilate_mask8_zero (i : Fin 8) (n : ℕ)
    (hfalse : (mask8 n) i = false := by decide) :
    grassAnnihilate (K := ℂ) i (grassBasis ℂ (mask8 n)) = 0 := by
  rw [grassAnnihilate_grassBasis, hfalse]
  simp

lemma toGrassmann_normOmega4_mul (a : Fin 4) (y : DolbeaultCohomology ℂ 4) :
    toGrassmann ℂ 4 (normOmega 4 a * y) =
      (Complex.I / 2) •
        grassCreate (Fin.castAdd 4 a)
          (grassCreate (Fin.natAdd 4 a) (toGrassmann ℂ 4 y)) := by
  unfold normOmega normHolo normAnti
  have h1 : ((Pi.single a (1 : ℂ) : HolCotangent ℂ 4), (0 : AntiCotangent ℂ 4)) =
      cotangentStdVec (K := ℂ) 4 (Fin.castAdd 4 a) := by
    dsimp [cotangentStdVec]
    rw [dite_eq_left a.isLt]
  have h2 : ((0 : HolCotangent ℂ 4), (Pi.single a (1 : ℂ) : AntiCotangent ℂ 4)) =
      cotangentStdVec (K := ℂ) 4 (Fin.natAdd 4 a) := by
    dsimp [cotangentStdVec]
    split_ifs with hk
    · omega
    · have ha : (⟨4 + a.val - 4, by omega⟩ : Fin 4) = a := by ext; dsimp; omega
      rw [ha]
  rw [smul_mul_assoc, smul_mul_assoc, mul_assoc, LinearMap.map_smul, h1, h2,
    toGrassmann_mul, dolbeaultToGrassmannEnd_stdVec,
    toGrassmann_mul, dolbeaultToGrassmannEnd_stdVec]

lemma toGrassmann_one_eq_mask8 :
    toGrassmann ℂ 4 (1 : DolbeaultCohomology ℂ 4) = grassBasis ℂ (mask8 0) := by
  rw [toGrassmann_one]
  congr 1
  funext k; fin_cases k <;> decide

lemma toGrassmann_omega4_pair (a : Fin 4) (n n₁ n₂ s₁ s₂ : ℕ)
    (y : DolbeaultCohomology ℂ 4) (c : ℂ)
    (hy : toGrassmann ℂ 4 y = c • grassBasis ℂ (mask8 n))
    (hf1 : (mask8 n) (Fin.natAdd 4 a) = false := by decide)
    (hc1 : countBelow (Fin.natAdd 4 a) (mask8 n) = s₁ := by decide)
    (hu1 : ∀ k : Fin 8, Function.update (mask8 n) (Fin.natAdd 4 a) true k = (mask8 n₁) k :=
      by decide)
    (hf2 : (mask8 n₁) (Fin.castAdd 4 a) = false := by decide)
    (hc2 : countBelow (Fin.castAdd 4 a) (mask8 n₁) = s₂ := by decide)
    (hu2 : ∀ k : Fin 8, Function.update (mask8 n₁) (Fin.castAdd 4 a) true k = (mask8 n₂) k :=
      by decide) :
    toGrassmann ℂ 4 (normOmega 4 a * y) =
      ((Complex.I / 2) * (-1 : ℂ) ^ s₂ * (-1 : ℂ) ^ s₁ * c) • grassBasis ℂ (mask8 n₂) := by
  rw [toGrassmann_normOmega4_mul, hy, LinearMap.map_smul,
    grassCreate_mask8 (Fin.natAdd 4 a) n n₁ s₁ hf1 hc1 hu1]
  rw [LinearMap.map_smul]
  have hcm : grassCreate (Fin.castAdd 4 a) (((-1 : ℂ) ^ s₁) • grassBasis ℂ (mask8 n₁)) =
      ((-1 : ℂ) ^ s₁) • grassCreate (Fin.castAdd 4 a) (grassBasis ℂ (mask8 n₁)) :=
    map_smul (grassCreate (Fin.castAdd 4 a)) ((-1 : ℂ) ^ s₁) (grassBasis ℂ (mask8 n₁))
  rw [hcm, grassCreate_mask8 (Fin.castAdd 4 a) n₁ n₂ s₂ hf2 hc2 hu2]
  simp only [smul_smul]
  exact congrArg (· • grassBasis ℂ (mask8 n₂)) (by ring)

lemma toGrassmann_normOmega4_0 :
    toGrassmann ℂ 4 (normOmega 4 0) = (Complex.I / 2) • grassBasis ℂ (mask8 17) := by
  simpa [mul_one] using
    toGrassmann_omega4_pair 0 0 16 17 0 0 1 1 (by simpa using toGrassmann_one_eq_mask8)

lemma toGrassmann_normOmega4_1 :
    toGrassmann ℂ 4 (normOmega 4 1) = (Complex.I / 2) • grassBasis ℂ (mask8 34) := by
  simpa [mul_one] using
    toGrassmann_omega4_pair 1 0 32 34 0 0 1 1 (by simpa using toGrassmann_one_eq_mask8)

lemma toGrassmann_normOmega4_2 :
    toGrassmann ℂ 4 (normOmega 4 2) = (Complex.I / 2) • grassBasis ℂ (mask8 68) := by
  simpa [mul_one] using
    toGrassmann_omega4_pair 2 0 64 68 0 0 1 1 (by simpa using toGrassmann_one_eq_mask8)

lemma toGrassmann_normOmega4_3 :
    toGrassmann ℂ 4 (normOmega 4 3) = (Complex.I / 2) • grassBasis ℂ (mask8 136) := by
  simpa [mul_one] using
    toGrassmann_omega4_pair 3 0 128 136 0 0 1 1 (by simpa using toGrassmann_one_eq_mask8)

lemma toGrassmann_secPiPlus :
    toGrassmann ℂ 4 secPiPlus = ((1 : ℂ) / 4) • grassBasis ℂ (mask8 51) := by
  unfold secPiPlus
  rw [toGrassmann_omega4_pair 0 34 50 51 1 0 (normOmega 4 1) (Complex.I / 2)
    toGrassmann_normOmega4_1]
  congr 1; linear_combination -(1 / 4 : ℂ) * Complex.I_sq

lemma toGrassmann_secPiMinus :
    toGrassmann ℂ 4 secPiMinus = ((1 : ℂ) / 4) • grassBasis ℂ (mask8 204) := by
  unfold secPiMinus
  rw [toGrassmann_omega4_pair 2 136 200 204 1 0 (normOmega 4 3) (Complex.I / 2)
    toGrassmann_normOmega4_3]
  congr 1; linear_combination -(1 / 4 : ℂ) * Complex.I_sq

lemma toGrassmann_omega02 :
    toGrassmann ℂ 4 (normOmega 4 0 * normOmega 4 2) = ((1 : ℂ) / 4) • grassBasis ℂ (mask8 85) := by
  rw [toGrassmann_omega4_pair 0 68 84 85 1 0 (normOmega 4 2) (Complex.I / 2)
    toGrassmann_normOmega4_2]
  congr 1; linear_combination -(1 / 4 : ℂ) * Complex.I_sq

lemma toGrassmann_omega03 :
    toGrassmann ℂ 4 (normOmega 4 0 * normOmega 4 3) =
      ((1 : ℂ) / 4) • grassBasis ℂ (mask8 153) := by
  rw [toGrassmann_omega4_pair 0 136 152 153 1 0 (normOmega 4 3) (Complex.I / 2)
    toGrassmann_normOmega4_3]
  congr 1; linear_combination -(1 / 4 : ℂ) * Complex.I_sq

lemma toGrassmann_omega12 :
    toGrassmann ℂ 4 (normOmega 4 1 * normOmega 4 2) =
      ((1 : ℂ) / 4) • grassBasis ℂ (mask8 102) := by
  rw [toGrassmann_omega4_pair 1 68 100 102 1 0 (normOmega 4 2) (Complex.I / 2)
    toGrassmann_normOmega4_2]
  congr 1; linear_combination -(1 / 4 : ℂ) * Complex.I_sq

lemma toGrassmann_omega13 :
    toGrassmann ℂ 4 (normOmega 4 1 * normOmega 4 3) =
      ((1 : ℂ) / 4) • grassBasis ℂ (mask8 170) := by
  rw [toGrassmann_omega4_pair 1 136 168 170 1 0 (normOmega 4 3) (Complex.I / 2)
    toGrassmann_normOmega4_3]
  congr 1; linear_combination -(1 / 4 : ℂ) * Complex.I_sq

lemma toGrassmann_piPlus_omega2 :
    toGrassmann ℂ 4 (secPiPlus * normOmega 4 2) =
      (Complex.I / 8) • grassBasis ℂ (mask8 119) := by
  rw [secPiPlus_comm_omegaMinus |> fun _ => normOmega_central 2 secPiPlus |>.symm,
    toGrassmann_omega4_pair 2 51 115 119 4 2 secPiPlus (1 / 4) toGrassmann_secPiPlus]
  congr 1; ring

lemma toGrassmann_piPlus_omega3 :
    toGrassmann ℂ 4 (secPiPlus * normOmega 4 3) =
      (Complex.I / 8) • grassBasis ℂ (mask8 187) := by
  rw [(normOmega_central 3 secPiPlus).symm,
    toGrassmann_omega4_pair 3 51 179 187 4 2 secPiPlus (1 / 4) toGrassmann_secPiPlus]
  congr 1; ring

lemma toGrassmann_omega0_piMinus :
    toGrassmann ℂ 4 (normOmega 4 0 * secPiMinus) =
      (Complex.I / 8) • grassBasis ℂ (mask8 221) := by
  rw [toGrassmann_omega4_pair 0 204 220 221 2 0 secPiMinus (1 / 4) toGrassmann_secPiMinus]
  congr 1; ring

lemma toGrassmann_omega1_piMinus :
    toGrassmann ℂ 4 (normOmega 4 1 * secPiMinus) =
      (Complex.I / 8) • grassBasis ℂ (mask8 238) := by
  rw [toGrassmann_omega4_pair 1 204 236 238 2 0 secPiMinus (1 / 4) toGrassmann_secPiMinus]
  congr 1; ring

lemma toGrassmann_piPlus_piMinus :
    toGrassmann ℂ 4 (secPiPlus * secPiMinus) =
      ((1 : ℂ) / 16) • grassBasis ℂ (mask8 255) := by
  have h : secPiPlus * secPiMinus = normOmega 4 0 * (normOmega 4 1 * secPiMinus) :=
    mul_assoc _ _ _
  rw [h, toGrassmann_omega4_pair 0 238 254 255 3 0 (normOmega 4 1 * secPiMinus)
    (Complex.I / 8) toGrassmann_omega1_piMinus]
  congr 1; linear_combination -(1 / 16 : ℂ) * Complex.I_sq

/-- Explicit `16`-term Grassmann basis decomposition of `secantCoordClass t q v`. -/
theorem toGrassmann_secantCoordClass (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    toGrassmann ℂ 4 (secantCoordClass t q v) =
      secC00 v • grassBasis ℂ (mask8 0) +
      ((Complex.I / 2) * secC10 t v) • (grassBasis ℂ (mask8 17) + grassBasis ℂ (mask8 34)) +
      ((Complex.I / 2) * secC01 t v) • (grassBasis ℂ (mask8 68) + grassBasis ℂ (mask8 136)) +
      ((-(q : ℂ) / 4) * secC00 v) • (grassBasis ℂ (mask8 51) + grassBasis ℂ (mask8 204)) +
      (((1 : ℂ) / 4) * secC11 q v) •
        (grassBasis ℂ (mask8 85) + grassBasis ℂ (mask8 153) +
          grassBasis ℂ (mask8 102) + grassBasis ℂ (mask8 170)) +
      ((-(Complex.I * (q : ℂ)) / 8) * secC01 t v) •
        (grassBasis ℂ (mask8 119) + grassBasis ℂ (mask8 187)) +
      ((-(Complex.I * (q : ℂ)) / 8) * secC10 t v) •
        (grassBasis ℂ (mask8 221) + grassBasis ℂ (mask8 238)) +
      (((q : ℂ) ^ 2 / 16) * secC00 v) • grassBasis ℂ (mask8 255) := by
  rw [secantCoordClass_expanded]
  have hopm : secOmegaPlus * secOmegaMinus =
      normOmega 4 0 * normOmega 4 2 + normOmega 4 0 * normOmega 4 3 +
        normOmega 4 1 * normOmega 4 2 + normOmega 4 1 * normOmega 4 3 := by
    unfold secOmegaPlus secOmegaMinus
    simp only [add_mul, mul_add]
    abel
  have hppm : secPiPlus * secOmegaMinus =
      secPiPlus * normOmega 4 2 + secPiPlus * normOmega 4 3 := by
    unfold secOmegaMinus; exact mul_add _ _ _
  have hopp : secOmegaPlus * secPiMinus =
      normOmega 4 0 * secPiMinus + normOmega 4 1 * secPiMinus := by
    unfold secOmegaPlus; exact add_mul _ _ _
  rw [hopm, hppm, hopp]
  unfold secOmegaPlus secOmegaMinus
  simp only [map_add, map_smul, toGrassmann_one_eq_mask8,
    toGrassmann_normOmega4_0, toGrassmann_normOmega4_1,
    toGrassmann_normOmega4_2, toGrassmann_normOmega4_3,
    toGrassmann_secPiPlus, toGrassmann_secPiMinus,
    toGrassmann_omega02, toGrassmann_omega03, toGrassmann_omega12, toGrassmann_omega13,
    toGrassmann_piPlus_omega2, toGrassmann_piPlus_omega3,
    toGrassmann_omega0_piMinus, toGrassmann_omega1_piMinus,
    toGrassmann_piPlus_piMinus, smul_add, smul_smul]
  module

lemma secC_eq_zero_iff {t : ℕ} {q : ℚ} (ht : 2 ≤ t) (hq : 0 < q) (v : Fin 4 → ℝ) :
    (secC00 v = 0 ∧ secC10 t v = 0 ∧ secC01 t v = 0 ∧ secC11 q v = 0) ↔ v = 0 := by
  constructor
  · rintro ⟨h00, h10, h01, h11⟩
    have hs_pos : 0 < Real.sqrt (t : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) ht)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have r00 : v 0 + v 2 = 0 := Complex.ofReal_eq_zero.mp h00
    have r10 : v 1 + Real.sqrt (t : ℝ) * v 3 = 0 := Complex.ofReal_eq_zero.mp h10
    have r01 : v 1 - Real.sqrt (t : ℝ) * v 3 = 0 := Complex.ofReal_eq_zero.mp h01
    have r11 : -(q : ℝ) * (v 0 - v 2) = 0 := Complex.ofReal_eq_zero.mp h11
    have hdiff02 : v 0 - v 2 = 0 := by nlinarith
    have hv3_mul : Real.sqrt (t : ℝ) * v 3 = 0 := by linarith
    have hv3 : v 3 = 0 := (mul_eq_zero.mp hv3_mul).resolve_left (ne_of_gt hs_pos)
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    simp [secC00, secC10, secC01, secC11]

theorem secantCoordClass_eq_zero_iff {t : ℕ} {q : ℚ} (ht : 2 ≤ t) (hq : 0 < q) (v : Fin 4 → ℝ) :
    secantCoordClass t q v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    have hg : toGrassmann ℂ 4 (secantCoordClass t q v) = 0 := by rw [h0, map_zero]
    rw [toGrassmann_secantCoordClass] at hg
    have e0 := congrFun hg (mask8 0)
    have e17 := congrFun hg (mask8 17)
    have e68 := congrFun hg (mask8 68)
    have e85 := congrFun hg (mask8 85)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      grassBasis_mask8_self,
      grassBasis_mask8_of_ne 17 0, grassBasis_mask8_of_ne 34 0,
      grassBasis_mask8_of_ne 68 0, grassBasis_mask8_of_ne 136 0,
      grassBasis_mask8_of_ne 51 0, grassBasis_mask8_of_ne 204 0,
      grassBasis_mask8_of_ne 85 0, grassBasis_mask8_of_ne 153 0,
      grassBasis_mask8_of_ne 102 0, grassBasis_mask8_of_ne 170 0,
      grassBasis_mask8_of_ne 119 0, grassBasis_mask8_of_ne 187 0,
      grassBasis_mask8_of_ne 221 0, grassBasis_mask8_of_ne 238 0,
      grassBasis_mask8_of_ne 255 0,
      grassBasis_mask8_of_ne 0 17, grassBasis_mask8_of_ne 34 17,
      grassBasis_mask8_of_ne 68 17, grassBasis_mask8_of_ne 136 17,
      grassBasis_mask8_of_ne 51 17, grassBasis_mask8_of_ne 204 17,
      grassBasis_mask8_of_ne 85 17, grassBasis_mask8_of_ne 153 17,
      grassBasis_mask8_of_ne 102 17, grassBasis_mask8_of_ne 170 17,
      grassBasis_mask8_of_ne 119 17, grassBasis_mask8_of_ne 187 17,
      grassBasis_mask8_of_ne 221 17, grassBasis_mask8_of_ne 238 17,
      grassBasis_mask8_of_ne 255 17,
      grassBasis_mask8_of_ne 0 68, grassBasis_mask8_of_ne 17 68,
      grassBasis_mask8_of_ne 34 68, grassBasis_mask8_of_ne 136 68,
      grassBasis_mask8_of_ne 51 68, grassBasis_mask8_of_ne 204 68,
      grassBasis_mask8_of_ne 85 68, grassBasis_mask8_of_ne 153 68,
      grassBasis_mask8_of_ne 102 68, grassBasis_mask8_of_ne 170 68,
      grassBasis_mask8_of_ne 119 68, grassBasis_mask8_of_ne 187 68,
      grassBasis_mask8_of_ne 221 68, grassBasis_mask8_of_ne 238 68,
      grassBasis_mask8_of_ne 255 68,
      grassBasis_mask8_of_ne 0 85, grassBasis_mask8_of_ne 17 85,
      grassBasis_mask8_of_ne 34 85, grassBasis_mask8_of_ne 68 85,
      grassBasis_mask8_of_ne 136 85, grassBasis_mask8_of_ne 51 85,
      grassBasis_mask8_of_ne 204 85, grassBasis_mask8_of_ne 153 85,
      grassBasis_mask8_of_ne 102 85, grassBasis_mask8_of_ne 170 85,
      grassBasis_mask8_of_ne 119 85, grassBasis_mask8_of_ne 187 85,
      grassBasis_mask8_of_ne 221 85, grassBasis_mask8_of_ne 238 85,
      grassBasis_mask8_of_ne 255 85] at e0 e17 e68 e85
    have hI2 : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
    have h14 : ((1 : ℂ) / 4) ≠ 0 := by norm_num
    have c00_0 : secC00 v = 0 := by simpa using e0
    have c10_0 : secC10 t v = 0 := by
      have hm : (Complex.I / 2) * secC10 t v = 0 := by simpa using e17
      exact (mul_eq_zero.mp hm).resolve_left hI2
    have c01_0 : secC01 t v = 0 := by
      have hm : (Complex.I / 2) * secC01 t v = 0 := by simpa using e68
      exact (mul_eq_zero.mp hm).resolve_left hI2
    have c11_0 : secC11 q v = 0 := by
      have hm : ((1 : ℂ) / 4) * secC11 q v = 0 := by simpa using e85
      exact (mul_eq_zero.mp hm).resolve_left h14
    exact (secC_eq_zero_iff ht hq v).mp ⟨c00_0, c10_0, c01_0, c11_0⟩
  · rintro rfl
    have hc := (secC_eq_zero_iff ht hq 0).mpr rfl
    rcases hc with ⟨h00, h10, h01, h11⟩
    unfold secantCoordClass
    simp [h00, h10, h01, h11]

lemma toGrassmann_coordExp_omegaC (xc yc : ℂ) :
    toGrassmann ℂ 4 (coordExp 4 (xc • secOmegaPlus + yc • secOmegaMinus)) (mask8 0) = 1 ∧
    toGrassmann ℂ 4 (coordExp 4 (xc • secOmegaPlus + yc • secOmegaMinus)) (mask8 51) =
      xc ^ 2 / 4 := by
  let a : DolbeaultCohomology ℂ 4 := xc • secOmegaPlus
  let b : DolbeaultCohomology ℂ 4 := yc • secOmegaMinus
  have hcomm : a * b = b * a := by
    change (xc • secOmegaPlus) * (yc • secOmegaMinus) = (yc • secOmegaMinus) * (xc • secOmegaPlus)
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      secOmegaPlus_comm_minus, smul_comm]
  have ha_sq : a * a = ((2 : ℂ) * xc ^ 2) • secPiPlus := by
    change (xc • secOmegaPlus) * (xc • secOmegaPlus) = _
    rw [smul_mul_assoc, mul_smul_comm, secOmegaPlus_sq, smul_smul, smul_smul]
    exact congrArg (· • secPiPlus) (by ring)
  have hb_sq : b * b = ((2 : ℂ) * yc ^ 2) • secPiMinus := by
    change (yc • secOmegaMinus) * (yc • secOmegaMinus) = _
    rw [smul_mul_assoc, mul_smul_comm, secOmegaMinus_sq, smul_smul, smul_smul]
    exact congrArg (· • secPiMinus) (by ring)
  have ha3 : a * (a * a) = 0 := by
    rw [ha_sq, mul_smul_comm]
    change ((2 : ℂ) * xc ^ 2) • ((xc • secOmegaPlus) * secPiPlus) = 0
    rw [smul_mul_assoc, secOmegaPlus_mul_piPlus, smul_zero, smul_zero]
  have hb3 : b * (b * b) = 0 := by
    rw [hb_sq, mul_smul_comm]
    change ((2 : ℂ) * yc ^ 2) • ((yc • secOmegaMinus) * secPiMinus) = 0
    rw [smul_mul_assoc, secOmegaMinus_mul_piMinus, smul_zero, smul_zero]
  have hexp : coordExp 4 (a + b) =
      (1 : DolbeaultCohomology ℂ 4) + (a + b) +
        ((1 / 2 : ℂ)) • ((a + b) ^ 2) +
        ((1 / 6 : ℂ)) • ((a + b) ^ 3) +
        ((1 / 24 : ℂ)) • ((a + b) ^ 4) := by
    unfold coordExp
    rw [show (4 + 1 : ℕ) = 5 from rfl,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Nat.factorial, pow_zero, pow_one]
    norm_num
  change toGrassmann ℂ 4 (coordExp 4 (a + b)) (mask8 0) = 1 ∧
    toGrassmann ℂ 4 (coordExp 4 (a + b)) (mask8 51) = xc ^ 2 / 4
  rw [hexp, even_nilpotent_pow_two a b hcomm,
    even_nilpotent_pow_three a b hcomm ha3 hb3,
    even_nilpotent_pow_four a b hcomm ha3 hb3,
    ha_sq, hb_sq]
  have hab : a * b = (xc * yc) •
      (normOmega 4 0 * normOmega 4 2 + normOmega 4 0 * normOmega 4 3 +
        normOmega 4 1 * normOmega 4 2 + normOmega 4 1 * normOmega 4 3) := by
    change (xc • secOmegaPlus) * (yc • secOmegaMinus) = _
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    refine congrArg ((xc * yc) • ·) ?_
    unfold secOmegaPlus secOmegaMinus
    simp only [add_mul, mul_add]; abel
  have haab : ((2 : ℂ) * xc ^ 2) • secPiPlus * b =
      ((2 : ℂ) * xc ^ 2 * yc) •
        (secPiPlus * normOmega 4 2 + secPiPlus * normOmega 4 3) := by
    change ((2 : ℂ) * xc ^ 2) • secPiPlus * (yc • secOmegaMinus) = _
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    refine congrArg (((2 : ℂ) * xc ^ 2 * yc) • ·) ?_
    unfold secOmegaMinus; exact mul_add _ _ _
  have habb : a * ((2 : ℂ) * yc ^ 2) • secPiMinus =
      ((2 : ℂ) * xc * yc ^ 2) •
        (normOmega 4 0 * secPiMinus + normOmega 4 1 * secPiMinus) := by
    change (xc • secOmegaPlus) * (((2 : ℂ) * yc ^ 2) • secPiMinus) = _
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hsc : xc * ((2 : ℂ) * yc ^ 2) = (2 : ℂ) * xc * yc ^ 2 := by ring
    rw [hsc]
    refine congrArg (((2 : ℂ) * xc * yc ^ 2) • ·) ?_
    unfold secOmegaPlus; exact add_mul _ _ _
  have haabb : ((2 : ℂ) * xc ^ 2) • secPiPlus * ((2 : ℂ) * yc ^ 2) • secPiMinus =
      ((4 : ℂ) * xc ^ 2 * yc ^ 2) • (secPiPlus * secPiMinus) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    exact congrArg (· • (secPiPlus * secPiMinus)) (by ring)
  rw [hab, haab, habb, haabb]
  dsimp only [a, b]
  unfold secOmegaPlus secOmegaMinus
  simp only [map_add, map_smul, toGrassmann_one_eq_mask8,
    toGrassmann_normOmega4_0, toGrassmann_normOmega4_1,
    toGrassmann_normOmega4_2, toGrassmann_normOmega4_3,
    toGrassmann_secPiPlus, toGrassmann_secPiMinus,
    toGrassmann_omega02, toGrassmann_omega03, toGrassmann_omega12, toGrassmann_omega13,
    toGrassmann_piPlus_omega2, toGrassmann_piPlus_omega3,
    toGrassmann_omega0_piMinus, toGrassmann_omega1_piMinus,
    toGrassmann_piPlus_piMinus,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · simp only [grassBasis_mask8_self,
      grassBasis_mask8_of_ne 17 0, grassBasis_mask8_of_ne 34 0,
      grassBasis_mask8_of_ne 68 0, grassBasis_mask8_of_ne 136 0,
      grassBasis_mask8_of_ne 51 0, grassBasis_mask8_of_ne 204 0,
      grassBasis_mask8_of_ne 85 0, grassBasis_mask8_of_ne 153 0,
      grassBasis_mask8_of_ne 102 0, grassBasis_mask8_of_ne 170 0,
      grassBasis_mask8_of_ne 119 0, grassBasis_mask8_of_ne 187 0,
      grassBasis_mask8_of_ne 221 0, grassBasis_mask8_of_ne 238 0,
      grassBasis_mask8_of_ne 255 0]
    norm_num
  · simp only [grassBasis_mask8_self,
      grassBasis_mask8_of_ne 0 51, grassBasis_mask8_of_ne 17 51,
      grassBasis_mask8_of_ne 34 51, grassBasis_mask8_of_ne 68 51,
      grassBasis_mask8_of_ne 136 51, grassBasis_mask8_of_ne 204 51,
      grassBasis_mask8_of_ne 85 51, grassBasis_mask8_of_ne 153 51,
      grassBasis_mask8_of_ne 102 51, grassBasis_mask8_of_ne 170 51,
      grassBasis_mask8_of_ne 119 51, grassBasis_mask8_of_ne 187 51,
      grassBasis_mask8_of_ne 221 51, grassBasis_mask8_of_ne 238 51,
      grassBasis_mask8_of_ne 255 51]
    norm_num
    ring

lemma toGrassmann_coordExp_rmPlane (x y : ℝ) :
    toGrassmann ℂ 4 (coordExp 4 ((x : ℂ) • secOmegaPlus + (y : ℂ) • secOmegaMinus)) (mask8 0) = 1 ∧
    toGrassmann ℂ 4 (coordExp 4 ((x : ℂ) • secOmegaPlus + (y : ℂ) • secOmegaMinus)) (mask8 51) =
      ((x ^ 2 : ℝ) : ℂ) / 4 := by
  simpa [Complex.ofReal_pow] using toGrassmann_coordExp_omegaC (x : ℂ) (y : ℂ)

/-- Arbitrary-rank positive-weight Appell–Humbert / semihomogeneous bundle exclusion from
`markmanSecantSet L R t Φ q`. -/
theorem bundle_sum_not_mem_markmanSecantSet {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (t : ℕ) (Φ : V →L[ℂ] V) (q : ℚ) (hq : 0 < q)
    (hRM : IsPolarizedRealMult L R t Φ)
    (B : Module.Basis (Fin 4) ℂ V)
    (hB : ∀ i j : Fin 4, R.toSesq (B i) (B j) = if i = j then 1 else 0)
    (hEig : ∀ i : Fin 4,
      Φ (B i) = (if i.val < 2 then (Real.sqrt (t : ℝ) : ℂ) else -(Real.sqrt (t : ℝ) : ℂ)) • B i)
    (m : ℕ) (r : Fin (m + 1) → ℝ) (δ : Fin (m + 1) → TorusTotalDolbeault L)
    (hr : ∀ j, 0 < r j) (hδ : ∀ j, δ j ∈ rmRealOneOnePlane L R Φ) :
    (∑ j : Fin (m + 1), (r j : ℂ) • torusTotalDolbeaultExp L 4 (δ j)) ∉
      markmanSecantSet L R t Φ q := by
  rintro ⟨v, hv⟩
  choose c₁ c₂ hc using hδ
  let x : Fin (m + 1) → ℝ := fun j => c₁ j + Real.sqrt (t : ℝ) * c₂ j
  let y : Fin (m + 1) → ℝ := fun j => c₁ j - Real.sqrt (t : ℝ) * c₂ j
  have hδ_coord : ∀ j : Fin (m + 1),
      δ j = coordDolbeaultEquiv L B
        ((x j : ℂ) • secOmegaPlus + (y j : ℂ) • secOmegaMinus) := by
    intro j
    rw [hc j, thetaDolbeault_coord L R B hB, rmThetaDolbeault_coord L R t Φ hRM B hB hEig,
      Fin.sum_univ_four, ← LinearEquiv.map_smul, ← LinearEquiv.map_smul, ← LinearEquiv.map_add]
    congr 1
    dsimp only [x, y]
    unfold secOmegaPlus secOmegaMinus
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    module
  have hlhs_coord :
      (∑ j : Fin (m + 1), (r j : ℂ) • torusTotalDolbeaultExp L 4 (δ j)) =
        coordDolbeaultEquiv L B
          (∑ j : Fin (m + 1),
            (r j : ℂ) • coordExp 4 ((x j : ℂ) • secOmegaPlus + (y j : ℂ) • secOmegaMinus)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hδ_coord j, ← coordDolbeaultEquiv_exp, LinearEquiv.map_smul]
  rw [hlhs_coord, markmanSecantClass_coord L R t Φ q hRM B hB hEig v] at hv
  have hcoord := (coordDolbeaultEquiv L B).injective hv
  have hg := congrArg (toGrassmann ℂ 4) hcoord
  have hg0 := congrFun hg (mask8 0)
  have hg51 := congrFun hg (mask8 51)
  have hrhs0 : toGrassmann ℂ 4 (secantCoordClass t q v) (mask8 0) = secC00 v := by
    rw [toGrassmann_secantCoordClass]
    simp [grassBasis_mask8_self,
      grassBasis_mask8_of_ne 17 0, grassBasis_mask8_of_ne 34 0,
      grassBasis_mask8_of_ne 68 0, grassBasis_mask8_of_ne 136 0,
      grassBasis_mask8_of_ne 51 0, grassBasis_mask8_of_ne 204 0,
      grassBasis_mask8_of_ne 85 0, grassBasis_mask8_of_ne 153 0,
      grassBasis_mask8_of_ne 102 0, grassBasis_mask8_of_ne 170 0,
      grassBasis_mask8_of_ne 119 0, grassBasis_mask8_of_ne 187 0,
      grassBasis_mask8_of_ne 221 0, grassBasis_mask8_of_ne 238 0,
      grassBasis_mask8_of_ne 255 0]
  have hrhs51 : toGrassmann ℂ 4 (secantCoordClass t q v) (mask8 51) =
      (-(q : ℂ) / 4) * secC00 v := by
    rw [toGrassmann_secantCoordClass]
    simp [grassBasis_mask8_self,
      grassBasis_mask8_of_ne 0 51, grassBasis_mask8_of_ne 17 51,
      grassBasis_mask8_of_ne 34 51, grassBasis_mask8_of_ne 68 51,
      grassBasis_mask8_of_ne 136 51, grassBasis_mask8_of_ne 204 51,
      grassBasis_mask8_of_ne 85 51, grassBasis_mask8_of_ne 153 51,
      grassBasis_mask8_of_ne 102 51, grassBasis_mask8_of_ne 170 51,
      grassBasis_mask8_of_ne 119 51, grassBasis_mask8_of_ne 187 51,
      grassBasis_mask8_of_ne 221 51, grassBasis_mask8_of_ne 238 51,
      grassBasis_mask8_of_ne 255 51]
  have hlhs0 : toGrassmann ℂ 4
      (∑ j : Fin (m + 1),
        (r j : ℂ) • coordExp 4 ((x j : ℂ) • secOmegaPlus + (y j : ℂ) • secOmegaMinus))
      (mask8 0) = ((∑ j : Fin (m + 1), r j : ℝ) : ℂ) := by
    rw [map_sum, Finset.sum_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, (toGrassmann_coordExp_rmPlane (x j) (y j)).1, smul_eq_mul, mul_one]
  have hlhs51 : toGrassmann ℂ 4
      (∑ j : Fin (m + 1),
        (r j : ℂ) • coordExp 4 ((x j : ℂ) • secOmegaPlus + (y j : ℂ) • secOmegaMinus))
      (mask8 51) = ((∑ j : Fin (m + 1), r j * (x j) ^ 2 / 4 : ℝ) : ℂ) := by
    rw [map_sum, Finset.sum_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, (toGrassmann_coordExp_rmPlane (x j) (y j)).2, smul_eq_mul]
    push_cast; ring
  rw [hlhs0, hrhs0] at hg0
  rw [hlhs51, hrhs51] at hg51
  have hcombC : (((∑ j : Fin (m + 1), r j * ((q : ℝ) + (x j) ^ 2)) : ℝ) : ℂ) = 0 := by
    have hsum : (((∑ j : Fin (m + 1), r j * ((q : ℝ) + (x j) ^ 2)) : ℝ) : ℂ) =
        (q : ℂ) * ((∑ j : Fin (m + 1), r j : ℝ) : ℂ) +
          (4 : ℂ) * ((∑ j : Fin (m + 1), r j * (x j) ^ 2 / 4 : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, hg0, hg51]; ring
  have hcombR : (∑ j : Fin (m + 1), r j * ((q : ℝ) + (x j) ^ 2)) = 0 :=
    Complex.ofReal_eq_zero.mp hcombC
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpos : 0 < ∑ j : Fin (m + 1), r j * ((q : ℝ) + (x j) ^ 2) := by
    have : Nonempty (Fin (m + 1)) := ⟨0⟩
    refine Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
    have hx_nn : 0 ≤ (x j) ^ 2 := sq_nonneg (x j)
    exact mul_pos (hr j) (by linarith)
  linarith

end ConcreteMask8AndBundleObstruction

/-! ### 3. Fourfold Grassmann Hochschild rank decomposition (`k = 1` and `k = 2`) -/

section FourfoldHochschildRanks

/-- Standard `p`-th basis generator of `CoordHochschildGen ℂ 4`. -/
def stdHochschildGen4 (p : Fin 8) : CoordHochschildGen ℂ 4 :=
  if hp : p.val < 4 then
    (LinearMap.proj ⟨p.val, hp⟩, 0)
  else
    (0, Pi.single ⟨p.val - 4, by omega⟩ 1)

def hochschildCoord4 (w : CoordHochschildGen ℂ 4) (p : Fin 8) : ℂ :=
  if hp : p.val < 4 then
    w.1 (Pi.single ⟨p.val, hp⟩ 1)
  else
    w.2 ⟨p.val - 4, by omega⟩

lemma hochschildGen4_eq_sum_std (w : CoordHochschildGen ℂ 4) :
    w = ∑ p : Fin 8, hochschildCoord4 w p • stdHochschildGen4 p := by
  apply Prod.ext
  · apply LinearMap.ext
    intro x
    simp only [Prod.fst_sum, Prod.smul_fst, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hx : x = ∑ i : Fin 4, x i • Pi.single i (1 : ℂ) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hx, map_sum]
    rw [Fin.sum_univ_add (a := 4) (b := 4)]
    have hright : ∑ i : Fin 4,
        hochschildCoord4 w (Fin.natAdd 4 i) * (stdHochschildGen4 (Fin.natAdd 4 i)).1 x = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp [stdHochschildGen4]
      split_ifs with hk
      · omega
      · simp
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, smul_eq_mul]
    dsimp [hochschildCoord4, stdHochschildGen4]
    rw [dite_eq_left i.isLt, dite_eq_left i.isLt]
    dsimp; ring
  · funext j
    simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_add (a := 4) (b := 4)]
    have hleft : ∑ i : Fin 4,
        hochschildCoord4 w (Fin.castAdd 4 i) * (stdHochschildGen4 (Fin.castAdd 4 i)).2 j = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp [stdHochschildGen4]; rw [dite_eq_left i.isLt]; simp
    rw [hleft, zero_add, Finset.sum_eq_single j]
    · dsimp [hochschildCoord4, stdHochschildGen4]
      split_ifs with hk
      · omega
      · have hj : (⟨4 + j.val - 4, by omega⟩ : Fin 4) = j := by ext; dsimp; omega
        rw [hj]; simp
    · intro i _ hij
      dsimp [stdHochschildGen4]
      split_ifs with hk
      · omega
      · have hi : (⟨4 + i.val - 4, by omega⟩ : Fin 4) = i := by ext; dsimp; omega
        rw [hi]; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h; exact absurd (Finset.mem_univ _) h

def grassGenOp4 (p : Fin 8) : Module.End ℂ (GrassmannSpace ℂ 8) :=
  if p.val < 4 then grassAnnihilate p else grassCreate p

lemma toGrassmann_coordHochschildAction_std4 (p : Fin 8) (ω : DolbeaultCohomology ℂ 4) :
    toGrassmann ℂ 4 (coordHochschildAction (ExteriorAlgebra.ι ℂ (stdHochschildGen4 p)) ω) =
      grassGenOp4 p (toGrassmann ℂ 4 ω) := by
  by_cases hp : p.val < 4
  · dsimp [stdHochschildGen4, grassGenOp4]
    rw [dite_eq_left hp, ite_eq_left hp, toGrassmann_coordHochschildAction_tan]
  · dsimp [stdHochschildGen4, grassGenOp4]
    rw [dite_eq_right hp, ite_eq_right hp, toGrassmann_coordHochschildAction_anti]
    have hp4 : (⟨4 + (⟨p.val - 4, by omega⟩ : Fin 4).val, by omega⟩ : Fin 8) = p := by
      ext; dsimp; omega
    rw [hp4]

lemma coordHochschildContractionRank_one_eq_grassSpan (γ : DolbeaultCohomology ℂ 4) :
    coordHochschildContractionRank 1 γ =
      Module.finrank ℂ (Submodule.span ℂ (Set.range fun p : Fin 8 =>
        grassGenOp4 p (toGrassmann ℂ 4 γ))) := by
  let S : Submodule ℂ (GrassmannSpace ℂ 8) :=
    Submodule.span ℂ (Set.range fun p : Fin 8 => grassGenOp4 p (toGrassmann ℂ 4 γ))
  have hmap_eq : Submodule.map (toGrassmann ℂ 4)
      (LinearMap.range (coordHochschildContraction 1 γ)) = S := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨⟨Ξ, hΞ⟩, rfl⟩, rfl⟩
      change toGrassmann ℂ 4 (coordHochschildAction Ξ γ) ∈ S
      change Ξ ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ :
        CoordHochschildGen ℂ 4 →ₗ[ℂ] CoordHochschildPolyvectors ℂ 4)) ^ 1 at hΞ
      rw [pow_one] at hΞ
      rcases hΞ with ⟨w, rfl⟩
      rw [hochschildGen4_eq_sum_std w, map_sum, map_sum, LinearMap.sum_apply, map_sum]
      refine Submodule.sum_mem S fun p _ => ?_
      rw [map_smul, AlgHom.map_smul_of_tower, LinearMap.smul_apply, map_smul,
        toGrassmann_coordHochschildAction_std4]
      exact Submodule.smul_mem S _ (Submodule.subset_span ⟨p, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      let Ξ : CoordHochschildPolyvectors ℂ 4 := ExteriorAlgebra.ι ℂ (stdHochschildGen4 p)
      have hΞ : Ξ ∈ (⋀[ℂ]^1 (CoordHochschildGen ℂ 4)) := by
        change Ξ ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ)) ^ 1
        rw [pow_one]
        exact LinearMap.mem_range_self _ _
      refine ⟨coordHochschildContraction 1 γ ⟨Ξ, hΞ⟩, LinearMap.mem_range_self _ _, ?_⟩
      change toGrassmann ℂ 4 (coordHochschildAction Ξ γ) = _
      exact toGrassmann_coordHochschildAction_std4 p γ
  unfold coordHochschildContractionRank
  have hinj : Function.Injective (toGrassmann ℂ 4) := (dolbeaultGrassmannEquiv ℂ 4).injective
  have heq := (Submodule.equivMapOfInjective (toGrassmann ℂ 4) hinj
    (LinearMap.range (coordHochschildContraction 1 γ))).finrank_eq
  rwa [hmap_eq] at heq

lemma coordHochschildContractionRank_two_eq_grassSpan (γ : DolbeaultCohomology ℂ 4) :
    coordHochschildContractionRank 2 γ =
      Module.finrank ℂ (Submodule.span ℂ (Set.range fun pq : OrderedFinPair 8 =>
        grassGenOp4 pq.1.1 (grassGenOp4 pq.1.2 (toGrassmann ℂ 4 γ)))) := by
  let S : Submodule ℂ (GrassmannSpace ℂ 8) :=
    Submodule.span ℂ (Set.range fun pq : OrderedFinPair 8 =>
      grassGenOp4 pq.1.1 (grassGenOp4 pq.1.2 (toGrassmann ℂ 4 γ)))
  have hmap_eq : Submodule.map (toGrassmann ℂ 4)
      (LinearMap.range (coordHochschildContraction 2 γ)) = S := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨⟨Ξ, hΞ⟩, rfl⟩, rfl⟩
      change toGrassmann ℂ 4 (coordHochschildAction Ξ γ) ∈ S
      change Ξ ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ :
        CoordHochschildGen ℂ 4 →ₗ[ℂ] CoordHochschildPolyvectors ℂ 4)) ^ 2 at hΞ
      rw [sq] at hΞ
      refine Submodule.mul_induction_on hΞ ?_ ?_
      · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
        rw [hochschildGen4_eq_sum_std x, hochschildGen4_eq_sum_std y,
          map_sum, map_sum, Finset.sum_mul, map_sum, LinearMap.sum_apply, map_sum]
        refine Submodule.sum_mem S fun p _ => ?_
        rw [Finset.mul_sum, map_sum, LinearMap.sum_apply, map_sum]
        refine Submodule.sum_mem S fun r _ => ?_
        rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
          AlgHom.map_smul_of_tower, LinearMap.smul_apply, map_smul]
        refine Submodule.smul_mem S _ ?_
        rcases lt_trichotomy p r with hpr | rfl | hrp
        · rw [map_mul, Module.End.mul_apply, toGrassmann_coordHochschildAction_std4,
            toGrassmann_coordHochschildAction_std4]
          exact Submodule.subset_span ⟨⟨(p, r), hpr⟩, rfl⟩
        · rw [ExteriorAlgebra.ι_sq_zero, map_zero, LinearMap.zero_apply, map_zero]
          exact Submodule.zero_mem S
        · rw [exterior_ι_anticomm (K := ℂ) (stdHochschildGen4 p) (stdHochschildGen4 r),
            map_neg, LinearMap.neg_apply, map_neg, map_mul, Module.End.mul_apply,
            toGrassmann_coordHochschildAction_std4, toGrassmann_coordHochschildAction_std4]
          exact Submodule.neg_mem S (Submodule.subset_span ⟨⟨(r, p), hrp⟩, rfl⟩)
      · intro a b ha hb
        rw [map_add, LinearMap.add_apply, map_add]
        exact Submodule.add_mem S ha hb
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨p, r⟩, hpr⟩, rfl⟩
      let Ξ : CoordHochschildPolyvectors ℂ 4 :=
        ExteriorAlgebra.ι ℂ (stdHochschildGen4 p) * ExteriorAlgebra.ι ℂ (stdHochschildGen4 r)
      have hΞ : Ξ ∈ (⋀[ℂ]^2 (CoordHochschildGen ℂ 4)) := by
        change Ξ ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ)) ^ 2
        rw [sq]
        exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
      refine ⟨coordHochschildContraction 2 γ ⟨Ξ, hΞ⟩, LinearMap.mem_range_self _ _, ?_⟩
      change toGrassmann ℂ 4 (coordHochschildAction Ξ γ) = _
      dsimp [Ξ]
      rw [map_mul, Module.End.mul_apply, toGrassmann_coordHochschildAction_std4,
        toGrassmann_coordHochschildAction_std4]
  unfold coordHochschildContractionRank
  have hinj : Function.Injective (toGrassmann ℂ 4) := (dolbeaultGrassmannEquiv ℂ 4).injective
  have heq := (Submodule.equivMapOfInjective (toGrassmann ℂ 4) hinj
    (LinearMap.range (coordHochschildContraction 2 γ))).finrank_eq
  rwa [hmap_eq] at heq

/-! #### Explicit 4-mask evaluation helper for subspaces supported on `4` masks -/

def evalFourMasks (mk : Fin 4 → BitMask 8) : GrassmannSpace ℂ 8 →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun f r := f (mk r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fourMaskComb (mk : Fin 4 → BitMask 8) (w : Fin 4 → ℂ) : GrassmannSpace ℂ 8 :=
  w 0 • grassBasis ℂ (mk 0) + w 1 • grassBasis ℂ (mk 1) +
    w 2 • grassBasis ℂ (mk 2) + w 3 • grassBasis ℂ (mk 3)

lemma fourMaskComb_eval (n : Fin 4 → ℕ)
    (h01 : ¬ ∀ k : Fin 8, (mask8 (n 0)) k = (mask8 (n 1)) k := by decide)
    (h02 : ¬ ∀ k : Fin 8, (mask8 (n 0)) k = (mask8 (n 2)) k := by decide)
    (h03 : ¬ ∀ k : Fin 8, (mask8 (n 0)) k = (mask8 (n 3)) k := by decide)
    (h10 : ¬ ∀ k : Fin 8, (mask8 (n 1)) k = (mask8 (n 0)) k := by decide)
    (h12 : ¬ ∀ k : Fin 8, (mask8 (n 1)) k = (mask8 (n 2)) k := by decide)
    (h13 : ¬ ∀ k : Fin 8, (mask8 (n 1)) k = (mask8 (n 3)) k := by decide)
    (h20 : ¬ ∀ k : Fin 8, (mask8 (n 2)) k = (mask8 (n 0)) k := by decide)
    (h21 : ¬ ∀ k : Fin 8, (mask8 (n 2)) k = (mask8 (n 1)) k := by decide)
    (h23 : ¬ ∀ k : Fin 8, (mask8 (n 2)) k = (mask8 (n 3)) k := by decide)
    (h30 : ¬ ∀ k : Fin 8, (mask8 (n 3)) k = (mask8 (n 0)) k := by decide)
    (h31 : ¬ ∀ k : Fin 8, (mask8 (n 3)) k = (mask8 (n 1)) k := by decide)
    (h32 : ¬ ∀ k : Fin 8, (mask8 (n 3)) k = (mask8 (n 2)) k := by decide)
    (w : Fin 4 → ℂ) :
    evalFourMasks (fun r => mask8 (n r)) (fourMaskComb (fun r => mask8 (n r)) w) = w := by
  ext r
  fin_cases r <;>
    simp [evalFourMasks, fourMaskComb, grassBasis_mask8_self,
      grassBasis_mask8_of_ne (n 1) (n 0) h01, grassBasis_mask8_of_ne (n 2) (n 0) h02,
      grassBasis_mask8_of_ne (n 3) (n 0) h03, grassBasis_mask8_of_ne (n 0) (n 1) h10,
      grassBasis_mask8_of_ne (n 2) (n 1) h12, grassBasis_mask8_of_ne (n 3) (n 1) h13,
      grassBasis_mask8_of_ne (n 0) (n 2) h20, grassBasis_mask8_of_ne (n 1) (n 2) h21,
      grassBasis_mask8_of_ne (n 3) (n 2) h23, grassBasis_mask8_of_ne (n 0) (n 3) h30,
      grassBasis_mask8_of_ne (n 1) (n 3) h31, grassBasis_mask8_of_ne (n 2) (n 3) h32]

lemma fourMaskComb_tag {B : Type*} (tag : BitMask 8 → Option B) (b : B)
    (mk : Fin 4 → BitMask 8) (ht : ∀ r : Fin 4, tag (mk r) = some b)
    (w : Fin 4 → ℂ) (m : BitMask 8) (hm : fourMaskComb mk w m ≠ 0) :
    tag m = some b := by
  dsimp [fourMaskComb] at hm
  by_cases h : m = mk 0 ∨ m = mk 1 ∨ m = mk 2 ∨ m = mk 3
  · rcases h with rfl | rfl | rfl | rfl
    · exact ht 0
    · exact ht 1
    · exact ht 2
    · exact ht 3
  · push Not at h
    rcases h with ⟨h0, h1, h2, h3⟩
    exfalso
    apply hm
    simp [grassBasis, h0, h1, h2, h3]

lemma span_fourMaskComb_tag {B ι : Type*} (tag : BitMask 8 → Option B) (b : B)
    (mk : Fin 4 → BitMask 8) (ht : ∀ r : Fin 4, tag (mk r) = some b)
    (w : ι → Fin 4 → ℂ)
    (f : GrassmannSpace ℂ 8)
    (hf : f ∈ Submodule.span ℂ (Set.range fun c : ι => fourMaskComb mk (w c)))
    (m : BitMask 8) (hm : f m ≠ 0) :
    tag m = some b := by
  refine Submodule.span_induction (p := fun g _ => ∀ m, g m ≠ 0 → tag m = some b)
    ?_ ?_ ?_ ?_ hf m hm
  · rintro _ ⟨c, rfl⟩ m' hm'
    exact fourMaskComb_tag tag b mk ht (w c) m' hm'
  · intro m' hm'; exact absurd rfl hm'
  · intro g₁ g₂ _ _ ih₁ ih₂ m' hm'
    by_cases h1 : g₁ m' ≠ 0
    · exact ih₁ m' h1
    · push Not at h1
      have h2 : g₂ m' ≠ 0 := by
        intro h20; apply hm'; simp [h1, h20]
      exact ih₂ m' h2
  · intro s g _ ih m' hm'
    have hg : g m' ≠ 0 := fun h0 => hm' (by simp [h0])
    exact ih m' hg

lemma finrank_span_fourMaskComb {ι : Type*} (n : Fin 4 → ℕ)
    (h01 : ¬ ∀ k : Fin 8, (mask8 (n 0)) k = (mask8 (n 1)) k := by decide)
    (h02 : ¬ ∀ k : Fin 8, (mask8 (n 0)) k = (mask8 (n 2)) k := by decide)
    (h03 : ¬ ∀ k : Fin 8, (mask8 (n 0)) k = (mask8 (n 3)) k := by decide)
    (h10 : ¬ ∀ k : Fin 8, (mask8 (n 1)) k = (mask8 (n 0)) k := by decide)
    (h12 : ¬ ∀ k : Fin 8, (mask8 (n 1)) k = (mask8 (n 2)) k := by decide)
    (h13 : ¬ ∀ k : Fin 8, (mask8 (n 1)) k = (mask8 (n 3)) k := by decide)
    (h20 : ¬ ∀ k : Fin 8, (mask8 (n 2)) k = (mask8 (n 0)) k := by decide)
    (h21 : ¬ ∀ k : Fin 8, (mask8 (n 2)) k = (mask8 (n 1)) k := by decide)
    (h23 : ¬ ∀ k : Fin 8, (mask8 (n 2)) k = (mask8 (n 3)) k := by decide)
    (h30 : ¬ ∀ k : Fin 8, (mask8 (n 3)) k = (mask8 (n 0)) k := by decide)
    (h31 : ¬ ∀ k : Fin 8, (mask8 (n 3)) k = (mask8 (n 1)) k := by decide)
    (h32 : ¬ ∀ k : Fin 8, (mask8 (n 3)) k = (mask8 (n 2)) k := by decide)
    (w : ι → Fin 4 → ℂ) :
    Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun c : ι => fourMaskComb (fun r => mask8 (n r)) (w c))) =
    Module.finrank ℂ (Submodule.span ℂ (Set.range w)) := by
  let mk : Fin 4 → BitMask 8 := fun r => mask8 (n r)
  let Φ : (Fin 4 → ℂ) →ₗ[ℂ] GrassmannSpace ℂ 8 :=
    { toFun := fourMaskComb mk
      map_add' := fun u v => by
        dsimp [fourMaskComb]; simp only [add_smul]; abel
      map_smul' := fun c u => by
        dsimp [fourMaskComb]; simp only [smul_add, smul_smul] }
  have hinj : Function.Injective Φ := by
    intro u v huv
    have he := congrArg (evalFourMasks mk) huv
    dsimp [Φ] at he
    rwa [fourMaskComb_eval n h01 h02 h03 h10 h12 h13 h20 h21 h23 h30 h31 h32 u,
      fourMaskComb_eval n h01 h02 h03 h10 h12 h13 h20 h21 h23 h30 h31 h32 v] at he
  have hmap : Submodule.map Φ (Submodule.span ℂ (Set.range w)) =
      Submodule.span ℂ (Set.range fun c : ι => fourMaskComb mk (w c)) := by
    rw [LinearMap.map_span]
    congr 1
    ext x
    simp [Φ]
  have heq := (Submodule.equivMapOfInjective Φ hinj (Submodule.span ℂ (Set.range w))).finrank_eq.symm
  rwa [hmap] at heq


lemma grassGenOp4_secant_0 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 0 (toGrassmann ℂ 4 (secantCoordClass t q v)) =
      ((1/2 : ℂ) * Complex.I * (secC10 t v)) • grassBasis ℂ (mask8 16) +
      ((-1/4 : ℂ) * (secC00 v) * (q : ℂ)) • grassBasis ℂ (mask8 50) +
      ((1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 84) +
      ((-1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ)) • grassBasis ℂ (mask8 118) +
      ((1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 152) +
      ((-1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ)) • grassBasis ℂ (mask8 186) +
      ((-1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ)) • grassBasis ℂ (mask8 220) +
      ((1/16 : ℂ) * (secC00 v) * ((q : ℂ) ^ 2)) • grassBasis ℂ (mask8 254) := by
  rw [toGrassmann_secantCoordClass]
  change grassAnnihilate 0 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 0 0,
      grassAnnihilate_mask8 0 17 16 0,
      grassAnnihilate_mask8_zero 0 34,
      grassAnnihilate_mask8_zero 0 68,
      grassAnnihilate_mask8_zero 0 136,
      grassAnnihilate_mask8 0 51 50 0,
      grassAnnihilate_mask8_zero 0 204,
      grassAnnihilate_mask8 0 85 84 0,
      grassAnnihilate_mask8 0 153 152 0,
      grassAnnihilate_mask8_zero 0 102,
      grassAnnihilate_mask8_zero 0 170,
      grassAnnihilate_mask8 0 119 118 0,
      grassAnnihilate_mask8 0 187 186 0,
      grassAnnihilate_mask8 0 221 220 0,
      grassAnnihilate_mask8_zero 0 238,
      grassAnnihilate_mask8 0 255 254 0,
      smul_add, smul_smul, smul_zero, add_zero, zero_add]
  norm_num
  module

lemma grassGenOp4_secant_1 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 1 (toGrassmann ℂ 4 (secantCoordClass t q v)) =
      ((1/2 : ℂ) * Complex.I * (secC10 t v)) • grassBasis ℂ (mask8 32) +
      ((1/4 : ℂ) * (secC00 v) * (q : ℂ)) • grassBasis ℂ (mask8 49) +
      ((1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 100) +
      ((1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ)) • grassBasis ℂ (mask8 117) +
      ((1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 168) +
      ((1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ)) • grassBasis ℂ (mask8 185) +
      ((-1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ)) • grassBasis ℂ (mask8 236) +
      ((-1/16 : ℂ) * (secC00 v) * ((q : ℂ) ^ 2)) • grassBasis ℂ (mask8 253) := by
  rw [toGrassmann_secantCoordClass]
  change grassAnnihilate 1 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 1 0,
      grassAnnihilate_mask8_zero 1 17,
      grassAnnihilate_mask8 1 34 32 0,
      grassAnnihilate_mask8_zero 1 68,
      grassAnnihilate_mask8_zero 1 136,
      grassAnnihilate_mask8 1 51 49 1,
      grassAnnihilate_mask8_zero 1 204,
      grassAnnihilate_mask8_zero 1 85,
      grassAnnihilate_mask8_zero 1 153,
      grassAnnihilate_mask8 1 102 100 0,
      grassAnnihilate_mask8 1 170 168 0,
      grassAnnihilate_mask8 1 119 117 1,
      grassAnnihilate_mask8 1 187 185 1,
      grassAnnihilate_mask8_zero 1 221,
      grassAnnihilate_mask8 1 238 236 0,
      grassAnnihilate_mask8 1 255 253 1,
      smul_add, smul_smul, smul_zero, add_zero, zero_add]
  norm_num
  module

lemma grassGenOp4_secant_2 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 2 (toGrassmann ℂ 4 (secantCoordClass t q v)) =
      ((1/2 : ℂ) * Complex.I * (secC01 t v)) • grassBasis ℂ (mask8 64) +
      ((-1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 81) +
      ((-1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 98) +
      ((-1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ)) • grassBasis ℂ (mask8 115) +
      ((-1/4 : ℂ) * (secC00 v) * (q : ℂ)) • grassBasis ℂ (mask8 200) +
      ((1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ)) • grassBasis ℂ (mask8 217) +
      ((1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ)) • grassBasis ℂ (mask8 234) +
      ((1/16 : ℂ) * (secC00 v) * ((q : ℂ) ^ 2)) • grassBasis ℂ (mask8 251) := by
  rw [toGrassmann_secantCoordClass]
  change grassAnnihilate 2 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 2 0,
      grassAnnihilate_mask8_zero 2 17,
      grassAnnihilate_mask8_zero 2 34,
      grassAnnihilate_mask8 2 68 64 0,
      grassAnnihilate_mask8_zero 2 136,
      grassAnnihilate_mask8_zero 2 51,
      grassAnnihilate_mask8 2 204 200 0,
      grassAnnihilate_mask8 2 85 81 1,
      grassAnnihilate_mask8_zero 2 153,
      grassAnnihilate_mask8 2 102 98 1,
      grassAnnihilate_mask8_zero 2 170,
      grassAnnihilate_mask8 2 119 115 2,
      grassAnnihilate_mask8_zero 2 187,
      grassAnnihilate_mask8 2 221 217 1,
      grassAnnihilate_mask8 2 238 234 1,
      grassAnnihilate_mask8 2 255 251 2,
      smul_add, smul_smul, smul_zero, add_zero, zero_add]
  norm_num
  module

lemma grassGenOp4_secant_3 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 3 (toGrassmann ℂ 4 (secantCoordClass t q v)) =
      ((1/2 : ℂ) * Complex.I * (secC01 t v)) • grassBasis ℂ (mask8 128) +
      ((-1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 145) +
      ((-1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 162) +
      ((-1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ)) • grassBasis ℂ (mask8 179) +
      ((1/4 : ℂ) * (secC00 v) * (q : ℂ)) • grassBasis ℂ (mask8 196) +
      ((-1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ)) • grassBasis ℂ (mask8 213) +
      ((-1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ)) • grassBasis ℂ (mask8 230) +
      ((-1/16 : ℂ) * (secC00 v) * ((q : ℂ) ^ 2)) • grassBasis ℂ (mask8 247) := by
  rw [toGrassmann_secantCoordClass]
  change grassAnnihilate 3 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 3 0,
      grassAnnihilate_mask8_zero 3 17,
      grassAnnihilate_mask8_zero 3 34,
      grassAnnihilate_mask8_zero 3 68,
      grassAnnihilate_mask8 3 136 128 0,
      grassAnnihilate_mask8_zero 3 51,
      grassAnnihilate_mask8 3 204 196 1,
      grassAnnihilate_mask8_zero 3 85,
      grassAnnihilate_mask8 3 153 145 1,
      grassAnnihilate_mask8_zero 3 102,
      grassAnnihilate_mask8 3 170 162 1,
      grassAnnihilate_mask8_zero 3 119,
      grassAnnihilate_mask8 3 187 179 2,
      grassAnnihilate_mask8 3 221 213 2,
      grassAnnihilate_mask8 3 238 230 2,
      grassAnnihilate_mask8 3 255 247 3,
      smul_add, smul_smul, smul_zero, add_zero, zero_add]
  norm_num
  module

lemma grassGenOp4_secant_4 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 4 (toGrassmann ℂ 4 (secantCoordClass t q v)) =
      ((secC00 v)) • grassBasis ℂ (mask8 16) +
      ((-1/2 : ℂ) * Complex.I * (secC10 t v)) • grassBasis ℂ (mask8 50) +
      ((-1/2 : ℂ) * Complex.I * (secC01 t v)) • grassBasis ℂ (mask8 84) +
      ((1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 118) +
      ((-1/2 : ℂ) * Complex.I * (secC01 t v)) • grassBasis ℂ (mask8 152) +
      ((1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 186) +
      ((-1/4 : ℂ) * (secC00 v) * (q : ℂ)) • grassBasis ℂ (mask8 220) +
      ((1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ)) • grassBasis ℂ (mask8 254) := by
  rw [toGrassmann_secantCoordClass]
  change grassCreate 4 _ = _
  simp only [map_add, map_smul,
      grassCreate_mask8 4 0 16 0,
      grassCreate_mask8_zero 4 17,
      grassCreate_mask8 4 34 50 1,
      grassCreate_mask8 4 68 84 1,
      grassCreate_mask8 4 136 152 1,
      grassCreate_mask8_zero 4 51,
      grassCreate_mask8 4 204 220 2,
      grassCreate_mask8_zero 4 85,
      grassCreate_mask8_zero 4 153,
      grassCreate_mask8 4 102 118 2,
      grassCreate_mask8 4 170 186 2,
      grassCreate_mask8_zero 4 119,
      grassCreate_mask8_zero 4 187,
      grassCreate_mask8_zero 4 221,
      grassCreate_mask8 4 238 254 3,
      grassCreate_mask8_zero 4 255,
      smul_add, smul_smul, smul_zero, add_zero, zero_add]
  norm_num
  module

lemma grassGenOp4_secant_5 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 5 (toGrassmann ℂ 4 (secantCoordClass t q v)) =
      ((secC00 v)) • grassBasis ℂ (mask8 32) +
      ((1/2 : ℂ) * Complex.I * (secC10 t v)) • grassBasis ℂ (mask8 49) +
      ((-1/2 : ℂ) * Complex.I * (secC01 t v)) • grassBasis ℂ (mask8 100) +
      ((-1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 117) +
      ((-1/2 : ℂ) * Complex.I * (secC01 t v)) • grassBasis ℂ (mask8 168) +
      ((-1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 185) +
      ((-1/4 : ℂ) * (secC00 v) * (q : ℂ)) • grassBasis ℂ (mask8 236) +
      ((-1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ)) • grassBasis ℂ (mask8 253) := by
  rw [toGrassmann_secantCoordClass]
  change grassCreate 5 _ = _
  simp only [map_add, map_smul,
      grassCreate_mask8 5 0 32 0,
      grassCreate_mask8 5 17 49 2,
      grassCreate_mask8_zero 5 34,
      grassCreate_mask8 5 68 100 1,
      grassCreate_mask8 5 136 168 1,
      grassCreate_mask8_zero 5 51,
      grassCreate_mask8 5 204 236 2,
      grassCreate_mask8 5 85 117 3,
      grassCreate_mask8 5 153 185 3,
      grassCreate_mask8_zero 5 102,
      grassCreate_mask8_zero 5 170,
      grassCreate_mask8_zero 5 119,
      grassCreate_mask8_zero 5 187,
      grassCreate_mask8 5 221 253 4,
      grassCreate_mask8_zero 5 238,
      grassCreate_mask8_zero 5 255,
      smul_add, smul_smul, smul_zero, add_zero, zero_add]
  norm_num
  module

lemma grassGenOp4_secant_6 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 6 (toGrassmann ℂ 4 (secantCoordClass t q v)) =
      ((secC00 v)) • grassBasis ℂ (mask8 64) +
      ((1/2 : ℂ) * Complex.I * (secC10 t v)) • grassBasis ℂ (mask8 81) +
      ((1/2 : ℂ) * Complex.I * (secC10 t v)) • grassBasis ℂ (mask8 98) +
      ((-1/4 : ℂ) * (secC00 v) * (q : ℂ)) • grassBasis ℂ (mask8 115) +
      ((-1/2 : ℂ) * Complex.I * (secC01 t v)) • grassBasis ℂ (mask8 200) +
      ((-1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 217) +
      ((-1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 234) +
      ((1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ)) • grassBasis ℂ (mask8 251) := by
  rw [toGrassmann_secantCoordClass]
  change grassCreate 6 _ = _
  simp only [map_add, map_smul,
      grassCreate_mask8 6 0 64 0,
      grassCreate_mask8 6 17 81 2,
      grassCreate_mask8 6 34 98 2,
      grassCreate_mask8_zero 6 68,
      grassCreate_mask8 6 136 200 1,
      grassCreate_mask8 6 51 115 4,
      grassCreate_mask8_zero 6 204,
      grassCreate_mask8_zero 6 85,
      grassCreate_mask8 6 153 217 3,
      grassCreate_mask8_zero 6 102,
      grassCreate_mask8 6 170 234 3,
      grassCreate_mask8_zero 6 119,
      grassCreate_mask8 6 187 251 5,
      grassCreate_mask8_zero 6 221,
      grassCreate_mask8_zero 6 238,
      grassCreate_mask8_zero 6 255,
      smul_add, smul_smul, smul_zero, add_zero, zero_add]
  norm_num
  module

lemma grassGenOp4_secant_7 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 7 (toGrassmann ℂ 4 (secantCoordClass t q v)) =
      ((secC00 v)) • grassBasis ℂ (mask8 128) +
      ((1/2 : ℂ) * Complex.I * (secC10 t v)) • grassBasis ℂ (mask8 145) +
      ((1/2 : ℂ) * Complex.I * (secC10 t v)) • grassBasis ℂ (mask8 162) +
      ((-1/4 : ℂ) * (secC00 v) * (q : ℂ)) • grassBasis ℂ (mask8 179) +
      ((1/2 : ℂ) * Complex.I * (secC01 t v)) • grassBasis ℂ (mask8 196) +
      ((1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 213) +
      ((1/4 : ℂ) * (secC11 q v)) • grassBasis ℂ (mask8 230) +
      ((-1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ)) • grassBasis ℂ (mask8 247) := by
  rw [toGrassmann_secantCoordClass]
  change grassCreate 7 _ = _
  simp only [map_add, map_smul,
      grassCreate_mask8 7 0 128 0,
      grassCreate_mask8 7 17 145 2,
      grassCreate_mask8 7 34 162 2,
      grassCreate_mask8 7 68 196 2,
      grassCreate_mask8_zero 7 136,
      grassCreate_mask8 7 51 179 4,
      grassCreate_mask8_zero 7 204,
      grassCreate_mask8 7 85 213 4,
      grassCreate_mask8_zero 7 153,
      grassCreate_mask8 7 102 230 4,
      grassCreate_mask8_zero 7 170,
      grassCreate_mask8 7 119 247 6,
      grassCreate_mask8_zero 7 187,
      grassCreate_mask8_zero 7 221,
      grassCreate_mask8_zero 7 238,
      grassCreate_mask8_zero 7 255,
      smul_add, smul_smul, smul_zero, add_zero]
  norm_num
  module

lemma grassGenOp4_secant_diag_0 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 0 (grassGenOp4 4 (toGrassmann ℂ 4 (secantCoordClass t q v))) = 0 := by
  rw [grassGenOp4_secant_4]
  change grassAnnihilate 0 _ = 0
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 0 16,
      grassAnnihilate_mask8_zero 0 50,
      grassAnnihilate_mask8_zero 0 84,
      grassAnnihilate_mask8_zero 0 118,
      grassAnnihilate_mask8_zero 0 152,
      grassAnnihilate_mask8_zero 0 186,
      grassAnnihilate_mask8_zero 0 220,
      grassAnnihilate_mask8_zero 0 254,
      smul_zero, add_zero]

lemma grassGenOp4_secant_diag_1 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 1 (grassGenOp4 5 (toGrassmann ℂ 4 (secantCoordClass t q v))) = 0 := by
  rw [grassGenOp4_secant_5]
  change grassAnnihilate 1 _ = 0
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 1 32,
      grassAnnihilate_mask8_zero 1 49,
      grassAnnihilate_mask8_zero 1 100,
      grassAnnihilate_mask8_zero 1 117,
      grassAnnihilate_mask8_zero 1 168,
      grassAnnihilate_mask8_zero 1 185,
      grassAnnihilate_mask8_zero 1 236,
      grassAnnihilate_mask8_zero 1 253,
      smul_zero, add_zero]

lemma grassGenOp4_secant_diag_2 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 2 (grassGenOp4 6 (toGrassmann ℂ 4 (secantCoordClass t q v))) = 0 := by
  rw [grassGenOp4_secant_6]
  change grassAnnihilate 2 _ = 0
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 2 64,
      grassAnnihilate_mask8_zero 2 81,
      grassAnnihilate_mask8_zero 2 98,
      grassAnnihilate_mask8_zero 2 115,
      grassAnnihilate_mask8_zero 2 200,
      grassAnnihilate_mask8_zero 2 217,
      grassAnnihilate_mask8_zero 2 234,
      grassAnnihilate_mask8_zero 2 251,
      smul_zero, add_zero]

lemma grassGenOp4_secant_diag_3 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 3 (grassGenOp4 7 (toGrassmann ℂ 4 (secantCoordClass t q v))) = 0 := by
  rw [grassGenOp4_secant_7]
  change grassAnnihilate 3 _ = 0
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 3 128,
      grassAnnihilate_mask8_zero 3 145,
      grassAnnihilate_mask8_zero 3 162,
      grassAnnihilate_mask8_zero 3 179,
      grassAnnihilate_mask8_zero 3 196,
      grassAnnihilate_mask8_zero 3 213,
      grassAnnihilate_mask8_zero 3 230,
      grassAnnihilate_mask8_zero 3 247,
      smul_zero, add_zero]

lemma grassGenOp4_secant_blk0_col0 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 0 (grassGenOp4 1 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![48, 116, 184, 252] r)) ![(1/4 : ℂ) * (secC00 v) * (q : ℂ), (1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ), (1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ), (-1/16 : ℂ) * (secC00 v) * ((q : ℂ) ^ 2)] := by
  rw [grassGenOp4_secant_1]
  change grassAnnihilate 0 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 0 32,
      grassAnnihilate_mask8 0 49 48 0,
      grassAnnihilate_mask8_zero 0 100,
      grassAnnihilate_mask8 0 117 116 0,
      grassAnnihilate_mask8_zero 0 168,
      grassAnnihilate_mask8 0 185 184 0,
      grassAnnihilate_mask8_zero 0 236,
      grassAnnihilate_mask8 0 253 252 0,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk0_col1 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 0 (grassGenOp4 5 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![48, 116, 184, 252] r)) ![(1/2 : ℂ) * Complex.I * (secC10 t v), (-1/4 : ℂ) * (secC11 q v), (-1/4 : ℂ) * (secC11 q v), (-1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ)] := by
  rw [grassGenOp4_secant_5]
  change grassAnnihilate 0 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 0 32,
      grassAnnihilate_mask8 0 49 48 0,
      grassAnnihilate_mask8_zero 0 100,
      grassAnnihilate_mask8 0 117 116 0,
      grassAnnihilate_mask8_zero 0 168,
      grassAnnihilate_mask8 0 185 184 0,
      grassAnnihilate_mask8_zero 0 236,
      grassAnnihilate_mask8 0 253 252 0,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk0_col2 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 1 (grassGenOp4 4 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![48, 116, 184, 252] r)) ![(-1/2 : ℂ) * Complex.I * (secC10 t v), (1/4 : ℂ) * (secC11 q v), (1/4 : ℂ) * (secC11 q v), (1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ)] := by
  rw [grassGenOp4_secant_4]
  change grassAnnihilate 1 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 1 16,
      grassAnnihilate_mask8 1 50 48 0,
      grassAnnihilate_mask8_zero 1 84,
      grassAnnihilate_mask8 1 118 116 0,
      grassAnnihilate_mask8_zero 1 152,
      grassAnnihilate_mask8 1 186 184 0,
      grassAnnihilate_mask8_zero 1 220,
      grassAnnihilate_mask8 1 254 252 0,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk0_col3 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 4 (grassGenOp4 5 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![48, 116, 184, 252] r)) ![(secC00 v), (1/2 : ℂ) * Complex.I * (secC01 t v), (1/2 : ℂ) * Complex.I * (secC01 t v), (-1/4 : ℂ) * (secC00 v) * (q : ℂ)] := by
  rw [grassGenOp4_secant_5]
  change grassCreate 4 _ = _
  simp only [map_add, map_smul,
      grassCreate_mask8 4 32 48 0,
      grassCreate_mask8_zero 4 49,
      grassCreate_mask8 4 100 116 1,
      grassCreate_mask8_zero 4 117,
      grassCreate_mask8 4 168 184 1,
      grassCreate_mask8_zero 4 185,
      grassCreate_mask8 4 236 252 2,
      grassCreate_mask8_zero 4 253,
      smul_smul, smul_zero, add_zero]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk1_col0 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 0 (grassGenOp4 2 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![80, 114, 216, 250] r)) ![(-1/4 : ℂ) * (secC11 q v), (-1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ), (1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ), (1/16 : ℂ) * (secC00 v) * ((q : ℂ) ^ 2)] := by
  rw [grassGenOp4_secant_2]
  change grassAnnihilate 0 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 0 64,
      grassAnnihilate_mask8 0 81 80 0,
      grassAnnihilate_mask8_zero 0 98,
      grassAnnihilate_mask8 0 115 114 0,
      grassAnnihilate_mask8_zero 0 200,
      grassAnnihilate_mask8 0 217 216 0,
      grassAnnihilate_mask8_zero 0 234,
      grassAnnihilate_mask8 0 251 250 0,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk1_col1 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 0 (grassGenOp4 6 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![80, 114, 216, 250] r)) ![(1/2 : ℂ) * Complex.I * (secC10 t v), (-1/4 : ℂ) * (secC00 v) * (q : ℂ), (-1/4 : ℂ) * (secC11 q v), (1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ)] := by
  rw [grassGenOp4_secant_6]
  change grassAnnihilate 0 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 0 64,
      grassAnnihilate_mask8 0 81 80 0,
      grassAnnihilate_mask8_zero 0 98,
      grassAnnihilate_mask8 0 115 114 0,
      grassAnnihilate_mask8_zero 0 200,
      grassAnnihilate_mask8 0 217 216 0,
      grassAnnihilate_mask8_zero 0 234,
      grassAnnihilate_mask8 0 251 250 0,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk1_col2 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 2 (grassGenOp4 4 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![80, 114, 216, 250] r)) ![(-1/2 : ℂ) * Complex.I * (secC01 t v), (-1/4 : ℂ) * (secC11 q v), (-1/4 : ℂ) * (secC00 v) * (q : ℂ), (-1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ)] := by
  rw [grassGenOp4_secant_4]
  change grassAnnihilate 2 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 2 16,
      grassAnnihilate_mask8_zero 2 50,
      grassAnnihilate_mask8 2 84 80 0,
      grassAnnihilate_mask8 2 118 114 1,
      grassAnnihilate_mask8_zero 2 152,
      grassAnnihilate_mask8_zero 2 186,
      grassAnnihilate_mask8 2 220 216 0,
      grassAnnihilate_mask8 2 254 250 1,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk1_col3 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 4 (grassGenOp4 6 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![80, 114, 216, 250] r)) ![(secC00 v), (-1/2 : ℂ) * Complex.I * (secC10 t v), (1/2 : ℂ) * Complex.I * (secC01 t v), (-1/4 : ℂ) * (secC11 q v)] := by
  rw [grassGenOp4_secant_6]
  change grassCreate 4 _ = _
  simp only [map_add, map_smul,
      grassCreate_mask8 4 64 80 0,
      grassCreate_mask8_zero 4 81,
      grassCreate_mask8 4 98 114 1,
      grassCreate_mask8_zero 4 115,
      grassCreate_mask8 4 200 216 1,
      grassCreate_mask8_zero 4 217,
      grassCreate_mask8 4 234 250 2,
      grassCreate_mask8_zero 4 251,
      smul_smul, smul_zero, add_zero]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk2_col0 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 0 (grassGenOp4 3 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![144, 178, 212, 246] r)) ![(-1/4 : ℂ) * (secC11 q v), (-1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ), (-1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ), (-1/16 : ℂ) * (secC00 v) * ((q : ℂ) ^ 2)] := by
  rw [grassGenOp4_secant_3]
  change grassAnnihilate 0 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 0 128,
      grassAnnihilate_mask8 0 145 144 0,
      grassAnnihilate_mask8_zero 0 162,
      grassAnnihilate_mask8 0 179 178 0,
      grassAnnihilate_mask8_zero 0 196,
      grassAnnihilate_mask8 0 213 212 0,
      grassAnnihilate_mask8_zero 0 230,
      grassAnnihilate_mask8 0 247 246 0,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk2_col1 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 0 (grassGenOp4 7 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![144, 178, 212, 246] r)) ![(1/2 : ℂ) * Complex.I * (secC10 t v), (-1/4 : ℂ) * (secC00 v) * (q : ℂ), (1/4 : ℂ) * (secC11 q v), (-1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ)] := by
  rw [grassGenOp4_secant_7]
  change grassAnnihilate 0 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 0 128,
      grassAnnihilate_mask8 0 145 144 0,
      grassAnnihilate_mask8_zero 0 162,
      grassAnnihilate_mask8 0 179 178 0,
      grassAnnihilate_mask8_zero 0 196,
      grassAnnihilate_mask8 0 213 212 0,
      grassAnnihilate_mask8_zero 0 230,
      grassAnnihilate_mask8 0 247 246 0,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk2_col2 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 3 (grassGenOp4 4 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![144, 178, 212, 246] r)) ![(-1/2 : ℂ) * Complex.I * (secC01 t v), (-1/4 : ℂ) * (secC11 q v), (1/4 : ℂ) * (secC00 v) * (q : ℂ), (1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ)] := by
  rw [grassGenOp4_secant_4]
  change grassAnnihilate 3 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 3 16,
      grassAnnihilate_mask8_zero 3 50,
      grassAnnihilate_mask8_zero 3 84,
      grassAnnihilate_mask8_zero 3 118,
      grassAnnihilate_mask8 3 152 144 0,
      grassAnnihilate_mask8 3 186 178 1,
      grassAnnihilate_mask8 3 220 212 1,
      grassAnnihilate_mask8 3 254 246 2,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk2_col3 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 4 (grassGenOp4 7 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![144, 178, 212, 246] r)) ![(secC00 v), (-1/2 : ℂ) * Complex.I * (secC10 t v), (-1/2 : ℂ) * Complex.I * (secC01 t v), (1/4 : ℂ) * (secC11 q v)] := by
  rw [grassGenOp4_secant_7]
  change grassCreate 4 _ = _
  simp only [map_add, map_smul,
      grassCreate_mask8 4 128 144 0,
      grassCreate_mask8_zero 4 145,
      grassCreate_mask8 4 162 178 1,
      grassCreate_mask8_zero 4 179,
      grassCreate_mask8 4 196 212 1,
      grassCreate_mask8_zero 4 213,
      grassCreate_mask8 4 230 246 2,
      grassCreate_mask8_zero 4 247,
      smul_smul, smul_zero, add_zero]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk3_col0 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 1 (grassGenOp4 2 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![96, 113, 232, 249] r)) ![(-1/4 : ℂ) * (secC11 q v), (1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ), (1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ), (-1/16 : ℂ) * (secC00 v) * ((q : ℂ) ^ 2)] := by
  rw [grassGenOp4_secant_2]
  change grassAnnihilate 1 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 1 64,
      grassAnnihilate_mask8_zero 1 81,
      grassAnnihilate_mask8 1 98 96 0,
      grassAnnihilate_mask8 1 115 113 1,
      grassAnnihilate_mask8_zero 1 200,
      grassAnnihilate_mask8_zero 1 217,
      grassAnnihilate_mask8 1 234 232 0,
      grassAnnihilate_mask8 1 251 249 1,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk3_col1 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 1 (grassGenOp4 6 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![96, 113, 232, 249] r)) ![(1/2 : ℂ) * Complex.I * (secC10 t v), (1/4 : ℂ) * (secC00 v) * (q : ℂ), (-1/4 : ℂ) * (secC11 q v), (-1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ)] := by
  rw [grassGenOp4_secant_6]
  change grassAnnihilate 1 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 1 64,
      grassAnnihilate_mask8_zero 1 81,
      grassAnnihilate_mask8 1 98 96 0,
      grassAnnihilate_mask8 1 115 113 1,
      grassAnnihilate_mask8_zero 1 200,
      grassAnnihilate_mask8_zero 1 217,
      grassAnnihilate_mask8 1 234 232 0,
      grassAnnihilate_mask8 1 251 249 1,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk3_col2 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 2 (grassGenOp4 5 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![96, 113, 232, 249] r)) ![(-1/2 : ℂ) * Complex.I * (secC01 t v), (1/4 : ℂ) * (secC11 q v), (-1/4 : ℂ) * (secC00 v) * (q : ℂ), (1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ)] := by
  rw [grassGenOp4_secant_5]
  change grassAnnihilate 2 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 2 32,
      grassAnnihilate_mask8_zero 2 49,
      grassAnnihilate_mask8 2 100 96 0,
      grassAnnihilate_mask8 2 117 113 1,
      grassAnnihilate_mask8_zero 2 168,
      grassAnnihilate_mask8_zero 2 185,
      grassAnnihilate_mask8 2 236 232 0,
      grassAnnihilate_mask8 2 253 249 1,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk3_col3 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 5 (grassGenOp4 6 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![96, 113, 232, 249] r)) ![(secC00 v), (1/2 : ℂ) * Complex.I * (secC10 t v), (1/2 : ℂ) * Complex.I * (secC01 t v), (1/4 : ℂ) * (secC11 q v)] := by
  rw [grassGenOp4_secant_6]
  change grassCreate 5 _ = _
  simp only [map_add, map_smul,
      grassCreate_mask8 5 64 96 0,
      grassCreate_mask8 5 81 113 2,
      grassCreate_mask8_zero 5 98,
      grassCreate_mask8_zero 5 115,
      grassCreate_mask8 5 200 232 1,
      grassCreate_mask8 5 217 249 3,
      grassCreate_mask8_zero 5 234,
      grassCreate_mask8_zero 5 251,
      smul_smul, smul_zero, add_zero]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk4_col0 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 1 (grassGenOp4 3 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![160, 177, 228, 245] r)) ![(-1/4 : ℂ) * (secC11 q v), (1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ), (-1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ), (1/16 : ℂ) * (secC00 v) * ((q : ℂ) ^ 2)] := by
  rw [grassGenOp4_secant_3]
  change grassAnnihilate 1 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 1 128,
      grassAnnihilate_mask8_zero 1 145,
      grassAnnihilate_mask8 1 162 160 0,
      grassAnnihilate_mask8 1 179 177 1,
      grassAnnihilate_mask8_zero 1 196,
      grassAnnihilate_mask8_zero 1 213,
      grassAnnihilate_mask8 1 230 228 0,
      grassAnnihilate_mask8 1 247 245 1,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk4_col1 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 1 (grassGenOp4 7 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![160, 177, 228, 245] r)) ![(1/2 : ℂ) * Complex.I * (secC10 t v), (1/4 : ℂ) * (secC00 v) * (q : ℂ), (1/4 : ℂ) * (secC11 q v), (1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ)] := by
  rw [grassGenOp4_secant_7]
  change grassAnnihilate 1 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 1 128,
      grassAnnihilate_mask8_zero 1 145,
      grassAnnihilate_mask8 1 162 160 0,
      grassAnnihilate_mask8 1 179 177 1,
      grassAnnihilate_mask8_zero 1 196,
      grassAnnihilate_mask8_zero 1 213,
      grassAnnihilate_mask8 1 230 228 0,
      grassAnnihilate_mask8 1 247 245 1,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk4_col2 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 3 (grassGenOp4 5 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![160, 177, 228, 245] r)) ![(-1/2 : ℂ) * Complex.I * (secC01 t v), (1/4 : ℂ) * (secC11 q v), (1/4 : ℂ) * (secC00 v) * (q : ℂ), (-1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ)] := by
  rw [grassGenOp4_secant_5]
  change grassAnnihilate 3 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 3 32,
      grassAnnihilate_mask8_zero 3 49,
      grassAnnihilate_mask8_zero 3 100,
      grassAnnihilate_mask8_zero 3 117,
      grassAnnihilate_mask8 3 168 160 0,
      grassAnnihilate_mask8 3 185 177 1,
      grassAnnihilate_mask8 3 236 228 1,
      grassAnnihilate_mask8 3 253 245 2,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk4_col3 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 5 (grassGenOp4 7 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![160, 177, 228, 245] r)) ![(secC00 v), (1/2 : ℂ) * Complex.I * (secC10 t v), (-1/2 : ℂ) * Complex.I * (secC01 t v), (-1/4 : ℂ) * (secC11 q v)] := by
  rw [grassGenOp4_secant_7]
  change grassCreate 5 _ = _
  simp only [map_add, map_smul,
      grassCreate_mask8 5 128 160 0,
      grassCreate_mask8 5 145 177 2,
      grassCreate_mask8_zero 5 162,
      grassCreate_mask8_zero 5 179,
      grassCreate_mask8 5 196 228 1,
      grassCreate_mask8 5 213 245 3,
      grassCreate_mask8_zero 5 230,
      grassCreate_mask8_zero 5 247,
      smul_smul, smul_zero, add_zero]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk5_col0 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 2 (grassGenOp4 3 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![192, 209, 226, 243] r)) ![(1/4 : ℂ) * (secC00 v) * (q : ℂ), (1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ), (1/8 : ℂ) * Complex.I * (secC10 t v) * (q : ℂ), (-1/16 : ℂ) * (secC00 v) * ((q : ℂ) ^ 2)] := by
  rw [grassGenOp4_secant_3]
  change grassAnnihilate 2 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 2 128,
      grassAnnihilate_mask8_zero 2 145,
      grassAnnihilate_mask8_zero 2 162,
      grassAnnihilate_mask8_zero 2 179,
      grassAnnihilate_mask8 2 196 192 0,
      grassAnnihilate_mask8 2 213 209 1,
      grassAnnihilate_mask8 2 230 226 1,
      grassAnnihilate_mask8 2 247 243 2,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk5_col1 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 2 (grassGenOp4 7 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![192, 209, 226, 243] r)) ![(1/2 : ℂ) * Complex.I * (secC01 t v), (-1/4 : ℂ) * (secC11 q v), (-1/4 : ℂ) * (secC11 q v), (-1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ)] := by
  rw [grassGenOp4_secant_7]
  change grassAnnihilate 2 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 2 128,
      grassAnnihilate_mask8_zero 2 145,
      grassAnnihilate_mask8_zero 2 162,
      grassAnnihilate_mask8_zero 2 179,
      grassAnnihilate_mask8 2 196 192 0,
      grassAnnihilate_mask8 2 213 209 1,
      grassAnnihilate_mask8 2 230 226 1,
      grassAnnihilate_mask8 2 247 243 2,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk5_col2 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 3 (grassGenOp4 6 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![192, 209, 226, 243] r)) ![(-1/2 : ℂ) * Complex.I * (secC01 t v), (1/4 : ℂ) * (secC11 q v), (1/4 : ℂ) * (secC11 q v), (1/8 : ℂ) * Complex.I * (secC01 t v) * (q : ℂ)] := by
  rw [grassGenOp4_secant_6]
  change grassAnnihilate 3 _ = _
  simp only [map_add, map_smul,
      grassAnnihilate_mask8_zero 3 64,
      grassAnnihilate_mask8_zero 3 81,
      grassAnnihilate_mask8_zero 3 98,
      grassAnnihilate_mask8_zero 3 115,
      grassAnnihilate_mask8 3 200 192 0,
      grassAnnihilate_mask8 3 217 209 1,
      grassAnnihilate_mask8 3 234 226 1,
      grassAnnihilate_mask8 3 251 243 2,
      smul_smul, smul_zero, add_zero, zero_add]
  dsimp [fourMaskComb]
  norm_num

lemma grassGenOp4_secant_blk5_col3 (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) :
    grassGenOp4 6 (grassGenOp4 7 (toGrassmann ℂ 4 (secantCoordClass t q v))) =
      fourMaskComb (fun r => mask8 (![192, 209, 226, 243] r)) ![(secC00 v), (1/2 : ℂ) * Complex.I * (secC10 t v), (1/2 : ℂ) * Complex.I * (secC10 t v), (-1/4 : ℂ) * (secC00 v) * (q : ℂ)] := by
  rw [grassGenOp4_secant_7]
  change grassCreate 6 _ = _
  simp only [map_add, map_smul,
      grassCreate_mask8 6 128 192 0,
      grassCreate_mask8 6 145 209 2,
      grassCreate_mask8 6 162 226 2,
      grassCreate_mask8 6 179 243 4,
      grassCreate_mask8_zero 6 196,
      grassCreate_mask8_zero 6 213,
      grassCreate_mask8_zero 6 230,
      grassCreate_mask8_zero 6 247,
      smul_smul, smul_zero, add_zero]
  dsimp [fourMaskComb]
  norm_num


/-! #### Support tags and linear-algebraic rank lemmas for degree `1` and degree `2` -/

/-- Support tag for degree-`1` Grassmann vectors: unique unpaired slot `u ∈ Fin 4`. -/
def deg1SlotTag (m : BitMask 8) : Option (Fin 4) :=
  let d0 := m 0 != m 4
  let d1 := m 1 != m 5
  let d2 := m 2 != m 6
  let d3 := m 3 != m 7
  if d0 && !d1 && !d2 && !d3 then some 0
  else if !d0 && d1 && !d2 && !d3 then some 1
  else if !d0 && !d1 && d2 && !d3 then some 2
  else if !d0 && !d1 && !d2 && d3 then some 3
  else none

lemma eq_zero_of_two_by_two {a b c d x y : ℂ}
    (h1 : x * a + y * b = 0) (h2 : x * c + y * d = 0)
    (hdet : a * d - b * c ≠ 0) : x = 0 ∧ y = 0 := by
  have hx : (a * d - b * c) * x = 0 := by linear_combination d * h1 - b * h2
  have hy : (a * d - b * c) * y = 0 := by linear_combination a * h2 - c * h1
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

lemma tag_of_grassBasis {B : Type*} (tag : BitMask 8 → Option B) (b : B) (n : ℕ)
    (ht : tag (mask8 n) = some b := by decide) (c : ℂ) (m : BitMask 8)
    (hm : (c • grassBasis ℂ (mask8 n)) m ≠ 0) :
    tag m = some b := by
  by_cases h : m = mask8 n
  · subst h; exact ht
  · exfalso; apply hm; simp [grassBasis, h]

lemma tag_of_add {B : Type*} (tag : BitMask 8 → Option B) (b : B)
    (f g : GrassmannSpace ℂ 8)
    (hf : ∀ m, f m ≠ 0 → tag m = some b)
    (hg : ∀ m, g m ≠ 0 → tag m = some b)
    (m : BitMask 8) (hm : (f + g) m ≠ 0) :
    tag m = some b := by
  by_cases h1 : f m ≠ 0
  · exact hf m h1
  · push Not at h1
    have h2 : g m ≠ 0 := fun h20 => hm (by simp [h1, h20])
    exact hg m h2

lemma deg1SlotTag_op (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) (u : Fin 4) (c : Fin 2)
    (m : BitMask 8)
    (hm : grassGenOp4 (if c = 0 then Fin.castAdd 4 u else Fin.natAdd 4 u)
      (toGrassmann ℂ 4 (secantCoordClass t q v)) m ≠ 0) :
    deg1SlotTag m = some u := by
  fin_cases u <;> fin_cases c <;> dsimp at hm ⊢
  · rw [grassGenOp4_secant_0] at hm
    revert m hm
    repeat' apply tag_of_add
    all_goals intro m hm; exact tag_of_grassBasis deg1SlotTag 0 _ (by decide) _ m hm
  · rw [grassGenOp4_secant_4] at hm
    revert m hm
    repeat' apply tag_of_add
    all_goals intro m hm; exact tag_of_grassBasis deg1SlotTag 0 _ (by decide) _ m hm
  · rw [grassGenOp4_secant_1] at hm
    revert m hm
    repeat' apply tag_of_add
    all_goals intro m hm; exact tag_of_grassBasis deg1SlotTag 1 _ (by decide) _ m hm
  · rw [grassGenOp4_secant_5] at hm
    revert m hm
    repeat' apply tag_of_add
    all_goals intro m hm; exact tag_of_grassBasis deg1SlotTag 1 _ (by decide) _ m hm
  · rw [grassGenOp4_secant_2] at hm
    revert m hm
    repeat' apply tag_of_add
    all_goals intro m hm; exact tag_of_grassBasis deg1SlotTag 2 _ (by decide) _ m hm
  · rw [grassGenOp4_secant_6] at hm
    revert m hm
    repeat' apply tag_of_add
    all_goals intro m hm; exact tag_of_grassBasis deg1SlotTag 2 _ (by decide) _ m hm
  · rw [grassGenOp4_secant_3] at hm
    revert m hm
    repeat' apply tag_of_add
    all_goals intro m hm; exact tag_of_grassBasis deg1SlotTag 3 _ (by decide) _ m hm
  · rw [grassGenOp4_secant_7] at hm
    revert m hm
    repeat' apply tag_of_add
    all_goals intro m hm; exact tag_of_grassBasis deg1SlotTag 3 _ (by decide) _ m hm

lemma real_quad_pair_ne_zero {q : ℚ} (hq : 0 < q) (a₁ b₁ a₂ b₂ : ℝ)
    (hne : ¬ (a₁ = 0 ∧ b₁ = 0 ∧ a₂ = 0 ∧ b₂ = 0)) :
    ((q : ℂ) * (a₁ : ℂ) ^ 2 + (b₁ : ℂ) ^ 2 ≠ 0) ∨
      ((q : ℂ) * (a₂ : ℂ) ^ 2 + (b₂ : ℂ) ^ 2 ≠ 0) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  by_cases h1 : a₁ = 0 ∧ b₁ = 0
  · right
    have h2 : ¬ (a₂ = 0 ∧ b₂ = 0) := fun h => hne ⟨h1.1, h1.2, h.1, h.2⟩
    have hpos : 0 < (q : ℝ) * a₂ ^ 2 + b₂ ^ 2 := by
      by_cases ha : a₂ = 0
      · have hb : b₂ ≠ 0 := fun hb0 => h2 ⟨ha, hb0⟩
        have hb2 : 0 < b₂ ^ 2 := sq_pos_of_ne_zero hb
        nlinarith
      · have ha2 : 0 < a₂ ^ 2 := sq_pos_of_ne_zero ha
        have hb2 : 0 ≤ b₂ ^ 2 := sq_nonneg b₂
        nlinarith
    intro hc
    have hR : (q : ℝ) * a₂ ^ 2 + b₂ ^ 2 = 0 := by
      exact Complex.ofReal_eq_zero.mp (by push_cast; exact hc)
    linarith
  · left
    have hpos : 0 < (q : ℝ) * a₁ ^ 2 + b₁ ^ 2 := by
      by_cases ha : a₁ = 0
      · have hb : b₁ ≠ 0 := fun hb0 => h1 ⟨ha, hb0⟩
        have hb2 : 0 < b₁ ^ 2 := sq_pos_of_ne_zero hb
        nlinarith
      · have ha2 : 0 < a₁ ^ 2 := sq_pos_of_ne_zero ha
        have hb2 : 0 ≤ b₁ ^ 2 := sq_nonneg b₁
        nlinarith
    intro hc
    have hR : (q : ℝ) * a₁ ^ 2 + b₁ ^ 2 = 0 := by
      exact Complex.ofReal_eq_zero.mp (by push_cast; exact hc)
    linarith

lemma deg1_pair_linIndep {t : ℕ} {q : ℚ} (ht : 2 ≤ t) (hq : 0 < q)
    {v : Fin 4 → ℝ} (hv : v ≠ 0) (u : Fin 4) :
    LinearIndependent ℂ
      (fun c : Fin 2 =>
        grassGenOp4 (if c = 0 then Fin.castAdd 4 u else Fin.natAdd 4 u)
          (toGrassmann ℂ 4 (secantCoordClass t q v))) := by
  rw [Fintype.linearIndependent_iff]
  intro α hsum
  rw [Fin.sum_univ_two] at hsum
  have hnot0 : ¬ (v 0 + v 2 = 0 ∧ v 1 + Real.sqrt (t : ℝ) * v 3 = 0 ∧
      v 1 - Real.sqrt (t : ℝ) * v 3 = 0 ∧ -(q : ℝ) * (v 0 - v 2) = 0) := by
    intro hc
    apply hv
    apply (secC_eq_zero_iff ht hq v).mp
    exact ⟨by simp [secC00, hc.1], by simp [secC10, hc.2.1],
      by simp [secC01, hc.2.2.1], by simp [secC11, hc.2.2.2]⟩
  fin_cases u
  · change α 0 • grassGenOp4 0 _ + α 1 • grassGenOp4 4 _ = 0 at hsum
    have e0 := congrFun hsum (mask8 16)
    have e1 := congrFun hsum (mask8 50)
    have e2 := congrFun hsum (mask8 84)
    have e3 := congrFun hsum (mask8 118)
    rw [grassGenOp4_secant_0, grassGenOp4_secant_4] at e0 e1 e2 e3
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      grassBasis_mask8_self,
      grassBasis_mask8_of_ne 50 16, grassBasis_mask8_of_ne 84 16, grassBasis_mask8_of_ne 118 16,
      grassBasis_mask8_of_ne 152 16, grassBasis_mask8_of_ne 186 16, grassBasis_mask8_of_ne 220 16,
      grassBasis_mask8_of_ne 254 16,
      grassBasis_mask8_of_ne 16 50, grassBasis_mask8_of_ne 84 50, grassBasis_mask8_of_ne 118 50,
      grassBasis_mask8_of_ne 152 50, grassBasis_mask8_of_ne 186 50, grassBasis_mask8_of_ne 220 50,
      grassBasis_mask8_of_ne 254 50,
      grassBasis_mask8_of_ne 16 84, grassBasis_mask8_of_ne 50 84, grassBasis_mask8_of_ne 118 84,
      grassBasis_mask8_of_ne 152 84, grassBasis_mask8_of_ne 186 84, grassBasis_mask8_of_ne 220 84,
      grassBasis_mask8_of_ne 254 84,
      grassBasis_mask8_of_ne 16 118, grassBasis_mask8_of_ne 50 118, grassBasis_mask8_of_ne 84 118,
      grassBasis_mask8_of_ne 152 118, grassBasis_mask8_of_ne 186 118, grassBasis_mask8_of_ne 220 118,
      grassBasis_mask8_of_ne 254 118,
      mul_zero, add_zero, zero_add, mul_one] at e0 e1 e2 e3
    have hquad := real_quad_pair_ne_zero hq (v 0 + v 2) (v 1 + Real.sqrt (t : ℝ) * v 3)
      (v 1 - Real.sqrt (t : ℝ) * v 3) (-(q : ℝ) * (v 0 - v 2)) hnot0
    rcases hquad with hq1 | hq2
    · have hd : ((1 / 2 : ℂ) * Complex.I * secC10 t v) * ((-1 / 2 : ℂ) * Complex.I * secC10 t v) -
          secC00 v * ((-1 / 4 : ℂ) * secC00 v * (q : ℂ)) ≠ 0 := by
        have hid : ((1 / 2 : ℂ) * Complex.I * secC10 t v) * ((-1 / 2 : ℂ) * Complex.I * secC10 t v) -
            secC00 v * ((-1 / 4 : ℂ) * secC00 v * (q : ℂ)) =
            (1 / 4 : ℂ) * ((q : ℂ) * secC00 v ^ 2 + secC10 t v ^ 2) := by
          linear_combination -(1 / 4 : ℂ) * secC10 t v ^ 2 * Complex.I_sq
        rw [hid]; exact mul_ne_zero (by norm_num) hq1
      obtain ⟨h0, h1⟩ := eq_zero_of_two_by_two e0 e1 hd
      intro c; fin_cases c <;> assumption
    · have hd : ((1 / 4 : ℂ) * secC11 q v) * ((1 / 4 : ℂ) * secC11 q v) -
          ((-1 / 2 : ℂ) * Complex.I * secC01 t v) * ((-1 / 8 : ℂ) * Complex.I * secC01 t v * (q : ℂ)) ≠ 0 := by
        have hid : ((1 / 4 : ℂ) * secC11 q v) * ((1 / 4 : ℂ) * secC11 q v) -
            ((-1 / 2 : ℂ) * Complex.I * secC01 t v) * ((-1 / 8 : ℂ) * Complex.I * secC01 t v * (q : ℂ)) =
            (1 / 16 : ℂ) * ((q : ℂ) * secC01 t v ^ 2 + secC11 q v ^ 2) := by
          linear_combination -(1 / 16 : ℂ) * (q : ℂ) * secC01 t v ^ 2 * Complex.I_sq
        rw [hid]; exact mul_ne_zero (by norm_num) hq2
      obtain ⟨h0, h1⟩ := eq_zero_of_two_by_two e2 e3 hd
      intro c; fin_cases c <;> assumption
  · change α 0 • grassGenOp4 1 _ + α 1 • grassGenOp4 5 _ = 0 at hsum
    have e0 := congrFun hsum (mask8 32)
    have e1 := congrFun hsum (mask8 49)
    have e2 := congrFun hsum (mask8 100)
    have e3 := congrFun hsum (mask8 117)
    rw [grassGenOp4_secant_1, grassGenOp4_secant_5] at e0 e1 e2 e3
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      grassBasis_mask8_self,
      grassBasis_mask8_of_ne 49 32, grassBasis_mask8_of_ne 100 32, grassBasis_mask8_of_ne 117 32,
      grassBasis_mask8_of_ne 168 32, grassBasis_mask8_of_ne 185 32, grassBasis_mask8_of_ne 236 32,
      grassBasis_mask8_of_ne 253 32,
      grassBasis_mask8_of_ne 32 49, grassBasis_mask8_of_ne 100 49, grassBasis_mask8_of_ne 117 49,
      grassBasis_mask8_of_ne 168 49, grassBasis_mask8_of_ne 185 49, grassBasis_mask8_of_ne 236 49,
      grassBasis_mask8_of_ne 253 49,
      grassBasis_mask8_of_ne 32 100, grassBasis_mask8_of_ne 49 100, grassBasis_mask8_of_ne 117 100,
      grassBasis_mask8_of_ne 168 100, grassBasis_mask8_of_ne 185 100, grassBasis_mask8_of_ne 236 100,
      grassBasis_mask8_of_ne 253 100,
      grassBasis_mask8_of_ne 32 117, grassBasis_mask8_of_ne 49 117, grassBasis_mask8_of_ne 100 117,
      grassBasis_mask8_of_ne 168 117, grassBasis_mask8_of_ne 185 117, grassBasis_mask8_of_ne 236 117,
      grassBasis_mask8_of_ne 253 117,
      mul_zero, add_zero, zero_add, mul_one] at e0 e1 e2 e3
    have hquad := real_quad_pair_ne_zero hq (v 0 + v 2) (v 1 + Real.sqrt (t : ℝ) * v 3)
      (v 1 - Real.sqrt (t : ℝ) * v 3) (-(q : ℝ) * (v 0 - v 2)) hnot0
    rcases hquad with hq1 | hq2
    · have hd : ((1 / 2 : ℂ) * Complex.I * secC10 t v) * ((1 / 2 : ℂ) * Complex.I * secC10 t v) -
          secC00 v * ((1 / 4 : ℂ) * secC00 v * (q : ℂ)) ≠ 0 := by
        have hid : ((1 / 2 : ℂ) * Complex.I * secC10 t v) * ((1 / 2 : ℂ) * Complex.I * secC10 t v) -
            secC00 v * ((1 / 4 : ℂ) * secC00 v * (q : ℂ)) =
            (-1 / 4 : ℂ) * ((q : ℂ) * secC00 v ^ 2 + secC10 t v ^ 2) := by
          linear_combination (1 / 4 : ℂ) * secC10 t v ^ 2 * Complex.I_sq
        rw [hid]; exact mul_ne_zero (by norm_num) hq1
      obtain ⟨h0, h1⟩ := eq_zero_of_two_by_two e0 e1 hd
      intro c; fin_cases c <;> assumption
    · have hd : ((1 / 4 : ℂ) * secC11 q v) * ((-1 / 4 : ℂ) * secC11 q v) -
          ((-1 / 2 : ℂ) * Complex.I * secC01 t v) * ((1 / 8 : ℂ) * Complex.I * secC01 t v * (q : ℂ)) ≠ 0 := by
        have hid : ((1 / 4 : ℂ) * secC11 q v) * ((-1 / 4 : ℂ) * secC11 q v) -
            ((-1 / 2 : ℂ) * Complex.I * secC01 t v) * ((1 / 8 : ℂ) * Complex.I * secC01 t v * (q : ℂ)) =
            (-1 / 16 : ℂ) * ((q : ℂ) * secC01 t v ^ 2 + secC11 q v ^ 2) := by
          linear_combination (1 / 16 : ℂ) * (q : ℂ) * secC01 t v ^ 2 * Complex.I_sq
        rw [hid]; exact mul_ne_zero (by norm_num) hq2
      obtain ⟨h0, h1⟩ := eq_zero_of_two_by_two e2 e3 hd
      intro c; fin_cases c <;> assumption
  · change α 0 • grassGenOp4 2 _ + α 1 • grassGenOp4 6 _ = 0 at hsum
    have e0 := congrFun hsum (mask8 64)
    have e1 := congrFun hsum (mask8 200)
    have e2 := congrFun hsum (mask8 81)
    have e3 := congrFun hsum (mask8 217)
    rw [grassGenOp4_secant_2, grassGenOp4_secant_6] at e0 e1 e2 e3
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      grassBasis_mask8_self,
      grassBasis_mask8_of_ne 81 64, grassBasis_mask8_of_ne 98 64, grassBasis_mask8_of_ne 115 64,
      grassBasis_mask8_of_ne 200 64, grassBasis_mask8_of_ne 217 64, grassBasis_mask8_of_ne 234 64,
      grassBasis_mask8_of_ne 251 64,
      grassBasis_mask8_of_ne 64 200, grassBasis_mask8_of_ne 81 200, grassBasis_mask8_of_ne 98 200,
      grassBasis_mask8_of_ne 115 200, grassBasis_mask8_of_ne 217 200, grassBasis_mask8_of_ne 234 200,
      grassBasis_mask8_of_ne 251 200,
      grassBasis_mask8_of_ne 64 81, grassBasis_mask8_of_ne 98 81, grassBasis_mask8_of_ne 115 81,
      grassBasis_mask8_of_ne 200 81, grassBasis_mask8_of_ne 217 81, grassBasis_mask8_of_ne 234 81,
      grassBasis_mask8_of_ne 251 81,
      grassBasis_mask8_of_ne 64 217, grassBasis_mask8_of_ne 81 217, grassBasis_mask8_of_ne 98 217,
      grassBasis_mask8_of_ne 115 217, grassBasis_mask8_of_ne 200 217, grassBasis_mask8_of_ne 234 217,
      grassBasis_mask8_of_ne 251 217,
      mul_zero, add_zero, zero_add, mul_one] at e0 e1 e2 e3
    have hnot0' : ¬ (v 0 + v 2 = 0 ∧ v 1 - Real.sqrt (t : ℝ) * v 3 = 0 ∧
        v 1 + Real.sqrt (t : ℝ) * v 3 = 0 ∧ -(q : ℝ) * (v 0 - v 2) = 0) :=
      fun h => hnot0 ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
    have hquad := real_quad_pair_ne_zero hq (v 0 + v 2) (v 1 - Real.sqrt (t : ℝ) * v 3)
      (v 1 + Real.sqrt (t : ℝ) * v 3) (-(q : ℝ) * (v 0 - v 2)) hnot0'
    rcases hquad with hq1 | hq2
    · have hd : ((1 / 2 : ℂ) * Complex.I * secC01 t v) * ((-1 / 2 : ℂ) * Complex.I * secC01 t v) -
          secC00 v * ((-1 / 4 : ℂ) * secC00 v * (q : ℂ)) ≠ 0 := by
        have hid : ((1 / 2 : ℂ) * Complex.I * secC01 t v) * ((-1 / 2 : ℂ) * Complex.I * secC01 t v) -
            secC00 v * ((-1 / 4 : ℂ) * secC00 v * (q : ℂ)) =
            (1 / 4 : ℂ) * ((q : ℂ) * secC00 v ^ 2 + secC01 t v ^ 2) := by
          linear_combination -(1 / 4 : ℂ) * secC01 t v ^ 2 * Complex.I_sq
        rw [hid]; exact mul_ne_zero (by norm_num) hq1
      obtain ⟨h0, h1⟩ := eq_zero_of_two_by_two e0 e1 hd
      intro c; fin_cases c <;> assumption
    · have hd : ((-1 / 4 : ℂ) * secC11 q v) * ((-1 / 4 : ℂ) * secC11 q v) -
          ((1 / 2 : ℂ) * Complex.I * secC10 t v) * ((1 / 8 : ℂ) * Complex.I * secC10 t v * (q : ℂ)) ≠ 0 := by
        have hid : ((-1 / 4 : ℂ) * secC11 q v) * ((-1 / 4 : ℂ) * secC11 q v) -
            ((1 / 2 : ℂ) * Complex.I * secC10 t v) * ((1 / 8 : ℂ) * Complex.I * secC10 t v * (q : ℂ)) =
            (1 / 16 : ℂ) * ((q : ℂ) * secC10 t v ^ 2 + secC11 q v ^ 2) := by
          linear_combination -(1 / 16 : ℂ) * (q : ℂ) * secC10 t v ^ 2 * Complex.I_sq
        rw [hid]; exact mul_ne_zero (by norm_num) hq2
      obtain ⟨h0, h1⟩ := eq_zero_of_two_by_two e2 e3 hd
      intro c; fin_cases c <;> assumption
  · change α 0 • grassGenOp4 3 _ + α 1 • grassGenOp4 7 _ = 0 at hsum
    have e0 := congrFun hsum (mask8 128)
    have e1 := congrFun hsum (mask8 196)
    have e2 := congrFun hsum (mask8 145)
    have e3 := congrFun hsum (mask8 213)
    rw [grassGenOp4_secant_3, grassGenOp4_secant_7] at e0 e1 e2 e3
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      grassBasis_mask8_self,
      grassBasis_mask8_of_ne 145 128, grassBasis_mask8_of_ne 162 128, grassBasis_mask8_of_ne 179 128,
      grassBasis_mask8_of_ne 196 128, grassBasis_mask8_of_ne 213 128, grassBasis_mask8_of_ne 230 128,
      grassBasis_mask8_of_ne 247 128,
      grassBasis_mask8_of_ne 128 196, grassBasis_mask8_of_ne 145 196, grassBasis_mask8_of_ne 162 196,
      grassBasis_mask8_of_ne 179 196, grassBasis_mask8_of_ne 213 196, grassBasis_mask8_of_ne 230 196,
      grassBasis_mask8_of_ne 247 196,
      grassBasis_mask8_of_ne 128 145, grassBasis_mask8_of_ne 162 145, grassBasis_mask8_of_ne 179 145,
      grassBasis_mask8_of_ne 196 145, grassBasis_mask8_of_ne 213 145, grassBasis_mask8_of_ne 230 145,
      grassBasis_mask8_of_ne 247 145,
      grassBasis_mask8_of_ne 128 213, grassBasis_mask8_of_ne 145 213, grassBasis_mask8_of_ne 162 213,
      grassBasis_mask8_of_ne 179 213, grassBasis_mask8_of_ne 196 213, grassBasis_mask8_of_ne 230 213,
      grassBasis_mask8_of_ne 247 213,
      mul_zero, add_zero, zero_add, mul_one] at e0 e1 e2 e3
    have hnot0' : ¬ (v 0 + v 2 = 0 ∧ v 1 - Real.sqrt (t : ℝ) * v 3 = 0 ∧
        v 1 + Real.sqrt (t : ℝ) * v 3 = 0 ∧ -(q : ℝ) * (v 0 - v 2) = 0) :=
      fun h => hnot0 ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
    have hquad := real_quad_pair_ne_zero hq (v 0 + v 2) (v 1 - Real.sqrt (t : ℝ) * v 3)
      (v 1 + Real.sqrt (t : ℝ) * v 3) (-(q : ℝ) * (v 0 - v 2)) hnot0'
    rcases hquad with hq1 | hq2
    · have hd : ((1 / 2 : ℂ) * Complex.I * secC01 t v) * ((1 / 2 : ℂ) * Complex.I * secC01 t v) -
          secC00 v * ((1 / 4 : ℂ) * secC00 v * (q : ℂ)) ≠ 0 := by
        have hid : ((1 / 2 : ℂ) * Complex.I * secC01 t v) * ((1 / 2 : ℂ) * Complex.I * secC01 t v) -
            secC00 v * ((1 / 4 : ℂ) * secC00 v * (q : ℂ)) =
            (-1 / 4 : ℂ) * ((q : ℂ) * secC00 v ^ 2 + secC01 t v ^ 2) := by
          linear_combination (1 / 4 : ℂ) * secC01 t v ^ 2 * Complex.I_sq
        rw [hid]; exact mul_ne_zero (by norm_num) hq1
      obtain ⟨h0, h1⟩ := eq_zero_of_two_by_two e0 e1 hd
      intro c; fin_cases c <;> assumption
    · have hd : ((-1 / 4 : ℂ) * secC11 q v) * ((1 / 4 : ℂ) * secC11 q v) -
          ((1 / 2 : ℂ) * Complex.I * secC10 t v) * ((-1 / 8 : ℂ) * Complex.I * secC10 t v * (q : ℂ)) ≠ 0 := by
        have hid : ((-1 / 4 : ℂ) * secC11 q v) * ((1 / 4 : ℂ) * secC11 q v) -
            ((1 / 2 : ℂ) * Complex.I * secC10 t v) * ((-1 / 8 : ℂ) * Complex.I * secC10 t v * (q : ℂ)) =
            (-1 / 16 : ℂ) * ((q : ℂ) * secC10 t v ^ 2 + secC11 q v ^ 2) := by
          linear_combination (1 / 16 : ℂ) * (q : ℂ) * secC10 t v ^ 2 * Complex.I_sq
        rw [hid]; exact mul_ne_zero (by norm_num) hq2
      obtain ⟨h0, h1⟩ := eq_zero_of_two_by_two e2 e3 hd
      intro c; fin_cases c <;> assumption

theorem coordHochschildContractionRank_one_secant {t : ℕ} {q : ℚ}
    (ht : 2 ≤ t) (hq : 0 < q) {v : Fin 4 → ℝ} (hv : v ≠ 0) :
    coordHochschildContractionRank 1 (secantCoordClass t q v) = 8 := by
  rw [coordHochschildContractionRank_one_eq_grassSpan]
  let g := toGrassmann ℂ 4 (secantCoordClass t q v)
  let W : Fin 4 → Submodule ℂ (GrassmannSpace ℂ 8) := fun u =>
    Submodule.span ℂ (Set.range fun c : Fin 2 =>
      grassGenOp4 (if c = 0 then Fin.castAdd 4 u else Fin.natAdd 4 u) g)
  have hspan : Submodule.span ℂ (Set.range fun p : Fin 8 => grassGenOp4 p g) =
      ⨆ u : Fin 4, W u := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      by_cases hp : p.val < 4
      · let u : Fin 4 := ⟨p.val, hp⟩
        have hpu : p = Fin.castAdd 4 u := by ext; rfl
        rw [hpu]
        exact Submodule.mem_iSup_of_mem u (Submodule.subset_span ⟨0, rfl⟩)
      · let u : Fin 4 := ⟨p.val - 4, by omega⟩
        have hpu : p = Fin.natAdd 4 u := by ext; change p.val = 4 + (p.val - 4); omega
        rw [hpu]
        exact Submodule.mem_iSup_of_mem u (Submodule.subset_span ⟨1, rfl⟩)
    · rw [iSup_le_iff]
      intro u
      rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      exact Submodule.subset_span ⟨if c = 0 then Fin.castAdd 4 u else Fin.natAdd 4 u, rfl⟩
  have htag : ∀ u : Fin 4, ∀ f ∈ W u, ∀ m : BitMask 8, f m ≠ 0 → deg1SlotTag m = some u := by
    intro u f hf m hm
    refine Submodule.span_induction (p := fun h _ => ∀ m, h m ≠ 0 → deg1SlotTag m = some u)
      ?_ ?_ ?_ ?_ hf m hm
    · rintro _ ⟨c, rfl⟩ m' hm'
      exact deg1SlotTag_op t q v u c m' hm'
    · intro m' hm'; exact absurd rfl hm'
    · intro f₁ f₂ _ _ ih₁ ih₂ m' hm'
      exact tag_of_add deg1SlotTag u f₁ f₂ ih₁ ih₂ m' hm'
    · intro s f₁ _ ih m' hm'
      exact ih m' (fun h0 => hm' (by simp [h0]))
  rw [hspan, finrank_iSup_of_disjoint_support deg1SlotTag W htag]
  have hrk : ∀ u : Fin 4, Module.finrank ℂ (W u) = 2 := by
    intro u
    dsimp [W, g]
    rw [finrank_span_eq_card (deg1_pair_linIndep ht hq hv u), Fintype.card_fin]
  simp [hrk]

/-! #### Degree-`2` support tag and exact `0 / 12 / 18 / 20` stratification -/

def deg2BlockTag (m : BitMask 8) : Option (Fin 6) :=
  let d0 := m 0 != m 4
  let d1 := m 1 != m 5
  let d2 := m 2 != m 6
  let d3 := m 3 != m 7
  if d0 && d1 && !d2 && !d3 then some 0
  else if d0 && !d1 && d2 && !d3 then some 1
  else if d0 && !d1 && !d2 && d3 then some 2
  else if !d0 && d1 && d2 && !d3 then some 3
  else if !d0 && d1 && !d2 && d3 then some 4
  else if !d0 && !d1 && d2 && d3 then some 5
  else none

def diagBlockCols (q : ℚ) (x₀ y₀ x₁ y₁ : ℂ) : Fin 4 → Fin 4 → ℂ
  | 0 => ![(1 / 4 : ℂ) * x₀ * (q : ℂ), (1 / 8 : ℂ) * Complex.I * y₀ * (q : ℂ),
           (1 / 8 : ℂ) * Complex.I * y₀ * (q : ℂ), (-1 / 16 : ℂ) * x₀ * ((q : ℂ) ^ 2)]
  | 1 => ![(1 / 2 : ℂ) * Complex.I * x₁, (-1 / 4 : ℂ) * y₁,
           (-1 / 4 : ℂ) * y₁, (-1 / 8 : ℂ) * Complex.I * x₁ * (q : ℂ)]
  | 2 => ![(-1 / 2 : ℂ) * Complex.I * x₁, (1 / 4 : ℂ) * y₁,
           (1 / 4 : ℂ) * y₁, (1 / 8 : ℂ) * Complex.I * x₁ * (q : ℂ)]
  | 3 => ![x₀, (1 / 2 : ℂ) * Complex.I * y₀,
           (1 / 2 : ℂ) * Complex.I * y₀, (-1 / 4 : ℂ) * x₀ * (q : ℂ)]

lemma finrank_diagBlockCols (q : ℚ) (x₀ y₀ x₁ y₁ : ℂ) :
    ((x₀ = 0 ∧ y₀ = 0 ∧ x₁ = 0 ∧ y₁ = 0) →
      Module.finrank ℂ (Submodule.span ℂ (Set.range (diagBlockCols q x₀ y₀ x₁ y₁))) = 0) ∧
    (¬ (x₀ = 0 ∧ y₀ = 0 ∧ x₁ = 0 ∧ y₁ = 0) → x₀ * y₁ - y₀ * x₁ = 0 →
      Module.finrank ℂ (Submodule.span ℂ (Set.range (diagBlockCols q x₀ y₀ x₁ y₁))) = 1) ∧
    (x₀ * y₁ - y₀ * x₁ ≠ 0 →
      Module.finrank ℂ (Submodule.span ℂ (Set.range (diagBlockCols q x₀ y₀ x₁ y₁))) = 2) := by
  let u₀ : Fin 4 → ℂ := diagBlockCols q x₀ y₀ x₁ y₁ 3
  let u₁ : Fin 4 → ℂ := diagBlockCols q x₀ y₀ x₁ y₁ 1
  have h0 : diagBlockCols q x₀ y₀ x₁ y₁ 0 = ((q : ℂ) / 4) • u₀ := by
    ext r; fin_cases r <;> dsimp [diagBlockCols, u₀] <;> ring
  have h2 : diagBlockCols q x₀ y₀ x₁ y₁ 2 = (-1 : ℂ) • u₁ := by
    ext r; fin_cases r <;> dsimp [diagBlockCols, u₁] <;> ring
  have hspan : Submodule.span ℂ (Set.range (diagBlockCols q x₀ y₀ x₁ y₁)) =
      Submodule.span ℂ (Set.range ![u₀, u₁]) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      fin_cases c <;> dsimp
      · rw [h0]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.subset_span ⟨1, rfl⟩
      · rw [h2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.subset_span ⟨0, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      fin_cases c
      · exact Submodule.subset_span ⟨3, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hall
    rw [hspan]
    rcases hall with ⟨rfl, rfl, rfl, rfl⟩
    have hu0 : u₀ = 0 := by ext r; fin_cases r <;> simp [u₀, diagBlockCols]
    have hu1 : u₁ = 0 := by ext r; fin_cases r <;> simp [u₁, diagBlockCols]
    have hbot : Submodule.span ℂ (Set.range ![u₀, u₁]) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨c, rfl⟩; fin_cases c <;> simp [hu0, hu1]
    rw [hbot, finrank_bot]
  · intro hall hdet
    rw [hspan]
    by_cases hx0 : x₀ = 0 ∧ y₀ = 0
    · have hu0 : u₀ = 0 := by
        ext r; fin_cases r <;> simp [u₀, diagBlockCols, hx0.1, hx0.2]
      have hu1_ne : u₁ ≠ 0 := by
        intro h10
        apply hall
        have r0 := congrFun h10 0
        have r1 := congrFun h10 1
        dsimp [u₁, diagBlockCols] at r0 r1
        have hx1 : x₁ = 0 := by
          have : Complex.I * x₁ = 0 := by linear_combination 2 * r0
          exact (mul_eq_zero.mp this).resolve_left Complex.I_ne_zero
        have hy1 : y₁ = 0 := by linear_combination -4 * r1
        exact ⟨hx0.1, hx0.2, hx1, hy1⟩
      have h1span : Submodule.span ℂ (Set.range ![u₀, u₁]) = Submodule.span ℂ {u₁} := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨c, rfl⟩; fin_cases c
          · simp [hu0]
          · exact Submodule.subset_span rfl
        · rw [Submodule.span_le]; rintro _ rfl; exact Submodule.subset_span ⟨1, rfl⟩
      rw [h1span, finrank_span_singleton hu1_ne]
    · have hu0_ne : u₀ ≠ 0 := by
        intro h00
        apply hx0
        have r0 := congrFun h00 0
        have r1 := congrFun h00 1
        dsimp [u₀, diagBlockCols] at r0 r1
        have hy0 : y₀ = 0 := by
          have : Complex.I * y₀ = 0 := by linear_combination 2 * r1
          exact (mul_eq_zero.mp this).resolve_left Complex.I_ne_zero
        exact ⟨r0, hy0⟩
      have hprop : u₁ ∈ Submodule.span ℂ {u₀} := by
        by_cases hx00 : x₀ ≠ 0
        · have hy1 : y₁ = (y₀ * x₁) / x₀ := by
            rw [eq_div_iff hx00]; linear_combination hdet
          have hsc : u₁ = (((1 / 2 : ℂ) * Complex.I * x₁) / x₀) • u₀ := by
            ext r; fin_cases r <;> simp [u₀, u₁, diagBlockCols]
            · field_simp [hx00]
            · rw [hy1]; field_simp [hx00]; linear_combination -4 * (y₀ * x₁) * Complex.I_sq
            · rw [hy1]; field_simp [hx00]; linear_combination -4 * (y₀ * x₁) * Complex.I_sq
            · field_simp [hx00]; ring
          rw [hsc]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        · push Not at hx00
          have hy00 : y₀ ≠ 0 := fun hy => hx0 ⟨hx00, hy⟩
          have hx10 : x₁ = 0 := by
            have : y₀ * x₁ = 0 := by linear_combination y₁ * hx00 - hdet
            exact (mul_eq_zero.mp this).resolve_left hy00
          have hsc : u₁ = (((1 / 2 : ℂ) * Complex.I * y₁) / y₀) • u₀ := by
            ext r; fin_cases r <;> simp [u₀, u₁, diagBlockCols, hx00, hx10]
            · field_simp [hy00]; linear_combination -4 * y₁ * Complex.I_sq
            · field_simp [hy00]; linear_combination -4 * y₁ * Complex.I_sq
          rw [hsc]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have h1span : Submodule.span ℂ (Set.range ![u₀, u₁]) = Submodule.span ℂ {u₀} := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨c, rfl⟩; fin_cases c
          · exact Submodule.subset_span rfl
          · exact hprop
        · rw [Submodule.span_le]; rintro _ rfl; exact Submodule.subset_span ⟨0, rfl⟩
      rw [h1span, finrank_span_singleton hu0_ne]
  · intro hdet
    rw [hspan]
    have hli : LinearIndependent ℂ ![u₀, u₁] := by
      rw [Fintype.linearIndependent_iff]
      intro α hsum
      rw [Fin.sum_univ_two] at hsum
      have r0 := congrFun hsum 0
      have r1 := congrFun hsum 1
      dsimp [u₀, u₁, diagBlockCols] at r0 r1
      have hd : x₀ * ((-1 / 4 : ℂ) * y₁) -
          ((1 / 2 : ℂ) * Complex.I * x₁) * ((1 / 2 : ℂ) * Complex.I * y₀) ≠ 0 := by
        have hid : x₀ * ((-1 / 4 : ℂ) * y₁) -
            ((1 / 2 : ℂ) * Complex.I * x₁) * ((1 / 2 : ℂ) * Complex.I * y₀) =
            (-1 / 4 : ℂ) * (x₀ * y₁ - y₀ * x₁) := by
          linear_combination -(1 / 4 : ℂ) * y₀ * x₁ * Complex.I_sq
        rw [hid]; exact mul_ne_zero (by norm_num) hdet
      obtain ⟨h00, h11⟩ := eq_zero_of_two_by_two r0 r1 hd
      intro c; fin_cases c <;> assumption
    rw [finrank_span_eq_card hli, Fintype.card_fin]

def crossBaseCols (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℂ
  | 0 => ![(-1 / 4 : ℂ) * secC11 q v, (-1 / 8 : ℂ) * Complex.I * secC01 t v * (q : ℂ),
           (1 / 8 : ℂ) * Complex.I * secC10 t v * (q : ℂ), (1 / 16 : ℂ) * secC00 v * ((q : ℂ) ^ 2)]
  | 1 => ![(1 / 2 : ℂ) * Complex.I * secC10 t v, (-1 / 4 : ℂ) * secC00 v * (q : ℂ),
           (-1 / 4 : ℂ) * secC11 q v, (1 / 8 : ℂ) * Complex.I * secC01 t v * (q : ℂ)]
  | 2 => ![(-1 / 2 : ℂ) * Complex.I * secC01 t v, (-1 / 4 : ℂ) * secC11 q v,
           (-1 / 4 : ℂ) * secC00 v * (q : ℂ), (-1 / 8 : ℂ) * Complex.I * secC10 t v * (q : ℂ)]
  | 3 => ![secC00 v, (-1 / 2 : ℂ) * Complex.I * secC10 t v,
           (1 / 2 : ℂ) * Complex.I * secC01 t v, (-1 / 4 : ℂ) * secC11 q v]

def rowSignEquiv (s₁ s₂ s₃ : ℂ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) :
    (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x := ![x 0, s₁ * x 1, s₂ * x 2, s₃ * x 3]
  invFun x := ![x 0, s₁ * x 1, s₂ * x 2, s₃ * x 3]
  map_add' x y := by ext r; fin_cases r <;> simp <;> ring
  map_smul' c x := by ext r; fin_cases r <;> simp <;> ring
  left_inv x := by
    ext r; fin_cases r <;> simp
    · rw [← mul_assoc, ← sq, hs₁, one_mul]
    · rw [← mul_assoc, ← sq, hs₂, one_mul]
    · rw [← mul_assoc, ← sq, hs₃, one_mul]
  right_inv x := by
    ext r; fin_cases r <;> simp
    · rw [← mul_assoc, ← sq, hs₁, one_mul]
    · rw [← mul_assoc, ← sq, hs₂, one_mul]
    · rw [← mul_assoc, ← sq, hs₃, one_mul]

lemma finrank_crossBaseCols {t : ℕ} {q : ℚ} (ht : 2 ≤ t) (hq : 0 < q) (v : Fin 4 → ℝ) :
    (v = 0 → Module.finrank ℂ (Submodule.span ℂ (Set.range (crossBaseCols t q v))) = 0) ∧
    (v ≠ 0 → IsInImaginaryQuadraticPlanes v →
      Module.finrank ℂ (Submodule.span ℂ (Set.range (crossBaseCols t q v))) = 2) ∧
    (¬ IsInImaginaryQuadraticPlanes v →
      Module.finrank ℂ (Submodule.span ℂ (Set.range (crossBaseCols t q v))) = 4) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) ht
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  refine ⟨?_, ?_, ?_⟩
  · intro hv0
    subst hv0
    have hbot : Submodule.span ℂ (Set.range (crossBaseCols t q 0)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨c, rfl⟩
      ext r; fin_cases c <;> fin_cases r <;> simp [crossBaseCols, secC00, secC10, secC01, secC11]
    rw [hbot, finrank_bot]
  · intro hv0 him
    let w3 := crossBaseCols t q v 3
    let w1 := crossBaseCols t q v 1
    rcases him with ⟨hv2, hv3⟩ | ⟨hv00, hv10⟩
    · -- Case `v 2 = 0 ∧ v 3 = 0`
      have hc00 : secC00 v = (v 0 : ℂ) := by simp [secC00, hv2]
      have hc10 : secC10 t v = (v 1 : ℂ) := by simp [secC10, hv3]
      have hc01 : secC01 t v = (v 1 : ℂ) := by simp [secC01, hv3]
      have hc11 : secC11 q v = -(q : ℂ) * (v 0 : ℂ) := by simp [secC11, hv2]
      have hw0 : crossBaseCols t q v 0 = (((q : ℂ) / 4) : ℂ) • w3 := by
        ext r; fin_cases r <;> dsimp [crossBaseCols, w3] <;>
          simp only [hc00, hc10, hc01, hc11] <;> ring
      have hw2 : crossBaseCols t q v 2 = (-1 : ℂ) • w1 := by
        ext r; fin_cases r <;> dsimp [crossBaseCols, w1] <;>
          simp only [hc00, hc10, hc01, hc11] <;> ring
      have hspan : Submodule.span ℂ (Set.range (crossBaseCols t q v)) =
          Submodule.span ℂ (Set.range ![w3, w1]) := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨c, rfl⟩; fin_cases c <;> dsimp
          · rw [hw0]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
          · exact Submodule.subset_span ⟨1, rfl⟩
          · rw [hw2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
          · exact Submodule.subset_span ⟨0, rfl⟩
        · rw [Submodule.span_le]; rintro _ ⟨c, rfl⟩; fin_cases c
          · exact Submodule.subset_span ⟨3, rfl⟩
          · exact Submodule.subset_span ⟨1, rfl⟩
      have hne01 : ¬ (v 0 = 0 ∧ v 1 = 0) := by
        rintro ⟨h0, h1⟩; apply hv0; ext i; fin_cases i <;> simp [h0, h1, hv2, hv3]
      have hD : (q : ℂ) * (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 ≠ 0 := by
        have hpos : 0 < (q : ℝ) * (v 0) ^ 2 + (v 1) ^ 2 := by
          by_cases h0 : v 0 = 0
          · have h1 : v 1 ≠ 0 := fun h => hne01 ⟨h0, h⟩
            have : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero h1
            nlinarith
          · have : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero h0
            have : 0 ≤ (v 1) ^ 2 := sq_nonneg (v 1)
            nlinarith
        intro hc
        have : (q : ℝ) * (v 0) ^ 2 + (v 1) ^ 2 = 0 :=
          Complex.ofReal_eq_zero.mp (by push_cast; exact hc)
        linarith
      have hli : LinearIndependent ℂ ![w3, w1] := by
        rw [Fintype.linearIndependent_iff]
        intro α hsum; rw [Fin.sum_univ_two] at hsum
        have r0 := congrFun hsum 0
        have r1 := congrFun hsum 1
        dsimp [w3, w1, crossBaseCols] at r0 r1
        simp only [hc00, hc10] at r0 r1
        have hd : (v 0 : ℂ) * ((-1 / 4 : ℂ) * (v 0 : ℂ) * (q : ℂ)) -
            ((1 / 2 : ℂ) * Complex.I * (v 1 : ℂ)) * ((-1 / 2 : ℂ) * Complex.I * (v 1 : ℂ)) ≠ 0 := by
          have hid : (v 0 : ℂ) * ((-1 / 4 : ℂ) * (v 0 : ℂ) * (q : ℂ)) -
              ((1 / 2 : ℂ) * Complex.I * (v 1 : ℂ)) * ((-1 / 2 : ℂ) * Complex.I * (v 1 : ℂ)) =
              (-1 / 4 : ℂ) * ((q : ℂ) * (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2) := by
            linear_combination (1 / 4 : ℂ) * (v 1 : ℂ) ^ 2 * Complex.I_sq
          rw [hid]; exact mul_ne_zero (by norm_num) hD
        obtain ⟨h00, h11⟩ := eq_zero_of_two_by_two r0 r1 hd
        intro c; fin_cases c <;> assumption
      rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
    · -- Case `v 0 = 0 ∧ v 1 = 0`
      let s : ℝ := Real.sqrt (t : ℝ)
      have hc00 : secC00 v = (v 2 : ℂ) := by simp [secC00, hv00]
      have hc10 : secC10 t v = (s : ℂ) * (v 3 : ℂ) := by simp [secC10, hv10, s]
      have hc01 : secC01 t v = -((s : ℂ) * (v 3 : ℂ)) := by simp [secC01, hv10, s]
      have hc11 : secC11 q v = (q : ℂ) * (v 2 : ℂ) := by simp [secC11, hv00]
      have hw0 : crossBaseCols t q v 0 = ((-(q : ℂ) / 4) : ℂ) • w3 := by
        ext r; fin_cases r <;> dsimp [crossBaseCols, w3] <;>
          simp only [hc00, hc10, hc01, hc11] <;> ring
      have hw2 : crossBaseCols t q v 2 = w1 := by
        ext r; fin_cases r <;> dsimp [crossBaseCols, w1] <;>
          simp only [hc00, hc10, hc01, hc11] <;> ring
      have hspan : Submodule.span ℂ (Set.range (crossBaseCols t q v)) =
          Submodule.span ℂ (Set.range ![w3, w1]) := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨c, rfl⟩; fin_cases c <;> dsimp
          · rw [hw0]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
          · exact Submodule.subset_span ⟨1, rfl⟩
          · rw [hw2]; exact Submodule.subset_span ⟨1, rfl⟩
          · exact Submodule.subset_span ⟨0, rfl⟩
        · rw [Submodule.span_le]; rintro _ ⟨c, rfl⟩; fin_cases c
          · exact Submodule.subset_span ⟨3, rfl⟩
          · exact Submodule.subset_span ⟨1, rfl⟩
      have hne23 : ¬ (v 2 = 0 ∧ v 3 = 0) := by
        rintro ⟨h2, h3⟩; apply hv0; ext i; fin_cases i <;> simp [hv00, hv10, h2, h3]
      have hD : (q : ℂ) * (v 2 : ℂ) ^ 2 + ((s : ℂ) * (v 3 : ℂ)) ^ 2 ≠ 0 := by
        have hpos : 0 < (q : ℝ) * (v 2) ^ 2 + (s * v 3) ^ 2 := by
          by_cases h2 : v 2 = 0
          · have h3 : v 3 ≠ 0 := fun h => hne23 ⟨h2, h⟩
            have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
            have : 0 < (s * v 3) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hs_ne h3)
            nlinarith
          · have : 0 < (v 2) ^ 2 := sq_pos_of_ne_zero h2
            have : 0 ≤ (s * v 3) ^ 2 := sq_nonneg _
            nlinarith
        intro hc
        have : (q : ℝ) * (v 2) ^ 2 + (s * v 3) ^ 2 = 0 :=
          Complex.ofReal_eq_zero.mp (by push_cast; exact hc)
        linarith
      have hli : LinearIndependent ℂ ![w3, w1] := by
        rw [Fintype.linearIndependent_iff]
        intro α hsum; rw [Fin.sum_univ_two] at hsum
        have r0 := congrFun hsum 0
        have r1 := congrFun hsum 1
        dsimp [w3, w1, crossBaseCols] at r0 r1
        simp only [hc00, hc10] at r0 r1
        have hd : (v 2 : ℂ) * ((-1 / 4 : ℂ) * (v 2 : ℂ) * (q : ℂ)) -
            ((1 / 2 : ℂ) * Complex.I * ((s : ℂ) * (v 3 : ℂ))) *
              ((-1 / 2 : ℂ) * Complex.I * ((s : ℂ) * (v 3 : ℂ))) ≠ 0 := by
          have hid : (v 2 : ℂ) * ((-1 / 4 : ℂ) * (v 2 : ℂ) * (q : ℂ)) -
              ((1 / 2 : ℂ) * Complex.I * ((s : ℂ) * (v 3 : ℂ))) *
                ((-1 / 2 : ℂ) * Complex.I * ((s : ℂ) * (v 3 : ℂ))) =
              (-1 / 4 : ℂ) * ((q : ℂ) * (v 2 : ℂ) ^ 2 + ((s : ℂ) * (v 3 : ℂ)) ^ 2) := by
            linear_combination (1 / 4 : ℂ) * ((s : ℂ) * (v 3 : ℂ)) ^ 2 * Complex.I_sq
          rw [hid]; exact mul_ne_zero (by norm_num) hD
        obtain ⟨h00, h11⟩ := eq_zero_of_two_by_two r0 r1 hd
        intro c; fin_cases c <;> assumption
      rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  · intro him
    unfold IsInImaginaryQuadraticPlanes at him
    push Not at him
    rcases him with ⟨hne23, hne01⟩
    let s : ℝ := Real.sqrt (t : ℝ)
    have hD0 : (q : ℂ) * (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 ≠ 0 := by
      have hpos : 0 < (q : ℝ) * (v 0) ^ 2 + (v 1) ^ 2 := by
        by_cases h0 : v 0 = 0
        · have h1 : v 1 ≠ 0 := hne01 h0
          have : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero h1
          nlinarith
        · have : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero h0
          have : 0 ≤ (v 1) ^ 2 := sq_nonneg (v 1)
          nlinarith
      intro hc
      have : (q : ℝ) * (v 0) ^ 2 + (v 1) ^ 2 = 0 :=
        Complex.ofReal_eq_zero.mp (by push_cast; exact hc)
      linarith
    have hD1 : (q : ℂ) * (v 2 : ℂ) ^ 2 + ((s : ℂ) * (v 3 : ℂ)) ^ 2 ≠ 0 := by
      have hpos : 0 < (q : ℝ) * (v 2) ^ 2 + (s * v 3) ^ 2 := by
        by_cases h2 : v 2 = 0
        · have h3 : v 3 ≠ 0 := hne23 h2
          have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
          have : 0 < (s * v 3) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hs_ne h3)
          nlinarith
        · have : 0 < (v 2) ^ 2 := sq_pos_of_ne_zero h2
          have : 0 ≤ (s * v 3) ^ 2 := sq_nonneg _
          nlinarith
      intro hc
      have : (q : ℝ) * (v 2) ^ 2 + (s * v 3) ^ 2 = 0 :=
        Complex.ofReal_eq_zero.mp (by push_cast; exact hc)
      linarith
    have hli : LinearIndependent ℂ (crossBaseCols t q v) := by
      rw [Fintype.linearIndependent_iff]
      intro α hsum
      rw [Fin.sum_univ_four] at hsum
      have r0 := congrFun hsum 0
      have r1 := congrFun hsum 1
      have r2 := congrFun hsum 2
      have r3 := congrFun hsum 3
      dsimp [crossBaseCols] at r0 r1 r2 r3
      unfold secC00 secC10 secC01 secC11 at r0 r1 r2 r3
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_ratCast] at r0 r1 r2 r3
      change _ at r0 r1 r2 r3
      let uP : ℂ := (q : ℂ) * α 0 + 4 * α 3
      let vP : ℂ := 2 * Complex.I * (α 1 - α 2)
      let uM : ℂ := (q : ℂ) * α 0 - 4 * α 3
      let vM : ℂ := 2 * Complex.I * (α 1 + α 2)
      have eqP1 : (2 * (q : ℂ)) * ((v 0 : ℂ) * uP + (v 1 : ℂ) * vP) = 0 := by
        dsimp [uP, vP]; linear_combination 4 * (q : ℂ) * r0 + 16 * r3
      have eqP2 : -(v 1 : ℂ) * uP + (q : ℂ) * (v 0 : ℂ) * vP = 0 := by
        dsimp [uP, vP]; linear_combination 4 * Complex.I * (r2 - r1) - ((v 1 : ℂ) * ((q : ℂ) * α 0 + 4 * α 3)) * Complex.I_sq
      have eqP1' : (v 0 : ℂ) * uP + (v 1 : ℂ) * vP = 0 :=
        (mul_eq_zero.mp eqP1).resolve_left (mul_ne_zero two_ne_zero hqC)
      have huP : uP = 0 := by
        have hd : ((q : ℂ) * (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2) * uP = 0 := by
          linear_combination (q : ℂ) * (v 0 : ℂ) * eqP1' - (v 1 : ℂ) * eqP2
        exact (mul_eq_zero.mp hd).resolve_left hD0
      have hvP : vP = 0 := by
        have hd : ((q : ℂ) * (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2) * vP = 0 := by
          linear_combination (v 1 : ℂ) * eqP1' + (v 0 : ℂ) * eqP2
        exact (mul_eq_zero.mp hd).resolve_left hD0
      have eqM1 : (2 * (q : ℂ)) * (-(v 2 : ℂ) * uM + ((s : ℂ) * (v 3 : ℂ)) * vM) = 0 := by
        dsimp [uM, vM, s]; linear_combination 4 * (q : ℂ) * r0 - 16 * r3
      have eqM2 : ((s : ℂ) * (v 3 : ℂ)) * uM + (q : ℂ) * (v 2 : ℂ) * vM = 0 := by
        dsimp [uM, vM, s]; linear_combination -4 * Complex.I * (r1 + r2) - (-((s : ℂ) * (v 3 : ℂ)) * ((q : ℂ) * α 0 - 4 * α 3)) * Complex.I_sq
      have eqM1' : -(v 2 : ℂ) * uM + ((s : ℂ) * (v 3 : ℂ)) * vM = 0 :=
        (mul_eq_zero.mp eqM1).resolve_left (mul_ne_zero two_ne_zero hqC)
      have huM : uM = 0 := by
        have hd : ((q : ℂ) * (v 2 : ℂ) ^ 2 + ((s : ℂ) * (v 3 : ℂ)) ^ 2) * uM = 0 := by
          linear_combination ((s : ℂ) * (v 3 : ℂ)) * eqM2 - (q : ℂ) * (v 2 : ℂ) * eqM1'
        exact (mul_eq_zero.mp hd).resolve_left hD1
      have hvM : vM = 0 := by
        have hd : ((q : ℂ) * (v 2 : ℂ) ^ 2 + ((s : ℂ) * (v 3 : ℂ)) ^ 2) * vM = 0 := by
          linear_combination (v 2 : ℂ) * eqM2 + ((s : ℂ) * (v 3 : ℂ)) * eqM1'
        exact (mul_eq_zero.mp hd).resolve_left hD1
      have hα0 : α 0 = 0 := by
        have h2q : (2 * (q : ℂ)) * α 0 = 0 := by dsimp [uP, uM] at huP huM; linear_combination huP + huM
        exact (mul_eq_zero.mp h2q).resolve_left (mul_ne_zero two_ne_zero hqC)
      have hα3 : α 3 = 0 := by
        have h8 : (8 : ℂ) * α 3 = 0 := by dsimp [uP, uM] at huP huM; linear_combination huP - huM
        exact (mul_eq_zero.mp h8).resolve_left (by norm_num)
      have hα1 : α 1 = 0 := by
        have h4I : (4 * Complex.I) * α 1 = 0 := by dsimp [vP, vM] at hvP hvM; linear_combination hvP + hvM
        exact (mul_eq_zero.mp h4I).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      have hα2 : α 2 = 0 := by
        have h4I : (4 * Complex.I) * α 2 = 0 := by dsimp [vP, vM] at hvP hvM; linear_combination hvM - hvP
        exact (mul_eq_zero.mp h4I).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      intro c; fin_cases c
      · exact hα0
      · exact hα1
      · exact hα2
      · exact hα3
    rw [finrank_span_eq_card hli, Fintype.card_fin]

lemma finrank_rowSignEquiv_span (s₁ s₂ s₃ : ℂ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1)
    (w : Fin 4 → Fin 4 → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun c : Fin 4 =>
      rowSignEquiv s₁ s₂ s₃ hs₁ hs₂ hs₃ (w c))) =
    Module.finrank ℂ (Submodule.span ℂ (Set.range w)) := by
  let e := rowSignEquiv s₁ s₂ s₃ hs₁ hs₂ hs₃
  have hmap : Submodule.map e.toLinearMap (Submodule.span ℂ (Set.range w)) =
      Submodule.span ℂ (Set.range fun c : Fin 4 => e (w c)) := by
    rw [LinearMap.map_span]; congr 1; ext x; simp
  have heq := (Submodule.equivMapOfInjective e.toLinearMap e.injective
    (Submodule.span ℂ (Set.range w))).finrank_eq.symm
  rwa [hmap] at heq

def blkMask4 : Fin 6 → Fin 4 → ℕ
  | 0 => ![48, 116, 184, 252]
  | 1 => ![80, 114, 216, 250]
  | 2 => ![144, 178, 212, 246]
  | 3 => ![96, 113, 232, 249]
  | 4 => ![160, 177, 228, 245]
  | 5 => ![192, 209, 226, 243]

lemma finrank_span_blkMask4 {ι : Type*} (b : Fin 6) (w : ι → Fin 4 → ℂ) :
    Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun c : ι =>
        fourMaskComb (fun r => mask8 (blkMask4 b r)) (w c))) =
    Module.finrank ℂ (Submodule.span ℂ (Set.range w)) := by
  fin_cases b
  · exact finrank_span_fourMaskComb (blkMask4 0) (w := w)
  · exact finrank_span_fourMaskComb (blkMask4 1) (w := w)
  · exact finrank_span_fourMaskComb (blkMask4 2) (w := w)
  · exact finrank_span_fourMaskComb (blkMask4 3) (w := w)
  · exact finrank_span_fourMaskComb (blkMask4 4) (w := w)
  · exact finrank_span_fourMaskComb (blkMask4 5) (w := w)

lemma deg2BlockTag_blkMask4 (b : Fin 6) (r : Fin 4) :
    deg2BlockTag (mask8 (blkMask4 b r)) = some b := by
  fin_cases b <;> fin_cases r <;> decide

def blkColVec (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) : Fin 6 → Fin 4 → Fin 4 → ℂ
  | 0 => diagBlockCols q (secC00 v) (secC01 t v) (secC10 t v) (secC11 q v)
  | 1 => crossBaseCols t q v
  | 2 => fun c => rowSignEquiv 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
          (crossBaseCols t q v c)
  | 3 => fun c => rowSignEquiv (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num)
          (crossBaseCols t q v c)
  | 4 => fun c => rowSignEquiv (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num)
          (crossBaseCols t q v c)
  | 5 => diagBlockCols q (secC00 v) (secC10 t v) (secC01 t v) (secC11 q v)

lemma secDet_zero_iff {t : ℕ} {q : ℚ} (ht : 2 ≤ t) (v : Fin 4 → ℝ) :
    secC00 v * secC11 q v - secC01 t v * secC10 t v = 0 ↔
      (q : ℝ) * (v 0) ^ 2 + (v 1) ^ 2 = (q : ℝ) * (v 2) ^ 2 + (t : ℝ) * (v 3) ^ 2 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) ht
  have hs_sq : Real.sqrt (t : ℝ) ^ 2 = (t : ℝ) := Real.sq_sqrt (le_of_lt ht_pos)
  have hreal : secC00 v * secC11 q v - secC01 t v * secC10 t v =
      ((((q : ℝ) * (v 2) ^ 2 + (t : ℝ) * (v 3) ^ 2) -
        ((q : ℝ) * (v 0) ^ 2 + (v 1) ^ 2) : ℝ) : ℂ) := by
    have hr : (v 0 + v 2) * (-(q : ℝ) * (v 0 - v 2)) -
        (v 1 - Real.sqrt (t : ℝ) * v 3) * (v 1 + Real.sqrt (t : ℝ) * v 3) =
        ((q : ℝ) * (v 2) ^ 2 + (t : ℝ) * (v 3) ^ 2) - ((q : ℝ) * (v 0) ^ 2 + (v 1) ^ 2) := by
      linear_combination (v 3) ^ 2 * hs_sq
    unfold secC00 secC10 secC01 secC11
    rw [← hr]; push_cast; ring
  rw [hreal, Complex.ofReal_eq_zero, sub_eq_zero, eq_comm]

lemma not_imPlanes_of_ne_zero_of_normBalance {t : ℕ} {q : ℚ} (ht : 2 ≤ t) (hq : 0 < q)
    {v : Fin 4 → ℝ} (hv : v ≠ 0)
    (hbal : (q : ℝ) * (v 0) ^ 2 + (v 1) ^ 2 = (q : ℝ) * (v 2) ^ 2 + (t : ℝ) * (v 3) ^ 2) :
    ¬ IsInImaginaryQuadraticPlanes v := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) ht
  rintro (⟨h2, h3⟩ | ⟨h0, h1⟩)
  · rw [h2, h3] at hbal
    have h0 : v 0 = 0 := by
      by_contra hne
      have : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hne
      have : 0 ≤ (v 1) ^ 2 := sq_nonneg (v 1)
      nlinarith
    have h1 : v 1 = 0 := by nlinarith
    apply hv; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  · rw [h0, h1] at hbal
    have h2 : v 2 = 0 := by
      by_contra hne
      have : 0 < (v 2) ^ 2 := sq_pos_of_ne_zero hne
      have : 0 ≤ (v 3) ^ 2 := sq_nonneg (v 3)
      nlinarith
    have h3 : v 3 = 0 := by
      by_contra hne
      have : 0 < (v 3) ^ 2 := sq_pos_of_ne_zero hne
      nlinarith
    apply hv; ext i; fin_cases i <;> simp [h0, h1, h2, h3]

set_option maxHeartbeats 400000 in
/-- Exact four-stratum equivalence for `coordHochschildContractionRank 2 (secantCoordClass t q v)`
across all four Markman strata (`0 / 12 / 18 / 20`). -/
theorem coordHochschildContractionRank_two_secant_iff {t : ℕ} {q : ℚ}
    (ht : 2 ≤ t) (hq : 0 < q) (v : Fin 4 → ℝ) :
    (coordHochschildContractionRank 2 (secantCoordClass t q v) = 0 ↔ v = 0) ∧
    (coordHochschildContractionRank 2 (secantCoordClass t q v) = 12 ↔
      (v ≠ 0 ∧ IsInImaginaryQuadraticPlanes v)) ∧
    (coordHochschildContractionRank 2 (secantCoordClass t q v) = 18 ↔
      IsOnSegreNormBalanceQuadric t q v) ∧
    (coordHochschildContractionRank 2 (secantCoordClass t q v) = 20 ↔
      (¬ IsInImaginaryQuadraticPlanes v ∧ ¬ IsOnSegreNormBalanceQuadric t q v)) := by
  let g := toGrassmann ℂ 4 (secantCoordClass t q v)
  let W : Fin 6 → Submodule ℂ (GrassmannSpace ℂ 8) := fun b =>
    Submodule.span ℂ (Set.range fun c : Fin 4 =>
      fourMaskComb (fun r => mask8 (blkMask4 b r)) (blkColVec t q v b c))
  let blkOpPair : Fin 6 → Fin 4 → OrderedFinPair 8
    | 0, 0 => ⟨(0, 1), by decide⟩ | 0, 1 => ⟨(0, 5), by decide⟩ | 0, 2 => ⟨(1, 4), by decide⟩ | 0, 3 => ⟨(4, 5), by decide⟩
    | 1, 0 => ⟨(0, 2), by decide⟩ | 1, 1 => ⟨(0, 6), by decide⟩ | 1, 2 => ⟨(2, 4), by decide⟩ | 1, 3 => ⟨(4, 6), by decide⟩
    | 2, 0 => ⟨(0, 3), by decide⟩ | 2, 1 => ⟨(0, 7), by decide⟩ | 2, 2 => ⟨(3, 4), by decide⟩ | 2, 3 => ⟨(4, 7), by decide⟩
    | 3, 0 => ⟨(1, 2), by decide⟩ | 3, 1 => ⟨(1, 6), by decide⟩ | 3, 2 => ⟨(2, 5), by decide⟩ | 3, 3 => ⟨(5, 6), by decide⟩
    | 4, 0 => ⟨(1, 3), by decide⟩ | 4, 1 => ⟨(1, 7), by decide⟩ | 4, 2 => ⟨(3, 5), by decide⟩ | 4, 3 => ⟨(5, 7), by decide⟩
    | 5, 0 => ⟨(2, 3), by decide⟩ | 5, 1 => ⟨(2, 7), by decide⟩ | 5, 2 => ⟨(3, 6), by decide⟩ | 5, 3 => ⟨(6, 7), by decide⟩
  have hblk_eq : ∀ (b : Fin 6) (c : Fin 4),
      grassGenOp4 (blkOpPair b c).1.1 (grassGenOp4 (blkOpPair b c).1.2 g) =
        fourMaskComb (fun r => mask8 (blkMask4 b r)) (blkColVec t q v b c) := by
    intro b c
    fin_cases b <;> fin_cases c
    · simpa [blkOpPair, g, blkMask4, blkColVec, diagBlockCols] using grassGenOp4_secant_blk0_col0 t q v
    · simpa [blkOpPair, g, blkMask4, blkColVec, diagBlockCols] using grassGenOp4_secant_blk0_col1 t q v
    · simpa [blkOpPair, g, blkMask4, blkColVec, diagBlockCols] using grassGenOp4_secant_blk0_col2 t q v
    · simpa [blkOpPair, g, blkMask4, blkColVec, diagBlockCols] using grassGenOp4_secant_blk0_col3 t q v
    · simpa [blkOpPair, g, blkMask4, blkColVec, crossBaseCols] using grassGenOp4_secant_blk1_col0 t q v
    · simpa [blkOpPair, g, blkMask4, blkColVec, crossBaseCols] using grassGenOp4_secant_blk1_col1 t q v
    · simpa [blkOpPair, g, blkMask4, blkColVec, crossBaseCols] using grassGenOp4_secant_blk1_col2 t q v
    · simpa [blkOpPair, g, blkMask4, blkColVec, crossBaseCols] using grassGenOp4_secant_blk1_col3 t q v
    · refine (grassGenOp4_secant_blk2_col0 t q v).trans ?_
      congr 1; ext r; fin_cases r <;> (simp [blkColVec, rowSignEquiv, crossBaseCols]; try ring)
    · refine (grassGenOp4_secant_blk2_col1 t q v).trans ?_
      congr 1; ext r; fin_cases r <;> (simp [blkColVec, rowSignEquiv, crossBaseCols]; try ring)
    · refine (grassGenOp4_secant_blk2_col2 t q v).trans ?_
      congr 1; ext r; fin_cases r <;> (simp [blkColVec, rowSignEquiv, crossBaseCols]; try ring)
    · refine (grassGenOp4_secant_blk2_col3 t q v).trans ?_
      congr 1; ext r; fin_cases r <;> (simp [blkColVec, rowSignEquiv, crossBaseCols]; try ring)
    · refine (grassGenOp4_secant_blk3_col0 t q v).trans ?_
      congr 1; ext r; fin_cases r <;> (simp [blkColVec, rowSignEquiv, crossBaseCols]; try ring)
    · refine (grassGenOp4_secant_blk3_col1 t q v).trans ?_
      congr 1; ext r; fin_cases r <;> (simp [blkColVec, rowSignEquiv, crossBaseCols]; try ring)
    · refine (grassGenOp4_secant_blk3_col2 t q v).trans ?_
      congr 1; ext r; fin_cases r <;> (simp [blkColVec, rowSignEquiv, crossBaseCols]; try ring)
    · refine (grassGenOp4_secant_blk3_col3 t q v).trans ?_
      congr 1; ext r; fin_cases r <;> (simp [blkColVec, rowSignEquiv, crossBaseCols]; try ring)
    · refine (grassGenOp4_secant_blk4_col0 t q v).trans ?_
      congr 1; ext r; fin_cases r <;> (simp [blkColVec, rowSignEquiv, crossBaseCols]; try ring)
    · refine (grassGenOp4_secant_blk4_col1 t q v).trans ?_
      congr 1; ext r; fin_cases r <;> (simp [blkColVec, rowSignEquiv, crossBaseCols]; try ring)
    · refine (grassGenOp4_secant_blk4_col2 t q v).trans ?_
      congr 1; ext r; fin_cases r <;> (simp [blkColVec, rowSignEquiv, crossBaseCols]; try ring)
    · refine (grassGenOp4_secant_blk4_col3 t q v).trans ?_
      congr 1; ext r; fin_cases r <;> (simp [blkColVec, rowSignEquiv, crossBaseCols]; try ring)
    · simpa [blkOpPair, g, blkMask4, blkColVec, diagBlockCols] using grassGenOp4_secant_blk5_col0 t q v
    · simpa [blkOpPair, g, blkMask4, blkColVec, diagBlockCols] using grassGenOp4_secant_blk5_col1 t q v
    · simpa [blkOpPair, g, blkMask4, blkColVec, diagBlockCols] using grassGenOp4_secant_blk5_col2 t q v
    · simpa [blkOpPair, g, blkMask4, blkColVec, diagBlockCols] using grassGenOp4_secant_blk5_col3 t q v
  have hspan : Submodule.span ℂ (Set.range fun pq : OrderedFinPair 8 =>
      grassGenOp4 pq.1.1 (grassGenOp4 pq.1.2 g)) = ⨆ b : Fin 6, W b := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨p, r⟩, hpr⟩, rfl⟩
      fin_cases p <;> fin_cases r <;> (try exact absurd hpr (by decide)) <;> dsimp
      -- (0, 1) -> blk0 col0
      · rw [show grassGenOp4 0 (grassGenOp4 1 g) = _ from hblk_eq 0 0]
        exact Submodule.mem_iSup_of_mem 0 (Submodule.subset_span ⟨0, rfl⟩)
      -- (0, 2) -> blk1 col0
      · rw [show grassGenOp4 0 (grassGenOp4 2 g) = _ from hblk_eq 1 0]
        exact Submodule.mem_iSup_of_mem 1 (Submodule.subset_span ⟨0, rfl⟩)
      -- (0, 3) -> blk2 col0
      · rw [show grassGenOp4 0 (grassGenOp4 3 g) = _ from hblk_eq 2 0]
        exact Submodule.mem_iSup_of_mem 2 (Submodule.subset_span ⟨0, rfl⟩)
      -- (0, 4) -> diag 0 = 0
      · dsimp [g]; rw [grassGenOp4_secant_diag_0]; exact Submodule.zero_mem _
      -- (0, 5) -> blk0 col1
      · rw [show grassGenOp4 0 (grassGenOp4 5 g) = _ from hblk_eq 0 1]
        exact Submodule.mem_iSup_of_mem 0 (Submodule.subset_span ⟨1, rfl⟩)
      -- (0, 6) -> blk1 col1
      · rw [show grassGenOp4 0 (grassGenOp4 6 g) = _ from hblk_eq 1 1]
        exact Submodule.mem_iSup_of_mem 1 (Submodule.subset_span ⟨1, rfl⟩)
      -- (0, 7) -> blk2 col1
      · rw [show grassGenOp4 0 (grassGenOp4 7 g) = _ from hblk_eq 2 1]
        exact Submodule.mem_iSup_of_mem 2 (Submodule.subset_span ⟨1, rfl⟩)
      -- (1, 2) -> blk3 col0
      · rw [show grassGenOp4 1 (grassGenOp4 2 g) = _ from hblk_eq 3 0]
        exact Submodule.mem_iSup_of_mem 3 (Submodule.subset_span ⟨0, rfl⟩)
      -- (1, 3) -> blk4 col0
      · rw [show grassGenOp4 1 (grassGenOp4 3 g) = _ from hblk_eq 4 0]
        exact Submodule.mem_iSup_of_mem 4 (Submodule.subset_span ⟨0, rfl⟩)
      -- (1, 4) -> blk0 col2
      · rw [show grassGenOp4 1 (grassGenOp4 4 g) = _ from hblk_eq 0 2]
        exact Submodule.mem_iSup_of_mem 0 (Submodule.subset_span ⟨2, rfl⟩)
      -- (1, 5) -> diag 1 = 0
      · dsimp [g]; rw [grassGenOp4_secant_diag_1]; exact Submodule.zero_mem _
      -- (1, 6) -> blk3 col1
      · rw [show grassGenOp4 1 (grassGenOp4 6 g) = _ from hblk_eq 3 1]
        exact Submodule.mem_iSup_of_mem 3 (Submodule.subset_span ⟨1, rfl⟩)
      -- (1, 7) -> blk4 col1
      · rw [show grassGenOp4 1 (grassGenOp4 7 g) = _ from hblk_eq 4 1]
        exact Submodule.mem_iSup_of_mem 4 (Submodule.subset_span ⟨1, rfl⟩)
      -- (2, 3) -> blk5 col0
      · rw [show grassGenOp4 2 (grassGenOp4 3 g) = _ from hblk_eq 5 0]
        exact Submodule.mem_iSup_of_mem 5 (Submodule.subset_span ⟨0, rfl⟩)
      -- (2, 4) -> blk1 col2
      · rw [show grassGenOp4 2 (grassGenOp4 4 g) = _ from hblk_eq 1 2]
        exact Submodule.mem_iSup_of_mem 1 (Submodule.subset_span ⟨2, rfl⟩)
      -- (2, 5) -> blk3 col2
      · rw [show grassGenOp4 2 (grassGenOp4 5 g) = _ from hblk_eq 3 2]
        exact Submodule.mem_iSup_of_mem 3 (Submodule.subset_span ⟨2, rfl⟩)
      -- (2, 6) -> diag 2 = 0
      · dsimp [g]; rw [grassGenOp4_secant_diag_2]; exact Submodule.zero_mem _
      -- (2, 7) -> blk5 col1
      · rw [show grassGenOp4 2 (grassGenOp4 7 g) = _ from hblk_eq 5 1]
        exact Submodule.mem_iSup_of_mem 5 (Submodule.subset_span ⟨1, rfl⟩)
      -- (3, 4) -> blk2 col2
      · rw [show grassGenOp4 3 (grassGenOp4 4 g) = _ from hblk_eq 2 2]
        exact Submodule.mem_iSup_of_mem 2 (Submodule.subset_span ⟨2, rfl⟩)
      -- (3, 5) -> blk4 col2
      · rw [show grassGenOp4 3 (grassGenOp4 5 g) = _ from hblk_eq 4 2]
        exact Submodule.mem_iSup_of_mem 4 (Submodule.subset_span ⟨2, rfl⟩)
      -- (3, 6) -> blk5 col2
      · rw [show grassGenOp4 3 (grassGenOp4 6 g) = _ from hblk_eq 5 2]
        exact Submodule.mem_iSup_of_mem 5 (Submodule.subset_span ⟨2, rfl⟩)
      -- (3, 7) -> diag 3 = 0
      · dsimp [g]; rw [grassGenOp4_secant_diag_3]; exact Submodule.zero_mem _
      -- (4, 5) -> blk0 col3
      · rw [show grassGenOp4 4 (grassGenOp4 5 g) = _ from hblk_eq 0 3]
        exact Submodule.mem_iSup_of_mem 0 (Submodule.subset_span ⟨3, rfl⟩)
      -- (4, 6) -> blk1 col3
      · rw [show grassGenOp4 4 (grassGenOp4 6 g) = _ from hblk_eq 1 3]
        exact Submodule.mem_iSup_of_mem 1 (Submodule.subset_span ⟨3, rfl⟩)
      -- (4, 7) -> blk2 col3
      · rw [show grassGenOp4 4 (grassGenOp4 7 g) = _ from hblk_eq 2 3]
        exact Submodule.mem_iSup_of_mem 2 (Submodule.subset_span ⟨3, rfl⟩)
      -- (5, 6) -> blk3 col3
      · rw [show grassGenOp4 5 (grassGenOp4 6 g) = _ from hblk_eq 3 3]
        exact Submodule.mem_iSup_of_mem 3 (Submodule.subset_span ⟨3, rfl⟩)
      -- (5, 7) -> blk4 col3
      · rw [show grassGenOp4 5 (grassGenOp4 7 g) = _ from hblk_eq 4 3]
        exact Submodule.mem_iSup_of_mem 4 (Submodule.subset_span ⟨3, rfl⟩)
      -- (6, 7) -> blk5 col3
      · rw [show grassGenOp4 6 (grassGenOp4 7 g) = _ from hblk_eq 5 3]
        exact Submodule.mem_iSup_of_mem 5 (Submodule.subset_span ⟨3, rfl⟩)
    · rw [iSup_le_iff]
      intro b
      rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      dsimp
      rw [← hblk_eq b c]
      exact Submodule.subset_span ⟨blkOpPair b c, rfl⟩
  have htag : ∀ b : Fin 6, ∀ f ∈ W b, ∀ m : BitMask 8, f m ≠ 0 → deg2BlockTag m = some b :=
    fun b f hf m hm => span_fourMaskComb_tag deg2BlockTag b
      (fun r => mask8 (blkMask4 b r)) (deg2BlockTag_blkMask4 b) (blkColVec t q v b) f hf m hm
  have htotal : coordHochschildContractionRank 2 (secantCoordClass t q v) =
      Module.finrank ℂ (W 0) + Module.finrank ℂ (W 1) + Module.finrank ℂ (W 2) +
        Module.finrank ℂ (W 3) + Module.finrank ℂ (W 4) + Module.finrank ℂ (W 5) := by
    rw [coordHochschildContractionRank_two_eq_grassSpan]
    change Module.finrank ℂ (Submodule.span ℂ (Set.range fun pq : OrderedFinPair 8 =>
      grassGenOp4 pq.1.1 (grassGenOp4 pq.1.2 g))) = _
    rw [hspan, finrank_iSup_of_disjoint_support deg2BlockTag W htag, Fin.sum_univ_six]
  have hd0 := finrank_diagBlockCols q (secC00 v) (secC01 t v) (secC10 t v) (secC11 q v)
  have hd5 := finrank_diagBlockCols q (secC00 v) (secC10 t v) (secC01 t v) (secC11 q v)
  have hall0 : (secC00 v = 0 ∧ secC01 t v = 0 ∧ secC10 t v = 0 ∧ secC11 q v = 0) ↔ v = 0 := by
    rw [← secC_eq_zero_iff ht hq v]; tauto
  have hall5 : (secC00 v = 0 ∧ secC10 t v = 0 ∧ secC01 t v = 0 ∧ secC11 q v = 0) ↔ v = 0 :=
    secC_eq_zero_iff ht hq v
  have hdet5 : secC00 v * secC11 q v - secC10 t v * secC01 t v =
      secC00 v * secC11 q v - secC01 t v * secC10 t v := by ring
  have hW0_eq : Module.finrank ℂ (W 0) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range
        (diagBlockCols q (secC00 v) (secC01 t v) (secC10 t v) (secC11 q v)))) := by
    dsimp [W]; rw [finrank_span_blkMask4 0, blkColVec]
  have hW5_eq : Module.finrank ℂ (W 5) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range
        (diagBlockCols q (secC00 v) (secC10 t v) (secC01 t v) (secC11 q v)))) := by
    dsimp [W]; rw [finrank_span_blkMask4 5, blkColVec]
  have hcr := finrank_crossBaseCols ht hq v
  have hrk1 : Module.finrank ℂ (W 1) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range (crossBaseCols t q v))) := by
    dsimp [W]; rw [finrank_span_blkMask4 1, blkColVec]
  have hrk2 : Module.finrank ℂ (W 2) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range (crossBaseCols t q v))) := by
    dsimp [W]; rw [finrank_span_blkMask4 2, blkColVec, finrank_rowSignEquiv_span]
  have hrk3 : Module.finrank ℂ (W 3) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range (crossBaseCols t q v))) := by
    dsimp [W]; rw [finrank_span_blkMask4 3, blkColVec, finrank_rowSignEquiv_span]
  have hrk4 : Module.finrank ℂ (W 4) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range (crossBaseCols t q v))) := by
    dsimp [W]; rw [finrank_span_blkMask4 4, blkColVec, finrank_rowSignEquiv_span]
  by_cases hv0 : v = 0
  · have hc : coordHochschildContractionRank 2 (secantCoordClass t q v) = 0 := by
      rw [htotal, hW0_eq, hW5_eq, hrk1, hrk2, hrk3, hrk4,
        hd0.1 (hall0.mpr hv0), hd5.1 (hall5.mpr hv0), hcr.1 hv0]
    subst hv0
    have him : IsInImaginaryQuadraticPlanes (0 : Fin 4 → ℝ) := Or.inl ⟨rfl, rfl⟩
    have hseg : ¬ IsOnSegreNormBalanceQuadric t q (0 : Fin 4 → ℝ) := fun h => h.1 him
    rw [hc]; simp [him, hseg]
  · by_cases him : IsInImaginaryQuadraticPlanes v
    · have hnot_bal :
          ¬ ((q : ℝ) * (v 0) ^ 2 + (v 1) ^ 2 = (q : ℝ) * (v 2) ^ 2 + (t : ℝ) * (v 3) ^ 2) :=
        fun hbal => not_imPlanes_of_ne_zero_of_normBalance ht hq hv0 hbal him
      have hdet_ne : secC00 v * secC11 q v - secC01 t v * secC10 t v ≠ 0 :=
        fun hd => hnot_bal ((secDet_zero_iff ht v).mp hd)
      have hdet5_ne : secC00 v * secC11 q v - secC10 t v * secC01 t v ≠ 0 := by
        rwa [hdet5]
      have hc : coordHochschildContractionRank 2 (secantCoordClass t q v) = 12 := by
        rw [htotal, hW0_eq, hW5_eq, hrk1, hrk2, hrk3, hrk4,
          hd0.2.2 hdet_ne, hd5.2.2 hdet5_ne, hcr.2.1 hv0 him]
      have hseg : ¬ IsOnSegreNormBalanceQuadric t q v := fun h => h.1 him
      rw [hc]; simp [hv0, him, hseg]
    · by_cases hbal :
          (q : ℝ) * (v 0) ^ 2 + (v 1) ^ 2 = (q : ℝ) * (v 2) ^ 2 + (t : ℝ) * (v 3) ^ 2
      · have hseg : IsOnSegreNormBalanceQuadric t q v := ⟨him, hbal⟩
        have hdet0 : secC00 v * secC11 q v - secC01 t v * secC10 t v = 0 :=
          (secDet_zero_iff ht v).mpr hbal
        have hdet5_0 : secC00 v * secC11 q v - secC10 t v * secC01 t v = 0 := by
          rwa [hdet5]
        have hc : coordHochschildContractionRank 2 (secantCoordClass t q v) = 18 := by
          rw [htotal, hW0_eq, hW5_eq, hrk1, hrk2, hrk3, hrk4,
            hd0.2.1 (fun h => hv0 (hall0.mp h)) hdet0,
            hd5.2.1 (fun h => hv0 (hall5.mp h)) hdet5_0,
            hcr.2.2 him]
        rw [hc]; simp [hv0, him, hseg]
      · have hseg : ¬ IsOnSegreNormBalanceQuadric t q v := fun h => hbal h.2
        have hdet_ne : secC00 v * secC11 q v - secC01 t v * secC10 t v ≠ 0 :=
          fun hd => hbal ((secDet_zero_iff ht v).mp hd)
        have hdet5_ne : secC00 v * secC11 q v - secC10 t v * secC01 t v ≠ 0 := by
          rwa [hdet5]
        have hc : coordHochschildContractionRank 2 (secantCoordClass t q v) = 20 := by
          rw [htotal, hW0_eq, hW5_eq, hrk1, hrk2, hrk3, hrk4,
            hd0.2.2 hdet_ne, hd5.2.2 hdet5_ne, hcr.2.2 him]
        rw [hc]; simp [hv0, him, hseg]

end FourfoldHochschildRanks

/-! ### 4. Proof of `Claim.markmanRealMultSecantHochschildClassification` -/

theorem markmanRealMultSecantHochschildClassification_proof :
    Claim.markmanRealMultSecantHochschildClassification := by
  intro t q ht hnsq hq
  refine ⟨exists_polarized_real_mult_witness t ht hnsq, ?_⟩
  intro V _ _ _ _ _ L _ _ R Φ ⟨M⟩ hRM
  obtain ⟨B, hEig0, hEig1, hEig2, hEig3, hB, _, _, _⟩ :=
    exists_rm_orthonormal_eigenbasis L R M Φ hRM
  have hEig : ∀ i : Fin 4,
      Φ (B i) = (if i.val < 2 then (Real.sqrt (t : ℝ) : ℂ) else -(Real.sqrt (t : ℝ) : ℂ)) • B i := by
    intro i
    fin_cases i
    · simpa using hEig0
    · simpa using hEig1
    · simpa [neg_smul] using hEig2
    · simpa [neg_smul] using hEig3
  have hSec : ∀ v : Fin 4 → ℝ,
      markmanSecantClass L R t Φ q v = coordDolbeaultEquiv L B (secantCoordClass t q v) :=
    markmanSecantClass_coord L R t Φ q hRM B hB hEig
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Basis independence `γ(v) = 0 ↔ v = 0`
    intro v
    rw [hSec v, ← map_zero (coordDolbeaultEquiv L B),
      (coordDolbeaultEquiv L B).injective.eq_iff]
    exact secantCoordClass_eq_zero_iff ht hq v
  · -- (2) Universal degree-`1` Hochschild injectivity & rank `8`
    intro v hv
    have hrk1 : torusHochschildContractionRank L 1 (markmanSecantClass L R t Φ q v) = 8 := by
      rw [hSec v, torusHochschildContractionRank_eq_coord L B 1]
      exact coordHochschildContractionRank_one_secant ht hq hv
    exact ⟨torusHochschildContraction_one_injective_of_rank L B _ hrk1, hrk1⟩
  · -- (3) Exact four-stratum degree-`2` Hochschild rank classification `0 / 12 / 18 / 20`
    intro v
    rw [hSec v, torusHochschildContractionRank_eq_coord L B 2]
    exact coordHochschildContractionRank_two_secant_iff ht hq v
  · -- (4) Rational secant witnesses for `{0, 12, 18, 20}`
    intro k hk
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    rcases hk with rfl | rfl | rfl | hk20
    · refine ⟨![0, 0, 0, 0], ?_⟩
      unfold markmanRatSecantClass
      rw [hSec, torusHochschildContractionRank_eq_coord L B 2,
        (coordHochschildContractionRank_two_secant_iff ht hq _).1]
      ext i; fin_cases i <;> simp
    · refine ⟨![1, 0, 0, 0], ?_⟩
      unfold markmanRatSecantClass
      rw [hSec, torusHochschildContractionRank_eq_coord L B 2,
        (coordHochschildContractionRank_two_secant_iff ht hq _).2.1]
      refine ⟨?_, Or.inl ⟨by simp, by simp⟩⟩
      intro h0; have := congrFun h0 0; norm_num at this
    · refine ⟨![1, 0, -1, 0], ?_⟩
      unfold markmanRatSecantClass
      rw [hSec, torusHochschildContractionRank_eq_coord L B 2,
        (coordHochschildContractionRank_two_secant_iff ht hq _).2.2.1]
      refine ⟨?_, by simp⟩
      rintro (⟨h2, _⟩ | ⟨h0, _⟩)
      · norm_num at h2
      · norm_num at h0
    · have hk_eq : k = 20 := by simpa using hk20
      subst hk_eq
      refine ⟨![2, 0, 1, 0], ?_⟩
      unfold markmanRatSecantClass
      rw [hSec, torusHochschildContractionRank_eq_coord L B 2,
        (coordHochschildContractionRank_two_secant_iff ht hq _).2.2.2]
      refine ⟨?_, ?_⟩
      · rintro (⟨h2, _⟩ | ⟨h0, _⟩)
        · norm_num at h2
        · norm_num at h0
      · rintro ⟨_, hbal⟩
        have h2val : (![ (2 : ℚ), 0, 1, 0 ] : Fin 4 → ℚ) 2 = 1 := rfl
        have h3val : (![ (2 : ℚ), 0, 1, 0 ] : Fin 4 → ℚ) 3 = 0 := rfl
        have h0val : (![ (2 : ℚ), 0, 1, 0 ] : Fin 4 → ℚ) 0 = 2 := rfl
        have h1val : (![ (2 : ℚ), 0, 1, 0 ] : Fin 4 → ℚ) 1 = 0 := rfl
        dsimp only at hbal
        rw [h0val, h1val, h2val, h3val] at hbal
        push_cast at hbal
        nlinarith
  · -- (5) Appell–Humbert realization of rational RM `(1, 1)` classes
    exact appellHumbert_realizes_rmRatOneOnePlane L R Φ hRM
  · -- (6) Arbitrary-rank Appell–Humbert / semihomogeneous bundle exclusion
    intro m r δ hr hδ
    exact bundle_sum_not_mem_markmanSecantSet L R t Φ q hq hRM B hB hEig m r δ hr hδ

end
end TruthMines.Results.MarkmanWeilSecantHochschild
