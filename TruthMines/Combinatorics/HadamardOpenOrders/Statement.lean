module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.FinCases

/-!
# Statements for Signed Automorphisms and Orbit Frames of Open Hadamard Orders

Defines Hadamard matrices, signed permutations `SignedPerm`, signed automorphisms, fixed-point
counts, candidate prime spectra, odd orbit frames, block-circulant Hadamard lifts, `4 × 4` odd
frames, the Hurwitz order-`44` frame and quaternion right-multiplication units, and the four
settled claims.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Combinatorics.HadamardOpenOrders

/-- A matrix over `ℤ` has entries in `{1, -1}`. -/
def IsPmOneMatrix {m n : Type*} (M : Matrix m n ℤ) : Prop :=
  ∀ i j, M i j = 1 ∨ M i j = -1

/-- A real Hadamard matrix of order `n` is a `{±1}`-matrix `H` satisfying `H * Hᵀ = n • I_n`. -/
def IsHadamardMatrix (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsPmOneMatrix H ∧ H * H.transpose = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- A signed permutation of `Fin n`, acting as a monomial `{0, ±1}` matrix. -/
@[ext]
structure SignedPerm (n : ℕ) where
  perm : Equiv.Perm (Fin n)
  sign : Fin n → ℤ
  sign_pm : ∀ i, sign i = 1 ∨ sign i = -1

namespace SignedPerm

instance {n : ℕ} : One (SignedPerm n) where
  one := ⟨1, fun _ => 1, fun _ => Or.inl rfl⟩

instance {n : ℕ} : Mul (SignedPerm n) where
  mul g₁ g₂ :=
    ⟨g₁.perm * g₂.perm, fun i => g₁.sign i * g₂.sign (g₁.perm.symm i),
      fun i => by
        rcases g₁.sign_pm i with h₁ | h₁ <;>
          rcases g₂.sign_pm (g₁.perm.symm i) with h₂ | h₂ <;> simp [h₁, h₂]⟩

instance {n : ℕ} : Inv (SignedPerm n) where
  inv g := ⟨g.perm⁻¹, fun i => g.sign (g.perm i), fun _ => g.sign_pm _⟩

instance {n : ℕ} : Group (SignedPerm n) where
  mul_assoc a b c := SignedPerm.ext (mul_assoc a.perm b.perm c.perm) (funext fun i => by
    change a.sign i * b.sign (a.perm.symm i) * c.sign ((a.perm * b.perm).symm i) =
      a.sign i * (b.sign (a.perm.symm i) * c.sign (b.perm.symm (a.perm.symm i)))
    simp [Equiv.Perm.mul_def, mul_assoc])
  one_mul a := SignedPerm.ext (one_mul a.perm) (funext fun i => by
    change (1 : ℤ) * a.sign ((1 : Equiv.Perm (Fin n)).symm i) = a.sign i
    simp [Equiv.Perm.one_def])
  mul_one a := SignedPerm.ext (mul_one a.perm) (funext fun i => by
    change a.sign i * (1 : ℤ) = a.sign i
    simp)
  inv_mul_cancel a := SignedPerm.ext (inv_mul_cancel a.perm) (funext fun i => by
    change a.sign (a.perm i) * a.sign ((a.perm⁻¹).symm i) = 1
    simp only [Equiv.Perm.inv_def, Equiv.symm_symm]
    rcases a.sign_pm (a.perm i) with h | h <;> simp [h])

/-- Monomial `{0, ±1}` matrix representation of a signed permutation. -/
def toMatrix {n : ℕ} (g : SignedPerm n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if j = g.perm.symm i then g.sign i else 0

end SignedPerm

/-- `(R, C)` is a signed automorphism of `H` when `R.toMatrix * H = H * C.toMatrix`. -/
def IsSignedAutomorphism {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (R C : SignedPerm n) : Prop :=
  R.toMatrix * H = H * C.toMatrix

/-- Fixed-point `Finset` of a permutation on `Fin n`. -/
def fixedPointFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => σ x = x)

/-- Fixed-point count of a permutation on `Fin n`. -/
def fixedPointCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (fixedPointFinset σ).card

/-- The `19` odd primes surviving the prime-automorphism obstructions at the smallest open Hadamard
order `2676 = 4 × 3 × 223`. -/
def order2676CandidateOddPrimes : Finset ℕ :=
  {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 83, 107, 167, 191, 223}

/-- `IsOddOrbitFrame t m A` asserts that `A` is a `t × t` matrix of odd integers satisfying
`A * Aᵀ = (t * m) • I_t`. -/
def IsOddOrbitFrame (t m : ℕ) (A : Matrix (Fin t) (Fin t) ℤ) : Prop :=
  (∀ i j : Fin t, Odd (A i j)) ∧
  A * A.transpose = ((t * m : ℕ) : ℤ) • (1 : Matrix (Fin t) (Fin t) ℤ)

/-- A `t × t` family of length-`p` `{±1}` cyclic blocks `B` lifting `A`. -/
def IsBlockCirculantHadamardLift (t p : ℕ) (hp : 0 < p)
    (A : Matrix (Fin t) (Fin t) ℤ) (B : Fin t → Fin t → Fin p → ℤ) : Prop :=
  (∀ i j : Fin t, ∀ x : Fin p, B i j x = 1 ∨ B i j x = -1) ∧
  (∀ i j : Fin t, ∑ x : Fin p, B i j x = A i j) ∧
  (∀ (i j : Fin t) (d : Fin p),
    (∑ k : Fin t, ∑ x : Fin p,
      B i k x * B j k ⟨(x.1 + d.1) % p, Nat.mod_lt _ hp⟩) =
    if i = j ∧ d.1 = 0 then ((t * p : ℕ) : ℤ) else 0)

/-- A `4 × 4` integer matrix `A` is a `4 × 4` odd frame of scale `4 * p` when every entry is odd
and `A * Aᵀ = (4 * p) • I_4`. -/
def IsFourOddFrame (p : ℕ) (A : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  (∀ i j : Fin 4, Odd (A i j)) ∧
  A * A.transpose = ((4 * p : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)

/-- Explicit Hurwitz odd frame `L(5, 3, 3, 1)` of scale `4 × 11 = 44`. -/
def hurwitzFrameOrder44 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![5, -3, -3, -1;
     3,  5, -1,  3;
     3,  1,  5, -3;
     1, -3,  3,  5]

/-- The `8` right-multiplication quaternion units `{±1, ±i, ±j, ±k}` in `SignedPerm 4`. -/
def quaternionRightUnit : Fin 8 → SignedPerm 4
  | 0 => ⟨1, fun _ => 1, fun _ => Or.inl rfl⟩
  | 1 => ⟨1, fun _ => -1, fun _ => Or.inr rfl⟩
  | 2 => ⟨Equiv.swap 0 1 * Equiv.swap 2 3, ![-1, 1, 1, -1],
      fun i => by fin_cases i <;> simp⟩
  | 3 => ⟨Equiv.swap 0 1 * Equiv.swap 2 3, ![1, -1, -1, 1],
      fun i => by fin_cases i <;> simp⟩
  | 4 => ⟨Equiv.swap 0 2 * Equiv.swap 1 3, ![-1, -1, 1, 1],
      fun i => by fin_cases i <;> simp⟩
  | 5 => ⟨Equiv.swap 0 2 * Equiv.swap 1 3, ![1, 1, -1, -1],
      fun i => by fin_cases i <;> simp⟩
  | 6 => ⟨Equiv.swap 0 3 * Equiv.swap 1 2, ![-1, 1, -1, 1],
      fun i => by fin_cases i <;> simp⟩
  | 7 => ⟨Equiv.swap 0 3 * Equiv.swap 1 2, ![1, -1, 1, -1],
      fun i => by fin_cases i <;> simp⟩

/-- **Order-`2676` Prime-`223` Block-Circulant Orbit-Frame Lift Property**. -/
def Order2676Prime223OrbitLiftExists : Prop :=
  ∃ (A : Matrix (Fin 12) (Fin 12) ℤ) (B : Fin 12 → Fin 12 → Fin 223 → ℤ),
    IsOddOrbitFrame 12 223 A ∧ IsBlockCirculantHadamardLift 12 223 (by decide) A B

/-- **Order-`2676` Twelve-by-Twelve Odd Orbit Frame Theorem**. -/
def OddOrbitFrameOrder2676Exists : Prop :=
  ∃ A : Matrix (Fin 12) (Fin 12) ℤ,
    (∀ i j : Fin 12, Odd (A i j)) ∧
    A * A.transpose = (2676 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ)

def Claim.oddOrbitFrameOrder2676Exists_proved : Prop :=
  OddOrbitFrameOrder2676Exists

/-- **Odd-Prime Signed Automorphism Candidate Superset and Block-Circulant Lift Equivalence at Order `2676`**. -/
def Order2676PrimeAutomorphismSpectrumTheorem : Prop :=
  (∀ (H : Matrix (Fin 2676) (Fin 2676) ℤ),
    IsHadamardMatrix 2676 H →
    ∀ (q : ℕ) (R C : SignedPerm 2676),
      Nat.Prime q → Odd q → IsSignedAutomorphism H R C →
      R ^ q = 1 → C ^ q = 1 → (R ≠ 1 ∨ C ≠ 1) →
      q ∈ order2676CandidateOddPrimes ∧
      q ≤ 223 ∧
      (47 < q → (q, fixedPointCount R.perm) ∈
        ({(83, 20), (107, 1), (167, 4), (191, 2), (223, 0)} : Finset (ℕ × ℕ)))) ∧
  ((∃ (H : Matrix (Fin 2676) (Fin 2676) ℤ) (R C : SignedPerm 2676),
      IsHadamardMatrix 2676 H ∧ IsSignedAutomorphism H R C ∧
      R ^ 223 = 1 ∧ C ^ 223 = 1 ∧ (R ≠ 1 ∨ C ≠ 1)) ↔
    Order2676Prime223OrbitLiftExists)

def Claim.order2676PrimeAutomorphismSpectrumTheorem_proved : Prop :=
  Order2676PrimeAutomorphismSpectrumTheorem

/-- **Unconditional Forbidden Sylow-Normalizer Primes at Open Hadamard Orders `2676`, `2876`, `4460`, `3788`, and `5308`**. -/
def OpenHadamardOrdersForbiddenSylowNormalizersTheorem : Prop :=
  (∀ (m : ℕ) (H : Matrix (Fin 2676) (Fin 2676) ℤ) (RP CP RL CL : SignedPerm 2676),
    IsHadamardMatrix 2676 H →
    IsSignedAutomorphism H RP CP → IsSignedAutomorphism H RL CL →
    RP ^ 223 = 1 → CP ^ 223 = 1 → (RP ≠ 1 ∨ CP ≠ 1) →
    RL ^ 37 = 1 → CL ^ 37 = 1 → (RL ≠ 1 ∨ CL ≠ 1) →
    RL * RP * RL⁻¹ = RP ^ m → CL * CP * CL⁻¹ ≠ CP ^ m) ∧
  (∀ (m : ℕ) (H : Matrix (Fin 2876) (Fin 2876) ℤ) (RP CP RL CL : SignedPerm 2876),
    IsHadamardMatrix 2876 H →
    IsSignedAutomorphism H RP CP → IsSignedAutomorphism H RL CL →
    RP ^ 719 = 1 → CP ^ 719 = 1 → (RP ≠ 1 ∨ CP ≠ 1) →
    RL ^ 359 = 1 → CL ^ 359 = 1 → (RL ≠ 1 ∨ CL ≠ 1) →
    RL * RP * RL⁻¹ = RP ^ m → CL * CP * CL⁻¹ ≠ CP ^ m) ∧
  (∀ (m : ℕ) (H : Matrix (Fin 4460) (Fin 4460) ℤ) (RP CP RL CL : SignedPerm 4460),
    IsHadamardMatrix 4460 H →
    IsSignedAutomorphism H RP CP → IsSignedAutomorphism H RL CL →
    RP ^ 223 = 1 → CP ^ 223 = 1 → (RP ≠ 1 ∨ CP ≠ 1) →
    RL ^ 37 = 1 → CL ^ 37 = 1 → (RL ≠ 1 ∨ CL ≠ 1) →
    RL * RP * RL⁻¹ = RP ^ m → CL * CP * CL⁻¹ ≠ CP ^ m) ∧
  (∀ (m : ℕ) (H : Matrix (Fin 3788) (Fin 3788) ℤ) (RP CP RL CL : SignedPerm 3788),
    IsHadamardMatrix 3788 H →
    IsSignedAutomorphism H RP CP → IsSignedAutomorphism H RL CL →
    RP ^ 947 = 1 → CP ^ 947 = 1 → (RP ≠ 1 ∨ CP ≠ 1) →
    RL ^ 11 = 1 → CL ^ 11 = 1 → (RL ≠ 1 ∨ CL ≠ 1) →
    RL * RP * RL⁻¹ = RP ^ m → CL * CP * CL⁻¹ ≠ CP ^ m) ∧
  (∀ (ℓ m : ℕ) (H : Matrix (Fin 5308) (Fin 5308) ℤ) (RP CP RL CL : SignedPerm 5308),
    (ℓ = 13 ∨ ℓ = 17) → IsHadamardMatrix 5308 H →
    IsSignedAutomorphism H RP CP → IsSignedAutomorphism H RL CL →
    RP ^ 1327 = 1 → CP ^ 1327 = 1 → (RP ≠ 1 ∨ CP ≠ 1) →
    RL ^ ℓ = 1 → CL ^ ℓ = 1 → (RL ≠ 1 ∨ CL ≠ 1) →
    RL * RP * RL⁻¹ = RP ^ m → CL * CP * CL⁻¹ ≠ CP ^ m)

def Claim.openHadamardOrdersForbiddenSylowNormalizersTheorem_proved : Prop :=
  OpenHadamardOrdersForbiddenSylowNormalizersTheorem

/-- **Sharp `2`-Group Stabilizer Bound `8` for `4 × 4` Odd Frames at `p ≡ 11 (mod 12)`**. -/
def FourOddFrameStabilizerSharpBoundEightTheorem : Prop :=
  (∀ (p : ℕ) (A : Matrix (Fin 4) (Fin 4) ℤ) (S : Finset (SignedPerm 4 × SignedPerm 4)),
    p % 12 = 11 → IsFourOddFrame p A →
    (∀ P ∈ S, P.1.toMatrix * A = A * P.2.toMatrix) → S.card ≤ 8) ∧
  (∀ (p : ℕ) (A : Matrix (Fin 4) (Fin 4) ℤ) (U V : SignedPerm 4) (k : ℕ),
    p % 12 = 11 → IsFourOddFrame p A →
    U.toMatrix * A = A * V.toMatrix → Odd k → (U ^ k = 1 ∨ V ^ k = 1) → U = 1 ∧ V = 1) ∧
  (IsFourOddFrame 11 hurwitzFrameOrder44 ∧
    (∀ k : Fin 8,
      (quaternionRightUnit k).toMatrix * hurwitzFrameOrder44 =
        hurwitzFrameOrder44 * (quaternionRightUnit k).toMatrix) ∧
    Function.Injective (fun k : Fin 8 => (quaternionRightUnit k, quaternionRightUnit k)))

def Claim.fourOddFrameStabilizerSharpBoundEightTheorem_proved : Prop :=
  FourOddFrameStabilizerSharpBoundEightTheorem

end TruthMines.Combinatorics.HadamardOpenOrders
