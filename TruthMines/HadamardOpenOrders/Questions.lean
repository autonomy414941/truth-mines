import TruthMines.Frontier
import TruthMines.HadamardOpenOrders.SignedAutomorphisms
import TruthMines.HadamardOpenOrders.NormalizerObstructions
import TruthMines.HadamardOpenOrders.OrbitFrameLift

/-!
# Named Questions and Frontier for Open Hadamard Orders

This module registers the formally settled prime-automorphism candidate-superset, block-circulant
orbit-lift equivalence, explicit Paley-quaternion odd orbit frame, unconditional Sylow-normalizer,
and odd-frame stabilizer theorems for open orders of the Hadamard conjecture, together with the
open existence questions at the smallest unresolved order `2676 = 4 × 669 = 12 × 223`
(as of December 2026; see Egan, Kotsireas, London, and Ó Catháin, `arXiv:2610.27175v2`, and
Hanson, `doi:10.5281/zenodo.24761030`):

* **Settled questions**:
  - `OddOrbitFrameOrder2676Exists`: resolves positively the existence of a `12 × 12` all-odd
    integer matrix `A` satisfying `A * Aᵀ = 2676 • I₁₂`, explicitly constructed as
    `A = diag(Q, Q, Q) * H₁₂` from the norm-`223` quaternion matrix `Q = L(14, 5, 1, 1)`
    (`Q * Qᵀ = 223 • I₄`, odd row sums) and the Paley order-`12` Hadamard matrix `H₁₂`
    (Paley 1933; note that an odd orbit frame alone does not construct a `{±1}` Hadamard matrix of
    order `2676` unless it admits a `{±1}` block-circulant lift).
  - `Order2676PrimeAutomorphismSpectrumTheorem`: builds on classical prime-automorphism fixed-point
    and orbit-matrix methods (Hughes 1957, Aschbacher 1971, Tonchev 1983/1985) together with the
    universal orbit-dominance/mod-`8` and split-orthogonality obstructions to eliminate `367` of the
    `386` odd primes `≤ 2676` and every prime `q > 223` from the signed automorphism group of any
    order-`2676` Hadamard matrix, establishing the `19`-prime candidate superset
    `order2676CandidateOddPrimes` (restricting `q > 47` to `{83, 107, 167, 191, 223}`) and proving
    the exact equivalence between existence of an order-`2676` Hadamard matrix with a nontrivial
    order-`223` signed automorphism and `Order2676Prime223OrbitLiftExists`.
  - `OpenHadamardOrdersForbiddenSylowNormalizersTheorem`: establishes **unconditional** nonexistence
    (for every exponent `m : ℕ`, covering both centralizing `C_p × C_ℓ` and non-centralizing
    metacyclic `C_p ⋊ C_ℓ` subgroups) of nontrivial order-`37` normalizers of an order-`223` signed
    automorphism at `2676 = 12 × 223` and `4460 = 20 × 223`, order-`359` normalizers of an
    order-`719` signed automorphism at `2876 = 4 × 719`, order-`11` normalizers of an order-`947`
    signed automorphism at `3788 = 4 × 947`, and order-`13` or order-`17` normalizers of an
    order-`1327` signed automorphism at `5308 = 4 × 1327`.
  - `FourOddFrameStabilizerSharpBoundEightTheorem`: proves the universal sharp `2`-group upper
    bound `8` (and triviality of every odd-order stabilizer element) on the two-sided
    signed-permutation stabilizer of any `4 × 4` odd integer frame `A` of scale `4 * p` whenever
    `p ≡ 11 (mod 12)`, together with attainment of `8` by the Hurwitz quaternion frame at
    `p = 11` (`n = 44`).
* **Open next questions**:
  - `HadamardMatrixOrder2676Exists`: existence of a Hadamard matrix at the smallest unresolved
    order `2676 = 4 × 669 = 12 × 223`.
  - `Order2676Prime223OrbitLiftExists`: existence of a `12 × 12` all-odd integer orbit frame `A`
    (`A * Aᵀ = 2676 • I₁₂`) that lifts to a compatible `12 × 12` length-`223` `{±1}`
    block-circulant Hadamard family `B` (equivalently, existence of an order-`2676` Hadamard matrix
    admitting a nontrivial order-`223` signed automorphism).
-/

set_option autoImplicit false

namespace TruthMines.HadamardOpenOrders

/-! ## Open frontier questions -/

/-- **Smallest Open Hadamard Order Question (`n = 2676`):**
Does there exist a `{±1}` Hadamard matrix of order `2676 = 4 × 669 = 12 × 223`, the smallest
unresolved order of the Hadamard conjecture following the 2026 constructions through order `2396`? -/
@[open_question, search_keys "Hadamard conjecture" "Hadamard matrix of order 2676" "smallest open order 2676" "2610.27175" "12 * 223"]
def HadamardMatrixOrder2676Exists : Prop :=
  ∃ H : Matrix (Fin 2676) (Fin 2676) ℤ, IsHadamardMatrix 2676 H

/-- **Order-`2676` Prime-`223` Block-Circulant Orbit-Frame Lift Question:**
Does there exist a `12 × 12` all-odd integer orbit frame `A` (`A * Aᵀ = 2676 • I₁₂`) together with
a `12 × 12` family of length-`223` `{±1}` cyclic blocks `B` lifting `A` (`∑_x B_{i,j}(x) = A_{i,j}`)
whose periodic row cross-correlations vanish off `(i = j, d = 0)` — equivalently (by
`order2676_prime223_automorphism_iff_orbitLift`), does there exist an order-`2676` Hadamard matrix
admitting a nontrivial signed automorphism of prime order `223`? -/
@[open_question, search_keys "Hadamard matrix of order 2676" "prime automorphism 223" "orbit matrix lift" "block-circulant Hadamard" "2610.27175"]
def Order2676Prime223OrbitLiftExists : Prop :=
  ∃ (A : Matrix (Fin 12) (Fin 12) ℤ) (B : Fin 12 → Fin 12 → Fin 223 → ℤ),
    IsOddOrbitFrame 12 223 A ∧ IsBlockCirculantHadamardLift 12 223 (by decide) A B

/-! ## Settled questions -/

/-- **Order-`2676` Twelve-by-Twelve Odd Orbit Frame Theorem:**
There exists a `12 × 12` matrix `A` of odd integers satisfying `A * Aᵀ = 2676 • I₁₂`, explicitly
realized by `A = diag(Q, Q, Q) * H₁₂` where `Q = L(14, 5, 1, 1)` satisfies `Q * Qᵀ = 223 • I₄`
with odd row sums and `H₁₂` is the Paley order-`12` Hadamard matrix. -/
@[open_question, search_keys "Hadamard matrix" "odd integer matrix" "orbit matrix" "2676" "Paley construction"]
def OddOrbitFrameOrder2676Exists : Prop :=
  ∃ A : Matrix (Fin 12) (Fin 12) ℤ,
    (∀ i j : Fin 12, Odd (A i j)) ∧
    A * A.transpose = (2676 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ)

/-- Unconditional formal proof of `OddOrbitFrameOrder2676Exists` via
`paleyQuaternionOrbitFrame2676`. -/
theorem oddOrbitFrameOrder2676Exists_proved :
    OddOrbitFrameOrder2676Exists :=
  exists_oddOrbitFrameOrder2676

/-- **Odd-Prime Signed Automorphism Candidate Superset and Block-Circulant Lift Equivalence at Order `2676`:**
Every nontrivial odd-prime signed automorphism of an order-`2676` Hadamard matrix has prime order
`q ∈ order2676CandidateOddPrimes` (a `19`-prime candidate superset with `q ≤ 223` and
`q > 47 → q ∈ {83, 107, 167, 191, 223}`), and an order-`2676` Hadamard matrix admitting a
nontrivial order-`223` signed automorphism exists if and only if
`Order2676Prime223OrbitLiftExists` holds. -/
@[open_question, search_keys "Hadamard matrix automorphism group" "order 2676" "prime order automorphism" "2610.27175"]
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

/-- Unconditional formal proof of `Order2676PrimeAutomorphismSpectrumTheorem`. -/
theorem order2676PrimeAutomorphismSpectrumTheorem_proved :
    Order2676PrimeAutomorphismSpectrumTheorem :=
  ⟨fun _ hH _ _ _ hq hqOdd haut hRq hCq hne =>
    order2676_prime_automorphism_spectrum hq hqOdd hH haut hRq hCq hne,
   order2676_prime223_automorphism_iff_orbitLift⟩

/-- **Unconditional Forbidden Sylow-Normalizer Primes at Open Hadamard Orders `2676`, `2876`, `4460`, `3788`, and `5308`:**
For every exponent `m : ℕ` (covering both centralizing `p ∣ (m - 1)` and non-centralizing
metacyclic `p ∤ m, p ∤ (m - 1)` actions): no order-`2676` or order-`4460` Hadamard matrix admits a
nontrivial order-`37` normalizer of a nontrivial order-`223` signed automorphism; no order-`2876`
Hadamard matrix admits a nontrivial order-`359` normalizer of an order-`719` signed automorphism;
no order-`3788` Hadamard matrix admits a nontrivial order-`11` normalizer of an order-`947` signed
automorphism; and no order-`5308` Hadamard matrix admits a nontrivial order-`13` or order-`17`
normalizer of an order-`1327` signed automorphism. -/
@[open_question, search_keys "Hadamard matrix automorphism" "Sylow normalizer" "metacyclic automorphism" "order 2676" "order 2876" "order 3788" "order 5308"]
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

/-- Unconditional formal proof of `OpenHadamardOrdersForbiddenSylowNormalizersTheorem`. -/
theorem openHadamardOrdersForbiddenSylowNormalizersTheorem_proved :
    OpenHadamardOrdersForbiddenSylowNormalizersTheorem := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m H RP CP RL CL hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC
    exact order2676_no_prime37_normalizer_of_prime223 m hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC
  · intro m H RP CP RL CL hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC
    exact order2876_no_prime359_normalizer_of_prime719 m hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC
  · intro m H RP CP RL CL hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC
    exact order4460_no_prime37_normalizer_of_prime223 m hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC
  · intro m H RP CP RL CL hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC
    exact order3788_no_prime11_normalizer_of_prime947 m hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC
  · intro ℓ m H RP CP RL CL hℓ hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC
    exact order5308_no_prime13_or_17_normalizer_of_prime1327 m hℓ hH hP hL hRP hCP hneP hRL hCL hneL hnR hnC

/-- **Sharp `2`-Group Stabilizer Bound `8` for `4 × 4` Odd Frames at `p ≡ 11 (mod 12)`:**
Every `4 × 4` all-odd integer frame `A` satisfying `A * Aᵀ = (4 * p) • I₄` with `p % 12 = 11` has
two-sided signed-permutation stabilizer cardinality at most `8` and no nontrivial stabilizer
element of odd order, and the Hurwitz quaternion frame at `p = 11` (`4 * p = 44`) attains `8`
distinct two-sided signed-permutation symmetries. -/
@[open_question, search_keys "Hadamard matrix" "4p Hadamard" "odd integer frame" "signed permutation stabilizer" "Hurwitz quaternion"]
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

/-- Unconditional formal proof of `FourOddFrameStabilizerSharpBoundEightTheorem`. -/
theorem fourOddFrameStabilizerSharpBoundEightTheorem_proved :
    FourOddFrameStabilizerSharpBoundEightTheorem :=
  ⟨fun _ _ S hp12 hA hS => fourOddFrame_stabilizer_card_le_eight hp12 hA S hS,
   fun _ _ _ _ _ hp12 hA hstab hk hpow => fourOddFrame_stabilizer_eq_one_of_odd_pow hp12 hA hstab hk hpow,
   hurwitzFrameOrder44_stabilizer_attains_eight⟩

end TruthMines.HadamardOpenOrders
