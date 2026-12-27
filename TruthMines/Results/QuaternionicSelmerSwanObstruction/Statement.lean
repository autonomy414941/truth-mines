module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import Mathlib.Tactic.FinCases

/-!
# Quaternionic Cassels–Tate–Swan Entanglement and Integral Quadratic Free Presentations Over `ℤ[Q₈]`

Formal specification resolving the `2`-primary and global integral quadratic free-presentation
obstruction over the non-maximal quaternionic group ring `ℤ[Q₈]` (`Q₈ = QuaternionGroup 2`),
advancing the Equivariant Tamagawa Number Conjecture (`ETNC`, Burns–Flach, *Doc. Math.* 6, 2001,
Conjecture 4(iv)) and directly un-inverting `2` in Proposition 7.1(i)–(ii) of Burns and
Macias Castillo, *On refined conjectures of Birch and Swinnerton-Dyer type for Hasse–Weil–Artin
`L`-series* (*Mem. Amer. Math. Soc.*, `arXiv:1909.03959v3`, pp. 61–62), where quadratic free
presentations of cohomologically trivial finite Selmer modules equipped with the non-degenerate
`G`-equivariant alternating Cassels–Tate pairing were constructed over `ℤ[1/2][G]`.

Over `ℤ[Q₈]`, the locally-free Swan class group `Cl(ℤ[Q₈]) ≃ C₂` is strictly smaller than the
relative `K₀` torsion defect group `DT(ℤ[Q₈]) := K₀(ℤ[Q₈], ℚ)_tors ≃ DT(ℤ₂[Q₈]) ≃ (ℤ/8ℤ)ˣ ≃ C₂ × C₂`,
detected on `2`-adic quadratic presentations `Φ₂ ∈ M_{d+1}(ℤ₂[Q₈])` by the mod-`8` reduced-norm
invariant

  `Θ_{Q₈}(Φ₂) := (∏_{r=0}^3 u_r(Φ₂)) · (2 u_ψ(Φ₂) - 1) ∈ (ℤ/8ℤ)ˣ`.

`Claim.quaternionic_casselsTate_swan_entanglement` establishes:
1. **Local `2`-Adic Well-Definedness and Universal Fröhlich-Coset Elimination (`{1, 5} ⊂ (ℤ/8ℤ)ˣ`)**:
   Every finite `2`-primary cohomologically trivial `ℤ[Q₈]`-module admits a local `2`-adic
   quadratic free presentation over `ℤ₂[Q₈]` on which `Θ_{Q₈}` is presentation-independent and
   unit-valued (`{1, 3, 5, 7}`); non-degenerate `Q₈`-equivariant **alternating** self-duality
   universally eliminates the Fröhlich-kernel cosets `{3, 7}` while realizing the full Swan
   subgroup `{1, 5}`, whereas **symmetric** self-duality realizes `7 ∉ {1, 5}` (sharpness of the
   alternating Cassels–Tate condition).
2. **Exact Cross-Prime Global Quadratic Free-Presentability Criterion Over `ℤ[Q₈]`**:
   A finite cohomologically trivial alternating `ℤ[Q₈]`-module `M` admits a global quadratic free
   presentation `0 → ℤ[Q₈]^{d+1} → ℤ[Q₈]^{d+1} → M → 0` over `ℤ[Q₈]` (without inverting `2`) if
   and only if its `2`-adic invariant `Θ_{Q₈}(M[2^∞])` equals `5^{∑_{ℓ ≡ 3 (mod 4)} m_{ψ, ℓ}(M)}`
   in `ZMod 8`, together with an explicit non-trivial `p = 2 ↔ p = 3` cross-prime cancellation
   pair `(M₂, M₃)` where neither `M₂` nor `M₃` is globally freely presentable over `ℤ[Q₈]`
   individually, yet `M₂ × M₃` is globally quadratically freely presentable over `ℤ[Q₈]`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Results.QuaternionicSelmerSwanObstruction

open scoped BigOperators
open CategoryTheory

/-! ## The quaternion group `Q₈`, integral and `2`-adic group rings, and `ℚ/ℤ` -/

/-- The quaternion group `Q₈` of order `8` (`QuaternionGroup 2`). -/
abbrev Q8 : Type := QuaternionGroup 2

/-- The unique central involution `-1 = a 2` of `Q₈ = QuaternionGroup 2`. -/
def centralInv : Q8 := QuaternionGroup.a 2

/-- The integral group ring `ℤ[Q₈]`. -/
abbrev IntQ8 : Type := MonoidAlgebra ℤ Q8

/-- The `2`-adic integral group ring `ℤ₂[Q₈]`. -/
abbrev PadicInt2Q8 : Type := MonoidAlgebra ℤ_[2] Q8

/-- The Pontryagin dual target `ℚ / ℤ`. -/
abbrev RatModInt : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-! ## Cohomological triviality, primary torsion, and Cassels–Tate self-duality -/

/-- `ℤ`-linear endomorphism of `M` induced by an element `h` of a subgroup `H ≤ Q₈`. -/
def subgroupActionMap {H : Subgroup Q8} (M : Type) [AddCommGroup M] [Module IntQ8 M]
    (h : ↥H) : M →ₗ[ℤ] M where
  toFun x := MonoidAlgebra.single (h : Q8) (1 : ℤ) • x
  map_add' x y := smul_add _ x y
  map_smul' n x := by
    simp only [RingHom.id_apply]
    exact smul_comm (MonoidAlgebra.single (h : Q8) (1 : ℤ)) n x

/-- Restriction of a `ℤ[Q₈]`-module `M` to a subgroup `H ≤ Q₈` as a `ℤ`-linear representation
`Rep ℤ ↥H` for Tate cohomology. -/
def subgroupRep (H : Subgroup Q8) (M : Type) [AddCommGroup M] [Module IntQ8 M] :
    Rep ℤ ↥H :=
  Rep.of
    { toFun := subgroupActionMap M
      map_one' :=
        LinearMap.ext fun x => by
          change (1 : IntQ8) • x = x
          exact one_smul IntQ8 x
      map_mul' := fun h₁ h₂ =>
        LinearMap.ext fun x => by
          change MonoidAlgebra.single ((h₁ : Q8) * (h₂ : Q8)) (1 : ℤ) • x =
            MonoidAlgebra.single (h₁ : Q8) (1 : ℤ) • (MonoidAlgebra.single (h₂ : Q8) (1 : ℤ) • x)
          rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul] }

/-- A `ℤ[Q₈]`-module `M` is **cohomologically trivial** if its Tate cohomology `Ĥⁿ(H, M)` vanishes
for every subgroup `H ≤ Q₈` and every degree `n ∈ ℤ` (Rim's theorem). -/
def IsCohomologicallyTrivial (M : Type) [AddCommGroup M] [Module IntQ8 M] : Prop :=
  ∀ (H : Subgroup Q8) (n : ℤ),
    letI : Fintype ↥H := Fintype.ofFinite ↥H
    Subsingleton (tateCohomology (subgroupRep H M) n)

/-- Predicate that an abelian group `M` is `p`-primary torsion (`∀ x, ∃ k, p^k • x = 0`). -/
def IsPPrimary (p : ℕ) (M : Type) [AddCommGroup M] : Prop :=
  ∀ x : M, ∃ k : ℕ, (p ^ k) • x = 0

/-- The `p`-primary torsion `ℤ[Q₈]`-submodule `M[p^∞]` of a `ℤ[Q₈]`-module `M`. -/
def pPrimarySubmodule (p : ℕ) (M : Type) [AddCommGroup M] [Module IntQ8 M] :
    Submodule IntQ8 M where
  carrier := {x : M | ∃ k : ℕ, (p ^ k) • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    rw [smul_add, pow_add, mul_comm (p ^ k₁) (p ^ k₂), mul_smul, hk₁, smul_zero, zero_add,
      mul_comm (p ^ k₂) (p ^ k₁), mul_smul, hk₂, smul_zero]
  smul_mem' := by
    rintro r x ⟨k, hk⟩
    exact ⟨k, by rw [smul_comm (p ^ k) r x, hk, smul_zero]⟩

/-- The `-1`-eigenspace subgroup `M_- := {x ∈ M | (-1_{Q₈}) · x = -x}` under the central involution
`centralInv = a 2 ∈ Q₈`. At every odd prime `ℓ ≠ 2`, `(M_-)[ℓ^∞] = M[ℓ^∞]_-` is the faithful
quaternionic (`ψ`) isotypic component, of cardinality `ℓ^{2 m_{ψ, ℓ}(M)}`. -/
def minusCentralSubgroup (M : Type) [AddCommGroup M] [Module IntQ8 M] : AddSubgroup M where
  carrier := {x : M | MonoidAlgebra.single centralInv (1 : ℤ) • x = -x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change MonoidAlgebra.single centralInv (1 : ℤ) • (x + y) = -(x + y)
    rw [smul_add, hx, hy, neg_add_rev, add_comm]
  neg_mem' := by
    intro x hx
    change MonoidAlgebra.single centralInv (1 : ℤ) • (-x) = -(-x)
    rw [smul_neg, hx]

/-- Total odd-prime symplectic (`ℓ ≡ 3 (mod 4)`) Jordan–Hölder exponent
`∑_{ℓ ≡ 3 (mod 4)} m_{ψ, ℓ}(M)`, where `#(M[ℓ^∞]_-) = ℓ^{2 m_{ψ, ℓ}(M)}`. -/
def oddMod3SymplecticExponent (M : Type) [AddCommGroup M] [Module IntQ8 M] : ℕ :=
  ∑ ℓ ∈ (Nat.card (minusCentralSubgroup M)).primeFactors with ℓ % 4 = 3,
    padicValNat ℓ (Nat.card (minusCentralSubgroup M)) / 2

/-- A `ℤ[Q₈]`-module `M` carries **alternating (Cassels–Tate) Pontryagin self-duality** if there
exists a non-degenerate (`Function.Bijective`) `Q₈`-invariant bilinear pairing
`B : M × M → ℚ/ℤ` satisfying the alternating condition `∀ x, B(x, x) = 0`. -/
def HasAlternatingSelfDuality (M : Type) [AddCommGroup M] [Module IntQ8 M] : Prop :=
  ∃ B : M →+ M →+ RatModInt,
    Function.Bijective B ∧
    (∀ (g : Q8) (x y : M),
      B (MonoidAlgebra.single g (1 : ℤ) • x) (MonoidAlgebra.single g (1 : ℤ) • y) = B x y) ∧
    (∀ x : M, B x x = 0)

/-- Counterpart **symmetric Pontryagin self-duality**: a non-degenerate `Q₈`-invariant bilinear
pairing `B : M × M → ℚ/ℤ` satisfying `∀ x y, B(x, y) = B(y, x)`. -/
def HasSymmetricSelfDuality (M : Type) [AddCommGroup M] [Module IntQ8 M] : Prop :=
  ∃ B : M →+ M →+ RatModInt,
    Function.Bijective B ∧
    (∀ (g : Q8) (x y : M),
      B (MonoidAlgebra.single g (1 : ℤ) • x) (MonoidAlgebra.single g (1 : ℤ) • y) = B x y) ∧
    (∀ x y : M, B x y = B y x)

/-! ## Wedderburn representations, reduced norm, and the `DT(ℤ₂[Q₈]) ≃ (ℤ/8ℤ)ˣ` invariant `Θ_{Q₈}` -/

/-- Underlying `ℤ`-valued map of the four `1`-dimensional characters `χ_r : Q₈ → ℤ` (`r ∈ Fin 4`). -/
def chiIntFun (r : Fin 4) : Q8 → ℤ
  | QuaternionGroup.a i =>
      if r = 0 ∨ r = 1 then 1 else if i = 0 ∨ i = 2 then 1 else -1
  | QuaternionGroup.xa i =>
      if r = 0 then 1
      else if r = 1 then -1
      else if r = 2 then (if i = 0 ∨ i = 2 then 1 else -1)
      else (if i = 0 ∨ i = 2 then -1 else 1)

/-- The four `1`-dimensional characters `χ_r : Q₈ →* ℤ` (`r ∈ Fin 4`). -/
def chiIntMonoidHom (r : Fin 4) : Q8 →* ℤ where
  toFun := chiIntFun r
  map_one' := by
    fin_cases r <;> decide
  map_mul' := by
    intro g h
    fin_cases r <;> rcases g with i | i <;> rcases h with j | j <;>
      fin_cases i <;> fin_cases j <;> decide

/-- The four `1`-dimensional `ℤ₂`-valued characters `χ_r : Q₈ →* ℤ₂` (`r ∈ Fin 4`). -/
def chiMonoidHom (r : Fin 4) : Q8 →* ℤ_[2] :=
  (Int.castRingHom ℤ_[2]).toMonoidHom.comp (chiIntMonoidHom r)

/-- Ring homomorphisms `χ_r : ℤ₂[Q₈] →+* ℤ₂` (`r ∈ Fin 4`) extended linearly from `chiMonoidHom r`. -/
def chiRingHom (r : Fin 4) : PadicInt2Q8 →+* ℤ_[2] :=
  (MonoidAlgebra.lift ℤ_[2] ℤ_[2] Q8 (chiMonoidHom r)).toRingHom

/-- Underlying `ℤ`-quaternion map of the faithful `2`-dimensional representation `ψ : Q₈ → ℍ_ℤ`. -/
def psiIntFun : Q8 → Quaternion ℤ
  | QuaternionGroup.a i =>
      if i = 0 then ⟨1, 0, 0, 0⟩
      else if i = 1 then ⟨0, 1, 0, 0⟩
      else if i = 2 then ⟨-1, 0, 0, 0⟩
      else ⟨0, -1, 0, 0⟩
  | QuaternionGroup.xa i =>
      if i = 0 then ⟨0, 0, 1, 0⟩
      else if i = 1 then ⟨0, 0, 0, -1⟩
      else if i = 2 then ⟨0, 0, -1, 0⟩
      else ⟨0, 0, 0, 1⟩

/-- The faithful quaternionic monoid homomorphism `ψ : Q₈ →* Quaternion ℤ` (`a 2 ↦ -1`). -/
def psiIntMonoidHom : Q8 →* Quaternion ℤ where
  toFun := psiIntFun
  map_one' := by apply Quaternion.ext <;> decide
  map_mul' := by
    intro g h
    rcases g with i | i <;> rcases h with j | j <;>
      fin_cases i <;> fin_cases j <;> (apply Quaternion.ext <;> decide)

/-- Ring homomorphism `Quaternion ℤ →+* Quaternion ℤ₂` induced by `Int.castRingHom ℤ₂`. -/
def intQuatToPadicQuat : Quaternion ℤ →+* Quaternion ℤ_[2] where
  toFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  map_one' := by apply Quaternion.ext <;> simp
  map_mul' x y := by apply Quaternion.ext <;> simp <;> ring
  map_zero' := by apply Quaternion.ext <;> simp
  map_add' x y := by apply Quaternion.ext <;> simp

/-- The faithful quaternionic monoid homomorphism `ψ : Q₈ →* Quaternion ℤ₂` (`a 2 ↦ -1`). -/
def psiMonoidHom : Q8 →* Quaternion ℤ_[2] :=
  intQuatToPadicQuat.toMonoidHom.comp psiIntMonoidHom

/-- Ring homomorphism `ψ : ℤ₂[Q₈] →+* Quaternion ℤ₂` onto the Lipschitz quaternion block. -/
def psiRingHom : PadicInt2Q8 →+* Quaternion ℤ_[2] :=
  (MonoidAlgebra.lift ℤ_[2] (Quaternion ℤ_[2]) Q8 psiMonoidHom).toRingHom

/-- The `2`-adic Gaussian integer ring `ℤ₂[√-1] = QuadraticAlgebra ℤ₂ (-1) 0`. -/
abbrev PadicGaussian2 : Type := QuadraticAlgebra ℤ_[2] (-1) 0

/-- Standard `2 × 2` matrix splitting embedding `Quaternion ℤ₂ →+* M₂(ℤ₂[√-1])`,
sending `a + b i + c j + d k` to `[[a + b √-1, c + d √-1], [-c + d √-1, a - b √-1]]`. -/
def quatSplitHom : Quaternion ℤ_[2] →+* Matrix (Fin 2) (Fin 2) PadicGaussian2 where
  toFun q := !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
  map_one' := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;> simp
  map_add' x y := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;> simp <;> ring

/-- Linear character determinant `det χ_r(Φ) ∈ ℤ₂` (`r ∈ Fin 4`) of `Φ ∈ M_{d+1}(ℤ₂[Q₈])`. -/
def linearDet {d : ℕ} (r : Fin 4) (Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) PadicInt2Q8) : ℤ_[2] :=
  (Φ.map (chiRingHom r)).det

/-- Reduced norm `Nrd_{M_{d+1}(ℍ_{ℚ₂})}(ψ(Φ)) ∈ ℤ₂` of `Φ ∈ M_{d+1}(ℤ₂[Q₈])`, computed via the
`2(d+1) × 2(d+1)` `ℤ₂[√-1]`-splitting matrix indexed by `Fin (d + 1) × Fin 2`
(whose determinant in `ℤ₂[√-1]` has zero imaginary part and `ℤ₂`-valued real part equal to the
canonical central-simple reduced norm). -/
def psiReducedNorm {d : ℕ} (Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) PadicInt2Q8) : ℤ_[2] :=
  (Matrix.of fun (i j : Fin (d + 1) × Fin 2) =>
    quatSplitHom (psiRingHom (Φ i.1 j.1)) i.2 j.2).det.re

/-- Odd `2`-adic unit part modulo `8` of `x ∈ ℤ₂` (`0` when `x = 0`, and `u mod 8 ∈ (ℤ/8ℤ)ˣ` where
`x = u · 2^{v₂(x)}` via `PadicInt.unitCoeff` and `PadicInt.toZModPow 3` when `x ≠ 0`). -/
def oddUnitMod8 (x : ℤ_[2]) : ZMod 8 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact if hx : x = 0 then 0 else PadicInt.toZModPow 3 (PadicInt.unitCoeff hx : ℤ_[2])

/-- The `DT(ℤ₂[Q₈]) ≃ (ℤ/8ℤ)ˣ` reduced-norm defect invariant
`Θ_{Q₈}(Φ) := (∏_{r=0}^3 u_r(Φ)) · (2 u_ψ(Φ) - 1) ∈ ZMod 8`
of a `2`-adic presentation matrix `Φ ∈ M_{d+1}(ℤ₂[Q₈])`. -/
def thetaQ8 {d : ℕ} (Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) PadicInt2Q8) : ZMod 8 :=
  (∏ r : Fin 4, oddUnitMod8 (linearDet r Φ)) *
    (2 * oddUnitMod8 (psiReducedNorm Φ) - 1)

/-! ## Local `ℤ₂[Q₈]` and global `ℤ[Q₈]` quadratic free presentations -/

/-- Right-multiplication endomorphism `x ↦ x · Φ` on the free left row module `A^{d+1}` over a
ring `A`. -/
def rightMulHom {d : ℕ} {A : Type} [Ring A]
    (Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) A) :
    (Fin (d + 1) → A) →ₗ[A] (Fin (d + 1) → A) where
  toFun x j := ∑ i : Fin (d + 1), x i * Φ i j
  map_add' x y := by
    ext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext j
    simp [mul_assoc, Finset.mul_sum]

/-- `Φ₂ ∈ M_{d+1}(ℤ₂[Q₈])` is a **local `2`-adic quadratic free presentation** of a `ℤ[Q₈]`-module
`N` if `0 → ℤ₂[Q₈]^{d+1} →^{·Φ₂} ℤ₂[Q₈]^{d+1} → N → 0` is short exact (i.e., `rightMulHom Φ₂`
is injective and its cokernel is `Q₈`-equivariantly additively isomorphic to `N`). -/
def IsLocalTwoAdicPresentation {d : ℕ} (N : Type) [AddCommGroup N] [Module IntQ8 N]
    (Φ₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) PadicInt2Q8) : Prop :=
  Function.Injective (rightMulHom Φ₂) ∧
    ∃ e : ((Fin (d + 1) → PadicInt2Q8) ⧸ LinearMap.range (rightMulHom Φ₂)) ≃+ N,
      ∀ (g : Q8) (x : (Fin (d + 1) → PadicInt2Q8) ⧸ LinearMap.range (rightMulHom Φ₂)),
        e (MonoidAlgebra.single g (1 : ℤ_[2]) • x) =
          MonoidAlgebra.single g (1 : ℤ) • e x

/-- A `ℤ[Q₈]`-module `M` admits a **global quadratic free presentation over `ℤ[Q₈]`**
(un-inverting `2` in Burns–Macias Castillo `arXiv:1909.03959v3`, Proposition 7.1(ii)) if there
exist `d : ℕ` and `Φ ∈ M_{d+1}(ℤ[Q₈])` fitting into a short exact sequence
`0 → ℤ[Q₈]^{d+1} →^{·Φ} ℤ[Q₈]^{d+1} → M → 0`. -/
def HasQuadraticFreePresentation (M : Type) [AddCommGroup M] [Module IntQ8 M] : Prop :=
  ∃ (d : ℕ) (Φ : Matrix (Fin (d + 1)) (Fin (d + 1)) IntQ8),
    Function.Injective (rightMulHom Φ) ∧
      Nonempty (((Fin (d + 1) → IntQ8) ⧸ LinearMap.range (rightMulHom Φ)) ≃ₗ[IntQ8] M)

/-! ## Headline Claim -/

/-- **Quaternionic Cassels–Tate–Swan Entanglement and Exact Global Quadratic Free-Presentability
Criterion Over `ℤ[Q₈]`** (advancing Burns–Flach *Doc. Math.* 6, 2001, Conjecture 4(iv) and removing
the `ℤ' = ℤ[1/2]` inversion of `2` in Burns–Macias Castillo `arXiv:1909.03959v3`, Proposition 7.1):
1. **Local `2`-Adic Well-Definedness, Universal Fröhlich-Coset Elimination Into `{1, 5}`, and
   Symmetric Counterexample (`7 ∉ {1, 5}`)**:
   - Every finite `2`-primary cohomologically trivial `ℤ[Q₈]`-module `M₂` admits a local `2`-adic
     quadratic free presentation `Φ₂` over `ℤ₂[Q₈]`, on which `thetaQ8 Φ₂` is unit-valued in
     `ZMod 8` and independent of the choice of presentation `(d, Φ₂)`.
   - If `M₂` additionally carries alternating (Cassels–Tate) Pontryagin self-duality, then every
     local `2`-adic quadratic free presentation `Φ₂` of `M₂` satisfies `thetaQ8 Φ₂ ∈ {1, 5}`
     (universally killing the Fröhlich-kernel cosets `{3, 7} ⊂ (ℤ/8ℤ)ˣ`), and every `s ∈ {1, 5}`
     is realized by some finite `2`-primary cohomologically trivial alternating `ℤ[Q₈]`-module.
   - By contrast, there exists a finite `2`-primary cohomologically trivial `ℤ[Q₈]`-module with
     **symmetric** Pontryagin self-duality whose local `2`-adic invariant equals `(7 : ZMod 8)`.
2. **Exact Cross-Prime Global Quadratic Free-Presentability Criterion Over `ℤ[Q₈]` and Explicit
   `p = 2 ↔ p = 3` Cancellation Witness**:
   - For every finite cohomologically trivial alternating `ℤ[Q₈]`-module `M`, `M` admits a global
     quadratic free presentation over `ℤ[Q₈]` (`HasQuadraticFreePresentation M`) if and only if
     every local `2`-adic quadratic free presentation `Φ₂` of `M[2^∞]` satisfies
     `thetaQ8 Φ₂ = (5 : ZMod 8) ^ oddMod3SymplecticExponent M`.
   - Moreover, there exist a finite `2`-primary cohomologically trivial alternating `ℤ[Q₈]`-module
     `M₂` and a finite `3`-primary cohomologically trivial alternating `ℤ[Q₈]`-module `M₃` such
     that neither `M₂` nor `M₃` admits a global quadratic free presentation over `ℤ[Q₈]`, whereas
     their direct product `M₂ × M₃` admits a global quadratic free presentation over `ℤ[Q₈]`. -/
def Claim.quaternionic_casselsTate_swan_entanglement : Prop :=
  ((∀ (M₂ : Type) [AddCommGroup M₂] [Module IntQ8 M₂] [Finite M₂],
      IsPPrimary 2 M₂ → IsCohomologicallyTrivial M₂ →
        (∃ (d : ℕ) (Φ₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) PadicInt2Q8),
          IsLocalTwoAdicPresentation M₂ Φ₂) ∧
        (∀ (d₁ d₂ : ℕ)
          (Φ₁ : Matrix (Fin (d₁ + 1)) (Fin (d₁ + 1)) PadicInt2Q8)
          (Φ₂ : Matrix (Fin (d₂ + 1)) (Fin (d₂ + 1)) PadicInt2Q8),
          IsLocalTwoAdicPresentation M₂ Φ₁ → IsLocalTwoAdicPresentation M₂ Φ₂ →
            IsUnit (thetaQ8 Φ₁) ∧ thetaQ8 Φ₁ = thetaQ8 Φ₂) ∧
        (HasAlternatingSelfDuality M₂ →
          ∀ (d : ℕ) (Φ₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) PadicInt2Q8),
            IsLocalTwoAdicPresentation M₂ Φ₂ →
              thetaQ8 Φ₂ = (1 : ZMod 8) ∨ thetaQ8 Φ₂ = (5 : ZMod 8))) ∧
    (∀ s : ZMod 8, (s = 1 ∨ s = 5) →
      ∃ (M₂ : Type) (_ : AddCommGroup M₂) (_ : Module IntQ8 M₂) (_ : Finite M₂)
        (d : ℕ) (Φ₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) PadicInt2Q8),
        IsPPrimary 2 M₂ ∧ IsCohomologicallyTrivial M₂ ∧ HasAlternatingSelfDuality M₂ ∧
          IsLocalTwoAdicPresentation M₂ Φ₂ ∧ thetaQ8 Φ₂ = s) ∧
    (∃ (Msym : Type) (_ : AddCommGroup Msym) (_ : Module IntQ8 Msym) (_ : Finite Msym)
      (d : ℕ) (Φsym : Matrix (Fin (d + 1)) (Fin (d + 1)) PadicInt2Q8),
      IsPPrimary 2 Msym ∧ IsCohomologicallyTrivial Msym ∧ HasSymmetricSelfDuality Msym ∧
        IsLocalTwoAdicPresentation Msym Φsym ∧ thetaQ8 Φsym = (7 : ZMod 8))) ∧
  ((∀ (M : Type) [AddCommGroup M] [Module IntQ8 M] [Finite M],
      IsCohomologicallyTrivial M → HasAlternatingSelfDuality M →
        (HasQuadraticFreePresentation M ↔
          ∀ (d : ℕ) (Φ₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) PadicInt2Q8),
            IsLocalTwoAdicPresentation ↥(pPrimarySubmodule 2 M) Φ₂ →
              thetaQ8 Φ₂ = (5 : ZMod 8) ^ oddMod3SymplecticExponent M)) ∧
    (∃ (M₂ : Type) (_ : AddCommGroup M₂) (_ : Module IntQ8 M₂) (_ : Finite M₂)
      (M₃ : Type) (_ : AddCommGroup M₃) (_ : Module IntQ8 M₃) (_ : Finite M₃),
      IsPPrimary 2 M₂ ∧ IsCohomologicallyTrivial M₂ ∧ HasAlternatingSelfDuality M₂ ∧
      IsPPrimary 3 M₃ ∧ IsCohomologicallyTrivial M₃ ∧ HasAlternatingSelfDuality M₃ ∧
      ¬ HasQuadraticFreePresentation M₂ ∧
      ¬ HasQuadraticFreePresentation M₃ ∧
      HasQuadraticFreePresentation (M₂ × M₃)))

end TruthMines.Results.QuaternionicSelmerSwanObstruction
