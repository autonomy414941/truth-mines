/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tensorial, Hyperplane-Section, and Projective-Bundle Characterizations of the Kähler Package on Graded Poincaré Duality Algebras

In algebraic and combinatorial Hodge theory—including Grothendieck's Standard Conjectures on
algebraic cycles (A. Grothendieck, *Standard conjectures on algebraic cycles*, in *Algebraic
Geometry (Internat. Colloq., Tata Inst. Fund. Res., Bombay, 1968)*, Oxford Univ. Press, 1969,
193–199; J. S. Milne, *Grothendieck's standard conjecture of Lefschetz type over finite fields*,
2007), Cattani's mixed Lefschetz theory ([E. Cattani, *Mixed Lefschetz theorems and Hodge–Riemann
bilinear relations*, *Int. Math. Res. Not.* 2008, `rnn025`,
`arXiv:0707.1352`](https://doi.org/10.1093/imrn/rnn025)), mixed Hessian and higher-degree
Hodge–Riemann theory ([P. Macias Marques, C. McDaniel, A. Seceleanu, and A. Watanabe, *Mixed
Hessian inequalities and higher degree Hodge–Riemann relations*, `arXiv:2208.05653v4`,
Problem 5.1](https://arxiv.org/abs/2208.05653); [P. Macias Marques, C. McDaniel, and A. Seceleanu,
*Int. Math. Res. Not.* 2025(13), `rnaf183`, Open Problem 5.3](https://doi.org/10.1093/imrn/rnaf183)),
matroid Chow rings ([K. Adiprasito, J. Huh, and E. Katz, *Hodge theory for combinatorial
geometries*, *Ann. of Math.* (2) 188(2) (2018), 381–452, Propositions 7.6–7.7,
`arXiv:1511.02888`](https://arxiv.org/abs/1511.02888)), Lorentzian polynomials ([P. Brändén and
J. Huh, *Lorentzian polynomials*, *Ann. of Math.* (2) 192(3) (2020), 821–891,
`arXiv:1902.03719`](https://arxiv.org/abs/1902.03719)), and Lefschetz modules ([O. Amini, J. Huh,
and M. Larson, *A decomposition theorem for Lefschetz modules*, Lemma 4.5,
`arXiv:2511.02026`](https://arxiv.org/abs/2511.02026))—the **Kähler package** for a commutative
graded Poincaré duality `ℝ`-algebra `(A, deg)` of formal dimension `n` over a parameter set
`K ⊆ A¹` comprises:

1. **Hard Lefschetz (`HL`)**: for `0 ≤ 2k ≤ n` and `L ∈ K`, multiplication by
   `L^{n - 2k} : A^k → A^{n - k}` is bijective;
2. **Hodge–Riemann bilinear relations (`HR`)**: for `0 ≤ 2k ≤ n`, `L ∈ K`, and nonzero primitive
   `z ∈ ker(L^{n - 2k + 1} : A^k → A^{n - k + 1})`, `(-1)^k deg(L^{n - 2k} z²) > 0`.

On a single graded Poincaré duality algebra `(A, deg, K)`, neither Hard Lefschetz nor Mixed Hard
Lefschetz on `(A, K)` and its hyperplane sections implies `HR` (for instance on
`H^{ev}(ℂℙ² # ℂℙ², ℝ) = ℝ[x, y]/(x y, x² - y²)` with `K = ℝ_{>0} x + ℝ_{>0} y`), and pure
tensor-product closure of single-polarization `HL` without hyperplane sections also fails on the
same algebra by `𝔰𝔩₂` Clebsch–Gordan decomposition. Moreover, numerical algebraic cycle rings
`N*(X)_ℝ` of smooth projective varieties are in general **not** generated in degree `1`, requiring
projective-bundle splitting extensions ([W. Fulton, *Intersection Theory*,
Theorem 3.3](https://doi.org/10.1007/978-1-4612-1700-8)) to pass beyond `Algebra.adjoin ℝ A¹`.

This module states five results on general commutative graded Poincaré duality `ℝ`-algebras:
1. **`Claim.mixedPackage_of_convex_hodgeRiemann`** (resolving Problem 5.1 of
   `arXiv:2208.05653v4` and Open Problem 5.3 of *IMRN* 2025 `rnaf183` on arbitrary graded Poincaré
   duality `ℝ`-algebras without degree-`1` generation or openness): on any convex set `KA ⊆ A¹`,
   single-polarization `SatisfiesHodgeRiemann A KA` implies both `SatisfiesMixedHardLefschetz A KA`
   and `SatisfiesMixedHodgeRiemann A KA`.
2. **`Claim.hodgeRiemann_nonneg_on_degreeOneProductSpan`** (non-standard-graded local
   Hodge–Riemann inequality): for any `(A, KA)` with `SatisfiesTensorCutHardLefschetz A KA` and
   lower-degree `HR` at `L ∈ KA`, `(-1)^r deg(L^{n - 2r} z²) ≥ 0` holds on every `L`-primitive
   `z ∈ A^r` congruent modulo `L · A^{r - 1}` to the linear span `span_ℝ(A¹ · A^{r - 1})`.
3. **`Claim.kahlerPackage_of_projectiveSplittingTowers`** (algebraic core of $B(X) / D(X) \implies
   I_{\mathrm{num}}(X)$ via Fulton projective-bundle splitting towers): if `(A, KA)` satisfies
   `SatisfiesTensorCutHardLefschetz A KA` and every homogeneous `z ∈ A^r` (`2 ≤ r`, `2r ≤ n`) pulls
   back into `span_ℝ(B¹ · B^{r - 1})` across a finite tower of projective-bundle extensions
   (`IsProjectiveBundleGPDA`) carrying `SatisfiesTensorCutHardLefschetz`, then `(A, KA)` satisfies
   the full Kähler package.
4. **`Claim.kahlerPackage_iff_tensorCutHardLefschetz`**: standard-graded (`IsStandardGraded A`)
   equivalence between `SatisfiesKahlerPackage A KA` and `SatisfiesTensorCutHardLefschetz A KA`.
5. **`Claim.kahlerPackage_iff_projectiveTensorCutHardLefschetz`**: unconditional equivalence
   (without `IsStandardGraded A`) between `SatisfiesKahlerPackage A KA` and
   `SatisfiesProjectiveTensorCutHardLefschetz A KA` for every positively oriented open-cone graded
   Poincaré duality `ℝ`-algebra.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TensorialHodgeRiemannCharacterization

open scoped BigOperators TensorProduct

/-- A finite-dimensional connected commutative graded Poincaré duality `ℝ`-algebra of formal
dimension `n`: an internally `ℕ`-graded commutative `ℝ`-algebra `A = ⨁_{k = 0}^n A_k` with
`A_0 = ℝ · 1` (`1 ≠ 0`), `A_k = 0` for `k > n`, and a linear orientation map `deg : A →ₗ[ℝ] ℝ`
supported on degree `n` whose multiplication pairing `A_k × A_{n - k} → ℝ` is nondegenerate on
both sides for every `0 ≤ k ≤ n`. -/
structure GradedPoincareDualityAlgebra (n : ℕ) where
  Carrier : Type
  [commRing : CommRing Carrier]
  [algebra : Algebra ℝ Carrier]
  [finiteDimensional : FiniteDimensional ℝ Carrier]
  piece : ℕ → Submodule ℝ Carrier
  [graded : GradedAlgebra piece]
  connected : piece 0 = Submodule.span ℝ {(1 : Carrier)} ∧ (1 : Carrier) ≠ 0
  vanish_gt : ∀ k : ℕ, n < k → piece k = ⊥
  deg : Carrier →ₗ[ℝ] ℝ
  deg_vanish : ∀ k : ℕ, k ≠ n → ∀ x ∈ piece k, deg x = 0
  poincare_duality :
    (∀ k : ℕ, k ≤ n → ∀ x ∈ piece k,
      (∀ y ∈ piece (n - k), deg (x * y) = 0) → x = 0) ∧
    (∀ k : ℕ, k ≤ n → ∀ y ∈ piece (n - k),
      (∀ x ∈ piece k, deg (x * y) = 0) → y = 0)

attribute [instance] GradedPoincareDualityAlgebra.commRing
  GradedPoincareDualityAlgebra.algebra
  GradedPoincareDualityAlgebra.finiteDimensional
  GradedPoincareDualityAlgebra.graded

/-- A graded Poincaré duality `ℝ`-algebra `A` is *standard graded* if it is generated as an
`ℝ`-algebra by its degree-`1` homogeneous subspace `A.piece 1`. -/
def IsStandardGraded {n : ℕ} (A : GradedPoincareDualityAlgebra n) : Prop :=
  Algebra.adjoin ℝ (A.piece 1 : Set A.Carrier) = ⊤

/-- `K` is a nonempty open convex cone in an `ℝ`-module `V` (with respect to the canonical
`ℝ`-module topology `moduleTopology ℝ V`, agreeing with the Euclidean vector-space topology on
every finite-dimensional real vector space). -/
def IsOpenConvexCone {V : Type*} [AddCommGroup V] [Module ℝ V] (K : Set V) : Prop :=
  @IsOpen V (moduleTopology ℝ V) K ∧
  Convex ℝ K ∧
  K.Nonempty ∧
  ∀ c : ℝ, 0 < c → ∀ v ∈ K, c • v ∈ K

/-- Multiplication by `P` restricts to a linear bijection from `A.piece k` onto
`A.piece (n - k)`. -/
def IsLefschetzMultiplier {n : ℕ} (A : GradedPoincareDualityAlgebra n)
    (k : ℕ) (P : A.Carrier) : Prop :=
  (∀ x ∈ A.piece k, P * x ∈ A.piece (n - k)) ∧
  (∀ x ∈ A.piece k, P * x = 0 → x = 0) ∧
  (∀ y ∈ A.piece (n - k), ∃ x ∈ A.piece k, P * x = y)

/-- The **Hard Lefschetz property (`HL`)** for `(A, K)`: for every `0 ≤ 2k ≤ n` and every `L ∈ K`,
multiplication by `L^{n - 2k}` is a bijection `A.piece k → A.piece (n - k)`. -/
def SatisfiesHardLefschetz {n : ℕ} (A : GradedPoincareDualityAlgebra n)
    (K : Set (A.piece 1)) : Prop :=
  ∀ k : ℕ, 2 * k ≤ n → ∀ L ∈ K,
    IsLefschetzMultiplier A k ((L : A.Carrier) ^ (n - 2 * k))

/-- The **Hodge–Riemann bilinear relations (`HR`)** for `(A, K)`: for every `0 ≤ 2k ≤ n`, every
`L ∈ K`, and every nonzero `L`-primitive element `z ∈ A.piece k` (`L^{n - 2k + 1} * z = 0`),
`(-1)^k * A.deg (L^{n - 2k} * z * z) > 0`. -/
def SatisfiesHodgeRiemann {n : ℕ} (A : GradedPoincareDualityAlgebra n)
    (K : Set (A.piece 1)) : Prop :=
  ∀ k : ℕ, 2 * k ≤ n → ∀ L ∈ K, ∀ z ∈ A.piece k,
    z ≠ 0 → (L : A.Carrier) ^ (n - 2 * k + 1) * z = 0 →
      0 < (-1 : ℝ) ^ k * A.deg ((L : A.Carrier) ^ (n - 2 * k) * z * z)

/-- The **Mixed Hard Lefschetz property (`MHL`)** for `(A, K)`: for `0 ≤ 2k ≤ n` and every
`(n - 2k)`-tuple `L : Fin (n - 2k) → A.piece 1` in `K`, multiplication by `∏ i, L i` is a
bijection `A.piece k → A.piece (n - k)`. -/
def SatisfiesMixedHardLefschetz {n : ℕ} (A : GradedPoincareDualityAlgebra n)
    (K : Set (A.piece 1)) : Prop :=
  ∀ k : ℕ, 2 * k ≤ n → ∀ L : Fin (n - 2 * k) → A.piece 1,
    (∀ i, L i ∈ K) →
      IsLefschetzMultiplier A k (∏ i : Fin (n - 2 * k), (L i : A.Carrier))

/-- The **Mixed Hodge–Riemann bilinear relations (`MHR`)** for `(A, K)` ([E. Cattani, *IMRN* 2008,
`rnn025`](https://doi.org/10.1093/imrn/rnn025); [Macias Marques–McDaniel–Seceleanu–Watanabe,
`arXiv:2208.05653v4`, Problem 5.1](https://arxiv.org/abs/2208.05653)). -/
def SatisfiesMixedHodgeRiemann {n : ℕ} (A : GradedPoincareDualityAlgebra n)
    (K : Set (A.piece 1)) : Prop :=
  ∀ k : ℕ, 2 * k ≤ n → ∀ (L₀ : A.piece 1) (L : Fin (n - 2 * k) → A.piece 1),
    L₀ ∈ K → (∀ i, L i ∈ K) → ∀ z ∈ A.piece k,
      z ≠ 0 →
      (L₀ : A.Carrier) * (∏ i : Fin (n - 2 * k), (L i : A.Carrier)) * z = 0 →
        0 < (-1 : ℝ) ^ k *
          A.deg ((∏ i : Fin (n - 2 * k), (L i : A.Carrier)) * z * z)

/-- The **Kähler package** (`HL` and `HR` in all degrees) for `(A, K)`
([Amini–Huh–Larson `arXiv:2511.02026`, §1](https://arxiv.org/abs/2511.02026);
[Adiprasito–Huh–Katz `arXiv:1511.02888`, Theorem 1.4](https://arxiv.org/abs/1511.02888)). -/
def SatisfiesKahlerPackage {n : ℕ} (A : GradedPoincareDualityAlgebra n)
    (K : Set (A.piece 1)) : Prop :=
  SatisfiesHardLefschetz A K ∧ SatisfiesHodgeRiemann A K

/-- `(C, KC)` is a graded Poincaré duality tensor product of `(A, KA)` and `(B, KB)`: an
`ℝ`-algebra isomorphism `e : A ⊗[ℝ] B ≃ₐ[ℝ] C` identifying homogeneous pieces, multiplying
orientation degrees, and forming the sum cone `KA ⊕ KB` in degree `1`. -/
def IsTensorProductGPDA {m n : ℕ}
    (A : GradedPoincareDualityAlgebra m) (KA : Set (A.piece 1))
    (B : GradedPoincareDualityAlgebra n) (KB : Set (B.piece 1))
    (C : GradedPoincareDualityAlgebra (m + n)) (KC : Set (C.piece 1)) : Prop :=
  ∃ e : (A.Carrier ⊗[ℝ] B.Carrier) ≃ₐ[ℝ] C.Carrier,
    (∀ k : ℕ, C.piece k = Submodule.span ℝ
      {z : C.Carrier | ∃ (i j : ℕ) (x : A.Carrier) (y : B.Carrier),
        i + j = k ∧ x ∈ A.piece i ∧ y ∈ B.piece j ∧ e (x ⊗ₜ[ℝ] y) = z}) ∧
    (∀ (x : A.Carrier) (y : B.Carrier),
      C.deg (e (x ⊗ₜ[ℝ] y)) = A.deg x * B.deg y) ∧
    KC = {z : C.piece 1 | ∃ x ∈ KA, ∃ y ∈ KB,
      (z : C.Carrier) = e ((x : A.Carrier) ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] (y : B.Carrier))}

/-- `(C, KC)` is the hyperplane section `A / ann_A(L)` of `(A, KA)` along `L ∈ KA`: a surjective
`ℝ`-algebra homomorphism `q : A →ₐ[ℝ] C` with kernel `{x | L * x = 0}`, mapping homogeneous pieces
onto homogeneous pieces, pulling back orientation degree as `x ↦ deg_A(L * x)`, and projecting `KA`
onto `KC`. -/
def IsHyperplaneCutGPDA {n : ℕ}
    (A : GradedPoincareDualityAlgebra (n + 1)) (KA : Set (A.piece 1))
    (L : A.piece 1)
    (C : GradedPoincareDualityAlgebra n) (KC : Set (C.piece 1)) : Prop :=
  ∃ q : A.Carrier →ₐ[ℝ] C.Carrier,
    Function.Surjective q ∧
    (∀ x : A.Carrier, q x = 0 ↔ (L : A.Carrier) * x = 0) ∧
    (∀ k : ℕ, C.piece k = (A.piece k).map q.toLinearMap) ∧
    (∀ x : A.Carrier, C.deg (q x) = A.deg ((L : A.Carrier) * x)) ∧
    KC = {z : C.piece 1 | ∃ x ∈ KA, (z : C.Carrier) = q (x : A.Carrier)}

/-- Inductive closure of `(A, KA)` and Kähler graded Poincaré duality algebras under binary graded
tensor products (`IsTensorProductGPDA`) and hyperplane sections (`IsHyperplaneCutGPDA`). -/
inductive TensorCutClosure {n₀ : ℕ}
    (A : GradedPoincareDualityAlgebra n₀) (KA : Set (A.piece 1)) :
    (m : ℕ) → (C : GradedPoincareDualityAlgebra m) → Set (C.piece 1) → Prop where
  | base_self : TensorCutClosure A KA n₀ A KA
  | base_kahler :
      ∀ {m : ℕ} (B : GradedPoincareDualityAlgebra m) (KB : Set (B.piece 1)),
        IsOpenConvexCone KB → SatisfiesKahlerPackage B KB →
        TensorCutClosure A KA m B KB
  | tensor :
      ∀ {m₁ m₂ : ℕ}
        {X : GradedPoincareDualityAlgebra m₁} {KX : Set (X.piece 1)}
        {Y : GradedPoincareDualityAlgebra m₂} {KY : Set (Y.piece 1)}
        (C : GradedPoincareDualityAlgebra (m₁ + m₂)) (KC : Set (C.piece 1)),
        TensorCutClosure A KA m₁ X KX →
        TensorCutClosure A KA m₂ Y KY →
        IsTensorProductGPDA X KX Y KY C KC →
        TensorCutClosure A KA (m₁ + m₂) C KC
  | cut :
      ∀ {m : ℕ}
        {X : GradedPoincareDualityAlgebra (m + 1)} {KX : Set (X.piece 1)}
        (L : X.piece 1)
        (C : GradedPoincareDualityAlgebra m) (KC : Set (C.piece 1)),
        TensorCutClosure A KA (m + 1) X KX →
        L ∈ KX →
        IsHyperplaneCutGPDA X KX L C KC →
        TensorCutClosure A KA m C KC

/-- Hard Lefschetz holds across the entire tensor-and-hyperplane-section closure
`TensorCutClosure A KA`. -/
def SatisfiesTensorCutHardLefschetz {n : ℕ}
    (A : GradedPoincareDualityAlgebra n) (KA : Set (A.piece 1)) : Prop :=
  ∀ (m : ℕ) (C : GradedPoincareDualityAlgebra m) (KC : Set (C.piece 1)),
    TensorCutClosure A KA m C KC → SatisfiesHardLefschetz C KC

/-- Linear span in `A` of products `D * u` of a degree-`1` element `D ∈ A.piece 1` and a
degree-`(r - 1)` element `u ∈ A.piece (r - 1)`. -/
def degreeOneProductSpan {n : ℕ} (A : GradedPoincareDualityAlgebra n) (r : ℕ) :
    Submodule ℝ A.Carrier :=
  Submodule.span ℝ
    {w : A.Carrier | ∃ d ∈ A.piece 1, ∃ u ∈ A.piece (r - 1), d * u = w}

/-- `(B, ι, ξ)` is a **projective-bundle extension** of `A` of fiber dimension `d` with Chern-class
tuple `c_1 ∈ A¹, …, c_{d + 1} ∈ A^{d + 1}` (Grothendieck 1958; W. Fulton, *Intersection Theory*,
Theorem 3.3): `ι : A →ₐ[ℝ] B` is a degree-preserving algebra homomorphism, `1, ξ, …, ξ^d` is a
free `A`-module basis of `B` satisfying the monic Grothendieck–Chern relation
`ξ^{d + 1} + ∑_{j = 0}^d ι(c_j) ξ^{d - j} = 0`, and pushforward / top-degree orientation satisfies
`deg_B(∑_{i = 0}^d ι(a_i) ξ^i) = deg_A(a_d)`. -/
def IsProjectiveBundleGPDA {n : ℕ}
    (A : GradedPoincareDualityAlgebra n) (d : ℕ)
    (c : (j : Fin (d + 1)) → A.piece (j.1 + 1))
    (B : GradedPoincareDualityAlgebra (n + d))
    (ι : A.Carrier →ₐ[ℝ] B.Carrier) (ξ : B.piece 1) : Prop :=
  (∀ k : ℕ, ∀ x ∈ A.piece k, ι x ∈ B.piece k) ∧
  ((ξ : B.Carrier) ^ (d + 1) +
    ∑ j : Fin (d + 1), ι (c j : A.Carrier) * (ξ : B.Carrier) ^ (d - j.1) = 0) ∧
  (∀ y : B.Carrier, ∃ a : Fin (d + 1) → A.Carrier,
    y = ∑ i : Fin (d + 1), ι (a i) * (ξ : B.Carrier) ^ i.1) ∧
  (∀ a : Fin (d + 1) → A.Carrier,
    ∑ i : Fin (d + 1), ι (a i) * (ξ : B.Carrier) ^ i.1 = 0 →
      ∀ i : Fin (d + 1), a i = 0) ∧
  (∀ a : Fin (d + 1) → A.Carrier,
    B.deg (∑ i : Fin (d + 1), ι (a i) * (ξ : B.Carrier) ^ i.1) =
      A.deg (a (Fin.last d)))

/-- Depth-`m` witness that an element `z` of `(A, KA)` (in degree `r`) pulls back into
`degreeOneProductSpan` through a tower of at most `m` projective-bundle extensions
(`IsProjectiveBundleGPDA`), each carrying open-cone `SatisfiesTensorCutHardLefschetz` on small
positive tautological perturbations `ι L + t • ξ` of every base polarization `L ∈ KA`. -/
def HasProjectiveSplittingTowerOfDepth :
    ℕ → {n : ℕ} → (A : GradedPoincareDualityAlgebra n) → Set (A.piece 1) →
    ℕ → A.Carrier → Prop
  | 0, n, A, KA, r, z =>
      IsOpenConvexCone KA ∧
      (∃ L₀ ∈ KA, 0 < A.deg ((L₀ : A.Carrier) ^ n)) ∧
      SatisfiesTensorCutHardLefschetz A KA ∧
      z ∈ degreeOneProductSpan A r
  | depth + 1, n, A, KA, r, z =>
      IsOpenConvexCone KA ∧
      (∃ L₀ ∈ KA, 0 < A.deg ((L₀ : A.Carrier) ^ n)) ∧
      SatisfiesTensorCutHardLefschetz A KA ∧
      ∃ (d : ℕ) (c : (j : Fin (d + 1)) → A.piece (j.1 + 1))
        (B : GradedPoincareDualityAlgebra (n + d))
        (ι : A.Carrier →ₐ[ℝ] B.Carrier) (ξ : B.piece 1),
        IsProjectiveBundleGPDA A d c B ι ξ ∧
        ∀ L ∈ KA, ∃ ε : ℝ, 0 < ε ∧ ∃ KB : Set (B.piece 1),
          IsOpenConvexCone KB ∧
          (∃ M₀ ∈ KB, 0 < B.deg ((M₀ : B.Carrier) ^ (n + d))) ∧
          (∀ t : ℝ, 0 < t → t < ε →
            ∃ M ∈ KB, (M : B.Carrier) = ι (L : A.Carrier) + t • (ξ : B.Carrier)) ∧
          HasProjectiveSplittingTowerOfDepth depth B KB r (ι z)

/-- Witness that an element `z` of `(A, KA)` (in degree `r`) pulls back into `degreeOneProductSpan`
through a finite tower of projective-bundle extensions (`IsProjectiveBundleGPDA`). -/
def HasProjectiveSplittingTower {n : ℕ}
    (A : GradedPoincareDualityAlgebra n) (KA : Set (A.piece 1))
    (r : ℕ) (z : A.Carrier) : Prop :=
  ∃ depth : ℕ, HasProjectiveSplittingTowerOfDepth depth A KA r z

/-- Projective-bundle and tensor-cut Hard-Lefschetz closure for an arbitrary (not necessarily
degree-`1`-generated) graded Poincaré duality `ℝ`-algebra `(A, KA)`: `SatisfiesTensorCutHardLefschetz`
holds on `(A, KA)`, and every projective-bundle extension `IsProjectiveBundleGPDA A d c B ι ξ`
admits around each `L ∈ KA` a small positive tautological cone `KB` (`ι L + t • ξ ∈ KB` for
`0 < t < ε`) on which `SatisfiesTensorCutHardLefschetz B KB` holds. -/
def SatisfiesProjectiveTensorCutHardLefschetz {n : ℕ}
    (A : GradedPoincareDualityAlgebra n) (KA : Set (A.piece 1)) : Prop :=
  SatisfiesTensorCutHardLefschetz A KA ∧
  ∀ (d : ℕ) (c : (j : Fin (d + 1)) → A.piece (j.1 + 1))
    (B : GradedPoincareDualityAlgebra (n + d))
    (ι : A.Carrier →ₐ[ℝ] B.Carrier) (ξ : B.piece 1),
    IsProjectiveBundleGPDA A d c B ι ξ →
    ∀ L ∈ KA, ∃ ε : ℝ, 0 < ε ∧ ∃ KB : Set (B.piece 1),
      IsOpenConvexCone KB ∧
      (∃ M₀ ∈ KB, 0 < B.deg ((M₀ : B.Carrier) ^ (n + d))) ∧
      (∀ t : ℝ, 0 < t → t < ε →
        ∃ M ∈ KB, (M : B.Carrier) = ι (L : A.Carrier) + t • (ξ : B.Carrier)) ∧
      SatisfiesTensorCutHardLefschetz B KB

/-! ## Headline Claims -/

/-- **1. Ordinary-to-Mixed Kähler Upgrade on Arbitrary Convex Sets**
(resolving [Macias Marques–McDaniel–Seceleanu–Watanabe `arXiv:2208.05653v4`,
Problem 5.1](https://arxiv.org/abs/2208.05653) and [Macias Marques–McDaniel–Seceleanu, *IMRN*
2025(13), `rnaf183`, Open Problem 5.3](https://doi.org/10.1093/imrn/rnaf183)):
For every graded Poincaré duality `ℝ`-algebra `A` (without assuming `IsStandardGraded A`) and every
convex set `KA ⊆ A.piece 1` (without assuming `KA` is open), single-polarization
`SatisfiesHodgeRiemann A KA` implies both `SatisfiesMixedHardLefschetz A KA` and
`SatisfiesMixedHodgeRiemann A KA`. -/
def Claim.mixedPackage_of_convex_hodgeRiemann : Prop :=
  ∀ (n : ℕ) (A : GradedPoincareDualityAlgebra n) (KA : Set (A.piece 1)),
    Convex ℝ KA →
    SatisfiesHodgeRiemann A KA →
      SatisfiesMixedHardLefschetz A KA ∧ SatisfiesMixedHodgeRiemann A KA

/-- **2. Local Hodge–Riemann Semidefiniteness on the Degree-`1` Product Span** (without
`IsStandardGraded A`):
For every positively oriented open-cone graded Poincaré duality `ℝ`-algebra `(A, KA)` satisfying
`SatisfiesTensorCutHardLefschetz A KA`, every `1 ≤ r` with `2 * r ≤ n`, and every `L ∈ KA` at
which strict single-polarization `HR` holds in strictly lower degrees `k < r`, every `L`-primitive
`z ∈ A.piece r` congruent modulo `L · A.piece (r - 1)` to `degreeOneProductSpan A r` satisfies
`0 ≤ (-1)^r * A.deg (L^{n - 2r} * z * z)`. -/
def Claim.hodgeRiemann_nonneg_on_degreeOneProductSpan : Prop :=
  ∀ (n r : ℕ) (A : GradedPoincareDualityAlgebra n) (KA : Set (A.piece 1)),
    1 ≤ r →
    2 * r ≤ n →
    IsOpenConvexCone KA →
    (∃ L₀ ∈ KA, 0 < A.deg ((L₀ : A.Carrier) ^ n)) →
    SatisfiesTensorCutHardLefschetz A KA →
    ∀ L ∈ KA,
      (∀ k : ℕ, k < r → ∀ w ∈ A.piece k,
        w ≠ 0 → (L : A.Carrier) ^ (n - 2 * k + 1) * w = 0 →
          0 < (-1 : ℝ) ^ k * A.deg ((L : A.Carrier) ^ (n - 2 * k) * w * w)) →
      ∀ z ∈ A.piece r,
        (L : A.Carrier) ^ (n - 2 * r + 1) * z = 0 →
        (∃ u ∈ degreeOneProductSpan A r, ∃ v ∈ A.piece (r - 1),
          z = u + (L : A.Carrier) * v) →
          0 ≤ (-1 : ℝ) ^ r * A.deg ((L : A.Carrier) ^ (n - 2 * r) * z * z)

/-- **3. Kähler Package from Projective-Bundle Splitting Towers** (algebraic core of Grothendieck's
Standard Conjectures $B(X) / D(X) \implies I_{\mathrm{num}}(X)$ on non-standard-graded cycle
algebras):
If `(A, KA)` is a positively oriented open-cone graded Poincaré duality `ℝ`-algebra satisfying
`SatisfiesTensorCutHardLefschetz A KA` and every homogeneous `z ∈ A.piece r` (`2 ≤ r`, `2 * r ≤ n`)
splits into `degreeOneProductSpan` through a finite tower `HasProjectiveSplittingTower A KA r z`,
then `(A, KA)` satisfies the full Kähler package (`HL` and `HR` in all degrees). -/
def Claim.kahlerPackage_of_projectiveSplittingTowers : Prop :=
  ∀ (n : ℕ) (A : GradedPoincareDualityAlgebra n) (KA : Set (A.piece 1)),
    IsOpenConvexCone KA →
    (∃ L₀ ∈ KA, 0 < A.deg ((L₀ : A.Carrier) ^ n)) →
    SatisfiesTensorCutHardLefschetz A KA →
    (∀ r : ℕ, 2 ≤ r → 2 * r ≤ n → ∀ z ∈ A.piece r,
      HasProjectiveSplittingTower A KA r z) →
      SatisfiesKahlerPackage A KA

/-- **4. Tensorial and Hyperplane-Section Characterization on Standard-Graded Algebras**:
For every standard (degree-`1`-generated) graded Poincaré duality `ℝ`-algebra `A` and positively
oriented open convex cone `KA ⊆ A.piece 1`, `SatisfiesKahlerPackage A KA` holds if and only if
`SatisfiesTensorCutHardLefschetz A KA` holds. -/
def Claim.kahlerPackage_iff_tensorCutHardLefschetz : Prop :=
  ∀ (n : ℕ) (A : GradedPoincareDualityAlgebra n) (KA : Set (A.piece 1)),
    IsStandardGraded A →
    IsOpenConvexCone KA →
    (∃ L₀ ∈ KA, 0 < A.deg ((L₀ : A.Carrier) ^ n)) →
      (SatisfiesKahlerPackage A KA ↔ SatisfiesTensorCutHardLefschetz A KA)

/-- **5. Unconditional Projective-Bundle and Tensor-Cut Hard-Lefschetz Characterization of the
Kähler Package** (for arbitrary graded Poincaré duality `ℝ`-algebras, without `IsStandardGraded`):
For every formal dimension `n : ℕ`, every commutative graded Poincaré duality `ℝ`-algebra `A`, and
every nonempty open convex cone `KA ⊆ A.piece 1` positively oriented at one reference ray
(`∃ L₀ ∈ KA, 0 < A.deg (L₀ ^ n)`), `(A, KA)` satisfies `SatisfiesKahlerPackage A KA` if and only if
`(A, KA)` satisfies `SatisfiesProjectiveTensorCutHardLefschetz A KA`. -/
def Claim.kahlerPackage_iff_projectiveTensorCutHardLefschetz : Prop :=
  ∀ (n : ℕ) (A : GradedPoincareDualityAlgebra n) (KA : Set (A.piece 1)),
    IsOpenConvexCone KA →
    (∃ L₀ ∈ KA, 0 < A.deg ((L₀ : A.Carrier) ^ n)) →
      (SatisfiesKahlerPackage A KA ↔ SatisfiesProjectiveTensorCutHardLefschetz A KA)

end TruthMines.Results.TensorialHodgeRiemannCharacterization
