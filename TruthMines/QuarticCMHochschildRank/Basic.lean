module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# Exterior-Algebra Hochschild Contraction for Abelian Varieties of Quartic CM Weil Type

This module defines the canonical Hochschild–Kostant–Rosenberg (HKR) polyvector contraction action
directly on Mathlib's `ExteriorAlgebra`, modeling the Dolbeault / Hodge cohomology ring
`H^*(A) = ⋀^*(H^{1,0}(A) ⊕ H^{0,1}(A))` and the Hochschild polyvector algebra
`HH^*(A) ≅ HT^*(A) = ⋀^*(H^0(T_A) ⊕ H^{0,1}(A))` of an abelian variety `A` of dimension `d`
(following Căldăraru 2005, Calaque–Rossi–Van den Bergh 2012, and Bhattacharjee–Bhattacharya,
*Secant Objects for Weil Classes on Abelian Varieties*, Setup 4 & Theorems 40–41):

* `DolbeaultCohomology K d`: the `2^(2d)`-dimensional exterior algebra
  `ExteriorAlgebra K (HolCotangent K d × AntiCotangent K d)`.
* `HochschildPolyvectors K d`: the `2^(2d)`-dimensional exterior algebra
  `ExteriorAlgebra K (Module.Dual K (HolCotangent K d) × AntiCotangent K d)`.
* `hochschildAction`: the canonical `K`-algebra action of `HochschildPolyvectors K d` on
  `DolbeaultCohomology K d`, lifted via `ExteriorAlgebra.lift` from interior contraction
  `CliffordAlgebra.contractLeft` along `H^0(T_A)` plus exterior multiplication along `H^{0,1}(A)`
  (proved well-defined via `hochschildGenOp_sq_zero`).
* `hochschildContraction k γ`: the `K`-linear contraction operator
  `⋀[K]^k (HochschildGen K d) →ₗ[K] DolbeaultCohomology K d` into a cohomology class `γ`.
* `hochschildContractionRank2 γ`: the genuine degree-2 Hochschild contraction rank
  `Module.finrank K (LinearMap.range (hochschildContraction 2 γ))`.
* `placeTheta₁`, `placeTheta₂`, `placeWeil₁`, `placeWeil₂`, `quarticCMCharDeg`,
  `quarticCMCharacter`: explicit two-place RM `(1,1)` polarizations and rational `(2,2)` `F`-Weil
  classes inside `DolbeaultCohomology K 8` for an eight-dimensional abelian variety of quartic CM
  Weil type (`(m, n) = (2, 2)`), together with Newton's Chern-class recursion
  `IsChernSeriesThrough` and codimension-two regular-immersion Hankel identities `HasChernMinor`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.QuarticCMHochschildRank

open scoped BigOperators ExteriorAlgebra

section GeneralHochschildExteriorAction

variable (K : Type*) [CommRing K] (d : ℕ)

/-- Holomorphic `(1,0)`-cotangent space `H^{1,0}(A) ≅ K^d`. -/
abbrev HolCotangent : Type _ := Fin d → K

/-- Antiholomorphic `(0,1)`-cotangent space `H^{0,1}(A) ≅ K^d`. -/
abbrev AntiCotangent : Type _ := Fin d → K

/-- Total degree-1 cotangent space `H^1(A) = H^{1,0}(A) ⊕ H^{0,1}(A) ≅ K^d × K^d`. -/
abbrev CotangentSpace : Type _ := HolCotangent K d × AntiCotangent K d

/-- Dolbeault / Hodge exterior algebra `H^*(A) = ⋀^*(H^{1,0}(A) ⊕ H^{0,1}(A))`. -/
abbrev DolbeaultCohomology : Type _ := ExteriorAlgebra K (CotangentSpace K d)

/-- Degree-1 Hochschild polyvector space `HH^1(A) ≅ H^0(T_A) ⊕ H^{0,1}(A)`. -/
abbrev HochschildGen : Type _ := Module.Dual K (HolCotangent K d) × AntiCotangent K d

/-- Full Hochschild polyvector exterior algebra `HH^*(A) ≅ ⋀^*(H^0(T_A) ⊕ H^{0,1}(A))`. -/
abbrev HochschildPolyvectors : Type _ := ExteriorAlgebra K (HochschildGen K d)

variable {K d}

/-- Linear extension of a holomorphic tangent vector `ξ ∈ (H^{1,0})^*` to `(H^{1,0} ⊕ H^{0,1})^*`
vanishing on `H^{0,1}`. -/
def liftHolDual (ξ : Module.Dual K (HolCotangent K d)) :
    Module.Dual K (CotangentSpace K d) :=
  ξ ∘ₗ LinearMap.fst K (HolCotangent K d) (AntiCotangent K d)

@[simp]
lemma liftHolDual_apply (ξ : Module.Dual K (HolCotangent K d)) (v : CotangentSpace K d) :
    liftHolDual ξ v = ξ v.1 := rfl

/-- Action of a degree-1 Hochschild generator `(ξ, η) ∈ H^0(T_A) ⊕ H^{0,1}(A)` on
`DolbeaultCohomology K d`: interior contraction by `ξ` along `H^{1,0}` plus left exterior wedge
multiplication by `(0, η)` along `H^{0,1}`. -/
def hochschildGenOp :
    HochschildGen K d →ₗ[K] Module.End K (DolbeaultCohomology K d) where
  toFun p :=
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (CotangentSpace K d)))
        (liftHolDual p.1) +
      LinearMap.mulLeft K (ExteriorAlgebra.ι K ((0 : HolCotangent K d), p.2))
  map_add' p q := by
    ext ω
    simp only [Prod.fst_add, Prod.snd_add, liftHolDual, LinearMap.add_comp, map_add,
      LinearMap.add_apply, LinearMap.mulLeft_apply]
    have hpair : ((0 : HolCotangent K d), p.2 + q.2) =
        ((0 : HolCotangent K d), p.2) + ((0 : HolCotangent K d), q.2) := by
      ext <;> simp
    rw [hpair, map_add, add_mul]
    abel
  map_smul' c p := by
    ext ω
    simp only [Prod.smul_fst, Prod.smul_snd, liftHolDual, LinearMap.smul_comp, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply, RingHom.id_apply]
    have hpair : ((0 : HolCotangent K d), c • p.2) = c • ((0 : HolCotangent K d), p.2) := by
      ext <;> simp
    rw [hpair, map_smul, smul_mul_assoc, smul_add]

/-- Every degree-1 Hochschild generator `(ξ, η)` squares to `0` as an endomorphism of
`DolbeaultCohomology K d`, because interior contraction along `H^{1,0}` and exterior multiplication
along `H^{0,1}` involve disjoint summands and therefore anticommute. -/
theorem hochschildGenOp_sq_zero (p : HochschildGen K d) :
    hochschildGenOp p * hochschildGenOp p = 0 := by
  ext ω
  simp only [Module.End.mul_apply, LinearMap.zero_apply, hochschildGenOp, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.add_apply, LinearMap.mulLeft_apply]
  rw [map_add, mul_add]
  have hcc :
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (CotangentSpace K d)))
        (liftHolDual p.1)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (CotangentSpace K d)))
          (liftHolDual p.1) ω) = 0 :=
    CliffordAlgebra.contractLeft_contractLeft (liftHolDual p.1) ω
  have hww :
      ExteriorAlgebra.ι K ((0 : HolCotangent K d), p.2) *
        (ExteriorAlgebra.ι K ((0 : HolCotangent K d), p.2) * ω) = 0 := by
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  have hcw :
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (CotangentSpace K d)))
        (liftHolDual p.1)
        (ExteriorAlgebra.ι K ((0 : HolCotangent K d), p.2) * ω) =
      -(ExteriorAlgebra.ι K ((0 : HolCotangent K d), p.2) *
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (CotangentSpace K d)))
          (liftHolDual p.1) ω) := by
    have h :=
      CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm K (CotangentSpace K d)))
        (liftHolDual p.1) ((0 : HolCotangent K d), p.2) ω
    simpa [liftHolDual] using h
  rw [hcc, hww, hcw, zero_add, add_zero, neg_add_cancel]

/-- Canonical HKR `K`-algebra action `HH^*(A) →ₐ[K] End_K(H^*(A))` lifted from `hochschildGenOp`
via the universal property `ExteriorAlgebra.lift`. -/
def hochschildAction :
    HochschildPolyvectors K d →ₐ[K] Module.End K (DolbeaultCohomology K d) :=
  ExteriorAlgebra.lift K ⟨hochschildGenOp, hochschildGenOp_sq_zero⟩

/-- The `K`-linear degree-`k` Hochschild contraction map `HT^k(A) →ₗ[K] H^*(A)` sending a degree-`k`
polyvector `Ξ ∈ ⋀[K]^k (H^0(T_A) ⊕ H^{0,1}(A))` to `Ξ ⌟ γ`. -/
def hochschildContraction (k : ℕ) (γ : DolbeaultCohomology K d) :
    (⋀[K]^k (HochschildGen K d)) →ₗ[K] DolbeaultCohomology K d where
  toFun Ξ := hochschildAction (Ξ : HochschildPolyvectors K d) γ
  map_add' Ξ₁ Ξ₂ := by
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
  map_smul' c Ξ := by
    simp only [SetLike.val_smul, AlgHom.map_smul_of_tower, LinearMap.smul_apply, RingHom.id_apply]

/-- The degree-2 Hochschild contraction rank `rk(· ⌟ γ : HT^2(A) → H^*(A))`, defined directly as
the `K`-dimension of the image of `hochschildContraction 2 γ` on Mathlib's `ExteriorAlgebra`. -/
def hochschildContractionRank2 (γ : DolbeaultCohomology K d) : ℕ :=
  Module.finrank K (LinearMap.range (hochschildContraction (K := K) (d := d) 2 γ))

end GeneralHochschildExteriorAction

section QuarticCMEightfold

variable {K : Type*} [CommRing K]

/-- Standard `i`-th holomorphic `(1,0)` generator `dz_i` in `DolbeaultCohomology K d`. -/
def holGen {d : ℕ} (i : Fin d) : DolbeaultCohomology K d :=
  ExteriorAlgebra.ι K (Pi.single i (1 : K), 0)

/-- Standard `i`-th antiholomorphic `(0,1)` generator `d z̄_i` in `DolbeaultCohomology K d`. -/
def antiGen {d : ℕ} (i : Fin d) : DolbeaultCohomology K d :=
  ExteriorAlgebra.ι K (0, Pi.single i (1 : K))

/-- Rational `(1,1)` RM divisor form `θ_p(u)` at place `p` (with coordinate offset `0` or `4`) in
`DolbeaultCohomology K 8`, representing the `K[α]/(α² + 3u)`-Hermitian trace pairing on a rank-2
module over `K[α]/(α² + 3u)`. -/
def placeThetaForm (u : K) (off : Fin 2) : DolbeaultCohomology K 8 :=
  let o : ℕ := 4 * off.val
  (3 * u) • (holGen ⟨o + 0, by omega⟩ * antiGen ⟨o + 0, by omega⟩) +
            (holGen ⟨o + 1, by omega⟩ * antiGen ⟨o + 1, by omega⟩) +
  (3 * u) • (holGen ⟨o + 2, by omega⟩ * antiGen ⟨o + 2, by omega⟩) +
            (holGen ⟨o + 3, by omega⟩ * antiGen ⟨o + 3, by omega⟩)

/-- Rational `(2,2)` `F`-Weil form `w_p(u)` at place `off` (with coordinate offset `0` or `4`) in
`DolbeaultCohomology K 8`, defined over `K` as the normalized imaginary part of the
`K[α]/(α² + 3u)`-determinant `4`-form so that `placeThetaForm u off * placeWeilForm u off = 0` and
`placeWeilForm u off * placeWeilForm u off = (216 * u ^ 3) • placeTopForm off`
(`= u • (placeThetaForm u off) ^ 4`, proved in `PlaceRelations.lean` and `TwoPlaceBridge.lean`). -/
def placeWeilForm (u : K) (off : Fin 2) : DolbeaultCohomology K 8 :=
  let o : ℕ := 4 * off.val
  let a0 := holGen (K := K) (d := 8) ⟨o + 0, by omega⟩
  let a1 := holGen (K := K) (d := 8) ⟨o + 1, by omega⟩
  let a2 := holGen (K := K) (d := 8) ⟨o + 2, by omega⟩
  let a3 := holGen (K := K) (d := 8) ⟨o + 3, by omega⟩
  let b0 := antiGen (K := K) (d := 8) ⟨o + 0, by omega⟩
  let b1 := antiGen (K := K) (d := 8) ⟨o + 1, by omega⟩
  let b2 := antiGen (K := K) (d := 8) ⟨o + 2, by omega⟩
  let b3 := antiGen (K := K) (d := 8) ⟨o + 3, by omega⟩
  (9 * u ^ 2) • (a1 * a2 * b0 * b2) +
  (9 * u ^ 2) • (a0 * a3 * b0 * b2) +
  (9 * u ^ 2) • (a0 * a2 * b1 * b2) -
  (3 * u)     • (a1 * a3 * b1 * b2) +
  (9 * u ^ 2) • (a0 * a2 * b0 * b3) -
  (3 * u)     • (a1 * a3 * b0 * b3) -
  (3 * u)     • (a1 * a2 * b1 * b3) -
  (3 * u)     • (a0 * a3 * b1 * b3)

/-- First real-place `(1,1)` RM polarization form `θ₁(u) ∈ DolbeaultCohomology K 8`. -/
def placeTheta₁ (u : K) : DolbeaultCohomology K 8 := placeThetaForm u 0

/-- Second real-place `(1,1)` RM polarization form `θ₂(v) ∈ DolbeaultCohomology K 8`. -/
def placeTheta₂ (v : K) : DolbeaultCohomology K 8 := placeThetaForm v 1

/-- First real-place `(2,2)` rational `F`-Weil form `w₁(u) ∈ DolbeaultCohomology K 8`. -/
def placeWeil₁ (u : K) : DolbeaultCohomology K 8 := placeWeilForm u 0

/-- Second real-place `(2,2)` rational `F`-Weil form `w₂(v) ∈ DolbeaultCohomology K 8`. -/
def placeWeil₂ (v : K) : DolbeaultCohomology K 8 := placeWeilForm v 1

/-- Newton's Chern-class recursion through degree `N` in any `K`-algebra `A`:
`c 0 = 1` and `k • c k = ∑_{i=0}^{k-1} (-1)^i (i+1)! • (γ_{i+1} * c_{k-1-i})` for `1 ≤ k ≤ N`. -/
def IsChernSeriesThrough (K : Type*) [CommRing K] {A : Type*} [Ring A] [Algebra K A]
    (N : ℕ) (γ_deg : ℕ → A) (c : ℕ → A) : Prop :=
  c 0 = 1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N →
    (k : K) • c k = ∑ i ∈ Finset.range k,
      ((-1 : K) ^ i * ((i + 1).factorial : K)) • (γ_deg (i + 1) * c (k - 1 - i))

/-- Algebraic Hankel minor identity `c_i * c_j = c_{i-1} * c_{j+1}` for a sequence `c : ℕ → A`
(motivated geometrically by codimension-two regular immersions; see `Main.lean` for scope). -/
def HasChernMinor {A : Type*} [Mul A] (c : ℕ → A) (i j : ℕ) : Prop :=
  c i * c j = c (i - 1) * c (j + 1)

end QuarticCMEightfold

section QuarticCMFieldCharacters

variable {K : Type*} [Field K]

/-- Degree-`(k, k)` component `γ_k ∈ DolbeaultCohomology K 8` of the rational two-place quartic-CM
Chern character `γ = ∑_{0 ≤ i, j ≤ 4} (e_{ij} / (i! j!)) θ₁^i θ₂^j + w₁ + w₂`. -/
def quarticCMCharDeg (u v : K) (e : Matrix (Fin 5) (Fin 5) K) (k : ℕ) :
    DolbeaultCohomology K 8 :=
  (∑ i : Fin 5, ∑ j : Fin 5,
    if i.val + j.val = k then
      (e i j / ((i.val.factorial : K) * (j.val.factorial : K))) •
        (placeTheta₁ u ^ i.val * placeTheta₂ v ^ j.val)
    else 0) +
  (if k = 2 then placeWeil₁ u + placeWeil₂ v else 0)

/-- Total rational two-place quartic-CM Chern character
`γ = ∑_{k=0}^8 γ_k ∈ DolbeaultCohomology K 8`. -/
def quarticCMCharacter (u v : K) (e : Matrix (Fin 5) (Fin 5) K) :
    DolbeaultCohomology K 8 :=
  ∑ k ∈ Finset.range 9, quarticCMCharDeg u v e k

end QuarticCMFieldCharacters

end TruthMines.QuarticCMHochschildRank
