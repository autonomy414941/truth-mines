module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TruthMines.Core.LinearAlgebra.ArcMatrix

/-!
# Statements for Arc Matrix Kernel Rigidity, H4*(5), and Projected-NRC Obstructions

Defines the shared general arc, normal rational curve, Chowdhury left-kernel, Fan matching
kernel, and degree-`e` form-relation vocabulary, together with the four headline claims:

* `Claim.eightArcChowdhuryKernelRigidity`
* `Claim.projectedNrcDefectStratificationThree_refuted`
* `Claim.formRelationChowdhuryKernelsAndArcVanishing`
* `Claim.universal_chowdhury_double_projection`
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ArcMatrixKernelRigidity

open Finset Matrix

section GeneralArcs

variable {K : Type*} [Field K]

/-- An `m`-arc in `PG(k - 1, K)`: any `k` distinct vectors are linearly independent. -/
def IsArc {m k : ℕ} (v : Fin m → Fin k → K) : Prop :=
  ∀ idx : Fin k → Fin m, Function.Injective idx → (Matrix.of fun r => v (idx r)).det ≠ 0

/-- Explicit coordinate-elimination linear map `K^{k+1} → K^k` with kernel `K • u₀`
(provided `u₀ c₀ ≠ 0`). -/
def elimCoord {k : ℕ} (u₀ : Fin (k + 1) → K) (c₀ : Fin (k + 1)) (u : Fin (k + 1) → K) :
    Fin k → K :=
  fun j => u (c₀.succAbove j) - (u c₀ * (u₀ c₀)⁻¹) * u₀ (c₀.succAbove j)

/-- Projection of an `(m + 1)`-point configuration in `PG(k, K)` from point `x₀`, using a chosen
nonzero coordinate of `v x₀`. -/
noncomputable def projectFrom {m k : ℕ} (v : Fin (m + 1) → Fin (k + 1) → K) (x₀ : Fin (m + 1)) :
    Fin m → Fin k → K := by
  classical
  exact if h : ∃ c : Fin (k + 1), v x₀ c ≠ 0 then
    fun i => elimCoord (v x₀) (Classical.choose h) (v (x₀.succAbove i))
  else 0

/-- Homogeneous moment vector `j ↦ u^j * w^(k - 1 - j)` on the degree-`(k - 1)` rational normal
curve in `PG(k - 1, K)`. -/
def homMomentVec (k : ℕ) (u w : K) : Fin k → K :=
  fun j => u ^ (j : ℕ) * w ^ (k - 1 - (j : ℕ))

/-- A point configuration `v : Fin m → Fin k → K` lies on a normal rational curve (NRC) in
`PG(k - 1, K)` if it is projectively equivalent to `m` distinct points of the degree-`(k - 1)`
homogeneous moment curve. -/
def LiesOnNRC {m k : ℕ} (v : Fin m → Fin k → K) : Prop :=
  ∃ (P : Matrix (Fin k) (Fin k) K) (s u w : Fin m → K),
    P.det ≠ 0 ∧ (∀ i, s i ≠ 0) ∧
    (∀ i j, i ≠ j → u i * w j - u j * w i ≠ 0) ∧
    ∀ i, s i • P.mulVec (v i) = homMomentVec k (u i) (w i)

end GeneralArcs

section ChowdhuryDefinitions

variable {K : Type*} [Field K]

/-- Determinant `det(v u, v_{C_0}, ..., v_{C_r})` with `C` in its inherited order from `Fin m`
(and `0` if `C.card ≠ r + 1`). Matches the exact sign-free row convention of Chowdhury's matrix. -/
noncomputable def detRow {m r : ℕ} (v : Fin m → Fin (r + 2) → K)
    (u : Fin m) (C : Finset (Fin m)) : K :=
  if hC : C.card = r + 1 then
    (Matrix.of (Fin.cons (v u) (fun j : Fin (r + 1) => v (C.orderEmbOfFin hC j)))).det
  else 0

/-- Membership of `y : Finset (Fin m) → K` in the left kernel of Chowdhury's matrix `M_v^{↑e}`
(`k = r + 2`, rows indexed by `(r + 1)`-subsets, columns by disjoint `(S, U)` with `|S| = r, |U| = e`). -/
def InChowdhuryLeftKernel {m r : ℕ} (v : Fin m → Fin (r + 2) → K) (e : ℕ)
    (y : Finset (Fin m) → K) : Prop :=
  ∀ S U : Finset (Fin m), S.card = r → U.card = e → Disjoint S U →
    ∑ i ∈ Finset.univ \ S,
      y (insert i S) * ∏ u ∈ U, detRow v u (insert i S) = 0

/-- Transversal subset selected from an `n`-matching `p` by a Boolean choice vector `σ`. -/
def matchingTransversal {α : Type*} [DecidableEq α] {n : ℕ}
    (p : Fin n → α × α) (σ : Fin n → Bool) : Finset α :=
  Finset.univ.image (fun t : Fin n => if σ t then (p t).2 else (p t).1)

/-- Sign `(-1)^{|σ|}` of a Boolean choice vector `σ : Fin n → Bool`. -/
def matchingSign {n : ℕ} (σ : Fin n → Bool) : K :=
  (-1 : K) ^ ((Finset.univ.filter (fun t : Fin n => σ t = true)).card)

/-- Validity of an `n`-matching `p` inside a finite set `Y`: all `2n` endpoints lie in `Y`
and are pairwise distinct. -/
def IsMatchingIn {α : Type*} [DecidableEq α] {n : ℕ} (Y : Finset α) (p : Fin n → α × α) : Prop :=
  (∀ t : Fin n, (p t).1 ∈ Y ∧ (p t).2 ∈ Y ∧ (p t).1 ≠ (p t).2) ∧
  (∀ t₁ t₂ : Fin n, t₁ ≠ t₂ →
    (p t₁).1 ≠ (p t₂).1 ∧ (p t₁).1 ≠ (p t₂).2 ∧
    (p t₁).2 ≠ (p t₂).1 ∧ (p t₁).2 ≠ (p t₂).2)

/-- Membership of `y` in Fan's higher matching kernel `ker D_{r+1}^{(e)}(v)` (`k = r + 2`):
for every `e`-subset `U` and every `(r + 1)`-matching `p` in `Fin m \ U`, the alternating
transversal sum of `y(C) * ∏_{u ∈ U} detRow v u C` vanishes. -/
def InFanKernelD {m r : ℕ} (v : Fin m → Fin (r + 2) → K) (e : ℕ)
    (y : Finset (Fin m) → K) : Prop :=
  ∀ (U : Finset (Fin m)) (p : Fin (r + 1) → Fin m × Fin m),
    U.card = e → IsMatchingIn (Finset.univ \ U) p →
    ∑ σ : Fin (r + 1) → Bool,
      matchingSign (K := K) σ * y (matchingTransversal p σ) *
        ∏ u ∈ U, detRow v u (matchingTransversal p σ) = 0

end ChowdhuryDefinitions

section FormRelationDefinitions

variable {K : Type*} [Field K]

/-- `c` is a linear relation among the values at the points `v i` of all products of `e` linear
forms (equivalently, of all forms of degree `e`). -/
def IsFormRelation {m n : ℕ} (v : Fin m → Fin n → K) (e : ℕ) (c : Fin m → K) : Prop :=
  ∀ w : Fin e → Fin n → K, ∑ i, c i * ∏ t, (∑ j, w t j * v i j) = 0

/-- The maximal minor of the relation matrix `(c a j)` on the columns `j ∈ C`. -/
noncomputable def relationMinor {m r : ℕ} (c : Fin (r + 1) → Fin m → K)
    (C : Finset (Fin m)) : K :=
  if hC : C.card = r + 1 then
    (Matrix.of fun (j : Fin (r + 1)) (a : Fin (r + 1)) => c a (C.orderEmbOfFin hC j)).det
  else 0

end FormRelationDefinitions

end TruthMines.ArcMatrixKernelRigidity

namespace TruthMines.Results.ArcMatrixKernelRigidity

open Matrix TruthMines.ArcMatrixKernelRigidity

/-- Complete normal-rational-curve characterization of rank deficiency in Chowdhury's lifted
arc matrix `M_v^{↑1}` on eight-arcs in `PG(4, K)` in characteristic three, together with
unconditional full row rank on all eight-arcs outside characteristics two and three. -/
def Claim.eightArcChowdhuryKernelRigidity : Prop :=
  (∀ (K : Type) [Field K] [CharP K 3] (v : Fin 8 → Fin 5 → K),
    TruthMines.Core.LinearAlgebra.ArcMatrix.IsArc (Matrix.of v) →
      ((∃ y : Finset (Fin 8) → K,
          (∃ C : TruthMines.Core.LinearAlgebra.ArcMatrix.Row 8 4, y C.val ≠ 0) ∧
          (TruthMines.Core.LinearAlgebra.ArcMatrix.chowdhury (Matrix.of v) 1)ᵀ.mulVec
            (fun C : TruthMines.Core.LinearAlgebra.ArcMatrix.Row 8 4 => y C.val) = 0) ↔
        LiesOnNRC v)) ∧
  (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
    ∀ (v : Fin 8 → Fin 5 → K),
      TruthMines.Core.LinearAlgebra.ArcMatrix.IsArc (Matrix.of v) →
      ∀ (y : Finset (Fin 8) → K),
        (TruthMines.Core.LinearAlgebra.ArcMatrix.chowdhury (Matrix.of v) 1)ᵀ.mulVec
          (fun C : TruthMines.Core.LinearAlgebra.ArcMatrix.Row 8 4 => y C.val) = 0 →
        ∀ C : TruthMines.Core.LinearAlgebra.ArcMatrix.Row 8 4, y C.val = 0)

/-- Refutation of proposed three-defect normal-rational-curve stratification for rank-deficient
`M_v^{↑1}` on twelve-arcs in `PG(6, F)`: it is false that every twelve-arc with nontrivial
`M_v^{↑1}` left kernel contains a ten-point subarc lying on a normal rational sextic curve. -/
def Claim.projectedNrcDefectStratificationThree_refuted : Prop :=
  ¬ ∀ (K : Type) [Field K] (v : Fin 12 → Fin 7 → K), IsArc v →
    (∃ y : Finset (Fin 12) → K,
      (∃ C : Finset (Fin 12), C.card = 6 ∧ y C ≠ 0) ∧
      InChowdhuryLeftKernel v 1 y) →
    ∃ f : Fin 10 ↪ Fin 12, LiesOnNRC (fun i => v (f i))

/-- Cayley–Bacharach degree-`e` hypersurface form relations induce left-kernel vectors of
Chowdhury's arc matrix `M_v^{↑e}` in all characteristics and vanish identically on projective
`m`-arcs throughout `r + 2 ≤ m ≤ e (r + 1) + 1` (yielding vanishing at the one-step `H4*`
threshold `m = 3 r - 1`, `e = r - 2` for `r ≥ 4` as a corollary). -/
def Claim.formRelationChowdhuryKernelsAndArcVanishing : Prop :=
  (∀ (K : Type) [Field K] {m r e : ℕ} (v : Fin m → Fin (r + 2) → K),
    Even e → 0 < e → ∀ {c : Fin m → K}, IsFormRelation v e c →
      InChowdhuryLeftKernel v e (fun C => ∏ j ∈ C, c j)) ∧
  (∀ (K : Type) [Field K] {m r e : ℕ} (v : Fin m → Fin (r + 2) → K),
    Odd e → ∀ {c : Fin (r + 1) → Fin m → K}, (∀ a, IsFormRelation v e (c a)) →
      InChowdhuryLeftKernel v e (relationMinor c)) ∧
  (∀ (K : Type) [Field K] {m r e : ℕ} (v : Fin m → Fin (r + 2) → K),
    IsArc v → r + 2 ≤ m → m ≤ e * (r + 1) + 1 →
      ∀ {c : Fin m → K}, IsFormRelation v e c → c = 0) ∧
  (∀ (K : Type) [Field K] {r : ℕ}, 4 ≤ r →
    ∀ (v : Fin (3 * r - 1) → Fin (r + 2) → K), IsArc v →
      ∀ {c : Fin (3 * r - 1) → K}, IsFormRelation v (r - 2) c → c = 0)

/-- Universal double-projection of Chowdhury left-kernel vectors into projected Chowdhury and
Fan kernels. -/
def Claim.universal_chowdhury_double_projection.{u_1} : Prop :=
  ∀ {K : Type u_1} [Field K]
    {m r e : ℕ} (_hmr : r + 2 ≤ m)
    {v : Fin (m + 2) → Fin (r + 4) → K} (_hv : IsArc v)
    (x₁ : Fin (m + 2)) (x₂' : Fin (m + 1))
    {y : Finset (Fin (m + 2)) → K} (_hy : InChowdhuryLeftKernel v e y),
    let v₁ := projectFrom v x₁
    let v₂ := projectFrom v₁ x₂'
    let emb : Fin m ↪o Fin (m + 2) := x₂'.succAboveOrderEmb.trans x₁.succAboveOrderEmb
    ∃ y₂ : Finset (Fin m) → K,
      InChowdhuryLeftKernel v₂ e y₂ ∧
      ((2 : K) ≠ 0 → m = 2 * r + 3 + e → InFanKernelD v₂ e y₂) ∧
      ∀ A : Finset (Fin m),
        y₂ A ≠ 0 ↔ y (insert x₁ (insert (x₁.succAbove x₂') (A.map emb.toEmbedding))) ≠ 0

end TruthMines.Results.ArcMatrixKernelRigidity
