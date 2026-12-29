module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Data.Fintype.BigOperators
public import TruthMines.Results.KroneckerSDP.Statement.Core
public import TruthMines.Results.KroneckerSDP.Statement.Spec

/-!
# Statements for `TruthMines.Results.KroneckerSDP`

Declares the 16 soundness claims for pure-kernel Kronecker substitution, Horner row unpacking,
integer Gram / weighted Gram / block Gram / copositive quadratic forms, and polymorphic sharded
range checkers.
-/

@[expose] public section

namespace TruthMines.Results.KroneckerSDP

/-- Universal Kronecker substitution theorem: packing `lhs` ascending and `rhs` descending in
radix `radix > dim * bound * bound` recovers `∑ k, lhs k * rhs k` at slot `dim - 1` without
carry bleed from lower or upper cross terms. -/
def Claim.kronecker_dot_eq : Prop :=
  ∀ {dim bound radix : ℕ}
    (_hdim : 1 ≤ dim) (_hradix : dim * bound * bound < radix)
    (lhs rhs : Fin dim → ℕ)
    (_hlhs : ∀ k, lhs k < bound) (_hrhs : ∀ k, rhs k < bound),
    ((∑ k : Fin dim, lhs k * radix ^ k.1) *
     (∑ k : Fin dim, rhs k * radix ^ (dim - 1 - k.1)) / radix ^ (dim - 1)) % radix =
      ∑ k : Fin dim, lhs k * rhs k

/-- Soundness of `unpackRow`: for `len ≤ spec.dim`, `unpackRow spec compact len` computes
the ascending Kronecker polynomial, descending Kronecker polynomial, and entry sum of the
biased vector `k ↦ unpackBiased spec compact len k.1`, with every coordinate `< spec.cBase`. -/
def Claim.unpackRow_spec : Prop :=
  ∀ {spec : PackingSpec} (_hspec : ValidSpec spec)
    (compact len : ℕ) (_hlen : len ≤ spec.dim),
    (unpackRow spec compact len).polyAsc =
      ∑ k : Fin spec.dim, unpackBiased spec compact len k.1 * spec.rBase ^ k.1 ∧
    (unpackRow spec compact len).polyDesc =
      ∑ k : Fin spec.dim, unpackBiased spec compact len k.1 * spec.rBase ^ (spec.dim - 1 - k.1) ∧
    (unpackRow spec compact len).sumBiased =
      ∑ k : Fin spec.dim, unpackBiased spec compact len k.1 ∧
    ∀ k : Fin spec.dim, unpackBiased spec compact len k.1 < spec.cBase

/-- Exact integer identity relating the signed inner product `∑ k, x k * y k` to the biased
dot product `∑ k, a k * b k` and the biased coordinate sums. -/
def Claim.signed_dot_from_biased : Prop :=
  ∀ {dim : ℕ} (bias : ℤ)
    (x y : Fin dim → ℤ) (a b : Fin dim → ℕ)
    (_hx : ∀ k, x k + bias = (a k : ℤ)) (_hy : ∀ k, y k + bias = (b k : ℤ)),
    ∑ k : Fin dim, x k * y k =
      ((∑ k : Fin dim, a k * b k : ℕ) : ℤ) -
      bias * (((∑ k : Fin dim, a k : ℕ) + (∑ k : Fin dim, b k : ℕ) : ℕ) : ℤ) +
      (dim : ℤ) * bias * bias

/-- `kdotBiased` on two unpacked rows equals the exact biased inner product. -/
def Claim.kdotBiased_eq : Prop :=
  ∀ {spec : PackingSpec} (_hspec : ValidSpec spec)
    (compactLeft lenLeft compactRight lenRight : ℕ)
    (_hlenLeft : lenLeft ≤ spec.dim) (_hlenRight : lenRight ≤ spec.dim),
    kdotBiased spec (unpackRow spec compactLeft lenLeft) (unpackRow spec compactRight lenRight) =
      ∑ k : Fin spec.dim,
        unpackBiased spec compactLeft lenLeft k.1 * unpackBiased spec compactRight lenRight k.1

/-- `kdotSignedParts` splits the exact signed inner product into `(pos, neg) : ℕ × ℕ` with
`(pos : ℤ) - (neg : ℤ) = ∑ k, unpackEntry ... k * unpackEntry ... k`. -/
def Claim.kdotSignedParts_eq : Prop :=
  ∀ {spec : PackingSpec} (_hspec : ValidSpec spec)
    (compactLeft lenLeft compactRight lenRight : ℕ)
    (_hlenLeft : lenLeft ≤ spec.dim) (_hlenRight : lenRight ≤ spec.dim),
    let parts := kdotSignedParts spec
      (unpackRow spec compactLeft lenLeft) (unpackRow spec compactRight lenRight)
    (parts.1 : ℤ) - (parts.2 : ℤ) =
      ∑ k : Fin spec.dim,
        unpackEntry spec compactLeft lenLeft k * unpackEntry spec compactRight lenRight k

/-- `kdotSigned` on two unpacked rows equals their exact signed integer inner product. -/
def Claim.kdotSigned_eq : Prop :=
  ∀ {spec : PackingSpec} (_hspec : ValidSpec spec)
    (compactLeft lenLeft compactRight lenRight : ℕ)
    (_hlenLeft : lenLeft ≤ spec.dim) (_hlenRight : lenRight ≤ spec.dim),
    kdotSigned spec (unpackRow spec compactLeft lenLeft) (unpackRow spec compactRight lenRight) =
      ∑ k : Fin spec.dim,
        unpackEntry spec compactLeft lenLeft k * unpackEntry spec compactRight lenRight k

/-- Sum-of-squares identity for a weighted Gram quadratic form `xᵀ (L diag(w) Lᵀ) x`. -/
def Claim.weighted_gram_quadForm_eq.{u_1} : Prop :=
  ∀ {R : Type u_1} [CommRing R] {m r : ℕ}
    (L : Fin m → Fin r → R) (w : Fin r → R) (x : Fin m → R),
    ∑ i : Fin m, ∑ j : Fin m, x i * x j * (∑ k : Fin r, w k * (L i k * L j k)) =
      ∑ k : Fin r, w k * (∑ i : Fin m, L i k * x i) ^ 2

/-- Sum-of-squares identity for a rectangular Gram quadratic form `xᵀ (L Lᵀ) x`. -/
def Claim.gram_quadForm_eq.{u_1} : Prop :=
  ∀ {R : Type u_1} [CommRing R] {m r : ℕ}
    (L : Fin m → Fin r → R) (x : Fin m → R),
    ∑ i : Fin m, ∑ j : Fin m, x i * x j * (∑ k : Fin r, L i k * L j k) =
      ∑ k : Fin r, (∑ i : Fin m, L i k * x i) ^ 2

/-- Nonnegativity of a weighted integer Gram quadratic form `xᵀ (L diag(w) Lᵀ) x` over any
linearly ordered commutative ring. -/
def Claim.weighted_gram_quadForm_nonneg.{u_1} : Prop :=
  ∀ {R : Type u_1} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {m r : ℕ} (L : Fin m → Fin r → ℤ) (w : Fin r → ℕ) (x : Fin m → R),
    0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      x i * x j * ((∑ k : Fin r, (w k : ℤ) * (L i k * L j k) : ℤ) : R)

/-- Nonnegativity of a rectangular integer Gram quadratic form `xᵀ (L Lᵀ) x` over any linearly
ordered commutative ring. -/
def Claim.gram_quadForm_nonneg.{u_1} : Prop :=
  ∀ {R : Type u_1} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {m r : ℕ} (L : Fin m → Fin r → ℤ) (x : Fin m → R),
    0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      x i * x j * ((∑ k : Fin r, L i k * L j k : ℤ) : R)

/-- Nonnegativity of a sum of `blocks` heterogeneous integer Gram quadratic forms. -/
def Claim.block_gram_quadForm_nonneg.{u_1} : Prop :=
  ∀ {R : Type u_1} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {blocks : ℕ} {m r : Fin blocks → ℕ}
    (L : ∀ b : Fin blocks, Fin (m b) → Fin (r b) → ℤ)
    (x : ∀ b : Fin blocks, Fin (m b) → R),
    0 ≤ ∑ b : Fin blocks, ∑ i : Fin (m b), ∑ j : Fin (m b),
      x b i * x b j * ((∑ k : Fin (r b), L b i k * L b j k : ℤ) : R)

/-- Copositivity certificate: if `L Lᵀ ≤ M` entrywise, then `xᵀ M x ≥ 0` for every nonnegative
vector `x`. -/
def Claim.copositive_of_gram_le.{u_1} : Prop :=
  ∀ {R : Type u_1} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {m r : ℕ} (L : Fin m → Fin r → ℤ) (M : Fin m → Fin m → R)
    (_hle : ∀ i j : Fin m, ((∑ k : Fin r, L i k * L j k : ℤ) : R) ≤ M i j)
    (x : Fin m → R) (_hx : ∀ i, 0 ≤ x i),
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, x i * x j * M i j

/-- Soundness of `checkRowVs`: every element of `rows` satisfies `pred row`. -/
def Claim.checkRowVs_sound : Prop :=
  ∀ {α : Type} (pred : α → α → Bool) (row : α) (rows : List α)
    (_hchk : checkRowVs pred row rows = true),
    ∀ k (hk : k < rows.length), pred row rows[k] = true

/-- Soundness of `checkUpperRange` for a list whose `m`-th element has `idxOf rows[m] = offset + m`. -/
def Claim.checkUpperRange_sound_offset : Prop :=
  ∀ {α : Type} (idxOf : α → ℕ) (pred : α → α → Bool)
    (lo hi offset : ℕ) (rows : List α)
    (_hidx : ∀ m (hm : m < rows.length), idxOf rows[m] = offset + m)
    (_hchk : checkUpperRange idxOf pred lo hi rows = true)
    {a b : ℕ} (_ha_lo : lo ≤ offset + a) (_ha_hi : offset + a < hi)
    (hab : a ≤ b) (hb : b < rows.length),
    pred (rows[a]'(Nat.lt_of_le_of_lt hab hb)) (rows[b]'hb) = true

/-- Soundness of `checkUpperRange` for a 0-indexed list (`idxOf rows[m] = m`). -/
def Claim.checkUpperRange_sound : Prop :=
  ∀ {α : Type} (idxOf : α → ℕ) (pred : α → α → Bool)
    (lo hi : ℕ) (rows : List α)
    (_hidx : ∀ m (hm : m < rows.length), idxOf rows[m] = m)
    (_hchk : checkUpperRange idxOf pred lo hi rows = true)
    {a b : ℕ} (_ha_lo : lo ≤ a) (_ha_hi : a < hi)
    (hab : a ≤ b) (hb : b < rows.length),
    pred (rows[a]'(Nat.lt_of_le_of_lt hab hb)) (rows[b]'hb) = true

/-- Soundness of `checkListRange`: every element at index `idx ∈ [lo, hi)` satisfies `pred`. -/
def Claim.checkListRange_sound : Prop :=
  ∀ {α : Type} (pred : α → Bool)
    (lo hi : ℕ) (items : List α)
    (_hchk : checkListRange pred lo hi items = true)
    {idx : ℕ} (_hlo : lo ≤ idx) (_hhi : idx < hi) (hlt : idx < items.length),
    pred (items[idx]'hlt) = true

end TruthMines.Results.KroneckerSDP
