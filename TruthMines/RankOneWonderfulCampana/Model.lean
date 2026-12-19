module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Rat.Init
public import TruthMines.Core.NumberTheory.Campana.Powerful

/-!
# Rank-one wonderful compactification of `PGL₂` and projective Campana points

For `G = PGL₂`, the wonderful compactification is the projective space
`X = ℙ(Mat₂) ≅ ℙ³` over `ℚ`, with smooth boundary divisor `Q = {a d - b c = 0}` given by
the determinant quadric surface (`X \ Q = PGL₂`). On the standard smooth integral model
`(ℙ³_ℤ, (1 - 1 / m) Q)` (`m ≥ 2`), every rational point `P ∈ ℙ³(ℚ)` is represented
uniquely up to sign `±1` by a primitive integer `2 × 2` matrix
`M = ((a, b), (c, d)) ∈ ℤ⁴_prim` (`gcd(|a|, |b|, |c|, |d|) = 1`), its naive projective
Weil height is `H(P) = max(|a|, |b|, |c|, |d|)`, and its local intersection multiplicity
with `Q` at every prime `p` is `v_p(a d - b c)` (since `p` cannot divide all four entries
of a primitive matrix). Thus `P ∈ (ℙ³ \ Q)(ℚ) = PGL₂(ℚ)` is a Campana orbifold point of
weight `m` if and only if `a d - b c ≠ 0` and `|a d - b c|` is `m`-full
(`TruthMines.Core.NumberTheory.Campana.Full m (a * d - b * c).natAbs`).

This module defines:
* Primitive `2 × 2` integer matrices `Mat2`, `PrimMat2`, and the projective space
  `ProjMat2 = PrimMat2 / {±1}` together with its canonical injection into rational
  `2 × 2` projective classes (`RatMat2 / ℚˣ`);
* Well-defined projective height `ProjMat2.height`, unsigned determinant `ProjMat2.detNat`,
  Campana predicate `ProjMat2.IsCampana m`, and finite counting set `campanaPoints m B`;
* Explicit non-vacuity witnesses (both in `SL₂(ℤ)` and with arbitrary `m`-th power
  determinant `2^m`);
* Exact cancellation between the `2`-to-`1` projective sign quotient `{±I₂}` and the
  determinant-reversing column involution `(a, b, c, d) ↦ (a, -b, c, -d)`, reducing
  `#(campanaPoints m B)` to the sum of positive fixed-determinant primitive matrix counts
  `primCount n ⌊B⌋₊` over `m`-full determinants `1 ≤ n ≤ 2 ⌊B⌋₊²`.
-/

open Finset
open TruthMines.Core.NumberTheory.Campana (Full full_power)
open scoped Classical

@[expose] public noncomputable section

namespace RankOneWonderfulCampana

/-! ## Integer `2 × 2` matrices, primitivity, and involutions -/

/-- An integer `2 × 2` matrix `((a, b), (c, d))`. -/
structure Mat2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

namespace Mat2

@[ext]
lemma ext {M N : Mat2} (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) :
    M = N := by
  cases M; cases N; congr

/-- Determinant `a d - b c` of a `2 × 2` integer matrix. -/
def det (M : Mat2) : ℤ := M.a * M.d - M.b * M.c

/-- Unsigned determinant `|a d - b c| : ℕ`. -/
def detNat (M : Mat2) : ℕ := M.det.natAbs

/-- Maximum coordinate absolute value `max(|a|, |b|, |c|, |d|)`. -/
def height (M : Mat2) : ℕ :=
  max (max M.a.natAbs M.b.natAbs) (max M.c.natAbs M.d.natAbs)

/-- Greatest common divisor of the four entries of `M`. -/
def content (M : Mat2) : ℕ :=
  Nat.gcd (Nat.gcd M.a.natAbs M.b.natAbs) (Nat.gcd M.c.natAbs M.d.natAbs)

/-- Primitivity of an integer `2 × 2` matrix (`gcd(|a|, |b|, |c|, |d|) = 1`). -/
def IsPrimitive (M : Mat2) : Prop := M.content = 1

instance (M : Mat2) : Decidable M.IsPrimitive :=
  inferInstanceAs (Decidable (M.content = 1))

/-- Scalar negation `-M = ((-a, -b), (-c, -d))`. -/
def neg (M : Mat2) : Mat2 := ⟨-M.a, -M.b, -M.c, -M.d⟩

instance : Neg Mat2 := ⟨neg⟩

@[simp] lemma neg_a (M : Mat2) : (-M).a = -M.a := rfl
@[simp] lemma neg_b (M : Mat2) : (-M).b = -M.b := rfl
@[simp] lemma neg_c (M : Mat2) : (-M).c = -M.c := rfl
@[simp] lemma neg_d (M : Mat2) : (-M).d = -M.d := rfl

@[simp] lemma neg_neg_self (M : Mat2) : -(-M) = M := by
  ext <;> simp

@[simp] lemma det_neg (M : Mat2) : (-M).det = M.det := by
  simp only [det, neg_a, neg_b, neg_c, neg_d]
  ring

@[simp] lemma detNat_neg (M : Mat2) : (-M).detNat = M.detNat := by
  simp [detNat]

@[simp] lemma height_neg (M : Mat2) : (-M).height = M.height := by
  simp [height]

@[simp] lemma content_neg (M : Mat2) : (-M).content = M.content := by
  simp [content]

@[simp] lemma isPrimitive_neg (M : Mat2) : (-M).IsPrimitive ↔ M.IsPrimitive := by
  simp [IsPrimitive]

lemma ne_neg_of_isPrimitive {M : Mat2} (h : M.IsPrimitive) : M ≠ -M := by
  intro he
  have ha : M.a = 0 := by have := congrArg Mat2.a he; dsimp at this; omega
  have hb : M.b = 0 := by have := congrArg Mat2.b he; dsimp at this; omega
  have hc : M.c = 0 := by have := congrArg Mat2.c he; dsimp at this; omega
  have hd : M.d = 0 := by have := congrArg Mat2.d he; dsimp at this; omega
  unfold IsPrimitive content at h
  simp [ha, hb, hc, hd] at h

/-- Column negation `(a, b, c, d) ↦ (a, -b, c, -d)`, which reverses the sign of `det`
while preserving `height` and `IsPrimitive`. -/
def flipCol (M : Mat2) : Mat2 := ⟨M.a, -M.b, M.c, -M.d⟩

@[simp] lemma flipCol_flipCol (M : Mat2) : M.flipCol.flipCol = M := by
  ext <;> simp [flipCol]

@[simp] lemma det_flipCol (M : Mat2) : M.flipCol.det = -M.det := by
  simp only [det, flipCol]
  ring

@[simp] lemma height_flipCol (M : Mat2) : M.flipCol.height = M.height := by
  simp [height, flipCol]

@[simp] lemma content_flipCol (M : Mat2) : M.flipCol.content = M.content := by
  simp [content, flipCol]

@[simp] lemma isPrimitive_flipCol (M : Mat2) : M.flipCol.IsPrimitive ↔ M.IsPrimitive := by
  simp [IsPrimitive]

lemma height_le_iff {M : Mat2} {N : ℕ} :
    M.height ≤ N ↔
      M.a.natAbs ≤ N ∧ M.b.natAbs ≤ N ∧ M.c.natAbs ≤ N ∧ M.d.natAbs ≤ N := by
  unfold height
  omega

lemma detNat_le_two_mul_sq {M : Mat2} {N : ℕ} (h : M.height ≤ N) :
    M.detNat ≤ 2 * N ^ 2 := by
  obtain ⟨ha, hb, hc, hd⟩ := height_le_iff.mp h
  unfold detNat det
  have h1 : (M.a * M.d - M.b * M.c).natAbs ≤ (M.a * M.d).natAbs + (M.b * M.c).natAbs := by
    simpa [sub_eq_add_neg] using Int.natAbs_add_le (M.a * M.d) (-(M.b * M.c))
  rw [Int.natAbs_mul, Int.natAbs_mul] at h1
  have h2 : M.a.natAbs * M.d.natAbs ≤ N * N := Nat.mul_le_mul ha hd
  have h3 : M.b.natAbs * M.c.natAbs ≤ N * N := Nat.mul_le_mul hb hc
  calc
    (M.a * M.d - M.b * M.c).natAbs ≤ N * N + N * N := by omega
    _ = 2 * N ^ 2 := by ring

/-- Equivalence between `Mat2` and `ℤ × ℤ × ℤ × ℤ` for finite box enumeration. -/
def equivTuple : Mat2 ≃ ℤ × ℤ × ℤ × ℤ where
  toFun M := (M.a, M.b, M.c, M.d)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv M := by cases M; rfl
  right_inv t := by rcases t with ⟨_, _, _, _⟩; rfl

end Mat2

/-! ## Projective space `ℙ(Mat₂)(ℚ) ≅ ℙ³(ℚ)` and rational homothety faithfulness -/

/-- The type of primitive `2 × 2` integer matrices. -/
abbrev PrimMat2 := {M : Mat2 // M.IsPrimitive}

/-- Projective sign equivalence `M₁ = ±M₂` on primitive `2 × 2` integer matrices. -/
def projSetoid : Setoid PrimMat2 where
  r M N := M.1 = N.1 ∨ M.1 = -N.1
  iseqv := {
    refl := fun M => Or.inl rfl
    symm := by
      rintro M N (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, Mat2.neg_neg_self])
    trans := by
      rintro M N P (h₁ | h₁) (h₂ | h₂)
      · exact Or.inl (h₁.trans h₂)
      · exact Or.inr (h₁.trans h₂)
      · exact Or.inr (by rw [h₁, h₂])
      · exact Or.inl (by rw [h₁, h₂, Mat2.neg_neg_self])
  }

/-- Rational projective points `ℙ(Mat₂)(ℚ) ≅ ℙ³(ℚ)` represented as primitive integer
`2 × 2` matrices modulo `{±1}`. -/
abbrev ProjMat2 := Quotient projSetoid

/-- Rational `2 × 2` matrices for verifying equivalence with `ℚˣ`-homothety classes. -/
structure RatMat2 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

/-- Cast an integer `2 × 2` matrix to `RatMat2`. -/
def Mat2.toRat (M : Mat2) : RatMat2 := ⟨M.a, M.b, M.c, M.d⟩

/-- Two primitive integer matrices have `ℚˣ`-proportional rational images if and only if
they differ by `±1` (`projSetoid`). -/
lemma rat_proportional_iff_projEquiv (M N : PrimMat2) :
    (∃ q : ℚ, q ≠ 0 ∧
      (M.1.a : ℚ) = q * N.1.a ∧ (M.1.b : ℚ) = q * N.1.b ∧
      (M.1.c : ℚ) = q * N.1.c ∧ (M.1.d : ℚ) = q * N.1.d) ↔
      projSetoid.r M N := by
  constructor
  · rintro ⟨q, hq, ha, hb, hc, hd⟩
    let u : ℕ := q.num.natAbs
    let v : ℕ := q.den
    have hv_pos : 0 < v := q.den_pos
    have hu_pos : 0 < u := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)
    have hcop : Nat.Coprime u v := q.reduced
    have clear_coord (x y : ℤ) (hxy : (x : ℚ) = q * (y : ℚ)) :
        (q.den : ℤ) * x = q.num * y := by
      have hvd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
      have hqr : ((q.den : ℤ) * x : ℚ) = (q.num * y : ℚ) := by
        push_cast
        rw [hxy, ← mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]
      exact_mod_cast hqr
    have ea := clear_coord M.1.a N.1.a ha
    have eb := clear_coord M.1.b N.1.b hb
    have ec := clear_coord M.1.c N.1.c hc
    have ed := clear_coord M.1.d N.1.d hd
    have hdvd_N (z w : ℤ) (ez : (q.den : ℤ) * z = q.num * w) : u ∣ z.natAbs := by
      have habs := congrArg Int.natAbs ez
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at habs
      exact hcop.dvd_of_dvd_mul_left ⟨w.natAbs, habs⟩
    have hdvd_M (z w : ℤ) (ez : (q.den : ℤ) * z = q.num * w) : v ∣ w.natAbs := by
      have habs := congrArg Int.natAbs ez
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at habs
      exact hcop.symm.dvd_of_dvd_mul_left ⟨z.natAbs, habs.symm⟩
    have hu_dvd : u ∣ M.1.content :=
      Nat.dvd_gcd (Nat.dvd_gcd (hdvd_N _ _ ea) (hdvd_N _ _ eb))
        (Nat.dvd_gcd (hdvd_N _ _ ec) (hdvd_N _ _ ed))
    have hv_dvd : v ∣ N.1.content :=
      Nat.dvd_gcd (Nat.dvd_gcd (hdvd_M _ _ ea) (hdvd_M _ _ eb))
        (Nat.dvd_gcd (hdvd_M _ _ ec) (hdvd_M _ _ ed))
    rw [M.2] at hu_dvd
    rw [N.2] at hv_dvd
    have hu1 : u = 1 := Nat.dvd_one.mp hu_dvd
    have hv1 : v = 1 := Nat.dvd_one.mp hv_dvd
    have hden1 : (q.den : ℤ) = 1 := by exact_mod_cast hv1
    rw [hden1, one_mul] at ea eb ec ed
    have hnum_pm : q.num = 1 ∨ q.num = -1 := Int.natAbs_eq_natAbs_iff.mp hu1
    rcases hnum_pm with h1 | hm1
    · left
      rw [h1, one_mul] at ea eb ec ed
      exact Mat2.ext ea eb ec ed
    · right
      rw [hm1, neg_one_mul] at ea eb ec ed
      exact Mat2.ext ea eb ec ed
  · rintro (h | h)
    · refine ⟨1, one_ne_zero, ?_⟩
      simp [h]
    · refine ⟨-1, by norm_num, ?_⟩
      simp [h]

namespace ProjMat2

/-- Naive projective Weil height `H([a : b : c : d]) = max(|a|, |b|, |c|, |d|) : ℕ`. -/
def height : ProjMat2 → ℕ :=
  Quotient.lift (fun M : PrimMat2 => M.1.height) <| by
    rintro M N (h | h)
    · simp [h]
    · simp [h]

/-- Unsigned determinant `|a d - b c| : ℕ`, well-defined on `ProjMat2` since `(-M).det = M.det`. -/
def detNat : ProjMat2 → ℕ :=
  Quotient.lift (fun M : PrimMat2 => M.1.detNat) <| by
    rintro M N (h | h)
    · simp [h]
    · simp [h]

@[simp] lemma detNat_mk (M : PrimMat2) : detNat ⟦M⟧ = M.1.detNat := rfl
@[simp] lemma height_mk (M : PrimMat2) : height ⟦M⟧ = M.1.height := rfl

/-- A rational point `P ∈ ℙ³(ℚ)` is a weight-`m` Campana point on `(ℙ³_ℤ, (1 - 1 / m) Q)`
away from the boundary determinant quadric `Q = {det = 0}` if `det P ≠ 0` and `|det P|`
is `m`-full (`Campana.Full m P.detNat`). -/
def IsCampana (m : ℕ) (P : ProjMat2) : Prop :=
  P.detNat ≠ 0 ∧ Full m P.detNat

end ProjMat2

/-! ## Finite box enumeration and exact `2`-to-`1` / determinant-sign reduction -/

/-- All `2 × 2` integer matrices in the closed box `[-N, N]⁴`. -/
def boxMatrices (N : ℕ) : Finset Mat2 :=
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  (I ×ˢ I ×ˢ I ×ˢ I).map Mat2.equivTuple.symm.toEmbedding

lemma mem_boxMatrices {M : Mat2} {N : ℕ} :
    M ∈ boxMatrices N ↔ M.height ≤ N := by
  have coord_iff (x : ℤ) : (-(N : ℤ) ≤ x ∧ x ≤ (N : ℤ)) ↔ x.natAbs ≤ N := by
    omega
  simp only [boxMatrices, mem_map, Equiv.coe_toEmbedding, mem_product, mem_Icc,
    coord_iff, Mat2.height_le_iff]
  constructor
  · rintro ⟨⟨a, b, c, d⟩, h, rfl⟩
    simpa [Mat2.equivTuple] using h
  · intro ⟨ha, hb, hc, hd⟩
    exact ⟨(M.a, M.b, M.c, M.d), ⟨ha, hb, hc, hd⟩, rfl⟩

/-- All matrices in `[-N, N]⁴` of exact signed determinant `m : ℤ`. -/
def allDetSet (m : ℤ) (N : ℕ) : Finset Mat2 :=
  (boxMatrices N).filter fun M => M.det = m

/-- Count of all integer `2 × 2` matrices in `[-N, N]⁴` of determinant `n : ℕ`. -/
def allCount (n N : ℕ) : ℕ := #(allDetSet (n : ℤ) N)

/-- Primitive integer `2 × 2` matrices in `[-N, N]⁴` of exact signed determinant `m : ℤ`. -/
def primDetSet (m : ℤ) (N : ℕ) : Finset Mat2 :=
  (boxMatrices N).filter fun M => M.IsPrimitive ∧ M.det = m

/-- Count of primitive integer `2 × 2` matrices in `[-N, N]⁴` of determinant `n : ℕ`. -/
def primCount (n N : ℕ) : ℕ := #(primDetSet (n : ℤ) N)

/-- Primitive `PrimMat2` elements in `[-N, N]⁴`. -/
def primBox (N : ℕ) : Finset PrimMat2 :=
  (boxMatrices N).subtype Mat2.IsPrimitive

lemma mem_primBox (M : PrimMat2) (N : ℕ) :
    M ∈ primBox N ↔ M.1.height ≤ N := by
  rw [primBox, mem_subtype, mem_boxMatrices]

/-- Projective points `P ∈ ℙ(Mat₂)(ℚ)` of naive Weil height `(P.height : ℝ) ≤ B` satisfying
the weight-`m` Campana condition on `(ℙ³_ℤ, (1 - 1 / m) Q)`. -/
def campanaPoints (m : ℕ) (B : ℝ) : Finset ProjMat2 :=
  if B < 0 then ∅
  else ((primBox ⌊B⌋₊).image (Quotient.mk projSetoid)).filter (ProjMat2.IsCampana m)

lemma mem_campanaPoints {m : ℕ} {B : ℝ} {P : ProjMat2} :
    P ∈ campanaPoints m B ↔ (P.height : ℝ) ≤ B ∧ P.IsCampana m := by
  unfold campanaPoints
  by_cases hB : B < 0
  · rw [ite_eq_left hB]
    simp only [notMem_empty, false_iff, not_and]
    intro hle
    linarith [Nat.cast_nonneg (α := ℝ) P.height]
  · rw [ite_eq_right hB]
    have hB0 : 0 ≤ B := not_lt.mp hB
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨M, hM, rfl⟩, hC⟩
      have hm := (mem_primBox M ⌊B⌋₊).mp hM
      exact ⟨(Nat.cast_le.mpr hm).trans (Nat.floor_le hB0), hC⟩
    · refine Quotient.inductionOn P fun M => ?_
      intro ⟨hle, hC⟩
      exact ⟨⟨M, (mem_primBox M ⌊B⌋₊).mpr (Nat.le_floor hle), rfl⟩, hC⟩

/-! ## Explicit non-vacuity witnesses (`SL₂(ℤ)` and determinant `2^m`) -/

/-- The projective identity matrix `[I₂] ∈ PGL₂(ℚ)` (`det = 1`, `height = 1`). -/
def identityPoint : ProjMat2 :=
  ⟦⟨⟨1, 0, 0, 1⟩, by decide⟩⟧

/-- A projective point `[[(2^m, 1), (0, 1)]] ∈ PGL₂(ℚ)` with nontrivial `m`-th power
determinant `2^m ∉ {±1}`, demonstrating genuine non-`SL₂` Campana points for every `m ≥ 2`. -/
def powerDetPoint (m : ℕ) : ProjMat2 :=
  ⟦⟨⟨(2 : ℤ) ^ m, 1, 0, 1⟩, by
    unfold Mat2.IsPrimitive Mat2.content
    simp⟩⟧

lemma identityPoint_mem_campanaPoints {m : ℕ} {B : ℝ} (hB : 1 ≤ B) :
    identityPoint ∈ campanaPoints m B := by
  rw [mem_campanaPoints]
  refine ⟨?_, ?_, ?_⟩
  · have hh : identityPoint.height = 1 := by decide
    rw [hh]
    simpa using hB
  · decide
  · have hd : identityPoint.detNat = 1 := by decide
    rw [hd]
    intro p _ hp1
    simp [Nat.dvd_one.mp hp1]

lemma campanaPoints_nonempty {m : ℕ} {B : ℝ} (hB : 1 ≤ B) :
    (campanaPoints m B).Nonempty :=
  ⟨identityPoint, identityPoint_mem_campanaPoints hB⟩

lemma powerDetPoint_mem_campanaPoints (m : ℕ) {B : ℝ} (hB : (2 : ℝ) ^ m ≤ B) :
    powerDetPoint m ∈ campanaPoints m B ∧ (powerDetPoint m).detNat = 2 ^ m := by
  have hd : (powerDetPoint m).detNat = 2 ^ m := by
    simp [powerDetPoint, ProjMat2.detNat, Mat2.detNat, Mat2.det]
  have hh : (powerDetPoint m).height = 2 ^ m := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    simp [powerDetPoint, ProjMat2.height, Mat2.height, h1]
  rw [mem_campanaPoints]
  refine ⟨⟨?_, ?_, ?_⟩, hd⟩
  · rw [hh]; push_cast; exact hB
  · rw [hd]; positivity
  · rw [hd]; exact full_power le_rfl 2

/-! ## Master reduction of `#(campanaPoints m B)` to positive fixed-determinant counts -/

/-- The `2`-to-`1` quotient factor `{±I₂}` and the `2`-to-`1` determinant sign symmetry
`det = ±n` cancel identically, expressing `#(campanaPoints m B)` as the sum of
`primCount n ⌊B⌋₊` over all `m`-full integers `1 ≤ n ≤ 2 ⌊B⌋₊²`. -/
theorem card_campanaPoints_eq_sum_primCount (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    #(campanaPoints m B) =
      ∑ n ∈ (Finset.Icc 1 (2 * ⌊B⌋₊ ^ 2)).filter (Full m), primCount n ⌊B⌋₊ := by
  let N := ⌊B⌋₊
  let S_mat : Finset Mat2 :=
    (boxMatrices N).filter fun M => M.IsPrimitive ∧ M.detNat ≠ 0 ∧ Full m M.detNat
  let S_pos : Finset Mat2 := S_mat.filter fun M => 0 < M.det
  let S_neg : Finset Mat2 := S_mat.filter fun M => ¬ (0 < M.det)
  -- Step 1: `2 * #(campanaPoints m B) = #S_mat` via the exact 2-to-1 fibers `{M, -M}`.
  have h_two_proj : 2 * #(campanaPoints m B) = #S_mat := by
    let π : Mat2 → ProjMat2 := fun M =>
      if h : M.IsPrimitive then ⟦⟨M, h⟩⟧ else identityPoint
    have h_img : S_mat.image π = campanaPoints m B := by
      ext P
      rw [mem_image, mem_campanaPoints]
      constructor
      · rintro ⟨M, hM, rfl⟩
        obtain ⟨hbox, hprim, hdet0, hfull⟩ := by
          simpa [S_mat, and_assoc] using hM
        simp only [π, dite_eq_left hprim, ProjMat2.height_mk, ProjMat2.IsCampana,
          ProjMat2.detNat_mk]
        exact ⟨(Nat.cast_le.mpr (mem_boxMatrices.mp hbox)).trans (Nat.floor_le hB),
          hdet0, hfull⟩
      · refine Quotient.inductionOn P fun M => ?_
        rintro ⟨hle, hdet0, hfull⟩
        refine ⟨M.1, ?_, by simp [π, M.2]⟩
        simp only [S_mat, mem_filter, mem_boxMatrices]
        exact ⟨Nat.le_floor hle, M.2, hdet0, hfull⟩
    rw [← h_img]
    symm
    refine card_eq_sum_card_fiberwise (f := π) (t := S_mat.image π)
      (fun _ hx => mem_image_of_mem _ hx) |>.trans ?_
    have h_fib (P : ProjMat2) (hP : P ∈ S_mat.image π) :
        #(S_mat.filter fun x => π x = P) = 2 := by
      obtain ⟨M, hM, rfl⟩ := mem_image.mp hP
      obtain ⟨hbox, hprim, hdet0, hfull⟩ := by simpa [S_mat, and_assoc] using hM
      have hneg_mem : -M ∈ S_mat := by
        simp [S_mat, mem_boxMatrices, mem_boxMatrices.mp hbox, hprim, hdet0, hfull]
      have h_eq_pair : (S_mat.filter fun x => π x = π M) = {M, -M} := by
        ext x
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hx, hπ⟩
          have hxprim : x.IsPrimitive := (mem_filter.mp hx).2.1
          simp only [π, dite_eq_left hxprim, dite_eq_left hprim, Quotient.eq] at hπ
          exact hπ
        · rintro (rfl | rfl)
          · exact ⟨hM, rfl⟩
          · refine ⟨hneg_mem, ?_⟩
            have hnp : (-M).IsPrimitive := (Mat2.isPrimitive_neg M).mpr hprim
            simp only [π, dite_eq_left hnp, dite_eq_left hprim, Quotient.eq]
            exact Or.inr rfl
      rw [h_eq_pair, card_pair (Mat2.ne_neg_of_isPrimitive hprim)]
    rw [sum_congr rfl h_fib, sum_const, smul_eq_mul, mul_comm]
  -- Step 2: `#S_mat = 2 * #S_pos` via the determinant-reversing involution `flipCol`.
  have h_two_pos : #S_mat = 2 * #S_pos := by
    have hsplit : #S_mat = #S_pos + #S_neg :=
      (card_filter_add_card_filter_not (p := fun M : Mat2 => 0 < M.det) (s := S_mat)).symm
    have hbij : #S_neg = #S_pos := by
      refine card_bij (fun M _ => M.flipCol) ?_ ?_ ?_
      · intro M hM
        obtain ⟨hMs, hle0⟩ := mem_filter.mp hM
        obtain ⟨hbox, hprim, hdet0, hfull⟩ := by simpa [S_mat, and_assoc] using hMs
        have hne : M.det ≠ 0 := by
          intro hz; apply hdet0; simp [Mat2.detNat, hz]
        have hlt : M.det < 0 := lt_of_le_of_ne (not_lt.mp hle0) hne
        have hflip_detNat : M.flipCol.detNat = M.detNat := by
          simp [Mat2.detNat, Mat2.det_flipCol]
        refine mem_filter.mpr ⟨?_, by simp [Mat2.det_flipCol]; omega⟩
        simp only [S_mat, mem_filter, mem_boxMatrices]
        exact ⟨by simpa using mem_boxMatrices.mp hbox, by simpa using hprim,
          by rwa [hflip_detNat], by rwa [hflip_detNat]⟩
      · intro M₁ _ M₂ _ h
        have := congrArg Mat2.flipCol h
        simpa using this
      · intro M hM
        obtain ⟨hMs, hgt0⟩ := mem_filter.mp hM
        obtain ⟨hbox, hprim, hdet0, hfull⟩ := by simpa [S_mat, and_assoc] using hMs
        have hflip_detNat : M.flipCol.detNat = M.detNat := by
          simp [Mat2.detNat, Mat2.det_flipCol]
        refine ⟨M.flipCol, mem_filter.mpr ⟨?_, by simp [Mat2.det_flipCol]; omega⟩,
          Mat2.flipCol_flipCol M⟩
        simp only [S_mat, mem_filter, mem_boxMatrices]
        exact ⟨by simpa using mem_boxMatrices.mp hbox, by simpa using hprim,
          by rwa [hflip_detNat], by rwa [hflip_detNat]⟩
    omega
  -- Step 3: Partition `S_pos` fiberwise by `M.detNat ∈ (Icc 1 (2 * N²)).filter (Full m)`.
  let D : Finset ℕ := (Finset.Icc 1 (2 * N ^ 2)).filter (Full m)
  have h_pos_sum : #S_pos = ∑ n ∈ D, primCount n N := by
    have hmaps : ∀ M ∈ S_pos, M.detNat ∈ D := by
      intro M hM
      obtain ⟨hMs, hgt0⟩ := mem_filter.mp hM
      obtain ⟨hbox, _, _, hfull⟩ := by simpa [S_mat, and_assoc] using hMs
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hfull⟩
      · exact Int.natAbs_pos.mpr hgt0.ne'
      · exact Mat2.detNat_le_two_mul_sq (mem_boxMatrices.mp hbox)
    refine (card_eq_sum_card_fiberwise hmaps).trans (sum_congr rfl fun n hn => ?_)
    have hn_pos : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
    have hn_full : Full m n := (mem_filter.mp hn).2
    congr 1
    ext M
    simp only [S_pos, S_mat, primDetSet, mem_filter, and_assoc]
    constructor
    · rintro ⟨hbox, hprim, _, _, hgt0, rfl⟩
      refine ⟨hbox, hprim, ?_⟩
      unfold Mat2.detNat
      omega
    · rintro ⟨hbox, hprim, hdet⟩
      have hdn : M.detNat = n := by unfold Mat2.detNat; rw [hdet]; exact Int.natAbs_natCast n
      have hgt0 : 0 < M.det := by rw [hdet]; omega
      exact ⟨hbox, hprim, by omega, by rwa [hdn], hgt0, hdn⟩
  change #(campanaPoints m B) = ∑ n ∈ D, primCount n N
  omega

end RankOneWonderfulCampana
