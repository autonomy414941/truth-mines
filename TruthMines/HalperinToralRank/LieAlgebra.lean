import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import TruthMines.HalperinToralRank.Stabilizer

/-!
# Three-Step Nilpotent Rational Lie Algebra `HalperinLie s m` and All Integral Multigradings

`HalperinLie s m = V ⊕ W ⊕ U` is a finite-dimensional, indecomposable, positively graded rational
Lie algebra of exact nilpotency length `3` and center dimension `z = w - b + u`. Every
`LieDerivation ℚ` acts on `(𝔤 / 𝔤¹, 𝔤¹ / 𝔤², 𝔤²)` by `(λ, 2 λ, 3 λ)`, so for every `r : ℕ` and
every internal `ℤ^r`-multigrading `G`, its multivariable Laurent Euler polynomial
`eulerPoly G ∈ AddMonoidAlgebra ℤ (Fin r → ℤ)` has `ℓ₁` coefficient norm `0` or `‖p₀‖₁` where
`p₀(T) = (1 - T)^n (1 - T²)^w (1 - T³)^u`.
-/

set_option autoImplicit false

open scoped BigOperators DirectSum

namespace TruthMines.HalperinToralRank

/-! ## Part III: Three-Step Nilpotent Rational Lie Algebra `HalperinLie s m` -/

/-- Triples `(a, (b, c))` in `Fin k × PairIdx k` with `b ≤ a` (and `b < c`), indexing a basis of
`ker(ℚ^k ⊗ Λ² ℚ^k → Λ³ ℚ^k)` of exact cardinality `k (k² - 1) / 3`. -/
abbrev KerIdx (k : ℕ) : Type :=
  { q : Fin k × PairIdx k // q.2.1.1 ≤ q.1 }

/-- Recursive decomposition `KerIdx (k + 1) ≃ (Fin (k + 1) × Fin k) ⊕ KerIdx k` by `b = 0` vs `b > 0`. -/
def kerIdxSuccEquiv (k : ℕ) :
    KerIdx (k + 1) ≃ (Fin (k + 1) × Fin k) ⊕ KerIdx k where
  toFun q :=
    if hb : q.1.2.1.1.1 = 0 then
      have hc_pos : 0 < q.1.2.1.2.1 := by
        have hlt : q.1.2.1.1.1 < q.1.2.1.2.1 := q.1.2.2
        omega
      Sum.inl (q.1.1, ⟨q.1.2.1.2.1 - 1, by omega⟩)
    else
      have hb_pos : 0 < q.1.2.1.1.1 := Nat.pos_of_ne_zero hb
      have ha_pos : 0 < q.1.1.1 := by
        have hle : q.1.2.1.1.1 ≤ q.1.1.1 := q.2
        omega
      have hc_gt : q.1.2.1.1.1 < q.1.2.1.2.1 := q.1.2.2
      Sum.inr
        ⟨(⟨q.1.1.1 - 1, by omega⟩,
          ⟨(⟨q.1.2.1.1.1 - 1, by omega⟩, ⟨q.1.2.1.2.1 - 1, by omega⟩), by
            change q.1.2.1.1.1 - 1 < q.1.2.1.2.1 - 1; omega⟩), by
          change q.1.2.1.1.1 - 1 ≤ q.1.1.1 - 1
          have hle : q.1.2.1.1.1 ≤ q.1.1.1 := q.2
          omega⟩
  invFun x :=
    match x with
    | Sum.inl (a, c') =>
        ⟨(a, ⟨(⟨0, by omega⟩, ⟨c'.1 + 1, by omega⟩), by change 0 < c'.1 + 1; omega⟩), by
          change 0 ≤ a.1; omega⟩
    | Sum.inr q' =>
        ⟨(⟨q'.1.1.1 + 1, by omega⟩,
          ⟨(⟨q'.1.2.1.1.1 + 1, by omega⟩, ⟨q'.1.2.1.2.1 + 1, by omega⟩), by
            change q'.1.2.1.1.1 + 1 < q'.1.2.1.2.1 + 1
            have hlt : q'.1.2.1.1.1 < q'.1.2.1.2.1 := q'.1.2.2
            omega⟩), by
          change q'.1.2.1.1.1 + 1 ≤ q'.1.1.1 + 1
          have hle : q'.1.2.1.1.1 ≤ q'.1.1.1 := q'.2
          omega⟩
  left_inv q := by
    rcases q with ⟨⟨a, ⟨⟨b, c⟩, hbc⟩⟩, hba⟩
    by_cases hb : b.1 = 0
    · simp only [hb, ↓reduceDIte]
      have hbc' : 0 < c.1 := by have : b.1 < c.1 := hbc; omega
      apply Subtype.ext; apply Prod.ext
      · rfl
      · apply Subtype.ext; apply Prod.ext
        · exact Fin.ext hb.symm
        · exact Fin.ext (by dsimp; omega)
    · simp only [hb, ↓reduceDIte]
      have ha_pos : 0 < a.1 := by have : b.1 ≤ a.1 := hba; omega
      have hc_pos : 0 < c.1 := by have : b.1 < c.1 := hbc; omega
      apply Subtype.ext; apply Prod.ext
      · exact Fin.ext (by dsimp; omega)
      · apply Subtype.ext; apply Prod.ext
        · exact Fin.ext (by dsimp; omega)
        · exact Fin.ext (by dsimp; omega)
  right_inv x := by
    rcases x with ⟨a, c'⟩ | ⟨⟨a', ⟨⟨b', c'⟩, hbc'⟩⟩, hba'⟩
    · simp
    · have hne : b'.1 + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      apply congrArg Sum.inr
      apply Subtype.ext; apply Prod.ext
      · exact Fin.ext rfl
      · apply Subtype.ext; apply Prod.ext
        · exact Fin.ext rfl
        · exact Fin.ext rfl

theorem three_mul_card_kerIdx (k : ℕ) :
    3 * Fintype.card (KerIdx k) = k * (k ^ 2 - 1) := by
  induction k with
  | zero =>
      have hempty : IsEmpty (KerIdx 0) := ⟨fun q => Fin.elim0 q.1.1⟩
      simp
  | succ k ih =>
      rw [Fintype.card_congr (kerIdxSuccEquiv k), Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Nat.mul_add, ih]
      rcases k with _ | m
      · simp
      · have h1 : (m + 1) ^ 2 - 1 = m ^ 2 + 2 * m := by
          have : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
          omega
        have h2 : (m + 1 + 1) ^ 2 - 1 = m ^ 2 + 4 * m + 3 := by
          have : (m + 1 + 1) ^ 2 = m ^ 2 + 4 * m + 3 + 1 := by ring
          omega
        rw [h1, h2]
        ring

theorem card_kerIdx (k : ℕ) : Fintype.card (KerIdx k) = k * (k ^ 2 - 1) / 3 := by
  rw [← three_mul_card_kerIdx k, Nat.mul_div_right _ (by omega)]

/-- Basis index set for `U` (and `U*`): `KerIdx (2 s) ⊕ ((Fin m ⊕ Fin s) × Fin 2)`. -/
abbrev IdxU (s m : ℕ) : Type :=
  KerIdx (2 * s) ⊕ ((Fin m ⊕ Fin s) × Fin 2)

/-- Dimension `u = k (k² - 1) / 3 + 2 (m + s)` (`k = 2 s`) of `U`. -/
abbrev dimU (s m : ℕ) : ℕ :=
  (2 * s) * ((2 * s) ^ 2 - 1) / 3 + 2 * (m + s)

theorem card_idxU (s m : ℕ) : Fintype.card (IdxU s m) = dimU s m := by
  simp only [IdxU, dimU, Fintype.card_sum, Fintype.card_prod, card_kerIdx, Fintype.card_fin]
  ring

/-- Standard bilinear pairing between `V = L*` and `L` on `Fin N → ℚ`. -/
def dotVec {N : ℕ} (v x : Fin N → ℚ) : ℚ :=
  ∑ k : Fin N, v k * x k

/-- Standard bilinear pairing between `W = Λ² V` and `Λ² L` on `PairIdx N → ℚ`. -/
def dotWedge {N : ℕ} (w η : PairIdx N → ℚ) : ℚ :=
  ∑ p : PairIdx N, w p * η p

theorem dotVec_add_left {N : ℕ} (v₁ v₂ x : Fin N → ℚ) :
    dotVec (v₁ + v₂) x = dotVec v₁ x + dotVec v₂ x := by
  simp only [dotVec, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dotVec_smul_left {N : ℕ} (c : ℚ) (v x : Fin N → ℚ) :
    dotVec (c • v) x = c * dotVec v x := by
  simp only [dotVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem dotVec_zero_left {N : ℕ} (x : Fin N → ℚ) : dotVec 0 x = 0 := by
  simp [dotVec]

theorem dotWedge_add_left {N : ℕ} (w₁ w₂ η : PairIdx N → ℚ) :
    dotWedge (w₁ + w₂) η = dotWedge w₁ η + dotWedge w₂ η := by
  simp only [dotWedge, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dotWedge_add_right {N : ℕ} (w η₁ η₂ : PairIdx N → ℚ) :
    dotWedge w (η₁ + η₂) = dotWedge w η₁ + dotWedge w η₂ := by
  simp only [dotWedge, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dotWedge_smul_left {N : ℕ} (c : ℚ) (w η : PairIdx N → ℚ) :
    dotWedge (c • w) η = c * dotWedge w η := by
  simp only [dotWedge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem dotWedge_smul_right {N : ℕ} (c : ℚ) (w η : PairIdx N → ℚ) :
    dotWedge w (c • η) = c * dotWedge w η := by
  simp only [dotWedge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

theorem dotWedge_zero_left {N : ℕ} (η : PairIdx N → ℚ) : dotWedge 0 η = 0 := by
  simp [dotWedge]

theorem dotWedge_zero_right {N : ℕ} (w : PairIdx N → ℚ) : dotWedge w 0 = 0 := by
  simp [dotWedge]

/-- Cauchy–Binet determinant identity for `dotWedge (v₁ ∧ v₂) (x₁ ∧ x₂)`. -/
theorem dotWedge_wedge2 {N : ℕ} (v₁ v₂ x₁ x₂ : Fin N → ℚ) :
    dotWedge (wedge2 v₁ v₂) (wedge2 x₁ x₂) =
      dotVec v₁ x₁ * dotVec v₂ x₂ - dotVec v₁ x₂ * dotVec v₂ x₁ := by
  let g : Fin N → Fin N → ℚ := fun i j =>
    v₁ i * v₂ j * (x₁ i * x₂ j - x₁ j * x₂ i)
  have hrhs : dotVec v₁ x₁ * dotVec v₂ x₂ - dotVec v₁ x₂ * dotVec v₂ x₁ =
      ∑ i : Fin N, ∑ j : Fin N, g i j := by
    have h1 : dotVec v₁ x₁ * dotVec v₂ x₂ =
        ∑ i : Fin N, ∑ j : Fin N, (v₁ i * x₁ i) * (v₂ j * x₂ j) := by
      unfold dotVec
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    have h2 : dotVec v₁ x₂ * dotVec v₂ x₁ =
        ∑ i : Fin N, ∑ j : Fin N, (v₁ i * x₂ i) * (v₂ j * x₁ j) := by
      unfold dotVec
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp [g]; ring
  rw [hrhs, sum_fin_prod_split g]
  have hdiag : ∑ i : Fin N, g i i = 0 := by
    apply Finset.sum_eq_zero; intro i _; dsimp [g]; ring
  rw [hdiag, add_zero]
  unfold dotWedge
  refine Finset.sum_congr rfl fun p _ => by dsimp [g, wedge2]; ring

/-- Dual bracket `V × W → U` obtained by pairing `v ⊗ w` against the explicit basis of `U*`. -/
def bracketVW (s m : ℕ) (v : Fin (dimV s m) → ℚ) (w : PairIdx (dimV s m) → ℚ) :
    IdxU s m → ℚ
  | Sum.inl q =>
      let a := q.1.1
      let b := q.1.2.1.1
      let c := q.1.2.1.2
      if a = b ∨ a = c then
        dotVec v (basisA s m a) * dotWedge w (wedge2 (basisA s m b) (basisA s m c))
      else if a < c then
        dotVec v (basisA s m a) * dotWedge w (wedge2 (basisA s m b) (basisA s m c)) +
          dotVec v (basisA s m b) * dotWedge w (wedge2 (basisA s m a) (basisA s m c))
      else
        dotVec v (basisA s m a) * dotWedge w (wedge2 (basisA s m b) (basisA s m c)) -
          dotVec v (basisA s m b) * dotWedge w (wedge2 (basisA s m c) (basisA s m a))
  | Sum.inr (Sum.inl i, d) =>
      dotVec v (vecB s m i d) * dotWedge w (omegaB s m i)
  | Sum.inr (Sum.inr j, d) =>
      dotVec v (vecE s m j d) * dotWedge w (omegaE s m j)

theorem bracketVW_add_left {s m : ℕ} (v₁ v₂ : Fin (dimV s m) → ℚ)
    (w : PairIdx (dimV s m) → ℚ) :
    bracketVW s m (v₁ + v₂) w = bracketVW s m v₁ w + bracketVW s m v₂ w := by
  ext uIdx
  rcases uIdx with q | ⟨i | j, d⟩
  · simp only [bracketVW, Pi.add_apply, dotVec_add_left]; split_ifs <;> ring
  · simp only [bracketVW, Pi.add_apply, dotVec_add_left]; ring
  · simp only [bracketVW, Pi.add_apply, dotVec_add_left]; ring

theorem bracketVW_add_right {s m : ℕ} (v : Fin (dimV s m) → ℚ)
    (w₁ w₂ : PairIdx (dimV s m) → ℚ) :
    bracketVW s m v (w₁ + w₂) = bracketVW s m v w₁ + bracketVW s m v w₂ := by
  ext uIdx
  rcases uIdx with q | ⟨i | j, d⟩
  · simp only [bracketVW, Pi.add_apply, dotWedge_add_left]; split_ifs <;> ring
  · simp only [bracketVW, Pi.add_apply, dotWedge_add_left]; ring
  · simp only [bracketVW, Pi.add_apply, dotWedge_add_left]; ring

theorem bracketVW_smul_left {s m : ℕ} (r : ℚ) (v : Fin (dimV s m) → ℚ)
    (w : PairIdx (dimV s m) → ℚ) :
    bracketVW s m (r • v) w = r • bracketVW s m v w := by
  ext uIdx
  rcases uIdx with q | ⟨i | j, d⟩
  · simp only [bracketVW, Pi.smul_apply, smul_eq_mul, dotVec_smul_left]; split_ifs <;> ring
  · simp only [bracketVW, Pi.smul_apply, smul_eq_mul, dotVec_smul_left]; ring
  · simp only [bracketVW, Pi.smul_apply, smul_eq_mul, dotVec_smul_left]; ring

theorem bracketVW_smul_right {s m : ℕ} (r : ℚ) (v : Fin (dimV s m) → ℚ)
    (w : PairIdx (dimV s m) → ℚ) :
    bracketVW s m v (r • w) = r • bracketVW s m v w := by
  ext uIdx
  rcases uIdx with q | ⟨i | j, d⟩
  · simp only [bracketVW, Pi.smul_apply, smul_eq_mul, dotWedge_smul_left]; split_ifs <;> ring
  · simp only [bracketVW, Pi.smul_apply, smul_eq_mul, dotWedge_smul_left]; ring
  · simp only [bracketVW, Pi.smul_apply, smul_eq_mul, dotWedge_smul_left]; ring

theorem bracketVW_zero_left {s m : ℕ} (w : PairIdx (dimV s m) → ℚ) :
    bracketVW s m 0 w = 0 := by
  simpa using bracketVW_smul_left (0 : ℚ) 0 w

theorem bracketVW_zero_right {s m : ℕ} (v : Fin (dimV s m) → ℚ) :
    bracketVW s m v 0 = 0 := by
  simpa using bracketVW_smul_right (0 : ℚ) v 0

/-- Jacobi identity on `V × V × V`: every basis tensor in `U*` has zero triple wedge in `Λ³ L`. -/
theorem bracketVW_jacobi {s m : ℕ} (v₁ v₂ v₃ : Fin (dimV s m) → ℚ) :
    bracketVW s m v₁ (wedge2 v₂ v₃) +
      bracketVW s m v₂ (wedge2 v₃ v₁) +
      bracketVW s m v₃ (wedge2 v₁ v₂) = 0 := by
  ext uIdx
  rcases uIdx with ⟨⟨a, ⟨⟨b, c⟩, hbc⟩⟩, hba⟩ | ⟨i | j, d⟩
  · simp only [Pi.add_apply, Pi.zero_apply, bracketVW]
    by_cases habc : a = b ∨ a = c
    · simp only [habc, ↓reduceIte]
      rcases habc with rfl | rfl <;> simp only [dotWedge_wedge2] <;> ring
    · simp only [habc, ↓reduceIte]
      by_cases hac : a < c <;> simp only [hac, ↓reduceIte, dotWedge_wedge2] <;> ring
  · simp only [Pi.add_apply, Pi.zero_apply, bracketVW, omegaB]
    fin_cases d
    · change _ + _ + _ = (0 : ℚ); simp only [Fin.zero_eta, dotWedge_wedge2]; ring
    · change _ + _ + _ = (0 : ℚ); simp only [Fin.mk_one, dotWedge_wedge2]; ring
  · simp only [Pi.add_apply, Pi.zero_apply, bracketVW, omegaE]
    fin_cases d
    · change _ + _ + _ = (0 : ℚ); simp only [Fin.zero_eta, dotWedge_wedge2]; ring
    · change _ + _ + _ = (0 : ℚ); simp only [Fin.mk_one, dotWedge_wedge2]; ring

@[simp] theorem wedge2_zero_left {N : ℕ} (y : Fin N → ℚ) : wedge2 0 y = 0 := by
  ext p; simp [wedge2]

@[simp] theorem wedge2_zero_right {N : ℕ} (x : Fin N → ℚ) : wedge2 x 0 = 0 := by
  ext p; simp [wedge2]

/-- The three-step nilpotent rational Lie algebra `𝔤 = V ⊕ W ⊕ U`. -/
@[ext]
structure HalperinLie (s m : ℕ) where
  v : Fin (dimV s m) → ℚ
  w : PairIdx (dimV s m) → ℚ
  u : IdxU s m → ℚ

namespace HalperinLie

instance (s m : ℕ) : Zero (HalperinLie s m) := ⟨⟨0, 0, 0⟩⟩
instance (s m : ℕ) : Add (HalperinLie s m) := ⟨fun x y => ⟨x.v + y.v, x.w + y.w, x.u + y.u⟩⟩
instance (s m : ℕ) : Neg (HalperinLie s m) := ⟨fun x => ⟨-x.v, -x.w, -x.u⟩⟩
instance (s m : ℕ) : Sub (HalperinLie s m) := ⟨fun x y => ⟨x.v - y.v, x.w - y.w, x.u - y.u⟩⟩
instance (s m : ℕ) : SMul ℕ (HalperinLie s m) := ⟨fun n x => ⟨n • x.v, n • x.w, n • x.u⟩⟩
instance (s m : ℕ) : SMul ℤ (HalperinLie s m) := ⟨fun n x => ⟨n • x.v, n • x.w, n • x.u⟩⟩
instance (s m : ℕ) : SMul ℚ (HalperinLie s m) := ⟨fun r x => ⟨r • x.v, r • x.w, r • x.u⟩⟩

@[simp] theorem zero_v {s m : ℕ} : (0 : HalperinLie s m).v = 0 := rfl
@[simp] theorem zero_w {s m : ℕ} : (0 : HalperinLie s m).w = 0 := rfl
@[simp] theorem zero_u {s m : ℕ} : (0 : HalperinLie s m).u = 0 := rfl
@[simp] theorem add_v {s m : ℕ} (x y : HalperinLie s m) : (x + y).v = x.v + y.v := rfl
@[simp] theorem add_w {s m : ℕ} (x y : HalperinLie s m) : (x + y).w = x.w + y.w := rfl
@[simp] theorem add_u {s m : ℕ} (x y : HalperinLie s m) : (x + y).u = x.u + y.u := rfl
@[simp] theorem neg_v {s m : ℕ} (x : HalperinLie s m) : (-x).v = -x.v := rfl
@[simp] theorem neg_w {s m : ℕ} (x : HalperinLie s m) : (-x).w = -x.w := rfl
@[simp] theorem neg_u {s m : ℕ} (x : HalperinLie s m) : (-x).u = -x.u := rfl
@[simp] theorem sub_v {s m : ℕ} (x y : HalperinLie s m) : (x - y).v = x.v - y.v := rfl
@[simp] theorem sub_w {s m : ℕ} (x y : HalperinLie s m) : (x - y).w = x.w - y.w := rfl
@[simp] theorem sub_u {s m : ℕ} (x y : HalperinLie s m) : (x - y).u = x.u - y.u := rfl
@[simp] theorem smul_v {s m : ℕ} (r : ℚ) (x : HalperinLie s m) : (r • x).v = r • x.v := rfl
@[simp] theorem smul_w {s m : ℕ} (r : ℚ) (x : HalperinLie s m) : (r • x).w = r • x.w := rfl
@[simp] theorem smul_u {s m : ℕ} (r : ℚ) (x : HalperinLie s m) : (r • x).u = r • x.u := rfl

instance (s m : ℕ) : AddCommGroup (HalperinLie s m) where
  add_assoc a b c := by apply HalperinLie.ext <;> apply add_assoc
  zero_add a := by apply HalperinLie.ext <;> apply zero_add
  add_zero a := by apply HalperinLie.ext <;> apply add_zero
  nsmul n a := n • a
  nsmul_zero a := by apply HalperinLie.ext <;> exact zero_smul ℕ _
  nsmul_succ n a := by apply HalperinLie.ext <;> exact succ_nsmul _ n
  zsmul n a := n • a
  zsmul_zero' a := by apply HalperinLie.ext <;> exact zero_smul ℤ _
  zsmul_succ' n a := by apply HalperinLie.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by apply HalperinLie.ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by apply HalperinLie.ext <;> apply neg_add_cancel
  add_comm a b := by apply HalperinLie.ext <;> apply add_comm
  sub_eq_add_neg a b := by apply HalperinLie.ext <;> apply sub_eq_add_neg

@[simp] theorem sum_v {s m : ℕ} {ι : Type*} (S : Finset ι) (f : ι → HalperinLie s m) :
    (∑ i ∈ S, f i).v = ∑ i ∈ S, (f i).v :=
  map_sum ({ toFun := HalperinLie.v, map_zero' := rfl, map_add' := fun _ _ => rfl } :
    HalperinLie s m →+ (Fin (dimV s m) → ℚ)) f S

@[simp] theorem sum_w {s m : ℕ} {ι : Type*} (S : Finset ι) (f : ι → HalperinLie s m) :
    (∑ i ∈ S, f i).w = ∑ i ∈ S, (f i).w :=
  map_sum ({ toFun := HalperinLie.w, map_zero' := rfl, map_add' := fun _ _ => rfl } :
    HalperinLie s m →+ (PairIdx (dimV s m) → ℚ)) f S

@[simp] theorem sum_u {s m : ℕ} {ι : Type*} (S : Finset ι) (f : ι → HalperinLie s m) :
    (∑ i ∈ S, f i).u = ∑ i ∈ S, (f i).u :=
  map_sum ({ toFun := HalperinLie.u, map_zero' := rfl, map_add' := fun _ _ => rfl } :
    HalperinLie s m →+ (IdxU s m → ℚ)) f S

instance (s m : ℕ) : Module ℚ (HalperinLie s m) where
  one_smul a := by apply HalperinLie.ext <;> exact one_smul ℚ _
  mul_smul r t a := by apply HalperinLie.ext <;> exact mul_smul r t _
  smul_zero r := by apply HalperinLie.ext <;> exact smul_zero r
  smul_add r a b := by apply HalperinLie.ext <;> exact smul_add r _ _
  add_smul r t a := by apply HalperinLie.ext <;> exact add_smul r t _
  zero_smul a := by apply HalperinLie.ext <;> exact zero_smul ℚ _

/-- `ℚ`-linear equivalence `HalperinLie s m ≃ₗ[ℚ] V × W × U`. -/
def equivProd (s m : ℕ) :
    HalperinLie s m ≃ₗ[ℚ]
      (Fin (dimV s m) → ℚ) × (PairIdx (dimV s m) → ℚ) × (IdxU s m → ℚ) where
  toFun x := (x.v, x.w, x.u)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance (s m : ℕ) : FiniteDimensional ℚ (HalperinLie s m) :=
  Module.Finite.equiv (equivProd s m).symm

theorem finrank_eq (s m : ℕ) :
    Module.finrank ℚ (HalperinLie s m) = dimV s m + dimW s m + dimU s m := by
  rw [LinearEquiv.finrank_eq (equivProd s m), Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, card_pairIdx,
    card_idxU]
  unfold dimV dimW
  ring

instance (s m : ℕ) : Bracket (HalperinLie s m) (HalperinLie s m) where
  bracket x y :=
    { v := 0
      w := wedge2 x.v y.v
      u := bracketVW s m x.v y.w - bracketVW s m y.v x.w }

@[simp] theorem bracket_v {s m : ℕ} (x y : HalperinLie s m) : ⁅x, y⁆.v = 0 := rfl
@[simp] theorem bracket_w {s m : ℕ} (x y : HalperinLie s m) : ⁅x, y⁆.w = wedge2 x.v y.v := rfl
@[simp] theorem bracket_u {s m : ℕ} (x y : HalperinLie s m) :
    ⁅x, y⁆.u = bracketVW s m x.v y.w - bracketVW s m y.v x.w := rfl

instance (s m : ℕ) : LieRing (HalperinLie s m) where
  add_lie x y z := by
    apply HalperinLie.ext
    · simp
    · simp [wedge2_add_left]
    · simp [bracketVW_add_left, bracketVW_add_right]; abel
  lie_add x y z := by
    apply HalperinLie.ext
    · simp
    · simp [wedge2_add_right]
    · simp [bracketVW_add_left, bracketVW_add_right]; abel
  lie_self x := by
    apply HalperinLie.ext
    · rfl
    · exact wedge2_self x.v
    · exact sub_self _
  leibniz_lie x y z := by
    apply HalperinLie.ext
    · simp
    · simp
    · simp only [bracket_u, bracket_v, bracket_w, add_u, bracketVW_zero_left, sub_zero, zero_sub]
      have hswap : wedge2 x.v z.v = -wedge2 z.v x.v := wedge2_swap z.v x.v
      have hneg : bracketVW s m y.v (-wedge2 z.v x.v) = -bracketVW s m y.v (wedge2 z.v x.v) := by
        simpa using bracketVW_smul_right (-1 : ℚ) y.v (wedge2 z.v x.v)
      rw [hswap, hneg]
      have hjac := bracketVW_jacobi (s := s) (m := m) x.v y.v z.v
      ext uIdx
      have hu := congrFun hjac uIdx
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hu ⊢
      linarith

instance (s m : ℕ) : LieAlgebra ℚ (HalperinLie s m) where
  lie_smul r x y := by
    apply HalperinLie.ext
    · simp
    · simp [wedge2_smul_right]
    · simp [bracketVW_smul_left, bracketVW_smul_right, smul_sub]

/-- Summand inclusions `inlV`, `inlW`, `inlU` into `HalperinLie s m`. -/
def inlV (s m : ℕ) : (Fin (dimV s m) → ℚ) →ₗ[ℚ] HalperinLie s m where
  toFun v := ⟨v, 0, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

def inlW (s m : ℕ) : (PairIdx (dimV s m) → ℚ) →ₗ[ℚ] HalperinLie s m where
  toFun w := ⟨0, w, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

def inlU (s m : ℕ) : (IdxU s m → ℚ) →ₗ[ℚ] HalperinLie s m where
  toFun u := ⟨0, 0, u⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Surjectivity of `span_ℚ { bracketVW v w }` onto `U` when `2 ≤ s` and `2 * s + 3 ≤ m`. -/
theorem span_bracketVW_eq_top {s m : ℕ} (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m) :
    Submodule.span ℚ { u : IdxU s m → ℚ | ∃ v w, u = bracketVW s m v w } = ⊤ := by
  let S : Submodule ℚ (IdxU s m → ℚ) :=
    Submodule.span ℚ { u : IdxU s m → ℚ | ∃ v w, u = bracketVW s m v w }
  change S = ⊤
  -- Pairing map `(IdxU s m → ℚ) →ₗ[ℚ] (S →ₗ[ℚ] ℚ)`
  let pairMap : (IdxU s m → ℚ) →ₗ[ℚ] (S →ₗ[ℚ] ℚ) :=
    { toFun := fun μ =>
        { toFun := fun u => ∑ idx : IdxU s m, μ idx * u.1 idx
          map_add' := fun u₁ u₂ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r u => by
            simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun idx _ => by ring }
      map_add' := fun μ₁ μ₂ => by ext u; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r μ => by
        ext u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => by ring }
  have hker_zero : LinearMap.ker pairMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro μ hμ
    have hvanish : ∀ (v : Fin (dimV s m) → ℚ) (w : PairIdx (dimV s m) → ℚ),
        ∑ idx : IdxU s m, μ idx * bracketVW s m v w idx = 0 := by
      intro v w
      have hmem : bracketVW s m v w ∈ S := Submodule.subset_span ⟨v, w, rfl⟩
      have h0 : pairMap μ ⟨bracketVW s m v w, hmem⟩ = 0 := by
        rw [LinearMap.mem_ker.mp hμ]; rfl
      exact h0
    -- Step 1: Test against pure-`B` wedges `w` to kill all `Sum.inr` entries of `μ`
    have hμ_inr : ∀ (p : (Fin m ⊕ Fin s) × Fin 2), μ (Sum.inr p) = 0 := by
      have hplane_vanish : ∀ k : Fin (dimV s m),
          (∀ i : Fin m, ∑ d : Fin 2, μ (Sum.inr (Sum.inl i, d)) * vecB s m i d k = 0) ∧
          (∀ j : Fin s, ∑ d : Fin 2, μ (Sum.inr (Sum.inr j, d)) * vecE s m j d k = 0) := by
        intro k
        let v := Pi.single (M := fun _ => ℚ) k (1 : ℚ)
        have hdot_v : ∀ x : Fin (dimV s m) → ℚ, dotVec v x = x k := by
          intro x; unfold dotVec
          rw [Finset.sum_eq_single k]
          · simp [v]
          · intro k' _ hk'; dsimp only [v]; rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hk' 1, zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ k) hmem
        have hpureB_rel : ∀ (b₁ b₂ : Fin (2 * m)) (hb : b₁ < b₂),
            let q := mkPair (inrB (s := s) b₁) (inrB (s := s) b₂) (inrB_lt_inrB hb)
            (∑ i : Fin m, (∑ d : Fin 2, μ (Sum.inr (Sum.inl i, d)) * vecB s m i d k) *
              omegaB s m i q) +
            (∑ j : Fin s, (∑ d : Fin 2, μ (Sum.inr (Sum.inr j, d)) * vecE s m j d k) *
              omegaE s m j q) = 0 := by
          intro b₁ b₂ hb q
          let w := Pi.single (M := fun _ => ℚ) q (1 : ℚ)
          have hdot_w : ∀ η : PairIdx (dimV s m) → ℚ, dotWedge w η = η q := by
            intro η; unfold dotWedge
            rw [Finset.sum_eq_single q]
            · simp [w]
            · intro q' _ hq'; dsimp only [w]; rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hq' 1, zero_mul]
            · intro hmem; exact absurd (Finset.mem_univ q) hmem
          have hv0 := hvanish v w
          rw [Fintype.sum_sum_type] at hv0
          have hker0 : ∑ qA : KerIdx (2 * s), μ (Sum.inl qA) * bracketVW s m v w (Sum.inl qA) = 0 := by
            apply Finset.sum_eq_zero; intro qA _
            have hA_zero : ∀ a₁ a₂ : Fin (2 * s),
                dotWedge w (wedge2 (basisA s m a₁) (basisA s m a₂)) = 0 := by
              intro a₁ a₂; rw [hdot_w]; simp [wedge2, q, mkPair]
            simp only [bracketVW]; split_ifs <;> simp [hA_zero]
          rw [hker0, zero_add, Fintype.sum_prod_type, Fintype.sum_sum_type] at hv0
          rw [← hv0]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp only [bracketVW, hdot_v, hdot_w, Finset.sum_mul, mul_assoc]
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp only [bracketVW, hdot_v, hdot_w, Finset.sum_mul, mul_assoc]
        -- Vandermonde at `(e_0, f_{r+1})` kills `E_j` coefficients:
        have hE_k : ∀ j : Fin s, ∑ d : Fin 2, μ (Sum.inr (Sum.inr j, d)) * vecE s m j d k = 0 := by
          have hvand : ∀ r : Fin s,
              ∑ j : Fin s, ((∑ d : Fin 2, μ (Sum.inr (Sum.inr j, d)) * vecE s m j d k) * tParam j) *
                (tParam j) ^ r.1 = 0 := by
            intro r
            let a : Fin m := ⟨0, by omega⟩
            let ℓ : Fin m := ⟨r.1 + 1, by omega⟩
            have ha : a.1 + 3 ≤ m := by dsimp [a]; omega
            have hℓ : ℓ.1 + 3 ≤ m := by dsimp [ℓ]; omega
            have haℓ : a < ℓ := by change 0 < r.1 + 1; omega
            have hrel := hpureB_rel (idxB a 0) (idxB ℓ 1) (idxB_lt_of_lt haℓ 0 1)
            dsimp only at hrel
            have hB0 : ∑ i : Fin m, (∑ d : Fin 2, μ (Sum.inr (Sum.inl i, d)) * vecB s m i d k) *
                omegaB s m i (mkPair (inrB (idxB a 0)) (inrB (idxB ℓ 1))
                  (inrB_lt_inrB (idxB_lt_of_lt haℓ 0 1))) = 0 := by
              apply Finset.sum_eq_zero; intro i _; rw [omegaB_apply_pureB_lt i a ℓ haℓ, mul_zero]
            rw [hB0, zero_add] at hrel
            rw [← hrel]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [omegaE_apply_ordinary_lt j ha hℓ haℓ]
            dsimp [a, ℓ]; rw [zero_add, pow_succ']; ring
          intro j
          exact (mul_eq_zero.mp (vandermonde_eq_zero tParam_injective hvand j)).resolve_right
            (tParam_ne_zero j)
        have hB_k : ∀ i : Fin m, ∑ d : Fin 2, μ (Sum.inr (Sum.inl i, d)) * vecB s m i d k = 0 := by
          intro i₀
          have hrel := hpureB_rel (idxB i₀ 0) (idxB i₀ 1) (idxB_zero_lt_one i₀)
          dsimp only at hrel
          simp only [hE_k, zero_mul, Finset.sum_const_zero, add_zero] at hrel
          rw [Finset.sum_eq_single i₀] at hrel
          · simpa [omegaB_apply_diag] using hrel
          · intro i _ hi
            rw [omegaB_apply_diag, ite_eq_right_iff.mpr (fun h' => absurd h' hi), mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
        exact ⟨hB_k, hE_k⟩
      rintro ⟨i | j, c₀⟩
      · have hB := (hplane_vanish (inrB (idxB i c₀))).1 i
        rw [Finset.sum_eq_single c₀] at hB
        · simpa [vecB_apply_inrB] using hB
        · intro d _ hd; simp [vecB_apply_inrB, hd.symm]
        · intro hmem; exact absurd (Finset.mem_univ c₀) hmem
      · have hE := (hplane_vanish (inlA (idxA j c₀))).2 j
        rw [Finset.sum_eq_single c₀] at hE
        · simpa [vecE_apply_inlA] using hE
        · intro d _ hd
          have hne : idxA j c₀ ≠ idxA j d := fun h => hd (idxA_inj h).2.symm
          simp [vecE_apply_inlA, hne]
        · intro hmem; exact absurd (Finset.mem_univ c₀) hmem
    -- Step 2: Test against `v = basisA a₀`, `w = single (inlA b₀, inlA c₀)` for `q₀ ∈ KerIdx (2 * s)`
    have hμ_inl : ∀ q₀ : KerIdx (2 * s), μ (Sum.inl q₀) = 0 := by
      intro q₀
      rcases q₀ with ⟨⟨a₀, ⟨⟨b₀, c₀⟩, hbc₀⟩⟩, hba₀⟩
      let v := basisA s m a₀
      let p₀ := mkPair (inlA (m := m) b₀) (inlA (m := m) c₀) (inlA_lt_inlA hbc₀)
      let w := Pi.single (M := fun _ => ℚ) p₀ (1 : ℚ)
      have hdot_v : ∀ a : Fin (2 * s), dotVec v (basisA s m a) = if a = a₀ then 1 else 0 := by
        intro a; unfold dotVec
        rw [Finset.sum_eq_single (inlA a₀)]
        · simp [v, basisA_apply_inlA, eq_comm]
        · intro k _ hk
          have hv0 : v k = 0 := Pi.single_eq_of_ne (M := fun _ => ℚ) hk 1
          rw [hv0, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hdot_w : ∀ {x y : Fin (2 * s)} (hxy : x < y),
          dotWedge w (wedge2 (basisA s m x) (basisA s m y)) =
            if x = b₀ ∧ y = c₀ then 1 else 0 := by
        intro x y hxy
        unfold dotWedge
        rw [Finset.sum_eq_single p₀]
        · simp only [w, Pi.single_eq_same, one_mul, basisA,
            wedge2_single_lt (inlA_lt_inlA hxy)]
          by_cases h : x = b₀ ∧ y = c₀
          · rcases h with ⟨rfl, rfl⟩; simp [p₀]
          · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
            apply Pi.single_eq_of_ne (M := fun _ => ℚ) _ 1
            intro heq
            have hv := congrArg Subtype.val heq
            exact h ⟨(inlA_injective (congrArg Prod.fst hv)).symm,
                     (inlA_injective (congrArg Prod.snd hv)).symm⟩
        · intro p _ hp
          dsimp only [w]
          rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hp 1, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ p₀) hmem
      have hv0 := hvanish v w
      rw [Fintype.sum_sum_type] at hv0
      have hinr0 : ∑ x : (Fin m ⊕ Fin s) × Fin 2, μ (Sum.inr x) * bracketVW s m v w (Sum.inr x) = 0 := by
        simp [hμ_inr]
      rw [hinr0, add_zero, Finset.sum_eq_single ⟨(a₀, ⟨(b₀, c₀), hbc₀⟩), hba₀⟩] at hv0
      · simp only [bracketVW, hdot_v, ↓reduceIte, one_mul] at hv0
        by_cases habc : a₀ = b₀ ∨ a₀ = c₀
        · simp only [habc, ↓reduceIte, hdot_w hbc₀, true_and, mul_one] at hv0
          exact hv0
        · simp only [habc, ↓reduceIte] at hv0
          have hb_ne_a0 : b₀ ≠ a₀ := fun h => habc (Or.inl h.symm)
          by_cases hac : a₀ < c₀
          · have hba_lt : b₀ < a₀ := lt_of_le_of_ne hba₀ hb_ne_a0
            simp only [hac, ↓reduceIte, hdot_w hbc₀, hdot_w hac, hb_ne_a0, ↓reduceIte,
              zero_mul, add_zero, true_and, mul_one] at hv0
            exact hv0
          · have hca_lt : c₀ < a₀ := lt_of_le_of_ne (le_of_not_gt hac) (fun h => habc (Or.inr h.symm))
            simp only [hac, ↓reduceIte, hdot_w hbc₀, hdot_w hca_lt, hb_ne_a0, ↓reduceIte,
              zero_mul, sub_zero, true_and, mul_one] at hv0
            exact hv0
      · rintro ⟨⟨a, ⟨⟨b, c⟩, hbc⟩⟩, hba⟩ _ hne
        have htriple_ne : ¬(a = a₀ ∧ b = b₀ ∧ c = c₀) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
        simp only [bracketVW]
        by_cases habc : a = b ∨ a = c
        · simp only [habc, ↓reduceIte, hdot_v, hdot_w hbc]
          by_cases ha : a = a₀
          · subst ha
            have hbc_ne : ¬(b = b₀ ∧ c = c₀) := fun h => htriple_ne ⟨rfl, h.1, h.2⟩
            simp [hbc_ne]
          · simp [ha]
        · simp only [habc, ↓reduceIte]
          have hba_strict : b < a := lt_of_le_of_ne hba (fun h => habc (Or.inl h.symm))
          by_cases hac : a < c
          · simp only [hac, ↓reduceIte, hdot_v, hdot_w hbc, hdot_w hac]
            have hfirst : (if a = a₀ then (1 : ℚ) else 0) * (if b = b₀ ∧ c = c₀ then 1 else 0) = 0 := by
              by_cases ha : a = a₀
              · subst ha
                have hbc_ne : ¬(b = b₀ ∧ c = c₀) := fun h => htriple_ne ⟨rfl, h.1, h.2⟩
                simp [hbc_ne]
              · simp [ha]
            have hsecond : (if b = a₀ then (1 : ℚ) else 0) * (if a = b₀ ∧ c = c₀ then 1 else 0) = 0 := by
              by_cases hb : b = a₀
              · subst hb
                have ha_ne_b0 : a ≠ b₀ := by
                  intro hab0; subst hab0; exact not_lt_of_ge hba₀ hba_strict
                simp [ha_ne_b0]
              · simp [hb]
            rw [hfirst, hsecond, add_zero, mul_zero]
          · have hca : c < a := lt_of_le_of_ne (le_of_not_gt hac) (fun h => habc (Or.inr h.symm))
            simp only [hac, ↓reduceIte, hdot_v, hdot_w hbc, hdot_w hca]
            have hfirst : (if a = a₀ then (1 : ℚ) else 0) * (if b = b₀ ∧ c = c₀ then 1 else 0) = 0 := by
              by_cases ha : a = a₀
              · subst ha
                have hbc_ne : ¬(b = b₀ ∧ c = c₀) := fun h => htriple_ne ⟨rfl, h.1, h.2⟩
                simp [hbc_ne]
              · simp [ha]
            have hsecond : (if b = a₀ then (1 : ℚ) else 0) * (if c = b₀ ∧ a = c₀ then 1 else 0) = 0 := by
              by_cases hb : b = a₀
              · subst hb
                have hc_ne_b0 : c ≠ b₀ := by
                  intro hcb0; subst hcb0; exact not_lt_of_ge hba₀ hbc
                simp [hc_ne_b0]
              · simp [hb]
            rw [hfirst, hsecond, sub_self, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    ext idx
    rcases idx with q | p
    · exact hμ_inl q
    · exact hμ_inr p
  -- Rank-nullity on `pairMap` gives `finrank S = card (IdxU s m) = finrank (IdxU s m → ℚ)`:
  have hrn := LinearMap.finrank_range_add_finrank_ker pairMap
  rw [hker_zero, finrank_bot, add_zero] at hrn
  have hle_dual : Module.finrank ℚ (LinearMap.range pairMap) ≤ Module.finrank ℚ (S →ₗ[ℚ] ℚ) :=
    Submodule.finrank_le _
  have hdual_eq : Module.finrank ℚ (S →ₗ[ℚ] ℚ) = Module.finrank ℚ S :=
    @Subspace.dual_finrank_eq ℚ S _ _ _
  have hS_le : Module.finrank ℚ S ≤ Module.finrank ℚ (IdxU s m → ℚ) :=
    Submodule.finrank_le S
  have hfinrank_eq : Module.finrank ℚ S = Module.finrank ℚ (IdxU s m → ℚ) := by linarith
  exact Submodule.eq_top_of_finrank_eq hfinrank_eq

/-- Ideals `F₁ = 0 × W × U` and `F₂ = 0 × 0 × U` of `HalperinLie s m`. -/
def idealF1 (s m : ℕ) : LieIdeal ℚ (HalperinLie s m) where
  carrier := { x | x.v = 0 }
  add_mem' {a b} hx hy := by
    change a.v = 0 at hx; change b.v = 0 at hy; change (a + b).v = 0; simp [hx, hy]
  zero_mem' := rfl
  smul_mem' r x hx := by
    change x.v = 0 at hx; change (r • x).v = 0; simp [hx]
  lie_mem := fun {_ _} _ => rfl

def idealF2 (s m : ℕ) : LieIdeal ℚ (HalperinLie s m) where
  carrier := { x | x.v = 0 ∧ x.w = 0 }
  add_mem' {a b} hx hy := by
    change a.v = 0 ∧ a.w = 0 at hx; change b.v = 0 ∧ b.w = 0 at hy
    exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' r x hx := by
    change x.v = 0 ∧ x.w = 0 at hx
    exact ⟨by simp [hx.1], by simp [hx.2]⟩
  lie_mem := fun {x y} hy => by
    change y.v = 0 ∧ y.w = 0 at hy
    exact ⟨rfl, by simp [hy.1]⟩

theorem lowerCentralSeries_one {s m : ℕ} (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m) :
    LieModule.lowerCentralSeries ℚ (HalperinLie s m) (HalperinLie s m) 1 = idealF1 s m := by
  apply le_antisymm
  · rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lieIdeal_oper_eq_span, LieSubmodule.lieSpan_le]
    rintro _ ⟨x, y, rfl⟩
    exact rfl
  · intro x (hx : x.v = 0)
    -- Decompose `x = ⟨0, x.w, 0⟩ + ⟨0, 0, x.u⟩`
    have hx_split : x = ⟨0, x.w, 0⟩ + ⟨0, 0, x.u⟩ := by
      ext <;> simp [hx]
    rw [hx_split]
    refine add_mem ?_ ?_
    · -- `⟨0, x.w, 0⟩ = ∑ p, x.w p • ⁅inlV (single p.1), inlV (single p.2)⁆`
      have hw_eq : (⟨0, x.w, 0⟩ : HalperinLie s m) =
          ∑ p : PairIdx (dimV s m),
            x.w p • ⁅inlV s m (Pi.single (M := fun _ => ℚ) p.1.1 1),
                     inlV s m (Pi.single (M := fun _ => ℚ) p.1.2 1)⁆ := by
        apply HalperinLie.ext
        · simp
        · conv_lhs => rw [eta_eq_sum_wedge2 x.w]
          simp [inlV]
        · simp [inlV, bracketVW_zero_right]
      rw [hw_eq]
      refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    · -- `⟨0, 0, x.u⟩` lies in `span { ⁅inlV v, inlW w⁆ }` by `span_bracketVW_eq_top`!
      have hu_mem : x.u ∈ Submodule.span ℚ { u : IdxU s m → ℚ | ∃ v w, u = bracketVW s m v w } := by
        rw [span_bracketVW_eq_top hs hm]; trivial
      have hspan : ∀ u ∈ Submodule.span ℚ { u : IdxU s m → ℚ | ∃ v w, u = bracketVW s m v w },
          (⟨0, 0, u⟩ : HalperinLie s m) ∈
            LieModule.lowerCentralSeries ℚ (HalperinLie s m) (HalperinLie s m) 1 := by
        intro u hu
        refine Submodule.span_induction ?_ (by exact zero_mem _)
          (fun u₁ u₂ _ _ h₁ h₂ => by
            have : (⟨0, 0, u₁ + u₂⟩ : HalperinLie s m) = ⟨0, 0, u₁⟩ + ⟨0, 0, u₂⟩ := by ext <;> simp
            rw [this]; exact add_mem h₁ h₂)
          (fun r u₁ _ h₁ => by
            have : (⟨0, 0, r • u₁⟩ : HalperinLie s m) = r • ⟨0, 0, u₁⟩ := by ext <;> simp
            rw [this]; exact Submodule.smul_mem _ r h₁) hu
        rintro _ ⟨v, w, rfl⟩
        have hbr : ⁅inlV s m v, inlW s m w⁆ = ⟨0, 0, bracketVW s m v w⟩ := by
          ext <;> simp [inlV, inlW, bracketVW_zero_left]
        rw [← hbr, LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      exact hspan x.u hu_mem

theorem lowerCentralSeries_two {s m : ℕ} (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m) :
    LieModule.lowerCentralSeries ℚ (HalperinLie s m) (HalperinLie s m) 2 = idealF2 s m := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, LieModule.lowerCentralSeries_succ,
    lowerCentralSeries_one hs hm]
  apply le_antisymm
  · rw [LieSubmodule.lieIdeal_oper_eq_span, LieSubmodule.lieSpan_le]
    rintro _ ⟨x, y, rfl⟩
    have hyv : (y : HalperinLie s m).v = 0 := y.2
    exact ⟨rfl, by simp [hyv]⟩
  · intro z (hz : z.v = 0 ∧ z.w = 0)
    have hz_eq : z = ⟨0, 0, z.u⟩ := by ext <;> simp [hz.1, hz.2]
    rw [hz_eq]
    have hu_mem : z.u ∈ Submodule.span ℚ { u : IdxU s m → ℚ | ∃ v w, u = bracketVW s m v w } := by
      rw [span_bracketVW_eq_top hs hm]; trivial
    refine Submodule.span_induction ?_ (by exact zero_mem _)
      (fun u₁ u₂ _ _ h₁ h₂ => by
        have : (⟨0, 0, u₁ + u₂⟩ : HalperinLie s m) = ⟨0, 0, u₁⟩ + ⟨0, 0, u₂⟩ := by ext <;> simp
        rw [this]; exact add_mem h₁ h₂)
      (fun r u₁ _ h₁ => by
        have : (⟨0, 0, r • u₁⟩ : HalperinLie s m) = r • ⟨0, 0, u₁⟩ := by ext <;> simp
        rw [this]; exact Submodule.smul_mem _ r h₁) hu_mem
    rintro _ ⟨v, w, rfl⟩
    have hbr : ⁅inlV s m v, inlW s m w⁆ = ⟨0, 0, bracketVW s m v w⟩ := by
      ext <;> simp [inlV, inlW, bracketVW_zero_left]
    rw [← hbr]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (show (inlW s m w).v = 0 from rfl)

theorem lowerCentralSeries_two_le_idealF2 (s m : ℕ) :
    LieModule.lowerCentralSeries ℚ (HalperinLie s m) (HalperinLie s m) 2 ≤ idealF2 s m := by
  have h1 : LieModule.lowerCentralSeries ℚ (HalperinLie s m) (HalperinLie s m) 1 ≤ idealF1 s m := by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lieIdeal_oper_eq_span, LieSubmodule.lieSpan_le]
    rintro _ ⟨x, y, rfl⟩
    exact rfl
  have hmono :
      LieModule.lowerCentralSeries ℚ (HalperinLie s m) (HalperinLie s m) 2 ≤
        ⁅(⊤ : LieIdeal ℚ (HalperinLie s m)), (idealF1 s m : LieSubmodule ℚ (HalperinLie s m) (HalperinLie s m))⁆ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.mono_lie_right (⊤ : LieIdeal ℚ (HalperinLie s m)) h1
  refine hmono.trans ?_
  rw [LieSubmodule.lieIdeal_oper_eq_span, LieSubmodule.lieSpan_le]
  rintro _ ⟨x, y, rfl⟩
  have hyv : (y : HalperinLie s m).v = 0 := y.2
  exact ⟨rfl, by simp [hyv]⟩

theorem lowerCentralSeries_three (s m : ℕ) :
    LieModule.lowerCentralSeries ℚ (HalperinLie s m) (HalperinLie s m) 3 = ⊥ := by
  rw [eq_bot_iff]
  have hmono :
      LieModule.lowerCentralSeries ℚ (HalperinLie s m) (HalperinLie s m) 3 ≤
        ⁅(⊤ : LieIdeal ℚ (HalperinLie s m)), (idealF2 s m : LieSubmodule ℚ (HalperinLie s m) (HalperinLie s m))⁆ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.mono_lie_right (⊤ : LieIdeal ℚ (HalperinLie s m))
      (lowerCentralSeries_two_le_idealF2 s m)
  refine hmono.trans ?_
  rw [LieSubmodule.lieIdeal_oper_eq_span, LieSubmodule.lieSpan_le]
  rintro _ ⟨x, y, rfl⟩
  have hy : (y : HalperinLie s m).v = 0 ∧ (y : HalperinLie s m).w = 0 := y.2
  change ⁅(x : HalperinLie s m), (y : HalperinLie s m)⁆ = 0
  ext <;> simp [hy.1, hy.2, bracketVW_zero_left, bracketVW_zero_right]

instance (s m : ℕ) : LieRing.IsNilpotent (HalperinLie s m) :=
  (LieModule.isNilpotent_iff ℚ (HalperinLie s m) (HalperinLie s m)).mpr
    ⟨3, lowerCentralSeries_three s m⟩

/-- Exact nilpotency length (class) `3` whenever `2 ≤ s` and `2 * s + 3 ≤ m`. -/
theorem nilpotencyLength_eq_three {s m : ℕ} (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m) :
    LieModule.nilpotencyLength (HalperinLie s m) (HalperinLie s m) = 3 := by
  have hlcs_int_iff : ∀ k : ℕ,
      LieModule.lowerCentralSeries ℤ (HalperinLie s m) (HalperinLie s m) k = ⊥ ↔
        LieModule.lowerCentralSeries ℚ (HalperinLie s m) (HalperinLie s m) k = ⊥ := by
    intro k
    constructor
    · intro hk
      rw [eq_bot_iff]
      intro x hx
      have hx' : x ∈ (LieModule.lowerCentralSeries ℚ (HalperinLie s m) (HalperinLie s m) k :
          Set (HalperinLie s m)) := hx
      rw [LieModule.coe_lowerCentralSeries_eq_int ℚ (HalperinLie s m) (HalperinLie s m) k, hk] at hx'
      exact hx'
    · intro hk
      rw [eq_bot_iff]
      intro x hx
      have hx' : x ∈ (LieModule.lowerCentralSeries ℤ (HalperinLie s m) (HalperinLie s m) k :
          Set (HalperinLie s m)) := hx
      rw [← LieModule.coe_lowerCentralSeries_eq_int ℚ (HalperinLie s m) (HalperinLie s m) k, hk] at hx'
      exact hx'
  have h2_ne_bot :
      LieModule.lowerCentralSeries ℚ (HalperinLie s m) (HalperinLie s m) 2 ≠ ⊥ := by
    rw [lowerCentralSeries_two hs hm]
    intro hbot
    let u₀ : IdxU s m := Sum.inr (Sum.inl ⟨0, by omega⟩, 0)
    let x₀ : HalperinLie s m := ⟨0, 0, Pi.single (M := fun _ => ℚ) u₀ 1⟩
    have hx₀_mem : x₀ ∈ idealF2 s m := ⟨rfl, rfl⟩
    rw [hbot] at hx₀_mem
    have hx₀_zero : x₀ = 0 := hx₀_mem
    have h10 : (1 : ℚ) = 0 := by
      simpa [x₀] using congrFun (congrArg HalperinLie.u hx₀_zero) u₀
    norm_num at h10
  unfold LieModule.nilpotencyLength
  have h3_mem : 3 ∈ { k : ℕ |
      LieModule.lowerCentralSeries ℤ (HalperinLie s m) (HalperinLie s m) k = ⊥ } :=
    (hlcs_int_iff 3).mpr (lowerCentralSeries_three s m)
  apply le_antisymm
  · exact Nat.sInf_le h3_mem
  · refine le_csInf ⟨3, h3_mem⟩ fun k hk => ?_
    by_contra hlt
    have hk_le : k ≤ 2 := by omega
    have hbot_Q : LieModule.lowerCentralSeries ℚ (HalperinLie s m) (HalperinLie s m) k = ⊥ :=
      (hlcs_int_iff k).mp hk
    have hanti : LieModule.lowerCentralSeries ℚ (HalperinLie s m) (HalperinLie s m) 2 ≤
        LieModule.lowerCentralSeries ℚ (HalperinLie s m) (HalperinLie s m) k :=
      LieModule.antitone_lowerCentralSeries ℚ (HalperinLie s m) (HalperinLie s m) hk_le
    rw [hbot_Q, le_bot_iff] at hanti
    exact h2_ne_bot hanti


/-- Orthogonal complement `{ w | ∀ η ∈ S, dotWedge w η = 0 }` of a submodule `S ⊆ Λ² (ℚ^N)`. -/
def perpWedge {N : ℕ} (S : Submodule ℚ (PairIdx N → ℚ)) : Submodule ℚ (PairIdx N → ℚ) where
  carrier := { w | ∀ η ∈ S, dotWedge w η = 0 }
  add_mem' hw₁ hw₂ η hη := by rw [dotWedge_add_left, hw₁ η hη, hw₂ η hη, add_zero]
  zero_mem' η _ := dotWedge_zero_left η
  smul_mem' r w hw η hη := by rw [dotWedge_smul_left, hw η hη, mul_zero]

/-- Rank-nullity orthogonality identity `finrank S + finrank (perpWedge S) = choose N 2`. -/
theorem finrank_add_finrank_perpWedge {N : ℕ} (S : Submodule ℚ (PairIdx N → ℚ)) :
    Module.finrank ℚ S + Module.finrank ℚ (perpWedge S) = Nat.choose N 2 := by
  let restMap : (PairIdx N → ℚ) →ₗ[ℚ] (S →ₗ[ℚ] ℚ) :=
    { toFun := fun w =>
        { toFun := fun η => dotWedge w η.1
          map_add' := fun η₁ η₂ => dotWedge_add_right w η₁.1 η₂.1
          map_smul' := fun r η => by
            simpa [smul_eq_mul] using dotWedge_smul_right r w η.1 }
      map_add' := fun w₁ w₂ => by ext η; exact dotWedge_add_left w₁ w₂ η.1
      map_smul' := fun r w => by ext η; simpa [smul_eq_mul] using dotWedge_smul_left r w η.1 }
  have hker_eq : LinearMap.ker restMap = perpWedge S := by
    ext w
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
    constructor
    · intro hw η hη; exact hw ⟨η, hη⟩
    · intro hw ⟨η, hη⟩; exact hw η hη
  let evalMap : S →ₗ[ℚ] (LinearMap.range restMap →ₗ[ℚ] ℚ) :=
    { toFun := fun η =>
        { toFun := fun φ => φ.1 η
          map_add' := fun φ₁ φ₂ => rfl
          map_smul' := fun r φ => rfl }
      map_add' := fun η₁ η₂ => by ext φ; exact map_add φ.1 η₁ η₂
      map_smul' := fun r η => by ext φ; exact map_smul φ.1 r η }
  have hker_eval : LinearMap.ker evalMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro η hη
    apply Subtype.ext
    ext p
    have hw0 : dotWedge (Pi.single (M := fun _ => ℚ) p 1) η.1 = 0 := by
      have hmem : restMap (Pi.single (M := fun _ => ℚ) p 1) ∈ LinearMap.range restMap :=
        ⟨Pi.single (M := fun _ => ℚ) p 1, rfl⟩
      have h0 : evalMap η ⟨restMap (Pi.single (M := fun _ => ℚ) p 1), hmem⟩ = 0 := by
        rw [LinearMap.mem_ker.mp hη]; rfl
      exact h0
    unfold dotWedge at hw0
    rw [Finset.sum_eq_single p] at hw0
    · simpa using hw0
    · intro p' _ hp'; rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hp' 1, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ p) hmem
  have hrn_eval := LinearMap.finrank_range_add_finrank_ker evalMap
  rw [hker_eval, finrank_bot, add_zero] at hrn_eval
  have h1 : Module.finrank ℚ (LinearMap.range evalMap) ≤
      Module.finrank ℚ (LinearMap.range restMap →ₗ[ℚ] ℚ) := Submodule.finrank_le _
  have h2 : Module.finrank ℚ (LinearMap.range restMap →ₗ[ℚ] ℚ) =
      Module.finrank ℚ (LinearMap.range restMap) :=
    @Subspace.dual_finrank_eq ℚ (LinearMap.range restMap) _ _ _
  have h3 : Module.finrank ℚ (LinearMap.range restMap) ≤ Module.finrank ℚ (S →ₗ[ℚ] ℚ) :=
    Submodule.finrank_le _
  have h4 : Module.finrank ℚ (S →ₗ[ℚ] ℚ) = Module.finrank ℚ S :=
    @Subspace.dual_finrank_eq ℚ S _ _ _
  have hrange_eq : Module.finrank ℚ (LinearMap.range restMap) = Module.finrank ℚ S := by linarith
  have hrn_rest := LinearMap.finrank_range_add_finrank_ker restMap
  rw [hrange_eq, hker_eq, Module.finrank_pi, card_pairIdx] at hrn_rest
  exact hrn_rest

/-- Double-annihilator theorem on `Λ² (ℚ^N)`: `(perpWedge S)^⊥ = S`. -/
theorem mem_of_dotWedge_perpWedge_eq_zero {N : ℕ} (S : Submodule ℚ (PairIdx N → ℚ))
    (ξ : PairIdx N → ℚ) (hξ : ∀ w ∈ perpWedge S, dotWedge w ξ = 0) :
    ξ ∈ S := by
  let S' : Submodule ℚ (PairIdx N → ℚ) := S ⊔ Submodule.span ℚ {ξ}
  have hperp_eq : perpWedge S' = perpWedge S := by
    apply le_antisymm
    · intro w hw η hη
      exact hw η (Submodule.mem_sup_left hη)
    · intro w hw
      change ∀ ζ ∈ S ⊔ Submodule.span ℚ {ξ}, dotWedge w ζ = 0
      intro ζ hζ
      let Kw : Submodule ℚ (PairIdx N → ℚ) :=
        { carrier := { ζ | dotWedge w ζ = 0 }
          add_mem' := fun {a b} h₁ h₂ => by
            change dotWedge w a = 0 at h₁; change dotWedge w b = 0 at h₂
            change dotWedge w (a + b) = 0; rw [dotWedge_add_right, h₁, h₂, add_zero]
          zero_mem' := dotWedge_zero_right w
          smul_mem' := fun r ζ h => by
            change dotWedge w ζ = 0 at h; change dotWedge w (r • ζ) = 0
            rw [dotWedge_smul_right, h, mul_zero] }
      have hle : S ⊔ Submodule.span ℚ {ξ} ≤ Kw := by
        refine sup_le (fun η hη => hw η hη) ?_
        rw [Submodule.span_le]
        rintro _ rfl
        exact hξ w hw
      exact hle hζ
  have hdim1 := finrank_add_finrank_perpWedge S
  have hdim2 := finrank_add_finrank_perpWedge S'
  rw [hperp_eq] at hdim2
  have hfin_eq : Module.finrank ℚ S = Module.finrank ℚ S' := by omega
  have hS_eq : S = S' := Submodule.eq_of_le_of_finrank_eq le_sup_left hfin_eq
  rw [hS_eq]
  exact Submodule.mem_sup_right (Submodule.subset_span rfl)

/-- A 2-vector `w ∈ W` commutes with all of `V` if and only if `w ∈ P^⊥`. -/
theorem forall_bracketVW_eq_zero_iff_mem_perpP {s m : ℕ} (w : PairIdx (dimV s m) → ℚ) :
    (∀ v : Fin (dimV s m) → ℚ, bracketVW s m v w = 0) ↔ w ∈ perpWedge (subspaceP s m) := by
  constructor
  · intro hbr
    let Kw : Submodule ℚ (PairIdx (dimV s m) → ℚ) :=
      { carrier := { η | dotWedge w η = 0 }
        add_mem' := fun {a b} h₁ h₂ => by
          change dotWedge w a = 0 at h₁; change dotWedge w b = 0 at h₂
          change dotWedge w (a + b) = 0; rw [dotWedge_add_right, h₁, h₂, add_zero]
        zero_mem' := dotWedge_zero_right w
        smul_mem' := fun r η h => by
          change dotWedge w η = 0 at h; change dotWedge w (r • η) = 0
          rw [dotWedge_smul_right, h, mul_zero] }
    change subspaceP s m ≤ Kw
    unfold subspaceP
    rw [Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    change dotWedge w (genP s m idx) = 0
    rcases idx with ⟨⟨b, c⟩, hbc⟩ | (i | j)
    · let q : KerIdx (2 * s) := ⟨(b, ⟨(b, c), hbc⟩), le_rfl⟩
      have h0 := congrFun (hbr (basisA s m b)) (Sum.inl q)
      have hdot_bb : dotVec (basisA s m b) (basisA s m b) = 1 := by
        unfold dotVec
        rw [Finset.sum_eq_single (inlA b)]
        · simp [basisA_apply_inlA]
        · intro k _ hk
          have h0' : basisA s m b k = 0 := Pi.single_eq_of_ne (M := fun _ => ℚ) hk 1
          rw [h0', zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simpa [bracketVW, q, genP, hdot_bb] using h0
    · let v := Pi.single (M := fun _ => ℚ) (inrB (s := s) (idxB i 0)) (1 : ℚ)
      have h0 := congrFun (hbr v) (Sum.inr (Sum.inl i, 0))
      have hdot : dotVec v (vecB s m i 0) = 1 := by
        unfold dotVec
        rw [Finset.sum_eq_single (inrB (idxB i 0))]
        · simp [v, vecB_apply_inrB]
        · intro k _ hk
          dsimp only [v]
          rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hk 1, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simpa [bracketVW, genP, hdot] using h0
    · let v := basisA s m (idxA j 0)
      have h0 := congrFun (hbr v) (Sum.inr (Sum.inr j, 0))
      have hdot : dotVec v (vecE s m j 0) = 1 := by
        unfold dotVec
        rw [Finset.sum_eq_single (inlA (idxA j 0))]
        · simp [v, basisA_apply_inlA, vecE_apply_inlA]
        · intro k _ hk
          have h0' : v k = 0 := Pi.single_eq_of_ne (M := fun _ => ℚ) hk 1
          rw [h0', zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simpa [bracketVW, genP, hdot] using h0
  · intro hperp v
    have hA_wedge_mem : ∀ x y : Fin (2 * s),
        wedge2 (basisA s m x) (basisA s m y) ∈ subspaceP s m := by
      intro x y
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact Submodule.subset_span ⟨Sum.inl ⟨(x, y), hxy⟩, rfl⟩
      · rw [wedge2_self]; exact zero_mem _
      · rw [wedge2_swap]
        exact neg_mem (Submodule.subset_span ⟨Sum.inl ⟨(y, x), hyx⟩, rfl⟩)
    ext uIdx
    rcases uIdx with q | ⟨i | j, d⟩
    · simp only [bracketVW, Pi.zero_apply]
      split_ifs <;> simp [hperp _ (hA_wedge_mem _ _)]
    · have h0 : dotWedge w (omegaB s m i) = 0 :=
        hperp _ (Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩)
      simp [bracketVW, h0]
    · have h0 : dotWedge w (omegaE s m j) = 0 :=
        hperp _ (Submodule.subset_span ⟨Sum.inr (Sum.inr j), rfl⟩)
      simp [bracketVW, h0]

/-- Explicit characterization of the center `Z(𝔤) = 0 ⊕ P^⊥ ⊕ U`. -/
theorem mem_center_iff {s m : ℕ} (hs : 2 ≤ s) (_hm : 2 * s + 3 ≤ m) (z : HalperinLie s m) :
    z ∈ LieAlgebra.center ℚ (HalperinLie s m) ↔
      z.v = 0 ∧ z.w ∈ perpWedge (subspaceP s m) := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hcent
    have hzv : z.v = 0 := by
      ext k
      change z.v k = 0
      have hdim_ge : 2 ≤ dimV s m := by unfold dimV; omega
      let k' : Fin (dimV s m) := if k.1 = 0 then ⟨1, hdim_ge⟩ else ⟨0, by omega⟩
      have hne : k' ≠ k := by
        intro heq
        have hv := congrArg Fin.val heq
        by_cases hk0 : k.1 = 0
        · simp [k', hk0] at hv
        · simp [k', hk0] at hv; exact hk0 hv.symm
      have hbr0 := congrArg HalperinLie.w (hcent (inlV s m (Pi.single (M := fun _ => ℚ) k' 1)))
      change wedge2 (Pi.single (M := fun _ => ℚ) k' 1) z.v = 0 at hbr0
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : wedge2 (Pi.single (M := fun _ => ℚ) k' 1) z.v (mkPair k' k hlt) = 0 := by
          rw [hbr0]; rfl
        simp only [wedge2, mkPair, Pi.single_eq_same,
          Pi.single_eq_of_ne (M := fun _ => ℚ) (ne_of_gt hlt) 1] at hp
        linarith
      · have hp : wedge2 (Pi.single (M := fun _ => ℚ) k' 1) z.v (mkPair k k' hgt) = 0 := by
          rw [hbr0]; rfl
        simp only [wedge2, mkPair, Pi.single_eq_same,
          Pi.single_eq_of_ne (M := fun _ => ℚ) (ne_of_lt hgt) 1] at hp
        linarith
    refine ⟨hzv, (forall_bracketVW_eq_zero_iff_mem_perpP z.w).mp fun v => ?_⟩
    have hu0 := congrArg HalperinLie.u (hcent (inlV s m v))
    simpa [inlV, hzv, bracketVW_zero_left] using hu0
  · rintro ⟨hzv, hzw⟩ x
    have hbr_zero := (forall_bracketVW_eq_zero_iff_mem_perpP z.w).mpr hzw
    apply HalperinLie.ext
    · rfl
    · simp [hzv]
    · simp [hzv, hbr_zero x.v, bracketVW_zero_left]

/-- Exact dimension of the center `Z(𝔤)`: `dim_ℚ Z(𝔤) = w - b + u`. -/
theorem finrank_center_eq {s m : ℕ} (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m) :
    Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie s m)) =
      dimW s m - dimP s m + dimU s m := by
  let eCenter :
      ↥(LieAlgebra.center ℚ (HalperinLie s m)) ≃ₗ[ℚ]
        ↥(perpWedge (subspaceP s m)) × (IdxU s m → ℚ) :=
    { toFun := fun z =>
        (⟨z.1.w, ((mem_center_iff hs hm z.1).mp z.2).2⟩, z.1.u)
      invFun := fun p =>
        ⟨⟨0, p.1.1, p.2⟩, (mem_center_iff hs hm ⟨0, p.1.1, p.2⟩).mpr ⟨rfl, p.1.2⟩⟩
      left_inv := fun z => by
        have hzv : z.1.v = 0 := ((mem_center_iff hs hm z.1).mp z.2).1
        apply Subtype.ext; ext <;> simp [hzv]
      right_inv := fun p => by ext <;> rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin_eq :
      Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie s m)) =
        Module.finrank ℚ (perpWedge (subspaceP s m)) + Module.finrank ℚ (IdxU s m → ℚ) := by
    rw [LinearEquiv.finrank_eq eCenter, Module.finrank_prod]
  have hperp := finrank_add_finrank_perpWedge (subspaceP s m)
  rw [finrank_subspaceP hs hm] at hperp
  rw [hfin_eq, Module.finrank_pi, card_idxU]
  unfold dimW
  omega

/-- Collinearity helper: if `wedge2 v₁ v₂ = 0` and `v₁ k₀ ≠ 0`, then `v₂ = (v₂ k₀ / v₁ k₀) • v₁`. -/
theorem eq_smul_of_wedge2_eq_zero {N : ℕ} {v₁ v₂ : Fin N → ℚ} {k₀ : Fin N}
    (hw : wedge2 v₁ v₂ = 0) (hk₀ : v₁ k₀ ≠ 0) :
    v₂ = (v₂ k₀ / v₁ k₀) • v₁ := by
  ext k
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases lt_trichotomy k₀ k with hlt | rfl | hgt
  · have hp := congrFun hw (mkPair k₀ k hlt)
    simp only [wedge2, mkPair, Pi.zero_apply] at hp
    field_simp [hk₀]
    linarith
  · field_simp [hk₀]
  · have hp := congrFun hw (mkPair k k₀ hgt)
    simp only [wedge2, mkPair, Pi.zero_apply] at hp
    field_simp [hk₀]
    linarith

/-- `HalperinLie s m` is indecomposable as a Lie algebra: it admits no nontrivial direct-sum
decomposition into two nonzero complementary Lie ideals. -/
theorem indecomposable {s m : ℕ} (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m) :
    ¬ ∃ I₁ I₂ : LieIdeal ℚ (HalperinLie s m), I₁ ≠ ⊥ ∧ I₂ ≠ ⊥ ∧ IsCompl I₁ I₂ := by
  rintro ⟨I₁, I₂, hI₁_ne, hI₂_ne, hCompl⟩
  -- Build the Lie ideal whose underlying set is `(I₁ : Submodule ℚ _) ⊔ (I₂ : Submodule ℚ _)`
  let sumIdeal : LieIdeal ℚ (HalperinLie s m) :=
    { toSubmodule := (I₁ : Submodule ℚ (HalperinLie s m)) ⊔ (I₂ : Submodule ℚ (HalperinLie s m))
      lie_mem := fun {g x} hx => by
        rcases Submodule.mem_sup.mp hx with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        rw [lie_add]
        exact Submodule.add_mem_sup (I₁.lie_mem hy₁) (I₂.lie_mem hy₂) }
  have hsum_top : sumIdeal = ⊤ := by
    rw [eq_top_iff, ← hCompl.codisjoint.eq_top]
    refine sup_le (fun x hx => Submodule.mem_sup_left hx) (fun x hx => Submodule.mem_sup_right hx)
  have hdecomp : ∀ x : HalperinLie s m, ∃ y₁ ∈ I₁, ∃ y₂ ∈ I₂, y₁ + y₂ = x := by
    intro x
    have hx : x ∈ (I₁ : Submodule ℚ (HalperinLie s m)) ⊔ (I₂ : Submodule ℚ (HalperinLie s m)) := by
      change x ∈ sumIdeal; rw [hsum_top]; trivial
    exact Submodule.mem_sup.mp hx
  have hcomm : ∀ y₁ ∈ I₁, ∀ y₂ ∈ I₂, ⁅y₁, y₂⁆ = 0 := by
    intro y₁ hy₁ y₂ hy₂
    have hmem1 : ⁅y₁, y₂⁆ ∈ I₁ := by
      rw [← lie_skew]; exact neg_mem (I₁.lie_mem hy₁)
    have hmem2 : ⁅y₁, y₂⁆ ∈ I₂ := I₂.lie_mem hy₂
    have hmem_inf : ⁅y₁, y₂⁆ ∈ I₁ ⊓ I₂ := ⟨hmem1, hmem2⟩
    rw [hCompl.disjoint.eq_bot] at hmem_inf
    exact hmem_inf
  -- Helper: any ideal `I ≤ idealF1 s m` complementary to `J` satisfies `I = ⊥`
  have hnot_le_F1 : ∀ (I J : LieIdeal ℚ (HalperinLie s m)),
      I ⊓ J = ⊥ → (∀ x : HalperinLie s m, ∃ a ∈ I, ∃ b ∈ J, a + b = x) →
      I ≤ idealF1 s m → I = ⊥ := by
    intro I J hdisj hsurj hle
    have hv_surj : ∀ v : Fin (dimV s m) → ℚ, ∃ b ∈ J, b.v = v := by
      intro v
      rcases hsurj (inlV s m v) with ⟨a, ha, b, hb, hab⟩
      have hav : a.v = 0 := hle ha
      refine ⟨b, hb, ?_⟩
      have hv_eq := congrArg HalperinLie.v hab
      simpa [inlV, hav] using hv_eq
    have hF2_le_J : idealF2 s m ≤ J := by
      intro z (hz : z.v = 0 ∧ z.w = 0)
      have hz_eq : z = ⟨0, 0, z.u⟩ := by ext <;> simp [hz.1, hz.2]
      rw [hz_eq]
      have hu_mem : z.u ∈ Submodule.span ℚ { u : IdxU s m → ℚ | ∃ v w, u = bracketVW s m v w } := by
        rw [span_bracketVW_eq_top hs hm]; trivial
      refine Submodule.span_induction ?_ (zero_mem J)
        (fun u₁ u₂ _ _ h₁ h₂ => by
          have : (⟨0, 0, u₁ + u₂⟩ : HalperinLie s m) = ⟨0, 0, u₁⟩ + ⟨0, 0, u₂⟩ := by ext <;> simp
          rw [this]; exact add_mem h₁ h₂)
        (fun r u₁ _ h₁ => by
          have : (⟨0, 0, r • u₁⟩ : HalperinLie s m) = r • ⟨0, 0, u₁⟩ := by ext <;> simp
          rw [this]; exact J.smul_mem r h₁) hu_mem
      rintro _ ⟨v₀, w, rfl⟩
      have hw_eq : (⟨0, 0, bracketVW s m v₀ w⟩ : HalperinLie s m) =
          ∑ p : PairIdx (dimV s m),
            w p • (⟨0, 0, bracketVW s m v₀
              (wedge2 (Pi.single (M := fun _ => ℚ) p.1.1 1)
                      (Pi.single (M := fun _ => ℚ) p.1.2 1))⟩ : HalperinLie s m) := by
        apply HalperinLie.ext
        · simp
        · simp
        · conv_lhs => rw [eta_eq_sum_wedge2 w]
          have hlin : ∀ f : PairIdx (dimV s m) → (PairIdx (dimV s m) → ℚ),
              bracketVW s m v₀ (∑ p, f p) = ∑ p, bracketVW s m v₀ (f p) := fun f =>
            map_sum ({ toFun := bracketVW s m v₀, map_zero' := bracketVW_zero_right v₀,
                       map_add' := bracketVW_add_right v₀ } :
              (PairIdx (dimV s m) → ℚ) →+ (IdxU s m → ℚ)) f Finset.univ
          have hproj : ∀ f : PairIdx (dimV s m) → HalperinLie s m,
              (∑ p : PairIdx (dimV s m), f p).u = ∑ p : PairIdx (dimV s m), (f p).u := fun f =>
            map_sum ({ toFun := HalperinLie.u, map_zero' := rfl, map_add' := fun _ _ => rfl } :
              HalperinLie s m →+ (IdxU s m → ℚ)) f Finset.univ
          rw [hlin, hproj]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp [bracketVW_smul_right]
      rw [hw_eq]
      refine Submodule.sum_mem (J : Submodule ℚ (HalperinLie s m)) fun p _ =>
        Submodule.smul_mem (J : Submodule ℚ (HalperinLie s m)) (w p) ?_
      rcases hv_surj (Pi.single (M := fun _ => ℚ) p.1.2 1) with ⟨b₂, hb₂, hb₂v⟩
      let y := ⁅inlV s m (Pi.single (M := fun _ => ℚ) p.1.1 1), b₂⁆
      have hy_mem : y ∈ J := J.lie_mem hb₂
      have hy2_mem : ⁅inlV s m v₀, y⁆ ∈ J := J.lie_mem hy_mem
      have hy2_eq : ⁅inlV s m v₀, y⁆ =
          ⟨0, 0, bracketVW s m v₀
            (wedge2 (Pi.single (M := fun _ => ℚ) p.1.1 1)
                    (Pi.single (M := fun _ => ℚ) p.1.2 1))⟩ := by
        ext <;> simp [y, inlV, hb₂v, bracketVW_zero_left]
      rwa [hy2_eq] at hy2_mem
    have hF1_le_J : idealF1 s m ≤ J := by
      intro z (hzv : z.v = 0)
      have hz_split : z = ⟨0, z.w, 0⟩ + ⟨0, 0, z.u⟩ := by ext <;> simp [hzv]
      rw [hz_split]
      refine add_mem ?_ (hF2_le_J ⟨rfl, rfl⟩)
      have hw_sum : (⟨0, z.w, 0⟩ : HalperinLie s m) =
          ∑ p : PairIdx (dimV s m),
            z.w p • (⟨0, wedge2 (Pi.single (M := fun _ => ℚ) p.1.1 1)
                                (Pi.single (M := fun _ => ℚ) p.1.2 1), 0⟩ : HalperinLie s m) := by
        apply HalperinLie.ext
        · simp
        · conv_lhs => rw [eta_eq_sum_wedge2 z.w]
          have hproj : ∀ f : PairIdx (dimV s m) → HalperinLie s m,
              (∑ p : PairIdx (dimV s m), f p).w = ∑ p : PairIdx (dimV s m), (f p).w := fun f =>
            map_sum ({ toFun := HalperinLie.w, map_zero' := rfl, map_add' := fun _ _ => rfl } :
              HalperinLie s m →+ (PairIdx (dimV s m) → ℚ)) f Finset.univ
          rw [hproj]; rfl
        · simp
      rw [hw_sum]
      refine Submodule.sum_mem (J : Submodule ℚ (HalperinLie s m)) fun p _ =>
        Submodule.smul_mem (J : Submodule ℚ (HalperinLie s m)) (z.w p) ?_
      rcases hv_surj (Pi.single (M := fun _ => ℚ) p.1.2 1) with ⟨b₂, hb₂, hb₂v⟩
      have hbr_mem : ⁅inlV s m (Pi.single (M := fun _ => ℚ) p.1.1 1), b₂⁆ ∈ J := J.lie_mem hb₂
      have hu_mem : (⟨0, 0, bracketVW s m (Pi.single (M := fun _ => ℚ) p.1.1 1) b₂.w⟩ :
          HalperinLie s m) ∈ J := hF2_le_J ⟨rfl, rfl⟩
      have hdiff_mem :
          ⁅inlV s m (Pi.single (M := fun _ => ℚ) p.1.1 1), b₂⁆ -
            ⟨0, 0, bracketVW s m (Pi.single (M := fun _ => ℚ) p.1.1 1) b₂.w⟩ ∈ J :=
        sub_mem hbr_mem hu_mem
      have hdiff_eq :
          ⁅inlV s m (Pi.single (M := fun _ => ℚ) p.1.1 1), b₂⁆ -
            ⟨0, 0, bracketVW s m (Pi.single (M := fun _ => ℚ) p.1.1 1) b₂.w⟩ =
          ⟨0, wedge2 (Pi.single (M := fun _ => ℚ) p.1.1 1)
                     (Pi.single (M := fun _ => ℚ) p.1.2 1), 0⟩ := by
        ext <;> simp [inlV, hb₂v, bracketVW_zero_right]
      rwa [hdiff_eq] at hdiff_mem
    rw [eq_bot_iff, ← hdisj]
    exact le_inf (fun _ hx => hx) (hle.trans hF1_le_J)
  -- Therefore both `I₁` and `I₂` contain elements with nonzero `.v` projection:
  have hex₁ : ∃ x₁ ∈ I₁, x₁.v ≠ 0 := by
    by_contra hno
    exact hI₁_ne (hnot_le_F1 I₁ I₂ hCompl.disjoint.eq_bot hdecomp fun x hx =>
      by_contra fun hxv => hno ⟨x, hx, hxv⟩)
  have hex₂ : ∃ x₂ ∈ I₂, x₂.v ≠ 0 := by
    by_contra hno
    have hdecomp_swap : ∀ x : HalperinLie s m, ∃ y₂ ∈ I₂, ∃ y₁ ∈ I₁, y₂ + y₁ = x := by
      intro x
      rcases hdecomp x with ⟨y₁, hy₁, y₂, hy₂, hy⟩
      exact ⟨y₂, hy₂, y₁, hy₁, by rw [add_comm, hy]⟩
    exact hI₂_ne (hnot_le_F1 I₂ I₁ (by rw [inf_comm, hCompl.disjoint.eq_bot]) hdecomp_swap
      fun x hx => by_contra fun hxv => hno ⟨x, hx, hxv⟩)
  rcases hex₁ with ⟨x₁, hx₁, hx₁v⟩
  rcases hex₂ with ⟨x₂, hx₂, hx₂v⟩
  have hex_k₀ : ∃ k₀ : Fin (dimV s m), x₁.v k₀ ≠ 0 := by
    by_contra hno
    exact hx₁v (funext fun k₀ => by_contra fun hk => hno ⟨k₀, hk⟩)
  rcases hex_k₀ with ⟨k₀, hk₀⟩
  have hw₁₂ : wedge2 x₁.v x₂.v = 0 := congrArg HalperinLie.w (hcomm x₁ hx₁ x₂ hx₂)
  have hx₂_col : x₂.v = (x₂.v k₀ / x₁.v k₀) • x₁.v := eq_smul_of_wedge2_eq_zero hw₁₂ hk₀
  have hk₀_2 : x₂.v k₀ ≠ 0 := by
    intro h0
    apply hx₂v
    rw [hx₂_col, h0, zero_div, zero_smul]
  have hdim_ge : 2 ≤ dimV s m := by unfold dimV; omega
  let k₁ : Fin (dimV s m) := if k₀.1 = 0 then ⟨1, hdim_ge⟩ else ⟨0, by omega⟩
  have hk₁_ne : k₁ ≠ k₀ := by
    intro heq
    have hv := congrArg Fin.val heq
    by_cases hk0 : k₀.1 = 0
    · simp [k₁, hk0] at hv
    · simp [k₁, hk0] at hv; exact hk0 hv.symm
  rcases hdecomp (inlV s m (Pi.single (M := fun _ => ℚ) k₁ 1)) with ⟨y₁, hy₁, y₂, hy₂, hy_sum⟩
  have hy₂_col : y₂.v = (y₂.v k₀ / x₁.v k₀) • x₁.v :=
    eq_smul_of_wedge2_eq_zero (congrArg HalperinLie.w (hcomm x₁ hx₁ y₂ hy₂)) hk₀
  have hy₁_col : y₁.v = (y₁.v k₀ / x₂.v k₀) • x₂.v := by
    have hw_y₁_x₂ : wedge2 x₂.v y₁.v = 0 := by
      rw [wedge2_swap, neg_eq_zero]
      exact congrArg HalperinLie.w (hcomm y₁ hy₁ x₂ hx₂)
    exact eq_smul_of_wedge2_eq_zero hw_y₁_x₂ hk₀_2
  have hv_sum : y₁.v + y₂.v = Pi.single (M := fun _ => ℚ) k₁ 1 :=
    congrArg HalperinLie.v hy_sum
  let c₁ : ℚ := y₁.v k₀ / x₂.v k₀
  let c₂ : ℚ := x₂.v k₀ / x₁.v k₀
  let c₃ : ℚ := y₂.v k₀ / x₁.v k₀
  have hy₁_c₁ : y₁.v = c₁ • x₂.v := hy₁_col
  have hx₂_c₂ : x₂.v = c₂ • x₁.v := hx₂_col
  have hy₂_c₃ : y₂.v = c₃ • x₁.v := hy₂_col
  let c : ℚ := c₁ * c₂ + c₃
  have hsingle_eq : Pi.single (M := fun _ => ℚ) k₁ (1 : ℚ) = c • x₁.v := by
    rw [← hv_sum, hy₁_c₁, hx₂_c₂, hy₂_c₃, smul_smul, ← add_smul]
  have hc0 : c = 0 := by
    have hat0 := congrFun hsingle_eq k₀
    simp only [Pi.single_eq_of_ne (M := fun _ => ℚ) hk₁_ne.symm 1, Pi.smul_apply, smul_eq_mul] at hat0
    exact (mul_eq_zero.mp hat0.symm).resolve_right hk₀
  have hat1 := congrFun hsingle_eq k₁
  simp only [Pi.single_eq_same, hc0, zero_smul, Pi.zero_apply] at hat1
  norm_num at hat1

/-- Transpose of a linear endomorphism on `ℚ^N` with respect to `dotVec`. -/
def dualEndo {N : ℕ} (f : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ)) :
    (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) where
  toFun x := fun k => dotVec (f (Pi.single (M := fun _ => ℚ) k 1)) x
  map_add' x y := by
    ext k
    simp only [Pi.add_apply, dotVec, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dotVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring

theorem dotVec_dualEndo {N : ℕ} (f : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ)) (v x : Fin N → ℚ) :
    dotVec (f v) x = dotVec v (dualEndo f x) := by
  have hv_eq : v = ∑ k : Fin N, v k • Pi.single (M := fun _ => ℚ) k (1 : ℚ) := by
    ext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk; rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hk.symm 1, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ l) hmem
  conv_lhs => rw [hv_eq, map_sum]
  have hsum_apply : ∀ (g : Fin N → Fin N → ℚ) (l : Fin N),
      (∑ k : Fin N, g k) l = ∑ k : Fin N, g k l := fun g l => Finset.sum_apply l Finset.univ g
  unfold dotVec dualEndo
  simp only [map_smul, LinearMap.coe_mk, AddHom.coe_mk]
  calc ∑ l : Fin N, (∑ k : Fin N, v k • f (Pi.single (M := fun _ => ℚ) k 1)) l * x l
      = ∑ l : Fin N, ∑ k : Fin N, v k * (f (Pi.single (M := fun _ => ℚ) k 1) l * x l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by simp [smul_eq_mul, mul_assoc]
    _ = ∑ k : Fin N, v k * ∑ l : Fin N, f (Pi.single (M := fun _ => ℚ) k 1) l * x l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm

theorem dotWedge_wedgeDeriv_dualEndo {N : ℕ} (f : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ))
    (w η : PairIdx N → ℚ) :
    dotWedge (wedgeDeriv f w) η = dotWedge w (wedgeDeriv (dualEndo f) η) := by
  have hpair : ∀ v₁ v₂ x₁ x₂ : Fin N → ℚ,
      dotWedge (wedgeDeriv f (wedge2 v₁ v₂)) (wedge2 x₁ x₂) =
        dotWedge (wedge2 v₁ v₂) (wedgeDeriv (dualEndo f) (wedge2 x₁ x₂)) := by
    intro v₁ v₂ x₁ x₂
    simp only [wedgeDeriv_wedge2, dotWedge_add_left, dotWedge_add_right, dotWedge_wedge2,
      dotVec_dualEndo]
    ring
  conv_lhs => rw [eta_eq_sum_wedge2 w, eta_eq_sum_wedge2 η]
  conv_rhs => rw [eta_eq_sum_wedge2 w, eta_eq_sum_wedge2 η]
  simp only [map_sum, map_smul]
  have hsum_left : ∀ (g : PairIdx N → PairIdx N → ℚ) (ζ : PairIdx N → ℚ),
      dotWedge (∑ p, g p) ζ = ∑ p, dotWedge (g p) ζ := fun g ζ =>
    map_sum ({ toFun := fun ξ => dotWedge ξ ζ, map_zero' := dotWedge_zero_left ζ,
               map_add' := fun ξ₁ ξ₂ => dotWedge_add_left ξ₁ ξ₂ ζ } :
      (PairIdx N → ℚ) →+ ℚ) g Finset.univ
  have hsum_right : ∀ (ξ : PairIdx N → ℚ) (g : PairIdx N → PairIdx N → ℚ),
      dotWedge ξ (∑ q, g q) = ∑ q, dotWedge ξ (g q) := fun ξ g =>
    map_sum ({ toFun := dotWedge ξ, map_zero' := dotWedge_zero_right ξ,
               map_add' := dotWedge_add_right ξ } :
      (PairIdx N → ℚ) →+ ℚ) g Finset.univ
  rw [hsum_left, hsum_left]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hsum_right, hsum_right]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [dotWedge_smul_left, dotWedge_smul_right, dotWedge_smul_left, dotWedge_smul_right, hpair]

theorem lieDerivation_apply_lie {s m : ℕ}
    (D : LieDerivation ℚ (HalperinLie s m) (HalperinLie s m)) (a b : HalperinLie s m) :
    D ⁅a, b⁆ = ⁅D a, b⁆ + ⁅a, D b⁆ := by
  have h := D.leibniz' a b
  change D ⁅a, b⁆ = ⁅a, D b⁆ - ⁅b, D a⁆ at h
  rw [h, ← lie_skew (D a) b]
  abel

/-- **Derivation Rigidity Theorem**:
Every rational Lie derivation `D : LieDerivation ℚ (HalperinLie s m) (HalperinLie s m)` preserves
the lower central filtration `𝔤 ⊇ F₁ ⊇ F₂ ⊇ 0` and acts on the successive quotients
`(𝔤 / F₁, F₁ / F₂, F₂)` by `(c, 2 c, 3 c)` for a single scalar `c : ℚ`. -/
theorem lieDerivation_rigidity {s m : ℕ} (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m)
    (D : LieDerivation ℚ (HalperinLie s m) (HalperinLie s m)) :
    ∃ c : ℚ,
      (∀ x : HalperinLie s m, D x - c • x ∈ idealF1 s m) ∧
      (∀ x ∈ idealF1 s m, D x - (2 * c) • x ∈ idealF2 s m) ∧
      (∀ x ∈ idealF2 s m, D x = (3 * c) • x) := by
  -- Step 1: `D` preserves `idealF1 s m` (via explicit bracket decomposition of `F₁`)
  have hD_u_in_F1 : ∀ u : IdxU s m → ℚ, (D ⟨0, 0, u⟩).v = 0 := by
    intro u
    have hu_mem : u ∈ Submodule.span ℚ { u' : IdxU s m → ℚ | ∃ v w, u' = bracketVW s m v w } := by
      rw [span_bracketVW_eq_top hs hm]; trivial
    refine Submodule.span_induction ?_ (by
        have h0 : (⟨0, 0, 0⟩ : HalperinLie s m) = 0 := rfl
        rw [h0, map_zero, zero_v])
      (fun u₁ u₂ _ _ h₁ h₂ => by
        have : (⟨0, 0, u₁ + u₂⟩ : HalperinLie s m) = ⟨0, 0, u₁⟩ + ⟨0, 0, u₂⟩ := by ext <;> simp
        rw [this, map_add, add_v, h₁, h₂, add_zero])
      (fun r u₁ _ h₁ => by
        have : (⟨0, 0, r • u₁⟩ : HalperinLie s m) = r • ⟨0, 0, u₁⟩ := by ext <;> simp
        rw [this, map_smul, smul_v, h₁, smul_zero]) hu_mem
    rintro _ ⟨v, w, rfl⟩
    have hbr : (⟨0, 0, bracketVW s m v w⟩ : HalperinLie s m) = ⁅inlV s m v, inlW s m w⁆ := by
      ext <;> simp [inlV, inlW, bracketVW_zero_left]
    rw [hbr, lieDerivation_apply_lie]
    simp
  have hD_F1 : ∀ x ∈ idealF1 s m, D x ∈ idealF1 s m := by
    intro x (hxv : x.v = 0)
    have hx_split : x =
        (∑ p : PairIdx (dimV s m),
          x.w p • ⁅inlV s m (Pi.single (M := fun _ => ℚ) p.1.1 1),
                   inlV s m (Pi.single (M := fun _ => ℚ) p.1.2 1)⁆) +
        ⟨0, 0, x.u⟩ := by
      apply HalperinLie.ext
      · simp [hxv]
      · conv_lhs => rw [eta_eq_sum_wedge2 x.w]
        simp [inlV]
      · simp [inlV, bracketVW_zero_right]
    change (D x).v = 0
    rw [hx_split, map_add, map_sum, add_v, hD_u_in_F1, add_zero, sum_v]
    apply Finset.sum_eq_zero
    intro p _
    rw [map_smul, lieDerivation_apply_lie]
    simp
  -- Step 2: `D` preserves `idealF2 s m`
  have hD_F2 : ∀ x ∈ idealF2 s m, D x ∈ idealF2 s m := by
    intro x (hx : x.v = 0 ∧ x.w = 0)
    have hx_eq : x = ⟨0, 0, x.u⟩ := by ext <;> simp [hx.1, hx.2]
    rw [hx_eq]
    have hu_mem : x.u ∈ Submodule.span ℚ { u' : IdxU s m → ℚ | ∃ v w, u' = bracketVW s m v w } := by
      rw [span_bracketVW_eq_top hs hm]; trivial
    refine Submodule.span_induction ?_ (by
        have h0 : (⟨0, 0, 0⟩ : HalperinLie s m) = 0 := rfl
        rw [h0, map_zero]; exact ⟨rfl, rfl⟩)
      (fun u₁ u₂ _ _ h₁ h₂ => by
        have : (⟨0, 0, u₁ + u₂⟩ : HalperinLie s m) = ⟨0, 0, u₁⟩ + ⟨0, 0, u₂⟩ := by ext <;> simp
        rw [this, map_add]; exact (idealF2 s m).add_mem h₁ h₂)
      (fun r u₁ _ h₁ => by
        have : (⟨0, 0, r • u₁⟩ : HalperinLie s m) = r • ⟨0, 0, u₁⟩ := by ext <;> simp
        rw [this, map_smul]; exact (idealF2 s m).smul_mem r h₁) hu_mem
    rintro _ ⟨v, w, rfl⟩
    have hbr : (⟨0, 0, bracketVW s m v w⟩ : HalperinLie s m) = ⁅inlV s m v, inlW s m w⁆ := by
      ext <;> simp [inlV, inlW, bracketVW_zero_left]
    have hDw_v : (D (inlW s m w)).v = 0 := hD_F1 (inlW s m w) rfl
    have hInlW_v : (inlW s m w).v = 0 := rfl
    change (D ⟨0, 0, bracketVW s m v w⟩).v = 0 ∧ (D ⟨0, 0, bracketVW s m v w⟩).w = 0
    rw [hbr, lieDerivation_apply_lie]
    exact ⟨by simp, by simp [hInlW_v, hDw_v]⟩
  -- Step 3: `D` preserves `LieAlgebra.center ℚ (HalperinLie s m)`
  have hD_center : ∀ z ∈ LieAlgebra.center ℚ (HalperinLie s m),
      D z ∈ LieAlgebra.center ℚ (HalperinLie s m) := by
    intro z hz
    rw [LieModule.mem_maxTrivSubmodule] at hz ⊢
    intro y
    have h0 : D ⁅y, z⁆ = 0 := by rw [hz y, map_zero]
    rw [lieDerivation_apply_lie, hz (D y), zero_add] at h0
    exact h0
  -- Step 4: Associated graded linear maps `fV` on `V` and `fW = wedgeDeriv fV` on `W`
  let projV : HalperinLie s m →ₗ[ℚ] (Fin (dimV s m) → ℚ) :=
    { toFun := HalperinLie.v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let projW : HalperinLie s m →ₗ[ℚ] (PairIdx (dimV s m) → ℚ) :=
    { toFun := HalperinLie.w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let fV : (Fin (dimV s m) → ℚ) →ₗ[ℚ] (Fin (dimV s m) → ℚ) :=
    projV ∘ₗ (D : HalperinLie s m →ₗ[ℚ] HalperinLie s m) ∘ₗ inlV s m
  let fW : (PairIdx (dimV s m) → ℚ) →ₗ[ℚ] (PairIdx (dimV s m) → ℚ) :=
    projW ∘ₗ (D : HalperinLie s m →ₗ[ℚ] HalperinLie s m) ∘ₗ inlW s m
  have hfW_eq : fW = wedgeDeriv fV := by
    apply LinearMap.ext
    intro w
    have hgen : ∀ v₁ v₂ : Fin (dimV s m) → ℚ,
        fW (wedge2 v₁ v₂) = wedgeDeriv fV (wedge2 v₁ v₂) := by
      intro v₁ v₂
      have hbr_eq : inlW s m (wedge2 v₁ v₂) = ⁅inlV s m v₁, inlV s m v₂⁆ := by
        ext <;> simp [inlV, inlW, bracketVW_zero_right]
      change (D (inlW s m (wedge2 v₁ v₂))).w = wedgeDeriv fV (wedge2 v₁ v₂)
      rw [hbr_eq, lieDerivation_apply_lie]
      simp [wedgeDeriv_wedge2, fV, projV, inlV]
    conv_lhs => rw [eta_eq_sum_wedge2 w]
    conv_rhs => rw [eta_eq_sum_wedge2 w]
    simp only [map_sum, map_smul, hgen]
  -- Step 5: `dualEndo fV` stabilizes `subspaceP s m`, hence equals `c • id`
  have hstab_P : ∀ η ∈ subspaceP s m, wedgeDeriv (dualEndo fV) η ∈ subspaceP s m := by
    intro η hη
    refine mem_of_dotWedge_perpWedge_eq_zero (subspaceP s m) (wedgeDeriv (dualEndo fV) η) ?_
    intro w hw
    have hw_cent : inlW s m w ∈ LieAlgebra.center ℚ (HalperinLie s m) :=
      (mem_center_iff hs hm (inlW s m w)).mpr ⟨rfl, hw⟩
    have hDw_cent : D (inlW s m w) ∈ LieAlgebra.center ℚ (HalperinLie s m) :=
      hD_center _ hw_cent
    have hfw_perp : fW w ∈ perpWedge (subspaceP s m) :=
      ((mem_center_iff hs hm (D (inlW s m w))).mp hDw_cent).2
    rw [← dotWedge_wedgeDeriv_dualEndo, ← hfW_eq]
    exact hfw_perp η hη
  rcases stabilizer_of_subspaceP_eq_scalar hs hm (dualEndo fV) hstab_P with ⟨c, hc⟩
  have hfV_scalar : ∀ v : Fin (dimV s m) → ℚ, fV v = c • v := by
    intro v
    ext k
    have hdot := dotVec_dualEndo fV v (Pi.single (M := fun _ => ℚ) k 1)
    rw [hc, LinearMap.smul_apply, LinearMap.id_apply] at hdot
    have hlhs : dotVec (fV v) (Pi.single (M := fun _ => ℚ) k 1) = fV v k := by
      unfold dotVec
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hl 1, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    have hrhs : dotVec v (c • Pi.single (M := fun _ => ℚ) k 1) = c * v k := by
      unfold dotVec
      rw [Finset.sum_eq_single k]
      · simp [mul_comm]
      · intro l _ hl
        simp [Pi.single_eq_of_ne (M := fun _ => ℚ) hl 1]
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    rw [hlhs, hrhs] at hdot
    simpa [smul_eq_mul] using hdot
  have hfW_scalar : ∀ w : PairIdx (dimV s m) → ℚ, fW w = (2 * c) • w := by
    intro w
    rw [hfW_eq]
    have hgen : ∀ v₁ v₂ : Fin (dimV s m) → ℚ,
        wedgeDeriv fV (wedge2 v₁ v₂) = (2 * c) • wedge2 v₁ v₂ := by
      intro v₁ v₂
      rw [wedgeDeriv_wedge2, hfV_scalar, hfV_scalar, wedge2_smul_left, wedge2_smul_right,
        ← add_smul, two_mul]
    conv_lhs => rw [eta_eq_sum_wedge2 w]
    conv_rhs => rw [eta_eq_sum_wedge2 w]
    simp only [map_sum, map_smul, hgen, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => smul_comm _ _ _
  -- Step 6: Deduce `(c, 2 c, 3 c)` action on `(𝔤 / F₁, F₁ / F₂, F₂)`
  have hact_V : ∀ x : HalperinLie s m, D x - c • x ∈ idealF1 s m := by
    intro x
    have hx_split : x = inlV s m x.v + ⟨0, x.w, x.u⟩ := by ext <;> simp [inlV]
    have hrem_F1 : (⟨0, x.w, x.u⟩ : HalperinLie s m) ∈ idealF1 s m := rfl
    have hDrem_v : (D ⟨0, x.w, x.u⟩).v = 0 := hD_F1 _ hrem_F1
    change (D x - c • x).v = 0
    have hDx_v : (D x).v = fV x.v := by
      conv_lhs => rw [hx_split]
      rw [map_add]
      simp [hDrem_v, fV, projV]
    rw [sub_v, hDx_v, hfV_scalar, smul_v, sub_self]
  have hact_F1 : ∀ x ∈ idealF1 s m, D x - (2 * c) • x ∈ idealF2 s m := by
    intro x (hxv : x.v = 0)
    have hx_split : x = inlW s m x.w + ⟨0, 0, x.u⟩ := by ext <;> simp [inlW, hxv]
    have hrem_F2 : (⟨0, 0, x.u⟩ : HalperinLie s m) ∈ idealF2 s m := ⟨rfl, rfl⟩
    have hDrem : (D ⟨0, 0, x.u⟩).v = 0 ∧ (D ⟨0, 0, x.u⟩).w = 0 := hD_F2 _ hrem_F2
    have hDx_v : (D x).v = 0 := hD_F1 x hxv
    have hDx_w : (D x).w = fW x.w := by
      conv_lhs => rw [hx_split]
      rw [map_add]
      simp [hDrem.2, fW, projW]
    exact ⟨by simp [hDx_v, hxv], by rw [sub_w, hDx_w, hfW_scalar, smul_w, sub_self]⟩
  have hact_F2 : ∀ x ∈ idealF2 s m, D x = (3 * c) • x := by
    intro x (hx : x.v = 0 ∧ x.w = 0)
    have hx_eq : x = ⟨0, 0, x.u⟩ := by ext <;> simp [hx.1, hx.2]
    rw [hx_eq]
    have hu_mem : x.u ∈ Submodule.span ℚ { u : IdxU s m → ℚ | ∃ v w, u = bracketVW s m v w } := by
      rw [span_bracketVW_eq_top hs hm]; trivial
    refine Submodule.span_induction ?_ (by
        have h0 : (⟨0, 0, 0⟩ : HalperinLie s m) = 0 := rfl
        rw [h0, map_zero, smul_zero])
      (fun u₁ u₂ _ _ h₁ h₂ => by
        have : (⟨0, 0, u₁ + u₂⟩ : HalperinLie s m) = ⟨0, 0, u₁⟩ + ⟨0, 0, u₂⟩ := by ext <;> simp
        rw [this, map_add, h₁, h₂, smul_add])
      (fun r u₁ _ h₁ => by
        have : (⟨0, 0, r • u₁⟩ : HalperinLie s m) = r • ⟨0, 0, u₁⟩ := by ext <;> simp
        rw [this, map_smul, h₁, smul_comm]) hu_mem
    rintro _ ⟨v, w, rfl⟩
    have hbr : (⟨0, 0, bracketVW s m v w⟩ : HalperinLie s m) = ⁅inlV s m v, inlW s m w⁆ := by
      ext <;> simp [inlV, inlW, bracketVW_zero_left]
    rw [hbr, lieDerivation_apply_lie]
    let r₁ := D (inlV s m v) - c • inlV s m v
    let r₂ := D (inlW s m w) - (2 * c) • inlW s m w
    have hr₁_v : r₁.v = 0 := hact_V (inlV s m v)
    have hr₂_vw : r₂.v = 0 ∧ r₂.w = 0 := hact_F1 (inlW s m w) rfl
    have hDv : D (inlV s m v) = c • inlV s m v + r₁ := by simp [r₁]
    have hDw : D (inlW s m w) = (2 * c) • inlW s m w + r₂ := by simp [r₂]
    have hr₁_kill : ⁅r₁, inlW s m w⁆ = 0 := by
      ext <;> simp [inlW, hr₁_v, bracketVW_zero_left]
    have hr₂_kill : ⁅inlV s m v, r₂⁆ = 0 := by
      ext <;> simp [inlV, hr₂_vw.1, hr₂_vw.2, bracketVW_zero_right]
    rw [hDv, hDw, add_lie, lie_add, hr₁_kill, hr₂_kill, add_zero, add_zero, smul_lie, lie_smul,
      ← add_smul]
    congr 1
    ring
  exact ⟨c, hact_V, hact_F1, hact_F2⟩

end HalperinLie


/-! ## Part IV.A: Natural Positive Grading and All Integral Multigradings of `HalperinLie s m` -/

/-- Univariate Euler polynomial `p₀(T) = (1 - T)^n (1 - T²)^w (1 - T³)^u ∈ ℤ[T]`. -/
noncomputable def univariateEulerPoly (s m : ℕ) : Polynomial ℤ :=
  (1 - Polynomial.X) ^ (dimV s m) *
    (1 - Polynomial.X ^ 2) ^ (dimW s m) *
    (1 - Polynomial.X ^ 3) ^ (dimU s m)

/-- `ℓ₁` coefficient norm `‖p‖₁ = ∑_k |coeff_k(p)|` of an integer polynomial `p ∈ ℤ[T]`. -/
def polyL1Norm (p : Polynomial ℤ) : ℕ :=
  ∑ k ∈ p.support, (p.coeff k).natAbs

/-- `ℓ₁` coefficient norm `‖p‖₁ = ∑_α |coeff_α(p)|` of a multivariable Laurent polynomial
`p ∈ ℤ[x_1^{±1}, …, x_r^{±1}] = AddMonoidAlgebra ℤ (Fin r → ℤ)`. -/
def laurentL1Norm {r : ℕ} (p : AddMonoidAlgebra ℤ (Fin r → ℤ)) : ℕ :=
  ∑ α ∈ p.coeff.support, (p.coeff α).natAbs

@[simp] theorem laurentL1Norm_zero {r : ℕ} :
    laurentL1Norm (0 : AddMonoidAlgebra ℤ (Fin r → ℤ)) = 0 := by
  unfold laurentL1Norm
  simp

/-- Canonical finite support `{ α | G α ≠ ⊥ }` of any internal direct-sum decomposition `G`
of a finite-dimensional `ℚ`-vector space `M`. -/
noncomputable def gradingSupport {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    {ι : Type*} [DecidableEq ι] (G : ι → Submodule ℚ M) (hInt : DirectSum.IsInternal G) :
    Finset ι := by
  classical
  let b := Module.finBasis ℚ M
  let e : (⨁ α : ι, ↥(G α)) ≃ₗ[ℚ] M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap G)
      (show Function.Bijective (DirectSum.coeLinearMap G) from hInt)
  exact ((Finset.univ : Finset (Fin (Module.finrank ℚ M))).biUnion
    (fun i => DFinsupp.support (e.symm (b i)))).filter (fun α => G α ≠ ⊥)

theorem directSum_finset_sum_apply {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    [∀ i, AddCommMonoid (β i)] {γ : Type*} (S : Finset γ) (f : γ → ⨁ i, β i) (a : ι) :
    (∑ c ∈ S, f c) a = ∑ c ∈ S, (f c) a := by
  classical
  refine Finset.induction_on S rfl ?_
  intro c T hc ih
  rw [Finset.sum_insert hc, Finset.sum_insert hc, DirectSum.add_apply, ih]

theorem mem_gradingSupport_iff {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    {ι : Type*} [DecidableEq ι] (G : ι → Submodule ℚ M) (hInt : DirectSum.IsInternal G) (α : ι) :
    α ∈ gradingSupport G hInt ↔ G α ≠ ⊥ := by
  classical
  unfold gradingSupport
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro hne
    refine ⟨?_, hne⟩
    let b := Module.finBasis ℚ M
    let e : (⨁ β : ι, ↥(G β)) ≃ₗ[ℚ] M :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap G)
        (show Function.Bijective (DirectSum.coeLinearMap G) from hInt)
    have hex : ∃ y ∈ G α, y ≠ 0 := by
      by_contra hno
      apply hne
      rw [eq_bot_iff]
      intro y hy
      exact by_contra fun hy0 => hno ⟨y, hy, hy0⟩
    rcases hex with ⟨y, hy, hy0⟩
    have hof_eq : e.symm y = DirectSum.of (fun β => ↥(G β)) α ⟨y, hy⟩ := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact (DirectSum.coeLinearMap_of G α ⟨y, hy⟩).symm
    have hy_exp : y = ∑ i : Fin (Module.finrank ℚ M), (b.repr y i) • b i :=
      (b.sum_repr y).symm
    have he_exp : e.symm y = ∑ i : Fin (Module.finrank ℚ M), (b.repr y i) • e.symm (b i) := by
      conv_lhs => rw [hy_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_smul e.symm _ _
    have hat_α : (e.symm y) α ≠ 0 := by
      rw [hof_eq, DirectSum.of_eq_same]
      intro hsub
      exact hy0 (congrArg Subtype.val hsub)
    by_contra hnot
    apply hat_α
    rw [he_exp, directSum_finset_sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hi0 : (e.symm (b i)) α = 0 :=
      by_contra fun hnz => hnot ⟨i, (DFinsupp.mem_support_toFun (e.symm (b i)) α).mpr hnz⟩
    rw [DFinsupp.smul_apply, hi0, smul_zero]

/-- The Deninger–Singhof multivariable Laurent Euler polynomial
`p_G(x) = ∏_α (1 - x^α)^{dim G_α} ∈ AddMonoidAlgebra ℤ (Fin r → ℤ)` of an internal `ℤ^r`-grading `G`. -/
noncomputable def eulerPoly {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    {r : ℕ} (G : (Fin r → ℤ) → Submodule ℚ M) (hInt : DirectSum.IsInternal G) :
    AddMonoidAlgebra ℤ (Fin r → ℤ) :=
  ∏ α ∈ gradingSupport G hInt,
    (1 - AddMonoidAlgebra.single α (1 : ℤ)) ^ (Module.finrank ℚ (G α))

/-- Predicate that `G : (Fin r → ℤ) → Submodule ℚ L` is an internal Lie algebra `ℤ^r`-multigrading. -/
def IsLieMultigrading {L : Type*} [LieRing L] [LieAlgebra ℚ L] {r : ℕ}
    (G : (Fin r → ℤ) → Submodule ℚ L) : Prop :=
  DirectSum.IsInternal G ∧
    ∀ (α β : Fin r → ℤ), ∀ x ∈ G α, ∀ y ∈ G β, ⁅x, y⁆ ∈ G (α + β)

/-- Natural positive `ℤ¹`-grading `(1, 2, 3)` on `HalperinLie s m = V ⊕ W ⊕ U`. -/
def naturalGrading (s m : ℕ) : (Fin 1 → ℤ) → Submodule ℚ (HalperinLie s m) :=
  fun α =>
    if α 0 = 1 then LinearMap.range (HalperinLie.inlV s m)
    else if α 0 = 2 then LinearMap.range (HalperinLie.inlW s m)
    else if α 0 = 3 then LinearMap.range (HalperinLie.inlU s m)
    else ⊥

theorem naturalGrading_pos {s m : ℕ} {α : Fin 1 → ℤ} (h : naturalGrading s m α ≠ ⊥) :
    0 < α 0 := by
  unfold naturalGrading at h
  by_cases h1 : α 0 = 1
  · omega
  · by_cases h2 : α 0 = 2
    · omega
    · by_cases h3 : α 0 = 3
      · omega
      · simp [h1, h2, h3] at h

theorem naturalGrading_zero (s m : ℕ) : naturalGrading s m 0 = ⊥ := by
  by_contra h
  have hpos := naturalGrading_pos h
  simp at hpos

theorem naturalGrading_isLieMultigrading (s m : ℕ) :
    IsLieMultigrading (naturalGrading s m) := by
  let w1 : Fin 1 → ℤ := fun _ => 1
  let w2 : Fin 1 → ℤ := fun _ => 2
  let w3 : Fin 1 → ℤ := fun _ => 3
  have hw1 : naturalGrading s m w1 = LinearMap.range (HalperinLie.inlV s m) := by
    simp [naturalGrading, w1]
  have hw2 : naturalGrading s m w2 = LinearMap.range (HalperinLie.inlW s m) := by
    simp [naturalGrading, w2]
  have hw3 : naturalGrading s m w3 = LinearMap.range (HalperinLie.inlU s m) := by
    simp [naturalGrading, w3]
  refine ⟨?_, ?_⟩
  · rw [DirectSum.IsInternal, Function.bijective_iff_has_inverse]
    let inv : HalperinLie s m → ⨁ α : Fin 1 → ℤ, ↥(naturalGrading s m α) := fun x =>
      DirectSum.of (fun α => ↥(naturalGrading s m α)) w1
        ⟨HalperinLie.inlV s m x.v, by rw [hw1]; exact ⟨x.v, rfl⟩⟩ +
      DirectSum.of (fun α => ↥(naturalGrading s m α)) w2
        ⟨HalperinLie.inlW s m x.w, by rw [hw2]; exact ⟨x.w, rfl⟩⟩ +
      DirectSum.of (fun α => ↥(naturalGrading s m α)) w3
        ⟨HalperinLie.inlU s m x.u, by rw [hw3]; exact ⟨x.u, rfl⟩⟩
    have hinv_add : ∀ x y : HalperinLie s m, inv (x + y) = inv x + inv y := by
      intro x y
      have hv : (⟨HalperinLie.inlV s m (x + y).v, by rw [hw1]; exact ⟨(x + y).v, rfl⟩⟩ :
          ↥(naturalGrading s m w1)) =
          ⟨HalperinLie.inlV s m x.v, by rw [hw1]; exact ⟨x.v, rfl⟩⟩ +
          ⟨HalperinLie.inlV s m y.v, by rw [hw1]; exact ⟨y.v, rfl⟩⟩ := by
        apply Subtype.ext; simp [map_add]
      have hw : (⟨HalperinLie.inlW s m (x + y).w, by rw [hw2]; exact ⟨(x + y).w, rfl⟩⟩ :
          ↥(naturalGrading s m w2)) =
          ⟨HalperinLie.inlW s m x.w, by rw [hw2]; exact ⟨x.w, rfl⟩⟩ +
          ⟨HalperinLie.inlW s m y.w, by rw [hw2]; exact ⟨y.w, rfl⟩⟩ := by
        apply Subtype.ext; simp [map_add]
      have hu : (⟨HalperinLie.inlU s m (x + y).u, by rw [hw3]; exact ⟨(x + y).u, rfl⟩⟩ :
          ↥(naturalGrading s m w3)) =
          ⟨HalperinLie.inlU s m x.u, by rw [hw3]; exact ⟨x.u, rfl⟩⟩ +
          ⟨HalperinLie.inlU s m y.u, by rw [hw3]; exact ⟨y.u, rfl⟩⟩ := by
        apply Subtype.ext; simp [map_add]
      dsimp only [inv]
      rw [hv, hw, hu, map_add, map_add, map_add]
      abel
    have hinv_zero : inv 0 = 0 := by
      have hv0 : (⟨HalperinLie.inlV s m (0 : HalperinLie s m).v,
          by rw [hw1]; exact ⟨(0 : HalperinLie s m).v, rfl⟩⟩ :
          ↥(naturalGrading s m w1)) = 0 := by apply Subtype.ext; simp
      have hw0 : (⟨HalperinLie.inlW s m (0 : HalperinLie s m).w,
          by rw [hw2]; exact ⟨(0 : HalperinLie s m).w, rfl⟩⟩ :
          ↥(naturalGrading s m w2)) = 0 := by apply Subtype.ext; simp
      have hu0 : (⟨HalperinLie.inlU s m (0 : HalperinLie s m).u,
          by rw [hw3]; exact ⟨(0 : HalperinLie s m).u, rfl⟩⟩ :
          ↥(naturalGrading s m w3)) = 0 := by apply Subtype.ext; simp
      dsimp only [inv]
      rw [hv0, hw0, hu0]
      simp
    refine ⟨inv, ?_, ?_⟩
    · intro d
      refine DirectSum.induction_on d ?_ ?_ ?_
      · simp [hinv_zero]
      · intro α y
        rw [DirectSum.coeAddMonoidHom_of]
        by_cases h1 : α 0 = 1
        · have hα : α = w1 := funext fun idx => by fin_cases idx; exact h1
          subst hα
          rcases (hw1 ▸ y.2 : (y : HalperinLie s m) ∈ LinearMap.range (HalperinLie.inlV s m)) with
            ⟨v, hv⟩
          have hy_w : (y : HalperinLie s m).w = 0 := by rw [← hv]; rfl
          have hy_u : (y : HalperinLie s m).u = 0 := by rw [← hv]; rfl
          have hw0 : (⟨HalperinLie.inlW s m (y : HalperinLie s m).w, ⟨_, rfl⟩⟩ :
              ↥(naturalGrading s m w2)) = 0 := by apply Subtype.ext; simp [hy_w]
          have hu0 : (⟨HalperinLie.inlU s m (y : HalperinLie s m).u, ⟨_, rfl⟩⟩ :
              ↥(naturalGrading s m w3)) = 0 := by apply Subtype.ext; simp [hy_u]
          have hv_eq : (⟨HalperinLie.inlV s m (y : HalperinLie s m).v, ⟨_, rfl⟩⟩ :
              ↥(naturalGrading s m w1)) = y := by
            apply Subtype.ext; rw [← hv]; rfl
          dsimp only [inv]
          rw [hv_eq, hw0, hu0]; simp
        · by_cases h2 : α 0 = 2
          · have hα : α = w2 := funext fun idx => by fin_cases idx; exact h2
            subst hα
            rcases (hw2 ▸ y.2 : (y : HalperinLie s m) ∈ LinearMap.range (HalperinLie.inlW s m)) with
              ⟨w, hw⟩
            have hy_v : (y : HalperinLie s m).v = 0 := by rw [← hw]; rfl
            have hy_u : (y : HalperinLie s m).u = 0 := by rw [← hw]; rfl
            have hv0 : (⟨HalperinLie.inlV s m (y : HalperinLie s m).v, ⟨_, rfl⟩⟩ :
                ↥(naturalGrading s m w1)) = 0 := by apply Subtype.ext; simp [hy_v]
            have hu0 : (⟨HalperinLie.inlU s m (y : HalperinLie s m).u, ⟨_, rfl⟩⟩ :
                ↥(naturalGrading s m w3)) = 0 := by apply Subtype.ext; simp [hy_u]
            have hw_eq : (⟨HalperinLie.inlW s m (y : HalperinLie s m).w, ⟨_, rfl⟩⟩ :
                ↥(naturalGrading s m w2)) = y := by
              apply Subtype.ext; rw [← hw]; rfl
            dsimp only [inv]
            rw [hv0, hw_eq, hu0]; simp
          · by_cases h3 : α 0 = 3
            · have hα : α = w3 := funext fun idx => by fin_cases idx; exact h3
              subst hα
              rcases (hw3 ▸ y.2 : (y : HalperinLie s m) ∈ LinearMap.range (HalperinLie.inlU s m)) with
                ⟨u, hu⟩
              have hy_v : (y : HalperinLie s m).v = 0 := by rw [← hu]; rfl
              have hy_w : (y : HalperinLie s m).w = 0 := by rw [← hu]; rfl
              have hv0 : (⟨HalperinLie.inlV s m (y : HalperinLie s m).v, ⟨_, rfl⟩⟩ :
                  ↥(naturalGrading s m w1)) = 0 := by apply Subtype.ext; simp [hy_v]
              have hw0 : (⟨HalperinLie.inlW s m (y : HalperinLie s m).w, ⟨_, rfl⟩⟩ :
                  ↥(naturalGrading s m w2)) = 0 := by apply Subtype.ext; simp [hy_w]
              have hu_eq : (⟨HalperinLie.inlU s m (y : HalperinLie s m).u, ⟨_, rfl⟩⟩ :
                  ↥(naturalGrading s m w3)) = y := by
                apply Subtype.ext; rw [← hu]; rfl
              dsimp only [inv]
              rw [hv0, hw0, hu_eq]; simp
            · have hy0 : y = 0 := by
                have hm : (y : HalperinLie s m) ∈ naturalGrading s m α := y.2
                simp [naturalGrading, h1, h2, h3] at hm
                exact hm
              rw [hy0, ZeroMemClass.coe_zero, hinv_zero, map_zero]
      · intro d₁ d₂ h₁ h₂
        rw [map_add, hinv_add, h₁, h₂]
    · intro x
      dsimp only [inv]
      simp only [map_add, DirectSum.coeAddMonoidHom_of]
      ext <;> simp [HalperinLie.inlV, HalperinLie.inlW, HalperinLie.inlU]
  · intro α β x hx y hy
    unfold naturalGrading at hx hy ⊢
    by_cases ha1 : α 0 = 1
    · simp only [ha1, ↓reduceIte] at hx
      rcases hx with ⟨vx, rfl⟩
      by_cases hb1 : β 0 = 1
      · simp only [hb1, ↓reduceIte] at hy
        rcases hy with ⟨vy, rfl⟩
        have hsum : (α + β) 0 = 2 := by simp [Pi.add_apply, ha1, hb1]
        simp only [hsum]
        refine ⟨wedge2 vx vy, ?_⟩
        ext <;> simp [HalperinLie.inlV, HalperinLie.inlW, bracketVW_zero_right]
      · by_cases hb2 : β 0 = 2
        · simp only [hb2, ↓reduceIte] at hy
          rcases hy with ⟨wy, rfl⟩
          have hsum : (α + β) 0 = 3 := by simp [Pi.add_apply, ha1, hb2]
          simp only [hsum]
          refine ⟨bracketVW s m vx wy, ?_⟩
          ext <;> simp [HalperinLie.inlV, HalperinLie.inlW, HalperinLie.inlU, bracketVW_zero_left]
        · by_cases hb3 : β 0 = 3
          · simp only [hb3, ↓reduceIte] at hy
            rcases hy with ⟨uy, rfl⟩
            have h0 : ⁅HalperinLie.inlV s m vx, HalperinLie.inlU s m uy⁆ = 0 := by
              ext <;> simp [HalperinLie.inlV, HalperinLie.inlU, bracketVW_zero_right]
            rw [h0]; exact zero_mem _
          · simp only [hb1, hb2, hb3, ↓reduceIte] at hy
            have hy0 : y = 0 := hy
            rw [hy0, lie_zero]; exact zero_mem _
    · by_cases ha2 : α 0 = 2
      · simp only [ha2, ↓reduceIte] at hx
        rcases hx with ⟨wx, rfl⟩
        by_cases hb1 : β 0 = 1
        · simp only [hb1, ↓reduceIte] at hy
          rcases hy with ⟨vy, rfl⟩
          have hsum : (α + β) 0 = 3 := by simp [Pi.add_apply, ha2, hb1]
          simp only [hsum]
          refine ⟨-bracketVW s m vy wx, ?_⟩
          ext <;> simp [HalperinLie.inlV, HalperinLie.inlW, HalperinLie.inlU, bracketVW_zero_left]
        · by_cases hb2 : β 0 = 2
          · simp only [hb2, ↓reduceIte] at hy
            rcases hy with ⟨wy, rfl⟩
            have h0 : ⁅HalperinLie.inlW s m wx, HalperinLie.inlW s m wy⁆ = 0 := by
              ext <;> simp [HalperinLie.inlW, bracketVW_zero_left]
            rw [h0]; exact zero_mem _
          · by_cases hb3 : β 0 = 3
            · simp only [hb3, ↓reduceIte] at hy
              rcases hy with ⟨uy, rfl⟩
              have h0 : ⁅HalperinLie.inlW s m wx, HalperinLie.inlU s m uy⁆ = 0 := by
                ext <;> simp [HalperinLie.inlW, HalperinLie.inlU, bracketVW_zero_left]
              rw [h0]; exact zero_mem _
            · simp only [hb1, hb2, hb3, ↓reduceIte, Submodule.mem_bot] at hy
              rw [hy, lie_zero]; exact zero_mem _
      · by_cases ha3 : α 0 = 3
        · simp only [ha3, ↓reduceIte] at hx
          rcases hx with ⟨ux, rfl⟩
          have h0 : ⁅HalperinLie.inlU s m ux, y⁆ = 0 := by
            ext <;> simp [HalperinLie.inlU, bracketVW_zero_left, bracketVW_zero_right]
          rw [h0]; exact zero_mem _
        · simp only [ha1, ha2, ha3, ↓reduceIte, Submodule.mem_bot] at hx
          rw [hx, zero_lie]; exact zero_mem _

/-- Coordinate weight derivation `D_c : LieDerivation ℚ L L` associated to an internal Lie
`ℤ^r`-multigrading `G` and coordinate `c : Fin r`, acting on `G α` by scalar multiplication by `α c`. -/
noncomputable def weightLieDerivation {L : Type*} [LieRing L] [LieAlgebra ℚ L] {r : ℕ}
    (G : (Fin r → ℤ) → Submodule ℚ L) (hG : IsLieMultigrading G) (c : Fin r) :
    LieDerivation ℚ L L :=
  let e : (⨁ α : Fin r → ℤ, ↥(G α)) ≃ₗ[ℚ] L :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap G)
      (show Function.Bijective (DirectSum.coeLinearMap G) from hG.1)
  let scale : (⨁ α : Fin r → ℤ, ↥(G α)) →ₗ[ℚ] L :=
    DirectSum.toModule ℚ (Fin r → ℤ) L (fun α => ((α c : ℤ) : ℚ) • (G α).subtype)
  let f : L →ₗ[ℚ] L := scale ∘ₗ e.symm
  have hf_on : ∀ (α : Fin r → ℤ) (x : L) (hx : x ∈ G α), f x = ((α c : ℤ) : ℚ) • x := by
    intro α x hx
    have he : e.symm x = DirectSum.lof ℚ (Fin r → ℤ) (fun β => ↥(G β)) α ⟨x, hx⟩ := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact (DirectSum.coeLinearMap_of G α ⟨x, hx⟩).symm
    change scale (e.symm x) = ((α c : ℤ) : ℚ) • x
    rw [he, DirectSum.toModule_lof]
    rfl
  { toLinearMap := f
    leibniz' := fun x y => by
      have hds : ∀ d₁ d₂ : ⨁ α : Fin r → ℤ, ↥(G α),
          f ⁅e d₁, e d₂⁆ = ⁅e d₁, f (e d₂)⁆ - ⁅e d₂, f (e d₁)⁆ := by
        intro d₁
        refine DirectSum.induction_on d₁ ?_ ?_ ?_
        · intro d₂; simp
        · intro α u d₂
          refine DirectSum.induction_on d₂ ?_ ?_ ?_
          · simp
          · intro β v
            have heu : e (DirectSum.of (fun γ => ↥(G γ)) α u) = (u : L) :=
              DirectSum.coeLinearMap_of G α u
            have hev : e (DirectSum.of (fun γ => ↥(G γ)) β v) = (v : L) :=
              DirectSum.coeLinearMap_of G β v
            rw [heu, hev, hf_on α u u.2, hf_on β v v.2,
              hf_on (α + β) ⁅(u : L), (v : L)⁆ (hG.2 α β u u.2 v v.2)]
            simp only [Pi.add_apply, Int.cast_add, add_smul, lie_smul]
            rw [← lie_skew (u : L) (v : L), smul_neg]
            abel
          · intro b₁ b₂ hb₁ hb₂
            simp only [map_add, lie_add, add_lie, hb₁, hb₂]
            abel
        · intro a₁ a₂ ha₁ ha₂ d₂
          simp only [map_add, add_lie, lie_add, ha₁ d₂, ha₂ d₂]
          abel
      simpa [e.apply_symm_apply] using hds (e.symm x) (e.symm y) }

theorem weightLieDerivation_apply_mem {L : Type*} [LieRing L] [LieAlgebra ℚ L] {r : ℕ}
    (G : (Fin r → ℤ) → Submodule ℚ L) (hG : IsLieMultigrading G) (c : Fin r)
    {α : Fin r → ℤ} {x : L} (hx : x ∈ G α) :
    weightLieDerivation G hG c x = ((α c : ℤ) : ℚ) • x := by
  let e : (⨁ β : Fin r → ℤ, ↥(G β)) ≃ₗ[ℚ] L :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap G)
      (show Function.Bijective (DirectSum.coeLinearMap G) from hG.1)
  have he : e.symm x = DirectSum.lof ℚ (Fin r → ℤ) (fun β => ↥(G β)) α ⟨x, hx⟩ := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of G α ⟨x, hx⟩).symm
  change DirectSum.toModule ℚ (Fin r → ℤ) L (fun β => ((β c : ℤ) : ℚ) • (G β).subtype) (e.symm x) = _
  rw [he, DirectSum.toModule_lof]
  rfl

/-- Substitution homomorphism `T ↦ x^{α₀}` from `ℤ[T]` into `AddMonoidAlgebra ℤ (Fin r → ℤ)`. -/
noncomputable def substWeight {r : ℕ} (α₀ : Fin r → ℤ) :
    Polynomial ℤ →+* AddMonoidAlgebra ℤ (Fin r → ℤ) :=
  Polynomial.eval₂RingHom (algebraMap ℤ (AddMonoidAlgebra ℤ (Fin r → ℤ)))
    (AddMonoidAlgebra.single α₀ (1 : ℤ))

theorem single_pow_eq {r : ℕ} (α₀ : Fin r → ℤ) (k : ℕ) :
    (AddMonoidAlgebra.single α₀ (1 : ℤ)) ^ k = AddMonoidAlgebra.single (k • α₀) (1 : ℤ) := by
  induction k with
  | zero =>
      rw [pow_zero, zero_nsmul, AddMonoidAlgebra.one_def]
  | succ k ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, succ_nsmul, mul_one]

/-- When `α₀ ≠ 0`, `T ↦ x^{α₀}` preserves the `ℓ₁` coefficient norm of every integer polynomial. -/
theorem laurentL1Norm_substWeight {r : ℕ} {α₀ : Fin r → ℤ} (hα₀ : α₀ ≠ 0) (p : Polynomial ℤ) :
    laurentL1Norm (substWeight α₀ p) = polyL1Norm p := by
  have hex_c : ∃ c₀ : Fin r, α₀ c₀ ≠ 0 := by
    by_contra hno
    exact hα₀ (funext fun c => by_contra fun hc => hno ⟨c, hc⟩)
  rcases hex_c with ⟨c₀, hc₀⟩
  have hinj : Function.Injective (fun k : ℕ => k • α₀) := by
    intro k₁ k₂ hk
    have hkc := congrFun hk c₀
    simp only [Pi.smul_apply, nsmul_eq_mul] at hkc
    have hk_int : (k₁ : ℤ) = (k₂ : ℤ) := mul_right_cancel₀ hc₀ hkc
    exact Int.ofNat.inj hk_int
  have hsubst_eq : substWeight α₀ p =
      ∑ k ∈ p.support, AddMonoidAlgebra.single (k • α₀) (p.coeff k) := by
    unfold substWeight
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [single_pow_eq]
    have halg : (algebraMap ℤ (AddMonoidAlgebra ℤ (Fin r → ℤ))) (p.coeff k) =
        AddMonoidAlgebra.single (0 : Fin r → ℤ) (p.coeff k) := rfl
    rw [halg, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  have hcoeff_eq : (substWeight α₀ p).coeff =
      ∑ k ∈ p.support, Finsupp.single (k • α₀) (p.coeff k) := by
    rw [hsubst_eq]
    let coeffAddHom : AddMonoidAlgebra ℤ (Fin r → ℤ) →+ ((Fin r → ℤ) →₀ ℤ) :=
      { toFun := AddMonoidAlgebra.coeff, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hmap := map_sum coeffAddHom (fun k => AddMonoidAlgebra.single (k • α₀) (p.coeff k)) p.support
    exact hmap.trans (Finset.sum_congr rfl fun k _ => AddMonoidAlgebra.coeff_single _ _)
  have hcoeff_apply : ∀ k : ℕ, (substWeight α₀ p).coeff (k • α₀) = p.coeff k := by
    intro k
    rw [hcoeff_eq, Finsupp.finsetSum_apply]
    by_cases hk : k ∈ p.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        rw [Finsupp.single_eq_of_ne (fun h => hk' (hinj h).symm)]
      · intro hnot; exact absurd hk hnot
    · have hp0 : p.coeff k = 0 := by_contra fun hne => hk (Polynomial.mem_support_iff.mpr hne)
      rw [hp0]
      apply Finset.sum_eq_zero
      intro k' hk'
      have hne : k' ≠ k := fun h => hk (h ▸ hk')
      rw [Finsupp.single_eq_of_ne (fun h => hne (hinj h).symm)]
  have hsupp_eq : (substWeight α₀ p).coeff.support = p.support.image (fun k : ℕ => k • α₀) := by
    ext β
    rw [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hβ
      rw [hcoeff_eq, Finsupp.finsetSum_apply] at hβ
      by_contra hno
      apply hβ
      apply Finset.sum_eq_zero
      intro k hk
      have hne : k • α₀ ≠ β := fun h => hno ⟨k, hk, h⟩
      exact Finsupp.single_eq_of_ne hne.symm
    · rintro ⟨k, hk, rfl⟩
      rw [hcoeff_apply]
      exact Polynomial.mem_support_iff.mp hk
  unfold laurentL1Norm polyL1Norm
  rw [hsupp_eq, Finset.sum_image fun k₁ _ k₂ _ h => hinj h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcoeff_apply]

/-- **Structural Classification of All Integral Lie Multigradings**:
For `2 ≤ s` and `2 * s + 3 ≤ m`, every internal `ℤ^r`-multigrading `G` of `HalperinLie s m`
is concentrated on `{α₀, 2 • α₀, 3 • α₀}` for a single integer weight vector `α₀ : Fin r → ℤ`;
moreover, whenever `α₀ ≠ 0`, these three weights are pairwise distinct and have exact dimensions
`(dimV s m, dimW s m, dimU s m)`. -/
theorem lieMultigrading_structure {s m r : ℕ} (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m)
    (G : (Fin r → ℤ) → Submodule ℚ (HalperinLie s m)) (hG : IsLieMultigrading G) :
    ∃ α₀ : Fin r → ℤ,
      (∀ α : Fin r → ℤ, α ≠ α₀ → G α ≤ (HalperinLie.idealF1 s m : Submodule ℚ (HalperinLie s m))) ∧
      (∀ α : Fin r → ℤ, α ≠ α₀ → α ≠ 2 • α₀ →
        G α ≤ (HalperinLie.idealF2 s m : Submodule ℚ (HalperinLie s m))) ∧
      (∀ α : Fin r → ℤ, α ≠ α₀ → α ≠ 2 • α₀ → α ≠ 3 • α₀ → G α = ⊥) ∧
      (α₀ ≠ 0 →
        α₀ ≠ 2 • α₀ ∧ α₀ ≠ 3 • α₀ ∧ (2 • α₀ : Fin r → ℤ) ≠ 3 • α₀ ∧
        Module.finrank ℚ (G α₀) = dimV s m ∧
        Module.finrank ℚ (G (2 • α₀)) = dimW s m ∧
        Module.finrank ℚ (G (3 • α₀)) = dimU s m) := by
  classical
  -- Step 1: Extract the common scalar `lam c : ℚ` for each coordinate derivation `D_c`
  have hrig : ∀ c : Fin r, ∃ lam : ℚ,
      (∀ x : HalperinLie s m, weightLieDerivation G hG c x - lam • x ∈ HalperinLie.idealF1 s m) ∧
      (∀ x ∈ HalperinLie.idealF1 s m,
        weightLieDerivation G hG c x - (2 * lam) • x ∈ HalperinLie.idealF2 s m) ∧
      (∀ x ∈ HalperinLie.idealF2 s m,
        weightLieDerivation G hG c x = (3 * lam) • x) :=
    fun c => HalperinLie.lieDerivation_rigidity hs hm (weightLieDerivation G hG c)
  choose lam hlam_V hlam_F1 hlam_F2 using hrig
  -- Step 2: Find a homogeneous element `y₀ ∈ G α₀` with `y₀.v ≠ 0`, identifying `lam c = α₀ c`
  let e : (⨁ α : Fin r → ℤ, ↥(G α)) ≃ₗ[ℚ] HalperinLie s m :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap G)
      (show Function.Bijective (DirectSum.coeLinearMap G) from hG.1)
  have he_of : ∀ (α : Fin r → ℤ) (y : ↥(G α)),
      e (DirectSum.of (fun β => ↥(G β)) α y) = (y : HalperinLie s m) :=
    DirectSum.coeLinearMap_of G
  let k₀ : Fin (dimV s m) := ⟨0, by unfold dimV; omega⟩
  let x₀ : HalperinLie s m := HalperinLie.inlV s m (Pi.single (M := fun _ => ℚ) k₀ 1)
  have hx₀_v : x₀.v ≠ 0 := by
    intro h0
    have h10 : (1 : ℚ) = 0 := by simpa [x₀, HalperinLie.inlV] using congrFun h0 k₀
    norm_num at h10
  have hex_α₀ : ∃ α₀ : Fin r → ℤ, ∃ y₀ ∈ G α₀, y₀.v ≠ 0 := by
    by_contra hno
    apply hx₀_v
    let d₀ := e.symm x₀
    have hd₀_sum : x₀ = ∑ α ∈ DFinsupp.support d₀, ((d₀ α : ↥(G α)) : HalperinLie s m) := by
      have hd_eq : d₀ = ∑ α ∈ DFinsupp.support d₀,
          DirectSum.of (fun β => ↥(G β)) α (d₀ α) := by
        apply DFinsupp.ext
        intro α
        rw [directSum_finset_sum_apply]
        by_cases hα : α ∈ DFinsupp.support d₀
        · rw [Finset.sum_eq_single α]
          · simp
          · intro β _ hβ
            exact DirectSum.of_eq_of_ne _ _ _ hβ.symm
          · intro hnot; exact absurd hα hnot
        · have h0 : d₀ α = 0 := by_contra fun hnz =>
            hα ((DFinsupp.mem_support_toFun d₀ α).mpr hnz)
          rw [h0]
          apply (Finset.sum_eq_zero fun β hβ => ?_).symm
          have hne : α ≠ β := fun h => hα (h ▸ hβ)
          exact DirectSum.of_eq_of_ne _ _ _ hne
      calc x₀ = e d₀ := (e.apply_symm_apply x₀).symm
        _ = e (∑ α ∈ DFinsupp.support d₀, DirectSum.of (fun β => ↥(G β)) α (d₀ α)) := by
            rw [← hd_eq]
        _ = ∑ α ∈ DFinsupp.support d₀, ((d₀ α : ↥(G α)) : HalperinLie s m) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun α _ => he_of α (d₀ α)
    rw [hd₀_sum, HalperinLie.sum_v]
    apply Finset.sum_eq_zero
    intro α _
    exact by_contra fun hv => hno ⟨α, (d₀ α : HalperinLie s m), (d₀ α).2, hv⟩
  rcases hex_α₀ with ⟨α₀, y₀, hy₀, hy₀_v⟩
  have hlam_eq : ∀ c : Fin r, lam c = (α₀ c : ℚ) := by
    intro c
    rcases (by
      by_contra hall
      exact hy₀_v (funext fun k => by_contra fun hk => hall ⟨k, hk⟩) :
      ∃ k : Fin (dimV s m), y₀.v k ≠ 0) with ⟨k, hk⟩
    have hV : (weightLieDerivation G hG c y₀ - lam c • y₀).v = 0 := hlam_V c y₀
    rw [weightLieDerivation_apply_mem G hG c hy₀] at hV
    have hVk := congrFun hV k
    simp only [HalperinLie.sub_v, HalperinLie.smul_v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hVk
    have hdiff : ((α₀ c : ℚ) - lam c) * y₀.v k = 0 := by linarith
    have heq0 := (mul_eq_zero.mp hdiff).resolve_right hk
    linarith
  -- Step 3: Weight concentration along `F₁` and `F₂`
  have hF1 : ∀ α : Fin r → ℤ, α ≠ α₀ →
      G α ≤ (HalperinLie.idealF1 s m : Submodule ℚ (HalperinLie s m)) := by
    intro α hne x hx
    change x.v = 0
    by_contra hxv
    rcases (by
      by_contra hall
      exact hxv (funext fun k => by_contra fun hk => hall ⟨k, hk⟩) :
      ∃ k : Fin (dimV s m), x.v k ≠ 0) with ⟨k, hk⟩
    apply hne
    ext c
    have hV : (weightLieDerivation G hG c x - lam c • x).v = 0 := hlam_V c x
    rw [weightLieDerivation_apply_mem G hG c hx, hlam_eq c] at hV
    have hVk := congrFun hV k
    simp only [HalperinLie.sub_v, HalperinLie.smul_v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hVk
    have hdiff : ((α c : ℚ) - (α₀ c : ℚ)) * x.v k = 0 := by linarith
    have heqQ : (α c : ℚ) = (α₀ c : ℚ) := by
      linarith [(mul_eq_zero.mp hdiff).resolve_right hk]
    exact Int.cast_injective heqQ
  have hF2 : ∀ α : Fin r → ℤ, α ≠ α₀ → α ≠ 2 • α₀ →
      G α ≤ (HalperinLie.idealF2 s m : Submodule ℚ (HalperinLie s m)) := by
    intro α hne1 hne2 x hx
    have hxv : x.v = 0 := hF1 α hne1 hx
    refine ⟨hxv, ?_⟩
    by_contra hxw
    rcases (by
      by_contra hall
      exact hxw (funext fun p => by_contra fun hp => hall ⟨p, hp⟩) :
      ∃ p : PairIdx (dimV s m), x.w p ≠ 0) with ⟨p, hp⟩
    apply hne2
    ext c
    have hW := (hlam_F1 c x hxv).2
    rw [weightLieDerivation_apply_mem G hG c hx, hlam_eq c] at hW
    have hWp := congrFun hW p
    simp only [HalperinLie.sub_w, HalperinLie.smul_w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at hWp ⊢
    have hdiff : ((α c : ℚ) - 2 * (α₀ c : ℚ)) * x.w p = 0 := by linarith
    have heqQ : (α c : ℚ) = ((2 * α₀ c : ℤ) : ℚ) := by
      push_cast; linarith [(mul_eq_zero.mp hdiff).resolve_right hp]
    exact Int.cast_injective heqQ
  have hBot : ∀ α : Fin r → ℤ, α ≠ α₀ → α ≠ 2 • α₀ → α ≠ 3 • α₀ → G α = ⊥ := by
    intro α hne1 hne2 hne3
    rw [eq_bot_iff]
    intro x hx
    have hxvw : x.v = 0 ∧ x.w = 0 := hF2 α hne1 hne2 hx
    change x = 0
    by_contra hx0
    have hxu : x.u ≠ 0 := by
      intro hu0
      apply hx0
      ext <;> simp [hxvw.1, hxvw.2, hu0]
    rcases (by
      by_contra hall
      exact hxu (funext fun u => by_contra fun hu => hall ⟨u, hu⟩) :
      ∃ u : IdxU s m, x.u u ≠ 0) with ⟨u, hu⟩
    apply hne3
    ext c
    have hU := congrArg HalperinLie.u (hlam_F2 c x hxvw)
    rw [weightLieDerivation_apply_mem G hG c hx, hlam_eq c] at hU
    have hUu := congrFun hU u
    simp only [HalperinLie.smul_u, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat] at hUu ⊢
    have hdiff : ((α c : ℚ) - 3 * (α₀ c : ℚ)) * x.u u = 0 := by linarith
    have heqQ : (α c : ℚ) = ((3 * α₀ c : ℤ) : ℚ) := by
      push_cast; linarith [(mul_eq_zero.mp hdiff).resolve_right hu]
    exact Int.cast_injective heqQ
  -- Step 4: Exact dimensions when `α₀ ≠ 0`
  refine ⟨α₀, hF1, hF2, hBot, fun hα₀ => ?_⟩
  rcases (by
    by_contra hall
    exact hα₀ (funext fun c => by_contra fun hc => hall ⟨c, hc⟩) :
    ∃ c₀ : Fin r, α₀ c₀ ≠ 0) with ⟨c₀, hc₀⟩
  have h12 : α₀ ≠ 2 • α₀ := by
    intro h; have hc := congrFun h c₀; simp at hc; omega
  have h13 : α₀ ≠ 3 • α₀ := by
    intro h; have hc := congrFun h c₀; simp at hc; omega
  have h23 : (2 • α₀ : Fin r → ℤ) ≠ 3 • α₀ := by
    intro h; have hc := congrFun h c₀; simp at hc; omega
  -- Note: for ANY `x ∈ G α` with `x ≠ 0`, `x.v = 0 → α ≠ α₀`? Even simpler: check projections!
  -- Wait: if `x ∈ G α₀` has `x.v = 0`, does `x = 0`? Let's verify using `D_{c₀}`!
  -- On `x ∈ G α₀`: `D_{c₀} x = (α₀ c₀) • x`.
  -- If `x.v = 0`, `hlam_F1` says `(D_{c₀} x).w = (2 * α₀ c₀) • x.w`, so `(α₀ c₀) • x.w = (2 * α₀ c₀) • x.w`,
  -- hence `x.w = 0` (since `α₀ c₀ ≠ 0`)!
  -- Then `x ∈ idealF2`, so `hlam_F2` says `D_{c₀} x = (3 * α₀ c₀) • x`, so `(α₀ c₀) • x = (3 * α₀ c₀) • x`,
  -- hence `x = 0`!
  have hinj1 : Function.Injective
      ({ toFun := fun x : ↥(G α₀) => x.1.v, map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : ↥(G α₀) →ₗ[ℚ] (Fin (dimV s m) → ℚ)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ (hxv : x.v = 0)
    have hc₀_Q : ((α₀ c₀ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc₀
    have hxw : x.w = 0 := by
      have hW := (hlam_F1 c₀ x hxv).2
      rw [weightLieDerivation_apply_mem G hG c₀ hx, hlam_eq c₀] at hW
      ext p
      have hp := congrFun hW p
      simp only [HalperinLie.sub_w, HalperinLie.smul_w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hp
      have hmul : (-(α₀ c₀ : ℚ)) * x.w p = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hc₀_Q)
    have hxu : x.u = 0 := by
      have hU := congrArg HalperinLie.u (hlam_F2 c₀ x ⟨hxv, hxw⟩)
      rw [weightLieDerivation_apply_mem G hG c₀ hx, hlam_eq c₀] at hU
      ext u
      have hu := congrFun hU u
      simp only [HalperinLie.smul_u, Pi.smul_apply, smul_eq_mul] at hu
      have hmul : (-2 * (α₀ c₀ : ℚ)) * x.u u = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hc₀_Q)
    apply Subtype.ext
    ext <;> simp [hxv, hxw, hxu]
  have hinj2 : Function.Injective
      ({ toFun := fun x : ↥(G (2 • α₀)) => x.1.w, map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : ↥(G (2 • α₀)) →ₗ[ℚ] (PairIdx (dimV s m) → ℚ)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ (hxw : x.w = 0)
    have hxv : x.v = 0 := hF1 (2 • α₀) h12.symm hx
    have hc₀_Q : ((α₀ c₀ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc₀
    have hxu : x.u = 0 := by
      have hU := congrArg HalperinLie.u (hlam_F2 c₀ x ⟨hxv, hxw⟩)
      rw [weightLieDerivation_apply_mem G hG c₀ hx, hlam_eq c₀] at hU
      ext u
      have hu := congrFun hU u
      simp only [HalperinLie.smul_u, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat] at hu
      have hmul : (-(α₀ c₀ : ℚ)) * x.u u = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hc₀_Q)
    apply Subtype.ext
    ext <;> simp [hxv, hxw, hxu]
  have hinj3 : Function.Injective
      ({ toFun := fun x : ↥(G (3 • α₀)) => x.1.u, map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : ↥(G (3 • α₀)) →ₗ[ℚ] (IdxU s m → ℚ)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ (hxu : x.u = 0)
    have hxvw : x.v = 0 ∧ x.w = 0 := hF2 (3 • α₀) h13.symm h23.symm hx
    apply Subtype.ext
    ext <;> simp [hxvw.1, hxvw.2, hxu]
  have hle1 : Module.finrank ℚ (G α₀) ≤ dimV s m := by
    have h := LinearMap.finrank_le_finrank_of_injective hinj1
    rwa [Module.finrank_pi, Fintype.card_fin] at h
  have hle2 : Module.finrank ℚ (G (2 • α₀)) ≤ dimW s m := by
    have h := LinearMap.finrank_le_finrank_of_injective hinj2
    rwa [Module.finrank_pi, card_pairIdx] at h
  have hle3 : Module.finrank ℚ (G (3 • α₀)) ≤ dimU s m := by
    have h := LinearMap.finrank_le_finrank_of_injective hinj3
    rwa [Module.finrank_pi, card_idxU] at h
  -- Linear equivalence `G α₀ × G (2 • α₀) × G (3 • α₀) ≃ₗ[ℚ] HalperinLie s m`
  let sumMap : (↥(G α₀) × ↥(G (2 • α₀)) × ↥(G (3 • α₀))) →ₗ[ℚ] HalperinLie s m :=
    { toFun := fun p => p.1.1 + p.2.1.1 + p.2.2.1
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun r p => by simp [smul_add] }
  have hsum_bij : Function.Bijective sumMap := by
    constructor
    · intro p q hpq
      have h0 : (p.1.1 - q.1.1) + (p.2.1.1 - q.2.1.1) + (p.2.2.1 - q.2.2.1) = 0 := by
        dsimp [sumMap] at hpq
        calc (p.1.1 - q.1.1) + (p.2.1.1 - q.2.1.1) + (p.2.2.1 - q.2.2.1)
            = (p.1.1 + p.2.1.1 + p.2.2.1) - (q.1.1 + q.2.1.1 + q.2.2.1) := by abel
          _ = 0 := sub_eq_zero.mpr hpq
      let d : ⨁ α : Fin r → ℤ, ↥(G α) :=
        DirectSum.of (fun α => ↥(G α)) α₀ (p.1 - q.1) +
        DirectSum.of (fun α => ↥(G α)) (2 • α₀) (p.2.1 - q.2.1) +
        DirectSum.of (fun α => ↥(G α)) (3 • α₀) (p.2.2 - q.2.2)
      have hed : e d = 0 := by
        dsimp only [d]
        rw [map_add, map_add, he_of, he_of, he_of]
        exact h0
      have hd0 : d = 0 := e.injective (hed.trans e.map_zero.symm)
      have hat1 : d α₀ = 0 := by rw [hd0]; rfl
      have hat2 : d (2 • α₀) = 0 := by rw [hd0]; rfl
      have hat3 : d (3 • α₀) = 0 := by rw [hd0]; rfl
      have hp1 : p.1 = q.1 := by
        dsimp [d] at hat1
        simp only [DirectSum.of_eq_same,
          DirectSum.of_eq_of_ne _ _ _ h12, DirectSum.of_eq_of_ne _ _ _ h13, add_zero] at hat1
        exact sub_eq_zero.mp hat1
      have hp2 : p.2.1 = q.2.1 := by
        dsimp [d] at hat2
        simp only [DirectSum.of_eq_same,
          DirectSum.of_eq_of_ne _ _ _ h12.symm, DirectSum.of_eq_of_ne _ _ _ h23, zero_add,
          add_zero] at hat2
        exact sub_eq_zero.mp hat2
      have hp3 : p.2.2 = q.2.2 := by
        dsimp [d] at hat3
        simp only [DirectSum.of_eq_same,
          DirectSum.of_eq_of_ne _ _ _ h13.symm, DirectSum.of_eq_of_ne _ _ _ h23.symm,
          zero_add] at hat3
        exact sub_eq_zero.mp hat3
      exact Prod.ext hp1 (Prod.ext hp2 hp3)
    · intro x
      let d := e.symm x
      refine ⟨(d α₀, d (2 • α₀), d (3 • α₀)), ?_⟩
      have hd_eq : d =
          DirectSum.of (fun α => ↥(G α)) α₀ (d α₀) +
          DirectSum.of (fun α => ↥(G α)) (2 • α₀) (d (2 • α₀)) +
          DirectSum.of (fun α => ↥(G α)) (3 • α₀) (d (3 • α₀)) := by
        apply DFinsupp.ext
        intro α
        simp only [DirectSum.add_apply]
        by_cases h1 : α = α₀
        · subst h1
          simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ h12,
            DirectSum.of_eq_of_ne _ _ _ h13]
        · by_cases h2 : α = 2 • α₀
          · subst h2
            simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ h12.symm,
              DirectSum.of_eq_of_ne _ _ _ h23]
          · by_cases h3 : α = 3 • α₀
            · subst h3
              simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ h13.symm,
                DirectSum.of_eq_of_ne _ _ _ h23.symm]
            · have hbot := hBot α h1 h2 h3
              have hdα0 : (d α : HalperinLie s m) = 0 :=
                (Submodule.mem_bot ℚ).mp (hbot ▸ (d α).2)
              have hsub0 : d α = 0 := Subtype.ext hdα0
              have h1' : α ≠ α₀ := h1
              have h2' : α ≠ 2 • α₀ := h2
              have h3' : α ≠ 3 • α₀ := h3
              simp [hsub0, DirectSum.of_eq_of_ne _ _ _ h1',
                DirectSum.of_eq_of_ne _ _ _ h2', DirectSum.of_eq_of_ne _ _ _ h3']
      calc sumMap (d α₀, d (2 • α₀), d (3 • α₀))
          = e (DirectSum.of (fun α => ↥(G α)) α₀ (d α₀) +
               DirectSum.of (fun α => ↥(G α)) (2 • α₀) (d (2 • α₀)) +
               DirectSum.of (fun α => ↥(G α)) (3 • α₀) (d (3 • α₀))) := by
              rw [map_add, map_add, he_of, he_of, he_of]
              rfl
        _ = e d := by rw [← hd_eq]
        _ = x := e.apply_symm_apply x
  have hsum_finrank :
      Module.finrank ℚ (G α₀) + Module.finrank ℚ (G (2 • α₀)) + Module.finrank ℚ (G (3 • α₀)) =
        dimV s m + dimW s m + dimU s m := by
    have heq := LinearEquiv.finrank_eq (LinearEquiv.ofBijective sumMap hsum_bij)
    rw [Module.finrank_prod, Module.finrank_prod, HalperinLie.finrank_eq, ← add_assoc] at heq
    exact heq
  exact ⟨h12, h13, h23, by omega, by omega, by omega⟩

/-- **Euler-Polynomial Reduction for All Integral Multigradings of `HalperinLie s m`**:
For `2 ≤ s`, `2 * s + 3 ≤ m`, `r : ℕ`, and *every* internal `ℤ^r`-multigrading `G` of
`HalperinLie s m` (signed Laurent weights allowed), `‖eulerPoly G‖₁` equals either `0`
(when `G` is concentrated at weight `0`) or `‖univariateEulerPoly s m‖₁`; in particular,
`‖eulerPoly G‖₁ ≤ ‖univariateEulerPoly s m‖₁` unconditionally, with equality whenever `G 0 = ⊥`
(e.g. for every positive multigrading). -/
theorem eulerPoly_norm_of_lieMultigrading {s m r : ℕ} (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m)
    (G : (Fin r → ℤ) → Submodule ℚ (HalperinLie s m)) (hG : IsLieMultigrading G) :
    (laurentL1Norm (eulerPoly G hG.1) = 0 ∨
      laurentL1Norm (eulerPoly G hG.1) = polyL1Norm (univariateEulerPoly s m)) ∧
    (G 0 = ⊥ → laurentL1Norm (eulerPoly G hG.1) = polyL1Norm (univariateEulerPoly s m)) ∧
    laurentL1Norm (eulerPoly G hG.1) ≤ polyL1Norm (univariateEulerPoly s m) := by
  classical
  rcases lieMultigrading_structure hs hm G hG with ⟨α₀, _, _, hBot, hDims⟩
  by_cases hα₀ : α₀ = 0
  · subst hα₀
    have hall_bot : ∀ α : Fin r → ℤ, α ≠ 0 → G α = ⊥ := by
      intro α hα
      exact hBot α hα (by simpa using hα) (by simpa using hα)
    have hG0_top : G 0 = ⊤ := by
      rw [eq_top_iff]
      intro x _
      let e : (⨁ α : Fin r → ℤ, ↥(G α)) ≃ₗ[ℚ] HalperinLie s m :=
        LinearEquiv.ofBijective (DirectSum.coeLinearMap G)
          (show Function.Bijective (DirectSum.coeLinearMap G) from hG.1)
      let d := e.symm x
      have hd_eq : d = DirectSum.of (fun α => ↥(G α)) 0 (d 0) := by
        apply DFinsupp.ext
        intro α
        by_cases h0 : α = 0
        · subst h0; simp
        · have hdα0 : (d α : HalperinLie s m) = 0 :=
            (Submodule.mem_bot ℚ).mp (hall_bot α h0 ▸ (d α).2)
          have hsub0 : d α = 0 := Subtype.ext hdα0
          have h0' : α ≠ 0 := h0
          rw [hsub0, DirectSum.of_eq_of_ne _ _ _ h0']
      have hx_eq : x = ((d 0 : ↥(G 0)) : HalperinLie s m) := by
        calc x = e d := (e.apply_symm_apply x).symm
          _ = e (DirectSum.of (fun α => ↥(G α)) 0 (d 0)) := by rw [← hd_eq]
          _ = ((d 0 : ↥(G 0)) : HalperinLie s m) := DirectSum.coeLinearMap_of G 0 (d 0)
      rw [hx_eq]
      exact (d 0).2
    have hG0_finrank_pos : 0 < Module.finrank ℚ (G 0) := by
      rw [hG0_top, finrank_top, HalperinLie.finrank_eq]
      unfold dimV; omega
    have hG0_ne_bot : G 0 ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot] at hG0_finrank_pos
      omega
    have h0_mem : (0 : Fin r → ℤ) ∈ gradingSupport G hG.1 :=
      (mem_gradingSupport_iff G hG.1 0).mpr hG0_ne_bot
    have heuler_zero : eulerPoly G hG.1 = 0 := by
      unfold eulerPoly
      refine Finset.prod_eq_zero h0_mem ?_
      have h1 : (1 : AddMonoidAlgebra ℤ (Fin r → ℤ)) - AddMonoidAlgebra.single 0 1 = 0 := by
        rw [← AddMonoidAlgebra.one_def, sub_self]
      rw [h1, zero_pow (Nat.ne_of_gt hG0_finrank_pos)]
    have hnorm0 : laurentL1Norm (eulerPoly G hG.1) = 0 := by
      rw [heuler_zero, laurentL1Norm_zero]
    exact ⟨Or.inl hnorm0, fun hbot => absurd hbot hG0_ne_bot, by omega⟩
  · rcases hDims hα₀ with ⟨h12, h13, h23, hdim1, hdim2, hdim3⟩
    have hdimV_pos : 0 < dimV s m := by unfold dimV; omega
    have hdimW_pos : 0 < dimW s m := Nat.choose_pos (by unfold dimV; omega)
    have hdimU_pos : 0 < dimU s m := by unfold dimU; omega
    have hne1 : G α₀ ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at hdim1; omega
    have hne2 : G (2 • α₀) ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at hdim2; omega
    have hne3 : G (3 • α₀) ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at hdim3; omega
    have hsupp_eq : gradingSupport G hG.1 = {α₀, 2 • α₀, 3 • α₀} := by
      ext α
      rw [mem_gradingSupport_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hne
        by_contra hnot
        have hnot1 : α ≠ α₀ := fun h => hnot (Or.inl h)
        have hnot2 : α ≠ 2 • α₀ := fun h => hnot (Or.inr (Or.inl h))
        have hnot3 : α ≠ 3 • α₀ := fun h => hnot (Or.inr (Or.inr h))
        exact hne (hBot α hnot1 hnot2 hnot3)
      · rintro (rfl | rfl | rfl)
        · exact hne1
        · exact hne2
        · exact hne3
    have heuler_eq : eulerPoly G hG.1 = substWeight α₀ (univariateEulerPoly s m) := by
      unfold eulerPoly
      rw [hsupp_eq]
      have hnot1 : α₀ ∉ ({2 • α₀, 3 • α₀} : Finset (Fin r → ℤ)) := by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h12, h13⟩
      have hnot2 : (2 • α₀ : Fin r → ℤ) ∉ ({3 • α₀} : Finset (Fin r → ℤ)) := by
        rw [Finset.mem_singleton]
        exact h23
      rw [Finset.prod_insert hnot1, Finset.prod_insert hnot2, Finset.prod_singleton,
        hdim1, hdim2, hdim3]
      unfold univariateEulerPoly
      simp only [map_mul, map_pow, map_sub, map_one]
      have hX1 : substWeight α₀ Polynomial.X = AddMonoidAlgebra.single (1 • α₀) 1 := by
        simp [substWeight]
      have hX : substWeight α₀ Polynomial.X = AddMonoidAlgebra.single α₀ 1 := by
        simpa using hX1
      rw [hX, single_pow_eq α₀ 2, single_pow_eq α₀ 3, mul_assoc]
    have hnorm_eq : laurentL1Norm (eulerPoly G hG.1) = polyL1Norm (univariateEulerPoly s m) := by
      rw [heuler_eq, laurentL1Norm_substWeight hα₀]
    exact ⟨Or.inr hnorm_eq, fun _ => hnorm_eq, le_of_eq hnorm_eq⟩

end TruthMines.HalperinToralRank
