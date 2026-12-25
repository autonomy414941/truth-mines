module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.IdealOperations
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Lie-Algebraic Definitions for Halperin's Toral Rank Multigrading Obstruction

Defines the 3-step nilpotent rational Lie algebra `HalperinLie s m`, its natural positive grading
`naturalGrading s m`, internal `ℤ^r`-multigradings `IsLieMultigrading`, and the multivariable
Laurent Euler polynomial `eulerPoly` with `ℓ₁`-norm `laurentL1Norm`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators DirectSum

namespace TruthMines.Results.HalperinToralRank

/-- Strictly increasing index pairs `(p, q)` in `Fin N` (`p < q`), indexing a basis of `Λ² (ℚ^N)`. -/
abbrev PairIdx (N : ℕ) : Type :=
  { p : Fin N × Fin N // p.1 < p.2 }

/-- Partition of `Fin N × Fin N` into strictly upper, strictly lower, and diagonal entries. -/
theorem sum_fin_prod_split {N : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin N → Fin N → M) :
    (∑ i : Fin N, ∑ j : Fin N, g i j) =
      (∑ p : PairIdx N, (g p.1.1 p.1.2 + g p.1.2 p.1.1)) + ∑ i : Fin N, g i i := by
  rw [← Finset.sum_product']
  let S_lt := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
  let S_gt := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)
  let S_eq := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 = p.2)
  have huniv : (Finset.univ : Finset (Fin N × Fin N)) = (S_lt ∪ S_gt) ∪ S_eq := by
    ext ⟨i, j⟩
    simp only [S_lt, S_gt, S_eq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hdisj1 : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
  have hdisj2 : Disjoint (S_lt ∪ S_gt) S_eq := by
    rw [Finset.disjoint_union_left, Finset.disjoint_filter, Finset.disjoint_filter]
    exact ⟨fun p _ h1 h2 => ne_of_lt h1 h2, fun p _ h1 h2 => ne_of_gt h1 h2⟩
  rw [Finset.univ_product_univ, huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hgt : (∑ p ∈ S_gt, g p.1 p.2) = ∑ p ∈ S_lt, g p.2 p.1 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
      simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro _ _; rfl
  have heq : (∑ p ∈ S_eq, g p.1 p.2) = ∑ i : Fin N, g i i := by
    refine (Finset.sum_bij (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => (i, i))
      ?_ ?_ ?_ ?_).symm
    · intro i _; simp [S_eq]
    · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
    · intro p hp
      have hp' : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp'⟩
    · intro _ _; rfl
  rw [hgt, heq, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_subtype S_lt (fun _ => by simp [S_lt, Finset.mem_filter])
    (fun p : Fin N × Fin N => g p.1 p.2 + g p.2 p.1)

theorem card_pairIdx (N : ℕ) : Fintype.card (PairIdx N) = Nat.choose N 2 := by
  have hsum := sum_fin_prod_split (N := N) (fun _ _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  have hchoose : 2 * Nat.choose N 2 + N = N * N := by
    rw [Nat.choose_two_right]
    rcases N with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hdiv : (k + k + 1) * (k + k) / 2 = (k + k + 1) * k := by
          have : (k + k + 1) * (k + k) = 2 * ((k + k + 1) * k) := by ring
          rw [this, Nat.mul_div_right _ (by omega)]
        rw [hdiv]; ring
      · have hdiv : (2 * k + 1 + 1) * (2 * k + 1) / 2 = (k + 1) * (2 * k + 1) := by
          have : (2 * k + 1 + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) := by ring
          rw [this, Nat.mul_div_right _ (by omega)]
        rw [hdiv]; ring
  omega

/-- Exterior wedge `x ∧ y ∈ Λ² (ℚ^N)` represented on `PairIdx N`. -/
def wedge2 {N : ℕ} (x y : Fin N → ℚ) : PairIdx N → ℚ :=
  fun p => x p.1.1 * y p.1.2 - x p.1.2 * y p.1.1

theorem wedge2_self {N : ℕ} (x : Fin N → ℚ) : wedge2 x x = 0 := by
  ext p; simp [wedge2]; ring

theorem wedge2_swap {N : ℕ} (x y : Fin N → ℚ) : wedge2 y x = -wedge2 x y := by
  ext p; simp [wedge2]; ring

theorem wedge2_add_left {N : ℕ} (x₁ x₂ y : Fin N → ℚ) :
    wedge2 (x₁ + x₂) y = wedge2 x₁ y + wedge2 x₂ y := by
  ext p; simp [wedge2]; ring

theorem wedge2_add_right {N : ℕ} (x y₁ y₂ : Fin N → ℚ) :
    wedge2 x (y₁ + y₂) = wedge2 x y₁ + wedge2 x y₂ := by
  ext p; simp [wedge2]; ring

theorem wedge2_smul_right {N : ℕ} (c : ℚ) (x y : Fin N → ℚ) :
    wedge2 x (c • y) = c • wedge2 x y := by
  ext p; simp [wedge2]; ring

/-- Dimension `n = 2 s + 2 m` of `L = A ⊕ B` (and of `V = L*`). -/
abbrev dimV (s m : ℕ) : ℕ := 2 * s + 2 * m

/-- Dimension `w = choose (2 s + 2 m) 2` of `W = Λ² V`. -/
abbrev dimW (s m : ℕ) : ℕ := Nat.choose (dimV s m) 2

/-- Coordinate index `(j, c)` inside `A = ⨁_{j < s} A_j ≅ ℚ^{2 s}`. -/
def idxA {s : ℕ} (j : Fin s) (c : Fin 2) : Fin (2 * s) :=
  ⟨2 * j.1 + c.1, by omega⟩

/-- Coordinate index `(i, c)` inside `B = ⨁_{i < m} B_i ≅ ℚ^{2 m}`. -/
def idxB {m : ℕ} (i : Fin m) (c : Fin 2) : Fin (2 * m) :=
  ⟨2 * i.1 + c.1, by omega⟩

/-- Inclusion of `A`-indices `Fin (2 * s)` into `Fin (dimV s m)`. -/
def inlA {s m : ℕ} (a : Fin (2 * s)) : Fin (dimV s m) :=
  ⟨a.1, by dsimp [dimV]; omega⟩

/-- Inclusion of `B`-indices `Fin (2 * m)` into `Fin (dimV s m)`. -/
def inrB {s m : ℕ} (b : Fin (2 * m)) : Fin (dimV s m) :=
  ⟨2 * s + b.1, by dsimp [dimV]; omega⟩

/-- Evaluation parameter `t_j = j + 1 ∈ ℚ` for `j : Fin s`. -/
def tParam {s : ℕ} (j : Fin s) : ℚ :=
  (j.1 : ℚ) + 1

/-- Twisted linear map `T_{j, i} : ℚ² →ₗ[ℚ] ℚ²`: equals `t_j^i I₂` everywhere except
`T_{1, m-2} = 2^{m-2} diag(1, 2)` and `T_{1, m-1} = 2^{m-1} [[1, 1], [0, 1]]`. -/
def twistLin (s m : ℕ) (j : Fin s) (i : Fin m) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x :=
    if j.1 = 1 ∧ i.1 = m - 2 then
      fun c => if c.1 = 0 then (2 : ℚ) ^ (m - 2) * x 0 else (2 : ℚ) ^ (m - 2) * (2 * x 1)
    else if j.1 = 1 ∧ i.1 = m - 1 then
      fun c => if c.1 = 0 then (2 : ℚ) ^ (m - 1) * (x 0 + x 1) else (2 : ℚ) ^ (m - 1) * x 1
    else
      fun c => (tParam j) ^ i.1 * x c
  map_add' x y := by
    ext c
    simp only [Pi.add_apply]
    split_ifs <;> (by_cases hc : c.1 = 0 <;> simp [hc] <;> ring)
  map_smul' r x := by
    ext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> (by_cases hc : c.1 = 0 <;> simp [hc] <;> ring)

/-- Standard basis vectors of `A ⊆ L`. -/
def basisA (s m : ℕ) (a : Fin (2 * s)) : Fin (dimV s m) → ℚ :=
  Pi.single (M := fun _ => ℚ) (inlA a) 1

/-- Basis vectors `e_i, f_i` (`c = 0, 1`) of coordinate plane `B_i ⊆ L`. -/
def vecB (s m : ℕ) (i : Fin m) (c : Fin 2) : Fin (dimV s m) → ℚ :=
  Pi.single (M := fun _ => ℚ) (inrB (idxB i c)) 1

/-- Basis vectors `u_{E_j, 0}, u_{E_j, 1}` of twisted graph plane `E_j ⊆ L`. -/
def vecE (s m : ℕ) (j : Fin s) (c : Fin 2) : Fin (dimV s m) → ℚ :=
  Pi.single (M := fun _ => ℚ) (inlA (idxA j c)) 1 +
    ∑ i : Fin m, ∑ d : Fin 2,
      (twistLin s m j i (Pi.single (M := fun _ => ℚ) c 1) d) •
        Pi.single (M := fun _ => ℚ) (inrB (idxB i d)) 1

/-- Plane wedges `ω_{B_i}` and `ω_{E_j}` in `Λ² L`. -/
def omegaB (s m : ℕ) (i : Fin m) : PairIdx (dimV s m) → ℚ :=
  wedge2 (vecB s m i 0) (vecB s m i 1)

def omegaE (s m : ℕ) (j : Fin s) : PairIdx (dimV s m) → ℚ :=
  wedge2 (vecE s m j 0) (vecE s m j 1)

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

theorem dotWedge_add_left {N : ℕ} (w₁ w₂ η : PairIdx N → ℚ) :
    dotWedge (w₁ + w₂) η = dotWedge w₁ η + dotWedge w₂ η := by
  simp only [dotWedge, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dotWedge_smul_left {N : ℕ} (c : ℚ) (w η : PairIdx N → ℚ) :
    dotWedge (c • w) η = c * dotWedge w η := by
  simp only [dotWedge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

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

instance (s m : ℕ) : Bracket (HalperinLie s m) (HalperinLie s m) where
  bracket x y :=
    { v := 0
      w := wedge2 x.v y.v
      u := bracketVW s m x.v y.w - bracketVW s m y.v x.w }

instance (s m : ℕ) : LieRing (HalperinLie s m) where
  add_lie x y z := by
    apply HalperinLie.ext
    · change (0 : Fin (dimV s m) → ℚ) = 0 + 0; simp
    · change wedge2 (x.v + y.v) z.v = wedge2 x.v z.v + wedge2 y.v z.v
      exact wedge2_add_left x.v y.v z.v
    · change bracketVW s m (x.v + y.v) z.w - bracketVW s m z.v (x.w + y.w) =
        (bracketVW s m x.v z.w - bracketVW s m z.v x.w) +
        (bracketVW s m y.v z.w - bracketVW s m z.v y.w)
      rw [bracketVW_add_left, bracketVW_add_right]; abel
  lie_add x y z := by
    apply HalperinLie.ext
    · change (0 : Fin (dimV s m) → ℚ) = 0 + 0; simp
    · change wedge2 x.v (y.v + z.v) = wedge2 x.v y.v + wedge2 x.v z.v
      exact wedge2_add_right x.v y.v z.v
    · change bracketVW s m x.v (y.w + z.w) - bracketVW s m (y.v + z.v) x.w =
        (bracketVW s m x.v y.w - bracketVW s m y.v x.w) +
        (bracketVW s m x.v z.w - bracketVW s m z.v x.w)
      rw [bracketVW_add_left, bracketVW_add_right]; abel
  lie_self x := by
    apply HalperinLie.ext
    · rfl
    · exact wedge2_self x.v
    · exact sub_self _
  leibniz_lie x y z := by
    apply HalperinLie.ext
    · change (0 : Fin (dimV s m) → ℚ) = 0 + 0; simp
    · change wedge2 x.v 0 = wedge2 0 z.v + wedge2 y.v 0
      ext p; simp [wedge2]
    · change bracketVW s m x.v (wedge2 y.v z.v) - bracketVW s m 0 x.w =
        (bracketVW s m 0 z.w - bracketVW s m z.v (wedge2 x.v y.v)) +
        (bracketVW s m y.v (wedge2 x.v z.v) - bracketVW s m 0 y.w)
      simp only [bracketVW_zero_left, sub_zero, zero_sub]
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
    · change (0 : Fin (dimV s m) → ℚ) = r • 0; simp
    · change wedge2 x.v (r • y.v) = r • wedge2 x.v y.v
      exact wedge2_smul_right r x.v y.v
    · change bracketVW s m x.v (r • y.w) - bracketVW s m (r • y.v) x.w =
        r • (bracketVW s m x.v y.w - bracketVW s m y.v x.w)
      rw [bracketVW_smul_left, bracketVW_smul_right, smul_sub]

/-- Summand inclusions `inlV`, `inlW`, `inlU` into `HalperinLie s m`. -/
def inlV (s m : ℕ) : (Fin (dimV s m) → ℚ) →ₗ[ℚ] HalperinLie s m where
  toFun v := ⟨v, 0, 0⟩
  map_add' _ _ := by apply HalperinLie.ext <;> [rfl; exact (add_zero 0).symm; exact (add_zero 0).symm]
  map_smul' _ _ := by apply HalperinLie.ext <;> [rfl; exact (smul_zero _).symm; exact (smul_zero _).symm]

def inlW (s m : ℕ) : (PairIdx (dimV s m) → ℚ) →ₗ[ℚ] HalperinLie s m where
  toFun w := ⟨0, w, 0⟩
  map_add' _ _ := by apply HalperinLie.ext <;> [exact (add_zero 0).symm; rfl; exact (add_zero 0).symm]
  map_smul' _ _ := by apply HalperinLie.ext <;> [exact (smul_zero _).symm; rfl; exact (smul_zero _).symm]

def inlU (s m : ℕ) : (IdxU s m → ℚ) →ₗ[ℚ] HalperinLie s m where
  toFun u := ⟨0, 0, u⟩
  map_add' _ _ := by apply HalperinLie.ext <;> [exact (add_zero 0).symm; exact (add_zero 0).symm; rfl]
  map_smul' _ _ := by apply HalperinLie.ext <;> [exact (smul_zero _).symm; exact (smul_zero _).symm; rfl]

end HalperinLie

/-- `ℓ₁` coefficient norm `‖p‖₁ = ∑_α |coeff_α(p)|` of a multivariable Laurent polynomial
`p ∈ ℤ[x_1^{±1}, …, x_r^{±1}] = AddMonoidAlgebra ℤ (Fin r → ℤ)`. -/
def laurentL1Norm {r : ℕ} (p : AddMonoidAlgebra ℤ (Fin r → ℤ)) : ℕ :=
  ∑ α ∈ p.coeff.support, (p.coeff α).natAbs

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


end TruthMines.Results.HalperinToralRank
