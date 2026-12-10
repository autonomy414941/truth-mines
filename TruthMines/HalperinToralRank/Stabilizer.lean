import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subspace `P ⊆ Λ² L` with Scalar Infinitesimal Stabilizer

For all `s ≥ 2` and `m ≥ 2 * s + 3`, `L = A ⊕ B` (`dim A = 2 s`, `dim B = 2 m`) carries `m`
coordinate 2-planes `B_i` and `s` twisted graph 2-planes `E_j` whose wedges span
`P = Λ² A + ∑ ℚ ω_{B_i} + ∑ ℚ ω_{E_j}` of exact dimension `choose (2 * s) 2 + m + s`, satisfying
`P ∩ (A ∧ L) = Λ² A` and `P ∩ (R ∧ L) = ℚ ω_R` for every plane `R ∈ {B_i, E_j}`, and forcing every
linear endomorphism `D : L →ₗ[ℚ] L` with `D^(2)(P) ⊆ P` to be a scalar multiple of `id`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.HalperinToralRank


/-! ## Part I: Exterior 2-Vector Calculus and Vandermonde Independence -/

/-- Strictly increasing index pairs `(p, q)` in `Fin N` (`p < q`), indexing a basis of `Λ² (ℚ^N)`. -/
abbrev PairIdx (N : ℕ) : Type :=
  { p : Fin N × Fin N // p.1 < p.2 }

/-- Smart constructor for `PairIdx N`. -/
def mkPair {N : ℕ} (a b : Fin N) (h : a < b) : PairIdx N :=
  ⟨(a, b), h⟩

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

@[simp]
theorem wedge2_apply {N : ℕ} (x y : Fin N → ℚ) (p : PairIdx N) :
    wedge2 x y p = x p.1.1 * y p.1.2 - x p.1.2 * y p.1.1 :=
  rfl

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

theorem wedge2_smul_left {N : ℕ} (c : ℚ) (x y : Fin N → ℚ) :
    wedge2 (c • x) y = c • wedge2 x y := by
  ext p; simp [wedge2]; ring

theorem wedge2_smul_right {N : ℕ} (c : ℚ) (x y : Fin N → ℚ) :
    wedge2 x (c • y) = c • wedge2 x y := by
  ext p; simp [wedge2]; ring

theorem wedge2_single_lt {N : ℕ} {a b : Fin N} (h : a < b) :
    wedge2 (Pi.single a (1 : ℚ)) (Pi.single b (1 : ℚ)) = Pi.single (mkPair a b h) 1 := by
  ext ⟨⟨i, j⟩, hij⟩
  simp only [wedge2, mkPair]
  by_cases h1 : i = a ∧ j = b
  · rcases h1 with ⟨rfl, rfl⟩
    have hne : i ≠ j := ne_of_lt h
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
  · have hpair_ne : (⟨(i, j), hij⟩ : PairIdx N) ≠ ⟨(a, b), h⟩ := by
      intro heq
      have hp : (i, j) = (a, b) := congrArg Subtype.val heq
      exact h1 ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    rw [Pi.single_eq_of_ne hpair_ne]
    by_cases hia : i = a
    · subst hia
      have hjb : j ≠ b := fun hjb => h1 ⟨rfl, hjb⟩
      have hja : j ≠ i := (ne_of_lt hij).symm
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hjb, Pi.single_eq_of_ne hja]
    · by_cases hja : j = a
      · subst hja
        have hib : i ≠ b := ne_of_lt (lt_trans hij h)
        simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib]
      · simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hja]

theorem eta_eq_sum_wedge2 {N : ℕ} (η : PairIdx N → ℚ) :
    η = ∑ p : PairIdx N, η p • wedge2 (Pi.single p.1.1 1) (Pi.single p.1.2 1) := by
  ext q
  rw [Finset.sum_apply]
  have h : ∀ p : PairIdx N,
      (η p • wedge2 (Pi.single p.1.1 (1 : ℚ)) (Pi.single p.1.2 (1 : ℚ))) q =
        if p = q then η q else 0 := by
    intro p
    rw [wedge2_single_lt p.2, Pi.smul_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq; simp [mkPair]
    · have hne : q ≠ mkPair p.1.1 p.1.2 p.2 := fun h' => hpq h'.symm
      simp [hpq, Pi.single_eq_of_ne hne]
  simp_rw [h]
  simp

/-- Universal basis expansion for any alternating `ℚ`-bilinear map on `Fin N → ℚ`. -/
theorem alternating_bilinear_eq_sum_pairIdx {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (B : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) →ₗ[ℚ] M) (halt : ∀ z, B z z = 0)
    (x y : Fin N → ℚ) :
    B x y = ∑ p : PairIdx N, (wedge2 x y p) • B (Pi.single p.1.1 1) (Pi.single p.1.2 1) := by
  have hskew : ∀ u v : Fin N → ℚ, B v u = -B u v := by
    intro u v
    have h0 : B (u + v) (u + v) = 0 := halt (u + v)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hx : x = ∑ i : Fin N, x i • Pi.single i (1 : ℚ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hy : y = ∑ j : Fin N, y j • Pi.single j (1 : ℚ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [← smul_comm (x _) (y _), ← mul_smul]
  rw [sum_fin_prod_split (fun i j => (x i * y j) • B (Pi.single i 1) (Pi.single j 1))]
  have hdiag : (∑ i : Fin N, (x i * y i) • B (Pi.single i 1) (Pi.single i 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _; rw [halt, smul_zero]
  rw [hdiag, add_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hskew (Pi.single p.1.1 1) (Pi.single p.1.2 1), smul_neg, ← sub_eq_add_neg, ← sub_smul]
  rfl

/-- Bilinear `wedge2` packaged as a curried `LinearMap`. -/
def wedge2Bilinear (N : ℕ) : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) →ₗ[ℚ] (PairIdx N → ℚ) where
  toFun x :=
    { toFun := fun y => wedge2 x y
      map_add' := fun y₁ y₂ => wedge2_add_right x y₁ y₂
      map_smul' := fun c y => wedge2_smul_right c x y }
  map_add' x₁ x₂ := by ext y p; simp [wedge2]; ring
  map_smul' c x := by ext y p; simp [wedge2]; ring

/-- Induced linear map `f^(2) : Λ² (ℚ^N₁) →ₗ[ℚ] Λ² (ℚ^N₂)` sending `x ∧ y` to `f x ∧ f y`. -/
def mapWedge2 {N₁ N₂ : ℕ} (f : (Fin N₁ → ℚ) →ₗ[ℚ] (Fin N₂ → ℚ)) :
    (PairIdx N₁ → ℚ) →ₗ[ℚ] (PairIdx N₂ → ℚ) where
  toFun η := ∑ p : PairIdx N₁, η p • wedge2 (f (Pi.single p.1.1 1)) (f (Pi.single p.1.2 1))
  map_add' η₁ η₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c η := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

theorem mapWedge2_wedge2 {N₁ N₂ : ℕ} (f : (Fin N₁ → ℚ) →ₗ[ℚ] (Fin N₂ → ℚ))
    (x y : Fin N₁ → ℚ) :
    mapWedge2 f (wedge2 x y) = wedge2 (f x) (f y) := by
  let B : (Fin N₁ → ℚ) →ₗ[ℚ] (Fin N₁ → ℚ) →ₗ[ℚ] (PairIdx N₂ → ℚ) :=
    ((wedge2Bilinear N₂).comp f).compl₂ f
  simpa [mapWedge2, B, wedge2Bilinear] using
    (alternating_bilinear_eq_sum_pairIdx B (fun z => wedge2_self (f z)) x y).symm

/-- Induced derivation action `D^(2)(x ∧ y) = D x ∧ y + x ∧ D y` on `Λ² (ℚ^N)`. -/
def wedgeDeriv {N : ℕ} (D : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ)) :
    (PairIdx N → ℚ) →ₗ[ℚ] (PairIdx N → ℚ) where
  toFun η := ∑ p : PairIdx N, η p •
    (wedge2 (D (Pi.single p.1.1 1)) (Pi.single p.1.2 1) +
     wedge2 (Pi.single p.1.1 1) (D (Pi.single p.1.2 1)))
  map_add' η₁ η₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c η := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

theorem wedgeDeriv_wedge2 {N : ℕ} (D : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ)) (x y : Fin N → ℚ) :
    wedgeDeriv D (wedge2 x y) = wedge2 (D x) y + wedge2 x (D y) := by
  let B : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) →ₗ[ℚ] (PairIdx N → ℚ) :=
    (wedge2Bilinear N).comp D + (wedge2Bilinear N).compl₂ D
  have halt : ∀ z : Fin N → ℚ, B z z = 0 := by
    intro z
    change wedge2 (D z) z + wedge2 z (D z) = 0
    rw [wedge2_swap z (D z)]
    exact neg_add_cancel (wedge2 z (D z))
  simpa [wedgeDeriv, B, wedge2Bilinear] using
    (alternating_bilinear_eq_sum_pairIdx B halt x y).symm

/-- Interior contraction `ι_φ : Λ² (ℚ^N) →ₗ[ℚ] (ℚ^N)` sending `x ∧ y` to `φ x • y - φ y • x`. -/
def contractWedge2 {N : ℕ} (φ : (Fin N → ℚ) →ₗ[ℚ] ℚ) :
    (PairIdx N → ℚ) →ₗ[ℚ] (Fin N → ℚ) where
  toFun η := ∑ p : PairIdx N, η p •
    (φ (Pi.single p.1.1 1) • (Pi.single p.1.2 1 : Fin N → ℚ) -
     φ (Pi.single p.1.2 1) • (Pi.single p.1.1 1 : Fin N → ℚ))
  map_add' η₁ η₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c η := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

theorem contractWedge2_wedge2 {N : ℕ} (φ : (Fin N → ℚ) →ₗ[ℚ] ℚ) (x y : Fin N → ℚ) :
    contractWedge2 φ (wedge2 x y) = φ x • y - φ y • x := by
  let B : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) :=
    { toFun := fun u =>
        { toFun := fun v => φ u • v - φ v • u
          map_add' := fun v₁ v₂ => by ext i; simp; ring
          map_smul' := fun c v => by ext i; simp; ring }
      map_add' := fun u₁ u₂ => by ext v i; simp; ring
      map_smul' := fun c u => by ext v i; simp; ring }
  simpa [contractWedge2, B] using
    (alternating_bilinear_eq_sum_pairIdx B (fun z => sub_self (φ z • z)) x y).symm

/-- Vandermonde column-independence over `ℚ` proved via Lagrange annihilator polynomials. -/
theorem vandermonde_eq_zero {s : ℕ} {t c : Fin s → ℚ} (ht : Function.Injective t)
    (hsum : ∀ r : Fin s, ∑ j : Fin s, c j * (t j) ^ r.1 = 0) :
    ∀ j : Fin s, c j = 0 := by
  intro j₀
  have hs_pos : 0 < s := Fin.pos j₀
  let Q : Polynomial ℚ := ∏ j ∈ Finset.univ.erase j₀, (Polynomial.X - Polynomial.C (t j))
  have hdeg : Q.natDegree < s := by
    have hle : Q.natDegree ≤ ∑ j ∈ Finset.univ.erase j₀,
        (Polynomial.X - Polynomial.C (t j)).natDegree := Polynomial.natDegree_prod_le _ _
    have h1 : ∀ j ∈ Finset.univ.erase j₀, (Polynomial.X - Polynomial.C (t j)).natDegree ≤ 1 :=
      fun j _ => Polynomial.natDegree_X_sub_C_le (t j)
    have hcard : (Finset.univ.erase j₀).card = s - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    calc Q.natDegree
        ≤ ∑ _j ∈ Finset.univ.erase j₀, 1 := le_trans hle (Finset.sum_le_sum h1)
      _ = s - 1 := by simp [hcard]
      _ < s := Nat.sub_lt hs_pos Nat.one_pos
  have hQ_eval_other : ∀ j : Fin s, j ≠ j₀ → Q.eval (t j) = 0 := by
    intro j hj
    simp only [Q, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    simp
  have hQ_eval_self : Q.eval (t j₀) ≠ 0 := by
    simp only [Q, Polynomial.eval_prod]
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact fun heq => hj_ne (ht heq.symm)
  have hQ_expand : ∀ x : ℚ, Q.eval x = ∑ r : Fin s, Q.coeff r.1 * x ^ r.1 := by
    intro x
    conv_lhs => rw [Polynomial.as_sum_range' Q s hdeg]
    rw [Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Polynomial.eval_monomial]
  have hlin : ∑ j : Fin s, c j * Q.eval (t j) = 0 := by
    simp_rw [hQ_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hr : ∀ r : Fin s,
        (∑ j : Fin s, c j * (Q.coeff r.1 * t j ^ r.1)) =
          Q.coeff r.1 * ∑ j : Fin s, c j * t j ^ r.1 := by
      intro r
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hr, hsum, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_single j₀] at hlin
  · exact (mul_eq_zero.mp hlin).resolve_right hQ_eval_self
  · intro j _ hj; rw [hQ_eval_other j hj, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ j₀) hmem


/-! ## Part II: Twisted Graph Planes, Subspace `P ⊆ Λ² L`, and Scalar Infinitesimal Stabilizer -/

/-- Dimension `n = 2 s + 2 m` of `L = A ⊕ B` (and of `V = L*`). -/
abbrev dimV (s m : ℕ) : ℕ := 2 * s + 2 * m

/-- Dimension `w = choose (2 s + 2 m) 2` of `W = Λ² V`. -/
abbrev dimW (s m : ℕ) : ℕ := Nat.choose (dimV s m) 2

/-- Target dimension `b = choose (2 s) 2 + m + s` of `P ⊆ Λ² L`. -/
abbrev dimP (s m : ℕ) : ℕ := Nat.choose (2 * s) 2 + m + s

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

theorem idxA_inj {s : ℕ} {j₁ j₂ : Fin s} {c₁ c₂ : Fin 2} (h : idxA j₁ c₁ = idxA j₂ c₂) :
    j₁ = j₂ ∧ c₁ = c₂ := by
  have hv : 2 * j₁.1 + c₁.1 = 2 * j₂.1 + c₂.1 := congrArg Fin.val h
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem idxB_inj {m : ℕ} {i₁ i₂ : Fin m} {c₁ c₂ : Fin 2} (h : idxB i₁ c₁ = idxB i₂ c₂) :
    i₁ = i₂ ∧ c₁ = c₂ := by
  have hv : 2 * i₁.1 + c₁.1 = 2 * i₂.1 + c₂.1 := congrArg Fin.val h
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem inlA_injective {s m : ℕ} {a₁ a₂ : Fin (2 * s)}
    (h : inlA (s := s) (m := m) a₁ = inlA (s := s) (m := m) a₂) : a₁ = a₂ := by
  have hv := congrArg Fin.val h; exact Fin.ext hv

theorem inrB_injective {s m : ℕ} {b₁ b₂ : Fin (2 * m)}
    (h : inrB (s := s) (m := m) b₁ = inrB (s := s) (m := m) b₂) : b₁ = b₂ := by
  have hv := congrArg Fin.val h; exact Fin.ext (by dsimp [inrB] at hv; omega)

theorem inlA_ne_inrB {s m : ℕ} (a : Fin (2 * s)) (b : Fin (2 * m)) :
    inlA (m := m) a ≠ inrB (s := s) b := by
  intro h; have hv := congrArg Fin.val h; dsimp [inlA, inrB] at hv; omega

theorem idxB_lt_of_lt {m : ℕ} {i₁ i₂ : Fin m} (h : i₁ < i₂) (c₁ c₂ : Fin 2) :
    idxB i₁ c₁ < idxB i₂ c₂ := by
  change 2 * i₁.1 + c₁.1 < 2 * i₂.1 + c₂.1
  have : i₁.1 < i₂.1 := h
  omega

theorem idxB_zero_lt_one {m : ℕ} (i : Fin m) : idxB i 0 < idxB i 1 := by
  change 2 * i.1 + 0 < 2 * i.1 + 1; omega

theorem inrB_lt_inrB {s m : ℕ} {b₁ b₂ : Fin (2 * m)} (h : b₁ < b₂) :
    inrB (s := s) b₁ < inrB (s := s) b₂ := by
  change 2 * s + b₁.1 < 2 * s + b₂.1
  have : b₁.1 < b₂.1 := h
  omega

theorem inlA_lt_inlA {s m : ℕ} {a₁ a₂ : Fin (2 * s)} (h : a₁ < a₂) :
    inlA (m := m) a₁ < inlA (m := m) a₂ := by
  exact h

/-- Evaluation parameter `t_j = j + 1 ∈ ℚ` for `j : Fin s`. -/
def tParam {s : ℕ} (j : Fin s) : ℚ :=
  (j.1 : ℚ) + 1

theorem tParam_pos {s : ℕ} (j : Fin s) : 0 < tParam j := by
  unfold tParam; positivity

theorem tParam_ne_zero {s : ℕ} (j : Fin s) : tParam j ≠ 0 :=
  ne_of_gt (tParam_pos j)

theorem tParam_injective {s : ℕ} : Function.Injective (tParam (s := s)) := by
  intro j₁ j₂ h
  unfold tParam at h
  have h' : (j₁.1 : ℚ) = (j₂.1 : ℚ) := by linarith
  exact Fin.ext (Nat.cast_injective h')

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

theorem twistLin_ordinary {s m : ℕ} (j : Fin s) {i : Fin m} (hi : i.1 + 3 ≤ m)
    (x : Fin 2 → ℚ) :
    twistLin s m j i x = (tParam j) ^ i.1 • x := by
  ext c
  have hne1 : i.1 ≠ m - 2 := by omega
  have hne2 : i.1 ≠ m - 1 := by omega
  simp [twistLin, hne1, hne2]

theorem twistLin_zero_index {s m : ℕ} (hm : 3 ≤ m) (j : Fin s) (x : Fin 2 → ℚ) :
    twistLin s m j ⟨0, by omega⟩ x = x := by
  rw [twistLin_ordinary j (by simp; omega)]
  simp

theorem twistLin_j_zero {s m : ℕ} (j : Fin s) (hj : j.1 = 0) (i : Fin m) (x : Fin 2 → ℚ) :
    twistLin s m j i x = x := by
  ext c
  have htj : tParam j = 1 := by unfold tParam; simp [hj]
  simp [twistLin, hj, htj]

/-- Coordinate functional `z ↦ z k` on `Fin N → ℚ`. -/
def coordLin {N : ℕ} (k : Fin N) : (Fin N → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj k

/-- Standard basis vectors of `A ⊆ L`. -/
def basisA (s m : ℕ) (a : Fin (2 * s)) : Fin (dimV s m) → ℚ :=
  Pi.single (M := fun _ => ℚ) (inlA a) 1

theorem basisA_apply_inlA {s m : ℕ} (a a' : Fin (2 * s)) :
    basisA s m a (inlA a') = if a' = a then 1 else 0 := by
  unfold basisA
  by_cases h : a' = a
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    exact Pi.single_eq_of_ne (M := fun _ => ℚ) (fun heq => h (inlA_injective heq)) 1

@[simp]
theorem basisA_apply_inrB {s m : ℕ} (a : Fin (2 * s)) (b : Fin (2 * m)) :
    basisA s m a (inrB b) = 0 :=
  Pi.single_eq_of_ne (M := fun _ => ℚ) (inlA_ne_inrB a b).symm 1

/-- The `2 s`-dimensional subspace `A ⊆ L`. -/
def subspaceA (s m : ℕ) : Submodule ℚ (Fin (dimV s m) → ℚ) where
  carrier := { z | ∀ b : Fin (2 * m), z (inrB b) = 0 }
  add_mem' h₁ h₂ b := by simp [h₁ b, h₂ b]
  zero_mem' _ := rfl
  smul_mem' c _ h b := by simp [h b]

theorem basisA_mem_subspaceA (s m : ℕ) (a : Fin (2 * s)) :
    basisA s m a ∈ subspaceA s m :=
  fun b => basisA_apply_inrB a b

/-- Basis vectors `e_i, f_i` (`c = 0, 1`) of coordinate plane `B_i ⊆ L`. -/
def vecB (s m : ℕ) (i : Fin m) (c : Fin 2) : Fin (dimV s m) → ℚ :=
  Pi.single (M := fun _ => ℚ) (inrB (idxB i c)) 1

@[simp]
theorem vecB_apply_inlA {s m : ℕ} (i : Fin m) (c : Fin 2) (a : Fin (2 * s)) :
    vecB s m i c (inlA a) = 0 :=
  Pi.single_eq_of_ne (M := fun _ => ℚ) (inlA_ne_inrB a (idxB i c)) 1

theorem vecB_apply_inrB {s m : ℕ} (i : Fin m) (c : Fin 2) (i' : Fin m) (c' : Fin 2) :
    vecB s m i c (inrB (idxB i' c')) = if i' = i ∧ c' = c then 1 else 0 := by
  unfold vecB
  by_cases h : i' = i ∧ c' = c
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    exact Pi.single_eq_of_ne (M := fun _ => ℚ) (fun heq => h (idxB_inj (inrB_injective heq))) 1

/-- Coordinate plane `B_i ⊆ L`. -/
def planeB (s m : ℕ) (i : Fin m) : Submodule ℚ (Fin (dimV s m) → ℚ) :=
  Submodule.span ℚ {vecB s m i 0, vecB s m i 1}

/-- Basis vectors `u_{E_j, 0}, u_{E_j, 1}` of twisted graph plane `E_j ⊆ L`. -/
def vecE (s m : ℕ) (j : Fin s) (c : Fin 2) : Fin (dimV s m) → ℚ :=
  Pi.single (M := fun _ => ℚ) (inlA (idxA j c)) 1 +
    ∑ i : Fin m, ∑ d : Fin 2,
      (twistLin s m j i (Pi.single (M := fun _ => ℚ) c 1) d) •
        Pi.single (M := fun _ => ℚ) (inrB (idxB i d)) 1

/-- Twisted graph plane `E_j ⊆ L`. -/
def planeE (s m : ℕ) (j : Fin s) : Submodule ℚ (Fin (dimV s m) → ℚ) :=
  Submodule.span ℚ {vecE s m j 0, vecE s m j 1}

theorem vecE_apply_inlA {s m : ℕ} (j : Fin s) (c : Fin 2) (a : Fin (2 * s)) :
    vecE s m j c (inlA a) = if a = idxA j c then 1 else 0 := by
  simp only [vecE, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hzero : ∀ (i : Fin m) (d : Fin 2),
      (Pi.single (M := fun _ => ℚ) (inrB (s := s) (idxB i d)) (1 : ℚ)) (inlA a) = 0 :=
    fun i d => Pi.single_eq_of_ne (M := fun _ => ℚ) (inlA_ne_inrB a (idxB i d)) 1
  simp_rw [hzero, mul_zero, Finset.sum_const_zero, add_zero]
  by_cases ha : a = idxA j c
  · subst ha; simp
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' ha)]
    exact Pi.single_eq_of_ne (M := fun _ => ℚ) (fun h => ha (inlA_injective h)) 1

theorem vecE_apply_inrB {s m : ℕ} (j : Fin s) (c : Fin 2) (i : Fin m) (d : Fin 2) :
    vecE s m j c (inrB (idxB i d)) = twistLin s m j i (Pi.single (M := fun _ => ℚ) c 1) d := by
  simp only [vecE, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Pi.single_eq_of_ne (M := fun _ => ℚ) (inlA_ne_inrB (idxA j c) (idxB i d)).symm, zero_add]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single d]
    · simp
    · intro d' _ hd'
      have hne : inrB (s := s) (idxB i d) ≠ inrB (s := s) (idxB i d') :=
        fun h => hd' (idxB_inj (inrB_injective h)).2.symm
      rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hne, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ d) hmem
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro d' _
    have hne : inrB (s := s) (idxB i d) ≠ inrB (s := s) (idxB i' d') :=
      fun h => hi' (idxB_inj (inrB_injective h)).1.symm
    rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hne, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-- Plane wedges `ω_{B_i}` and `ω_{E_j}` in `Λ² L`. -/
def omegaB (s m : ℕ) (i : Fin m) : PairIdx (dimV s m) → ℚ :=
  wedge2 (vecB s m i 0) (vecB s m i 1)

def omegaE (s m : ℕ) (j : Fin s) : PairIdx (dimV s m) → ℚ :=
  wedge2 (vecE s m j 0) (vecE s m j 1)

/-- Index set of size `choose (2 s) 2 + m + s` for the generators of `P ⊆ Λ² L`. -/
abbrev IdxP (s m : ℕ) : Type :=
  PairIdx (2 * s) ⊕ Fin m ⊕ Fin s

theorem card_idxP (s m : ℕ) : Fintype.card (IdxP s m) = dimP s m := by
  simp only [IdxP, dimP, Fintype.card_sum, card_pairIdx, Fintype.card_fin, add_assoc]

/-- The `choose (2 s) 2 + m + s` spanning generators of `P ⊆ Λ² L`. -/
def genP (s m : ℕ) : IdxP s m → (PairIdx (dimV s m) → ℚ)
  | Sum.inl p => wedge2 (basisA s m p.1.1) (basisA s m p.1.2)
  | Sum.inr (Sum.inl i) => omegaB s m i
  | Sum.inr (Sum.inr j) => omegaE s m j

/-- The distinguished subspace `P = Λ² A + ∑ ℚ ω_{B_i} + ∑ ℚ ω_{E_j} ⊆ Λ² L`. -/
def subspaceP (s m : ℕ) : Submodule ℚ (PairIdx (dimV s m) → ℚ) :=
  Submodule.span ℚ (Set.range (genP s m))

/-- Subspace `Λ² A ⊆ Λ² L`. -/
def wedge2SubspaceA (s m : ℕ) : Submodule ℚ (PairIdx (dimV s m) → ℚ) :=
  Submodule.span ℚ (Set.range fun p : PairIdx (2 * s) => wedge2 (basisA s m p.1.1) (basisA s m p.1.2))

/-- Subspace `R ∧ L ⊆ Λ² L` generated by wedges `u ∧ z` with `u ∈ R`, `z ∈ L`. -/
def wedgeWithL (s m : ℕ) (R : Submodule ℚ (Fin (dimV s m) → ℚ)) :
    Submodule ℚ (PairIdx (dimV s m) → ℚ) :=
  Submodule.span ℚ { η | ∃ u ∈ R, ∃ z : Fin (dimV s m) → ℚ, η = wedge2 u z }

theorem omegaB_apply_pureB_lt {s m : ℕ} (i a ℓ : Fin m) (haℓ : a < ℓ) :
    omegaB s m i (mkPair (inrB (idxB a 0)) (inrB (idxB ℓ 1))
      (inrB_lt_inrB (idxB_lt_of_lt haℓ 0 1))) = 0 := by
  rw [omegaB, vecB, vecB, wedge2_single_lt (inrB_lt_inrB (idxB_zero_lt_one i))]
  apply Pi.single_eq_of_ne (M := fun _ => ℚ)
  intro h
  have hp := congrArg Subtype.val h
  have h1 := (idxB_inj (inrB_injective (congrArg Prod.fst hp))).1
  have h2 := (idxB_inj (inrB_injective (congrArg Prod.snd hp))).1
  exact ne_of_lt haℓ (h1.trans h2.symm)

theorem omegaB_apply_diag {s m : ℕ} (i i' : Fin m) :
    omegaB s m i (mkPair (inrB (idxB i' 0)) (inrB (idxB i' 1))
      (inrB_lt_inrB (idxB_zero_lt_one i'))) = if i = i' then 1 else 0 := by
  rw [omegaB, vecB, vecB, wedge2_single_lt (inrB_lt_inrB (idxB_zero_lt_one i))]
  by_cases hii : i = i'
  · subst hii; simp [mkPair]
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hii)]
    apply Pi.single_eq_of_ne (M := fun _ => ℚ)
    intro h
    have hp := congrArg Subtype.val h
    exact hii (idxB_inj (inrB_injective (congrArg Prod.fst hp))).1.symm

theorem omegaE_apply_ordinary_lt {s m : ℕ} (j : Fin s) {a ℓ : Fin m}
    (ha : a.1 + 3 ≤ m) (hℓ : ℓ.1 + 3 ≤ m) (haℓ : a < ℓ) :
    omegaE s m j (mkPair (inrB (idxB a 0)) (inrB (idxB ℓ 1))
      (inrB_lt_inrB (idxB_lt_of_lt haℓ 0 1))) = (tParam j) ^ (a.1 + ℓ.1) := by
  simp only [omegaE, wedge2_apply, mkPair, vecE_apply_inrB, twistLin_ordinary j ha,
    twistLin_ordinary j hℓ]
  simp [pow_add]

theorem genP_inl_apply_inrB {s m : ℕ} (p : PairIdx (2 * s)) (b₁ b₂ : Fin (2 * m))
    (h : inrB (s := s) b₁ < inrB (s := s) b₂) :
    genP s m (Sum.inl p) (mkPair (inrB b₁) (inrB b₂) h) = 0 := by
  simp [genP, mkPair]

/-- First Vandermonde theorem: all `choose (2 s) 2 + m + s` generators of `P` are linearly
independent over `ℚ` (and the `m + s` plane wedges project independently to `Λ² B`). -/
theorem genP_linearIndependent {s m : ℕ} (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m) :
    LinearIndependent ℚ (genP s m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsplit :
      (∑ p : PairIdx (2 * s), c (Sum.inl p) • genP s m (Sum.inl p)) +
      (∑ i : Fin m, c (Sum.inr (Sum.inl i)) • omegaB s m i) +
      (∑ j : Fin s, c (Sum.inr (Sum.inr j)) • omegaE s m j) = 0 := by
    simpa [Fintype.sum_sum_type, genP, add_assoc] using hc
  -- Step 1: Vandermonde at ordinary pairs `(e_0, f_{r+1})` (`0 ≤ r < s`) kills `E_j` coefficients
  have hE : ∀ j : Fin s, c (Sum.inr (Sum.inr j)) = 0 := by
    have hvand : ∀ r : Fin s,
        ∑ j : Fin s, (c (Sum.inr (Sum.inr j)) * tParam j) * (tParam j) ^ r.1 = 0 := by
      intro r
      let a : Fin m := ⟨0, by omega⟩
      let ℓ : Fin m := ⟨r.1 + 1, by omega⟩
      have ha : a.1 + 3 ≤ m := by dsimp [a]; omega
      have hℓ : ℓ.1 + 3 ≤ m := by dsimp [ℓ]; omega
      have haℓ : a < ℓ := by change 0 < r.1 + 1; omega
      let q := mkPair (inrB (s := s) (idxB a 0)) (inrB (s := s) (idxB ℓ 1))
        (inrB_lt_inrB (idxB_lt_of_lt haℓ 0 1))
      have hq := congrFun hsplit q
      simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hq
      have hA0 : ∑ p : PairIdx (2 * s), c (Sum.inl p) * genP s m (Sum.inl p) q = 0 := by
        apply Finset.sum_eq_zero; intro p _; rw [genP_inl_apply_inrB, mul_zero]
      have hB0 : ∑ i : Fin m, c (Sum.inr (Sum.inl i)) * omegaB s m i q = 0 := by
        apply Finset.sum_eq_zero; intro i _; rw [omegaB_apply_pureB_lt i a ℓ haℓ, mul_zero]
      rw [hA0, hB0, zero_add, zero_add] at hq
      rw [← hq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [omegaE_apply_ordinary_lt j ha hℓ haℓ]
      dsimp [a, ℓ]
      rw [zero_add, pow_succ']
      ring
    have hkill := vandermonde_eq_zero (t := tParam (s := s)) tParam_injective hvand
    intro j
    exact (mul_eq_zero.mp (hkill j)).resolve_right (tParam_ne_zero j)
  -- Step 2: Evaluating at `(e_i, f_i)` kills `B_i` coefficients
  have hB : ∀ i : Fin m, c (Sum.inr (Sum.inl i)) = 0 := by
    intro i₀
    let q := mkPair (inrB (s := s) (idxB i₀ 0)) (inrB (s := s) (idxB i₀ 1))
      (inrB_lt_inrB (idxB_zero_lt_one i₀))
    have hq := congrFun hsplit q
    simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hE,
      zero_mul, Finset.sum_const_zero, add_zero] at hq
    have hA0 : ∑ p : PairIdx (2 * s), c (Sum.inl p) * genP s m (Sum.inl p) q = 0 := by
      apply Finset.sum_eq_zero; intro p _; rw [genP_inl_apply_inrB, mul_zero]
    rw [hA0, zero_add] at hq
    rw [Finset.sum_eq_single i₀] at hq
    · simpa [q, omegaB_apply_diag] using hq
    · intro i _ hi
      rw [omegaB_apply_diag, ite_eq_right_iff.mpr (fun h' => absurd h' hi), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  -- Step 3: Evaluating at pure-`A` pairs kills `Λ² A` coefficients
  have hA : ∀ p : PairIdx (2 * s), c (Sum.inl p) = 0 := by
    intro p₀
    let q := mkPair (inlA (m := m) p₀.1.1) (inlA (m := m) p₀.1.2) (inlA_lt_inlA p₀.2)
    have hq := congrFun hsplit q
    simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hB, hE,
      zero_mul, Finset.sum_const_zero, add_zero] at hq
    rw [Finset.sum_eq_single p₀] at hq
    · simp only [genP, basisA, wedge2_single_lt (inlA_lt_inlA p₀.2), q, Pi.single_eq_same,
        mul_one] at hq
      exact hq
    · intro p _ hp
      simp only [genP, basisA, wedge2_single_lt (inlA_lt_inlA p.2)]
      have hne : q ≠ mkPair (inlA p.1.1) (inlA p.1.2) (inlA_lt_inlA p.2) := by
        intro heq
        apply hp
        have hv := congrArg Subtype.val heq
        exact Subtype.ext (Prod.ext (inlA_injective (congrArg Prod.fst hv)).symm
          (inlA_injective (congrArg Prod.snd hv)).symm)
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ p₀) hmem
  intro idx
  rcases idx with p | (i | j)
  · exact hA p
  · exact hB i
  · exact hE j

/-- Exact dimension of `P`: `dim_ℚ P = choose (2 s) 2 + m + s`. -/
theorem finrank_subspaceP {s m : ℕ} (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m) :
    Module.finrank ℚ (subspaceP s m) = dimP s m := by
  unfold subspaceP
  rw [finrank_span_eq_card (genP_linearIndependent hs hm), card_idxP]

/-- Projection `π_B : L →ₗ[ℚ] ℚ^{2 m}` onto `B` (kernel is `A`). -/
def projBLin (s m : ℕ) : (Fin (dimV s m) → ℚ) →ₗ[ℚ] (Fin (2 * m) → ℚ) where
  toFun z := fun b => z (inrB b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection `π_A : L →ₗ[ℚ] L` zeroing `B` and fixing `A`. -/
def projALin (s m : ℕ) : (Fin (dimV s m) → ℚ) →ₗ[ℚ] (Fin (dimV s m) → ℚ) where
  toFun z := ∑ a : Fin (2 * s), z (inlA a) • basisA s m a
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

theorem projBLin_eq_zero_of_mem_subspaceA {s m : ℕ} {z : Fin (dimV s m) → ℚ}
    (hz : z ∈ subspaceA s m) : projBLin s m z = 0 := by
  ext b; exact hz b

theorem mapWedge2_eq_zero_of_wedgeWithL {s m N₂ : ℕ}
    {R : Submodule ℚ (Fin (dimV s m) → ℚ)}
    (f : (Fin (dimV s m) → ℚ) →ₗ[ℚ] (Fin N₂ → ℚ))
    (hker : ∀ u ∈ R, f u = 0)
    {η : PairIdx (dimV s m) → ℚ} (hη : η ∈ wedgeWithL s m R) :
    mapWedge2 f η = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hη
  · rintro _ ⟨u, hu, z, rfl⟩
    rw [mapWedge2_wedge2, hker u hu]
    ext p; simp [wedge2]
  · exact map_zero (mapWedge2 f)
  · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro c x _ hx; rw [map_smul, hx, smul_zero]

theorem mem_subspaceP_iff_sum {s m : ℕ} (η : PairIdx (dimV s m) → ℚ) :
    η ∈ subspaceP s m ↔ ∃ c : IdxP s m → ℚ, η = ∑ idx : IdxP s m, c idx • genP s m idx := by
  constructor
  · intro hη
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hη
    · rintro _ ⟨idx₀, rfl⟩
      refine ⟨Pi.single (M := fun _ => ℚ) idx₀ 1, ?_⟩
      rw [Finset.sum_eq_single idx₀]
      · simp
      · intro idx _ hne
        rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hne, zero_smul]
      · intro hmem; exact absurd (Finset.mem_univ idx₀) hmem
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
      exact ⟨cx + cy, by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
    · rintro r x _ ⟨cx, rfl⟩
      exact ⟨r • cx, by simp [Pi.smul_apply, Finset.smul_sum, mul_smul]⟩
  · rintro ⟨c, rfl⟩
    refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨idx, rfl⟩

/-- Intersection `P ∩ (A ∧ L) = Λ² A`. -/
theorem subspaceP_inf_wedgeWithA_eq_wedge2A {s m : ℕ} (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m) :
    subspaceP s m ⊓ wedgeWithL s m (subspaceA s m) = wedge2SubspaceA s m := by
  have _ := hs
  apply le_antisymm
  · rintro η ⟨hP, hAL⟩
    rcases (mem_subspaceP_iff_sum η).mp hP with ⟨c, rfl⟩
    have hkill : mapWedge2 (projBLin s m) (∑ idx : IdxP s m, c idx • genP s m idx) = 0 :=
      mapWedge2_eq_zero_of_wedgeWithL (projBLin s m)
        (fun u hu => projBLin_eq_zero_of_mem_subspaceA hu) hAL
    have hpureB : ∀ b₁ b₂ : Fin (2 * m), (hb : b₁ < b₂) →
        (∑ idx : IdxP s m, c idx • genP s m idx)
          (mkPair (inrB b₁) (inrB b₂) (inrB_lt_inrB hb)) = 0 := by
      intro b₁ b₂ hb
      have hval := congrFun hkill (mkPair b₁ b₂ hb)
      simp only [Pi.zero_apply] at hval
      rw [← hval]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun idx _ => ?_
      congr 1
      rcases idx with p | (i | j)
      · simp only [genP, mapWedge2_wedge2]
        have h1 : projBLin s m (basisA s m p.1.1) = 0 :=
          projBLin_eq_zero_of_mem_subspaceA (basisA_mem_subspaceA s m p.1.1)
        rw [h1]; simp [wedge2, mkPair]
      · simp only [genP, omegaB, mapWedge2_wedge2]; rfl
      · simp only [genP, omegaE, mapWedge2_wedge2]; rfl
    have hE : ∀ j : Fin s, c (Sum.inr (Sum.inr j)) = 0 := by
      have hvand : ∀ r : Fin s,
          ∑ j : Fin s, (c (Sum.inr (Sum.inr j)) * tParam j) * (tParam j) ^ r.1 = 0 := by
        intro r
        let a : Fin m := ⟨0, by omega⟩
        let ℓ : Fin m := ⟨r.1 + 1, by omega⟩
        have ha : a.1 + 3 ≤ m := by dsimp [a]; omega
        have hℓ : ℓ.1 + 3 ≤ m := by dsimp [ℓ]; omega
        have haℓ : a < ℓ := by change 0 < r.1 + 1; omega
        have hq := hpureB (idxB a 0) (idxB ℓ 1) (idxB_lt_of_lt haℓ 0 1)
        simp only [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at hq
        have hA0 : ∑ p : PairIdx (2 * s), c (Sum.inl p) *
            genP s m (Sum.inl p) (mkPair (inrB (idxB a 0)) (inrB (idxB ℓ 1))
              (inrB_lt_inrB (idxB_lt_of_lt haℓ 0 1))) = 0 := by
          apply Finset.sum_eq_zero; intro p _; rw [genP_inl_apply_inrB, mul_zero]
        have hB0 : ∑ i : Fin m, c (Sum.inr (Sum.inl i)) *
            genP s m (Sum.inr (Sum.inl i)) (mkPair (inrB (idxB a 0)) (inrB (idxB ℓ 1))
              (inrB_lt_inrB (idxB_lt_of_lt haℓ 0 1))) = 0 := by
          apply Finset.sum_eq_zero; intro i _; dsimp [genP]; rw [omegaB_apply_pureB_lt i a ℓ haℓ, mul_zero]
        rw [hA0, hB0, zero_add, zero_add] at hq
        rw [← hq]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [genP]
        rw [omegaE_apply_ordinary_lt j ha hℓ haℓ]
        dsimp [a, ℓ]; rw [zero_add, pow_succ']; ring
      intro j
      exact (mul_eq_zero.mp (vandermonde_eq_zero tParam_injective hvand j)).resolve_right
        (tParam_ne_zero j)
    have hB : ∀ i : Fin m, c (Sum.inr (Sum.inl i)) = 0 := by
      intro i₀
      have hq := hpureB (idxB i₀ 0) (idxB i₀ 1) (idxB_zero_lt_one i₀)
      simp only [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hE, zero_mul, Finset.sum_const_zero, add_zero] at hq
      have hA0 : ∑ p : PairIdx (2 * s), c (Sum.inl p) *
          genP s m (Sum.inl p) (mkPair (inrB (idxB i₀ 0)) (inrB (idxB i₀ 1))
            (inrB_lt_inrB (idxB_zero_lt_one i₀))) = 0 := by
        apply Finset.sum_eq_zero; intro p _; rw [genP_inl_apply_inrB, mul_zero]
      rw [hA0, zero_add, Finset.sum_eq_single i₀] at hq
      · simpa [genP, omegaB_apply_diag] using hq
      · intro i _ hi
        dsimp [genP]
        rw [omegaB_apply_diag, ite_eq_right_iff.mpr (fun h' => absurd h' hi), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    have hsumA :
        (∑ idx : IdxP s m, c idx • genP s m idx) =
          ∑ p : PairIdx (2 * s), c (Sum.inl p) • wedge2 (basisA s m p.1.1) (basisA s m p.1.2) := by
      simp [Fintype.sum_sum_type, hB, hE, genP]
    rw [hsumA]
    refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨p, rfl⟩
  · refine le_inf ?_ ?_
    · refine Submodule.span_mono ?_
      rintro _ ⟨p, rfl⟩
      exact ⟨Sum.inl p, rfl⟩
    · refine Submodule.span_mono ?_
      rintro _ ⟨p, rfl⟩
      exact ⟨basisA s m p.1.1, basisA_mem_subspaceA s m p.1.1, basisA s m p.1.2, rfl⟩

/-- Projection `q_{B, i₀} : L →ₗ[ℚ] ℚ^{2 m}` killing `A` and `B_{i₀}` while fixing `B_i` (`i ≠ i₀`). -/
def quotModBLin (s m : ℕ) (i₀ : Fin m) : (Fin (dimV s m) → ℚ) →ₗ[ℚ] (Fin (2 * m) → ℚ) where
  toFun z := ∑ i ∈ Finset.univ.erase i₀, ∑ d : Fin 2,
    z (inrB (idxB i d)) • Pi.single (M := fun _ => ℚ) (idxB i d) 1
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

theorem quotModBLin_apply {s m : ℕ} (i₀ i : Fin m) (d : Fin 2) (z : Fin (dimV s m) → ℚ) :
    quotModBLin s m i₀ z (idxB i d) = if i = i₀ then 0 else z (inrB (idxB i d)) := by
  simp only [quotModBLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases hi : i = i₀
  · subst hi
    simp only [↓reduceIte]
    apply Finset.sum_eq_zero
    intro i' hi'
    have hne : i' ≠ i := (Finset.mem_erase.mp hi').1
    apply Finset.sum_eq_zero
    intro d' _
    have hidx : idxB i d ≠ idxB i' d' := fun h => hne (idxB_inj h).1.symm
    rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hidx, mul_zero]
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hi), Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single d]
      · simp
      · intro d' _ hd'
        have hidx : idxB i d ≠ idxB i d' := fun h => hd' (idxB_inj h).2.symm
        rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hidx, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ d) hmem
    · intro i' _ hi'
      apply Finset.sum_eq_zero
      intro d' _
      have hidx : idxB i d ≠ idxB i' d' := fun h => hi' (idxB_inj h).1.symm
      rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hidx, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hmem

theorem quotModBLin_ker_planeB {s m : ℕ} (i₀ : Fin m) {u : Fin (dimV s m) → ℚ}
    (hu : u ∈ planeB s m i₀) : quotModBLin s m i₀ u = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hu
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  ext b
  let i : Fin m := ⟨b.1 / 2, by omega⟩
  let d : Fin 2 := ⟨b.1 % 2, by omega⟩
  have hb : b = idxB i d := Fin.ext (by dsimp [idxB, i, d]; omega)
  rw [hb, quotModBLin_apply]
  by_cases hi : i = i₀
  · simp [hi]
  · rcases hx with rfl | rfl <;> simp [vecB_apply_inrB, hi]

/-- Second Vandermonde theorem: `P ∩ (B_{i₀} ∧ L) = ℚ · ω_{B_{i₀}}` for every `i₀ : Fin m`. -/
theorem subspaceP_inf_wedgeWithPlaneB {s m : ℕ} (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m)
    (i₀ : Fin m) :
    subspaceP s m ⊓ wedgeWithL s m (planeB s m i₀) = Submodule.span ℚ {omegaB s m i₀} := by
  apply le_antisymm
  · rintro η ⟨hP, hRL⟩
    rcases (mem_subspaceP_iff_sum η).mp hP with ⟨c, rfl⟩
    have hkill : mapWedge2 (quotModBLin s m i₀) (∑ idx : IdxP s m, c idx • genP s m idx) = 0 :=
      mapWedge2_eq_zero_of_wedgeWithL (quotModBLin s m i₀)
        (fun u hu => quotModBLin_ker_planeB i₀ hu) hRL
    rw [map_sum] at hkill
    simp_rw [map_smul] at hkill
    let a_nat : ℕ := if i₀.1 = 0 then 1 else 0
    let ℓ₀_nat : ℕ := if i₀.1 = 0 then 2 else if i₀.1 ≤ s then i₀.1 + 1 else 1
    have ha_lt_m : a_nat < m := by dsimp [a_nat]; split_ifs <;> omega
    let a : Fin m := ⟨a_nat, ha_lt_m⟩
    have ha_ord : a.1 + 3 ≤ m := by dsimp [a, a_nat]; split_ifs <;> omega
    have ha_ne : a ≠ i₀ := by
      intro h; have hv := congrArg Fin.val h; dsimp [a, a_nat] at hv; split_ifs at hv <;> omega
    have hE : ∀ j : Fin s, c (Sum.inr (Sum.inr j)) = 0 := by
      have hvand : ∀ r : Fin s,
          ∑ j : Fin s, (c (Sum.inr (Sum.inr j)) * (tParam j) ^ (a_nat + ℓ₀_nat)) *
            (tParam j) ^ r.1 = 0 := by
        intro r
        have hℓ_ord : (ℓ₀_nat + r.1) + 3 ≤ m := by
          dsimp [ℓ₀_nat]; split_ifs <;> omega
        let ℓ : Fin m := ⟨ℓ₀_nat + r.1, by omega⟩
        have haℓ : a < ℓ := by
          change a_nat < ℓ₀_nat + r.1; dsimp [a_nat, ℓ₀_nat]; split_ifs <;> omega
        have hℓ_ne : ℓ ≠ i₀ := by
          intro h; have hv := congrArg Fin.val h; dsimp [ℓ, ℓ₀_nat] at hv; split_ifs at hv <;> omega
        let q := mkPair (idxB a 0) (idxB ℓ 1) (idxB_lt_of_lt haℓ 0 1)
        have hq := congrFun hkill q
        simp only [Pi.zero_apply, Fintype.sum_sum_type, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] at hq
        have hA0 : ∑ p : PairIdx (2 * s), c (Sum.inl p) *
            mapWedge2 (quotModBLin s m i₀) (genP s m (Sum.inl p)) q = 0 := by
          apply Finset.sum_eq_zero; intro p _
          have h0 : quotModBLin s m i₀ (basisA s m p.1.1) = 0 := by
            ext b
            let ii : Fin m := ⟨b.1 / 2, by omega⟩
            let dd : Fin 2 := ⟨b.1 % 2, by omega⟩
            have hb : b = idxB ii dd := Fin.ext (by dsimp [idxB, ii, dd]; omega)
            rw [hb, quotModBLin_apply]
            simp
          simp [genP, mapWedge2_wedge2, h0, wedge2]
        have hB0 : ∑ i : Fin m, c (Sum.inr (Sum.inl i)) *
            mapWedge2 (quotModBLin s m i₀) (genP s m (Sum.inr (Sum.inl i))) q = 0 := by
          apply Finset.sum_eq_zero; intro i _
          simp only [genP, omegaB, mapWedge2_wedge2, wedge2_apply, q, mkPair, quotModBLin_apply,
            vecB_apply_inrB]
          have haℓ_ne : a ≠ ℓ := ne_of_lt haℓ
          by_cases hai : a = i
          · subst hai
            have hℓi : ℓ ≠ a := haℓ_ne.symm
            simp [ha_ne, hℓ_ne, hℓi]
          · simp [ha_ne, hℓ_ne, hai]
        rw [hA0, hB0, zero_add, zero_add] at hq
        rw [← hq]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [genP, omegaE, mapWedge2_wedge2, wedge2_apply, q, mkPair, quotModBLin_apply,
          ha_ne, hℓ_ne, ↓reduceIte, vecE_apply_inrB, twistLin_ordinary j (i := a) ha_ord,
          twistLin_ordinary j (i := ℓ) hℓ_ord]
        have h01 : (Pi.single (M := fun _ => ℚ) (0 : Fin 2) (1 : ℚ)) (1 : Fin 2) = 0 :=
          Pi.single_eq_of_ne (M := fun _ => ℚ) (by decide : (1 : Fin 2) ≠ 0) 1
        have h10 : (Pi.single (M := fun _ => ℚ) (1 : Fin 2) (1 : ℚ)) (0 : Fin 2) = 0 :=
          Pi.single_eq_of_ne (M := fun _ => ℚ) (by decide : (0 : Fin 2) ≠ 1) 1
        simp only [Pi.smul_apply, smul_eq_mul, h01, h10, Pi.single_eq_same, mul_zero, mul_one,
          sub_zero]
        dsimp [a, ℓ]
        rw [pow_add, pow_add]
        ring
      intro j
      have h0 := vandermonde_eq_zero tParam_injective hvand j
      exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ (tParam_ne_zero j))
    have hB : ∀ i : Fin m, i ≠ i₀ → c (Sum.inr (Sum.inl i)) = 0 := by
      intro i hi
      let q := mkPair (idxB i 0) (idxB i 1) (idxB_zero_lt_one i)
      have hq := congrFun hkill q
      simp only [Pi.zero_apply, Fintype.sum_sum_type, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hE, zero_mul, Finset.sum_const_zero, add_zero] at hq
      have hA0 : ∑ p : PairIdx (2 * s), c (Sum.inl p) *
          mapWedge2 (quotModBLin s m i₀) (genP s m (Sum.inl p)) q = 0 := by
        apply Finset.sum_eq_zero; intro p _
        have h0 : quotModBLin s m i₀ (basisA s m p.1.1) = 0 := by
          ext b
          let ii : Fin m := ⟨b.1 / 2, by omega⟩
          let dd : Fin 2 := ⟨b.1 % 2, by omega⟩
          have hb : b = idxB ii dd := Fin.ext (by dsimp [idxB, ii, dd]; omega)
          rw [hb, quotModBLin_apply]; simp
        simp [genP, mapWedge2_wedge2, h0, wedge2]
      rw [hA0, zero_add, Finset.sum_eq_single i] at hq
      · simp [genP, omegaB, mapWedge2_wedge2, wedge2_apply, q, mkPair, quotModBLin_apply, hi,
          vecB_apply_inrB] at hq
        exact hq
      · intro i' _ hi'
        have hii' : i ≠ i' := hi'.symm
        simp [genP, omegaB, mapWedge2_wedge2, wedge2_apply, q, mkPair, quotModBLin_apply, hi,
          vecB_apply_inrB, hii']
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    have hprojA_ker : ∀ u ∈ planeB s m i₀, projALin s m u = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ (map_zero _)
        (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun r x _ hx => by rw [map_smul, hx, smul_zero]) hu
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [projALin]
    have hA_kill :
        mapWedge2 (projALin s m)
          ((∑ idx : IdxP s m, c idx • genP s m idx) - c (Sum.inr (Sum.inl i₀)) • omegaB s m i₀) = 0 := by
      have hmem_diff :
          (∑ idx : IdxP s m, c idx • genP s m idx) - c (Sum.inr (Sum.inl i₀)) • omegaB s m i₀ ∈
            wedgeWithL s m (planeB s m i₀) := by
        refine Submodule.sub_mem _ hRL (Submodule.smul_mem _ _ ?_)
        exact Submodule.subset_span ⟨vecB s m i₀ 0,
          Submodule.subset_span (by simp), vecB s m i₀ 1, rfl⟩
      exact mapWedge2_eq_zero_of_wedgeWithL (projALin s m) hprojA_ker hmem_diff
    have hdiff_eq :
        (∑ idx : IdxP s m, c idx • genP s m idx) - c (Sum.inr (Sum.inl i₀)) • omegaB s m i₀ =
          ∑ p : PairIdx (2 * s), c (Sum.inl p) • genP s m (Sum.inl p) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hE_sum : ∑ j : Fin s, c (Sum.inr (Sum.inr j)) • genP s m (Sum.inr (Sum.inr j)) = 0 := by
        simp [hE]
      have hB_sum : ∑ i : Fin m, c (Sum.inr (Sum.inl i)) • genP s m (Sum.inr (Sum.inl i)) =
          c (Sum.inr (Sum.inl i₀)) • omegaB s m i₀ := by
        rw [Finset.sum_eq_single i₀]
        · rfl
        · intro i _ hi; rw [hB i hi, zero_smul]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      rw [hE_sum, hB_sum, add_zero, add_sub_cancel_right]
    rw [hdiff_eq] at hA_kill
    have hprojA_basisA : ∀ a : Fin (2 * s), projALin s m (basisA s m a) = basisA s m a := by
      intro a
      simp only [projALin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single a]
      · simp [basisA]
      · intro a' _ ha'
        simp [basisA_apply_inlA, ha']
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    have hA_id :
        mapWedge2 (projALin s m) (∑ p : PairIdx (2 * s), c (Sum.inl p) • genP s m (Sum.inl p)) =
          ∑ p : PairIdx (2 * s), c (Sum.inl p) • genP s m (Sum.inl p) := by
      simp only [map_sum, map_smul, genP, mapWedge2_wedge2, hprojA_basisA]
    rw [hA_id] at hA_kill
    have hfinal :
        (∑ idx : IdxP s m, c idx • genP s m idx) = c (Sum.inr (Sum.inl i₀)) • omegaB s m i₀ := by
      exact sub_eq_zero.mp (hdiff_eq.trans hA_kill)
    rw [hfinal]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · refine le_inf ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ rfl
      exact Submodule.subset_span ⟨Sum.inr (Sum.inl i₀), rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ rfl
      exact Submodule.subset_span ⟨vecB s m i₀ 0, Submodule.subset_span (by simp),
        vecB s m i₀ 1, rfl⟩

/-- Elimination projection `q_{E, j₀} : L →ₗ[ℚ] ℚ^{2 m}` killing `A` and `E_{j₀}` by setting
block `0` to `0` and block `i ≥ 1` to `z_{B_i} - T_{j₀, i}(z_{B_0})`. -/
def quotModELin (s m : ℕ) (hm : 3 ≤ m) (j₀ : Fin s) :
    (Fin (dimV s m) → ℚ) →ₗ[ℚ] (Fin (2 * m) → ℚ) where
  toFun z :=
    let i0 : Fin m := ⟨0, by omega⟩
    let z0 : Fin 2 → ℚ := fun c => z (inrB (idxB i0 c))
    ∑ i ∈ Finset.univ.erase i0, ∑ d : Fin 2,
      (z (inrB (idxB i d)) - twistLin s m j₀ i z0 d) • Pi.single (M := fun _ => ℚ) (idxB i d) 1
  map_add' x y := by
    ext b
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hmap : twistLin s m j₀ i (fun c => x (inrB (idxB ⟨0, by omega⟩ c)) +
        y (inrB (idxB ⟨0, by omega⟩ c))) d =
        twistLin s m j₀ i (fun c => x (inrB (idxB ⟨0, by omega⟩ c))) d +
        twistLin s m j₀ i (fun c => y (inrB (idxB ⟨0, by omega⟩ c))) d :=
      congrFun (map_add (twistLin s m j₀ i) _ _) d
    rw [hmap]
    ring
  map_smul' r x := by
    ext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    have hmap : twistLin s m j₀ i (fun c => r * x (inrB (idxB ⟨0, by omega⟩ c))) d =
        r * twistLin s m j₀ i (fun c => x (inrB (idxB ⟨0, by omega⟩ c))) d :=
      congrFun (map_smul (twistLin s m j₀ i) r _) d
    rw [hmap]
    ring

theorem quotModELin_apply {s m : ℕ} (hm : 3 ≤ m) (j₀ : Fin s) (i : Fin m) (d : Fin 2)
    (z : Fin (dimV s m) → ℚ) :
    quotModELin s m hm j₀ z (idxB i d) =
      if i.1 = 0 then 0
      else z (inrB (idxB i d)) -
        twistLin s m j₀ i (fun c => z (inrB (idxB ⟨0, by omega⟩ c))) d := by
  let i0 : Fin m := ⟨0, by omega⟩
  have hi_iff : i.1 = 0 ↔ i = i0 := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  simp only [quotModELin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hi_iff]
  by_cases hi : i = i0
  · subst hi
    simp only [↓reduceIte]
    apply Finset.sum_eq_zero
    intro i' hi'
    have hne : i' ≠ i0 := (Finset.mem_erase.mp hi').1
    apply Finset.sum_eq_zero
    intro d' _
    have hidx : idxB i0 d ≠ idxB i' d' := fun h => hne (idxB_inj h).1.symm
    rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hidx, mul_zero]
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hi), Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single d]
      · simp
      · intro d' _ hd'
        have hidx : idxB i d ≠ idxB i d' := fun h => hd' (idxB_inj h).2.symm
        rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hidx, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ d) hmem
    · intro i' _ hi'
      apply Finset.sum_eq_zero
      intro d' _
      have hidx : idxB i d ≠ idxB i' d' := fun h => hi' (idxB_inj h).1.symm
      rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hidx, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hmem

theorem quotModELin_ker_planeE {s m : ℕ} (hm : 3 ≤ m) (j₀ : Fin s) {u : Fin (dimV s m) → ℚ}
    (hu : u ∈ planeE s m j₀) : quotModELin s m hm j₀ u = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun r x _ hx => by rw [map_smul, hx, smul_zero]) hu
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  have hvec : ∀ c₀ : Fin 2, quotModELin s m hm j₀ (vecE s m j₀ c₀) = 0 := by
    intro c₀
    ext b
    let i : Fin m := ⟨b.1 / 2, by omega⟩
    let d : Fin 2 := ⟨b.1 % 2, by omega⟩
    have hb : b = idxB i d := Fin.ext (by dsimp [idxB, i, d]; omega)
    rw [hb, quotModELin_apply]
    by_cases hi : i.1 = 0
    · simp [hi]
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hi)]
      have hz0 : (fun c : Fin 2 => vecE s m j₀ c₀ (inrB (idxB ⟨0, by omega⟩ c))) =
          Pi.single (M := fun _ => ℚ) c₀ (1 : ℚ) := by
        ext c
        rw [vecE_apply_inrB, twistLin_zero_index hm j₀]
      rw [hz0, vecE_apply_inrB, sub_self, Pi.zero_apply]
  rcases hx with rfl | rfl
  · exact hvec 0
  · exact hvec 1

/-- Retraction `p_{E, j₀} : L →ₗ[ℚ] L` onto `A` along `E_{j₀}` (`z_A - ι_{A_{j₀}}(z_{B_0})` in `A`,
`0` in `B`), which fixes `A` pointwise and vanishes on `E_{j₀}`. -/
def retractALinModE (s m : ℕ) (hm : 3 ≤ m) (j₀ : Fin s) :
    (Fin (dimV s m) → ℚ) →ₗ[ℚ] (Fin (dimV s m) → ℚ) :=
  projALin s m -
    { toFun := fun z =>
        ∑ c : Fin 2, z (inrB (idxB ⟨0, by omega⟩ c)) • basisA s m (idxA j₀ c)
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }

theorem retractALinModE_basisA {s m : ℕ} (hm : 3 ≤ m) (j₀ : Fin s) (a : Fin (2 * s)) :
    retractALinModE s m hm j₀ (basisA s m a) = basisA s m a := by
  simp only [retractALinModE, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : projALin s m (basisA s m a) = basisA s m a := by
    simp only [projALin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single a]
    · simp [basisA]
    · intro a' _ ha'
      simp [basisA_apply_inlA, ha']
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  have h2 : ∑ c : Fin 2, (basisA s m a) (inrB (idxB ⟨0, by omega⟩ c)) • basisA s m (idxA j₀ c) = 0 := by
    simp
  rw [h1, h2, sub_zero]

theorem retractALinModE_ker_planeE {s m : ℕ} (hm : 3 ≤ m) (j₀ : Fin s) {u : Fin (dimV s m) → ℚ}
    (hu : u ∈ planeE s m j₀) : retractALinModE s m hm j₀ u = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun r x _ hx => by rw [map_smul, hx, smul_zero]) hu
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  have hvec : ∀ c₀ : Fin 2, retractALinModE s m hm j₀ (vecE s m j₀ c₀) = 0 := by
    intro c₀
    simp only [retractALinModE, LinearMap.sub_apply, projALin, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : ∑ a : Fin (2 * s), vecE s m j₀ c₀ (inlA a) • basisA s m a =
        basisA s m (idxA j₀ c₀) := by
      rw [Finset.sum_eq_single (idxA j₀ c₀)]
      · simp [vecE_apply_inlA]
      · intro a _ ha
        rw [vecE_apply_inlA, ite_eq_right_iff.mpr (fun h' => absurd h' ha), zero_smul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h2 : ∑ c : Fin 2, vecE s m j₀ c₀ (inrB (idxB ⟨0, by omega⟩ c)) •
        basisA s m (idxA j₀ c) = basisA s m (idxA j₀ c₀) := by
      rw [Finset.sum_eq_single c₀]
      · rw [vecE_apply_inrB, twistLin_zero_index hm j₀, Pi.single_eq_same, one_smul]
      · intro c _ hc
        rw [vecE_apply_inrB, twistLin_zero_index hm j₀,
          Pi.single_eq_of_ne (M := fun _ => ℚ) hc, zero_smul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [h1, h2, sub_self]
  rcases hx with rfl | rfl
  · exact hvec 0
  · exact hvec 1

/-- Third Vandermonde theorem: `P ∩ (E_{j₀} ∧ L) = ℚ · ω_{E_{j₀}}` for every `j₀ : Fin s`. -/
theorem subspaceP_inf_wedgeWithPlaneE {s m : ℕ} (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m)
    (j₀ : Fin s) :
    subspaceP s m ⊓ wedgeWithL s m (planeE s m j₀) = Submodule.span ℚ {omegaE s m j₀} := by
  have hm3 : 3 ≤ m := by omega
  apply le_antisymm
  · rintro η ⟨hP, hRL⟩
    rcases (mem_subspaceP_iff_sum η).mp hP with ⟨c, rfl⟩
    have hkill : mapWedge2 (quotModELin s m hm3 j₀) (∑ idx : IdxP s m, c idx • genP s m idx) = 0 :=
      mapWedge2_eq_zero_of_wedgeWithL (quotModELin s m hm3 j₀)
        (fun u hu => quotModELin_ker_planeE hm3 j₀ hu) hRL
    rw [map_sum] at hkill
    simp_rw [map_smul] at hkill
    let i1 : Fin m := ⟨1, by omega⟩
    have hi1_ord : i1.1 + 3 ≤ m := by dsimp [i1]; omega
    have hvand : ∀ r : Fin s,
        ∑ h : Fin s,
          (if h = j₀ then
            c (Sum.inr (Sum.inl ⟨0, by omega⟩)) * (tParam j₀) ^ 3 -
              ∑ h' ∈ Finset.univ.erase j₀,
                c (Sum.inr (Sum.inr h')) * (tParam h' - tParam j₀) * (tParam j₀) ^ 2
          else
            c (Sum.inr (Sum.inr h)) * (tParam h - tParam j₀) * (tParam h) ^ 2) *
          (tParam h) ^ r.1 = 0 := by
      intro r
      let ℓ : Fin m := ⟨2 + r.1, by omega⟩
      have hℓ_ord : ℓ.1 + 3 ≤ m := by dsimp [ℓ]; omega
      have hi1_lt : i1 < ℓ := by change 1 < 2 + r.1; omega
      let q := mkPair (idxB i1 0) (idxB ℓ 1) (idxB_lt_of_lt hi1_lt 0 1)
      have hq := congrFun hkill q
      simp only [Pi.zero_apply, Fintype.sum_sum_type, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hq
      have hA0 : ∑ p : PairIdx (2 * s), c (Sum.inl p) *
          mapWedge2 (quotModELin s m hm3 j₀) (genP s m (Sum.inl p)) q = 0 := by
        apply Finset.sum_eq_zero; intro p _
        have h0 : quotModELin s m hm3 j₀ (basisA s m p.1.1) = 0 := by
          ext b
          let ii : Fin m := ⟨b.1 / 2, by omega⟩
          let dd : Fin 2 := ⟨b.1 % 2, by omega⟩
          have hb : b = idxB ii dd := Fin.ext (by dsimp [idxB, ii, dd]; omega)
          rw [hb, quotModELin_apply]
          have hz0 : (fun c0 : Fin 2 => basisA s m p.1.1 (inrB (idxB ⟨0, by omega⟩ c0))) = 0 := by
            ext c0; simp
          rw [hz0, map_zero]; simp
        simp [genP, mapWedge2_wedge2, h0, wedge2]
      have hB_split :
          ∑ i : Fin m, c (Sum.inr (Sum.inl i)) *
            mapWedge2 (quotModELin s m hm3 j₀) (genP s m (Sum.inr (Sum.inl i))) q =
          c (Sum.inr (Sum.inl ⟨0, by omega⟩)) * (tParam j₀) ^ (3 + r.1) := by
        let i0 : Fin m := ⟨0, by omega⟩
        have hi1_nz : i1.1 ≠ 0 := by dsimp [i1]; omega
        have hℓ_nz : ℓ.1 ≠ 0 := by dsimp [ℓ]; omega
        have hi1_ne0 : i1 ≠ i0 := fun h => hi1_nz (congrArg Fin.val h)
        have hℓ_ne0 : ℓ ≠ i0 := fun h => hℓ_nz (congrArg Fin.val h)
        rw [Finset.sum_eq_single i0]
        · simp only [genP, omegaB, mapWedge2_wedge2, wedge2_apply, q, mkPair, quotModELin_apply,
            hi1_nz, hℓ_nz, ↓reduceIte]
          have hz00 : (fun c0 : Fin 2 => vecB s m i0 0 (inrB (idxB i0 c0))) =
              Pi.single (M := fun _ => ℚ) 0 1 := by
            ext c0
            by_cases hc : c0 = 0
            · subst hc; simp [vecB_apply_inrB]
            · rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hc 1]; simp [vecB_apply_inrB, hc]
          have hz01 : (fun c0 : Fin 2 => vecB s m i0 1 (inrB (idxB i0 c0))) =
              Pi.single (M := fun _ => ℚ) 1 1 := by
            ext c0
            by_cases hc : c0 = 1
            · subst hc; simp [vecB_apply_inrB]
            · rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hc 1]; simp [vecB_apply_inrB, hc]
          rw [hz00, hz01]
          simp only [twistLin_ordinary j₀ hi1_ord, twistLin_ordinary j₀ hℓ_ord]
          have h01 : (Pi.single (M := fun _ => ℚ) (0 : Fin 2) (1 : ℚ)) (1 : Fin 2) = 0 :=
            Pi.single_eq_of_ne (M := fun _ => ℚ) (by decide : (1 : Fin 2) ≠ 0) 1
          have h10 : (Pi.single (M := fun _ => ℚ) (1 : Fin 2) (1 : ℚ)) (0 : Fin 2) = 0 :=
            Pi.single_eq_of_ne (M := fun _ => ℚ) (by decide : (0 : Fin 2) ≠ 1) 1
          simp only [vecB_apply_inrB, hi1_ne0, hℓ_ne0, false_and, ↓reduceIte, Pi.smul_apply,
            smul_eq_mul, h01, h10, Pi.single_eq_same, mul_zero, mul_one]
          dsimp [i1, ℓ, i0]
          rw [show 3 + r.1 = 1 + (2 + r.1) by omega, pow_add]
          ring
        · intro i _ hi
          simp only [genP, omegaB, mapWedge2_wedge2, wedge2_apply, q, mkPair, quotModELin_apply,
            hi1_nz, hℓ_nz, ↓reduceIte]
          have hz_zero : ∀ c1 : Fin 2,
              (fun c0 : Fin 2 => vecB s m i c1 (inrB (idxB i0 c0))) = 0 := by
            intro c1; ext c0; simp [vecB_apply_inrB, hi.symm]
          rw [hz_zero 0, hz_zero 1, map_zero]
          have hi1_ne_ℓ : i1 ≠ ℓ := ne_of_lt hi1_lt
          by_cases hii1 : i = i1
          · subst hii1; simp [vecB_apply_inrB, hi1_ne_ℓ.symm]
          · have hi1i : i1 ≠ i := fun h => hii1 h.symm
            simp [vecB_apply_inrB, hi1i]
        · intro hmem; exact absurd (Finset.mem_univ i0) hmem
      have hE_term : ∀ h : Fin s,
          mapWedge2 (quotModELin s m hm3 j₀) (genP s m (Sum.inr (Sum.inr h))) q =
            (tParam h - tParam j₀) * ((tParam h) ^ (2 + r.1) - (tParam j₀) ^ (2 + r.1)) := by
        intro h
        have hi1_nz : i1.1 ≠ 0 := by dsimp [i1]; omega
        have hℓ_nz : ℓ.1 ≠ 0 := by dsimp [ℓ]; omega
        simp only [genP, omegaE, mapWedge2_wedge2, wedge2_apply, q, mkPair, quotModELin_apply,
          hi1_nz, hℓ_nz, ↓reduceIte]
        simp only [vecE_apply_inrB, twistLin_zero_index hm3 h,
          twistLin_ordinary h (i := i1) hi1_ord, twistLin_ordinary j₀ (i := i1) hi1_ord,
          twistLin_ordinary h (i := ℓ) hℓ_ord, twistLin_ordinary j₀ (i := ℓ) hℓ_ord]
        have h01 : (Pi.single (M := fun _ => ℚ) (0 : Fin 2) (1 : ℚ)) (1 : Fin 2) = 0 :=
          Pi.single_eq_of_ne (M := fun _ => ℚ) (by decide : (1 : Fin 2) ≠ 0) 1
        have h10 : (Pi.single (M := fun _ => ℚ) (1 : Fin 2) (1 : ℚ)) (0 : Fin 2) = 0 :=
          Pi.single_eq_of_ne (M := fun _ => ℚ) (by decide : (0 : Fin 2) ≠ 1) 1
        simp only [Pi.smul_apply, smul_eq_mul, h01, h10, Pi.single_eq_same, mul_zero, mul_one,
          sub_zero]
        dsimp [i1, ℓ]
        ring
      rw [hA0, zero_add, hB_split] at hq
      simp_rw [hE_term] at hq
      rw [← hq]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      simp only [↓reduceIte, sub_self, mul_zero]
      have herase :
          ∑ x ∈ Finset.univ.erase j₀,
            (if x = j₀ then
              c (Sum.inr (Sum.inl ⟨0, by omega⟩)) * tParam j₀ ^ 3 -
                ∑ h' ∈ Finset.univ.erase j₀,
                  c (Sum.inr (Sum.inr h')) * (tParam h' - tParam j₀) * tParam j₀ ^ 2
            else c (Sum.inr (Sum.inr x)) * (tParam x - tParam j₀) * tParam x ^ 2) *
              tParam x ^ r.1 =
          ∑ x ∈ Finset.univ.erase j₀,
            c (Sum.inr (Sum.inr x)) * (tParam x - tParam j₀) * tParam x ^ (2 + r.1) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [ite_eq_right_iff.mpr (fun h' => absurd h' (Finset.mem_erase.mp hx).1), pow_add]
        ring
      rw [herase, sub_mul, Finset.sum_mul]
      have herase2 :
          ∑ x ∈ Finset.univ.erase j₀,
            c (Sum.inr (Sum.inr x)) * (tParam x - tParam j₀) * tParam j₀ ^ 2 * tParam j₀ ^ r.1 =
          ∑ x ∈ Finset.univ.erase j₀,
            c (Sum.inr (Sum.inr x)) * (tParam x - tParam j₀) * tParam j₀ ^ (2 + r.1) := by
        refine Finset.sum_congr rfl fun x _ => by rw [pow_add]; ring
      rw [herase2, show c (Sum.inr (Sum.inl ⟨0, by omega⟩)) * tParam j₀ ^ 3 * tParam j₀ ^ r.1 =
          c (Sum.inr (Sum.inl ⟨0, by omega⟩)) * tParam j₀ ^ (3 + r.1) by rw [pow_add]; ring]
      have hcomb :
          ∑ x ∈ Finset.univ.erase j₀,
            c (Sum.inr (Sum.inr x)) * ((tParam x - tParam j₀) * (tParam x ^ (2 + r.1) - tParam j₀ ^ (2 + r.1))) =
          (∑ x ∈ Finset.univ.erase j₀,
            c (Sum.inr (Sum.inr x)) * (tParam x - tParam j₀) * tParam x ^ (2 + r.1)) -
          (∑ x ∈ Finset.univ.erase j₀,
            c (Sum.inr (Sum.inr x)) * (tParam x - tParam j₀) * tParam j₀ ^ (2 + r.1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hcomb]
      ring
    have hv0 := vandermonde_eq_zero tParam_injective hvand
    have hE : ∀ h : Fin s, h ≠ j₀ → c (Sum.inr (Sum.inr h)) = 0 := by
      intro h hh
      have hh0 := hv0 h
      rw [ite_eq_right_iff.mpr (fun h' => absurd h' hh)] at hh0
      have hsub : tParam h - tParam j₀ ≠ 0 :=
        sub_ne_zero.mpr (fun heq => hh (tParam_injective heq))
      have hpow : (tParam h) ^ 2 ≠ 0 := pow_ne_zero 2 (tParam_ne_zero h)
      have h1 := (mul_eq_zero.mp hh0).resolve_right hpow
      exact (mul_eq_zero.mp h1).resolve_right hsub
    have hB0_zero : c (Sum.inr (Sum.inl ⟨0, by omega⟩)) = 0 := by
      have hj0 := hv0 j₀
      simp only [↓reduceIte] at hj0
      have hsum0 : ∑ h' ∈ Finset.univ.erase j₀,
          c (Sum.inr (Sum.inr h')) * (tParam h' - tParam j₀) * tParam j₀ ^ 2 = 0 := by
        apply Finset.sum_eq_zero; intro h' hh'
        rw [hE h' (Finset.mem_erase.mp hh').1, zero_mul, zero_mul]
      rw [hsum0, sub_zero] at hj0
      exact (mul_eq_zero.mp hj0).resolve_right (pow_ne_zero 3 (tParam_ne_zero j₀))
    have hB_other : ∀ i : Fin m, c (Sum.inr (Sum.inl i)) = 0 := by
      intro i
      by_cases hi0 : i.1 = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this]; exact hB0_zero
      · let i0 : Fin m := ⟨0, by omega⟩
        have hi_ne0 : i ≠ i0 := fun h => hi0 (congrArg Fin.val h)
        let q := mkPair (idxB i 0) (idxB i 1) (idxB_zero_lt_one i)
        have hq := congrFun hkill q
        simp only [Pi.zero_apply, Fintype.sum_sum_type, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] at hq
        have hA0 : ∑ p : PairIdx (2 * s), c (Sum.inl p) *
            mapWedge2 (quotModELin s m hm3 j₀) (genP s m (Sum.inl p)) q = 0 := by
          apply Finset.sum_eq_zero; intro p _
          have h0 : quotModELin s m hm3 j₀ (basisA s m p.1.1) = 0 := by
            ext b
            let ii : Fin m := ⟨b.1 / 2, by omega⟩
            let dd : Fin 2 := ⟨b.1 % 2, by omega⟩
            have hb : b = idxB ii dd := Fin.ext (by dsimp [idxB, ii, dd]; omega)
            rw [hb, quotModELin_apply]
            have hz0 : (fun c0 : Fin 2 => basisA s m p.1.1 (inrB (idxB ⟨0, by omega⟩ c0))) = 0 := by
              ext c0; simp
            rw [hz0, map_zero]; simp
          simp [genP, mapWedge2_wedge2, h0, wedge2]
        have hE0 : ∑ h : Fin s, c (Sum.inr (Sum.inr h)) *
            mapWedge2 (quotModELin s m hm3 j₀) (genP s m (Sum.inr (Sum.inr h))) q = 0 := by
          apply Finset.sum_eq_zero; intro h _
          by_cases hhj : h = j₀
          · subst hhj
            have h0 : quotModELin s m hm3 h (vecE s m h 0) = 0 :=
              quotModELin_ker_planeE hm3 h (Submodule.subset_span (by simp))
            simp [genP, omegaE, mapWedge2_wedge2, h0, wedge2]
          · rw [hE h hhj, zero_mul]
        rw [hA0, hE0, zero_add, add_zero, Finset.sum_eq_single i] at hq
        · simp only [genP, omegaB, mapWedge2_wedge2, wedge2_apply, q, mkPair, quotModELin_apply,
            hi0, ↓reduceIte] at hq
          have hz_zero : ∀ c1 : Fin 2,
              (fun c0 : Fin 2 => vecB s m i c1 (inrB (idxB i0 c0))) = 0 := by
            intro c1; ext c0; simp [vecB_apply_inrB, hi_ne0.symm]
          change c (Sum.inr (Sum.inl i)) *
            ((vecB s m i 0 (inrB (idxB i 0)) - twistLin s m j₀ i (fun c0 => vecB s m i 0 (inrB (idxB i0 c0))) 0) *
             (vecB s m i 1 (inrB (idxB i 1)) - twistLin s m j₀ i (fun c0 => vecB s m i 1 (inrB (idxB i0 c0))) 1) -
             (vecB s m i 0 (inrB (idxB i 1)) - twistLin s m j₀ i (fun c0 => vecB s m i 0 (inrB (idxB i0 c0))) 1) *
             (vecB s m i 1 (inrB (idxB i 0)) - twistLin s m j₀ i (fun c0 => vecB s m i 1 (inrB (idxB i0 c0))) 0)) = 0 at hq
          rw [hz_zero 0, hz_zero 1, map_zero] at hq
          simp [vecB_apply_inrB] at hq
          exact hq
        · intro i' _ hi'
          by_cases hi'0 : i'.1 = 0
          · have : i' = ⟨0, by omega⟩ := Fin.ext hi'0
            rw [this, hB0_zero, zero_mul]
          · have hi'_ne0 : i' ≠ i0 := fun h => hi'0 (congrArg Fin.val h)
            have hii' : i ≠ i' := hi'.symm
            simp only [genP, omegaB, mapWedge2_wedge2, wedge2_apply, q, mkPair, quotModELin_apply,
              hi0, ↓reduceIte]
            have hz_zero : ∀ c1 : Fin 2,
                (fun c0 : Fin 2 => vecB s m i' c1 (inrB (idxB i0 c0))) = 0 := by
              intro c1; ext c0; simp [vecB_apply_inrB, hi'_ne0.symm]
            change c (Sum.inr (Sum.inl i')) *
              ((vecB s m i' 0 (inrB (idxB i 0)) - twistLin s m j₀ i (fun c0 => vecB s m i' 0 (inrB (idxB i0 c0))) 0) *
               (vecB s m i' 1 (inrB (idxB i 1)) - twistLin s m j₀ i (fun c0 => vecB s m i' 1 (inrB (idxB i0 c0))) 1) -
               (vecB s m i' 0 (inrB (idxB i 1)) - twistLin s m j₀ i (fun c0 => vecB s m i' 0 (inrB (idxB i0 c0))) 1) *
               (vecB s m i' 1 (inrB (idxB i 0)) - twistLin s m j₀ i (fun c0 => vecB s m i' 1 (inrB (idxB i0 c0))) 0)) = 0
            rw [hz_zero 0, hz_zero 1, map_zero]
            simp [vecB_apply_inrB, hii']
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
    -- Finally kill `Λ² A` coefficients using `retractALinModE`!
    have hdiff_eq :
        (∑ idx : IdxP s m, c idx • genP s m idx) - c (Sum.inr (Sum.inr j₀)) • omegaE s m j₀ =
          ∑ p : PairIdx (2 * s), c (Sum.inl p) • genP s m (Sum.inl p) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hB_sum : ∑ i : Fin m, c (Sum.inr (Sum.inl i)) • genP s m (Sum.inr (Sum.inl i)) = 0 := by
        simp [hB_other]
      have hE_sum : ∑ j : Fin s, c (Sum.inr (Sum.inr j)) • genP s m (Sum.inr (Sum.inr j)) =
          c (Sum.inr (Sum.inr j₀)) • omegaE s m j₀ := by
        rw [Finset.sum_eq_single j₀]
        · rfl
        · intro j _ hj; rw [hE j hj, zero_smul]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      rw [hB_sum, hE_sum, zero_add, add_sub_cancel_right]
    have hA_kill :
        mapWedge2 (retractALinModE s m hm3 j₀)
          ((∑ idx : IdxP s m, c idx • genP s m idx) - c (Sum.inr (Sum.inr j₀)) • omegaE s m j₀) = 0 := by
      have hmem_diff :
          (∑ idx : IdxP s m, c idx • genP s m idx) - c (Sum.inr (Sum.inr j₀)) • omegaE s m j₀ ∈
            wedgeWithL s m (planeE s m j₀) := by
        refine Submodule.sub_mem _ hRL (Submodule.smul_mem _ _ ?_)
        exact Submodule.subset_span ⟨vecE s m j₀ 0, Submodule.subset_span (by simp),
          vecE s m j₀ 1, rfl⟩
      exact mapWedge2_eq_zero_of_wedgeWithL (retractALinModE s m hm3 j₀)
        (fun u hu => retractALinModE_ker_planeE hm3 j₀ hu) hmem_diff
    rw [hdiff_eq] at hA_kill
    have hA_id :
        mapWedge2 (retractALinModE s m hm3 j₀)
          (∑ p : PairIdx (2 * s), c (Sum.inl p) • genP s m (Sum.inl p)) =
          ∑ p : PairIdx (2 * s), c (Sum.inl p) • genP s m (Sum.inl p) := by
      simp only [map_sum, map_smul, genP, mapWedge2_wedge2, retractALinModE_basisA]
    rw [hA_id] at hA_kill
    have hfinal :
        (∑ idx : IdxP s m, c idx • genP s m idx) = c (Sum.inr (Sum.inr j₀)) • omegaE s m j₀ :=
      sub_eq_zero.mp (hdiff_eq.trans hA_kill)
    rw [hfinal]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · refine le_inf ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ rfl
      exact Submodule.subset_span ⟨Sum.inr (Sum.inr j₀), rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ rfl
      exact Submodule.subset_span ⟨vecE s m j₀ 0, Submodule.subset_span (by simp),
        vecE s m j₀ 1, rfl⟩

/-- Contraction invariance helper: if `φ₀ u₀ = 1, φ₀ u₁ = 0, φ₁ u₀ = 0, φ₁ u₁ = 1` and
`D^(2)(u₀ ∧ u₁) ∈ ℚ · (u₀ ∧ u₁)`, then `D` preserves `span_ℚ {u₀, u₁}`. -/
theorem plane_invariant_of_wedgeDeriv {N : ℕ}
    (D : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ))
    {u₀ u₁ : Fin N → ℚ} {φ₀ φ₁ : (Fin N → ℚ) →ₗ[ℚ] ℚ}
    (h00 : φ₀ u₀ = 1) (h01 : φ₀ u₁ = 0) (h10 : φ₁ u₀ = 0) (h11 : φ₁ u₁ = 1)
    (hmem : wedgeDeriv D (wedge2 u₀ u₁) ∈ Submodule.span ℚ {wedge2 u₀ u₁}) :
    D u₀ ∈ Submodule.span ℚ {u₀, u₁} ∧ D u₁ ∈ Submodule.span ℚ {u₀, u₁} := by
  rw [Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨r, hr⟩
  rw [wedgeDeriv_wedge2] at hr
  have hc0 := congrArg (contractWedge2 φ₀) hr.symm
  simp only [map_add, map_smul, contractWedge2_wedge2, h00, h01, one_smul, zero_smul,
    sub_zero] at hc0
  have hu1 : D u₁ = φ₀ (D u₁) • u₀ + (r - φ₀ (D u₀)) • u₁ := by
    ext k
    have hk := congrFun hc0 k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    linarith
  have hc1 := congrArg (contractWedge2 φ₁) hr.symm
  simp only [map_add, map_smul, contractWedge2_wedge2, h10, h11, one_smul, zero_smul,
    zero_sub] at hc1
  have hu0 : D u₀ = (r - φ₁ (D u₁)) • u₀ + φ₁ (D u₀) • u₁ := by
    ext k
    have hk := congrFun hc1 k
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    linarith
  have hmem0 : u₀ ∈ Submodule.span ℚ ({u₀, u₁} : Set (Fin N → ℚ)) :=
    Submodule.subset_span (by simp)
  have hmem1 : u₁ ∈ Submodule.span ℚ ({u₀, u₁} : Set (Fin N → ℚ)) :=
    Submodule.subset_span (by simp)
  exact ⟨hu0 ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ hmem0) (Submodule.smul_mem _ _ hmem1),
         hu1 ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ hmem0) (Submodule.smul_mem _ _ hmem1)⟩

theorem basis_decomp_L {s m : ℕ} (z : Fin (dimV s m) → ℚ) :
    z = (∑ a : Fin (2 * s), z (inlA a) • basisA s m a) +
        ∑ i : Fin m, ∑ c : Fin 2, z (inrB (idxB i c)) • vecB s m i c := by
  ext k
  by_cases hk : k.1 < 2 * s
  · let a₀ : Fin (2 * s) := ⟨k.1, hk⟩
    have hka : k = inlA a₀ := Fin.ext rfl
    rw [hka]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecB_apply_inlA,
      mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single a₀]
    · simp [basisA_apply_inlA]
    · intro a _ ha; simp [basisA_apply_inlA, ha.symm]
    · intro hmem; exact absurd (Finset.mem_univ a₀) hmem
  · have hk_lt : k.1 < 2 * s + 2 * m := k.2
    let b₀ : Fin (2 * m) := ⟨k.1 - 2 * s, by omega⟩
    let i₀ : Fin m := ⟨b₀.1 / 2, by omega⟩
    let c₀ : Fin 2 := ⟨b₀.1 % 2, by omega⟩
    have hkb : k = inrB (idxB i₀ c₀) := Fin.ext (by dsimp [inrB, idxB, i₀, c₀, b₀]; omega)
    rw [hkb]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisA_apply_inrB,
      mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single c₀]
      · simp [vecB_apply_inrB]
      · intro c _ hc; simp [vecB_apply_inrB, hc.symm]
      · intro hmem; exact absurd (Finset.mem_univ c₀) hmem
    · intro i _ hi
      apply Finset.sum_eq_zero; intro c _
      simp [vecB_apply_inrB, hi.symm]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

/-- **Scalar Infinitesimal Stabilizer Theorem**:
For all `s ≥ 2` and `m ≥ 2 * s + 3`, every `ℚ`-linear endomorphism `D : L →ₗ[ℚ] L` whose exterior
derivation `D^(2)` preserves `P ⊆ Λ² L` is a scalar multiple of the identity map. -/
theorem stabilizer_of_subspaceP_eq_scalar {s m : ℕ} (hs : 2 ≤ s) (hm : 2 * s + 3 ≤ m)
    (D : (Fin (dimV s m) → ℚ) →ₗ[ℚ] (Fin (dimV s m) → ℚ))
    (hstab : ∀ η ∈ subspaceP s m, wedgeDeriv D η ∈ subspaceP s m) :
    ∃ c : ℚ, D = c • LinearMap.id := by
  -- 1. `D(A) ⊆ A`
  have hDA : ∀ a : Fin (2 * s), D (basisA s m a) ∈ subspaceA s m := by
    intro a
    have h2s : 2 ≤ 2 * s := by omega
    let a' : Fin (2 * s) := if a.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have ha'_ne : a' ≠ a := by
      intro h; have hv := congrArg Fin.val h
      by_cases h0 : a.1 = 0
      · simp [a', h0] at hv
      · simp [a', h0] at hv; omega
    let η := wedge2 (basisA s m a') (basisA s m a)
    have hηP : η ∈ subspaceP s m := by
      rcases lt_trichotomy a' a with hlt | hEq | hgt
      · exact Submodule.subset_span ⟨Sum.inl (mkPair a' a hlt), rfl⟩
      · exact absurd hEq ha'_ne
      · have hswap : η = -genP s m (Sum.inl (mkPair a a' hgt)) := by
          dsimp [η, genP]; exact wedge2_swap _ _
        rw [hswap]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨Sum.inl (mkPair a a' hgt), rfl⟩)
    have hDη_P : wedgeDeriv D η ∈ subspaceP s m := hstab η hηP
    have hDη_AL : wedgeDeriv D η ∈ wedgeWithL s m (subspaceA s m) := by
      dsimp [η]
      rw [wedgeDeriv_wedge2, wedge2_swap (basisA s m a) (D (basisA s m a'))]
      refine Submodule.add_mem _ (Submodule.neg_mem _ ?_) ?_
      · exact Submodule.subset_span ⟨basisA s m a, basisA_mem_subspaceA s m a,
          D (basisA s m a'), rfl⟩
      · exact Submodule.subset_span ⟨basisA s m a', basisA_mem_subspaceA s m a',
          D (basisA s m a), rfl⟩
    have hDη_A2 : wedgeDeriv D η ∈ wedge2SubspaceA s m := by
      rw [← subspaceP_inf_wedgeWithA_eq_wedge2A hs hm]
      exact ⟨hDη_P, hDη_AL⟩
    have hcontract_A : ∀ ξ ∈ wedge2SubspaceA s m,
        contractWedge2 (coordLin (inlA a')) ξ ∈ subspaceA s m := by
      intro ξ hξ
      refine Submodule.span_induction ?_ (by rw [map_zero]; exact (subspaceA s m).zero_mem)
        (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun r x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hξ
      rintro _ ⟨p, rfl⟩
      rw [contractWedge2_wedge2]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (basisA_mem_subspaceA s m p.1.2))
        (Submodule.smul_mem _ _ (basisA_mem_subspaceA s m p.1.1))
    have hc := hcontract_A (wedgeDeriv D η) hDη_A2
    dsimp [η] at hc
    rw [wedgeDeriv_wedge2, map_add, contractWedge2_wedge2, contractWedge2_wedge2] at hc
    have h1 : coordLin (inlA a') (basisA s m a') = 1 := by
      simp [coordLin, basisA_apply_inlA]
    have h0 : coordLin (inlA a') (basisA s m a) = 0 := by
      simp [coordLin, basisA_apply_inlA, ha'_ne]
    rw [h1, h0, zero_smul, sub_zero, one_smul] at hc
    intro b
    have hcb := hc b
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisA_apply_inrB,
      mul_zero, zero_add, sub_zero] at hcb
    exact hcb
  -- 2. `D(B_i) ⊆ B_i` for every `i : Fin m`
  have hDB : ∀ (i : Fin m) (c : Fin 2), D (vecB s m i c) ∈ planeB s m i := by
    intro i
    have hmemP : wedgeDeriv D (omegaB s m i) ∈ subspaceP s m :=
      hstab (omegaB s m i) (Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩)
    have hmemRL : wedgeDeriv D (omegaB s m i) ∈ wedgeWithL s m (planeB s m i) := by
      unfold omegaB
      rw [wedgeDeriv_wedge2, wedge2_swap (vecB s m i 1) (D (vecB s m i 0))]
      refine Submodule.add_mem _ (Submodule.neg_mem _ ?_) ?_
      · exact Submodule.subset_span ⟨vecB s m i 1, Submodule.subset_span (by simp), _, rfl⟩
      · exact Submodule.subset_span ⟨vecB s m i 0, Submodule.subset_span (by simp), _, rfl⟩
    have hspan : wedgeDeriv D (omegaB s m i) ∈ Submodule.span ℚ {omegaB s m i} := by
      rw [← subspaceP_inf_wedgeWithPlaneB hs hm i]
      exact ⟨hmemP, hmemRL⟩
    have hinv := plane_invariant_of_wedgeDeriv D
      (u₀ := vecB s m i 0) (u₁ := vecB s m i 1)
      (φ₀ := coordLin (inrB (idxB i 0))) (φ₁ := coordLin (inrB (idxB i 1)))
      (by simp [coordLin, vecB_apply_inrB])
      (by simp [coordLin, vecB_apply_inrB])
      (by simp [coordLin, vecB_apply_inrB])
      (by simp [coordLin, vecB_apply_inrB])
      hspan
    intro c
    fin_cases c
    · exact hinv.1
    · exact hinv.2
  -- 3. `D(E_j) ⊆ E_j` for every `j : Fin s`
  have hDE : ∀ (j : Fin s) (c : Fin 2), D (vecE s m j c) ∈ planeE s m j := by
    intro j
    have hmemP : wedgeDeriv D (omegaE s m j) ∈ subspaceP s m :=
      hstab (omegaE s m j) (Submodule.subset_span ⟨Sum.inr (Sum.inr j), rfl⟩)
    have hmemRL : wedgeDeriv D (omegaE s m j) ∈ wedgeWithL s m (planeE s m j) := by
      unfold omegaE
      rw [wedgeDeriv_wedge2, wedge2_swap (vecE s m j 1) (D (vecE s m j 0))]
      refine Submodule.add_mem _ (Submodule.neg_mem _ ?_) ?_
      · exact Submodule.subset_span ⟨vecE s m j 1, Submodule.subset_span (by simp), _, rfl⟩
      · exact Submodule.subset_span ⟨vecE s m j 0, Submodule.subset_span (by simp), _, rfl⟩
    have hspan : wedgeDeriv D (omegaE s m j) ∈ Submodule.span ℚ {omegaE s m j} := by
      rw [← subspaceP_inf_wedgeWithPlaneE hs hm j]
      exact ⟨hmemP, hmemRL⟩
    have hinv := plane_invariant_of_wedgeDeriv D
      (u₀ := vecE s m j 0) (u₁ := vecE s m j 1)
      (φ₀ := coordLin (inlA (idxA j 0))) (φ₁ := coordLin (inlA (idxA j 1)))
      (by simp [coordLin, vecE_apply_inlA])
      (by
        simp only [coordLin, LinearMap.proj_apply, vecE_apply_inlA]
        exact ite_eq_right_iff.mpr (fun h => absurd (idxA_inj h).2 (by decide)))
      (by
        simp only [coordLin, LinearMap.proj_apply, vecE_apply_inlA]
        exact ite_eq_right_iff.mpr (fun h => absurd (idxA_inj h).2 (by decide)))
      (by simp [coordLin, vecE_apply_inlA])
      hspan
    intro c
    rcases c with ⟨_ | _ | n, hn⟩
    · exact hinv.1
    · exact hinv.2
    · omega
  -- 4. Block action of `D` on `B_i`: `C_i : ℚ² → ℚ²`
  let blockB : Fin m → (Fin 2 → ℚ) → (Fin 2 → ℚ) := fun i x d =>
    D (x 0 • vecB s m i 0 + x 1 • vecB s m i 1) (inrB (idxB i d))
  have hplaneB_vanish : ∀ (i i' : Fin m), i' ≠ i → ∀ u ∈ planeB s m i', ∀ d : Fin 2,
      u (inrB (idxB i d)) = 0 := by
    intro i i' hi' u hu
    refine Submodule.span_induction ?_ (fun _ => rfl)
      (fun x y _ _ hx hy d => by simp [hx d, hy d])
      (fun r x _ hx d => by simp [hx d]) hu
    intro x hx d
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [vecB_apply_inrB, hi'.symm]
  have hD_inrB : ∀ (z : Fin (dimV s m) → ℚ) (i : Fin m) (d : Fin 2),
      D z (inrB (idxB i d)) = blockB i (fun c => z (inrB (idxB i c))) d := by
    intro z i d
    conv_lhs => rw [basis_decomp_L z]
    simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    have hA0 : ∑ a : Fin (2 * s), z (inlA a) * D (basisA s m a) (inrB (idxB i d)) = 0 := by
      apply Finset.sum_eq_zero; intro a _
      rw [hDA a (idxB i d), mul_zero]
    rw [hA0, zero_add, Finset.sum_eq_single i]
    · simp only [blockB, Fin.sum_univ_two, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    · intro i' _ hi'
      apply Finset.sum_eq_zero; intro c _
      rw [hplaneB_vanish i i' hi' _ (hDB i' c) d, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  -- Express `u ∈ planeE s m j` explicitly as a linear combination of `vecE j 0` and `vecE j 1`:
  have hmem_planeE : ∀ (j : Fin s) {u : Fin (dimV s m) → ℚ}, u ∈ planeE s m j →
      u = u (inlA (idxA j 0)) • vecE s m j 0 + u (inlA (idxA j 1)) • vecE s m j 1 := by
    intro j u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by
        conv_lhs => rw [hx, hy]
        simp only [Pi.add_apply, add_smul]
        abel)
      (fun r x _ hx => by
        conv_lhs => rw [hx]
        simp only [Pi.smul_apply, smul_eq_mul, smul_add, mul_smul]) hu
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have h01 : idxA j 0 ≠ idxA j 1 := fun h => absurd (idxA_inj h).2 (by decide)
    rcases hx with rfl | rfl
    · simp [vecE_apply_inlA, h01.symm]
    · simp [vecE_apply_inlA, h01]
  have hm3 : 3 ≤ m := by omega
  let i0 : Fin m := ⟨0, by omega⟩
  -- Intertwining relation between `blockB i`, `blockB i0`, and `twistLin s m j i`:
  have hintertwine : ∀ (j : Fin s) (i : Fin m) (c₀ d : Fin 2),
      blockB i (twistLin s m j i (Pi.single (M := fun _ => ℚ) c₀ 1)) d =
        twistLin s m j i (blockB i0 (Pi.single (M := fun _ => ℚ) c₀ 1)) d := by
    intro j i c₀ d
    have hEqE := hmem_planeE j (hDE j c₀)
    let α0 := D (vecE s m j c₀) (inlA (idxA j 0))
    let α1 := D (vecE s m j c₀) (inlA (idxA j 1))
    have hval_i : ∀ (i' : Fin m) (d' : Fin 2),
        blockB i' (twistLin s m j i' (Pi.single (M := fun _ => ℚ) c₀ 1)) d' =
          twistLin s m j i' (fun c => if c.1 = 0 then α0 else α1) d' := by
      intro i' d'
      have lhs_eq : D (vecE s m j c₀) (inrB (idxB i' d')) =
          blockB i' (twistLin s m j i' (Pi.single (M := fun _ => ℚ) c₀ 1)) d' := by
        rw [hD_inrB]
        have hfn : (fun c => vecE s m j c₀ (inrB (idxB i' c))) =
            twistLin s m j i' (Pi.single (M := fun _ => ℚ) c₀ 1) := by
          ext c; exact vecE_apply_inrB j c₀ i' c
        rw [hfn]
      rw [← lhs_eq]
      conv_lhs => rw [hEqE]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecE_apply_inrB]
      have hlin : (fun c : Fin 2 => if c.1 = 0 then α0 else α1) =
          α0 • Pi.single (M := fun _ => ℚ) 0 1 + α1 • Pi.single (M := fun _ => ℚ) 1 1 := by
        ext ⟨_ | _ | n, hn⟩
        · simp [Pi.single_eq_same]
        · simp [Pi.single_eq_same]
        · omega
      rw [hlin, map_add, map_smul, map_smul]
      rfl
    have h_at_0 : blockB i0 (Pi.single (M := fun _ => ℚ) c₀ 1) =
        fun c => if c.1 = 0 then α0 else α1 := by
      ext c
      have h0 := hval_i i0 c
      rw [twistLin_zero_index hm3 j, twistLin_zero_index hm3 j] at h0
      exact h0
    rw [hval_i i d, h_at_0]
  -- 5. Using `j = 0` (`t_0 = 1`), `blockB i = blockB i0` for all `i`!
  let j0 : Fin s := ⟨0, by omega⟩
  have hblock_eq : ∀ (i : Fin m) (c₀ d : Fin 2),
      blockB i (Pi.single (M := fun _ => ℚ) c₀ 1) d =
        blockB i0 (Pi.single (M := fun _ => ℚ) c₀ 1) d := by
    intro i c₀ d
    have h0 := hintertwine j0 i c₀ d
    rw [twistLin_j_zero j0 rfl i, twistLin_j_zero j0 rfl i] at h0
    exact h0
  -- 6. Using `j = 1` at `i = m - 2` (diagonal twist) and `i = m - 1` (shear twist),
  -- `blockB i0` is scalar `λ I₂`!
  let j1 : Fin s := ⟨1, by omega⟩
  let im2 : Fin m := ⟨m - 2, by omega⟩
  let im1 : Fin m := ⟨m - 1, by omega⟩
  let e0 : Fin 2 → ℚ := Pi.single (M := fun _ => ℚ) 0 1
  let e1 : Fin 2 → ℚ := Pi.single (M := fun _ => ℚ) 1 1
  have he0_0 : e0 0 = 1 := Pi.single_eq_same 0 1
  have he0_1 : e0 1 = 0 := Pi.single_eq_of_ne (M := fun _ => ℚ) (by decide : (1 : Fin 2) ≠ 0) 1
  have he1_0 : e1 0 = 0 := Pi.single_eq_of_ne (M := fun _ => ℚ) (by decide : (0 : Fin 2) ≠ 1) 1
  have he1_1 : e1 1 = 1 := Pi.single_eq_same 1 1
  have hblock_lin_all : ∀ (i : Fin m) (x : Fin 2 → ℚ) (d : Fin 2),
      blockB i x d = x 0 * blockB i e0 d + x 1 * blockB i e1 d := by
    intro i x d
    have h0 : e0 0 • vecB s m i 0 + e0 1 • vecB s m i 1 = vecB s m i 0 := by
      rw [he0_0, he0_1]; simp
    have h1 : e1 0 • vecB s m i 0 + e1 1 • vecB s m i 1 = vecB s m i 1 := by
      rw [he1_0, he1_1]; simp
    dsimp [blockB]
    rw [h0, h1]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hblock_lin : ∀ (x : Fin 2 → ℚ) (d : Fin 2),
      blockB i0 x d = x 0 * blockB i0 e0 d + x 1 * blockB i0 e1 d :=
    hblock_lin_all i0
  have hblock_eq_all : ∀ i : Fin m, blockB i = blockB i0 := by
    intro i; ext x d
    rw [hblock_lin_all i, hblock_lin_all i0, hblock_eq i 0 d, hblock_eq i 1 d]
  have hpow2_m2 : (2 : ℚ) ^ (m - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow2_m1 : (2 : ℚ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  -- Off-diagonal `blockB i0 e0 1 = 0`:
  have hoff1 : blockB i0 e0 1 = 0 := by
    have h := hintertwine j1 im2 0 1
    have hT_e0 : twistLin s m j1 im2 e0 = (2 : ℚ) ^ (m - 2) • e0 := by
      ext ⟨_ | _ | n, hn⟩
      · simp [twistLin, j1, im2, he0_0]
      · simp [twistLin, j1, im2, he0_1]
      · omega
    change blockB im2 (twistLin s m j1 im2 e0) 1 = twistLin s m j1 im2 (blockB i0 e0) 1 at h
    rw [hblock_eq_all im2, hT_e0, hblock_lin] at h
    have hrhs : twistLin s m j1 im2 (blockB i0 e0) 1 = (2 : ℚ) ^ (m - 2) * (2 * blockB i0 e0 1) := by
      simp [twistLin, j1, im2]
    rw [hrhs] at h
    simp only [Pi.smul_apply, smul_eq_mul, he0_0, he0_1, mul_one, mul_zero] at h
    have hdiff : (2 : ℚ) ^ (m - 2) * blockB i0 e0 1 = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left hpow2_m2
  -- Off-diagonal `blockB i0 e1 0 = 0`:
  have hoff2 : blockB i0 e1 0 = 0 := by
    have h := hintertwine j1 im2 1 0
    have hT_e1 : twistLin s m j1 im2 e1 = ((2 : ℚ) ^ (m - 2) * 2) • e1 := by
      ext ⟨_ | _ | n, hn⟩
      · simp [twistLin, j1, im2, he1_0]
      · simp [twistLin, j1, im2, he1_1]
      · omega
    change blockB im2 (twistLin s m j1 im2 e1) 0 = twistLin s m j1 im2 (blockB i0 e1) 0 at h
    rw [hblock_eq_all im2, hT_e1, hblock_lin] at h
    have hrhs : twistLin s m j1 im2 (blockB i0 e1) 0 = (2 : ℚ) ^ (m - 2) * blockB i0 e1 0 := by
      simp [twistLin, j1, im2]
    rw [hrhs] at h
    simp only [Pi.smul_apply, smul_eq_mul, he1_0, he1_1, mul_zero, mul_one] at h
    have hdiff : (2 : ℚ) ^ (m - 2) * blockB i0 e1 0 = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left hpow2_m2
  -- Diagonal equality `blockB i0 e0 0 = blockB i0 e1 1` from shear at `i = m - 1`:
  have hdiag_eq : blockB i0 e0 0 = blockB i0 e1 1 := by
    have h := hintertwine j1 im1 1 0
    have hne_m1_m2 : m - 1 ≠ m - 2 := by omega
    have hT_e1 : twistLin s m j1 im1 e1 = (2 : ℚ) ^ (m - 1) • (e0 + e1) := by
      ext ⟨_ | _ | n, hn⟩
      · simp [twistLin, j1, im1, hne_m1_m2, he0_0, he1_0, he1_1]
      · simp [twistLin, j1, im1, hne_m1_m2, he0_1, he1_1]
      · omega
    change blockB im1 (twistLin s m j1 im1 e1) 0 = twistLin s m j1 im1 (blockB i0 e1) 0 at h
    rw [hblock_eq_all im1, hT_e1, hblock_lin] at h
    have hrhs : twistLin s m j1 im1 (blockB i0 e1) 0 =
        (2 : ℚ) ^ (m - 1) * (blockB i0 e1 0 + blockB i0 e1 1) := by
      simp [twistLin, j1, im1, hne_m1_m2]
    rw [hrhs, hoff2] at h
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, he0_0, he1_0, he0_1, he1_1] at h
    have hdiff : (2 : ℚ) ^ (m - 1) * (blockB i0 e0 0 - blockB i0 e1 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hpow2_m1)
  -- 7. Conclude `D = λ • id` on all of `L` with `λ = blockB i0 e0 0`!
  let lam : ℚ := blockB i0 e0 0
  refine ⟨lam, ?_⟩
  have hD_vecB : ∀ (i : Fin m) (c : Fin 2), D (vecB s m i c) = lam • vecB s m i c := by
    intro i c
    rw [basis_decomp_L (D (vecB s m i c))]
    have hplaneA : ∀ a : Fin (2 * s), D (vecB s m i c) (inlA a) = 0 := by
      intro a
      refine Submodule.span_induction ?_ rfl
        (fun x y _ _ hx hy => by simp [hx, hy])
        (fun r x _ hx => by simp [hx]) (hDB i c)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp
    have hsumA : ∑ a : Fin (2 * s), D (vecB s m i c) (inlA a) • basisA s m a = 0 := by
      simp [hplaneA]
    rw [hsumA, zero_add, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single c]
      · congr 1
        have hval : D (vecB s m i c) (inrB (idxB i c)) =
            blockB i (Pi.single (M := fun _ => ℚ) c 1) c := by
          rw [hD_inrB]
          have hfn : (fun c' => vecB s m i c (inrB (idxB i c'))) =
              Pi.single (M := fun _ => ℚ) c 1 := by
            ext c'
            by_cases hcc : c' = c
            · subst hcc; simp [vecB_apply_inrB]
            · rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hcc 1]; simp [vecB_apply_inrB, hcc]
          rw [hfn]
        rw [hval, hblock_eq i c c]
        fin_cases c
        · exact rfl
        · exact hdiag_eq.symm
      · intro d _ hd
        have hval : D (vecB s m i c) (inrB (idxB i d)) =
            blockB i (Pi.single (M := fun _ => ℚ) c 1) d := by
          rw [hD_inrB]
          have hfn : (fun c' => vecB s m i c (inrB (idxB i c'))) =
              Pi.single (M := fun _ => ℚ) c 1 := by
            ext c'
            by_cases hcc : c' = c
            · subst hcc; simp [vecB_apply_inrB]
            · rw [Pi.single_eq_of_ne (M := fun _ => ℚ) hcc 1]; simp [vecB_apply_inrB, hcc]
          rw [hfn]
        rw [hval, hblock_eq i c d]
        fin_cases c <;> fin_cases d
        · exact absurd rfl hd
        · change blockB i0 e0 1 • vecB s m i 1 = 0; rw [hoff1, zero_smul]
        · change blockB i0 e1 0 • vecB s m i 0 = 0; rw [hoff2, zero_smul]
        · exact absurd rfl hd
      · intro hmem; exact absurd (Finset.mem_univ c) hmem
    · intro i' _ hi'
      apply Finset.sum_eq_zero; intro d _
      rw [hplaneB_vanish i' i hi'.symm _ (hDB i c) d, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have hD_vecE : ∀ (j : Fin s) (c : Fin 2), D (vecE s m j c) = lam • vecE s m j c := by
    intro j c
    have hEqE := hmem_planeE j (hDE j c)
    have hα : ∀ d : Fin 2, D (vecE s m j c) (inlA (idxA j d)) =
        if d = c then lam else 0 := by
      intro d
      have h0 : D (vecE s m j c) (inrB (idxB i0 d)) =
          D (vecE s m j c) (inlA (idxA j 0)) * vecE s m j 0 (inrB (idxB i0 d)) +
          D (vecE s m j c) (inlA (idxA j 1)) * vecE s m j 1 (inrB (idxB i0 d)) := by
        conv_lhs => rw [hEqE]
        simp
      rw [vecE_apply_inrB, vecE_apply_inrB, twistLin_zero_index hm3 j,
        twistLin_zero_index hm3 j] at h0
      have hlhs : D (vecE s m j c) (inrB (idxB i0 d)) =
          blockB i0 (Pi.single (M := fun _ => ℚ) c 1) d := by
        rw [hD_inrB]
        have hfn : (fun d' => vecE s m j c (inrB (idxB i0 d'))) =
            Pi.single (M := fun _ => ℚ) c 1 := by
          ext d'; rw [vecE_apply_inrB, twistLin_zero_index hm3 j]
        rw [hfn]
      rw [hlhs] at h0
      fin_cases c <;> fin_cases d
      · change blockB i0 e0 0 = _ at h0
        simpa [he0_0, he1_0] using h0.symm
      · change blockB i0 e0 1 = _ at h0
        rw [hoff1] at h0
        simpa [he0_1, he1_1] using h0.symm
      · change blockB i0 e1 0 = _ at h0
        rw [hoff2] at h0
        simpa [he0_0, he1_0] using h0.symm
      · change blockB i0 e1 1 = _ at h0
        rw [← hdiag_eq] at h0
        simpa [he0_1, he1_1] using h0.symm
    conv_lhs => rw [hEqE]
    rw [hα 0, hα 1]
    fin_cases c <;> simp
  have hD_basisA : ∀ a : Fin (2 * s), D (basisA s m a) = lam • basisA s m a := by
    intro a
    let j : Fin s := ⟨a.1 / 2, by omega⟩
    let c : Fin 2 := ⟨a.1 % 2, by omega⟩
    have ha : a = idxA j c := Fin.ext (by dsimp [idxA, j, c]; omega)
    rw [ha]
    have hsplit_E : basisA s m (idxA j c) =
        vecE s m j c - ∑ i : Fin m, ∑ d : Fin 2,
          (twistLin s m j i (Pi.single (M := fun _ => ℚ) c 1) d) • vecB s m i d := by
      unfold vecE basisA vecB
      abel
    have hsum_smul :
        D (∑ i : Fin m, ∑ d : Fin 2,
          (twistLin s m j i (Pi.single (M := fun _ => ℚ) c 1) d) • vecB s m i d) =
        lam • (∑ i : Fin m, ∑ d : Fin 2,
          (twistLin s m j i (Pi.single (M := fun _ => ℚ) c 1) d) • vecB s m i d) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_smul, hD_vecB, smul_comm]
    rw [hsplit_E, map_sub, hD_vecE, hsum_smul, ← smul_sub]
  apply LinearMap.ext
  intro z
  change D z = lam • z
  conv_lhs => rw [basis_decomp_L z]
  conv_rhs => rw [basis_decomp_L z]
  simp only [map_add, map_sum, map_smul, hD_basisA, hD_vecB, smul_add, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => smul_comm _ _ _
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => smul_comm _ _ _


end TruthMines.HalperinToralRank
