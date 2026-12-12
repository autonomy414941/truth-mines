import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Ring
import TruthMines.RotasBasisConjecture.Defs

/-!
# Odd-Dimension Annihilators, Hyperplane-Coatom Zappa Identity, and Rank-5 Modular Obstructions

This module develops the algebraic and modular determinant theory for Linear Rota's Basis Conjecture:

1. **Universal Odd-Dimension Determinant-Product Annihilator**
   (`odd_dim_alternating_coset_annihilator`):
   For every odd dimension `n = 2m + 1 ≥ 3`, every commutative ring `R`, every weight
   `w : (Fin (2m + 1) → Equiv.Perm (Fin (2m + 1))) → R`, and every `κ : R`, if
   `∀ B, weightedColDetSum w B = κ * ∏ i, (B i).det`, then `(((n! / 2) ^ n : ℕ) : R) * κ = 0`.
2. **Exact Rank-3 Characteristic-3 Identity and Field Dichotomy**
   (`rank3_char3_colDet_quotient_identity`, `rank3_det_prod_in_colDet_span_iff_char3`):
   Over any commutative ring `R`, an explicit 24-term weight `rank3Char3Weight` satisfies
   `weightedColDetSum rank3Char3Weight B - ∏ i : Fin 3, (B i).det = 3 * rank3QuotientPoly B`.
   Consequently, over any field `F`, `∏ i : Fin 3, (B i).det` lies in the `F`-span of the `216`
   column-determinant products `colDetProduct B π` if and only if `ringChar F = 3`.
3. **Unconstrained-Last-Basis Hyperplane-Coatom Zappa Identity and Rank-5 Consequence**
   (`hyperplane_coatom_zappa_identity`, `zat5_eq_neg_576`,
   `rank5_hyperplane_coatom_unconstrained_5th_basis`):
   For `n = m + 1` over any commutative ring `R`, if `B_0, ..., B_{m-1}` have their first `m`
   columns in the coordinate hyperplane `{x_m = 0}` while the `(m + 1)`-st matrix `B_m` is
   completely arbitrary, then `weightedColDetSum (coatomWeight R m) B = ZAT(m + 1) * ∏ k, (B k).det`.
   At rank `5` (`m = 4`), pure-kernel evaluation certifies `ZAT(5) = -576 = -2^6 * 3^2 ≠ 0`, proving
   Linear Rota's Basis Conjecture in dimension `5` over every field of characteristic `∉ {2, 3}`
   whenever `4` bases share a common `4`-dimensional hyperplane intersection and the `5`-th basis
   is arbitrary.
4. **Rank-5 Characteristic-3 Exclusion Across All `120^5` Weights**
   (`rank5_char3_no_colDet_identity`):
   Unlike rank `3` (`|A_3| = 3`), in dimension `5` (`|A_5| = 60`, divisible by `3`) NO weight
   `w : (Fin 5 → Equiv.Perm (Fin 5)) → ZMod 3` across the entire `120^5 = 24,883,200,000`-dimensional
   weight space satisfies `∀ B, weightedColDetSum w B = ∏ i : Fin 5, (B i).det`.
-/

set_option autoImplicit false

namespace TruthMines.RotasBasisConjecture

open scoped Matrix

/-! ## Section 1: Universal Odd-Dimension Determinant-Product Annihilator -/

/-- Column-permuted `n × n` identity matrix `c ↦ e_{τ c}` over `R`. -/
def permColMatrix (R : Type*) [CommRing R] {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  (1 : Matrix (Fin n) (Fin n) R).submatrix id τ

lemma permColMatrix_det (R : Type*) [CommRing R] {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (permColMatrix R τ).det = ((Equiv.Perm.sign τ : ℤ) : R) := by
  unfold permColMatrix
  rw [Matrix.det_permute', Matrix.det_one, mul_one]

lemma colTransversal_permColMatrix {R : Type*} [CommRing R] {n : ℕ}
    (τ π : Fin n → Equiv.Perm (Fin n)) (c : Fin n) :
    colTransversalMatrix (fun i => permColMatrix R (τ i)) π c =
      colTransversalMatrix (fun _ => (1 : Matrix (Fin n) (Fin n) R)) (fun i => τ i * π i) c :=
  rfl

/-- The alternating group `A_n` as the subtype of even permutations of `Fin n`. -/
abbrev AltPerm (n : ℕ) : Type :=
  {τ : Equiv.Perm (Fin n) // Equiv.Perm.sign τ = 1}

lemma card_altPerm_mul_two (m : ℕ) (hm : 1 ≤ m) :
    2 * Fintype.card (AltPerm (2 * m + 1)) = Nat.factorial (2 * m + 1) := by
  classical
  let i0 : Fin (2 * m + 1) := ⟨0, by omega⟩
  let i1 : Fin (2 * m + 1) := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let sw : Equiv.Perm (Fin (2 * m + 1)) := Equiv.swap i0 i1
  have hsw_sign : Equiv.Perm.sign sw = -1 := Equiv.Perm.sign_swap hne
  let OddPerm := {τ : Equiv.Perm (Fin (2 * m + 1)) // Equiv.Perm.sign τ = -1}
  let flip : AltPerm (2 * m + 1) ≃ OddPerm :=
    { toFun := fun τ => ⟨sw * τ.1, by rw [map_mul, hsw_sign, τ.2]; decide⟩
      invFun := fun τ => ⟨sw * τ.1, by rw [map_mul, hsw_sign, τ.2]; decide⟩
      left_inv := fun τ => by
        apply Subtype.ext; apply Equiv.ext; intro x
        change (sw * (sw * τ.1)) x = τ.1 x
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      right_inv := fun τ => by
        apply Subtype.ext; apply Equiv.ext; intro x
        change (sw * (sw * τ.1)) x = τ.1 x
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul] }
  have hcard_eq : Fintype.card (AltPerm (2 * m + 1)) = Fintype.card OddPerm :=
    Fintype.card_congr flip
  have hpart : Fintype.card (Equiv.Perm (Fin (2 * m + 1))) =
      Fintype.card (AltPerm (2 * m + 1)) + Fintype.card OddPerm := by
    let splitEquiv : Equiv.Perm (Fin (2 * m + 1)) ≃ AltPerm (2 * m + 1) ⊕ OddPerm :=
      { toFun := fun τ =>
          if h : Equiv.Perm.sign τ = 1 then Sum.inl ⟨τ, h⟩
          else Sum.inr ⟨τ, by
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | hm1
            · exact (h h1).elim
            · exact hm1⟩
        invFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr b => b.1
        left_inv := fun τ => by by_cases h : Equiv.Perm.sign τ = 1 <;> simp [h]
        right_inv := fun s => by
          cases s with
          | inl a => simp [a.2]
          | inr b =>
            have hnot : ¬(Equiv.Perm.sign b.1 = 1) := by rw [b.2]; decide
            simp [hnot] }
    rw [Fintype.card_congr splitEquiv, Fintype.card_sum]
  rw [Fintype.card_perm, Fintype.card_fin] at hpart
  omega

lemma card_altPerm_eq (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (AltPerm (2 * m + 1)) = Nat.factorial (2 * m + 1) / 2 := by
  have h := card_altPerm_mul_two m hm
  omega

lemma colDetProduct_one_eq_zero_of_row_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (L : Fin n → Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) (heq : L a = L b) :
    colDetProduct (fun _ => (1 : Matrix (Fin n) (Fin n) R)) L = 0 := by
  classical
  let c0 : Fin n := ⟨0, hn⟩
  unfold colDetProduct
  refine Finset.prod_eq_zero (Finset.mem_univ c0) ?_
  apply Matrix.det_zero_of_column_eq hab
  intro r
  dsimp [colTransversalMatrix]
  rw [heq]

lemma colDetProduct_comp_swap_odd {R : Type*} [CommRing R] (m : ℕ)
    (B : Fin (2 * m + 1) → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R)
    (L : Fin (2 * m + 1) → Equiv.Perm (Fin (2 * m + 1)))
    {a b : Fin (2 * m + 1)} (hab : a ≠ b) :
    colDetProduct (B ∘ Equiv.swap a b) (L ∘ Equiv.swap a b) = -colDetProduct B L := by
  classical
  unfold colDetProduct
  have hcol : ∀ c : Fin (2 * m + 1),
      (colTransversalMatrix (B ∘ Equiv.swap a b) (L ∘ Equiv.swap a b) c).det =
        -(colTransversalMatrix B L c).det := by
    intro c
    have hsub : colTransversalMatrix (B ∘ Equiv.swap a b) (L ∘ Equiv.swap a b) c =
        (colTransversalMatrix B L c).submatrix id (Equiv.swap a b) := rfl
    rw [hsub, Matrix.det_permute', Equiv.Perm.sign_swap hab]
    simp
  simp_rw [hcol, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hodd : ((-1 : R) ^ (2 * m + 1)) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [hodd, neg_one_mul]

lemma exists_pair_same_sign {n : ℕ} (hn : 3 ≤ n) (π : Fin n → Equiv.Perm (Fin n)) :
    ∃ a b : Fin n, a ≠ b ∧ Equiv.Perm.sign (π a) = Equiv.Perm.sign (π b) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  rcases Int.units_eq_one_or (Equiv.Perm.sign (π i0)) with s0 | s0 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π i1)) with s1 | s1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π i2)) with s2 | s2
  · exact ⟨i0, i1, h01, s0.trans s1.symm⟩
  · exact ⟨i0, i1, h01, s0.trans s1.symm⟩
  · exact ⟨i0, i2, h02, s0.trans s2.symm⟩
  · exact ⟨i1, i2, h12, s1.trans s2.symm⟩
  · exact ⟨i1, i2, h12, s1.trans s2.symm⟩
  · exact ⟨i0, i2, h02, s0.trans s2.symm⟩
  · exact ⟨i0, i1, h01, s0.trans s1.symm⟩
  · exact ⟨i0, i1, h01, s0.trans s1.symm⟩

/-- **Universal Odd-Dimension Determinant-Product Annihilator**:
For every odd dimension `2m + 1 ≥ 3`, every commutative ring `R` (including characteristic `2`),
every weight `w`, and every scalar `κ : R`, if `∀ B, weightedColDetSum w B = κ * ∏ i, (B i).det`,
then `((((2m + 1)! / 2) ^ (2m + 1) : ℕ) : R) * κ = 0`. -/
theorem odd_dim_alternating_coset_annihilator {R : Type*} [CommRing R]
    {m : ℕ} (hm : 1 ≤ m)
    (w : (Fin (2 * m + 1) → Equiv.Perm (Fin (2 * m + 1))) → R) (κ : R)
    (hId : ∀ B : Fin (2 * m + 1) → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R,
      weightedColDetSum w B = κ * ∏ i : Fin (2 * m + 1), (B i).det) :
    ((((Nat.factorial (2 * m + 1) / 2) ^ (2 * m + 1) : ℕ) : R)) * κ = 0 := by
  classical
  let n := 2 * m + 1
  have hn3 : 3 ≤ n := by dsimp [n]; omega
  have hn1 : 1 ≤ n := by omega
  let B_of : (Fin n → AltPerm n) → Fin n → Matrix (Fin n) (Fin n) R :=
    fun τ i => permColMatrix R (τ i).1
  have hRHS :
      (∑ τ : Fin n → AltPerm n, κ * ∏ i : Fin n, (B_of τ i).det) =
        ((((Nat.factorial n / 2) ^ n : ℕ) : R)) * κ := by
    have hdet1 : ∀ τ : Fin n → AltPerm n, (∏ i : Fin n, (B_of τ i).det) = 1 := by
      intro τ
      apply Finset.prod_eq_one
      intro i _
      dsimp [B_of]
      rw [permColMatrix_det, (τ i).2]
      norm_cast
    dsimp [n]
    rw [Finset.sum_congr rfl (fun τ _ => by rw [hdet1 τ, mul_one]), Finset.sum_const,
      Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      card_altPerm_eq m hm, nsmul_eq_mul]
  have hLHS : (∑ τ : Fin n → AltPerm n, weightedColDetSum w (B_of τ)) = 0 := by
    unfold weightedColDetSum
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun π _ => ?_)
    rw [← Finset.mul_sum]
    suffices hinner : (∑ τ : Fin n → AltPerm n, colDetProduct (B_of τ) π) = 0 by
      rw [hinner, mul_zero]
    let Coset := {L : Fin n → Equiv.Perm (Fin n) //
      ∀ i : Fin n, Equiv.Perm.sign (L i) = Equiv.Perm.sign (π i)}
    let toCoset : (Fin n → AltPerm n) ≃ Coset :=
      { toFun := fun τ => ⟨fun i => (τ i).1 * π i, fun i => by
          rw [map_mul, (τ i).2, one_mul]⟩
        invFun := fun L => fun i => ⟨L.1 i * (π i)⁻¹, by
          rw [map_mul, Equiv.Perm.sign_inv, L.2 i]
          rcases Int.units_eq_one_or (Equiv.Perm.sign (π i)) with hs | hs <;> rw [hs] <;> decide⟩
        left_inv := fun τ => by
          funext i; apply Subtype.ext; simp
        right_inv := fun L => by
          apply Subtype.ext; funext i; simp }
    have hreidx :
        (∑ τ : Fin n → AltPerm n, colDetProduct (B_of τ) π) =
          ∑ L : Coset, colDetProduct (fun _ => (1 : Matrix (Fin n) (Fin n) R)) L.1 := by
      refine Fintype.sum_equiv toCoset _ _ (fun τ => ?_)
      rfl
    rw [hreidx]
    obtain ⟨a, b, hab, hsign_ab⟩ := exists_pair_same_sign hn3 π
    let ι : Coset → Coset := fun L =>
      ⟨L.1 ∘ Equiv.swap a b, fun i => by
        dsimp
        by_cases hia : i = a
        · subst hia; rw [Equiv.swap_apply_left, L.2 b, hsign_ab]
        · by_cases hib : i = b
          · subst hib; rw [Equiv.swap_apply_right, L.2 a, hsign_ab]
          · rw [Equiv.swap_apply_of_ne_of_ne hia hib, L.2 i]⟩
    have hι_invol : ∀ L : Coset, ι (ι L) = L := by
      intro L; apply Subtype.ext; funext i
      change L.1 (Equiv.swap a b (Equiv.swap a b i)) = L.1 i
      rw [Equiv.swap_apply_self]
    have hι_neg : ∀ L : Coset,
        colDetProduct (fun _ => (1 : Matrix (Fin n) (Fin n) R)) (ι L).1 =
          -colDetProduct (fun _ => (1 : Matrix (Fin n) (Fin n) R)) L.1 := by
      intro L
      exact colDetProduct_comp_swap_odd m (fun _ => (1 : Matrix (Fin n) (Fin n) R)) L.1 hab
    let enc := Fintype.equivFin (Equiv.Perm (Fin n))
    let S_lt : Finset Coset := Finset.univ.filter (fun L => enc (L.1 a) < enc (L.1 b))
    let S_gt : Finset Coset := Finset.univ.filter (fun L => enc (L.1 b) < enc (L.1 a))
    let S_eq : Finset Coset := Finset.univ.filter (fun L => L.1 a = L.1 b)
    have huniv : (Finset.univ : Finset Coset) = (S_lt ∪ S_gt) ∪ S_eq := by
      ext L
      simp only [S_lt, S_gt, S_eq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      rcases lt_trichotomy (enc (L.1 a)) (enc (L.1 b)) with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inr (enc.injective heq)
      · exact Or.inl (Or.inr hgt)
    have hdj_lt_gt : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]
      intro L h1 h2
      simp only [S_lt, S_gt, Finset.mem_filter] at h1 h2
      exact Nat.lt_asymm h1.2 h2.2
    have hdj_eq : Disjoint (S_lt ∪ S_gt) S_eq := by
      rw [Finset.disjoint_left]
      intro L h12 heq
      simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter] at h12 heq
      rcases h12 with ⟨_, hlt⟩ | ⟨_, hgt⟩
      · rw [heq.2] at hlt; exact lt_irrefl _ hlt
      · rw [heq.2] at hgt; exact lt_irrefl _ hgt
    rw [huniv, Finset.sum_union hdj_eq, Finset.sum_union hdj_lt_gt]
    have hsum_eq :
        (∑ L ∈ S_eq, colDetProduct (fun _ => (1 : Matrix (Fin n) (Fin n) R)) L.1) = 0 := by
      refine Finset.sum_eq_zero (fun L hL => ?_)
      simp only [S_eq, Finset.mem_filter] at hL
      exact colDetProduct_one_eq_zero_of_row_eq hn1 L.1 hab hL.2
    have hsum_gt :
        (∑ L ∈ S_gt, colDetProduct (fun _ => (1 : Matrix (Fin n) (Fin n) R)) L.1) =
          -(∑ L ∈ S_lt, colDetProduct (fun _ => (1 : Matrix (Fin n) (Fin n) R)) L.1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun L _ => ι L) ?_ ?_ ?_ ?_
      · intro L hL
        simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
        dsimp [ι]
        rwa [Equiv.swap_apply_left, Equiv.swap_apply_right]
      · intro L1 _ L2 _ h
        have := congrArg ι h
        rwa [hι_invol, hι_invol] at this
      · intro L hL
        refine ⟨ι L, ?_, hι_invol L⟩
        simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
        dsimp [ι]
        rwa [Equiv.swap_apply_left, Equiv.swap_apply_right]
      · intro L _
        rw [hι_neg L, neg_neg]
    rw [hsum_gt, hsum_eq, add_neg_cancel, add_zero]
  have hEq :
      (∑ τ : Fin n → AltPerm n, weightedColDetSum w (B_of τ)) =
        (∑ τ : Fin n → AltPerm n, κ * ∏ i : Fin n, (B_of τ i).det) :=
    Finset.sum_congr rfl (fun τ _ => hId (B_of τ))
  rw [hLHS, hRHS] at hEq
  exact hEq.symm

/-! ## Section 2: Exact Rank-3 Characteristic-3 Identity and Field Dichotomy -/

/-- The `6` permutations of `Fin 3`, enumerated explicitly for closed-form polynomial expansion. -/
def perm3_0 : Equiv.Perm (Fin 3) := 1
def perm3_1 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
def perm3_2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def perm3_3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
def perm3_4 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
def perm3_5 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

lemma univ_perm_fin3 :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {perm3_0, perm3_1, perm3_2, perm3_3, perm3_4, perm3_5} := by
  decide

lemma sum_perm_fin3 {R : Type*} [AddCommMonoid R] (f : Equiv.Perm (Fin 3) → R) :
    (∑ σ : Equiv.Perm (Fin 3), f σ) =
      f perm3_0 + f perm3_1 + f perm3_2 + f perm3_3 + f perm3_4 + f perm3_5 := by
  have h1 : perm3_0 ∉ ({perm3_1, perm3_2, perm3_3, perm3_4, perm3_5} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h2 : perm3_1 ∉ ({perm3_2, perm3_3, perm3_4, perm3_5} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h3 : perm3_2 ∉ ({perm3_3, perm3_4, perm3_5} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h4 : perm3_3 ∉ ({perm3_4, perm3_5} : Finset (Equiv.Perm (Fin 3))) := by decide
  have h5 : perm3_4 ∉ ({perm3_5} : Finset (Equiv.Perm (Fin 3))) := by decide
  rw [univ_perm_fin3, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
  abel

/-- Explicit `24`-term weight over any commutative ring `R` realizing `∏ i : Fin 3, (B i).det`
modulo `3`. -/
def rank3Char3Weight {R : Type*} [CommRing R] (π : Fin 3 → Equiv.Perm (Fin 3)) : R :=
  if π 0 = 1 then
    let c1 : R :=
      if π 1 0 = 0 then -1
      else if π 1 0 = 1 then 1
      else 0
    c1 * ((Equiv.Perm.sign (π 2) : ℤ) : R)
  else 0

/-- The `36`-monomial cofactor polynomial in `B 0` and `B 1` factoring the rank-3 modulo-3
quotient polynomial. -/
def rank3QuotientFactor01 {R : Type*} [CommRing R]
    (B : Fin 3 → Matrix (Fin 3) (Fin 3) R) : R :=
  - (B 0 0 0 * B 0 0 1 * B 0 1 2 * B 1 1 0 * B 1 2 1 * B 1 2 2)
  + (B 0 0 0 * B 0 0 1 * B 0 1 2 * B 1 1 1 * B 1 2 0 * B 1 2 2)
  + (B 0 0 0 * B 0 0 1 * B 0 2 2 * B 1 1 0 * B 1 1 2 * B 1 2 1)
  - (B 0 0 0 * B 0 0 1 * B 0 2 2 * B 1 1 1 * B 1 1 2 * B 1 2 0)
  + (B 0 0 0 * B 0 0 2 * B 0 1 1 * B 1 1 0 * B 1 2 1 * B 1 2 2)
  - (B 0 0 0 * B 0 0 2 * B 0 1 1 * B 1 1 1 * B 1 2 0 * B 1 2 2)
  - (B 0 0 0 * B 0 0 2 * B 0 2 1 * B 1 1 0 * B 1 1 2 * B 1 2 1)
  + (B 0 0 0 * B 0 0 2 * B 0 2 1 * B 1 1 1 * B 1 1 2 * B 1 2 0)
  - (B 0 0 0 * B 0 1 1 * B 0 2 2 * B 1 0 2 * B 1 1 0 * B 1 2 1)
  + (B 0 0 0 * B 0 1 1 * B 0 2 2 * B 1 0 2 * B 1 1 1 * B 1 2 0)
  + (B 0 0 0 * B 0 1 2 * B 0 2 1 * B 1 0 2 * B 1 1 0 * B 1 2 1)
  - (B 0 0 0 * B 0 1 2 * B 0 2 1 * B 1 0 2 * B 1 1 1 * B 1 2 0)
  + (B 0 0 1 * B 0 1 0 * B 0 1 2 * B 1 0 0 * B 1 2 1 * B 1 2 2)
  - (B 0 0 1 * B 0 1 0 * B 0 1 2 * B 1 0 1 * B 1 2 0 * B 1 2 2)
  - (B 0 0 1 * B 0 1 0 * B 0 2 2 * B 1 0 0 * B 1 1 2 * B 1 2 1)
  + (B 0 0 1 * B 0 1 0 * B 0 2 2 * B 1 0 1 * B 1 1 2 * B 1 2 0)
  - (B 0 0 1 * B 0 1 2 * B 0 2 0 * B 1 0 0 * B 1 1 1 * B 1 2 2)
  + (B 0 0 1 * B 0 1 2 * B 0 2 0 * B 1 0 1 * B 1 1 0 * B 1 2 2)
  + (B 0 0 1 * B 0 2 0 * B 0 2 2 * B 1 0 0 * B 1 1 1 * B 1 1 2)
  - (B 0 0 1 * B 0 2 0 * B 0 2 2 * B 1 0 1 * B 1 1 0 * B 1 1 2)
  - (B 0 0 2 * B 0 1 0 * B 0 1 1 * B 1 0 0 * B 1 2 1 * B 1 2 2)
  + (B 0 0 2 * B 0 1 0 * B 0 1 1 * B 1 0 1 * B 1 2 0 * B 1 2 2)
  + (B 0 0 2 * B 0 1 0 * B 0 2 1 * B 1 0 0 * B 1 1 2 * B 1 2 1)
  - (B 0 0 2 * B 0 1 0 * B 0 2 1 * B 1 0 1 * B 1 1 2 * B 1 2 0)
  + (B 0 0 2 * B 0 1 1 * B 0 2 0 * B 1 0 0 * B 1 1 1 * B 1 2 2)
  - (B 0 0 2 * B 0 1 1 * B 0 2 0 * B 1 0 1 * B 1 1 0 * B 1 2 2)
  - (B 0 0 2 * B 0 2 0 * B 0 2 1 * B 1 0 0 * B 1 1 1 * B 1 1 2)
  + (B 0 0 2 * B 0 2 0 * B 0 2 1 * B 1 0 1 * B 1 1 0 * B 1 1 2)
  + (B 0 1 0 * B 0 1 1 * B 0 2 2 * B 1 0 0 * B 1 0 2 * B 1 2 1)
  - (B 0 1 0 * B 0 1 1 * B 0 2 2 * B 1 0 1 * B 1 0 2 * B 1 2 0)
  - (B 0 1 0 * B 0 1 2 * B 0 2 1 * B 1 0 0 * B 1 0 2 * B 1 2 1)
  + (B 0 1 0 * B 0 1 2 * B 0 2 1 * B 1 0 1 * B 1 0 2 * B 1 2 0)
  - (B 0 1 1 * B 0 2 0 * B 0 2 2 * B 1 0 0 * B 1 0 2 * B 1 1 1)
  + (B 0 1 1 * B 0 2 0 * B 0 2 2 * B 1 0 1 * B 1 0 2 * B 1 1 0)
  + (B 0 1 2 * B 0 2 0 * B 0 2 1 * B 1 0 0 * B 1 0 2 * B 1 1 1)
  - (B 0 1 2 * B 0 2 0 * B 0 2 1 * B 1 0 1 * B 1 0 2 * B 1 1 0)

/-- Full `216`-monomial integer-coefficient quotient polynomial `Q(B) = Q_{01}(B_0, B_1) · det(B_2)`. -/
def rank3QuotientPoly {R : Type*} [CommRing R]
    (B : Fin 3 → Matrix (Fin 3) (Fin 3) R) : R :=
  rank3QuotientFactor01 B * (B 2).det

lemma colDetProduct_fin3_explicit {R : Type*} [CommRing R]
    (B : Fin 3 → Matrix (Fin 3) (Fin 3) R) (p0 p1 p2 : Equiv.Perm (Fin 3)) :
    colDetProduct B (![p0, p1, p2]) =
      ∏ c : Fin 3,
        (B 0 0 (p0 c) * (B 1 1 (p1 c) * B 2 2 (p2 c) - B 1 2 (p1 c) * B 2 1 (p2 c)) -
         B 0 1 (p0 c) * (B 1 0 (p1 c) * B 2 2 (p2 c) - B 1 2 (p1 c) * B 2 0 (p2 c)) +
         B 0 2 (p0 c) * (B 1 0 (p1 c) * B 2 1 (p2 c) - B 1 1 (p1 c) * B 2 0 (p2 c))) := by
  unfold colDetProduct
  refine Finset.prod_congr rfl (fun c _ => ?_)
  rw [Matrix.det_fin_three]
  dsimp [colTransversalMatrix]
  ring

/-- **Exact Universal Rank-3 Modulo-3 Column-Determinant Polynomial Identity**:
Over every commutative ring `R`,
`weightedColDetSum rank3Char3Weight B - ∏ i : Fin 3, (B i).det = 3 * rank3QuotientPoly B`. -/
theorem rank3_char3_colDet_quotient_identity {R : Type*} [CommRing R]
    (B : Fin 3 → Matrix (Fin 3) (Fin 3) R) :
    weightedColDetSum rank3Char3Weight B - (∏ i : Fin 3, (B i).det) =
      3 * rank3QuotientPoly B := by
  have hsum3 :
      weightedColDetSum rank3Char3Weight B =
        ∑ p0 : Equiv.Perm (Fin 3), ∑ p1 : Equiv.Perm (Fin 3), ∑ p2 : Equiv.Perm (Fin 3),
          rank3Char3Weight (![p0, p1, p2]) * colDetProduct B (![p0, p1, p2]) := by
    unfold weightedColDetSum
    let e : (Fin 3 → Equiv.Perm (Fin 3)) ≃
        Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) :=
      { toFun := fun π => (π 0, π 1, π 2)
        invFun := fun t => ![t.1, t.2.1, t.2.2]
        left_inv := fun π => by
          funext i
          match i with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl
          | ⟨2, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Fintype.sum_equiv e _ (fun t =>
      rank3Char3Weight (![t.1, t.2.1, t.2.2]) * colDetProduct B (![t.1, t.2.1, t.2.2]))
      (fun π => by
        have hπ : (![π 0, π 1, π 2]) = π := by
          funext i
          match i with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl
          | ⟨2, _⟩ => rfl
        dsimp [e]; rw [hπ])]
    simp_rw [Fintype.sum_prod_type]
  have hw_eval : ∀ p1 p2 : Equiv.Perm (Fin 3),
      (p1 = perm3_0 ∨ p1 = perm3_1 → rank3Char3Weight (R := R) (![perm3_0, p1, p2]) = -((Equiv.Perm.sign p2 : ℤ) : R)) ∧
      (p1 = perm3_2 ∨ p1 = perm3_3 → rank3Char3Weight (R := R) (![perm3_0, p1, p2]) = ((Equiv.Perm.sign p2 : ℤ) : R)) ∧
      (p1 = perm3_4 ∨ p1 = perm3_5 → rank3Char3Weight (R := R) (![perm3_0, p1, p2]) = 0) := by
    intro p1 p2
    refine ⟨?_, ?_, ?_⟩
    · rintro (rfl | rfl)
      · simp [rank3Char3Weight, perm3_0]
      · have h0 : perm3_1 0 = 0 := by decide
        simp [rank3Char3Weight, perm3_0, h0]
    · rintro (rfl | rfl)
      · have h0 : perm3_2 0 = 1 := by decide
        have hne : ¬((1 : Fin 3) = 0) := by decide
        simp [rank3Char3Weight, perm3_0, h0, hne]
      · have h0 : perm3_3 0 = 1 := by decide
        have hne : ¬((1 : Fin 3) = 0) := by decide
        simp [rank3Char3Weight, perm3_0, h0, hne]
    · rintro (rfl | rfl)
      · have h0 : perm3_4 0 = 2 := by decide
        have hne0 : ¬((2 : Fin 3) = 0) := by decide
        have hne1 : ¬((2 : Fin 3) = 1) := by decide
        simp [rank3Char3Weight, perm3_0, h0, hne0, hne1]
      · have h0 : perm3_5 0 = 2 := by decide
        have hne0 : ¬((2 : Fin 3) = 0) := by decide
        have hne1 : ¬((2 : Fin 3) = 1) := by decide
        simp [rank3Char3Weight, perm3_0, h0, hne0, hne1]
  have hz_p0 : ∀ (p0 : Equiv.Perm (Fin 3)), p0 ≠ perm3_0 →
      (∑ p1 : Equiv.Perm (Fin 3), ∑ p2 : Equiv.Perm (Fin 3),
        rank3Char3Weight (![p0, p1, p2]) * colDetProduct B (![p0, p1, p2])) = 0 := by
    intro p0 hne
    have hne' : p0 ≠ 1 := hne
    refine Finset.sum_eq_zero (fun p1 _ => Finset.sum_eq_zero (fun p2 _ => ?_))
    simp [rank3Char3Weight, hne']
  rw [hsum3, sum_perm_fin3,
      hz_p0 perm3_1 (by decide), hz_p0 perm3_2 (by decide),
      hz_p0 perm3_3 (by decide), hz_p0 perm3_4 (by decide), hz_p0 perm3_5 (by decide)]
  simp only [add_zero]
  rw [sum_perm_fin3]
  have hz_p14 : (∑ p2 : Equiv.Perm (Fin 3),
      rank3Char3Weight (![perm3_0, perm3_4, p2]) * colDetProduct B (![perm3_0, perm3_4, p2])) = 0 :=
    Finset.sum_eq_zero (fun p2 _ => by rw [(hw_eval perm3_4 p2).2.2 (Or.inl rfl), zero_mul])
  have hz_p15 : (∑ p2 : Equiv.Perm (Fin 3),
      rank3Char3Weight (![perm3_0, perm3_5, p2]) * colDetProduct B (![perm3_0, perm3_5, p2])) = 0 :=
    Finset.sum_eq_zero (fun p2 _ => by rw [(hw_eval perm3_5 p2).2.2 (Or.inr rfl), zero_mul])
  have hc_p10 : (∑ p2 : Equiv.Perm (Fin 3),
      rank3Char3Weight (![perm3_0, perm3_0, p2]) * colDetProduct B (![perm3_0, perm3_0, p2])) =
      ∑ p2 : Equiv.Perm (Fin 3), (-((Equiv.Perm.sign p2 : ℤ) : R)) * colDetProduct B (![perm3_0, perm3_0, p2]) :=
    Finset.sum_congr rfl (fun p2 _ => by rw [(hw_eval perm3_0 p2).1 (Or.inl rfl)])
  have hc_p11 : (∑ p2 : Equiv.Perm (Fin 3),
      rank3Char3Weight (![perm3_0, perm3_1, p2]) * colDetProduct B (![perm3_0, perm3_1, p2])) =
      ∑ p2 : Equiv.Perm (Fin 3), (-((Equiv.Perm.sign p2 : ℤ) : R)) * colDetProduct B (![perm3_0, perm3_1, p2]) :=
    Finset.sum_congr rfl (fun p2 _ => by rw [(hw_eval perm3_1 p2).1 (Or.inr rfl)])
  have hc_p12 : (∑ p2 : Equiv.Perm (Fin 3),
      rank3Char3Weight (![perm3_0, perm3_2, p2]) * colDetProduct B (![perm3_0, perm3_2, p2])) =
      ∑ p2 : Equiv.Perm (Fin 3), ((Equiv.Perm.sign p2 : ℤ) : R) * colDetProduct B (![perm3_0, perm3_2, p2]) :=
    Finset.sum_congr rfl (fun p2 _ => by rw [(hw_eval perm3_2 p2).2.1 (Or.inl rfl)])
  have hc_p13 : (∑ p2 : Equiv.Perm (Fin 3),
      rank3Char3Weight (![perm3_0, perm3_3, p2]) * colDetProduct B (![perm3_0, perm3_3, p2])) =
      ∑ p2 : Equiv.Perm (Fin 3), ((Equiv.Perm.sign p2 : ℤ) : R) * colDetProduct B (![perm3_0, perm3_3, p2]) :=
    Finset.sum_congr rfl (fun p2 _ => by rw [(hw_eval perm3_3 p2).2.1 (Or.inr rfl)])
  rw [hz_p14, hz_p15, hc_p10, hc_p11, hc_p12, hc_p13]
  simp only [add_zero, sum_perm_fin3]
  have hs0 : ((Equiv.Perm.sign perm3_0 : ℤ) : R) = 1 := by
    have : Equiv.Perm.sign perm3_0 = 1 := by decide
    simp [this]
  have hs1 : ((Equiv.Perm.sign perm3_1 : ℤ) : R) = -1 := by
    have : Equiv.Perm.sign perm3_1 = -1 := by decide
    simp [this]
  have hs2 : ((Equiv.Perm.sign perm3_2 : ℤ) : R) = -1 := by
    have : Equiv.Perm.sign perm3_2 = -1 := by decide
    simp [this]
  have hs3 : ((Equiv.Perm.sign perm3_3 : ℤ) : R) = 1 := by
    have : Equiv.Perm.sign perm3_3 = 1 := by decide
    simp [this]
  have hs4 : ((Equiv.Perm.sign perm3_4 : ℤ) : R) = 1 := by
    have : Equiv.Perm.sign perm3_4 = 1 := by decide
    simp [this]
  have hs5 : ((Equiv.Perm.sign perm3_5 : ℤ) : R) = -1 := by
    have : Equiv.Perm.sign perm3_5 = -1 := by decide
    simp [this]
  rw [hs0, hs1, hs2, hs3, hs4, hs5]
  simp only [colDetProduct_fin3_explicit, Fin.prod_univ_three, rank3QuotientPoly,
    rank3QuotientFactor01, Matrix.det_fin_three]
  have heval :
      (perm3_0 0 = 0 ∧ perm3_0 1 = 1 ∧ perm3_0 2 = 2) ∧
      (perm3_1 0 = 0 ∧ perm3_1 1 = 2 ∧ perm3_1 2 = 1) ∧
      (perm3_2 0 = 1 ∧ perm3_2 1 = 0 ∧ perm3_2 2 = 2) ∧
      (perm3_3 0 = 1 ∧ perm3_3 1 = 2 ∧ perm3_3 2 = 0) ∧
      (perm3_4 0 = 2 ∧ perm3_4 1 = 0 ∧ perm3_4 2 = 1) ∧
      (perm3_5 0 = 2 ∧ perm3_5 1 = 1 ∧ perm3_5 2 = 0) := by decide
  rcases heval with ⟨⟨e00, e01, e02⟩, ⟨e10, e11, e12⟩, ⟨e20, e21, e22⟩,
    ⟨e30, e31, e32⟩, ⟨e40, e41, e42⟩, ⟨e50, e51, e52⟩⟩
  rw [e00, e01, e02, e10, e11, e12, e20, e21, e22, e30, e31, e32, e40, e41, e42, e50, e51, e52]
  ring

/-- **Exact Rank-3 Characteristic Dichotomy**:
Over a field `F`, the determinant product `∏ i : Fin 3, (B i).det` lies in the `F`-linear span of
the `216` column-transversal determinant products `colDetProduct B π` if and only if
`ringChar F = 3`. -/
theorem rank3_det_prod_in_colDet_span_iff_char3 (F : Type*) [Field F] :
    (∃ w : (Fin 3 → Equiv.Perm (Fin 3)) → F,
      ∀ B : Fin 3 → Matrix (Fin 3) (Fin 3) F,
        weightedColDetSum w B = ∏ i : Fin 3, (B i).det) ↔
      ringChar F = 3 := by
  constructor
  · rintro ⟨w, hw⟩
    have hann := odd_dim_alternating_coset_annihilator (m := 1) (le_refl 1) w (1 : F)
      (fun B => by simpa only [one_mul] using hw B)
    have h27 : ((Nat.factorial (2 * 1 + 1) / 2) ^ (2 * 1 + 1) : ℕ) = 3 * 3 * 3 := by decide
    rw [h27, mul_one, Nat.cast_mul, Nat.cast_mul] at hann
    have h3 : ((3 : ℕ) : F) = 0 := by
      rcases mul_eq_zero.mp hann with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2 <;> assumption
      · exact h3
    have hp3 : Nat.Prime 3 := by decide
    exact CharP.ringChar_of_prime_eq_zero hp3 h3
  · intro hchar
    refine ⟨rank3Char3Weight, fun B => ?_⟩
    have h3 : (3 : F) = 0 := by
      have hc : ((ringChar F : ℕ) : F) = 0 := CharP.cast_eq_zero F (ringChar F)
      rw [hchar] at hc
      exact_mod_cast hc
    have hid := rank3_char3_colDet_quotient_identity B
    rw [h3, zero_mul, sub_eq_zero] at hid
    exact hid

/-- Direct algebraic proof of Linear Rota's Basis Conjecture in dimension `3` over every field `F`
of characteristic `3`, where Glynn's characteristic-`0` / odd-prime `p - 1` method vanishes. -/
theorem linear_rotas_basis_rank3_of_char3 (F : Type*) [Field F] (hchar : ringChar F = 3) :
    LinearRotasBasisProp F 3 := by
  obtain ⟨w, hw⟩ := (rank3_det_prod_in_colDet_span_iff_char3 F).mpr hchar
  intro B hB
  apply linearRotasBasis_of_weightedColDetSum_ne_zero (w := w)
  rw [hw B]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hB i).ne_zero)

/-! ## Section 3: Unconstrained-Last-Basis Hyperplane-Coatom Zappa Identity and Rank-5 Consequence -/

/-- The hyperplane-coatom Zappa weight on `Fin (m + 1) → Equiv.Perm (Fin (m + 1))`:
pins `π_i(i) = m` for the first `m` rows `i < m` while summing `π_m` freely over all `S_{m+1}`
with full row-sign product `∏ k, sign(π_k)`. -/
def coatomWeight (R : Type*) [CommRing R] (m : ℕ)
    (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) : R :=
  if ∀ i : Fin m, π i.castSucc i.castSucc = Fin.last m then
    ∏ k : Fin (m + 1), ((Equiv.Perm.sign (π k) : ℤ) : R)
  else 0

/-- The integer hyperplane-coatom constant `ZAT(m + 1)` obtained by evaluating
`weightedColDetSum (coatomWeight ℤ m)` at `(I_{m+1}, ..., I_{m+1})`. -/
def zatConst (m : ℕ) : ℤ :=
  weightedColDetSum (coatomWeight ℤ m)
    (fun _ => (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ))

lemma zatConst_cast (R : Type*) [CommRing R] (m : ℕ) :
    ((zatConst m : ℤ) : R) =
      weightedColDetSum (coatomWeight R m)
        (fun _ => (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) := by
  classical
  unfold zatConst weightedColDetSum coatomWeight colDetProduct
  push_cast
  refine Finset.sum_congr rfl (fun π _ => ?_)
  by_cases h : ∀ i : Fin m, π i.castSucc i.castSucc = Fin.last m
  · rw [if_pos h]
    congr 1
    refine Finset.prod_congr rfl (fun c _ => ?_)
    congr 1
    ext r k
    dsimp only [colTransversalMatrix, Matrix.map_apply]
    by_cases hrk : r = π k c
    · subst hrk; simp
    · simp [hrk]
  · simp [h]

/-- Column-linearity of `colDetProduct` when updating a single column `j` of a single matrix `B k₀`. -/
lemma colDetProduct_updateCol_add {R : Type*} [CommRing R] {N : ℕ}
    (B : Fin N → Matrix (Fin N) (Fin N) R) (π : Fin N → Equiv.Perm (Fin N))
    (k0 j : Fin N) (u v : Fin N → R) :
    colDetProduct (Function.update B k0 ((B k0).updateCol j (u + v))) π =
      colDetProduct (Function.update B k0 ((B k0).updateCol j u)) π +
        colDetProduct (Function.update B k0 ((B k0).updateCol j v)) π := by
  classical
  let c0 : Fin N := (π k0).symm j
  unfold colDetProduct
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0)]
  have herase : ∀ w : Fin N → R,
      (∏ c ∈ Finset.univ.erase c0,
        (colTransversalMatrix (Function.update B k0 ((B k0).updateCol j w)) π c).det) =
      (∏ c ∈ Finset.univ.erase c0, (colTransversalMatrix B π c).det) := by
    intro w
    refine Finset.prod_congr rfl (fun c hc => ?_)
    have hne_c : c ≠ c0 := (Finset.mem_erase.mp hc).1
    have hne_j : π k0 c ≠ j := by
      intro h; apply hne_c; dsimp [c0]; rw [← h, Equiv.symm_apply_apply]
    congr 1; ext r k
    dsimp only [colTransversalMatrix]
    by_cases hk : k = k0
    · subst hk; simp [Function.update_self, Matrix.updateCol_ne hne_j]
    · simp [Function.update_of_ne hk]
  rw [herase (u + v), herase u, herase v, ← add_mul]
  congr 1
  have hmat : ∀ w : Fin N → R,
      colTransversalMatrix (Function.update B k0 ((B k0).updateCol j w)) π c0 =
        (colTransversalMatrix B π c0).updateCol k0 w := by
    intro w; ext r k
    by_cases hk : k = k0
    · subst hk
      have hpc : π k c0 = j := Equiv.apply_symm_apply (π k) j
      simp [colTransversalMatrix, Function.update_self, Matrix.updateCol_self, hpc]
    · simp [colTransversalMatrix, Function.update_of_ne hk, Matrix.updateCol_ne hk]
  rw [hmat (u + v), hmat u, hmat v, Matrix.det_updateCol_add]

lemma colDetProduct_updateCol_smul {R : Type*} [CommRing R] {N : ℕ}
    (B : Fin N → Matrix (Fin N) (Fin N) R) (π : Fin N → Equiv.Perm (Fin N))
    (k0 j : Fin N) (a : R) (u : Fin N → R) :
    colDetProduct (Function.update B k0 ((B k0).updateCol j (a • u))) π =
      a * colDetProduct (Function.update B k0 ((B k0).updateCol j u)) π := by
  classical
  let c0 : Fin N := (π k0).symm j
  unfold colDetProduct
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0)]
  have herase : ∀ w : Fin N → R,
      (∏ c ∈ Finset.univ.erase c0,
        (colTransversalMatrix (Function.update B k0 ((B k0).updateCol j w)) π c).det) =
      (∏ c ∈ Finset.univ.erase c0, (colTransversalMatrix B π c).det) := by
    intro w
    refine Finset.prod_congr rfl (fun c hc => ?_)
    have hne_c : c ≠ c0 := (Finset.mem_erase.mp hc).1
    have hne_j : π k0 c ≠ j := by
      intro h; apply hne_c; dsimp [c0]; rw [← h, Equiv.symm_apply_apply]
    congr 1; ext r k
    dsimp only [colTransversalMatrix]
    by_cases hk : k = k0
    · subst hk; simp [Function.update_self, Matrix.updateCol_ne hne_j]
    · simp [Function.update_of_ne hk]
  rw [herase (a • u), herase u, ← mul_assoc]
  congr 1
  have hmat : ∀ w : Fin N → R,
      colTransversalMatrix (Function.update B k0 ((B k0).updateCol j w)) π c0 =
        (colTransversalMatrix B π c0).updateCol k0 w := by
    intro w; ext r k
    by_cases hk : k = k0
    · subst hk
      have hpc : π k c0 = j := Equiv.apply_symm_apply (π k) j
      simp [colTransversalMatrix, Function.update_self, Matrix.updateCol_self, hpc]
    · simp [colTransversalMatrix, Function.update_of_ne hk, Matrix.updateCol_ne hk]
  rw [hmat (a • u), hmat u, Matrix.det_updateCol_smul]

/-- Cancellation lemma for any `S_N`-sum weighted by `sign(σ)` when swapping two identical columns
`a ≠ b`. -/
lemma sum_sign_cancel_of_swap_inv {R : Type*} [CommRing R] {N : ℕ}
    {a b : Fin N} (hab : a ≠ b)
    (P : Equiv.Perm (Fin N) → Prop) [DecidablePred P]
    (hP : ∀ σ : Equiv.Perm (Fin N), P (Equiv.swap a b * σ) ↔ P σ)
    (g : Equiv.Perm (Fin N) → R)
    (hg : ∀ σ : Equiv.Perm (Fin N), g (Equiv.swap a b * σ) = g σ) :
    (∑ σ : Equiv.Perm (Fin N), if P σ then ((Equiv.Perm.sign σ : ℤ) : R) * g σ else 0) = 0 := by
  classical
  let S_pos : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter (fun σ => P σ ∧ Equiv.Perm.sign σ = 1)
  let S_neg : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter (fun σ => P σ ∧ Equiv.Perm.sign σ = -1)
  have hsplit :
      (∑ σ : Equiv.Perm (Fin N), if P σ then ((Equiv.Perm.sign σ : ℤ) : R) * g σ else 0) =
        (∑ σ ∈ S_pos, g σ) + ∑ σ ∈ S_neg, (-g σ) := by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter P = S_pos ∪ S_neg := by
      ext σ
      simp only [S_pos, S_neg, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      refine ⟨fun h => ?_, fun h => h.elim And.left And.left⟩
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · exact Or.inl ⟨h, hs⟩
      · exact Or.inr ⟨h, hs⟩
    have hdj : Disjoint S_pos S_neg := by
      rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [S_pos, S_neg, Finset.mem_filter] at h1 h2
      have : (1 : ℤˣ) = -1 := h1.2.2.symm.trans h2.2.2
      exact absurd this (by decide)
    rw [hfilt, Finset.sum_union hdj]
    congr 1
    · refine Finset.sum_congr rfl (fun σ hσ => ?_)
      simp only [S_pos, Finset.mem_filter] at hσ
      rw [hσ.2.2]; simp
    · refine Finset.sum_congr rfl (fun σ hσ => ?_)
      simp only [S_neg, Finset.mem_filter] at hσ
      rw [hσ.2.2]; simp
  rw [hsplit]
  have hneg : (∑ σ ∈ S_neg, (-g σ)) = -(∑ σ ∈ S_pos, g σ) := by
    rw [Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_bij (fun σ _ => Equiv.swap a b * σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [S_neg, S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨(hP σ).mpr hσ.1, ?_⟩
      rw [map_mul, Equiv.Perm.sign_swap hab, hσ.2]; decide
    · intro σ1 _ σ2 _ h
      have := congrArg (fun τ => Equiv.swap a b * τ) h
      simpa [← mul_assoc, Equiv.swap_mul_self] using this
    · intro σ hσ
      refine ⟨Equiv.swap a b * σ, ?_, by simp [← mul_assoc, Equiv.swap_mul_self]⟩
      simp only [S_neg, S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨(hP σ).mpr hσ.1, ?_⟩
      rw [map_mul, Equiv.Perm.sign_swap hab, hσ.2]; decide
    · intro σ _
      exact (hg σ).symm
  rw [hneg, add_neg_cancel]

/-- Step 3A: Reducing the completely unconstrained last matrix `B (Fin.last m)` to `1` via
alternating multilinearity on `Fin (m + 1) → R`. -/
lemma coatom_reduce_last_matrix {R : Type*} [CommRing R] (m : ℕ)
    (B : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    weightedColDetSum (coatomWeight R m) B =
      (B (Fin.last m)).det *
        weightedColDetSum (coatomWeight R m)
          (Function.update B (Fin.last m) (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) := by
  classical
  let Φ : (Fin (m + 1) → R) [⋀^Fin (m + 1)]→ₗ[R] R :=
    { toFun := fun v =>
        weightedColDetSum (coatomWeight R m)
          (Function.update B (Fin.last m) (Matrix.of v)ᵀ)
      map_update_add' := fun {inst} v j x y => by
        have hinst : inst = instDecidableEqFin (m + 1) := Subsingleton.elim _ _
        subst hinst
        let Bv := Function.update B (Fin.last m) (Matrix.of v)ᵀ
        have hB : ∀ w : Fin (m + 1) → R,
            Function.update B (Fin.last m) ((Matrix.of (Function.update v j w))ᵀ) =
              Function.update Bv (Fin.last m) ((Bv (Fin.last m)).updateCol j w) := by
          intro w; funext l; ext r c
          by_cases hl : l = Fin.last m
          · subst hl
            by_cases hc : c = j
            · subst hc; simp [Bv, Matrix.updateCol_self]
            · simp [Bv, Matrix.updateCol_ne hc, Function.update_of_ne hc]
          · simp [Bv, Function.update_of_ne hl]
        change weightedColDetSum (coatomWeight R m)
          (Function.update B (Fin.last m) ((Matrix.of (Function.update v j (x + y)))ᵀ)) = _
        rw [hB (x + y), hB x, hB y]
        unfold weightedColDetSum
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun π _ => ?_)
        rw [colDetProduct_updateCol_add Bv π (Fin.last m) j x y, mul_add]
      map_update_smul' := fun {inst} v j a x => by
        have hinst : inst = instDecidableEqFin (m + 1) := Subsingleton.elim _ _
        subst hinst
        let Bv := Function.update B (Fin.last m) (Matrix.of v)ᵀ
        have hB : ∀ w : Fin (m + 1) → R,
            Function.update B (Fin.last m) ((Matrix.of (Function.update v j w))ᵀ) =
              Function.update Bv (Fin.last m) ((Bv (Fin.last m)).updateCol j w) := by
          intro w; funext l; ext r c
          by_cases hl : l = Fin.last m
          · subst hl
            by_cases hc : c = j
            · subst hc; simp [Bv, Matrix.updateCol_self]
            · simp [Bv, Matrix.updateCol_ne hc, Function.update_of_ne hc]
          · simp [Bv, Function.update_of_ne hl]
        change weightedColDetSum (coatomWeight R m)
          (Function.update B (Fin.last m) ((Matrix.of (Function.update v j (a • x)))ᵀ)) = _
        rw [hB (a • x), hB x]
        unfold weightedColDetSum
        simp only [smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun π _ => ?_)
        rw [colDetProduct_updateCol_smul Bv π (Fin.last m) j a x]
        ring
      map_eq_zero_of_eq' := fun v a b hv hab => by
        unfold weightedColDetSum
        let B' := Function.update B (Fin.last m) (Matrix.of v)ᵀ
        change (∑ π : Fin (m + 1) → Equiv.Perm (Fin (m + 1)),
          coatomWeight R m π * colDetProduct B' π) = 0
        let snocP := fun (π0 : Fin m → Equiv.Perm (Fin (m + 1))) (σ : Equiv.Perm (Fin (m + 1))) =>
          Fin.snoc (α := fun _ => Equiv.Perm (Fin (m + 1))) π0 σ
        let snocEquiv : (Fin m → Equiv.Perm (Fin (m + 1))) × Equiv.Perm (Fin (m + 1)) ≃
            (Fin (m + 1) → Equiv.Perm (Fin (m + 1))) :=
          { toFun := fun p => snocP p.1 p.2
            invFun := fun π => (Fin.init π, π (Fin.last m))
            left_inv := fun ⟨p1, p2⟩ => by
              apply Prod.ext
              · funext i; simp [snocP, Fin.init]
              · simp [snocP]
            right_inv := fun π => Fin.snoc_init_self π }
        rw [← Fintype.sum_equiv snocEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_eq_zero (fun π0 _ => ?_)
        simp only [snocEquiv, Equiv.coe_fn_mk]
        by_cases hpin : ∀ i : Fin m, π0 i i.castSucc = Fin.last m
        · have hw : ∀ σ : Equiv.Perm (Fin (m + 1)),
              coatomWeight R m (snocP π0 σ) =
                (∏ i : Fin m, ((Equiv.Perm.sign (π0 i) : ℤ) : R)) *
                  ((Equiv.Perm.sign σ : ℤ) : R) := by
            intro σ
            unfold coatomWeight
            have hp : ∀ i : Fin m, (snocP π0 σ) i.castSucc i.castSucc = Fin.last m := by
              intro i; simpa [snocP] using hpin i
            rw [if_pos hp, Fin.prod_univ_castSucc]
            simp [snocP]
          simp_rw [hw, mul_assoc, ← Finset.mul_sum]
          suffices h0 : (∑ σ : Equiv.Perm (Fin (m + 1)),
              ((Equiv.Perm.sign σ : ℤ) : R) * colDetProduct B' (snocP π0 σ)) = 0 by
            rw [h0, mul_zero]
          have hcancel := sum_sign_cancel_of_swap_inv (R := R) hab (fun _ => True)
            (fun _ => Iff.rfl)
            (fun σ => colDetProduct B' (snocP π0 σ))
            (fun σ => by
              unfold colDetProduct
              refine Finset.prod_congr rfl (fun c _ => ?_)
              congr 1; ext r k
              dsimp only [colTransversalMatrix]
              by_cases hk : k = Fin.last m
              · subst hk
                simp only [snocP, Fin.snoc_last, B', Function.update_self, Matrix.transpose_apply,
                  Matrix.of_apply, Equiv.Perm.mul_apply]
                by_cases h1 : σ c = a
                · rw [h1, Equiv.swap_apply_left]
                  exact congrFun hv.symm r
                · by_cases h2 : σ c = b
                  · rw [h2, Equiv.swap_apply_right]
                    exact congrFun hv r
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hk
                simp [snocP])
          simpa using hcancel
        · refine Finset.sum_eq_zero (fun σ _ => ?_)
          have hnot : ¬(∀ i : Fin m, (snocP π0 σ) i.castSucc i.castSucc = Fin.last m) := by
            intro h; apply hpin; intro i; simpa [snocP] using h i
          rw [show coatomWeight R m (snocP π0 σ) = 0 from if_neg hnot, zero_mul] }
  let colsLast : Fin (m + 1) → Fin (m + 1) → R := fun j r => B (Fin.last m) r j
  have heq := congrArg (fun (f : (Fin (m + 1) → R) [⋀^Fin (m + 1)]→ₗ[R] R) =>
      f colsLast) (Φ.eq_smul_basis_det (Pi.basisFun R (Fin (m + 1))))
  have hBT : (Matrix.of colsLast)ᵀ = B (Fin.last m) := rfl
  have hUpdSelf : Function.update B (Fin.last m) (B (Fin.last m)) = B :=
    Function.update_eq_self (Fin.last m) B
  have hBasisOne : (Matrix.of (⇑(Pi.basisFun R (Fin (m + 1)))))ᵀ =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) := by
    ext r c
    simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
  have hΦ_eval : Φ colsLast = weightedColDetSum (coatomWeight R m) B := by
    change weightedColDetSum (coatomWeight R m)
      (Function.update B (Fin.last m) (Matrix.of colsLast)ᵀ) = _
    rw [hBT, hUpdSelf]
  have hsmul : (Φ (Pi.basisFun R (Fin (m + 1))) • (Pi.basisFun R (Fin (m + 1))).det) colsLast =
      Φ (Pi.basisFun R (Fin (m + 1))) * (Pi.basisFun R (Fin (m + 1))).det colsLast := rfl
  rw [← hΦ_eval, heq, hsmul, Pi.basisFun_det_apply, mul_comm]
  congr 1
  · exact Matrix.det_transpose (B (Fin.last m))
  · change weightedColDetSum (coatomWeight R m)
      (Function.update B (Fin.last m) (Matrix.of (⇑(Pi.basisFun R (Fin (m + 1)))))ᵀ) = _
    rw [hBasisOne]

/-- `(m + 1) × (m + 1)` block-diagonal embedding `diag(U, d)` of `U : Matrix (Fin m) (Fin m) R`
and bottom-right scalar `d : R`. -/
def coatomBlockMat {R : Type*} [Zero R] {m : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (d : R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  fun r c =>
    if hr : r.1 < m then
      if hc : c.1 < m then U ⟨r.1, hr⟩ ⟨c.1, hc⟩
      else 0
    else
      if c.1 < m then 0 else d

@[simp]
lemma coatomBlockMat_castSucc_castSucc {R : Type*} [Zero R] {m : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (d : R) (r c : Fin m) :
    coatomBlockMat U d r.castSucc c.castSucc = U r c := by
  unfold coatomBlockMat
  simp only [Fin.val_castSucc, r.2, c.2, ↓reduceDIte]

@[simp]
lemma coatomBlockMat_last_castSucc {R : Type*} [Zero R] {m : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (d : R) (c : Fin m) :
    coatomBlockMat U d (Fin.last m) c.castSucc = 0 := by
  unfold coatomBlockMat
  simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, Fin.val_castSucc, c.2, ↓reduceIte]

@[simp]
lemma coatomBlockMat_castSucc_last {R : Type*} [Zero R] {m : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (d : R) (r : Fin m) :
    coatomBlockMat U d r.castSucc (Fin.last m) = 0 := by
  unfold coatomBlockMat
  simp only [Fin.val_castSucc, r.2, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]

@[simp]
lemma coatomBlockMat_last_last {R : Type*} [Zero R] {m : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (d : R) :
    coatomBlockMat U d (Fin.last m) (Fin.last m) = d := by
  unfold coatomBlockMat
  simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]

lemma coatomBlockMat_one_one {R : Type*} [CommRing R] (m : ℕ) :
    coatomBlockMat (1 : Matrix (Fin m) (Fin m) R) (1 : R) =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) := by
  ext r c
  refine Fin.lastCases ?_ (fun r0 => ?_) r
  · refine Fin.lastCases ?_ (fun c0 => ?_) c
    · simp
    · simp [(Fin.castSucc_ne_last c0).symm]
  · refine Fin.lastCases ?_ (fun c0 => ?_) c
    · simp [Fin.castSucc_ne_last r0]
    · simp [Matrix.one_apply, Fin.castSucc_inj]

/-- Leibniz expansion lemma: if row `Fin.last m` of `A` vanishes outside column `c₀`, then
`A.det` equals `A (Fin.last m) c₀` times the determinant of `A` with column `c₀` replaced by
`e_{Fin.last m}`. -/
lemma det_pull_last_row_unique_col {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (c0 : Fin (m + 1))
    (hrow : ∀ c : Fin (m + 1), c ≠ c0 → A (Fin.last m) c = 0) :
    A.det = A (Fin.last m) c0 *
      (A.updateCol c0 (fun r => if r = Fin.last m then 1 else 0)).det := by
  classical
  let A1 := A.updateCol c0 (fun r => if r = Fin.last m then 1 else 0)
  rw [Matrix.det_apply' A, Matrix.det_apply' A1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  by_cases hσ : σ c0 = Fin.last m
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0)]
    have hc0 : A1 (Fin.last m) c0 = 1 := by
      dsimp only [A1]; rw [Matrix.updateCol_self, if_pos rfl]
    have her : (∏ c ∈ Finset.univ.erase c0, A (σ c) c) =
        (∏ c ∈ Finset.univ.erase c0, A1 (σ c) c) := by
      refine Finset.prod_congr rfl (fun c hc => ?_)
      have hne : c ≠ c0 := (Finset.mem_erase.mp hc).1
      dsimp only [A1]; rw [Matrix.updateCol_ne hne]
    rw [hσ, hc0, her]
    ring
  · have hcol_bad : σ.symm (Fin.last m) ≠ c0 := by
      intro h; apply hσ; rw [← h, Equiv.apply_symm_apply]
    let cb := σ.symm (Fin.last m)
    have hA_zero : (∏ c : Fin (m + 1), A (σ c) c) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ cb) ?_
      dsimp only [cb]; rw [Equiv.apply_symm_apply]; exact hrow _ hcol_bad
    have hA1_zero : (∏ c : Fin (m + 1), A1 (σ c) c) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ cb) ?_
      dsimp only [A1, cb]; rw [Matrix.updateCol_ne hcol_bad, Equiv.apply_symm_apply]
      exact hrow _ hcol_bad
    simp [hA_zero, hA1_zero]

lemma det_hyperplane_eq_mul_coatomBlockMat {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (hH : ∀ j : Fin m, M (Fin.last m) j.castSucc = 0) :
    M.det = M (Fin.last m) (Fin.last m) *
      (coatomBlockMat (Matrix.of (fun r j : Fin m => M r.castSucc j.castSucc)) (1 : R)).det := by
  let U : Matrix (Fin m) (Fin m) R := Matrix.of (fun r j : Fin m => M r.castSucc j.castSucc)
  have hrow : ∀ c : Fin (m + 1), c ≠ Fin.last m → M (Fin.last m) c = 0 := by
    intro c hc
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hc
    exact hH j
  rw [det_pull_last_row_unique_col M (Fin.last m) hrow]
  congr 2
  ext r c
  refine Fin.lastCases ?_ (fun c0 => ?_) c
  · refine Fin.lastCases ?_ (fun r0 => ?_) r
    · change (M.updateCol (Fin.last m) _) (Fin.last m) (Fin.last m) = coatomBlockMat U 1 (Fin.last m) (Fin.last m)
      rw [Matrix.updateCol_self, coatomBlockMat_last_last, if_pos rfl]
    · change (M.updateCol (Fin.last m) _) r0.castSucc (Fin.last m) = coatomBlockMat U 1 r0.castSucc (Fin.last m)
      rw [Matrix.updateCol_self, coatomBlockMat_castSucc_last, if_neg (Fin.castSucc_ne_last r0)]
  · refine Fin.lastCases ?_ (fun r0 => ?_) r
    · change (M.updateCol (Fin.last m) _) (Fin.last m) c0.castSucc = coatomBlockMat U 1 (Fin.last m) c0.castSucc
      rw [Matrix.updateCol_ne (Fin.castSucc_ne_last c0), coatomBlockMat_last_castSucc, hH c0]
    · change (M.updateCol (Fin.last m) _) r0.castSucc c0.castSucc = coatomBlockMat U 1 r0.castSucc c0.castSucc
      rw [Matrix.updateCol_ne (Fin.castSucc_ne_last c0), coatomBlockMat_castSucc_castSucc]; rfl

/-- Step 3B: Reducing one hyperplane-constrained matrix `B k.castSucc` (`k : Fin m`) to `1`
once `B (Fin.last m) = 1`. -/
lemma coatom_reduce_one_hyperplane_matrix {R : Type*} [CommRing R] {m : ℕ}
    (B : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (hLast : B (Fin.last m) = 1)
    (hH : ∀ i j : Fin m, B i.castSucc (Fin.last m) j.castSucc = 0)
    (k : Fin m) :
    weightedColDetSum (coatomWeight R m) B =
      (B k.castSucc).det *
        weightedColDetSum (coatomWeight R m)
          (Function.update B k.castSucc (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) := by
  classical
  let M := B k.castSucc
  let U : Matrix (Fin m) (Fin m) R := Matrix.of (fun r j => M r.castSucc j.castSucc)
  let d : R := M (Fin.last m) (Fin.last m)
  have hPullD :
      weightedColDetSum (coatomWeight R m) B =
        d * weightedColDetSum (coatomWeight R m)
          (Function.update B k.castSucc (coatomBlockMat U 1)) := by
    unfold weightedColDetSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    by_cases hpin : ∀ i : Fin m, π i.castSucc i.castSucc = Fin.last m
    · by_cases hlast_pin : π (Fin.last m) (Fin.last m) = Fin.last m
      · rw [← mul_assoc, mul_comm d, mul_assoc]
        congr 1
        unfold colDetProduct
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k.castSucc),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k.castSucc),
            ← mul_assoc]
        have herase :
            (∏ c ∈ Finset.univ.erase k.castSucc, (colTransversalMatrix B π c).det) =
              (∏ c ∈ Finset.univ.erase k.castSucc,
                (colTransversalMatrix (Function.update B k.castSucc (coatomBlockMat U 1)) π c).det) := by
          refine Finset.prod_congr rfl (fun c hc => ?_)
          have hne_c : c ≠ k.castSucc := (Finset.mem_erase.mp hc).1
          have hne_last : π k.castSucc c ≠ Fin.last m := by
            intro h; apply hne_c
            exact (π k.castSucc).injective (h.trans (hpin k).symm)
          obtain ⟨j0, hj0⟩ := Fin.eq_castSucc_of_ne_last hne_last
          congr 1; ext r l
          dsimp only [colTransversalMatrix]
          by_cases hl : l = k.castSucc
          · subst hl
            rw [Function.update_self, ← hj0]
            refine Fin.lastCases ?_ (fun r0 => ?_) r
            · rw [coatomBlockMat_last_castSucc, hH k j0]
            · rw [coatomBlockMat_castSucc_castSucc]; rfl
          · rw [Function.update_of_ne hl]
        rw [herase]
        congr 1
        have hrow_k : ∀ l : Fin (m + 1), l ≠ k.castSucc →
            colTransversalMatrix B π k.castSucc (Fin.last m) l = 0 := by
          intro l
          refine Fin.lastCases ?_ (fun i0 => ?_) l
          · intro _
            dsimp only [colTransversalMatrix]
            rw [hLast]
            have hne_m : π (Fin.last m) k.castSucc ≠ Fin.last m := by
              intro h
              exact Fin.castSucc_ne_last k
                ((π (Fin.last m)).injective (h.trans hlast_pin.symm))
            simp [hne_m.symm]
          · intro hl
            dsimp only [colTransversalMatrix]
            have hne_ik : i0 ≠ k := fun h => hl (congrArg Fin.castSucc h)
            have hne_m : π i0.castSucc k.castSucc ≠ Fin.last m := by
              intro h
              exact hne_ik.symm (Fin.castSucc_inj.mp
                ((π i0.castSucc).injective (h.trans (hpin i0).symm)))
            obtain ⟨j0, hj0⟩ := Fin.eq_castSucc_of_ne_last hne_m
            rw [← hj0]
            exact hH i0 j0
        rw [det_pull_last_row_unique_col (colTransversalMatrix B π k.castSucc) k.castSucc hrow_k]
        have hentry : colTransversalMatrix B π k.castSucc (Fin.last m) k.castSucc = d := by
          dsimp only [colTransversalMatrix, d, M]
          rw [hpin k]
        rw [hentry]
        congr 2
        ext r l
        by_cases hl : l = k.castSucc
        · subst hl
          rw [Matrix.updateCol_self]
          dsimp only [colTransversalMatrix]
          rw [Function.update_self, hpin k]
          refine Fin.lastCases ?_ (fun r0 => ?_) r
          · rw [coatomBlockMat_last_last, if_pos rfl]
          · rw [coatomBlockMat_castSucc_last, if_neg (Fin.castSucc_ne_last r0)]
        · rw [Matrix.updateCol_ne hl]
          dsimp only [colTransversalMatrix]
          rw [Function.update_of_ne hl]
      · have hzero : ∀ B' : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) R,
            B' (Fin.last m) = 1 →
            (∀ i j : Fin m, B' i.castSucc (Fin.last m) j.castSucc = 0) →
            colDetProduct B' π = 0 := by
          intro B' hL' hH'
          unfold colDetProduct
          refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last m)) ?_
          apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last m)
          intro l
          dsimp only [colTransversalMatrix]
          refine Fin.lastCases ?_ (fun i0 => ?_) l
          · rw [hL']
            simp [Ne.symm hlast_pin]
          · have hne_m : π i0.castSucc (Fin.last m) ≠ Fin.last m := by
              intro h
              exact (Fin.castSucc_ne_last i0).symm
                ((π i0.castSucc).injective (h.trans (hpin i0).symm))
            obtain ⟨j0, hj0⟩ := Fin.eq_castSucc_of_ne_last hne_m
            rw [← hj0]
            exact hH' i0 j0
        have hL_upd : (Function.update B k.castSucc (coatomBlockMat U 1)) (Fin.last m) = 1 := by
          rw [Function.update_of_ne (Fin.castSucc_ne_last k).symm, hLast]
        have hH_upd : ∀ i j : Fin m,
            (Function.update B k.castSucc (coatomBlockMat U 1)) i.castSucc (Fin.last m) j.castSucc = 0 := by
          intro i j
          by_cases hik : i = k
          · subst hik; rw [Function.update_self, coatomBlockMat_last_castSucc]
          · rw [Function.update_of_ne (fun h => hik (Fin.castSucc_inj.mp h))]
            exact hH i j
        simp [hzero B hLast hH, hzero _ hL_upd hH_upd]
    · simp [coatomWeight, hpin]
  let liftCol : (Fin m → R) → (Fin (m + 1) → R) := fun w r =>
    if hr : r.1 < m then w ⟨r.1, hr⟩ else 0
  have hlift_add : ∀ x y : Fin m → R, liftCol (x + y) = liftCol x + liftCol y := by
    intro x y; ext r; dsimp only [liftCol, Pi.add_apply]
    by_cases hr : r.1 < m <;> simp [hr]
  have hlift_smul : ∀ (a : R) (x : Fin m → R), liftCol (a • x) = a • liftCol x := by
    intro a x; ext r; dsimp only [liftCol, Pi.smul_apply, smul_eq_mul]
    by_cases hr : r.1 < m <;> simp [hr]
  have hblock_upd : ∀ [DecidableEq (Fin m)] (v : Fin m → Fin m → R) (j : Fin m) (w : Fin m → R),
      coatomBlockMat (Matrix.of (Function.update v j w))ᵀ (1 : R) =
        (coatomBlockMat (Matrix.of v)ᵀ (1 : R)).updateCol j.castSucc (liftCol w) := by
    intro _ v j w; ext r c
    refine Fin.lastCases ?_ (fun c0 => ?_) c
    · rw [Matrix.updateCol_ne (Fin.castSucc_ne_last j).symm]
      refine Fin.lastCases ?_ (fun r0 => ?_) r <;> simp
    · by_cases hcj : c0 = j
      · subst hcj
        rw [Matrix.updateCol_self]
        refine Fin.lastCases ?_ (fun r0 => ?_) r
        · simp [liftCol]
        · simp [liftCol, r0.2]
      · rw [Matrix.updateCol_ne (fun h => hcj (Fin.castSucc_inj.mp h))]
        refine Fin.lastCases ?_ (fun r0 => ?_) r
        · simp
        · simp [Function.update_of_ne hcj]
  let Φk : (Fin m → R) [⋀^Fin m]→ₗ[R] R :=
    { toFun := fun v =>
        weightedColDetSum (coatomWeight R m)
          (Function.update B k.castSucc (coatomBlockMat (Matrix.of v)ᵀ 1))
      map_update_add' := fun {inst} v j x y => by
        change weightedColDetSum (coatomWeight R m)
          (Function.update B k.castSucc (coatomBlockMat (Matrix.of (@Function.update _ _ inst v j (x + y)))ᵀ 1)) = _
        rw [@hblock_upd inst v j (x + y), @hblock_upd inst v j x, @hblock_upd inst v j y, hlift_add]
        unfold weightedColDetSum
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun π _ => ?_)
        let Bv := Function.update B k.castSucc (coatomBlockMat (Matrix.of v)ᵀ 1)
        have hBv : ∀ w : Fin (m + 1) → R,
            Function.update B k.castSucc ((coatomBlockMat (Matrix.of v)ᵀ 1).updateCol j.castSucc w) =
              Function.update Bv k.castSucc ((Bv k.castSucc).updateCol j.castSucc w) := by
          intro w; simp [Bv]
        rw [hBv (liftCol x + liftCol y), hBv (liftCol x), hBv (liftCol y),
          colDetProduct_updateCol_add Bv π k.castSucc j.castSucc (liftCol x) (liftCol y), mul_add]
      map_update_smul' := fun {inst} v j a x => by
        change weightedColDetSum (coatomWeight R m)
          (Function.update B k.castSucc (coatomBlockMat (Matrix.of (@Function.update _ _ inst v j (a • x)))ᵀ 1)) = _
        rw [@hblock_upd inst v j (a • x), @hblock_upd inst v j x, hlift_smul]
        unfold weightedColDetSum
        simp only [smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun π _ => ?_)
        let Bv := Function.update B k.castSucc (coatomBlockMat (Matrix.of v)ᵀ 1)
        have hBv : ∀ w : Fin (m + 1) → R,
            Function.update B k.castSucc ((coatomBlockMat (Matrix.of v)ᵀ 1).updateCol j.castSucc w) =
              Function.update Bv k.castSucc ((Bv k.castSucc).updateCol j.castSucc w) := by
          intro w; simp [Bv]
        rw [hBv (a • liftCol x), hBv (liftCol x),
          colDetProduct_updateCol_smul Bv π k.castSucc j.castSucc a (liftCol x)]
        ring
      map_eq_zero_of_eq' := fun v a b hv hab => by
        unfold weightedColDetSum
        let Bv := Function.update B k.castSucc (coatomBlockMat (Matrix.of v)ᵀ 1)
        change (∑ π : Fin (m + 1) → Equiv.Perm (Fin (m + 1)),
          coatomWeight R m π * colDetProduct Bv π) = 0
        let splitAtK : ({f : Fin (m + 1) → Equiv.Perm (Fin (m + 1)) // f k.castSucc = 1}) ×
            Equiv.Perm (Fin (m + 1)) ≃ (Fin (m + 1) → Equiv.Perm (Fin (m + 1))) :=
          { toFun := fun p => Function.update p.1.1 k.castSucc p.2
            invFun := fun π => (⟨Function.update π k.castSucc 1, Function.update_self _ _ _⟩, π k.castSucc)
            left_inv := fun ⟨⟨f, hf⟩, σ⟩ => by
              apply Prod.ext
              · apply Subtype.ext; funext l
                by_cases h : l = k.castSucc
                · subst h; simp [hf]
                · simp [Function.update_of_ne h]
              · simp
            right_inv := fun π => by
              funext l
              by_cases hl : l = k.castSucc
              · subst hl; simp
              · simp [Function.update_of_ne hl] }
        rw [← Fintype.sum_equiv splitAtK _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_eq_zero (fun f0 _ => ?_)
        simp only [splitAtK, Equiv.coe_fn_mk]
        by_cases hother : ∀ i : Fin m, i ≠ k → f0.1 i.castSucc i.castSucc = Fin.last m
        · have hab_cast : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_inj.mp h)
          let otherSign : R :=
            ∏ l ∈ Finset.univ.erase k.castSucc, ((Equiv.Perm.sign (f0.1 l) : ℤ) : R)
          have hterm : ∀ σ : Equiv.Perm (Fin (m + 1)),
              coatomWeight R m (Function.update f0.1 k.castSucc σ) *
                colDetProduct Bv (Function.update f0.1 k.castSucc σ) =
              otherSign * (if σ k.castSucc = Fin.last m then
                ((Equiv.Perm.sign σ : ℤ) : R) *
                  colDetProduct Bv (Function.update f0.1 k.castSucc σ) else 0) := by
            intro σ
            unfold coatomWeight
            have hcond : (∀ i : Fin m,
                (Function.update f0.1 k.castSucc σ) i.castSucc i.castSucc = Fin.last m) ↔
                σ k.castSucc = Fin.last m := by
              constructor
              · intro h; simpa using h k
              · intro h i
                by_cases hik : i = k
                · subst hik; simpa using h
                · rw [Function.update_of_ne (fun hc => hik (Fin.castSucc_inj.mp hc))]
                  exact hother i hik
            by_cases hs : σ k.castSucc = Fin.last m
            · rw [if_pos (hcond.mpr hs), if_pos hs]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k.castSucc)]
              have her : (∏ l ∈ Finset.univ.erase k.castSucc,
                  ((Equiv.Perm.sign ((Function.update f0.1 k.castSucc σ) l) : ℤ) : R)) = otherSign := by
                refine Finset.prod_congr rfl (fun l hl => ?_)
                rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
              rw [Function.update_self, her]
              ring
            · rw [if_neg (fun h => hs (hcond.mp h)), if_neg hs, zero_mul, mul_zero]
          simp_rw [hterm, ← Finset.mul_sum]
          suffices h0 : (∑ σ : Equiv.Perm (Fin (m + 1)),
              if σ k.castSucc = Fin.last m then
                ((Equiv.Perm.sign σ : ℤ) : R) *
                  colDetProduct Bv (Function.update f0.1 k.castSucc σ) else 0) = 0 by
            rw [h0, mul_zero]
          exact sum_sign_cancel_of_swap_inv (R := R) hab_cast
            (fun σ => σ k.castSucc = Fin.last m)
            (fun σ => by
              change Equiv.swap a.castSucc b.castSucc (σ k.castSucc) = Fin.last m ↔
                σ k.castSucc = Fin.last m
              constructor
              · intro h
                have h2 := congrArg (Equiv.swap a.castSucc b.castSucc) h
                rw [Equiv.swap_apply_self,
                    Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm] at h2
                exact h2
              · intro h
                rw [h, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm])
            (fun σ => colDetProduct Bv (Function.update f0.1 k.castSucc σ))
            (fun σ => by
              unfold colDetProduct
              refine Finset.prod_congr rfl (fun c _ => ?_)
              congr 1; ext r l
              dsimp only [colTransversalMatrix]
              by_cases hl : l = k.castSucc
              · subst hl
                simp only [Function.update_self, Bv, Equiv.Perm.mul_apply]
                by_cases h1 : σ c = a.castSucc
                · rw [h1, Equiv.swap_apply_left]
                  refine Fin.lastCases ?_ (fun r0 => ?_) r
                  · simp
                  · simp only [coatomBlockMat_castSucc_castSucc, Matrix.transpose_apply,
                      Matrix.of_apply]
                    exact congrFun hv.symm r0
                · by_cases h2 : σ c = b.castSucc
                  · rw [h2, Equiv.swap_apply_right]
                    refine Fin.lastCases ?_ (fun r0 => ?_) r
                    · simp
                    · simp only [coatomBlockMat_castSucc_castSucc, Matrix.transpose_apply,
                        Matrix.of_apply]
                      exact congrFun hv r0
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              · simp [Function.update_of_ne hl])
        · refine Finset.sum_eq_zero (fun σ _ => ?_)
          have hnot : ¬(∀ i : Fin m,
              (Function.update f0.1 k.castSucc σ) i.castSucc i.castSucc = Fin.last m) := by
            intro h; apply hother; intro i hik
            have hi := h i
            rwa [Function.update_of_ne (fun hc => hik (Fin.castSucc_inj.mp hc))] at hi
          rw [show coatomWeight R m (Function.update f0.1 k.castSucc σ) = 0 from if_neg hnot, zero_mul] }
  let Ψdet : (Fin m → R) [⋀^Fin m]→ₗ[R] R :=
    { toFun := fun v => (coatomBlockMat (Matrix.of v)ᵀ (1 : R)).det
      map_update_add' := fun {inst} v j x y => by
        change (coatomBlockMat (Matrix.of (@Function.update _ _ inst v j (x + y)))ᵀ (1 : R)).det = _
        rw [@hblock_upd inst v j (x + y), @hblock_upd inst v j x, @hblock_upd inst v j y,
            hlift_add, Matrix.det_updateCol_add]
      map_update_smul' := fun {inst} v j a x => by
        change (coatomBlockMat (Matrix.of (@Function.update _ _ inst v j (a • x)))ᵀ (1 : R)).det = _
        rw [@hblock_upd inst v j (a • x), @hblock_upd inst v j x,
            hlift_smul, Matrix.det_updateCol_smul, smul_eq_mul]
      map_eq_zero_of_eq' := fun v a b hv hab => by
        have hab_cast : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_inj.mp h)
        apply Matrix.det_zero_of_column_eq hab_cast
        intro r
        refine Fin.lastCases ?_ (fun r0 => ?_) r
        · simp
        · simp only [coatomBlockMat_castSucc_castSucc, Matrix.transpose_apply, Matrix.of_apply]
          exact congrFun hv r0 }
  let colsU : Fin m → Fin m → R := fun j r => U r j
  have hBasisM : (Matrix.of (⇑(Pi.basisFun R (Fin m))))ᵀ = (1 : Matrix (Fin m) (Fin m) R) := by
    ext r c; simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
  have hUT : (Matrix.of colsU)ᵀ = U := rfl
  have hUdetT : (Matrix.of colsU).det = U.det := Matrix.det_transpose U
  have hDetBlock : (coatomBlockMat U (1 : R)).det = U.det := by
    have heq := congrArg (fun (f : (Fin m → R) [⋀^Fin m]→ₗ[R] R) => f colsU)
      (Ψdet.eq_smul_basis_det (Pi.basisFun R (Fin m)))
    have hLHS_det : Ψdet colsU = (coatomBlockMat U (1 : R)).det := by
      change (coatomBlockMat (Matrix.of colsU)ᵀ (1 : R)).det = _; rw [hUT]
    have hRHS_det : (Ψdet (Pi.basisFun R (Fin m)) • (Pi.basisFun R (Fin m)).det) colsU =
        Ψdet (Pi.basisFun R (Fin m)) * (Pi.basisFun R (Fin m)).det colsU := rfl
    have hΨ1 : Ψdet (Pi.basisFun R (Fin m)) = 1 := by
      change (coatomBlockMat (Matrix.of (⇑(Pi.basisFun R (Fin m))))ᵀ (1 : R)).det = 1
      rw [hBasisM, coatomBlockMat_one_one, Matrix.det_one]
    rw [← hLHS_det, heq, hRHS_det, hΨ1, one_mul, Pi.basisFun_det_apply, hUdetT]
  have hM_det : (B k.castSucc).det = d * U.det := by
    rw [det_hyperplane_eq_mul_coatomBlockMat M (hH k), hDetBlock]
  have hΦk := congrArg (fun (f : (Fin m → R) [⋀^Fin m]→ₗ[R] R) => f colsU)
    (Φk.eq_smul_basis_det (Pi.basisFun R (Fin m)))
  have hΦk_lhs : Φk colsU =
      weightedColDetSum (coatomWeight R m)
        (Function.update B k.castSucc (coatomBlockMat U 1)) := by
    change weightedColDetSum (coatomWeight R m)
      (Function.update B k.castSucc (coatomBlockMat (Matrix.of colsU)ᵀ 1)) = _
    rw [hUT]
  have hΦk_rhs : (Φk (Pi.basisFun R (Fin m)) • (Pi.basisFun R (Fin m)).det) colsU =
      Φk (Pi.basisFun R (Fin m)) * (Pi.basisFun R (Fin m)).det colsU := rfl
  have hΦk_basis : Φk (Pi.basisFun R (Fin m)) =
      weightedColDetSum (coatomWeight R m)
        (Function.update B k.castSucc (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) := by
    change weightedColDetSum (coatomWeight R m)
      (Function.update B k.castSucc (coatomBlockMat (Matrix.of (⇑(Pi.basisFun R (Fin m))))ᵀ 1)) = _
    rw [hBasisM, coatomBlockMat_one_one]
  rw [hPullD, ← hΦk_lhs, hΦk, hΦk_rhs, Pi.basisFun_det_apply, hΦk_basis, hUdetT,
      mul_comm (weightedColDetSum _ _), ← mul_assoc, ← hM_det]

/-- **Unconstrained-Last-Basis Hyperplane-Coatom Zappa Identity**:
For any `m : ℕ`, any commutative ring `R`, and any `m + 1` matrices
`B : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) R` such that `B_0, ..., B_{m-1}` have their
first `m` columns in the coordinate hyperplane `{x_m = 0}` while `B_m` (`B (Fin.last m)`) is
**completely unconstrained**,
`weightedColDetSum (coatomWeight R m) B = (zatConst m : R) * ∏ k : Fin (m + 1), (B k).det`. -/
theorem hyperplane_coatom_zappa_identity {R : Type*} [CommRing R] {m : ℕ}
    (B : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (hH : ∀ i j : Fin m, B i.castSucc (Fin.last m) j.castSucc = 0) :
    weightedColDetSum (coatomWeight R m) B =
      ((zatConst m : ℤ) : R) * ∏ k : Fin (m + 1), (B k).det := by
  classical
  rw [coatom_reduce_last_matrix m B]
  let B0 := Function.update B (Fin.last m) (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
  have hB0_last : B0 (Fin.last m) = 1 := Function.update_self _ _ _
  have hB0_H : ∀ i j : Fin m, B0 i.castSucc (Fin.last m) j.castSucc = 0 := by
    intro i j
    dsimp only [B0]
    rw [Function.update_of_ne (Fin.castSucc_ne_last i)]
    exact hH i j
  have hInd : ∀ (s : Finset (Fin m))
      (B' : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) R),
      B' (Fin.last m) = 1 →
      (∀ i j : Fin m, B' i.castSucc (Fin.last m) j.castSucc = 0) →
      (∀ i : Fin m, i ∉ s → B' i.castSucc = 1) →
      weightedColDetSum (coatomWeight R m) B' =
        (∏ i ∈ s, (B' i.castSucc).det) *
          weightedColDetSum (coatomWeight R m)
            (fun _ => (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro B' hL' _ hOut
      have hAll1 : B' = (fun _ => (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) := by
        funext l
        refine Fin.lastCases hL' (fun i => hOut i (by simp)) l
      rw [hAll1, Finset.prod_empty, one_mul]
    | @insert k s hk ih =>
      intro B' hL' hH' hOut
      rw [coatom_reduce_one_hyperplane_matrix B' hL' hH' k]
      let B'' := Function.update B' k.castSucc (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
      have hL'' : B'' (Fin.last m) = 1 := by
        dsimp only [B'']; rw [Function.update_of_ne (Fin.castSucc_ne_last k).symm, hL']
      have hH'' : ∀ i j : Fin m, B'' i.castSucc (Fin.last m) j.castSucc = 0 := by
        intro i j
        dsimp only [B'']
        by_cases hik : i = k
        · subst hik
          rw [Function.update_self]
          simp [(Fin.castSucc_ne_last j).symm]
        · rw [Function.update_of_ne (fun h => hik (Fin.castSucc_inj.mp h))]
          exact hH' i j
      have hOut'' : ∀ i : Fin m, i ∉ s → B'' i.castSucc = 1 := by
        intro i hi
        dsimp only [B'']
        by_cases hik : i = k
        · subst hik; exact Function.update_self _ _ _
        · rw [Function.update_of_ne (fun h => hik (Fin.castSucc_inj.mp h))]
          exact hOut i (by simp [Finset.mem_insert, hik, hi])
      rw [ih B'' hL'' hH'' hOut'', Finset.prod_insert hk]
      have hprod_eq : (∏ i ∈ s, (B'' i.castSucc).det) = ∏ i ∈ s, (B' i.castSucc).det := by
        refine Finset.prod_congr rfl (fun i hi => ?_)
        have hik : i ≠ k := fun h => hk (h ▸ hi)
        dsimp only [B'']
        rw [Function.update_of_ne (fun h => hik (Fin.castSucc_inj.mp h))]
      rw [hprod_eq, mul_assoc]
  rw [hInd Finset.univ B0 hB0_last hB0_H (fun i hi => (hi (Finset.mem_univ i)).elim)]
  have hprod_B0 : (∏ i : Fin m, (B0 i.castSucc).det) = ∏ i : Fin m, (B i.castSucc).det := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    dsimp only [B0]
    rw [Function.update_of_ne (Fin.castSucc_ne_last i)]
  rw [hprod_B0, ← zatConst_cast R m, Fin.prod_univ_castSucc]
  ring

end TruthMines.RotasBasisConjecture
