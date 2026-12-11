import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TruthMines.RotaBasisConjecture.Defs

set_option autoImplicit false

namespace TruthMines.RotaBasisConjecture

/-!
# Latin Squares, Alon–Tarsi Constants, Odd-Order Vanishing Barrier, and Huang–Rota–Onn Theorem

This module develops the algebraic bridge between Alon and Tarsi's Latin-square parity problem
(*Combinatorica* 12:125–140, 1992) and Rota's Basis Conjecture (Huang and Rota, *Adv. Math.*
107:280–330, 1994; Onn, *Adv. Math.* 126:21–38, 1997):

1. **Computable Latin Squares and Alon–Tarsi Number `alonTarsiNumber n : ℤ`**:
   Representing an `n × n` grid whose rows are permutations `τ : Fin n → Equiv.Perm (Fin n)` with
   injective columns (`IsLatinRowTuple τ`), we construct computable column permutations via
   structural finite search (`equivOfInjectiveFin`) so `alonTarsiNumber n` is kernel-computable.
2. **Odd-Dimension Alon–Tarsi Parity Vanishing Barrier (`alonTarsiNumber_eq_zero_of_odd`)**:
   For every odd `n ≥ 3`, swapping columns `0` and `1` is a Latin-preserving involution negating
   `latinSign`, proving `alonTarsiNumber n = 0` (and `ELS(n) = OLS(n)`).
3. **Huang–Rota–Onn Multilinear Determinant Identity (`huang_rota_onn_determinant_identity`)**:
   Over **every** commutative ring `R` and **every** `n : ℕ`,
   `∑ π, (∏ i, sign (π i)) * (∏ j, det (transversalMatrix A π j)) = alonTarsiNumber n * ∏ i, det (A i)`.
4. **Alon–Tarsi → Vector-Space Rota's Basis Conjecture (`rotaVectorSpaceConjecture_of_alonTarsi_ne_zero`)**
   and the **Odd-Dimension Huang–Rota–Onn Polynomial Vanishing Barrier**.
-/

/-- Structurally recursive bounded search on `Fin n`, avoiding `WellFounded.fix` so pure-kernel
`decide` reduces column inversions directly. -/
def findFinAux {n : ℕ} (pred : Fin n → Bool) : ℕ → Option (Fin n)
  | 0 => none
  | k + 1 =>
      if hk : k < n then
        if pred ⟨k, hk⟩ then some ⟨k, hk⟩ else findFinAux pred k
      else
        findFinAux pred k

theorem findFinAux_spec {n : ℕ} (pred : Fin n → Bool) :
    ∀ k : ℕ, k ≤ n → (∃ i : Fin n, i.1 < k ∧ pred i = true) →
      ∃ i : Fin n, findFinAux pred k = some i ∧ pred i = true
  | 0, _, ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i.1)
  | k + 1, hk_le, ⟨i, hi_lt, hpi⟩ => by
      have hk : k < n := Nat.lt_of_succ_le hk_le
      rw [findFinAux]
      simp only [hk, ↓reduceDIte]
      by_cases hpk : pred ⟨k, hk⟩ = true
      · simp only [hpk, ↓reduceIte]
        exact ⟨⟨k, hk⟩, rfl, hpk⟩
      · simp only [hpk, Bool.false_eq_true, ↓reduceIte]
        have hik : i.1 ≠ k := by
          intro heq
          have hi_eq : i = ⟨k, hk⟩ := Fin.ext heq
          exact hpk (hi_eq ▸ hpi)
        exact findFinAux_spec pred k (Nat.le_of_lt hk) ⟨i, by omega, hpi⟩

/-- Computable inverse of an injective map `f : Fin n → Fin n`. -/
def invOfInjectiveFin {n : ℕ} (f : Fin n → Fin n) (y : Fin n) : Fin n :=
  match findFinAux (fun i => decide (f i = y)) n with
  | some i => i
  | none => y

theorem apply_invOfInjectiveFin {n : ℕ} {f : Fin n → Fin n}
    (hf : Function.Injective f) (y : Fin n) :
    f (invOfInjectiveFin f y) = y := by
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩
  obtain ⟨i₀, rfl⟩ := hbij.2 y
  obtain ⟨i, hfind, hpred⟩ := findFinAux_spec (fun i => decide (f i = f i₀)) n (le_refl n)
    ⟨i₀, i₀.2, decide_eq_true rfl⟩
  unfold invOfInjectiveFin
  rw [hfind]
  exact of_decide_eq_true hpred

/-- Computable `Equiv.Perm (Fin n)` constructed from an injective map `f : Fin n → Fin n`. -/
def equivOfInjectiveFin {n : ℕ} (f : Fin n → Fin n)
    (hf : Function.Injective f) : Equiv.Perm (Fin n) where
  toFun := f
  invFun := invOfInjectiveFin f
  left_inv x := hf (apply_invOfInjectiveFin hf (f x))
  right_inv y := apply_invOfInjectiveFin hf y

/-- An `n`-tuple of row permutations `τ : Fin n → Equiv.Perm (Fin n)` forms an `n × n` Latin square
when every column `i ↦ τ i j` (`j : Fin n`) is injective (hence a permutation of `Fin n`). -/
def IsLatinRowTuple {n : ℕ} (τ : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ j : Fin n, Function.Injective (fun i : Fin n => τ i j)

instance instDecidableIsLatinRowTuple {n : ℕ} : DecidablePred (@IsLatinRowTuple n) := by
  intro τ
  unfold IsLatinRowTuple Function.Injective
  infer_instance

/-- The finite set of all `n × n` Latin squares. -/
def latinSquareFinset (n : ℕ) : Finset (Fin n → Equiv.Perm (Fin n)) :=
  Finset.univ.filter IsLatinRowTuple

/-- The `j`-th column permutation `i ↦ τ i j` of a Latin square `τ`. -/
def colPermOfLatin {n : ℕ} {τ : Fin n → Equiv.Perm (Fin n)}
    (hτ : IsLatinRowTuple τ) (j : Fin n) : Equiv.Perm (Fin n) :=
  equivOfInjectiveFin (fun i => τ i j) (hτ j)

@[simp]
theorem colPermOfLatin_apply {n : ℕ} {τ : Fin n → Equiv.Perm (Fin n)}
    (hτ : IsLatinRowTuple τ) (j i : Fin n) :
    colPermOfLatin hτ j i = τ i j := rfl

/-- Product of row-permutation signs of `τ`, valued in `ℤ` (`±1`). -/
def latinRowSign {n : ℕ} (τ : Fin n → Equiv.Perm (Fin n)) : ℤ :=
  ∏ i : Fin n, (Equiv.Perm.sign (τ i) : ℤ)

/-- Product of column-permutation signs of a Latin square `τ`, valued in `ℤ` (`±1`). -/
def latinColSign {n : ℕ} {τ : Fin n → Equiv.Perm (Fin n)} (hτ : IsLatinRowTuple τ) : ℤ :=
  ∏ j : Fin n, (Equiv.Perm.sign (colPermOfLatin hτ j) : ℤ)

/-- Total sign `rowSign * colSign ∈ {1, -1}` of a Latin square `(τ, hτ)`. -/
def latinSign {n : ℕ} {τ : Fin n → Equiv.Perm (Fin n)} (hτ : IsLatinRowTuple τ) : ℤ :=
  latinRowSign τ * latinColSign hτ

/-- Total sign extended by `0` outside `IsLatinRowTuple`, convenient for finite sums over all
`τ : Fin n → Equiv.Perm (Fin n)`. -/
def latinSignExt {n : ℕ} (τ : Fin n → Equiv.Perm (Fin n)) : ℤ :=
  if hτ : IsLatinRowTuple τ then latinSign hτ else 0

/-- **The Alon–Tarsi Constant `AT(n) = ELS(n) - OLS(n)`**:
Signed count of all `n × n` Latin squares. -/
def alonTarsiNumber (n : ℕ) : ℤ :=
  ∑ τ : Fin n → Equiv.Perm (Fin n), latinSignExt τ

/-- Number of even `n × n` Latin squares `ELS(n)`. -/
def evenLatinSquareCount (n : ℕ) : ℕ :=
  ((latinSquareFinset n).filter (fun τ => latinSignExt τ = 1)).card

/-- Number of odd `n × n` Latin squares `OLS(n)`. -/
def oddLatinSquareCount (n : ℕ) : ℕ :=
  ((latinSquareFinset n).filter (fun τ => latinSignExt τ = -1)).card

theorem units_int_cast_eq_one_or_neg_one (u : ℤˣ) : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · left; rfl
  · right; rfl

theorem latinSign_eq_one_or_neg_one {n : ℕ} {τ : Fin n → Equiv.Perm (Fin n)}
    (hτ : IsLatinRowTuple τ) : latinSign hτ = 1 ∨ latinSign hτ = -1 := by
  let u : ℤˣ := (∏ i : Fin n, Equiv.Perm.sign (τ i)) *
    (∏ j : Fin n, Equiv.Perm.sign (colPermOfLatin hτ j))
  have hu : (u : ℤ) = latinSign hτ := by
    simp [u, latinSign, latinRowSign, latinColSign]
  rw [← hu]
  exact units_int_cast_eq_one_or_neg_one u

theorem alonTarsiNumber_eq_even_sub_odd (n : ℕ) :
    alonTarsiNumber n = (evenLatinSquareCount n : ℤ) - (oddLatinSquareCount n : ℤ) := by
  unfold alonTarsiNumber evenLatinSquareCount oddLatinSquareCount
  have hsum_lat : (∑ τ : Fin n → Equiv.Perm (Fin n), latinSignExt τ) =
      ∑ τ ∈ latinSquareFinset n, latinSignExt τ := by
    rw [latinSquareFinset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold latinSignExt
    split_ifs <;> rfl
  rw [hsum_lat]
  have hpart : latinSquareFinset n =
      (latinSquareFinset n).filter (fun τ => latinSignExt τ = 1) ∪
      (latinSquareFinset n).filter (fun τ => latinSignExt τ = -1) := by
    ext τ
    simp only [Finset.mem_union, Finset.mem_filter, latinSquareFinset, Finset.mem_univ, true_and]
    constructor
    · intro hτ
      rcases latinSign_eq_one_or_neg_one hτ with h1 | hm1
      · left; exact ⟨hτ, by simp [latinSignExt, hτ, h1]⟩
      · right; exact ⟨hτ, by simp [latinSignExt, hτ, hm1]⟩
    · rintro (⟨hτ, _⟩ | ⟨hτ, _⟩) <;> exact hτ
  have hdisj : Disjoint
      ((latinSquareFinset n).filter (fun τ => latinSignExt τ = 1))
      ((latinSquareFinset n).filter (fun τ => latinSignExt τ = -1)) := by
    rw [Finset.disjoint_filter]
    intro τ _ h1 hm1
    omega
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj]
  have hs1 : (∑ τ ∈ (latinSquareFinset n).filter (fun τ => latinSignExt τ = 1), latinSignExt τ) =
      (((latinSquareFinset n).filter (fun τ => latinSignExt τ = 1)).card : ℤ) := by
    calc
      (∑ τ ∈ (latinSquareFinset n).filter (fun τ => latinSignExt τ = 1), latinSignExt τ)
          = ∑ _τ ∈ (latinSquareFinset n).filter (fun τ => latinSignExt τ = 1), (1 : ℤ) := by
              refine Finset.sum_congr rfl fun τ hτ => (Finset.mem_filter.mp hτ).2
      _ = (((latinSquareFinset n).filter (fun τ => latinSignExt τ = 1)).card : ℤ) := by simp
  have hs2 : (∑ τ ∈ (latinSquareFinset n).filter (fun τ => latinSignExt τ = -1), latinSignExt τ) =
      -(((latinSquareFinset n).filter (fun τ => latinSignExt τ = -1)).card : ℤ) := by
    calc
      (∑ τ ∈ (latinSquareFinset n).filter (fun τ => latinSignExt τ = -1), latinSignExt τ)
          = ∑ _τ ∈ (latinSquareFinset n).filter (fun τ => latinSignExt τ = -1), (-1 : ℤ) := by
              refine Finset.sum_congr rfl fun τ hτ => (Finset.mem_filter.mp hτ).2
      _ = -(((latinSquareFinset n).filter (fun τ => latinSignExt τ = -1)).card : ℤ) := by simp
  rw [hs1, hs2, sub_eq_add_neg]

/-- **Odd-Dimension Alon–Tarsi Parity Vanishing Barrier**:
For every odd `n ≥ 2` (i.e. odd `n ≥ 3`), interchanging columns `0` and `1` is a sign-reversing
involution on `n × n` Latin squares, forcing `alonTarsiNumber n = 0` and
`evenLatinSquareCount n = oddLatinSquareCount n`. -/
theorem alonTarsiNumber_eq_zero_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    alonTarsiNumber n = 0 ∧ evenLatinSquareCount n = oddLatinSquareCount n := by
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hj01 : j₀ ≠ j₁ := by intro h; have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
  let sw : Equiv.Perm (Fin n) := Equiv.swap j₀ j₁
  let flip : (Fin n → Equiv.Perm (Fin n)) ≃ (Fin n → Equiv.Perm (Fin n)) :=
    { toFun := fun τ i => τ i * sw
      invFun := fun τ i => τ i * sw
      left_inv := fun τ => by ext i j; simp [sw]
      right_inv := fun τ => by ext i j; simp [sw] }
  have hflip_latin : ∀ τ, IsLatinRowTuple (flip τ) ↔ IsLatinRowTuple τ := by
    intro τ
    constructor
    · intro h j i₁ i₂ heq
      exact h (sw j) (by simpa [flip, sw] using heq)
    · intro h j i₁ i₂ heq
      exact h (sw j) heq
  have hflip_sign : ∀ τ, latinSignExt (flip τ) = -latinSignExt τ := by
    intro τ
    by_cases hτ : IsLatinRowTuple τ
    · have hτ' : IsLatinRowTuple (flip τ) := (hflip_latin τ).mpr hτ
      simp only [latinSignExt, hτ, hτ', ↓reduceDIte, latinSign]
      have hrow : latinRowSign (flip τ) = -latinRowSign τ := by
        unfold latinRowSign
        have hsign_sw : (Equiv.Perm.sign sw : ℤ) = -1 := by
          dsimp [sw]
          rw [Equiv.Perm.sign_swap hj01]
          rfl
        have hstep : ∀ i : Fin n,
            (Equiv.Perm.sign (flip τ i) : ℤ) = (Equiv.Perm.sign (τ i) : ℤ) * (-1) := by
          intro i
          dsimp [flip]
          rw [map_mul, Units.val_mul, hsign_sw]
        simp_rw [hstep]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          hodd.neg_one_pow]
        ring
      have hcol : latinColSign hτ' = latinColSign hτ := by
        unfold latinColSign
        have hcol_eq : ∀ j : Fin n, colPermOfLatin hτ' j = colPermOfLatin hτ (sw j) := by
          intro j; ext i; rfl
        simp_rw [hcol_eq]
        exact Fintype.prod_equiv sw _ _ (fun _ => rfl)
      rw [hrow, hcol]
      ring
    · have hτ' : ¬ IsLatinRowTuple (flip τ) := fun h => hτ ((hflip_latin τ).mp h)
      simp [latinSignExt, hτ, hτ']
  have hsum : alonTarsiNumber n = -alonTarsiNumber n := by
    unfold alonTarsiNumber
    have heq := Fintype.sum_equiv flip latinSignExt (fun τ => -latinSignExt τ) (fun τ => by have := hflip_sign τ; omega)
    rw [Finset.sum_neg_distrib] at heq
    exact heq
  have hzero : alonTarsiNumber n = 0 := by omega
  have heven_odd : evenLatinSquareCount n = oddLatinSquareCount n := by
    have heq := alonTarsiNumber_eq_even_sub_odd n
    rw [hzero] at heq
    omega
  exact ⟨hzero, heven_odd⟩

/-- The **Huang–Rota–Onn Signed Transversal Determinant Sum** of an `n`-tuple of `n × n` matrices
`A : Fin n → Matrix (Fin n) (Fin n) R`. -/
def huangRotaOnnSum {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Matrix (Fin n) (Fin n) R) : R :=
  ∑ π : Fin n → Equiv.Perm (Fin n),
    ((∏ i : Fin n, (Equiv.Perm.sign (π i) : ℤ) : ℤ) : R) *
      ∏ j : Fin n, (transversalMatrix A π j).det

/-- **The Huang–Rota–Onn Multilinear Determinant Identity**
(Huang and Rota, *Adv. Math.* 107:280–330, 1994; Onn, *Adv. Math.* 126:21–38, 1997):
Over every commutative ring `R` and every dimension `n : ℕ`, the signed sum of products of rainbow
transversal determinants equals `alonTarsiNumber n` times the product of the input determinants. -/
theorem huang_rota_onn_determinant_identity {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Matrix (Fin n) (Fin n) R) :
    huangRotaOnnSum A = (alonTarsiNumber n : R) * ∏ i : Fin n, (A i).det := by
  unfold huangRotaOnnSum
  have hdet_trans : ∀ (π : Fin n → Equiv.Perm (Fin n)) (j : Fin n),
      (transversalMatrix A π j).det =
        ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : Fin n, A i (π i j) (σ i) := by
    intro π j
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]; simp [transversalMatrix]
  simp_rw [hdet_trans]
  have hprod_sum : ∀ π : Fin n → Equiv.Perm (Fin n),
      (∏ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : Fin n, A i (π i j) (σ i)) =
      ∑ σ : Fin n → Equiv.Perm (Fin n),
        (∏ j : Fin n, ((Equiv.Perm.sign (σ j) : ℤ) : R)) *
          ∏ i : Fin n, ∏ j : Fin n, A i (π i j) (σ j i) := by
    intro π
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_comm]
  simp_rw [hprod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner_factor : ∀ σ : Fin n → Equiv.Perm (Fin n),
      (∑ π : Fin n → Equiv.Perm (Fin n),
        ((∏ i : Fin n, (Equiv.Perm.sign (π i) : ℤ) : ℤ) : R) *
          ((∏ j : Fin n, ((Equiv.Perm.sign (σ j) : ℤ) : R)) *
            ∏ i : Fin n, ∏ j : Fin n, A i (π i j) (σ j i))) =
      (∏ j : Fin n, ((Equiv.Perm.sign (σ j) : ℤ) : R)) *
        ∏ i : Fin n, ((A i).submatrix id (fun j => σ j i)).det := by
    intro σ
    have hfactor :
        (∏ i : Fin n, ((A i).submatrix id (fun j => σ j i)).det) =
          ∑ π : Fin n → Equiv.Perm (Fin n),
            (∏ i : Fin n, ((Equiv.Perm.sign (π i) : ℤ) : R)) *
              ∏ i : Fin n, ∏ j : Fin n, A i (π i j) (σ j i) := by
      have hdet_sub : ∀ i : Fin n,
          ((A i).submatrix id (fun j => σ j i)).det =
            ∑ ρ : Equiv.Perm (Fin n),
              ((Equiv.Perm.sign ρ : ℤ) : R) * ∏ j : Fin n, A i (ρ j) (σ j i) := by
        intro i
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]; simp [Matrix.submatrix_apply]
      simp_rw [hdet_sub]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.prod_mul_distrib]
    rw [hfactor, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    push_cast
    ring
  simp_rw [hinner_factor]
  have hsigma_eval : ∀ σ : Fin n → Equiv.Perm (Fin n),
      (∏ j : Fin n, ((Equiv.Perm.sign (σ j) : ℤ) : R)) *
        (∏ i : Fin n, ((A i).submatrix id (fun j => σ j i)).det) =
      (latinSignExt σ : R) * ∏ i : Fin n, (A i).det := by
    intro σ
    by_cases hσ : IsLatinRowTuple σ
    · have hsub_det : ∀ i : Fin n,
          ((A i).submatrix id (fun j => σ j i)).det =
            ((Equiv.Perm.sign (colPermOfLatin hσ i) : ℤ) : R) * (A i).det := by
        intro i
        have htr : (A i).submatrix id (fun j => σ j i) =
            (((A i).transpose).submatrix (colPermOfLatin hσ i) id).transpose := by
          ext r j; rfl
        rw [htr, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]
      simp_rw [hsub_det, Finset.prod_mul_distrib]
      simp only [latinSignExt, hσ, ↓reduceDIte, latinSign, latinRowSign, latinColSign]
      push_cast
      ring
    · simp only [latinSignExt, hσ, ↓reduceDIte, Int.cast_zero, zero_mul]
      unfold IsLatinRowTuple Function.Injective at hσ
      simp only [not_forall] at hσ
      rcases hσ with ⟨i₀, j₁, j₂, heq, hne⟩
      have hzero_i0 : ((A i₀).submatrix id (fun j => σ j i₀)).det = 0 := by
        refine Matrix.det_zero_of_column_eq hne fun r => ?_
        change A i₀ r (σ j₁ i₀) = A i₀ r (σ j₂ i₀)
        rw [heq]
      have hprod_zero : (∏ i : Fin n, ((A i).submatrix id (fun j => σ j i)).det) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_i0
      rw [hprod_zero, mul_zero]
  simp_rw [hsigma_eval, ← Finset.sum_mul]
  unfold alonTarsiNumber
  push_cast
  rfl

/-- **Huang–Rota–Onn Conditional Reduction (`(AT(n) : K) ≠ 0 ⟹ Rota's Basis Conjecture`)**:
Over any field `K`, if `(alonTarsiNumber n : K) ≠ 0`, then `RotaVectorSpaceConjecture K n` holds. -/
theorem rotaVectorSpaceConjecture_of_alonTarsi_cast_ne_zero
    (K : Type*) [Field K] (n : ℕ) (hAT : (alonTarsiNumber n : K) ≠ 0) :
    RotaVectorSpaceConjecture K n := by
  intro A hA
  have hprod_ne : (∏ i : Fin n, (A i).det) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hA i
  have hsum_ne : huangRotaOnnSum A ≠ 0 := by
    rw [huang_rota_onn_determinant_identity]
    exact mul_ne_zero hAT hprod_ne
  unfold huangRotaOnnSum at hsum_ne
  by_contra hnone
  simp only [not_exists, not_forall, not_not] at hnone
  refine hsum_ne (Finset.sum_eq_zero fun π _ => ?_)
  obtain ⟨j, hj0⟩ := hnone π
  have hp0 : (∏ k : Fin n, (transversalMatrix A π k).det) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hj0
  rw [hp0, mul_zero]

/-- In characteristic zero, `alonTarsiNumber n ≠ 0` directly implies `RotaVectorSpaceConjecture K n`. -/
theorem rotaVectorSpaceConjecture_of_alonTarsi_ne_zero
    (K : Type*) [Field K] [CharZero K] (n : ℕ) (hAT : alonTarsiNumber n ≠ 0) :
    RotaVectorSpaceConjecture K n :=
  rotaVectorSpaceConjecture_of_alonTarsi_cast_ne_zero K n (Int.cast_ne_zero.mpr hAT)

/-- **Odd-Dimension Huang–Rota–Onn Polynomial Vanishing Barrier**:
For every odd `n ≥ 2` and every commutative ring `R`, `huangRotaOnnSum A = 0` identically for all
`n`-tuples of `n × n` matrices `A`, showing that the Huang–Rota–Onn invariant method carries zero
information in every odd rank `n ≥ 3`. -/
theorem huangRotaOnnSum_eq_zero_of_odd {n : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (hodd : Odd n) (A : Fin n → Matrix (Fin n) (Fin n) R) :
    huangRotaOnnSum A = 0 := by
  rw [huang_rota_onn_determinant_identity, (alonTarsiNumber_eq_zero_of_odd hn hodd).1,
    Int.cast_zero, zero_mul]

end TruthMines.RotaBasisConjecture
