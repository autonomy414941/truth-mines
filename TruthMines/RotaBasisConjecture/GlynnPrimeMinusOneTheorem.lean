import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TruthMines.RotaBasisConjecture.LatinSquaresAndHuangRotaOnn

set_option autoImplicit false

namespace TruthMines.RotaBasisConjecture

/-!
# Glynn's Theorem: Alon–Tarsi and Rota's Basis Conjecture in Dimension `p - 1`

Machine-checked pure-kernel proof of **David G. Glynn's (2010) Theorem**
(*SIAM J. Discrete Math.* 24:394–399, 2010), together with **Jeannette C. M. Janssen's (1995)
Latin-Square Triality Sign Theorem** (*J. Combin. Theory Ser. A* 69:173–181, 1995):

1. **Janssen's Universal Latin-Square Triality Sign Identity (`janssen_latin_triality_sign`)**:
   For every `n × n` Latin square `(τ, hτ)`,
   `latinRowSign τ * latinColSign hτ * latinSymSign hτ = (-1) ^ (n * (n - 1) / 2)`,
   yielding `alonTarsiNumber n = (-1) ^ (n * (n - 1) / 2) * alonTarsiRowNumber n`.
2. **Glynn's Pointwise Modular Determinant Identity (`glynnPhi_eq_det_pow`)**:
   For every odd prime `p` and every `A ∈ M_{p-1}(ZMod p)`,
   `∑ x : Fin (p - 1) → ZMod p, ∏ i, (∑ j, A i j * x j) ^ (p - 1) = A.det ^ (p - 1)`.
3. **Glynn's Congruence and Infinite Family of Settled Rota Dimensions**:
   For every odd prime `p`, `(alonTarsiNumber (p - 1) : ZMod p) = (-1) ^ ((p - 1) / 2) ≠ 0`,
   hence `alonTarsiNumber (p - 1) ≠ 0`, proving `RotaVectorSpaceConjecture K (p - 1)` for every
   characteristic-zero field `K` and `RotaVectorSpaceConjecture (ZMod p) (p - 1)` over `𝔽_p`.
-/

/-! ## Part 1: Janssen's Latin-Square Triality Sign Theorem and Row-Sign Duality -/

theorem symInjective_of_isLatinRowTuple {n : ℕ} {τ : Fin n → Equiv.Perm (Fin n)}
    (hτ : IsLatinRowTuple τ) (s : Fin n) :
    Function.Injective (fun i : Fin n => (τ i).symm s) := by
  intro i₁ i₂ heq
  dsimp only at heq
  apply hτ ((τ i₁).symm s)
  dsimp only
  have h1 : τ i₁ ((τ i₁).symm s) = s := (τ i₁).apply_symm_apply s
  have h2 : τ i₂ ((τ i₁).symm s) = s := by
    rw [heq]
    exact (τ i₂).apply_symm_apply s
  rw [h1, h2]

/-- The `s`-th symbol permutation `i ↦ (τ i)⁻¹ s` of a Latin square `(τ, hτ)`. -/
def symPermOfLatin {n : ℕ} {τ : Fin n → Equiv.Perm (Fin n)}
    (hτ : IsLatinRowTuple τ) (s : Fin n) : Equiv.Perm (Fin n) :=
  equivOfInjectiveFin (fun i => (τ i).symm s) (symInjective_of_isLatinRowTuple hτ s)

@[simp]
theorem symPermOfLatin_apply {n : ℕ} {τ : Fin n → Equiv.Perm (Fin n)}
    (hτ : IsLatinRowTuple τ) (s i : Fin n) :
    symPermOfLatin hτ s i = (τ i).symm s := rfl

/-- Product of symbol-permutation signs of a Latin square `(τ, hτ)`. -/
def latinSymSign {n : ℕ} {τ : Fin n → Equiv.Perm (Fin n)} (hτ : IsLatinRowTuple τ) : ℤ :=
  ∏ s : Fin n, (Equiv.Perm.sign (symPermOfLatin hτ s) : ℤ)

/-- Sign of `Equiv.sumComm (Fin n) (Fin n)` is `(-1)^n`. -/
theorem sign_sumComm_fin :
    ∀ n : ℕ, Equiv.Perm.sign (Equiv.sumComm (Fin n) (Fin n)) = (-1 : ℤˣ) ^ n
  | 0 => by
      have heq : Equiv.sumComm (Fin 0) (Fin 0) = Equiv.refl (Fin 0 ⊕ Fin 0) := by
        ext x; rcases x with x | x <;> exact Fin.elim0 x
      rw [heq, pow_zero]
      exact Equiv.Perm.sign_refl
  | n + 1 => by
      let e1 : Fin (n + 1) ≃ Fin n ⊕ Unit := finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Equiv.refl (Fin n))
          { toFun := fun _ => (), invFun := fun _ => 0,
            left_inv := fun _ => Subsingleton.elim _ _,
            right_inv := fun _ => Subsingleton.elim _ _ })
      let rearrange : (Fin n ⊕ Unit) ⊕ (Fin n ⊕ Unit) ≃ (Fin n ⊕ Fin n) ⊕ (Unit ⊕ Unit) :=
        { toFun := fun x => match x with
            | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
            | Sum.inl (Sum.inr u) => Sum.inr (Sum.inl u)
            | Sum.inr (Sum.inl a) => Sum.inl (Sum.inr a)
            | Sum.inr (Sum.inr u) => Sum.inr (Sum.inr u)
          invFun := fun y => match y with
            | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
            | Sum.inl (Sum.inr a) => Sum.inr (Sum.inl a)
            | Sum.inr (Sum.inl u) => Sum.inl (Sum.inr u)
            | Sum.inr (Sum.inr u) => Sum.inr (Sum.inr u)
          left_inv := fun x => by rcases x with (a | u) | (a | u) <;> rfl
          right_inv := fun y => by rcases y with (a | a) | (u | u) <;> rfl }
      let E : (Fin (n + 1) ⊕ Fin (n + 1)) ≃ ((Fin n ⊕ Fin n) ⊕ (Unit ⊕ Unit)) :=
        (Equiv.sumCongr e1 e1).trans rearrange
      have hconj : E.permCongr (Equiv.sumComm (Fin (n + 1)) (Fin (n + 1))) =
          Equiv.Perm.sumCongr (Equiv.sumComm (Fin n) (Fin n))
            (Equiv.swap (Sum.inl ()) (Sum.inr ())) := by
        ext y
        rcases y with (a | a) | (u | u)
        · simp [E, rearrange, e1]
        · simp [E, rearrange, e1]
        · rcases u; simp [E, rearrange, e1]
        · rcases u; simp [E, rearrange, e1]
      have hsign := congrArg Equiv.Perm.sign hconj
      rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, sign_sumComm_fin n,
        Equiv.Perm.sign_swap (by decide : (Sum.inl () : Unit ⊕ Unit) ≠ Sum.inr ()),
        ← pow_succ] at hsign
      exact hsign

/-- Sign of `Equiv.prodComm (Fin n) (Fin n)` is `(-1)^(n * (n - 1) / 2)`. -/
theorem sign_prodComm_fin :
    ∀ n : ℕ, Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n)) = (-1 : ℤˣ) ^ (n * (n - 1) / 2)
  | 0 => by
      have heq : Equiv.prodComm (Fin 0) (Fin 0) = Equiv.refl (Fin 0 × Fin 0) := by
        ext ⟨x, _⟩ <;> exact Fin.elim0 x
      rw [heq]; simp
  | n + 1 => by
      let e1 : Fin (n + 1) ≃ Fin n ⊕ Unit := finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Equiv.refl (Fin n))
          { toFun := fun _ => (), invFun := fun _ => 0,
            left_inv := fun _ => Subsingleton.elim _ _,
            right_inv := fun _ => Subsingleton.elim _ _ })
      let splitProd : (Fin n ⊕ Unit) × (Fin n ⊕ Unit) ≃
          ((Fin n × Fin n) ⊕ (Fin n ⊕ Fin n)) ⊕ Unit :=
        { toFun := fun p => match p with
            | (Sum.inl a, Sum.inl b) => Sum.inl (Sum.inl (a, b))
            | (Sum.inl a, Sum.inr _) => Sum.inl (Sum.inr (Sum.inl a))
            | (Sum.inr _, Sum.inl b) => Sum.inl (Sum.inr (Sum.inr b))
            | (Sum.inr _, Sum.inr _) => Sum.inr ()
          invFun := fun q => match q with
            | Sum.inl (Sum.inl (a, b)) => (Sum.inl a, Sum.inl b)
            | Sum.inl (Sum.inr (Sum.inl a)) => (Sum.inl a, Sum.inr ())
            | Sum.inl (Sum.inr (Sum.inr b)) => (Sum.inr (), Sum.inl b)
            | Sum.inr () => (Sum.inr (), Sum.inr ())
          left_inv := fun p => by rcases p with ⟨a | u, b | v⟩ <;> rfl
          right_inv := fun q => by rcases q with (⟨a, b⟩ | (a | b)) | u <;> rfl }
      let E : (Fin (n + 1) × Fin (n + 1)) ≃ (((Fin n × Fin n) ⊕ (Fin n ⊕ Fin n)) ⊕ Unit) :=
        (Equiv.prodCongr e1 e1).trans splitProd
      have hconj : E.permCongr (Equiv.prodComm (Fin (n + 1)) (Fin (n + 1))) =
          Equiv.Perm.sumCongr
            (Equiv.Perm.sumCongr (Equiv.prodComm (Fin n) (Fin n))
              (Equiv.sumComm (Fin n) (Fin n)))
            (Equiv.refl Unit) := by
        ext q
        rcases q with (⟨a, b⟩ | (a | b)) | u
        · simp [E, splitProd, e1]
        · simp [E, splitProd, e1]
        · simp [E, splitProd, e1]
        · rcases u; simp [E, splitProd, e1]
      have hsign := congrArg Equiv.Perm.sign hconj
      rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr,
        sign_prodComm_fin n, sign_sumComm_fin n, Equiv.Perm.sign_refl, mul_one, ← pow_add] at hsign
      have hexp : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
        rcases n with _ | m
        · simp
        · have h2 : (m + 1) * m + 2 * (m + 1) = (m + 2) * (m + 1) := by ring
          calc
            (m + 1) * m / 2 + (m + 1)
                = ((m + 1) * m + 2 * (m + 1)) / 2 := by
                    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
            _ = (m + 2) * (m + 1) / 2 := by rw [h2]
      rw [hexp] at hsign
      exact hsign

/-- **Janssen's (1995) Universal Latin-Square Triality Sign Theorem**:
For every `n × n` Latin square `(τ, hτ)`,
`latinRowSign τ * latinColSign hτ * latinSymSign hτ = (-1) ^ (n * (n - 1) / 2)`. -/
theorem janssen_latin_triality_sign {n : ℕ} {τ : Fin n → Equiv.Perm (Fin n)}
    (hτ : IsLatinRowTuple τ) :
    latinRowSign τ * latinColSign hτ * latinSymSign hτ = (-1 : ℤ) ^ (n * (n - 1) / 2) := by
  let Φrow : Equiv.Perm (Fin n × Fin n) := Equiv.prodCongrRight τ
  let Φcol : Equiv.Perm (Fin n × Fin n) := Equiv.prodCongrLeft (colPermOfLatin hτ)
  let Φsym : Equiv.Perm (Fin n × Fin n) := Equiv.prodCongrLeft (symPermOfLatin hτ)
  let sw : Equiv.Perm (Fin n × Fin n) := Equiv.prodComm (Fin n) (Fin n)
  have hcomp_mul : sw * Φcol = Φsym * Φrow := by
    apply Equiv.ext
    rintro ⟨i, j⟩
    apply Prod.ext
    · change j = (τ i).symm (τ i j)
      exact ((τ i).symm_apply_apply j).symm
    · rfl
  have hsign := congrArg (fun g : Equiv.Perm (Fin n × Fin n) => (Equiv.Perm.sign g : ℤ)) hcomp_mul
  simp only [map_mul, Units.val_mul] at hsign
  have hs_row : (Equiv.Perm.sign Φrow : ℤ) = latinRowSign τ := by
    dsimp [Φrow, latinRowSign]
    rw [Equiv.Perm.sign_prodCongrRight]
    push_cast; rfl
  have hs_col : (Equiv.Perm.sign Φcol : ℤ) = latinColSign hτ := by
    dsimp [Φcol, latinColSign]
    rw [Equiv.Perm.sign_prodCongrLeft]
    push_cast; rfl
  have hs_sym : (Equiv.Perm.sign Φsym : ℤ) = latinSymSign hτ := by
    dsimp [Φsym, latinSymSign]
    rw [Equiv.Perm.sign_prodCongrLeft]
    push_cast; rfl
  have hs_sw : (Equiv.Perm.sign sw : ℤ) = (-1 : ℤ) ^ (n * (n - 1) / 2) := by
    dsimp [sw]
    rw [sign_prodComm_fin]
    push_cast; rfl
  rw [hs_sw, hs_col, hs_sym, hs_row] at hsign
  have hcol_sq : latinColSign hτ * latinColSign hτ = 1 := by
    let u : ℤˣ := ∏ j : Fin n, Equiv.Perm.sign (colPermOfLatin hτ j)
    have hu : (u : ℤ) = latinColSign hτ := by dsimp [u, latinColSign]; push_cast; rfl
    rw [← hu]
    rcases units_int_cast_eq_one_or_neg_one u with h1 | hm1
    · simp [h1]
    · simp [hm1]
  calc
    latinRowSign τ * latinColSign hτ * latinSymSign hτ
        = (latinSymSign hτ * latinRowSign τ) * latinColSign hτ := by ring
    _ = ((-1 : ℤ) ^ (n * (n - 1) / 2) * latinColSign hτ) * latinColSign hτ := by rw [← hsign]
    _ = (-1 : ℤ) ^ (n * (n - 1) / 2) * (latinColSign hτ * latinColSign hτ) := by ring
    _ = (-1 : ℤ) ^ (n * (n - 1) / 2) := by rw [hcol_sq, mul_one]

/-- Row-sign sum over all `n × n` Latin squares (`r(L_n)` in Huang–Rota / Friedman–McGuinness). -/
def alonTarsiRowNumber (n : ℕ) : ℤ :=
  ∑ τ : Fin n → Equiv.Perm (Fin n),
    if IsLatinRowTuple τ then latinRowSign τ else 0

/-- **Huang–Rota Row-Sign Duality (`AT(n) = (-1)^(n(n-1)/2) * r(L_n)`)**. -/
theorem alonTarsiNumber_eq_pow_mul_rowNumber (n : ℕ) :
    alonTarsiNumber n = (-1 : ℤ) ^ (n * (n - 1) / 2) * alonTarsiRowNumber n := by
  classical
  let invRows : (Fin n → Equiv.Perm (Fin n)) ≃ (Fin n → Equiv.Perm (Fin n)) :=
    { toFun := fun τ i => (τ i)⁻¹
      invFun := fun τ i => (τ i)⁻¹
      left_inv := fun τ => by ext i x; simp
      right_inv := fun τ => by ext i x; simp }
  have hinv_latin : ∀ {τ}, IsLatinRowTuple τ → IsLatinRowTuple (invRows τ) :=
    fun hτ s => symInjective_of_isLatinRowTuple hτ s
  let trLatin : { τ : Fin n → Equiv.Perm (Fin n) // IsLatinRowTuple τ } →
      { τ : Fin n → Equiv.Perm (Fin n) // IsLatinRowTuple τ } :=
    fun ⟨τ, hτ⟩ =>
      ⟨colPermOfLatin hτ, fun i j₁ j₂ heq => (τ i).injective heq⟩
  have htr_invol : Function.Involutive trLatin := by
    rintro ⟨τ, hτ⟩
    ext i j
    rfl
  let invSub : { τ : Fin n → Equiv.Perm (Fin n) // IsLatinRowTuple τ } ≃
      { τ : Fin n → Equiv.Perm (Fin n) // IsLatinRowTuple τ } :=
    { toFun := fun ⟨τ, hτ⟩ => ⟨invRows τ, hinv_latin hτ⟩
      invFun := fun ⟨τ, hτ⟩ => ⟨invRows τ, hinv_latin hτ⟩
      left_inv := fun ⟨τ, _⟩ => by ext i j; simp [invRows]
      right_inv := fun ⟨τ, _⟩ => by ext i j; simp [invRows] }
  let trSub : { τ : Fin n → Equiv.Perm (Fin n) // IsLatinRowTuple τ } ≃
      { τ : Fin n → Equiv.Perm (Fin n) // IsLatinRowTuple τ } :=
    htr_invol.toPerm trLatin
  let Φ : { τ : Fin n → Equiv.Perm (Fin n) // IsLatinRowTuple τ } ≃
      { τ : Fin n → Equiv.Perm (Fin n) // IsLatinRowTuple τ } :=
    trSub.trans invSub
  have hΦ_sign : ∀ x : { τ : Fin n → Equiv.Perm (Fin n) // IsLatinRowTuple τ },
      latinSign (Φ x).2 = (-1 : ℤ) ^ (n * (n - 1) / 2) * latinRowSign x.1 := by
    rintro ⟨τ, hτ⟩
    have hrow_Φ : latinRowSign (Φ ⟨τ, hτ⟩).1 = latinColSign hτ := by
      unfold latinRowSign latinColSign
      refine Finset.prod_congr rfl fun j _ => ?_
      change (Equiv.Perm.sign ((colPermOfLatin hτ j)⁻¹) : ℤ) =
        (Equiv.Perm.sign (colPermOfLatin hτ j) : ℤ)
      rw [map_inv]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (colPermOfLatin hτ j)) with h1 | hm1
      · simp [h1]
      · simp [hm1]
    have hcol_Φ : latinColSign (Φ ⟨τ, hτ⟩).2 = latinSymSign hτ := by
      unfold latinColSign latinSymSign
      refine Finset.prod_congr rfl fun s _ => ?_
      have heq_perm : colPermOfLatin (Φ ⟨τ, hτ⟩).2 s = (symPermOfLatin hτ s)⁻¹ := by
        apply Equiv.ext
        intro j
        apply (symPermOfLatin hτ s).injective
        have hinv_rhs : (symPermOfLatin hτ s) ((symPermOfLatin hτ s)⁻¹ j) = j :=
          (symPermOfLatin hτ s).apply_symm_apply j
        rw [hinv_rhs]
        change (τ (colPermOfLatin (Φ ⟨τ, hτ⟩).2 s j)).symm s = j
        have hdef : (colPermOfLatin hτ j)⁻¹ s = colPermOfLatin (Φ ⟨τ, hτ⟩).2 s j := rfl
        rw [← hdef]
        set i := (colPermOfLatin hτ j)⁻¹ s
        have hi : τ i j = s := (colPermOfLatin hτ j).apply_symm_apply s
        rw [← hi]
        exact (τ i).symm_apply_apply j
      rw [heq_perm, map_inv]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (symPermOfLatin hτ s)) with h1 | hm1
      · simp [h1]
      · simp [hm1]
    unfold latinSign
    rw [hrow_Φ, hcol_Φ]
    have hj := janssen_latin_triality_sign hτ
    have hrow_sq : latinRowSign τ * latinRowSign τ = 1 := by
      let u : ℤˣ := ∏ i : Fin n, Equiv.Perm.sign (τ i)
      have hu : (u : ℤ) = latinRowSign τ := by dsimp [u, latinRowSign]; push_cast; rfl
      rw [← hu]
      rcases Int.units_eq_one_or u with h1 | hm1
      · simp [h1]
      · simp [hm1]
    calc
      latinColSign hτ * latinSymSign hτ
          = (latinRowSign τ * latinRowSign τ) * (latinColSign hτ * latinSymSign hτ) := by
              rw [hrow_sq, one_mul]
      _ = (latinRowSign τ * latinColSign hτ * latinSymSign hτ) * latinRowSign τ := by ring
      _ = (-1 : ℤ) ^ (n * (n - 1) / 2) * latinRowSign τ := by rw [hj]
  have hsum_sub1 : alonTarsiNumber n =
      ∑ x : { τ : Fin n → Equiv.Perm (Fin n) // IsLatinRowTuple τ }, latinSign x.2 := by
    unfold alonTarsiNumber latinSignExt
    have hfilt : (∑ τ : Fin n → Equiv.Perm (Fin n),
        if hτ : IsLatinRowTuple τ then latinSign hτ else 0) =
        ∑ τ ∈ latinSquareFinset n, (if hτ : IsLatinRowTuple τ then latinSign hτ else 0) := by
      rw [latinSquareFinset, Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases hτ : IsLatinRowTuple τ <;> simp [hτ]
    rw [hfilt]
    refine (Finset.sum_subtype (p := fun τ => IsLatinRowTuple τ) (F := inferInstance) (latinSquareFinset n)
      (fun τ => by simp [latinSquareFinset])
      (fun τ => if hτ : IsLatinRowTuple τ then latinSign hτ else 0)).trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [x.2]
  have hsum_sub2 : alonTarsiRowNumber n =
      ∑ x : { τ : Fin n → Equiv.Perm (Fin n) // IsLatinRowTuple τ }, latinRowSign x.1 := by
    unfold alonTarsiRowNumber
    have hfilt : (∑ τ : Fin n → Equiv.Perm (Fin n),
        if IsLatinRowTuple τ then latinRowSign τ else 0) =
        ∑ τ ∈ latinSquareFinset n, (if IsLatinRowTuple τ then latinRowSign τ else 0) := by
      rw [latinSquareFinset, Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases hτ : IsLatinRowTuple τ <;> simp [hτ]
    rw [hfilt]
    refine (Finset.sum_subtype (p := fun τ => IsLatinRowTuple τ) (F := inferInstance) (latinSquareFinset n)
      (fun τ => by simp [latinSquareFinset])
      (fun τ => if IsLatinRowTuple τ then latinRowSign τ else 0)).trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [x.2]
  have hsum_eq := Fintype.sum_equiv Φ
    (fun x : { τ : Fin n → Equiv.Perm (Fin n) // IsLatinRowTuple τ } =>
      (-1 : ℤ) ^ (n * (n - 1) / 2) * latinRowSign x.1)
    (fun y => latinSign y.2)
    (fun x => (hΦ_sign x).symm)
  rw [hsum_sub1, hsum_sub2, ← hsum_eq, ← Finset.mul_sum]

/-! ## Part 2: Glynn's Modular Determinant Identity and Weighted Coefficient Extraction -/

theorem sum_zmod_pow_eq_neg_one {p : ℕ} [Fact (Nat.Prime p)] :
    (∑ x : ZMod p, x ^ (p - 1)) = -1 := by
  have hp : Nat.Prime p := Fact.out
  have _hsub1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have h0 : (0 : ZMod p) ^ (p - 1) = 0 := zero_pow (by have := hp.two_le; omega)
  have hunit : ∀ x : ZMod p, x ≠ 0 → x ^ (p - 1) = 1 := by
    intro x hx
    simpa [ZMod.card p] using FiniteField.pow_card_sub_one_eq_one x hx
  calc
    (∑ x : ZMod p, x ^ (p - 1))
        = ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x ^ (p - 1) +
            (0 : ZMod p) ^ (p - 1) := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
    _ = ∑ _x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (1 : ZMod p) := by
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun x hx => hunit x (Finset.ne_of_mem_erase hx)
    _ = (((Finset.univ : Finset (ZMod p)).erase 0).card : ZMod p) := by simp
    _ = ((p - 1 : ℕ) : ZMod p) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
    _ = -1 := by
          rw [Nat.cast_sub hp.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]

theorem sum_zmod_pow_add_sub_two {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p)
    {m : ℕ} (hm : m ≤ p - 1) :
    (∑ x : ZMod p, x ^ (m + (p - 2))) = if m = 1 then -1 else 0 := by
  rcases eq_or_ne m 1 with rfl | hm1
  · simp only [↓reduceIte, show 1 + (p - 2) = p - 1 by omega]
    exact sum_zmod_pow_eq_neg_one
  · simp only [hm1, ↓reduceIte]
    rcases Nat.eq_zero_or_pos m with rfl | _hm_pos
    · rw [zero_add]
      simpa [ZMod.card p] using
        (FiniteField.sum_pow_lt_card_sub_one (ZMod p) (p - 2) (by rw [ZMod.card p]; omega))
    · have _hm2 : 2 ≤ m := by omega
      have hsame : ∀ x : ZMod p, x ^ (m + (p - 2)) = x ^ (m - 1) := by
        intro x
        by_cases hx : x = 0
        · subst hx
          rw [zero_pow (by omega), zero_pow (by omega)]
        · have hsplit : m + (p - 2) = (p - 1) + (m - 1) := by omega
          have hferm : x ^ (p - 1) = 1 := by
            simpa [ZMod.card p] using FiniteField.pow_card_sub_one_eq_one x hx
          rw [hsplit, pow_add, hferm, one_mul]
      simp_rw [hsame]
      simpa [ZMod.card p] using
        (FiniteField.sum_pow_lt_card_sub_one (ZMod p) (m - 1) (by rw [ZMod.card p]; omega))

/-- Glynn's finite-field power sum `Φ_p(A) = ∑_{x ∈ F_p^{p-1}} ∏_i ((A x)_i)^{p-1}`. -/
def glynnPhi (p : ℕ) [NeZero p] (A : Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod p)) : ZMod p :=
  ∑ x : Fin (p - 1) → ZMod p,
    ∏ i : Fin (p - 1), (∑ j : Fin (p - 1), A i j * x j) ^ (p - 1)

/-- **Glynn's Pointwise Modular Determinant Identity**:
For every odd prime `p` and every `A ∈ M_{p-1}(ZMod p)`, `glynnPhi p A = A.det ^ (p - 1)`. -/
theorem glynnPhi_eq_det_pow {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : Odd p)
    (A : Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod p)) :
    glynnPhi p A = A.det ^ (p - 1) := by
  have hp : Nat.Prime p := Fact.out
  have _hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hp_odd with ⟨k, hk⟩
    omega
  have heven : Even (p - 1) := by
    rcases hp_odd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  by_cases hdet : A.det = 0
  · rw [hdet, zero_pow (by omega)]
    have hnot_inj : ¬ Function.Injective A.mulVec := by
      rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact not_not.mpr hdet
    simp only [Function.Injective, not_forall] at hnot_inj
    rcases hnot_inj with ⟨u, w, heq, hne⟩
    set v := u - w
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
    have hAv : A.mulVec v = 0 := by
      dsimp [v]
      rw [Matrix.mulVec_sub, heq, sub_self]
    have hex_k : ∃ k₀ : Fin (p - 1), v k₀ ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hv_ne (funext hall)
    rcases hex_k with ⟨k₀, hvk0⟩
    let decomp : (ZMod p × { y : Fin (p - 1) → ZMod p // y k₀ = 0 }) ≃
        (Fin (p - 1) → ZMod p) :=
      { toFun := fun ⟨t, y⟩ j => y.1 j + t * v j
        invFun := fun x =>
          (x k₀ * (v k₀)⁻¹,
           ⟨fun j => x j - (x k₀ * (v k₀)⁻¹) * v j,
            by simp [mul_assoc, inv_mul_cancel₀ hvk0]⟩)
        left_inv := fun ⟨t, y⟩ => by
          ext j
          · dsimp
            rw [y.2, zero_add, mul_assoc, mul_inv_cancel₀ hvk0, mul_one]
          · dsimp
            rw [y.2, zero_add, mul_assoc (t : ZMod p), mul_inv_cancel₀ hvk0, mul_one]
            ring
        right_inv := fun x => by
          ext j; dsimp; ring }
    unfold glynnPhi
    have hsum_eq := Fintype.sum_equiv decomp
      (fun q : ZMod p × { y : Fin (p - 1) → ZMod p // y k₀ = 0 } =>
        ∏ i : Fin (p - 1), (∑ j : Fin (p - 1), A i j * decomp q j) ^ (p - 1))
      (fun x : Fin (p - 1) → ZMod p =>
        ∏ i : Fin (p - 1), (∑ j : Fin (p - 1), A i j * x j) ^ (p - 1))
      (fun _ => rfl)
    rw [← hsum_eq, Fintype.sum_prod_type]
    have hinv_t : ∀ (t : ZMod p) (y : { y : Fin (p - 1) → ZMod p // y k₀ = 0 })
        (i : Fin (p - 1)),
        (∑ j : Fin (p - 1), A i j * decomp (t, y) j) =
          ∑ j : Fin (p - 1), A i j * y.1 j := by
      intro t y i
      have hAv_i : (∑ j : Fin (p - 1), A i j * v j) = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hAv i
      dsimp [decomp]
      calc
        (∑ j : Fin (p - 1), A i j * (y.1 j + t * v j))
            = (∑ j : Fin (p - 1), A i j * y.1 j) +
                t * (∑ j : Fin (p - 1), A i j * v j) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin (p - 1), A i j * y.1 j := by rw [hAv_i, mul_zero, add_zero]
    have hslice : ∀ t : ZMod p,
        (∑ y : { y : Fin (p - 1) → ZMod p // y k₀ = 0 },
          ∏ i : Fin (p - 1), (∑ j : Fin (p - 1), A i j * decomp (t, y) j) ^ (p - 1)) =
        ∑ y : { y : Fin (p - 1) → ZMod p // y k₀ = 0 },
          ∏ i : Fin (p - 1), (∑ j : Fin (p - 1), A i j * y.1 j) ^ (p - 1) := by
      intro t
      refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun i _ => ?_
      rw [hinv_t t y i]
    simp_rw [hslice]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · have hunit : IsUnit A.det := (isUnit_iff_ne_zero).mpr hdet
    let e : (Fin (p - 1) → ZMod p) ≃ (Fin (p - 1) → ZMod p) :=
      { toFun := A.mulVec
        invFun := A⁻¹.mulVec
        left_inv := fun x => by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
        right_inv := fun y => by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec] }
    unfold glynnPhi
    have hsum_e := Fintype.sum_equiv e
      (fun x : Fin (p - 1) → ZMod p =>
        ∏ i : Fin (p - 1), (∑ j : Fin (p - 1), A i j * x j) ^ (p - 1))
      (fun y : Fin (p - 1) → ZMod p =>
        ∏ i : Fin (p - 1), (y i) ^ (p - 1))
      (fun x => by
        refine Finset.prod_congr rfl fun i _ => ?_
        rfl)
    have hps := (Fintype.prod_sum (fun (_i : Fin (p - 1)) (z : ZMod p) => z ^ (p - 1))).symm
    rw [hsum_e, hps]
    simp_rw [sum_zmod_pow_eq_neg_one]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, heven.neg_one_pow]
    have hdet1 : A.det ^ (p - 1) = 1 := by
      simpa [ZMod.card p] using FiniteField.pow_card_sub_one_eq_one A.det hdet
    exact hdet1.symm

theorem prod_apply_eq_prod_pow_card_filter {ι κ M : Type*} [CommMonoid M]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (g : κ → M) (f : ι → κ) :
    (∏ k : ι, g (f k)) =
      ∏ j : κ, (g j) ^ (Finset.univ.filter (fun k : ι => f k = j)).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := f) (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  calc
    (∏ k ∈ Finset.univ.filter (fun k : ι => f k = j), g (f k))
        = ∏ _k ∈ Finset.univ.filter (fun k : ι => f k = j), g j := by
            refine Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
    _ = (g j) ^ (Finset.univ.filter (fun k : ι => f k = j)).card := Finset.prod_const (g j)

theorem forall_card_filter_eq_one_iff_injective {n : ℕ} (f : Fin n → Fin n) :
    (∀ j : Fin n, (Finset.univ.filter (fun k : Fin n => f k = j)).card = 1) ↔
      Function.Injective f := by
  constructor
  · intro hcard k₁ k₂ heq
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hcard (f k₁))
    have hk1 : k₁ ∈ ({a} : Finset (Fin n)) := by
      rw [← ha]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, rfl⟩
    have hk2 : k₂ ∈ ({a} : Finset (Fin n)) := by
      rw [← ha]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k₂, heq.symm⟩
    rw [Finset.mem_singleton.mp hk1, Finset.mem_singleton.mp hk2]
  · intro hinj j
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
    obtain ⟨k₀, rfl⟩ := hbij.2 j
    have hsing : Finset.univ.filter (fun k : Fin n => f k = f k₀) = {k₀} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
    rw [hsing, Finset.card_singleton]

theorem sum_weight_mul_single_fiber {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : Odd p)
    (f : Fin (p - 1) → Fin (p - 1)) :
    (∑ r : Fin (p - 1) → ZMod p,
      (∏ j : Fin (p - 1), (r j) ^ (p - 2)) * (∏ k : Fin (p - 1), r (f k))) =
      if Function.Injective f then 1 else 0 := by
  have hp : Nat.Prime p := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp.two_le; rcases hp_odd with ⟨k, hk⟩; omega
  have heven : Even (p - 1) := by
    rcases hp_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hgroup : ∀ r : Fin (p - 1) → ZMod p,
      (∏ j : Fin (p - 1), (r j) ^ (p - 2)) * (∏ k : Fin (p - 1), r (f k)) =
      ∏ j : Fin (p - 1),
        (r j) ^ ((Finset.univ.filter (fun k : Fin (p - 1) => f k = j)).card + (p - 2)) := by
    intro r
    rw [prod_apply_eq_prod_pow_card_filter r f, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, add_comm]
  simp_rw [hgroup]
  have hps := (Fintype.prod_sum (fun (j : Fin (p - 1)) (z : ZMod p) =>
    z ^ ((Finset.univ.filter (fun k : Fin (p - 1) => f k = j)).card + (p - 2)))).symm
  rw [hps]
  have hfactor : ∀ j : Fin (p - 1),
      (∑ z : ZMod p,
        z ^ ((Finset.univ.filter (fun k : Fin (p - 1) => f k = j)).card + (p - 2))) =
      if (Finset.univ.filter (fun k : Fin (p - 1) => f k = j)).card = 1 then -1 else 0 := by
    intro j
    refine sum_zmod_pow_add_sub_two hp3 ?_
    calc
      (Finset.univ.filter (fun k : Fin (p - 1) => f k = j)).card
          ≤ (Finset.univ : Finset (Fin (p - 1))).card := Finset.card_filter_le _ _
      _ = p - 1 := by simp
  simp_rw [hfactor]
  by_cases hinj : Function.Injective f
  · simp only [hinj, ↓reduceIte]
    have hall := (forall_card_filter_eq_one_iff_injective f).mpr hinj
    simp_rw [hall]; simp only [↓reduceIte]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, heven.neg_one_pow]
  · simp only [hinj, ↓reduceIte]
    have hnot : ¬ ∀ j : Fin (p - 1),
        (Finset.univ.filter (fun k : Fin (p - 1) => f k = j)).card = 1 :=
      fun h => hinj ((forall_card_filter_eq_one_iff_injective f).mp h)
    simp only [not_forall] at hnot
    rcases hnot with ⟨j₀, hj0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj0])

theorem sum_weight_mul_glynnPhi {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : Odd p) :
    (∑ A : Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod p),
      (∏ i : Fin (p - 1), ∏ j : Fin (p - 1), (A i j) ^ (p - 2)) * glynnPhi p A) = 1 := by
  have hp : Nat.Prime p := Fact.out
  have heven : Even (p - 1) := by
    rcases hp_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  unfold glynnPhi
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrow_factor : ∀ x : Fin (p - 1) → ZMod p,
      (∑ A : Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod p),
        (∏ i : Fin (p - 1), ∏ j : Fin (p - 1), (A i j) ^ (p - 2)) *
          ∏ i : Fin (p - 1), (∑ j : Fin (p - 1), A i j * x j) ^ (p - 1)) =
      ∏ _i : Fin (p - 1),
        (∑ r : Fin (p - 1) → ZMod p,
          (∏ j : Fin (p - 1), (r j) ^ (p - 2)) *
            (∑ j : Fin (p - 1), r j * x j) ^ (p - 1)) := by
    intro x
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun (_i : Fin (p - 1)) (r : Fin (p - 1) → ZMod p) =>
      (∏ j : Fin (p - 1), (r j) ^ (p - 2)) * (∑ j : Fin (p - 1), r j * x j) ^ (p - 1))).symm
  simp_rw [hrow_factor]
  have hsingle_row : ∀ x : Fin (p - 1) → ZMod p,
      (∑ r : Fin (p - 1) → ZMod p,
        (∏ j : Fin (p - 1), (r j) ^ (p - 2)) *
          (∑ j : Fin (p - 1), r j * x j) ^ (p - 1)) =
      (((p - 1).factorial : ℕ) : ZMod p) * ∏ j : Fin (p - 1), x j := by
    intro x
    have hpow_expand : ∀ r : Fin (p - 1) → ZMod p,
        (∑ j : Fin (p - 1), r j * x j) ^ (p - 1) =
        ∑ f : Fin (p - 1) → Fin (p - 1),
          (∏ k : Fin (p - 1), r (f k)) * (∏ k : Fin (p - 1), x (f k)) := by
      intro r
      have hconst_prod : (∑ j : Fin (p - 1), r j * x j) ^ (p - 1) =
          ∏ _k : Fin (p - 1), ∑ j : Fin (p - 1), r j * x j := by
        simp [Finset.prod_const]
      rw [hconst_prod, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
    simp_rw [hpow_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ f : Fin (p - 1) → Fin (p - 1),
        (∑ r : Fin (p - 1) → ZMod p,
          (∏ j : Fin (p - 1), (r j) ^ (p - 2)) *
            ((∏ k : Fin (p - 1), r (f k)) * (∏ k : Fin (p - 1), x (f k)))) =
        (if Function.Injective f then (1 : ZMod p) else 0) * ∏ j : Fin (p - 1), x j := by
      intro f
      have hassoc : ∀ r : Fin (p - 1) → ZMod p,
          (∏ j : Fin (p - 1), (r j) ^ (p - 2)) *
            ((∏ k : Fin (p - 1), r (f k)) * (∏ k : Fin (p - 1), x (f k))) =
          ((∏ j : Fin (p - 1), (r j) ^ (p - 2)) * (∏ k : Fin (p - 1), r (f k))) *
            (∏ k : Fin (p - 1), x (f k)) := fun _ => by ring
      simp_rw [hassoc, ← Finset.sum_mul, sum_weight_mul_single_fiber hp_odd f]
      by_cases hinj : Function.Injective f
      · simp only [hinj, ↓reduceIte, one_mul]
        exact Fintype.prod_equiv (equivOfInjectiveFin f hinj) _ _ (fun _ => rfl)
      · simp [hinj]
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    let emb : Equiv.Perm (Fin (p - 1)) → Fin (p - 1) → Fin (p - 1) := fun σ => ⇑σ
    have hemb_inj : Function.Injective emb := Equiv.coe_fn_injective
    have himg : (Finset.univ : Finset (Equiv.Perm (Fin (p - 1)))).image emb =
        Finset.univ.filter (fun f : Fin (p - 1) → Fin (p - 1) => Function.Injective f) := by
      ext f
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨σ, hσ⟩ => hσ ▸ σ.injective,
             fun hf => ⟨equivOfInjectiveFin f hf, rfl⟩⟩
    calc
      (∑ f : Fin (p - 1) → Fin (p - 1), if Function.Injective f then (1 : ZMod p) else 0)
          = ∑ _f ∈ Finset.univ.filter
              (fun f : Fin (p - 1) → Fin (p - 1) => Function.Injective f), (1 : ZMod p) := by
            rw [← Finset.sum_filter]
      _ = (((Finset.univ.filter
              (fun f : Fin (p - 1) → Fin (p - 1) => Function.Injective f)).card : ℕ) : ZMod p) := by
            simp
      _ = ((((Finset.univ : Finset (Equiv.Perm (Fin (p - 1)))).image emb).card : ℕ) : ZMod p) := by
            rw [himg]
      _ = (((p - 1).factorial : ℕ) : ZMod p) := by
            rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ,
              Fintype.card_perm, Fintype.card_fin]
  simp_rw [hsingle_row, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum]
  have hx_pow : ∀ x : Fin (p - 1) → ZMod p,
      (∏ j : Fin (p - 1), x j) ^ (p - 1) = ∏ j : Fin (p - 1), (x j) ^ (p - 1) := by
    intro x
    rw [Finset.prod_pow]
  simp_rw [hx_pow]
  have hps := (Fintype.prod_sum (fun (_j : Fin (p - 1)) (z : ZMod p) => z ^ (p - 1))).symm
  rw [hps]
  simp_rw [sum_zmod_pow_eq_neg_one]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, heven.neg_one_pow, mul_one]
  have hfac_ne : (((p - 1).factorial : ℕ) : ZMod p) ≠ 0 := by
    have hlt_ne : ∀ k : ℕ, k < p → ((k.factorial : ℕ) : ZMod p) ≠ 0 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ m ih =>
          intro hm
          rw [Nat.factorial_succ, Nat.cast_mul]
          refine mul_ne_zero ?_ (ih (by omega))
          intro h0
          have hdvd : p ∣ m + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h0
          have hle : p ≤ m + 1 := Nat.le_of_dvd (by omega) hdvd
          omega
    exact hlt_ne (p - 1) (by have := hp.two_le; omega)
  simpa [ZMod.card p] using FiniteField.pow_card_sub_one_eq_one _ hfac_ne

theorem sum_weight_mul_det_pow {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : Odd p) :
    (∑ A : Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod p),
      (∏ i : Fin (p - 1), ∏ j : Fin (p - 1), (A i j) ^ (p - 2)) * A.det ^ (p - 1)) =
      (alonTarsiRowNumber (p - 1) : ZMod p) := by
  have hdet_pow : ∀ A : Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod p),
      A.det ^ (p - 1) =
        ∑ π : Fin (p - 1) → Equiv.Perm (Fin (p - 1)),
          (∏ s : Fin (p - 1), ((Equiv.Perm.sign (π s) : ℤ) : ZMod p)) *
            ∏ i : Fin (p - 1), ∏ s : Fin (p - 1), A i (π s i) := by
    intro A
    have hdet1 : A.det = ∑ σ : Equiv.Perm (Fin (p - 1)),
        ((Equiv.Perm.sign σ : ℤ) : ZMod p) * ∏ i : Fin (p - 1), A i (σ i) := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      rfl
    have hconst : A.det ^ (p - 1) = ∏ _s : Fin (p - 1), A.det := by simp [Finset.prod_const]
    rw [hconst, hdet1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_comm]
  simp_rw [hdet_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hπ_eval : ∀ π : Fin (p - 1) → Equiv.Perm (Fin (p - 1)),
      (∑ A : Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod p),
        (∏ i : Fin (p - 1), ∏ j : Fin (p - 1), (A i j) ^ (p - 2)) *
          ((∏ s : Fin (p - 1), ((Equiv.Perm.sign (π s) : ℤ) : ZMod p)) *
            ∏ i : Fin (p - 1), ∏ s : Fin (p - 1), A i (π s i))) =
      ((if IsLatinRowTuple π then latinRowSign π else 0 : ℤ) : ZMod p) := by
    intro π
    have hpull : ∀ A : Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod p),
        (∏ i : Fin (p - 1), ∏ j : Fin (p - 1), (A i j) ^ (p - 2)) *
          ((∏ s : Fin (p - 1), ((Equiv.Perm.sign (π s) : ℤ) : ZMod p)) *
            ∏ i : Fin (p - 1), ∏ s : Fin (p - 1), A i (π s i)) =
        (∏ s : Fin (p - 1), ((Equiv.Perm.sign (π s) : ℤ) : ZMod p)) *
          ∏ i : Fin (p - 1),
            ((∏ j : Fin (p - 1), (A i j) ^ (p - 2)) * ∏ s : Fin (p - 1), A i (π s i)) := by
      intro A
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [hpull, ← Finset.mul_sum]
    have hprod_A :
        (∑ A : Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod p),
          ∏ i : Fin (p - 1),
            ((∏ j : Fin (p - 1), (A i j) ^ (p - 2)) * ∏ s : Fin (p - 1), A i (π s i))) =
        ∏ i : Fin (p - 1),
          (if Function.Injective (fun s : Fin (p - 1) => π s i) then (1 : ZMod p) else 0) := by
      have hps := (Fintype.prod_sum (fun (i : Fin (p - 1)) (r : Fin (p - 1) → ZMod p) =>
        (∏ j : Fin (p - 1), (r j) ^ (p - 2)) * ∏ s : Fin (p - 1), r (π s i))).symm
      refine hps.trans ?_
      refine Finset.prod_congr rfl fun i _ => ?_
      exact sum_weight_mul_single_fiber hp_odd (fun s => π s i)
    rw [hprod_A]
    by_cases hlat : IsLatinRowTuple π
    · simp only [hlat, ↓reduceIte, latinRowSign]
      have hall : ∀ i : Fin (p - 1),
          (if Function.Injective (fun s : Fin (p - 1) => π s i) then (1 : ZMod p) else 0) = 1 :=
        fun i => by simp [hlat i]
      simp_rw [hall, Finset.prod_const_one, mul_one]
      push_cast; rfl
    · simp only [hlat, ↓reduceIte, Int.cast_zero]
      unfold IsLatinRowTuple at hlat
      simp only [not_forall] at hlat
      rcases hlat with ⟨i₀, hi0⟩
      have hfac0 : (if Function.Injective (fun s : Fin (p - 1) => π s i₀) then (1 : ZMod p) else 0) = 0 := by
        simp [show ¬ Function.Injective (fun s : Fin (p - 1) => π s i₀) from hi0]
      have hprod0 : (∏ i : Fin (p - 1),
          (if Function.Injective (fun s : Fin (p - 1) => π s i) then (1 : ZMod p) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hfac0
      rw [hprod0, mul_zero]
  simp_rw [hπ_eval]
  unfold alonTarsiRowNumber
  push_cast
  rfl

/-! ## Part 3: Glynn's Main Theorems on Alon–Tarsi and Rota's Basis Conjecture -/

/-- **David Glynn's (2010) Congruence Theorem (`AT(p - 1) ≡ (-1)^((p - 1)/2) (mod p)`)**:
For every odd prime `p`, `(alonTarsiNumber (p - 1) : ZMod p) = (-1 : ZMod p) ^ ((p - 1) / 2)`. -/
theorem glynn_alonTarsi_prime_sub_one_mod {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : Odd p) :
    (alonTarsiNumber (p - 1) : ZMod p) = (-1 : ZMod p) ^ ((p - 1) / 2) := by
  have hrow1 : (alonTarsiRowNumber (p - 1) : ZMod p) = 1 := by
    rw [← sum_weight_mul_det_pow hp_odd]
    have hpt : ∀ A : Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod p),
        A.det ^ (p - 1) = glynnPhi p A := fun A => (glynnPhi_eq_det_pow hp_odd A).symm
    simp_rw [hpt]
    exact sum_weight_mul_glynnPhi hp_odd
  rw [alonTarsiNumber_eq_pow_mul_rowNumber (p - 1)]
  push_cast
  rw [hrow1, mul_one]
  have hp : Nat.Prime p := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; rcases hp_odd with ⟨k, hk⟩; omega
  rcases hp_odd with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hsub_a : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hsub_a]
  have hdiv1 : 2 * k / 2 = k := by omega
  have hdiv2 : 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1) := by
    rw [show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring,
      Nat.mul_div_right _ (by decide : 0 < 2)]
  rw [hdiv1, hdiv2]
  have hpar : k * (2 * k - 1) = k + 2 * (k * (k - 1)) := by
    rcases k with _ | m
    · omega
    · have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h2 : m + 1 - 1 = m := by omega
      rw [h1, h2]; ring
  rw [hpar, pow_add, pow_mul]
  norm_num

/-- **Glynn's Alon–Tarsi Non-Vanishing Theorem (`AT(p - 1) ≠ 0`)**:
For every odd prime `p`, `alonTarsiNumber (p - 1) ≠ 0` (and `ELS(p - 1) ≠ OLS(p - 1)`). -/
theorem glynn_alonTarsi_prime_sub_one_ne_zero {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) :
    alonTarsiNumber (p - 1) ≠ 0 ∧
      evenLatinSquareCount (p - 1) ≠ oddLatinSquareCount (p - 1) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hcast_ne : (alonTarsiNumber (p - 1) : ZMod p) ≠ 0 := by
    rw [glynn_alonTarsi_prime_sub_one_mod hp_odd]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hAT_ne : alonTarsiNumber (p - 1) ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero] at hcast_ne; exact hcast_ne rfl
  refine ⟨hAT_ne, ?_⟩
  intro heq
  have hsub := alonTarsiNumber_eq_even_sub_odd (p - 1)
  rw [heq, sub_self] at hsub
  exact hAT_ne hsub

/-- **Glynn's Theorem for Rota's Basis Conjecture in Characteristic Zero**:
For every odd prime `p` and every field `K` of characteristic zero, `RotaVectorSpaceConjecture K (p - 1)`
holds unconditionally (covering `n = 2, 4, 6, 10, 12, 16, 18, 22, 28, 30, ...`). -/
theorem rotaVectorSpaceConjecture_prime_sub_one_charZero
    (K : Type*) [Field K] [CharZero K] {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) :
    RotaVectorSpaceConjecture K (p - 1) :=
  rotaVectorSpaceConjecture_of_alonTarsi_ne_zero K (p - 1)
    (glynn_alonTarsi_prime_sub_one_ne_zero hp hp_odd).1

/-- **Glynn's Theorem for Rota's Basis Conjecture over `ZMod p`**:
For every odd prime `p`, `RotaVectorSpaceConjecture (ZMod p) (p - 1)` holds unconditionally. -/
theorem rotaVectorSpaceConjecture_prime_sub_one_zmod
    {p : ℕ} [Fact (Nat.Prime p)] (hp_odd : Odd p) :
    RotaVectorSpaceConjecture (ZMod p) (p - 1) := by
  refine rotaVectorSpaceConjecture_of_alonTarsi_cast_ne_zero (ZMod p) (p - 1) ?_
  rw [glynn_alonTarsi_prime_sub_one_mod hp_odd]
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

end TruthMines.RotaBasisConjecture
