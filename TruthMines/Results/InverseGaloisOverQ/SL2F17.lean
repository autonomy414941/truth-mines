module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# Group Theory, Bruhat Decomposition, and Artin Galois Criterion for `SL₂(𝔽₁₇)`

This file establishes the kernel-verified group-theoretic and Galois-theoretic foundation for
realizing `SL₂(𝔽₁₇) = Matrix.SpecialLinearGroup (Fin 2) (ZMod 17)` (of order `4896`) as a Galois
group over `ℚ` without `native_decide`:

1. **`card_sl2f17`**: `Fintype.card SL2F17 = 4896` via the explicit 2-cell Bruhat bijection
   `SL₂(𝔽₁₇) ≃ (𝔽₁₇ˣ × 𝔽₁₇) ⊕ (𝔽₁₇ × 𝔽₁₇ˣ × 𝔽₁₇)`.
2. **`injective_of_map_neg_one_ne_one`**: Every group homomorphism `ρ : SL2F17 →* G` satisfying
   `ρ (-1) ≠ 1` is injective (proved algebraically via upper-triangular commutator elimination
   and `D(4)`-conjugation using `4² = -1` in `ZMod 17`).
3. **`isGalois_and_aut_mulEquiv_sl2f17`**: Artin's theorem specialization proving that any
   extension field `M / ℚ` with `Module.finrank ℚ M ≤ 4896` admitting a homomorphism
   `ρ : SL2F17 →* (M ≃ₐ[ℚ] M)` with `ρ (-1) ≠ 1` satisfies `IsGalois ℚ M` and
   `Nonempty ((M ≃ₐ[ℚ] M) ≃* SL2F17)`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.InverseGaloisOverQ

open Matrix Matrix.SpecialLinearGroup

/-- The target finite quasisimple group `SL₂(𝔽₁₇)` of order `4896`. -/
abbrev SL2F17 : Type := Matrix.SpecialLinearGroup (Fin 2) (ZMod 17)

/-- Abbreviation for `2 × 2` matrices over `𝔽₁₇`. -/
abbrev Mat2F17 : Type := Matrix (Fin 2) (Fin 2) (ZMod 17)

instance fact_prime_17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-! ## Elementary Matrices in `SL₂(𝔽₁₇)` -/

/-- Upper unipotent matrix `T(x) = !![1, x; 0, 1]` in `SL₂(𝔽₁₇)`. -/
def matT (x : ZMod 17) : SL2F17 :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Weyl element `S = !![0, -1; 1, 0]` in `SL₂(𝔽₁₇)`. -/
def matS : SL2F17 :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- Diagonal torus matrix `D(u) = !![u, 0; 0, u⁻¹]` in `SL₂(𝔽₁₇)`. -/
def matD (u : (ZMod 17)ˣ) : SL2F17 :=
  ⟨!![(u : ZMod 17), 0; 0, ((u⁻¹ : (ZMod 17)ˣ) : ZMod 17)], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, sub_zero, Units.mul_inv]⟩

/-- Monomial Weyl element `W(u) = !![0, u; -u⁻¹, 0] = D(u) * S⁻¹` in `SL₂(𝔽₁₇)`. -/
def matW (u : (ZMod 17)ˣ) : SL2F17 :=
  ⟨!![0, (u : ZMod 17); -((u⁻¹ : (ZMod 17)ˣ) : ZMod 17), 0], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, zero_sub, mul_neg, neg_neg, Units.mul_inv]⟩

@[simp] lemma coe_matT (x : ZMod 17) : (matT x : Mat2F17) = !![1, x; 0, 1] := rfl
@[simp] lemma coe_matS : (matS : Mat2F17) = !![0, -1; 1, 0] := rfl
@[simp] lemma coe_matD (u : (ZMod 17)ˣ) :
    (matD u : Mat2F17) = !![(u : ZMod 17), 0; 0, ((u⁻¹ : (ZMod 17)ˣ) : ZMod 17)] := rfl
@[simp] lemma coe_matW (u : (ZMod 17)ˣ) :
    (matW u : Mat2F17) = !![0, (u : ZMod 17); -((u⁻¹ : (ZMod 17)ˣ) : ZMod 17), 0] := rfl

/-- Helper extensionality lemma for `2 × 2` matrices in `SL₂(𝔽₁₇)`. -/
lemma sl2_ext {A B : SL2F17}
    (h00 : (A : Mat2F17) 0 0 = (B : Mat2F17) 0 0)
    (h01 : (A : Mat2F17) 0 1 = (B : Mat2F17) 0 1)
    (h10 : (A : Mat2F17) 1 0 = (B : Mat2F17) 1 0)
    (h11 : (A : Mat2F17) 1 1 = (B : Mat2F17) 1 1) : A = B := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

lemma sl2_det (A : SL2F17) :
    (A : Mat2F17) 0 0 * (A : Mat2F17) 1 1 - (A : Mat2F17) 0 1 * (A : Mat2F17) 1 0 = 1 := by
  have h : det (A : Mat2F17) = 1 := A.2
  rwa [Matrix.det_fin_two] at h

lemma matT_zero : matT 0 = 1 := by
  apply sl2_ext <;> simp

lemma matT_add (x y : ZMod 17) : matT (x + y) = matT x * matT y := by
  apply sl2_ext <;> simp [add_comm]

lemma matT_inv (x : ZMod 17) : (matT x)⁻¹ = matT (-x) := by
  apply mul_left_cancel (a := matT x)
  rw [mul_inv_cancel, ← matT_add, add_neg_cancel, matT_zero]

lemma matT_natPow (k : ℕ) : (matT 1) ^ k = matT (k : ZMod 17) := by
  induction k with
  | zero => simp [matT_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← matT_add, Nat.cast_add, Nat.cast_one]

lemma matS_sq : matS ^ 2 = (-1 : SL2F17) := by
  rw [sq]
  apply sl2_ext <;> simp

lemma matD_one : matD 1 = 1 := by
  apply sl2_ext <;> simp

lemma matD_mul (u v : (ZMod 17)ˣ) : matD (u * v) = matD u * matD v := by
  apply sl2_ext
  · simp only [coe_mul, coe_matD, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mul, mul_zero, add_zero]
  · simp only [coe_mul, coe_matD, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero]
  · simp only [coe_mul, coe_matD, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero]
  · simp only [coe_mul, coe_matD, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, _root_.mul_inv_rev, Units.val_mul,
      zero_mul, zero_add]
    exact mul_comm _ _

lemma matD_inv (u : (ZMod 17)ˣ) : (matD u)⁻¹ = matD u⁻¹ := by
  apply mul_left_cancel (a := matD u)
  rw [mul_inv_cancel, ← matD_mul, mul_inv_cancel, matD_one]

lemma matD_neg_one : matD (-1) = (-1 : SL2F17) := by
  apply sl2_ext <;> simp

lemma matW_eq_matD_mul_matS_inv (u : (ZMod 17)ˣ) : matW u = matD u * matS⁻¹ := by
  have hSinv : ((matS⁻¹ : SL2F17) : Mat2F17) = !![0, 1; -1, 0] := by
    rw [coe_inv, coe_matS, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  apply sl2_ext <;>
    simp only [coe_matW, coe_mul, coe_matD, hSinv, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one, mul_neg, neg_zero, add_zero, zero_add]

/-! ## Bruhat Bijection and Cardinality `|SL₂(𝔽₁₇)| = 4896` -/

/-- Equivalence between `(ZMod 17)ˣ` and `{ x : ZMod 17 // x ≠ 0 }`. -/
noncomputable def unitsEquivNeZero17 : (ZMod 17)ˣ ≃ { x : ZMod 17 // x ≠ 0 } where
  toFun u := ⟨(u : ZMod 17), u.ne_zero⟩
  invFun x := Units.mk0 x.1 x.2
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl

lemma card_units_zmod17 : Fintype.card (ZMod 17)ˣ = 16 := by
  rw [Fintype.card_congr unitsEquivNeZero17, Fintype.card_subtype_compl,
    ZMod.card 17, Fintype.card_unique]

/-- Explicit 2-cell Bruhat decomposition bijection for `SL₂(𝔽₁₇)`. -/
noncomputable def bruhatEquiv :
    SL2F17 ≃ ((ZMod 17)ˣ × ZMod 17) ⊕ (ZMod 17 × (ZMod 17)ˣ × ZMod 17) where
  toFun A :=
    if hc : (A : Mat2F17) 1 0 = 0 then
      have had : (A : Mat2F17) 0 0 * (A : Mat2F17) 1 1 = 1 := by
        have hd := sl2_det A
        rw [hc, mul_zero, sub_zero] at hd
        exact hd
      Sum.inl (⟨(A : Mat2F17) 0 0, (A : Mat2F17) 1 1, had,
        mul_comm ((A : Mat2F17) 0 0) ((A : Mat2F17) 1 1) ▸ had⟩, (A : Mat2F17) 0 1)
    else
      Sum.inr ((A : Mat2F17) 0 0, Units.mk0 ((A : Mat2F17) 1 0) hc, (A : Mat2F17) 1 1)
  invFun
    | Sum.inl (u, b) =>
        ⟨!![(u : ZMod 17), b; 0, ((u⁻¹ : (ZMod 17)ˣ) : ZMod 17)], by
          rw [Matrix.det_fin_two]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_zero, sub_zero, Units.mul_inv]⟩
    | Sum.inr (a, u, d) =>
        ⟨!![a, (a * d - 1) * ((u⁻¹ : (ZMod 17)ˣ) : ZMod 17); (u : ZMod 17), d], by
          rw [Matrix.det_fin_two]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          calc a * d - (a * d - 1) * ((u⁻¹ : (ZMod 17)ˣ) : ZMod 17) * (u : ZMod 17)
              = a * d - (a * d - 1) * (((u⁻¹ : (ZMod 17)ˣ) : ZMod 17) * (u : ZMod 17)) := by ring
            _ = a * d - (a * d - 1) * 1 := by rw [Units.inv_mul]
            _ = 1 := by ring⟩
  left_inv A := by
    dsimp only
    split_ifs with hc
    · apply sl2_ext
      · rfl
      · rfl
      · exact hc.symm
      · rfl
    · have hd := sl2_det A
      apply sl2_ext
      · rfl
      · change ((A : Mat2F17) 0 0 * (A : Mat2F17) 1 1 - 1) *
            (((Units.mk0 ((A : Mat2F17) 1 0) hc)⁻¹ : (ZMod 17)ˣ) : ZMod 17) = (A : Mat2F17) 0 1
        rw [Units.val_inv_eq_inv_val, Units.val_mk0]
        calc ((A : Mat2F17) 0 0 * (A : Mat2F17) 1 1 - 1) * ((A : Mat2F17) 1 0)⁻¹
            = ((A : Mat2F17) 0 1 * (A : Mat2F17) 1 0) * ((A : Mat2F17) 1 0)⁻¹ := by
                congr 1; linear_combination hd
          _ = (A : Mat2F17) 0 1 := mul_inv_cancel_right₀ hc ((A : Mat2F17) 0 1)
      · exact Units.val_mk0 hc
      · rfl
  right_inv x := by
    rcases x with ⟨u, b⟩ | ⟨a, u, d⟩
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq, and_true]
      ext; rfl
    · have hu : (u : ZMod 17) ≠ 0 := u.ne_zero
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hu, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, true_and, and_true]
      ext; rfl

/-- The exact cardinality of `SL₂(𝔽₁₇)` is `16 * 17 + 17 * 16 * 17 = 4896`. -/
theorem card_sl2f17 : Fintype.card SL2F17 = 4896 := by
  rw [Fintype.card_congr bruhatEquiv, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_prod, card_units_zmod17, ZMod.card 17]

/-! ## Algebraic Faithfulness Criterion (`ρ (-1) ≠ 1 ⟹ Injective ρ`) -/

private lemma matT_one_not_mem_ker {G : Type*} [Group G] (ρ : SL2F17 →* G)
    (hneg : ρ (-1) ≠ 1) : matT 1 ∉ ρ.ker := by
  intro hT1
  have hTm1 : matT (-1) ∈ ρ.ker := by
    rw [← matT_inv 1]; exact Subgroup.inv_mem _ hT1
  have hLow : (matS * matT 1 * matS⁻¹)⁻¹ ∈ ρ.ker :=
    Subgroup.inv_mem _ (Subgroup.Normal.conj_mem inferInstance _ hT1 matS)
  have hS_eq : matT (-1) * (matS * matT 1 * matS⁻¹)⁻¹ * matT (-1) = matS := by
    apply sl2_ext <;> simp [Matrix.adjugate_fin_two]
  have hS : matS ∈ ρ.ker := hS_eq ▸ Subgroup.mul_mem _ (Subgroup.mul_mem _ hTm1 hLow) hTm1
  have hNeg1 : (-1 : SL2F17) ∈ ρ.ker := matS_sq ▸ pow_mem hS 2
  exact hneg (MonoidHom.mem_ker.mp hNeg1)

private lemma matT_eq_one_of_mem_ker {G : Type*} [Group G] (ρ : SL2F17 →* G)
    (hneg : ρ (-1) ≠ 1) {b : ZMod 17} (hb : matT b ∈ ρ.ker) : b = 0 := by
  by_contra hne
  have hpow : (matT b) ^ (b⁻¹.val) ∈ ρ.ker := pow_mem hb b⁻¹.val
  have hpow_eq : (matT b) ^ (b⁻¹.val) = matT 1 := by
    have hgen : ∀ n : ℕ, (matT b) ^ n = matT ((n : ZMod 17) * b) := by
      intro n
      induction n with
      | zero => simp [matT_zero]
      | succ m ih =>
        rw [pow_succ, ih, ← matT_add, Nat.cast_add, Nat.cast_one]
        congr 1; ring
    rw [hgen, ZMod.natCast_zmod_val, inv_mul_cancel₀ hne]
  exact matT_one_not_mem_ker ρ hneg (hpow_eq ▸ hpow)

private lemma upper_eq_one_of_mem_ker {G : Type*} [Group G] (ρ : SL2F17 →* G)
    (hneg : ρ (-1) ≠ 1) (U : SL2F17) (hc : (U : Mat2F17) 1 0 = 0) (hU : U ∈ ρ.ker) : U = 1 := by
  set a : ZMod 17 := (U : Mat2F17) 0 0
  set b : ZMod 17 := (U : Mat2F17) 0 1
  set d : ZMod 17 := (U : Mat2F17) 1 1
  have had : a * d = 1 := by
    have hd := sl2_det U; dsimp [a, b, d]; rw [hc, mul_zero, sub_zero] at hd; exact hd
  have hU_coe : (U : Mat2F17) = !![a, b; 0, d] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, d, hc]
  have hcomm : ∀ x : ZMod 17, matT ((1 - a ^ 2) * x) ∈ ρ.ker := by
    intro x
    have hmem : (matT x * U * (matT x)⁻¹) * U⁻¹ ∈ ρ.ker :=
      Subgroup.mul_mem _ (Subgroup.Normal.conj_mem inferInstance U hU (matT x))
        (Subgroup.inv_mem _ hU)
    have heq : (matT x * U * (matT x)⁻¹) * U⁻¹ = matT ((1 - a ^ 2) * x) := by
      rw [matT_inv]
      apply sl2_ext <;> simp [Matrix.adjugate_fin_two, hU_coe]
      · exact had
      · linear_combination x * had
      · rw [mul_comm]; exact had
    exact heq ▸ hmem
  have ha2 : 1 - a ^ 2 = 0 := by
    by_contra hne
    have h1 := hcomm (1 - a ^ 2)⁻¹
    rw [mul_inv_cancel₀ hne] at h1
    exact matT_one_not_mem_ker ρ hneg h1
  have ha_cases : a = 1 ∨ a = -1 := by
    have hfac : (a - 1) * (a + 1) = 0 := by linear_combination -ha2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2
  rcases ha_cases with ha1 | ham1
  · have hd1 : d = 1 := by linear_combination had - d * ha1
    have hU_eq : U = matT b := by
      apply sl2_ext <;> simp [hU_coe, ha1, hd1]
    have hb0 : b = 0 := matT_eq_one_of_mem_ker ρ hneg (hU_eq ▸ hU)
    rw [hU_eq, hb0, matT_zero]
  · have hdm1 : d = -1 := by linear_combination -had + d * ham1
    have hUsq_eq : U ^ 2 = matT (-2 * b) := by
      rw [sq]
      apply sl2_ext <;> simp [hU_coe, ham1, hdm1]
      ring
    have h2b : -2 * b = 0 := matT_eq_one_of_mem_ker ρ hneg (hUsq_eq ▸ pow_mem hU 2)
    have hm2_ne : (-2 : ZMod 17) ≠ 0 := by
      intro h0
      have h2 : (2 : ZMod 17) = 0 := neg_eq_zero.mp h0
      have hdvd : (17 : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 17).mp h2
      omega
    have hb0 : b = 0 := (mul_eq_zero.mp h2b).resolve_left hm2_ne
    have hU_neg1 : U = -1 := by
      apply sl2_ext <;> simp [hU_coe, ham1, hb0, hdm1]
    exfalso
    exact hneg (MonoidHom.mem_ker.mp (hU_neg1 ▸ hU))

/-- **Faithfulness Theorem for `SL₂(𝔽₁₇)`**: Every group homomorphism `ρ : SL2F17 →* G` that does
not kill the unique central involution `-1` is injective. -/
theorem injective_of_map_neg_one_ne_one {G : Type*} [Group G]
    (ρ : SL2F17 →* G) (hneg : ρ (-1) ≠ 1) : Function.Injective ρ := by
  rw [injective_iff_map_eq_one]
  intro A hA
  have hAmem : A ∈ ρ.ker := MonoidHom.mem_ker.mpr hA
  by_cases hc : (A : Mat2F17) 1 0 = 0
  · exact upper_eq_one_of_mem_ker ρ hneg A hc hAmem
  · exfalso
    set a : ZMod 17 := (A : Mat2F17) 0 0
    set b : ZMod 17 := (A : Mat2F17) 0 1
    set c : ZMod 17 := (A : Mat2F17) 1 0
    set d : ZMod 17 := (A : Mat2F17) 1 1
    have had : a * d - b * c = 1 := sl2_det A
    have hA_coe : (A : Mat2F17) = !![a, b; c, d] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    let A' : SL2F17 := matT (-a * c⁻¹) * A * (matT (-a * c⁻¹))⁻¹
    have hA'_mem : A' ∈ ρ.ker :=
      Subgroup.Normal.conj_mem inferInstance A hAmem (matT (-a * c⁻¹))
    have hA'_coe : (A' : Mat2F17) = !![0, -c⁻¹; c, d + a] := by
      have hbc : b - a * c⁻¹ * d = -c⁻¹ := by
        apply mul_right_cancel₀ hc
        calc (b - a * c⁻¹ * d) * c = b * c - a * d * (c⁻¹ * c) := by ring
          _ = b * c - a * d := by rw [inv_mul_cancel₀ hc, mul_one]
          _ = -1 := by linear_combination -had
          _ = -c⁻¹ * c := by rw [neg_mul, inv_mul_cancel₀ hc]
      have h1 : a - a * c⁻¹ * c = 0 := by
        calc a - a * c⁻¹ * c = a - a * (c⁻¹ * c) := by ring
          _ = 0 := by rw [inv_mul_cancel₀ hc, mul_one, sub_self]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A', matT_inv, hA_coe]
      · linear_combination h1
      · linear_combination a * c⁻¹ * h1 + hbc
      · calc c * (a * c⁻¹) + d = a * (c * c⁻¹) + d := by ring
          _ = d + a := by rw [mul_inv_cancel₀ hc, mul_one, add_comm]
    have h16 : (16 : ZMod 17) = -1 := by
      have h17 : (17 : ZMod 17) = 0 := CharP.cast_eq_zero (ZMod 17) 17
      linear_combination h17
    let D4 : SL2F17 := ⟨!![4, 0; 0, -4], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -h16⟩
    let C : SL2F17 := matS * ((D4 * A' * D4⁻¹) * A'⁻¹) * matS⁻¹
    have hC_mem : C ∈ ρ.ker := by
      refine Subgroup.Normal.conj_mem inferInstance _ ?_ matS
      exact Subgroup.mul_mem _
        (Subgroup.Normal.conj_mem inferInstance A' hA'_mem D4)
        (Subgroup.inv_mem _ hA'_mem)
    have hD4_coe : (D4 : Mat2F17) = !![4, 0; 0, -4] := rfl
    have hC_coe : (C : Mat2F17) = !![-1, 2 * c * (d + a); 0, -1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [C, Matrix.adjugate_fin_two, hA'_coe, hD4_coe]
      · calc 4 * c * 4 * c⁻¹ = (16 : ZMod 17) * (c * c⁻¹) := by ring
          _ = -1 := by rw [mul_inv_cancel₀ hc, mul_one, h16]
      · calc -(4 * (d + a) * 4 * c) + -(4 * c * 4 * (d + a))
            = -2 * (16 : ZMod 17) * c * (d + a) := by ring
          _ = 2 * c * (d + a) := by rw [h16]; ring
      · calc 4 * c⁻¹ * 4 * c = (16 : ZMod 17) * (c⁻¹ * c) := by ring
          _ = -1 := by rw [inv_mul_cancel₀ hc, mul_one, h16]
    have hC10 : (C : Mat2F17) 1 0 = 0 := by rw [hC_coe]; simp
    have hC_one : C = 1 := upper_eq_one_of_mem_ker ρ hneg C hC10 hC_mem
    have hC00 : (C : Mat2F17) 0 0 = ((1 : SL2F17) : Mat2F17) 0 0 :=
      congrArg (fun M : SL2F17 => (M : Mat2F17) 0 0) hC_one
    rw [hC_coe] at hC00
    have hm1 : (-1 : ZMod 17) = 1 := by simpa using hC00
    have h2 : (2 : ZMod 17) = 0 := by linear_combination -hm1
    have hdvd : (17 : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 17).mp h2
    omega

/-! ## Artin Galois-Group Recognition Wrapper -/

/-- **Artin Galois Criterion for `SL₂(𝔽₁₇)` over `ℚ`**:
Any finite-dimensional extension field `M / ℚ` of degree `finrank ℚ M ≤ 4896` carrying a group
homomorphism `ρ : SL2F17 →* (M ≃ₐ[ℚ] M)` with `ρ (-1) ≠ 1` is Galois over `ℚ` of exact degree
`4896` with Galois group `(M ≃ₐ[ℚ] M) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17)`. -/
theorem isGalois_and_aut_mulEquiv_sl2f17
    (M : Type*) [Field M] [Algebra ℚ M] [FiniteDimensional ℚ M]
    (hdeg : Module.finrank ℚ M ≤ 4896)
    (ρ : SL2F17 →* (M ≃ₐ[ℚ] M))
    (hneg : ρ (-1) ≠ 1) :
    IsGalois ℚ M ∧ Nonempty ((M ≃ₐ[ℚ] M) ≃* SL2F17) := by
  have hinj : Function.Injective ρ := injective_of_map_neg_one_ne_one ρ hneg
  have hle1 : 4896 ≤ Fintype.card (M ≃ₐ[ℚ] M) := by
    rw [← card_sl2f17]
    exact Fintype.card_le_of_injective ρ hinj
  have hle2 : Fintype.card (M ≃ₐ[ℚ] M) ≤ Module.finrank ℚ M := AlgEquiv.card_le
  have hcard : Fintype.card (M ≃ₐ[ℚ] M) = 4896 := by omega
  have hfinrank : Module.finrank ℚ M = 4896 := by omega
  have hgal : IsGalois ℚ M := by
    apply IsGalois.of_card_aut_eq_finrank
    rw [Nat.card_eq_fintype_card, hcard, hfinrank]
  have hbij : Function.Bijective ρ :=
    (Fintype.bijective_iff_injective_and_card ρ).mpr ⟨hinj, by rw [card_sl2f17, hcard]⟩
  exact ⟨hgal, ⟨(MulEquiv.ofBijective ρ hbij).symm⟩⟩

end TruthMines.Results.InverseGaloisOverQ
