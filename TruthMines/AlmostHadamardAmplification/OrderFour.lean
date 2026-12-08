import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TruthMines.AlmostHadamardAmplification.Defs

/-!
# Order-Four Hadamard Family and Phase-Selection Minimality

This file establishes:
1. Unitarity and flatness of `hadamard4 z` for every `z : ℂ` with `‖z‖ = 1`;
2. The explicit nonzero Hermitian generator `hadamard4Generator θ` showing that
   `hadamard4 (Complex.exp (-(2 * Complex.I * θ)))` realizes every phase `θ : ℝ` modulo `π`;
3. Phase-selection minimality of order 4:
   - any fixed flat unitary `H` of order `m` realizes only finitely many double-angles `e^{2 i θ}`
     (each is a root of the characteristic polynomial of the unitary symmetric matrix `Vᵀ V`);
   - monomial unitary equivalence preserves `RealizesPhase`;
   - every flat unitary of order `m ∈ {1, 2, 3}` is monomial-unitarily equivalent to
     `fourierMatrix m` (Haagerup classification in orders `≤ 3`);
   - consequently, the union of realized double-angles across all flat unitaries of orders
     `1, 2, 3` is finite, whereas `{hadamard4 z | ‖z‖ = 1}` realizes the entire unit circle.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.AlmostHadamardAmplification

open TruthMines.Core

/-! ## Unitarity, flatness, and universal phase selection for `hadamard4` -/

section Hadamard4

/-- Real sign mask `R_{ab, cd} = (-1)^(a + d) * 1_{b = c}` for `hadamard4`. -/
def hadamard4Mask (ab cd : Fin 2 × Fin 2) : ℝ :=
  if ab.2 = cd.1 then (-1 : ℝ) ^ (ab.1.1 + cd.2.1) else 0

/-- Explicit Hermitian generator `D(θ) = e^{i θ} M(e^{-2 i θ})` for `hadamard4 (e^{-2 i θ})`. -/
noncomputable def hadamard4Generator (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun cd₁ cd₂ =>
    if cd₁.1 = 0 ∧ cd₂.1 = 1 then
      (2 : ℂ)⁻¹ * (-1 : ℂ) ^ cd₁.2.1 * Complex.exp (-(Complex.I * (θ : ℂ)))
    else if cd₁.1 = 1 ∧ cd₂.1 = 0 then
      (2 : ℂ)⁻¹ * (-1 : ℂ) ^ cd₂.2.1 * Complex.exp (Complex.I * (θ : ℂ))
    else 0

theorem hadamard4_isFlat {z : ℂ} (hz : ‖z‖ = 1) : IsFlat (hadamard4 z) := by
  intro ab cd
  simp only [hadamard4, Matrix.of_apply, norm_mul, norm_inv, Complex.norm_ofNat, norm_pow,
    norm_neg, norm_one, one_pow, mul_one, hz, Fintype.card_prod, Fintype.card_fin]
  have hsqrt4 : Real.sqrt (2 * 2 : ℕ) = 2 := by
    rw [show (2 * 2 : ℕ) = 4 by rfl, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]

theorem hadamard4_mem_unitaryGroup {z : ℂ} (hz : ‖z‖ = 1) :
    hadamard4 z ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  have hzz : z * star z = 1 := by
    rw [complex_mul_star_eq_norm_sq, hz]
    norm_num
  rw [Matrix.mem_unitaryGroup_iff]
  change hadamard4 z * (hadamard4 z)ᴴ = 1
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, hadamard4, Matrix.of_apply, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, mul_zero,
      mul_one, add_zero, zero_add, pow_zero, pow_one, star_mul', star_inv₀, star_neg, star_one,
      star_ofNat, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, false_and, and_self]
  all_goals
    try simp only [show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num, star_one]
    first
    | (ring; done)
    | linear_combination (1 / 2 : ℂ) * hzz
    | linear_combination -(1 / 2 : ℂ) * hzz

theorem hadamard4Generator_isHermitian (θ : ℝ) : (hadamard4Generator θ).IsHermitian := by
  ext ⟨c₁, d₁⟩ ⟨c₂, d₂⟩
  simp only [Matrix.conjTranspose_apply, hadamard4Generator, Matrix.of_apply]
  have hexp1 : star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [mul_comm]
  have hexp2 : star (Complex.exp (-(Complex.I * (θ : ℂ)))) = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [mul_comm]
  fin_cases c₁ <;> fin_cases c₂ <;>
    simp [hexp1, hexp2, star_mul', star_pow, star_inv₀, star_neg, star_one, star_ofNat]

theorem hadamard4Generator_hsNormSq (θ : ℝ) : hsNormSq (hadamard4Generator θ) = 2 := by
  unfold hsNormSq
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hadamard4Generator, Matrix.of_apply]
  have h1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    simp
  have h2 : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
    have : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  simp [h1, h2]
  norm_num

theorem hadamard4Generator_ne_zero (θ : ℝ) : hadamard4Generator θ ≠ 0 := by
  rw [← hsNormSq_pos_iff, hadamard4Generator_hsNormSq]
  norm_num

theorem hadamard4_mul_generator (θ : ℝ) (ab cd : Fin 2 × Fin 2) :
    (hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) * hadamard4Generator θ) ab cd =
      Complex.exp (Complex.I * (θ : ℂ)) * (hadamard4Mask ab cd : ℂ) *
        hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) ab cd := by
  rcases ab with ⟨a, b⟩
  rcases cd with ⟨c, d⟩
  have hmul2 :
      Complex.exp (-(Complex.I * (θ : ℂ))) =
        Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(2 * Complex.I * (θ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hadamard4,
    hadamard4Generator, hadamard4Mask, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, zero_mul, mul_zero,
      mul_one, add_zero, zero_add, pow_zero, pow_one, ↓reduceIte, zero_ne_one, one_ne_zero,
      and_false, false_and, and_self, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
      Complex.ofReal_pow]
  all_goals
    first
    | (ring; done)
    | (rw [hmul2]; ring)

theorem hadamard4_realizesPhase (θ : ℝ) :
    RealizesPhase (hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ))))) θ := by
  refine ⟨hadamard4Generator θ, hadamard4Generator_isHermitian θ, hadamard4Generator_ne_zero θ, ?_⟩
  intro ab cd
  have hz : ‖Complex.exp (-(2 * Complex.I * (θ : ℂ)))‖ = 1 := by
    have : -(2 * Complex.I * (θ : ℂ)) = ((-2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]
    exact Complex.norm_exp_ofReal_mul_I (-2 * θ)
  have hne : hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) ab cd ≠ 0 :=
    (hadamard4_isFlat hz).ne_zero ab cd
  rw [hadamard4_mul_generator]
  have hcancel :
      Complex.exp (Complex.I * (θ : ℂ)) * (hadamard4Mask ab cd : ℂ) *
          hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) ab cd *
          star (entryPhase (hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ))))) ab cd) *
          Complex.exp (-(Complex.I * (θ : ℂ))) =
        ((hadamard4Mask ab cd *
            ‖hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) ab cd‖ : ℝ) : ℂ) := by
    have hexp : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc Complex.exp (Complex.I * (θ : ℂ)) * (hadamard4Mask ab cd : ℂ) *
            hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) ab cd *
            star (entryPhase (hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ))))) ab cd) *
            Complex.exp (-(Complex.I * (θ : ℂ)))
        = (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ)))) *
            (hadamard4Mask ab cd : ℂ) *
            (hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) ab cd *
              star (entryPhase (hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ))))) ab cd)) := by
          ring
      _ = ((hadamard4Mask ab cd *
            ‖hadamard4 (Complex.exp (-(2 * Complex.I * (θ : ℂ)))) ab cd‖ : ℝ) : ℂ) := by
          rw [hexp, one_mul, mul_star_entryPhase_of_ne_zero hne, Complex.ofReal_mul]
  rw [hcancel, Complex.ofReal_im]

end Hadamard4

/-! ## Phase-selection minimality of order four -/

section Minimality

/-- Set of unit complex numbers `e^{2 i θ}` whose half-angle `θ` is realized by `H`. -/
def realizedDoubleAngles {κ : Type*} [Fintype κ] [DecidableEq κ] (H : Matrix κ κ ℂ) : Set ℂ :=
  {w : ℂ | ∃ θ : ℝ, w = Complex.exp (2 * Complex.I * (θ : ℂ)) ∧ RealizesPhase H θ}

/-- Every fixed flat unitary matrix of order `m` realizes only finitely many double-angles
`e^{2 i θ}` (each is a root of the characteristic polynomial of `Vᵀ V`). -/
theorem finite_realizedDoubleAngles {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H ∈ Matrix.unitaryGroup (Fin m) ℂ) (hflat : IsFlat H) :
    (realizedDoubleAngles H).Finite := by
  let V : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
    Matrix.of fun p α => (H * hermitianBasis m α) p.1 p.2 * star (entryPhase H p.1 p.2)
  have hV_unit : Vᴴ * V = 1 := by
    ext α β
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type,
      V, Matrix.of_apply, star_mul', star_star]
    have hnorm : ∀ k l : Fin m, entryPhase H k l * star (entryPhase H k l) = 1 := by
      intro k l
      rw [complex_mul_star_eq_norm_sq, norm_entryPhase_of_ne_zero (hflat.ne_zero k l)]
      norm_num
    calc ∑ k : Fin m, ∑ l : Fin m,
            star ((H * hermitianBasis m α) k l) * entryPhase H k l *
              ((H * hermitianBasis m β) k l * star (entryPhase H k l))
        = ∑ k : Fin m, ∑ l : Fin m,
            star ((H * hermitianBasis m α) k l) * (H * hermitianBasis m β) k l := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          calc star ((H * hermitianBasis m α) k l) * entryPhase H k l *
                ((H * hermitianBasis m β) k l * star (entryPhase H k l))
              = (entryPhase H k l * star (entryPhase H k l)) *
                  (star ((H * hermitianBasis m α) k l) * (H * hermitianBasis m β) k l) := by ring
            _ = star ((H * hermitianBasis m α) k l) * (H * hermitianBasis m β) k l := by
                rw [hnorm k l, one_mul]
      _ = hsInner (H * hermitianBasis m α) (H * hermitianBasis m β) := (hsInner_eq_sum _ _).symm
      _ = hsInner (hermitianBasis m α) (hermitianBasis m β) := hsInner_mul_left_unitary hH _ _
      _ = if α = β then 1 else 0 := hsInner_hermitianBasis m α β
  let K : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ := Vᵀ * V
  have hsub : realizedDoubleAngles H ⊆ {w : ℂ | K.charpoly.IsRoot w} := by
    rintro w ⟨θ, rfl, D, hDherm, hDne, hDphase⟩
    let v : Fin m × Fin m → ℂ := fun α => ((hsInner (hermitianBasis m α) D).re : ℂ)
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hDne
      rw [hermitianBasis_expand_real hDherm]
      refine Finset.sum_eq_zero fun α _ => ?_
      have hα : v α = 0 := congrFun hv0 α
      simp [v] at hα
      simp [hα]
    let y : Fin m × Fin m → ℂ := V.mulVec v
    have hy_eq : ∀ p : Fin m × Fin m, y p = (H * D) p.1 p.2 * star (entryPhase H p.1 p.2) := by
      intro p
      simp only [y, Matrix.mulVec, dotProduct, V, Matrix.of_apply, v]
      calc ∑ i, (H * hermitianBasis m i) p.1 p.2 * star (entryPhase H p.1 p.2) *
              ((hsInner (hermitianBasis m i) D).re : ℂ)
          = (∑ i, ((hsInner (hermitianBasis m i) D).re : ℂ) * (H * hermitianBasis m i) p.1 p.2) *
              star (entryPhase H p.1 p.2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = (H * D) p.1 p.2 * star (entryPhase H p.1 p.2) := by
            congr 1
            conv_rhs => rw [hermitianBasis_expand_real hDherm]
            rw [Matrix.mul_sum]
            simp only [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    have hy_conj : ∀ p, y p = Complex.exp (2 * Complex.I * (θ : ℂ)) * star (y p) := by
      intro p
      have him : (y p * Complex.exp (-(Complex.I * (θ : ℂ)))).im = 0 := by
        rw [hy_eq p]
        exact hDphase p.1 p.2
      have hstar : star (y p * Complex.exp (-(Complex.I * (θ : ℂ)))) =
          y p * Complex.exp (-(Complex.I * (θ : ℂ))) := by
        rw [Complex.star_def]
        exact Complex.conj_eq_iff_im.mpr him
      have hexp_star : star (Complex.exp (-(Complex.I * (θ : ℂ)))) =
          Complex.exp (Complex.I * (θ : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        simp [mul_comm]
      rw [star_mul', hexp_star] at hstar
      have hmul := congrArg (fun z => z * Complex.exp (Complex.I * (θ : ℂ))) hstar
      have h1 : Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      have h2 : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) =
          Complex.exp (2 * Complex.I * (θ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      calc y p = y p * (Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ))) := by
              rw [h1, mul_one]
        _ = (y p * Complex.exp (-(Complex.I * (θ : ℂ)))) * Complex.exp (Complex.I * (θ : ℂ)) := by
              ring
        _ = (star (y p) * Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) :=
              hmul.symm
        _ = (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) * star (y p) := by
              ring
        _ = Complex.exp (2 * Complex.I * (θ : ℂ)) * star (y p) := by rw [h2]
    have hVhy : Vᴴ.mulVec y = v := by
      rw [show y = V.mulVec v from rfl, Matrix.mulVec_mulVec, hV_unit, Matrix.one_mulVec]
    have hKv : K.mulVec v = Complex.exp (2 * Complex.I * (θ : ℂ)) • v := by
      ext α
      simp only [K, Pi.smul_apply, smul_eq_mul]
      rw [← Matrix.mulVec_mulVec]
      change (Vᵀ.mulVec y) α = _
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      calc ∑ p, V p α * y p
          = ∑ p, V p α * (Complex.exp (2 * Complex.I * (θ : ℂ)) * star (y p)) :=
            Finset.sum_congr rfl fun p _ => by conv_lhs => rw [hy_conj p]
        _ = Complex.exp (2 * Complex.I * (θ : ℂ)) * ∑ p, V p α * star (y p) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
        _ = Complex.exp (2 * Complex.I * (θ : ℂ)) * star (∑ p, star (V p α) * y p) := by
            congr 1
            rw [star_sum]
            refine Finset.sum_congr rfl fun p _ => by rw [star_mul', star_star, mul_comm]
        _ = Complex.exp (2 * Complex.I * (θ : ℂ)) * star ((Vᴴ.mulVec y) α) := rfl
        _ = Complex.exp (2 * Complex.I * (θ : ℂ)) * star (v α) := by rw [hVhy]
        _ = Complex.exp (2 * Complex.I * (θ : ℂ)) * v α := by
            congr 1
            simp [v]
    have hker : (Complex.exp (2 * Complex.I * (θ : ℂ)) • (1 : Matrix _ _ ℂ) - K).mulVec v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hKv, sub_self]
    have hdet : (Complex.exp (2 * Complex.I * (θ : ℂ)) • (1 : Matrix _ _ ℂ) - K).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hker⟩
    change K.charpoly.IsRoot (Complex.exp (2 * Complex.I * (θ : ℂ)))
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    have hsc : Matrix.scalar (Fin m × Fin m) (Complex.exp (2 * Complex.I * (θ : ℂ))) =
        Complex.exp (2 * Complex.I * (θ : ℂ)) • (1 : Matrix _ _ ℂ) := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsc]
    exact hdet
  exact (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic K).ne_zero).subset hsub

theorem MonomialEquiv.symm {κ : Type*} [Fintype κ] [DecidableEq κ] {H₁ H₂ : Matrix κ κ ℂ}
    (h : MonomialEquiv H₁ H₂) : MonomialEquiv H₂ H₁ := by
  rcases h with ⟨σ, τ, α, β, hα, hβ, heq⟩
  refine ⟨σ.symm, τ.symm, fun i => star (α (σ.symm i)), fun j => star (β (τ.symm j)),
    fun i => by simp [hα], fun j => by simp [hβ], ?_⟩
  intro i j
  have h1 := heq (σ.symm i) (τ.symm j)
  simp only [Equiv.apply_symm_apply] at h1
  have ha : star (α (σ.symm i)) * α (σ.symm i) = 1 := by
    rw [complex_star_mul_eq_norm_sq, hα]; norm_num
  have hb : β (τ.symm j) * star (β (τ.symm j)) = 1 := by
    rw [complex_mul_star_eq_norm_sq, hβ]; norm_num
  calc H₁ i j
      = (star (α (σ.symm i)) * α (σ.symm i)) * H₁ i j * (β (τ.symm j) * star (β (τ.symm j))) := by
        rw [ha, hb, one_mul, mul_one]
    _ = star (α (σ.symm i)) * (α (σ.symm i) * H₁ i j * β (τ.symm j)) * star (β (τ.symm j)) := by
        ring
    _ = star (α (σ.symm i)) * H₂ (σ.symm i) (τ.symm j) * star (β (τ.symm j)) := by rw [← h1]

private lemma MonomialEquiv.realizesPhase_mp {κ : Type*} [Fintype κ] [DecidableEq κ]
    {H₁ H₂ : Matrix κ κ ℂ} (h : MonomialEquiv H₁ H₂) {θ : ℝ} (h1 : RealizesPhase H₁ θ) :
    RealizesPhase H₂ θ := by
  rcases h with ⟨σ, τ, α, β, hα, hβ, heq⟩
  rcases h1 with ⟨D₁, hD₁herm, hD₁ne, hD₁phase⟩
  let D₂ : Matrix κ κ ℂ := Matrix.of fun r s => star (β r) * D₁ (τ r) (τ s) * β s
  refine ⟨D₂, ?_, ?_, ?_⟩
  · ext r s
    simp only [Matrix.conjTranspose_apply, D₂, Matrix.of_apply, star_mul', star_star]
    have hDsr : star (D₁ (τ s) (τ r)) = D₁ (τ r) (τ s) := congrFun (congrFun hD₁herm.eq (τ r)) (τ s)
    rw [hDsr]
    ring
  · intro h0
    apply hD₁ne
    ext r s
    have hEntry : D₂ (τ.symm r) (τ.symm s) = 0 := by rw [h0]; rfl
    simp only [D₂, Matrix.of_apply, Equiv.apply_symm_apply] at hEntry
    have hbr : star (β (τ.symm r)) ≠ 0 := by
      intro hb0; have := hβ (τ.symm r); rw [star_eq_zero.mp hb0, norm_zero] at this; norm_num at this
    have hbs : β (τ.symm s) ≠ 0 := by
      intro hb0; have := hβ (τ.symm s); rw [hb0, norm_zero] at this; norm_num at this
    rcases mul_eq_zero.mp hEntry with hleft | hright
    · rcases mul_eq_zero.mp hleft with h1 | h2
      · exact (hbr h1).elim
      · exact h2
    · exact (hbs hright).elim
  · intro i j
    have hHD : (H₂ * D₂) i j = α i * (H₁ * D₁) (σ i) (τ j) * β j := by
      simp only [Matrix.mul_apply, heq, D₂, Matrix.of_apply]
      calc ∑ r : κ, α i * H₁ (σ i) (τ r) * β r * (star (β r) * D₁ (τ r) (τ j) * β j)
          = ∑ r : κ, α i * (H₁ (σ i) (τ r) * D₁ (τ r) (τ j)) * β j := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hbr : β r * star (β r) = 1 := by
              rw [complex_mul_star_eq_norm_sq, hβ r]; norm_num
            calc α i * H₁ (σ i) (τ r) * β r * (star (β r) * D₁ (τ r) (τ j) * β j)
                = α i * H₁ (σ i) (τ r) * (β r * star (β r)) * D₁ (τ r) (τ j) * β j := by ring
              _ = α i * (H₁ (σ i) (τ r) * D₁ (τ r) (τ j)) * β j := by rw [hbr]; ring
        _ = α i * (∑ r : κ, H₁ (σ i) (τ r) * D₁ (τ r) (τ j)) * β j := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = α i * (∑ r : κ, H₁ (σ i) r * D₁ r (τ j)) * β j := by
            congr 2
            exact Equiv.sum_comp τ (fun r => H₁ (σ i) r * D₁ r (τ j))
    have hph : entryPhase H₂ i j = α i * entryPhase H₁ (σ i) (τ j) * β j := by
      have ha_ne : α i ≠ 0 := by intro h0; have := hα i; rw [h0, norm_zero] at this; norm_num at this
      have hb_ne : β j ≠ 0 := by intro h0; have := hβ j; rw [h0, norm_zero] at this; norm_num at this
      by_cases hH1 : H₁ (σ i) (τ j) = 0
      · simp [entryPhase, heq i j, hH1]
      · have hH2 : H₂ i j ≠ 0 := by
          rw [heq i j]
          exact mul_ne_zero (mul_ne_zero ha_ne hH1) hb_ne
        rw [entryPhase_apply_of_ne_zero hH2, entryPhase_apply_of_ne_zero hH1, heq i j,
          norm_mul, norm_mul, hα i, hβ j, one_mul, mul_one]
        ring
    have ha1 : α i * star (α i) = 1 := by
      rw [complex_mul_star_eq_norm_sq, hα i]; norm_num
    have hb1 : β j * star (β j) = 1 := by
      rw [complex_mul_star_eq_norm_sq, hβ j]; norm_num
    have hprod : (H₂ * D₂) i j * star (entryPhase H₂ i j) =
        (H₁ * D₁) (σ i) (τ j) * star (entryPhase H₁ (σ i) (τ j)) := by
      rw [hHD, hph, star_mul', star_mul']
      calc α i * (H₁ * D₁) (σ i) (τ j) * β j * (star (α i) * star (entryPhase H₁ (σ i) (τ j)) * star (β j))
          = (α i * star (α i)) * (β j * star (β j)) *
              ((H₁ * D₁) (σ i) (τ j) * star (entryPhase H₁ (σ i) (τ j))) := by ring
        _ = (H₁ * D₁) (σ i) (τ j) * star (entryPhase H₁ (σ i) (τ j)) := by rw [ha1, hb1]; ring
    rw [hprod]
    exact hD₁phase (σ i) (τ j)

theorem MonomialEquiv.realizesPhase_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {H₁ H₂ : Matrix κ κ ℂ} (h : MonomialEquiv H₁ H₂) (θ : ℝ) :
    RealizesPhase H₁ θ ↔ RealizesPhase H₂ θ :=
  ⟨h.realizesPhase_mp, h.symm.realizesPhase_mp⟩

theorem MonomialEquiv.realizedDoubleAngles_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {H₁ H₂ : Matrix κ κ ℂ} (h : MonomialEquiv H₁ H₂) :
    realizedDoubleAngles H₁ = realizedDoubleAngles H₂ := by
  ext w
  simp only [realizedDoubleAngles, Set.mem_ofPred_eq, h.realizesPhase_iff]

/-- Elementary classification of equilateral triples on the unit circle:
if `‖a‖ = 1`, `‖b‖ = 1`, and `1 + a + b = 0`, then `a = e^{2πi/3}` and `b = e^{-2πi/3}`,
or vice versa. -/
private lemma unit_sum_three_eq_zero {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hsum : 1 + a + b = 0) :
    (a = Complex.exp (2 * Real.pi * Complex.I / 3) ∧
      b = Complex.exp (4 * Real.pi * Complex.I / 3)) ∨
    (a = Complex.exp (4 * Real.pi * Complex.I / 3) ∧
      b = Complex.exp (2 * Real.pi * Complex.I / 3)) := by
  have hb_eq : b = -1 - a := by linear_combination hsum
  have ha_sq : a.re ^ 2 + a.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) ha
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
    nlinarith
  have hb_sq : (-1 - a.re) ^ 2 + (-a.im) ^ 2 = 1 := by
    have := congrArg (· ^ 2) hb
    rw [hb_eq, Complex.sq_norm, Complex.normSq_apply, one_pow] at this
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.sub_im, Complex.neg_im,
      Complex.one_im] at this
    nlinarith
  have hare : a.re = -(1 / 2 : ℝ) := by linarith
  have haim_sq : a.im ^ 2 = 3 / 4 := by nlinarith
  have hω1 : Complex.exp (2 * Real.pi * Complex.I / 3) =
      ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ := by
    have harg : 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, mul_one, sub_zero, add_zero]
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, mul_one, zero_add, add_zero]
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hω2 : Complex.exp (4 * Real.pi * Complex.I / 3) =
      ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
    have harg : 4 * Real.pi * Complex.I / 3 = ((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, mul_one, sub_zero, add_zero]
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
    · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, mul_one, zero_add, add_zero]
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have hsqrt3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have him_cases : a.im = Real.sqrt 3 / 2 ∨ a.im = -(Real.sqrt 3 / 2) := by
    have hdiff : (a.im - Real.sqrt 3 / 2) * (a.im + Real.sqrt 3 / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · left; linarith
    · right; linarith
  rcases him_cases with hpos | hneg
  · left
    refine ⟨Complex.ext (by rw [hare, hω1]) (by rw [hpos, hω1]),
      Complex.ext (by rw [hb_eq, hω2]; simp [hare]; norm_num)
        (by rw [hb_eq, hω2]; simp [hpos])⟩
  · right
    refine ⟨Complex.ext (by rw [hare, hω2]) (by rw [hneg, hω2]),
      Complex.ext (by rw [hb_eq, hω1]; simp [hare]; norm_num)
        (by rw [hb_eq, hω1]; simp [hneg])⟩

/-- Haagerup classification in orders `m ∈ {1, 2, 3}`: every flat unitary matrix of order
`1`, `2`, or `3` is monomial-unitarily equivalent to the cyclic Fourier matrix `fourierMatrix m`. -/
theorem flat_monomialEquiv_fourier_of_le_three {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H ∈ Matrix.unitaryGroup (Fin m) ℂ) (hflat : IsFlat H) :
    MonomialEquiv (fourierMatrix m) H := by
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- m = 1
    refine ⟨Equiv.refl _, Equiv.refl _, fun _ => H 0 0, fun _ => 1, ?_, fun _ => by simp, ?_⟩
    · intro i
      have h := hflat 0 0
      simpa using h
    · intro i j
      fin_cases i; fin_cases j
      simp [fourierMatrix]
  · -- m = 2
    let α : Fin 2 → ℂ := fun i => entryPhase H i 0
    let β : Fin 2 → ℂ := fun j => star (entryPhase H 0 0) * entryPhase H 0 j
    have hα : ∀ i, ‖α i‖ = 1 := fun i => norm_entryPhase_of_ne_zero (hflat.ne_zero i 0)
    have hβ : ∀ j, ‖β j‖ = 1 := fun j => by
      simp [β, norm_entryPhase_of_ne_zero (hflat.ne_zero 0 0),
        norm_entryPhase_of_ne_zero (hflat.ne_zero 0 j)]
    refine ⟨Equiv.refl _, Equiv.refl _, α, β, hα, hβ, ?_⟩
    have hHH : (H * Hᴴ) 0 1 = 0 := by
      have hHH1 : H * Hᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hH
      rw [hHH1]
      simp
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at hHH
    have h00 : α 0 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * β 0 = H 0 0 := by
      have hp00 : entryPhase H 0 0 * star (entryPhase H 0 0) = 1 := by
        rw [complex_mul_star_eq_norm_sq, norm_entryPhase_of_ne_zero (hflat.ne_zero 0 0)]
        norm_num
      have hnorm : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (‖H 0 0‖ : ℂ) := by
        have := hflat 0 0; simpa using congrArg Complex.ofReal this.symm
      calc α 0 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * β 0
          = (‖H 0 0‖ : ℂ) * entryPhase H 0 0 * (entryPhase H 0 0 * star (entryPhase H 0 0)) := by
            rw [hnorm]; simp only [α, β]; ring
        _ = H 0 0 := by rw [hp00, mul_one, norm_mul_entryPhase]
    have h01 : α 0 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * β 1 = H 0 1 := by
      have hp00 : entryPhase H 0 0 * star (entryPhase H 0 0) = 1 := by
        rw [complex_mul_star_eq_norm_sq, norm_entryPhase_of_ne_zero (hflat.ne_zero 0 0)]
        norm_num
      have hnorm : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (‖H 0 1‖ : ℂ) := by
        have := hflat 0 1; simpa using congrArg Complex.ofReal this.symm
      calc α 0 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * β 1
          = (entryPhase H 0 0 * star (entryPhase H 0 0)) * ((‖H 0 1‖ : ℂ) * entryPhase H 0 1) := by
            rw [hnorm]; simp only [α, β]; ring
        _ = H 0 1 := by rw [hp00, one_mul, norm_mul_entryPhase]
    have h10 : α 1 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * β 0 = H 1 0 := by
      have hp00 : star (entryPhase H 0 0) * entryPhase H 0 0 = 1 := by
        rw [complex_star_mul_eq_norm_sq, norm_entryPhase_of_ne_zero (hflat.ne_zero 0 0)]
        norm_num
      have hnorm : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (‖H 1 0‖ : ℂ) := by
        have := hflat 1 0; simpa using congrArg Complex.ofReal this.symm
      calc α 1 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * β 0
          = ((‖H 1 0‖ : ℂ) * entryPhase H 1 0) * (star (entryPhase H 0 0) * entryPhase H 0 0) := by
            rw [hnorm]; simp only [α, β]; ring
        _ = H 1 0 := by rw [hp00, mul_one, norm_mul_entryPhase]
    have h11 : α 1 * (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * β 1 = H 1 1 := by
      have hH01_ne : H 0 1 ≠ 0 := hflat.ne_zero 0 1
      have hstar_eq : star (H 1 1) = -(H 0 0 * star (H 1 0)) / H 0 1 := by
        apply eq_div_of_mul_eq hH01_ne
        linear_combination hHH
      have h11_eq : H 1 1 = -(star (H 0 0) * H 1 0) / star (H 0 1) := by
        have h := congrArg star hstar_eq
        simpa [star_div₀, star_neg, star_mul', mul_comm] using h
      have hn : ∀ i j : Fin 2, H i j = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * entryPhase H i j := by
        intro i j
        have := hflat i j
        rw [← norm_mul_entryPhase H i j]
        congr 1
        simpa using congrArg Complex.ofReal this
      have hinv : (star (entryPhase H 0 1))⁻¹ = entryPhase H 0 1 := by
        apply inv_eq_of_mul_eq_one_right
        rw [complex_star_mul_eq_norm_sq, norm_entryPhase_of_ne_zero (hflat.ne_zero 0 1)]
        norm_num
      have hsqrt_ne : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 := by
        simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      rw [h11_eq, hn 0 0, hn 1 0, hn 0 1]
      simp only [α, β, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def, div_eq_mul_inv, mul_inv, hinv]
      field_simp [hsqrt_ne]
    have hexp_pi : Complex.exp (2 * Real.pi * Complex.I / 2) = -1 := by
      have : (2 : ℂ) * Real.pi * Complex.I / 2 = Real.pi * Complex.I := by ring
      rw [this, Complex.exp_pi_mul_I]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [fourierMatrix, hexp_pi, h00, h01, h10]
    rw [← h11]; ring
  · -- m = 3
    let α : Fin 3 → ℂ := fun i => entryPhase H i 0
    let β : Fin 3 → ℂ := fun j => star (entryPhase H 0 0) * entryPhase H 0 j
    have hα : ∀ i, ‖α i‖ = 1 := fun i => norm_entryPhase_of_ne_zero (hflat.ne_zero i 0)
    have hβ : ∀ j, ‖β j‖ = 1 := fun j => by
      simp [β, norm_entryPhase_of_ne_zero (hflat.ne_zero 0 0),
        norm_entryPhase_of_ne_zero (hflat.ne_zero 0 j)]
    -- Dephased matrix G_{ij} = star(α_i) * H_{ij} * star(β_j)
    let G : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => star (α i) * H i j * star (β j)
    have hα_mul : ∀ i, α i * star (α i) = 1 := fun i => by
      rw [complex_mul_star_eq_norm_sq, hα i]; norm_num
    have hβ_mul : ∀ j, β j * star (β j) = 1 := fun j => by
      rw [complex_mul_star_eq_norm_sq, hβ j]; norm_num
    have hH_from_G : ∀ i j, H i j = α i * G i j * β j := by
      intro i j
      simp only [G, Matrix.of_apply]
      calc H i j = (α i * star (α i)) * H i j * (β j * star (β j)) := by
              rw [hα_mul i, hβ_mul j, one_mul, mul_one]
        _ = α i * (star (α i) * H i j * star (β j)) * β j := by ring
    have hG_norm : ∀ i j, ‖G i j‖ = (Real.sqrt 3)⁻¹ := by
      intro i j
      simp only [G, Matrix.of_apply, norm_mul, norm_star, hα i, hβ j, one_mul, mul_one]
      simpa using hflat i j
    have hG_row0 : ∀ j, G 0 j = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by
      intro j
      simp only [G, Matrix.of_apply, α, β, star_mul', star_star]
      have hH0j : H 0 j = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * entryPhase H 0 j := by
        rw [← norm_mul_entryPhase H 0 j]; congr 1
        simpa using congrArg Complex.ofReal (hflat 0 j)
      have hp00 : star (entryPhase H 0 0) * entryPhase H 0 0 = 1 := by
        rw [complex_star_mul_eq_norm_sq, norm_entryPhase_of_ne_zero (hflat.ne_zero 0 0)]; norm_num
      have hp0j : entryPhase H 0 j * star (entryPhase H 0 j) = 1 := by
        rw [complex_mul_star_eq_norm_sq, norm_entryPhase_of_ne_zero (hflat.ne_zero 0 j)]; norm_num
      rw [hH0j]
      calc star (entryPhase H 0 0) * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * entryPhase H 0 j) *
              (entryPhase H 0 0 * star (entryPhase H 0 j))
          = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * (star (entryPhase H 0 0) * entryPhase H 0 0) *
              (entryPhase H 0 j * star (entryPhase H 0 j)) := by ring
        _ = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by rw [hp00, hp0j]; ring
    have hG_col0 : ∀ i, G i 0 = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by
      intro i
      simp only [G, Matrix.of_apply, α, β, star_mul', star_star]
      have hHi0 : H i 0 = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * entryPhase H i 0 := by
        rw [← norm_mul_entryPhase H i 0]; congr 1
        simpa using congrArg Complex.ofReal (hflat i 0)
      have hpi0 : star (entryPhase H i 0) * entryPhase H i 0 = 1 := by
        rw [complex_star_mul_eq_norm_sq, norm_entryPhase_of_ne_zero (hflat.ne_zero i 0)]; norm_num
      have hp00 : star (entryPhase H 0 0) * entryPhase H 0 0 = 1 := by
        rw [complex_star_mul_eq_norm_sq, norm_entryPhase_of_ne_zero (hflat.ne_zero 0 0)]; norm_num
      rw [hHi0]
      calc star (entryPhase H i 0) * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * entryPhase H i 0) *
              (entryPhase H 0 0 * star (entryPhase H 0 0))
          = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * (star (entryPhase H i 0) * entryPhase H i 0) *
              (star (entryPhase H 0 0) * entryPhase H 0 0) := by ring
        _ = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by rw [hpi0, hp00]; ring
    -- Row and column orthogonality of G
    have hG_row_orth : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ → ∑ j : Fin 3, G i₁ j * star (G i₂ j) = 0 := by
      intro i₁ i₂ hne
      have hH0 : (H * Hᴴ) i₁ i₂ = 0 := by
        have hHH1 : H * Hᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hH
        rw [hHH1, Matrix.one_apply_ne hne]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hH0
      calc ∑ j : Fin 3, G i₁ j * star (G i₂ j)
          = star (α i₁) * α i₂ * ∑ j : Fin 3, H i₁ j * star (H i₂ j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [G, Matrix.of_apply, star_mul', star_star]
            have hbj : star (β j) * β j = 1 := by rw [mul_comm, hβ_mul j]
            calc star (α i₁) * H i₁ j * star (β j) * (α i₂ * star (H i₂ j) * β j)
                = star (α i₁) * α i₂ * (H i₁ j * star (H i₂ j)) * (star (β j) * β j) := by ring
              _ = star (α i₁) * α i₂ * (H i₁ j * star (H i₂ j)) := by rw [hbj, mul_one]
        _ = 0 := by rw [hH0, mul_zero]
    have hG_col_orth : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → ∑ i : Fin 3, star (G i j₁) * G i j₂ = 0 := by
      intro j₁ j₂ hne
      have hH0 : (Hᴴ * H) j₁ j₂ = 0 := by
        have hHH1 : Hᴴ * H = 1 := (Matrix.mem_unitaryGroup_iff').mp hH
        rw [hHH1, Matrix.one_apply_ne hne]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hH0
      calc ∑ i : Fin 3, star (G i j₁) * G i j₂
          = β j₁ * star (β j₂) * ∑ i : Fin 3, star (H i j₁) * H i j₂ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [G, Matrix.of_apply, star_mul', star_star]
            have hai : α i * star (α i) = 1 := hα_mul i
            calc α i * star (H i j₁) * β j₁ * (star (α i) * H i j₂ * star (β j₂))
                = β j₁ * star (β j₂) * (star (H i j₁) * H i j₂) * (α i * star (α i)) := by ring
              _ = β j₁ * star (β j₂) * (star (H i j₁) * H i j₂) := by rw [hai, mul_one]
        _ = 0 := by rw [hH0, mul_zero]
    -- Scale lower-right 2x2 block by √3
    let u₁ : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) * G 1 1
    let u₂ : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) * G 1 2
    let v₁ : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) * G 2 1
    let v₂ : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) * G 2 2
    have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrt3_pos)
    have hnorm_unit : ∀ i j, ‖((Real.sqrt 3 : ℝ) : ℂ) * G i j‖ = 1 := fun i j => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt3_pos.le, hG_norm i j,
        mul_inv_cancel₀ (ne_of_gt hsqrt3_pos)]
    have hu₁ : ‖u₁‖ = 1 := hnorm_unit 1 1
    have hu₂ : ‖u₂‖ = 1 := hnorm_unit 1 2
    have hv₁ : ‖v₁‖ = 1 := hnorm_unit 2 1
    have hv₂ : ‖v₂‖ = 1 := hnorm_unit 2 2
    have hsum_row1 : 1 + u₁ + u₂ = 0 := by
      have h0 := hG_row_orth 1 0 (by decide)
      rw [Fin.sum_univ_three] at h0
      simp only [hG_row0, hG_col0, star_inv₀, Complex.star_def, Complex.conj_ofReal] at h0
      field_simp [hsqrt3_ne] at h0
      change 1 + ((Real.sqrt 3 : ℝ) : ℂ) * G 1 1 + ((Real.sqrt 3 : ℝ) : ℂ) * G 1 2 = 0
      linear_combination h0
    have hsum_row2 : 1 + v₁ + v₂ = 0 := by
      have h0 := hG_row_orth 2 0 (by decide)
      rw [Fin.sum_univ_three] at h0
      simp only [hG_row0, hG_col0, star_inv₀, Complex.star_def, Complex.conj_ofReal] at h0
      field_simp [hsqrt3_ne] at h0
      change 1 + ((Real.sqrt 3 : ℝ) : ℂ) * G 2 1 + ((Real.sqrt 3 : ℝ) : ℂ) * G 2 2 = 0
      linear_combination h0
    have hsum_col1 : 1 + u₁ + v₁ = 0 := by
      have h0 := hG_col_orth 0 1 (by decide)
      rw [Fin.sum_univ_three] at h0
      simp only [hG_row0, hG_col0, star_inv₀, Complex.star_def, Complex.conj_ofReal] at h0
      field_simp [hsqrt3_ne] at h0
      change 1 + ((Real.sqrt 3 : ℝ) : ℂ) * G 1 1 + ((Real.sqrt 3 : ℝ) : ℂ) * G 2 1 = 0
      linear_combination h0
    have hω_cube : Complex.exp (2 * Real.pi * Complex.I * (2 * 2) / 3) =
        Complex.exp (2 * Real.pi * Complex.I / 3) := by
      rw [show (2 : ℂ) * Real.pi * Complex.I * (2 * 2) / 3 =
        2 * Real.pi * Complex.I / 3 + 2 * Real.pi * Complex.I by ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hω_two : Complex.exp (2 * Real.pi * Complex.I * 2 / 3) =
        Complex.exp (4 * Real.pi * Complex.I / 3) := by
      congr 1; ring
    have hG_from_scaled : ∀ (i j : Fin 3) (c : ℂ),
        ((Real.sqrt 3 : ℝ) : ℂ) * G i j = c → G i j = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * c := by
      intro i j c hc
      rw [← hc, ← mul_assoc, inv_mul_cancel₀ hsqrt3_ne, one_mul]
    rcases unit_sum_three_eq_zero hu₁ hu₂ hsum_row1 with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · -- G = fourierMatrix 3
      have hv1 : v₁ = Complex.exp (4 * Real.pi * Complex.I / 3) := by linear_combination hsum_col1 - hsum_row1 + hu2
      have hv2 : v₂ = Complex.exp (2 * Real.pi * Complex.I / 3) := by linear_combination hsum_row2 - hsum_col1 + hu1
      refine ⟨Equiv.refl _, Equiv.refl _, α, β, hα, hβ, ?_⟩
      intro i j
      rw [hH_from_G i j]
      congr 2
      have h11 := hG_from_scaled 1 1 _ hu1
      have h12 := hG_from_scaled 1 2 _ hu2
      have h21 := hG_from_scaled 2 1 _ hv1
      have h22 := hG_from_scaled 2 2 _ hv2
      fin_cases i <;> fin_cases j <;>
        simp [hG_row0, hG_col0, h11, h12, h21, h22, fourierMatrix, hω_two, hω_cube]
    · -- G equals fourierMatrix 3 after swapping rows 1 and 2
      have hv1 : v₁ = Complex.exp (2 * Real.pi * Complex.I / 3) := by linear_combination hsum_col1 - hsum_row1 + hu2
      have hv2 : v₂ = Complex.exp (4 * Real.pi * Complex.I / 3) := by linear_combination hsum_row2 - hsum_col1 + hu1
      refine ⟨Equiv.swap (1 : Fin 3) 2, Equiv.refl _, α, β, hα, hβ, ?_⟩
      intro i j
      rw [hH_from_G i j]
      congr 2
      have h11 := hG_from_scaled 1 1 _ hu1
      have h12 := hG_from_scaled 1 2 _ hu2
      have h21 := hG_from_scaled 2 1 _ hv1
      have h22 := hG_from_scaled 2 2 _ hv2
      have hsw0 : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have hsw1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := Equiv.swap_apply_left _ _
      have hsw2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := Equiv.swap_apply_right _ _
      fin_cases i <;> fin_cases j <;>
        simp [hG_row0, hG_col0, h11, h12, h21, h22, hsw0, hsw1, hsw2, fourierMatrix, hω_two, hω_cube]

/-- Every flat unitary matrix of order `1`, `2`, or `3` has its realized double-angles contained in
the finite union of the realized double-angles of `F_1`, `F_2`, and `F_3`. -/
theorem realizedDoubleAngles_union_le_three_finite :
    (⋃ (m : Fin 3),
      ⋃ (H : {H : Matrix (Fin (m.1 + 1)) (Fin (m.1 + 1)) ℂ //
          H ∈ Matrix.unitaryGroup (Fin (m.1 + 1)) ℂ ∧ IsFlat H}),
        realizedDoubleAngles H.1).Finite := by
  have hF_unit : ∀ (m : Fin 3),
      fourierMatrix (m.1 + 1) ∈ Matrix.unitaryGroup (Fin (m.1 + 1)) ℂ := by
    intro m
    fin_cases m
    · rw [Matrix.mem_unitaryGroup_iff]
      change fourierMatrix 1 * (fourierMatrix 1)ᴴ = 1
      ext i j; fin_cases i; fin_cases j
      simp [fourierMatrix, Matrix.mul_apply]
    · rw [Matrix.mem_unitaryGroup_iff]
      change fourierMatrix 2 * (fourierMatrix 2)ᴴ = 1
      have hexp_pi : Complex.exp (2 * Real.pi * Complex.I / 2) = -1 := by
        have : (2 : ℂ) * Real.pi * Complex.I / 2 = Real.pi * Complex.I := by ring
        rw [this, Complex.exp_pi_mul_I]
      have hsq2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
        rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
        fourierMatrix, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;>
        simp [hexp_pi, star_inv₀, Complex.conj_ofReal]
      all_goals linear_combination 2 * hsq2
    · rw [Matrix.mem_unitaryGroup_iff]
      change fourierMatrix 3 * (fourierMatrix 3)ᴴ = 1
      have hω2 : Complex.exp (2 * Real.pi * Complex.I * 2 / 3) =
          Complex.exp (4 * Real.pi * Complex.I / 3) := by congr 1; ring
      have hω4 : Complex.exp (2 * Real.pi * Complex.I * 4 / 3) =
          Complex.exp (2 * Real.pi * Complex.I / 3) := by
        rw [show (2 : ℂ) * Real.pi * Complex.I * 4 / 3 =
          2 * Real.pi * Complex.I / 3 + 2 * Real.pi * Complex.I by ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hstar1 : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I / 3)) =
          Complex.exp (4 * Real.pi * Complex.I / 3) := by
        rw [← Complex.exp_conj]
        have harg : starRingEnd ℂ (2 * Real.pi * Complex.I / 3) =
            4 * Real.pi * Complex.I / 3 - 2 * Real.pi * Complex.I := by
          simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          ring
        rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      have hstar2 : starRingEnd ℂ (Complex.exp (4 * Real.pi * Complex.I / 3)) =
          Complex.exp (2 * Real.pi * Complex.I / 3) := by
        have h := congrArg (starRingEnd ℂ) hstar1
        simpa using h.symm
      have hprod12 : Complex.exp (2 * Real.pi * Complex.I / 3) *
          Complex.exp (4 * Real.pi * Complex.I / 3) = 1 := by
        rw [← Complex.exp_add, show (2 : ℂ) * Real.pi * Complex.I / 3 +
          4 * Real.pi * Complex.I / 3 = 2 * Real.pi * Complex.I by ring, Complex.exp_two_pi_mul_I]
      have hsum3 : 1 + Complex.exp (2 * Real.pi * Complex.I / 3) +
          Complex.exp (4 * Real.pi * Complex.I / 3) = 0 := by
        have hcube : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1 := by
          rw [← Complex.exp_nat_mul]
          convert Complex.exp_two_pi_mul_I using 2; push_cast; ring
        have hsq : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 =
            Complex.exp (4 * Real.pi * Complex.I / 3) := by
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        have hne : Complex.exp (2 * Real.pi * Complex.I / 3) - 1 ≠ 0 := by
          intro h0
          have heq : Complex.exp (2 * Real.pi * Complex.I / 3) = 1 := sub_eq_zero.mp h0
          have hre := congrArg Complex.re heq
          have harg : (2 : ℂ) * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.exp_mul_I] at hre
          simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, mul_one, sub_zero, add_zero, Complex.one_re] at hre
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
            Real.cos_pi_div_three] at hre
          norm_num at hre
        apply mul_right_cancel₀ hne
        rw [zero_mul, ← hsq]
        linear_combination hcube
      have hsq3 : (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 2 = (3 : ℂ)⁻¹ := by
        rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      have hsq_ω1 : Complex.exp (2 * Real.pi * Complex.I / 3) *
          Complex.exp (2 * Real.pi * Complex.I / 3) =
          Complex.exp (4 * Real.pi * Complex.I / 3) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hsq_ω2 : Complex.exp (4 * Real.pi * Complex.I / 3) *
          Complex.exp (4 * Real.pi * Complex.I / 3) =
          Complex.exp (2 * Real.pi * Complex.I / 3) := by
        rw [← Complex.exp_add, show (4 : ℂ) * Real.pi * Complex.I / 3 +
          4 * Real.pi * Complex.I / 3 = 2 * Real.pi * Complex.I / 3 + 2 * Real.pi * Complex.I by ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_three,
        fourierMatrix, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;>
        simp [hω2, hω4, hstar1, hstar2, star_inv₀, Complex.conj_ofReal]
      all_goals
        first
        | linear_combination 3 * hsq3
        | linear_combination (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 2 * hsum3
        | linear_combination (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 2 * (hsum3 + hsq_ω1 + hsq_ω2)
        | linear_combination 3 * hsq3 + 2 * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 2 * hprod12
  have hF_flat : ∀ (m : Fin 3), IsFlat (fourierMatrix (m.1 + 1)) := by
    intro m a b
    simp only [fourierMatrix, Matrix.of_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Fintype.card_fin]
    have hnorm1 : ‖Complex.exp (2 * Real.pi * Complex.I * ((a.1 * b.1 : ℕ) : ℂ) /
        ((m.1 + 1 : ℕ) : ℂ))‖ = 1 := by
      have : (2 : ℂ) * Real.pi * Complex.I * ((a.1 * b.1 : ℕ) : ℂ) / ((m.1 + 1 : ℕ) : ℂ) =
          ((2 * Real.pi * (a.1 * b.1 : ℕ) / (m.1 + 1 : ℕ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hnorm1, mul_one]
  refine Set.finite_iUnion fun m => ?_
  have hsub :
      (⋃ (H : {H : Matrix (Fin (m.1 + 1)) (Fin (m.1 + 1)) ℂ //
          H ∈ Matrix.unitaryGroup (Fin (m.1 + 1)) ℂ ∧ IsFlat H}),
        realizedDoubleAngles H.1) ⊆ realizedDoubleAngles (fourierMatrix (m.1 + 1)) := by
    intro w hw
    rcases Set.mem_iUnion.mp hw with ⟨⟨H, hHu, hHf⟩, hwH⟩
    have heq := flat_monomialEquiv_fourier_of_le_three (Nat.succ_pos m.1) (by omega) hHu hHf
    rwa [heq.realizedDoubleAngles_eq]
  exact (finite_realizedDoubleAngles (hF_unit m) (hF_flat m)).subset hsub

/-- Order four realizes the entire unit circle of double-angles via `{hadamard4 z | ‖z‖ = 1}`. -/
theorem hadamard4_realizedDoubleAngles_eq_unitCircle :
    (⋃ (z : {z : ℂ // ‖z‖ = 1}), realizedDoubleAngles (hadamard4 z.1)) = {w : ℂ | ‖w‖ = 1} := by
  ext w
  constructor
  · intro hw
    rcases Set.mem_iUnion.mp hw with ⟨_, θ, rfl, _⟩
    have : (2 : ℂ) * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Set.mem_ofPred_eq, this]
    exact Complex.norm_exp_ofReal_mul_I (2 * θ)
  · intro hw
    rw [Set.mem_ofPred_eq] at hw
    let θ : ℝ := Complex.arg w / 2
    have hw_eq : w = Complex.exp (2 * Complex.I * (θ : ℂ)) := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      rw [hw, Complex.ofReal_one, one_mul] at h
      rw [← h]
      congr 1
      simp only [θ, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    let z : ℂ := Complex.exp (-(2 * Complex.I * (θ : ℂ)))
    have hz : ‖z‖ = 1 := by
      have : -(2 * Complex.I * (θ : ℂ)) = ((-2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      simp only [z, this]
      exact Complex.norm_exp_ofReal_mul_I (-2 * θ)
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, ⟨θ, hw_eq, hadamard4_realizesPhase θ⟩⟩

/-- Order-four minimality: the union of double-angles realized by all flat unitaries of orders
`1, 2, 3` is finite, whereas the order-four family `hadamard4` realizes infinitely many (all)
unit-circle double-angles. -/
theorem order_four_minimal_for_arbitrary_phase_selection :
    (⋃ (m : Fin 3),
      ⋃ (H : {H : Matrix (Fin (m.1 + 1)) (Fin (m.1 + 1)) ℂ //
          H ∈ Matrix.unitaryGroup (Fin (m.1 + 1)) ℂ ∧ IsFlat H}),
        realizedDoubleAngles H.1).Finite ∧
    (∀ θ : ℝ, ∃ z : ℂ, ‖z‖ = 1 ∧ RealizesPhase (hadamard4 z) θ) := by
  refine ⟨realizedDoubleAngles_union_le_three_finite, fun θ => ?_⟩
  refine ⟨Complex.exp (-(2 * Complex.I * (θ : ℂ))), ?_, hadamard4_realizesPhase θ⟩
  have : -(2 * Complex.I * (θ : ℂ)) = ((-2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this]
  exact Complex.norm_exp_ofReal_mul_I (-2 * θ)

end Minimality

end TruthMines.AlmostHadamardAmplification
