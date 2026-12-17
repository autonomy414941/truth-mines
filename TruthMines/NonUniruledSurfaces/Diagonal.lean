import TruthMines.NonUniruledSurfaces.CanonicalBalance
import TruthMines.CubicSurfaces.Content

/-! # Diagonal degree-`d` surfaces (`d ≥ 4`) and equal sums of two fourth powers -/

open CubicSurfaces Real Finset MvPolynomial
open scoped Classical
noncomputable section
namespace TruthMines.NonUniruledSurfaces

/-- Diagonal homogeneous form `a₀ X₀^d + a₁ X₁^d + a₂ X₂^d + a₃ X₃^d` in four variables over `ℤ`. -/
def diagonalForm (a : Fin 4 → ℤ) (d : ℕ) : Form :=
  ∑ i : Fin 4, C (a i) * X i ^ d

theorem diagonalForm_homogeneous (a : Fin 4 → ℤ) (d : ℕ) :
    (diagonalForm a d).IsHomogeneous d := by
  have hh (i : Fin 4) : (C (a i) * X i ^ d : Form).IsHomogeneous d := by
    have hx : (X i ^ d : Form).IsHomogeneous d := by simpa using (isHomogeneous_X ℤ i).pow d
    simpa using (isHomogeneous_C (Fin 4) (a i)).mul hx
  unfold diagonalForm
  rw [Fin.sum_univ_four]
  exact (((hh 0).add (hh 1)).add (hh 2)).add (hh 3)

private lemma pderiv_X_pow (j i : Fin 4) :
    ∀ n : ℕ, pderiv j (X i ^ n : Form) = if i = j then C (n : ℤ) * X i ^ (n - 1) else 0
  | 0 => by split <;> simp
  | n + 1 => by
      rw [pow_succ, pderiv_mul, pderiv_X_pow j i n, pderiv_X]
      by_cases h : i = j
      · subst h
        cases n with
        | zero => simp
        | succ m =>
            simp only [ite_true, Pi.single_eq_same, Nat.add_sub_cancel, pow_succ,
              Nat.cast_add, Nat.cast_one, map_add, map_one]
            ring
      · simp [h]

lemma diagonalForm_pderiv (a : Fin 4 → ℤ) (d : ℕ) (j : Fin 4) :
    pderiv j (diagonalForm a d) = C (a j * (d : ℤ)) * X j ^ (d - 1) := by
  unfold diagonalForm
  rw [map_sum, sum_eq_single j]
  · rw [pderiv_C_mul, pderiv_X_pow]
    simp [← mul_assoc]
  · intro i _ hij
    rw [pderiv_C_mul, pderiv_X_pow]
    simp [hij]
  · simp

theorem diagonalForm_smooth {a : Fin 4 → ℤ} {d : ℕ} (hd : 1 ≤ d) (ha : ∀ i, a i ≠ 0) :
    Smooth (diagonalForm a d) := by
  intro u hu
  ext j
  have hj := hu j
  rw [diagonalForm_pderiv, value, map_mul, map_C, map_pow, map_X,
    eval_mul, eval_C, eval_pow, eval_X] at hj
  have hcoef : ((a j * (d : ℤ) : ℤ) : AlgebraicClosure ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (ha j) (by omega : (d : ℤ) ≠ 0)
  by_contra hne
  exact pow_ne_zero _ hne ((mul_eq_zero.mp hj).resolve_left hcoef)

private lemma deriv_linear_pow (u v : ℚ) :
    ∀ n : ℕ, Polynomial.derivative ((Polynomial.C u + Polynomial.X * Polynomial.C v) ^ n) =
      Polynomial.C ((n : ℚ) * v) * (Polynomial.C u + Polynomial.X * Polynomial.C v) ^ (n - 1)
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, Polynomial.derivative_mul, deriv_linear_pow u v n]
      have hd : Polynomial.derivative (Polynomial.C u + Polynomial.X * Polynomial.C v) =
          Polynomial.C v := by simp
      rw [hd]
      cases n with
      | zero => simp
      | succ m =>
          simp only [Nat.add_sub_cancel, pow_succ]
          have hC : Polynomial.C (((m + 1 + 1 : ℕ) : ℚ) * v) =
              Polynomial.C (((m + 1 : ℕ) : ℚ) * v) + Polynomial.C v := by
            push_cast
            rw [add_mul, one_mul, Polynomial.C_add]
          rw [hC]
          ring

private def lineSum (u v : Vec ℚ) (n : ℕ) (w : Vec ℚ) : Polynomial ℚ :=
  ∑ i : Fin 4, Polynomial.C (w i) * (Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)) ^ n

private lemma lineSum_eval_zero (u v : Vec ℚ) (n : ℕ) (w : Vec ℚ) :
    (lineSum u v n w).eval 0 = ∑ i : Fin 4, w i * u i ^ n := by
  simp [lineSum, Polynomial.eval_finsetSum]

private lemma lineSum_step {u v : Vec ℚ} {n : ℕ} {w : Vec ℚ}
    (h : lineSum u v (n + 1) w = 0) :
    lineSum u v n (fun i => w i * v i) = 0 := by
  have hd := congrArg Polynomial.derivative h
  simp only [lineSum, Polynomial.derivative_zero, map_sum, Polynomial.derivative_mul,
    Polynomial.derivative_C, zero_mul, zero_add, deriv_linear_pow, Nat.add_sub_cancel] at hd
  have hpull : (∑ i : Fin 4, Polynomial.C (w i) *
      (Polynomial.C (((n + 1 : ℕ) : ℚ) * v i) *
        (Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)) ^ n)) =
      Polynomial.C ((n + 1 : ℕ) : ℚ) *
        ∑ i : Fin 4, Polynomial.C (w i * v i) *
          (Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)) ^ n := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Polynomial.C_mul]
    ring
  rw [hpull] at hd
  have hne : Polynomial.C (((n + 1 : ℕ) : ℚ)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (by positivity)
  exact (mul_eq_zero.mp hd).resolve_left hne

private lemma three_weights {B₁ B₂ B₃ : ℚ} (β₁ β₂ β₃ : ℚ)
    (hB₁ : B₁ ≠ 0) (hB₂ : B₂ ≠ 0) (hB₃ : B₃ ≠ 0)
    (h₀ : B₁ + B₂ + B₃ = 0)
    (h₁ : B₁ * β₁ + B₂ * β₂ + B₃ * β₃ = 0)
    (h₂ : B₁ * β₁ ^ 2 + B₂ * β₂ ^ 2 + B₃ * β₃ ^ 2 = 0) :
    β₁ = β₂ ∧ β₁ = β₃ := by
  have hprod : B₁ * (β₁ - β₂) * (β₁ - β₃) = 0 := by
    linear_combination h₂ - (β₂ + β₃) * h₁ + β₂ * β₃ * h₀
  rcases mul_eq_zero.mp hprod with h12 | h13
  · have hβ₁₂ : β₁ = β₂ := sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left hB₁)
    refine ⟨hβ₁₂, ?_⟩
    rw [← hβ₁₂] at h₁
    have hlin : B₃ * (β₁ - β₃) = 0 := by linear_combination β₁ * h₀ - h₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hB₃)
  · have hβ₁₃ : β₁ = β₃ := sub_eq_zero.mp h13
    refine ⟨?_, hβ₁₃⟩
    rw [← hβ₁₃] at h₁
    have hlin : B₂ * (β₁ - β₂) = 0 := by linear_combination β₁ * h₀ - h₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hB₂)

private lemma four_weights {A₀ A₁ A₂ A₃ α₀ α₁ α₂ α₃ : ℚ}
    (hA₀ : A₀ ≠ 0) (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) (hA₃ : A₃ ≠ 0)
    (h01 : A₀ + A₁ ≠ 0) (h02 : A₀ + A₂ ≠ 0) (h03 : A₀ + A₃ ≠ 0)
    (h₀ : A₀ + A₁ + A₂ + A₃ = 0)
    (h₁ : A₀ * α₀ + A₁ * α₁ + A₂ * α₂ + A₃ * α₃ = 0)
    (h₂ : A₀ * α₀ ^ 2 + A₁ * α₁ ^ 2 + A₂ * α₂ ^ 2 + A₃ * α₃ ^ 2 = 0)
    (h₃ : A₀ * α₀ ^ 3 + A₁ * α₁ ^ 3 + A₂ * α₂ ^ 3 + A₃ * α₃ ^ 3 = 0) :
    α₀ = α₁ ∧ α₀ = α₂ ∧ α₀ = α₃ := by
  have hprod : A₀ * (α₀ - α₁) * (α₀ - α₂) * (α₀ - α₃) = 0 := by
    linear_combination h₃ - (α₁ + α₂ + α₃) * h₂ +
      (α₁ * α₂ + α₁ * α₃ + α₂ * α₃) * h₁ - α₁ * α₂ * α₃ * h₀
  have hfactors : α₀ = α₁ ∨ α₀ = α₂ ∨ α₀ = α₃ := by
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hA₀))
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  rcases hfactors with rfl | rfl | rfl
  · obtain ⟨h2, h3⟩ := three_weights α₀ α₂ α₃ h01 hA₂ hA₃
      (by linear_combination h₀) (by linear_combination h₁) (by linear_combination h₂)
    exact ⟨rfl, h2, h3⟩
  · obtain ⟨h1, h3⟩ := three_weights α₀ α₁ α₃ h02 hA₁ hA₃
      (by linear_combination h₀) (by linear_combination h₁) (by linear_combination h₂)
    exact ⟨h1, rfl, h3⟩
  · obtain ⟨h1, h2⟩ := three_weights α₀ α₁ α₂ h03 hA₁ hA₂
      (by linear_combination h₀) (by linear_combination h₁) (by linear_combination h₂)
    exact ⟨h1, h2, rfl⟩

/-- Every solution `x` to `a₀ x₀^d + a₁ x₁^d + a₂ x₂^d + a₃ x₃^d = 0` (`d ≥ 3`, `a_i ≠ 0`)
satisfying Salberger's non-degeneracy condition `a₀ x₀^d + a_j x_j^d ≠ 0` (`j = 1, 2, 3`)
lies off all rational lines on the diagonal surface `diagonalForm a d = 0`. -/
theorem diagonalForm_offLines {a : Fin 4 → ℤ} {d : ℕ} (hd : 3 ≤ d) (ha : ∀ i, a i ≠ 0)
    {x : Point} (hpair : ∀ j : Fin 4, j ≠ 0 → a 0 * x 0 ^ d + a j * x j ^ d ≠ 0) :
    OffLines (diagonalForm a d) x := by
  intro v hv
  let u : Vec ℚ := fun i => (x i : ℚ)
  have hpoly : lineSum u v d (fun i => (a i : ℚ)) = 0 := by
    have hrl : restrictLine u v (diagonalForm a d) = lineSum u v d (fun i => (a i : ℚ)) := by
      unfold diagonalForm lineSum
      simp [map_sum, map_mul, map_pow, restrictLine]
    rw [← hrl]
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero, line_value]
    exact hv t
  let m := d - 3
  have hm : d = m + 3 := by omega
  have hP₀ : lineSum u v (m + 3) (fun i => (a i : ℚ)) = 0 := hm ▸ hpoly
  have hP₁ := lineSum_step hP₀
  have hP₂ := lineSum_step hP₁
  have hP₃ := lineSum_step hP₂
  have e₀ : ∑ i : Fin 4, (a i : ℚ) * u i ^ (m + 3) = 0 := by
    simpa only [lineSum_eval_zero, Polynomial.eval_zero] using congrArg (Polynomial.eval 0) hP₀
  have e₁ : ∑ i : Fin 4, (a i : ℚ) * v i * u i ^ (m + 2) = 0 := by
    simpa only [lineSum_eval_zero, Polynomial.eval_zero] using congrArg (Polynomial.eval 0) hP₁
  have e₂ : ∑ i : Fin 4, (a i : ℚ) * v i * v i * u i ^ (m + 1) = 0 := by
    simpa only [lineSum_eval_zero, Polynomial.eval_zero] using congrArg (Polynomial.eval 0) hP₂
  have e₃ : ∑ i : Fin 4, (a i : ℚ) * v i * v i * v i * u i ^ m = 0 := by
    simpa only [lineSum_eval_zero, Polynomial.eval_zero] using congrArg (Polynomial.eval 0) hP₃
  let A : Fin 4 → ℚ := fun i => (a i : ℚ) * u i ^ d
  let α : Fin 4 → ℚ := fun i => v i / u i
  have hA_eq (i : Fin 4) : A i = (a i : ℚ) * u i ^ (m + 3) := by simp [A, hm]
  have hA1_eq (i : Fin 4) : A i * α i = (a i : ℚ) * v i * u i ^ (m + 2) := by
    by_cases hui : u i = 0
    · simp [A, α, hm, hui, zero_pow (by omega : m + 3 ≠ 0), zero_pow (by omega : m + 2 ≠ 0)]
    · simp only [A, α, hm]; field_simp; ring
  have hA2_eq (i : Fin 4) : A i * α i ^ 2 = (a i : ℚ) * v i * v i * u i ^ (m + 1) := by
    by_cases hui : u i = 0
    · simp [A, α, hm, hui, zero_pow (by omega : m + 3 ≠ 0), zero_pow (by omega : m + 1 ≠ 0)]
    · simp only [A, α, hm]; field_simp; ring
  have s₀ : A 0 + A 1 + A 2 + A 3 = 0 := by
    simpa only [Fin.sum_univ_four, ← hA_eq] using e₀
  have s₁ : A 0 * α 0 + A 1 * α 1 + A 2 * α 2 + A 3 * α 3 = 0 := by
    simpa only [Fin.sum_univ_four, ← hA1_eq] using e₁
  have s₂ : A 0 * α 0 ^ 2 + A 1 * α 1 ^ 2 + A 2 * α 2 ^ 2 + A 3 * α 3 ^ 2 = 0 := by
    simpa only [Fin.sum_univ_four, ← hA2_eq] using e₂
  have h01 : A 0 + A 1 ≠ 0 := by
    dsimp only [A, u]
    exact_mod_cast hpair 1 (by decide)
  have h02 : A 0 + A 2 ≠ 0 := by
    dsimp only [A, u]
    exact_mod_cast hpair 2 (by decide)
  have h03 : A 0 + A 3 ≠ 0 := by
    dsimp only [A, u]
    exact_mod_cast hpair 3 (by decide)
  have hpairA (i k : Fin 4) (hik : i ≠ k) : A i + A k ≠ 0 := by
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hik ⊢ <;>
      try exact (hik rfl).elim
    · exact h01
    · exact h02
    · exact h03
    · rwa [add_comm]
    · intro he; exact h03 (by linear_combination s₀ - he)
    · intro he; exact h02 (by linear_combination s₀ - he)
    · rwa [add_comm]
    · intro he; exact h03 (by linear_combination s₀ - he)
    · intro he; exact h01 (by linear_combination s₀ - he)
    · rwa [add_comm]
    · intro he; exact h02 (by linear_combination s₀ - he)
    · intro he; exact h01 (by linear_combination s₀ - he)
  have haQ (i : Fin 4) : (a i : ℚ) ≠ 0 := by exact_mod_cast ha i
  have hA_iff (i : Fin 4) : A i = 0 ↔ u i = 0 := by
    simp [A, haQ i, hm, pow_eq_zero_iff (by omega : m + 3 ≠ 0)]
  by_cases hall : ∀ i : Fin 4, u i ≠ 0
  · have hA_ne (i : Fin 4) : A i ≠ 0 := fun h0 => hall i ((hA_iff i).mp h0)
    have hA3_eq (i : Fin 4) : A i * α i ^ 3 = (a i : ℚ) * v i * v i * v i * u i ^ m := by
      have := hall i
      simp only [A, α, hm]; field_simp; ring
    have s₃ : A 0 * α 0 ^ 3 + A 1 * α 1 ^ 3 + A 2 * α 2 ^ 3 + A 3 * α 3 ^ 3 = 0 := by
      simpa only [Fin.sum_univ_four, ← hA3_eq] using e₃
    obtain ⟨h1, h2, h3⟩ := four_weights (hA_ne 0) (hA_ne 1) (hA_ne 2) (hA_ne 3)
      h01 h02 h03 s₀ s₁ s₂ s₃
    refine ⟨α 0, fun j => ?_⟩
    have hαj : α 0 = α j := by fin_cases j <;> first | rfl | exact h1 | exact h2 | exact h3
    rw [hαj]
    exact (div_mul_cancel₀ _ (hall j)).symm
  · push Not at hall
    obtain ⟨r, hr⟩ := hall
    have hAr : A r = 0 := (hA_iff r).mpr hr
    have hne_other (j : Fin 4) (hjr : j ≠ r) : A j ≠ 0 := by
      intro hAj
      exact hpairA j r hjr (by rw [hAj, hAr, add_zero])
    have hu_other (j : Fin 4) (hjr : j ≠ r) : u j ≠ 0 :=
      fun huj => hne_other j hjr ((hA_iff j).mpr huj)
    have hv1 : ∑ j : Fin 4, (a j : ℚ) * (u j + v j) ^ d = 0 := by
      have h1 := hv 1
      simpa only [value, diagonalForm, map_sum, map_mul, map_C, map_pow, map_X,
        eval_mul, eval_C, eval_pow, eval_X, Int.coe_castRingHom, one_mul] using h1
    have hscale (c z : ℚ) : (z + c * z) ^ d = (1 + c) ^ d * z ^ d := by
      rw [← mul_pow]
      congr 1
      ring
    fin_cases r <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hr hAr hne_other hu_other
    · obtain ⟨h12, h13⟩ := three_weights (α 1) (α 2) (α 3)
        (hne_other 1 (by decide)) (hne_other 2 (by decide)) (hne_other 3 (by decide))
        (by linear_combination s₀ - hAr)
        (by linear_combination s₁ - α 0 * hAr)
        (by linear_combination s₂ - α 0 ^ 2 * hAr)
      have hv1' : v 1 = α 1 * u 1 := (div_mul_cancel₀ _ (hu_other 1 (by decide))).symm
      have hv2' : v 2 = α 1 * u 2 := by
        rw [h12]; exact (div_mul_cancel₀ _ (hu_other 2 (by decide))).symm
      have hv3' : v 3 = α 1 * u 3 := by
        rw [h13]; exact (div_mul_cancel₀ _ (hu_other 3 (by decide))).symm
      have hvr : v 0 = 0 := by
        rw [Fin.sum_univ_four, hr, zero_add, hv1', hv2', hv3'] at hv1
        have hfactor : (a 0 : ℚ) * v 0 ^ d + (1 + α 1) ^ d * (A 1 + A 2 + A 3) = 0 := by
          simp only [hscale, A] at hv1 ⊢
          linear_combination hv1
        rw [show A 1 + A 2 + A 3 = 0 by linear_combination s₀ - hAr,
          mul_zero, add_zero] at hfactor
        by_contra hne0
        exact pow_ne_zero _ hne0 ((mul_eq_zero.mp hfactor).resolve_left (haQ 0))
      refine ⟨α 1, fun j => ?_⟩
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · simp [show (x 0 : ℚ) = 0 from hr, hvr]
      · exact hv1'
      · exact hv2'
      · exact hv3'
    · obtain ⟨h02, h03⟩ := three_weights (α 0) (α 2) (α 3)
        (hne_other 0 (by decide)) (hne_other 2 (by decide)) (hne_other 3 (by decide))
        (by linear_combination s₀ - hAr)
        (by linear_combination s₁ - α 1 * hAr)
        (by linear_combination s₂ - α 1 ^ 2 * hAr)
      have hv0' : v 0 = α 0 * u 0 := (div_mul_cancel₀ _ (hu_other 0 (by decide))).symm
      have hv2' : v 2 = α 0 * u 2 := by
        rw [h02]; exact (div_mul_cancel₀ _ (hu_other 2 (by decide))).symm
      have hv3' : v 3 = α 0 * u 3 := by
        rw [h03]; exact (div_mul_cancel₀ _ (hu_other 3 (by decide))).symm
      have hvr : v 1 = 0 := by
        rw [Fin.sum_univ_four, hr, zero_add, hv0', hv2', hv3'] at hv1
        have hfactor : (a 1 : ℚ) * v 1 ^ d + (1 + α 0) ^ d * (A 0 + A 2 + A 3) = 0 := by
          simp only [hscale, A] at hv1 ⊢
          linear_combination hv1
        rw [show A 0 + A 2 + A 3 = 0 by linear_combination s₀ - hAr,
          mul_zero, add_zero] at hfactor
        by_contra hne0
        exact pow_ne_zero _ hne0 ((mul_eq_zero.mp hfactor).resolve_left (haQ 1))
      refine ⟨α 0, fun j => ?_⟩
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact hv0'
      · simp [show (x 1 : ℚ) = 0 from hr, hvr]
      · exact hv2'
      · exact hv3'
    · obtain ⟨h01', h03⟩ := three_weights (α 0) (α 1) (α 3)
        (hne_other 0 (by decide)) (hne_other 1 (by decide)) (hne_other 3 (by decide))
        (by linear_combination s₀ - hAr)
        (by linear_combination s₁ - α 2 * hAr)
        (by linear_combination s₂ - α 2 ^ 2 * hAr)
      have hv0' : v 0 = α 0 * u 0 := (div_mul_cancel₀ _ (hu_other 0 (by decide))).symm
      have hv1' : v 1 = α 0 * u 1 := by
        rw [h01']; exact (div_mul_cancel₀ _ (hu_other 1 (by decide))).symm
      have hv3' : v 3 = α 0 * u 3 := by
        rw [h03]; exact (div_mul_cancel₀ _ (hu_other 3 (by decide))).symm
      have hvr : v 2 = 0 := by
        rw [Fin.sum_univ_four, hr, zero_add, hv0', hv1', hv3'] at hv1
        have hfactor : (a 2 : ℚ) * v 2 ^ d + (1 + α 0) ^ d * (A 0 + A 1 + A 3) = 0 := by
          simp only [hscale, A] at hv1 ⊢
          linear_combination hv1
        rw [show A 0 + A 1 + A 3 = 0 by linear_combination s₀ - hAr,
          mul_zero, add_zero] at hfactor
        by_contra hne0
        exact pow_ne_zero _ hne0 ((mul_eq_zero.mp hfactor).resolve_left (haQ 2))
      refine ⟨α 0, fun j => ?_⟩
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact hv0'
      · exact hv1'
      · simp [show (x 2 : ℚ) = 0 from hr, hvr]
      · exact hv3'
    · obtain ⟨h01', h02⟩ := three_weights (α 0) (α 1) (α 2)
        (hne_other 0 (by decide)) (hne_other 1 (by decide)) (hne_other 2 (by decide))
        (by linear_combination s₀ - hAr)
        (by linear_combination s₁ - α 3 * hAr)
        (by linear_combination s₂ - α 3 ^ 2 * hAr)
      have hv0' : v 0 = α 0 * u 0 := (div_mul_cancel₀ _ (hu_other 0 (by decide))).symm
      have hv1' : v 1 = α 0 * u 1 := by
        rw [h01']; exact (div_mul_cancel₀ _ (hu_other 1 (by decide))).symm
      have hv2' : v 2 = α 0 * u 2 := by
        rw [h02]; exact (div_mul_cancel₀ _ (hu_other 2 (by decide))).symm
      have hvr : v 3 = 0 := by
        rw [Fin.sum_univ_four, hr, zero_add, hv0', hv1', hv2'] at hv1
        have hfactor : (a 3 : ℚ) * v 3 ^ d + (1 + α 0) ^ d * (A 0 + A 1 + A 2) = 0 := by
          simp only [hscale, A] at hv1 ⊢
          linear_combination hv1
        rw [show A 0 + A 1 + A 2 = 0 by linear_combination s₀ - hAr,
          mul_zero, add_zero] at hfactor
        by_contra hne0
        exact pow_ne_zero _ hne0 ((mul_eq_zero.mp hfactor).resolve_left (haQ 3))
      refine ⟨α 0, fun j => ?_⟩
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact hv0'
      · exact hv1'
      · exact hv2'
      · simp [show (x 3 : ℚ) = 0 from hr, hvr]

/-- Unconditional `O_{a, d, ε}(B^{1 + ε})` upper bound on projective rational solutions of height
at most `B` to `a₀ x₀^d + a₁ x₁^d + a₂ x₂^d + a₃ x₃^d = 0` (`d ≥ 4`, `a_i ∈ ℤ \ {0}`)
satisfying Salberger's non-degeneracy condition `a₀ x₀^d + a_j x_j^d ≠ 0` (`j = 1, 2, 3`). -/
theorem diagonal_nontrivial_upper {d : ℕ} (hd : 4 ≤ d) {a : Fin 4 → ℤ} (ha : ∀ i, a i ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point, Separated s →
      (∀ x ∈ s, Small B x ∧ eval x (diagonalForm a d) = 0 ∧
        ∀ j : Fin 4, j ≠ 0 → a 0 * x 0 ^ d + a j * x j ^ d ≠ 0) →
          (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨C, hC, hbound⟩ := offLines_upper hd (diagonalForm_homogeneous a d)
    (diagonalForm_smooth (by omega) ha) hε
  refine ⟨C, hC, fun B hB s hsep hs => hbound B hB s hsep fun x hx => ?_⟩
  obtain ⟨hsm, hev, hpair⟩ := hs x hx
  have hnz : x ≠ 0 := by
    intro hx0
    apply hpair 1 (by decide)
    simp [hx0, zero_pow (by omega : d ≠ 0)]
  exact ⟨hnz, hsm, hev, diagonalForm_offLines (by omega) ha hpair⟩

/-- An ordered positive integer quadruple `(x₀, x₁, x₂, x₃)` representing an equal sum of two
fourth powers `x₀^4 + x₁^4 = x₂^4 + x₃^4` in two distinct ways (`x₀ ≠ x₂` and `x₀ ≠ x₃`). -/
structure BiquadrateCollision (x : Point) : Prop where
  pos : ∀ j, 0 < x j
  eq : x 0 ^ 4 + x 1 ^ 4 = x 2 ^ 4 + x 3 ^ 4
  first : x 0 ≠ x 2
  second : x 0 ≠ x 3

private def biquadrateWeights : Fin 4 → ℤ := ![1, 1, -1, -1]

private lemma BiquadrateCollision.content_bounds {x : Point} {B : ℕ}
    (hx : BiquadrateCollision x) (hb : Small B x) :
    0 < content x ∧ content x ≤ B := by
  have hp := Int.natAbs_pos.mpr (hx.pos 0).ne'
  have hd : content x ∣ (x 0).natAbs := gcd_dvd (mem_univ _)
  exact ⟨Nat.pos_of_dvd_of_pos hd hp, (Nat.le_of_dvd hp hd).trans (hb _)⟩

private lemma BiquadrateCollision.reduced {x : Point} {g : ℕ}
    (hx : BiquadrateCollision x) (hg : content x = g) :
    BiquadrateCollision (reduce g x) := by
  have hp : 0 < (g : ℤ) := by
    have hh := hx.pos 0
    rw [← undo hg 0] at hh
    exact lt_of_le_of_ne (Int.natCast_nonneg g) (fun h => by
      rw [← h, zero_mul] at hh; exact lt_irrefl _ hh)
  constructor
  · intro j
    have hh := hx.pos j
    rw [← undo hg j] at hh
    exact pos_of_mul_pos_right hh hp.le
  · apply mul_left_cancel₀ (pow_ne_zero 4 hp.ne')
    simp only [mul_add, ← mul_pow, undo hg]
    exact hx.eq
  · exact fun h => hx.first ((undo hg 0).symm.trans ((congrArg ((g : ℤ) * ·) h).trans (undo hg 2)))
  · exact fun h => hx.second ((undo hg 0).symm.trans ((congrArg ((g : ℤ) * ·) h).trans (undo hg 3)))

private lemma BiquadrateCollision.same_ray {x y : Point}
    (hx : BiquadrateCollision x) (hy : BiquadrateCollision y)
    (hh : content x = content y) (hp : 0 < content y)
    (hr : ∃ c : ℚ, ∀ i, (x i : ℚ) = c * y i) : x = y := by
  obtain ⟨c, hc⟩ := hr
  have he (j) : x 0 * y j = y 0 * x j := by
    suffices (x 0 : ℚ) * y j = (y 0 : ℚ) * x j by exact_mod_cast this
    rw [hc 0, hc j]
    ring
  have ha : (x 0).natAbs * content y = (y 0).natAbs * content x := by
    simpa only [content, Int.natAbs_mul, Finset.gcd_mul_left, normalize_eq] using
      gcd_congr (s₁ := univ) (s₂ := univ) (f := fun i => (x 0 * y i).natAbs)
        (g := fun i => (y 0 * x i).natAbs) rfl (fun i _ => congrArg Int.natAbs (he i))
  rw [hh] at ha
  have hz : x 0 = y 0 := by
    have hn := congrArg (Nat.cast : ℕ → ℤ) (mul_right_cancel₀ hp.ne' ha)
    simpa [abs_of_pos (hx.pos 0), abs_of_pos (hy.pos 0)] using hn
  ext j
  exact mul_left_cancel₀ (hy.pos 0).ne' (by rw [← hz, he j, hz])

private lemma biquadrate_separated_reduced {s : Finset Point} {g : ℕ}
    (hs : ∀ x ∈ s, BiquadrateCollision x) (hg : 0 < g)
    (hd : ∀ x ∈ s, content x = g) : Separated (s.image (reduce g)) := by
  intro u hu v hv hr
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  obtain ⟨c, hc⟩ := hr
  apply congrArg (reduce g)
  refine BiquadrateCollision.same_ray (hs _ hx) (hs _ hy) ((hd x hx).trans (hd y hy).symm)
    (by rwa [hd y hy]) ⟨c, fun i => ?_⟩
  rw [← undo (hd x hx) i, ← undo (hd y hy) i, Int.cast_mul, Int.cast_mul, hc]
  ring

private lemma biquadrate_scale_card {s : Finset Point} {g : ℕ}
    (hd : ∀ x ∈ s, content x = g) : #(s.image (reduce g)) = #s := by
  apply card_image_iff.mpr
  intro x hx y hy he
  ext i
  rw [← undo (hd x hx) i, ← undo (hd y hy) i, he]

private lemma BiquadrateCollision.on_surface {x : Point} (hx : BiquadrateCollision x) :
    eval x (diagonalForm biquadrateWeights 4) = 0 := by
  simp only [diagonalForm, biquadrateWeights, Fin.sum_univ_four,
    map_add, map_mul, eval_C, map_pow, eval_X]
  have h0 : (![1, 1, -1, -1] : Fin 4 → ℤ) 0 = 1 := rfl
  have h1 : (![1, 1, -1, -1] : Fin 4 → ℤ) 1 = 1 := rfl
  have h2 : (![1, 1, -1, -1] : Fin 4 → ℤ) 2 = -1 := rfl
  have h3 : (![1, 1, -1, -1] : Fin 4 → ℤ) 3 = -1 := rfl
  rw [h0, h1, h2, h3]
  linarith [hx.eq]

private lemma pow_four_ne_of_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    a ^ 4 ≠ b ^ 4 := by
  intro heq
  apply hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact (lt_irrefl (b ^ 4) ((pow_lt_pow_left₀ hlt ha.le (by decide : 4 ≠ 0)).trans_eq' heq)).elim
  · rfl
  · exact (lt_irrefl (a ^ 4) ((pow_lt_pow_left₀ hgt hb.le (by decide : 4 ≠ 0)).trans_eq' heq.symm)).elim

private lemma BiquadrateCollision.nontrivial_pairs {x : Point} (hx : BiquadrateCollision x) :
    ∀ j : Fin 4, j ≠ 0 →
      biquadrateWeights 0 * x 0 ^ 4 + biquadrateWeights j * x j ^ 4 ≠ 0 := by
  intro j hj
  fin_cases j
  · exact (hj rfl).elim
  · change 1 * x 0 ^ 4 + 1 * x 1 ^ 4 ≠ 0
    have h0 := pow_pos (hx.pos 0) 4
    have h1 := pow_pos (hx.pos 1) 4
    linarith
  · change 1 * x 0 ^ 4 + (-1) * x 2 ^ 4 ≠ 0
    have hne := pow_four_ne_of_pos (hx.pos 0) (hx.pos 2) hx.first
    omega
  · change 1 * x 0 ^ 4 + (-1) * x 3 ^ 4 ≠ 0
    have hne := pow_four_ne_of_pos (hx.pos 0) (hx.pos 3) hx.second
    omega

/-- Unconditional optimal asymptotic upper exponent `1 + ε` for nontrivial equal sums of two
fourth powers: the number of ordered positive integer quadruples `1 ≤ x₀, x₁, x₂, x₃ ≤ B`
(allowing arbitrary common factor `gcd`) satisfying `x₀^4 + x₁^4 = x₂^4 + x₃^4` with
`x₀ ≠ x₂` and `x₀ ≠ x₃` is bounded by `C B^{1 + ε}`. (Multiples of Euler's solution
`59^4 + 158^4 = 133^4 + 134^4` yield `≥ ⌊B / 158⌋` solutions, so exponent `1` is sharp.) -/
theorem equal_sums_of_fourth_powers {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point,
      (∀ x ∈ s, BiquadrateCollision x ∧ Small B x) → (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨A, hA, h⟩ := diagonal_nontrivial_upper (d := 4) (a := biquadrateWeights)
    (by decide) (by intro i; fin_cases i <;> decide) hε
  let f (g : ℕ) := ((g : ℝ) ^ (1 + ε))⁻¹
  have hf : Summable f := summable_nat_rpow_inv.mpr (by linarith)
  have hn (g) : 0 ≤ f g := by unfold f; positivity
  have ht : 0 < ∑' g, f g := lt_of_lt_of_le (by simp [f] : 0 < f 1)
    (hf.le_tsum 1 fun i _ => hn i)
  refine ⟨A * (∑' g, f g), mul_pos hA ht, ?_⟩
  intro B hB s hs
  have hm : Set.MapsTo content (↑s) (↑(Icc 1 B)) := fun x hx =>
    mem_Icc.mpr ((hs x hx).1.content_bounds (hs x hx).2)
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum, mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf.sum_le_tsum (Icc 1 B) (fun g _ => hn g))
    (by positivity : 0 ≤ A * (B : ℝ) ^ (1 + ε)))
  rw [mul_sum]
  refine sum_le_sum fun g hg => ?_
  let t := s.filter (fun x => content x = g)
  have hp : 0 < g := (mem_Icc.mp hg).1
  have hd (x) (hx : x ∈ t) := (mem_filter.mp hx).2
  have hh (x) (hx : x ∈ t) := hs x (mem_filter.mp hx).1
  have hi := biquadrate_separated_reduced (s := t) (fun x hx => (hh x hx).1) hp hd
  have hu : ∀ x ∈ t.image (reduce g),
      Small (B / g) x ∧ eval x (diagonalForm biquadrateWeights 4) = 0 ∧
        ∀ j : Fin 4, j ≠ 0 → biquadrateWeights 0 * x 0 ^ 4 + biquadrateWeights j * x j ^ 4 ≠ 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have hr := (hh y hy).1.reduced (hd y hy)
    exact ⟨reduced_small (hd y hy) hp (hh y hy).2, hr.on_surface, hr.nontrivial_pairs⟩
  have he := h (B / g) (Nat.div_pos (mem_Icc.mp hg).2 hp) _ hi hu
  rw [biquadrate_scale_card hd] at he
  refine he.trans ?_
  unfold f
  rw [mul_assoc, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le
    (by positivity)) hA.le

end TruthMines.NonUniruledSurfaces
