module

public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.YangMillsSUNGriffiths.Model

/-!
# Representation-Theory-Free `SU(N)` Haar Matrix Integrals, Determinantal Sign Law, and Sewing

Self-contained evaluation of exact `SU(N)` Haar integrals for all `N ≥ 2` without Peter–Weyl,
character theory, or Weingarten imports:
- Two-index diagonal phase rotations `diagPhase2` and signed permutation matrices `signedPermSUN`
  in `SU(N)`;
- Entrywise fundamental Haar covariance
  `∫ g : SUN N, g_{i j} * star(g_{k l}) dμ = (1 / N) δ_{i k} δ_{j l}` and trace merge/split rules
  `∫ Tr(A g) Tr(g⁻¹ B) dμ = (1 / N) Tr(A B)` and `∫ Tr(A g B g⁻¹) dμ = (1 / N) Tr(A) Tr(B)`;
- Exact `N`-fold Levi-Civita determinantal entry integral
  `∫ g : SUN N, ∏_{k : Fin N} g_{r(k), c(k)} dμ = ε(r) ε(c) / N!`
  and the all-rank transposition trace identity
  `∫ g : SUN N, Tr(g²) * Tr(g)^(N - 2) dμ = -1` for every `N ≥ 2`;
- Cauchy–Binet `m × m` minor orthogonality on `SU(N)` (`1 ≤ m ≤ N`)
  `∫ g : SUN N, det(g_{I, J}) * star(det(g_{I', J'})) dμ = (N.choose m)⁻¹ δ_{I, I'} δ_{J, J'}`;
- Product-Haar `ℤ_N` single-link flux vanishing, conditional Fubini integration, and multi-trace
  merge/split calculus on `GaugeConfig d N M`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMillsSUNGriffiths

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Two-Index Phase Rotations and Signed Permutation Matrices in `SU(N)` -/

theorem continuous_sun_entry {N : ℕ} (i j : Fin N) :
    Continuous (fun g : SUN N => g.1 i j) := by
  have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M i j)
    exact (continuous_apply j).comp (continuous_apply i)
  exact hentry.comp continuous_subtype_val

/-- Diagonal matrix in `SU(N)` placing `exp(i θ)` at `(a, a)`, `exp(-i θ)` at `(b, b)` (`a ≠ b`),
and `1` elsewhere. -/
noncomputable def diagPhase2 {N : ℕ} {a b : Fin N} (hab : a ≠ b) (θ : ℝ) : SUN N :=
  ⟨Matrix.diagonal (fun i : Fin N =>
      if i = a then Complex.exp ((θ : ℂ) * Complex.I)
      else if i = b then Complex.exp (-((θ : ℂ) * Complex.I))
      else 1), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · ext i j
      by_cases hij : i = j
      · subst hij
        simp only [star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply, Matrix.one_apply_eq]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          by_cases hia : i = a
          · simp only [hia, ↓reduceIte, TruthMines.Core.complex_star_mul_eq_norm_sq,
              Complex.norm_exp_ofReal_mul_I]
            norm_num
          · simp only [hia, ↓reduceIte]
            by_cases hib : i = b
            · have hneg : (-((θ : ℂ) * Complex.I)) = (((-θ : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
              simp only [hib, ↓reduceIte, hneg, TruthMines.Core.complex_star_mul_eq_norm_sq,
                Complex.norm_exp_ofReal_mul_I]
              norm_num
            · simp [hib]
        · intro k _ hki
          simp [hki]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      · simp only [star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply, Matrix.one_apply_ne hij]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]
    · rw [Matrix.det_diagonal]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      have hb_mem : b ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_mem]
      have hrest : ∏ x ∈ (Finset.univ.erase a).erase b,
          (if x = a then Complex.exp ((θ : ℂ) * Complex.I)
           else if x = b then Complex.exp (-((θ : ℂ) * Complex.I)) else (1 : ℂ)) = 1 := by
        apply Finset.prod_eq_one
        intro x hx
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hxa, hxb]
      rw [hrest, mul_one]
      simp only [↓reduceIte, hab.symm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]⟩

/-- Signed permutation matrix in `SU(N)`: permutes rows by `σ` and multiplies row `0` by
`Equiv.Perm.sign σ ∈ {±1}` so its determinant is `+1`. -/
def signedPermMat {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i : Fin N =>
      if i = (0 : Fin N) then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) *
    (1 : Matrix (Fin N) (Fin N) ℂ).submatrix σ id

private theorem sign_int_sq_one {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

def signedPermSUN {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) : SUN N :=
  ⟨signedPermMat σ, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · unfold signedPermMat
      rw [star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      set D : Matrix (Fin N) (Fin N) ℂ :=
        Matrix.diagonal (fun i : Fin N =>
          if i = (0 : Fin N) then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1)
      set P : Matrix (Fin N) (Fin N) ℂ := (1 : Matrix (Fin N) (Fin N) ℂ).submatrix σ id
      have hDD : Dᴴ * D = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            Matrix.one_apply_eq]
          rw [Finset.sum_eq_single i]
          · by_cases hi0 : i = 0
            · subst hi0
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            · simp [hi0]
          · intro k _ hki; simp [hki]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        · simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
            Matrix.one_apply_ne hij]
          apply Finset.sum_eq_zero; intro k _
          by_cases hki : k = i
          · subst hki; simp [hij]
          · simp [hki]
      rw [← Matrix.mul_assoc Dᴴ D P, hDD, Matrix.one_mul]
      ext i j
      simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply]
      rw [Finset.sum_eq_single (σ⁻¹ i)]
      · have hsi : σ (σ⁻¹ i) = i := by
          change (σ * σ⁻¹) i = i; simp
        simp only [hsi, ↓reduceIte, star_one, one_mul]
      · intro k _ hk
        have h1 : σ k ≠ i := fun h => hk (by
          rw [← h]; change k = (σ⁻¹ * σ) k; simp)
        simp [h1]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    · unfold signedPermMat
      rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute, Matrix.det_one, mul_one]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))]
      have hrest : ∏ x ∈ Finset.univ.erase (0 : Fin N),
          (if x = (0 : Fin N) then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) = 1 := by
        apply Finset.prod_eq_one
        intro x hx
        simp [(Finset.mem_erase.mp hx).1]
      rw [hrest, mul_one]
      simp only [↓reduceIte]
      exact sign_int_sq_one σ⟩

theorem signedPermSUN_mul_apply {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N))
    (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ((signedPermSUN σ).1 * A) i j =
      (if i = (0 : Fin N) then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) * A (σ i) j := by
  change (signedPermMat σ * A) i j = _
  unfold signedPermMat
  rw [Matrix.mul_assoc, Matrix.diagonal_mul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

theorem mul_signedPermSUN_inv_apply {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N))
    (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (A * ((signedPermSUN σ)⁻¹).1) i j =
      (if j = (0 : Fin N) then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) * A i (σ j) := by
  have hinv : ((signedPermSUN σ)⁻¹).1 = (signedPermSUN σ).1ᴴ := by
    change (star (signedPermSUN σ)).1 = _
    simp [Matrix.star_eq_conjTranspose]
  rw [hinv]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (σ j)]
  · have hentry : (signedPermSUN σ).1 j (σ j) =
        (if j = (0 : Fin N) then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) := by
      have h1 := signedPermSUN_mul_apply σ 1 j (σ j)
      simpa using h1
    rw [hentry]
    by_cases hj0 : j = 0
    · subst hj0
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, mul_comm]
    · simp [hj0, mul_comm]
  · intro k _ hk
    have hentry : (signedPermSUN σ).1 j k = 0 := by
      have h1 := signedPermSUN_mul_apply σ 1 j k
      rw [Matrix.mul_one] at h1
      rw [h1, Matrix.one_apply_ne (Ne.symm hk), mul_zero]
    rw [hentry, star_zero, mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

/-! ## Section 2: Fundamental `SU(N)` Entrywise Haar Covariance and Trace Sewing (`N ≥ 2`) -/

theorem integral_sun_entry_mul_conj_of_row_ne {N : ℕ} {i k : Fin N} (hik : i ≠ k)
    (j l : Fin N) :
    (∫ g : SUN N, g.1 i j * star (g.1 k l) ∂(sunHaar N)) = 0 := by
  set I : ℂ := ∫ g : SUN N, g.1 i j * star (g.1 k l) ∂(sunHaar N)
  let D : SUN N := diagPhase2 hik (Real.pi / 2)
  have hshift :
      (∫ g : SUN N, ((D * g).1 i j) * star ((D * g).1 k l) ∂(sunHaar N)) = I :=
    integral_mul_left_eq_self (fun g : SUN N => g.1 i j * star (g.1 k l)) D
  have hpt : ∀ g : SUN N,
      ((D * g).1 i j) * star ((D * g).1 k l) = -(g.1 i j * star (g.1 k l)) := by
    intro g
    have h1 : (D * g).1 i j = Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I) * g.1 i j := by
      change (D.1 * g.1) i j = _
      unfold D diagPhase2
      rw [Matrix.diagonal_mul]
      simp
    have h2 : (D * g).1 k l = Complex.exp (-((↑(Real.pi / 2) : ℂ) * Complex.I)) * g.1 k l := by
      change (D.1 * g.1) k l = _
      unfold D diagPhase2
      rw [Matrix.diagonal_mul]
      simp [hik.symm]
    have hstar : star (Complex.exp (-((↑(Real.pi / 2) : ℂ) * Complex.I))) =
        Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I) := by
      let r : ℝ := Real.pi / 2
      change (starRingEnd ℂ) (Complex.exp (-((r : ℂ) * Complex.I))) =
        Complex.exp ((r : ℂ) * Complex.I)
      rw [← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal, Complex.conj_I]
    have hprod : Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I) *
        Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I) = -1 := by
      rw [← Complex.exp_add]
      have harg : (↑(Real.pi / 2) : ℂ) * Complex.I + (↑(Real.pi / 2) : ℂ) * Complex.I =
          (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
    rw [h1, h2, star_mul, hstar]
    calc
      (Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I) * g.1 i j) *
          (star (g.1 k l) * Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I))
          = (Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I) *
              Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I)) *
            (g.1 i j * star (g.1 k l)) := by ring
      _ = -(g.1 i j * star (g.1 k l)) := by rw [hprod]; ring
  simp_rw [hpt] at hshift
  rw [integral_neg] at hshift
  change -I = I at hshift
  have h2 : (2 : ℂ) * I = 0 := by linear_combination -hshift
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem integral_sun_entry_mul_conj_of_col_ne {N : ℕ} (i k : Fin N)
    {j l : Fin N} (hjl : j ≠ l) :
    (∫ g : SUN N, g.1 i j * star (g.1 k l) ∂(sunHaar N)) = 0 := by
  set I : ℂ := ∫ g : SUN N, g.1 i j * star (g.1 k l) ∂(sunHaar N)
  let D : SUN N := diagPhase2 hjl (Real.pi / 2)
  have hshift :
      (∫ g : SUN N, ((g * D).1 i j) * star ((g * D).1 k l) ∂(sunHaar N)) = I :=
    integral_mul_right_eq_self (fun g : SUN N => g.1 i j * star (g.1 k l)) D
  have hpt : ∀ g : SUN N,
      ((g * D).1 i j) * star ((g * D).1 k l) = -(g.1 i j * star (g.1 k l)) := by
    intro g
    have h1 : (g * D).1 i j = g.1 i j * Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I) := by
      change (g.1 * D.1) i j = _
      unfold D diagPhase2
      rw [Matrix.mul_diagonal]
      simp
    have h2 : (g * D).1 k l = g.1 k l * Complex.exp (-((↑(Real.pi / 2) : ℂ) * Complex.I)) := by
      change (g.1 * D.1) k l = _
      unfold D diagPhase2
      rw [Matrix.mul_diagonal]
      simp [hjl.symm]
    have hstar : star (Complex.exp (-((↑(Real.pi / 2) : ℂ) * Complex.I))) =
        Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I) := by
      let r : ℝ := Real.pi / 2
      change (starRingEnd ℂ) (Complex.exp (-((r : ℂ) * Complex.I))) =
        Complex.exp ((r : ℂ) * Complex.I)
      rw [← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal, Complex.conj_I]
    have hprod : Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I) *
        Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I) = -1 := by
      rw [← Complex.exp_add]
      have harg : (↑(Real.pi / 2) : ℂ) * Complex.I + (↑(Real.pi / 2) : ℂ) * Complex.I =
          (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
    rw [h1, h2, star_mul, hstar]
    calc
      (g.1 i j * Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I)) *
          (Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I) * star (g.1 k l))
          = (Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I) *
              Complex.exp ((↑(Real.pi / 2) : ℂ) * Complex.I)) *
            (g.1 i j * star (g.1 k l)) := by ring
      _ = -(g.1 i j * star (g.1 k l)) := by rw [hprod]; ring
  simp_rw [hpt] at hshift
  rw [integral_neg] at hshift
  change -I = I at hshift
  have h2 : (2 : ℂ) * I = 0 := by linear_combination -hshift
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem integral_sun_entry_mul_conj_diag {N : ℕ} [NeZero N] (i j : Fin N) :
    (∫ g : SUN N, g.1 i j * star (g.1 i j) ∂(sunHaar N)) = (1 / (N : ℂ)) := by
  let D : Fin N → ℂ := fun a => ∫ g : SUN N, g.1 a j * star (g.1 a j) ∂(sunHaar N)
  have heq0 : ∀ a : Fin N, D a = D 0 := by
    intro a
    dsimp only [D]
    let σ : Equiv.Perm (Fin N) := Equiv.swap (0 : Fin N) a
    have hshift := integral_mul_left_eq_self (μ := sunHaar N)
      (fun g : SUN N => g.1 0 j * star (g.1 0 j)) (signedPermSUN σ)
    have hpt : ∀ g : SUN N,
        ((signedPermSUN σ * g).1 0 j) * star ((signedPermSUN σ * g).1 0 j) =
          g.1 a j * star (g.1 a j) := by
      intro g
      have h1 : (signedPermSUN σ * g).1 0 j =
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * g.1 a j := by
        simpa [σ] using signedPermSUN_mul_apply σ g.1 0 j
      rw [h1, star_mul']
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    simp_rw [hpt] at hshift
    exact hshift
  have hsum : ∑ a : Fin N, D a = 1 := by
    have hint : ∀ a : Fin N,
        Integrable (fun g : SUN N => g.1 a j * star (g.1 a j)) (sunHaar N) :=
      fun a => ((continuous_sun_entry a j).mul
        (continuous_sun_entry a j).star).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have htot : ∑ a : Fin N, D a =
        ∫ g : SUN N, (∑ a : Fin N, g.1 a j * star (g.1 a j)) ∂(sunHaar N) := by
      dsimp only [D]
      exact (integral_finsetSum Finset.univ fun a _ => hint a).symm
    have hcol : ∀ g : SUN N, ∑ a : Fin N, g.1 a j * star (g.1 a j) = 1 := by
      intro g
      have hU := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
      have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) j) j
      simp only [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply_eq] at h1
      simpa only [mul_comm] using h1
    simp_rw [hcol] at htot
    have h1 : (∫ _g : SUN N, (1 : ℂ) ∂(sunHaar N)) = 1 := by
      simp [Measure.real, measure_univ]
    rw [h1] at htot
    exact htot
  simp_rw [heq0] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hD0 : D 0 = 1 / (N : ℂ) := by
    apply mul_left_cancel₀ hN
    rw [hsum]
    field_simp [hN]
  exact (heq0 i).trans hD0

/-- Exact fundamental `SU(N)` Haar covariance (`N ≥ 1`):
`∫_{SU(N)} g_{i j} * star(g_{k l}) dμ = (1 / N) δ_{i k} δ_{j l}`. -/
theorem integral_sun_entry_mul_conj {N : ℕ} [NeZero N] (i j k l : Fin N) :
    (∫ g : SUN N, g.1 i j * star (g.1 k l) ∂(sunHaar N)) =
      if i = k ∧ j = l then (1 / (N : ℂ)) else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    exact integral_sun_entry_mul_conj_diag i j
  · by_cases hik : i = k
    · subst hik
      have hjl : j ≠ l := fun h' => h ⟨rfl, h'⟩
      exact integral_sun_entry_mul_conj_of_col_ne i i hjl
    · exact integral_sun_entry_mul_conj_of_row_ne hik j l

/-- Exact `SU(N)` trace-sewing identity:
`∫_{SU(N)} Tr(A g) Tr(g⁻¹ B) dμ = (1 / N) Tr(A B)`. -/
theorem integral_sun_trace_mul_trace_inv {N : ℕ} [NeZero N]
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    (∫ g : SUN N, (A * g.1).trace * ((g⁻¹).1 * B).trace ∂(sunHaar N)) =
      (1 / (N : ℂ)) * (A * B).trace := by
  have hexp : ∀ g : SUN N,
      (A * g.1).trace * ((g⁻¹).1 * B).trace =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (A i j * B l k) * (g.1 j i * star (g.1 l k)) := by
    intro g
    have hinv : (g⁻¹).1 = g.1ᴴ := by
      change (star g).1 = g.1ᴴ
      simp [Matrix.star_eq_conjTranspose]
    rw [hinv]
    change (∑ i : Fin N, ∑ j : Fin N, A i j * g.1 j i) *
        (∑ k : Fin N, ∑ l : Fin N, star (g.1 l k) * B l k) = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hint : ∀ i j k l : Fin N,
      Integrable (fun g : SUN N =>
        (A i j * B l k) * (g.1 j i * star (g.1 l k))) (sunHaar N) :=
    fun i j k l => (continuous_const.mul
      ((continuous_sun_entry j i).mul
        (continuous_sun_entry l k).star)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun k _ =>
        integrable_finsetSum Finset.univ fun l _ => hint i j k l]
  calc
    (∑ i : Fin N, ∫ g : SUN N, (∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (A i j * B l k) * (g.1 j i * star (g.1 l k))) ∂(sunHaar N))
      = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (A i j * B l k) * (∫ g : SUN N, g.1 j i * star (g.1 l k) ∂(sunHaar N)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum Finset.univ fun j _ =>
          integrable_finsetSum Finset.univ fun k _ =>
            integrable_finsetSum Finset.univ fun l _ => hint i j k l]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum Finset.univ fun k _ =>
          integrable_finsetSum Finset.univ fun l _ => hint i j k l]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum Finset.univ fun l _ => hint i j k l]
        refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
    _ = (1 / (N : ℂ)) * (A * B).trace := by
        simp_rw [integral_sun_entry_mul_conj]
        change _ = (1 / (N : ℂ)) * ∑ i : Fin N, ∑ j : Fin N, A i j * B j i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp; ring
          · intro l _ hlj; simp [Ne.symm hlj]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        · intro k _ hki
          apply Finset.sum_eq_zero; intro l _; simp [Ne.symm hki]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Exact `SU(N)` trace-splitting identity:
`∫_{SU(N)} Tr(A g B g⁻¹) dμ = (1 / N) Tr(A) Tr(B)`. -/
theorem integral_sun_trace_conj {N : ℕ} [NeZero N]
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    (∫ g : SUN N, (A * g.1 * B * (g⁻¹).1).trace ∂(sunHaar N)) =
      (1 / (N : ℂ)) * A.trace * B.trace := by
  have hexp : ∀ g : SUN N,
      (A * g.1 * B * (g⁻¹).1).trace =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (A i j * B k l) * (g.1 j k * star (g.1 i l)) := by
    intro g
    have hinv : (g⁻¹).1 = g.1ᴴ := by
      change (star g).1 = g.1ᴴ
      simp [Matrix.star_eq_conjTranspose]
    rw [hinv]
    change (∑ i : Fin N, ∑ l : Fin N,
      (∑ k : Fin N, (∑ j : Fin N, A i j * g.1 j k) * B k l) * star (g.1 i l)) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      (∑ l : Fin N, (∑ k : Fin N, (∑ j : Fin N, A i j * g.1 j k) * B k l) * star (g.1 i l))
        = ∑ l : Fin N, ∑ j : Fin N, ∑ k : Fin N, (A i j * B k l) * (g.1 j k * star (g.1 i l)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, (A i j * B k l) * (g.1 j k * star (g.1 i l)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hint : ∀ i j k l : Fin N,
      Integrable (fun g : SUN N =>
        (A i j * B k l) * (g.1 j k * star (g.1 i l))) (sunHaar N) :=
    fun i j k l => (continuous_const.mul
      ((continuous_sun_entry j k).mul
        (continuous_sun_entry i l).star)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun k _ =>
        integrable_finsetSum Finset.univ fun l _ => hint i j k l]
  calc
    (∑ i : Fin N, ∫ g : SUN N, (∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (A i j * B k l) * (g.1 j k * star (g.1 i l))) ∂(sunHaar N))
      = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (A i j * B k l) * (∫ g : SUN N, g.1 j k * star (g.1 i l) ∂(sunHaar N)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum Finset.univ fun j _ =>
          integrable_finsetSum Finset.univ fun k _ =>
            integrable_finsetSum Finset.univ fun l _ => hint i j k l]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum Finset.univ fun k _ =>
          integrable_finsetSum Finset.univ fun l _ => hint i j k l]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum Finset.univ fun l _ => hint i j k l]
        refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
    _ = (1 / (N : ℂ)) * A.trace * B.trace := by
        simp_rw [integral_sun_entry_mul_conj]
        rw [mul_assoc]
        change _ = (1 / (N : ℂ)) * ((∑ i : Fin N, A i i) * (∑ k : Fin N, B k k))
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · simp; ring
          · intro l _ hlk; simp [Ne.symm hlk]
          · intro hk; exact False.elim (hk (Finset.mem_univ k))
        · intro j _ hji
          apply Finset.sum_eq_zero; intro k _
          apply Finset.sum_eq_zero; intro l _; simp [hji]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-! ## Section 3: All-Rank Levi-Civita Determinantal Entry Law and `∫ Tr(g²) Tr(g)^(N-2) = -1` -/

/-- The `N`-dimensional Levi-Civita symbol `ε(f) ∈ {-1, 0, +1}`: equals `sign(σ)` when `f = ⇑σ`
for a permutation `σ ∈ S_N`, and `0` when `f` is not bijective. -/
def leviCivita {N : ℕ} (f : Fin N → Fin N) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N),
    if (⇑σ : Fin N → Fin N) = f then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 0

theorem leviCivita_of_not_injective {N : ℕ} {f : Fin N → Fin N}
    (hf : ¬Function.Injective f) : leviCivita f = 0 := by
  unfold leviCivita
  apply Finset.sum_eq_zero
  intro σ _
  split_ifs with h
  · exfalso; exact hf (h ▸ σ.injective)
  · rfl

theorem leviCivita_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    leviCivita (⇑σ : Fin N → Fin N) = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  unfold leviCivita
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτσ
    have hfun : (⇑τ : Fin N → Fin N) ≠ (⇑σ : Fin N → Fin N) :=
      fun h => hτσ (DFunLike.coe_injective h)
    simp [hfun]
  · intro h; exact False.elim (h (Finset.mem_univ σ))

private theorem continuous_prod_sun_entries {N : ℕ} (r c : Fin N → Fin N) :
    Continuous (fun g : SUN N => ∏ k : Fin N, g.1 (r k) (c k)) :=
  continuous_finsetProd Finset.univ fun k _ => continuous_sun_entry (r k) (c k)

private theorem integral_sun_prod_entries_of_not_injective_left {N : ℕ} (hN : 2 ≤ N)
    {r : Fin N → Fin N} (hr : ¬Function.Injective r) (c : Fin N → Fin N) :
    (∫ g : SUN N, (∏ k : Fin N, g.1 (r k) (c k)) ∂(sunHaar N)) = 0 := by
  have : NeZero N := ⟨by omega⟩
  have hns : ¬Function.Surjective r := fun hs => hr (Finite.injective_iff_surjective.mpr hs)
  obtain ⟨b, hb⟩ : ∃ b : Fin N, ∀ k : Fin N, r k ≠ b := by
    by_contra hall
    apply hns
    intro b
    by_contra hnb
    exact hall ⟨b, fun k hk => hnb ⟨k, hk⟩⟩
  let a : Fin N := r 0
  have hab : a ≠ b := hb 0
  let Sa : Finset (Fin N) := Finset.univ.filter fun k => r k = a
  have h0_mem : (0 : Fin N) ∈ Sa := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩
  set m : ℕ := Sa.card
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨0, h0_mem⟩
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ : ℝ := Real.pi / (m : ℝ)
  let D : SUN N := diagPhase2 hab θ
  set I : ℂ := ∫ g : SUN N, (∏ k : Fin N, g.1 (r k) (c k)) ∂(sunHaar N)
  have hshift :
      (∫ g : SUN N, (∏ k : Fin N, (D * g).1 (r k) (c k)) ∂(sunHaar N)) = I :=
    integral_mul_left_eq_self (fun g : SUN N => ∏ k : Fin N, g.1 (r k) (c k)) D
  have hpt : ∀ g : SUN N,
      (∏ k : Fin N, (D * g).1 (r k) (c k)) = -(∏ k : Fin N, g.1 (r k) (c k)) := by
    intro g
    have hentry : ∀ k : Fin N,
        (D * g).1 (r k) (c k) =
          (if r k = a then Complex.exp ((θ : ℂ) * Complex.I) else 1) * g.1 (r k) (c k) := by
      intro k
      change (D.1 * g.1) (r k) (c k) = _
      unfold D diagPhase2
      rw [Matrix.diagonal_mul]
      simp [hb k]
    simp_rw [hentry, Finset.prod_mul_distrib]
    have hphase :
        (∏ k : Fin N, if r k = a then Complex.exp ((θ : ℂ) * Complex.I) else (1 : ℂ)) = -1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      change Complex.exp ((θ : ℂ) * Complex.I) ^ m = -1
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * ((θ : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
        dsimp only [θ]; push_cast; field_simp [hm_ne]
      rw [harg, Complex.exp_pi_mul_I]
    rw [hphase]; ring
  simp_rw [hpt] at hshift
  rw [integral_neg] at hshift
  change -I = I at hshift
  have h2 : (2 : ℂ) * I = 0 := by linear_combination -hshift
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem integral_sun_prod_entries_of_not_injective_right {N : ℕ} (hN : 2 ≤ N)
    (r : Fin N → Fin N) {c : Fin N → Fin N} (hc : ¬Function.Injective c) :
    (∫ g : SUN N, (∏ k : Fin N, g.1 (r k) (c k)) ∂(sunHaar N)) = 0 := by
  have : NeZero N := ⟨by omega⟩
  have hns : ¬Function.Surjective c := fun hs => hc (Finite.injective_iff_surjective.mpr hs)
  obtain ⟨b, hb⟩ : ∃ b : Fin N, ∀ k : Fin N, c k ≠ b := by
    by_contra hall
    apply hns
    intro b
    by_contra hnb
    exact hall ⟨b, fun k hk => hnb ⟨k, hk⟩⟩
  let a : Fin N := c 0
  have hab : a ≠ b := hb 0
  let Sa : Finset (Fin N) := Finset.univ.filter fun k => c k = a
  have h0_mem : (0 : Fin N) ∈ Sa := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩
  set m : ℕ := Sa.card
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨0, h0_mem⟩
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ : ℝ := Real.pi / (m : ℝ)
  let D : SUN N := diagPhase2 hab θ
  set I : ℂ := ∫ g : SUN N, (∏ k : Fin N, g.1 (r k) (c k)) ∂(sunHaar N)
  have hshift :
      (∫ g : SUN N, (∏ k : Fin N, (g * D).1 (r k) (c k)) ∂(sunHaar N)) = I :=
    integral_mul_right_eq_self (fun g : SUN N => ∏ k : Fin N, g.1 (r k) (c k)) D
  have hpt : ∀ g : SUN N,
      (∏ k : Fin N, (g * D).1 (r k) (c k)) = -(∏ k : Fin N, g.1 (r k) (c k)) := by
    intro g
    have hentry : ∀ k : Fin N,
        (g * D).1 (r k) (c k) =
          g.1 (r k) (c k) * (if c k = a then Complex.exp ((θ : ℂ) * Complex.I) else 1) := by
      intro k
      change (g.1 * D.1) (r k) (c k) = _
      unfold D diagPhase2
      rw [Matrix.mul_diagonal]
      simp [hb k]
    simp_rw [hentry, Finset.prod_mul_distrib]
    have hphase :
        (∏ k : Fin N, if c k = a then Complex.exp ((θ : ℂ) * Complex.I) else (1 : ℂ)) = -1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      change Complex.exp ((θ : ℂ) * Complex.I) ^ m = -1
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * ((θ : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
        dsimp only [θ]; push_cast; field_simp [hm_ne]
      rw [harg, Complex.exp_pi_mul_I]
    rw [hphase]; ring
  simp_rw [hpt] at hshift
  rw [integral_neg] at hshift
  change -I = I at hshift
  have h2 : (2 : ℂ) * I = 0 := by linear_combination -hshift
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem integral_sun_prod_perm_eq_sign_mul_diag {N : ℕ} [NeZero N]
    (τ : Equiv.Perm (Fin N)) :
    (∫ g : SUN N, (∏ i : Fin N, g.1 i (τ i)) ∂(sunHaar N)) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∫ g : SUN N, (∏ i : Fin N, g.1 i i) ∂(sunHaar N) := by
  have hshift := integral_mul_right_eq_self (μ := sunHaar N)
    (fun g : SUN N => ∏ i : Fin N, g.1 i i) ((signedPermSUN τ)⁻¹)
  have hpt : ∀ g : SUN N,
      (∏ i : Fin N, (g * (signedPermSUN τ)⁻¹).1 i i) =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin N, g.1 i (τ i) := by
    intro g
    have hentry : ∀ i : Fin N,
        (g * (signedPermSUN τ)⁻¹).1 i i =
          (if i = (0 : Fin N) then ((Equiv.Perm.sign τ : ℤ) : ℂ) else 1) * g.1 i (τ i) :=
      fun i => mul_signedPermSUN_inv_apply τ g.1 i i
    simp_rw [hentry, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))]
    have hrest : ∏ x ∈ Finset.univ.erase (0 : Fin N),
        (if x = (0 : Fin N) then ((Equiv.Perm.sign τ : ℤ) : ℂ) else (1 : ℂ)) = 1 := by
      apply Finset.prod_eq_one; intro x hx; simp [(Finset.mem_erase.mp hx).1]
    rw [hrest, mul_one]; simp
  simp_rw [hpt] at hshift
  rw [integral_const_mul] at hshift
  calc
    (∫ g : SUN N, (∏ i : Fin N, g.1 i (τ i)) ∂(sunHaar N))
        = (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            (∫ g : SUN N, (∏ i : Fin N, g.1 i (τ i)) ∂(sunHaar N)) := by
            rw [sign_int_sq_one τ, one_mul]
    _ = ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∫ g : SUN N, (∏ i : Fin N, g.1 i (τ i)) ∂(sunHaar N)) := by ring
    _ = ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∫ g : SUN N, (∏ i : Fin N, g.1 i i) ∂(sunHaar N) := by rw [hshift]

private theorem integral_sun_prod_diag_eq_inv_factorial {N : ℕ} [NeZero N] :
    (∫ g : SUN N, (∏ i : Fin N, g.1 i i) ∂(sunHaar N)) = 1 / (N.factorial : ℂ) := by
  set J : ℂ := ∫ g : SUN N, (∏ i : Fin N, g.1 i i) ∂(sunHaar N)
  have hdet1 : (∫ g : SUN N, g.1.det ∂(sunHaar N)) = 1 := by
    have h1 : ∀ g : SUN N, g.1.det = 1 := fun g => (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
    simp_rw [h1]
    simp [Measure.real, measure_univ]
  have hexp : ∀ g : SUN N,
      g.1.det = ∑ τ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin N, g.1 i (τ i) := by
    intro g
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]
  have hint : ∀ τ : Equiv.Perm (Fin N),
      Integrable (fun g : SUN N =>
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin N, g.1 i (τ i)) (sunHaar N) :=
    fun τ => (continuous_const.mul
      (continuous_prod_sun_entries id (⇑τ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hexp] at hdet1
  rw [integral_finsetSum Finset.univ fun τ _ => hint τ] at hdet1
  have hterm : ∀ τ : Equiv.Perm (Fin N),
      (∫ g : SUN N, (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin N, g.1 i (τ i)) ∂(sunHaar N)) =
        J := by
    intro τ
    rw [integral_const_mul, integral_sun_prod_perm_eq_sign_mul_diag τ, ← mul_assoc,
      sign_int_sq_one τ, one_mul]
  simp_rw [hterm] at hdet1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hdet1
  have hfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  apply mul_left_cancel₀ hfac
  rw [hdet1]
  field_simp [hfac]

/-- **Exact All-Rank `SU(N)` Levi-Civita Entry Integral (`N ≥ 2`)**:
`∫_{SU(N)} ∏_{k : Fin N} g_{r(k), c(k)} dμ = ε(r) ε(c) / N!`. -/
theorem integral_sun_prod_entries {N : ℕ} (hN : 2 ≤ N) (r c : Fin N → Fin N) :
    (∫ g : SUN N, (∏ k : Fin N, g.1 (r k) (c k)) ∂(sunHaar N)) =
      leviCivita r * leviCivita c / (N.factorial : ℂ) := by
  have : NeZero N := ⟨by omega⟩
  by_cases hr : Function.Injective r
  · by_cases hc : Function.Injective c
    · let σr : Equiv.Perm (Fin N) :=
        Equiv.ofBijective r ⟨hr, Finite.injective_iff_surjective.mp hr⟩
      let σc : Equiv.Perm (Fin N) :=
        Equiv.ofBijective c ⟨hc, Finite.injective_iff_surjective.mp hc⟩
      have hr_coe : (⇑σr : Fin N → Fin N) = r := rfl
      have hc_coe : (⇑σc : Fin N → Fin N) = c := rfl
      rw [← hr_coe, ← hc_coe, leviCivita_perm σr, leviCivita_perm σc]
      let τ : Equiv.Perm (Fin N) := σc * σr⁻¹
      have hreidx' : ∀ g : SUN N,
          (∏ k : Fin N, g.1 (σr k) (σc k)) = ∏ i : Fin N, g.1 i (τ i) := by
        intro g
        have hcomp := Equiv.prod_comp σr (fun i : Fin N => g.1 i (τ i))
        have hlhs : (∏ k : Fin N, g.1 (σr k) (τ (σr k))) =
            ∏ k : Fin N, g.1 (σr k) (σc k) := by
          refine Finset.prod_congr rfl fun k _ => ?_
          have h2 : τ (σr k) = σc k := by
            change (σc * (σr⁻¹ * σr)) k = σc k
            simp
          rw [h2]
        rw [← hlhs]
        exact hcomp
      simp_rw [hreidx']
      rw [integral_sun_prod_perm_eq_sign_mul_diag τ, integral_sun_prod_diag_eq_inv_factorial]
      have hsign : ((Equiv.Perm.sign τ : ℤ) : ℂ) =
          ((Equiv.Perm.sign σr : ℤ) : ℂ) * ((Equiv.Perm.sign σc : ℤ) : ℂ) := by
        dsimp only [τ]
        rw [map_mul, map_inv]
        have hinv_u : (Equiv.Perm.sign σr)⁻¹ = Equiv.Perm.sign σr := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σr) with hs | hs <;> simp [hs]
        rw [hinv_u, Units.val_mul, Int.cast_mul, mul_comm]
      rw [hsign]
      ring
    · rw [leviCivita_of_not_injective hc, mul_zero, zero_div]
      exact integral_sun_prod_entries_of_not_injective_right hN r hc
  · rw [leviCivita_of_not_injective hr, zero_mul, zero_div]
    exact integral_sun_prod_entries_of_not_injective_left hN hr c

private theorem pow_sum_eq_sum_pi {N : ℕ} (m : ℕ) (S : Fin N → ℂ) :
    (∑ x : Fin N, S x) ^ m = ∑ f : Fin m → Fin N, ∏ t : Fin m, S (f t) := by
  induction m with
  | zero =>
    rw [pow_zero]
    simp
  | succ m ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type (fun p : Fin N × (Fin m → Fin N) =>
      S p.1 * ∏ t : Fin m, S (p.2 t))]
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) => Fin N) _ _ fun p => ?_
    change S p.1 * (∏ t : Fin m, S (p.2 t)) =
      ∏ t : Fin (m + 1), S (@Fin.cons m (fun _ => Fin N) p.1 p.2 t)
    rw [Fin.prod_univ_succ]
    simp

/-- **All-Rank `SU(N)` Odd-Transposition Determinantal Trace Law (`N ≥ 2`)**:
For every `N ≥ 2`, corresponding to the single transposition `(1 2)(3)⋯(N) ∈ S_N` of odd sign `-1`,
`∫_{SU(N)} Tr(g²) * Tr(g)^(N - 2) dμ = -1`. -/
theorem integral_sun_trace_sq_mul_trace_pow {N : ℕ} (hN : 2 ≤ N) :
    (∫ g : SUN N, (g.1 * g.1).trace * g.1.trace ^ (N - 2) ∂(sunHaar N)) = (-1 : ℂ) := by
  have : NeZero N := ⟨by omega⟩
  let eSplit : Fin 2 ⊕ Fin (N - 2) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (by omega))
  let k0 : Fin N := eSplit (Sum.inl 0)
  let k1 : Fin N := eSplit (Sum.inl 1)
  have hk01 : k0 ≠ k1 := fun h => by
    have h' : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin (N - 2)) = Sum.inl 1 := eSplit.injective h
    have h'' : (0 : Fin 2) = 1 := Sum.inl.inj h'
    exact absurd h'' (by decide)
  let τ₀ : Equiv.Perm (Fin N) := Equiv.swap k0 k1
  have hτ₀_inr : ∀ t : Fin (N - 2), τ₀ (eSplit (Sum.inr t)) = eSplit (Sum.inr t) := by
    intro t
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; nomatch eSplit.injective h
    · intro h; nomatch eSplit.injective h
  let eFun : ((Fin N × Fin N) × (Fin (N - 2) → Fin N)) ≃ (Fin N → Fin N) :=
    { toFun := fun p k =>
        match eSplit.symm k with
        | Sum.inl 0 => p.1.1
        | Sum.inl 1 => p.1.2
        | Sum.inr t => p.2 t
      invFun := fun r => ((r k0, r k1), fun t => r (eSplit (Sum.inr t)))
      left_inv := fun ⟨⟨a, b⟩, f⟩ => by
        apply Prod.ext
        · apply Prod.ext
          · dsimp [k0]; rw [Equiv.symm_apply_apply]
          · dsimp [k1]; rw [Equiv.symm_apply_apply]
        · funext t
          dsimp
          rw [Equiv.symm_apply_apply]
      right_inv := fun r => by
        funext k
        obtain ⟨s, rfl⟩ := eSplit.surjective k
        dsimp [k0, k1]
        rw [Equiv.symm_apply_apply]
        rcases s with i | t
        · fin_cases i <;> rfl
        · rfl }
  have hexp : ∀ g : SUN N,
      (g.1 * g.1).trace * g.1.trace ^ (N - 2) =
        ∑ r : Fin N → Fin N, ∏ k : Fin N, g.1 (r k) (r (τ₀ k)) := by
    intro g
    have hsq : (g.1 * g.1).trace = ∑ p : Fin N × Fin N, g.1 p.1 p.2 * g.1 p.2 p.1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    have hpow : g.1.trace ^ (N - 2) =
        ∑ f : Fin (N - 2) → Fin N, ∏ t : Fin (N - 2), g.1 (f t) (f t) := by
      simpa only [Matrix.trace, Matrix.diag_apply] using
        pow_sum_eq_sum_pi (N - 2) (fun x : Fin N => g.1 x x)
    rw [hsq, hpow, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type (fun x : (Fin N × Fin N) × (Fin (N - 2) → Fin N) =>
      (g.1 x.1.1 x.1.2 * g.1 x.1.2 x.1.1) * ∏ t : Fin (N - 2), g.1 (x.2 t) (x.2 t))]
    refine Fintype.sum_equiv eFun _ _ fun p => ?_
    let r : Fin N → Fin N := eFun p
    change (g.1 p.1.1 p.1.2 * g.1 p.1.2 p.1.1) * (∏ t : Fin (N - 2), g.1 (p.2 t) (p.2 t)) =
      ∏ k : Fin N, g.1 (r k) (r (τ₀ k))
    rw [← Equiv.prod_comp eSplit (fun k => g.1 (r k) (r (τ₀ k))),
      Fintype.prod_sum_type, Fin.prod_univ_two]
    have hr0 : r k0 = p.1.1 := by dsimp [r, eFun, k0]; rw [Equiv.symm_apply_apply]
    have hr1 : r k1 = p.1.2 := by dsimp [r, eFun, k1]; rw [Equiv.symm_apply_apply]
    have hτ0 : τ₀ k0 = k1 := Equiv.swap_apply_left k0 k1
    have hτ1 : τ₀ k1 = k0 := Equiv.swap_apply_right k0 k1
    change _ = (g.1 (r k0) (r (τ₀ k0)) * g.1 (r k1) (r (τ₀ k1))) *
      ∏ t : Fin (N - 2), g.1 (r (eSplit (Sum.inr t))) (r (τ₀ (eSplit (Sum.inr t))))
    rw [hτ0, hτ1, hr0, hr1]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [hτ₀_inr t]
    have hrt : r (eSplit (Sum.inr t)) = p.2 t := by dsimp [r, eFun]; rw [Equiv.symm_apply_apply]
    rw [hrt]
  have hint : ∀ r : Fin N → Fin N,
      Integrable (fun g : SUN N => ∏ k : Fin N, g.1 (r k) (r (τ₀ k))) (sunHaar N) :=
    fun r => (continuous_prod_sun_entries r (fun k => r (τ₀ k))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun r _ => hint r]
  simp_rw [integral_sun_prod_entries hN]
  have hsum_perm :
      (∑ r : Fin N → Fin N, leviCivita r * leviCivita (fun k => r (τ₀ k)) / (N.factorial : ℂ)) =
      ∑ σ : Equiv.Perm (Fin N), (-1 : ℂ) / (N.factorial : ℂ) := by
    have hterm : ∀ r : Fin N → Fin N,
        leviCivita r * leviCivita (fun k => r (τ₀ k)) / (N.factorial : ℂ) =
          ∑ σ : Equiv.Perm (Fin N),
            if (⇑σ : Fin N → Fin N) = r then (-1 : ℂ) / (N.factorial : ℂ) else 0 := by
      intro r
      by_cases hr : Function.Injective r
      · let σr : Equiv.Perm (Fin N) :=
          Equiv.ofBijective r ⟨hr, Finite.injective_iff_surjective.mp hr⟩
        have hr_eq : (⇑σr : Fin N → Fin N) = r := rfl
        have hcomp_eq : (fun k => r (τ₀ k)) = ⇑(σr * τ₀) := rfl
        rw [hcomp_eq, ← hr_eq, leviCivita_perm σr, leviCivita_perm (σr * τ₀)]
        rw [Finset.sum_eq_single σr]
        · dsimp only [τ₀]
          simp only [↓reduceIte, map_mul, Equiv.Perm.sign_swap hk01, Units.val_mul,
            Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
          have hsq := sign_int_sq_one σr
          congr 1
          linear_combination -hsq
        · intro τ _ hτσ
          have hne : (⇑τ : Fin N → Fin N) ≠ (⇑σr : Fin N → Fin N) :=
            fun h => hτσ (DFunLike.coe_injective h)
          simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ σr))
      · rw [leviCivita_of_not_injective hr, zero_mul, zero_div]
        symm; apply Finset.sum_eq_zero; intro σ _
        split_ifs with h
        · exfalso; exact hr (h ▸ σ.injective)
        · rfl
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp
  rw [hsum_perm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  field_simp [hfac]

/-! ## Section 4: Multi-Trace Integrals on `GaugeConfig d N M`, `ℤ_N` Flux Vanishing, and Sewing -/

/-- Product of `SU(N)` holonomy traces `∏_{w ∈ words} Tr(U_w)` across a list of oriented link words. -/
def multiTrace {d N M : ℕ} (U : GaugeConfig d N M)
    (words : List (List (OrientedLink d M))) : ℂ :=
  (words.map fun w => (loopHolonomy U w).1.trace).prod

theorem multiTrace_cons {d N M : ℕ} (U : GaugeConfig d N M)
    (w : List (OrientedLink d M)) (rest : List (List (OrientedLink d M))) :
    multiTrace U (w :: rest) = (loopHolonomy U w).1.trace * multiTrace U rest := rfl

theorem continuous_multiTrace {d N M : ℕ} (words : List (List (OrientedLink d M))) :
    Continuous (fun U : GaugeConfig d N M => multiTrace U words) := by
  induction words with
  | nil =>
    simpa [multiTrace] using
      (continuous_const : Continuous (fun _ : GaugeConfig d N M => (1 : ℂ)))
  | cons w rest ih =>
    have hcons : (fun U : GaugeConfig d N M => multiTrace U (w :: rest)) =
        fun U => (loopHolonomy U w).1.trace * multiTrace U rest := by
      funext U; simp [multiTrace]
    rw [hcons]
    exact ((continuous_loopHolonomy w).subtype_val.matrix_trace).mul ih

/-- `ℤ_N` net winding of an oriented word `w` across link `e₀`. -/
def wordLinkFlux {d M : ℕ} (N : ℕ) [DecidableEq (Link d M)] (e₀ : Link d M)
    (w : List (OrientedLink d M)) : ZMod N :=
  (w.map fun oe => if oe.1 = e₀ then (if oe.2 then (1 : ZMod N) else -1) else 0).sum

/-- Total `ℤ_N` net flux across link `e₀` summed over all words in `words`. -/
def totalLinkFlux {d M : ℕ} (N : ℕ) [DecidableEq (Link d M)] (e₀ : Link d M)
    (words : List (List (OrientedLink d M))) : ZMod N :=
  (words.map (wordLinkFlux N e₀)).sum

private theorem stepHolonomy_centerTwist {d N M : ℕ} [NeZero N] [DecidableEq (Link d M)]
    (e₀ : Link d M) (U : GaugeConfig d N M) (oe : OrientedLink d M) :
    (stepHolonomy (Function.update (1 : GaugeConfig d N M) e₀ (centerPhase N 1) * U) oe).1 =
      centerScalar N (if oe.1 = e₀ then (if oe.2 then (1 : ZMod N) else -1) else 0) •
        (stepHolonomy U oe).1 := by
  rcases oe with ⟨e, b⟩
  by_cases he : e = e₀
  · subst he
    cases b
    · simp only [stepHolonomy, Pi.mul_apply, Function.update_self, Bool.false_eq_true, ↓reduceIte]
      rw [_root_.mul_inv_rev, centerPhase_inv]
      change ((U e)⁻¹).1 * (centerScalar N (-1) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
        centerScalar N (-1) • ((U e)⁻¹).1
      rw [Matrix.mul_smul, Matrix.mul_one]
    · simp only [stepHolonomy, Pi.mul_apply, Function.update_self, ↓reduceIte]
      change (centerScalar N 1 • (1 : Matrix (Fin N) (Fin N) ℂ)) * (U e).1 =
        centerScalar N 1 • (U e).1
      rw [Matrix.smul_mul, Matrix.one_mul]
  · cases b <;>
      simp [stepHolonomy, he, Pi.mul_apply, centerScalar_zero]

private theorem loopHolonomy_centerTwist {d N M : ℕ} [NeZero N] [DecidableEq (Link d M)]
    (e₀ : Link d M) (U : GaugeConfig d N M) (w : List (OrientedLink d M)) :
    (loopHolonomy (Function.update (1 : GaugeConfig d N M) e₀ (centerPhase N 1) * U) w).1 =
      centerScalar N (wordLinkFlux N e₀ w) • (loopHolonomy U w).1 := by
  induction w with
  | nil =>
    simp [loopHolonomy, wordLinkFlux, centerScalar_zero]
  | cons oe rest ih =>
    have hcons : ∀ V : GaugeConfig d N M,
        (loopHolonomy V (oe :: rest)).1 = (stepHolonomy V oe).1 * (loopHolonomy V rest).1 :=
      fun V => by simp [loopHolonomy]
    rw [hcons, hcons, stepHolonomy_centerTwist, ih, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← centerScalar_add]
    simp [wordLinkFlux]

private theorem multiTrace_centerTwist {d N M : ℕ} [NeZero N] [DecidableEq (Link d M)]
    (e₀ : Link d M) (U : GaugeConfig d N M) (words : List (List (OrientedLink d M))) :
    multiTrace (Function.update (1 : GaugeConfig d N M) e₀ (centerPhase N 1) * U) words =
      centerScalar N (totalLinkFlux N e₀ words) * multiTrace U words := by
  induction words with
  | nil =>
    simp [multiTrace, totalLinkFlux, centerScalar_zero]
  | cons w rest ih =>
    rw [multiTrace_cons, multiTrace_cons, loopHolonomy_centerTwist, Matrix.trace_smul,
      smul_eq_mul, ih]
    have htf : totalLinkFlux N e₀ (w :: rest) =
        wordLinkFlux N e₀ w + totalLinkFlux N e₀ rest := by
      simp [totalLinkFlux]
    rw [htf, centerScalar_add]
    ring

/-- **Exact `ℤ_N` Center Link-Twist Vanishing Lemma**:
If any link `e₀ : Link d M` carries non-zero `ℤ_N` net flux `totalLinkFlux N e₀ words ≠ 0`, then
`∫ U, multiTrace U words ∂(configHaar d N M) = 0`. -/
theorem integral_multiTrace_eq_zero_of_flux_ne_zero {d N M : ℕ} [NeZero N] [NeZero M]
    (e₀ : Link d M) (words : List (List (OrientedLink d M)))
    (hflux : totalLinkFlux N e₀ words ≠ 0) :
    (∫ U : GaugeConfig d N M, multiTrace U words ∂(configHaar d N M)) = 0 := by
  classical
  set I : ℂ := ∫ U : GaugeConfig d N M, multiTrace U words ∂(configHaar d N M)
  let Z : GaugeConfig d N M := Function.update (1 : GaugeConfig d N M) e₀ (centerPhase N 1)
  have hshift : (∫ U : GaugeConfig d N M, multiTrace (Z * U) words ∂(configHaar d N M)) = I :=
    integral_mul_left_eq_self (fun U : GaugeConfig d N M => multiTrace U words) Z
  dsimp only [Z] at hshift
  simp_rw [multiTrace_centerTwist e₀ _ words] at hshift
  rw [integral_const_mul] at hshift
  have hne : centerScalar N (totalLinkFlux N e₀ words) - 1 ≠ 0 :=
    sub_ne_zero.mpr (centerScalar_zmod_pow_ne_one hflux)
  have hmul : (centerScalar N (totalLinkFlux N e₀ words) - 1) * I = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Single-link conditional Fubini decomposition on `configHaar d N M`. -/
theorem integral_configHaar_eq_integral_update (d N M : ℕ) [NeZero M] (e₀ : Link d M)
    {F : GaugeConfig d N M → ℂ} (hF : Continuous F) :
    (∫ U : GaugeConfig d N M, F U ∂(configHaar d N M)) =
      ∫ U : GaugeConfig d N M,
        (∫ g : SUN N, F (Function.update U e₀ g) ∂(sunHaar N)) ∂(configHaar d N M) := by
  classical
  have : CompactSpace (GaugeConfig d N M) := Pi.compactSpace
  let SingleSub := { e : Link d M // e = e₀ }
  let RestSub := { e : Link d M // ¬(e = e₀) }
  let _ : Unique SingleSub :=
    { default := ⟨e₀, rfl⟩
      uniq := fun ⟨_, h⟩ => Subtype.ext h }
  let μS : Measure (SingleSub → SUN N) := Measure.pi fun _ => sunHaar N
  let μR : Measure (RestSub → SUN N) := Measure.pi fun _ => sunHaar N
  have : IsProbabilityMeasure μS := by dsimp only [μS]; infer_instance
  have : IsProbabilityMeasure μR := by dsimp only [μR]; infer_instance
  let eSplit : GaugeConfig d N M ≃ᵐ ((SingleSub → SUN N) × (RestSub → SUN N)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link d M => SUN N) (· = e₀)
  have hmp : MeasurePreserving eSplit (configHaar d N M) (μS.prod μR) := by
    dsimp only [configHaar, eSplit, μS, μR]
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : Link d M => sunHaar N) (· = e₀)
  have hmp_uniq : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : SingleSub => SUN N))
      μS (sunHaar N) :=
    measurePreserving_piUnique (fun _ : SingleSub => sunHaar N)
  have hsymm_eq : ∀ (uS : SingleSub → SUN N) (uR : RestSub → SUN N),
      eSplit.symm (uS, uR) =
        Function.update (eSplit.symm (fun _ => 1, uR)) e₀ (uS ⟨e₀, rfl⟩) := by
    intro uS uR
    funext e
    by_cases he : e = e₀
    · subst he
      rw [Function.update_self]
      change (Equiv.piEquivPiSubtypeProd (· = e) (fun _ : Link d M => SUN N)).symm (uS, uR) e =
        uS ⟨e, rfl⟩
      simp [Equiv.piEquivPiSubtypeProd_symm_apply]
    · rw [Function.update_of_ne he]
      change (Equiv.piEquivPiSubtypeProd (· = e₀) (fun _ : Link d M => SUN N)).symm (uS, uR) e =
        (Equiv.piEquivPiSubtypeProd (· = e₀) (fun _ : Link d M => SUN N)).symm (fun _ => 1, uR) e
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, he]
  have hsymm_cont : Continuous eSplit.symm := by
    refine continuous_pi fun e => ?_
    by_cases he : e = e₀
    · let es : SingleSub := ⟨e, he⟩
      have hfn : (fun q : (SingleSub → SUN N) × (RestSub → SUN N) => eSplit.symm q e) =
          fun q => q.1 es := by
        funext q
        change (Equiv.piEquivPiSubtypeProd (· = e₀) (fun _ : Link d M => SUN N)).symm q e = q.1 es
        simp [Equiv.piEquivPiSubtypeProd_symm_apply, he, es]
      rw [hfn]; exact (continuous_apply es).comp continuous_fst
    · let er : RestSub := ⟨e, he⟩
      have hfn : (fun q : (SingleSub → SUN N) × (RestSub → SUN N) => eSplit.symm q e) =
          fun q => q.2 er := by
        funext q
        change (Equiv.piEquivPiSubtypeProd (· = e₀) (fun _ : Link d M => SUN N)).symm q e = q.2 er
        simp [Equiv.piEquivPiSubtypeProd_symm_apply, he, er]
      rw [hfn]; exact (continuous_apply er).comp continuous_snd
  have hupd_pair_cont :
      Continuous (fun p : GaugeConfig d N M × SUN N => Function.update p.1 e₀ p.2) := by
    refine continuous_pi fun e => ?_
    by_cases he : e = e₀
    · subst he
      have hfn : (fun p : GaugeConfig d N M × SUN N => Function.update p.1 e p.2 e) = Prod.snd := by
        funext p; simp
      rw [hfn]; exact continuous_snd
    · have hfn : (fun p : GaugeConfig d N M × SUN N => Function.update p.1 e₀ p.2 e) =
          fun p => p.1 e := by
        funext p; simp [he]
      rw [hfn]; exact (continuous_apply e).comp continuous_fst
  let G : GaugeConfig d N M → ℂ := fun U => ∫ g : SUN N, F (Function.update U e₀ g) ∂(sunHaar N)
  have hG_cont : Continuous G := by
    have hc := continuous_parametric_integral_of_continuous
      (μ := sunHaar N)
      (f := fun (U : GaugeConfig d N M) (g : SUN N) => F (Function.update U e₀ g))
      (hF.comp hupd_pair_cont) (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  rw [← hmp.symm.integral_comp' F, ← hmp.symm.integral_comp' G]
  have hintF : Integrable (fun q => F (eSplit.symm q)) (μS.prod μR) :=
    (hF.comp hsymm_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintG : Integrable (fun q => G (eSplit.symm q)) (μS.prod μR) :=
    (hG_cont.comp hsymm_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hintF, MeasureTheory.integral_prod_symm _ hintG]
  refine integral_congr_ae (Filter.Eventually.of_forall fun uR => ?_)
  have hG_const : ∀ uS : SingleSub → SUN N,
      G (eSplit.symm (uS, uR)) = G (eSplit.symm (fun _ => 1, uR)) := by
    intro uS
    dsimp only [G]
    rw [hsymm_eq uS uR]
    congr 1; funext g
    rw [Function.update_idem]
  simp_rw [hG_const]
  rw [integral_const, probReal_univ, one_smul]
  dsimp only [G]
  have hfn : (fun uS : SingleSub → SUN N => F (eSplit.symm (uS, uR))) =
      fun uS =>
        F (Function.update (eSplit.symm (fun _ => 1, uR)) e₀
          (MeasurableEquiv.piUnique (fun _ : SingleSub => SUN N) uS)) := by
    funext uS
    rw [hsymm_eq uS uR]
    rfl
  rw [hfn]
  exact hmp_uniq.integral_comp'
    (fun g : SUN N => F (Function.update (eSplit.symm (fun _ => 1, uR)) e₀ g))

theorem loopHolonomy_append {d N M : ℕ} (U : GaugeConfig d N M)
    (w₁ w₂ : List (OrientedLink d M)) :
    loopHolonomy U (w₁ ++ w₂) = loopHolonomy U w₁ * loopHolonomy U w₂ := by
  simp [loopHolonomy, List.map_append, List.prod_append]

theorem loopHolonomy_update_of_not_mem {d N M : ℕ} (U : GaugeConfig d N M)
    (e₀ : Link d M) (g : SUN N) {w : List (OrientedLink d M)}
    (hw : e₀ ∉ w.map Prod.fst) :
    loopHolonomy (Function.update U e₀ g) w = loopHolonomy U w := by
  induction w with
  | nil => rfl
  | cons oe rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hw
    have hstep : stepHolonomy (Function.update U e₀ g) oe = stepHolonomy U oe := by
      rcases oe with ⟨e, b⟩
      have hne : e ≠ e₀ := Ne.symm hw.1
      cases b <;> simp [stepHolonomy, Function.update_of_ne hne]
    simp only [loopHolonomy, List.map_cons, List.prod_cons, hstep]
    exact congrArg (stepHolonomy U oe * ·) (ih hw.2)

theorem multiTrace_update_of_not_mem {d N M : ℕ} (U : GaugeConfig d N M)
    (e₀ : Link d M) (g : SUN N) {words : List (List (OrientedLink d M))}
    (hwords : ∀ w ∈ words, e₀ ∉ w.map Prod.fst) :
    multiTrace (Function.update U e₀ g) words = multiTrace U words := by
  induction words with
  | nil => rfl
  | cons w rest ih =>
    rw [multiTrace_cons, multiTrace_cons,
      loopHolonomy_update_of_not_mem U e₀ g (hwords w List.mem_cons_self),
      ih (fun w' hw' => hwords w' (List.mem_cons_of_mem w hw'))]

/-- **Multi-Trace Merge Rule (`SU(N)`)**: integrating out a link `e₀` occurring once as
`(e₀, true)` at the end of `A` and once as `(e₀, false)` at the start of `B` sews the two traces
with factor `1 / N`. -/
theorem integral_multiTrace_merge {d N M : ℕ} [NeZero N] [NeZero M] (e₀ : Link d M)
    (A B : List (OrientedLink d M)) (rest : List (List (OrientedLink d M)))
    (hA : e₀ ∉ A.map Prod.fst) (hB : e₀ ∉ B.map Prod.fst)
    (hrest : ∀ w ∈ rest, e₀ ∉ w.map Prod.fst) :
    (∫ U : GaugeConfig d N M,
        multiTrace U ((A ++ [(e₀, true)]) :: ((e₀, false) :: B) :: rest) ∂(configHaar d N M)) =
      (1 / (N : ℂ)) *
        ∫ U : GaugeConfig d N M, multiTrace U ((A ++ B) :: rest) ∂(configHaar d N M) := by
  rw [integral_configHaar_eq_integral_update d N M e₀ (continuous_multiTrace _),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have hpt : ∀ g : SUN N,
      multiTrace (Function.update U e₀ g) ((A ++ [(e₀, true)]) :: ((e₀, false) :: B) :: rest) =
        multiTrace U rest *
          (((loopHolonomy U A).1 * g.1).trace * ((g⁻¹).1 * (loopHolonomy U B).1).trace) := by
    intro g
    rw [multiTrace_cons, multiTrace_cons, multiTrace_update_of_not_mem U e₀ g hrest]
    have hw1 : loopHolonomy (Function.update U e₀ g) (A ++ [(e₀, true)]) =
        loopHolonomy U A * g := by
      rw [loopHolonomy_append, loopHolonomy_update_of_not_mem U e₀ g hA]
      simp [loopHolonomy, stepHolonomy]
    have hw2 : loopHolonomy (Function.update U e₀ g) ((e₀, false) :: B) =
        g⁻¹ * loopHolonomy U B := by
      change stepHolonomy (Function.update U e₀ g) (e₀, false) *
          loopHolonomy (Function.update U e₀ g) B = _
      rw [loopHolonomy_update_of_not_mem U e₀ g hB]
      simp [stepHolonomy]
    rw [hw1, hw2]
    change ((loopHolonomy U A).1 * g.1).trace *
        (((g⁻¹).1 * (loopHolonomy U B).1).trace * multiTrace U rest) = _
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_sun_trace_mul_trace_inv, multiTrace_cons, loopHolonomy_append]
  change multiTrace U rest * ((1 / (N : ℂ)) * ((loopHolonomy U A).1 * (loopHolonomy U B).1).trace) =
    (1 / (N : ℂ)) * (((loopHolonomy U A).1 * (loopHolonomy U B).1).trace * multiTrace U rest)
  ring

/-- **Multi-Trace Split Rule (`SU(N)`)**: integrating out a link `e₀` occurring once as
`(e₀, true)` and once as `(e₀, false)` inside a single word `A ++ [(e₀, true)] ++ B ++ [(e₀, false)]`
splits the trace into `Tr(U_A) * Tr(U_B)` with factor `1 / N`. -/
theorem integral_multiTrace_split {d N M : ℕ} [NeZero N] [NeZero M] (e₀ : Link d M)
    (A B : List (OrientedLink d M)) (rest : List (List (OrientedLink d M)))
    (hA : e₀ ∉ A.map Prod.fst) (hB : e₀ ∉ B.map Prod.fst)
    (hrest : ∀ w ∈ rest, e₀ ∉ w.map Prod.fst) :
    (∫ U : GaugeConfig d N M,
        multiTrace U ((A ++ [(e₀, true)] ++ B ++ [(e₀, false)]) :: rest) ∂(configHaar d N M)) =
      (1 / (N : ℂ)) *
        ∫ U : GaugeConfig d N M, multiTrace U (A :: B :: rest) ∂(configHaar d N M) := by
  rw [integral_configHaar_eq_integral_update d N M e₀ (continuous_multiTrace _),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have hpt : ∀ g : SUN N,
      multiTrace (Function.update U e₀ g)
          ((A ++ [(e₀, true)] ++ B ++ [(e₀, false)]) :: rest) =
        multiTrace U rest *
          ((loopHolonomy U A).1 * g.1 * (loopHolonomy U B).1 * (g⁻¹).1).trace := by
    intro g
    rw [multiTrace_cons, multiTrace_update_of_not_mem U e₀ g hrest]
    have hw : loopHolonomy (Function.update U e₀ g)
        (A ++ [(e₀, true)] ++ B ++ [(e₀, false)]) =
        loopHolonomy U A * g * loopHolonomy U B * g⁻¹ := by
      rw [loopHolonomy_append, loopHolonomy_append, loopHolonomy_append,
        loopHolonomy_update_of_not_mem U e₀ g hA,
        loopHolonomy_update_of_not_mem U e₀ g hB]
      simp [loopHolonomy, stepHolonomy]
    rw [hw]
    change ((loopHolonomy U A).1 * g.1 * (loopHolonomy U B).1 * (g⁻¹).1).trace *
        multiTrace U rest = _
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_sun_trace_conj, multiTrace_cons, multiTrace_cons]
  ring

/-- **All-Rank Final Seam-Loop Evaluation (`N ≥ 2`)**: for any word `w₀ = (e₀, b₀) :: tail` whose
head link `e₀` does not recur in `tail`,
`∫ U, Tr(U_{w₀ ++ w₀}) * Tr(U_{w₀})^(N - 2) ∂(configHaar d N M) = -1`. -/
theorem integral_multiTrace_seam_transposition {d N M : ℕ} (hN : 2 ≤ N) [NeZero M]
    (e₀ : Link d M) (b₀ : Bool) (tail : List (OrientedLink d M))
    (htail : e₀ ∉ tail.map Prod.fst) :
    (∫ U : GaugeConfig d N M,
        multiTrace U (((((e₀, b₀) :: tail) ++ ((e₀, b₀) :: tail))) ::
          List.replicate (N - 2) ((e₀, b₀) :: tail))
          ∂(configHaar d N M)) = (-1 : ℂ) := by
  rw [integral_configHaar_eq_integral_update d N M e₀ (continuous_multiTrace _)]
  have hrep : ∀ (V : GaugeConfig d N M) (k : ℕ) (w : List (OrientedLink d M)),
      multiTrace V (List.replicate k w) = ((loopHolonomy V w).1.trace) ^ k := by
    intro V k w
    induction k with
    | zero => simp [multiTrace]
    | succ k ih => rw [List.replicate_succ, multiTrace_cons, ih, pow_succ']
  have hinner : ∀ U : GaugeConfig d N M,
      (∫ g : SUN N,
        multiTrace (Function.update U e₀ g)
          ((((e₀, b₀) :: tail) ++ ((e₀, b₀) :: tail)) ::
            List.replicate (N - 2) ((e₀, b₀) :: tail)) ∂(sunHaar N)) =
        (-1 : ℂ) := by
    intro U
    set T : SUN N := loopHolonomy U tail
    have hpt : ∀ g : SUN N,
        multiTrace (Function.update U e₀ g)
          ((((e₀, b₀) :: tail) ++ ((e₀, b₀) :: tail)) ::
            List.replicate (N - 2) ((e₀, b₀) :: tail)) =
        let X : SUN N := (if b₀ then g else g⁻¹) * T
        (X.1 * X.1).trace * X.1.trace ^ (N - 2) := by
      intro g
      rw [multiTrace_cons, hrep]
      have hw : loopHolonomy (Function.update U e₀ g) ((e₀, b₀) :: tail) =
          (if b₀ then g else g⁻¹) * T := by
        change stepHolonomy (Function.update U e₀ g) (e₀, b₀) *
            loopHolonomy (Function.update U e₀ g) tail = _
        rw [loopHolonomy_update_of_not_mem U e₀ g htail]
        cases b₀ <;> simp [stepHolonomy, T]
      rw [loopHolonomy_append, hw]
      rfl
    simp_rw [hpt]
    let f0 : SUN N → ℂ := fun X => (X.1 * X.1).trace * X.1.trace ^ (N - 2)
    cases b₀
    · change (∫ g : SUN N, f0 (g⁻¹ * T) ∂(sunHaar N)) = -1
      have hinv := MeasureTheory.integral_inv_eq_self (fun g : SUN N => f0 (g * T)) (sunHaar N)
      rw [hinv, integral_mul_right_eq_self f0 T]
      exact integral_sun_trace_sq_mul_trace_pow hN
    · change (∫ g : SUN N, f0 (g * T) ∂(sunHaar N)) = -1
      rw [integral_mul_right_eq_self f0 T]
      exact integral_sun_trace_sq_mul_trace_pow hN
  simp_rw [hinner]
  simp [Measure.real, measure_univ]

end TruthMines.YangMillsSUNGriffiths
