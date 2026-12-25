module

public import TruthMines.Results.RMQuarticDivisibility.ExteriorBridge

/-!
# Degree-Four Local Ramified-Prime Lattice Divisibility (Saller Theorem 5.6 Across All Lattices)

This module proves Saller's Theorem 5.6 (`DOI: 10.5281/zenodo.23682740`, Section 5, p. 29) in
normalized degree-four invariant form `D(C) ∈ d_F ℤ` across **all** real quadratic fields `F`,
**all** nondegenerate `F`-bilinear alternating forms `E` on `F⁴`, and **all** full `ℤ`-lattices
`Λ ⊂ F⁴` (with no `𝓞_F`-stability, order-stability, or local-splitting hypothesis):

1. Elementary unimodular integer column echelon reduction `exists_unimodular_lower_tri` over `ℚ`
   via `Int.gcd_eq_gcd_ab` (`det U = 1`).
2. At each ramified prime `p ∣ d_F`, two-stage minimum-valuation pairing selection
   (`e₁, f₁ ∈ Λ` with `s = E(e₁, f₁)` minimizing `v_p(N(E(b_i, b_j)))`, unimodular reduction to
   `K = Λ ∩ A⊥`, and `e₂, f₂ ∈ K` with `t = E(e₂, f₂)` minimizing `v_p(N(E(k_a, k_b)))`), applying
   `ramified_prime_coord_isPIntegral` so both lower-triangular echelon coordinate matrices
   `N_A` (`4 × 8`) and `N_B` (`4 × 4`) have `p`-integral entries.
3. Exact polynomial factorization `(D_z : ℚ) / (d_F : ℚ) = N_A 2 2 * N_A 3 3 * N_B 2 2 * N_B 3 3 * P_Z.det`,
   where `P_Z : Matrix (Fin 2) (Fin 2) ℤ` evaluates `C.degreeForm L 2` on `(u_i, f₁, w_j, f₂) ∈ Λ⁴`,
   establishing `IsPIntegral p ((D_z : ℚ) / (d_F : ℚ))` at every `p ∣ d_F`, and concluding
   `d_F ∣ D_z` via `int_dvd_of_ramified_primes_isPIntegral`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.RMQuarticDivisibility

open scoped BigOperators Matrix

/-! ### Part 1: Elementary Unimodular Column Reduction (`SL_n(ℤ)`) and Upper-Triangular Determinants -/

section UnimodularColumnReduction

/-- Determinant of an upper-triangular matrix (`j < i → M i j = 0`) equals the diagonal product. -/
lemma det_of_upper_tri {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (h : ∀ i j : Fin n, j < i → M i j = 0) :
    M.det = ∏ i : Fin n, M i i := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.prod_univ_succ]
      have htail : ∑ k : Fin m,
          (-1 : ℚ) ^ (k.succ : ℕ) * M k.succ 0 *
            (M.submatrix k.succ.succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero (fun k _ => ?_)
        rw [h k.succ 0 (Fin.succ_pos k), mul_zero, zero_mul]
      rw [htail, add_zero]
      have hsub : (M.submatrix Fin.succ Fin.succ).det =
          ∏ k : Fin m, M k.succ k.succ := by
        refine ih _ (fun a b hab => ?_)
        simp only [Matrix.submatrix_apply]
        exact h a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab)
      simp [Fin.succAbove_zero, hsub]

/-- Block-diagonal lift `1 ⊞ U₁` on `Fin (k + 1)`. -/
def liftSuccZ {k : ℕ} (U₁ : Matrix (Fin k) (Fin k) ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (fun j => U₁ i j)))

lemma liftSuccZ_det {k : ℕ} (U₁ : Matrix (Fin k) (Fin k) ℤ) :
    (liftSuccZ U₁).det = U₁.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h0 : liftSuccZ U₁ 0 0 = 1 := rfl
  have htail : ∑ j : Fin k,
      (-1 : ℤ) ^ (j.succ : ℕ) * liftSuccZ U₁ 0 j.succ *
        ((liftSuccZ U₁).submatrix Fin.succ j.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hz : liftSuccZ U₁ 0 j.succ = 0 := rfl
    rw [hz, mul_zero, zero_mul]
  have hsub : (liftSuccZ U₁).submatrix Fin.succ (0 : Fin (k + 1)).succAbove = U₁ := by
    ext i j
    simp [liftSuccZ, Fin.succAbove_zero]
  rw [htail, add_zero, h0, hsub]
  simp

/-- Top-left `2 × 2` lift `U₂ ⊞ 1` on `Fin (k + 2)`. -/
def liftTop2Z (k : ℕ) (U₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
  Matrix.of
    (Fin.cases
      (Fin.cases (U₂ 0 0) (Fin.cases (U₂ 0 1) (fun _ => 0)))
      (Fin.cases
        (Fin.cases (U₂ 1 0) (Fin.cases (U₂ 1 1) (fun _ => 0)))
        (fun i => Fin.cases 0 (Fin.cases 0 (fun j => if i = j then 1 else 0)))))

lemma liftTop2Z_det (k : ℕ) (U₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    (liftTop2Z k U₂).det = U₂.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∑ j : Fin k,
      (-1 : ℤ) ^ (j.succ.succ : ℕ) * liftTop2Z k U₂ 0 j.succ.succ *
        ((liftTop2Z k U₂).submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hz : liftTop2Z k U₂ 0 j.succ.succ = 0 := rfl
    rw [hz, mul_zero, zero_mul]
  rw [hrest, add_zero]
  let M₀ := (liftTop2Z k U₂).submatrix Fin.succ (0 : Fin (k + 2)).succAbove
  let M₁ := (liftTop2Z k U₂).submatrix Fin.succ (1 : Fin (k + 2)).succAbove
  have hM₀ : M₀.det = U₂ 1 1 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have htail : ∑ j : Fin k,
        (-1 : ℤ) ^ (j.succ : ℕ) * M₀ 0 j.succ * (M₀.submatrix Fin.succ j.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hz : M₀ 0 j.succ = 0 := by
        dsimp only [M₀, Matrix.submatrix_apply, liftTop2Z, Matrix.of_apply]
        rw [Fin.succAbove_zero]
        rfl
      rw [hz, mul_zero, zero_mul]
    have hsub1 : M₀.submatrix Fin.succ (0 : Fin (k + 1)).succAbove = 1 := by
      ext i j
      dsimp only [M₀, Matrix.submatrix_apply, liftTop2Z, Matrix.of_apply]
      rw [Fin.succAbove_zero, Fin.succAbove_zero]
      simp [Matrix.one_apply]
    have h00 : M₀ 0 0 = U₂ 1 1 := by
      dsimp only [M₀, Matrix.submatrix_apply, liftTop2Z, Matrix.of_apply]
      rw [Fin.succAbove_zero]
      rfl
    rw [htail, add_zero, hsub1, Matrix.det_one, h00]
    simp
  have hM₁ : M₁.det = U₂ 1 0 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h1_above_0 : (1 : Fin (k + 2)).succAbove 0 = 0 := by
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · exact Fin.zero_lt_one
    have h1_above_succ : ∀ j : Fin k, (1 : Fin (k + 2)).succAbove j.succ = j.succ.succ := by
      intro j
      rw [Fin.succAbove_of_le_castSucc]
      exact Fin.le_iff_val_le_val.mpr (by simp)
    have htail : ∑ j : Fin k,
        (-1 : ℤ) ^ (j.succ : ℕ) * M₁ 0 j.succ * (M₁.submatrix Fin.succ j.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hz : M₁ 0 j.succ = 0 := by
        dsimp only [M₁, Matrix.submatrix_apply, liftTop2Z, Matrix.of_apply]
        rw [h1_above_succ]
        rfl
      rw [hz, mul_zero, zero_mul]
    have hsub1 : M₁.submatrix Fin.succ (0 : Fin (k + 1)).succAbove = 1 := by
      ext i j
      dsimp only [M₁, Matrix.submatrix_apply, liftTop2Z, Matrix.of_apply]
      rw [Fin.succAbove_zero, h1_above_succ]
      simp [Matrix.one_apply]
    have h00 : M₁ 0 0 = U₂ 1 0 := by
      dsimp only [M₁, Matrix.submatrix_apply, liftTop2Z, Matrix.of_apply]
      rw [h1_above_0]
      rfl
    rw [htail, add_zero, hsub1, Matrix.det_one, h00]
    simp
  change (-1 : ℤ) ^ (0 : ℕ) * liftTop2Z k U₂ 0 0 * M₀.det +
      (-1 : ℤ) ^ ((1 : Fin (k + 2)) : ℕ) * liftTop2Z k U₂ 0 1 * M₁.det = U₂.det
  rw [hM₀, hM₁, Matrix.det_fin_two]
  have h00 : liftTop2Z k U₂ 0 0 = U₂ 0 0 := rfl
  have h1_eq : (1 : Fin (k + 2)) = (0 : Fin (k + 1)).succ := by ext; simp
  have h01 : liftTop2Z k U₂ 0 1 = U₂ 0 1 := by rw [h1_eq]; rfl
  have hone : ((1 : Fin (k + 2)) : ℕ) = 1 := by simp
  rw [h00, h01, hone]
  ring

/-- Bézout `SL₂(ℤ)` column reduction clearing slot `1` of `(a₀, a₁) : ℤ × ℤ`. -/
lemma exists_sl2_clear_pair (a₀ a₁ : ℤ) :
    ∃ U₂ : Matrix (Fin 2) (Fin 2) ℤ, U₂.det = 1 ∧ a₀ * U₂ 0 1 + a₁ * U₂ 1 1 = 0 := by
  by_cases h0 : a₀ = 0 ∧ a₁ = 0
  · refine ⟨1, Matrix.det_one, ?_⟩
    simp [h0.1, h0.2]
  · let g : ℤ := (Int.gcd a₀ a₁ : ℤ)
    have hg_ne : g ≠ 0 := by
      dsimp [g]
      have hpos : 0 < Int.gcd a₀ a₁ := Int.gcd_pos_iff.mpr (by tauto)
      omega
    have hd0 : g ∣ a₀ := Int.gcd_dvd_left a₀ a₁
    have hd1 : g ∣ a₁ := Int.gcd_dvd_right a₀ a₁
    rcases hd0 with ⟨c₀, hc₀⟩
    rcases hd1 with ⟨c₁, hc₁⟩
    let x : ℤ := Int.gcdA a₀ a₁
    let y : ℤ := Int.gcdB a₀ a₁
    have hbez : g = a₀ * x + a₁ * y := Int.gcd_eq_gcd_ab a₀ a₁
    have hbez1 : c₀ * x + c₁ * y = 1 := by
      apply mul_left_cancel₀ hg_ne
      calc g * (c₀ * x + c₁ * y) = (g * c₀) * x + (g * c₁) * y := by ring
        _ = a₀ * x + a₁ * y := by rw [← hc₀, ← hc₁]
        _ = g * 1 := by rw [← hbez, mul_one]
    refine ⟨!![x, -c₁; y, c₀], ?_, ?_⟩
    · rw [Matrix.det_fin_two]
      simp
      linarith
    · simp [hc₀, hc₁]
      ring

/-- Every integer row `a : Fin (k + 1) → ℤ` can be cleared beyond index `0` by `U ∈ SL_{k+1}(ℤ)`. -/
lemma exists_unimodular_clear_int_row :
    ∀ (k : ℕ) (a : Fin (k + 1) → ℤ),
      ∃ U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ,
        U.det = 1 ∧ ∀ j : Fin (k + 1), j ≠ 0 → ∑ i : Fin (k + 1), a i * U i j = 0
  | 0, _ =>
      ⟨1, Matrix.det_one, fun j hj => False.elim (hj (Fin.eq_zero j))⟩
  | k + 1, a => by
      obtain ⟨U₁, hU₁_det, hU₁_clear⟩ :=
        exists_unimodular_clear_int_row k (fun i : Fin (k + 1) => a i.succ)
      let L₁ := liftSuccZ U₁
      let a' : Fin (k + 2) → ℤ := fun col => ∑ i : Fin (k + 2), a i * L₁ i col
      have ha'0 : a' 0 = a 0 := by
        dsimp [a', L₁, liftSuccZ]
        rw [Fin.sum_univ_succ]
        simp
      have ha'_ge2 : ∀ t : Fin k, a' t.succ.succ = 0 := by
        intro t
        dsimp [a', L₁, liftSuccZ]
        rw [Fin.sum_univ_succ]
        simpa using hU₁_clear t.succ (Fin.succ_ne_zero t)
      obtain ⟨U₂, hU₂_det, hU₂_clear⟩ := exists_sl2_clear_pair (a' 0) (a' 1)
      let L₂ := liftTop2Z k U₂
      refine ⟨L₁ * L₂, ?_, ?_⟩
      · rw [Matrix.det_mul, liftSuccZ_det, liftTop2Z_det, hU₁_det, hU₂_det, one_mul]
      · intro j hj
        have hassoc : (∑ i : Fin (k + 2), a i * (L₁ * L₂) i j) =
            ∑ m : Fin (k + 2), a' m * L₂ m j := by
          dsimp [a']
          simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun m _ =>
            Finset.sum_congr rfl (fun i _ => by ring))
        rw [hassoc, Fin.sum_univ_succ, Fin.sum_univ_succ]
        refine Fin.cases (fun h0 => False.elim (h0 rfl)) (fun j' _ => ?_) j hj
        refine Fin.cases ?_ (fun t => ?_) j'
        · have htail : ∑ s : Fin k, a' s.succ.succ * L₂ s.succ.succ 1 = 0 :=
            Finset.sum_eq_zero (fun s _ => by rw [ha'_ge2 s, zero_mul])
          have h01 : L₂ 0 1 = U₂ 0 1 := rfl
          have h11 : L₂ 1 1 = U₂ 1 1 := rfl
          change a' 0 * L₂ 0 1 + (a' 1 * L₂ 1 1 + ∑ s : Fin k, a' s.succ.succ * L₂ s.succ.succ 1) = 0
          rw [htail, add_zero, h01, h11, hU₂_clear]
        · have h0 : L₂ 0 t.succ.succ = 0 := rfl
          have h1 : L₂ 1 t.succ.succ = 0 := rfl
          have htail : ∑ s : Fin k, a' s.succ.succ * L₂ s.succ.succ t.succ.succ = 0 :=
            Finset.sum_eq_zero (fun s _ => by rw [ha'_ge2 s, zero_mul])
          change a' 0 * L₂ 0 t.succ.succ +
              (a' 1 * L₂ 1 t.succ.succ + ∑ s : Fin k, a' s.succ.succ * L₂ s.succ.succ t.succ.succ) = 0
          rw [h0, h1, htail]
          ring

/-- Every rational row `q : Fin (k + 1) → ℚ` can be cleared beyond index `0` by `U ∈ SL_{k+1}(ℤ)`. -/
lemma exists_unimodular_clear_rat_row (k : ℕ) (q : Fin (k + 1) → ℚ) :
    ∃ U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ,
      U.det = 1 ∧ ∀ j : Fin (k + 1), j ≠ 0 → ∑ i : Fin (k + 1), q i * (U i j : ℚ) = 0 := by
  let D : ℕ := ∏ i : Fin (k + 1), (q i).den
  have hD_ne : (D : ℚ) ≠ 0 := by
    exact_mod_cast Finset.prod_ne_zero_iff.mpr (fun i _ => (q i).den_nz)
  have hint_Dq : ∀ i : Fin (k + 1), ∃ a : ℤ, (D : ℚ) * q i = (a : ℚ) := by
    intro i
    have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rcases hdvd with ⟨m, hm⟩
    refine ⟨(m : ℤ) * (q i).num, ?_⟩
    rw [hm]
    push_cast
    have hmul : ((q i).den : ℚ) * q i = ((q i).num : ℚ) := by
      rw [mul_comm]; exact Rat.mul_den_eq_num (q i)
    calc (((q i).den : ℚ) * (m : ℚ)) * q i = (m : ℚ) * (((q i).den : ℚ) * q i) := by ring
      _ = (m : ℚ) * ((q i).num : ℚ) := by rw [hmul]
  choose a ha using hint_Dq
  obtain ⟨U, hU_det, hU_clear⟩ := exists_unimodular_clear_int_row k a
  refine ⟨U, hU_det, fun j hj => ?_⟩
  apply mul_left_cancel₀ hD_ne
  rw [mul_zero, Finset.mul_sum]
  have hrw : ∀ i : Fin (k + 1), (D : ℚ) * (q i * (U i j : ℚ)) = ((a i * U i j : ℤ) : ℚ) := by
    intro i
    rw [← mul_assoc, ha i]
    push_cast; rfl
  simp_rw [hrw, ← Int.cast_sum]
  exact_mod_cast hU_clear j hj

/-- **Unimodular Column Echelon Reduction (`SL_n(ℤ)`)**: for any `m ≤ n` and any `m × n` rational
matrix `Φ`, there exists `U ∈ SL_n(ℤ)` (`U.det = 1`) such that `Φ * U` is lower-triangular
(`r.val < c.val → (Φ * U.map Int.cast) r c = 0`). -/
theorem exists_unimodular_lower_tri :
    ∀ {m n : ℕ}, m ≤ n → ∀ Φ : Matrix (Fin m) (Fin n) ℚ,
      ∃ U : Matrix (Fin n) (Fin n) ℤ,
        U.det = 1 ∧
        ∀ (r : Fin m) (c : Fin n), r.val < c.val →
          (Φ * U.map (Int.cast : ℤ → ℚ)) r c = 0
  | 0, _, _, _ => ⟨1, Matrix.det_one, fun r => Fin.elim0 r⟩
  | m + 1, 0, hmn, _ => False.elim (Nat.not_succ_le_zero m hmn)
  | m + 1, k + 1, hmn, Φ => by
      obtain ⟨U₀, hU₀_det, hU₀_clear⟩ := exists_unimodular_clear_rat_row k (fun i => Φ 0 i)
      let Φ' : Matrix (Fin (m + 1)) (Fin (k + 1)) ℚ := Φ * U₀.map Int.cast
      let Φ_sub : Matrix (Fin m) (Fin k) ℚ := Matrix.of fun r c => Φ' r.succ c.succ
      obtain ⟨U₁, hU₁_det, hU₁_tri⟩ :=
        exists_unimodular_lower_tri (Nat.le_of_succ_le_succ hmn) Φ_sub
      let L₁ := liftSuccZ U₁
      have hmap_mul : (U₀ * L₁).map (Int.cast : ℤ → ℚ) = U₀.map Int.cast * L₁.map Int.cast := by
        ext i j; simp [Matrix.mul_apply]
      refine ⟨U₀ * L₁, ?_, ?_⟩
      · rw [Matrix.det_mul, hU₀_det, liftSuccZ_det, hU₁_det, one_mul]
      · intro r c hrc
        rw [hmap_mul, ← Matrix.mul_assoc]
        change (Φ' * L₁.map (Int.cast : ℤ → ℚ)) r c = 0
        refine Fin.cases ?_ (fun r' => ?_) r hrc
        · refine Fin.cases (fun h => False.elim (Nat.lt_irrefl 0 h)) (fun c' _ => ?_) c
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          have h0 : L₁.map (Int.cast : ℤ → ℚ) 0 c'.succ = 0 := by simp [L₁, liftSuccZ]
          rw [h0, mul_zero, zero_add]
          refine Finset.sum_eq_zero (fun j _ => ?_)
          have hΦ'0 : Φ' 0 j.succ = 0 := by
            simpa [Φ', Matrix.mul_apply] using hU₀_clear j.succ (Fin.succ_ne_zero j)
          rw [hΦ'0, zero_mul]
        · refine Fin.cases (fun h => False.elim (Nat.not_lt_zero _ h)) (fun c' hlt => ?_) c
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          have h0 : L₁.map (Int.cast : ℤ → ℚ) 0 c'.succ = 0 := by simp [L₁, liftSuccZ]
          rw [h0, mul_zero, zero_add]
          have hsub_eq : (∑ j : Fin k, Φ' r'.succ j.succ * L₁.map (Int.cast : ℤ → ℚ) j.succ c'.succ) =
              (Φ_sub * U₁.map (Int.cast : ℤ → ℚ)) r' c' := by
            rw [Matrix.mul_apply]
            rfl
          rw [hsub_eq]
          exact hU₁_tri r' c' (Nat.lt_of_succ_lt_succ hlt)

end UnimodularColumnReduction

/-! ### Part 2: Minimum-Valuation Symplectic Echelon Factorization at Ramified Primes `p ∣ d_F` -/

section LocalRamifiedFactorization

variable {F : Type*} [Field F] [NumberField F]

omit [NumberField F] in
private lemma zsmul_vec_eq_mul_smul (m : ℤ) (u : Fin 4 → F) :
    m • u = (m : F) • u := by
  ext r; simp [zsmul_eq_mul]

private lemma qsmul_vec_eq_algebraMap_smul (q : ℚ) (u : Fin 4 → F) :
    q • u = (algebraMap ℚ F q) • u := by
  ext r; simp [Algebra.smul_def]

private lemma qNorm_ne_zero_of_ne_zero (L : RMFourfoldLattice F) {x : F} (hx : x ≠ 0) :
    qNorm x ≠ 0 := by
  intro h0
  have hprod := algebraMap_qNorm L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj x
  rw [h0, map_zero] at hprod
  rcases mul_eq_zero.mp hprod.symm with h | h
  · exact hx h
  · apply hx
    rw [← qConj_qConj L.finrank_eq_two x, h, qConj_zero]

private lemma qNorm_inv_mul_eq_div (L : RMFourfoldLattice F) {s : F} (hs : s ≠ 0) (y : F) :
    qNorm (s⁻¹ * y) = qNorm y / qNorm s := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_div,
    qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj (s⁻¹ * y),
    qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj y,
    qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj s,
    map_mul, map_mul, map_inv₀, map_inv₀]
  have hs1 : L.σ₁ s ≠ 0 := (map_ne_zero L.σ₁).mpr hs
  have hs2 : L.σ₂ s ≠ 0 := (map_ne_zero L.σ₂).mpr hs
  field_simp [hs1, hs2]

private lemma qNorm_neg_inv_mul_eq_div (L : RMFourfoldLattice F) {s : F} (hs : s ≠ 0) (y : F) :
    qNorm (-s⁻¹ * y) = qNorm y / qNorm s := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_div,
    qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj (-s⁻¹ * y),
    qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj y,
    qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj s]
  simp only [map_mul, map_neg, map_inv₀]
  have hs1 : L.σ₁ s ≠ 0 := (map_ne_zero L.σ₁).mpr hs
  have hs2 : L.σ₂ s ≠ 0 := (map_ne_zero L.σ₂).mpr hs
  field_simp [hs1, hs2]

/-- Selecting `(i₀, j₀)` minimizing `ratPVal p (qNorm (L.E (v i) (v j)))` among nonzero pairings
ensures all `(1, ω)`-coordinates of `s⁻¹ E(v k, f)` and `-s⁻¹ E(v k, e)` are `p`-integral. -/
private lemma exists_min_pair_coords_isPIntegral (L : RMFourfoldLattice F)
    (b : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers F)) (hb0 : b 0 = 1)
    {p : ℕ} (hp : Nat.Prime p) (hdvd : (p : ℤ) ∣ NumberField.discr F)
    {m : ℕ} (v : Fin m → (Fin 4 → F))
    (hnonempty : ∃ i j : Fin m, L.E (v i) (v j) ≠ 0) :
    let bQ := ratBasisOfIntBasis L.finrank_eq_two b
    ∃ i₀ j₀ : Fin m,
      let e := v i₀
      let f := v j₀
      let s := L.E e f
      s ≠ 0 ∧
      ∀ k : Fin m,
        IsPIntegral p (bQ.repr (s⁻¹ * L.E (v k) f) 0) ∧
        IsPIntegral p (bQ.repr (s⁻¹ * L.E (v k) f) 1) ∧
        IsPIntegral p (bQ.repr (-s⁻¹ * L.E (v k) e) 0) ∧
        IsPIntegral p (bQ.repr (-s⁻¹ * L.E (v k) e) 1) := by
  classical
  intro bQ
  let S : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun ij => L.E (v ij.1) (v ij.2) ≠ 0)
  have hS : S.Nonempty := by
    rcases hnonempty with ⟨i, j, hij⟩
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  obtain ⟨⟨i₀, j₀⟩, hmem, hmin⟩ :=
    Finset.exists_min_image S (fun ij => ratPVal p (qNorm (L.E (v ij.1) (v ij.2)))) hS
  have hs_ne : L.E (v i₀) (v j₀) ≠ 0 := (Finset.mem_filter.mp hmem).2
  let s := L.E (v i₀) (v j₀)
  have hns_ne : qNorm s ≠ 0 := qNorm_ne_zero_of_ne_zero L hs_ne
  refine ⟨i₀, j₀, hs_ne, fun k => ?_⟩
  have hleft : IsPIntegral p (bQ.repr (s⁻¹ * L.E (v k) (v j₀)) 0) ∧
      IsPIntegral p (bQ.repr (s⁻¹ * L.E (v k) (v j₀)) 1) := by
    by_cases hk : L.E (v k) (v j₀) = 0
    · simp [hk, isPIntegral_zero hp]
    · have hkj_mem : (k, j₀) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      have hle : ratPVal p (qNorm s) ≤ ratPVal p (qNorm (L.E (v k) (v j₀))) := hmin (k, j₀) hkj_mem
      have hdiv := isPIntegral_div_of_ratPVal_le hp hns_ne (qNorm_ne_zero_of_ne_zero L hk) hle
      rw [← qNorm_inv_mul_eq_div L hs_ne] at hdiv
      exact ramified_prime_coord_isPIntegral L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj
        b hb0 hp hdvd _ hdiv
  have hright : IsPIntegral p (bQ.repr (-s⁻¹ * L.E (v k) (v i₀)) 0) ∧
      IsPIntegral p (bQ.repr (-s⁻¹ * L.E (v k) (v i₀)) 1) := by
    by_cases hk : L.E (v k) (v i₀) = 0
    · simp [hk, isPIntegral_zero hp]
    · have hki_mem : (k, i₀) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      have hle : ratPVal p (qNorm s) ≤ ratPVal p (qNorm (L.E (v k) (v i₀))) := hmin (k, i₀) hki_mem
      have hdiv := isPIntegral_div_of_ratPVal_le hp hns_ne (qNorm_ne_zero_of_ne_zero L hk) hle
      rw [← qNorm_neg_inv_mul_eq_div L hs_ne] at hdiv
      exact ramified_prime_coord_isPIntegral L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj
        b hb0 hp hdvd _ hdiv
  exact ⟨hleft.1, hleft.2, hright.1, hright.2⟩

/-- `ℚ`-linear independence is preserved under `SL_n(ℤ)` column transformations. -/
private lemma linIndep_of_unimodular {n : ℕ} {v : Fin n → (Fin 4 → F)}
    (hv : LinearIndependent ℚ v) (U : Matrix (Fin n) (Fin n) ℤ) (hU : U.det = 1) :
    LinearIndependent ℚ (fun c : Fin n => ∑ i : Fin n, U i c • v i) := by
  rw [Fintype.linearIndependent_iff]
  intro q hq
  let U_Q : Matrix (Fin n) (Fin n) ℚ := U.map Int.cast
  have hUQ_det : U_Q.det = 1 := by
    have hmap : U_Q.det = (U.det : ℚ) := by
      simpa [U_Q] using (RingHom.map_det (Int.castRingHom ℚ) U).symm
    rw [hmap, hU, Int.cast_one]
  have hunit : IsUnit U_Q.det := by rw [hUQ_det]; exact isUnit_one
  have hcomb : ∑ i : Fin n, (U_Q.mulVec q i) • v i = 0 := by
    have h1 : (∑ c : Fin n, q c • ∑ i : Fin n, U i c • v i) =
        ∑ i : Fin n, (U_Q.mulVec q i) • v i := by
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp [Matrix.mulVec, dotProduct, U_Q]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      ext r
      simp [Algebra.smul_def]
      ring
    rwa [← h1]
  have hmv0 : U_Q.mulVec q = 0 :=
    funext (Fintype.linearIndependent_iff.mp hv (U_Q.mulVec q) hcomb)
  have hq0 : q = 0 := by
    calc q = (1 : Matrix (Fin n) (Fin n) ℚ).mulVec q := (Matrix.one_mulVec q).symm
      _ = (U_Q⁻¹ * U_Q).mulVec q := by rw [Matrix.nonsing_inv_mul U_Q hunit]
      _ = U_Q⁻¹.mulVec (U_Q.mulVec q) := (Matrix.mulVec_mulVec q U_Q⁻¹ U_Q).symm
      _ = 0 := by rw [hmv0, Matrix.mulVec_zero]
  exact congrFun hq0

/-- Evaluation of a pure degree-`4` class `C` on `![x₀, f₁, y₀, f₂]` when `E f₁ y₀ = E f₁ f₂ = 0`. -/
private lemma pureDeg4_eval_orthog_f1 (L : RMFourfoldLattice F)
    (C : HermitianModelClass F)
    (x₀ f₁ y₀ f₂ : Fin 4 → F)
    (hf1_y0 : L.E f₁ y₀ = 0) (hf1_f2 : L.E f₁ f₂ = 0) :
    let ξ := L.E x₀ f₁
    let η := L.E y₀ f₂
    let a₁ := 2 * L.σ₁ (C.mat 2 0)
    let a₂ := 2 * L.σ₁ (C.mat 0 2)
    let b := L.σ₁ (C.mat 1 1)
    C.degreeForm L 2 ![x₀, f₁, y₀, f₂] =
      a₁ * L.σ₁ ξ * L.σ₁ η +
      b * (L.σ₁ ξ * L.σ₂ η + L.σ₂ ξ * L.σ₁ η) +
      a₂ * L.σ₂ ξ * L.σ₂ η := by
  intro ξ η a₁ a₂ b
  let v : Fin 4 → (Fin 4 → F) := ![x₀, f₁, y₀, f₂]
  have hdeg : C.degreeForm L 2 v =
      (a₁ / 2) * L.thetaMonomial 2 0 v +
      b * L.thetaMonomial 1 1 v +
      (a₂ / 2) * L.thetaMonomial 0 2 v := by
    unfold HermitianModelClass.degreeForm
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceDIte]
    have hc02 : castForm rfl (L.thetaMonomial 0 2) v = L.thetaMonomial 0 2 v := rfl
    have hc11 : castForm rfl (L.thetaMonomial 1 1) v = L.thetaMonomial 1 1 v := rfl
    have hc20 : castForm rfl (L.thetaMonomial 2 0) v = L.thetaMonomial 2 0 v := rfl
    rw [hc02, hc11, hc20]
    dsimp [a₁, a₂, b]; ring
  have hth1_alt : IsAltForm L.theta₁ := by
    obtain ⟨Q₀, hs1, ht1⟩ := exists_unit_symp_quadruple L.E L.E_alt L.E_nondeg
    intro w σ
    rw [theta₁_eq_stdTh1R L Q₀ hs1 ht1 (w ∘ σ), theta₁_eq_stdTh1R L Q₀ hs1 ht1 w]
    exact isAltForm_stdTh1R (stdEmbed L Q₀ ∘ w) σ
  have hth2_alt : IsAltForm L.theta₂ := by
    obtain ⟨Q₀, hs1, ht1⟩ := exists_unit_symp_quadruple L.E L.E_alt L.E_nondeg
    intro w σ
    rw [theta₂_eq_stdTh2R L Q₀ hs1 ht1 (w ∘ σ), theta₂_eq_stdTh2R L Q₀ hs1 ht1 w]
    exact isAltForm_stdTh2R (stdEmbed L Q₀ ∘ w) σ
  have hm20 : L.thetaMonomial 2 0 v = extPow2 L.theta₁ 2 v := by
    obtain ⟨Q₀, hs1, ht1⟩ := exists_unit_symp_quadruple L.E L.E_alt L.E_nondeg
    rw [thetaMonomial_eq_std L Q₀ hs1 ht1 2 0 v]
    change extWedge (extPow2 stdTh1R 2) (extPow2 stdTh2R 0) (stdEmbed L Q₀ ∘ v) = _
    have hz0 : ∀ u, extPow2 stdTh2R 0 u = 1 := fun _ => rfl
    dsimp only [extWedge]; simp only [hz0]
    have hterm : ∀ π : Equiv.Perm (Fin (4 + 0)),
        ((Equiv.Perm.sign π : ℤ) : ℝ) *
          extPow2 stdTh1R 2 (fun i : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.castAdd 0 i))) * 1 =
        extPow2 stdTh1R 2 (stdEmbed L Q₀ ∘ v) := by
      intro π
      have hc : (fun i : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.castAdd 0 i))) =
          (stdEmbed L Q₀ ∘ v) ∘ π := by funext i; rfl
      rw [hc, isAltForm_extPow2 stdTh1R 2 _ π]
      have hsq : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> { rw [h]; norm_num }
      linear_combination extPow2 stdTh1R 2 (stdEmbed L Q₀ ∘ v) * hsq
    rw [Finset.sum_congr rfl (fun π _ => hterm π)]
    have hcard : Fintype.card (Equiv.Perm (Fin (4 + 0))) = 24 := by decide
    have hf4 : Nat.factorial 4 = 24 := by decide
    have hf0 : Nat.factorial 0 = 1 := by decide
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hf4, hf0]
    have hpull : extPow2 L.theta₁ 2 v = extPow2 stdTh1R 2 (stdEmbed L Q₀ ∘ v) := by
      rw [extPow2_two_alt hth1_alt, extPow2_two_alt isAltForm_stdTh1R]
      simp only [theta₁_eq_stdTh1R L Q₀ hs1 ht1]
      rfl
    rw [← hpull]; norm_num; ring
  have hm02 : L.thetaMonomial 0 2 v = extPow2 L.theta₂ 2 v := by
    obtain ⟨Q₀, hs1, ht1⟩ := exists_unit_symp_quadruple L.E L.E_alt L.E_nondeg
    rw [thetaMonomial_eq_std L Q₀ hs1 ht1 0 2 v]
    change extWedge (extPow2 stdTh1R 0) (extPow2 stdTh2R 2) (stdEmbed L Q₀ ∘ v) = _
    have hz0 : ∀ u, extPow2 stdTh1R 0 u = 1 := fun _ => rfl
    dsimp only [extWedge]; simp only [hz0]
    have hterm : ∀ π : Equiv.Perm (Fin (0 + 4)),
        ((Equiv.Perm.sign π : ℤ) : ℝ) * 1 *
          extPow2 stdTh2R 2 (fun j : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.natAdd 0 j))) =
        extPow2 stdTh2R 2 (stdEmbed L Q₀ ∘ v) := by
      intro π
      have hc : (fun j : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.natAdd 0 j))) =
          (stdEmbed L Q₀ ∘ v) ∘ π := by funext j; fin_cases j <;> rfl
      rw [hc, isAltForm_extPow2 stdTh2R 2 _ π]
      have hsq : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> { rw [h]; norm_num }
      linear_combination extPow2 stdTh2R 2 (stdEmbed L Q₀ ∘ v) * hsq
    rw [Finset.sum_congr rfl (fun π _ => hterm π)]
    have hcard : Fintype.card (Equiv.Perm (Fin (0 + 4))) = 24 := by decide
    have hf4 : Nat.factorial 4 = 24 := by decide
    have hf0 : Nat.factorial 0 = 1 := by decide
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hf4, hf0]
    have hpull : extPow2 L.theta₂ 2 v = extPow2 stdTh2R 2 (stdEmbed L Q₀ ∘ v) := by
      rw [extPow2_two_alt hth2_alt, extPow2_two_alt isAltForm_stdTh2R]
      simp only [theta₂_eq_stdTh2R L Q₀ hs1 ht1]
      rfl
    rw [← hpull]; norm_num; ring
  have hm11 : L.thetaMonomial 1 1 v = extWedge L.theta₁ L.theta₂ v := by
    change extWedge (extPow2 L.theta₁ 1) (extPow2 L.theta₂ 1) v = _
    rw [extPow2_one_alt hth1_alt, extPow2_one_alt hth2_alt]
  change C.degreeForm L 2 v = _
  rw [hdeg, hm20, hm02, hm11,
    extPow2_two_alt hth1_alt, extPow2_two_alt hth2_alt,
    extWedge_two_two_alt hth1_alt hth2_alt]
  dsimp [v, RMFourfoldLattice.theta₁, RMFourfoldLattice.theta₂]
  simp only [hf1_y0, hf1_f2, map_zero]
  dsimp [ξ, η]; ring

/-- `1_4 ⊞ U_B` on `Fin 8` constructed by four applications of `liftSuccZ`. -/
private def liftBot4Z (U_B : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  liftSuccZ (liftSuccZ (liftSuccZ (liftSuccZ U_B)))

private lemma liftBot4Z_det (U_B : Matrix (Fin 4) (Fin 4) ℤ) :
    (liftBot4Z U_B).det = U_B.det := by
  simp [liftBot4Z, liftSuccZ_det]

private lemma liftSuccZ_apply_zero_zero {k : ℕ} (U : Matrix (Fin k) (Fin k) ℤ) :
    liftSuccZ U 0 0 = 1 := rfl
private lemma liftSuccZ_apply_zero_succ {k : ℕ} (U : Matrix (Fin k) (Fin k) ℤ) (j : Fin k) :
    liftSuccZ U 0 j.succ = 0 := rfl
private lemma liftSuccZ_apply_succ_zero {k : ℕ} (U : Matrix (Fin k) (Fin k) ℤ) (i : Fin k) :
    liftSuccZ U i.succ 0 = 0 := rfl
private lemma liftSuccZ_apply_succ_succ {k : ℕ} (U : Matrix (Fin k) (Fin k) ℤ) (i j : Fin k) :
    liftSuccZ U i.succ j.succ = U i j := rfl

private lemma liftBot4Z_blocks (U_B : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 4) :
    liftBot4Z U_B (Fin.castAdd 4 i) (Fin.castAdd 4 j) = (if i = j then 1 else 0) ∧
    liftBot4Z U_B (Fin.natAdd 4 i) (Fin.castAdd 4 j) = 0 ∧
    liftBot4Z U_B (Fin.castAdd 4 i) (Fin.natAdd 4 j) = 0 ∧
    liftBot4Z U_B (Fin.natAdd 4 i) (Fin.natAdd 4 j) = U_B i j := by
  have hcases : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
    intro a; fin_cases a <;> simp
  have hnat : ∀ a : Fin 4, Fin.natAdd 4 a = a.succ.succ.succ.succ := by
    intro a; ext; dsimp [Fin.natAdd]; omega
  have hc0 : Fin.castAdd 4 (0 : Fin 4) = 0 := by decide
  have hc1 : Fin.castAdd 4 (1 : Fin 4) = (0 : Fin 7).succ := by decide
  have hc2 : Fin.castAdd 4 (2 : Fin 4) = (0 : Fin 6).succ.succ := by decide
  have hc3 : Fin.castAdd 4 (3 : Fin 4) = (0 : Fin 5).succ.succ.succ := by decide
  rw [hnat i, hnat j]
  rcases hcases i with rfl | rfl | rfl | rfl <;>
    rcases hcases j with rfl | rfl | rfl | rfl <;>
    (rw [liftBot4Z]
     repeat (first
       | rw [hc0] | rw [hc1] | rw [hc2] | rw [hc3]
       | rw [liftSuccZ_apply_zero_zero]
       | rw [liftSuccZ_apply_zero_succ]
       | rw [liftSuccZ_apply_succ_zero]
       | rw [liftSuccZ_apply_succ_succ])
     simp)

private lemma basis_has_nonzero_pairing (L : RMFourfoldLattice F) :
    ∃ i j : Fin 8, L.E (L.basisVec i) (L.basisVec j) ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨b_int, _⟩ := exists_one_omega_basis (F := F) L.finrank_eq_two
  obtain ⟨Q₀, _, _⟩ := exists_unit_symp_quadruple L.E L.E_alt L.E_nondeg
  let b8 := Q₀.ratBasis L.E_alt (ratBasisOfIntBasis L.finrank_eq_two b_int)
  let bL : Module.Basis (Fin 8) ℚ (Fin 4 → F) :=
    basisOfLinearIndependentOfCardEqFinrank L.basis_linIndep
      (Module.finrank_eq_card_basis b8).symm
  have hzero_all : ∀ w : Fin 4 → F, L.E (L.basisVec 0) w = 0 := by
    intro w
    conv_lhs => rw [← bL.sum_repr w]
    rw [map_sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hbLj : bL j = L.basisVec j := by simp [bL]
    rw [qsmul_vec_eq_algebraMap_smul, map_smul, smul_eq_mul, hbLj, hall 0 j, mul_zero]
  exact L.basis_linIndep.ne_zero 0 (L.E_nondeg (L.basisVec 0) hzero_all)

private lemma kernel_has_nonzero_pairing (L : RMFourfoldLattice F)
    (bQ : Module.Basis (Fin 2) ℚ F)
    {e₁ f₁ : Fin 4 → F} (hs_ne : L.E e₁ f₁ ≠ 0)
    {u : Fin 8 → (Fin 4 → F)} (hu_li : LinearIndependent ℚ u)
    (horth : ∀ a : Fin 4,
      L.E (u (Fin.natAdd 4 a)) e₁ = 0 ∧ L.E (u (Fin.natAdd 4 a)) f₁ = 0) :
    ∃ a b : Fin 4, L.E (u (Fin.natAdd 4 a)) (u (Fin.natAdd 4 b)) ≠ 0 := by
  by_contra hall
  push Not at hall
  let g : Fin 8 → (Fin 4 → F) := fun m =>
    if m = 0 then bQ 0 • e₁
    else if m = 1 then bQ 1 • e₁
    else if m = 2 then bQ 0 • f₁
    else if m = 3 then bQ 1 • f₁
    else u ⟨m.val, m.isLt⟩
  have hg_li : LinearIndependent ℚ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsmul : ∀ (q : ℚ) (y : F) (w : Fin 4 → F), q • (y • w) = (q • y) • w := by
      intro q y w; ext r; simp [Algebra.smul_def, mul_assoc]
    let y₁ : F := c 0 • bQ 0 + c 1 • bQ 1
    let y₂ : F := c 2 • bQ 0 + c 3 • bQ 1
    have hsplit : (∑ m : Fin 8, c m • g m) =
        y₁ • e₁ + y₂ • f₁ + ∑ a : Fin 4, c (Fin.natAdd 4 a) • u (Fin.natAdd 4 a) := by
      rw [Fin.sum_univ_eight, Fin.sum_univ_four]
      dsimp [g, y₁, y₂, Fin.natAdd]
      simp only [add_smul, hsmul]
      abel
    rw [hsplit] at hc
    have hy1 : y₁ = 0 := by
      have hp := congrArg (fun w => L.E w f₁) hc
      simp only [map_add, map_smul, map_sum, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, LinearMap.zero_apply, smul_eq_mul, L.E_alt f₁, mul_zero,
        add_zero] at hp
      have hsum0 : ∑ a : Fin 4, L.E (c (Fin.natAdd 4 a) • u (Fin.natAdd 4 a)) f₁ = 0 := by
        refine Finset.sum_eq_zero (fun a _ => ?_)
        rw [qsmul_vec_eq_algebraMap_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
          (horth a).2, mul_zero]
      rw [hsum0, add_zero] at hp
      exact (mul_eq_zero.mp hp).resolve_right hs_ne
    have hy2 : y₂ = 0 := by
      have hp := congrArg (fun w => L.E w e₁) hc
      have hfe : L.E f₁ e₁ = -L.E e₁ f₁ := altForm_skew L.E L.E_alt f₁ e₁
      simp only [map_add, map_smul, map_sum, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, LinearMap.zero_apply, smul_eq_mul, L.E_alt e₁, hfe, mul_zero,
        zero_add] at hp
      have hsum0 : ∑ a : Fin 4, L.E (c (Fin.natAdd 4 a) • u (Fin.natAdd 4 a)) e₁ = 0 := by
        refine Finset.sum_eq_zero (fun a _ => ?_)
        rw [qsmul_vec_eq_algebraMap_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
          (horth a).1, mul_zero]
      rw [hsum0, add_zero] at hp
      have : y₂ * L.E e₁ f₁ = 0 := by linear_combination -hp
      exact (mul_eq_zero.mp this).resolve_right hs_ne
    have hc01 := Fintype.linearIndependent_iff.mp bQ.linearIndependent ![c 0, c 1]
      (by simpa [Fin.sum_univ_two, y₁] using hy1)
    have hc23 := Fintype.linearIndependent_iff.mp bQ.linearIndependent ![c 2, c 3]
      (by simpa [Fin.sum_univ_two, y₂] using hy2)
    have hc0 : c 0 = 0 := by simpa using hc01 0
    have hc1 : c 1 = 0 := by simpa using hc01 1
    have hc2 : c 2 = 0 := by simpa using hc23 0
    have hc3 : c 3 = 0 := by simpa using hc23 1
    rw [hy1, hy2, zero_smul, zero_smul, add_zero, zero_add] at hc
    let c8 : Fin 8 → ℚ := fun m => if h : 4 ≤ m.val then c m else 0
    have hc8_sum : ∑ m : Fin 8, c8 m • u m = 0 := by
      rw [Fin.sum_univ_eight]
      rw [Fin.sum_univ_four] at hc
      dsimp [c8, Fin.natAdd] at hc ⊢
      simpa [add_assoc] using hc
    have hc8_zero := Fintype.linearIndependent_iff.mp hu_li c8 hc8_sum
    intro m
    fin_cases m
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc8_zero 4
    · exact hc8_zero 5
    · exact hc8_zero 6
    · exact hc8_zero 7
  obtain ⟨Q₀, _, _⟩ := exists_unit_symp_quadruple L.E L.E_alt L.E_nondeg
  let b8 := Q₀.ratBasis L.E_alt bQ
  let bG : Module.Basis (Fin 8) ℚ (Fin 4 → F) :=
    basisOfLinearIndependentOfCardEqFinrank hg_li
      (Module.finrank_eq_card_basis b8).symm
  have hzero_all : ∀ w : Fin 4 → F, L.E (u (Fin.natAdd 4 (0 : Fin 4))) w = 0 := by
    intro w
    conv_lhs => rw [← bG.sum_repr w]
    rw [map_sum]
    refine Finset.sum_eq_zero (fun m _ => ?_)
    have hbGm : bG m = g m := by simp [bG]
    rw [qsmul_vec_eq_algebraMap_smul, map_smul, smul_eq_mul, hbGm]
    have hgm0 : L.E (u (Fin.natAdd 4 (0 : Fin 4))) (g m) = 0 := by
      have h4 : u 4 = u (Fin.natAdd 4 (0 : Fin 4)) := rfl
      fin_cases m
      · dsimp [g]; rw [map_smul, smul_eq_mul, h4, (horth 0).1, mul_zero]
      · dsimp [g]; rw [map_smul, smul_eq_mul, h4, (horth 0).1, mul_zero]
      · dsimp [g]; rw [map_smul, smul_eq_mul, h4, (horth 0).2, mul_zero]
      · dsimp [g]; rw [map_smul, smul_eq_mul, h4, (horth 0).2, mul_zero]
      · exact hall 0 0
      · exact hall 0 1
      · exact hall 0 2
      · exact hall 0 3
    rw [hgm0, mul_zero]
  exact hu_li.ne_zero (Fin.natAdd 4 (0 : Fin 4)) (L.E_nondeg _ hzero_all)

/-- At every ramified prime `p ∣ d_F`, `(D_z : ℚ) / (d_F : ℚ)` is `p`-integral (`IsPIntegral p`). -/
theorem local_ramified_deg4_isPIntegral (L : RMFourfoldLattice F)
    (C : HermitianModelClass F) (hint : C.IsIntegralOn L)
    {D_z : ℤ} (hDz : C.deg4Invariant L = (D_z : ℝ))
    {p : ℕ} (hp : Nat.Prime p) (hdvd_discr : (p : ℤ) ∣ NumberField.discr F) :
    IsPIntegral p ((D_z : ℚ) / (NumberField.discr F : ℚ)) := by
  obtain ⟨b_int, hb0⟩ := exists_one_omega_basis (F := F) L.finrank_eq_two
  let bQ := ratBasisOfIntBasis L.finrank_eq_two b_int
  let ω_F : F := (b_int 1 : F)
  have hbQ0 : bQ 0 = 1 := by simp [bQ, ratBasisOfIntBasis, hb0]
  have hbQ1 : bQ 1 = ω_F := by simp [bQ, ratBasisOfIntBasis, ω_F]
  -- Stage 1: Minimum-valuation pair `(e₁, f₁)` on `L.basisVec` and column echelon `U_A ∈ SL_8(ℤ)`
  obtain ⟨i₀, j₀, hs_ne, hΦA_pint⟩ :=
    exists_min_pair_coords_isPIntegral L b_int hb0 hp hdvd_discr L.basisVec
      (basis_has_nonzero_pairing L)
  let e₁ := L.basisVec i₀
  let f₁ := L.basisVec j₀
  let s := L.E e₁ f₁
  let φA_fn : (Fin 4 → F) → Fin 4 → ℚ := fun w r =>
    if r = 0 then bQ.repr (s⁻¹ * L.E w f₁) 0
    else if r = 1 then bQ.repr (s⁻¹ * L.E w f₁) 1
    else if r = 2 then bQ.repr (-s⁻¹ * L.E w e₁) 0
    else bQ.repr (-s⁻¹ * L.E w e₁) 1
  have hφA_zcomb : ∀ (n : ℕ) (z : Fin n → ℤ) (v : Fin n → (Fin 4 → F)) (r : Fin 4),
      φA_fn (∑ i : Fin n, z i • v i) r = ∑ i : Fin n, (z i : ℚ) * φA_fn (v i) r := by
    intro n z v r
    have hE_f1 : s⁻¹ * L.E (∑ i : Fin n, z i • v i) f₁ =
        ∑ i : Fin n, (z i : ℚ) • (s⁻¹ * L.E (v i) f₁) := by
      rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [zsmul_vec_eq_mul_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, Algebra.smul_def]
      simp; ring
    have hE_e1 : -s⁻¹ * L.E (∑ i : Fin n, z i • v i) e₁ =
        ∑ i : Fin n, (z i : ℚ) • (-s⁻¹ * L.E (v i) e₁) := by
      rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [zsmul_vec_eq_mul_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, Algebra.smul_def]
      simp; ring
    fin_cases r <;>
      { dsimp [φA_fn]
        try rw [hE_f1]
        try rw [hE_e1]
        simp [map_sum, map_smul] }
  let Φ_A : Matrix (Fin 4) (Fin 8) ℚ := Matrix.of fun r j => φA_fn (L.basisVec j) r
  have hΦA_entries : ∀ r j, IsPIntegral p (Φ_A r j) := by
    intro r j
    obtain ⟨h0, h1, h2, h3⟩ := hΦA_pint j
    fin_cases r <;> dsimp [Φ_A, φA_fn] <;> assumption
  obtain ⟨U_A, hUA_det, hNA_tri⟩ := exists_unimodular_lower_tri (by decide : 4 ≤ 8) Φ_A
  let N_A : Matrix (Fin 4) (Fin 8) ℚ := Φ_A * U_A.map Int.cast
  have hNA_pint : ∀ r c, IsPIntegral p (N_A r c) := by
    intro r c
    dsimp [N_A]
    rw [Matrix.mul_apply]
    exact IsPIntegral.sum hp _ _ (fun j _ =>
      (hΦA_entries r j).mul hp (isPIntegral_intCast hp (U_A j c)))
  let u : Fin 8 → (Fin 4 → F) := fun c => ∑ j : Fin 8, U_A j c • L.basisVec j
  have hu_mem : ∀ c : Fin 8, u c ∈ L.lattice := fun c =>
    Submodule.sum_mem _ (fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have hu_li : LinearIndependent ℚ u := linIndep_of_unimodular L.basis_linIndep U_A hUA_det
  have hNA_coord : ∀ (r : Fin 4) (c : Fin 8), N_A r c = φA_fn (u c) r := by
    intro r c
    dsimp [N_A, u]
    rw [hφA_zcomb, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun j _ => by dsimp [Φ_A]; ring)
  let kVec : Fin 4 → (Fin 4 → F) := fun a => u (Fin.natAdd 4 a)
  have horth_k : ∀ a : Fin 4, L.E (kVec a) e₁ = 0 ∧ L.E (kVec a) f₁ = 0 := by
    intro a
    have h0 : bQ.repr (s⁻¹ * L.E (kVec a) f₁) 0 = 0 := by
      change φA_fn (kVec a) 0 = 0
      rw [← hNA_coord 0 (Fin.natAdd 4 a)]
      exact hNA_tri 0 (Fin.natAdd 4 a) (by dsimp [Fin.natAdd]; omega)
    have h1 : bQ.repr (s⁻¹ * L.E (kVec a) f₁) 1 = 0 := by
      change φA_fn (kVec a) 1 = 0
      rw [← hNA_coord 1 (Fin.natAdd 4 a)]
      exact hNA_tri 1 (Fin.natAdd 4 a) (by dsimp [Fin.natAdd]; omega)
    have h2 : bQ.repr (-s⁻¹ * L.E (kVec a) e₁) 0 = 0 := by
      change φA_fn (kVec a) 2 = 0
      rw [← hNA_coord 2 (Fin.natAdd 4 a)]
      exact hNA_tri 2 (Fin.natAdd 4 a) (by dsimp [Fin.natAdd]; omega)
    have h3 : bQ.repr (-s⁻¹ * L.E (kVec a) e₁) 1 = 0 := by
      change φA_fn (kVec a) 3 = 0
      rw [← hNA_coord 3 (Fin.natAdd 4 a)]
      exact hNA_tri 3 (Fin.natAdd 4 a) (by dsimp [Fin.natAdd]; omega)
    have hf1_0 : L.E (kVec a) f₁ = 0 := by
      have hs0 : s⁻¹ * L.E (kVec a) f₁ = 0 := by
        rw [← bQ.sum_repr (s⁻¹ * L.E (kVec a) f₁), Fin.sum_univ_two, h0, h1]
        simp
      exact (mul_eq_zero.mp hs0).resolve_left (inv_ne_zero hs_ne)
    have he1_0 : L.E (kVec a) e₁ = 0 := by
      have hs0 : -s⁻¹ * L.E (kVec a) e₁ = 0 := by
        rw [← bQ.sum_repr (-s⁻¹ * L.E (kVec a) e₁), Fin.sum_univ_two, h2, h3]
        simp
      exact (mul_eq_zero.mp hs0).resolve_left (neg_ne_zero.mpr (inv_ne_zero hs_ne))
    exact ⟨he1_0, hf1_0⟩
  -- Stage 2: Minimum-valuation pair `(e₂, f₂)` on `kVec` and column echelon `U_B ∈ SL_4(ℤ)`
  obtain ⟨a₀, b₀, ht_ne, hΦB_pint⟩ :=
    exists_min_pair_coords_isPIntegral L b_int hb0 hp hdvd_discr kVec
      (kernel_has_nonzero_pairing L bQ hs_ne hu_li horth_k)
  let e₂ := kVec a₀
  let f₂ := kVec b₀
  let t := L.E e₂ f₂
  let φB_fn : (Fin 4 → F) → Fin 4 → ℚ := fun w r =>
    if r = 0 then bQ.repr (t⁻¹ * L.E w f₂) 0
    else if r = 1 then bQ.repr (t⁻¹ * L.E w f₂) 1
    else if r = 2 then bQ.repr (-t⁻¹ * L.E w e₂) 0
    else bQ.repr (-t⁻¹ * L.E w e₂) 1
  have hφB_zcomb : ∀ (n : ℕ) (z : Fin n → ℤ) (v : Fin n → (Fin 4 → F)) (r : Fin 4),
      φB_fn (∑ i : Fin n, z i • v i) r = ∑ i : Fin n, (z i : ℚ) * φB_fn (v i) r := by
    intro n z v r
    have hsum_left : ∀ x : Fin 4 → F,
        L.E (∑ i : Fin n, z i • v i) x = ∑ i : Fin n, L.E (z i • v i) x := by
      intro x
      have hlm := map_sum L.E (fun i : Fin n => z i • v i) Finset.univ
      exact (congrArg (fun g => g x) hlm).trans (LinearMap.sum_apply _ _ _)
    have hE_f2 : t⁻¹ * L.E (∑ i : Fin n, z i • v i) f₂ =
        ∑ i : Fin n, (z i : ℚ) • (t⁻¹ * L.E (v i) f₂) := by
      rw [hsum_left f₂, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [zsmul_vec_eq_mul_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, Algebra.smul_def]
      simp; ring
    have hE_e2 : -t⁻¹ * L.E (∑ i : Fin n, z i • v i) e₂ =
        ∑ i : Fin n, (z i : ℚ) • (-t⁻¹ * L.E (v i) e₂) := by
      rw [hsum_left e₂, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [zsmul_vec_eq_mul_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, Algebra.smul_def]
      simp; ring
    fin_cases r <;>
      { dsimp [φB_fn]
        try rw [hE_f2]
        try rw [hE_e2]
        simp [map_sum, map_smul] }
  let Φ_B : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun r a => φB_fn (kVec a) r
  have hΦB_entries : ∀ r a, IsPIntegral p (Φ_B r a) := by
    intro r a
    obtain ⟨h0, h1, h2, h3⟩ := hΦB_pint a
    fin_cases r <;> dsimp [Φ_B, φB_fn] <;> assumption
  obtain ⟨U_B, hUB_det, hNB_tri⟩ := exists_unimodular_lower_tri (by decide : 4 ≤ 4) Φ_B
  let N_B : Matrix (Fin 4) (Fin 4) ℚ := Φ_B * U_B.map Int.cast
  have hNB_pint : ∀ r c, IsPIntegral p (N_B r c) := by
    intro r c
    dsimp [N_B]
    rw [Matrix.mul_apply]
    exact IsPIntegral.sum hp _ _ (fun a _ =>
      (hΦB_entries r a).mul hp (isPIntegral_intCast hp (U_B a c)))
  let wVec : Fin 4 → (Fin 4 → F) := fun c => ∑ a : Fin 4, U_B a c • kVec a
  have hw_mem : ∀ c : Fin 4, wVec c ∈ L.lattice := fun c =>
    Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (hu_mem (Fin.natAdd 4 a)))
  have hw_orth : ∀ c : Fin 4, L.E (wVec c) e₁ = 0 ∧ L.E (wVec c) f₁ = 0 := by
    intro c
    dsimp [wVec]
    constructor
    · rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      rw [zsmul_vec_eq_mul_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, (horth_k a).1, mul_zero]
    · rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      rw [zsmul_vec_eq_mul_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, (horth_k a).2, mul_zero]
  have hNB_coord : ∀ (r c : Fin 4), N_B r c = φB_fn (wVec c) r := by
    intro r c
    dsimp [N_B, wVec]
    rw [hφB_zcomb, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun a _ => by dsimp [Φ_B]; ring)
  -- Stage 3: Orthogonal symplectic quadruple `Q` and upper-triangular `8 × 8` volume determinant
  let Q : OrthogSympQuadruple L.E :=
    { e₁ := e₁
      f₁ := f₁
      e₂ := e₂
      f₂ := f₂
      s_ne := hs_ne
      t_ne := ht_ne
      e₁_e₂ := by rw [altForm_skew L.E L.E_alt, (horth_k a₀).1, neg_zero]
      e₁_f₂ := by rw [altForm_skew L.E L.E_alt, (horth_k b₀).1, neg_zero]
      f₁_e₂ := by rw [altForm_skew L.E L.E_alt, (horth_k a₀).2, neg_zero]
      f₁_f₂ := by rw [altForm_skew L.E L.E_alt, (horth_k b₀).2, neg_zero] }
  let b8 := Q.ratBasis L.E_alt bQ
  let M_Q : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun i k => b8.repr (L.basisVec i) k
  let U_tot : Matrix (Fin 8) (Fin 8) ℤ := U_A * liftBot4Z U_B
  have hUtot_det : U_tot.det = 1 := by
    dsimp [U_tot]; rw [Matrix.det_mul, hUA_det, liftBot4Z_det, hUB_det, one_mul]
  let v_ech : Fin 8 → (Fin 4 → F) := fun c => ∑ i : Fin 8, U_tot i c • L.basisVec i
  let fin4SumEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  have hv_ech_top : ∀ c : Fin 4, v_ech (Fin.castAdd 4 c) = u (Fin.castAdd 4 c) := by
    intro c
    dsimp [v_ech, U_tot, u]
    simp_rw [Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Fintype.sum_equiv fin4SumEquiv _ (fun m => (U_A i m * liftBot4Z U_B m (Fin.castAdd 4 c)) • L.basisVec i) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    have h2 : ∑ b : Fin 4,
        (U_A i (fin4SumEquiv (Sum.inr b)) *
          liftBot4Z U_B (fin4SumEquiv (Sum.inr b)) (Fin.castAdd 4 c)) • L.basisVec i = 0 := by
      refine Finset.sum_eq_zero (fun b _ => ?_)
      change (U_A i (Fin.natAdd 4 b) * liftBot4Z U_B (Fin.natAdd 4 b) (Fin.castAdd 4 c)) • _ = 0
      rw [(liftBot4Z_blocks U_B b c).2.1, mul_zero, zero_smul]
    rw [h2, add_zero]
    have h1 : ∀ a : Fin 4,
        (U_A i (fin4SumEquiv (Sum.inl a)) *
          liftBot4Z U_B (fin4SumEquiv (Sum.inl a)) (Fin.castAdd 4 c)) • L.basisVec i =
        if a = c then U_A i (Fin.castAdd 4 c) • L.basisVec i else 0 := by
      intro a
      change (U_A i (Fin.castAdd 4 a) * liftBot4Z U_B (Fin.castAdd 4 a) (Fin.castAdd 4 c)) • _ = _
      rw [(liftBot4Z_blocks U_B a c).1]
      by_cases hac : a = c <;> simp [hac]
    simp_rw [h1]
    simp
  have hv_ech_bot : ∀ c : Fin 4, v_ech (Fin.natAdd 4 c) = wVec c := by
    intro c
    dsimp [v_ech, U_tot, wVec, kVec, u]
    simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    symm
    rw [← Fintype.sum_equiv fin4SumEquiv _ (fun m => (U_A i m * liftBot4Z U_B m (Fin.natAdd 4 c)) • L.basisVec i) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    have h1 : ∑ a : Fin 4,
        (U_A i (fin4SumEquiv (Sum.inl a)) *
          liftBot4Z U_B (fin4SumEquiv (Sum.inl a)) (Fin.natAdd 4 c)) • L.basisVec i = 0 := by
      refine Finset.sum_eq_zero (fun a _ => ?_)
      change (U_A i (Fin.castAdd 4 a) * liftBot4Z U_B (Fin.castAdd 4 a) (Fin.natAdd 4 c)) • _ = 0
      rw [(liftBot4Z_blocks U_B a c).2.2.1, mul_zero, zero_smul]
    rw [h1, zero_add]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    change (U_A i (Fin.natAdd 4 a) * liftBot4Z U_B (Fin.natAdd 4 a) (Fin.natAdd 4 c)) • L.basisVec i =
      U_B a c • (U_A i (Fin.natAdd 4 a) • L.basisVec i)
    rw [(liftBot4Z_blocks U_B a c).2.2.2, mul_comm, mul_smul]
  let M_ech : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun c k => b8.repr (v_ech c) k
  have hMech_eq : M_ech = (U_tot.map (Int.cast : ℤ → ℚ))ᵀ * M_Q := by
    ext c k
    rw [Matrix.mul_apply]
    dsimp [M_ech, M_Q, v_ech]
    have hlin : b8.repr (∑ i : Fin 8, U_tot i c • L.basisVec i) k =
        ∑ i : Fin 8, (U_tot i c : ℚ) * b8.repr (L.basisVec i) k := by
      have hq : (∑ i : Fin 8, U_tot i c • L.basisVec i) =
          ∑ i : Fin 8, (U_tot i c : ℚ) • L.basisVec i :=
        Finset.sum_congr rfl (fun i _ => (Int.cast_smul_eq_zsmul ℚ (U_tot i c) _).symm)
      rw [hq, map_sum]
      simp [map_smul]
    rw [hlin]
  have hMQ_det_eq : M_Q.det = M_ech.det := by
    rw [hMech_eq, Matrix.det_mul, Matrix.det_transpose]
    have hmap : (U_tot.map (Int.cast : ℤ → ℚ)).det = (U_tot.det : ℚ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℚ) U_tot).symm
    rw [hmap, hUtot_det, Int.cast_one, one_mul]
  have hb8_top : ∀ (w : Fin 4 → F) (r : Fin 4),
      b8.repr w (Fin.castAdd 4 r) = φA_fn w r := by
    intro w r
    dsimp [b8]
    rw [Q.ratBasis_repr L.E_alt bQ w (Fin.castAdd 4 r)]
    obtain ⟨hf0, hf1, _, _⟩ := Q.fBasis_repr L.E_alt w
    fin_cases r
    · change bQ.repr ((Q.fBasis L.E_alt).repr w 0) 0 = _; rw [hf0]; rfl
    · change bQ.repr ((Q.fBasis L.E_alt).repr w 0) 1 = _; rw [hf0]; rfl
    · change bQ.repr ((Q.fBasis L.E_alt).repr w 1) 0 = _; rw [hf1]; rfl
    · change bQ.repr ((Q.fBasis L.E_alt).repr w 1) 1 = _; rw [hf1]; rfl
  have hb8_bot : ∀ (w : Fin 4 → F) (r : Fin 4),
      b8.repr w (Fin.natAdd 4 r) = φB_fn w r := by
    intro w r
    dsimp [b8]
    rw [Q.ratBasis_repr L.E_alt bQ w (Fin.natAdd 4 r)]
    obtain ⟨_, _, hf2, hf3⟩ := Q.fBasis_repr L.E_alt w
    fin_cases r
    · change bQ.repr ((Q.fBasis L.E_alt).repr w 2) 0 = _; rw [hf2]; rfl
    · change bQ.repr ((Q.fBasis L.E_alt).repr w 2) 1 = _; rw [hf2]; rfl
    · change bQ.repr ((Q.fBasis L.E_alt).repr w 3) 0 = _; rw [hf3]; rfl
    · change bQ.repr ((Q.fBasis L.E_alt).repr w 3) 1 = _; rw [hf3]; rfl
  have hMech_upper : ∀ c k : Fin 8, k < c → M_ech c k = 0 := by
    intro c k hkc
    rcases fin4SumEquiv.surjective c with ⟨yc, rfl⟩
    rcases fin4SumEquiv.surjective k with ⟨yk, rfl⟩
    cases yc with
    | inl c' =>
        cases yk with
        | inl k' =>
            change b8.repr (v_ech (Fin.castAdd 4 c')) (Fin.castAdd 4 k') = 0
            rw [hv_ech_top c', hb8_top, ← hNA_coord k' (Fin.castAdd 4 c')]
            have hlt : k'.val < (Fin.castAdd 4 c').val := hkc
            exact hNA_tri k' (Fin.castAdd 4 c') hlt
        | inr k' =>
            exfalso
            have : 4 + k'.val < c'.val := hkc
            omega
    | inr c' =>
        cases yk with
        | inl k' =>
            change b8.repr (v_ech (Fin.natAdd 4 c')) (Fin.castAdd 4 k') = 0
            rw [hv_ech_bot c', hb8_top]
            obtain ⟨he1_w, hf1_w⟩ := hw_orth c'
            fin_cases k' <;> simp [φA_fn, he1_w, hf1_w]
        | inr k' =>
            change b8.repr (v_ech (Fin.natAdd 4 c')) (Fin.natAdd 4 k') = 0
            rw [hv_ech_bot c', hb8_bot, ← hNB_coord k' c']
            have hlt : k'.val < c'.val := by
              have : 4 + k'.val < 4 + c'.val := hkc
              omega
            exact hNB_tri k' c' hlt
  have hMQ_prod : M_Q.det =
      N_A 0 0 * N_A 1 1 * N_A 2 2 * N_A 3 3 *
      (N_B 0 0 * N_B 1 1 * N_B 2 2 * N_B 3 3) := by
    rw [hMQ_det_eq, det_of_upper_tri M_ech hMech_upper, Fin.prod_univ_eight]
    have hd0 : M_ech 0 0 = N_A 0 0 := by
      change b8.repr (v_ech (Fin.castAdd 4 (0 : Fin 4))) (Fin.castAdd 4 (0 : Fin 4)) = _
      rw [hv_ech_top 0, hb8_top, ← hNA_coord 0 (Fin.castAdd 4 0)]; rfl
    have hd1 : M_ech 1 1 = N_A 1 1 := by
      change b8.repr (v_ech (Fin.castAdd 4 (1 : Fin 4))) (Fin.castAdd 4 (1 : Fin 4)) = _
      rw [hv_ech_top 1, hb8_top, ← hNA_coord 1 (Fin.castAdd 4 1)]; rfl
    have hd2 : M_ech 2 2 = N_A 2 2 := by
      change b8.repr (v_ech (Fin.castAdd 4 (2 : Fin 4))) (Fin.castAdd 4 (2 : Fin 4)) = _
      rw [hv_ech_top 2, hb8_top, ← hNA_coord 2 (Fin.castAdd 4 2)]; rfl
    have hd3 : M_ech 3 3 = N_A 3 3 := by
      change b8.repr (v_ech (Fin.castAdd 4 (3 : Fin 4))) (Fin.castAdd 4 (3 : Fin 4)) = _
      rw [hv_ech_top 3, hb8_top, ← hNA_coord 3 (Fin.castAdd 4 3)]; rfl
    have hd4 : M_ech 4 4 = N_B 0 0 := by
      change b8.repr (v_ech (Fin.natAdd 4 (0 : Fin 4))) (Fin.natAdd 4 (0 : Fin 4)) = _
      rw [hv_ech_bot 0, hb8_bot, ← hNB_coord 0 0]
    have hd5 : M_ech 5 5 = N_B 1 1 := by
      change b8.repr (v_ech (Fin.natAdd 4 (1 : Fin 4))) (Fin.natAdd 4 (1 : Fin 4)) = _
      rw [hv_ech_bot 1, hb8_bot, ← hNB_coord 1 1]
    have hd6 : M_ech 6 6 = N_B 2 2 := by
      change b8.repr (v_ech (Fin.natAdd 4 (2 : Fin 4))) (Fin.natAdd 4 (2 : Fin 4)) = _
      rw [hv_ech_bot 2, hb8_bot, ← hNB_coord 2 2]
    have hd7 : M_ech 7 7 = N_B 3 3 := by
      change b8.repr (v_ech (Fin.natAdd 4 (3 : Fin 4))) (Fin.natAdd 4 (3 : Fin 4)) = _
      rw [hv_ech_bot 3, hb8_bot, ← hNB_coord 3 3]
    rw [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7]
    ring
  -- Stage 4: `2 × 2` integer pairing matrix `P_Z` on `(u_i, f₁, w_j, f₂) ∈ Λ⁴`
  have hf1_mem : f₁ ∈ L.lattice := Submodule.subset_span ⟨j₀, rfl⟩
  have hf2_mem : f₂ ∈ L.lattice := hu_mem (Fin.natAdd 4 b₀)
  have hP_int : ∀ i j : Fin 2, ∃ n : ℤ,
      C.degreeForm L 2 ![u (Fin.castAdd 6 i), f₁, wVec (Fin.castAdd 2 j), f₂] = (n : ℝ) := by
    intro i j
    refine hint 2 (by decide) ![u (Fin.castAdd 6 i), f₁, wVec (Fin.castAdd 2 j), f₂] (fun m => ?_)
    fin_cases m
    · exact hu_mem _
    · exact hf1_mem
    · exact hw_mem _
    · exact hf2_mem
  choose P_fn hP_fn using hP_int
  let P_Z : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of P_fn
  -- Express `E(u 0, f₁)`, `E(u 1, f₁)`, `E(wVec 0, f₂)`, `E(wVec 1, f₂)` in `(1, ω_F)`
  have hξ_repr : ∀ c : Fin 8,
      L.E (u c) f₁ = s * (algebraMap ℚ F (N_A 0 c) + algebraMap ℚ F (N_A 1 c) * ω_F) := by
    intro c
    have hsum := (bQ.sum_repr (s⁻¹ * L.E (u c) f₁)).symm
    rw [Fin.sum_univ_two, hbQ0, hbQ1] at hsum
    have h0 : bQ.repr (s⁻¹ * L.E (u c) f₁) 0 = N_A 0 c := (hNA_coord 0 c).symm
    have h1 : bQ.repr (s⁻¹ * L.E (u c) f₁) 1 = N_A 1 c := (hNA_coord 1 c).symm
    rw [h0, h1] at hsum
    have hm := congrArg (fun z => s * z) hsum
    simp only [Algebra.smul_def, mul_one] at hm
    rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul] at hm
    exact hm
  have hη_repr : ∀ c : Fin 4,
      L.E (wVec c) f₂ = t * (algebraMap ℚ F (N_B 0 c) + algebraMap ℚ F (N_B 1 c) * ω_F) := by
    intro c
    have hsum := (bQ.sum_repr (t⁻¹ * L.E (wVec c) f₂)).symm
    rw [Fin.sum_univ_two, hbQ0, hbQ1] at hsum
    have h0 : bQ.repr (t⁻¹ * L.E (wVec c) f₂) 0 = N_B 0 c := (hNB_coord 0 c).symm
    have h1 : bQ.repr (t⁻¹ * L.E (wVec c) f₂) 1 = N_B 1 c := (hNB_coord 1 c).symm
    rw [h0, h1] at hsum
    have hm := congrArg (fun z => t * z) hsum
    simp only [Algebra.smul_def, mul_one] at hm
    rw [← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul] at hm
    exact hm
  have hNA01 : N_A 0 1 = 0 := hNA_tri 0 1 (by decide)
  have hNB01 : N_B 0 1 = 0 := hNB_tri 0 1 (by decide)
  let a₁ := 2 * L.σ₁ (C.mat 2 0)
  let a₂ := 2 * L.σ₁ (C.mat 0 2)
  let b := L.σ₁ (C.mat 1 1)
  have hP_entry : ∀ i j : Fin 2,
      (P_Z i j : ℝ) =
        let ξ := L.E (u (Fin.castAdd 6 i)) f₁
        let η := L.E (wVec (Fin.castAdd 2 j)) f₂
        a₁ * L.σ₁ ξ * L.σ₁ η +
        b * (L.σ₁ ξ * L.σ₂ η + L.σ₂ ξ * L.σ₁ η) +
        a₂ * L.σ₂ ξ * L.σ₂ η := by
    intro i j
    dsimp [P_Z]
    rw [← hP_fn i j]
    have hf1_wj : L.E f₁ (wVec (Fin.castAdd 2 j)) = 0 := by
      rw [altForm_skew L.E L.E_alt, (hw_orth (Fin.castAdd 2 j)).2, neg_zero]
    exact pureDeg4_eval_orthog_f1 L C _ f₁ _ f₂ hf1_wj Q.f₁_f₂
  have hP_det_R : ((P_Z.det : ℤ) : ℝ) =
      (NumberField.discr F : ℝ) * (qNorm s : ℝ) * (qNorm t : ℝ) *
        (N_A 0 0 * N_A 1 1 : ℝ) * (N_B 0 0 * N_B 1 1 : ℝ) * (a₁ * a₂ - b ^ 2) := by
    rw [Matrix.det_fin_two]
    push_cast
    rw [hP_entry 0 0, hP_entry 1 1, hP_entry 0 1, hP_entry 1 0]
    dsimp only
    have hc0_6 : Fin.castAdd 6 (0 : Fin 2) = 0 := rfl
    have hc1_6 : Fin.castAdd 6 (1 : Fin 2) = 1 := rfl
    have hc0_2 : Fin.castAdd 2 (0 : Fin 2) = 0 := rfl
    have hc1_2 : Fin.castAdd 2 (1 : Fin 2) = 1 := rfl
    rw [hc0_6, hc1_6, hc0_2, hc1_2,
      hξ_repr 0, hξ_repr 1, hη_repr 0, hη_repr 1, hNA01, hNB01]
    simp only [map_mul, map_add, map_algebraMap_rat, Rat.cast_zero, zero_add]
    have hdiscr := discr_cast_real_eq_sub_sq L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj b_int hb0
    have hns := qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj s
    have hnt := qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj t
    rw [hdiscr, hns, hnt]
    dsimp [ω_F]
    ring
  have hvp_Q := varpi_eq_four_mul_orthogSymp_det L b_int hb0 Q
  dsimp only [bQ, b8, M_Q] at hvp_Q
  have hW_Q : L.varpi / 4 =
      (NumberField.discr F : ℝ) ^ 2 * (qNorm s : ℝ) * (qNorm t : ℝ) *
        ((N_A 0 0 * N_A 1 1 * N_A 2 2 * N_A 3 3 *
          (N_B 0 0 * N_B 1 1 * N_B 2 2 * N_B 3 3) : ℚ) : ℝ) := by
    rw [hvp_Q, hMQ_prod]
    dsimp [Q, s, t]
    push_cast
    ring
  have hDz_R : (D_z : ℝ) =
      (NumberField.discr F : ℝ) *
        ((N_A 2 2 * N_A 3 3 * N_B 2 2 * N_B 3 3 * (P_Z.det : ℚ) : ℚ) : ℝ) := by
    rw [← hDz]
    dsimp [HermitianModelClass.deg4Invariant]
    change (L.varpi / 4) * (a₁ * a₂ - b ^ 2) = _
    rw [hW_Q]
    simp only [Rat.cast_mul, Rat.cast_intCast]
    rw [hP_det_R]
    ring
  have hd_ge5 := (five_le_discr_and_mod_four L.finrank_eq_two L.σ₁ L.σ₂
    L.embeddings_ne L.σ₂_eq_conj).1
  have hdQ_ne : (NumberField.discr F : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : NumberField.discr F ≠ 0)
  have hDz_Q : (D_z : ℚ) =
      (NumberField.discr F : ℚ) *
        (N_A 2 2 * N_A 3 3 * N_B 2 2 * N_B 3 3 * (P_Z.det : ℚ)) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast at hDz_R ⊢
    exact hDz_R
  have hquot : (D_z : ℚ) / (NumberField.discr F : ℚ) =
      N_A 2 2 * N_A 3 3 * N_B 2 2 * N_B 3 3 * (P_Z.det : ℚ) := by
    rw [hDz_Q, mul_div_cancel_left₀ _ hdQ_ne]
  rw [hquot]
  exact ((((hNA_pint 2 2).mul hp (hNA_pint 3 3)).mul hp (hNB_pint 2 2)).mul hp
    (hNB_pint 3 3)).mul hp (isPIntegral_intCast hp P_Z.det)

end LocalRamifiedFactorization

/-- **Saller's Theorem 5.6 Across All Full `ℤ`-Lattices** (`DOI: 10.5281/zenodo.23682740, pp. 29–30`):
in Saller's notation `Q_m + ρ Θ₁ Θ₂` (`Q_m = σ₁(m) Θ₁² + σ₂(m) Θ₂²`, `m = C.mat 2 0`,
`ρ = σ₁(C.mat 1 1)`), Saller proves `ϖ (4 N(m) - ρ²) ∈ 4 d_F ℤ`, i.e.,
`C.deg4Invariant L = (ϖ / 4) (4 N(m) - ρ²) ∈ d_F ℤ`, for every real quadratic field `F`, every
nondegenerate `F`-bilinear alternating form `E` on `F⁴`, every full `ℤ`-lattice `Λ ⊂ F⁴`, and
every exterior-integral class `C ∈ L_R(Λ)` (`deg4Invariant` depends only on `C.degreeForm L 2`). -/
theorem saller_theorem_5_6_deg4_divisibility
    {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (C : HermitianModelClass F)
    (hint : C.IsIntegralOn L) :
    ∃ k : ℤ, C.deg4Invariant L = (NumberField.discr F * k : ℝ) := by
  obtain ⟨D_z, hDz⟩ := deg4Invariant_int_of_isIntegralOn L C hint
  have hd_ge5 := (five_le_discr_and_mod_four L.finrank_eq_two L.σ₁ L.σ₂
    L.embeddings_ne L.σ₂_eq_conj).1
  have hd_ne : NumberField.discr F ≠ 0 := by omega
  have hdvd : NumberField.discr F ∣ D_z :=
    int_dvd_of_ramified_primes_isPIntegral hd_ne (fun p hp hpdvd =>
      local_ramified_deg4_isPIntegral L C hint hDz hp hpdvd)
  rcases hdvd with ⟨k, rfl⟩
  exact ⟨k, by rw [hDz]; push_cast; rfl⟩

end TruthMines.Results.RMQuarticDivisibility
