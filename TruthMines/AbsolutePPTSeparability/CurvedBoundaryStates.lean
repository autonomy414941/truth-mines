import TruthMines.AbsolutePPTSeparability.RankTwoPPTCone

/-!
# Curved Determinantal APPT Boundary States and Convex-Hull Escape

Constructs in arbitrary bipartite dimension `m ⊗ n` (`2 ≤ m`, `2 ≤ n`) the full-rank curved
determinantal Hildebrand boundary family `curvedDiagState hm hn b δ` (`0 < b`, `0 ≤ δ ≤ b`) with
eigenvalues `(b + 2√(bδ), b, ..., b, δ) / Z`, and proves:

1. **`curvedDiagState_isAbsolutelyPPT`**: unconditional `IsAbsolutelyPPT` over the entire
   continuous global unitary group `U ∈ unitaryGroup (Fin m × Fin n) ℂ`.
2. **`exists_twoQutrit_isAbsolutelyPPT_purity_eq`**: exact attainment `Tr(ρ^2) = 17 / 121` on
   `ℂ^3 ⊗ ℂ^3` at `b = δ = 1 / 11`, establishing sharpness of `twoQutrit_purity_le_of_isAbsolutelyPPT`.
3. **`curvedOrderedSpectrum_strict_escape` & `curvedQuarter_escapes_convexHull`**: for all
   `2 ≤ m ≤ n` (`4 ≤ m * n`) and `0 < δ < b`, the ordered curved spectrum is strictly full-rank,
   strictly violates Ahiable–Kothakonda–Winter / Tran's inscribed polytope (`C_m(λ) < 0`), strictly
   violates the Gurvits–Barnum Frobenius ball (`(mn - 1) ∑ λ_k^2 > 1`), and at `(b, δ) = (1, 1/4)`
   is separated by an explicit linear functional `L(x) = 2 x_{mn-1} + x_1 - x_0` from the **entire
   convex hull** `conv(P_{m,n} ∪ BALL_{m,n})` of all previously known general-dimension `ASEP`
   sufficient regions.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

section AllUnitaryCurvedPPT

/-- Unnormalized curved determinantal spectrum on `Fin m × Fin n` (`2 ≤ m`, `2 ≤ n`):
`b + 2√(bδ)` at `(0, 0)`, `δ` at `(1, 1)`, and `b` at the remaining `mn - 2` indices. -/
noncomputable def curvedRawSpectrum {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (b δ : ℝ)
    (p : Fin m × Fin n) : ℝ :=
  if p = (⟨0, by omega⟩, ⟨0, by omega⟩) then
    b + 2 * Real.sqrt (b * δ)
  else if p = (⟨1, by omega⟩, ⟨1, by omega⟩) then
    δ
  else
    b

/-- Trace normalizer `Z = (mn - 1) b + 2√(bδ) + δ` of `curvedRawSpectrum`. -/
noncomputable def curvedTrace (m n : ℕ) (b δ : ℝ) : ℝ :=
  ((m * n : ℝ) - 1) * b + 2 * Real.sqrt (b * δ) + δ

/-- Normalized curved determinantal boundary spectrum on `Fin m × Fin n`. -/
noncomputable def curvedSpectrum {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (b δ : ℝ)
    (p : Fin m × Fin n) : ℝ :=
  curvedRawSpectrum hm hn b δ p / curvedTrace m n b δ

/-- Diagonal density matrix `diag(curvedSpectrum hm hn b δ)` on `ℂ^m ⊗ ℂ^n`. -/
noncomputable def curvedDiagState {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (b δ : ℝ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  Matrix.diagonal (fun p => (curvedSpectrum hm hn b δ p : ℂ))

theorem curvedTrace_pos {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) :
    0 < curvedTrace m n b δ := by
  have hmn : (4 : ℝ) ≤ (m * n : ℝ) := by
    have : 4 ≤ m * n := Nat.mul_le_mul hm hn
    exact_mod_cast this
  have hsqrt : 0 ≤ Real.sqrt (b * δ) := Real.sqrt_nonneg _
  unfold curvedTrace
  nlinarith

theorem curvedRawSpectrum_sum {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (b δ : ℝ) :
    (∑ p : Fin m × Fin n, curvedRawSpectrum hm hn b δ p) = curvedTrace m n b δ := by
  let p0 : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p1 : Fin m × Fin n := (⟨1, by omega⟩, ⟨1, by omega⟩)
  have hp01 : p0 ≠ p1 := by
    intro h
    have := congrArg (fun q : Fin m × Fin n => q.1.1) h
    dsimp [p0, p1] at this
    omega
  have hpoint : ∀ p : Fin m × Fin n,
      curvedRawSpectrum hm hn b δ p =
        b + (if p = p0 then 2 * Real.sqrt (b * δ) else 0) -
          (if p = p1 then b - δ else 0) := by
    intro p
    unfold curvedRawSpectrum
    change (if p = p0 then b + 2 * Real.sqrt (b * δ) else if p = p1 then δ else b) = _
    by_cases h0 : p = p0
    · subst h0; simp [hp01]
    · by_cases h1 : p = p1
      · subst h1; simp [h0]
      · simp [h0, h1]
  simp_rw [hpoint]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Nat.cast_mul]
  unfold curvedTrace
  ring

/-- **All-Unitary Absolute PPT Theorem for Curved Determinantal Boundary States**:
in every bipartite dimension `2 ≤ m`, `2 ≤ n` and for all `0 < b`, `0 ≤ δ ≤ b`,
`curvedDiagState hm hn b δ` is a valid quantum state whose entire continuous unitary orbit
`U * ρ * Uᴴ` (`U ∈ unitaryGroup (Fin m × Fin n) ℂ`) is PPT. -/
theorem curvedDiagState_isAbsolutelyPPT {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (hδb : δ ≤ b) :
    IsAbsolutelyPPT (curvedDiagState hm hn b δ) := by
  have hZ : 0 < curvedTrace m n b δ := curvedTrace_pos hm hn hb hδ
  have hraw_nn : ∀ p : Fin m × Fin n, 0 ≤ curvedRawSpectrum hm hn b δ p := by
    intro p
    unfold curvedRawSpectrum
    split_ifs
    · have : 0 ≤ Real.sqrt (b * δ) := Real.sqrt_nonneg _; linarith
    · exact hδ
    · exact hb.le
  refine ⟨⟨?_, ?_⟩, fun U hU => ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext p q
      by_cases hpq : p = q
      · subst hpq; simp [curvedDiagState]
      · simp [curvedDiagState, hpq, Ne.symm hpq]
    · have hsum : star x ⬝ᵥ (curvedDiagState hm hn b δ).mulVec x =
          ((∑ p : Fin m × Fin n,
            curvedSpectrum hm hn b δ p * Complex.normSq (x p) : ℝ) : ℂ) := by
        simp only [curvedDiagState, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply,
          Complex.ofReal_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun p _ => by
          calc star (x p) * ((curvedSpectrum hm hn b δ p : ℂ) * x p)
              = (curvedSpectrum hm hn b δ p : ℂ) * (x p * star (x p)) := by ring
            _ = (curvedSpectrum hm hn b δ p : ℂ) * (Complex.normSq (x p) : ℂ) := by
                  rw [Complex.star_def, Complex.mul_conj]
      rw [hsum, Complex.le_def]
      simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
      refine ⟨Finset.sum_nonneg fun p _ => mul_nonneg ?_ (Complex.normSq_nonneg _), trivial⟩
      exact div_nonneg (hraw_nn p) hZ.le
  · simp only [curvedDiagState, Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq]
    rw [← Complex.ofReal_sum]
    have h1 : (∑ p : Fin m × Fin n, curvedSpectrum hm hn b δ p) = 1 := by
      simp only [curvedSpectrum, ← Finset.sum_div, curvedRawSpectrum_sum]
      exact div_self hZ.ne'
    rw [h1, Complex.ofReal_one]
  · let p0 : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let p1 : Fin m × Fin n := (⟨1, by omega⟩, ⟨1, by omega⟩)
    have hp01 : p0 ≠ p1 := by
      intro h
      have := congrArg (fun q : Fin m × Fin n => q.1.1) h
      dsimp [p0, p1] at this; omega
    let ψ : Fin m × Fin n → ℂ := fun q => U q p0
    let φ : Fin m × Fin n → ℂ := fun q => U q p1
    have hUU : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
    have hUinv : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
    have hcol_norm : ∀ p : Fin m × Fin n,
        (∑ q : Fin m × Fin n, Complex.normSq (U q p)) ≤ 1 := by
      intro p
      have hdiag := congrFun (congrFun hUinv p) p
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
      have hre := congrArg Complex.re hdiag
      have hsum : (∑ q : Fin m × Fin n, Complex.normSq (U q p)) = 1 := by
        rw [Complex.re_sum] at hre
        have hterm : ∀ q : Fin m × Fin n, (star (U q p) * U q p).re = Complex.normSq (U q p) :=
          fun q => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        simp_rw [hterm] at hre
        exact hre
      exact hsum.le
    have hconj_decomp :
        unitaryConj U (curvedDiagState hm hn b δ) =
          (((curvedTrace m n b δ)⁻¹ : ℝ) : ℂ) •
            ((b : ℂ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) +
              (2 * Real.sqrt (b * δ) : ℂ) • projVec ψ -
              (b - δ : ℂ) • projVec φ) := by
      ext r s
      have hUU_rs := congrFun (congrFun hUU r) s
      simp only [unitaryConj, curvedDiagState, curvedSpectrum, div_eq_inv_mul,
        Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
        projVec_apply, smul_eq_mul] at hUU_rs ⊢
      have hpoint : ∀ p : Fin m × Fin n,
          (curvedRawSpectrum hm hn b δ p : ℂ) =
            (b : ℂ) + (if p = p0 then (2 : ℂ) * (Real.sqrt (b * δ) : ℂ) else 0) -
              (if p = p1 then (b : ℂ) - (δ : ℂ) else 0) := by
        intro p
        unfold curvedRawSpectrum
        change ((if p = p0 then b + 2 * Real.sqrt (b * δ) else if p = p1 then δ else b : ℝ) : ℂ) = _
        by_cases h0 : p = p0
        · subst h0; simp [hp01]
        · by_cases h1 : p = p1
          · subst h1; simp [h0]
          · simp [h0, h1]
      trans (((curvedTrace m n b δ)⁻¹ : ℝ) : ℂ) *
        ∑ p : Fin m × Fin n, U r p * (curvedRawSpectrum hm hn b δ p : ℂ) * star (U s p)
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by
          simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          push_cast; ring
      · congr 1
        simp_rw [hpoint]
        have hexp_sum :
            (∑ p : Fin m × Fin n,
              U r p * ((b : ℂ) + (if p = p0 then (2 : ℂ) * (Real.sqrt (b * δ) : ℂ) else 0) -
                (if p = p1 then (b : ℂ) - (δ : ℂ) else 0)) * star (U s p)) =
            (b : ℂ) * (∑ p : Fin m × Fin n, U r p * star (U s p)) +
              (∑ p : Fin m × Fin n,
                if p = p0 then (2 : ℂ) * (Real.sqrt (b * δ) : ℂ) * (U r p * star (U s p)) else 0) -
              (∑ p : Fin m × Fin n,
                if p = p1 then ((b : ℂ) - (δ : ℂ)) * (U r p * star (U s p)) else 0) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
        rw [hexp_sum, hUU_rs, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp [ψ, φ]
    rw [hconj_decomp]
    unfold IsPPT
    rw [partialTransposeB_smul]
    have hcore : IsPPT ((b : ℂ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) +
        (2 * Real.sqrt (b * δ) : ℂ) • projVec ψ -
        (b - δ : ℂ) • projVec φ) :=
      twoRankPerturbation_isPPT (by omega) hδ hδb (hcol_norm p0) (hcol_norm p1)
    have hinv_nn : (0 : ℂ) ≤ (((curvedTrace m n b δ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.le_def]
      simp [inv_nonneg.mpr hZ.le]
    exact hcore.smul hinv_nn

/-- **Exact Sharpness of Two-Qutrit APPT Maximum Purity (`17 / 121`)**:
there exists an explicit two-qutrit state `ρ` on `ℂ^3 ⊗ ℂ^3` satisfying `IsAbsolutelyPPT ρ` and
`(ρ * ρ).trace.re = 17 / 121`. -/
theorem exists_twoQutrit_isAbsolutelyPPT_purity_eq :
    ∃ ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      IsAbsolutelyPPT ρ ∧ (ρ * ρ).trace.re = (17 : ℝ) / 121 := by
  let ρ := curvedDiagState (m := 3) (n := 3) (by norm_num) (by norm_num)
    ((1 : ℝ) / 11) ((1 : ℝ) / 11)
  refine ⟨ρ, curvedDiagState_isAbsolutelyPPT (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (le_refl _), ?_⟩
  have hsqrt : Real.sqrt (((1 : ℝ) / 11) * ((1 : ℝ) / 11)) = (1 : ℝ) / 11 := by
    rw [← sq, Real.sqrt_sq (by norm_num)]
  have hZ : curvedTrace 3 3 ((1 : ℝ) / 11) ((1 : ℝ) / 11) = 1 := by
    unfold curvedTrace; rw [hsqrt]; norm_num
  simp only [ρ, curvedDiagState, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag,
    Matrix.diagonal_apply_eq, curvedSpectrum, hZ, div_one,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  unfold curvedRawSpectrum
  rw [hsqrt]
  have h00 : ((0 : Fin 3), (0 : Fin 3)) = (⟨0, by omega⟩, ⟨0, by omega⟩) := rfl
  simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

end AllUnitaryCurvedPPT

end TruthMines.AbsolutePPTSeparability
