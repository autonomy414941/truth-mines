module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Integrality and logarithmic spectral-density bounds for PSD integer matrices

For a square integer matrix `M : Matrix ι ι ℤ` whose complexification `A = M.map Int.cast` is
positive semidefinite, its eigenvalues `λ_i` are nonnegative real numbers and its characteristic
polynomial over `ℤ` factors over `ℂ` as `X^z * ∏_{λ_i > 0} (X - C λ_i)`, where `z` is the
multiplicity of `0` (equal to `dim_ℂ ker A`). The coefficient of `X^z` is a nonzero integer equal
to `± ∏_{λ_i > 0} λ_i`, giving Lück's fundamental integrality inequality:

* `prod_pos_eigenvalues_ge_one`: `1 ≤ ∏ i with 0 < λ_i, λ_i`.
* `card_small_pos_eigenvalues_le`: if all `λ_i ≤ K` with `1 ≤ K`, then for every `ε ∈ (0, 1)`,
  `#{i | 0 < λ_i ≤ ε} ≤ |ι| · log K / (-log ε)`.
* `sum_one_sub_div_pow_bounds`: combining this with the polynomial `q_m(t) = (1 - t / K)^m` yields
  `dim_ℂ ker A ≤ ∑ i, (1 - λ_i / K)^m ≤ dim_ℂ ker A + |ι| · (log K / (-log ε) + (1 - ε / K)^m)`.
* `trace_aeval_eq_sum_eigenvalues`: for any Hermitian matrix `A` and polynomial `p : ℂ[X]`,
  `trace (aeval A p) = ∑ i, p.eval (λ_i)`.

## References

* W. Lück, *Approximating `L²`-invariants by their finite-dimensional analogues*, GAFA 4 (1994),
  455–481, Lemma 2.5.
* W. Lück, *L²-Invariants: Theory and Applications to Geometry and K-Theory*, Lemma 13.7.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Matrix

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.L2Invariants

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a Hermitian complex matrix `A` and any polynomial `p : ℂ[X]`, `trace (aeval A p)` equals
the sum of `p.eval` over the eigenvalues of `A`. -/
theorem trace_aeval_eq_sum_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (p : Polynomial ℂ) :
    (Polynomial.aeval A p).trace = ∑ i : ι, p.eval (hA.eigenvalues i : ℂ) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary.val
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU_mul' : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hspec : A = U * D * star U := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  let φ : Matrix ι ι ℂ →ₐ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun X => U * X * star U
      map_one' := by simp [hU_mul]
      map_mul' := fun X Y => by
        calc U * (X * Y) * star U
            = U * X * (star U * U) * Y * star U := by rw [hU_mul']; simp [mul_assoc]
          _ = (U * X * star U) * (U * Y * star U) := by simp [mul_assoc]
      map_zero' := by simp
      map_add' := fun X Y => by simp [mul_add, add_mul]
      commutes' := fun c => by
        have hcomm : algebraMap ℂ (Matrix ι ι ℂ) c * star U =
            star U * algebraMap ℂ (Matrix ι ι ℂ) c := Algebra.commutes c (star U)
        calc U * algebraMap ℂ (Matrix ι ι ℂ) c * star U
            = U * (star U * algebraMap ℂ (Matrix ι ι ℂ) c) := by rw [mul_assoc, hcomm]
          _ = (U * star U) * algebraMap ℂ (Matrix ι ι ℂ) c := by rw [← mul_assoc]
          _ = algebraMap ℂ (Matrix ι ι ℂ) c := by rw [hU_mul, one_mul] }
  have hconj : Polynomial.aeval A p = U * Polynomial.aeval D p * star U := by
    have := Polynomial.aeval_algHom_apply φ D p
    rw [hspec]
    exact this
  let dAlg : (ι → ℂ) →ₐ[ℂ] Matrix ι ι ℂ :=
    { toFun := Matrix.diagonal
      map_one' := Matrix.diagonal_one
      map_mul' := fun x y => (Matrix.diagonal_mul_diagonal x y).symm
      map_zero' := Matrix.diagonal_zero
      map_add' := fun x y => (Matrix.diagonal_add x y).symm
      commutes' := fun c => by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Algebra.algebraMap_eq_smul_one]
        · simp [hij, Algebra.algebraMap_eq_smul_one] }
  have hdiag : Polynomial.aeval D p = Matrix.diagonal (fun i => p.eval (hA.eigenvalues i : ℂ)) := by
    have := Polynomial.aeval_algHom_apply dAlg (fun i => (hA.eigenvalues i : ℂ)) p
    change Polynomial.aeval (dAlg (fun i => (hA.eigenvalues i : ℂ))) p = _
    rw [this]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [dAlg, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.diagonal_apply_eq]
      have hev := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : ι => ℂ) i)
        (fun i => (hA.eigenvalues i : ℂ)) p
      exact hev.symm.trans (by simp [Polynomial.aeval_def])
    · simp [dAlg, hij]
  rw [hconj, Matrix.trace_mul_comm, ← mul_assoc, hU_mul', one_mul, hdiag, Matrix.trace_diagonal]

/-- The multiplicity of `0` as an eigenvalue of a Hermitian matrix equals `dim_ℂ (ker A.mulVecLin)`. -/
theorem card_eigenvalues_eq_zero_eq_finrank_ker {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (Finset.univ.filter fun i : ι => hA.eigenvalues i = 0).card =
      Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
  have hrk : A.rank = (Finset.univ.filter fun i : ι => hA.eigenvalues i ≠ 0).card := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hpart : (Finset.univ.filter fun i : ι => hA.eigenvalues i = 0).card +
      (Finset.univ.filter fun i : ι => hA.eigenvalues i ≠ 0).card = Fintype.card ι := by
    simpa [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i : ι => hA.eigenvalues i = 0)
  have hrn : Module.finrank ℂ (LinearMap.range A.mulVecLin) +
      Module.finrank ℂ (LinearMap.ker A.mulVecLin) = Fintype.card ι := by
    have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    simpa [Module.finrank_pi] using this
  have hrank : Module.finrank ℂ (LinearMap.range A.mulVecLin) = A.rank := rfl
  omega

/-- **Lück's integrality inequality.** For any integer matrix `M` whose complexification `A` is
positive semidefinite, the product of the strictly positive eigenvalues of `A` is at least `1`. -/
theorem prod_pos_eigenvalues_ge_one (M : Matrix ι ι ℤ)
    (hA : (M.map (Int.castRingHom ℂ)).PosSemidef) :
    (1 : ℝ) ≤ ∏ i ∈ Finset.univ.filter (fun i : ι => 0 < hA.isHermitian.eigenvalues i),
      hA.isHermitian.eigenvalues i := by
  classical
  set A := M.map (Int.castRingHom ℂ)
  set eig : ι → ℝ := hA.isHermitian.eigenvalues
  set sZero := Finset.univ.filter fun i : ι => eig i = 0
  set sPos := Finset.univ.filter fun i : ι => 0 < eig i
  have hdisj : Disjoint sZero sPos :=
    Finset.disjoint_filter.mpr fun i _ h0 hp => by linarith
  have hunion : sZero ∪ sPos = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sZero,
      sPos]
    exact (eq_or_lt_of_le (hA.eigenvalues_nonneg i)).imp Eq.symm id
  have hfact : A.charpoly = Polynomial.X ^ sZero.card *
      ∏ i ∈ sPos, (Polynomial.X - Polynomial.C (eig i : ℂ)) := by
    rw [hA.isHermitian.charpoly_eq, ← hunion, Finset.prod_union hdisj]
    congr 1
    calc ∏ i ∈ sZero, (Polynomial.X - Polynomial.C (eig i : ℂ))
        = ∏ _i ∈ sZero, (Polynomial.X : Polynomial ℂ) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have h0 : eig i = 0 := (Finset.mem_filter.mp hi).2
          simp [h0]
      _ = Polynomial.X ^ sZero.card := Finset.prod_const _
  have hcoeffC : A.charpoly.coeff sZero.card =
      (-1 : ℂ) ^ sPos.card * ∏ i ∈ sPos, (eig i : ℂ) := by
    rw [hfact,
      show (Polynomial.X ^ sZero.card *
          ∏ i ∈ sPos, (Polynomial.X - Polynomial.C (eig i : ℂ))).coeff sZero.card =
        (Polynomial.X ^ sZero.card *
          ∏ i ∈ sPos, (Polynomial.X - Polynomial.C (eig i : ℂ))).coeff (0 + sZero.card) by simp,
      Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    calc ∏ i ∈ sPos, -(eig i : ℂ)
        = ∏ i ∈ sPos, (-1 : ℂ) * (eig i : ℂ) := by
          refine Finset.prod_congr rfl fun i _ => by ring
      _ = (∏ _i ∈ sPos, (-1 : ℂ)) * ∏ i ∈ sPos, (eig i : ℂ) := Finset.prod_mul_distrib
      _ = (-1 : ℂ) ^ sPos.card * ∏ i ∈ sPos, (eig i : ℂ) := by rw [Finset.prod_const]
  have hmap : A.charpoly = M.charpoly.map (Int.castRingHom ℂ) :=
    Matrix.charpoly_map M (Int.castRingHom ℂ)
  let c : ℤ := M.charpoly.coeff sZero.card
  have hc_eq : (c : ℂ) = (-1 : ℂ) ^ sPos.card * ∏ i ∈ sPos, (eig i : ℂ) := by
    rw [← hcoeffC, hmap, Polynomial.coeff_map]
    rfl
  set P : ℝ := ∏ i ∈ sPos, eig i
  have hP_pos : 0 < P := Finset.prod_pos fun i hi => (Finset.mem_filter.mp hi).2
  have hnorm : |(c : ℝ)| = P := by
    have h1 := congrArg norm hc_eq
    have hl : ‖(c : ℂ)‖ = |(c : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have hr : ‖(-1 : ℂ) ^ sPos.card * ∏ i ∈ sPos, (eig i : ℂ)‖ = P := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        ← Complex.ofReal_prod, Complex.norm_real, Real.norm_of_nonneg hP_pos.le]
    linarith
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, abs_zero] at hnorm
    linarith
  have h1le : (1 : ℝ) ≤ |(c : ℝ)| := by
    have := Int.one_le_abs hc_ne
    exact_mod_cast this
  linarith

/-- **Lück's uniform logarithmic spectral-density bound near `0`.** If `M : Matrix ι ι ℤ` has
positive semidefinite complexification `A` with all eigenvalues in `[0, K]` (`1 ≤ K`), then for
every `ε ∈ (0, 1)`, the number of eigenvalues in `(0, ε]` is at most
`|ι| · log K / (-log ε)`. -/
theorem card_small_pos_eigenvalues_le (M : Matrix ι ι ℤ)
    (hA : (M.map (Int.castRingHom ℂ)).PosSemidef)
    {K : ℝ} (hK : 1 ≤ K) (hbound : ∀ i : ι, hA.isHermitian.eigenvalues i ≤ K)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((Finset.univ.filter fun i : ι =>
        0 < hA.isHermitian.eigenvalues i ∧ hA.isHermitian.eigenvalues i ≤ ε).card : ℝ) ≤
      (Fintype.card ι : ℝ) * (Real.log K / (-Real.log ε)) := by
  set eig : ι → ℝ := hA.isHermitian.eigenvalues
  set sPos := Finset.univ.filter fun i : ι => 0 < eig i
  set sSmall := Finset.univ.filter fun i : ι => 0 < eig i ∧ eig i ≤ ε
  set sLarge := Finset.univ.filter fun i : ι => ε < eig i
  have hdisj : Disjoint sSmall sLarge :=
    Finset.disjoint_filter.mpr fun i _ h1 h2 => by linarith
  have hunion : sSmall ∪ sLarge = sPos := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sSmall, sLarge,
      sPos]
    constructor
    · rintro (⟨h, _⟩ | h)
      · exact h
      · linarith
    · intro h
      by_cases hle : eig i ≤ ε
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr (lt_of_not_ge hle)
  have hprod_ge : (1 : ℝ) ≤ ∏ i ∈ sPos, eig i := prod_pos_eigenvalues_ge_one M hA
  have hprod_bound : ∀ (s : Finset ι) (c : ℝ), 0 ≤ c →
      (∀ i ∈ s, 0 ≤ eig i ∧ eig i ≤ c) → ∏ i ∈ s, eig i ≤ c ^ s.card := by
    intro s c hc
    induction s using Finset.cons_induction with
    | empty => intro _; simp
    | cons a s ha ih =>
      intro h
      rw [Finset.prod_cons, Finset.card_cons, pow_succ']
      exact mul_le_mul (h a (Finset.mem_cons_self a s)).2
        (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
        (Finset.prod_nonneg fun i hi => (h i (Finset.mem_cons_of_mem hi)).1) hc
  have hsmall_le : ∏ i ∈ sSmall, eig i ≤ ε ^ sSmall.card :=
    hprod_bound sSmall ε hε0.le fun i hi =>
      ⟨(Finset.mem_filter.mp hi).2.1.le, (Finset.mem_filter.mp hi).2.2⟩
  have hlarge_le : ∏ i ∈ sLarge, eig i ≤ K ^ sLarge.card :=
    hprod_bound sLarge K (by linarith) fun i hi =>
      ⟨by linarith [(Finset.mem_filter.mp hi).2], hbound i⟩
  have hcard_le : sLarge.card ≤ Fintype.card ι := by
    simpa [Finset.card_univ] using Finset.card_le_univ sLarge
  have hKpow : K ^ sLarge.card ≤ K ^ Fintype.card ι := pow_le_pow_right₀ hK hcard_le
  have hprod_le : ∏ i ∈ sPos, eig i ≤ ε ^ sSmall.card * K ^ Fintype.card ι := by
    rw [← hunion, Finset.prod_union hdisj]
    calc (∏ i ∈ sSmall, eig i) * ∏ i ∈ sLarge, eig i
        ≤ ε ^ sSmall.card * K ^ sLarge.card :=
          mul_le_mul hsmall_le hlarge_le
            (Finset.prod_nonneg fun i hi => by linarith [(Finset.mem_filter.mp hi).2])
            (pow_nonneg hε0.le _)
      _ ≤ ε ^ sSmall.card * K ^ Fintype.card ι :=
          mul_le_mul_of_nonneg_left hKpow (pow_nonneg hε0.le _)
  have h1le : (1 : ℝ) ≤ ε ^ sSmall.card * K ^ Fintype.card ι := hprod_ge.trans hprod_le
  have hlog_nonneg : 0 ≤ Real.log (ε ^ sSmall.card * K ^ Fintype.card ι) := by
    simpa using Real.log_le_log (by norm_num : (0 : ℝ) < 1) h1le
  rw [Real.log_mul (pow_pos hε0 _).ne' (pow_pos (by linarith : 0 < K) _).ne',
    Real.log_pow, Real.log_pow] at hlog_nonneg
  have hneg_pos : 0 < -Real.log ε := by
    linarith [Real.log_neg hε0 hε1]
  have hmul : (sSmall.card : ℝ) * (-Real.log ε) ≤ (Fintype.card ι : ℝ) * Real.log K := by
    linarith
  rw [mul_div_assoc', le_div_iff₀ hneg_pos]
  exact hmul

/-- **Eigenvalue sandwich for `q_m(t) = (1 - t / K)^m`.** Lower bound by the nullity and upper
bound by nullity plus Lück's spectral-density tail. -/
theorem sum_one_sub_div_pow_bounds (M : Matrix ι ι ℤ)
    (hA : (M.map (Int.castRingHom ℂ)).PosSemidef)
    {K : ℝ} (hK : 1 ≤ K) (hbound : ∀ i : ι, hA.isHermitian.eigenvalues i ≤ K)
    (m : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Module.finrank ℂ (LinearMap.ker (M.map (Int.castRingHom ℂ)).mulVecLin) : ℝ) ≤
        ∑ i : ι, (1 - hA.isHermitian.eigenvalues i / K) ^ m ∧
      ∑ i : ι, (1 - hA.isHermitian.eigenvalues i / K) ^ m ≤
        (Module.finrank ℂ (LinearMap.ker (M.map (Int.castRingHom ℂ)).mulVecLin) : ℝ) +
          (Fintype.card ι : ℝ) * (Real.log K / (-Real.log ε) + (1 - ε / K) ^ m) := by
  set eig : ι → ℝ := hA.isHermitian.eigenvalues
  set sZero := Finset.univ.filter fun i : ι => eig i = 0
  set sSmall := Finset.univ.filter fun i : ι => 0 < eig i ∧ eig i ≤ ε
  set sLarge := Finset.univ.filter fun i : ι => ε < eig i
  have hKpos : 0 < K := by linarith
  have hzcard : (sZero.card : ℝ) =
      (Module.finrank ℂ (LinearMap.ker (M.map (Int.castRingHom ℂ)).mulVecLin) : ℝ) := by
    exact_mod_cast card_eigenvalues_eq_zero_eq_finrank_ker hA.isHermitian
  have hterm_nonneg : ∀ i : ι, 0 ≤ (1 - eig i / K) ^ m := fun i =>
    pow_nonneg (by
      have : eig i / K ≤ 1 := (div_le_one hKpos).mpr (hbound i)
      linarith) m
  constructor
  · rw [← hzcard]
    calc (sZero.card : ℝ) = ∑ i ∈ sZero, (1 - eig i / K) ^ m := by
          trans ∑ _i ∈ sZero, (1 : ℝ)
          · simp
          · refine Finset.sum_congr rfl fun i hi => ?_
            have h0 : eig i = 0 := (Finset.mem_filter.mp hi).2
            rw [h0]; simp
      _ ≤ ∑ i : ι, (1 - eig i / K) ^ m :=
          Finset.sum_le_univ_sum_of_nonneg hterm_nonneg
  · have hpart : ∑ i : ι, (1 - eig i / K) ^ m =
        (∑ i ∈ sZero, (1 - eig i / K) ^ m) +
        (∑ i ∈ sSmall, (1 - eig i / K) ^ m) +
        (∑ i ∈ sLarge, (1 - eig i / K) ^ m) := by
      have hd1 : Disjoint sZero sSmall :=
        Finset.disjoint_filter.mpr fun i _ h0 ⟨hp, _⟩ => by linarith
      have hd2 : Disjoint (sZero ∪ sSmall) sLarge := by
        refine Finset.disjoint_left.mpr fun i hi hl => ?_
        have hgt : ε < eig i := (Finset.mem_filter.mp hl).2
        rcases Finset.mem_union.mp hi with hz | hs
        · linarith [(Finset.mem_filter.mp hz).2]
        · linarith [(Finset.mem_filter.mp hs).2.2]
      have hunion : sZero ∪ sSmall ∪ sLarge = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          sZero, sSmall, sLarge]
        rcases eq_or_lt_of_le (hA.eigenvalues_nonneg i) with h0 | hp
        · exact Or.inl (Or.inl h0.symm)
        · by_cases hle : eig i ≤ ε
          · exact Or.inl (Or.inr ⟨hp, hle⟩)
          · exact Or.inr (lt_of_not_ge hle)
      rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have hZ : ∑ i ∈ sZero, (1 - eig i / K) ^ m = (sZero.card : ℝ) := by
      trans ∑ _i ∈ sZero, (1 : ℝ)
      · refine Finset.sum_congr rfl fun i hi => ?_
        have h0 : eig i = 0 := (Finset.mem_filter.mp hi).2
        rw [h0]; simp
      · simp
    have hS : ∑ i ∈ sSmall, (1 - eig i / K) ^ m ≤ (sSmall.card : ℝ) := by
      calc ∑ i ∈ sSmall, (1 - eig i / K) ^ m
          ≤ ∑ _i ∈ sSmall, (1 : ℝ) := Finset.sum_le_sum fun i hi => by
            have h0 : 0 ≤ 1 - eig i / K := by
              have : eig i / K ≤ 1 := (div_le_one hKpos).mpr (hbound i)
              linarith
            have h1 : 1 - eig i / K ≤ 1 := by
              have : 0 ≤ eig i / K := div_nonneg (Finset.mem_filter.mp hi).2.1.le hKpos.le
              linarith
            exact pow_le_one₀ h0 h1
        _ = (sSmall.card : ℝ) := by simp
    have hL : ∑ i ∈ sLarge, (1 - eig i / K) ^ m ≤ (Fintype.card ι : ℝ) * (1 - ε / K) ^ m := by
      calc ∑ i ∈ sLarge, (1 - eig i / K) ^ m
          ≤ ∑ _i ∈ sLarge, (1 - ε / K) ^ m := Finset.sum_le_sum fun i hi => by
            have h0 : 0 ≤ 1 - eig i / K := by
              have : eig i / K ≤ 1 := (div_le_one hKpos).mpr (hbound i)
              linarith
            have hle : 1 - eig i / K ≤ 1 - ε / K := by
              have : ε / K ≤ eig i / K :=
                div_le_div_of_nonneg_right (Finset.mem_filter.mp hi).2.le hKpos.le
              linarith
            exact pow_le_pow_left₀ h0 hle m
        _ = (sLarge.card : ℝ) * (1 - ε / K) ^ m := by simp
        _ ≤ (Fintype.card ι : ℝ) * (1 - ε / K) ^ m := by
            have hcle : (sLarge.card : ℝ) ≤ Fintype.card ι := by
              exact_mod_cast (by simpa [Finset.card_univ] using Finset.card_le_univ sLarge)
            have hpnn : 0 ≤ (1 - ε / K) ^ m :=
              pow_nonneg (by
                have : ε / K ≤ 1 := (div_le_one hKpos).mpr (by linarith)
                linarith) m
            exact mul_le_mul_of_nonneg_right hcle hpnn
    have hdens := card_small_pos_eigenvalues_le M hA hK hbound hε0 hε1
    rw [hpart, hZ, ← hzcard]
    linarith

end TruthMines.Core.OperatorTheory.OperatorAlgebras.L2Invariants
