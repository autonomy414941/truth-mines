import TruthMines.PicardAndSuperellipticEffectiveShafarevich.CoprimeSuperellipticModels

/-!
# Class-Number-Free Polynomial Effective Shafarevich Theorem & Finiteness for Coprime Superelliptic and Nonspecial Picard Curves

This module establishes the Effective Shafarevich height theorem over `𝓞_K`, the non-PID global
discriminant-radical defect bound, and unconditional Shafarevich finiteness of `K`-isomorphism
classes for all coprime pointed superelliptic curves (`m ≥ 2`, `n ≥ 3`, `Nat.Coprime m n`) and all
nonspecial Picard curves (`m = 3`, `n = 4`, genus `3`), directly leveraging the shared
`TruthMines.Core` number-field Weil height, `S`-unit, and Minkowski fractional-ideal infrastructure
(`exists_minkowski_fractionalIdeal_generator`, `absoluteLogHeight`, `ordPlace`,
`siegelLogConductor`):

1. **Class-Number-Free Weighted Minkowski `𝓞_K`-Integral Depressed Model & Non-PID Radical Defect
   (`exists_integral_depressed_superelliptic_model_height_and_defect_le`)**:
   For every coprime pair `(m, n)` (`2 ≤ m`, `3 ≤ n`), every algebraic number field `K`, every
   `S : Finset (FinitePlace K)`, and every `W : CoprimeSuperellipticCurve K m n` satisfying
   `W.HasGoodReductionOutside S`, extracts via Minkowski's convex-body theorem on the weighted
   fractional ideal `𝔘 = ∏_v 𝔭_v^{-m_v}` (`m_v = min_{2 ≤ k ≤ n, c_k ≠ 0} ⌊ord_v(c_k) / (m k)⌋`)
   an explicit variable change `chg : CoprimeSuperellipticChange K m n` such that `W' := chg • W` is
   globally `𝓞_K`-integral and depressed (`W'.Q = 0` and `W'.P.coeff (n - 1) = 0`), with:
   - logarithmic Weil heights bounded linearly in `log |discr K| / [K : ℚ]`, `siegelLogConductor S`,
     and `∑_{k=2}^n h_K(projectiveRootInvariant f₁ k)`, and
   - non-PID discriminant-radical norm bounded by
     `∏_{v ∈ supp(W'.P.discr)} N(v) ≤ (3 m n)^{[K : ℚ]} √|discr K| ∏_{v ∈ S} N(v)`,
   with **zero** dependence on the class number `h_K`, `S`-class number `h_S`, or unit regulator
   `R_K`.
2. **Polynomial Effective Shafarevich Theorem for Coprime Superelliptic & Nonspecial Picard Curves
   (`coprime_superelliptic_effective_shafarevich`, `nonspecial_picard_effective_shafarevich`)**:
   Proves the existence of `C(m, n, d_max, ε) > 0` (independent of `K`, `h_K`, `h_S`, `R_K`, `S`,
   and `|S|`) such that every `W : CoprimeSuperellipticCurve K m n` (`[K : ℚ] ≤ d_max`) with good
   reduction outside `S` is `K`-isomorphic to a depressed `𝓞_K`-integral model `W' = chg • W` with
   `∀ i : ℕ, h_K(W'.P.coeff i) ≤ C * |discr K|^{m_n + ε} * (∏_{v ∈ S} N(v))^{m_n - 1 + ε}`
   (`m_n = n(n - 1)(n - 2)`; universal exponents **`24 + ε`** and **`23 + ε`** for nonspecial Picard
   curves `m = 3, n = 4`), resolving the global integral curve-model gap beyond Jacobian Faltings
   height bounds in de Jong–Rémond (*Algebra Number Theory* **5**(8), 2011, 1133–1143) and
   von Känel (*J. Théor. Nombres Bordeaux* **26**(2), 2014, p. 513 & Proposition 6.1).
3. **Unconditional Shafarevich Finiteness of `K`-Isomorphism Classes
   (`coprime_superelliptic_shafarevich_finiteness`, `nonspecial_picard_shafarevich_finiteness`)**:
   Combines the depressed `𝓞_K`-integral height bound with Northcott finiteness
   (`NumberField.finite_setOfPred_logHeight₁_le`) to prove that
   `{ c : CoprimeSuperellipticIsoClass K m n | c.HasGoodReductionOutside S }.Finite` holds
   unconditionally for every number field `K` and finite place set `S`.
-/

set_option autoImplicit false

noncomputable section

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Polynomial ENNReal NNReal
open NumberField Polynomial MeasureTheory
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich
open TruthMines.HyperellipticEffectiveShafarevich

namespace TruthMines.PicardAndSuperellipticEffectiveShafarevich

/-! ## Section 1: Integrality of Discriminants of Monic `𝓞_K`-Polynomials & Norm Helpers -/

private lemma finset_one_le_prod {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (f : ι → ℝ) (hf1 : ∀ x ∈ A, 1 ≤ f x) :
    (1 : ℝ) ≤ ∏ x ∈ A, f x := by
  induction A using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le
      (hf1 a (Finset.mem_cons_self a s))
      (ih fun b hb => hf1 b (Finset.mem_cons_of_mem hb))

private lemma finset_prod_le_prod_of_subset {ι : Type*} [DecidableEq ι]
    {A B : Finset ι} (hAB : A ⊆ B) (f : ι → ℝ) (hf1 : ∀ x, 1 ≤ f x) :
    (∏ x ∈ A, f x) ≤ ∏ x ∈ B, f x := by
  have hsplit : B = A ∪ (B \ A) := (Finset.union_sdiff_of_subset hAB).symm
  rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
  exact le_mul_of_one_le_right
    (Finset.prod_nonneg fun x _ => zero_le_one.trans (hf1 x))
    (finset_one_le_prod (B \ A) f fun x _ => hf1 x)

private lemma prod_union_le_prod_mul_prod {ι : Type*} [DecidableEq ι]
    (A B : Finset ι) (f : ι → ℝ) (hf1 : ∀ x, 1 ≤ f x) :
    (∏ x ∈ A ∪ B, f x) ≤ (∏ x ∈ A, f x) * (∏ x ∈ B, f x) := by
  rw [← Finset.prod_union_inter]
  have hinter_ge1 : (1 : ℝ) ≤ ∏ x ∈ A ∩ B, f x :=
    finset_one_le_prod (A ∩ B) f fun x _ => hf1 x
  have hunion_nn : 0 ≤ ∏ x ∈ A ∪ B, f x :=
    Finset.prod_nonneg fun x _ => zero_le_one.trans (hf1 x)
  exact le_mul_of_one_le_right hunion_nn hinter_ge1

lemma prod_sUnitSupport_natCast_absNorm_le {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm : m ≠ 0) :
    let hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
    (∏ v ∈ sUnitSupport (m : K) hm_ne, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
      (m : ℝ) ^ (Module.finrank ℚ K) := by
  intro hm_ne
  let S_m := sUnitSupport (m : K) hm_ne
  have hd_rpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  have hcond := siegelLogConductor_sUnitSupport_natCast_le (K := K) hm
  unfold siegelLogConductor at hcond
  have hsum_le :
      (∑ v ∈ S_m, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) := by
    have h1 := (div_le_iff₀ hd_rpos).mp hcond
    linarith
  have hv_pos : ∀ v : FinitePlace K,
      (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun v => by
    exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm)
  have hlog_prod :
      Real.log (∏ v ∈ S_m, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        Real.log ((m : ℝ) ^ (Module.finrank ℚ K)) := by
    rw [Real.log_prod fun v _ => (hv_pos v).ne', Real.log_pow]
    exact hsum_le
  exact (Real.log_le_log_iff
    (Finset.prod_pos fun v _ => hv_pos v)
    (pow_pos hm_rpos _)).mp hlog_prod

/-- Every monic separable polynomial `P : K[X]` of degree `n ≥ 1` with `𝓞_K`-integral coefficients
has `𝓞_K`-integral discriminant (`v P.discr ≤ 1` at every finite place `v : FinitePlace K`). -/
lemma monic_ringOfIntegers_poly_discr_finitePlace_le_one
    {K : Type*} [Field K] [NumberField K] {P : K[X]}
    (hmon : P.Monic) (hsep : P.Separable) {n : ℕ} (hdeg : P.natDegree = n) (hn1 : 1 ≤ n)
    (hint : ∀ i : ℕ, ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = P.coeff i) :
    ∀ v : FinitePlace K, v P.discr ≤ 1 := by
  let c_int : ℕ → 𝓞 K := fun i => Classical.choose (hint i)
  have hc_spec : ∀ i : ℕ, algebraMap (𝓞 K) K (c_int i) = P.coeff i :=
    fun i => Classical.choose_spec (hint i)
  let P_Z : (𝓞 K)[X] := X ^ n + ∑ i ∈ Finset.range n, C (c_int i) * X ^ i
  have hPZ_deg_sum_lt :
      (∑ i ∈ Finset.range n, C (c_int i) * (X : (𝓞 K)[X]) ^ i).degree <
        ((X : (𝓞 K)[X]) ^ n).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le (Finset.range n) _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi =>
      (Polynomial.degree_C_mul_X_pow_le i (c_int i)).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  have hPZ_mon : P_Z.Monic := (Polynomial.monic_X_pow n).add_of_left hPZ_deg_sum_lt
  have hPZ_map : P_Z.map (algebraMap (𝓞 K) K) = P := by
    ext i
    rw [Polynomial.coeff_map]
    dsimp only [P_Z]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
    by_cases hin : i < n
    · have hne : i ≠ n := ne_of_lt hin
      simp only [hne, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single i]
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
        exact hc_spec i
      · intro j _ hji
        simp [hji.symm]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hin))
    · by_cases hieq : i = n
      · rw [hieq]
        simp only [↓reduceIte, map_add, map_one]
        have hsum0 : (∑ j ∈ Finset.range n, (C (c_int j) * (X : (𝓞 K)[X]) ^ j).coeff n) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjn : j ≠ n := ne_of_lt (Finset.mem_range.mp hj)
          simp [hjn.symm]
        rw [hsum0, map_zero, add_zero]
        have hlc : P.coeff n = 1 := by
          have := hmon.leadingCoeff
          rwa [Polynomial.leadingCoeff, hdeg] at this
        exact hlc.symm
      · have hgt : n < i := by omega
        simp only [hieq, ↓reduceIte, zero_add]
        have hsum0 : (∑ j ∈ Finset.range n, (C (c_int j) * (X : (𝓞 K)[X]) ^ j).coeff i) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hji : j ≠ i := ne_of_lt ((Finset.mem_range.mp hj).trans hgt)
          simp [hji.symm]
        rw [hsum0, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt)]
  have hdiscr_int_Z : IsIntegral ℤ P.discr := by
    let G₀ := P.SplittingField
    have : CharZero G₀ := charZero_of_ringHom (algebraMap K G₀)
    have : IsScalarTower ℚ K G₀ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    have : FiniteDimensional ℚ G₀ := Module.Finite.trans K G₀
    have : NumberField G₀ := {}
    have : IsScalarTower ℤ (𝓞 K) G₀ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
    have hsp₀ : (P.map (algebraMap K G₀)).Splits := Polynomial.SplittingField.splits P
    have hprod₀ := prod_root_diffs_eq_sign_mul_discr hmon hsep (by rw [hdeg]; exact hn1) hsp₀
    dsimp only at hprod₀
    have hPZ_G₀ : P_Z.map (algebraMap (𝓞 K) G₀) = P.map (algebraMap K G₀) := by
      have h1 : (P_Z.map (algebraMap (𝓞 K) K)).map (algebraMap K G₀) =
          P.map (algebraMap K G₀) :=
        congrArg (Polynomial.map (algebraMap K G₀)) hPZ_map
      rw [Polynomial.map_map] at h1
      have hcomp : (algebraMap K G₀).comp (algebraMap (𝓞 K) K) = algebraMap (𝓞 K) G₀ :=
        RingHom.ext fun x => (IsScalarTower.algebraMap_apply (𝓞 K) K G₀ x).symm
      rwa [hcomp] at h1
    have hroot_int : ∀ α ∈ (P.map (algebraMap K G₀)).roots.toFinset, IsIntegral ℤ α := by
      intro α hα
      have hev : (P.map (algebraMap K G₀)).eval α = 0 :=
        (Polynomial.mem_roots (hmon.map (algebraMap K G₀)).ne_zero).mp
          (Multiset.mem_toFinset.mp hα)
      have haev : Polynomial.aeval α P_Z = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hPZ_G₀]
        exact hev
      have hint_OK : IsIntegral (𝓞 K) α := ⟨P_Z, hPZ_mon, haev⟩
      exact isIntegral_trans _ hint_OK
    let R₀ := (P.map (algebraMap K G₀)).roots.toFinset
    have hprod_int : IsIntegral ℤ (∏ α₁ ∈ R₀, ∏ α₂ ∈ R₀.erase α₁, (α₁ - α₂)) :=
      IsIntegral.prod _ fun α₁ hα₁ =>
        IsIntegral.prod _ fun α₂ hα₂ =>
          (hroot_int α₁ hα₁).sub (hroot_int α₂ (Finset.mem_of_mem_erase hα₂))
    let sgn : G₀ := (-1 : G₀) ^ (P.natDegree * (P.natDegree - 1) / 2)
    have hsgn_sq : sgn * sgn = 1 := by
      dsimp only [sgn]
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hdiscr_eq :
        algebraMap K G₀ P.discr =
          sgn * (∏ α₁ ∈ R₀, ∏ α₂ ∈ R₀.erase α₁, (α₁ - α₂)) := by
      calc
        algebraMap K G₀ P.discr
          = (sgn * sgn) * algebraMap K G₀ P.discr := by rw [hsgn_sq, one_mul]
        _ = sgn * (sgn * algebraMap K G₀ P.discr) := by ring
        _ = sgn * (∏ α₁ ∈ R₀, ∏ α₂ ∈ R₀.erase α₁, (α₁ - α₂)) := by rw [← hprod₀]
    have hsgn_int : IsIntegral ℤ sgn :=
      (isIntegral_one.neg).pow _
    have hmap_int : IsIntegral ℤ (algebraMap K G₀ P.discr) := by
      rw [hdiscr_eq]
      exact hsgn_int.mul hprod_int
    exact isIntegral_algebraMap_iff.mp hmap_int
  let a_discr : 𝓞 K := ⟨P.discr, hdiscr_int_Z⟩
  intro v
  have ha : algebraMap (𝓞 K) K a_discr = P.discr := rfl
  rw [← ha, ← NumberField.RingOfIntegers.coe_eq_algebraMap, ← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal a_discr

/-! ## Section 2: Class-Number-Free Weighted Minkowski `𝓞_K`-Integral Depressed Model -/

universe u

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1200000 in
/-- **Class-Number-Free Weighted Minkowski `𝓞_K`-Integral Depressed Model & Non-PID Defect Bound**:
For every coprime pair `(m, n)` (`2 ≤ m`, `3 ≤ n`), every algebraic number field `K`, every finite
set of places `S : Finset (FinitePlace K)`, and every curve `W : CoprimeSuperellipticCurve K m n`
satisfying `W.HasGoodReductionOutside S`, there exists an explicit variable change
`chg : CoprimeSuperellipticChange K m n` such that `W' := chg • W` satisfies:
1. `W'.IsDepressed` (`W'.Q = 0` and `W'.P.coeff (n - 1) = 0`),
2. `W'.IsGlobalIntegral` (all coefficients of `W'.P` lie in `𝓞 K`),
3. `(∏_{v ∈ supp(W'.P.discr)} N(v)) ≤ (3 m n)^{[K : ℚ]} √|discr K| (∏_{v ∈ S} N(v))` (non-PID
   discriminant-radical control with **zero** class-number or unit-regulator dependence), and
4. `∀ i : ℕ, h_K(W'.P.coeff i) ≤ (m * n) * (log 3 + log |discr K| / (2 [K : ℚ]) + r_K(S) + log (m * n) + (1 / (n(n - 1))) ∑_{k=2}^n h_K(J_k(f₁)))`. -/
theorem exists_integral_depressed_superelliptic_model_height_and_defect_le
    {K : Type u} [Field K] [NumberField K] {m n : ℕ}
    (W : CoprimeSuperellipticCurve K m n) (S : Finset (FinitePlace K))
    (hgood : W.HasGoodReductionOutside S) :
    ∃ chg : CoprimeSuperellipticChange K m n,
      (chg • W).IsDepressed ∧
      (chg • W).IsGlobalIntegral ∧
      (∀ hΔ' : (chg • W).P.discr ≠ 0,
        (∏ v ∈ sUnitSupport (chg • W).P.discr hΔ',
            (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          ((3 * m * n : ℕ) : ℝ) ^ (Module.finrank ℚ K) *
            Real.sqrt |(NumberField.discr K : ℝ)| *
            (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) ∧
      ∀ i : ℕ,
        absoluteLogHeight ((chg • W).P.coeff i) ≤
          ((m * n : ℕ) : ℝ) *
            (Real.log 3 +
              Real.log |(NumberField.discr K : ℝ)| / (2 * (Module.finrank ℚ K : ℝ)) +
              siegelLogConductor S +
              Real.log ((m * n : ℕ) : ℝ) +
              (1 / ((n * (n - 1) : ℕ) : ℝ)) *
                ∑ k ∈ Finset.Icc 2 n,
                  absoluteLogHeight
                    (projectiveRootInvariant
                      (CoprimeSuperellipticChange.depressedCompletedPoly W) k)) := by
  have hm2 : 2 ≤ m := W.hm
  have hn3 : 3 ≤ n := W.hn
  let N_pairs : ℕ := n * (n - 1)
  have hN_pairs_pos : 0 < N_pairs := Nat.mul_pos (by omega) (by omega)
  have hmN_pos : 0 < m * N_pairs := Nat.mul_pos (by omega) hN_pairs_pos
  have hN_pairs_rpos : (0 : ℝ) < (N_pairs : ℝ) := by exact_mod_cast hN_pairs_pos
  have hmN_rpos : (0 : ℝ) < ((m * N_pairs : ℕ) : ℝ) := by exact_mod_cast hmN_pos
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < (d : ℝ) := finrank_rat_cast_pos K
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hdiscr_pos : 0 < |(NumberField.discr K : ℝ)| := zero_lt_one.trans_le hdiscr_ge1
  let f₁ : K[X] := CoprimeSuperellipticChange.depressedCompletedPoly W
  have hf₁_mon : f₁.Monic := CoprimeSuperellipticChange.depressedCompletedPoly_monic W
  have hf₁_sep : f₁.Separable := CoprimeSuperellipticChange.depressedCompletedPoly_separable W
  have hf₁_deg : f₁.natDegree = n := CoprimeSuperellipticChange.depressedCompletedPoly_natDegree W
  have hf₁_sub : f₁.coeff (n - 1) = 0 :=
    CoprimeSuperellipticChange.depressedCompletedPoly_coeff_subleading W
  let Δ₁ : K := f₁.discr
  have hΔ₁ : Δ₁ ≠ 0 := by
    dsimp only [Δ₁, f₁]
    rw [CoprimeSuperellipticChange.depressedCompletedPoly_discr W]
    exact W.completedPoly_discr_ne_zero
  -- 1. Nonempty index set `T_nz` of nonzero depressed coefficients and weighted exponent `m_exp v`
  let T_nz : Finset ℕ := (Finset.Icc 2 n).filter fun k => f₁.coeff (n - k) ≠ 0
  have hT_ne : T_nz.Nonempty := by
    obtain ⟨k, hk, hne⟩ :=
      exists_mem_Icc_sub_coeff_ne_zero_of_depressed_separable hf₁_mon hf₁_sep hf₁_deg hn3 hf₁_sub
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hne⟩⟩
  let m_exp : FinitePlace K → ℤ := fun v =>
    T_nz.inf' hT_ne fun k => ⌊(ordPlace v (f₁.coeff (n - k)) : ℝ) / ((m * k : ℕ) : ℝ)⌋
  have hm_le_ord :
      ∀ (v : FinitePlace K) {k : ℕ}, k ∈ T_nz →
        ((m * k : ℕ) : ℤ) * m_exp v ≤ ordPlace v (f₁.coeff (n - k)) := by
    intro v k hk
    have hk_ge2 : 2 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hmk_pos : (0 : ℝ) < ((m * k : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (by omega) (by omega))
    have hinf_le :
        m_exp v ≤ ⌊(ordPlace v (f₁.coeff (n - k)) : ℝ) / ((m * k : ℕ) : ℝ)⌋ :=
      Finset.inf'_le _ hk
    have hreal :
        (m_exp v : ℝ) ≤ (ordPlace v (f₁.coeff (n - k)) : ℝ) / ((m * k : ℕ) : ℝ) :=
      (Int.cast_le.mpr hinf_le).trans (Int.floor_le _)
    have hmul : ((m * k : ℕ) : ℝ) * (m_exp v : ℝ) ≤ (ordPlace v (f₁.coeff (n - k)) : ℝ) := by
      have h := (le_div_iff₀ hmk_pos).mp hreal
      linarith
    exact_mod_cast hmul
  have hmn_ne : ((m * n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  let S_bad : Finset (FinitePlace K) := S ∪ sUnitSupport ((m * n : ℕ) : K) hmn_ne
  let coeffSupp : ℕ → Finset (FinitePlace K) := fun k =>
    if hk : f₁.coeff (n - k) ≠ 0 then sUnitSupport (f₁.coeff (n - k)) hk else ∅
  let S_supp : Finset (FinitePlace K) :=
    S_bad ∪ sUnitSupport Δ₁ hΔ₁ ∪ T_nz.biUnion coeffSupp
  have hm_zero_outside : ∀ v : FinitePlace K, v ∉ S_supp → m_exp v = 0 := by
    intro v hv_not
    have hzero_k :
        ∀ k ∈ T_nz, ⌊(ordPlace v (f₁.coeff (n - k)) : ℝ) / ((m * k : ℕ) : ℝ)⌋ = 0 := by
      intro k hk
      have hk_ne : f₁.coeff (n - k) ≠ 0 := (Finset.mem_filter.mp hk).2
      have hv_not_k : v ∉ sUnitSupport (f₁.coeff (n - k)) hk_ne := by
        intro hvk
        apply hv_not
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩)
        simpa [coeffSupp, hk_ne] using hvk
      rw [ordPlace_eq_zero_of_notMem_sUnitSupport hk_ne hv_not_k]
      simp
    refine le_antisymm ?_ ?_
    · obtain ⟨k₀, hk₀⟩ := hT_ne
      exact (Finset.inf'_le _ hk₀).trans_eq (hzero_k k₀ hk₀)
    · exact Finset.le_inf' hT_ne _ fun k hk => (hzero_k k hk).ge
  have hcomp_scale_coeff :
      ∀ (P : K[X]) (a : K) (j : ℕ), (P.comp (C a * X)).coeff j = P.coeff j * a ^ j := by
    intro P a j
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
    | monomial k c =>
      rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, Ne.symm hkj]
  -- 2. Zero-floor-loss local bound outside `S_bad`
  have hm_outside_Sbad :
      ∀ v : FinitePlace K, v ∉ S_bad →
        -(((m * N_pairs : ℕ) : ℤ)) * m_exp v ≤ -ordPlace v Δ₁ := by
    intro v hv_not_bad
    have hv_notS : v ∉ S := fun h => hv_not_bad (Finset.mem_union_left _ h)
    have hv_notmn : v ∉ sUnitSupport ((m * n : ℕ) : K) hmn_ne :=
      fun h => hv_not_bad (Finset.mem_union_right _ h)
    have hvmn : v ((m * n : ℕ) : K) = 1 :=
      by_contra fun hne => hv_notmn ((mem_sUnitSupport_iff hmn_ne v).mpr hne)
    have hv_nat_le1 : ∀ k : ℕ, v (k : K) ≤ 1 := fun k => by
      have hcoe : (k : K) = algebraMap (𝓞 K) K (k : 𝓞 K) := by norm_cast
      rw [hcoe, ← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal (k : 𝓞 K)
    have hvm_le1 : v (m : K) ≤ 1 := hv_nat_le1 m
    have hvn_le1 : v (n : K) ≤ 1 := hv_nat_le1 n
    have hvm_pos : 0 < v (m : K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
    have hvn_pos : 0 < v (n : K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
    have hvm_mul_vn : v (m : K) * v (n : K) = 1 := by
      rw [← map_mul]; simpa [Nat.cast_mul] using hvmn
    have hvm : v (m : K) = 1 := by nlinarith
    have hvn : v (n : K) = 1 := by nlinarith
    obtain ⟨chg, hg_coeff, hg_discr⟩ :=
      W.exists_local_completedPoly_unit_discr_of_hasGoodReductionAt (hgood v hv_notS) hvm
    let u_v : K := (chg.u : K)
    have hu_v : u_v ≠ 0 := chg.u.ne_zero
    let a_v : K := u_v ^ m
    have ha_v : a_v ≠ 0 := pow_ne_zero m hu_v
    let δ_v : K := chg.r - CoprimeSuperellipticChange.traceCenter W
    let t_v : K := a_v⁻¹ * δ_v
    let f_1v : K[X] := affineScalePoly f₁ a_v 0
    let g_v : K[X] := (chg • W).completedPoly
    have hgv_eq_scale : g_v = affineScalePoly f₁ a_v δ_v := by
      dsimp only [g_v, f₁, a_v, u_v, δ_v]
      rw [CoprimeSuperellipticChange.smul_completedPoly,
        CoprimeSuperellipticChange.depressedCompletedPoly_eq_affineScale W,
        affineScalePoly_comp_mul W.completedPoly ha_v one_ne_zero
          (chg.r - CoprimeSuperellipticChange.traceCenter W)
          (CoprimeSuperellipticChange.traceCenter W),
        one_mul, one_mul, sub_add_cancel]
    have hgv_comp : g_v = f_1v.comp (X + C t_v) := by
      have h1 : f_1v.comp (X + C t_v) = affineScalePoly f_1v 1 t_v := by
        unfold affineScalePoly; simp
      rw [h1]
      dsimp only [f_1v]
      rw [affineScalePoly_comp_mul f₁ one_ne_zero ha_v t_v 0, mul_one, add_zero]
      dsimp only [t_v]
      rw [mul_inv_cancel_left₀ ha_v, hgv_eq_scale]
    have hf1v_mon : f_1v.Monic := affineScalePoly_monic hf₁_mon ha_v 0
    have hf1v_deg : f_1v.natDegree = n := by
      dsimp only [f_1v]; rw [affineScalePoly_natDegree f₁ ha_v 0, hf₁_deg]
    have hf1v_sub : f_1v.coeff (n - 1) = 0 := by
      dsimp only [f_1v, affineScalePoly]
      rw [hf₁_deg, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul,
        hcomp_scale_coeff f₁ a_v (n - 1), hf₁_sub, zero_mul, mul_zero]
    have hgv_sub : g_v.coeff (n - 1) = (n : K) * t_v := by
      rw [hgv_comp, coeff_comp_X_add_C_subleading hf1v_mon hf1v_deg (by omega) t_v,
        hf1v_sub, zero_add]
    have hvt_le1 : v t_v ≤ 1 := by
      have h1 : v (g_v.coeff (n - 1)) ≤ 1 := hg_coeff (n - 1)
      rwa [hgv_sub, map_mul, hvn, one_mul] at h1
    have hf1v_back : f_1v = g_v.comp (X + C (-t_v)) := by
      rw [hgv_comp, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.C_comp]
      have hlin : X + C (-t_v) + C t_v = (X : K[X]) := by
        rw [add_assoc, ← Polynomial.C_add, neg_add_cancel, Polynomial.C_0, add_zero]
      rw [hlin, Polynomial.comp_X]
    have hf1v_int : ∀ i : ℕ, v (f_1v.coeff i) ≤ 1 := by
      rw [hf1v_back]
      exact finitePlace_comp_X_add_C_coeff_le_one v hg_coeff
        (by rw [map_neg_eq_map]; exact hvt_le1)
    let r_v : ℤ := ordPlace v u_v
    have hord_uv_inv : ordPlace v (u_v⁻¹) = -r_v := by
      have h1 := ordPlace_mul v hu_v (inv_ne_zero hu_v)
      rw [mul_inv_cancel₀ hu_v,
        ordPlace_eq_zero_of_notMem_sUnitSupport one_ne_zero (by simp [mem_sUnitSupport_iff])] at h1
      dsimp only [r_v]; omega
    have hrv_le_m : r_v ≤ m_exp v := by
      refine Finset.le_inf' hT_ne _ fun k hk => ?_
      have hk_le_n : k ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      have hck_ne : f₁.coeff (n - k) ≠ 0 := (Finset.mem_filter.mp hk).2
      have hf1v_ck_eq : f_1v.coeff (n - k) = (u_v⁻¹) ^ (m * k) * f₁.coeff (n - k) := by
        dsimp only [f_1v, affineScalePoly, a_v]
        rw [hf₁_deg, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul,
          hcomp_scale_coeff f₁ (u_v ^ m) (n - k)]
        have hsplit : ((u_v ^ m)⁻¹) ^ n = ((u_v ^ m)⁻¹) ^ k * ((u_v ^ m)⁻¹) ^ (n - k) := by
          rw [← pow_add, Nat.add_sub_of_le hk_le_n]
        rw [hsplit, mul_comm (f₁.coeff (n - k)), mul_assoc (((u_v ^ m)⁻¹) ^ k),
          ← mul_assoc (((u_v ^ m)⁻¹) ^ (n - k)), ← mul_pow, inv_mul_cancel₀ ha_v, one_pow,
          one_mul, ← inv_pow, ← pow_mul]
      have hf1v_ck_ne : f_1v.coeff (n - k) ≠ 0 := by
        rw [hf1v_ck_eq]
        exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu_v)) hck_ne
      have hord_nn : 0 ≤ ordPlace v (f_1v.coeff (n - k)) :=
        (finitePlace_le_one_iff_ordPlace_nonneg v hf1v_ck_ne).mp (hf1v_int (n - k))
      rw [hf1v_ck_eq, ordPlace_mul v (pow_ne_zero _ (inv_ne_zero hu_v)) hck_ne,
        ordPlace_pow v (inv_ne_zero hu_v) (m * k), hord_uv_inv] at hord_nn
      have hmkr : ((m * k : ℕ) : ℤ) * r_v ≤ ordPlace v (f₁.coeff (n - k)) := by
        linarith
      refine Int.le_floor.mpr ?_
      have hmk_pos : (0 : ℝ) < ((m * k : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_pos (by omega) (by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1; omega))
      rw [le_div_iff₀ hmk_pos]
      have hr : ((m * k : ℕ) : ℝ) * (r_v : ℝ) ≤ (ordPlace v (f₁.coeff (n - k)) : ℝ) := by
        exact_mod_cast hmkr
      linarith
    have hgv_discr_eq : g_v.discr = (u_v⁻¹) ^ (m * N_pairs) * Δ₁ := by
      rw [hgv_eq_scale, affineScalePoly_discr hf₁_mon hf₁_sep (by rw [hf₁_deg]; omega) ha_v δ_v,
        hf₁_deg]
      dsimp only [a_v, N_pairs, Δ₁]
      rw [← inv_pow, ← pow_mul]
    have hgv_discr_ne : g_v.discr ≠ 0 := by
      rw [hgv_discr_eq]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu_v)) hΔ₁
    have hord_gv_discr : ordPlace v g_v.discr = 0 :=
      (finitePlace_eq_one_iff_ordPlace_eq_zero v hgv_discr_ne).mp hg_discr
    rw [hgv_discr_eq, ordPlace_mul v (pow_ne_zero _ (inv_ne_zero hu_v)) hΔ₁,
      ordPlace_pow v (inv_ne_zero hu_v) (m * N_pairs), hord_uv_inv] at hord_gv_discr
    have hrel : ordPlace v Δ₁ = ((m * N_pairs : ℕ) : ℤ) * r_v := by linarith
    have hmul_le : ((m * N_pairs : ℕ) : ℤ) * r_v ≤ ((m * N_pairs : ℕ) : ℤ) * m_exp v :=
      Int.mul_le_mul_of_nonneg_left hrv_le_m (by positivity)
    linarith
  -- 3. Floor-loss bound inside `S_bad` via `projectiveRootInvariant f₁ k_v`
  have hm_inside_Sbad :
      ∀ v : FinitePlace K,
        ((m * N_pairs : ℕ) : ℝ) *
            (((-m_exp v : ℤ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          -(ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
            ((m * N_pairs : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
            ∑ k ∈ Finset.Icc 2 n,
              Real.posLog (v (projectiveRootInvariant f₁ k)) := by
    intro v
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
    obtain ⟨k_v, hkv_T, hkv_eq⟩ :=
      Finset.exists_mem_eq_inf' hT_ne fun k =>
        ⌊(ordPlace v (f₁.coeff (n - k)) : ℝ) / ((m * k : ℕ) : ℝ)⌋
    have hkv_Icc : k_v ∈ Finset.Icc 2 n := (Finset.mem_filter.mp hkv_T).1
    have hkv_ge2 : 2 ≤ k_v := (Finset.mem_Icc.mp hkv_Icc).1
    have hkv_rpos : (0 : ℝ) < (k_v : ℝ) := by exact_mod_cast (show 0 < k_v by omega)
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hck_ne : f₁.coeff (n - k_v) ≠ 0 := (Finset.mem_filter.mp hkv_T).2
    let J_kv : K := projectiveRootInvariant f₁ k_v
    have hJ_eq : (f₁.coeff (n - k_v)) ^ N_pairs = Δ₁ ^ k_v * J_kv := by
      dsimp only [J_kv, projectiveRootInvariant, N_pairs, Δ₁]
      rw [hf₁_deg, mul_div_cancel₀ _ (pow_ne_zero k_v hΔ₁)]
    have hJ_ne : J_kv ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hJ_eq
      exact pow_ne_zero N_pairs hck_ne hJ_eq
    have hord_id :
        (N_pairs : ℤ) * ordPlace v (f₁.coeff (n - k_v)) =
          (k_v : ℤ) * ordPlace v Δ₁ + ordPlace v J_kv := by
      have h1 := congrArg (ordPlace v) hJ_eq
      rw [ordPlace_pow v hck_ne N_pairs, ordPlace_mul v (pow_ne_zero k_v hΔ₁) hJ_ne,
        ordPlace_pow v hΔ₁ k_v] at h1
      exact h1
    have hfloor_gt :
        (ordPlace v (f₁.coeff (n - k_v)) : ℝ) / ((m * k_v : ℕ) : ℝ) - 1 < (m_exp v : ℝ) := by
      dsimp only [m_exp]; rw [hkv_eq]; exact Int.sub_one_lt_floor _
    have hneg_m_le :
        ((m * N_pairs : ℕ) : ℝ) * ((-m_exp v : ℤ) : ℝ) ≤
          -(ordPlace v Δ₁ : ℝ) + ((m * N_pairs : ℕ) : ℝ) +
            ((max (0 : ℤ) (-ordPlace v J_kv) : ℤ) : ℝ) := by
      have hord_real :
          (N_pairs : ℝ) * (ordPlace v (f₁.coeff (n - k_v)) : ℝ) =
            (k_v : ℝ) * (ordPlace v Δ₁ : ℝ) + (ordPlace v J_kv : ℝ) := by
        exact_mod_cast hord_id
      have h1 :
          ((m * N_pairs : ℕ) : ℝ) * ((-m_exp v : ℤ) : ℝ) ≤
            ((m * N_pairs : ℕ) : ℝ) -
              ((N_pairs : ℝ) * (ordPlace v (f₁.coeff (n - k_v)) : ℝ)) / (k_v : ℝ) := by
        have hm_mul := mul_lt_mul_of_pos_left hfloor_gt hmN_rpos
        have hsimpl :
            ((m * N_pairs : ℕ) : ℝ) *
                ((ordPlace v (f₁.coeff (n - k_v)) : ℝ) / ((m * k_v : ℕ) : ℝ) - 1) =
              ((N_pairs : ℝ) * (ordPlace v (f₁.coeff (n - k_v)) : ℝ)) / (k_v : ℝ) -
                ((m * N_pairs : ℕ) : ℝ) := by
          push_cast
          field_simp [hm_rpos.ne', hkv_rpos.ne']
        rw [hsimpl] at hm_mul
        push_cast at hm_mul ⊢
        linarith
      have h2 :
          ((N_pairs : ℝ) * (ordPlace v (f₁.coeff (n - k_v)) : ℝ)) / (k_v : ℝ) =
            (ordPlace v Δ₁ : ℝ) + (ordPlace v J_kv : ℝ) / (k_v : ℝ) := by
        rw [hord_real, add_div, mul_div_cancel_left₀ _ hkv_rpos.ne']
      have h3 :
          -(ordPlace v J_kv : ℝ) / (k_v : ℝ) ≤
            ((max (0 : ℤ) (-ordPlace v J_kv) : ℤ) : ℝ) := by
        have hkv_ge1 : (1 : ℝ) ≤ (k_v : ℝ) := by exact_mod_cast (show 1 ≤ k_v by omega)
        have hmax_nn : (0 : ℝ) ≤ ((max (0 : ℤ) (-ordPlace v J_kv) : ℤ) : ℝ) := by
          exact_mod_cast le_max_left (0 : ℤ) (-ordPlace v J_kv)
        have hle_max : -(ordPlace v J_kv : ℝ) ≤ ((max (0 : ℤ) (-ordPlace v J_kv) : ℤ) : ℝ) := by
          have : (-ordPlace v J_kv : ℤ) ≤ max (0 : ℤ) (-ordPlace v J_kv) := le_max_right _ _
          exact_mod_cast this
        rw [div_le_iff₀ hkv_rpos]
        nlinarith
      rw [neg_div] at h3
      linarith
    have hmul_log := mul_le_mul_of_nonneg_right hneg_m_le hlog_nn
    have hpos_kv :
        ((max (0 : ℤ) (-ordPlace v J_kv) : ℤ) : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) =
          Real.posLog (v J_kv) :=
      max_zero_neg_ordPlace_mul_log_eq_posLog v hJ_ne
    have hle_sum :
        Real.posLog (v J_kv) ≤
          ∑ k ∈ Finset.Icc 2 n, Real.posLog (v (projectiveRootInvariant f₁ k)) :=
      Finset.single_le_sum (f := fun k => Real.posLog (v (projectiveRootInvariant f₁ k)))
        (fun _ _ => Real.posLog_nonneg) hkv_Icc
    linarith
  -- 4. Fractional ideal `𝔘` and log-norm bound via the Product Formula on `Δ₁`
  let L_norm : ℝ :=
    ∑ v ∈ S_supp, ((-m_exp v : ℤ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hL_norm_bound :
      ((m * N_pairs : ℕ) : ℝ) * L_norm ≤
        -(∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁)) +
          ((m * N_pairs : ℕ) : ℝ) * ((d : ℝ) * siegelLogConductor S_bad) +
          (d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
            absoluteLogHeight (projectiveRootInvariant f₁ k) := by
    have hsplit_sum :
        ((m * N_pairs : ℕ) : ℝ) * L_norm ≤
          (∑ v ∈ S_supp,
              -(ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
            (∑ v ∈ S_bad,
              (((m * N_pairs : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                ∑ k ∈ Finset.Icc 2 n,
                  Real.posLog (v (projectiveRootInvariant f₁ k)))) := by
      dsimp only [L_norm]
      rw [Finset.mul_sum]
      let extra : FinitePlace K → ℝ := fun v =>
        if v ∈ S_bad then
          ((m * N_pairs : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
            ∑ k ∈ Finset.Icc 2 n, Real.posLog (v (projectiveRootInvariant f₁ k))
        else 0
      have hper_v :
          ∀ v ∈ S_supp,
            ((m * N_pairs : ℕ) : ℝ) *
                (((-m_exp v : ℤ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
              -(ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                extra v := by
        intro v _
        dsimp only [extra]
        by_cases hv : v ∈ S_bad
        · simp only [hv, ↓reduceIte]
          simpa only [add_assoc] using hm_inside_Sbad v
        · simp only [hv, ↓reduceIte, add_zero]
          have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
          have h1 : (-(((m * N_pairs : ℕ) : ℤ)) * m_exp v : ℝ) ≤ (-ordPlace v Δ₁ : ℝ) := by
            exact_mod_cast hm_outside_Sbad v hv
          have hm := mul_le_mul_of_nonneg_right h1 hlog_nn
          push_cast at hm ⊢
          linarith
      have hsum1 := (Finset.sum_le_sum hper_v).trans_eq Finset.sum_add_distrib
      have hsub_bad : S_bad ⊆ S_supp :=
        Finset.subset_union_left.trans Finset.subset_union_left
      have hextra_eq :
          (∑ v ∈ S_supp, extra v) =
            ∑ v ∈ S_bad,
              (((m * N_pairs : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                ∑ k ∈ Finset.Icc 2 n, Real.posLog (v (projectiveRootInvariant f₁ k))) := by
        rw [← Finset.sum_subset hsub_bad (fun v _ hv => by simp [extra, hv])]
        exact Finset.sum_congr rfl fun v hv => by simp [extra, hv]
      rwa [hextra_eq] at hsum1
    have hpf_Δ₁ :
        (∑ v ∈ S_supp,
            (ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁) := by
      have hpf := NumberField.prod_abs_eq_one hΔ₁
      have hsub_Δ : sUnitSupport Δ₁ hΔ₁ ⊆ S_supp :=
        Finset.subset_union_right.trans Finset.subset_union_left
      have hsupp : (fun v : FinitePlace K => v Δ₁).mulSupport ⊆ (S_supp : Set (FinitePlace K)) := by
        intro v hv
        exact Finset.mem_coe.mpr (hsub_Δ ((mem_sUnitSupport_iff hΔ₁ v).mpr hv))
      rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hpf
      have hw_pos : ∀ w : InfinitePlace K, 0 < w Δ₁ := fun w => InfinitePlace.pos_iff.mpr hΔ₁
      have hv_pos : ∀ v : FinitePlace K, 0 < v Δ₁ := fun v => FinitePlace.pos_iff.mpr hΔ₁
      have hlog := congrArg Real.log hpf
      rw [Real.log_one,
        Real.log_mul (Finset.prod_pos fun w _ => pow_pos (hw_pos w) _).ne'
          (Finset.prod_pos fun v _ => hv_pos v).ne',
        Real.log_prod (fun w _ => (pow_pos (hw_pos w) _).ne'),
        Real.log_prod (fun v _ => (hv_pos v).ne')] at hlog
      have hfin_rw :
          (∑ v ∈ S_supp, Real.log (v Δ₁)) =
            -∑ v ∈ S_supp,
              (ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hΔ₁, Real.log_zpow]
        push_cast; ring
      have hinf_rw :
          (∑ w : InfinitePlace K, Real.log (w Δ₁ ^ w.mult)) =
            ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁) :=
        Finset.sum_congr rfl fun w _ => Real.log_pow _ _
      rw [hinf_rw, hfin_rw] at hlog
      linarith
    have hneg_sum :
        (∑ v ∈ S_supp,
            -(ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          -(∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁)) := by
      have h1 :
          (∑ v ∈ S_supp,
              -(ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
            -(∑ v ∈ S_supp,
              (ordPlace v Δ₁ : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, hpf_Δ₁]
    have hcond_Sbad :
        (∑ v ∈ S_bad,
            ((m * N_pairs : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          ((m * N_pairs : ℕ) : ℝ) * ((d : ℝ) * siegelLogConductor S_bad) := by
      rw [← Finset.mul_sum]
      congr 1
      unfold siegelLogConductor
      dsimp only [d]
      exact (mul_div_cancel₀ _ hd_rpos.ne').symm
    have hJ_fin_sum :
        (∑ v ∈ S_bad, ∑ k ∈ Finset.Icc 2 n,
            Real.posLog (v (projectiveRootInvariant f₁ k))) ≤
          (d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
            absoluteLogHeight (projectiveRootInvariant f₁ k) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      exact (sum_posLog_finitePlace_le_logHeight₁ S_bad _).trans
        (le_of_eq (logHeight₁_eq_finrank_mul_absoluteLogHeight _))
    rw [Finset.sum_add_distrib, hneg_sum, hcond_Sbad] at hsplit_sum
    linarith
  -- 5. Archimedean invariant scale `M_arch w = max_{k ∈ T_nz} w(c_k)^{1/(m k)}`
  let M_arch : InfinitePlace K → ℝ := fun w =>
    T_nz.sup' hT_ne fun k => (w (f₁.coeff (n - k))) ^ (1 / ((m * k : ℕ) : ℝ))
  have hM_pos : ∀ w : InfinitePlace K, 0 < M_arch w := by
    intro w
    obtain ⟨k₀, hk₀⟩ := hT_ne
    have hck₀ : f₁.coeff (n - k₀) ≠ 0 := (Finset.mem_filter.mp hk₀).2
    exact lt_of_lt_of_le
      (Real.rpow_pos_of_pos (InfinitePlace.pos_iff.mpr hck₀) _)
      (Finset.le_sup' (fun k => (w (f₁.coeff (n - k))) ^ (1 / ((m * k : ℕ) : ℝ))) hk₀)
  have hM_coeff :
      ∀ (w : InfinitePlace K) {k : ℕ}, k ∈ Finset.Icc 2 n →
        w (f₁.coeff (n - k)) ≤ (M_arch w) ^ (m * k) := by
    intro w k hk
    by_cases hck : f₁.coeff (n - k) = 0
    · rw [hck, map_zero]
      exact pow_nonneg (hM_pos w).le _
    · have hk_T : k ∈ T_nz := Finset.mem_filter.mpr ⟨hk, hck⟩
      have hk_ge2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hmk_ne : ((m * k : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (by omega) (by omega)).ne'
      have h1 : (w (f₁.coeff (n - k))) ^ (1 / ((m * k : ℕ) : ℝ)) ≤ M_arch w :=
        Finset.le_sup' (fun j => (w (f₁.coeff (n - j))) ^ (1 / ((m * j : ℕ) : ℝ))) hk_T
      have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (apply_nonneg w _) _) h1 (m * k)
      have h3 : (((w (f₁.coeff (n - k))) ^ (1 / ((m * k : ℕ) : ℝ))) ^ (m * k)) =
          w (f₁.coeff (n - k)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg w _)]
        have hexp : (1 / ((m * k : ℕ) : ℝ)) * ((m * k : ℕ) : ℝ) = 1 :=
          one_div_mul_cancel hmk_ne
        rw [hexp, Real.rpow_one]
      rwa [h3] at h2
  have hM_log_bound :
      ∀ w : InfinitePlace K,
        ((m * N_pairs : ℕ) : ℝ) * Real.log (M_arch w) ≤
          Real.log (w Δ₁) +
            ∑ k ∈ Finset.Icc 2 n, Real.posLog (w (projectiveRootInvariant f₁ k)) := by
    intro w
    obtain ⟨k_w, hkw_T, hkw_eq⟩ :=
      Finset.exists_mem_eq_sup' hT_ne
        (fun k => (w (f₁.coeff (n - k))) ^ (1 / ((m * k : ℕ) : ℝ)))
    have hkw_Icc : k_w ∈ Finset.Icc 2 n := (Finset.mem_filter.mp hkw_T).1
    have hkw_ge2 : 2 ≤ k_w := (Finset.mem_Icc.mp hkw_Icc).1
    have hkw_rpos : (0 : ℝ) < (k_w : ℝ) := by exact_mod_cast (show 0 < k_w by omega)
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hkw_ge1 : (1 : ℝ) ≤ (k_w : ℝ) := by exact_mod_cast (show 1 ≤ k_w by omega)
    have hck_ne : f₁.coeff (n - k_w) ≠ 0 := (Finset.mem_filter.mp hkw_T).2
    have hw_ck_pos : 0 < w (f₁.coeff (n - k_w)) := InfinitePlace.pos_iff.mpr hck_ne
    have hw_Δ_pos : 0 < w Δ₁ := InfinitePlace.pos_iff.mpr hΔ₁
    let J_kw : K := projectiveRootInvariant f₁ k_w
    have hJ_eq : (f₁.coeff (n - k_w)) ^ N_pairs = Δ₁ ^ k_w * J_kw := by
      dsimp only [J_kw, projectiveRootInvariant, N_pairs, Δ₁]
      rw [hf₁_deg, mul_div_cancel₀ _ (pow_ne_zero k_w hΔ₁)]
    have hJ_ne : J_kw ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hJ_eq
      exact pow_ne_zero N_pairs hck_ne hJ_eq
    have hw_J_pos : 0 < w J_kw := InfinitePlace.pos_iff.mpr hJ_ne
    have hlog_M :
        ((m * N_pairs : ℕ) : ℝ) * Real.log (M_arch w) =
          ((N_pairs : ℝ) * Real.log (w (f₁.coeff (n - k_w)))) / (k_w : ℝ) := by
      change ((m * N_pairs : ℕ) : ℝ) *
        Real.log (T_nz.sup' hT_ne fun k => (w (f₁.coeff (n - k))) ^ (1 / ((m * k : ℕ) : ℝ))) = _
      rw [hkw_eq, Real.log_rpow hw_ck_pos]
      push_cast
      field_simp [hm_rpos.ne', hkw_rpos.ne']
    have hlog_id :
        (N_pairs : ℝ) * Real.log (w (f₁.coeff (n - k_w))) =
          (k_w : ℝ) * Real.log (w Δ₁) + Real.log (w J_kw) := by
      have hw_id : (w (f₁.coeff (n - k_w))) ^ N_pairs = (w Δ₁) ^ k_w * w J_kw := by
        rw [← map_pow, hJ_eq, map_mul, map_pow]
      have hl := congrArg Real.log hw_id
      rwa [Real.log_pow, Real.log_mul (pow_pos hw_Δ_pos k_w).ne' hw_J_pos.ne',
        Real.log_pow] at hl
    rw [hlog_M, hlog_id, add_div, mul_div_cancel_left₀ _ hkw_rpos.ne']
    have hJ_le_posLog : Real.log (w J_kw) / (k_w : ℝ) ≤ Real.posLog (w J_kw) := by
      have h1 : Real.log (w J_kw) ≤ Real.posLog (w J_kw) := le_max_right 0 (Real.log (w J_kw))
      have h2 : 0 ≤ Real.posLog (w J_kw) := Real.posLog_nonneg
      rw [div_le_iff₀ hkw_rpos]
      nlinarith
    have hle_sum :
        Real.posLog (w J_kw) ≤
          ∑ k ∈ Finset.Icc 2 n, Real.posLog (w (projectiveRootInvariant f₁ k)) :=
      Finset.single_le_sum (f := fun k => Real.posLog (w (projectiveRootInvariant f₁ k)))
        (fun _ _ => Real.posLog_nonneg) hkw_Icc
    linarith
  let S_M : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (M_arch w)
  have hS_M_bound :
      ((m * N_pairs : ℕ) : ℝ) * S_M ≤
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁)) +
          (d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
            absoluteLogHeight (projectiveRootInvariant f₁ k) := by
    have h1 :
        ((m * N_pairs : ℕ) : ℝ) * S_M =
          ∑ w : InfinitePlace K, (w.mult : ℝ) * (((m * N_pairs : ℕ) : ℝ) * Real.log (M_arch w)) := by
      dsimp only [S_M]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 :
        (∑ w : InfinitePlace K, (w.mult : ℝ) * (((m * N_pairs : ℕ) : ℝ) * Real.log (M_arch w))) ≤
          ∑ w : InfinitePlace K,
            (w.mult : ℝ) *
              (Real.log (w Δ₁) +
                ∑ k ∈ Finset.Icc 2 n, Real.posLog (w (projectiveRootInvariant f₁ k))) :=
      Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (hM_log_bound w) (Nat.cast_nonneg _)
    have h3 :
        (∑ w : InfinitePlace K,
            (w.mult : ℝ) *
              (Real.log (w Δ₁) +
                ∑ k ∈ Finset.Icc 2 n, Real.posLog (w (projectiveRootInvariant f₁ k)))) =
          (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w Δ₁)) +
            ∑ k ∈ Finset.Icc 2 n,
              ∑ w : InfinitePlace K,
                (w.mult : ℝ) * Real.posLog (w (projectiveRootInvariant f₁ k)) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have hJ_inf_sum :
        (∑ k ∈ Finset.Icc 2 n,
            ∑ w : InfinitePlace K,
              (w.mult : ℝ) * Real.posLog (w (projectiveRootInvariant f₁ k))) ≤
          (d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
            absoluteLogHeight (projectiveRootInvariant f₁ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hLH := NumberField.logHeight₁_eq (projectiveRootInvariant f₁ k)
      have hfin_nn : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v (projectiveRootInvariant f₁ k)) :=
        finsum_nonneg fun _ => Real.posLog_nonneg
      have hle :
          (∑ w : InfinitePlace K,
              (w.mult : ℝ) * Real.posLog (w (projectiveRootInvariant f₁ k))) ≤
            Height.logHeight₁ (projectiveRootInvariant f₁ k) := by linarith
      exact hle.trans (le_of_eq (logHeight₁_eq_finrank_mul_absoluteLogHeight _))
    linarith
  -- 6. Minkowski convex-body extraction on `𝔘` from `TruthMines.Core`
  let B_scale : ℝ :=
    Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (d : ℝ)) +
      (L_norm + S_M) / (d : ℝ)
  let rad_real : InfinitePlace K → ℝ := fun w => Real.exp (B_scale - Real.log (M_arch w))
  obtain ⟨u_tilde, hu_ne, hu_in, hu_out, hu_arch⟩ :=
    TruthMines.Core.exists_minkowski_fractionalIdeal_generator S_supp m_exp M_arch hM_pos
  -- 7. Verify `W' := (toDepressedScale W hu_ne) • W` is depressed and `𝓞_K`-integral
  let chg : CoprimeSuperellipticChange K m n :=
    CoprimeSuperellipticChange.toDepressedScale W hu_ne
  let W' : CoprimeSuperellipticCurve K m n := chg • W
  have hW'_dep : W'.IsDepressed :=
    CoprimeSuperellipticChange.toDepressedScale_isDepressed W hu_ne
  have hord_u : ∀ v : FinitePlace K, -m_exp v ≤ ordPlace v u_tilde := fun v => by
    by_cases hv : v ∈ S_supp
    · exact hu_in v hv
    · rw [hm_zero_outside v hv, neg_zero]
      exact hu_out v hv
  have hP_fin : ∀ (i : ℕ) (v : FinitePlace K), v (W'.P.coeff i) ≤ 1 := by
    intro i v
    by_cases hgt : n < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (W'.natDegree_P.trans_lt hgt), map_zero]
      exact zero_le_one
    · by_cases hieq : i = n
      · rw [hieq]
        have hlc : W'.P.coeff n = 1 := by
          have := W'.monic_P.leadingCoeff
          rwa [Polynomial.leadingCoeff, W'.natDegree_P] at this
        rw [hlc, map_one]
      · by_cases hi_sub : i = n - 1
        · rw [hi_sub, hW'_dep.2, map_zero]
          exact zero_le_one
        · let k : ℕ := n - i
          have hk_Icc : k ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hi_eq : i = n - k := by omega
          have hmsub : m * (n - i) = m * k := rfl
          dsimp only [W', chg]
          rw [CoprimeSuperellipticChange.toDepressedScale_coeff_P W hu_ne i (not_lt.mp hgt),
            hmsub, hi_eq]
          change v (u_tilde ^ (m * k) * f₁.coeff (n - k)) ≤ 1
          by_cases hck : f₁.coeff (n - k) = 0
          · rw [hck, mul_zero, map_zero]; exact zero_le_one
          · have hk_T : k ∈ T_nz := Finset.mem_filter.mpr ⟨hk_Icc, hck⟩
            have hprod_ne : u_tilde ^ (m * k) * f₁.coeff (n - k) ≠ 0 :=
              mul_ne_zero (pow_ne_zero _ hu_ne) hck
            rw [finitePlace_le_one_iff_ordPlace_nonneg v hprod_ne,
              ordPlace_mul v (pow_ne_zero _ hu_ne) hck, ordPlace_pow v hu_ne (m * k)]
            have hu_v := hord_u v
            have hm_v := hm_le_ord v hk_T
            have hmul_u :
                -(((m * k : ℕ) : ℤ) * m_exp v) ≤
                  ((m * k : ℕ) : ℤ) * ordPlace v u_tilde := by
              have h1 :
                  (-(m_exp v) : ℤ) * ((m * k : ℕ) : ℤ) ≤
                    ordPlace v u_tilde * ((m * k : ℕ) : ℤ) :=
                Int.mul_le_mul_of_nonneg_right hu_v (by positivity)
              linarith
            omega
  have hW'_glob : W'.IsGlobalIntegral := by
    refine ⟨fun i => exists_ringOfIntegers_of_forall_finitePlace_le_one (hP_fin i),
      fun j hj i => ?_⟩
    rw [W'.yCoeff_eq_zero_of_Q_eq_zero hW'_dep.1 hj, Polynomial.coeff_zero]
    exact ⟨0, map_zero _⟩
  -- 8. Non-PID discriminant-radical defect bound via the Product Formula on `u_tilde`
  have hW'_defect :
      ∀ hΔ' : W'.P.discr ≠ 0,
        (∏ v ∈ sUnitSupport W'.P.discr hΔ',
            (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          ((3 * m * n : ℕ) : ℝ) ^ d *
            Real.sqrt |(NumberField.discr K : ℝ)| *
            (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
    intro hΔ'
    have hW'P_eq : W'.P = W'.completedPoly := by
      unfold CoprimeSuperellipticCurve.completedPoly CoprimeSuperellipticCurve.shiftPoly
      rw [hW'_dep.1, mul_zero, zero_pow (by omega), add_zero]
    have hW'P_sep : W'.P.Separable := hW'P_eq ▸ W'.completedPoly_separable
    have hdiscr_le1 : ∀ v : FinitePlace K, v W'.P.discr ≤ 1 :=
      monic_ringOfIntegers_poly_discr_finitePlace_le_one
        W'.monic_P hW'P_sep W'.natDegree_P (by omega) hW'_glob.1
    have hW'P_discr_id : W'.P.discr = u_tilde ^ (m * N_pairs) * Δ₁ := by
      dsimp only [W', chg]
      rw [CoprimeSuperellipticChange.toDepressedScale_smul_P W hu_ne,
        affineScalePoly_discr hf₁_mon hf₁_sep (by rw [hf₁_deg]; omega)
          (pow_ne_zero m (inv_ne_zero hu_ne)) 0,
        hf₁_deg, ← inv_pow, inv_inv, ← pow_mul]
    let T_discr : Finset (FinitePlace K) := sUnitSupport W'.P.discr hΔ'
    let T_extra : Finset (FinitePlace K) := T_discr \ S_bad
    let S_u : Finset (FinitePlace K) := S_supp ∪ sUnitSupport u_tilde hu_ne
    have hδ_ge1_on_extra :
        ∀ v ∈ T_extra, (1 : ℤ) ≤ ordPlace v u_tilde + m_exp v := by
      intro v hv_ex
      have hv_in : v ∈ T_discr := (Finset.mem_sdiff.mp hv_ex).1
      have hv_not_bad : v ∉ S_bad := (Finset.mem_sdiff.mp hv_ex).2
      have hv_ne1 : v W'.P.discr ≠ 1 := (mem_sUnitSupport_iff hΔ' v).mp hv_in
      have hord_nn : 0 ≤ ordPlace v W'.P.discr :=
        (finitePlace_le_one_iff_ordPlace_nonneg v hΔ').mp (hdiscr_le1 v)
      have hord_ne0 : ordPlace v W'.P.discr ≠ 0 :=
        fun h0 => hv_ne1 ((finitePlace_eq_one_iff_ordPlace_eq_zero v hΔ').mpr h0)
      have hord_ge1 : (1 : ℤ) ≤ ordPlace v W'.P.discr := by omega
      have hord_id :
          ordPlace v W'.P.discr =
            ((m * N_pairs : ℕ) : ℤ) * ordPlace v u_tilde + ordPlace v Δ₁ := by
        rw [hW'P_discr_id, ordPlace_mul v (pow_ne_zero _ hu_ne) hΔ₁,
          ordPlace_pow v hu_ne (m * N_pairs)]
      have hout := hm_outside_Sbad v hv_not_bad
      have hle_mul :
          (1 : ℤ) ≤ ((m * N_pairs : ℕ) : ℤ) * (ordPlace v u_tilde + m_exp v) := by
        linarith
      have hnn : 0 ≤ ordPlace v u_tilde + m_exp v := by linarith [hord_u v]
      by_contra hlt1
      have h0 : ordPlace v u_tilde + m_exp v = 0 := by omega
      rw [h0, mul_zero] at hle_mul
      omega
    have hTextra_sub_Su : T_extra ⊆ S_u := by
      intro v hv_ex
      by_cases hvs : v ∈ S_supp
      · exact Finset.mem_union_left _ hvs
      · refine Finset.mem_union_right _ ?_
        have h1 := hδ_ge1_on_extra v hv_ex
        rw [hm_zero_outside v hvs, add_zero] at h1
        have hne0 : ordPlace v u_tilde ≠ 0 := by omega
        exact (mem_sUnitSupport_iff hu_ne v).mpr fun hv1 =>
          hne0 ((finitePlace_eq_one_iff_ordPlace_eq_zero v hu_ne).mp hv1)
    have hpf_u :
        (∑ v ∈ S_u,
            (ordPlace v u_tilde : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w u_tilde) := by
      have hpf := NumberField.prod_abs_eq_one hu_ne
      have hsupp :
          (fun v : FinitePlace K => v u_tilde).mulSupport ⊆ (S_u : Set (FinitePlace K)) := by
        intro v hv
        exact Finset.mem_coe.mpr
          (Finset.mem_union_right _ ((mem_sUnitSupport_iff hu_ne v).mpr hv))
      rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hpf
      have hw_pos : ∀ w : InfinitePlace K, 0 < w u_tilde :=
        fun w => InfinitePlace.pos_iff.mpr hu_ne
      have hv_pos : ∀ v : FinitePlace K, 0 < v u_tilde :=
        fun v => FinitePlace.pos_iff.mpr hu_ne
      have hlog := congrArg Real.log hpf
      rw [Real.log_one,
        Real.log_mul (Finset.prod_pos fun w _ => pow_pos (hw_pos w) _).ne'
          (Finset.prod_pos fun v _ => hv_pos v).ne',
        Real.log_prod (fun w _ => (pow_pos (hw_pos w) _).ne'),
        Real.log_prod (fun v _ => (hv_pos v).ne')] at hlog
      have hfin_rw :
          (∑ v ∈ S_u, Real.log (v u_tilde)) =
            -∑ v ∈ S_u,
              (ordPlace v u_tilde : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hu_ne, Real.log_zpow]
        push_cast; ring
      have hinf_rw :
          (∑ w : InfinitePlace K, Real.log (w u_tilde ^ w.mult)) =
            ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w u_tilde) :=
        Finset.sum_congr rfl fun w _ => Real.log_pow _ _
      rw [hinf_rw, hfin_rw] at hlog
      linarith
    have harch_sum_le :
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w u_tilde)) ≤
          (d : ℝ) * Real.log 3 + (1 / 2) * Real.log |(NumberField.discr K : ℝ)| + L_norm := by
      have hpt :
          ∀ w : InfinitePlace K,
            (w.mult : ℝ) * Real.log (w u_tilde) ≤
              (w.mult : ℝ) * (B_scale - Real.log (M_arch w)) := by
        intro w
        have hlog_le : Real.log (w u_tilde) ≤ B_scale - Real.log (M_arch w) := by
          have h1 := Real.log_le_log (InfinitePlace.pos_iff.mpr hu_ne) (hu_arch w).le
          rwa [Real.log_exp] at h1
        exact mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
      have hsum := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (InfinitePlace K))) => hpt w
      have hrhs :
          (∑ w : InfinitePlace K, (w.mult : ℝ) * (B_scale - Real.log (M_arch w))) =
            (d : ℝ) * B_scale - S_M := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hmult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (d : ℝ) := by
          exact_mod_cast (InfinitePlace.sum_mult_eq (K := K))
        rw [hmult]
      have hB_expand :
          (d : ℝ) * B_scale - S_M =
            (d : ℝ) * Real.log 3 + (1 / 2) * Real.log |(NumberField.discr K : ℝ)| + L_norm := by
        dsimp only [B_scale]
        field_simp [hd_rpos.ne']
        ring
      linarith
    have hm_sum_Su :
        (∑ v ∈ S_u,
            (m_exp v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) = -L_norm := by
      have hsub : S_supp ⊆ S_u := Finset.subset_union_left
      rw [← Finset.sum_subset hsub (fun v _ hnot => by
        rw [hm_zero_outside v hnot]; simp)]
      dsimp only [L_norm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      push_cast; ring
    have hextra_log_le :
        (∑ v ∈ T_extra, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          (d : ℝ) * Real.log 3 + (1 / 2) * Real.log |(NumberField.discr K : ℝ)| := by
      have hle_Su :
          (∑ v ∈ T_extra, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
            ∑ v ∈ S_u,
              ((ordPlace v u_tilde : ℝ) + (m_exp v : ℝ)) *
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        have h1 :
            (∑ v ∈ T_extra, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
              ∑ v ∈ T_extra,
                ((ordPlace v u_tilde : ℝ) + (m_exp v : ℝ)) *
                  Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
          have hge1 : (1 : ℝ) ≤ (ordPlace v u_tilde : ℝ) + (m_exp v : ℝ) := by
            exact_mod_cast hδ_ge1_on_extra v hv
          simpa using mul_le_mul_of_nonneg_right hge1 hlog_nn
        refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hTextra_sub_Su fun v _ _ => ?_)
        have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
        have hnn : (0 : ℝ) ≤ (ordPlace v u_tilde : ℝ) + (m_exp v : ℝ) := by
          have : (0 : ℤ) ≤ ordPlace v u_tilde + m_exp v := by linarith [hord_u v]
          exact_mod_cast this
        exact mul_nonneg hnn hlog_nn
      have hSu_split :
          (∑ v ∈ S_u,
              ((ordPlace v u_tilde : ℝ) + (m_exp v : ℝ)) *
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
            (∑ v ∈ S_u,
                (ordPlace v u_tilde : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
              (∑ v ∈ S_u,
                (m_exp v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have hv_ge1 : ∀ v : FinitePlace K,
        (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun v => by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hv_pos : ∀ v : FinitePlace K,
        (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      fun v => zero_lt_one.trans_le (hv_ge1 v)
    have hTextra_prod_le :
        (∏ v ∈ T_extra, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          (3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| := by
      have hrhs_pos : 0 < (3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| :=
        mul_pos (pow_pos (by norm_num) d) (Real.sqrt_pos.mpr hdiscr_pos)
      refine (Real.log_le_log_iff (Finset.prod_pos fun v _ => hv_pos v) hrhs_pos).mp ?_
      rw [Real.log_prod (fun v _ => (hv_pos v).ne'),
        Real.log_mul (pow_pos (by norm_num) d).ne' (Real.sqrt_pos.mpr hdiscr_pos).ne',
        Real.log_pow, Real.log_sqrt hdiscr_pos.le]
      linarith
    have hSbad_prod_le :
        (∏ v ∈ S_bad, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          ((m * n : ℕ) : ℝ) ^ d *
            (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
      have h1 := prod_union_le_prod_mul_prod S
        (sUnitSupport ((m * n : ℕ) : K) hmn_ne)
        (fun v => (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) hv_ge1
      have h2 := prod_sUnitSupport_natCast_absNorm_le (K := K) (m := m * n) (by positivity)
      calc
        (∏ v ∈ S_bad, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
          ≤ (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) *
              (∏ v ∈ sUnitSupport ((m * n : ℕ) : K) hmn_ne,
                (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := h1
        _ ≤ (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) *
              (((m * n : ℕ) : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left h2 (Finset.prod_nonneg fun v _ => (hv_pos v).le)
        _ = ((m * n : ℕ) : ℝ) ^ d *
              (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := mul_comm _ _
    have hT_sub : T_discr ⊆ T_extra ∪ S_bad := by
      intro v hv
      by_cases hvb : v ∈ S_bad
      · exact Finset.mem_union_right _ hvb
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvb⟩)
    have hT_le_union :
        (∏ v ∈ T_discr, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          ∏ v ∈ T_extra ∪ S_bad, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      finset_prod_le_prod_of_subset hT_sub
        (fun v => (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) hv_ge1
    have hunion_le := prod_union_le_prod_mul_prod T_extra S_bad
      (fun v => (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) hv_ge1
    calc
      (∏ v ∈ T_discr, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        ≤ (∏ v ∈ T_extra, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) *
            (∏ v ∈ S_bad, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) :=
          hT_le_union.trans hunion_le
      _ ≤ ((3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)|) *
            (((m * n : ℕ) : ℝ) ^ d *
              (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) :=
          mul_le_mul hTextra_prod_le hSbad_prod_le
            (Finset.prod_nonneg fun v _ => (hv_pos v).le)
            (mul_nonneg (pow_nonneg (by norm_num) d) (Real.sqrt_nonneg _))
      _ = ((3 * m * n : ℕ) : ℝ) ^ d *
            Real.sqrt |(NumberField.discr K : ℝ)| *
            (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
          have hpow3 :
              (3 : ℝ) ^ d * (((m * n : ℕ) : ℝ) ^ d) = ((3 * m * n : ℕ) : ℝ) ^ d := by
            rw [← mul_pow]
            congr 1
            push_cast
            ring
          calc
            ((3 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)|) *
                (((m * n : ℕ) : ℝ) ^ d *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)))
              = ((3 : ℝ) ^ d * (((m * n : ℕ) : ℝ) ^ d)) *
                  Real.sqrt |(NumberField.discr K : ℝ)| *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by ring
            _ = ((3 * m * n : ℕ) : ℝ) ^ d *
                  Real.sqrt |(NumberField.discr K : ℝ)| *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by rw [hpow3]
  -- 9. Bound `B_scale ≤ B_upper` and deduce the Weil height bound on `W'.P.coeff i`
  let B_upper : ℝ :=
    Real.log 3 +
      Real.log |(NumberField.discr K : ℝ)| / (2 * (d : ℝ)) +
      siegelLogConductor S +
      Real.log ((m * n : ℕ) : ℝ) +
      (1 / (N_pairs : ℝ)) *
        ∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k)
  have hB_upper_nn : 0 ≤ B_upper := by
    have hl3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
    have hlD : 0 ≤ Real.log |(NumberField.discr K : ℝ)| / (2 * (d : ℝ)) :=
      div_nonneg (Real.log_nonneg hdiscr_ge1) (by positivity)
    have hcond_nn : 0 ≤ siegelLogConductor S := by
      unfold siegelLogConductor
      refine div_nonneg (Finset.sum_nonneg fun v _ => ?_) hd_rpos.le
      exact Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
    have hlmn : 0 ≤ Real.log ((m * n : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ m * n by nlinarith))
    have hsum_nn :
        0 ≤ (1 / (N_pairs : ℝ)) *
            ∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => absoluteLogHeight_nonneg _)
    dsimp only [B_upper]
    linarith
  have hB_scale_le : B_scale ≤ B_upper := by
    have hcond_Sbad_le :
        siegelLogConductor S_bad ≤ siegelLogConductor S + Real.log ((m * n : ℕ) : ℝ) :=
      (TruthMines.Core.siegelLogConductor_union_le S _).trans
        (add_le_add_right (siegelLogConductor_sUnitSupport_natCast_le (by positivity)) _)
    have hL_SM :
        (L_norm + S_M) / (d : ℝ) ≤
          siegelLogConductor S_bad +
            (1 / (N_pairs : ℝ)) *
              ∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k) := by
      rw [div_le_iff₀ hd_rpos]
      have hcomb :
          ((m * N_pairs : ℕ) : ℝ) * (L_norm + S_M) ≤
            ((m * N_pairs : ℕ) : ℝ) * ((d : ℝ) * siegelLogConductor S_bad) +
              2 * ((d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
                absoluteLogHeight (projectiveRootInvariant f₁ k)) := by
        linarith [hL_norm_bound, hS_M_bound]
      have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hJ_nn :
          0 ≤ (d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
              absoluteLogHeight (projectiveRootInvariant f₁ k) :=
        mul_nonneg hd_rpos.le (Finset.sum_nonneg fun _ _ => absoluteLogHeight_nonneg _)
      have h2_le_m :
          2 * ((d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
              absoluteLogHeight (projectiveRootInvariant f₁ k)) ≤
            (m : ℝ) * ((d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
              absoluteLogHeight (projectiveRootInvariant f₁ k)) :=
        mul_le_mul_of_nonneg_right hm_ge2 hJ_nn
      have hcomb_m :
          ((m * N_pairs : ℕ) : ℝ) * (L_norm + S_M) ≤
            ((m * N_pairs : ℕ) : ℝ) * ((d : ℝ) * siegelLogConductor S_bad) +
              (m : ℝ) * ((d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
                absoluteLogHeight (projectiveRootInvariant f₁ k)) :=
        by linarith [hcomb, h2_le_m]
      have hdiv :
          L_norm + S_M ≤
            (((m * N_pairs : ℕ) : ℝ) * ((d : ℝ) * siegelLogConductor S_bad) +
                (m : ℝ) * ((d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
                  absoluteLogHeight (projectiveRootInvariant f₁ k))) /
              ((m * N_pairs : ℕ) : ℝ) :=
        (le_div_iff₀ hmN_rpos).mpr (by linarith [hcomb_m])
      have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hrhs_eq :
          (((m * N_pairs : ℕ) : ℝ) * ((d : ℝ) * siegelLogConductor S_bad) +
              (m : ℝ) * ((d : ℝ) * ∑ k ∈ Finset.Icc 2 n,
                absoluteLogHeight (projectiveRootInvariant f₁ k))) /
            ((m * N_pairs : ℕ) : ℝ) =
          (siegelLogConductor S_bad +
              (1 / (N_pairs : ℝ)) *
                ∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k)) *
            (d : ℝ) := by
        push_cast
        field_simp [hm_rpos.ne', hN_pairs_rpos.ne']
      rwa [hrhs_eq] at hdiv
    dsimp only [B_scale, B_upper]
    linarith
  let B_top : ℝ := ((m * n : ℕ) : ℝ) * B_upper
  have hB_top_nn : 0 ≤ B_top := mul_nonneg (Nat.cast_nonneg _) hB_upper_nn
  have hrm_prod : ∀ w : InfinitePlace K, rad_real w * M_arch w = Real.exp B_scale := by
    intro w
    dsimp only [rad_real]
    rw [Real.exp_sub, Real.exp_log (hM_pos w), div_mul_cancel₀ _ (hM_pos w).ne']
  refine ⟨chg, hW'_dep, hW'_glob, hW'_defect, fun i => ?_⟩
  by_cases hgt : n < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (W'.natDegree_P.trans_lt hgt),
      absoluteLogHeight_zero]
    exact hB_top_nn
  · by_cases hieq : i = n
    · rw [hieq]
      have hlc : W'.P.coeff n = 1 := by
        have := W'.monic_P.leadingCoeff
        rwa [Polynomial.leadingCoeff, W'.natDegree_P] at this
      rw [hlc, absoluteLogHeight_one]
      exact hB_top_nn
    · by_cases hi_sub : i = n - 1
      · rw [hi_sub, hW'_dep.2, absoluteLogHeight_zero]
        exact hB_top_nn
      · let k : ℕ := n - i
        have hk_Icc : k ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hi_eq : i = n - k := by omega
        have hmsub : m * (n - i) = m * k := rfl
        refine absoluteLogHeight_le_of_forall_finitePlace_le_one (hP_fin i) hB_top_nn fun w => ?_
        dsimp only [W', chg]
        rw [CoprimeSuperellipticChange.toDepressedScale_coeff_P W hu_ne i (not_lt.mp hgt),
          hmsub, hi_eq, map_mul, map_pow]
        have hwu : (w u_tilde) ^ (m * k) ≤ (rad_real w) ^ (m * k) :=
          pow_le_pow_left₀ (apply_nonneg w u_tilde) (hu_arch w).le (m * k)
        have h1 : (w u_tilde) ^ (m * k) * w (f₁.coeff (n - k)) ≤
            (rad_real w) ^ (m * k) * (M_arch w) ^ (m * k) :=
          mul_le_mul hwu (hM_coeff w hk_Icc) (apply_nonneg w _)
            (pow_nonneg (Real.exp_pos _).le _)
        have h2 : (rad_real w) ^ (m * k) * (M_arch w) ^ (m * k) =
            Real.exp (((m * k : ℕ) : ℝ) * B_scale) := by
          rw [← mul_pow, hrm_prod w, ← Real.exp_nat_mul]
        have h3 : ((m * k : ℕ) : ℝ) * B_scale ≤ B_top := by
          have ha : ((m * k : ℕ) : ℝ) * B_scale ≤ ((m * k : ℕ) : ℝ) * B_upper :=
            mul_le_mul_of_nonneg_left hB_scale_le (Nat.cast_nonneg _)
          have hb : ((m * k : ℕ) : ℝ) * B_upper ≤ ((m * n : ℕ) : ℝ) * B_upper := by
            have hc : ((m * k : ℕ) : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mul_le_mul_left m (Finset.mem_Icc.mp hk_Icc).2)
            exact mul_le_mul_of_nonneg_right hc hB_upper_nn
          exact ha.trans hb
        exact (h1.trans_eq h2).trans (Real.exp_le_exp.mpr h3)

/-! ## Section 3: Polynomial Effective Shafarevich Theorems & Northcott Finiteness -/

/-- **Class-Number-Free Polynomial Effective Shafarevich Theorem for Coprime Pointed Superelliptic
Curves** (resolving the global integral curve-model bound over `𝓞_K` beyond Jacobian Faltings height
bounds in de Jong–Rémond, *Algebra Number Theory* **5**(8), 2011, 1133–1143, and von Känel,
*J. Théor. Nombres Bordeaux* **26**(2), 2014, p. 513 & Proposition 6.1):
For every coprime pair `(m, n)` (`2 ≤ m`, `3 ≤ n`, `Nat.Coprime m n`), degree bound `d_max : ℕ`,
and `ε > 0`, letting `m_n := n * (n - 1) * (n - 2)`, there exists `C > 0` (depending **only** on
`m`, `n`, `d_max`, and `ε`, with **zero** dependence on `K`, `h_K`, `h_S`, `R_K`, `S`, or `|S|`)
such that for every algebraic number field `K` (`[K : ℚ] ≤ d_max`), every finite set of places
`S : Finset (FinitePlace K)`, and every curve `W : CoprimeSuperellipticCurve K m n` satisfying
`W.HasGoodReductionOutside S`, there exists an explicit variable change
`chg : CoprimeSuperellipticChange K m n` whose transformed model `W' := chg • W` is depressed,
globally `𝓞_K`-integral, satisfies the non-PID radical defect bound
`∏_{v ∈ supp(W'.P.discr)} N(v) ≤ (3 m n)^{[K : ℚ]} √|discr K| (∏_{v ∈ S} N(v))`, and satisfies
`∀ i : ℕ, h_K(W'.P.coeff i) ≤ C * |discr K|^{m_n + ε} * (∏_{v ∈ S} N(v))^{m_n - 1 + ε}`. -/
theorem coprime_superelliptic_effective_shafarevich
    (m n : ℕ) (hm : 2 ≤ m) (hn : 3 ≤ n) (_hcop : Nat.Coprime m n)
    (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let m_n : ℕ := n * (n - 1) * (n - 2)
    ∃ C : ℝ, 0 < C ∧
      ∀ {K : Type u} [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S : Finset (FinitePlace K)) (W : CoprimeSuperellipticCurve K m n),
          W.HasGoodReductionOutside S →
          ∃ chg : CoprimeSuperellipticChange K m n,
            (chg • W).IsDepressed ∧
            (chg • W).IsGlobalIntegral ∧
            (∀ hΔ' : (chg • W).P.discr ≠ 0,
              (∏ v ∈ sUnitSupport (chg • W).P.discr hΔ',
                  (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
                ((3 * m * n : ℕ) : ℝ) ^ (Module.finrank ℚ K) *
                  Real.sqrt |(NumberField.discr K : ℝ)| *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) ∧
            ∀ i : ℕ,
              absoluteLogHeight ((chg • W).P.coeff i) ≤
                C * |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) + ε) *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                    (((m_n - 1 : ℕ) : ℝ) + ε) := by
  intro m_n
  obtain ⟨C_inv, hC_inv_pos, hinv_bound⟩ :=
    depressed_projective_invariants_height_bound.{u} n hn d_max (le_refl (0 : ℝ)) hε
  let m_fac : ℝ := ((m : ℝ) ^ d_max) ^ (((m_n - 1 : ℕ) : ℝ) + ε)
  have hm_rge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm_fac_pos : 0 < m_fac :=
    Real.rpow_pos_of_pos (pow_pos (zero_lt_one.trans_le hm_rge1) d_max) _
  let C_tot : ℝ :=
    ((m * n : ℕ) : ℝ) *
        (Real.log 3 + 1 + 1 + Real.log ((m * n : ℕ) : ℝ) + C_inv * m_fac) + 1
  have hC_tot_pos : 0 < C_tot := by
    have hl3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
    have hlmn : 0 ≤ Real.log ((m * n : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ m * n by nlinarith))
    dsimp only [C_tot]
    positivity
  refine ⟨C_tot, hC_tot_pos, ?_⟩
  intro K _ _ hdeg_K S W hgood
  obtain ⟨chg, hdep, hglob, hdefect, hcoeff_le⟩ :=
    exists_integral_depressed_superelliptic_model_height_and_defect_le W S hgood
  let f₁ : K[X] := CoprimeSuperellipticChange.depressedCompletedPoly W
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S_m : Finset (FinitePlace K) := S ∪ sUnitSupport (m : K) hm_ne
  have hlocal_Sm :
      ∀ v : FinitePlace K, v ∉ S_m →
        ∃ (a_v b_v : K), a_v ≠ 0 ∧
          (∀ i : ℕ, v ((affineScalePoly f₁ a_v b_v).coeff i) ≤ 1) ∧
          v (affineScalePoly f₁ a_v b_v).discr = 1 := by
    intro v hv_not_Sm
    have hv_notS : v ∉ S := fun h => hv_not_Sm (Finset.mem_union_left _ h)
    have hv_notm : v ∉ sUnitSupport (m : K) hm_ne :=
      fun h => hv_not_Sm (Finset.mem_union_right _ h)
    have hvm : v (m : K) = 1 :=
      by_contra fun hne => hv_notm ((mem_sUnitSupport_iff hm_ne v).mpr hne)
    obtain ⟨c_v, hc_coeff, hc_discr⟩ :=
      W.exists_local_completedPoly_unit_discr_of_hasGoodReductionAt (hgood v hv_notS) hvm
    let a_v : K := ((c_v.u : K)) ^ m
    have ha_v : a_v ≠ 0 := pow_ne_zero m c_v.u.ne_zero
    let b_v : K := c_v.r - CoprimeSuperellipticChange.traceCenter W
    have heq_poly : affineScalePoly f₁ a_v b_v = (c_v • W).completedPoly := by
      dsimp only [f₁, a_v, b_v]
      rw [CoprimeSuperellipticChange.smul_completedPoly,
        CoprimeSuperellipticChange.depressedCompletedPoly_eq_affineScale W,
        affineScalePoly_comp_mul W.completedPoly ha_v one_ne_zero
          (c_v.r - CoprimeSuperellipticChange.traceCenter W)
          (CoprimeSuperellipticChange.traceCenter W),
        one_mul, one_mul, sub_add_cancel]
    exact ⟨a_v, b_v, ha_v, fun i => by rw [heq_poly]; exact hc_coeff i,
      by rw [heq_poly]; exact hc_discr⟩
  have hJ_sum_Sm := hinv_bound hdeg_K f₁
    (CoprimeSuperellipticChange.depressedCompletedPoly_monic W)
    (CoprimeSuperellipticChange.depressedCompletedPoly_separable W)
    (CoprimeSuperellipticChange.depressedCompletedPoly_natDegree W)
    (CoprimeSuperellipticChange.depressedCompletedPoly_coeff_subleading W)
    S_m S_m (by linarith) (fun v hv _ => hlocal_Sm v hv) hlocal_Sm
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]; rw [← Int.cast_abs]; exact_mod_cast h1
  have hv_ge1 : ∀ v : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNS_ge1 : (1 : ℝ) ≤ N_S := finset_one_le_prod S _ fun v _ => hv_ge1 v
  have hNSm_le :
      (∏ v ∈ S_m, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ (m : ℝ) ^ d_max * N_S := by
    have h1 := prod_union_le_prod_mul_prod S (sUnitSupport (m : K) hm_ne)
      (fun v => (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) hv_ge1
    have h2 := prod_sUnitSupport_natCast_absNorm_le (K := K) (m := m) (by omega)
    have h3 : (m : ℝ) ^ (Module.finrank ℚ K) ≤ (m : ℝ) ^ d_max :=
      pow_le_pow_right₀ hm_rge1 hdeg_K
    calc
      (∏ v ∈ S_m, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        ≤ N_S * (∏ v ∈ sUnitSupport (m : K) hm_ne, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := h1
      _ ≤ N_S * (m : ℝ) ^ d_max :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (zero_le_one.trans hNS_ge1)
      _ = (m : ℝ) ^ d_max * N_S := mul_comm _ _
  have hJ_sum :
      (∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k)) ≤
        (C_inv * m_fac) * D_K ^ ((m_n : ℝ) + ε) * N_S ^ (((m_n - 1 : ℕ) : ℝ) + ε) := by
    have hNSm_nn : 0 ≤ ∏ v ∈ S_m, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.prod_nonneg fun v _ => zero_le_one.trans (hv_ge1 v)
    have hrpow_le :
        (∏ v ∈ S_m, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (((m_n - 1 : ℕ) : ℝ) + ε) ≤
          m_fac * N_S ^ (((m_n - 1 : ℕ) : ℝ) + ε) := by
      have h1 := Real.rpow_le_rpow (z := ((m_n - 1 : ℕ) : ℝ) + ε) hNSm_nn hNSm_le (by positivity)
      rw [Real.mul_rpow (pow_nonneg (zero_le_one.trans hm_rge1) d_max)
        (zero_le_one.trans hNS_ge1)] at h1
      exact h1
    have hCD_nn : 0 ≤ C_inv * D_K ^ ((m_n : ℝ) + ε) :=
      mul_nonneg hC_inv_pos.le (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _)
    calc
      (∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k))
        ≤ C_inv * D_K ^ ((m_n : ℝ) + ε) *
            (∏ v ∈ S_m, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (((m_n - 1 : ℕ) : ℝ) + ε) :=
          hJ_sum_Sm
      _ ≤ C_inv * D_K ^ ((m_n : ℝ) + ε) * (m_fac * N_S ^ (((m_n - 1 : ℕ) : ℝ) + ε)) :=
          mul_le_mul_of_nonneg_left hrpow_le hCD_nn
      _ = (C_inv * m_fac) * D_K ^ ((m_n : ℝ) + ε) * N_S ^ (((m_n - 1 : ℕ) : ℝ) + ε) := by ring
  have hmn_ge6 : 6 ≤ m_n := by
    dsimp only [m_n]
    calc
      6 = 3 * 2 * 1 := rfl
      _ ≤ n * (n - 1) * (n - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hn (by omega)) (by omega)
  let M_main : ℝ := D_K ^ ((m_n : ℝ) + ε) * N_S ^ (((m_n - 1 : ℕ) : ℝ) + ε)
  have hM_ge1 : 1 ≤ M_main :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hDK_ge1 (by positivity))
      (Real.one_le_rpow hNS_ge1 (by positivity))
  have hlogD_le_M : Real.log D_K / (2 * (Module.finrank ℚ K : ℝ)) ≤ M_main := by
    have hd_ge1 : (1 : ℝ) ≤ 2 * (Module.finrank ℚ K : ℝ) := by
      have : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
        exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
      linarith
    have h1 : Real.log D_K / (2 * (Module.finrank ℚ K : ℝ)) ≤ Real.log D_K :=
      div_le_self (Real.log_nonneg hDK_ge1) hd_ge1
    have h2 : Real.log D_K ≤ D_K := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hDK_ge1)]
    have h3 : D_K ≤ D_K ^ ((m_n : ℝ) + ε) := by
      conv_lhs => rw [← Real.rpow_one D_K]
      exact Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by
        have : (6 : ℝ) ≤ (m_n : ℝ) := by exact_mod_cast hmn_ge6
        linarith)
    have h4 : D_K ^ ((m_n : ℝ) + ε) ≤ M_main :=
      le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _)
        (Real.one_le_rpow hNS_ge1 (by positivity))
    exact ((h1.trans h2).trans h3).trans h4
  have hcond_le_M : siegelLogConductor S ≤ M_main := by
    have hd_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
    have hsum_eq :
        (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) = Real.log N_S :=
      (Real.log_prod fun v _ => (zero_lt_one.trans_le (hv_ge1 v)).ne').symm
    have h1 : siegelLogConductor S ≤ Real.log N_S := by
      unfold siegelLogConductor
      rw [hsum_eq]
      exact div_le_self (Real.log_nonneg hNS_ge1) hd_ge1
    have h2 : Real.log N_S ≤ N_S := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hNS_ge1)]
    have h3 : N_S ≤ N_S ^ (((m_n - 1 : ℕ) : ℝ) + ε) := by
      conv_lhs => rw [← Real.rpow_one N_S]
      exact Real.rpow_le_rpow_of_exponent_le hNS_ge1 (by
        have : (5 : ℝ) ≤ ((m_n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 5 ≤ m_n - 1 by omega)
        linarith)
    have h4 : N_S ^ (((m_n - 1 : ℕ) : ℝ) + ε) ≤ M_main :=
      le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hNS_ge1) _)
        (Real.one_le_rpow hDK_ge1 (by positivity))
    exact ((h1.trans h2).trans h3).trans h4
  have hJ_div_le :
      (1 / ((n * (n - 1) : ℕ) : ℝ)) *
          (∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k)) ≤
        (C_inv * m_fac) * M_main := by
    have hN_ge1 : (1 : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ n * (n - 1) by
        calc 1 ≤ 3 * 2 := by norm_num
        _ ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega))
    have hinv_le1 : (1 / ((n * (n - 1) : ℕ) : ℝ)) ≤ 1 :=
      div_le_one_of_le₀ hN_ge1 (by positivity)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k) :=
      Finset.sum_nonneg fun _ _ => absoluteLogHeight_nonneg _
    calc
      (1 / ((n * (n - 1) : ℕ) : ℝ)) *
          (∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k))
        ≤ 1 * (∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k)) :=
          mul_le_mul_of_nonneg_right hinv_le1 hsum_nn
      _ = ∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k) := one_mul _
      _ ≤ (C_inv * m_fac) * M_main := by
          have hrw :
              (C_inv * m_fac) * D_K ^ ((m_n : ℝ) + ε) * N_S ^ (((m_n - 1 : ℕ) : ℝ) + ε) =
                (C_inv * m_fac) * M_main := by dsimp only [M_main]; ring
          rwa [← hrw]
  refine ⟨chg, hdep, hglob, hdefect, fun i => ?_⟩
  have hi := hcoeff_le i
  have hl3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hlmn : 0 ≤ Real.log ((m * n : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ m * n by nlinarith))
  have hl3_M : Real.log 3 ≤ Real.log 3 * M_main := le_mul_of_one_le_right hl3 hM_ge1
  have hlmn_M : Real.log ((m * n : ℕ) : ℝ) ≤ Real.log ((m * n : ℕ) : ℝ) * M_main :=
    le_mul_of_one_le_right hlmn hM_ge1
  have hinner :
      Real.log 3 + Real.log D_K / (2 * (Module.finrank ℚ K : ℝ)) + siegelLogConductor S +
          Real.log ((m * n : ℕ) : ℝ) +
          (1 / ((n * (n - 1) : ℕ) : ℝ)) *
            ∑ k ∈ Finset.Icc 2 n, absoluteLogHeight (projectiveRootInvariant f₁ k) ≤
        (Real.log 3 + 1 + 1 + Real.log ((m * n : ℕ) : ℝ) + C_inv * m_fac) * M_main := by
    linarith
  have hmul_mn := mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg (m * n))
  have hC_eq :
      C_tot * M_main =
        C_tot * |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) + ε) *
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (((m_n - 1 : ℕ) : ℝ) + ε) := by
    dsimp only [M_main, D_K, N_S]; ring
  rw [← hC_eq]
  show _ ≤
    (((m * n : ℕ) : ℝ) *
        (Real.log 3 + 1 + 1 + Real.log ((m * n : ℕ) : ℝ) + C_inv * m_fac) + 1) * M_main
  nlinarith [hi, hmul_mn, hM_ge1]

/-- **Class-Number-Free Polynomial Effective Shafarevich Theorem for Nonspecial Picard Curves**
(`m = 3, n = 4`, smooth non-hyperelliptic plane quartics of genus `3` with a `ℤ / 3ℤ`-action,
Bouw–Koutsianas–Sijsling–Wewers 2020, Theorem 1.18):
Every nonspecial Picard curve `W : CoprimeSuperellipticCurve K 3 4` (`[K : ℚ] ≤ d_max`) having good
reduction outside `S` is `K`-isomorphic to a globally `𝓞_K`-integral depressed Picard normal form
`Y'³ = X'⁴ + c₂ X'² + c₃ X' + c₄` (`W'.Q = 0`, `W'.P.coeff 3 = 0`) whose logarithmic Weil heights
satisfy the universal polynomial bound
`∀ i : ℕ, h_K(W'.P.coeff i) ≤ C * |discr K|^{24 + ε} * (∏_{v ∈ S} N(v))^{23 + ε}`
with **zero** dependence on `h_K`, `h_S`, `R_K`, or `|S|`. -/
theorem nonspecial_picard_effective_shafarevich
    (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {K : Type u} [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S : Finset (FinitePlace K)) (W : CoprimeSuperellipticCurve K 3 4),
          W.HasGoodReductionOutside S →
          ∃ chg : CoprimeSuperellipticChange K 3 4,
            (chg • W).IsDepressed ∧
            (chg • W).IsGlobalIntegral ∧
            (∀ hΔ' : (chg • W).P.discr ≠ 0,
              (∏ v ∈ sUnitSupport (chg • W).P.discr hΔ',
                  (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
                (36 : ℝ) ^ (Module.finrank ℚ K) *
                  Real.sqrt |(NumberField.discr K : ℝ)| *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) ∧
            ∀ i : ℕ,
              absoluteLogHeight ((chg • W).P.coeff i) ≤
                C * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((23 : ℝ) + ε) := by
  obtain ⟨C, hC_pos, hgen⟩ :=
    coprime_superelliptic_effective_shafarevich.{u} 3 4 (by decide) (by decide) (by decide)
      d_max hε
  refine ⟨C, hC_pos, fun hdeg S W hgood => ?_⟩
  obtain ⟨chg, hdep, hglob, hdef, hcoeff⟩ := hgen hdeg S W hgood
  refine ⟨chg, hdep, hglob, ?_, ?_⟩
  · intro hΔ'
    simpa [show ((3 * 3 * 4 : ℕ) : ℝ) = 36 by norm_num] using hdef hΔ'
  · intro i
    simpa [show ((4 * (4 - 1) * (4 - 2) : ℕ) : ℝ) = 24 by norm_num,
      show ((4 * (4 - 1) * (4 - 2) - 1 : ℕ) : ℝ) = 23 by norm_num] using hcoeff i

/-- **Unconditional Shafarevich Finiteness Theorem for Coprime Pointed Superelliptic Curves**:
For every algebraic number field `K`, every coprime pair `(m, n)` (`2 ≤ m`, `3 ≤ n`), and every
finite set of places `S : Finset (FinitePlace K)`, the set of `K`-isomorphism classes
`{ c : CoprimeSuperellipticIsoClass K m n | c.HasGoodReductionOutside S }` is finite. -/
theorem coprime_superelliptic_shafarevich_finiteness
    (K : Type u) [Field K] [NumberField K]
    (m n : ℕ) (hm : 2 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime m n)
    (S : Finset (FinitePlace K)) :
    { c : CoprimeSuperellipticIsoClass K m n | c.HasGoodReductionOutside S }.Finite := by
  obtain ⟨C, _, hshaf⟩ :=
    coprime_superelliptic_effective_shafarevich.{u} m n hm hn hcop
      (Module.finrank ℚ K) zero_lt_one
  let m_n : ℕ := n * (n - 1) * (n - 2)
  let B : ℝ :=
    C * |(NumberField.discr K : ℝ)| ^ ((m_n : ℝ) + 1) *
      (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (((m_n - 1 : ℕ) : ℝ) + 1)
  let B₁ : ℝ := (Module.finrank ℚ K : ℝ) * B
  let Box : Set K := { x : K | Height.logHeight₁ x ≤ B₁ }
  have hBox_fin : Box.Finite := NumberField.finite_setOfPred_logHeight₁_le (K := K) B₁
  have : Finite Box := hBox_fin.to_subtype
  let Models : Set (CoprimeSuperellipticCurve K m n) :=
    { W' | W'.Q = 0 ∧ ∀ j : Fin n, W'.P.coeff j.1 ∈ Box }
  let enc : Models → (Fin n → Box) := fun W' j => ⟨W'.1.P.coeff j.1, W'.2.2 j⟩
  have henc_inj : Function.Injective enc := by
    intro W₁ W₂ heq
    apply Subtype.ext
    ext1
    · ext i
      by_cases hlt : i < n
      · have hj := congrFun heq ⟨i, hlt⟩
        exact congrArg Subtype.val hj
      · by_cases hieq : i = n
        · rw [hieq]
          have hlc1 : W₁.1.P.coeff n = 1 := by
            have := W₁.1.monic_P.leadingCoeff
            rwa [Polynomial.leadingCoeff, W₁.1.natDegree_P] at this
          have hlc2 : W₂.1.P.coeff n = 1 := by
            have := W₂.1.monic_P.leadingCoeff
            rwa [Polynomial.leadingCoeff, W₂.1.natDegree_P] at this
          rw [hlc1, hlc2]
        · have hgt : n < i := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (W₁.1.natDegree_P.trans_lt hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (W₂.1.natDegree_P.trans_lt hgt)]
    · rw [W₁.2.1, W₂.2.1]
  have : Finite Models := Finite.of_injective enc henc_inj
  have hModels_fin : Models.Finite := Set.toFinite Models
  refine (hModels_fin.image (Quotient.mk (coprimeSuperellipticSetoid K m n))).subset ?_
  intro c hc
  induction c using Quotient.inductionOn with
  | h W =>
    rw [Set.mem_ofPred_eq, CoprimeSuperellipticIsoClass.hasGoodReductionOutside_mk] at hc
    obtain ⟨chg, hdep, _, _, hcoeff⟩ := hshaf le_rfl S W hc
    refine ⟨chg • W, ⟨hdep.1, fun j => ?_⟩, Quotient.sound ⟨chg, rfl⟩⟩
    rw [Set.mem_ofPred_eq, logHeight₁_eq_finrank_mul_absoluteLogHeight]
    exact mul_le_mul_of_nonneg_left (hcoeff j.1) (Nat.cast_nonneg _)

/-- **Unconditional Shafarevich Finiteness Theorem for Nonspecial Picard Curves** (`m = 3, n = 4`,
genus `3`): over every algebraic number field `K` and finite set of places `S`, only finitely many
`K`-isomorphism classes of nonspecial Picard curves have good reduction outside `S`. -/
theorem nonspecial_picard_shafarevich_finiteness
    (K : Type u) [Field K] [NumberField K] (S : Finset (FinitePlace K)) :
    { c : CoprimeSuperellipticIsoClass K 3 4 | c.HasGoodReductionOutside S }.Finite :=
  coprime_superelliptic_shafarevich_finiteness K 3 4 (by decide) (by decide) (by decide) S

end TruthMines.PicardAndSuperellipticEffectiveShafarevich
