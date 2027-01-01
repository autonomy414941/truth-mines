module

public import TruthMines.Results.SuperellipticAndMordellBounds.CurveRadicalAndKummerUnramified
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits.AbcRadical
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits.NaturalCast
public import TruthMines.Core.Analysis.SubexponentialGrowth

/-!
# Curve- and Field-Uniform Sub-Exponential Bounds for General Hyperelliptic Equations

This module constructs the pointwise ratio-Kummer tower and proves the curve- and field-uniform
sub-exponential height bound `hyperelliptic_equation_curve_field_uniform_subexponential` for general
hyperelliptic equations
`f(x) = b y^2` (`3 ≤ f.natDegree`, `f.Separable`, `b ∈ K \ {0}`, `IsSIntegral S x`)
across all algebraic number fields `K` of degree `[K : ℚ] ≤ d_max`.

## Mathematical Mechanism and Literature Comparison

1. **Reusable Pointwise Tower-Step Builders & Unramified `S`-Unit Height Engine**:
   - `exists_separable_root_step_extension`: adjoins one new root of `f` not in an already-adjoined
     root set `U`, bounding the step degree by `f.natDegree - U.card` via squarefree polynomial
     factorization `f.map φ = (∏ u ∈ U, (X - C u)) * Q` and preserving `IsUnramifiedOutside K _ T_K`.
   - `exists_cyclotomic_step_extension`: adjoins a primitive `m`-th root of unity (`3 ≤ m`,
     `ζ^m = 1`, `ζ ≠ 1`, `ζ^2 ≠ 1`) of relative degree `≤ φ(m) ≤ m - 1`, unramified outside `supp(m)`.
   - `exists_kummer_step_extension`: adjoins an `m`-th root `ρ` of `γ ∈ E₀^\times` (`2 ≤ m`) of
     relative degree `≤ m`, unramified outside `T_K` whenever `(m : ℤ) ∣ ordPlace w₀ γ` outside `T_K`.
   - `abc_height_le_of_unramified_sunit`: combines `discr_le_of_isUnramifiedOutside`,
     `linear_discriminant_uniform_abc_bound`, and `exp_subexpPsi_conductor_decouple` for any
     `(S ∪ B_K ∪ supp(N))_M`-unit `z ∈ M \ {0, 1}` in an extension `M / K` unramified outside
     `B_K ∪ supp(N)`.

2. **Main Theorem (`hyperelliptic_equation_curve_field_uniform_subexponential`)**:
   Adjoining `3` distinct roots `α₁, α₂, α₃` of `f` (`[L : K] ≤ r(r - 1)(r - 2)`) and the two
   pointwise ratio square roots `ρ₁ = √((x - α₁)/(x - α₃))`, `ρ₂ = √((x - α₂)/(x - α₃))`
   (`[M_x : K] ≤ m_r = 4 r(r - 1)(r - 2)`), the projective cross-ratios
   `z₁ = (ρ₂ - 1)/(ρ₁ - 1)` and `z₂ = (ρ₂ + 1)/(ρ₁ + 1)` are genuine
   `(S ∪ curveBadPlaces f b ∪ supp(2))_{M_x}`-units (with poles when `w ∣ (x - α₃)` cancelling
   identically in numerator and denominator!) satisfying
   `ρ₁ = (2 - z₁ - z₂)/(z₂ - z₁)` and `x = (ρ₁^2 α₃ - α₁)/(ρ₁^2 - 1)` (independent of `b`).
   Compared against the published bound of Bérczes–Bugeaud–Győry–Mello–Ostafe–Sha
   (*Forum Mathematicum* **37**(1), 2025, 135–158, Theorem 2.1(i), Eq. (2.8)):
   `h(x) ≤ (16 r^3 s)^{80 r^4 s} |D_K|^{8 r^3} H(f^*)^{50 d r^4} Q_S^{20 r^3} N_S(b)^{16 r^3}`,
   combining this module's curve- and field-uniform unramified Kummer-tower and projective
   cross-ratio reduction with the repository's field-uniform sub-exponential `abc` theorem
   (`linear_discriminant_uniform_abc_bound` in
   `TruthMines.SzpiroAndEffectiveShafarevich.LinearDiscriminantUniformAbc`):
   - eliminates the combinatorial `(16 r^3 |S|)^{80 r^4 |S|}` factor,
   - lowers `Q_S^{20 r^3}` to sub-exponential `exp(C_1 ψ(max(r_K(S), 16)))`,
   - lowers `|D_K|^{8 r^3}` to `|D_K|^{4 r(r - 1)(r - 2) + ε}` (`24 + ε` vs `216` for `r = 3`),
   - replaces `N_S(b)^{16 r^3}` and `H(f^*)^{50 d r^4}` by linear `C_0 ∑ h_K(f.coeff j)` plus
     the squarefree radical `curveRadicalNorm(f, b)^{m_r - 1 + ε}`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Classical BigOperators NumberField Polynomial nonZeroDivisors
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.Core
open TruthMines.Core.NumberTheory
open TruthMines.SzpiroAndEffectiveShafarevich

universe u

open TruthMines.Core.NumberTheory (logarithmicRadical logarithmicRadical_le_siegelLogConductor)
open TruthMines.Core.NumberTheory (absoluteLogHeight_natCast_le)
open TruthMines.Core.Analysis.SubexponentialGrowth (subexpPsi subexpPsi_ge_2)

namespace TruthMines.SuperellipticAndMordellBounds

/-! ## Section 1: Reusable Pointwise Tower-Step Extension Builders -/

lemma ordPlace_algebraMap_dvd_of_dvd
    {E₀ E₁ : Type*} [Field E₀] [NumberField E₀] [Field E₁] [NumberField E₁] [Algebra E₀ E₁]
    {m : ℕ} (_hm1 : 1 ≤ m) {γ : E₀} (hγ : γ ≠ 0) (w₁ : FinitePlace E₁)
    (hdvd : (m : ℤ) ∣ ordPlace (restrictFinitePlace E₀ w₁) γ) :
    (m : ℤ) ∣ ordPlace w₁ (algebraMap E₀ E₁ γ) := by
  let w₀ : FinitePlace E₀ := restrictFinitePlace E₀ w₁
  rcases hdvd with ⟨k, hk⟩
  obtain ⟨π, hπ_ne, hπ_ord⟩ := exists_place_uniformizer w₀
  let γ_w : E₀ := γ * (π ^ (-k)) ^ m
  have hγw_ne : γ_w ≠ 0 :=
    mul_ne_zero hγ (pow_ne_zero m (zpow_ne_zero (-k) hπ_ne))
  have hγw_v1 : w₀ γ_w = 1 := by
    have hgt : (1 : ℝ) < (Ideal.absNorm w₀.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w₀.maximalIdeal
    have hpos : (0 : ℝ) < (Ideal.absNorm w₀.maximalIdeal.asIdeal : ℝ) := zero_lt_one.trans hgt
    dsimp only [γ_w]
    rw [map_mul, map_pow, map_zpow₀,
      finitePlace_eq_absNorm_zpow_neg_ordPlace w₀ hγ,
      finitePlace_eq_absNorm_zpow_neg_ordPlace w₀ hπ_ne,
      hπ_ord, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hpos.ne', hk]
    have hexp0 : -((m : ℤ) * k) + (-1 * -k) * (m : ℤ) = 0 := by ring
    rw [hexp0, zpow_zero]
  have hw₁_γw : w₁ (algebraMap E₀ E₁ γ_w) = 1 :=
    (finitePlace_algebraMap_eq_one_iff w₁ γ_w).mpr hγw_v1
  have hγ_decomp : γ = γ_w * (π ^ k) ^ m := by
    dsimp only [γ_w]
    rw [mul_assoc, ← mul_pow, ← zpow_add₀ hπ_ne, neg_add_cancel, zpow_zero, one_pow, mul_one]
  have hmap_decomp :
      algebraMap E₀ E₁ γ =
        algebraMap E₀ E₁ γ_w * (algebraMap E₀ E₁ (π ^ k)) ^ m := by
    conv_lhs => rw [hγ_decomp]
    rw [map_mul, map_pow]
  have hπk_E₁_ne : algebraMap E₀ E₁ (π ^ k) ≠ 0 :=
    (_root_.map_ne_zero (algebraMap E₀ E₁)).mpr (zpow_ne_zero k hπ_ne)
  have hγw_E₁_ne : algebraMap E₀ E₁ γ_w ≠ 0 :=
    (_root_.map_ne_zero (algebraMap E₀ E₁)).mpr hγw_ne
  rw [hmap_decomp, ordPlace_mul w₁ hγw_E₁_ne (pow_ne_zero m hπk_E₁_ne),
    ordPlace_eq_zero_of_finitePlace_eq_one w₁ hw₁_γw, zero_add,
    ordPlace_pow w₁ hπk_E₁_ne m]
  exact ⟨ordPlace w₁ (algebraMap E₀ E₁ (π ^ k)), rfl⟩

private lemma prod_X_sub_C_dvd_of_forall_eval_zero
    {F : Type*} [Field F] (P : F[X]) (U : Finset F)
    (hroots : ∀ u ∈ U, P.eval u = 0) :
    (∏ u ∈ U, (X - Polynomial.C u)) ∣ P := by
  induction U using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons]
    obtain ⟨Q, hPQ⟩ := ih (fun u hu => hroots u (Finset.mem_cons_of_mem hu))
    have ha0 : P.eval a = 0 := hroots a (Finset.mem_cons_self a t)
    rw [hPQ, Polynomial.eval_mul, Polynomial.eval_prod] at ha0
    have hprod_ne : (∏ u ∈ t, (a - u)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro u hu
      exact sub_ne_zero.mpr fun heq => hat (heq ▸ hu)
    have hprod_ev : (∏ x ∈ t, (X - Polynomial.C x).eval a) = ∏ u ∈ t, (a - u) :=
      Finset.prod_congr rfl fun u _ => by simp
    rw [hprod_ev] at ha0
    have hQa0 : Q.eval a = 0 := (mul_eq_zero.mp ha0).resolve_left hprod_ne
    obtain ⟨Q₂, hQQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hQa0
    refine ⟨Q₂, ?_⟩
    rw [hPQ, hQQ₂]
    ring

private lemma intermediateField_adjoin_self_eq_top
    {E₀ G : Type u} [Field E₀] [Field G] [Algebra E₀ G] (α_G : G) :
    let E_sub : IntermediateField E₀ G := IntermediateField.adjoin E₀ ({α_G} : Set G)
    let α : E_sub := ⟨α_G, IntermediateField.mem_adjoin_simple_self E₀ α_G⟩
    IntermediateField.adjoin E₀ ({α} : Set E_sub) = ⊤ := by
  intro E_sub α
  rw [eq_top_iff]
  intro x _
  have hmap :
      IntermediateField.adjoin E₀ ({α_G} : Set G) ≤
        (IntermediateField.adjoin E₀ ({α} : Set E_sub)).map E_sub.val := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨α, IntermediateField.mem_adjoin_simple_self E₀ α, rfl⟩
  rcases hmap x.2 with ⟨y, hy, hyx⟩
  have hy_eq : y = x := Subtype.ext hyx
  rwa [← hy_eq]

set_option maxHeartbeats 400000 in
/-- **Separable Root Step Extension Builder**:
Given `K ⊆ E₀ ⊆ G` where `f : K[X]` (`f.Separable`, `1 ≤ f.natDegree`, `b ≠ 0`) splits in `G` and a
finite set `U : Finset E₀` of already-adjoined roots of `f` with `U.card < f.natDegree`, constructs
an intermediate field `E₁` (`E₀ ⊆ E₁ ⊆ G`) and a new root `α ∈ E₁` distinct from `U`, with
`[E₁ : E₀] ≤ f.natDegree - U.card` and `IsUnramifiedOutside K E₁ T_K`. -/
lemma exists_separable_root_step_extension
    (K E₀ G : Type u) [Field K] [NumberField K]
    [Field E₀] [NumberField E₀] [Field G] [NumberField G]
    [Algebra K E₀] [Algebra E₀ G] [Algebra K G] [IsScalarTower K E₀ G]
    {f : K[X]} (hsep : f.Separable) (hr1 : 1 ≤ f.natDegree)
    {b : K} (hb : b ≠ 0) (hsp : (f.map (algebraMap K G)).Splits)
    (U : Finset E₀) (hU_roots : ∀ u ∈ U, Polynomial.eval u (f.map (algebraMap K E₀)) = 0)
    (hU_lt : U.card < f.natDegree)
    {T_K : Finset (FinitePlace K)} (hT_sub : curveBadPlaces f b ⊆ T_K)
    (hunram₀ : IsUnramifiedOutside K E₀ T_K) :
    ∃ (E₁ : Type u) (_ : Field E₁) (_ : NumberField E₁)
      (_ : Algebra K E₁) (_ : Algebra E₀ E₁) (_ : Algebra E₁ G)
      (_ : IsScalarTower K E₀ E₁) (_ : IsScalarTower K E₁ G) (_ : IsScalarTower E₀ E₁ G)
      (α : E₁),
      Polynomial.eval α (f.map (algebraMap K E₁)) = 0 ∧
      (∀ u ∈ U, algebraMap E₀ E₁ u ≠ α) ∧
      Module.finrank E₀ E₁ ≤ f.natDegree - U.card ∧
      IsUnramifiedOutside K E₁ T_K := by
  let φ₀ := algebraMap K E₀
  let ψ₀ := algebraMap E₀ G
  let χ := algebraMap K G
  have hχ_eq : χ = ψ₀.comp φ₀ :=
    RingHom.ext fun z => IsScalarTower.algebraMap_apply K E₀ G z
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hr1; omega
  have hf₀_ne : f.map φ₀ ≠ 0 := Polynomial.map_ne_zero hf_ne
  obtain ⟨Q, hfQ⟩ := prod_X_sub_C_dvd_of_forall_eval_zero (f.map φ₀) U hU_roots
  have hP_U_monic : (∏ u ∈ U, (X - Polynomial.C u)).Monic :=
    Polynomial.monic_prod_of_monic U _ fun u _ => Polynomial.monic_X_sub_C u
  have hP_U_deg : (∏ u ∈ U, (X - Polynomial.C u)).natDegree = U.card := by
    rw [Polynomial.natDegree_prod_of_monic U _ fun u _ => Polynomial.monic_X_sub_C u]
    simp
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfQ; exact hf₀_ne hfQ
  have hQ_deg : Q.natDegree = f.natDegree - U.card := by
    have hdeg_f₀ : (f.map φ₀).natDegree = f.natDegree :=
      f.natDegree_map_eq_of_injective φ₀.injective
    have hmul_deg :
        (f.map φ₀).natDegree =
          (∏ u ∈ U, (X - Polynomial.C u)).natDegree + Q.natDegree := by
      rw [hfQ, Polynomial.natDegree_mul hP_U_monic.ne_zero hQ_ne]
    omega
  have hQG_dvd : Q.map ψ₀ ∣ f.map χ := by
    refine ⟨(∏ u ∈ U, (X - Polynomial.C u)).map ψ₀, ?_⟩
    rw [hχ_eq, ← Polynomial.map_map, hfQ, Polynomial.map_mul, mul_comm]
  have hQG_sp : (Q.map ψ₀).Splits := hsp.of_dvd (Polynomial.map_ne_zero hf_ne) hQG_dvd
  have hQG_deg : 1 ≤ (Q.map ψ₀).natDegree := by
    rw [Q.natDegree_map_eq_of_injective ψ₀.injective, hQ_deg]; omega
  have hroots_card : (Q.map ψ₀).roots.card = (Q.map ψ₀).natDegree :=
    hQG_sp.natDegree_eq_card_roots.symm
  have hroots_nonempty : ∃ α_G : G, α_G ∈ (Q.map ψ₀).roots := by
    by_contra hnone
    push Not at hnone
    have hempty : (Q.map ψ₀).roots = 0 := Multiset.eq_zero_of_forall_notMem hnone
    rw [hempty, Multiset.card_zero] at hroots_card
    omega
  obtain ⟨α_G, hαG_mem⟩ := hroots_nonempty
  have hQ_eval_αG : Polynomial.eval α_G (Q.map ψ₀) = 0 :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero hQ_ne)).mp hαG_mem
  have hf_eval_αG : Polynomial.eval α_G (f.map χ) = 0 := by
    rw [hχ_eq, ← Polynomial.map_map, hfQ, Polynomial.map_mul, Polynomial.eval_mul,
      hQ_eval_αG, mul_zero]
  have hαG_ne_U : ∀ u ∈ U, ψ₀ u ≠ α_G := by
    intro u hu heq
    have hdvd1 : X - Polynomial.C (ψ₀ u) ∣ (∏ v ∈ U, (X - Polynomial.C v)).map ψ₀ := by
      rw [Polynomial.map_prod]
      refine Finset.dvd_prod_of_mem (fun v : E₀ => (X - Polynomial.C v).map ψ₀) hu |> fun h => ?_
      simpa using h
    have hdvd2 : X - Polynomial.C (ψ₀ u) ∣ Q.map ψ₀ := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, heq]
      exact hQ_eval_αG
    have hsq_dvd : (X - Polynomial.C (ψ₀ u)) * (X - Polynomial.C (ψ₀ u)) ∣ f.map χ := by
      rw [hχ_eq, ← Polynomial.map_map, hfQ, Polynomial.map_mul]
      exact mul_dvd_mul hdvd1 hdvd2
    have hunit : IsUnit (X - Polynomial.C (ψ₀ u)) :=
      (hsep.map (f := χ)).squarefree _ hsq_dvd
    exact Polynomial.not_isUnit_X_sub_C (ψ₀ u) hunit
  let E_sub : IntermediateField E₀ G := IntermediateField.adjoin E₀ ({α_G} : Set G)
  let α : E_sub := ⟨α_G, IntermediateField.mem_adjoin_simple_self E₀ α_G⟩
  have _ : IsScalarTower K E_sub G := IsScalarTower.of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply K E₀ E_sub,
      ← IsScalarTower.algebraMap_apply E₀ E_sub G]
    exact IsScalarTower.algebraMap_apply K E₀ G z
  have hadj_top : IntermediateField.adjoin E₀ ({α} : Set E_sub) = ⊤ :=
    intermediateField_adjoin_self_eq_top α_G
  have hα_eval : Polynomial.eval α (f.map (algebraMap K E_sub)) = 0 := by
    apply (algebraMap E_sub G).injective
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, Polynomial.map_map]
    have hcomp : (algebraMap E_sub G).comp (algebraMap K E_sub) = χ :=
      RingHom.ext fun z => (IsScalarTower.algebraMap_apply K E_sub G z).symm
    rw [hcomp]
    exact hf_eval_αG
  have hne_U : ∀ u ∈ U, algebraMap E₀ E_sub u ≠ α := by
    intro u hu heq
    apply hαG_ne_U u hu
    have h1 := congrArg (algebraMap E_sub G) heq
    rwa [← IsScalarTower.algebraMap_apply E₀ E_sub G] at h1
  have hdeg_le : Module.finrank E₀ E_sub ≤ f.natDegree - U.card := by
    have hint : IsIntegral E₀ α_G := Algebra.IsIntegral.isIntegral α_G
    have hQ_aeval : Polynomial.aeval α_G Q = 0 := by
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
    change Module.finrank E₀ (IntermediateField.adjoin E₀ ({α_G} : Set G)) ≤ _
    rw [IntermediateField.adjoin.finrank hint, ← hQ_deg]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd E₀ α_G hQ_aeval) hQ_ne
  have hunram₁ : IsUnramifiedOutside K E_sub T_K :=
    isUnramifiedOutside_step K E₀ E_sub hunram₀ fun 𝔓 hnot =>
      not_prime_dvd_differentIdeal_of_separable_root_step hsep hr1 hb hsp hα_eval hadj_top 𝔓
        (fun hbad => hnot (hT_sub hbad))
  exact ⟨E_sub, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, α, hα_eval, hne_U, hdeg_le, hunram₁⟩

/-- Base-field specialization (`E₀ = K`) of `exists_separable_root_step_extension` with a single
`Algebra K E₁` instance so downstream steps do not see duplicate `Algebra K E₁` witnesses. -/
lemma exists_separable_root_base_extension
    (K G : Type u) [Field K] [NumberField K] [Field G] [NumberField G] [Algebra K G]
    {f : K[X]} (hsep : f.Separable) (hr1 : 1 ≤ f.natDegree)
    {b : K} (hb : b ≠ 0) (hsp : (f.map (algebraMap K G)).Splits)
    {T_K : Finset (FinitePlace K)} (hT_sub : curveBadPlaces f b ⊆ T_K) :
    ∃ (E₁ : Type u) (_ : Field E₁) (_ : NumberField E₁)
      (_ : Algebra K E₁) (_ : Algebra E₁ G) (_ : IsScalarTower K E₁ G)
      (α : E₁),
      Polynomial.eval α (f.map (algebraMap K E₁)) = 0 ∧
      Module.finrank K E₁ ≤ f.natDegree ∧
      IsUnramifiedOutside K E₁ T_K := by
  have hsp' : (f.map (algebraMap K G)).Splits := hsp
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hr1; omega
  have hdeg_pos : 1 ≤ (f.map (algebraMap K G)).natDegree := by
    rw [f.natDegree_map_eq_of_injective (algebraMap K G).injective]; exact hr1
  have hcards : (f.map (algebraMap K G)).roots.card = (f.map (algebraMap K G)).natDegree :=
    hsp'.natDegree_eq_card_roots.symm
  have hnonempty : ∃ α_G : G, α_G ∈ (f.map (algebraMap K G)).roots := by
    by_contra hnone
    push Not at hnone
    have hempty : (f.map (algebraMap K G)).roots = 0 := Multiset.eq_zero_of_forall_notMem hnone
    rw [hempty, Multiset.card_zero] at hcards
    omega
  obtain ⟨α_G, hαG_mem⟩ := hnonempty
  have hf_eval_αG : Polynomial.eval α_G (f.map (algebraMap K G)) = 0 :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero hf_ne)).mp hαG_mem
  let E_sub : IntermediateField K G := IntermediateField.adjoin K ({α_G} : Set G)
  let α : E_sub := ⟨α_G, IntermediateField.mem_adjoin_simple_self K α_G⟩
  have hadj_top : IntermediateField.adjoin K ({α} : Set E_sub) = ⊤ :=
    intermediateField_adjoin_self_eq_top α_G
  have hα_eval : Polynomial.eval α (f.map (algebraMap K E_sub)) = 0 := by
    apply (algebraMap E_sub G).injective
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq K E_sub G]
    exact hf_eval_αG
  have hdeg_le : Module.finrank K E_sub ≤ f.natDegree := by
    have hint : IsIntegral K α_G := Algebra.IsIntegral.isIntegral α_G
    have hf_aeval : Polynomial.aeval α_G f = 0 := by
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
    change Module.finrank K (IntermediateField.adjoin K ({α_G} : Set G)) ≤ _
    rw [IntermediateField.adjoin.finrank hint]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K α_G hf_aeval) hf_ne
  have hunram₁ : IsUnramifiedOutside K E_sub T_K :=
    isUnramifiedOutside_step K K E_sub (isUnramifiedOutside_self K T_K) fun 𝔓 hnot =>
      not_prime_dvd_differentIdeal_of_separable_root_step hsep hr1 hb hsp hα_eval hadj_top 𝔓
        (fun hbad => hnot (hT_sub hbad))
  exact ⟨E_sub, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    α, hα_eval, hdeg_le, hunram₁⟩

/-- **Cyclotomic Step Extension Builder (`3 ≤ m`)**:
Given `K ⊆ E₀` and `3 ≤ m`, constructs a number-field extension `E₁` (`E₀ ⊆ E₁`) of relative degree
`[E₁ : E₀] ≤ m - 1` containing a primitive `m`-th root of unity `ζ` (`ζ ^ m = 1`, `ζ ≠ 1`,
`ζ ^ 2 ≠ 1`), preserving `IsUnramifiedOutside K E₁ T_K` whenever `sUnitSupport (m : K) _ ⊆ T_K`. -/
lemma exists_cyclotomic_step_extension
    (K E₀ : Type u) [Field K] [NumberField K] [Field E₀] [NumberField E₀] [Algebra K E₀]
    {m : ℕ} (hm3 : 3 ≤ m)
    {T_K : Finset (FinitePlace K)}
    (hT_m : sUnitSupport (m : K) (Nat.cast_ne_zero.mpr (by omega)) ⊆ T_K)
    (hunram₀ : IsUnramifiedOutside K E₀ T_K) :
    ∃ (E₁ : Type u) (_ : Field E₁) (_ : NumberField E₁)
      (_ : Algebra K E₁) (_ : Algebra E₀ E₁) (_ : IsScalarTower K E₀ E₁)
      (ζ : E₁),
      ζ ^ m = 1 ∧
      ζ ≠ 1 ∧
      ζ ^ 2 ≠ 1 ∧
      Module.finrank E₀ E₁ ≤ m - 1 ∧
      IsUnramifiedOutside K E₁ T_K := by
  let Φ : E₀[X] := Polynomial.cyclotomic m E₀
  have hΦ_monic : Φ.Monic := Polynomial.cyclotomic.monic m E₀
  have hΦ_ne : Φ ≠ 0 := hΦ_monic.ne_zero
  have hΦ_deg : Φ.natDegree = Nat.totient m := Polynomial.natDegree_cyclotomic m E₀
  have htot_pos : 1 ≤ Nat.totient m := Nat.totient_pos.mpr (by omega)
  have htot_le : Nat.totient m ≤ m - 1 := by
    have hlt : Nat.totient m < m := Nat.totient_lt m (by omega)
    omega
  let G_cyc : Type u := Φ.SplittingField
  have _ : FiniteDimensional E₀ G_cyc := Polynomial.IsSplittingField.finiteDimensional G_cyc Φ
  let _ : NumberField G_cyc := NumberField.of_module_finite E₀ G_cyc
  have hsp_Φ : (Φ.map (algebraMap E₀ G_cyc)).Splits :=
    Polynomial.IsSplittingField.splits G_cyc Φ
  have hcard_Φ : (Φ.map (algebraMap E₀ G_cyc)).roots.card = Nat.totient m := by
    rw [← hsp_Φ.natDegree_eq_card_roots, Φ.natDegree_map_eq_of_injective (algebraMap E₀ G_cyc).injective,
      hΦ_deg]
  have hnonempty : ∃ ζ_G : G_cyc, ζ_G ∈ (Φ.map (algebraMap E₀ G_cyc)).roots := by
    by_contra hnone
    push Not at hnone
    have hempty : (Φ.map (algebraMap E₀ G_cyc)).roots = 0 :=
      Multiset.eq_zero_of_forall_notMem hnone
    rw [hempty, Multiset.card_zero] at hcard_Φ
    omega
  obtain ⟨ζ_G, hζG_mem⟩ := hnonempty
  have hΦ_eval : Polynomial.eval ζ_G (Φ.map (algebraMap E₀ G_cyc)) = 0 :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero hΦ_ne)).mp hζG_mem
  have hcyc_G : Polynomial.IsRoot (Polynomial.cyclotomic m G_cyc) ζ_G := by
    rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic m (algebraMap E₀ G_cyc)]
    exact hΦ_eval
  have _ : NeZero (m : G_cyc) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  have hprim_G : IsPrimitiveRoot ζ_G m :=
    (Polynomial.isRoot_cyclotomic_iff (n := m) (R := G_cyc)).mp hcyc_G
  let E_sub : IntermediateField E₀ G_cyc := IntermediateField.adjoin E₀ ({ζ_G} : Set G_cyc)
  let ζ : E_sub := ⟨ζ_G, IntermediateField.mem_adjoin_simple_self E₀ ζ_G⟩
  have hadj_top : IntermediateField.adjoin E₀ ({ζ} : Set E_sub) = ⊤ :=
    intermediateField_adjoin_self_eq_top ζ_G
  have hζ_pow : ζ ^ m = 1 := Subtype.ext (by simpa using hprim_G.pow_eq_one)
  have hζ_ne1 : ζ ≠ 1 := fun h1 => hprim_G.ne_one (by omega) (congrArg Subtype.val h1)
  have hζ_sq_ne1 : ζ ^ 2 ≠ 1 := by
    intro h2
    have h2_G : ζ_G ^ 2 = 1 := congrArg Subtype.val h2
    have hdvd : m ∣ 2 := hprim_G.dvd_of_pow_eq_one 2 h2_G
    have hle : m ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hdeg_le : Module.finrank E₀ E_sub ≤ m - 1 := by
    have hint : IsIntegral E₀ ζ_G := Algebra.IsIntegral.isIntegral ζ_G
    have hΦ_aeval : Polynomial.aeval ζ_G Φ = 0 := by
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
    change Module.finrank E₀ (IntermediateField.adjoin E₀ ({ζ_G} : Set G_cyc)) ≤ _
    rw [IntermediateField.adjoin.finrank hint]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd E₀ ζ_G hΦ_aeval) hΦ_ne).trans
      (hΦ_deg.le.trans htot_le)
  have hunram₁ : IsUnramifiedOutside K E_sub T_K := by
    refine isUnramifiedOutside_step K E₀ E_sub hunram₀ fun 𝔓 hnot => ?_
    have hvm : (restrictFinitePlace K (FinitePlace.equivHeightOneSpectrum.symm 𝔓)) (m : K) = 1 := by
      by_contra hne1
      exact hnot (hT_m ((mem_sUnitSupport_iff (Nat.cast_ne_zero.mpr (by omega)) _).mpr hne1))
    exact not_prime_dvd_differentIdeal_of_cyclotomic_step (by omega) hζ_pow hadj_top 𝔓 hvm
  exact ⟨E_sub, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ζ, hζ_pow, hζ_ne1, hζ_sq_ne1, hdeg_le, hunram₁⟩

/-- **Pointwise Kummer Step Extension Builder (`2 ≤ m`)**:
Given `K ⊆ E₀`, `2 ≤ m`, and `γ ∈ E₀ \ {0}` whose valuation `ordPlace w₀ γ` is divisible by `m` at
every finite place `w₀` of `E₀` lying outside `T_K`, constructs a number-field extension `E₁`
(`E₀ ⊆ E₁`) of relative degree `[E₁ : E₀] ≤ m` containing `ρ : E₁` with `ρ ^ m = algebraMap E₀ E₁ γ`,
preserving `IsUnramifiedOutside K E₁ T_K` whenever `sUnitSupport (m : K) _ ⊆ T_K`. -/
lemma exists_kummer_step_extension
    (K E₀ : Type u) [Field K] [NumberField K] [Field E₀] [NumberField E₀] [Algebra K E₀]
    {m : ℕ} (hm2 : 2 ≤ m) {γ : E₀} (hγ : γ ≠ 0)
    {T_K : Finset (FinitePlace K)}
    (hT_m : sUnitSupport (m : K) (Nat.cast_ne_zero.mpr (by omega)) ⊆ T_K)
    (hunram₀ : IsUnramifiedOutside K E₀ T_K)
    (hdvd_ord : ∀ w₀ : FinitePlace E₀,
      restrictFinitePlace K w₀ ∉ T_K → (m : ℤ) ∣ ordPlace w₀ γ) :
    ∃ (E₁ : Type u) (_ : Field E₁) (_ : NumberField E₁)
      (_ : Algebra K E₁) (_ : Algebra E₀ E₁) (_ : IsScalarTower K E₀ E₁)
      (ρ : E₁),
      ρ ^ m = algebraMap E₀ E₁ γ ∧
      Module.finrank E₀ E₁ ≤ m ∧
      IsUnramifiedOutside K E₁ T_K := by
  let P : E₀[X] := X ^ m - Polynomial.C γ
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C γ (by omega)
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_deg : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C
  let G_kum : Type u := P.SplittingField
  have _ : FiniteDimensional E₀ G_kum := Polynomial.IsSplittingField.finiteDimensional G_kum P
  let _ : NumberField G_kum := NumberField.of_module_finite E₀ G_kum
  have hsp_P : (P.map (algebraMap E₀ G_kum)).Splits :=
    Polynomial.IsSplittingField.splits G_kum P
  have hcard_P : (P.map (algebraMap E₀ G_kum)).roots.card = m := by
    rw [← hsp_P.natDegree_eq_card_roots,
      P.natDegree_map_eq_of_injective (algebraMap E₀ G_kum).injective, hP_deg]
  have hnonempty : ∃ ρ_G : G_kum, ρ_G ∈ (P.map (algebraMap E₀ G_kum)).roots := by
    by_contra hnone
    push Not at hnone
    have hempty : (P.map (algebraMap E₀ G_kum)).roots = 0 :=
      Multiset.eq_zero_of_forall_notMem hnone
    rw [hempty, Multiset.card_zero] at hcard_P
    omega
  obtain ⟨ρ_G, hρG_mem⟩ := hnonempty
  have hP_eval : Polynomial.eval ρ_G (P.map (algebraMap E₀ G_kum)) = 0 :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero hP_ne)).mp hρG_mem
  have hρG_pow : ρ_G ^ m = algebraMap E₀ G_kum γ := by
    dsimp only [P] at hP_eval
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hP_eval
    exact hP_eval
  let E_sub : IntermediateField E₀ G_kum := IntermediateField.adjoin E₀ ({ρ_G} : Set G_kum)
  let ρ : E_sub := ⟨ρ_G, IntermediateField.mem_adjoin_simple_self E₀ ρ_G⟩
  have hadj_top : IntermediateField.adjoin E₀ ({ρ} : Set E_sub) = ⊤ :=
    intermediateField_adjoin_self_eq_top ρ_G
  have hρ_pow : ρ ^ m = algebraMap E₀ E_sub γ := Subtype.ext (by simpa using hρG_pow)
  have hdeg_le : Module.finrank E₀ E_sub ≤ m := by
    have hint : IsIntegral E₀ ρ_G := Algebra.IsIntegral.isIntegral ρ_G
    have hP_aeval : Polynomial.aeval ρ_G P = 0 := by
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
    change Module.finrank E₀ (IntermediateField.adjoin E₀ ({ρ_G} : Set G_kum)) ≤ _
    rw [IntermediateField.adjoin.finrank hint, ← hP_deg]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd E₀ ρ_G hP_aeval) hP_ne
  have hunram₁ : IsUnramifiedOutside K E_sub T_K := by
    refine isUnramifiedOutside_step K E₀ E_sub hunram₀ fun 𝔓 hnot => ?_
    let w₁ : FinitePlace E_sub := FinitePlace.equivHeightOneSpectrum.symm 𝔓
    have hvm : (restrictFinitePlace K w₁) (m : K) = 1 := by
      by_contra hne1
      exact hnot (hT_m ((mem_sUnitSupport_iff (Nat.cast_ne_zero.mpr (by omega)) _).mpr hne1))
    have hdvd_w₀ : (m : ℤ) ∣ ordPlace (restrictFinitePlace E₀ w₁) γ := by
      apply hdvd_ord
      rw [restrictFinitePlace_tower K E₀ E_sub w₁]
      exact hnot
    exact not_prime_dvd_differentIdeal_of_kummer_step (by omega) hγ hρ_pow hadj_top 𝔓 hvm hdvd_w₀
  exact ⟨E_sub, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ρ, hρ_pow, hdeg_le, hunram₁⟩

lemma prod_absNorm_union_le_mul {K : Type*} [Field K] [NumberField K]
    (A B : Finset (FinitePlace K)) :
    (∏ v ∈ A ∪ B, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
      (∏ v ∈ A, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) *
        (∏ v ∈ B, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
  rw [← Finset.prod_union_inter]
  exact le_mul_of_one_le_right
    (zero_le_one.trans (one_le_finset_prod_absNorm (A ∪ B)))
    (one_le_finset_prod_absNorm (A ∩ B))

/-- **Unified Unramified `S`-Unit Height & Sub-Exponential Conductor-Decoupling Engine**:
For every `d_max ≥ 1`, `M_deg ≥ 1`, `N_nat ≥ 2`, and `ε > 0`, there exist constants `C_abc > 0`
and `C_1 > 0` (depending only on `d_max, M_deg, N_nat, ε`) such that whenever `K ⊆ M` satisfies
`[K : ℚ] ≤ d_max`, `[M : K] ≤ M_deg`, and `IsUnramifiedOutside K M (B_K ∪ sUnitSupport (N_nat : K) _)`,
every `z ∈ M \ {0, 1}` for which both `z` and `1 - z` are `(S ∪ B_K ∪ sUnitSupport (N_nat : K) _)_M`-units
satisfies
`absoluteLogHeight z ≤ C_abc * |(NumberField.discr K : ℝ)| ^ ((M_deg : ℝ) + ε) * (∏ v ∈ B_K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (((M_deg - 1 : ℕ) : ℝ) + ε) * Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem abc_height_le_of_unramified_sunit
    {d_max M_deg N_nat : ℕ} (_hd_pos : 1 ≤ d_max) (hM_pos : 1 ≤ M_deg) (hN2 : 2 ≤ N_nat)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (C_abc C_1 : ℝ), 0 < C_abc ∧ 0 < C_1 ∧
      ∀ (K M : Type u) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M],
        Module.finrank ℚ K ≤ d_max →
        Module.finrank K M ≤ M_deg →
        ∀ (S B_K : Finset (FinitePlace K)),
          IsUnramifiedOutside K M
            (B_K ∪ sUnitSupport (N_nat : K) (Nat.cast_ne_zero.mpr (by omega))) →
          ∀ (z : M),
            z ≠ 0 →
            z ≠ 1 →
            IsSUnit
              (liftFinitePlaceSet M
                (S ∪ B_K ∪ sUnitSupport (N_nat : K) (Nat.cast_ne_zero.mpr (by omega)))) z →
            IsSUnit
              (liftFinitePlaceSet M
                (S ∪ B_K ∪ sUnitSupport (N_nat : K) (Nat.cast_ne_zero.mpr (by omega)))) (1 - z) →
            absoluteLogHeight z ≤
              C_abc * |(NumberField.discr K : ℝ)| ^ ((M_deg : ℝ) + ε) *
                (∏ v ∈ B_K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                  (((M_deg - 1 : ℕ) : ℝ) + ε) *
                Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
  let D_max : ℕ := M_deg * d_max
  have hM_rpos : (0 : ℝ) < (M_deg : ℝ) := by exact_mod_cast (show 0 < M_deg by omega)
  let ε₁ : ℝ := ε / (2 * (M_deg : ℝ))
  have hε₁ : 0 < ε₁ := div_pos hε (mul_pos two_pos hM_rpos)
  let κ : ℝ := linearUniformAbcConst D_max ε₁
  have hκ_pos : 0 < κ := linearUniformAbcConst_pos D_max hε₁
  let C_add : ℝ := ((2 * d_max : ℕ) : ℝ) * Real.log (N_nat : ℝ)
  have hC_add_nn : 0 ≤ C_add := by
    dsimp only [C_add]
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N_nat by omega)))
  obtain ⟨C_dec, C_1, hCdec_pos, hC1_pos, hdec⟩ :=
    exp_subexpPsi_conductor_decouple hκ_pos hC_add_nn d_max (half_pos hε)
  let K_serre : ℝ :=
    ((M_deg ^ (M_deg * (M_deg * d_max) ^ 2) : ℕ) : ℝ) *
      ((N_nat : ℝ) ^ (2 * d_max)) ^ (M_deg - 1)
  have hKserre_pos : 0 < K_serre := by
    dsimp only [K_serre]
    have h1 : 0 < M_deg ^ (M_deg * (M_deg * d_max) ^ 2) := Nat.pow_pos (by omega)
    have h2 : (0 : ℝ) < (N_nat : ℝ) := by exact_mod_cast (show 0 < N_nat by omega)
    exact mul_pos (by exact_mod_cast h1) (pow_pos (pow_pos h2 _) _)
  let C_abc : ℝ := K_serre ^ (1 + ε₁) * C_dec
  have hCabc_pos : 0 < C_abc := mul_pos (Real.rpow_pos_of_pos hKserre_pos _) hCdec_pos
  refine ⟨C_abc, C_1, hCabc_pos, hC1_pos, ?_⟩
  intro K M _ _ _ _ _ hdeg_K hdeg_rel S B_K hunram z hz0 hz1 huz hu1z
  have _ : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hdeg_M : Module.finrank ℚ M ≤ D_max := by
    have hmul : Module.finrank ℚ M = Module.finrank ℚ K * Module.finrank K M :=
      (Module.finrank_mul_finrank ℚ K M).symm
    rw [hmul, mul_comm]
    exact Nat.mul_le_mul hdeg_rel hdeg_K
  have hN_ne : (N_nat : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S_N : Finset (FinitePlace K) := sUnitSupport (N_nat : K) hN_ne
  let T_K : Finset (FinitePlace K) := B_K ∪ S_N
  let P_B : ℝ := ∏ v ∈ B_K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hPB_ge1 : 1 ≤ P_B := one_le_finset_prod_absNorm B_K
  have hDK_ge1 : 1 ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  -- Step 1: Linear-discriminant uniform `abc` in `M`
  have habc := linear_discriminant_uniform_abc_bound D_max hε₁ hdeg_M hz0 hz1
  dsimp only at habc
  have hnM_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ M : ℝ) := by exact_mod_cast finrank_rat_pos M
  have hhz_nn : 0 ≤ absoluteLogHeight z := by
    unfold absoluteLogHeight
    refine div_nonneg ?_ (finrank_rat_cast_pos M).le
    rw [NumberField.logHeight₁_eq]
    exact add_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
      (finsum_nonneg fun _ => Real.posLog_nonneg)
  have hhz_le :
      absoluteLogHeight z ≤
        |(NumberField.discr M : ℝ)| ^ (1 + ε₁) *
          Real.exp (κ * subexpPsi (max (logarithmicRadical z) 16)) := by
    have h1 : 1 * absoluteLogHeight z ≤ (Module.finrank ℚ M : ℝ) * absoluteLogHeight z :=
      mul_le_mul_of_nonneg_right hnM_ge1 hhz_nn
    rw [one_mul] at h1
    exact h1.trans habc
  -- Step 2: Conductor decoupling on `logarithmicRadical z`
  have hrad_le :
      logarithmicRadical z ≤
        (d_max : ℝ) * siegelLogConductor S + Real.log P_B + C_add := by
    have h1 : logarithmicRadical z ≤
        siegelLogConductor (liftFinitePlaceSet M (S ∪ B_K ∪ S_N)) :=
      logarithmicRadical_le_siegelLogConductor hz0 hz1 huz hu1z
    have h2 :
        siegelLogConductor (liftFinitePlaceSet M (S ∪ B_K ∪ S_N)) ≤
          (Module.finrank ℚ K : ℝ) * siegelLogConductor (S ∪ B_K ∪ S_N) :=
      siegelLogConductor_liftFinitePlaceSet_le M (S ∪ B_K ∪ S_N)
    have hnK_nn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := (finrank_rat_cast_pos K).le
    have hu1 := siegelLogConductor_union_le (S ∪ B_K) S_N
    have hu2 := siegelLogConductor_union_le S B_K
    have hnK_le : (Module.finrank ℚ K : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdeg_K
    have hS_term :
        (Module.finrank ℚ K : ℝ) * siegelLogConductor S ≤
          (d_max : ℝ) * siegelLogConductor S :=
      mul_le_mul_of_nonneg_right hnK_le (siegelLogConductor_nonneg S)
    have hB_term :
        (Module.finrank ℚ K : ℝ) * siegelLogConductor B_K = Real.log P_B :=
      finrank_mul_siegelLogConductor_eq_log_prod B_K
    have hN_term :
        (Module.finrank ℚ K : ℝ) * siegelLogConductor S_N ≤ C_add := by
      rw [finrank_mul_siegelLogConductor_eq_log_prod S_N]
      have hprodN := prod_absNorm_sUnitSupport_natCast_le (K := K) (N := N_nat) (by omega)
      have hposN : (0 : ℝ) < ∏ v ∈ S_N, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        zero_lt_one.trans_le (one_le_finset_prod_absNorm S_N)
      have hlogN := Real.log_le_log hposN hprodN
      rw [Real.log_pow] at hlogN
      have h2K : ((2 * Module.finrank ℚ K : ℕ) : ℝ) ≤ ((2 * d_max : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left 2 hdeg_K
      have hlog_nn : 0 ≤ Real.log (N_nat : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ N_nat by omega))
      exact hlogN.trans (mul_le_mul_of_nonneg_right h2K hlog_nn)
    have hcomb :
        (Module.finrank ℚ K : ℝ) * siegelLogConductor (S ∪ B_K ∪ S_N) ≤
          (Module.finrank ℚ K : ℝ) * siegelLogConductor S +
            (Module.finrank ℚ K : ℝ) * siegelLogConductor B_K +
            (Module.finrank ℚ K : ℝ) * siegelLogConductor S_N := by
      have hsum3 :
          siegelLogConductor (S ∪ B_K ∪ S_N) ≤
            siegelLogConductor S + siegelLogConductor B_K + siegelLogConductor S_N := by
        linarith [hu1, hu2]
      have h3 := mul_le_mul_of_nonneg_left hsum3 hnK_nn
      linarith
    linarith [h1, h2, hcomb, hS_term, hB_term, hN_term]
  have hexp_dec :
      Real.exp (κ * subexpPsi (max (logarithmicRadical z) 16)) ≤
        C_dec * P_B ^ (ε / 2) * Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) :=
    hdec (siegelLogConductor_nonneg S) hPB_ge1 hrad_le
  -- Step 3: Serre discriminant bound on `|discr M|`
  have hdiscr_raw := discr_le_of_isUnramifiedOutside K M hunram hdeg_rel hdeg_K
  have hprod_TK :
      (∏ v ∈ T_K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        P_B * (N_nat : ℝ) ^ (2 * d_max) := by
    have hu := prod_absNorm_union_le_mul B_K S_N
    have hN1 : (1 : ℝ) ≤ (N_nat : ℝ) := by exact_mod_cast (show 1 ≤ N_nat by omega)
    have hN_ub :
        (∏ v ∈ S_N, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          (N_nat : ℝ) ^ (2 * d_max) :=
      (prod_absNorm_sUnitSupport_natCast_le (K := K) (N := N_nat) (by omega)).trans
        (pow_le_pow_right₀ hN1 (Nat.mul_le_mul_left 2 hdeg_K))
    exact hu.trans (mul_le_mul_of_nonneg_left hN_ub (zero_le_one.trans hPB_ge1))
  have hdiscr_M :
      |(NumberField.discr M : ℝ)| ≤
        K_serre * |(NumberField.discr K : ℝ)| ^ M_deg * P_B ^ (M_deg - 1) := by
    have hpow_TK :
        (∏ v ∈ T_K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (M_deg - 1) ≤
          (P_B * (N_nat : ℝ) ^ (2 * d_max)) ^ (M_deg - 1) :=
      pow_le_pow_left₀ (zero_le_one.trans (one_le_finset_prod_absNorm T_K)) hprod_TK _
    calc
      |(NumberField.discr M : ℝ)|
        ≤ ((M_deg ^ (M_deg * (M_deg * d_max) ^ 2) : ℕ) : ℝ) *
            |(NumberField.discr K : ℝ)| ^ M_deg *
            (∏ v ∈ T_K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (M_deg - 1) := hdiscr_raw
      _ ≤ ((M_deg ^ (M_deg * (M_deg * d_max) ^ 2) : ℕ) : ℝ) *
            |(NumberField.discr K : ℝ)| ^ M_deg *
            (P_B * (N_nat : ℝ) ^ (2 * d_max)) ^ (M_deg - 1) :=
          mul_le_mul_of_nonneg_left hpow_TK (by positivity)
      _ = K_serre * |(NumberField.discr K : ℝ)| ^ M_deg * P_B ^ (M_deg - 1) := by
          dsimp only [K_serre]; rw [mul_pow]; ring
  have h1ε₁_nn : 0 ≤ 1 + ε₁ := by positivity
  have hdiscr_rpow :
      |(NumberField.discr M : ℝ)| ^ (1 + ε₁) ≤
        K_serre ^ (1 + ε₁) * |(NumberField.discr K : ℝ)| ^ ((M_deg : ℝ) + ε) *
          P_B ^ (((M_deg - 1 : ℕ) : ℝ) + ε / 2) := by
    have hstep1 := Real.rpow_le_rpow (abs_nonneg _) hdiscr_M h1ε₁_nn
    rw [Real.mul_rpow (mul_nonneg hKserre_pos.le (pow_nonneg (zero_le_one.trans hDK_ge1) _))
          (pow_nonneg (zero_le_one.trans hPB_ge1) _),
      Real.mul_rpow hKserre_pos.le (pow_nonneg (zero_le_one.trans hDK_ge1) _),
      ← Real.rpow_natCast |(NumberField.discr K : ℝ)| M_deg,
      ← Real.rpow_mul (zero_le_one.trans hDK_ge1),
      ← Real.rpow_natCast P_B (M_deg - 1),
      ← Real.rpow_mul (zero_le_one.trans hPB_ge1)] at hstep1
    have hexp_DK : (M_deg : ℝ) * (1 + ε₁) ≤ (M_deg : ℝ) + ε := by
      have h1 : (M_deg : ℝ) * ε₁ = ε / 2 := by
        dsimp only [ε₁]; field_simp [hM_rpos.ne']
      linarith
    have hexp_PB : ((M_deg - 1 : ℕ) : ℝ) * (1 + ε₁) ≤ ((M_deg - 1 : ℕ) : ℝ) + ε / 2 := by
      have hle_M : ((M_deg - 1 : ℕ) : ℝ) ≤ (M_deg : ℝ) := by
        exact_mod_cast Nat.sub_le M_deg 1
      have h1 : ((M_deg - 1 : ℕ) : ℝ) * ε₁ ≤ (M_deg : ℝ) * ε₁ :=
        mul_le_mul_of_nonneg_right hle_M hε₁.le
      have h2 : (M_deg : ℝ) * ε₁ = ε / 2 := by
        dsimp only [ε₁]; field_simp [hM_rpos.ne']
      linarith
    refine hstep1.trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hDK_ge1 hexp_DK)
        (Real.rpow_nonneg hKserre_pos.le _))
      (Real.rpow_le_rpow_of_exponent_le hPB_ge1 hexp_PB)
      (Real.rpow_nonneg (zero_le_one.trans hPB_ge1) _)
      (mul_nonneg (Real.rpow_nonneg hKserre_pos.le _)
        (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _))
  -- Step 4: Multiply `|discr M|^(1 + ε₁)` and `exp(...)`
  calc
    absoluteLogHeight z
      ≤ |(NumberField.discr M : ℝ)| ^ (1 + ε₁) *
          Real.exp (κ * subexpPsi (max (logarithmicRadical z) 16)) := hhz_le
    _ ≤ (K_serre ^ (1 + ε₁) * |(NumberField.discr K : ℝ)| ^ ((M_deg : ℝ) + ε) *
          P_B ^ (((M_deg - 1 : ℕ) : ℝ) + ε / 2)) *
          (C_dec * P_B ^ (ε / 2) *
            Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))) :=
        mul_le_mul hdiscr_rpow hexp_dec (Real.exp_pos _).le
          (mul_nonneg
            (mul_nonneg (Real.rpow_nonneg hKserre_pos.le _)
              (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _))
            (Real.rpow_nonneg (zero_le_one.trans hPB_ge1) _))
    _ = C_abc * |(NumberField.discr K : ℝ)| ^ ((M_deg : ℝ) + ε) *
          (P_B ^ (((M_deg - 1 : ℕ) : ℝ) + ε / 2) * P_B ^ (ε / 2)) *
          Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
        dsimp only [C_abc]; ring
    _ = C_abc * |(NumberField.discr K : ℝ)| ^ ((M_deg : ℝ) + ε) *
          P_B ^ (((M_deg - 1 : ℕ) : ℝ) + ε) *
          Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hPB_ge1)]
        have hexp_sum :
            (((M_deg - 1 : ℕ) : ℝ) + ε / 2) + ε / 2 = ((M_deg - 1 : ℕ) : ℝ) + ε := by ring
        rw [hexp_sum]

/-! ## Section 2: General Hyperelliptic Curve- and Field-Uniform Sub-Exponential Bound -/

/-- Pulls back local root integrality `𝔓 α_i ≤ 1` and pairwise root-difference unitness
`𝔓 (α_i - α_j) = 1` (`α_i ≠ α_j`) into **any** number-field extension `M / K` containing roots of a
separable polynomial `f : K[X]` (`1 ≤ f.natDegree`, `b ≠ 0`) at any finite place `𝔓 : FinitePlace M`
whose restriction to `K` lies outside `curveBadPlaces f b`. -/
lemma roots_integral_and_unit_diffs_in_any_extension
    {K M : Type u} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {f : K[X]} (hsep : f.Separable) (hr1 : 1 ≤ f.natDegree) {b : K} (hb : b ≠ 0)
    (𝔓 : FinitePlace M) (hv : restrictFinitePlace K 𝔓 ∉ curveBadPlaces f b) :
    (∀ α : M, Polynomial.eval α (f.map (algebraMap K M)) = 0 → 𝔓 α ≤ 1) ∧
    (∀ α₁ α₂ : M,
      Polynomial.eval α₁ (f.map (algebraMap K M)) = 0 →
      Polynomial.eval α₂ (f.map (algebraMap K M)) = 0 →
      α₁ ≠ α₂ → 𝔓 (α₁ - α₂) = 1) := by
  let f_M : M[X] := f.map (algebraMap K M)
  let G_M : Type u := f_M.SplittingField
  have _ : FiniteDimensional M G_M := Polynomial.IsSplittingField.finiteDimensional G_M f_M
  let _ : NumberField G_M := NumberField.of_module_finite M G_M
  have hmap_eq : f.map (algebraMap K G_M) = f_M.map (algebraMap M G_M) := by
    dsimp only [f_M]
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K M G_M]
  have hsp_GM : (f.map (algebraMap K G_M)).Splits := by
    rw [hmap_eq]
    exact Polynomial.IsSplittingField.splits G_M f_M
  obtain ⟨𝔔, h𝔔_𝔓⟩ := exists_lift_finitePlace G_M 𝔓
  have h𝔔_v : restrictFinitePlace K 𝔔 ∉ curveBadPlaces f b := by
    rw [← restrictFinitePlace_tower K M G_M 𝔔, h𝔔_𝔓]
    exact hv
  obtain ⟨hroots_int, hroots_diff⟩ :=
    splitting_roots_integral_and_unit_diffs_outside_curveBadPlaces hsep hr1 hb hsp_GM 𝔔 h𝔔_v
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hr1; omega
  have hmem_R :
      ∀ α : M, Polynomial.eval α f_M = 0 →
        algebraMap M G_M α ∈ (f.map (algebraMap K G_M)).roots.toFinset := by
    intro α hα
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hf_ne),
      Polynomial.IsRoot.def, hmap_eq, Polynomial.eval_map, Polynomial.eval₂_hom, hα, map_zero]
  constructor
  · intro α hα
    rw [← h𝔔_𝔓, ← finitePlace_algebraMap_le_one_iff]
    exact hroots_int _ (hmem_R α hα)
  · intro α₁ α₂ hα₁ hα₂ hne
    rw [← h𝔔_𝔓, ← finitePlace_algebraMap_eq_one_iff, map_sub]
    exact hroots_diff _ (hmem_R α₁ hα₁) _ (hmem_R α₂ hα₂)
      (fun h => hne ((algebraMap M G_M).injective h))

set_option maxHeartbeats 400000 in
private lemma hyperelliptic_crossRatios_are_sUnits
    {K M : Type u} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {f : K[X]} (hsep : f.Separable) (hr1 : 1 ≤ f.natDegree) {b : K} (hb : b ≠ 0)
    {S : Finset (FinitePlace K)} {x : K} (hxS : IsSIntegral S x)
    {α₁ α₂ α₃ ρ₁ ρ₂ : M}
    (hα₁ : Polynomial.eval α₁ (f.map (algebraMap K M)) = 0)
    (hα₂ : Polynomial.eval α₂ (f.map (algebraMap K M)) = 0)
    (hα₃ : Polynomial.eval α₃ (f.map (algebraMap K M)) = 0)
    (h₁₂ : α₁ ≠ α₂) (h₁₃ : α₁ ≠ α₃) (h₂₃ : α₂ ≠ α₃)
    (_hx₁ : algebraMap K M x ≠ α₁) (_hx₂ : algebraMap K M x ≠ α₂) (hx₃ : algebraMap K M x ≠ α₃)
    (hρ₁ : ρ₁ ^ 2 = (algebraMap K M x - α₁) / (algebraMap K M x - α₃))
    (hρ₂ : ρ₂ ^ 2 = (algebraMap K M x - α₂) / (algebraMap K M x - α₃))
    (hz₁_0 : (ρ₂ - 1) / (ρ₁ - 1) ≠ 0)
    (h1z₁_0 : 1 - (ρ₂ - 1) / (ρ₁ - 1) ≠ 0)
    (hz₂_0 : (ρ₂ + 1) / (ρ₁ + 1) ≠ 0)
    (h1z₂_0 : 1 - (ρ₂ + 1) / (ρ₁ + 1) ≠ 0) :
    let T_all : Finset (FinitePlace M) :=
      liftFinitePlaceSet M (S ∪ curveBadPlaces f b ∪ sUnitSupport (2 : K) two_ne_zero)
    IsSUnit T_all ((ρ₂ - 1) / (ρ₁ - 1)) ∧
    IsSUnit T_all (1 - (ρ₂ - 1) / (ρ₁ - 1)) ∧
    IsSUnit T_all ((ρ₂ + 1) / (ρ₁ + 1)) ∧
    IsSUnit T_all (1 - (ρ₂ + 1) / (ρ₁ + 1)) := by
  intro T_all
  let x_M : M := algebraMap K M x
  have hρ₁_ne1 : ρ₁ - 1 ≠ 0 := by
    intro h0
    have h1 : ρ₁ = 1 := sub_eq_zero.mp h0
    have hsq : ρ₁ ^ 2 = 1 := by rw [h1, one_pow]
    rw [hρ₁, div_eq_one_iff_eq (sub_ne_zero.mpr hx₃)] at hsq
    exact h₁₃ (by linear_combination -hsq)
  have hρ₁_neg1 : ρ₁ + 1 ≠ 0 := by
    intro h0
    have h1 : ρ₁ = -1 := eq_neg_of_add_eq_zero_left h0
    have hsq : ρ₁ ^ 2 = 1 := by rw [h1]; norm_num
    rw [hρ₁, div_eq_one_iff_eq (sub_ne_zero.mpr hx₃)] at hsq
    exact h₁₃ (by linear_combination -hsq)
  have h1z₁_eq : 1 - (ρ₂ - 1) / (ρ₁ - 1) = (ρ₁ - ρ₂) / (ρ₁ - 1) := by
    field_simp [hρ₁_ne1]; ring
  have h1z₂_eq : 1 - (ρ₂ + 1) / (ρ₁ + 1) = (ρ₁ - ρ₂) / (ρ₁ + 1) := by
    field_simp [hρ₁_neg1]; ring
  have hlocal :
      ∀ 𝔓 : FinitePlace M, 𝔓 ∉ T_all →
        𝔓 ((ρ₂ - 1) / (ρ₁ - 1)) = 1 ∧
        𝔓 (1 - (ρ₂ - 1) / (ρ₁ - 1)) = 1 ∧
        𝔓 ((ρ₂ + 1) / (ρ₁ + 1)) = 1 ∧
        𝔓 (1 - (ρ₂ + 1) / (ρ₁ + 1)) = 1 := by
    intro 𝔓 hnot
    have hv_not :
        restrictFinitePlace K 𝔓 ∉ S ∪ curveBadPlaces f b ∪ sUnitSupport (2 : K) two_ne_zero :=
      fun hmem => hnot ((mem_liftFinitePlaceSet_iff _ 𝔓).mpr hmem)
    have hv_not_S : restrictFinitePlace K 𝔓 ∉ S := fun h =>
      hv_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hv_not_bad : restrictFinitePlace K 𝔓 ∉ curveBadPlaces f b := fun h =>
      hv_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have h𝔓_x : 𝔓 x_M ≤ 1 :=
      (finitePlace_algebraMap_le_one_iff 𝔓 x).mpr (hxS (restrictFinitePlace K 𝔓) hv_not_S)
    obtain ⟨h_int, h_diff⟩ :=
      roots_integral_and_unit_diffs_in_any_extension hsep hr1 hb 𝔓 hv_not_bad
    have hα₁_le1 : 𝔓 α₁ ≤ 1 := h_int α₁ hα₁
    have hα₂_le1 : 𝔓 α₂ ≤ 1 := h_int α₂ hα₂
    have hα₃_le1 : 𝔓 α₃ ≤ 1 := h_int α₃ hα₃
    have hdiff₁₂ : 𝔓 (α₂ - α₁) = 1 := h_diff α₂ α₁ hα₂ hα₁ h₁₂.symm
    have hdiff₁₃ : 𝔓 (α₃ - α₁) = 1 := h_diff α₃ α₁ hα₃ hα₁ h₁₃.symm
    have hdiff₂₃ : 𝔓 (α₃ - α₂) = 1 := h_diff α₃ α₂ hα₃ hα₂ h₂₃.symm
    have hsub_le1 : ∀ α : M, 𝔓 α ≤ 1 → 𝔓 (x_M - α) ≤ 1 := by
      intro α hα
      rw [sub_eq_add_neg]
      have h := FinitePlace.add_le 𝔓 x_M (-α)
      rw [map_neg_eq_map] at h
      exact h.trans (max_le h𝔓_x hα)
    have hρ₁_sq_m1 : (ρ₁ - 1) * (ρ₁ + 1) = (α₃ - α₁) / (x_M - α₃) := by
      have h1 : (ρ₁ - 1) * (ρ₁ + 1) = ρ₁ ^ 2 - 1 := by ring
      rw [h1, hρ₁]
      dsimp only [x_M]
      field_simp [sub_ne_zero.mpr hx₃]; ring
    have hρ₂_sq_m1 : (ρ₂ - 1) * (ρ₂ + 1) = (α₃ - α₂) / (x_M - α₃) := by
      have h1 : (ρ₂ - 1) * (ρ₂ + 1) = ρ₂ ^ 2 - 1 := by ring
      rw [h1, hρ₂]
      dsimp only [x_M]
      field_simp [sub_ne_zero.mpr hx₃]; ring
    have hρ₁₂_sq : (ρ₁ - ρ₂) * (ρ₁ + ρ₂) = (α₂ - α₁) / (x_M - α₃) := by
      have h1 : (ρ₁ - ρ₂) * (ρ₁ + ρ₂) = ρ₁ ^ 2 - ρ₂ ^ 2 := by ring
      rw [h1, hρ₁, hρ₂]
      dsimp only [x_M]
      field_simp [sub_ne_zero.mpr hx₃]; ring
    rcases eq_or_lt_of_le (hsub_le1 α₃ hα₃_le1) with hx₃_eq1 | hx₃_lt1
    · -- Branch I: `𝔓 (x_M - α₃) = 1`
      have hρ₁_le1 : 𝔓 ρ₁ ≤ 1 := by
        have hsq : (𝔓 ρ₁) ^ 2 ≤ 1 := by
          rw [← map_pow, hρ₁, map_div₀, hx₃_eq1, div_one]
          exact hsub_le1 α₁ hα₁_le1
        by_contra hgt; push Not at hgt
        linarith [one_lt_pow₀ hgt (by decide : 2 ≠ 0), hsq]
      have hρ₂_le1 : 𝔓 ρ₂ ≤ 1 := by
        have hsq : (𝔓 ρ₂) ^ 2 ≤ 1 := by
          rw [← map_pow, hρ₂, map_div₀, hx₃_eq1, div_one]
          exact hsub_le1 α₂ hα₂_le1
        by_contra hgt; push Not at hgt
        linarith [one_lt_pow₀ hgt (by decide : 2 ≠ 0), hsq]
      have hpm1 : ∀ ρ : M, 𝔓 ρ ≤ 1 → 𝔓 (ρ - 1) ≤ 1 ∧ 𝔓 (ρ + 1) ≤ 1 := by
        intro ρ hρ
        refine ⟨?_, ?_⟩
        · rw [sub_eq_add_neg]
          have h := FinitePlace.add_le 𝔓 ρ (-1)
          rw [map_neg_eq_map, map_one] at h
          exact h.trans (max_le hρ le_rfl)
        · have h := FinitePlace.add_le 𝔓 ρ 1
          rw [map_one] at h
          exact h.trans (max_le hρ le_rfl)
      obtain ⟨hρ₁m_le, hρ₁p_le⟩ := hpm1 ρ₁ hρ₁_le1
      obtain ⟨hρ₂m_le, hρ₂p_le⟩ := hpm1 ρ₂ hρ₂_le1
      have hρ₁_prod1 : 𝔓 (ρ₁ - 1) * 𝔓 (ρ₁ + 1) = 1 := by
        rw [← map_mul, hρ₁_sq_m1, map_div₀, hdiff₁₃, hx₃_eq1, div_one]
      have hρ₂_prod1 : 𝔓 (ρ₂ - 1) * 𝔓 (ρ₂ + 1) = 1 := by
        rw [← map_mul, hρ₂_sq_m1, map_div₀, hdiff₂₃, hx₃_eq1, div_one]
      have hρ₁₂m_le : 𝔓 (ρ₁ - ρ₂) ≤ 1 := by
        rw [sub_eq_add_neg]
        have h := FinitePlace.add_le 𝔓 ρ₁ (-ρ₂)
        rw [map_neg_eq_map] at h
        exact h.trans (max_le hρ₁_le1 hρ₂_le1)
      have hρ₁₂p_le : 𝔓 (ρ₁ + ρ₂) ≤ 1 :=
        (FinitePlace.add_le 𝔓 ρ₁ ρ₂).trans (max_le hρ₁_le1 hρ₂_le1)
      have hρ₁₂_prod1 : 𝔓 (ρ₁ - ρ₂) * 𝔓 (ρ₁ + ρ₂) = 1 := by
        rw [← map_mul, hρ₁₂_sq, map_div₀, hdiff₁₂, hx₃_eq1, div_one]
      have hρ₁m_eq1 : 𝔓 (ρ₁ - 1) = 1 := by
        nlinarith [apply_nonneg 𝔓 (ρ₁ - 1), apply_nonneg 𝔓 (ρ₁ + 1), hρ₁m_le, hρ₁p_le, hρ₁_prod1]
      have hρ₁p_eq1 : 𝔓 (ρ₁ + 1) = 1 := by nlinarith [hρ₁m_eq1, hρ₁_prod1]
      have hρ₂m_eq1 : 𝔓 (ρ₂ - 1) = 1 := by
        nlinarith [apply_nonneg 𝔓 (ρ₂ - 1), apply_nonneg 𝔓 (ρ₂ + 1), hρ₂m_le, hρ₂p_le, hρ₂_prod1]
      have hρ₂p_eq1 : 𝔓 (ρ₂ + 1) = 1 := by nlinarith [hρ₂m_eq1, hρ₂_prod1]
      have hρ₁₂m_eq1 : 𝔓 (ρ₁ - ρ₂) = 1 := by
        nlinarith [apply_nonneg 𝔓 (ρ₁ - ρ₂), apply_nonneg 𝔓 (ρ₁ + ρ₂),
          hρ₁₂m_le, hρ₁₂p_le, hρ₁₂_prod1]
      rw [h1z₁_eq, h1z₂_eq]
      simp [map_div₀, hρ₁m_eq1, hρ₁p_eq1, hρ₂m_eq1, hρ₂p_eq1, hρ₁₂m_eq1]
    · -- Branch II: `𝔓 (x_M - α₃) < 1` (common pole `q > 1` cancels identically!)
      have hx₃_pos : 0 < 𝔓 (x_M - α₃) := FinitePlace.pos_iff.mpr (sub_ne_zero.mpr hx₃)
      have hx₁_eq1 : 𝔓 (x_M - α₁) = 1 := by
        have hrw : x_M - α₁ = (α₃ - α₁) - (α₃ - x_M) := by ring
        have hlt : 𝔓 (α₃ - x_M) < 𝔓 (α₃ - α₁) := by
          have hn : α₃ - x_M = -(x_M - α₃) := by ring
          rw [hn, map_neg_eq_map, hdiff₁₃]; exact hx₃_lt1
        rw [hrw, finitePlace_sub_eq_left_of_gt 𝔓 hlt, hdiff₁₃]
      have hx₂_eq1 : 𝔓 (x_M - α₂) = 1 := by
        have hrw : x_M - α₂ = (α₃ - α₂) - (α₃ - x_M) := by ring
        have hlt : 𝔓 (α₃ - x_M) < 𝔓 (α₃ - α₂) := by
          have hn : α₃ - x_M = -(x_M - α₃) := by ring
          rw [hn, map_neg_eq_map, hdiff₂₃]; exact hx₃_lt1
        rw [hrw, finitePlace_sub_eq_left_of_gt 𝔓 hlt, hdiff₂₃]
      let q : ℝ := 𝔓 ρ₁
      have hq_sq : q ^ 2 = 1 / 𝔓 (x_M - α₃) := by
        dsimp only [q]; rw [← map_pow, hρ₁, map_div₀, hx₁_eq1]
      have hρ₂_sq : (𝔓 ρ₂) ^ 2 = q ^ 2 := by
        rw [← map_pow, hρ₂, map_div₀, hx₂_eq1, hq_sq]
      have hq_gt1 : 1 < q := by
        have hgt_sq : 1 < q ^ 2 := by rw [hq_sq, one_lt_div hx₃_pos]; exact hx₃_lt1
        have hq_nn : 0 ≤ q := apply_nonneg 𝔓 ρ₁
        by_contra hle; push Not at hle
        linarith [pow_le_one₀ hq_nn hle (n := 2), hgt_sq]
      have hρ₂_eq_q : 𝔓 ρ₂ = q := by
        have h1 : (𝔓 ρ₂ - q) * (𝔓 ρ₂ + q) = 0 := by linear_combination hρ₂_sq
        rcases mul_eq_zero.mp h1 with hsub | hadd
        · linarith
        · linarith [apply_nonneg 𝔓 ρ₂, hq_gt1]
      have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
      have hρ₁m_q : 𝔓 (ρ₁ - 1) = q :=
        finitePlace_sub_eq_left_of_gt 𝔓 (by rw [map_one]; exact hq_gt1)
      have hρ₁p_q : 𝔓 (ρ₁ + 1) = q := by
        have hrw : ρ₁ + 1 = ρ₁ - (-1) := by ring
        rw [hrw]
        exact finitePlace_sub_eq_left_of_gt 𝔓 (by rw [map_neg_eq_map, map_one]; exact hq_gt1)
      have hρ₂m_q : 𝔓 (ρ₂ - 1) = q := by
        rw [finitePlace_sub_eq_left_of_gt 𝔓 (by rw [map_one, hρ₂_eq_q]; exact hq_gt1), hρ₂_eq_q]
      have hρ₂p_q : 𝔓 (ρ₂ + 1) = q := by
        have hrw : ρ₂ + 1 = ρ₂ - (-1) := by ring
        rw [hrw,
          finitePlace_sub_eq_left_of_gt 𝔓 (by rw [map_neg_eq_map, map_one, hρ₂_eq_q]; exact hq_gt1),
          hρ₂_eq_q]
      have hρ₁₂m_le : 𝔓 (ρ₁ - ρ₂) ≤ q := by
        rw [sub_eq_add_neg]
        have h := FinitePlace.add_le 𝔓 ρ₁ (-ρ₂)
        rw [map_neg_eq_map, hρ₂_eq_q] at h
        exact h.trans (max_le le_rfl le_rfl)
      have hρ₁₂p_le : 𝔓 (ρ₁ + ρ₂) ≤ q := by
        have h := FinitePlace.add_le 𝔓 ρ₁ ρ₂
        rw [hρ₂_eq_q] at h
        exact h.trans (max_le le_rfl le_rfl)
      have hρ₁₂_prod : 𝔓 (ρ₁ - ρ₂) * 𝔓 (ρ₁ + ρ₂) = q ^ 2 := by
        rw [← map_mul, hρ₁₂_sq, map_div₀, hdiff₁₂, ← hq_sq]
      have hρ₁₂m_q : 𝔓 (ρ₁ - ρ₂) = q := by
        nlinarith [apply_nonneg 𝔓 (ρ₁ - ρ₂), apply_nonneg 𝔓 (ρ₁ + ρ₂),
          hρ₁₂m_le, hρ₁₂p_le, hρ₁₂_prod, hq_pos]
      rw [h1z₁_eq, h1z₂_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [map_div₀, hρ₂m_q, hρ₁m_q, div_self hq_pos.ne']
      · rw [map_div₀, hρ₁₂m_q, hρ₁m_q, div_self hq_pos.ne']
      · rw [map_div₀, hρ₂p_q, hρ₁p_q, div_self hq_pos.ne']
      · rw [map_div₀, hρ₁₂m_q, hρ₁p_q, div_self hq_pos.ne']
  exact ⟨⟨hz₁_0, fun 𝔓 h => (hlocal 𝔓 h).1⟩,
    ⟨h1z₁_0, fun 𝔓 h => (hlocal 𝔓 h).2.1⟩,
    ⟨hz₂_0, fun 𝔓 h => (hlocal 𝔓 h).2.2.1⟩,
    ⟨h1z₂_0, fun 𝔓 h => (hlocal 𝔓 h).2.2.2⟩⟩

set_option maxHeartbeats 600000 in
/-- **Curve- and Field-Uniform Sub-Exponential Height Bound for General Hyperelliptic Equations**
(`f(x) = b y^2`, `3 ≤ f.natDegree`, `f.Separable`, `[K : ℚ] ≤ d_max`):
For every degree bound `d_max : ℕ`, every polynomial degree `r : ℕ` (`3 ≤ r`), and every `ε > 0`,
letting `m_r := 4 * r * (r - 1) * (r - 2)`, there exist constants `C_0 > 0` and `C_1 > 0`
(depending only on `d_max, r, ε`) such that for every number field `K` (`[K : ℚ] ≤ d_max`), every
separable polynomial `f : K[X]` of degree `r`, every `b ∈ K \ {0}`, every `S : Finset (FinitePlace K)`,
and every solution `(x, y) ∈ K × K` to `f.eval x = b * y ^ 2` with `IsSIntegral S x`,
`absoluteLogHeight x ≤ C_0 * (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (f.coeff j)) + C_0 * |(NumberField.discr K : ℝ)| ^ ((m_r : ℝ) + ε) * (curveRadicalNorm f b) ^ (((m_r - 1 : ℕ) : ℝ) + ε) * Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem hyperelliptic_equation_curve_field_uniform_subexponential
    (d_max r : ℕ) (hr3 : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    let m_r : ℕ := 4 * r * (r - 1) * (r - 2)
    ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
      ∀ (K : Type u) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (f : K[X]),
          f.Separable →
          f.natDegree = r →
          ∀ (b : K),
            b ≠ 0 →
            ∀ (S : Finset (FinitePlace K)) (x y : K),
              IsSIntegral S x →
              f.eval x = b * y ^ 2 →
              absoluteLogHeight x ≤
                C_0 * (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (f.coeff j)) +
                  C_0 * |(NumberField.discr K : ℝ)| ^ ((m_r : ℝ) + ε) *
                    (curveRadicalNorm f b) ^ (((m_r - 1 : ℕ) : ℝ) + ε) *
                    Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
  intro m_r
  by_cases hd0 : d_max = 0
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro K _ _ hdeg
    have hpos : 1 ≤ Module.finrank ℚ K := finrank_rat_pos K
    omega
  have hd_pos : 1 ≤ d_max := Nat.pos_of_ne_zero hd0
  have hm_r_pos : 1 ≤ m_r := by
    dsimp only [m_r]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  obtain ⟨C_abc, C_1, hCabc_pos, hC1_pos, habc_engine⟩ :=
    abc_height_le_of_unramified_sunit (d_max := d_max) (M_deg := m_r) (N_nat := 2)
      hd_pos hm_r_pos (by decide) hε
  let D_dm : ℝ := 2 * (d_max : ℝ) * (m_r : ℝ)
  let C_0 : ℝ :=
    max (4 * D_dm * (d_max : ℝ) + D_dm * (Real.log (r : ℝ) + 1) + 1)
      (16 * D_dm * C_abc + D_dm * (2 * Real.log (r : ℝ) + 18 * Real.log 2) + 1)
  have hD_nn : 0 ≤ D_dm := by positivity
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hC0_pos : 0 < C_0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_0, C_1, hC0_pos, hC1_pos, ?_⟩
  intro K _ _ hdeg_K f hsep hdeg_f b hb S x y hxS heq
  have hr1 : 1 ≤ f.natDegree := by omega
  have hr2 : 2 ≤ f.natDegree := by omega
  have hDK_ge1 : 1 ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hrad_ge1 : 1 ≤ curveRadicalNorm f b := one_le_curveRadicalNorm f b
  have hexp_ge1 : 1 ≤ Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
    have hpsi2 : 2 ≤ subexpPsi (max (siegelLogConductor S) 16) := subexpPsi_ge_2 (le_max_right _ _)
    exact Real.one_le_exp (mul_nonneg hC1_pos.le (by linarith))
  have hmain_factor_ge1 :
      1 ≤ |(NumberField.discr K : ℝ)| ^ ((m_r : ℝ) + ε) *
            (curveRadicalNorm f b) ^ (((m_r - 1 : ℕ) : ℝ) + ε) *
            Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
    have hp1 : 1 ≤ |(NumberField.discr K : ℝ)| ^ ((m_r : ℝ) + ε) :=
      Real.one_le_rpow hDK_ge1 (by positivity)
    have hp2 : 1 ≤ (curveRadicalNorm f b) ^ (((m_r - 1 : ℕ) : ℝ) + ε) :=
      Real.one_le_rpow hrad_ge1 (by positivity)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp1 hp2) hexp_ge1
  let H_f : ℝ := ∑ j ∈ Finset.range (r + 1), absoluteLogHeight (f.coeff j)
  have hHf_nn : 0 ≤ H_f := by
    refine Finset.sum_nonneg fun j _ => ?_
    unfold absoluteLogHeight
    refine div_nonneg ?_ (finrank_rat_cast_pos K).le
    rw [NumberField.logHeight₁_eq]
    exact add_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
      (finsum_nonneg fun _ => Real.posLog_nonneg)
  -- Construct `G := f.SplittingField` and adjoin `3` distinct roots `α₁, α₂, α₃` step by step
  let G : Type u := f.SplittingField
  have _ : FiniteDimensional K G := Polynomial.IsSplittingField.finiteDimensional G f
  let _ : NumberField G := NumberField.of_module_finite K G
  have hsp : (f.map (algebraMap K G)).Splits := Polynomial.IsSplittingField.splits G f
  have h2_ne : (2 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  let T_K : Finset (FinitePlace K) := curveBadPlaces f b ∪ sUnitSupport (2 : K) h2_ne
  -- Step 1: `E₁ = K(α₁)` (`[E₁ : K] ≤ r`)
  obtain ⟨E₁, _, _, _, _, _, α₁_E₁, hα₁_ev1, hdeg1, hunram1⟩ :=
    exists_separable_root_base_extension K G hsep hr1 hb hsp
      (T_K := T_K) Finset.subset_union_left
  -- Step 2: `E₂ = E₁(α₂)` (`[E₂ : E₁] ≤ r - 1`)
  obtain ⟨E₂, _, _, _, _, _, _, _, _, α₂_E₂, hα₂_ev2, hne_21, hdeg2, hunram2⟩ :=
    exists_separable_root_step_extension K E₁ G hsep hr1 hb hsp {α₁_E₁}
      (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hα₁_ev1)
      (by rw [Finset.card_singleton, hdeg_f]; omega)
      (T_K := T_K) Finset.subset_union_left hunram1
  let α₁_E₂ : E₂ := algebraMap E₁ E₂ α₁_E₁
  have h₁₂_E₂ : α₁_E₂ ≠ α₂_E₂ := hne_21 α₁_E₁ (Finset.mem_singleton_self _)
  have hα₁_ev2 : Polynomial.eval α₁_E₂ (f.map (algebraMap K E₂)) = 0 := by
    have hmap : f.map (algebraMap K E₂) = (f.map (algebraMap K E₁)).map (algebraMap E₁ E₂) := by
      rw [Polynomial.map_map]; congr 1; ext z; exact IsScalarTower.algebraMap_apply K E₁ E₂ z
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_hom, hα₁_ev1, map_zero]
  -- Step 3: `L = E₂(α₃)` (`[L : E₂] ≤ r - 2`)
  have hcard_U2 : ({α₁_E₂, α₂_E₂} : Finset E₂).card = 2 :=
    Finset.card_pair h₁₂_E₂
  obtain ⟨L, _, _, _, _, _, _, _, _, α₃_L, hα₃_evL, hne_3, hdeg3, hunramL⟩ :=
    exists_separable_root_step_extension K E₂ G hsep hr1 hb hsp {α₁_E₂, α₂_E₂}
      (fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | h2
        · exact hα₁_ev2
        · rw [Finset.mem_singleton.mp h2]; exact hα₂_ev2)
      (by rw [hcard_U2, hdeg_f]; omega)
      (T_K := T_K) Finset.subset_union_left hunram2
  let α₁_L : L := algebraMap E₂ L α₁_E₂
  let α₂_L : L := algebraMap E₂ L α₂_E₂
  have h₁₂_L : α₁_L ≠ α₂_L := fun h => h₁₂_E₂ ((algebraMap E₂ L).injective h)
  have h₁₃_L : α₁_L ≠ α₃_L := hne_3 α₁_E₂ (Finset.mem_insert_self _ _)
  have h₂₃_L : α₂_L ≠ α₃_L := hne_3 α₂_E₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hα₁_evL : Polynomial.eval α₁_L (f.map (algebraMap K L)) = 0 := by
    have hmap : f.map (algebraMap K L) = (f.map (algebraMap K E₂)).map (algebraMap E₂ L) := by
      rw [Polynomial.map_map]; congr 1; ext z; exact IsScalarTower.algebraMap_apply K E₂ L z
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_hom, hα₁_ev2, map_zero]
  have hα₂_evL : Polynomial.eval α₂_L (f.map (algebraMap K L)) = 0 := by
    have hmap : f.map (algebraMap K L) = (f.map (algebraMap K E₂)).map (algebraMap E₂ L) := by
      rw [Polynomial.map_map]; congr 1; ext z; exact IsScalarTower.algebraMap_apply K E₂ L z
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_hom, hα₂_ev2, map_zero]
  have hdeg_KL : Module.finrank K L ≤ r * (r - 1) * (r - 2) := by
    have hm1 : Module.finrank K E₂ = Module.finrank K E₁ * Module.finrank E₁ E₂ :=
      (Module.finrank_mul_finrank K E₁ E₂).symm
    have hm2 : Module.finrank K L = Module.finrank K E₂ * Module.finrank E₂ L :=
      (Module.finrank_mul_finrank K E₂ L).symm
    rw [hdeg_f] at hdeg1
    rw [Finset.card_singleton, hdeg_f] at hdeg2
    rw [hcard_U2, hdeg_f] at hdeg3
    rw [hm2, hm1]
    exact Nat.mul_le_mul (Nat.mul_le_mul hdeg1 hdeg2) hdeg3
  -- Degenerate root case: `x` coincides with one of `α₁, α₂, α₃`
  by_cases hx_root :
      algebraMap K L x = α₁_L ∨ algebraMap K L x = α₂_L ∨ algebraMap K L x = α₃_L
  · have hev_x : Polynomial.eval (algebraMap K L x) (f.map (algebraMap K L)) = 0 := by
      rcases hx_root with h1 | h2 | h3
      · rw [h1]; exact hα₁_evL
      · rw [h2]; exact hα₂_evL
      · rw [h3]; exact hα₃_evL
    have hroot_ub := root_absoluteLogHeight_le_sum_coeff hr1 hev_x
    rw [hdeg_f] at hroot_ub
    have hx_bc := absoluteLogHeight_le_baseChange (L := L) x
    have hdeg_QL : Module.finrank ℚ L ≤ d_max * m_r := by
      have hm : Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K L :=
        (Module.finrank_mul_finrank ℚ K L).symm
      have hKL_mr : Module.finrank K L ≤ m_r := by
        dsimp only [m_r]
        have hle : r * (r - 1) * (r - 2) ≤ 4 * (r * (r - 1) * (r - 2)) :=
          Nat.le_mul_of_pos_left _ (by decide)
        exact hdeg_KL.trans (hle.trans_eq (by ring))
      rw [hm]
      exact Nat.mul_le_mul hdeg_K hKL_mr
    have hnL_le : (Module.finrank ℚ L : ℝ) ≤ (d_max : ℝ) * (m_r : ℝ) := by
      exact_mod_cast hdeg_QL
    have h2nL_le : 2 * (Module.finrank ℚ L : ℝ) ≤ D_dm := by
      dsimp only [D_dm]
      nlinarith
    have h4D_le : 2 * (Module.finrank ℚ L : ℝ) * (2 * (Module.finrank ℚ K : ℝ)) ≤ C_0 := by
      have h1 : 4 * D_dm * (d_max : ℝ) + D_dm * (Real.log (r : ℝ) + 1) + 1 ≤ C_0 := le_max_left _ _
      have hnK_le : (Module.finrank ℚ K : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdeg_K
      have hprod :
          2 * (Module.finrank ℚ L : ℝ) * (2 * (Module.finrank ℚ K : ℝ)) ≤
            D_dm * (2 * (d_max : ℝ)) := by
        gcongr
      linarith [mul_nonneg hD_nn (show 0 ≤ Real.log (r : ℝ) + 1 by linarith [hlogr_nn])]
    have h2nL_log_le : 2 * (Module.finrank ℚ L : ℝ) * Real.log (r : ℝ) ≤ C_0 := by
      have h1 : 4 * D_dm * (d_max : ℝ) + D_dm * (Real.log (r : ℝ) + 1) + 1 ≤ C_0 := le_max_left _ _
      have hprod : 2 * (Module.finrank ℚ L : ℝ) * Real.log (r : ℝ) ≤ D_dm * Real.log (r : ℝ) := by
        gcongr
      have hd_nn : 0 ≤ (d_max : ℝ) := Nat.cast_nonneg _
      nlinarith [hD_nn, hd_nn]
    have hterm2 :
        C_0 ≤ C_0 * (|(NumberField.discr K : ℝ)| ^ ((m_r : ℝ) + ε) *
          (curveRadicalNorm f b) ^ (((m_r - 1 : ℕ) : ℝ) + ε) *
          Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))) :=
      le_mul_of_one_le_right hC0_pos.le hmain_factor_ge1
    have hmul_Hf :
        2 * (Module.finrank ℚ L : ℝ) * (2 * (Module.finrank ℚ K : ℝ)) * H_f ≤ C_0 * H_f :=
      mul_le_mul_of_nonneg_right h4D_le hHf_nn
    have hroot_nn : 0 ≤ absoluteLogHeight (algebraMap K L x) := by
      unfold absoluteLogHeight
      refine div_nonneg ?_ (finrank_rat_cast_pos L).le
      rw [NumberField.logHeight₁_eq]
      exact add_nonneg
        (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
        (finsum_nonneg fun _ => Real.posLog_nonneg)
    have hmul_root :
        2 * (Module.finrank ℚ L : ℝ) * absoluteLogHeight (algebraMap K L x) ≤
          2 * (Module.finrank ℚ L : ℝ) * Real.log (r : ℝ) +
            2 * (Module.finrank ℚ L : ℝ) * (2 * (Module.finrank ℚ K : ℝ)) * H_f := by
      have h := mul_le_mul_of_nonneg_left hroot_ub (by positivity : 0 ≤ 2 * (Module.finrank ℚ L : ℝ))
      linarith
    dsimp only [H_f] at hmul_Hf hmul_root
    linarith [hx_bc, hmul_root, hmul_Hf, h2nL_log_le, hterm2]
  push Not at hx_root
  rcases hx_root with ⟨hx₁_L, hx₂_L, hx₃_L⟩
  -- Non-degenerate case: adjoin `ρ₁ = √((x - α₁)/(x - α₃))` and `ρ₂ = √((x - α₂)/(x - α₃))`
  let γ₁ : L := (algebraMap K L x - α₁_L) / (algebraMap K L x - α₃_L)
  let γ₂ : L := (algebraMap K L x - α₂_L) / (algebraMap K L x - α₃_L)
  have hγ₁_ne : γ₁ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx₁_L) (sub_ne_zero.mpr hx₃_L)
  have hγ₂_ne : γ₂ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx₂_L) (sub_ne_zero.mpr hx₃_L)
  obtain ⟨M₁, _, _, _, _, _, ρ₁_M₁, hρ₁_sq1, hdeg_M₁, hunram_M₁⟩ :=
    exists_kummer_step_extension K L (by decide : 2 ≤ 2) hγ₁_ne
      Finset.subset_union_right hunramL fun w₀ hw₀ =>
        ordPlace_root_sub_ratio_dvd_of_eval_eq_mul_pow (G := G) hsep hr2 hb (by decide) hsp
          hα₁_evL hα₃_evL heq hx₁_L hx₃_L w₀
          (fun hbad => hw₀ (Finset.mem_union_left _ hbad))
  let γ₂_M₁ : M₁ := algebraMap L M₁ γ₂
  have hγ₂_M₁_ne : γ₂_M₁ ≠ 0 := (_root_.map_ne_zero (algebraMap L M₁)).mpr hγ₂_ne
  obtain ⟨M₂, _, _, _, _, _, ρ₂, hρ₂_sq, hdeg_M₂, hunram_M₂⟩ :=
    exists_kummer_step_extension K M₁ (by decide : 2 ≤ 2) hγ₂_M₁_ne
      Finset.subset_union_right hunram_M₁ fun w₁ hw₁ => by
        apply ordPlace_algebraMap_dvd_of_dvd (by decide) hγ₂_ne w₁
        apply ordPlace_root_sub_ratio_dvd_of_eval_eq_mul_pow (G := G) hsep hr2 hb (by decide) hsp
          hα₂_evL hα₃_evL heq hx₂_L hx₃_L (restrictFinitePlace L w₁)
        rw [restrictFinitePlace_tower K L M₁ w₁]
        exact fun hbad => hw₁ (Finset.mem_union_left _ hbad)
  -- Degree `[M₂ : K] ≤ m_r = 4 * r * (r - 1) * (r - 2)`
  have hdeg_KM₂ : Module.finrank K M₂ ≤ m_r := by
    have hm1 : Module.finrank K M₁ = Module.finrank K L * Module.finrank L M₁ :=
      (Module.finrank_mul_finrank K L M₁).symm
    have hm2 : Module.finrank K M₂ = Module.finrank K M₁ * Module.finrank M₁ M₂ :=
      (Module.finrank_mul_finrank K M₁ M₂).symm
    rw [hm2, hm1]
    calc
      Module.finrank K L * Module.finrank L M₁ * Module.finrank M₁ M₂
        ≤ (r * (r - 1) * (r - 2)) * 2 * 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hdeg_KL hdeg_M₁) hdeg_M₂
      _ = m_r := by dsimp only [m_r]; ring
  -- Transfer `α₁, α₂, α₃, ρ₁` into `M₂`
  let _ : Algebra L M₂ := ((algebraMap M₁ M₂).comp (algebraMap L M₁)).toAlgebra
  have _ : IsScalarTower L M₁ M₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower K L M₂ := IsScalarTower.of_algebraMap_eq fun z => by
    change algebraMap K M₂ z = algebraMap M₁ M₂ (algebraMap L M₁ (algebraMap K L z))
    rw [← IsScalarTower.algebraMap_apply K L M₁, ← IsScalarTower.algebraMap_apply K M₁ M₂]
  let α₁ : M₂ := algebraMap L M₂ α₁_L
  let α₂ : M₂ := algebraMap L M₂ α₂_L
  let α₃ : M₂ := algebraMap L M₂ α₃_L
  let ρ₁ : M₂ := algebraMap M₁ M₂ ρ₁_M₁
  let x_M : M₂ := algebraMap K M₂ x
  have h₁₂ : α₁ ≠ α₂ := fun h => h₁₂_L ((algebraMap L M₂).injective h)
  have h₁₃ : α₁ ≠ α₃ := fun h => h₁₃_L ((algebraMap L M₂).injective h)
  have h₂₃ : α₂ ≠ α₃ := fun h => h₂₃_L ((algebraMap L M₂).injective h)
  have hx₁ : x_M ≠ α₁ := by
    intro h
    apply hx₁_L
    apply (algebraMap L M₂).injective
    rwa [← IsScalarTower.algebraMap_apply K L M₂]
  have hx₂ : x_M ≠ α₂ := by
    intro h
    apply hx₂_L
    apply (algebraMap L M₂).injective
    rwa [← IsScalarTower.algebraMap_apply K L M₂]
  have hx₃ : x_M ≠ α₃ := by
    intro h
    apply hx₃_L
    apply (algebraMap L M₂).injective
    rwa [← IsScalarTower.algebraMap_apply K L M₂]
  have hα_evM :
      ∀ α_0 : L, Polynomial.eval α_0 (f.map (algebraMap K L)) = 0 →
        Polynomial.eval (algebraMap L M₂ α_0) (f.map (algebraMap K M₂)) = 0 := by
    intro α_0 h0
    have hmap : f.map (algebraMap K M₂) = (f.map (algebraMap K L)).map (algebraMap L M₂) := by
      rw [Polynomial.map_map]; congr 1; ext z; exact IsScalarTower.algebraMap_apply K L M₂ z
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]
  have hα₁_M : Polynomial.eval α₁ (f.map (algebraMap K M₂)) = 0 := hα_evM α₁_L hα₁_evL
  have hα₂_M : Polynomial.eval α₂ (f.map (algebraMap K M₂)) = 0 := hα_evM α₂_L hα₂_evL
  have hα₃_M : Polynomial.eval α₃ (f.map (algebraMap K M₂)) = 0 := hα_evM α₃_L hα₃_evL
  have hρ₁_M : ρ₁ ^ 2 = (x_M - α₁) / (x_M - α₃) := by
    dsimp only [ρ₁, x_M, α₁, α₃]
    rw [← map_pow, hρ₁_sq1, ← IsScalarTower.algebraMap_apply L M₁ M₂]
    dsimp only [γ₁]
    rw [map_div₀, map_sub, map_sub, ← IsScalarTower.algebraMap_apply K L M₂]
  have hρ₂_M : ρ₂ ^ 2 = (x_M - α₂) / (x_M - α₃) := by
    rw [hρ₂_sq]
    dsimp only [γ₂_M₁]
    rw [← IsScalarTower.algebraMap_apply L M₁ M₂]
    dsimp only [γ₂, x_M, α₂, α₃]
    rw [map_div₀, map_sub, map_sub, ← IsScalarTower.algebraMap_apply K L M₂]
  -- Non-degeneracy of `z₁ = (ρ₂ - 1)/(ρ₁ - 1)` and `z₂ = (ρ₂ + 1)/(ρ₁ + 1)`
  have hρ₁_m1 : ρ₁ - 1 ≠ 0 := by
    intro h0
    have hsq : ρ₁ ^ 2 = 1 := by rw [sub_eq_zero.mp h0, one_pow]
    rw [hρ₁_M, div_eq_one_iff_eq (sub_ne_zero.mpr hx₃)] at hsq
    exact h₁₃ (by linear_combination -hsq)
  have hρ₁_p1 : ρ₁ + 1 ≠ 0 := by
    intro h0
    have hsq : ρ₁ ^ 2 = 1 := by rw [eq_neg_of_add_eq_zero_left h0]; norm_num
    rw [hρ₁_M, div_eq_one_iff_eq (sub_ne_zero.mpr hx₃)] at hsq
    exact h₁₃ (by linear_combination -hsq)
  have hρ₂_m1 : ρ₂ - 1 ≠ 0 := by
    intro h0
    have hsq : ρ₂ ^ 2 = 1 := by rw [sub_eq_zero.mp h0, one_pow]
    rw [hρ₂_M, div_eq_one_iff_eq (sub_ne_zero.mpr hx₃)] at hsq
    exact h₂₃ (by linear_combination -hsq)
  have hρ₂_p1 : ρ₂ + 1 ≠ 0 := by
    intro h0
    have hsq : ρ₂ ^ 2 = 1 := by rw [eq_neg_of_add_eq_zero_left h0]; norm_num
    rw [hρ₂_M, div_eq_one_iff_eq (sub_ne_zero.mpr hx₃)] at hsq
    exact h₂₃ (by linear_combination -hsq)
  have hρ₁_sub_ρ₂ : ρ₁ - ρ₂ ≠ 0 := by
    intro h0
    have hsq : ρ₁ ^ 2 = ρ₂ ^ 2 := by rw [sub_eq_zero.mp h0]
    rw [hρ₁_M, hρ₂_M, div_left_inj' (sub_ne_zero.mpr hx₃)] at hsq
    exact h₁₂ (by linear_combination -hsq)
  let z₁ : M₂ := (ρ₂ - 1) / (ρ₁ - 1)
  let z₂ : M₂ := (ρ₂ + 1) / (ρ₁ + 1)
  have hz₁_0 : z₁ ≠ 0 := div_ne_zero hρ₂_m1 hρ₁_m1
  have h1z₁_0 : 1 - z₁ ≠ 0 := by
    have heq1 : 1 - z₁ = (ρ₁ - ρ₂) / (ρ₁ - 1) := by dsimp only [z₁]; field_simp [hρ₁_m1]; ring
    rw [heq1]; exact div_ne_zero hρ₁_sub_ρ₂ hρ₁_m1
  have hz₁_1 : z₁ ≠ 1 := fun h => h1z₁_0 (sub_eq_zero.mpr h.symm)
  have hz₂_0 : z₂ ≠ 0 := div_ne_zero hρ₂_p1 hρ₁_p1
  have h1z₂_0 : 1 - z₂ ≠ 0 := by
    have heq2 : 1 - z₂ = (ρ₁ - ρ₂) / (ρ₁ + 1) := by dsimp only [z₂]; field_simp [hρ₁_p1]; ring
    rw [heq2]; exact div_ne_zero hρ₁_sub_ρ₂ hρ₁_p1
  have hz₂_1 : z₂ ≠ 1 := fun h => h1z₂_0 (sub_eq_zero.mpr h.symm)
  obtain ⟨huz₁, hu1z₁, huz₂, hu1z₂⟩ :=
    hyperelliptic_crossRatios_are_sUnits hsep hr1 hb hxS hα₁_M hα₂_M hα₃_M
      h₁₂ h₁₃ h₂₃ hx₁ hx₂ hx₃ hρ₁_M hρ₂_M hz₁_0 h1z₁_0 hz₂_0 h1z₂_0
  -- Apply `abc_height_le_of_unramified_sunit` to `z₁` and `z₂`
  let B_main : ℝ :=
    |(NumberField.discr K : ℝ)| ^ ((m_r : ℝ) + ε) *
      (curveRadicalNorm f b) ^ (((m_r - 1 : ℕ) : ℝ) + ε) *
      Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))
  have hhz₁ : absoluteLogHeight z₁ ≤ C_abc * B_main := by
    have h := habc_engine K M₂ hdeg_K hdeg_KM₂ S (curveBadPlaces f b) hunram_M₂
      z₁ hz₁_0 hz₁_1 huz₁ hu1z₁
    dsimp only [curveRadicalNorm, B_main] at h ⊢
    linarith
  have hhz₂ : absoluteLogHeight z₂ ≤ C_abc * B_main := by
    have h := habc_engine K M₂ hdeg_K hdeg_KM₂ S (curveBadPlaces f b) hunram_M₂
      z₂ hz₂_0 hz₂_1 huz₂ hu1z₂
    dsimp only [curveRadicalNorm, B_main] at h ⊢
    linarith
  -- Recover `ρ₁ = (2 - z₁ - z₂) / (z₂ - z₁)` and `x_M = (ρ₁^2 * α₃ - α₁) / (ρ₁^2 - 1)`
  have hz₂_sub_z₁ : z₂ - z₁ ≠ 0 := by
    have hdiff : z₂ - z₁ = 2 * (ρ₁ - ρ₂) / ((ρ₁ - 1) * (ρ₁ + 1)) := by
      dsimp only [z₁, z₂]
      field_simp [hρ₁_m1, hρ₁_p1]; ring
    rw [hdiff]
    exact div_ne_zero (mul_ne_zero two_ne_zero hρ₁_sub_ρ₂) (mul_ne_zero hρ₁_m1 hρ₁_p1)
  have hρ₁_rec : ρ₁ = (2 - z₁ - z₂) / (z₂ - z₁) := by
    apply mul_right_cancel₀ hz₂_sub_z₁
    rw [div_mul_cancel₀ _ hz₂_sub_z₁]
    dsimp only [z₁, z₂]
    field_simp [hρ₁_m1, hρ₁_p1]; ring
  have hρ₁_sq_ne1 : ρ₁ ^ 2 - 1 ≠ 0 := by
    have hf : ρ₁ ^ 2 - 1 = (ρ₁ - 1) * (ρ₁ + 1) := by ring
    rw [hf]; exact mul_ne_zero hρ₁_m1 hρ₁_p1
  have hxM_rec : x_M = (ρ₁ ^ 2 * α₃ - α₁) / (ρ₁ ^ 2 - 1) := by
    apply mul_right_cancel₀ hρ₁_sq_ne1
    rw [div_mul_cancel₀ _ hρ₁_sq_ne1]
    have hlin : ρ₁ ^ 2 * (x_M - α₃) = x_M - α₁ := by
      rw [hρ₁_M, div_mul_cancel₀ _ (sub_ne_zero.mpr hx₃)]
    linear_combination hlin
  -- Weil height inequalities in `M₂`
  have hh2_le : absoluteLogHeight (2 : M₂) ≤ Real.log 2 := by
    simpa using absoluteLogHeight_natCast_le (K := M₂) 2
  have hhρ₁ :
      absoluteLogHeight ρ₁ ≤
        2 * absoluteLogHeight z₁ + 2 * absoluteLogHeight z₂ + 4 * Real.log 2 := by
    rw [hρ₁_rec]
    have h1 := absoluteLogHeight_div_le (2 - z₁ - z₂) (z₂ - z₁)
    have h2 := absoluteLogHeight_sub_le (2 - z₁) z₂
    have h3 := absoluteLogHeight_sub_le (2 : M₂) z₁
    have h4 := absoluteLogHeight_sub_le z₂ z₁
    linarith
  have hhxM :
      absoluteLogHeight x_M ≤
        4 * absoluteLogHeight ρ₁ + absoluteLogHeight α₁ + absoluteLogHeight α₃ +
          2 * Real.log 2 := by
    rw [hxM_rec]
    have h1 := absoluteLogHeight_div_le (ρ₁ ^ 2 * α₃ - α₁) (ρ₁ ^ 2 - 1)
    have h2 := absoluteLogHeight_sub_le (ρ₁ ^ 2 * α₃) α₁
    have h3 := absoluteLogHeight_mul_le (ρ₁ ^ 2) α₃
    have h4 := absoluteLogHeight_sub_le (ρ₁ ^ 2) (1 : M₂)
    have h5 : absoluteLogHeight (ρ₁ ^ 2) = 2 * absoluteLogHeight ρ₁ := by
      simpa using absoluteLogHeight_pow ρ₁ 2
    have h6 : absoluteLogHeight (1 : M₂) = 0 := absoluteLogHeight_one
    linarith
  have hhα₁ :
      absoluteLogHeight α₁ ≤ Real.log (r : ℝ) + 2 * (d_max : ℝ) * H_f := by
    have h := root_absoluteLogHeight_le_sum_coeff hr1 hα₁_M
    rw [hdeg_f] at h
    have hnK_le : (Module.finrank ℚ K : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdeg_K
    have h2nK : 2 * (Module.finrank ℚ K : ℝ) * H_f ≤ 2 * (d_max : ℝ) * H_f :=
      mul_le_mul_of_nonneg_right (by linarith) hHf_nn
    dsimp only [H_f] at h2nK ⊢
    linarith
  have hhα₃ :
      absoluteLogHeight α₃ ≤ Real.log (r : ℝ) + 2 * (d_max : ℝ) * H_f := by
    have h := root_absoluteLogHeight_le_sum_coeff hr1 hα₃_M
    rw [hdeg_f] at h
    have hnK_le : (Module.finrank ℚ K : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdeg_K
    have h2nK : 2 * (Module.finrank ℚ K : ℝ) * H_f ≤ 2 * (d_max : ℝ) * H_f :=
      mul_le_mul_of_nonneg_right (by linarith) hHf_nn
    dsimp only [H_f] at h2nK ⊢
    linarith
  have hx_bc_raw := absoluteLogHeight_le_baseChange (L := M₂) x
  have hdeg_QM₂ : Module.finrank ℚ M₂ ≤ d_max * m_r := by
    have hm : Module.finrank ℚ M₂ = Module.finrank ℚ K * Module.finrank K M₂ :=
      (Module.finrank_mul_finrank ℚ K M₂).symm
    rw [hm]
    exact Nat.mul_le_mul hdeg_K hdeg_KM₂
  have h2nM_le : 2 * (Module.finrank ℚ M₂ : ℝ) ≤ D_dm := by
    have hnM : (Module.finrank ℚ M₂ : ℝ) ≤ (d_max : ℝ) * (m_r : ℝ) := by exact_mod_cast hdeg_QM₂
    dsimp only [D_dm]
    linarith
  have hxM_nn : 0 ≤ absoluteLogHeight x_M := by
    unfold absoluteLogHeight
    refine div_nonneg ?_ (finrank_rat_cast_pos M₂).le
    rw [NumberField.logHeight₁_eq]
    exact add_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
      (finsum_nonneg fun _ => Real.posLog_nonneg)
  have hx_bc : absoluteLogHeight x ≤ D_dm * absoluteLogHeight x_M :=
    hx_bc_raw.trans (mul_le_mul_of_nonneg_right h2nM_le hxM_nn)
  have hC0_ge1 : 4 * D_dm * (d_max : ℝ) ≤ C_0 := by
    have h : 4 * D_dm * (d_max : ℝ) + D_dm * (Real.log (r : ℝ) + 1) + 1 ≤ C_0 := le_max_left _ _
    have hlog1 : 0 ≤ Real.log (r : ℝ) + 1 := by linarith [hlogr_nn]
    nlinarith [hD_nn]
  have hC0_ge2 : 16 * D_dm * C_abc + D_dm * (2 * Real.log (r : ℝ) + 18 * Real.log 2) ≤ C_0 := by
    have h : 16 * D_dm * C_abc + D_dm * (2 * Real.log (r : ℝ) + 18 * Real.log 2) + 1 ≤ C_0 :=
      le_max_right _ _
    linarith
  have hHf_bound : (4 * D_dm * (d_max : ℝ)) * H_f ≤ C_0 * H_f :=
    mul_le_mul_of_nonneg_right hC0_ge1 hHf_nn
  have hB_ge1 : 1 ≤ B_main := hmain_factor_ge1
  have hconst_B :
      D_dm * (2 * Real.log (r : ℝ) + 18 * Real.log 2) ≤
        D_dm * (2 * Real.log (r : ℝ) + 18 * Real.log 2) * B_main :=
    le_mul_of_one_le_right (mul_nonneg hD_nn (by positivity)) hB_ge1
  have hB_bound :
      (16 * D_dm * C_abc + D_dm * (2 * Real.log (r : ℝ) + 18 * Real.log 2)) * B_main ≤
        C_0 * B_main :=
    mul_le_mul_of_nonneg_right hC0_ge2 (zero_le_one.trans hB_ge1)
  have hxM_mul :
      D_dm * absoluteLogHeight x_M ≤
        16 * D_dm * C_abc * B_main + D_dm * (2 * Real.log (r : ℝ) + 18 * Real.log 2) +
          (4 * D_dm * (d_max : ℝ)) * H_f := by
    have hsum :
        absoluteLogHeight x_M ≤
          16 * C_abc * B_main + (2 * Real.log (r : ℝ) + 18 * Real.log 2) +
            4 * (d_max : ℝ) * H_f := by
      dsimp only [H_f, B_main] at hhα₁ hhα₃ hhz₁ hhz₂ ⊢
      linarith [hhxM, hhρ₁, hhα₁, hhα₃, hhz₁, hhz₂]
    have hmul := mul_le_mul_of_nonneg_left hsum hD_nn
    linarith
  dsimp only [H_f, B_main] at hHf_bound hconst_B hB_bound hxM_mul
  linarith [hx_bc, hxM_mul, hHf_bound, hconst_B, hB_bound]

/-- **Non-Vacuity Witness for `hyperelliptic_equation_curve_field_uniform_subexponential`**:
Instantiates `K = ℚ` (`d_max = 1`), `f(X) = X^3 - X` (`r = 3`, separable), `b = 6 ≠ 0`, `S = ∅`,
and the integral point `(x, y) = (2, 1)` on `X^3 - X = 6 y^2`, verifying that all hypotheses hold
simultaneously and produce an explicit finite upper bound on `absoluteLogHeight (2 : ℚ)`. -/
theorem hyperelliptic_equation_curve_field_uniform_witness :
    ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
      let f : ℚ[X] := X ^ 3 - X
      f.Separable ∧
      f.natDegree = 3 ∧
      IsSIntegral (∅ : Finset (FinitePlace ℚ)) (2 : ℚ) ∧
      f.eval (2 : ℚ) = (6 : ℚ) * (1 : ℚ) ^ 2 ∧
      absoluteLogHeight (2 : ℚ) ≤
        C_0 * (∑ j ∈ Finset.range 4, absoluteLogHeight (f.coeff j)) +
          C_0 * |(NumberField.discr ℚ : ℝ)| ^ ((24 : ℝ) + (1 / 10 : ℝ)) *
            (curveRadicalNorm f (6 : ℚ)) ^ ((23 : ℝ) + (1 / 10 : ℝ)) *
            Real.exp (C_1 * subexpPsi (max (siegelLogConductor (∅ : Finset (FinitePlace ℚ))) 16)) := by
  obtain ⟨C_0, C_1, hC0, hC1, hthm⟩ :=
    hyperelliptic_equation_curve_field_uniform_subexponential.{0} 1 3 le_rfl
      (ε := (1 / 10 : ℝ)) (by norm_num)
  let f : ℚ[X] := X ^ 3 - X
  have hf_deg : f.natDegree = 3 := by
    dsimp only [f]
    compute_degree!
  have hf_sep : f.Separable := by
    refine ⟨Polynomial.C (1 / 2 : ℚ) * (-9 * X),
      Polynomial.C (1 / 2 : ℚ) * (3 * X ^ 2 - 2), ?_⟩
    dsimp only [f]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have hinner : (-9 * X) * (X ^ 3 - X) +
        (3 * X ^ 2 - 2) * (((3 : ℕ) : ℚ[X]) * X ^ (3 - 1) - 1) = (2 : ℚ[X]) := by
      rw [show (3 - 1 : ℕ) = 2 from rfl, Nat.cast_ofNat]
      ring
    calc
      Polynomial.C (1 / 2 : ℚ) * (-9 * X) * (X ^ 3 - X) +
          Polynomial.C (1 / 2 : ℚ) * (3 * X ^ 2 - 2) * (((3 : ℕ) : ℚ[X]) * X ^ (3 - 1) - 1)
        = Polynomial.C (1 / 2 : ℚ) *
            ((-9 * X) * (X ^ 3 - X) + (3 * X ^ 2 - 2) * (((3 : ℕ) : ℚ[X]) * X ^ (3 - 1) - 1)) := by
          ring
      _ = Polynomial.C (1 / 2 : ℚ) * Polynomial.C (2 : ℚ) := by rw [hinner]; rfl
      _ = 1 := by rw [← Polynomial.C_mul]; norm_num
  have hxS : IsSIntegral (∅ : Finset (FinitePlace ℚ)) (2 : ℚ) := by
    intro v _
    have h : (2 : ℚ) = 1 + 1 := by norm_num
    rw [h]
    exact (FinitePlace.add_le v 1 1).trans (by simp)
  have heval : f.eval (2 : ℚ) = (6 : ℚ) * (1 : ℚ) ^ 2 := by
    dsimp only [f]; norm_num
  have hdeg_Q : Module.finrank ℚ ℚ ≤ 1 := by simp
  have hbound := hthm ℚ hdeg_Q f hf_sep hf_deg (6 : ℚ) (by norm_num) ∅ (2 : ℚ) (1 : ℚ) hxS heval
  have hm1 : ((4 * 3 * (3 - 1) * (3 - 2) : ℕ) : ℝ) = 24 := by norm_num
  have hm2 : ((4 * 3 * (3 - 1) * (3 - 2) - 1 : ℕ) : ℝ) = 23 := by norm_num
  rw [show 3 + 1 = 4 from rfl, hm1, hm2] at hbound
  exact ⟨C_0, C_1, hC0, hC1, hf_sep, hf_deg, hxS, heval, hbound⟩

end TruthMines.SuperellipticAndMordellBounds
