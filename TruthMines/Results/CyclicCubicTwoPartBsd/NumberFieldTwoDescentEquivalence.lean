module

public import TruthMines.Results.CyclicCubicTwoPartBsd.NumberFieldTwoSelmerAndSha

/-!
# Bidirectional `2`-Descent / Class-Number Parity Equivalence Over `CyclicCubicField p`

Completes the reverse direction (`2 ∣ classNumber K_p ⟹ ¬ (rk = 0 ∧ Ш[2^∞] = 0)`) and the exact
bidirectional arithmetic equivalences for `x024Curve.baseChange (CyclicCubicField p)` and
`(x024Twist q).baseChange (CyclicCubicField p)` (`2, 3` inert, `q % 24 = 5` inert):

1. **Section 1 (`FiniteFieldClassicalKummerSurjectivity`)**:
   - Proves that `cubicClassicalKummer` is an `AddMonoidHom` over any field `F` with `(2 : F) ≠ 0`,
     with exact kernel `(nsmulAddMonoidHom 2).range`, and is surjective onto
     `FieldSquareClass F × FieldSquareClass F` whenever `F` is finite.
2. **Section 2 (`GoodOddHenselLifting`)**:
   - Proves the bidirectional Hensel square-root criterion between `𝓞 K ⧸ v.asIdeal` and
     `v.adicCompletion K` whenever `(2 : 𝓞 K) ∉ v.asIdeal`, lifts local `K_v`-points with
     `K`-rational `x`-coordinate to `G_{K_v}`-invariant points of `numberFieldEllipticTopRep`,
     and constructs local points at good odd primes matching any even-valuation diagonal square class.
3. **Section 3 (`EvenClassNumberTwoSelmerAndEquivalence`)**:
   - Realizes the even-valuation principal-prime-locally-square global non-square witness
     `a ∈ K_pˣ \ (K_pˣ)²` of
     `exists_even_val_principal_prime_local_square_nonSquare_of_even_classNumber`
     (`2 ∣ classNumber K_p`) as a nontrivial `2`-Selmer class `s_a ∈ cubicNumberFieldTwoSelmer`,
     rules out all torsion images, and proves `x024Curve_twoDescent_iff_odd_classNumber` and
     `x024Twist_twoDescent_iff_odd_classNumber`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing WithZero
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.CyclicCubicTwoPartBsd

/-! ## Section 1: Characteristic-Free `2`-Kummer Homomorphism and Finite-Field Surjectivity -/

section FiniteFieldClassicalKummerSurjectivity

/-- Single-root classical Kummer component on `(cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F`
associated to a root `e` with complementary roots `e', e''`. -/
def singleRootKummer {F : Type*} [Field F] [DecidableEq F] {e₁ e₂ e₃ : F}
    (e e' e'' : F) (he' : e ≠ e') (he'' : e ≠ e'')
    (P : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point) :
    FieldSquareClass F :=
  match P with
  | 0 => 0
  | Point.some x _ _ =>
    if hx : x = e then
      fieldSquareClassOf F (mul_ne_zero (sub_ne_zero.mpr he') (sub_ne_zero.mpr he''))
    else
      fieldSquareClassOf F (sub_ne_zero.mpr hx)

theorem cubicClassicalKummer_eq_singleRootKummer {F : Type*} [Field F] [DecidableEq F]
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (P : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point) :
    cubicClassicalKummer h₁₂ h₂₃ h₃₁ F P =
      (singleRootKummer e₁ e₂ e₃ h₁₂ h₃₁.symm P,
       singleRootKummer e₂ e₁ e₃ h₁₂.symm h₂₃ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · by_cases hx1 : x = e₁
    · subst hx1
      dsimp only [cubicClassicalKummer, singleRootKummer]
      have hx1_alg : x = algebraMap F F x := rfl
      rw [dite_eq_left_of_eq_true (eq_true hx1_alg),
        dite_eq_left_of_eq_true (eq_true rfl),
        dite_eq_right_of_eq_false (eq_false h₁₂)]
    · by_cases hx2 : x = e₂
      · subst hx2
        dsimp only [cubicClassicalKummer, singleRootKummer]
        have hx1_alg : x ≠ algebraMap F F e₁ := hx1
        have hx2_alg : x = algebraMap F F x := rfl
        rw [dite_eq_right_of_eq_false (eq_false hx1_alg),
          dite_eq_left_of_eq_true (eq_true hx2_alg),
          dite_eq_right_of_eq_false (eq_false hx1),
          dite_eq_left_of_eq_true (eq_true rfl)]
      · dsimp only [cubicClassicalKummer, singleRootKummer]
        have hx1_alg : x ≠ algebraMap F F e₁ := hx1
        have hx2_alg : x ≠ algebraMap F F e₂ := hx2
        rw [dite_eq_right_of_eq_false (eq_false hx1_alg),
          dite_eq_right_of_eq_false (eq_false hx2_alg),
          dite_eq_right_of_eq_false (eq_false hx1),
          dite_eq_right_of_eq_false (eq_false hx2)]

theorem singleRootKummer_neg {F : Type*} [Field F] [DecidableEq F] {e₁ e₂ e₃ : F}
    (e e' e'' : F) (he' : e ≠ e') (he'' : e ≠ e'')
    (P : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point) :
    singleRootKummer e e' e'' he' he'' (-P) = singleRootKummer e e' e'' he' he'' P := by
  rcases P with _ | ⟨x, y, h⟩
  · change singleRootKummer e e' e'' he' he'' (-(0 : _)) = singleRootKummer e e' e'' he' he'' 0
    rw [neg_zero]
  · rw [Point.neg_some]
    rfl

theorem singleRootKummer_add {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (e e' e'' : F) (he' : e ≠ e') (he'' : e ≠ e'')
    (hsum : e₁ + e₂ + e₃ = e + e' + e'')
    (hsym : e₁ * e₂ + e₂ * e₃ + e₃ * e₁ = e * e' + e' * e'' + e'' * e)
    (hcub : ∀ x : F, (x - e₁) * (x - e₂) * (x - e₃) = (x - e) * (x - e') * (x - e''))
    (P Q : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point) :
    singleRootKummer (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) e e' e'' he' he'' (P + Q) =
      singleRootKummer e e' e'' he' he'' P + singleRootKummer e e' e'' he' he'' Q := by
  let W_F := (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F
  have hTe_ns : W_F.Nonsingular e 0 := by
    rw [cubicTwoTorsionCurve_nonsingular_iff_alg h2 h₁₂ h₂₃ h₃₁]
    change (0 : F) ^ 2 = (e - e₁) * (e - e₂) * (e - e₃)
    rw [hcub e]; ring
  let T_e : W_F.Point := Point.some e 0 hTe_ns
  have hpt_eq_Te : ∀ {x y : F} (h : W_F.Nonsingular x y), x = e → Point.some x y h = T_e := by
    intro x y h hxe
    subst hxe
    have heq := (cubicTwoTorsionCurve_nonsingular_iff_alg h2 h₁₂ h₂₃ h₃₁ x y).mp h
    change y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) at heq
    rw [hcub x, sub_self, zero_mul, zero_mul] at heq
    have hy0 : y = 0 := sq_eq_zero_iff.mp heq
    subst hy0; rfl
  have hTe_add : ∀ {x y : F} (h : W_F.Nonsingular x y), x ≠ e →
      singleRootKummer e e' e'' he' he'' (T_e + Point.some x y h) =
        singleRootKummer e e' e'' he' he'' T_e +
          singleRootKummer e e' e'' he' he'' (Point.some x y h) := by
    intro x y h hxe
    dsimp only [T_e]
    rw [Point.add_of_X_ne hxe.symm]
    have hslope : W_F.slope e x 0 y = y / (x - e) := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hxe.symm]
      have hne : e - x ≠ 0 := sub_ne_zero.mpr hxe.symm
      have hne' : x - e ≠ 0 := sub_ne_zero.mpr hxe
      field_simp [hne, hne']; ring
    have heq := (cubicTwoTorsionCurve_nonsingular_iff_alg h2 h₁₂ h₂₃ h₃₁ x y).mp h
    change y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) at heq
    rw [hcub x] at heq
    have haddX_sub : W_F.addX e x (W_F.slope e x 0 y) - e =
        (e - e') * (e - e'') / (x - e) := by
      rw [hslope]
      unfold WeierstrassCurve.Affine.addX
      simp only [W_F, WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
        cubicTwoTorsionCurve, map_zero, map_neg, map_add]
      change (y / (x - e)) ^ 2 + 0 * (y / (x - e)) - -(e₁ + e₂ + e₃) - e - x - e = _
      rw [hsum]
      have hsub_ne : x - e ≠ 0 := sub_ne_zero.mpr hxe
      rw [div_pow, heq]
      field_simp [hsub_ne]; ring
    have hB_ne : (e - e') * (e - e'') ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr he') (sub_ne_zero.mpr he'')
    have hsub_ne : x - e ≠ 0 := sub_ne_zero.mpr hxe
    have hx3_ne : W_F.addX e x (W_F.slope e x 0 y) ≠ e := by
      intro h0
      have : (e - e') * (e - e'') / (x - e) = 0 := by rw [← haddX_sub, h0, sub_self]
      exact div_ne_zero hB_ne hsub_ne this
    dsimp only [singleRootKummer]
    rw [dite_eq_right_of_eq_false (eq_false hx3_ne),
      dite_eq_left_of_eq_true (eq_true rfl),
      dite_eq_right_of_eq_false (eq_false hxe),
      ← fieldSquareClassOf_mul, fieldSquareClassOf_eq_iff]
    refine ⟨(x - e)⁻¹, inv_ne_zero hsub_ne, ?_⟩
    calc W_F.addX e x (W_F.slope e x 0 y) - e
        = (e - e') * (e - e'') / (x - e) := haddX_sub
      _ = (e - e') * (e - e'') * (x - e) * ((x - e)⁻¹) ^ 2 := by field_simp [hsub_ne]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change singleRootKummer e e' e'' he' he'' (0 + Q) =
      singleRootKummer e e' e'' he' he'' 0 + singleRootKummer e e' e'' he' he'' Q
    rw [zero_add]
    change _ = 0 + _
    rw [zero_add]
  · rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · change singleRootKummer e e' e'' he' he'' (Point.some x₁ y₁ h₁ + 0) =
        singleRootKummer e e' e'' he' he'' (Point.some x₁ y₁ h₁) +
          singleRootKummer e e' e'' he' he'' 0
      rw [add_zero]
      change _ = _ + 0
      rw [add_zero]
    · by_cases hPQ0 : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = 0
      · have hQ_neg : Point.some x₂ y₂ h₂ = -Point.some x₁ y₁ h₁ :=
          eq_neg_of_add_eq_zero_right hPQ0
        rw [hPQ0, hQ_neg, singleRootKummer_neg, ← two_nsmul, two_nsmul_fieldSquareClass]
        rfl
      · by_cases hx₁ : x₁ = e
        · have hP_Te := hpt_eq_Te h₁ hx₁
          have hx₂ : x₂ ≠ e := fun hx₂ ↦ by
            rw [hP_Te, hpt_eq_Te h₂ hx₂, ← two_nsmul] at hPQ0
            exact hPQ0 (two_nsmul_cubicTorsion_zero _)
          rw [hP_Te]
          exact hTe_add h₂ hx₂
        · by_cases hx₂ : x₂ = e
          · have hQ_Te := hpt_eq_Te h₂ hx₂
            rw [hQ_Te, add_comm, hTe_add h₁ hx₁, add_comm]
          · by_cases hPQ_Te : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = T_e
            · have hQ_eq : Point.some x₂ y₂ h₂ = T_e + (-Point.some x₁ y₁ h₁) := by
                rw [← hPQ_Te]; abel
              have hneg_ns : W_F.Nonsingular x₁ (-y₁) := by
                rw [cubicTwoTorsionCurve_nonsingular_iff_alg h2 h₁₂ h₂₃ h₃₁, neg_sq]
                exact (cubicTwoTorsionCurve_nonsingular_iff_alg h2 h₁₂ h₂₃ h₃₁ x₁ y₁).mp h₁
              have hneg_eq : -Point.some x₁ y₁ h₁ = Point.some x₁ (-y₁) hneg_ns :=
                cubicTwoTorsionCurve_neg_some_alg h₁ hneg_ns
              have hQ_kum : singleRootKummer e e' e'' he' he'' (Point.some x₂ y₂ h₂) =
                  singleRootKummer e e' e'' he' he'' T_e +
                    singleRootKummer e e' e'' he' he'' (Point.some x₁ y₁ h₁) := by
                rw [hQ_eq, hneg_eq, hTe_add hneg_ns hx₁, ← hneg_eq, singleRootKummer_neg]
              rw [hPQ_Te, hQ_kum, ← add_assoc,
                add_comm (singleRootKummer _ _ _ _ _ (Point.some x₁ y₁ h₁)),
                add_assoc, ← two_nsmul, two_nsmul_fieldSquareClass, add_zero]
            · have heq₁ := (cubicTwoTorsionCurve_nonsingular_iff_alg h2 h₁₂ h₂₃ h₃₁ x₁ y₁).mp h₁
              change y₁ ^ 2 = (x₁ - e₁) * (x₁ - e₂) * (x₁ - e₃) at heq₁
              rw [hcub x₁] at heq₁
              have heq₂ := (cubicTwoTorsionCurve_nonsingular_iff_alg h2 h₁₂ h₂₃ h₃₁ x₂ y₂).mp h₂
              change y₂ ^ 2 = (x₂ - e₁) * (x₂ - e₂) * (x₂ - e₃) at heq₂
              rw [hcub x₂] at heq₂
              by_cases hx12 : x₁ = x₂
              · subst hx12
                have hy_ne_neg : y₁ ≠ W_F.negY x₁ y₂ := fun hy_eq ↦
                  hPQ0 (Point.add_of_Y_eq rfl hy_eq)
                have hy12 : y₁ = y₂ := by
                  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq₁.trans heq₂.symm) with hEq | hNeg
                  · exact hEq
                  · exfalso; apply hy_ne_neg
                    rw [cubicTwoTorsionCurve_negY_alg]; exact hNeg
                subst hy12
                have hy₁_ne : y₁ ≠ 0 := fun hy0 ↦ by
                  apply hy_ne_neg; rw [cubicTwoTorsionCurve_negY_alg, hy0, neg_zero]
                rw [Point.add_self_of_Y_ne hy_ne_neg]
                set L := W_F.slope x₁ x₁ y₁ y₁
                have hx₃_ne : W_F.addX x₁ x₁ L ≠ e := fun hx₃ ↦ by
                  apply hPQ_Te
                  rw [Point.add_self_of_Y_ne hy_ne_neg]
                  exact hpt_eq_Te _ hx₃
                have hL_eq : L = (3 * x₁ ^ 2 - 2 * (e + e' + e'') * x₁ +
                    (e * e' + e' * e'' + e'' * e)) / (2 * y₁) := by
                  dsimp [L]
                  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg,
                    cubicTwoTorsionCurve_negY_alg]
                  simp only [W_F, WeierstrassCurve.Affine.baseChange_a₁,
                    WeierstrassCurve.Affine.baseChange_a₂, WeierstrassCurve.Affine.baseChange_a₄,
                    cubicTwoTorsionCurve, map_zero, map_neg, map_add, map_mul]
                  change (3 * x₁ ^ 2 + 2 * -(e₁ + e₂ + e₃) * x₁ +
                    (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) - 0 * y₁) / (y₁ - -y₁) = _
                  congr 1
                  · linear_combination -2 * x₁ * hsum + hsym
                  · ring
                have hprod_sq : (x₁ - e) * (x₁ - e) * (W_F.addX x₁ x₁ L - e) =
                    (L * (x₁ - e) - y₁) ^ 2 := by
                  unfold WeierstrassCurve.Affine.addX
                  simp only [W_F, WeierstrassCurve.Affine.baseChange_a₁,
                    WeierstrassCurve.Affine.baseChange_a₂, cubicTwoTorsionCurve,
                    map_zero, map_neg, map_add]
                  change (x₁ - e) * (x₁ - e) * (L ^ 2 + 0 * L - -(e₁ + e₂ + e₃) - x₁ - x₁ - e) = _
                  rw [zero_mul, hsum, hL_eq]
                  have h2y_ne : 2 * y₁ ≠ 0 := mul_ne_zero h2 hy₁_ne
                  apply mul_left_cancel₀ (pow_ne_zero 2 h2y_ne)
                  have hclear1 : (2 * y₁) ^ 2 * ((x₁ - e) * (x₁ - e) *
                      (((3 * x₁ ^ 2 - 2 * (e + e' + e'') * x₁ + (e * e' + e' * e'' + e'' * e)) /
                        (2 * y₁)) ^ 2 + (0 : F) - -(e + e' + e'') - x₁ - x₁ - e)) =
                      (x₁ - e) ^ 2 * ((3 * x₁ ^ 2 - 2 * (e + e' + e'') * x₁ +
                        (e * e' + e' * e'' + e'' * e)) ^ 2 +
                        (e' + e'' - 2 * x₁) * (4 * y₁ ^ 2)) := by
                    field_simp [h2y_ne]; ring
                  have hclear2 : (2 * y₁) ^ 2 *
                      (((3 * x₁ ^ 2 - 2 * (e + e' + e'') * x₁ + (e * e' + e' * e'' + e'' * e)) /
                        (2 * y₁)) * (x₁ - e) - y₁) ^ 2 =
                      ((3 * x₁ ^ 2 - 2 * (e + e' + e'') * x₁ + (e * e' + e' * e'' + e'' * e)) *
                        (x₁ - e) - 2 * y₁ ^ 2) ^ 2 := by
                    field_simp [h2y_ne]
                  rw [hclear1, hclear2, heq₁]; ring
                dsimp only [singleRootKummer]
                have hx₃_ne' : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).addX
                    x₁ x₁ L ≠ e := hx₃_ne
                rw [dite_eq_right_of_eq_false (eq_false hx₃_ne'),
                  dite_eq_right_of_eq_false (eq_false hx₁),
                  ← fieldSquareClassOf_mul, fieldSquareClassOf_eq_iff]
                have h1_ne : x₁ - e ≠ 0 := sub_ne_zero.mpr hx₁
                have h3_ne : W_F.addX x₁ x₁ L - e ≠ 0 := sub_ne_zero.mpr hx₃_ne
                have hr_ne : L * (x₁ - e) - y₁ ≠ 0 := fun h0 ↦ by
                  rw [h0, zero_pow two_ne_zero] at hprod_sq
                  exact mul_ne_zero (mul_ne_zero h1_ne h1_ne) h3_ne hprod_sq
                refine ⟨(L * (x₁ - e) - y₁) / ((x₁ - e) * (x₁ - e)),
                  div_ne_zero hr_ne (mul_ne_zero h1_ne h1_ne), ?_⟩
                apply mul_left_cancel₀ (mul_ne_zero h1_ne h1_ne)
                change (x₁ - e) * (x₁ - e) * (W_F.addX x₁ x₁ L - e) = _
                rw [hprod_sq]; field_simp [h1_ne]
              · rw [Point.add_of_X_ne hx12]
                set L := W_F.slope x₁ x₂ y₁ y₂
                have hx₃_ne : W_F.addX x₁ x₂ L ≠ e := fun hx₃ ↦ by
                  apply hPQ_Te
                  rw [Point.add_of_X_ne hx12]
                  exact hpt_eq_Te _ hx₃
                have hL_eq : L = (y₁ - y₂) / (x₁ - x₂) :=
                  WeierstrassCurve.Affine.slope_of_X_ne hx12
                have hprod_sq : (x₁ - e) * (x₂ - e) * (W_F.addX x₁ x₂ L - e) =
                    (L * (x₁ - e) - y₁) ^ 2 := by
                  unfold WeierstrassCurve.Affine.addX
                  simp only [W_F, WeierstrassCurve.Affine.baseChange_a₁,
                    WeierstrassCurve.Affine.baseChange_a₂, cubicTwoTorsionCurve,
                    map_zero, map_neg, map_add]
                  change (x₁ - e) * (x₂ - e) * (L ^ 2 + 0 * L - -(e₁ + e₂ + e₃) - x₁ - x₂ - e) = _
                  rw [zero_mul, hsum, hL_eq]
                  have h12_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
                  apply mul_left_cancel₀ (pow_ne_zero 2 h12_ne)
                  have hclear1 : (x₁ - x₂) ^ 2 * ((x₁ - e) * (x₂ - e) *
                      (((y₁ - y₂) / (x₁ - x₂)) ^ 2 + (0 : F) - -(e + e' + e'') - x₁ - x₂ - e)) =
                      (x₁ - e) * (x₂ - e) * ((y₁ ^ 2 - 2 * y₁ * y₂ + y₂ ^ 2) +
                        (e' + e'' - x₁ - x₂) * (x₁ - x₂) ^ 2) := by
                    field_simp [h12_ne]; try ring
                  have hclear2 : (x₁ - x₂) ^ 2 *
                      (((y₁ - y₂) / (x₁ - x₂)) * (x₁ - e) - y₁) ^ 2 =
                      y₁ ^ 2 * (x₂ - e) ^ 2 - 2 * y₁ * y₂ * (x₁ - e) * (x₂ - e) +
                        y₂ ^ 2 * (x₁ - e) ^ 2 := by
                    field_simp [h12_ne]; try ring
                  rw [hclear1, hclear2, heq₁, heq₂]
                  ring
                dsimp only [singleRootKummer]
                have hx₃_ne' : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).addX
                    x₁ x₂ L ≠ e := hx₃_ne
                rw [dite_eq_right_of_eq_false (eq_false hx₃_ne'),
                  dite_eq_right_of_eq_false (eq_false hx₁),
                  dite_eq_right_of_eq_false (eq_false hx₂),
                  ← fieldSquareClassOf_mul, fieldSquareClassOf_eq_iff]
                have h1_ne : x₁ - e ≠ 0 := sub_ne_zero.mpr hx₁
                have h2_ne : x₂ - e ≠ 0 := sub_ne_zero.mpr hx₂
                have h3_ne : W_F.addX x₁ x₂ L - e ≠ 0 := sub_ne_zero.mpr hx₃_ne
                have hr_ne : L * (x₁ - e) - y₁ ≠ 0 := fun h0 ↦ by
                  rw [h0, zero_pow two_ne_zero] at hprod_sq
                  exact mul_ne_zero (mul_ne_zero h1_ne h2_ne) h3_ne hprod_sq
                refine ⟨(L * (x₁ - e) - y₁) / ((x₁ - e) * (x₂ - e)),
                  div_ne_zero hr_ne (mul_ne_zero h1_ne h2_ne), ?_⟩
                apply mul_left_cancel₀ (mul_ne_zero h1_ne h2_ne)
                change (x₁ - e) * (x₂ - e) * (W_F.addX x₁ x₂ L - e) = _
                rw [hprod_sq]; field_simp [h1_ne, h2_ne]

/-- Characteristic-free `AddMonoidHom` packaging of `cubicClassicalKummer` over any field `F`
with `(2 : F) ≠ 0`. -/
def cubicClassicalKummerAddHom {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point →+
      (FieldSquareClass F × FieldSquareClass F) where
  toFun := cubicClassicalKummer h₁₂ h₂₃ h₃₁ F
  map_zero' := rfl
  map_add' P Q := by
    rw [cubicClassicalKummer_eq_singleRootKummer h₁₂ h₂₃ h₃₁ (P + Q),
      cubicClassicalKummer_eq_singleRootKummer h₁₂ h₂₃ h₃₁ P,
      cubicClassicalKummer_eq_singleRootKummer h₁₂ h₂₃ h₃₁ Q,
      singleRootKummer_add h2 h₁₂ h₂₃ h₃₁ e₁ e₂ e₃ h₁₂ h₃₁.symm rfl rfl (fun _ ↦ rfl),
      singleRootKummer_add h2 h₁₂ h₂₃ h₃₁ e₂ e₁ e₃ h₁₂.symm h₂₃ (by ring) (by ring)
        (fun _ ↦ by ring)]
    rfl

theorem ker_cubicClassicalKummerAddHom {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (cubicClassicalKummerAddHom h2 h₁₂ h₂₃ h₃₁).ker =
      (nsmulAddMonoidHom
        (α := ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point) 2).range := by
  ext P
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hP0
    rcases P with _ | ⟨x, y, hxy⟩
    · exact ⟨0, nsmul_zero 2⟩
    · change cubicClassicalKummer h₁₂ h₂₃ h₃₁ F (Point.some x y hxy) = (0, 0) at hP0
      have heq := (cubicTwoTorsionCurve_nonsingular_iff_alg h2 h₁₂ h₂₃ h₃₁ x y).mp hxy
      change y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) at heq
      dsimp only [cubicClassicalKummer] at hP0
      split_ifs at hP0 with hx1 hx2
      · have hxe1 : x = e₁ := hx1
        have hy0 : y = 0 := by
          rw [hxe1, sub_self, zero_mul, zero_mul] at heq
          exact sq_eq_zero_iff.mp heq
        obtain ⟨hprod0, h12_0⟩ := Prod.mk.inj hP0
        obtain ⟨r₁₂, hr₁₂⟩ := (fieldSquareClassOf_eq_zero_iff _).mp h12_0
        obtain ⟨r_p, hr_p⟩ := (fieldSquareClassOf_eq_zero_iff _).mp hprod0
        change r₁₂ ^ 2 = e₁ - e₂ at hr₁₂
        change r_p ^ 2 = (e₁ - e₂) * (e₁ - e₃) at hr_p
        have hs₁ : (0 : F) ^ 2 = x - algebraMap F F e₁ := by
          change (0 : F) ^ 2 = x - e₁; rw [hxe1, sub_self, zero_pow two_ne_zero]
        have hs₂ : r₁₂ ^ 2 = x - algebraMap F F e₂ := by
          change r₁₂ ^ 2 = x - e₂; rwa [hxe1]
        have hs₃ : (r_p / r₁₂) ^ 2 = x - algebraMap F F e₃ := by
          change (r_p / r₁₂) ^ 2 = x - e₃
          rw [hxe1, div_pow, hr_p, hr₁₂]
          exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr h₁₂)
        have hy_prod : (0 : F) * r₁₂ * (r_p / r₁₂) = y := by rw [hy0]; ring
        exact ⟨cubicHalvingPt h2 h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃,
          two_nsmul_cubicHalvingPt h2 h₁₂ h₂₃ h₃₁ hxy hs₁ hs₂ hs₃ hy_prod⟩
      · have hxe2 : x = e₂ := hx2
        have hy0 : y = 0 := by
          rw [hxe2, sub_self, mul_zero, zero_mul] at heq
          exact sq_eq_zero_iff.mp heq
        obtain ⟨h21_0, hprod0⟩ := Prod.mk.inj hP0
        obtain ⟨r₂₁, hr₂₁⟩ := (fieldSquareClassOf_eq_zero_iff _).mp h21_0
        obtain ⟨r_p, hr_p⟩ := (fieldSquareClassOf_eq_zero_iff _).mp hprod0
        change r₂₁ ^ 2 = e₂ - e₁ at hr₂₁
        change r_p ^ 2 = (e₂ - e₁) * (e₂ - e₃) at hr_p
        have hs₁ : r₂₁ ^ 2 = x - algebraMap F F e₁ := by
          change r₂₁ ^ 2 = x - e₁; rwa [hxe2]
        have hs₂ : (0 : F) ^ 2 = x - algebraMap F F e₂ := by
          change (0 : F) ^ 2 = x - e₂; rw [hxe2, sub_self, zero_pow two_ne_zero]
        have hs₃ : (r_p / r₂₁) ^ 2 = x - algebraMap F F e₃ := by
          change (r_p / r₂₁) ^ 2 = x - e₃
          rw [hxe2, div_pow, hr_p, hr₂₁]
          exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr h₁₂.symm)
        have hy_prod : r₂₁ * (0 : F) * (r_p / r₂₁) = y := by rw [hy0]; ring
        exact ⟨cubicHalvingPt h2 h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃,
          two_nsmul_cubicHalvingPt h2 h₁₂ h₂₃ h₃₁ hxy hs₁ hs₂ hs₃ hy_prod⟩
      · obtain ⟨h1_0, h2_0⟩ := Prod.mk.inj hP0
        obtain ⟨s₁, hs₁_raw⟩ := (fieldSquareClassOf_eq_zero_iff _).mp h1_0
        obtain ⟨s₂, hs₂_raw⟩ := (fieldSquareClassOf_eq_zero_iff _).mp h2_0
        change s₁ ^ 2 = x - e₁ at hs₁_raw
        change s₂ ^ 2 = x - e₂ at hs₂_raw
        have hx1' : x ≠ e₁ := hx1
        have hx2' : x ≠ e₂ := hx2
        have hs₁_ne : s₁ ≠ 0 := fun h0 ↦
          hx1' (sub_eq_zero.mp (by rw [← hs₁_raw, h0, zero_pow two_ne_zero]))
        have hs₂_ne : s₂ ≠ 0 := fun h0 ↦
          hx2' (sub_eq_zero.mp (by rw [← hs₂_raw, h0, zero_pow two_ne_zero]))
        let s₃ : F := y / (s₁ * s₂)
        have hs₁ : s₁ ^ 2 = x - algebraMap F F e₁ := hs₁_raw
        have hs₂ : s₂ ^ 2 = x - algebraMap F F e₂ := hs₂_raw
        have hs₃ : s₃ ^ 2 = x - algebraMap F F e₃ := by
          dsimp [s₃]
          rw [div_pow, mul_pow, heq, hs₁_raw, hs₂_raw]
          have hd1 : x - e₁ ≠ 0 := sub_ne_zero.mpr hx1'
          have hd2 : x - e₂ ≠ 0 := sub_ne_zero.mpr hx2'
          change ((x - e₁) * (x - e₂) * (x - e₃)) / ((x - e₁) * (x - e₂)) = x - e₃
          field_simp [hd1, hd2]
        have hy_prod : s₁ * s₂ * s₃ = y := by
          dsimp [s₃]; field_simp [hs₁_ne, hs₂_ne]
        exact ⟨cubicHalvingPt h2 h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃,
          two_nsmul_cubicHalvingPt h2 h₁₂ h₂₃ h₃₁ hxy hs₁ hs₂ hs₃ hy_prod⟩
  · rintro ⟨Q, rfl⟩
    change cubicClassicalKummerAddHom h2 h₁₂ h₂₃ h₃₁ ((2 : ℕ) • Q) = 0
    rw [map_nsmul, Prod.smul_mk, two_nsmul_fieldSquareClass, two_nsmul_fieldSquareClass]
    rfl

set_option linter.style.haveILetI false in
/-- Over any finite field `F` with `(2 : F) ≠ 0`, `FieldSquareClass F` has cardinality `2`
(consisting of `0` and a unique non-square class). -/
theorem exists_nonsquare_and_card_fieldSquareClass_of_finite
    {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0) :
    ∃ η : Fˣ,
      fieldSquareClassOf F η.ne_zero ≠ 0 ∧
      ∀ c : FieldSquareClass F, c = 0 ∨ c = fieldSquareClassOf F η.ne_zero := by
  letI : Fintype F := Fintype.ofFinite F
  let S_sq : Finset Fˣ := Finset.univ.image (fun u : Fˣ ↦ u ^ 2)
  have h1_ne_m1 : (1 : Fˣ) ≠ (-1 : Fˣ) := by
    intro hEq
    have hF : (1 : F) = -1 := congrArg Units.val hEq
    exact h2 (by linear_combination hF)
  have hcard_units : Fintype.card Fˣ = 2 * S_sq.card := by
    have hbi : (Finset.univ : Finset Fˣ) =
        S_sq.biUnion (fun y ↦ Finset.univ.filter (fun u : Fˣ ↦ u ^ 2 = y)) := by
      ext u; simp [S_sq]
    have hdisj : (S_sq : Set Fˣ).PairwiseDisjoint
        (fun y ↦ Finset.univ.filter (fun u : Fˣ ↦ u ^ 2 = y)) := by
      intro y₁ _ y₂ _ hne
      exact Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
        hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
    have h1 := congrArg Finset.card hbi
    rw [Finset.card_univ, Finset.card_biUnion hdisj] at h1
    have hfib : ∀ y ∈ S_sq, (Finset.univ.filter (fun u : Fˣ ↦ u ^ 2 = y)).card = 2 := by
      intro y hy
      obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hy
      have hset : Finset.univ.filter (fun u : Fˣ ↦ u ^ 2 = u₀ ^ 2) = {u₀, -u₀} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hsq
          have hsqF : (u : F) ^ 2 = (u₀ : F) ^ 2 := by exact_mod_cast congrArg Units.val hsq
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqF with hEq | hNeg
          · exact Or.inl (Units.ext hEq)
          · exact Or.inr (Units.ext hNeg)
        · rintro (rfl | rfl)
          · rfl
          · apply Units.ext; push_cast; ring
      have hne_neg : u₀ ≠ -u₀ := fun hEq ↦ h1_ne_m1 (by
        have := congrArg (· * u₀⁻¹) hEq
        simpa [neg_mul] using this)
      rw [hset, Finset.card_insert_of_notMem (by simp [hne_neg]), Finset.card_singleton]
    rw [h1, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have h1_mem : (1 : Fˣ) ∈ S_sq := Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, one_pow 2⟩
  have hpos : 0 < S_sq.card := Finset.card_pos.mpr ⟨1, h1_mem⟩
  have hlt : S_sq.card < (Finset.univ : Finset Fˣ).card := by
    rw [Finset.card_univ, hcard_units]; omega
  have hex_η : ∃ η : Fˣ, η ∉ S_sq := by
    by_contra hall; push Not at hall
    have hEq : S_sq = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [hEq] at hlt; exact lt_irrefl _ hlt
  obtain ⟨η, hη_not⟩ := hex_η
  have hη_nz : fieldSquareClassOf F η.ne_zero ≠ 0 := by
    rw [ne_eq, fieldSquareClassOf_eq_zero_iff]
    rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h0 ↦ η.ne_zero (by rw [← hr, h0, zero_pow two_ne_zero])
    apply hη_not
    refine Finset.mem_image.mpr ⟨Units.mk0 r hr0, Finset.mem_univ _, ?_⟩
    exact Units.ext hr
  let S_ns : Finset Fˣ := S_sq.image (fun s ↦ η * s)
  have hS_ns_card : S_ns.card = S_sq.card :=
    Finset.card_image_of_injective S_sq (fun _ _ h ↦ mul_left_cancel h)
  have hdisj_ns : Disjoint S_sq S_ns := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hz₂
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hw
    apply hη_not
    refine Finset.mem_image.mpr ⟨u₁ * u₂⁻¹, Finset.mem_univ _, ?_⟩
    rw [mul_pow, inv_pow]
    calc u₁ ^ 2 * (u₂ ^ 2)⁻¹ = (η * u₂ ^ 2) * (u₂ ^ 2)⁻¹ := by rw [hw_eq]
      _ = η := mul_inv_cancel_right _ _
  have hunion : S_sq ∪ S_ns = Finset.univ := by
    refine Finset.eq_univ_of_card (S_sq ∪ S_ns) ?_
    rw [Finset.card_union_of_disjoint hdisj_ns, hS_ns_card, hcard_units, two_mul]
  refine ⟨η, hη_nz, fun c ↦ ?_⟩
  obtain ⟨d, hd, rfl⟩ := exists_rep_of_fieldSquareClass c
  let u_d : Fˣ := Units.mk0 d hd
  have hmem : u_d ∈ S_sq ∪ S_ns := by rw [hunion]; exact Finset.mem_univ u_d
  rcases Finset.mem_union.mp hmem with hsq | hns
  · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hsq
    left
    rw [fieldSquareClassOf_eq_zero_iff]
    exact ⟨r.1, congrArg Units.val hr⟩
  · obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hns
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
    right
    rw [fieldSquareClassOf_eq_iff]
    exact ⟨r.1, r.ne_zero, (congrArg Units.val hw_eq).symm⟩

/-- In any finite field `F` with `(2 : F) ≠ 0`, the product of two nonzero non-squares is a square. -/
theorem mul_isSquare_of_not_isSquare_finite
    {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {x y : F} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : ¬ IsSquare x) (hy : ¬ IsSquare y) :
    IsSquare (x * y) := by
  obtain ⟨η, _, hη_all⟩ := exists_nonsquare_and_card_fieldSquareClass_of_finite h2
  have hxc : fieldSquareClassOf F hx0 = fieldSquareClassOf F η.ne_zero := by
    rcases hη_all (fieldSquareClassOf F hx0) with h0 | hEq
    · obtain ⟨s, hs⟩ := (fieldSquareClassOf_eq_zero_iff _).mp h0
      exact (hx ⟨s, by rw [← sq]; exact hs.symm⟩).elim
    · exact hEq
  have hyc : fieldSquareClassOf F hy0 = fieldSquareClassOf F η.ne_zero := by
    rcases hη_all (fieldSquareClassOf F hy0) with h0 | hEq
    · obtain ⟨s, hs⟩ := (fieldSquareClassOf_eq_zero_iff _).mp h0
      exact (hy ⟨s, by rw [← sq]; exact hs.symm⟩).elim
    · exact hEq
  have hmul0 : fieldSquareClassOf F (mul_ne_zero hx0 hy0) = 0 := by
    rw [fieldSquareClassOf_mul hx0 hy0, hxc, hyc, ← two_nsmul, two_nsmul_fieldSquareClass]
  obtain ⟨s, hs⟩ := (fieldSquareClassOf_eq_zero_iff _).mp hmul0
  exact ⟨s, by rw [← hs, sq]⟩

set_option linter.style.haveILetI false in
/-- Over an abstract commutative ring `R` modulo a maximal ideal `I` with finite quotient and
`(2 : R) ∉ I`, the product of two elements outside `I` whose residues are non-squares has a square
residue in `R ⧸ I`. -/
theorem quotient_mul_isSquare_of_not_isSquare
    {R : Type*} [CommRing R] (I : Ideal R) [I.IsMaximal] [Finite (R ⧸ I)]
    (h2_not : (2 : R) ∉ I) {b a₀ : R} (hb_not : b ∉ I) (ha₀_not : a₀ ∉ I)
    (hb : ¬ IsSquare (Ideal.Quotient.mk I b))
    (ha₀ : ¬ IsSquare (Ideal.Quotient.mk I a₀)) :
    IsSquare (Ideal.Quotient.mk I (b * a₀)) := by
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  have h2_Fq : (2 : R ⧸ I) ≠ 0 := fun h0 ↦ h2_not
    (Ideal.Quotient.eq_zero_iff_mem.mp (by
      change Ideal.Quotient.mk I 2 = 0; exact h0))
  have hb_ne : Ideal.Quotient.mk I b ≠ 0 :=
    fun h0 ↦ hb_not (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have ha₀_ne : Ideal.Quotient.mk I a₀ ≠ 0 :=
    fun h0 ↦ ha₀_not (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  rw [map_mul]
  exact mul_isSquare_of_not_isSquare_finite h2_Fq hb_ne ha₀_ne hb ha₀

set_option linter.style.haveILetI false in
/-- Over any finite field `F` with `(2 : F) ≠ 0` and pairwise distinct `e₁, e₂, e₃ : F`,
`cubicClassicalKummer h₁₂ h₂₃ h₃₁ F` is surjective onto `FieldSquareClass F × FieldSquareClass F`. -/
theorem cubicClassicalKummer_surjective_of_finite
    {F : Type*} [Field F] [DecidableEq F] [Finite F] (h2 : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    Function.Surjective (cubicClassicalKummer h₁₂ h₂₃ h₃₁ F) := by
  letI : Fintype F := Fintype.ofFinite F
  let W_F := (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F
  let toOpt : W_F.Point → Option (F × F)
    | 0 => none
    | Point.some x y _ => some (x, y)
  have htoOpt_inj : Function.Injective toOpt := by
    intro P₁ P₂ hEq
    rcases P₁ with _ | ⟨x₁, y₁, h₁⟩ <;> rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
    · rfl
    · cases hEq
    · cases hEq
    · injection hEq with hp
      injection hp with hx hy
      exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨hx, hy⟩
  have _ : Finite W_F.Point := Finite.of_injective toOpt htoOpt_inj
  letI : Fintype W_F.Point := Fintype.ofFinite W_F.Point
  obtain ⟨η, hη_nz, hη_all⟩ := exists_nonsquare_and_card_fieldSquareClass_of_finite h2
  let c_η := fieldSquareClassOf F η.ne_zero
  let bMap : Bool → FieldSquareClass F := fun b ↦ if b then c_η else 0
  have hbMap_bij : Function.Bijective bMap := by
    refine ⟨?_, ?_⟩
    · intro b₁ b₂ hb
      cases b₁ <;> cases b₂ <;> dsimp [bMap] at hb
      · rfl
      · exact (hη_nz hb.symm).elim
      · exact (hη_nz hb).elim
      · rfl
    · intro c
      rcases hη_all c with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  let ePair : (Bool × Bool) ≃ (FieldSquareClass F × FieldSquareClass F) :=
    (Equiv.ofBijective bMap hbMap_bij).prodCongr (Equiv.ofBijective bMap hbMap_bij)
  letI : Fintype (FieldSquareClass F × FieldSquareClass F) :=
    Fintype.ofEquiv (Bool × Bool) ePair
  have hcard_pair : Fintype.card (FieldSquareClass F × FieldSquareClass F) = 4 := by
    rw [Fintype.card_congr ePair.symm]; decide
  let T₁ := cubicTorsionPt₁ (K := F) (F := F) h2 h₁₂ h₂₃ h₃₁
  let T₂ := cubicTorsionPt₂ (K := F) (F := F) h2 h₁₂ h₂₃ h₃₁
  let T₃ := cubicTorsionPt₃ (K := F) (F := F) h2 h₁₂ h₂₃ h₃₁
  have h01 : (0 : W_F.Point) ≠ T₁ := fun h ↦ by
    have h' := congrArg toOpt h; simp [toOpt, T₁, cubicTorsionPt₁] at h'
  have h02 : (0 : W_F.Point) ≠ T₂ := fun h ↦ by
    have h' := congrArg toOpt h; simp [toOpt, T₂, cubicTorsionPt₂] at h'
  have h03 : (0 : W_F.Point) ≠ T₃ := fun h ↦ by
    have h' := congrArg toOpt h; simp [toOpt, T₃, cubicTorsionPt₃] at h'
  have h12_T : T₁ ≠ T₂ := fun h ↦ h₁₂ (Point.some.inj h).1
  have h23_T : T₂ ≠ T₃ := fun h ↦ h₂₃ (Point.some.inj h).1
  have h31_T : T₃ ≠ T₁ := fun h ↦ h₃₁ (Point.some.inj h).1
  let R₂ : Finset W_F.Point := Finset.univ.image (fun P : W_F.Point ↦ (2 : ℕ) • P)
  have hcard_A_4 : Fintype.card W_F.Point = 4 * R₂.card := by
    have hbi : (Finset.univ : Finset W_F.Point) =
        R₂.biUnion (fun Y ↦ Finset.univ.filter (fun P : W_F.Point ↦ (2 : ℕ) • P = Y)) := by
      ext P; simp [R₂]
    have hdisj : (R₂ : Set W_F.Point).PairwiseDisjoint
        (fun Y ↦ Finset.univ.filter (fun P : W_F.Point ↦ (2 : ℕ) • P = Y)) := by
      intro Y₁ _ Y₂ _ hne
      exact Finset.disjoint_left.mpr fun P hP₁ hP₂ ↦
        hne ((Finset.mem_filter.mp hP₁).2.symm.trans (Finset.mem_filter.mp hP₂).2)
    have h1 := congrArg Finset.card hbi
    rw [Finset.card_univ, Finset.card_biUnion hdisj] at h1
    have hfib : ∀ Y ∈ R₂, (Finset.univ.filter (fun P : W_F.Point ↦ (2 : ℕ) • P = Y)).card = 4 := by
      intro Y hY
      obtain ⟨P₀, _, rfl⟩ := Finset.mem_image.mp hY
      have hset : Finset.univ.filter (fun P : W_F.Point ↦ (2 : ℕ) • P = (2 : ℕ) • P₀) =
          ({0, T₁, T₂, T₃} : Finset W_F.Point).image (fun T ↦ P₀ + T) := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hEq
          have hsub0 : (2 : ℕ) • (P - P₀) = 0 := by rw [nsmul_sub, hEq, sub_self]
          rcases (two_nsmul_eq_zero_iff_cubic h2 h₁₂ h₂₃ h₃₁ (P - P₀)).mp hsub0 with
            h0 | h1' | h2' | h3'
          · exact ⟨0, Or.inl rfl, by rw [← h0]; abel⟩
          · refine ⟨T₁, Or.inr (Or.inl rfl), ?_⟩
            change P₀ + cubicTorsionPt₁ h2 h₁₂ h₂₃ h₃₁ = P
            rw [← h1']; abel
          · refine ⟨T₂, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
            change P₀ + cubicTorsionPt₂ h2 h₁₂ h₂₃ h₃₁ = P
            rw [← h2']; abel
          · refine ⟨T₃, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
            change P₀ + cubicTorsionPt₃ h2 h₁₂ h₂₃ h₃₁ = P
            rw [← h3']; abel
        · rintro ⟨T, rfl | rfl | rfl | rfl, rfl⟩
          · rw [add_zero]
          · rw [nsmul_add]; dsimp [T₁, cubicTorsionPt₁]; rw [two_nsmul_cubicTorsion_zero, add_zero]
          · rw [nsmul_add]; dsimp [T₂, cubicTorsionPt₂]; rw [two_nsmul_cubicTorsion_zero, add_zero]
          · rw [nsmul_add]; dsimp [T₃, cubicTorsionPt₃]; rw [two_nsmul_cubicTorsion_zero, add_zero]
      rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h)]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12_T, h31_T.symm]),
        Finset.card_insert_of_notMem (by simp [h23_T]),
        Finset.card_singleton]
    rw [h1, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  let δ := cubicClassicalKummerAddHom h2 h₁₂ h₂₃ h₃₁
  let I_kum : Finset (FieldSquareClass F × FieldSquareClass F) := Finset.univ.image δ
  have hcard_A_kum : Fintype.card W_F.Point = I_kum.card * R₂.card := by
    have hbi : (Finset.univ : Finset W_F.Point) =
        I_kum.biUnion (fun c ↦ Finset.univ.filter (fun P : W_F.Point ↦ δ P = c)) := by
      ext P; simp [I_kum]
    have hdisj : (I_kum : Set (FieldSquareClass F × FieldSquareClass F)).PairwiseDisjoint
        (fun c ↦ Finset.univ.filter (fun P : W_F.Point ↦ δ P = c)) := by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun P hP₁ hP₂ ↦
        hne ((Finset.mem_filter.mp hP₁).2.symm.trans (Finset.mem_filter.mp hP₂).2)
    have h1 := congrArg Finset.card hbi
    rw [Finset.card_univ, Finset.card_biUnion hdisj] at h1
    have hfib : ∀ c ∈ I_kum,
        (Finset.univ.filter (fun P : W_F.Point ↦ δ P = c)).card = R₂.card := by
      intro c hc
      obtain ⟨Q₀, _, rfl⟩ := Finset.mem_image.mp hc
      have hset : Finset.univ.filter (fun P : W_F.Point ↦ δ P = δ Q₀) =
          R₂.image (fun Z ↦ Q₀ + Z) := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, R₂]
        constructor
        · intro hEq
          have hker : P - Q₀ ∈ δ.ker := by
            rw [AddMonoidHom.mem_ker, map_sub, hEq, sub_self]
          rw [ker_cubicClassicalKummerAddHom h2 h₁₂ h₂₃ h₃₁, AddMonoidHom.mem_range] at hker
          obtain ⟨R_pt, hR_pt⟩ := hker
          change (2 : ℕ) • R_pt = P - Q₀ at hR_pt
          exact ⟨(2 : ℕ) • R_pt, ⟨R_pt, rfl⟩, by rw [hR_pt]; abel⟩
        · rintro ⟨_, ⟨R_pt, rfl⟩, rfl⟩
          have h0 : δ ((2 : ℕ) • R_pt) = 0 := by
            rw [← AddMonoidHom.mem_ker, ker_cubicClassicalKummerAddHom h2 h₁₂ h₂₃ h₃₁]
            exact ⟨R_pt, rfl⟩
          rw [map_add, h0, add_zero]
      rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h)]
    rw [h1, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have h0_mem_R₂ : (0 : W_F.Point) ∈ R₂ :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, nsmul_zero 2⟩
  have hR₂_pos : 0 < R₂.card := Finset.card_pos.mpr ⟨0, h0_mem_R₂⟩
  have hI_card : I_kum.card = 4 :=
    Nat.mul_right_cancel hR₂_pos (hcard_A_kum.symm.trans hcard_A_4)
  have hI_univ : I_kum = Finset.univ :=
    Finset.eq_univ_of_card I_kum (hI_card.trans hcard_pair.symm)
  intro c
  have hc : c ∈ I_kum := by rw [hI_univ]; exact Finset.mem_univ c
  obtain ⟨P, _, hP⟩ := Finset.mem_image.mp hc
  exact ⟨P, hP⟩

end FiniteFieldClassicalKummerSurjectivity

/-! ## Section 2: Good-Odd-Prime Hensel Square Lifting and Algebraic Local Invariant Lift -/

section GoodOddHenselLifting

/-- Bidirectional Hensel square criterion at any odd finite prime `v` (`(2 : 𝓞 K) ∉ v.asIdeal`):
a `v`-adic integral unit `u : 𝓞 K` (`u ∉ v.asIdeal`) becomes a square in `v.adicCompletion K`
if and only if its residue `Ideal.Quotient.mk v.asIdeal u` is a square in `𝓞 K ⧸ v.asIdeal`. -/
theorem isSquare_adicCompletion_iff_isSquare_quotient_of_two_notMem
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (h2_notMem : (2 : 𝓞 K) ∉ v.asIdeal) {u : 𝓞 K} (hu_notMem : u ∉ v.asIdeal) :
    (∃ r : v.adicCompletion K,
        r ^ 2 = algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K u)) ↔
      IsSquare (Ideal.Quotient.mk v.asIdeal u) := by
  constructor
  · rintro ⟨r, hr⟩
    have hu_val1 : v.valuation K (algebraMap (𝓞 K) K u) = 1 := by
      rw [valuation_of_algebraMap]
      exact intValuation_eq_one_iff.mpr hu_notMem
    have hr2_le1 : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (r ^ 2) ≤ 1 := by
      rw [hr, adic_val_eq_valuation, hu_val1]
    have hr_le1 : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) r ≤ 1 :=
      adic_val_sq_le_one_imp v hr2_le1
    let R_v := v.adicCompletionIntegers K
    let r_int : R_v := ⟨r, hr_le1⟩
    let u_int : R_v := algebraMap (𝓞 K) R_v u
    have hsq_int : r_int * r_int = u_int := by
      apply Subtype.ext
      change r * r = algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K u)
      rwa [← sq]
    let e_res := (adicCompletionResidueFieldEquiv (𝓞 K) K v).symm
    refine ⟨e_res (IsLocalRing.residue R_v r_int), ?_⟩
    rw [← map_mul, ← map_mul, hsq_int]
    have hu_res : IsLocalRing.residue R_v u_int =
        adicCompletionResidueFieldEquiv (𝓞 K) K v (Ideal.Quotient.mk v.asIdeal u) :=
      (adicCompletionResidueFieldEquiv_mk (𝓞 K) K v u).symm
    rw [hu_res]
    exact (e_res.apply_symm_apply _).symm
  · rintro ⟨y_bar, hy_bar⟩
    obtain ⟨y₀, rfl⟩ := Ideal.Quotient.mk_surjective y_bar
    have hy₀_mem : y₀ ^ 2 - u ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sq, ← hy_bar, sub_self]
    have hy₀_notMem : y₀ ∉ v.asIdeal := fun hm ↦ hu_notMem (by
      have hsq_m : y₀ ^ 2 ∈ v.asIdeal := by
        rw [sq]; exact Ideal.mul_mem_right y₀ v.asIdeal hm
      have hsub := v.asIdeal.sub_mem hsq_m hy₀_mem
      simpa using hsub)
    let vp : FinPlace K := v
    let F_v := (Place.fin vp).Completion
    let R_v := Local.integers F_v
    have hu_norm1 : ‖algebraMap K F_v (algebraMap (𝓞 K) K u)‖ = 1 := by
      rw [Place.norm_algebraMap, Place.abv_fin]
      exact (FinPlace.abv_eq_one_iff vp u).mpr hu_notMem
    have hy₀_norm1 : ‖algebraMap K F_v (algebraMap (𝓞 K) K y₀)‖ = 1 := by
      rw [Place.norm_algebraMap, Place.abv_fin]
      exact (FinPlace.abv_eq_one_iff vp y₀).mpr hy₀_notMem
    let u_loc : R_v := ⟨algebraMap K F_v (algebraMap (𝓞 K) K u), hu_norm1.le⟩
    let a₀ : R_v := ⟨algebraMap K F_v (algebraMap (𝓞 K) K y₀), hy₀_norm1.le⟩
    let P_hen : Polynomial R_v := Polynomial.X ^ 2 - Polynomial.C u_loc
    have hP_monic : P_hen.Monic := Polynomial.monic_X_pow_sub_C u_loc (by decide)
    have hP_eval : P_hen.eval a₀ ∈ IsLocalRing.maximalIdeal R_v := by
      rw [Local.mem_maximalIdeal_iff_norm]
      change ‖((P_hen.eval a₀ : R_v) : F_v)‖ < 1
      have heval_coe : ((P_hen.eval a₀ : R_v) : F_v) =
          algebraMap K F_v (algebraMap (𝓞 K) K (y₀ ^ 2 - u)) := by
        dsimp [P_hen, a₀, u_loc]
        simp [map_sub, map_pow]
      rw [heval_coe, Place.norm_algebraMap, Place.abv_fin]
      exact (FinPlace.abv_lt_one_iff vp _).mpr hy₀_mem
    have h2_norm1 : ‖(2 : F_v)‖ = 1 := by
      have h2_eq : (2 : F_v) = algebraMap K F_v (algebraMap (𝓞 K) K (2 : 𝓞 K)) := by
        rw [map_ofNat, map_ofNat]
      rw [h2_eq, Place.norm_algebraMap, Place.abv_fin]
      exact (FinPlace.abv_eq_one_iff vp (2 : 𝓞 K)).mpr h2_notMem
    have hderiv_unit : IsUnit (P_hen.derivative.eval a₀) := by
      rw [← IsLocalRing.notMem_maximalIdeal, Local.mem_maximalIdeal_iff_norm, not_lt]
      change 1 ≤ ‖((P_hen.derivative.eval a₀ : R_v) : F_v)‖
      have hderiv_eq : P_hen.derivative.eval a₀ = 2 * a₀ := by
        dsimp [P_hen]
        rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
          sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        norm_num
      have hderiv_coe : ((P_hen.derivative.eval a₀ : R_v) : F_v) = 2 * ((a₀ : R_v) : F_v) := by
        rw [hderiv_eq]; push_cast; rfl
      rw [hderiv_coe, norm_mul, h2_norm1, one_mul, hy₀_norm1]
    obtain ⟨y_loc, hy_eval, _⟩ :=
      HenselianRing.is_henselian P_hen hP_monic a₀ hP_eval
        (hderiv_unit.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R_v)))
    have hy_sq : ((y_loc : R_v) : F_v) ^ 2 = algebraMap K F_v (algebraMap (𝓞 K) K u) := by
      have h0 : ((P_hen.eval y_loc : R_v) : F_v) = 0 := by rw [hy_eval]; rfl
      dsimp [P_hen] at h0
      simpa [sub_eq_zero] using h0
    let e := adicCompletionAlgEquivPlaceCompletion v
    refine ⟨e ((y_loc : R_v) : F_v), ?_⟩
    rw [← map_pow, hy_sq, AlgEquiv.commutes]

set_option linter.style.haveILetI false in
private theorem exists_int_unit_div_isSquare_adicCompletion
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (h2_notMem : (2 : 𝓞 K) ∉ v.asIdeal)
    {a₁ : K} (ha₁_ne : a₁ ≠ 0)
    (ha₁_ord0 : FinPlace.ord (K := K) v
      ((Place.fin (v : FinPlace K)).algebraUnits (Units.mk0 a₁ ha₁_ne)) = 0) :
    ∃ a₀ : 𝓞 K, a₀ ∉ v.asIdeal ∧
      ∃ r_q : v.adicCompletion K,
        r_q ^ 2 = algebraMap K (v.adicCompletion K) (a₁ / algebraMap (𝓞 K) K a₀) := by
  let vp : FinPlace K := v
  let F_v := (Place.fin vp).Completion
  let R_v := Local.integers F_v
  have ha₁_norm1 : ‖algebraMap K F_v a₁‖ = 1 := by
    have h1 := (FinPlace.ord_eq_iff vp ((Place.fin vp).algebraUnits (Units.mk0 a₁ ha₁_ne)) 0).mp
      ha₁_ord0
    rw [neg_zero, zpow_zero, Place.coe_algebraUnits] at h1
    exact h1
  let u₁ : R_v := ⟨algebraMap K F_v a₁, ha₁_norm1.le⟩
  obtain ⟨a₀, ha₀_approx⟩ := vp.approx_integer u₁ u₁.2 zero_lt_one
  have ha₀_sub_lt : ‖algebraMap K F_v a₁ - algebraMap K F_v (algebraMap (𝓞 K) K a₀)‖ < 1 := by
    rw [norm_sub_rev]
    exact ha₀_approx
  have ha₀_norm1 : ‖algebraMap K F_v (algebraMap (𝓞 K) K a₀)‖ = 1 := by
    have hle1 : ‖algebraMap K F_v (algebraMap (𝓞 K) K a₀)‖ ≤ 1 := by
      rw [Place.norm_algebraMap, Place.abv_fin]
      exact vp.abv_le_one a₀
    by_contra hne1
    have hlt1 : ‖algebraMap K F_v (algebraMap (𝓞 K) K a₀)‖ < 1 := lt_of_le_of_ne hle1 hne1
    have hsum : algebraMap K F_v a₁ =
        (algebraMap K F_v a₁ - algebraMap K F_v (algebraMap (𝓞 K) K a₀)) +
          algebraMap K F_v (algebraMap (𝓞 K) K a₀) := by ring
    have hlt_a₁ : ‖algebraMap K F_v a₁‖ < 1 := by
      rw [hsum]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha₀_sub_lt hlt1)
    rw [ha₁_norm1] at hlt_a₁
    exact lt_irrefl 1 hlt_a₁
  have ha₀_notMem : a₀ ∉ v.asIdeal := by
    have h1 := ha₀_norm1
    rw [Place.norm_algebraMap, Place.abv_fin] at h1
    exact (FinPlace.abv_eq_one_iff vp a₀).mp h1
  have ha₀_K_ne : algebraMap (𝓞 K) K a₀ ≠ 0 := fun h0 ↦ ha₀_notMem (by
    have : a₀ = 0 := IsFractionRing.injective (𝓞 K) K (h0.trans (map_zero _).symm)
    rw [this]; exact v.asIdeal.zero_mem)
  have hq_norm1 : ‖algebraMap K F_v (a₁ / algebraMap (𝓞 K) K a₀)‖ = 1 := by
    rw [map_div₀, norm_div, ha₁_norm1, ha₀_norm1, div_one]
  let q_loc : R_v := ⟨algebraMap K F_v (a₁ / algebraMap (𝓞 K) K a₀), hq_norm1.le⟩
  let P_hen : Polynomial R_v := Polynomial.X ^ 2 - Polynomial.C q_loc
  have hP_monic : P_hen.Monic := Polynomial.monic_X_pow_sub_C q_loc (by decide)
  have hP_eval : P_hen.eval (1 : R_v) ∈ IsLocalRing.maximalIdeal R_v := by
    rw [Local.mem_maximalIdeal_iff_norm]
    change ‖((P_hen.eval (1 : R_v) : R_v) : F_v)‖ < 1
    have hne_F : algebraMap K F_v (algebraMap (𝓞 K) K a₀) ≠ 0 :=
      (_root_.map_ne_zero (algebraMap K F_v)).mpr ha₀_K_ne
    have heval_coe : ((P_hen.eval (1 : R_v) : R_v) : F_v) =
        (algebraMap K F_v (algebraMap (𝓞 K) K a₀) - algebraMap K F_v a₁) /
          algebraMap K F_v (algebraMap (𝓞 K) K a₀) := by
      have h1 : ((P_hen.eval (1 : R_v) : R_v) : F_v) = (1 : F_v) - ((q_loc : R_v) : F_v) := by
        dsimp [P_hen]
        simp
      have hq_coe : ((q_loc : R_v) : F_v) = algebraMap K F_v (a₁ / algebraMap (𝓞 K) K a₀) := rfl
      rw [h1, hq_coe, map_div₀, one_sub_div hne_F]
    rw [heval_coe, norm_div, norm_sub_rev, ha₀_norm1, div_one]
    exact ha₀_sub_lt
  have h2_norm1 : ‖(2 : F_v)‖ = 1 := by
    have h2_eq : (2 : F_v) = algebraMap K F_v (algebraMap (𝓞 K) K (2 : 𝓞 K)) := by
      rw [map_ofNat, map_ofNat]
    rw [h2_eq, Place.norm_algebraMap, Place.abv_fin]
    exact (FinPlace.abv_eq_one_iff vp (2 : 𝓞 K)).mpr h2_notMem
  have hderiv_unit : IsUnit (P_hen.derivative.eval (1 : R_v)) := by
    rw [← IsLocalRing.notMem_maximalIdeal, Local.mem_maximalIdeal_iff_norm, not_lt]
    change 1 ≤ ‖((P_hen.derivative.eval (1 : R_v) : R_v) : F_v)‖
    have hderiv_eq : P_hen.derivative.eval (1 : R_v) = 2 := by
      dsimp [P_hen]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      norm_num
    have h2_coe : ((2 : R_v) : F_v) = (2 : F_v) := rfl
    rw [hderiv_eq, h2_coe, h2_norm1]
  obtain ⟨y_loc, hy_eval, _⟩ :=
    HenselianRing.is_henselian P_hen hP_monic (1 : R_v) hP_eval
      (hderiv_unit.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R_v)))
  have hy_sq : ((y_loc : R_v) : F_v) ^ 2 = algebraMap K F_v (a₁ / algebraMap (𝓞 K) K a₀) := by
    have h0 : ((P_hen.eval y_loc : R_v) : F_v) = 0 := by rw [hy_eval]; rfl
    dsimp [P_hen, q_loc] at h0
    simpa [sub_eq_zero] using h0
  let e := adicCompletionAlgEquivPlaceCompletion v
  refine ⟨a₀, ha₀_notMem, e ((y_loc : R_v) : F_v), ?_⟩
  rw [← map_pow, hy_sq, AlgEquiv.commutes]

private theorem exists_unit_rep_of_even_val_adicCompletion
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (h2_notMem : (2 : 𝓞 K) ∉ v.asIdeal)
    {a : K} (ha_ne : a ≠ 0)
    (ha_even : ∃ k : ℤ, v.valuation K a = WithZero.exp (2 * k)) :
    ∃ (a₀ : 𝓞 K), ∃ (_ : a₀ ∉ v.asIdeal),
      ∀ (ha₀_K_ne : algebraMap (𝓞 K) K a₀ ≠ 0),
        fieldSquareClassOf (v.adicCompletion K)
            ((_root_.map_ne_zero (algebraMap K (v.adicCompletion K))).mpr ha₀_K_ne) =
          fieldSquareClassOf (v.adicCompletion K)
            ((_root_.map_ne_zero (algebraMap K (v.adicCompletion K))).mpr ha_ne) := by
  let f_v := algebraMap K (v.adicCompletion K)
  obtain ⟨k, hk⟩ := ha_even
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hπ_ne : π ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (by rw [hπ]; exact WithZero.exp_ne_zero)
  let a₁ : K := a * (π ^ k) ^ 2
  have ha₁_ne : a₁ ≠ 0 := mul_ne_zero ha_ne (pow_ne_zero 2 (zpow_ne_zero k hπ_ne))
  have ha₁_val1 : v.valuation K a₁ = 1 := by
    dsimp [a₁]
    rw [Valuation.map_mul, hk, Valuation.map_pow, map_zpow₀, hπ,
      ← WithZero.exp_zsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    have hexp0 : 2 * k + (2 : ℕ) • (k • (-1 : ℤ)) = 0 := by
      simp only [nsmul_eq_mul, smul_eq_mul]; ring
    rw [hexp0, WithZero.exp_zero]
  have ha₁_class :
      fieldSquareClassOf (v.adicCompletion K) ((_root_.map_ne_zero f_v).mpr ha₁_ne) =
        fieldSquareClassOf (v.adicCompletion K) ((_root_.map_ne_zero f_v).mpr ha_ne) := by
    rw [fieldSquareClassOf_eq_iff]
    refine ⟨f_v (π ^ k), (_root_.map_ne_zero f_v).mpr (zpow_ne_zero k hπ_ne), ?_⟩
    dsimp [a₁]; rw [map_mul, map_pow]
  have ha₁_ord0 : FinPlace.ord (K := K) v
      ((Place.fin (v : FinPlace K)).algebraUnits (Units.mk0 a₁ ha₁_ne)) = 0 := by
    have h1 := valuation_eq_exp_neg_ord (v : FinPlace K) ha₁_ne
    rw [ha₁_val1, ← WithZero.exp_zero] at h1
    have := WithZero.exp_injective h1.symm
    omega
  obtain ⟨a₀, ha₀_notMem, r_q, hr_q_sq_raw⟩ :=
    exists_int_unit_div_isSquare_adicCompletion v h2_notMem ha₁_ne ha₁_ord0
  have hr_q_sq : r_q ^ 2 = f_v a₁ / f_v (algebraMap (𝓞 K) K a₀) := by
    rw [hr_q_sq_raw, map_div₀]
  refine ⟨a₀, ha₀_notMem, fun ha₀_K_ne ↦ ?_⟩
  have hr_q_ne : r_q ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hr_q_sq
    exact div_ne_zero ((_root_.map_ne_zero f_v).mpr ha₁_ne)
      ((_root_.map_ne_zero f_v).mpr ha₀_K_ne) hr_q_sq.symm
  rw [← ha₁_class, fieldSquareClassOf_eq_iff]
  refine ⟨r_q⁻¹, inv_ne_zero hr_q_ne, ?_⟩
  have hne0 : f_v (algebraMap (𝓞 K) K a₀) ≠ 0 := (_root_.map_ne_zero f_v).mpr ha₀_K_ne
  have h1 : f_v a₁ = r_q ^ 2 * f_v (algebraMap (𝓞 K) K a₀) :=
    ((eq_div_iff hne0).mp hr_q_sq).symm
  rw [h1, mul_comm (r_q ^ 2), inv_pow, mul_inv_cancel_right₀ (pow_ne_zero 2 hr_q_ne)]

/-- At any odd finite prime `v` (`(2 : 𝓞 K) ∉ v.asIdeal`), any integral `v`-adic unit `b : 𝓞 K`
(`b ∉ v.asIdeal`) whose residue is not a square in `𝓞 K ⧸ v.asIdeal` lies in the same square class
in `v.adicCompletion K` as any non-square `a : K` of even `v`-adic valuation. -/
theorem fieldSquareClassOf_unit_eq_of_even_val_nonsquare
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (h2_notMem : (2 : 𝓞 K) ∉ v.asIdeal)
    {a : K} (ha_ne : a ≠ 0)
    (ha_even : ∃ k : ℤ, v.valuation K a = WithZero.exp (2 * k))
    (ha_nonsq : fieldSquareClassOf (v.adicCompletion K)
      ((_root_.map_ne_zero (algebraMap K (v.adicCompletion K))).mpr ha_ne) ≠ 0)
    {b : 𝓞 K} (hb_notMem : b ∉ v.asIdeal)
    (hb_nonsq : ¬ IsSquare (Ideal.Quotient.mk v.asIdeal b)) :
    have hb_K_ne : algebraMap (𝓞 K) K b ≠ 0 := fun h0 ↦ hb_notMem (by
      have : b = 0 := IsFractionRing.injective (𝓞 K) K (h0.trans (map_zero _).symm)
      rw [this]; exact v.asIdeal.zero_mem)
    fieldSquareClassOf (v.adicCompletion K)
        ((_root_.map_ne_zero (algebraMap K (v.adicCompletion K))).mpr hb_K_ne) =
      fieldSquareClassOf (v.adicCompletion K)
        ((_root_.map_ne_zero (algebraMap K (v.adicCompletion K))).mpr ha_ne) := by
  intro hb_K_ne
  let f_v := algebraMap K (v.adicCompletion K)
  obtain ⟨a₀, ha₀_notMem, ha₀_class_fn⟩ :=
    exists_unit_rep_of_even_val_adicCompletion v h2_notMem ha_ne ha_even
  have ha₀_K_ne : algebraMap (𝓞 K) K a₀ ≠ 0 := fun h0 ↦ ha₀_notMem (by
    have : a₀ = 0 := IsFractionRing.injective (𝓞 K) K (h0.trans (map_zero _).symm)
    rw [this]; exact v.asIdeal.zero_mem)
  have ha₀_class := ha₀_class_fn ha₀_K_ne
  have ha₀_nonsq : ¬ IsSquare (Ideal.Quotient.mk v.asIdeal a₀) := by
    intro hsq
    obtain ⟨r, hr⟩ :=
      (isSquare_adicCompletion_iff_isSquare_quotient_of_two_notMem v h2_notMem ha₀_notMem).mpr hsq
    have h0 : fieldSquareClassOf (v.adicCompletion K) ((_root_.map_ne_zero f_v).mpr ha₀_K_ne) = 0 :=
      (fieldSquareClassOf_eq_zero_iff _).mpr ⟨r, hr⟩
    exact ha_nonsq (ha₀_class ▸ h0)
  have _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hmul_sq_Fq : IsSquare (Ideal.Quotient.mk v.asIdeal (b * a₀)) :=
    quotient_mul_isSquare_of_not_isSquare v.asIdeal h2_notMem hb_notMem ha₀_notMem
      hb_nonsq ha₀_nonsq
  have hmul_notMem : b * a₀ ∉ v.asIdeal := v.isPrime.mul_notMem hb_notMem ha₀_notMem
  obtain ⟨r_ba, hr_ba⟩ :=
    (isSquare_adicCompletion_iff_isSquare_quotient_of_two_notMem v h2_notMem hmul_notMem).mpr
      hmul_sq_Fq
  have hsum0 :
      fieldSquareClassOf (v.adicCompletion K) ((_root_.map_ne_zero f_v).mpr hb_K_ne) +
        fieldSquareClassOf (v.adicCompletion K) ((_root_.map_ne_zero f_v).mpr ha₀_K_ne) = 0 := by
    rw [← fieldSquareClassOf_mul, fieldSquareClassOf_eq_zero_iff]
    exact ⟨r_ba, by simpa [map_mul] using hr_ba⟩
  have hba_eq :
      fieldSquareClassOf (v.adicCompletion K) ((_root_.map_ne_zero f_v).mpr hb_K_ne) =
        fieldSquareClassOf (v.adicCompletion K) ((_root_.map_ne_zero f_v).mpr ha₀_K_ne) := by
    calc fieldSquareClassOf (v.adicCompletion K) ((_root_.map_ne_zero f_v).mpr hb_K_ne)
        = (fieldSquareClassOf (v.adicCompletion K) ((_root_.map_ne_zero f_v).mpr hb_K_ne) +
            fieldSquareClassOf (v.adicCompletion K) ((_root_.map_ne_zero f_v).mpr ha₀_K_ne)) +
            fieldSquareClassOf (v.adicCompletion K) ((_root_.map_ne_zero f_v).mpr ha₀_K_ne) := by
          rw [add_assoc, ← two_nsmul, two_nsmul_fieldSquareClass, add_zero]
      _ = fieldSquareClassOf (v.adicCompletion K) ((_root_.map_ne_zero f_v).mpr ha₀_K_ne) := by
          rw [hsum0, zero_add]
  exact hba_eq.trans ha₀_class

/-- Any local point `(algebraMap K K_pl x_K, y_v)` on `(cubicTwoTorsionCurve e₁ e₂ e₃)` over
`numberFieldCompletion K pl` whose `x`-coordinate comes from `K` lifts across
`algClosureMapOfRingHom` to a `G_{K_pl}`-invariant point of `numberFieldEllipticTopRep`. -/
theorem exists_invariant_algPoint_of_rational_x_localPoint
    {K : Type} [Field K] [NumberField K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (pl : NumberFieldPlace K) (x_K : K) (y_v : numberFieldCompletion K pl)
    (h_v : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange
      (numberFieldCompletion K pl)).Nonsingular
      (algebraMap K (numberFieldCompletion K pl) x_K) y_v) :
    let W := cubicTwoTorsionCurve e₁ e₂ e₃
    ∃ P_alg : (TopRep.res
        (Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))).toMonoidHom
        (numberFieldEllipticTopRep W)).ρ.invariants,
      PointCoordsMatch (algClosureMapOfRingHom (algebraMap K (numberFieldCompletion K pl)))
        (Point.some (algebraMap K (numberFieldCompletion K pl) x_K) y_v h_v) P_alg.1 := by
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  let f_v := algebraMap K (numberFieldCompletion K pl)
  let ι_v := algClosureMapOfRingHom f_v
  let rhs_K : K := (x_K - e₁) * (x_K - e₂) * (x_K - e₃)
  have heq_v := (cubicTwoTorsionCurve_nonsingular_iff_alg (K := K)
    (F := numberFieldCompletion K pl) two_ne_zero h₁₂ h₂₃ h₃₁ (f_v x_K) y_v).mp h_v
  have hy_v_sq : y_v ^ 2 = f_v rhs_K := by
    dsimp [rhs_K]
    rw [map_mul, map_mul, map_sub, map_sub, map_sub]
    exact heq_v
  obtain ⟨y_alg₀, hy_alg₀_mul⟩ := IsAlgClosed.isSquare (algebraMap K (AlgebraicClosure K) rhs_K)
  have hy_alg₀_sq : y_alg₀ ^ 2 = algebraMap K (AlgebraicClosure K) rhs_K := by
    rw [sq]; exact hy_alg₀_mul.symm
  have hι_sq : (ι_v y_alg₀) ^ 2 =
      (algebraMap (numberFieldCompletion K pl)
        (AlgebraicClosure (numberFieldCompletion K pl)) y_v) ^ 2 := by
    rw [← map_pow, hy_alg₀_sq, algClosureMapOfRingHom_comm_algebraMap f_v rhs_K,
      ← map_pow, hy_v_sq]
  have hex_y_alg : ∃ y_alg : AlgebraicClosure K,
      y_alg ^ 2 = algebraMap K (AlgebraicClosure K) rhs_K ∧
      ι_v y_alg = algebraMap (numberFieldCompletion K pl)
        (AlgebraicClosure (numberFieldCompletion K pl)) y_v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hι_sq with hPos | hNeg
    · exact ⟨y_alg₀, hy_alg₀_sq, hPos⟩
    · refine ⟨-y_alg₀, by rw [neg_sq, hy_alg₀_sq], ?_⟩
      rw [map_neg, hNeg, neg_neg]
  obtain ⟨y_alg, hy_alg_sq, hy_ι⟩ := hex_y_alg
  let x_alg : AlgebraicClosure K := algebraMap K (AlgebraicClosure K) x_K
  have h_alg : (W.toAffine.baseChange (AlgebraicClosure K)).Nonsingular x_alg y_alg := by
    rw [cubicTwoTorsionCurve_nonsingular_iff_alg (K := K) (F := AlgebraicClosure K)
      two_ne_zero h₁₂ h₂₃ h₃₁, hy_alg_sq]
    dsimp [rhs_K, x_alg]
    simp only [map_mul, map_sub]
  have hx_ι : ι_v x_alg = algebraMap (numberFieldCompletion K pl)
      (AlgebraicClosure (numberFieldCompletion K pl)) (f_v x_K) :=
    algClosureMapOfRingHom_comm_algebraMap f_v x_K
  have hinv : ∀ σ : Field.absoluteGaloisGroup (numberFieldCompletion K pl),
      (TopRep.res (Field.absoluteGaloisGroup.map f_v).toMonoidHom
        (numberFieldEllipticTopRep W)).ρ σ (Point.some x_alg y_alg h_alg) =
      Point.some x_alg y_alg h_alg := by
    intro σ
    change Point.map (Field.absoluteGaloisGroup.map f_v σ).toAlgHom
      (Point.some x_alg y_alg h_alg) = Point.some x_alg y_alg h_alg
    rw [Point.map_some, Point.some.injEq]
    refine ⟨(Field.absoluteGaloisGroup.map f_v σ).commutes x_K, ?_⟩
    apply ι_v.injective
    rw [algClosureMapOfRingHom_comm_galois f_v σ y_alg, hy_ι]
    exact σ.commutes y_v
  exact ⟨⟨Point.some x_alg y_alg h_alg, hinv⟩,
    Or.inr ⟨f_v x_K, y_v, h_v, x_alg, y_alg, h_alg, rfl, rfl, hx_ι, hy_ι⟩⟩

/-- Helper over an abstract finite quotient field `Fq`: extracts an integral preimage witness on
`𝓞 K` whose mod-`v` reduction gives a `2`-Kummer pair of `(non-square, non-square)`. -/
private theorem exists_quotient_kummer_nonsquare_witness
    {R Fq : Type*} [CommRing R] [Field Fq] [Finite Fq]
    (π_q : R →+* Fq) (hπ_surj : Function.Surjective π_q)
    (h2_Fq : (2 : Fq) ≠ 0) {e₁₀ e₂₀ e₃₀ : R}
    (h12_Fq : π_q e₁₀ ≠ π_q e₂₀) (h23_Fq : π_q e₂₀ ≠ π_q e₃₀) (h31_Fq : π_q e₃₀ ≠ π_q e₁₀) :
    (¬ IsSquare (π_q ((e₁₀ - e₂₀) * (e₁₀ - e₃₀))) ∧ ¬ IsSquare (π_q (e₁₀ - e₂₀))) ∨
    (¬ IsSquare (π_q (e₂₀ - e₁₀)) ∧ ¬ IsSquare (π_q ((e₂₀ - e₁₀) * (e₂₀ - e₃₀)))) ∨
    (¬ IsSquare (π_q (e₃₀ - e₁₀)) ∧ ¬ IsSquare (π_q (e₃₀ - e₂₀))) ∨
    ∃ x₀ : R,
      π_q x₀ ≠ π_q e₁₀ ∧ π_q x₀ ≠ π_q e₂₀ ∧ π_q x₀ ≠ π_q e₃₀ ∧
      ¬ IsSquare (π_q (x₀ - e₁₀)) ∧ ¬ IsSquare (π_q (x₀ - e₂₀)) ∧
      IsSquare (π_q ((x₀ - e₁₀) * (x₀ - e₂₀) * (x₀ - e₃₀))) := by
  obtain ⟨η, hη_nz, _⟩ := exists_nonsquare_and_card_fieldSquareClass_of_finite h2_Fq
  let c_η := fieldSquareClassOf Fq η.ne_zero
  have hnot_sq_of_eq_η : ∀ {z : Fq} (hz : z ≠ 0), fieldSquareClassOf Fq hz = c_η → ¬ IsSquare z := by
    intro z hz hEq ⟨s, hs⟩
    apply hη_nz
    dsimp [c_η] at hEq
    rw [← hEq, fieldSquareClassOf_eq_zero_iff]
    exact ⟨s, by rw [sq]; exact hs.symm⟩
  obtain ⟨P_bar, hP_bar⟩ :=
    cubicClassicalKummer_surjective_of_finite h2_Fq h12_Fq h23_Fq h31_Fq (c_η, c_η)
  rcases P_bar with _ | ⟨x_bar, y_bar, h_bar⟩
  · exact (hη_nz (Prod.mk.inj hP_bar).1.symm).elim
  · have heq_bar := (cubicTwoTorsionCurve_nonsingular_iff_alg h2_Fq h12_Fq h23_Fq h31_Fq
      x_bar y_bar).mp h_bar
    change y_bar ^ 2 = (x_bar - π_q e₁₀) * (x_bar - π_q e₂₀) * (x_bar - π_q e₃₀) at heq_bar
    dsimp only [cubicClassicalKummer] at hP_bar
    split_ifs at hP_bar with hx1_b hx2_b
    · obtain ⟨hc1, hc2⟩ := Prod.mk.inj hP_bar
      left
      refine ⟨?_, ?_⟩
      · have hrew : π_q ((e₁₀ - e₂₀) * (e₁₀ - e₃₀)) =
            algebraMap Fq Fq (π_q e₁₀ - π_q e₂₀) * algebraMap Fq Fq (π_q e₁₀ - π_q e₃₀) := by
          simp [map_mul, map_sub]
        rw [hrew]
        exact hnot_sq_of_eq_η _ hc1
      · have hrew : π_q (e₁₀ - e₂₀) = algebraMap Fq Fq (π_q e₁₀ - π_q e₂₀) := by simp [map_sub]
        rw [hrew]
        exact hnot_sq_of_eq_η _ hc2
    · obtain ⟨hc1, hc2⟩ := Prod.mk.inj hP_bar
      right; left
      refine ⟨?_, ?_⟩
      · have hrew : π_q (e₂₀ - e₁₀) = algebraMap Fq Fq (π_q e₂₀ - π_q e₁₀) := by simp [map_sub]
        rw [hrew]
        exact hnot_sq_of_eq_η _ hc1
      · have hrew : π_q ((e₂₀ - e₁₀) * (e₂₀ - e₃₀)) =
            algebraMap Fq Fq (π_q e₂₀ - π_q e₁₀) * algebraMap Fq Fq (π_q e₂₀ - π_q e₃₀) := by
          simp [map_mul, map_sub]
        rw [hrew]
        exact hnot_sq_of_eq_η _ hc2
    · obtain ⟨hc1, hc2⟩ := Prod.mk.inj hP_bar
      by_cases hx3_b : x_bar = π_q e₃₀
      · right; right; left
        refine ⟨?_, ?_⟩
        · have hrew : π_q (e₃₀ - e₁₀) = x_bar - algebraMap Fq Fq (π_q e₁₀) := by
            rw [hx3_b]; simp [map_sub]
          rw [hrew]; exact hnot_sq_of_eq_η _ hc1
        · have hrew : π_q (e₃₀ - e₂₀) = x_bar - algebraMap Fq Fq (π_q e₂₀) := by
            rw [hx3_b]; simp [map_sub]
          rw [hrew]; exact hnot_sq_of_eq_η _ hc2
      · right; right; right
        obtain ⟨x₀, hx₀⟩ := hπ_surj x_bar
        refine ⟨x₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hx₀]; exact hx1_b
        · rw [hx₀]; exact hx2_b
        · rw [hx₀]; exact hx3_b
        · have hrew : π_q (x₀ - e₁₀) = x_bar - algebraMap Fq Fq (π_q e₁₀) := by
            rw [map_sub, hx₀]; rfl
          rw [hrew]; exact hnot_sq_of_eq_η _ hc1
        · have hrew : π_q (x₀ - e₂₀) = x_bar - algebraMap Fq Fq (π_q e₂₀) := by
            rw [map_sub, hx₀]; rfl
          rw [hrew]; exact hnot_sq_of_eq_η _ hc2
        · refine ⟨y_bar, ?_⟩
          rw [map_mul, map_mul, map_sub, map_sub, map_sub, hx₀, ← sq]
          exact heq_bar.symm

set_option linter.style.haveILetI false in
private theorem exists_ideal_quotient_kummer_nonsquare_witness
    {R : Type*} [CommRing R] (I : Ideal R) [I.IsMaximal] [Finite (R ⧸ I)]
    (h2_not : (2 : R) ∉ I) {e₁₀ e₂₀ e₃₀ : R}
    (h12_not : e₁₀ - e₂₀ ∉ I) (h23_not : e₂₀ - e₃₀ ∉ I) (h31_not : e₃₀ - e₁₀ ∉ I) :
    let π_q := Ideal.Quotient.mk I
    (¬ IsSquare (π_q ((e₁₀ - e₂₀) * (e₁₀ - e₃₀))) ∧ ¬ IsSquare (π_q (e₁₀ - e₂₀))) ∨
    (¬ IsSquare (π_q (e₂₀ - e₁₀)) ∧ ¬ IsSquare (π_q ((e₂₀ - e₁₀) * (e₂₀ - e₃₀)))) ∨
    (¬ IsSquare (π_q (e₃₀ - e₁₀)) ∧ ¬ IsSquare (π_q (e₃₀ - e₂₀))) ∨
    ∃ x₀ : R,
      π_q x₀ ≠ π_q e₁₀ ∧ π_q x₀ ≠ π_q e₂₀ ∧ π_q x₀ ≠ π_q e₃₀ ∧
      ¬ IsSquare (π_q (x₀ - e₁₀)) ∧ ¬ IsSquare (π_q (x₀ - e₂₀)) ∧
      IsSquare (π_q ((x₀ - e₁₀) * (x₀ - e₂₀) * (x₀ - e₃₀))) := by
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  let π_q : R →+* (R ⧸ I) := Ideal.Quotient.mk I
  have h2_Fq : (2 : R ⧸ I) ≠ 0 := fun h0 ↦
    h2_not (Ideal.Quotient.eq_zero_iff_mem.mp (by change π_q 2 = 0; exact h0))
  have h12_Fq : π_q e₁₀ ≠ π_q e₂₀ := fun h ↦
    h12_not (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr h))
  have h23_Fq : π_q e₂₀ ≠ π_q e₃₀ := fun h ↦
    h23_not (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr h))
  have h31_Fq : π_q e₃₀ ≠ π_q e₁₀ := fun h ↦
    h31_not (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr h))
  exact exists_quotient_kummer_nonsquare_witness π_q Ideal.Quotient.mk_surjective
    h2_Fq h12_Fq h23_Fq h31_Fq

set_option linter.style.haveILetI false in
/-- At any good odd finite prime `v` (`(2 : 𝓞 K) ∉ v.asIdeal`, `eᵢ - eⱼ ∉ v.asIdeal`), every global
`a : K` (`a ≠ 0`) of even `v`-adic valuation is realized locally as the diagonal classical Kummer
pair `([f_v a]_v, [f_v a]_v)` of either `0` or a local point `(f_v x_K, y_v)` with `x_K ∈ K`. -/
theorem exists_good_odd_localPoint_matching_diag_squareClass
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (h2_notMem : (2 : 𝓞 K) ∉ v.asIdeal)
    {e₁₀ e₂₀ e₃₀ : 𝓞 K}
    (h12_not : e₁₀ - e₂₀ ∉ v.asIdeal)
    (h23_not : e₂₀ - e₃₀ ∉ v.asIdeal)
    (h31_not : e₃₀ - e₁₀ ∉ v.asIdeal)
    {h₁₂ : algebraMap (𝓞 K) K e₁₀ ≠ algebraMap (𝓞 K) K e₂₀}
    {h₂₃ : algebraMap (𝓞 K) K e₂₀ ≠ algebraMap (𝓞 K) K e₃₀}
    {h₃₁ : algebraMap (𝓞 K) K e₃₀ ≠ algebraMap (𝓞 K) K e₁₀}
    {a : K} (ha_ne : a ≠ 0)
    (ha_even : ∃ k : ℤ, v.valuation K a = WithZero.exp (2 * k)) :
    let f_v := algebraMap K (v.adicCompletion K)
    let c_v := fieldSquareClassOf (v.adicCompletion K) ((_root_.map_ne_zero f_v).mpr ha_ne)
    c_v = 0 ∨
      ∃ (x_K : K) (y_v : v.adicCompletion K)
        (h_v : ((cubicTwoTorsionCurve (algebraMap (𝓞 K) K e₁₀)
          (algebraMap (𝓞 K) K e₂₀) (algebraMap (𝓞 K) K e₃₀)).toAffine.baseChange
          (v.adicCompletion K)).Nonsingular (f_v x_K) y_v),
        cubicClassicalKummer h₁₂ h₂₃ h₃₁ (v.adicCompletion K)
          (Point.some (f_v x_K) y_v h_v) = (c_v, c_v) := by
  let f_v := algebraMap K (v.adicCompletion K)
  let c_v := fieldSquareClassOf (v.adicCompletion K) ((_root_.map_ne_zero f_v).mpr ha_ne)
  have h2_kv : (2 : v.adicCompletion K) ≠ 0 := by
    rw [← map_ofNat f_v 2]; exact (_root_.map_ne_zero f_v).mpr two_ne_zero
  by_cases hc0 : c_v = 0
  · exact Or.inl hc0
  · right
    have _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let π_q := Ideal.Quotient.mk v.asIdeal
    have hunit_cv : ∀ {b : 𝓞 K} (hb_not : b ∉ v.asIdeal), ¬ IsSquare (π_q b) →
        ∀ (hb_fv_ne : f_v (algebraMap (𝓞 K) K b) ≠ 0),
          fieldSquareClassOf (v.adicCompletion K) hb_fv_ne = c_v :=
      fun hb_not hb_nonsq _ ↦
        fieldSquareClassOf_unit_eq_of_even_val_nonsquare v h2_notMem ha_ne ha_even hc0
          hb_not hb_nonsq
    rcases exists_ideal_quotient_kummer_nonsquare_witness v.asIdeal h2_notMem
      h12_not h23_not h31_not with
      ⟨hns1, hns2⟩ | ⟨hns1, hns2⟩ | ⟨hns1, hns2⟩ |
      ⟨x₀, hx₀1, hx₀2, hx₀3, hns1, hns2, hsq_rhs⟩
    · have h13_not : e₁₀ - e₃₀ ∉ v.asIdeal := fun hm ↦
        h31_not (by simpa using v.asIdeal.neg_mem hm)
      have hprod_not : (e₁₀ - e₂₀) * (e₁₀ - e₃₀) ∉ v.asIdeal :=
        v.isPrime.mul_notMem h12_not h13_not
      have hns_v : ((cubicTwoTorsionCurve (algebraMap (𝓞 K) K e₁₀)
          (algebraMap (𝓞 K) K e₂₀) (algebraMap (𝓞 K) K e₃₀)).toAffine.baseChange
          (v.adicCompletion K)).Nonsingular (f_v (algebraMap (𝓞 K) K e₁₀)) 0 :=
        (cubicTwoTorsionCurve_nonsingular_iff_alg h2_kv h₁₂ h₂₃ h₃₁ _ _).mpr (by ring)
      refine ⟨algebraMap (𝓞 K) K e₁₀, 0, hns_v, ?_⟩
      dsimp only [cubicClassicalKummer]
      rw [dite_eq_left_of_eq_true (eq_true rfl)]
      apply Prod.ext
      · have hrew : f_v (algebraMap (𝓞 K) K e₁₀ - algebraMap (𝓞 K) K e₂₀) *
            f_v (algebraMap (𝓞 K) K e₁₀ - algebraMap (𝓞 K) K e₃₀) =
            f_v (algebraMap (𝓞 K) K ((e₁₀ - e₂₀) * (e₁₀ - e₃₀))) := by
          simp [f_v, map_mul, map_sub]
        have hfv_ne : f_v (algebraMap (𝓞 K) K ((e₁₀ - e₂₀) * (e₁₀ - e₃₀))) ≠ 0 := by
          rw [← hrew]
          exact mul_ne_zero (fun h ↦ h₁₂ (sub_eq_zero.mp ((map_eq_zero f_v).mp h)))
            (fun h ↦ h₃₁ (sub_eq_zero.mp ((map_eq_zero f_v).mp h)).symm)
        refine (?_ : _ = fieldSquareClassOf (v.adicCompletion K) hfv_ne).trans
          (hunit_cv hprod_not hns1 hfv_ne)
        rw [fieldSquareClassOf_eq_iff]; exact ⟨1, one_ne_zero, by rw [hrew]; ring⟩
      · have hrew : f_v (algebraMap (𝓞 K) K e₁₀ - algebraMap (𝓞 K) K e₂₀) =
            f_v (algebraMap (𝓞 K) K (e₁₀ - e₂₀)) := by simp [f_v, map_sub]
        have hfv_ne : f_v (algebraMap (𝓞 K) K (e₁₀ - e₂₀)) ≠ 0 := by
          rw [← hrew]; exact fun h ↦ h₁₂ (sub_eq_zero.mp ((map_eq_zero f_v).mp h))
        refine (?_ : _ = fieldSquareClassOf (v.adicCompletion K) hfv_ne).trans
          (hunit_cv h12_not hns2 hfv_ne)
        rw [fieldSquareClassOf_eq_iff]; exact ⟨1, one_ne_zero, by rw [hrew]; ring⟩
    · have h21_not : e₂₀ - e₁₀ ∉ v.asIdeal := fun hm ↦
        h12_not (by simpa using v.asIdeal.neg_mem hm)
      have hprod_not : (e₂₀ - e₁₀) * (e₂₀ - e₃₀) ∉ v.asIdeal :=
        v.isPrime.mul_notMem h21_not h23_not
      have hns_v : ((cubicTwoTorsionCurve (algebraMap (𝓞 K) K e₁₀)
          (algebraMap (𝓞 K) K e₂₀) (algebraMap (𝓞 K) K e₃₀)).toAffine.baseChange
          (v.adicCompletion K)).Nonsingular (f_v (algebraMap (𝓞 K) K e₂₀)) 0 :=
        (cubicTwoTorsionCurve_nonsingular_iff_alg h2_kv h₁₂ h₂₃ h₃₁ _ _).mpr (by ring)
      refine ⟨algebraMap (𝓞 K) K e₂₀, 0, hns_v, ?_⟩
      have hne21_v : f_v (algebraMap (𝓞 K) K e₂₀) ≠ f_v (algebraMap (𝓞 K) K e₁₀) :=
        fun h ↦ h₁₂ (f_v.injective h).symm
      dsimp only [cubicClassicalKummer]
      rw [dite_eq_right_of_eq_false (eq_false hne21_v),
        dite_eq_left_of_eq_true (eq_true rfl)]
      apply Prod.ext
      · have hrew : f_v (algebraMap (𝓞 K) K e₂₀ - algebraMap (𝓞 K) K e₁₀) =
            f_v (algebraMap (𝓞 K) K (e₂₀ - e₁₀)) := by simp [f_v, map_sub]
        have hfv_ne : f_v (algebraMap (𝓞 K) K (e₂₀ - e₁₀)) ≠ 0 := by
          rw [← hrew]; exact fun h ↦ h₁₂ (sub_eq_zero.mp ((map_eq_zero f_v).mp h)).symm
        refine (?_ : _ = fieldSquareClassOf (v.adicCompletion K) hfv_ne).trans
          (hunit_cv h21_not hns1 hfv_ne)
        rw [fieldSquareClassOf_eq_iff]; exact ⟨1, one_ne_zero, by rw [hrew]; ring⟩
      · have hrew : f_v (algebraMap (𝓞 K) K e₂₀ - algebraMap (𝓞 K) K e₁₀) *
            f_v (algebraMap (𝓞 K) K e₂₀ - algebraMap (𝓞 K) K e₃₀) =
            f_v (algebraMap (𝓞 K) K ((e₂₀ - e₁₀) * (e₂₀ - e₃₀))) := by
          simp [f_v, map_mul, map_sub]
        have hfv_ne : f_v (algebraMap (𝓞 K) K ((e₂₀ - e₁₀) * (e₂₀ - e₃₀))) ≠ 0 := by
          rw [← hrew]
          exact mul_ne_zero (fun h ↦ h₁₂ (sub_eq_zero.mp ((map_eq_zero f_v).mp h)).symm)
            (fun h ↦ h₂₃ (sub_eq_zero.mp ((map_eq_zero f_v).mp h)))
        refine (?_ : _ = fieldSquareClassOf (v.adicCompletion K) hfv_ne).trans
          (hunit_cv hprod_not hns2 hfv_ne)
        rw [fieldSquareClassOf_eq_iff]; exact ⟨1, one_ne_zero, by rw [hrew]; ring⟩
    · have h32_not : e₃₀ - e₂₀ ∉ v.asIdeal := fun hm ↦
        h23_not (by simpa using v.asIdeal.neg_mem hm)
      have hns_v : ((cubicTwoTorsionCurve (algebraMap (𝓞 K) K e₁₀)
          (algebraMap (𝓞 K) K e₂₀) (algebraMap (𝓞 K) K e₃₀)).toAffine.baseChange
          (v.adicCompletion K)).Nonsingular (f_v (algebraMap (𝓞 K) K e₃₀)) 0 :=
        (cubicTwoTorsionCurve_nonsingular_iff_alg h2_kv h₁₂ h₂₃ h₃₁ _ _).mpr (by ring)
      refine ⟨algebraMap (𝓞 K) K e₃₀, 0, hns_v, ?_⟩
      have hne31_v : f_v (algebraMap (𝓞 K) K e₃₀) ≠ f_v (algebraMap (𝓞 K) K e₁₀) :=
        fun h ↦ h₃₁ (f_v.injective h)
      have hne32_v : f_v (algebraMap (𝓞 K) K e₃₀) ≠ f_v (algebraMap (𝓞 K) K e₂₀) :=
        fun h ↦ h₂₃ (f_v.injective h).symm
      dsimp only [cubicClassicalKummer]
      rw [dite_eq_right_of_eq_false (eq_false hne31_v),
        dite_eq_right_of_eq_false (eq_false hne32_v)]
      apply Prod.ext
      · have hrew : f_v (algebraMap (𝓞 K) K e₃₀) - f_v (algebraMap (𝓞 K) K e₁₀) =
            f_v (algebraMap (𝓞 K) K (e₃₀ - e₁₀)) := by simp [f_v, map_sub]
        have hfv_ne : f_v (algebraMap (𝓞 K) K (e₃₀ - e₁₀)) ≠ 0 := by
          rw [← hrew]; exact sub_ne_zero.mpr hne31_v
        refine (?_ : _ = fieldSquareClassOf (v.adicCompletion K) hfv_ne).trans
          (hunit_cv h31_not hns1 hfv_ne)
        rw [fieldSquareClassOf_eq_iff]; exact ⟨1, one_ne_zero, by rw [hrew]; ring⟩
      · have hrew : f_v (algebraMap (𝓞 K) K e₃₀) - f_v (algebraMap (𝓞 K) K e₂₀) =
            f_v (algebraMap (𝓞 K) K (e₃₀ - e₂₀)) := by simp [f_v, map_sub]
        have hfv_ne : f_v (algebraMap (𝓞 K) K (e₃₀ - e₂₀)) ≠ 0 := by
          rw [← hrew]; exact sub_ne_zero.mpr hne32_v
        refine (?_ : _ = fieldSquareClassOf (v.adicCompletion K) hfv_ne).trans
          (hunit_cv h32_not hns2 hfv_ne)
        rw [fieldSquareClassOf_eq_iff]; exact ⟨1, one_ne_zero, by rw [hrew]; ring⟩
    · have hx₀_1_not : x₀ - e₁₀ ∉ v.asIdeal := fun hm ↦ hx₀1 (by
        have : π_q (x₀ - e₁₀) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
        rw [map_sub] at this; exact sub_eq_zero.mp this)
      have hx₀_2_not : x₀ - e₂₀ ∉ v.asIdeal := fun hm ↦ hx₀2 (by
        have : π_q (x₀ - e₂₀) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
        rw [map_sub] at this; exact sub_eq_zero.mp this)
      have hx₀_3_not : x₀ - e₃₀ ∉ v.asIdeal := fun hm ↦ hx₀3 (by
        have : π_q (x₀ - e₃₀) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
        rw [map_sub] at this; exact sub_eq_zero.mp this)
      let rhs₀ : 𝓞 K := (x₀ - e₁₀) * (x₀ - e₂₀) * (x₀ - e₃₀)
      have hrhs₀_not : rhs₀ ∉ v.asIdeal :=
        v.isPrime.mul_notMem (v.isPrime.mul_notMem hx₀_1_not hx₀_2_not) hx₀_3_not
      obtain ⟨y_v, hy_v⟩ :=
        (isSquare_adicCompletion_iff_isSquare_quotient_of_two_notMem v h2_notMem hrhs₀_not).mpr
          hsq_rhs
      have hns_v : ((cubicTwoTorsionCurve (algebraMap (𝓞 K) K e₁₀)
          (algebraMap (𝓞 K) K e₂₀) (algebraMap (𝓞 K) K e₃₀)).toAffine.baseChange
          (v.adicCompletion K)).Nonsingular (f_v (algebraMap (𝓞 K) K x₀)) y_v := by
        rw [cubicTwoTorsionCurve_nonsingular_iff_alg h2_kv h₁₂ h₂₃ h₃₁, hy_v]
        dsimp [rhs₀, f_v]; simp only [map_mul, map_sub]
      refine ⟨algebraMap (𝓞 K) K x₀, y_v, hns_v, ?_⟩
      have hne01_v : f_v (algebraMap (𝓞 K) K x₀) ≠ f_v (algebraMap (𝓞 K) K e₁₀) := fun h ↦
        hx₀_1_not (by
          have : x₀ = e₁₀ := IsFractionRing.injective (𝓞 K) K (f_v.injective h)
          rw [this, sub_self]; exact v.asIdeal.zero_mem)
      have hne02_v : f_v (algebraMap (𝓞 K) K x₀) ≠ f_v (algebraMap (𝓞 K) K e₂₀) := fun h ↦
        hx₀_2_not (by
          have : x₀ = e₂₀ := IsFractionRing.injective (𝓞 K) K (f_v.injective h)
          rw [this, sub_self]; exact v.asIdeal.zero_mem)
      dsimp only [cubicClassicalKummer]
      rw [dite_eq_right_of_eq_false (eq_false hne01_v),
        dite_eq_right_of_eq_false (eq_false hne02_v)]
      apply Prod.ext
      · have hrew : f_v (algebraMap (𝓞 K) K x₀) - f_v (algebraMap (𝓞 K) K e₁₀) =
            f_v (algebraMap (𝓞 K) K (x₀ - e₁₀)) := by simp [f_v, map_sub]
        have hfv_ne : f_v (algebraMap (𝓞 K) K (x₀ - e₁₀)) ≠ 0 := by
          rw [← hrew]; exact sub_ne_zero.mpr hne01_v
        refine (?_ : _ = fieldSquareClassOf (v.adicCompletion K) hfv_ne).trans
          (hunit_cv hx₀_1_not hns1 hfv_ne)
        rw [fieldSquareClassOf_eq_iff]; exact ⟨1, one_ne_zero, by rw [hrew]; ring⟩
      · have hrew : f_v (algebraMap (𝓞 K) K x₀) - f_v (algebraMap (𝓞 K) K e₂₀) =
            f_v (algebraMap (𝓞 K) K (x₀ - e₂₀)) := by simp [f_v, map_sub]
        have hfv_ne : f_v (algebraMap (𝓞 K) K (x₀ - e₂₀)) ≠ 0 := by
          rw [← hrew]; exact sub_ne_zero.mpr hne02_v
        refine (?_ : _ = fieldSquareClassOf (v.adicCompletion K) hfv_ne).trans
          (hunit_cv hx₀_2_not hns2 hfv_ne)
        rw [fieldSquareClassOf_eq_iff]; exact ⟨1, one_ne_zero, by rw [hrew]; ring⟩

end GoodOddHenselLifting

/-! ## Section 3: Even-Class-Number `2`-Selmer Witness, Torsion Exclusion, and Equivalence -/

section EvenClassNumberTwoSelmerAndEquivalence

private def pointCoordX {K : Type} [Field K] {C : WeierstrassCurve K} :
    C.toAffine.Point → Option K
  | 0 => none
  | Point.some x _ _ => some x

private theorem exists_pointCoordX_of_curve_eq {K : Type} [Field K]
    {C₁ C₂ : WeierstrassCurve K} (h : C₁ = C₂) (P : C₂.toAffine.Point) :
    ∃ Q : C₁.toAffine.Point, pointCoordX Q = pointCoordX P := by
  subst h
  exact ⟨P, rfl⟩

private theorem cubicClassicalKummer_congr_roots {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a₁ a₂ a₃ b₁ b₂ b₃ : K} (h1 : a₁ = b₁) (h2 : a₂ = b₂) (h3 : a₃ = b₃)
    {ha₁₂ : a₁ ≠ a₂} {ha₂₃ : a₂ ≠ a₃} {ha₃₁ : a₃ ≠ a₁}
    {hb₁₂ : b₁ ≠ b₂} {hb₂₃ : b₂ ≠ b₃} {hb₃₁ : b₃ ≠ b₁}
    {x y : L}
    (ha : ((cubicTwoTorsionCurve a₁ a₂ a₃).toAffine.baseChange L).Nonsingular x y)
    (hb : ((cubicTwoTorsionCurve b₁ b₂ b₃).toAffine.baseChange L).Nonsingular x y) :
    cubicClassicalKummer ha₁₂ ha₂₃ ha₃₁ L (Point.some x y ha) =
      cubicClassicalKummer hb₁₂ hb₂₃ hb₃₁ L (Point.some x y hb) := by
  subst h1; subst h2; subst h3; rfl

/-- Realization of an even-valuation witness `a ∈ Kˣ` (locally a square at every real place and
at every principal prime ideal, with even valuation at every finite prime ideal) as a `2`-Selmer
element `s_a ∈ cubicNumberFieldTwoSelmer` on `cubicTwistKCurve K d` (`d = 1` or `d` inert). -/
theorem mem_cubicNumberFieldTwoSelmer_of_even_val_principal_prime_local_square
    {K : Type} [Field K] [NumberField K]
    (h2 : IsInertPrimeInNumberField K 2)
    (h3 : IsInertPrimeInNumberField K 3)
    {d : ℕ} (hd_pos : 0 < d)
    (hd_inert : d = 1 ∨ IsInertPrimeInNumberField K d)
    {a : K} (ha_ne : a ≠ 0)
    (ha_inf : ∀ w : InfinitePlace K, IsSquare (algebraMap K w.Completion a))
    (ha_prin : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal.IsPrincipal →
      IsSquare (algebraMap K (v.adicCompletion K) a))
    (ha_even : ∀ v : HeightOneSpectrum (𝓞 K), ∃ k : ℤ, v.valuation K a = WithZero.exp (2 * k)) :
    (cubicGlobalCohomologyEquiv
      (cubicTwistKCurve_roots_distinct (K := K) hd_pos).1
      (cubicTwistKCurve_roots_distinct (K := K) hd_pos).2.1
      (cubicTwistKCurve_roots_distinct (K := K) hd_pos).2.2).symm
      (fieldSquareClassOf K ha_ne, fieldSquareClassOf K ha_ne) ∈
      cubicNumberFieldTwoSelmer
        (cubicTwistKCurve_roots_distinct (K := K) hd_pos).1
        (cubicTwistKCurve_roots_distinct (K := K) hd_pos).2.1
        (cubicTwistKCurve_roots_distinct (K := K) hd_pos).2.2 := by
  let h_dist := cubicTwistKCurve_roots_distinct (K := K) hd_pos
  have h₁₂ := h_dist.1
  have h₂₃ := h_dist.2.1
  have h₃₁ := h_dist.2.2
  let W := cubicTwistKCurve K d
  let s_a := (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁).symm
    (fieldSquareClassOf K ha_ne, fieldSquareClassOf K ha_ne)
  have hs_a_eq : cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s_a =
      (fieldSquareClassOf K ha_ne, fieldSquareClassOf K ha_ne) :=
    AddEquiv.apply_symm_apply _ _
  intro pl
  have hres_eq := cubicLocalCohomologyEquiv_res h₁₂ h₂₃ h₃₁ pl s_a
  rw [hs_a_eq] at hres_eq
  rcases pl with w | v
  · obtain ⟨r_w, hr_w⟩ := ha_inf w
    have hc_w0' : mapFieldSquareClassHom (algebraMap K w.Completion)
        (fieldSquareClassOf K ha_ne) = 0 := by
      rw [mapFieldSquareClassHom_of, fieldSquareClassOf_eq_zero_iff]
      exact ⟨r_w, by rw [sq]; exact hr_w.symm⟩
    have hc_w0 : mapFieldSquareClassHom (algebraMap K (numberFieldCompletion K (.inl w)))
        (fieldSquareClassOf K ha_ne) = 0 := hc_w0'
    rw [hc_w0] at hres_eq
    have hs_loc0 : numberFieldResTorsionCohomologyHom W 2 (.inl w) s_a = 0 :=
      (cubicLocalCohomologyEquiv h₁₂ h₂₃ h₃₁ (.inl w)).injective
        (hres_eq.trans (map_zero _).symm)
    rw [hs_loc0]
    exact ⟨0, map_zero _⟩
  · by_cases hv_prin : v.asIdeal.IsPrincipal
    · obtain ⟨r_v, hr_v⟩ := ha_prin v hv_prin
      have hc_v0' : mapFieldSquareClassHom (algebraMap K (v.adicCompletion K))
          (fieldSquareClassOf K ha_ne) = 0 := by
        rw [mapFieldSquareClassHom_of, fieldSquareClassOf_eq_zero_iff]
        exact ⟨r_v, by rw [sq]; exact hr_v.symm⟩
      have hc_v0 : mapFieldSquareClassHom (algebraMap K (numberFieldCompletion K (.inr v)))
          (fieldSquareClassOf K ha_ne) = 0 := hc_v0'
      rw [hc_v0] at hres_eq
      have hs_loc0 : numberFieldResTorsionCohomologyHom W 2 (.inr v) s_a = 0 :=
        (cubicLocalCohomologyEquiv h₁₂ h₂₃ h₃₁ (.inr v)).injective
          (hres_eq.trans (map_zero _).symm)
      rw [hs_loc0]
      exact ⟨0, map_zero _⟩
    · have hv_ne_inert : ∀ (ℓ : ℕ) (hℓ : IsInertPrimeInNumberField K ℓ),
          ((ℓ : ℕ) : 𝓞 K) ∉ v.asIdeal := by
        intro ℓ hℓ hmem
        apply hv_prin
        let v_ℓ := inertHeightOneSpectrum K ℓ hℓ
        have hle : v_ℓ.asIdeal ≤ v.asIdeal := by
          rw [inertHeightOneSpectrum_asIdeal ℓ hℓ, Ideal.span_le, Set.singleton_subset_iff]
          exact hmem
        have hEq : v_ℓ.asIdeal = v.asIdeal :=
          (v_ℓ.isMaximal.eq_of_le v.isPrime.ne_top hle)
        rw [← hEq]
        exact inertHeightOneSpectrum_isPrincipal ℓ hℓ
      have h2_notMem : (2 : 𝓞 K) ∉ v.asIdeal := by
        simpa using hv_ne_inert 2 h2
      have h3_notMem : (3 : 𝓞 K) ∉ v.asIdeal := by
        simpa using hv_ne_inert 3 h3
      have hd_notMem : (d : 𝓞 K) ∉ v.asIdeal := by
        rcases hd_inert with rfl | hd_in
        · intro h1m
          exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal (by simpa using h1m) isUnit_one)
        · exact hv_ne_inert d hd_in
      let e₁₀ : 𝓞 K := -2 * (d : 𝓞 K)
      let e₂₀ : 𝓞 K := (d : 𝓞 K)
      let e₃₀ : 𝓞 K := 2 * (d : 𝓞 K)
      have he₁_coe : algebraMap (𝓞 K) K e₁₀ = -2 * (d : K) := by
        dsimp [e₁₀]; rw [map_mul, map_neg, map_ofNat, map_natCast]
      have he₂_coe : algebraMap (𝓞 K) K e₂₀ = (d : K) := by
        dsimp [e₂₀]; rw [map_natCast]
      have he₃_coe : algebraMap (𝓞 K) K e₃₀ = 2 * (d : K) := by
        dsimp [e₃₀]; rw [map_mul, map_ofNat, map_natCast]
      have h12_not : e₁₀ - e₂₀ ∉ v.asIdeal := by
        have : e₁₀ - e₂₀ = -(3 : 𝓞 K) * (d : 𝓞 K) := by dsimp [e₁₀, e₂₀]; ring
        rw [this]
        exact v.isPrime.mul_notMem (fun hm ↦ h3_notMem (by simpa using v.asIdeal.neg_mem hm))
          hd_notMem
      have h23_not : e₂₀ - e₃₀ ∉ v.asIdeal := by
        have : e₂₀ - e₃₀ = -(d : 𝓞 K) := by dsimp [e₂₀, e₃₀]; ring
        rw [this]; exact fun hm ↦ hd_notMem (by simpa using v.asIdeal.neg_mem hm)
      have h31_not : e₃₀ - e₁₀ ∉ v.asIdeal := by
        have : e₃₀ - e₁₀ = (2 : 𝓞 K) * ((2 : 𝓞 K) * (d : 𝓞 K)) := by dsimp [e₃₀, e₁₀]; ring
        rw [this]
        exact v.isPrime.mul_notMem h2_notMem (v.isPrime.mul_notMem h2_notMem hd_notMem)
      have h₁₂' : algebraMap (𝓞 K) K e₁₀ ≠ algebraMap (𝓞 K) K e₂₀ := by
        rwa [he₁_coe, he₂_coe]
      have h₂₃' : algebraMap (𝓞 K) K e₂₀ ≠ algebraMap (𝓞 K) K e₃₀ := by
        rwa [he₂_coe, he₃_coe]
      have h₃₁' : algebraMap (𝓞 K) K e₃₀ ≠ algebraMap (𝓞 K) K e₁₀ := by
        rwa [he₃_coe, he₁_coe]
      rcases exists_good_odd_localPoint_matching_diag_squareClass v h2_notMem
        h12_not h23_not h31_not (h₁₂ := h₁₂') (h₂₃ := h₂₃') (h₃₁ := h₃₁') ha_ne (ha_even v) with
        hc0 | ⟨x_K, y_v, h_v₀, hkum_v₀⟩
      · have hmap_eq : mapFieldSquareClassHom (algebraMap K (numberFieldCompletion K (.inr v)))
            (fieldSquareClassOf K ha_ne) = 0 := by
          change mapFieldSquareClassHom (algebraMap K (v.adicCompletion K))
            (fieldSquareClassOf K ha_ne) = 0
          rw [mapFieldSquareClassHom_of]; exact hc0
        rw [hmap_eq] at hres_eq
        have hs_loc0 : numberFieldResTorsionCohomologyHom W 2 (.inr v) s_a = 0 :=
          (cubicLocalCohomologyEquiv h₁₂ h₂₃ h₃₁ (.inr v)).injective
            (hres_eq.trans (map_zero _).symm)
        rw [hs_loc0]
        exact ⟨0, map_zero _⟩
      · have hW_coe : cubicTwoTorsionCurve (algebraMap (𝓞 K) K e₁₀)
            (algebraMap (𝓞 K) K e₂₀) (algebraMap (𝓞 K) K e₃₀) = W := by
          dsimp [W, cubicTwistKCurve]; rw [he₁_coe, he₂_coe, he₃_coe]
        have h_v : (W.toAffine.baseChange (numberFieldCompletion K (.inr v))).Nonsingular
            (algebraMap K (numberFieldCompletion K (.inr v)) x_K) y_v := by
          change (W.toAffine.baseChange (v.adicCompletion K)).Nonsingular _ _
          rwa [← hW_coe]
        obtain ⟨P_alg, hP_match⟩ :=
          exists_invariant_algPoint_of_rational_x_localPoint h₁₂ h₂₃ h₃₁ (.inr v) x_K y_v h_v
        refine ⟨P_alg, ?_⟩
        apply (cubicLocalCohomologyEquiv h₁₂ h₂₃ h₃₁ (.inr v)).injective
        rw [hres_eq]
        let f_v := algebraMap K (numberFieldCompletion K (.inr v))
        have habs := cubicResCohomologyEquiv_abstractKummer h₁₂ h₂₃ h₃₁
          (numberFieldCompletion K (.inr v))
          (Field.absoluteGaloisGroup.map f_v)
          (algClosureMapOfRingHom f_v)
          (algClosureMapOfRingHom_comm_algebraMap f_v)
          (algClosureMapOfRingHom_comm_galois f_v)
          (Point.some (f_v x_K) y_v h_v) P_alg hP_match
        refine habs.trans ?_
        have h_v_adic : (W.toAffine.baseChange (v.adicCompletion K)).Nonsingular
            (algebraMap K (v.adicCompletion K) x_K) y_v := h_v
        have hkum_adic :
            cubicClassicalKummer h₁₂ h₂₃ h₃₁ (v.adicCompletion K)
              (Point.some (algebraMap K (v.adicCompletion K) x_K) y_v h_v_adic) =
            (mapFieldSquareClassHom (algebraMap K (v.adicCompletion K))
              (fieldSquareClassOf K ha_ne),
             mapFieldSquareClassHom (algebraMap K (v.adicCompletion K))
              (fieldSquareClassOf K ha_ne)) := by
          rw [mapFieldSquareClassHom_of]
          exact (cubicClassicalKummer_congr_roots he₁_coe.symm he₂_coe.symm he₃_coe.symm
            h_v_adic h_v₀).trans hkum_v₀
        exact hkum_adic

/-- Odd-valuation square-class obstruction: no `a : K` (`a ≠ 0`) with even valuation at `v` can
lie in the same `FieldSquareClass K` as `b : K` (`b ≠ 0`) of valuation `WithZero.exp (-1 : ℤ)`. -/
private theorem not_fieldSquareClassOf_eq_of_even_and_exp_neg_one
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {a b : K} (ha_ne : a ≠ 0) (hb_ne : b ≠ 0)
    (ha_even : ∃ k : ℤ, v.valuation K a = WithZero.exp (2 * k))
    (hb_odd : v.valuation K b = WithZero.exp (-1 : ℤ)) :
    fieldSquareClassOf K hb_ne ≠ fieldSquareClassOf K ha_ne := by
  intro hEq
  obtain ⟨r, hr_ne, hba⟩ := (fieldSquareClassOf_eq_iff hb_ne ha_ne).mp hEq
  obtain ⟨k, hk⟩ := ha_even
  have hvr_ne : v.valuation K r ≠ 0 := (Valuation.ne_zero_iff _).mpr hr_ne
  let m : ℤ := WithZero.log (v.valuation K r)
  have hvr : v.valuation K r = WithZero.exp m := (WithZero.exp_log hvr_ne).symm
  have hv_eq := congrArg (v.valuation K) hba
  rw [hb_odd, Valuation.map_mul, hk, Valuation.map_pow, hvr,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul] at hv_eq
  have := WithZero.exp_injective hv_eq
  omega

private theorem nat_card_isOfFinAddOrder_eq_numberFieldTorsionCard
    {K : Type} [Field K] (d : DecidableEq K) (W : WeierstrassCurve K) :
    Nat.card {Q : W.toAffine.Point //
      @IsOfFinAddOrder W.toAffine.Point (@Point.instAddCommGroup K _ W.toAffine d).toAddMonoid Q} =
    numberFieldTorsionCard W := by
  unfold numberFieldTorsionCard
  rw [Subsingleton.elim d _]

set_option linter.style.haveILetI false in
/-- **Section 3A (`x024Curve_twoDescent_iff_odd_classNumber`)**:
When `2` and `3` are inert in `K_p = CyclicCubicField p` (`p` prime, `p % 3 = 1`),
`¬ (2 ∣ NumberField.classNumber K_p)` is equivalent to
`(∀ P : E_p.toAffine.Point, IsOfFinAddOrder P) ∧ Subsingleton (numberFieldShaPrimary E_p 2)`
for `E_p = x024Curve.baseChange K_p`. -/
theorem x024Curve_twoDescent_iff_odd_classNumber
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (h2 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (h3 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 3) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let E_p := x024Curve.baseChange (CyclicCubicField p)
    ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p)) ↔
      ((∀ P : E_p.toAffine.Point, IsOfFinAddOrder P) ∧
       Subsingleton (numberFieldShaPrimary E_p 2)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  let E_p := x024Curve.baseChange K
  constructor
  · exact x024Curve_rank_zero_and_shaTwo_of_odd_classNumber p hp3 h2 h3
  · rintro ⟨hrk_orig, hsha_orig⟩ heven
    obtain ⟨hfin_tors, hcard_tors⟩ := numberFieldTorsionCard_x024Curve_cyclicCubic p hp3 h2 h3
    let e_all : E_p.toAffine.Point ≃ {Q : E_p.toAffine.Point // IsOfFinAddOrder Q} :=
      { toFun := fun Q ↦ ⟨Q, hrk_orig Q⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have _ : Finite E_p.toAffine.Point := @Finite.of_equiv _ _ hfin_tors e_all.symm
    letI : Fintype E_p.toAffine.Point := Fintype.ofFinite E_p.toAffine.Point
    have hcard_Ep : Fintype.card E_p.toAffine.Point = 8 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr e_all,
        nat_card_isOfFinAddOrder_eq_numberFieldTorsionCard _ E_p]
      exact hcard_tors
    let d_orig : DecidableEq K := inferInstance
    letI : DecidableEq K := Classical.decEq K
    have hns_Ep : ∀ x y : K, y ^ 2 = (x + 2) * (x - 1) * (x - 2) → E_p.toAffine.Nonsingular x y := by
      intro x y hxy
      refine (E_p.toAffine.equation_iff_nonsingular).mp ?_
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [E_p, x024Curve, cubicTwoTorsionCurve,
        WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
        map_zero, map_neg, map_add, map_mul, map_ofNat, map_one]
      linear_combination hxy
    let g8 : Fin 8 → E_p.toAffine.Point
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => Point.some (-2) 0 (hns_Ep _ _ (by ring))
      | ⟨2, _⟩ => Point.some 1 0 (hns_Ep _ _ (by ring))
      | ⟨3, _⟩ => Point.some 2 0 (hns_Ep _ _ (by ring))
      | ⟨4, _⟩ => Point.some 0 2 (hns_Ep _ _ (by ring))
      | ⟨5, _⟩ => Point.some 0 (-2) (hns_Ep _ _ (by ring))
      | ⟨6, _⟩ => Point.some 4 6 (hns_Ep _ _ (by ring))
      | ⟨7, _⟩ => Point.some 4 (-6) (hns_Ep _ _ (by ring))
    let w₀ : InfinitePlace K := Classical.arbitrary _
    obtain ⟨emb_R, -⟩ : ∃ f : K →+* ℝ, True :=
      ⟨w₀.embedding_of_isReal ((isTotallyReal_cyclicCubicField p hp3).isReal w₀), trivial⟩
    let optPairR : E_p.toAffine.Point → Option (ℝ × ℝ)
      | 0 => none
      | Point.some x y _ => some (emb_R x, emb_R y)
    let pair8 : Fin 8 → Option (ℝ × ℝ)
      | ⟨0, _⟩ => none
      | ⟨1, _⟩ => some (-2, 0)
      | ⟨2, _⟩ => some (1, 0)
      | ⟨3, _⟩ => some (2, 0)
      | ⟨4, _⟩ => some (0, 2)
      | ⟨5, _⟩ => some (0, -2)
      | ⟨6, _⟩ => some (4, 6)
      | ⟨7, _⟩ => some (4, -6)
    have hpair8 : ∀ i : Fin 8, optPairR (g8 i) = pair8 i := by
      intro i
      fin_cases i <;>
        (dsimp only [g8, optPairR, pair8];
          try simp only [RingHom.map_zero, RingHom.map_one, emb_R.map_neg, map_ofNat])
    have hg8_inj : Function.Injective g8 := by
      intro i j hij
      have hval : pair8 i = pair8 j := by rw [← hpair8 i, ← hpair8 j, hij]
      clear * - hval
      fin_cases i <;> fin_cases j <;> dsimp [pair8] at hval
      all_goals try rfl
      all_goals try (cases hval)
      all_goals (exfalso; injection hval with hp_eq; injection hp_eq with hx hy; (try norm_num at hx); (try norm_num at hy))
    have hg8_surj : Function.Surjective g8 :=
      ((Fintype.bijective_iff_injective_and_card g8).mpr
        ⟨hg8_inj, by rw [Fintype.card_fin, hcard_Ep]⟩).2
    have hcoord_Ep : ∀ Q : E_p.toAffine.Point,
        pointCoordX Q = none ∨ pointCoordX Q = some (-2 : K) ∨
          pointCoordX Q = some (1 : K) ∨ pointCoordX Q = some (2 : K) ∨
          pointCoordX Q = some (0 : K) ∨ pointCoordX Q = some (4 : K) := by
      intro Q
      obtain ⟨i, rfl⟩ := hg8_surj Q
      fin_cases i <;> simp [g8, pointCoordX]
    let W := cubicTwistKCurve K 1
    have hW_eq : E_p = W := x024Curve_baseChange_eq_cubicTwistKCurve K
    obtain ⟨_, hsha_W⟩ :=
      rank_zero_and_shaPrimary_of_eq d_orig (Classical.decEq K) hW_eq.symm hrk_orig hsha_orig
    obtain ⟨h₁₂, h₂₃, h₃₁⟩ := cubicTwistKCurve_roots_distinct (K := K) one_pos
    obtain ⟨a, ha_ne, ha_not_sq, ha_inf, ha_prin, ha_even⟩ :=
      exists_even_val_principal_prime_local_square_nonSquare_of_even_classNumber p hp3 heven
    let s_a := (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁).symm
      (fieldSquareClassOf K ha_ne, fieldSquareClassOf K ha_ne)
    have hs_a_sel : s_a ∈ cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ :=
      mem_cubicNumberFieldTwoSelmer_of_even_val_principal_prime_local_square h2 h3 one_pos
        (Or.inl rfl) ha_ne ha_inf ha_prin ha_even
    have h2s_a : (2 : ℕ) • s_a = 0 := by
      apply (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁).injective
      rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply, Prod.smul_mk]
      simp only [two_nsmul_fieldSquareClass]
      rfl
    let z_sha : numberFieldTateShafarevich W :=
      ⟨numberFieldGlobalTorsionInclCohomologyHom W 2 s_a,
        (mem_cubicNumberFieldTwoSelmer_iff_mem_tateShafarevich h₁₂ h₂₃ h₃₁ s_a).mp hs_a_sel⟩
    have hz_2 : (2 ^ 1) • z_sha = 0 := by
      apply Subtype.ext
      change (2 : ℕ) • numberFieldGlobalTorsionInclCohomologyHom W 2 s_a = 0
      rw [← map_nsmul, h2s_a, map_zero]
    have hz_zero : z_sha = 0 :=
      congrArg Subtype.val (Subsingleton.elim (⟨z_sha, 1, hz_2⟩ : numberFieldShaPrimary W 2) 0)
    obtain ⟨P, hP_kum⟩ :=
      (mem_range_cubicGlobalTwoKummerHom_iff h₁₂ h₂₃ h₃₁ s_a).mpr (congrArg Subtype.val hz_zero)
    have hc₁_P : (cubicClassicalKummer h₁₂ h₂₃ h₃₁ K (fieldBaseChangePointEquiv W P)).1 =
        fieldSquareClassOf K ha_ne := by
      have h1 := congrArg (fun t ↦ (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ t).1) hP_kum
      rw [cubicGlobalCohomologyEquiv_globalKummerHom, AddEquiv.apply_symm_apply] at h1
      exact h1
    obtain ⟨Q_Ep, hQ_coord⟩ := exists_pointCoordX_of_curve_eq hW_eq P
    let v₂ := inertHeightOneSpectrum K 2 h2
    let v₃ := inertHeightOneSpectrum K 3 h3
    have hv₂_2 : v₂.valuation K (2 : K) = WithZero.exp (-1 : ℤ) :=
      valuation_inertHeightOneSpectrum_self 2 h2
    have hv₃_3 : v₃.valuation K (3 : K) = WithZero.exp (-1 : ℤ) :=
      valuation_inertHeightOneSpectrum_self 3 h3
    have hv₂_3_1 : v₂.valuation K (3 : K) = 1 := by
      have hv2_ne_v3 : v₂ ≠ v₃ := fun hEq ↦ by
        have h1 : (FinPlace.resPrime v₂ : ℕ) = 2 := resPrime_inertHeightOneSpectrum 2 h2
        have h2' : (FinPlace.resPrime v₃ : ℕ) = 3 := resPrime_inertHeightOneSpectrum 3 h3
        rw [hEq] at h1; omega
      simpa using valuation_natCast_eq_one_of_ne_inertHeightOneSpectrum h3 hv2_ne_v3
    have hv₂_6 : v₂.valuation K (6 : K) = WithZero.exp (-1 : ℤ) := by
      have : (6 : K) = (2 : K) * (3 : K) := by norm_num
      rw [this, Valuation.map_mul, hv₂_2, hv₂_3_1, mul_one]
    have hP_coord_cases := hcoord_Ep Q_Ep
    rw [hQ_coord] at hP_coord_cases
    rcases P with _ | ⟨x_P, y_P, h_P⟩
    · obtain ⟨r, hr⟩ := (fieldSquareClassOf_eq_zero_iff _).mp hc₁_P.symm
      exact ha_not_sq ⟨r, by rw [← sq]; exact hr.symm⟩
    · have hbase_some : ∃ h_b, fieldBaseChangePointEquiv W (Point.some x_P y_P h_P) =
          Point.some x_P y_P h_b := ⟨_, rfl⟩
      obtain ⟨h_b, hfb⟩ := hbase_some
      rw [hfb] at hc₁_P
      dsimp [pointCoordX] at hP_coord_cases
      rcases hP_coord_cases with hno | hx_m2 | hx_1 | hx_2 | hx_0 | hx_4
      · cases hno
      · injection hx_m2 with hxv
        have hxe₁ : x_P = algebraMap K K (-2 * ((1 : ℕ) : K)) := by
          change x_P = -2 * ((1 : ℕ) : K); rw [hxv]; norm_num
        dsimp only [cubicClassicalKummer] at hc₁_P
        rw [dite_eq_left_of_eq_true (eq_true hxe₁)] at hc₁_P
        dsimp only at hc₁_P
        have h3_ne : (3 : K) ≠ 0 := by norm_num
        have hc3 : fieldSquareClassOf K h3_ne = fieldSquareClassOf K ha_ne := by
          refine (?_ : fieldSquareClassOf K h3_ne = _).trans hc₁_P
          rw [fieldSquareClassOf_eq_iff]; refine ⟨1 / 2, by norm_num, ?_⟩
          change (3 : K) = (-2 * ((1 : ℕ) : K) - ((1 : ℕ) : K)) *
            (-2 * ((1 : ℕ) : K) - 2 * ((1 : ℕ) : K)) * (1 / 2 : K) ^ 2
          norm_num
        exact not_fieldSquareClassOf_eq_of_even_and_exp_neg_one v₃ ha_ne h3_ne
          (ha_even v₃) hv₃_3 hc3
      · injection hx_1 with hxv
        have hne1 : x_P ≠ algebraMap K K (-2 * ((1 : ℕ) : K)) := by
          change x_P ≠ -2 * ((1 : ℕ) : K); rw [hxv]; norm_num
        have hxe₂ : x_P = algebraMap K K ((1 : ℕ) : K) := by
          change x_P = ((1 : ℕ) : K); rw [hxv]; norm_num
        dsimp only [cubicClassicalKummer] at hc₁_P
        rw [dite_eq_right_of_eq_false (eq_false hne1),
          dite_eq_left_of_eq_true (eq_true hxe₂)] at hc₁_P
        dsimp only at hc₁_P
        have h3_ne : (3 : K) ≠ 0 := by norm_num
        have hc3 : fieldSquareClassOf K h3_ne = fieldSquareClassOf K ha_ne := by
          refine (?_ : fieldSquareClassOf K h3_ne = _).trans hc₁_P
          rw [fieldSquareClassOf_eq_iff]; refine ⟨1, one_ne_zero, ?_⟩
          change (3 : K) = (((1 : ℕ) : K) - -2 * ((1 : ℕ) : K)) * 1 ^ 2
          norm_num
        exact not_fieldSquareClassOf_eq_of_even_and_exp_neg_one v₃ ha_ne h3_ne
          (ha_even v₃) hv₃_3 hc3
      · injection hx_2 with hxv
        have hne1 : x_P ≠ algebraMap K K (-2 * ((1 : ℕ) : K)) := by
          change x_P ≠ -2 * ((1 : ℕ) : K); rw [hxv]; norm_num
        have hne2 : x_P ≠ algebraMap K K ((1 : ℕ) : K) := by
          change x_P ≠ ((1 : ℕ) : K); rw [hxv]; norm_num
        dsimp only [cubicClassicalKummer] at hc₁_P
        rw [dite_eq_right_of_eq_false (eq_false hne1),
          dite_eq_right_of_eq_false (eq_false hne2)] at hc₁_P
        dsimp only at hc₁_P
        have hc0 : fieldSquareClassOf K ha_ne = 0 := by
          rw [← hc₁_P, fieldSquareClassOf_eq_zero_iff]
          refine ⟨2, ?_⟩
          change (2 : K) ^ 2 = x_P - -2 * ((1 : ℕ) : K)
          rw [hxv]; norm_num
        obtain ⟨r, hr⟩ := (fieldSquareClassOf_eq_zero_iff _).mp hc0
        exact ha_not_sq ⟨r, by rw [← sq]; exact hr.symm⟩
      · injection hx_0 with hxv
        have hne1 : x_P ≠ algebraMap K K (-2 * ((1 : ℕ) : K)) := by
          change x_P ≠ -2 * ((1 : ℕ) : K); rw [hxv]; norm_num
        have hne2 : x_P ≠ algebraMap K K ((1 : ℕ) : K) := by
          change x_P ≠ ((1 : ℕ) : K); rw [hxv]; norm_num
        dsimp only [cubicClassicalKummer] at hc₁_P
        rw [dite_eq_right_of_eq_false (eq_false hne1),
          dite_eq_right_of_eq_false (eq_false hne2)] at hc₁_P
        dsimp only at hc₁_P
        have h2_ne : (2 : K) ≠ 0 := two_ne_zero
        have hc2 : fieldSquareClassOf K h2_ne = fieldSquareClassOf K ha_ne := by
          refine (?_ : fieldSquareClassOf K h2_ne = _).trans hc₁_P
          rw [fieldSquareClassOf_eq_iff]; refine ⟨1, one_ne_zero, ?_⟩
          change (2 : K) = (x_P - -2 * ((1 : ℕ) : K)) * 1 ^ 2
          rw [hxv]; norm_num
        exact not_fieldSquareClassOf_eq_of_even_and_exp_neg_one v₂ ha_ne h2_ne
          (ha_even v₂) hv₂_2 hc2
      · injection hx_4 with hxv
        have hne1 : x_P ≠ algebraMap K K (-2 * ((1 : ℕ) : K)) := by
          change x_P ≠ -2 * ((1 : ℕ) : K); rw [hxv]; norm_num
        have hne2 : x_P ≠ algebraMap K K ((1 : ℕ) : K) := by
          change x_P ≠ ((1 : ℕ) : K); rw [hxv]; norm_num
        dsimp only [cubicClassicalKummer] at hc₁_P
        rw [dite_eq_right_of_eq_false (eq_false hne1),
          dite_eq_right_of_eq_false (eq_false hne2)] at hc₁_P
        dsimp only at hc₁_P
        have h6_ne : (6 : K) ≠ 0 := by norm_num
        have hc6 : fieldSquareClassOf K h6_ne = fieldSquareClassOf K ha_ne := by
          refine (?_ : fieldSquareClassOf K h6_ne = _).trans hc₁_P
          rw [fieldSquareClassOf_eq_iff]; refine ⟨1, one_ne_zero, ?_⟩
          change (6 : K) = (x_P - -2 * ((1 : ℕ) : K)) * 1 ^ 2
          rw [hxv]; norm_num
        exact not_fieldSquareClassOf_eq_of_even_and_exp_neg_one v₂ ha_ne h6_ne
          (ha_even v₂) hv₂_6 hc6

set_option linter.style.haveILetI false in
/-- **Section 3B (`x024Twist_twoDescent_iff_odd_classNumber`)**:
When `2`, `3`, and `q` (`q` prime, `q % 24 = 5`) are inert in `K_p = CyclicCubicField p`
(`p` prime, `p % 3 = 1`), `¬ (2 ∣ NumberField.classNumber K_p)` is equivalent to
`(∀ P : E_{p, q}.toAffine.Point, IsOfFinAddOrder P) ∧ Subsingleton (numberFieldShaPrimary E_{p, q} 2)`
for `E_{p, q} = (x024Twist q).baseChange K_p`. -/
theorem x024Twist_twoDescent_iff_odd_classNumber
    (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] (hp3 : p % 3 = 1) (hq24 : q % 24 = 5)
    (h2 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (h3 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 3)
    (hq_inert : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) q) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let E_pq := (x024Twist q).baseChange (CyclicCubicField p)
    ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p)) ↔
      ((∀ P : E_pq.toAffine.Point, IsOfFinAddOrder P) ∧
       Subsingleton (numberFieldShaPrimary E_pq 2)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  let E_pq := (x024Twist q).baseChange K
  constructor
  · exact x024Twist_rank_zero_and_shaTwo_of_odd_classNumber p q hp3 hq24 h2 h3 hq_inert
  · rintro ⟨hrk_orig, hsha_orig⟩ heven
    have hq_pos : 0 < q := by omega
    have hq_ne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    obtain ⟨hfin_tors, hcard_tors⟩ := numberFieldTorsionCard_x024Twist_cyclicCubic p q hp3 hq24 h2
    let e_all : E_pq.toAffine.Point ≃ {Q : E_pq.toAffine.Point // IsOfFinAddOrder Q} :=
      { toFun := fun Q ↦ ⟨Q, hrk_orig Q⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have _ : Finite E_pq.toAffine.Point := @Finite.of_equiv _ _ hfin_tors e_all.symm
    letI : Fintype E_pq.toAffine.Point := Fintype.ofFinite E_pq.toAffine.Point
    have hcard_Epq : Fintype.card E_pq.toAffine.Point = 4 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr e_all,
        nat_card_isOfFinAddOrder_eq_numberFieldTorsionCard _ E_pq]
      exact hcard_tors
    let d_orig : DecidableEq K := inferInstance
    letI : DecidableEq K := Classical.decEq K
    have hns_Epq : ∀ e : K, (e = -2 * (q : K) ∨ e = (q : K) ∨ e = 2 * (q : K)) →
        E_pq.toAffine.Nonsingular e 0 := by
      intro e he
      refine (E_pq.toAffine.equation_iff_nonsingular).mp ?_
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [E_pq, x024Twist, cubicTwoTorsionCurve,
        WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
        map_zero, map_neg, map_add, map_mul, map_ofNat, map_natCast]
      rcases he with rfl | rfl | rfl <;> ring
    let g4 : Fin 4 → E_pq.toAffine.Point
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => Point.some (-2 * (q : K)) 0 (hns_Epq _ (Or.inl rfl))
      | ⟨2, _⟩ => Point.some (q : K) 0 (hns_Epq _ (Or.inr (Or.inl rfl)))
      | ⟨3, _⟩ => Point.some (2 * (q : K)) 0 (hns_Epq _ (Or.inr (Or.inr rfl)))
    have hg4_inj : Function.Injective g4 := by
      intro i j hij
      have hval := congrArg pointCoordX hij
      fin_cases i <;> fin_cases j <;> dsimp [g4, pointCoordX] at hval
      all_goals try rfl
      all_goals try (cases hval)
      all_goals (exfalso; injection hval with hx)
      · exact hq_ne (by linear_combination -(1 / 3 : K) * hx)
      · exact hq_ne (by linear_combination -(1 / 4 : K) * hx)
      · exact hq_ne (by linear_combination (1 / 3 : K) * hx)
      · exact hq_ne (by linear_combination -hx)
      · exact hq_ne (by linear_combination (1 / 4 : K) * hx)
      · exact hq_ne (by linear_combination hx)
    have hg4_surj : Function.Surjective g4 :=
      ((Fintype.bijective_iff_injective_and_card g4).mpr
        ⟨hg4_inj, by rw [Fintype.card_fin, hcard_Epq]⟩).2
    have hcoord_Epq : ∀ Q : E_pq.toAffine.Point,
        pointCoordX Q = none ∨ pointCoordX Q = some (-2 * (q : K)) ∨
          pointCoordX Q = some (q : K) ∨ pointCoordX Q = some (2 * (q : K)) := by
      intro Q
      obtain ⟨i, rfl⟩ := hg4_surj Q
      fin_cases i <;> simp [g4, pointCoordX]
    let W := cubicTwistKCurve K q
    have hW_eq : E_pq = W := x024Twist_baseChange_eq_cubicTwistKCurve K q
    obtain ⟨_, hsha_W⟩ :=
      rank_zero_and_shaPrimary_of_eq d_orig (Classical.decEq K) hW_eq.symm hrk_orig hsha_orig
    obtain ⟨h₁₂, h₂₃, h₃₁⟩ := cubicTwistKCurve_roots_distinct (K := K) hq_pos
    obtain ⟨a, ha_ne, ha_not_sq, ha_inf, ha_prin, ha_even⟩ :=
      exists_even_val_principal_prime_local_square_nonSquare_of_even_classNumber p hp3 heven
    let s_a := (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁).symm
      (fieldSquareClassOf K ha_ne, fieldSquareClassOf K ha_ne)
    have hs_a_sel : s_a ∈ cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ :=
      mem_cubicNumberFieldTwoSelmer_of_even_val_principal_prime_local_square h2 h3 hq_pos
        (Or.inr hq_inert) ha_ne ha_inf ha_prin ha_even
    have h2s_a : (2 : ℕ) • s_a = 0 := by
      apply (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁).injective
      rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply, Prod.smul_mk]
      simp only [two_nsmul_fieldSquareClass]
      rfl
    let z_sha : numberFieldTateShafarevich W :=
      ⟨numberFieldGlobalTorsionInclCohomologyHom W 2 s_a,
        (mem_cubicNumberFieldTwoSelmer_iff_mem_tateShafarevich h₁₂ h₂₃ h₃₁ s_a).mp hs_a_sel⟩
    have hz_2 : (2 ^ 1) • z_sha = 0 := by
      apply Subtype.ext
      change (2 : ℕ) • numberFieldGlobalTorsionInclCohomologyHom W 2 s_a = 0
      rw [← map_nsmul, h2s_a, map_zero]
    have hz_zero : z_sha = 0 :=
      congrArg Subtype.val (Subsingleton.elim (⟨z_sha, 1, hz_2⟩ : numberFieldShaPrimary W 2) 0)
    obtain ⟨P, hP_kum⟩ :=
      (mem_range_cubicGlobalTwoKummerHom_iff h₁₂ h₂₃ h₃₁ s_a).mpr (congrArg Subtype.val hz_zero)
    have hc₁_P : (cubicClassicalKummer h₁₂ h₂₃ h₃₁ K (fieldBaseChangePointEquiv W P)).1 =
        fieldSquareClassOf K ha_ne := by
      have h1 := congrArg (fun t ↦ (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ t).1) hP_kum
      rw [cubicGlobalCohomologyEquiv_globalKummerHom, AddEquiv.apply_symm_apply] at h1
      exact h1
    obtain ⟨Q_Epq, hQ_coord⟩ := exists_pointCoordX_of_curve_eq hW_eq P
    let v₃ := inertHeightOneSpectrum K 3 h3
    let v_q := inertHeightOneSpectrum K q hq_inert
    have hv₃_3 : v₃.valuation K (3 : K) = WithZero.exp (-1 : ℤ) :=
      valuation_inertHeightOneSpectrum_self 3 h3
    have hv_q_q : v_q.valuation K (q : K) = WithZero.exp (-1 : ℤ) :=
      valuation_inertHeightOneSpectrum_self q hq_inert
    have hv₃_q_1 : v₃.valuation K (q : K) = 1 := by
      have hv3_ne_vq : v₃ ≠ v_q := fun hEq ↦ by
        have h1 : (FinPlace.resPrime v₃ : ℕ) = 3 := resPrime_inertHeightOneSpectrum 3 h3
        have h2' : (FinPlace.resPrime v_q : ℕ) = q := resPrime_inertHeightOneSpectrum q hq_inert
        rw [hEq] at h1; omega
      exact valuation_natCast_eq_one_of_ne_inertHeightOneSpectrum hq_inert hv3_ne_vq
    have hv₃_3q : v₃.valuation K ((3 : K) * (q : K)) = WithZero.exp (-1 : ℤ) := by
      rw [Valuation.map_mul, hv₃_3, hv₃_q_1, mul_one]
    have hP_coord_cases := hcoord_Epq Q_Epq
    rw [hQ_coord] at hP_coord_cases
    rcases P with _ | ⟨x_P, y_P, h_P⟩
    · obtain ⟨r, hr⟩ := (fieldSquareClassOf_eq_zero_iff _).mp hc₁_P.symm
      exact ha_not_sq ⟨r, by rw [← sq]; exact hr.symm⟩
    · have hbase_some : ∃ h_b, fieldBaseChangePointEquiv W (Point.some x_P y_P h_P) =
          Point.some x_P y_P h_b := ⟨_, rfl⟩
      obtain ⟨h_b, hfb⟩ := hbase_some
      rw [hfb] at hc₁_P
      dsimp [pointCoordX] at hP_coord_cases
      rcases hP_coord_cases with hno | hx_m2q | hx_q | hx_2q
      · cases hno
      · injection hx_m2q with hxv
        have hxe₁ : x_P = algebraMap K K (-2 * (q : K)) := hxv
        dsimp only [cubicClassicalKummer] at hc₁_P
        rw [dite_eq_left_of_eq_true (eq_true hxe₁)] at hc₁_P
        dsimp only at hc₁_P
        have h3_ne : (3 : K) ≠ 0 := by norm_num
        have hc3 : fieldSquareClassOf K h3_ne = fieldSquareClassOf K ha_ne := by
          refine (?_ : fieldSquareClassOf K h3_ne = _).trans hc₁_P
          have h2q : (2 : K) * (q : K) ≠ 0 := mul_ne_zero two_ne_zero hq_ne
          rw [fieldSquareClassOf_eq_iff]
          refine ⟨(2 * (q : K))⁻¹, inv_ne_zero h2q, ?_⟩
          have hprod_eq : algebraMap K K (-2 * (q : K) - (q : K)) *
              algebraMap K K (-2 * (q : K) - 2 * (q : K)) = 3 * (2 * (q : K)) ^ 2 := by
            change (-2 * (q : K) - (q : K)) * (-2 * (q : K) - 2 * (q : K)) = _
            ring
          rw [hprod_eq, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero 2 h2q)]
        exact not_fieldSquareClassOf_eq_of_even_and_exp_neg_one v₃ ha_ne h3_ne
          (ha_even v₃) hv₃_3 hc3
      · injection hx_q with hxv
        have hne1 : x_P ≠ algebraMap K K (-2 * (q : K)) := by
          rw [hxv]; exact h₁₂.symm
        have hxe₂ : x_P = algebraMap K K (q : K) := hxv
        dsimp only [cubicClassicalKummer] at hc₁_P
        rw [dite_eq_right_of_eq_false (eq_false hne1),
          dite_eq_left_of_eq_true (eq_true hxe₂)] at hc₁_P
        dsimp only at hc₁_P
        have h3q_ne : (3 : K) * (q : K) ≠ 0 := mul_ne_zero (by norm_num) hq_ne
        have hc3q : fieldSquareClassOf K h3q_ne = fieldSquareClassOf K ha_ne := by
          refine (?_ : fieldSquareClassOf K h3q_ne = _).trans hc₁_P
          rw [fieldSquareClassOf_eq_iff]; refine ⟨1, one_ne_zero, ?_⟩
          change (3 : K) * (q : K) = ((q : K) - -2 * (q : K)) * 1 ^ 2
          ring
        exact not_fieldSquareClassOf_eq_of_even_and_exp_neg_one v₃ ha_ne h3q_ne
          (ha_even v₃) hv₃_3q hc3q
      · injection hx_2q with hxv
        have hne1 : x_P ≠ algebraMap K K (-2 * (q : K)) := by
          rw [hxv]; exact h₃₁
        have hne2 : x_P ≠ algebraMap K K (q : K) := by
          rw [hxv]; exact h₂₃.symm
        dsimp only [cubicClassicalKummer] at hc₁_P
        rw [dite_eq_right_of_eq_false (eq_false hne1),
          dite_eq_right_of_eq_false (eq_false hne2)] at hc₁_P
        dsimp only at hc₁_P
        have hcq : fieldSquareClassOf K hq_ne = fieldSquareClassOf K ha_ne := by
          refine (?_ : fieldSquareClassOf K hq_ne = _).trans hc₁_P
          rw [fieldSquareClassOf_eq_iff]; refine ⟨1 / 2, by norm_num, ?_⟩
          change (q : K) = (x_P - -2 * (q : K)) * (1 / 2 : K) ^ 2
          rw [hxv]; ring
        exact not_fieldSquareClassOf_eq_of_even_and_exp_neg_one v_q ha_ne hq_ne
          (ha_even v_q) hv_q_q hcq

end EvenClassNumberTwoSelmerAndEquivalence

end TruthMines.CyclicCubicTwoPartBsd

end
