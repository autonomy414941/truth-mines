module

public import TruthMines.StrongBsdAndTamagawa.AdicMinimalEulerFactorsAndX024LFunction
public import TruthMines.MultiplicativeBsdRegulator.VeluQuotientAndOpenImage

/-!
# Vélu `2`-Isogeny `L`-Function Invariance, Landen Period Halving, and Non-Unit-Ratio `2`-Part Strong BSD on `24a3^{(q)}`

Establishes the complete algebraic, Hasse–Weil `L`-function, archimedean Landen real-period-halving,
Kodaira Type `I₄` Tamagawa, `2`-Selmer, `Ш[2^∞] = 0`, and `2`-part Strong BSD package for the
**second non-isomorphic infinite family of non-CM full-rational-`2`-torsion quadratic twists**
`24a3^{(q)} : y² = x(x - q)(x - 9q)` (`x024Iso3Twist q`, `j = 1556068 / 81 ∉ ℤ`, `q` prime,
`q % 24 = 5`), obtained as the Vélu `2`-isogeny quotient of `X₀(24)^{(q)} = 24a1^{(q)}`
(`x024AlgTwist q`, `j = 35152 / 9 ∉ ℤ`) by `(2q, 0)`:

1. **General Vélu `2`-Isogeny Frobenius Trace & Archimedean Landen Period Halving**:
   - `veluTwoIsogenySourceCurve` (`E_{a,b} : y² = x³ + a x² + b x`) and
     `veluTwoIsogenyTargetCurve` (`E'_{a,b} : Y² = X³ - 2 a X² + (a² - 4 b) X`);
   - `veluTwoIsogeny_card_point_eq_of_finiteField` & `veluTwoIsogeny_quadraticChar_sum_eq`: over
     every finite field `F` of characteristic `≠ 2` and every `a b : F` (`b ≠ 0`, `a² - 4 b ≠ 0`,
     with no full-`2`-torsion hypothesis), `#E_{a,b}(F) = #E'_{a,b}(F)` via Jacobsthal
     quadratic-character fiber summation over `φ(u) = (u² + a u + b) / u`;
   - `realPeriod_pos` & `integrableOn_realPeriod_integrand`: unconditional positivity
     `0 < realPeriod W` and Lebesgue integrability of `2 / √(realCubic W x)` on `realPosLocus W`
     for every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`);
   - `realPeriod_veluSplitTwoIsogeny_eq_half`: for every ordered rational root triple
     `e₁ < e₂ < e₃` and `0 < γ ∈ ℚ` with `(e₃ - e₂)(e₃ - e₁) = γ²`, the Vélu `2`-isogenous split
     cubic `y² = x(x - d₁)(x - d₂)` (`d₁ = (e₃ - e₂) + (e₃ - e₁) - 2γ`,
     `d₂ = (e₃ - e₂) + (e₃ - e₁) + 2γ`) satisfies
     `realPeriod (cubicTwoTorsionCurve 0 d₁ d₂) = (1 / 2) * realPeriod (cubicTwoTorsionCurve e₁ e₂ e₃)`.
2. **Global Minimal Model, Non-Isomorphic Non-CM `j`-Invariant, All-`n` Hasse–Weil `LFunction`
   Isogeny Invariance, and Period Halving on `24a3` (`x024Iso3Curve`) and `24a3^{(q)}`
   (`x024Iso3Twist q`)**:
   - `x024Iso3Twist_j` (`= 1556068 / 81`), `x024Iso3Twist_j_not_int`, and
     `x024Iso3Twist_j_ne_x024AlgTwist_j` (proving `x024Iso3Twist q` is non-CM and non-isomorphic
     over `ℚ̄` to `x024AlgTwist q'`);
   - `x024Iso3Curve_isGlobalMinimalModel` & `x024Iso3Twist_isGlobalMinimalModel`;
   - `x024Iso3Curve_LFunction_eq_x024AlgCurve`, `x024Iso3Twist_LFunction_eq_x024AlgTwist`,
     `x024Iso3Twist_LSeries_eq_x024AlgTwist`, and `hasEntireHasseWeilL_x024Iso3Twist_iff`;
   - `realPeriod_x024Iso3Curve_eq_half` & `realPeriod_x024Iso3Twist_eq_half`.
3. **Unconditional `2`-Selmer `#Sel₂ = 4`, `Ш[2^∞] = 0`, Rank `0`, Torsion `#E'(ℚ)_tors = 4`,
   Split Kodaira Type `I₄` Tamagawa `c₃ = 4` (`∏_p c_p = 32`), and Non-Unit-Ratio `2`-Part Strong
   BSD Transfer on `24a3^{(q)}`**:
   - Unlike `24a1^{(q)}` (where `∏ c_p = 16 = 4²` cancels `(#E_tors)²` and `v₂(L(1)/Ω) = 0`), on
     `24a3^{(q)}` the archimedean period halves (`Ω_{E'} = Ω_E / 2`, so `v₂(L(E', 1) / Ω_{E'}) = +1`
     is a non-unit!) while the `3`-adic Kodaira fiber jumps from split Type `I₂` (`c₃ = 2`) to
     split Type `I₄` (`c₃ = 4`, `∏_p c_p = 32`), matching `v₂(32 / 4²) = +1` identically.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: Vélu `2`-Isogeny Finite-Field Trace Invariance and Landen Real-Period Halving -/

section VeluTwoIsogenyFrobeniusAndLandenPeriodHalving

/-- Source Weierstrass curve `E_{a,b} : y² = x³ + a x² + b x` carrying the rational `2`-torsion
point `(0, 0)` over any commutative ring `R`. -/
def veluTwoIsogenySourceCurve {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := a
  a₃ := 0
  a₄ := b
  a₆ := 0

/-- Vélu `2`-isogeny quotient `E'_{a,b} = E_{a,b} / ⟨(0, 0)⟩ : Y² = X³ - 2 a X² + (a² - 4 b) X`
under `X = (x² + a x + b) / x`, `Y = y (x² - b) / x²`. -/
def veluTwoIsogenyTargetCurve {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := -2 * a
  a₃ := 0
  a₄ := a ^ 2 - 4 * b
  a₆ := 0

theorem veluTwoIsogenySourceCurve_Δ {R : Type*} [CommRing R] (a b : R) :
    (veluTwoIsogenySourceCurve a b).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
  dsimp [veluTwoIsogenySourceCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem veluTwoIsogenyTargetCurve_Δ {R : Type*} [CommRing R] (a b : R) :
    (veluTwoIsogenyTargetCurve a b).Δ = 256 * b * (a ^ 2 - 4 * b) ^ 2 := by
  dsimp [veluTwoIsogenyTargetCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem veluTwoIsogenySourceCurve_isElliptic {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {a b : F} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (veluTwoIsogenySourceCurve a b).IsElliptic := by
  refine ⟨IsUnit.mk0 _ ?_⟩
  rw [veluTwoIsogenySourceCurve_Δ]
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = (2 : F) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hb)) hd

theorem veluTwoIsogenyTargetCurve_isElliptic {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {a b : F} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (veluTwoIsogenyTargetCurve a b).IsElliptic := by
  refine ⟨IsUnit.mk0 _ ?_⟩
  rw [veluTwoIsogenyTargetCurve_Δ]
  have h256 : (256 : F) ≠ 0 := by
    have : (256 : F) = (2 : F) ^ 8 := by norm_num
    rw [this]; exact pow_ne_zero 8 h2
  exact mul_ne_zero (mul_ne_zero h256 hb) (pow_ne_zero 2 hd)

/-- **Jacobsthal Quadratic-Character Sum Invariance Under Vélu `2`-Isogeny**:
Over any finite field `F` of characteristic `≠ 2` and any `a b : F` with `b ≠ 0`,
`∑ u : F, quadraticChar F (u ^ 3 + a * u ^ 2 + b * u) =
  ∑ X : F, quadraticChar F (X ^ 3 + (-2 * a) * X ^ 2 + (a ^ 2 - 4 * b) * X)`. -/
theorem veluTwoIsogeny_quadraticChar_sum_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (a : F) {b : F} (hb : b ≠ 0) :
    (∑ u : F, quadraticChar F (u ^ 3 + a * u ^ 2 + b * u)) =
      ∑ X : F, quadraticChar F (X ^ 3 + (-2 * a) * X ^ 2 + (a ^ 2 - 4 * b) * X) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  let U : Finset F := Finset.univ.erase 0
  let φ : F → F := fun u ↦ (u ^ 2 + a * u + b) / u
  have hlhs :
      (∑ u : F, quadraticChar F (u ^ 3 + a * u ^ 2 + b * u)) =
        ∑ u ∈ U, quadraticChar F (φ u) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    have h0 : quadraticChar F ((0 : F) ^ 3 + a * (0 : F) ^ 2 + b * (0 : F)) = 0 := by simp
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_ne : u ≠ 0 := Finset.ne_of_mem_erase hu
    have hmul : φ u * u ^ 2 = u ^ 3 + a * u ^ 2 + b * u := by
      dsimp [φ]; field_simp [hu_ne]
    have hsq1 : quadraticChar F (u ^ 2) = 1 := quadraticChar_sq_one' hu_ne
    calc quadraticChar F (u ^ 3 + a * u ^ 2 + b * u)
        = quadraticChar F (φ u * u ^ 2) := by rw [hmul]
      _ = quadraticChar F (φ u) * quadraticChar F (u ^ 2) := map_mul (quadraticChar F) _ _
      _ = quadraticChar F (φ u) := by rw [hsq1, mul_one]
  let fib : F → Finset F := fun X ↦ U.filter (fun u ↦ φ u = X)
  have hU_biUnion : U = Finset.univ.biUnion fib := by
    ext u
    simp only [fib, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun hu ↦ ⟨φ u, hu, rfl⟩, fun ⟨_, hu, _⟩ ↦ hu⟩
  have hdisj : (↑(Finset.univ : Finset F) : Set F).PairwiseDisjoint fib := by
    intro X₁ _ X₂ _ hne
    change Disjoint (fib X₁) (fib X₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have hfib_card : ∀ X : F,
      ((fib X).card : ℤ) = quadraticChar F (X ^ 2 - 2 * a * X + (a ^ 2 - 4 * b)) + 1 := by
    intro X
    let Δ_X : F := X ^ 2 - 2 * a * X + (a ^ 2 - 4 * b)
    let S_X : Finset F := {w : F | w ^ 2 = Δ_X}.toFinset
    have hmem_fib_iff : ∀ u : F, u ∈ fib X ↔ (2 * u + (a - X)) ^ 2 = Δ_X := by
      intro u
      simp only [fib, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hu_ne, hφ⟩
        dsimp [φ] at hφ
        have hquad : u ^ 2 + a * u + b = X * u := (div_eq_iff hu_ne).mp hφ
        dsimp [Δ_X]
        linear_combination 4 * hquad
      · intro hsq
        have hquad : u ^ 2 + (a - X) * u + b = 0 := by
          have h4 : (4 : F) * (u ^ 2 + (a - X) * u + b) = 0 := by
            dsimp [Δ_X] at hsq
            linear_combination hsq
          have h4_ne : (4 : F) ≠ 0 := by
            have : (4 : F) = (2 : F) ^ 2 := by norm_num
            rw [this]; exact pow_ne_zero 2 h2
          exact (mul_eq_zero.mp h4).resolve_left h4_ne
        have hu_ne : u ≠ 0 := by
          rintro rfl
          apply hb
          linear_combination hquad
        refine ⟨hu_ne, ?_⟩
        dsimp [φ]
        rw [div_eq_iff hu_ne]
        linear_combination hquad
    have hcard_eq : (fib X).card = S_X.card := by
      refine Finset.card_bij (fun u _ ↦ 2 * u + (a - X)) ?_ ?_ ?_
      · intro u hu
        rw [Set.mem_toFinset, Set.mem_ofPred_eq]
        exact (hmem_fib_iff u).mp hu
      · intro u₁ _ u₂ _ heq
        exact mul_left_cancel₀ h2 (by linear_combination heq)
      · intro w hw
        rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hw
        let u : F := (w - (a - X)) / 2
        have h2u : 2 * u + (a - X) = w := by
          dsimp [u]; field_simp [h2]; ring
        refine ⟨u, (hmem_fib_iff u).mpr (by rw [h2u]; exact hw), h2u⟩
    rw [hcard_eq]
    exact quadraticChar_card_sqrts hchar Δ_X
  rw [hlhs, hU_biUnion, Finset.sum_biUnion hdisj]
  have hsum_fib :
      (∑ X : F, ∑ u ∈ fib X, quadraticChar F (φ u)) =
        ∑ X : F, ((fib X).card : ℤ) * quadraticChar F X := by
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    have hconst : ∀ u ∈ fib X, quadraticChar F (φ u) = quadraticChar F X :=
      fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_fib]
  have hexpand :
      (∑ X : F, ((fib X).card : ℤ) * quadraticChar F X) =
        (∑ X : F, quadraticChar F (X ^ 3 + (-2 * a) * X ^ 2 + (a ^ 2 - 4 * b) * X)) +
          ∑ X : F, quadraticChar F X := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [hfib_card X, add_mul, one_mul, ← map_mul]
    have hpoly : (X ^ 2 - 2 * a * X + (a ^ 2 - 4 * b)) * X =
        X ^ 3 + (-2 * a) * X ^ 2 + (a ^ 2 - 4 * b) * X := by ring
    rw [hpoly]
  rw [hexpand, quadraticChar_sum_zero hchar, add_zero]

/-- **Universal Finite-Field Point-Count & Frobenius-Trace Invariance Under Vélu `2`-Isogeny**:
Over any finite field `F` of characteristic `≠ 2`, for every `a b : F` with `b ≠ 0` and
`a² - 4 b ≠ 0` (even when `X² + a X + b` is irreducible over `F`),
`Nat.card (veluTwoIsogenySourceCurve a b).toAffine.Point =
  Nat.card (veluTwoIsogenyTargetCurve a b).toAffine.Point`. -/
theorem veluTwoIsogeny_card_point_eq_of_finiteField {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) {a b : F} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (veluTwoIsogenySourceCurve a b).toAffine.Point =
      Nat.card (veluTwoIsogenyTargetCurve a b).toAffine.Point := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  let _ := veluTwoIsogenySourceCurve_isElliptic h2 hb hd
  let _ := veluTwoIsogenyTargetCurve_isElliptic h2 hb hd
  have htr₁ := trace_frobenius_eq_neg_sum_quadraticChar hchar (veluTwoIsogenySourceCurve a b) rfl rfl
  have htr₂ := trace_frobenius_eq_neg_sum_quadraticChar hchar (veluTwoIsogenyTargetCurve a b) rfl rfl
  change (Fintype.card F : ℤ) + 1 - (Nat.card (veluTwoIsogenySourceCurve a b).toAffine.Point : ℤ) =
    - ∑ x : F, quadraticChar F (x ^ 3 + a * x ^ 2 + b * x + 0) at htr₁
  change (Fintype.card F : ℤ) + 1 - (Nat.card (veluTwoIsogenyTargetCurve a b).toAffine.Point : ℤ) =
    - ∑ x : F, quadraticChar F (x ^ 3 + (-2 * a) * x ^ 2 + (a ^ 2 - 4 * b) * x + 0) at htr₂
  simp only [add_zero] at htr₁ htr₂
  have hsum := veluTwoIsogeny_quadraticChar_sum_eq hchar a hb
  omega

/-- **Unconditional Positivity of `realPeriod W` for Every Rational Elliptic Curve `W / ℚ`**:
For every `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), `0 < realPeriod W`. -/
theorem realPeriod_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    0 < realPeriod W := by
  let C := shortIntegralChange W
  let A := shortIntegralA W
  let B := shortIntegralB W
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let hEllE : E.IsElliptic := shortIntegralModel_isElliptic W
  have hEq : C • W = E := shortIntegralChange_smul_eq W
  have hdisc_ne : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    have hΔE : E.Δ = 0 := by
      dsimp [E, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      have h0Q : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) = 0 := by exact_mod_cast h0
      linear_combination -16 * h0Q
    exact hEllE.1.ne_zero hΔE
  obtain ⟨τ, q_r, ω₁, hq_pos, hq_lt1, hω₁_pos, hq_exp, hA_eq, hB_eq⟩ :=
    exists_real_tate_uniformization_params_all A B hdisc_ne
  have hperE : realPeriod E = (if 4 * A ^ 3 + 27 * B ^ 2 < 0 then (2 : ℝ) else 1) * ω₁ :=
    realPeriod_shortIntegral_eq_mul_omega1 A B hq_pos hq_lt1 hω₁_pos hq_exp hA_eq hB_eq
  have hfac_pos : 0 < (if 4 * A ^ 3 + 27 * B ^ 2 < 0 then (2 : ℝ) else 1) := by
    split_ifs <;> norm_num
  have hE_pos : 0 < realPeriod E := by
    rw [hperE]; exact mul_pos hfac_pos hω₁_pos
  have hscale : realPeriod E = |((C.u : ℚ) : ℝ)| * realPeriod W := by
    rw [← hEq, realPeriod_variableChange]
  have hu_pos : 0 < |((C.u : ℚ) : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr C.u.ne_zero)
  exact pos_of_mul_pos_right (hscale ▸ hE_pos) hu_pos.le

/-- **Unconditional Lebesgue Integrability of the Real Néron Period Integrand on `realPosLocus W`**. -/
theorem integrableOn_realPeriod_integrand (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    IntegrableOn (fun x : ℝ ↦ 2 / Real.sqrt (realCubic W x)) (realPosLocus W) := by
  by_contra hnot
  have h0 : realPeriod W = 0 := MeasureTheory.integral_undef hnot
  linarith [realPeriod_pos W]

/-- Formula for `realCubic (cubicTwoTorsionCurve e₁ e₂ e₃) x` as `4 * (x - e₁)(x - e₂)(x - e₃)`. -/
theorem realCubic_cubicTwoTorsionCurve (e₁ e₂ e₃ : ℚ) (x : ℝ) :
    realCubic (cubicTwoTorsionCurve e₁ e₂ e₃) x =
      4 * (x - (e₁ : ℝ)) * (x - (e₂ : ℝ)) * (x - (e₃ : ℝ)) := by
  unfold realCubic cubicTwoTorsionCurve
  dsimp [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  push_cast
  ring

/-- For an ordered root triple `r₁ < r₂ < r₃` in `ℝ`, `(x - r₁)(x - r₂)(x - r₃) > 0` holds iff
`x ∈ Set.Ioo r₁ r₂ ∪ Set.Ioi r₃`. -/
theorem realPosLocus_cubicTwoTorsionCurve_eq_union {e₁ e₂ e₃ : ℚ}
    (h12 : e₁ < e₂) (h23 : e₂ < e₃) :
    realPosLocus (cubicTwoTorsionCurve e₁ e₂ e₃) =
      Set.Ioo (e₁ : ℝ) (e₂ : ℝ) ∪ Set.Ioi (e₃ : ℝ) := by
  have hr12 : (e₁ : ℝ) < (e₂ : ℝ) := by exact_mod_cast h12
  have hr23 : (e₂ : ℝ) < (e₃ : ℝ) := by exact_mod_cast h23
  ext x
  simp only [realPosLocus, Set.mem_ofPred_eq, realCubic_cubicTwoTorsionCurve,
    Set.mem_union, Set.mem_Ioo, Set.mem_Ioi]
  constructor
  · intro hpos
    by_cases hx3 : (e₃ : ℝ) < x
    · exact Or.inr hx3
    · push Not at hx3
      left
      rcases eq_or_lt_of_le hx3 with rfl | hlt3
      · simp at hpos
      · have h3_neg : x - (e₃ : ℝ) < 0 := sub_neg.mpr hlt3
        have h12_neg : 4 * (x - (e₁ : ℝ)) * (x - (e₂ : ℝ)) < 0 := by
          by_contra hnn
          push Not at hnn
          nlinarith
        have hprod_neg : (x - (e₁ : ℝ)) * (x - (e₂ : ℝ)) < 0 := by linarith
        rcases mul_neg_iff.mp hprod_neg with ⟨h1p, h2n⟩ | ⟨h1n, h2p⟩
        · exact ⟨sub_pos.mp h1p, sub_neg.mp h2n⟩
        · exfalso; linarith
  · rintro (⟨hx1, hx2⟩ | hx3)
    · have h1 : 0 < x - (e₁ : ℝ) := sub_pos.mpr hx1
      have h2 : x - (e₂ : ℝ) < 0 := sub_neg.mpr hx2
      have h3 : x - (e₃ : ℝ) < 0 := sub_neg.mpr (hx2.trans hr23)
      have h23p : 0 < (x - (e₂ : ℝ)) * (x - (e₃ : ℝ)) := mul_pos_of_neg_of_neg h2 h3
      have h123 : 0 < (x - (e₁ : ℝ)) * ((x - (e₂ : ℝ)) * (x - (e₃ : ℝ))) := mul_pos h1 h23p
      linarith
    · have h1 : 0 < x - (e₁ : ℝ) := sub_pos.mpr ((hr12.trans hr23).trans hx3)
      have h2 : 0 < x - (e₂ : ℝ) := sub_pos.mpr (hr23.trans hx3)
      have h3 : 0 < x - (e₃ : ℝ) := sub_pos.mpr hx3
      positivity

/-- Pure real-interval image lemma for the Landen map `φ(u) = u + (α + β) + γ² / u` on each of the
four open intervals `(-β, -γ)`, `(-γ, -α)`, `(0, γ)`, and `(γ, ∞)` (`0 < α < γ < β`, `α β = γ²`). -/
private theorem landen_interval_images {αr βr γr : ℝ}
    (hα : 0 < αr) (hαγ : αr < γr) (hγβ : γr < βr) (hsq : αr * βr = γr ^ 2) :
    let φ : ℝ → ℝ := fun u ↦ u + (αr + βr) + γr ^ 2 / u
    let d₁r : ℝ := αr + βr - 2 * γr
    let d₂r : ℝ := αr + βr + 2 * γr
    φ '' Set.Ioo (-βr) (-γr) = Set.Ioo 0 d₁r ∧
    φ '' Set.Ioo (-γr) (-αr) = Set.Ioo 0 d₁r ∧
    φ '' Set.Ioo 0 γr = Set.Ioi d₂r ∧
    φ '' Set.Ioi γr = Set.Ioi d₂r := by
  intro φ d₁r d₂r
  have hγ : 0 < γr := hα.trans hαγ
  have hβ : 0 < βr := hγ.trans hγβ
  have hfac : ∀ {u : ℝ}, u ≠ 0 →
      φ u = (u + αr) * (u + βr) / u ∧
      φ u - d₁r = (u + γr) ^ 2 / u ∧
      φ u - d₂r = (u - γr) ^ 2 / u := by
    intro u hu
    refine ⟨?_, ?_, ?_⟩
    · dsimp [φ]; rw [← hsq]; field_simp [hu]; ring
    · dsimp [φ, d₁r]; field_simp [hu]; ring
    · dsimp [φ, d₂r]; field_simp [hu]; ring
  have hdisc : ∀ X : ℝ, (αr + βr - X) ^ 2 - 4 * γr ^ 2 = (X - d₁r) * (X - d₂r) := by
    intro X; dsimp [d₁r, d₂r]; ring
  have hφ_of_quad : ∀ {u X : ℝ}, u ≠ 0 → u ^ 2 + (αr + βr - X) * u + γr ^ 2 = 0 → φ u = X := by
    intro u X hu hq
    dsimp [φ]
    rw [add_div' _ _ _ hu, div_eq_iff hu]
    linear_combination hq
  have hd₁_lt_d₂ : d₁r < d₂r := by dsimp [d₁r, d₂r]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `(-β, -γ) → (0, d₁)`
    ext X
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hu : u < 0 := by linarith
      obtain ⟨hf0, hf1, _⟩ := hfac hu.ne
      refine ⟨?_, ?_⟩
      · rw [hf0]; exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hu
      · have : φ u - d₁r < 0 := by rw [hf1]; exact div_neg_of_pos_of_neg (sq_pos_of_neg (by linarith)) hu
        linarith
    · rintro ⟨hX0, hXd₁⟩
      have hΔ : 0 < (αr + βr - X) ^ 2 - 4 * γr ^ 2 := by
        rw [hdisc]
        exact mul_pos_of_neg_of_neg (sub_neg.mpr hXd₁) (sub_neg.mpr (hXd₁.trans hd₁_lt_d₂))
      set s : ℝ := Real.sqrt ((αr + βr - X) ^ 2 - 4 * γr ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
      have hs_sq : s ^ 2 = (αr + βr - X) ^ 2 - 4 * γr ^ 2 := Real.sq_sqrt hΔ.le
      let u : ℝ := (-(αr + βr - X) - s) / 2
      have h2γ : 2 * γr < αr + βr - X := by
        have : X < αr + βr - 2 * γr := hXd₁
        linarith
      have hu_lt : u < -γr := by dsimp [u]; linarith
      have hq : u ^ 2 + (αr + βr - X) * u + γr ^ 2 = 0 := by
        have h2u : 2 * u + (αr + βr - X) = -s := by dsimp [u]; ring
        have h4 : (2 * u + (αr + βr - X)) ^ 2 = s ^ 2 := by rw [h2u, neg_sq]
        rw [hs_sq] at h4
        linear_combination (1 / 4 : ℝ) * h4
      have hu_gt : -βr < u := by
        have hdiff : (u + βr) * (u - βr + (αr + βr - X)) = -(βr * X) := by
          linear_combination hq + hsq
        by_contra hle
        push Not at hle
        have hf2 : u - βr + (αr + βr - X) < 0 := by linarith
        have hnn : 0 ≤ (u + βr) * (u - βr + (αr + βr - X)) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) hf2.le
        have hpos : 0 < βr * X := mul_pos hβ hX0
        linarith
      exact ⟨u, ⟨hu_gt, hu_lt⟩, hφ_of_quad (by linarith) hq⟩
  · -- `(-γ, -α) → (0, d₁)`
    ext X
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hu : u < 0 := by linarith
      obtain ⟨hf0, hf1, _⟩ := hfac hu.ne
      refine ⟨?_, ?_⟩
      · rw [hf0]; exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hu
      · have : φ u - d₁r < 0 := by rw [hf1]; exact div_neg_of_pos_of_neg (sq_pos_of_pos (by linarith)) hu
        linarith
    · rintro ⟨hX0, hXd₁⟩
      have hΔ : 0 < (αr + βr - X) ^ 2 - 4 * γr ^ 2 := by
        rw [hdisc]
        exact mul_pos_of_neg_of_neg (sub_neg.mpr hXd₁) (sub_neg.mpr (hXd₁.trans hd₁_lt_d₂))
      set s : ℝ := Real.sqrt ((αr + βr - X) ^ 2 - 4 * γr ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
      have hs_sq : s ^ 2 = (αr + βr - X) ^ 2 - 4 * γr ^ 2 := Real.sq_sqrt hΔ.le
      let u : ℝ := (-(αr + βr - X) + s) / 2
      have h2γ : 2 * γr < αr + βr - X := by
        have : X < αr + βr - 2 * γr := hXd₁
        linarith
      have hq : u ^ 2 + (αr + βr - X) * u + γr ^ 2 = 0 := by
        have h2u : 2 * u + (αr + βr - X) = s := by dsimp [u]; ring
        have h4 : (2 * u + (αr + βr - X)) ^ 2 = s ^ 2 := by rw [h2u]
        rw [hs_sq] at h4
        linear_combination (1 / 4 : ℝ) * h4
      have hu_gt : -γr < u := by
        have hlt_sq : ((αr + βr - X) - 2 * γr) ^ 2 < s ^ 2 := by
          rw [hs_sq]
          have : ((αr + βr - X) ^ 2 - 4 * γr ^ 2) - ((αr + βr - X) - 2 * γr) ^ 2 =
              4 * γr * ((αr + βr - X) - 2 * γr) := by ring
          nlinarith
        have hlt_s : (αr + βr - X) - 2 * γr < s := by
          by_contra hge; push Not at hge; nlinarith
        dsimp [u]; linarith
      have hu_lt : u < -αr := by
        have h2α : 0 < (αr + βr - X) - 2 * αr := by
          have : X < αr + βr - 2 * γr := hXd₁
          linarith
        have hlt_sq : s ^ 2 < ((αr + βr - X) - 2 * αr) ^ 2 := by
          rw [hs_sq]
          have : ((αr + βr - X) - 2 * αr) ^ 2 - ((αr + βr - X) ^ 2 - 4 * γr ^ 2) =
              4 * αr * X := by linear_combination -4 * hsq
          nlinarith
        have hlt_s : s < (αr + βr - X) - 2 * αr := by
          by_contra hge; push Not at hge; nlinarith
        dsimp [u]; linarith
      exact ⟨u, ⟨hu_gt, hu_lt⟩, hφ_of_quad (by linarith) hq⟩
  · -- `(0, γ) → (d₂, ∞)`
    ext X
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      obtain ⟨_, _, hf2⟩ := hfac h1.ne'
      change d₂r < φ u
      have : 0 < φ u - d₂r := by rw [hf2]; exact div_pos (sq_pos_of_neg (by linarith)) h1
      linarith
    · intro hXd₂
      change d₂r < X at hXd₂
      have hΔ : 0 < (αr + βr - X) ^ 2 - 4 * γr ^ 2 := by
        rw [hdisc]
        exact mul_pos (sub_pos.mpr (hd₁_lt_d₂.trans hXd₂)) (sub_pos.mpr hXd₂)
      set s : ℝ := Real.sqrt ((αr + βr - X) ^ 2 - 4 * γr ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
      have hs_sq : s ^ 2 = (αr + βr - X) ^ 2 - 4 * γr ^ 2 := Real.sq_sqrt hΔ.le
      let u : ℝ := ((X - (αr + βr)) - s) / 2
      have h2γ : 2 * γr < X - (αr + βr) := by
        have : αr + βr + 2 * γr < X := hXd₂
        linarith
      have hq : u ^ 2 + (αr + βr - X) * u + γr ^ 2 = 0 := by
        have h2u : 2 * u + (αr + βr - X) = -s := by dsimp [u]; ring
        have h4 : (2 * u + (αr + βr - X)) ^ 2 = s ^ 2 := by rw [h2u, neg_sq]
        rw [hs_sq] at h4
        linear_combination (1 / 4 : ℝ) * h4
      have hs_lt : s < X - (αr + βr) := by
        have hlt_sq : s ^ 2 < (X - (αr + βr)) ^ 2 := by
          rw [hs_sq]
          have : (X - (αr + βr)) ^ 2 - ((αr + βr - X) ^ 2 - 4 * γr ^ 2) = 4 * γr ^ 2 := by ring
          nlinarith [sq_pos_of_pos hγ]
        by_contra hge; push Not at hge; nlinarith
      have hu_pos : 0 < u := by dsimp [u]; linarith
      have hu_lt : u < γr := by
        have hlt_sq : ((X - (αr + βr)) - 2 * γr) ^ 2 < s ^ 2 := by
          rw [hs_sq]
          have : ((αr + βr - X) ^ 2 - 4 * γr ^ 2) - ((X - (αr + βr)) - 2 * γr) ^ 2 =
              4 * γr * ((X - (αr + βr)) - 2 * γr) := by ring
          nlinarith
        have hlt_s : (X - (αr + βr)) - 2 * γr < s := by
          by_contra hge; push Not at hge; nlinarith
        dsimp [u]; linarith
      exact ⟨u, ⟨hu_pos, hu_lt⟩, hφ_of_quad hu_pos.ne' hq⟩
  · -- `(γ, ∞) → (d₂, ∞)`
    ext X
    constructor
    · rintro ⟨u, h1, rfl⟩
      change γr < u at h1
      have hu : 0 < u := hγ.trans h1
      obtain ⟨_, _, hf2⟩ := hfac hu.ne'
      change d₂r < φ u
      have : 0 < φ u - d₂r := by rw [hf2]; exact div_pos (sq_pos_of_pos (by linarith)) hu
      linarith
    · intro hXd₂
      change d₂r < X at hXd₂
      have hΔ : 0 < (αr + βr - X) ^ 2 - 4 * γr ^ 2 := by
        rw [hdisc]
        exact mul_pos (sub_pos.mpr (hd₁_lt_d₂.trans hXd₂)) (sub_pos.mpr hXd₂)
      set s : ℝ := Real.sqrt ((αr + βr - X) ^ 2 - 4 * γr ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
      have hs_sq : s ^ 2 = (αr + βr - X) ^ 2 - 4 * γr ^ 2 := Real.sq_sqrt hΔ.le
      let u : ℝ := ((X - (αr + βr)) + s) / 2
      have h2γ : 2 * γr < X - (αr + βr) := by
        have : αr + βr + 2 * γr < X := hXd₂
        linarith
      have hq : u ^ 2 + (αr + βr - X) * u + γr ^ 2 = 0 := by
        have h2u : 2 * u + (αr + βr - X) = s := by dsimp [u]; ring
        have h4 : (2 * u + (αr + βr - X)) ^ 2 = s ^ 2 := by rw [h2u]
        rw [hs_sq] at h4
        linear_combination (1 / 4 : ℝ) * h4
      have hu_gt : γr < u := by dsimp [u]; linarith
      exact ⟨u, hu_gt, hφ_of_quad (hγ.trans hu_gt).ne' hq⟩

/-- **General Landen / Vélu `2`-Isogeny Archimedean Real-Period Halving Theorem**:
Let `e₁ < e₂ < e₃` be rational numbers such that `(e₃ - e₂)(e₃ - e₁) = γ²` for `0 < γ ∈ ℚ`, and
set `d₁ = (e₃ - e₂) + (e₃ - e₁) - 2 * γ` and `d₂ = (e₃ - e₂) + (e₃ - e₁) + 2 * γ` (so the Vélu
`2`-isogeny quotient of `E : y² = (x - e₁)(x - e₂)(x - e₃)` by `(e₃, 0)` is the split cubic
`E' : Y² = X(X - d₁)(X - d₂)`). Then
`realPeriod (cubicTwoTorsionCurve 0 d₁ d₂) = (1 / 2 : ℝ) * realPeriod (cubicTwoTorsionCurve e₁ e₂ e₃)`. -/
theorem realPeriod_veluSplitTwoIsogeny_eq_half {e₁ e₂ e₃ γ : ℚ}
    (h12 : e₁ < e₂) (h23 : e₂ < e₃) (hγ : 0 < γ)
    (hsq : (e₃ - e₂) * (e₃ - e₁) = γ ^ 2) :
    let d₁ : ℚ := (e₃ - e₂) + (e₃ - e₁) - 2 * γ
    let d₂ : ℚ := (e₃ - e₂) + (e₃ - e₁) + 2 * γ
    realPeriod (cubicTwoTorsionCurve 0 d₁ d₂) =
      (1 / 2 : ℝ) * realPeriod (cubicTwoTorsionCurve e₁ e₂ e₃) := by
  intro d₁ d₂
  let α : ℚ := e₃ - e₂
  let β : ℚ := e₃ - e₁
  have hsq_αβ : α * β = γ ^ 2 := hsq
  have hα_pos : 0 < α := sub_pos.mpr h23
  have hα_lt_β : α < β := by dsimp [α, β]; linarith
  have hβ_pos : 0 < β := hα_pos.trans hα_lt_β
  have hα_lt_γ : α < γ := by
    have hmul : α * α < α * β := mul_lt_mul_of_pos_left hα_lt_β hα_pos
    rw [hsq_αβ] at hmul
    nlinarith
  have hγ_lt_β : γ < β := by
    have hmul : α * β < β * β := mul_lt_mul_of_pos_right hα_lt_β hβ_pos
    rw [hsq_αβ] at hmul
    nlinarith
  have hd₁_pos : 0 < d₁ := by
    have hαd₁ : α * d₁ = (γ - α) ^ 2 := by
      calc α * d₁ = α ^ 2 + α * β - 2 * α * γ := by dsimp [d₁, α, β]; ring
        _ = (γ - α) ^ 2 := by rw [hsq_αβ]; ring
    have hpos : 0 < α * d₁ := by
      rw [hαd₁]; exact sq_pos_of_pos (sub_pos.mpr hα_lt_γ)
    exact pos_of_mul_pos_right hpos hα_pos.le
  have hd₁_lt_d₂ : d₁ < d₂ := by dsimp [d₁, d₂]; linarith
  let E := cubicTwoTorsionCurve e₁ e₂ e₃
  let E₀ := cubicTwoTorsionCurve (-β) (-α) 0
  let E' := cubicTwoTorsionCurve 0 d₁ d₂
  let _ : E.IsElliptic := cubicTwoTorsionCurve_isElliptic h12.ne h23.ne (h12.trans h23).ne'
  let _ : E₀.IsElliptic := cubicTwoTorsionCurve_isElliptic
    (by linarith : (-β : ℚ) ≠ -α) (by linarith : (-α : ℚ) ≠ 0) (by linarith : (0 : ℚ) ≠ -β)
  let _ : E'.IsElliptic := cubicTwoTorsionCurve_isElliptic
    hd₁_pos.ne hd₁_lt_d₂.ne (hd₁_pos.trans hd₁_lt_d₂).ne'
  let C_shift : VariableChange ℚ := ⟨1, e₃, 0, 0⟩
  have hshift_eq : C_shift • E = E₀ := by
    ext <;>
      simp [C_shift, E, E₀, cubicTwoTorsionCurve, α, β, WeierstrassCurve.variableChange_a₁,
        WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
        WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆] <;>
      ring
  have hper_E₀ : realPeriod E₀ = realPeriod E := by
    rw [← hshift_eq, realPeriod_variableChange]
    simp [C_shift]
  let αr : ℝ := (α : ℝ)
  let βr : ℝ := (β : ℝ)
  let γr : ℝ := (γ : ℝ)
  let d₁r : ℝ := (d₁ : ℝ)
  let d₂r : ℝ := (d₂ : ℝ)
  have hαr_pos : 0 < αr := Rat.cast_pos.mpr hα_pos
  have hαr_lt_γr : αr < γr := Rat.cast_lt.mpr hα_lt_γ
  have hγr_lt_βr : γr < βr := Rat.cast_lt.mpr hγ_lt_β
  have hγr_pos : 0 < γr := Rat.cast_pos.mpr hγ
  have hsqr : αr * βr = γr ^ 2 := by
    dsimp [αr, βr, γr]
    exact_mod_cast hsq_αβ
  have hd₁r_eq : d₁r = αr + βr - 2 * γr := by dsimp [d₁r, d₁, αr, βr, γr, α, β]; push_cast; ring
  have hd₂r_eq : d₂r = αr + βr + 2 * γr := by dsimp [d₂r, d₂, αr, βr, γr, α, β]; push_cast; ring
  let φ : ℝ → ℝ := fun u ↦ u + (αr + βr) + γr ^ 2 / u
  let φ' : ℝ → ℝ := fun u ↦ 1 - γr ^ 2 / u ^ 2
  let g₀ : ℝ → ℝ := fun u ↦ 2 / Real.sqrt (realCubic E₀ u)
  let g' : ℝ → ℝ := fun X ↦ 2 / Real.sqrt (realCubic E' X)
  have hφ_fac : ∀ {u : ℝ}, u ≠ 0 →
      φ u = (u + αr) * (u + βr) / u ∧
      φ u - d₁r = (u + γr) ^ 2 / u ∧
      φ u - d₂r = (u - γr) ^ 2 / u ∧
      φ' u = (u + γr) * (u - γr) / u ^ 2 := by
    intro u hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [φ]; rw [← hsqr]; field_simp [hu]; ring
    · dsimp [φ]; rw [hd₁r_eq]; field_simp [hu]; ring
    · dsimp [φ]; rw [hd₂r_eq]; field_simp [hu]; ring
    · dsimp [φ']; field_simp [hu]; ring
  have hφ_deriv : ∀ {u : ℝ}, u ≠ 0 → HasDerivAt φ (φ' u) u := by
    intro u hu
    dsimp [φ, φ']
    have hd1 : HasDerivAt (fun t : ℝ ↦ t + (αr + βr)) (1 + 0) u :=
      (hasDerivAt_id u).add (hasDerivAt_const u (αr + βr))
    have hd2 : HasDerivAt (fun t : ℝ ↦ γr ^ 2 / t) (-(γr ^ 2 / u ^ 2)) u := by
      have hinv := (hasDerivAt_inv hu).const_mul (γr ^ 2)
      have hfn : (fun t : ℝ ↦ γr ^ 2 * t⁻¹) = (fun t : ℝ ↦ γr ^ 2 / t) := by
        ext t; exact (div_eq_mul_inv (γr ^ 2) t).symm
      rw [hfn] at hinv
      convert hinv using 1
      ring
    have h12 := hd1.add hd2
    convert h12 using 1
    ring
  have hφ_cub : ∀ {u : ℝ}, u ≠ 0 →
      realCubic E' (φ u) = realCubic E₀ u * (φ' u) ^ 2 := by
    intro u hu
    obtain ⟨hf0, hf1, hf2, hfd⟩ := hφ_fac hu
    rw [realCubic_cubicTwoTorsionCurve 0 d₁ d₂ (φ u),
      realCubic_cubicTwoTorsionCurve (-β) (-α) 0 u]
    change 4 * (φ u - ((0 : ℚ) : ℝ)) * (φ u - d₁r) * (φ u - d₂r) =
      (4 * (u - ((-β : ℚ) : ℝ)) * (u - ((-α : ℚ) : ℝ)) * (u - ((0 : ℚ) : ℝ))) * (φ' u) ^ 2
    push_cast
    change 4 * (φ u - 0) * (φ u - d₁r) * (φ u - d₂r) =
      (4 * (u - -βr) * (u - -αr) * (u - 0)) * (φ' u) ^ 2
    rw [sub_zero, sub_zero, sub_neg_eq_add, sub_neg_eq_add, hf1, hf2, hf0, hfd]
    field_simp [hu]
  have hφ_integrand : ∀ {u : ℝ}, u ∈ realPosLocus E₀ → u ≠ 0 → φ' u ≠ 0 →
      |φ' u| • g' (φ u) = g₀ u := by
    intro u hu_pos hu_ne hφ'_ne
    have hcub_pos : 0 < realCubic E₀ u := hu_pos
    rw [smul_eq_mul]
    dsimp [g', g₀]
    rw [hφ_cub hu_ne, Real.sqrt_mul hcub_pos.le, Real.sqrt_sq_eq_abs]
    have habs_ne : |φ' u| ≠ 0 := abs_ne_zero.mpr hφ'_ne
    have hsq_ne : Real.sqrt (realCubic E₀ u) ≠ 0 := (Real.sqrt_pos.mpr hcub_pos).ne'
    field_simp [habs_ne, hsq_ne]
  have hφ_inj_of_same_sign : ∀ {u₁ u₂ : ℝ}, u₁ ≠ 0 → u₂ ≠ 0 →
      u₁ * u₂ ≠ γr ^ 2 → φ u₁ = φ u₂ → u₁ = u₂ := by
    intro u₁ u₂ h1 h2 hprod heq
    dsimp [φ] at heq
    have hdiff : (u₁ - u₂) * (u₁ * u₂ - γr ^ 2) = 0 := by
      have hclear : (u₁ + (αr + βr)) * (u₁ * u₂) + γr ^ 2 * u₂ =
          (u₂ + (αr + βr)) * (u₁ * u₂) + γr ^ 2 * u₁ := by
        have hmul := congrArg (fun z ↦ z * (u₁ * u₂)) heq
        have hl : (u₁ + (αr + βr) + γr ^ 2 / u₁) * (u₁ * u₂) =
            (u₁ + (αr + βr)) * (u₁ * u₂) + γr ^ 2 * u₂ := by field_simp [h1]
        have hr : (u₂ + (αr + βr) + γr ^ 2 / u₂) * (u₁ * u₂) =
            (u₂ + (αr + βr)) * (u₁ * u₂) + γr ^ 2 * u₁ := by field_simp [h2]
        linarith
      linear_combination hclear
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hprod))
  let J₁ : Set ℝ := Set.Ioo (-βr) (-γr)
  let J₂ : Set ℝ := Set.Ioo (-γr) (-αr)
  let J₃ : Set ℝ := Set.Ioo 0 γr
  let J₄ : Set ℝ := Set.Ioi γr
  let I₁ : Set ℝ := Set.Ioo 0 d₁r
  let I₂ : Set ℝ := Set.Ioi d₂r
  obtain ⟨himg_J₁', himg_J₂', himg_J₃', himg_J₄'⟩ :=
    landen_interval_images hαr_pos hαr_lt_γr hγr_lt_βr hsqr
  have himg_J₁ : φ '' J₁ = I₁ := by simpa only [φ, J₁, I₁, hd₁r_eq] using himg_J₁'
  have himg_J₂ : φ '' J₂ = I₁ := by simpa only [φ, J₂, I₁, hd₁r_eq] using himg_J₂'
  have himg_J₃ : φ '' J₃ = I₂ := by simpa only [φ, J₃, I₂, hd₂r_eq] using himg_J₃'
  have himg_J₄ : φ '' J₄ = I₂ := by simpa only [φ, J₄, I₂, hd₂r_eq] using himg_J₄'
  have hE₀_locus : realPosLocus E₀ = Set.Ioo (-βr) (-αr) ∪ Set.Ioi 0 := by
    simpa [E₀, αr, βr] using
      realPosLocus_cubicTwoTorsionCurve_eq_union (e₁ := -β) (e₂ := -α) (e₃ := 0)
        (by linarith) (by linarith)
  have hE'_locus : realPosLocus E' = I₁ ∪ I₂ := by
    simpa [E', I₁, I₂, d₁r, d₂r] using
      realPosLocus_cubicTwoTorsionCurve_eq_union (e₁ := 0) (e₂ := d₁) (e₃ := d₂)
        hd₁_pos hd₁_lt_d₂
  have hint_J₁ : (∫ X in I₁, g' X) = ∫ u in J₁, g₀ u := by
    rw [← himg_J₁]
    have hinj : Set.InjOn φ J₁ := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 : u₁ < 0 := by linarith [hu₁.2]
      have h2 : u₂ < 0 := by linarith [hu₂.2]
      have hprod : γr ^ 2 < u₁ * u₂ := by
        have : (-γr) * (-γr) < u₁ * u₂ := by nlinarith [hu₁.2, hu₂.2]
        linarith
      exact hφ_inj_of_same_sign h1.ne h2.ne hprod.ne' heq
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ (hφ_deriv (by linarith [hu.2])).hasDerivWithinAt) hinj g']
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_mem : u ∈ realPosLocus E₀ := by
      rw [hE₀_locus]; exact Or.inl ⟨hu.1, hu.2.trans (by linarith)⟩
    have hu_ne : u ≠ 0 := by linarith [hu.2]
    have hφ'_ne : φ' u ≠ 0 := by
      rw [(hφ_fac hu_ne).2.2.2]
      exact div_ne_zero (mul_ne_zero (by linarith [hu.2]) (by linarith [hu.2])) (pow_ne_zero 2 hu_ne)
    exact hφ_integrand hu_mem hu_ne hφ'_ne
  have hint_J₂ : (∫ X in I₁, g' X) = ∫ u in J₂, g₀ u := by
    rw [← himg_J₂]
    have hinj : Set.InjOn φ J₂ := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 : u₁ < 0 := by linarith [hu₁.2]
      have h2 : u₂ < 0 := by linarith [hu₂.2]
      have hprod : u₁ * u₂ < γr ^ 2 := by
        have : u₁ * u₂ < (-γr) * (-γr) := by nlinarith [hu₁.1, hu₂.1]
        linarith
      exact hφ_inj_of_same_sign h1.ne h2.ne hprod.ne heq
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ (hφ_deriv (by linarith [hu.2])).hasDerivWithinAt) hinj g']
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_mem : u ∈ realPosLocus E₀ := by
      rw [hE₀_locus]; exact Or.inl ⟨(by linarith : -βr < -γr).trans hu.1, hu.2⟩
    have hu_ne : u ≠ 0 := by linarith [hu.2]
    have hφ'_ne : φ' u ≠ 0 := by
      rw [(hφ_fac hu_ne).2.2.2]
      exact div_ne_zero (mul_ne_zero (by linarith [hu.1]) (by linarith [hu.2])) (pow_ne_zero 2 hu_ne)
    exact hφ_integrand hu_mem hu_ne hφ'_ne
  have hint_J₃ : (∫ X in I₂, g' X) = ∫ u in J₃, g₀ u := by
    rw [← himg_J₃]
    have hinj : Set.InjOn φ J₃ := by
      intro u₁ hu₁ u₂ hu₂ heq
      have hprod : u₁ * u₂ < γr ^ 2 := by nlinarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2]
      exact hφ_inj_of_same_sign hu₁.1.ne' hu₂.1.ne' hprod.ne heq
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ (hφ_deriv hu.1.ne').hasDerivWithinAt) hinj g']
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_mem : u ∈ realPosLocus E₀ := by
      rw [hE₀_locus]; exact Or.inr hu.1
    have hφ'_ne : φ' u ≠ 0 := by
      rw [(hφ_fac hu.1.ne').2.2.2]
      exact div_ne_zero (mul_ne_zero (by linarith [hu.1]) (by linarith [hu.2]))
        (pow_ne_zero 2 hu.1.ne')
    exact hφ_integrand hu_mem hu.1.ne' hφ'_ne
  have hint_J₄ : (∫ X in I₂, g' X) = ∫ u in J₄, g₀ u := by
    rw [← himg_J₄]
    have hinj : Set.InjOn φ J₄ := by
      intro u₁ hu₁ u₂ hu₂ heq
      change γr < u₁ at hu₁; change γr < u₂ at hu₂
      have h1 : 0 < u₁ := hγr_pos.trans hu₁
      have h2 : 0 < u₂ := hγr_pos.trans hu₂
      have hprod : γr ^ 2 < u₁ * u₂ := by nlinarith
      exact hφ_inj_of_same_sign h1.ne' h2.ne' hprod.ne' heq
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u hu ↦ (hφ_deriv (hγr_pos.trans hu).ne').hasDerivWithinAt) hinj g']
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    change γr < u at hu
    have hu_pos : 0 < u := hγr_pos.trans hu
    have hu_mem : u ∈ realPosLocus E₀ := by
      rw [hE₀_locus]; exact Or.inr hu_pos
    have hφ'_ne : φ' u ≠ 0 := by
      rw [(hφ_fac hu_pos.ne').2.2.2]
      exact div_ne_zero (mul_ne_zero (by linarith) (by linarith)) (pow_ne_zero 2 hu_pos.ne')
    exact hφ_integrand hu_mem hu_pos.ne' hφ'_ne
  have hint_E₀ : IntegrableOn g₀ (realPosLocus E₀) := integrableOn_realPeriod_integrand E₀
  have hint_E' : IntegrableOn g' (realPosLocus E') := integrableOn_realPeriod_integrand E'
  have hsub_J₁ : J₁ ⊆ realPosLocus E₀ := fun u hu ↦ by
    rw [hE₀_locus]; exact Or.inl ⟨hu.1, hu.2.trans (by linarith)⟩
  have hsub_J₂ : J₂ ⊆ realPosLocus E₀ := fun u hu ↦ by
    rw [hE₀_locus]; exact Or.inl ⟨(by linarith : -βr < -γr).trans hu.1, hu.2⟩
  have hsub_J₃ : J₃ ⊆ realPosLocus E₀ := fun u hu ↦ by
    rw [hE₀_locus]; exact Or.inr hu.1
  have hsub_J₄ : J₄ ⊆ realPosLocus E₀ := fun u hu ↦ by
    rw [hE₀_locus]; exact Or.inr (hγr_pos.trans hu)
  have hsub_left : Set.Ioo (-βr) (-αr) ⊆ realPosLocus E₀ := fun u hu ↦ by
    rw [hE₀_locus]; exact Or.inl hu
  have hsub_right : Set.Ioi (0 : ℝ) ⊆ realPosLocus E₀ := fun u hu ↦ by
    rw [hE₀_locus]; exact Or.inr hu
  have hdisj_I : Disjoint I₁ I₂ := by
    rw [Set.disjoint_left]
    intro X hX₁ hX₂
    have : d₁r < d₂r := by rw [hd₁r_eq, hd₂r_eq]; linarith
    linarith [hX₁.2, show d₂r < X from hX₂]
  have hper_E' : realPeriod E' = (∫ X in I₁, g' X) + (∫ X in I₂, g' X) := by
    unfold realPeriod
    change (∫ X in realPosLocus E', g' X) = _
    rw [hE'_locus]
    exact MeasureTheory.setIntegral_union hdisj_I measurableSet_Ioi
      (hint_E'.mono_set (by rw [hE'_locus]; exact Set.subset_union_left))
      (hint_E'.mono_set (by rw [hE'_locus]; exact Set.subset_union_right))
  have hdisj_E₀ : Disjoint (Set.Ioo (-βr) (-αr)) (Set.Ioi (0 : ℝ)) := by
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    have : u < 0 := hu₁.2.trans (by linarith)
    linarith [show (0 : ℝ) < u from hu₂]
  have hJ12_eq_diff : J₁ ∪ J₂ = Set.Ioo (-βr) (-αr) \ {-γr} := by
    ext u
    simp only [J₁, J₂, Set.mem_union, Set.mem_Ioo, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, h2.trans (by linarith)⟩, h2.ne⟩
      · exact ⟨⟨(by linarith : -βr < -γr).trans h1, h2⟩, h1.ne'⟩
    · rintro ⟨⟨h1, h2⟩, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨hgt, h2⟩
  have hJ34_eq_diff : J₃ ∪ J₄ = Set.Ioi (0 : ℝ) \ {γr} := by
    ext u
    simp only [J₃, J₄, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨h1, h2⟩ | h1)
      · exact ⟨h1, h2.ne⟩
      · exact ⟨hγr_pos.trans h1, h1.ne'⟩
    · rintro ⟨h1, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr hgt
  have hleft_split :
      (∫ u in Set.Ioo (-βr) (-αr), g₀ u) = (∫ u in J₁, g₀ u) + (∫ u in J₂, g₀ u) := by
    have hae : (J₁ ∪ J₂ : Set ℝ) =ᵐ[volume] Set.Ioo (-βr) (-αr) := by
      rw [hJ12_eq_diff]
      exact MeasureTheory.sdiff_null_ae_eq_self (MeasureTheory.measure_singleton (-γr))
    rw [← MeasureTheory.setIntegral_congr_set hae]
    have hdisj12 : Disjoint J₁ J₂ := by
      rw [Set.disjoint_left]; intro u hu₁ hu₂; linarith [hu₁.2, hu₂.1]
    exact MeasureTheory.setIntegral_union hdisj12 measurableSet_Ioo
      (hint_E₀.mono_set hsub_J₁) (hint_E₀.mono_set hsub_J₂)
  have hright_split :
      (∫ u in Set.Ioi (0 : ℝ), g₀ u) = (∫ u in J₃, g₀ u) + (∫ u in J₄, g₀ u) := by
    have hae : (J₃ ∪ J₄ : Set ℝ) =ᵐ[volume] Set.Ioi (0 : ℝ) := by
      rw [hJ34_eq_diff]
      exact MeasureTheory.sdiff_null_ae_eq_self (MeasureTheory.measure_singleton γr)
    rw [← MeasureTheory.setIntegral_congr_set hae]
    have hdisj34 : Disjoint J₃ J₄ := by
      rw [Set.disjoint_left]; intro u hu₁ hu₂; linarith [hu₁.2, show γr < u from hu₂]
    exact MeasureTheory.setIntegral_union hdisj34 measurableSet_Ioi
      (hint_E₀.mono_set hsub_J₃) (hint_E₀.mono_set hsub_J₄)
  have hper_E₀_sum :
      realPeriod E₀ =
        (∫ u in J₁, g₀ u) + (∫ u in J₂, g₀ u) + ((∫ u in J₃, g₀ u) + (∫ u in J₄, g₀ u)) := by
    unfold realPeriod
    change (∫ u in realPosLocus E₀, g₀ u) = _
    rw [hE₀_locus, MeasureTheory.setIntegral_union hdisj_E₀ measurableSet_Ioi
      (hint_E₀.mono_set hsub_left) (hint_E₀.mono_set hsub_right),
      hleft_split, hright_split]
  rw [← hper_E₀, hper_E₀_sum, ← hint_J₁, ← hint_J₂, ← hint_J₃, ← hint_J₄, hper_E']
  ring

end VeluTwoIsogenyFrobeniusAndLandenPeriodHalving

/-! ## Section 2: The Second Non-CM Full-Rational-`2`-Torsion Twist Family `24a3^{(q)}` (`x024Iso3Curve` & `x024Iso3Twist q`) -/

section X024Iso3CurveAndTwistLFunctionAndPeriod

/-- The non-CM modular curve `24a3 = X₀(24) / ⟨(2, 0)⟩ : y² = x(x - 1)(x - 9) = x³ - 10 x² + 9 x`
(`c₄ = 1168`, `Δ = 82944 = 2¹⁰ · 3⁴`, `j = 1556068 / 81 ∉ ℤ`, `#E'(ℚ)_tors = 4`), the unique
non-isomorphic `2`-isogenous partner of `X₀(24) = 24a1` over `ℚ` retaining full rational `2`-torsion
`E'(ℚ)[2] ≅ (ℤ/2ℤ)²`. -/
abbrev x024Iso3Curve : WeierstrassCurve ℚ :=
  cubicTwoTorsionCurve 0 1 9

/-- The quadratic twist family `24a3^{(q)} : y² = x(x - q)(x - 9q) = x³ - 10 q x² + 9 q² x`
(`j = 1556068 / 81 ∉ ℤ`, `c₄ = 1168 q²`, `Δ = 82944 q⁶ = 2¹⁰ · 3⁴ · q⁶`), `2`-isogenous over `ℚ`
to `x024AlgTwist q = X₀(24)^{(q)}`. -/
abbrev x024Iso3Twist (q : ℕ) : WeierstrassCurve ℚ :=
  cubicTwoTorsionCurve 0 (q : ℚ) (9 * (q : ℚ))

theorem x024Iso3Twist_one_eq_x024Iso3Curve : x024Iso3Twist 1 = x024Iso3Curve := by
  dsimp [x024Iso3Twist, x024Iso3Curve]
  norm_num

theorem x024Iso3Twist_h12 {q : ℕ} (hq : 0 < q) : (0 : ℚ) ≠ (q : ℚ) := by
  have : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  linarith

theorem x024Iso3Twist_h23 {q : ℕ} (hq : 0 < q) : (q : ℚ) ≠ 9 * (q : ℚ) := by
  have : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  linarith

theorem x024Iso3Twist_h31 {q : ℕ} (hq : 0 < q) : 9 * (q : ℚ) ≠ (0 : ℚ) := by
  have : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  linarith

theorem x024Iso3Twist_Δ (q : ℕ) : (x024Iso3Twist q).Δ = 82944 * (q : ℚ) ^ 6 := by
  rw [cubicTwoTorsionCurve_Δ]
  ring

theorem x024Iso3Twist_c₄ (q : ℕ) : (x024Iso3Twist q).c₄ = 1168 * (q : ℚ) ^ 2 := by
  dsimp [x024Iso3Twist, cubicTwoTorsionCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]
  ring

instance instIsEllipticX024Iso3Twist (q : ℕ) [hq : NeZero q] :
    (x024Iso3Twist q).IsElliptic :=
  have hpos : 0 < q := Nat.pos_of_ne_zero hq.1
  cubicTwoTorsionCurve_isElliptic (x024Iso3Twist_h12 hpos) (x024Iso3Twist_h23 hpos)
    (x024Iso3Twist_h31 hpos)

instance instIsEllipticX024Iso3Curve : x024Iso3Curve.IsElliptic := by
  rw [← x024Iso3Twist_one_eq_x024Iso3Curve]
  infer_instance

/-- Every twist `x024Iso3Twist q` (`q > 0`) has constant rational `j`-invariant `1556068 / 81`. -/
theorem x024Iso3Twist_j {q : ℕ} (hq : 0 < q) :
    letI : NeZero q := ⟨hq.ne'⟩
    (x024Iso3Twist q).j = (1556068 : ℚ) / 81 := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  unfold WeierstrassCurve.j
  rw [Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    x024Iso3Twist_c₄, x024Iso3Twist_Δ]
  field_simp [hq_ne]
  norm_num

/-- `j(x024Iso3Twist q) = 1556068 / 81 ∉ ℤ`, proving `x024Iso3Twist q` has potentially
multiplicative `3`-adic reduction (`v₃(j) = -4`) and therefore has **no complex multiplication**. -/
theorem x024Iso3Twist_j_not_int {q : ℕ} (hq : 0 < q) :
    letI : NeZero q := ⟨hq.ne'⟩
    ¬ ∃ n : ℤ, (n : ℚ) = (x024Iso3Twist q).j := by
  let _ : NeZero q := ⟨hq.ne'⟩
  rintro ⟨n, hn⟩
  rw [x024Iso3Twist_j hq] at hn
  have h81q : ((81 * n : ℤ) : ℚ) = ((1556068 : ℤ) : ℚ) := by
    push_cast; linarith
  have h81 : 81 * n = 1556068 := Int.cast_injective h81q
  omega

/-- `j(x024Iso3Twist q) = 1556068 / 81 ≠ 35152 / 9 = j(x024AlgTwist q')`, proving that NO twist
`x024Iso3Twist q` is isomorphic (even over `ℚ̄` or `ℂ`) to any twist `x024AlgTwist q'`. -/
theorem x024Iso3Twist_j_ne_x024AlgTwist_j {q q' : ℕ} (hq : 0 < q) (hq' : 0 < q') :
    letI : NeZero q := ⟨hq.ne'⟩
    letI : NeZero q' := ⟨hq'.ne'⟩
    (x024Iso3Twist q).j ≠ (x024AlgTwist q').j := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let _ : NeZero q' := ⟨hq'.ne'⟩
  rw [x024Iso3Twist_j hq, x024Twist_j hq']
  norm_num

/-- Integer Weierstrass model `y² = x³ - 10 x² + 9 x` of `x024Iso3Curve`. -/
def x024Iso3CurveInt : WeierstrassCurve ℤ :=
  cubicCurveOver 0 1 9

/-- Integer Weierstrass model `y² = x³ - 10 q x² + 9 q² x` of `x024Iso3Twist q`. -/
def x024Iso3TwistInt (q : ℕ) : WeierstrassCurve ℤ :=
  cubicCurveOver 0 (q : ℤ) (9 * (q : ℤ))

theorem x024Iso3CurveInt_baseChange_rat :
    x024Iso3CurveInt.baseChange ℚ = x024Iso3Curve := by
  dsimp [x024Iso3CurveInt, x024Iso3Curve]
  rw [cubicCurveOver_baseChange]
  simpa using cubicCurveOver_rat_eq 0 1 9

theorem x024Iso3TwistInt_baseChange_rat (q : ℕ) :
    (x024Iso3TwistInt q).baseChange ℚ = x024Iso3Twist q := by
  dsimp [x024Iso3TwistInt, x024Iso3Twist]
  rw [cubicCurveOver_baseChange]
  simpa using cubicCurveOver_rat_eq 0 (q : ℚ) (9 * (q : ℚ))

theorem x024Iso3CurveInt_Δ_and_c₄ :
    x024Iso3CurveInt.Δ = 82944 ∧ x024Iso3CurveInt.c₄ = 1168 := by
  have hΔ : (x024Iso3CurveInt.Δ : ℚ) = (82944 : ℚ) := by
    have h1 : (x024Iso3CurveInt.baseChange ℚ).Δ = (x024Iso3CurveInt.Δ : ℚ) := by
      simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [x024Iso3CurveInt_baseChange_rat, ← x024Iso3Twist_one_eq_x024Iso3Curve,
      x024Iso3Twist_Δ] at h1
    norm_num at h1
    exact h1.symm
  have hc₄ : (x024Iso3CurveInt.c₄ : ℚ) = (1168 : ℚ) := by
    have h1 : (x024Iso3CurveInt.baseChange ℚ).c₄ = (x024Iso3CurveInt.c₄ : ℚ) := by
      simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
    rw [x024Iso3CurveInt_baseChange_rat, ← x024Iso3Twist_one_eq_x024Iso3Curve,
      x024Iso3Twist_c₄] at h1
    norm_num at h1
    exact h1.symm
  exact ⟨by exact_mod_cast hΔ, by exact_mod_cast hc₄⟩

theorem x024Iso3TwistInt_Δ_and_c₄ (q : ℕ) :
    (x024Iso3TwistInt q).Δ = 82944 * (q : ℤ) ^ 6 ∧
    (x024Iso3TwistInt q).c₄ = 1168 * (q : ℤ) ^ 2 := by
  have hΔ : ((x024Iso3TwistInt q).Δ : ℚ) = ((82944 * (q : ℤ) ^ 6 : ℤ) : ℚ) := by
    have h1 : ((x024Iso3TwistInt q).baseChange ℚ).Δ = ((x024Iso3TwistInt q).Δ : ℚ) := by
      simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [x024Iso3TwistInt_baseChange_rat, x024Iso3Twist_Δ] at h1
    push_cast
    exact h1.symm
  have hc₄ : ((x024Iso3TwistInt q).c₄ : ℚ) = ((1168 * (q : ℤ) ^ 2 : ℤ) : ℚ) := by
    have h1 : ((x024Iso3TwistInt q).baseChange ℚ).c₄ = ((x024Iso3TwistInt q).c₄ : ℚ) := by
      simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
    rw [x024Iso3TwistInt_baseChange_rat, x024Iso3Twist_c₄] at h1
    push_cast
    exact h1.symm
  exact ⟨by exact_mod_cast hΔ, by exact_mod_cast hc₄⟩

private theorem padicValNat_82944_lt_twelve (p : ℕ) (hp : p.Prime) :
    letI : Fact p.Prime := ⟨hp⟩
    padicValNat p 82944 < 12 := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hfac : (82944 : ℕ) = 2 ^ 10 * 81 := by norm_num
    rw [hfac, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by decide)]
    omega
  · by_cases hp3 : p = 3
    · subst hp3
      have hfac : (82944 : ℕ) = 1024 * 3 ^ 4 := by norm_num
      rw [hfac, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.eq_zero_of_not_dvd (by decide), padicValNat.prime_pow]
      omega
    · have hp5 : 5 ≤ p := by
        have h2 := hp.two_le
        by_cases hp4 : p = 4
        · subst hp4; norm_num at hp
        · omega
      by_contra hge
      have hdvd : p ^ 12 ∣ 82944 :=
        (padicValNat_dvd_iff_le (by norm_num)).mpr (Nat.le_of_not_lt hge)
      have hle : p ^ 12 ≤ 82944 := Nat.le_of_dvd (by norm_num) hdvd
      have h5 : 5 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp5 12
      omega

/-- `x024Iso3Curve` (`Δ = 82944 = 2¹⁰ · 3⁴`) is a global minimal Weierstrass model over `ℤ`. -/
theorem x024Iso3Curve_isGlobalMinimalModel : IsGlobalMinimalModel x024Iso3Curve := by
  refine isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve x024Iso3Curve
    ⟨x024Iso3CurveInt, x024Iso3CurveInt_baseChange_rat.symm⟩ (Δ₀ := 82944)
    (by rw [← x024Iso3Twist_one_eq_x024Iso3Curve, x024Iso3Twist_Δ]; norm_num) ?_
  intro p hp
  exact padicValNat_82944_lt_twelve p hp

/-- **Global Minimality of `x024Iso3Twist q`**:
For every prime `q` with `q ≠ 2` and `q ≠ 3` (`Δ = 2¹⁰ · 3⁴ · q⁶`), `x024Iso3Twist q` is a global
minimal Weierstrass model over `ℤ`. -/
theorem x024Iso3Twist_isGlobalMinimalModel (q : ℕ) [hq : Fact q.Prime]
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    IsGlobalMinimalModel (x024Iso3Twist q) := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  refine isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve (x024Iso3Twist q)
    ⟨x024Iso3TwistInt q, (x024Iso3TwistInt_baseChange_rat q).symm⟩ (Δ₀ := 82944 * (q : ℤ) ^ 6)
    (by rw [x024Iso3Twist_Δ]; push_cast; rfl) ?_
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hnatAbs : ((82944 * (q : ℤ) ^ 6 : ℤ)).natAbs = 82944 * q ^ 6 := by
    have hnonneg : (0 : ℤ) ≤ 82944 * (q : ℤ) ^ 6 := by positivity
    have hcast : (((82944 * (q : ℤ) ^ 6 : ℤ).natAbs : ℕ) : ℤ) = ((82944 * q ^ 6 : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg hnonneg]; push_cast; ring
    exact Nat.cast_injective hcast
  rw [hnatAbs, padicValNat.mul (by norm_num) (pow_ne_zero 6 hq.1.ne_zero), padicValNat.pow]
  by_cases hpq : p = q
  · subst hpq
    have hnd : ¬ (p ∣ 82944) := by
      intro hd
      have hfac : (82944 : ℕ) = 2 ^ 10 * 3 ^ 4 := by norm_num
      rw [hfac] at hd
      rcases hp.dvd_mul.mp hd with hd2 | hd3
      · exact hq2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p
          (hp.dvd_of_dvd_pow hd2)).resolve_left hp.ne_one)
      · exact hq3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
          (hp.dvd_of_dvd_pow hd3)).resolve_left hp.ne_one)
    rw [padicValNat.eq_zero_of_not_dvd hnd, padicValNat.self hp.one_lt]
    omega
  · have hndq : ¬ (p ∣ q) := fun hd ↦
      hpq ((hq.1.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
    rw [padicValNat.eq_zero_of_not_dvd hndq, mul_zero, add_zero]
    exact padicValNat_82944_lt_twelve p hp

/-- Finite-field point-count equality `#((x024Iso3TwistInt q).baseChange (ZMod p))(𝔽_p) =
#((x024AlgTwistInt q).baseChange (ZMod p))(𝔽_p)` at every good prime `p ∉ {2, 3}` with `¬ (p ∣ q)`,
valid uniformly for ALL `q : ℕ` (including `q = 1` for the base curves `24a3` and `24a1`). -/
theorem card_x024Iso3TwistInt_zmod_eq_x024AlgTwistInt {q p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hndq : ¬ (p ∣ q)) :
    Nat.card ((x024Iso3TwistInt q).baseChange (ZMod p)).toAffine.Point =
      Nat.card ((x024AlgTwistInt q).baseChange (ZMod p)).toAffine.Point := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2_ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hchar
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p hd).resolve_left hp.1.ne_one)
  have hq_ne : (q : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  let aF : ZMod p := 5 * (q : ZMod p)
  let bF : ZMod p := 4 * (q : ZMod p) ^ 2
  have hb_ne : bF ≠ 0 := by
    dsimp [bF]
    have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
      rw [this]; exact pow_ne_zero 2 h2_ne
    exact mul_ne_zero h4 (pow_ne_zero 2 hq_ne)
  have hd_ne : aF ^ 2 - 4 * bF ≠ 0 := by
    have h9 : aF ^ 2 - 4 * bF = (3 * (q : ZMod p)) ^ 2 := by dsimp [aF, bF]; ring
    rw [h9]
    exact pow_ne_zero 2 (mul_ne_zero h3_ne hq_ne)
  have htgt_eq : (x024Iso3TwistInt q).baseChange (ZMod p) = veluTwoIsogenyTargetCurve aF bF := by
    ext <;>
      simp [x024Iso3TwistInt, cubicCurveOver, veluTwoIsogenyTargetCurve, aF, bF,
        WeierstrassCurve.baseChange, WeierstrassCurve.map] <;>
      ring
  let _ : ((x024Iso3TwistInt q).baseChange (ZMod p)).IsElliptic := by
    rw [htgt_eq]; exact veluTwoIsogenyTargetCurve_isElliptic h2_ne hb_ne hd_ne
  let _ : ((x024AlgTwistInt q).baseChange (ZMod p)).IsElliptic := by
    refine ⟨IsUnit.mk0 _ ?_⟩
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, (x024AlgTwistInt_Δ_and_c₄ q).1]
    have hcast : (((2304 * (q : ℤ) ^ 6 : ℤ) : ZMod p)) =
        (2 : ZMod p) ^ 8 * (3 : ZMod p) ^ 2 * (q : ZMod p) ^ 6 := by
      push_cast; norm_num
    change (((2304 * (q : ℤ) ^ 6 : ℤ) : ZMod p)) ≠ 0
    rw [hcast]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 8 h2_ne) (pow_ne_zero 2 h3_ne))
      (pow_ne_zero 6 hq_ne)
  have htr_iso :=
    trace_frobenius_eq_neg_sum_quadraticChar hchar ((x024Iso3TwistInt q).baseChange (ZMod p))
      (by simp [x024Iso3TwistInt, cubicCurveOver, WeierstrassCurve.baseChange, WeierstrassCurve.map])
      (by simp [x024Iso3TwistInt, cubicCurveOver, WeierstrassCurve.baseChange, WeierstrassCurve.map])
  have htr_alg :=
    trace_frobenius_eq_neg_sum_quadraticChar hchar ((x024AlgTwistInt q).baseChange (ZMod p))
      (by simp [x024AlgTwistInt, cubicCurveOver, WeierstrassCurve.baseChange, WeierstrassCurve.map])
      (by simp [x024AlgTwistInt, cubicCurveOver, WeierstrassCurve.baseChange, WeierstrassCurve.map])
  have hsum_alg :
      (∑ x : ZMod p, quadraticChar (ZMod p)
        (x ^ 3 + ((x024AlgTwistInt q).baseChange (ZMod p)).a₂ * x ^ 2 +
          ((x024AlgTwistInt q).baseChange (ZMod p)).a₄ * x +
          ((x024AlgTwistInt q).baseChange (ZMod p)).a₆)) =
        ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + aF * u ^ 2 + bF * u) := by
    symm
    refine Fintype.sum_equiv (Equiv.addRight (2 * (q : ZMod p))) _ _ fun u ↦ ?_
    congr 1
    change u ^ 3 + aF * u ^ 2 + bF * u =
      (u + 2 * (q : ZMod p)) ^ 3 +
        ((x024AlgTwistInt q).baseChange (ZMod p)).a₂ * (u + 2 * (q : ZMod p)) ^ 2 +
        ((x024AlgTwistInt q).baseChange (ZMod p)).a₄ * (u + 2 * (q : ZMod p)) +
        ((x024AlgTwistInt q).baseChange (ZMod p)).a₆
    dsimp [x024AlgTwistInt, cubicCurveOver, aF, bF,
      WeierstrassCurve.baseChange, WeierstrassCurve.map]
    push_cast
    ring
  have hsum_iso :
      (∑ x : ZMod p, quadraticChar (ZMod p)
        (x ^ 3 + ((x024Iso3TwistInt q).baseChange (ZMod p)).a₂ * x ^ 2 +
          ((x024Iso3TwistInt q).baseChange (ZMod p)).a₄ * x +
          ((x024Iso3TwistInt q).baseChange (ZMod p)).a₆)) =
        ∑ X : ZMod p, quadraticChar (ZMod p) (X ^ 3 + (-2 * aF) * X ^ 2 + (aF ^ 2 - 4 * bF) * X) := by
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    congr 1
    dsimp [x024Iso3TwistInt, cubicCurveOver, aF, bF,
      WeierstrassCurve.baseChange, WeierstrassCurve.map]
    push_cast
    ring
  rw [hsum_alg, veluTwoIsogeny_quadraticChar_sum_eq hchar aF hb_ne] at htr_alg
  rw [hsum_iso] at htr_iso
  omega

/-- Multiplicative extension principle for `WeierstrassCurve.LFunction`: if two rational elliptic
curves agree on all prime powers `p ^ k`, they agree on all `n : ℕ`. -/
theorem ratLFunction_eq_of_forall_prime_pow (W₁ W₂ : WeierstrassCurve ℚ)
    [W₁.IsElliptic] [W₂.IsElliptic]
    (hppow : ∀ (p : ℕ), p.Prime → ∀ k : ℕ, W₁.LFunction (p ^ k) = W₂.LFunction (p ^ k)) :
    ∀ n : ℕ, W₁.LFunction n = W₂.LFunction n := by
  have hex_fac : ∀ {p : ℕ}, p.Prime → ∀ n : ℕ, 1 ≤ n →
      ∃ k m : ℕ, 1 ≤ m ∧ ¬ (p ∣ m) ∧ n = p ^ k * m := by
    intro p hp n
    refine Nat.strong_induction_on n fun n ih hn ↦ ?_
    by_cases hd : p ∣ n
    · obtain ⟨n', rfl⟩ := hd
      have hp2 : 2 ≤ p := hp.two_le
      have hn' : 1 ≤ n' := by
        by_contra h0; push Not at h0
        have : n' = 0 := by omega
        subst this; omega
      obtain ⟨k', m, hm, hnot, rfl⟩ := ih n' (by nlinarith) hn'
      exact ⟨k' + 1, m, hm, hnot, by ring⟩
    · exact ⟨0, n, hn, hd, by simp⟩
  intro n
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hn1 : n = 1
    · subst hn1; simp [ratLFunction_one]
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      obtain ⟨k, m, hm_pos, hnot_dvd, hfac⟩ := hex_fac hp n (by omega)
      have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left k
      by_cases hm1 : m = 1
      · rw [hfac, hm1, mul_one]; exact hppow p hp k
      · have hk_pos : 1 ≤ k := by
          by_contra hk0
          have hk_z : k = 0 := by omega
          rw [hk_z, pow_zero, one_mul] at hfac
          exact hnot_dvd (hfac ▸ Nat.minFac_dvd n)
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        have hm_lt : m < n := by
          rw [hfac]
          calc m = 1 * m := (one_mul m).symm
            _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
        rw [hfac, ratLFunction_mul_of_coprime W₁ hcop, ratLFunction_mul_of_coprime W₂ hcop,
          hppow p hp k, ih m hm_lt]

private theorem x024Iso3CurveInt_no_split_node_three :
    ¬ ∃ x : ZMod 3,
      (x024Iso3CurveInt.c₄ : ZMod 3) * x ^ 2 +
        ((x024Iso3CurveInt.a₁ * x024Iso3CurveInt.c₄ : ℤ) : ZMod 3) * x -
        ((54 * x024Iso3CurveInt.b₆ - 3 * x024Iso3CurveInt.b₂ * x024Iso3CurveInt.b₄ +
          x024Iso3CurveInt.a₂ * x024Iso3CurveInt.c₄ : ℤ) : ZMod 3) = 0 := by
  dsimp [x024Iso3CurveInt, cubicCurveOver, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

private theorem x024Iso3TwistInt_split_node_three_eval :
    ((1168 : ZMod 3) * (2 : ZMod 3) ^ 2 * (1 : ZMod 3) ^ 2 +
      0 * ((1168 : ZMod 3) * (2 : ZMod 3) ^ 2) * 1 -
      (54 * (0 + 4 * -(0 * (2 : ZMod 3) * (9 * (2 : ZMod 3)))) -
        3 * (0 + 4 * -(0 + (2 : ZMod 3) + 9 * (2 : ZMod 3))) *
          (2 * (0 * (2 : ZMod 3) + (2 : ZMod 3) * (9 * (2 : ZMod 3)) + 9 * (2 : ZMod 3) * 0) + 0) +
        -(0 + (2 : ZMod 3) + 9 * (2 : ZMod 3)) * ((1168 : ZMod 3) * (2 : ZMod 3) ^ 2))) = 0 := by
  decide

private theorem legendreSym_three_two_eq_neg_one : legendreSym 3 (2 : ℤ) = -1 := by
  decide

/-- **Exact Hasse–Weil `LFunction` Isogeny Invariance Between `x024Iso3Curve` (`24a3`) and
`x024AlgCurve` (`X₀(24) = 24a1`) Across All `n : ℕ`**. -/
theorem x024Iso3Curve_LFunction_eq_x024AlgCurve (n : ℕ) :
    x024Iso3Curve.LFunction n = x024AlgCurve.LFunction n := by
  have hmin_iso := x024Iso3Curve_isGlobalMinimalModel.2
  have hbc_iso : x024Iso3CurveInt.baseChange ℚ = x024Iso3Curve := x024Iso3CurveInt_baseChange_rat
  let _ : (x024Iso3CurveInt.baseChange ℚ).IsElliptic := by
    rw [hbc_iso]; infer_instance
  have hΔ_iso : x024Iso3CurveInt.Δ = 82944 := x024Iso3CurveInt_Δ_and_c₄.1
  have hc₄_iso : x024Iso3CurveInt.c₄ = 1168 := x024Iso3CurveInt_Δ_and_c₄.2
  obtain ⟨hL1_alg, _, hL2_alg, hL3_alg, hLgood_alg⟩ := x024AlgCurve_LFunction_characterization
  refine ratLFunction_eq_of_forall_prime_pow x024Iso3Curve x024AlgCurve (fun p hp ↦ ?_) n
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    intro k
    rcases k with _ | k
    · simp [ratLFunction_one, hL1_alg]
    · let _ : WeierstrassCurve.IsMinimal ℤ_[2] ((x024Iso3CurveInt.baseChange ℚ).baseChange ℚ_[2]) := by
        rw [hbc_iso]; exact hmin_iso 2
      have h0 : x024Iso3Curve.LFunction (2 ^ (k + 1)) = 0 := by
        rw [← hbc_iso]
        exact ratLFunction_additive_prime_pow_succ x024Iso3CurveInt 2
          (by rw [hΔ_iso]; decide) (by rw [hc₄_iso]; decide) k
      rw [h0, hL2_alg k]
  · by_cases hp3 : p = 3
    · subst hp3
      let _ : WeierstrassCurve.IsMinimal ℤ_[3] ((x024Iso3CurveInt.baseChange ℚ).baseChange ℚ_[3]) := by
        rw [hbc_iso]; exact hmin_iso 3
      have hmult :=
        (ratLFunction_multiplicative_prime_pow x024Iso3CurveInt 3
          (by rw [hΔ_iso]; decide) (by rw [hc₄_iso]; decide)).2
      intro k
      rw [← hbc_iso, hmult x024Iso3CurveInt_no_split_node_three k, hL3_alg k]
    · let _ : WeierstrassCurve.IsMinimal ℤ_[p] ((x024Iso3CurveInt.baseChange ℚ).baseChange ℚ_[p]) := by
        rw [hbc_iso]; exact hmin_iso p
      have hnot_dvd : ¬ ((p : ℤ) ∣ x024Iso3CurveInt.Δ) := by
        rw [hΔ_iso]
        intro hd
        have hnat : p ∣ 82944 := Int.natCast_dvd_natCast.mp hd
        have hfac : (82944 : ℕ) = 2 ^ 10 * 3 ^ 4 := by norm_num
        rw [hfac] at hnat
        rcases hp.dvd_mul.mp hnat with hd2 | hd3
        · exact hp2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p
            (hp.dvd_of_dvd_pow hd2)).resolve_left hp.ne_one)
        · exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
            (hp.dvd_of_dvd_pow hd3)).resolve_left hp.ne_one)
      have hgood_iso := ratLFunction_good_prime_and_recurrence x024Iso3CurveInt p hnot_dvd
      have hcard_eq :
          Nat.card (x024Iso3CurveInt.baseChange (ZMod p)).toAffine.Point =
            Nat.card (x024AlgCurveInt.baseChange (ZMod p)).toAffine.Point := by
        have h1_iso : x024Iso3TwistInt 1 = x024Iso3CurveInt := by
          ext <;> simp [x024Iso3TwistInt, x024Iso3CurveInt, cubicCurveOver]
        have h1_alg : x024AlgTwistInt 1 = x024AlgCurveInt := by
          ext <;> simp [x024AlgTwistInt, x024AlgCurveInt, cubicCurveOver]
        rw [← h1_iso, ← h1_alg]
        exact card_x024Iso3TwistInt_zmod_eq_x024AlgTwistInt hp2 hp3
          (fun hd ↦ hp.ne_one (Nat.dvd_one.mp hd))
      have hLp : x024Iso3Curve.LFunction p = x024AlgCurve.LFunction p := by
        rw [← hbc_iso, hgood_iso.1, (hLgood_alg hp hp2 hp3).1, hcard_eq]
      intro k
      refine Nat.strong_induction_on k fun k ih ↦ ?_
      match k with
      | 0 => simp [ratLFunction_one, hL1_alg]
      | 1 => simpa using hLp
      | m + 2 =>
        have hrec_iso := hgood_iso.2 m
        rw [hbc_iso] at hrec_iso
        rw [hrec_iso, (hLgood_alg hp hp2 hp3).2 m, hLp,
          ih (m + 1) (by omega), ih m (by omega)]

theorem x024Iso3Curve_LSeries_eq_x024AlgCurve (s : ℂ) :
    x024Iso3Curve.LSeries s = x024AlgCurve.LSeries s := by
  unfold WeierstrassCurve.LSeries
  congr 1
  funext n
  dsimp only [Function.comp_apply]
  rw [x024Iso3Curve_LFunction_eq_x024AlgCurve n]

/-- **Exact Hasse–Weil `LFunction` Isogeny Invariance Between `x024Iso3Twist q` (`24a3^{(q)}`) and
`x024AlgTwist q` (`24a1^{(q)}`) Across All `n : ℕ` (`q` Prime, `q % 24 = 5`)**. -/
theorem x024Iso3Twist_LFunction_eq_x024AlgTwist (q : ℕ) [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) (n : ℕ) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    (x024Iso3Twist q).LFunction n = (x024AlgTwist q).LFunction n := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  have hmin_iso := (x024Iso3Twist_isGlobalMinimalModel q hq2 hq3).2
  have hmin_alg := (x024Twist_isGlobalMinimalModel q hq2 hq3).2
  have hbc_iso : (x024Iso3TwistInt q).baseChange ℚ = x024Iso3Twist q :=
    x024Iso3TwistInt_baseChange_rat q
  have hbc_alg : (x024AlgTwistInt q).baseChange ℚ = x024AlgTwist q :=
    x024AlgTwistInt_baseChange_rat q
  let _ : ((x024Iso3TwistInt q).baseChange ℚ).IsElliptic := by rw [hbc_iso]; infer_instance
  let _ : ((x024AlgTwistInt q).baseChange ℚ).IsElliptic := by rw [hbc_alg]; infer_instance
  have hΔ_iso := (x024Iso3TwistInt_Δ_and_c₄ q).1
  have hc₄_iso := (x024Iso3TwistInt_Δ_and_c₄ q).2
  have hΔ_alg := (x024AlgTwistInt_Δ_and_c₄ q).1
  refine ratLFunction_eq_of_forall_prime_pow (x024Iso3Twist q) (x024AlgTwist q) (fun p hp ↦ ?_) n
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    intro k
    rcases k with _ | k
    · simp [ratLFunction_one]
    · let _ : WeierstrassCurve.IsMinimal ℤ_[2] (((x024Iso3TwistInt q).baseChange ℚ).baseChange ℚ_[2]) := by
        rw [hbc_iso]; exact hmin_iso 2
      have h0_iso : (x024Iso3Twist q).LFunction (2 ^ (k + 1)) = 0 := by
        rw [← hbc_iso]
        refine ratLFunction_additive_prime_pow_succ (x024Iso3TwistInt q) 2 ?_ ?_ k
        · rw [hΔ_iso]; exact dvd_mul_of_dvd_left (by decide) _
        · rw [hc₄_iso]; exact dvd_mul_of_dvd_left (by decide) _
      have h0_alg : (x024AlgTwist q).LFunction (2 ^ (k + 1)) = 0 := by
        rw [x024AlgTwist_LFunction_eq_legendreSym_mul q hq24 (2 ^ (k + 1)),
          x024AlgCurve_LFunction_characterization.2.2.1 k, mul_zero]
      rw [h0_iso, h0_alg]
  · by_cases hp3 : p = 3
    · subst hp3
      let _ : WeierstrassCurve.IsMinimal ℤ_[3] (((x024Iso3TwistInt q).baseChange ℚ).baseChange ℚ_[3]) := by
        rw [hbc_iso]; exact hmin_iso 3
      have hΔ3 : (3 : ℤ) ∣ (x024Iso3TwistInt q).Δ := by
        rw [hΔ_iso]; exact dvd_mul_of_dvd_left (by decide) _
      have hq_z3 : (q : ZMod 3) = 2 := by
        have hq_decomp : q = 3 * (q / 3) + 2 := by omega
        conv_lhs => rw [hq_decomp]
        push_cast
        have h30 : (3 : ZMod 3) = 0 := rfl
        rw [h30, zero_mul, zero_add]
      have hc₄3 : ¬ ((3 : ℤ) ∣ (x024Iso3TwistInt q).c₄) := by
        rw [hc₄_iso]
        intro hd
        have hnat : 3 ∣ 1168 * q ^ 2 := by
          have hc : ((1168 * q ^ 2 : ℕ) : ℤ) = 1168 * (q : ℤ) ^ 2 := by push_cast; ring
          rw [← hc] at hd
          exact Int.natCast_dvd_natCast.mp hd
        rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp hnat with h1168 | hq2_dvd
        · norm_num at h1168
        · exact hq3 ((hq.1.eq_one_or_self_of_dvd 3
            (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hq2_dvd)).resolve_left (by decide)).symm
      have hmult :=
        (ratLFunction_multiplicative_prime_pow (x024Iso3TwistInt q) 3 hΔ3 hc₄3).1
      have hnode : ∃ x : ZMod 3,
          ((x024Iso3TwistInt q).c₄ : ZMod 3) * x ^ 2 +
            (((x024Iso3TwistInt q).a₁ * (x024Iso3TwistInt q).c₄ : ℤ) : ZMod 3) * x -
            ((54 * (x024Iso3TwistInt q).b₆ -
              3 * (x024Iso3TwistInt q).b₂ * (x024Iso3TwistInt q).b₄ +
              (x024Iso3TwistInt q).a₂ * (x024Iso3TwistInt q).c₄ : ℤ) : ZMod 3) = 0 := by
        refine ⟨1, ?_⟩
        rw [hc₄_iso]
        dsimp [x024Iso3TwistInt, cubicCurveOver, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆]
        push_cast
        rw [hq_z3]
        exact x024Iso3TwistInt_split_node_three_eval
      have hleg3 : legendreSym q ((3 : ℕ) : ℤ) = -1 := by
        have hq4 : q % 4 = 1 := by omega
        rw [← legendreSym.quadratic_reciprocity_one_mod_four hq4 (by decide : 3 ≠ 2)]
        have hq_eq : (q : ℤ) = 2 + 3 * ((q / 3 : ℕ) : ℤ) := by omega
        rw [hq_eq, legendreSym.mod 3 (2 + 3 * ((q / 3 : ℕ) : ℤ))]
        have hmod : (2 + 3 * ((q / 3 : ℕ) : ℤ)) % ((3 : ℕ) : ℤ) = (2 : ℤ) % ((3 : ℕ) : ℤ) :=
          Int.add_mul_emod_self_left 2 3 ((q / 3 : ℕ) : ℤ)
        rw [hmod, ← legendreSym.mod 3 2]
        have hinst : (‹Fact (Nat.Prime 3)› : Fact (Nat.Prime 3)) = ⟨Nat.prime_three⟩ :=
          Subsingleton.elim _ _
        rw [hinst]
        exact legendreSym_three_two_eq_neg_one
      intro k
      rw [← hbc_iso, hmult hnode k, x024AlgTwist_LFunction_eq_legendreSym_mul q hq24 (3 ^ k),
        x024AlgCurve_LFunction_characterization.2.2.2.1 k,
        Nat.cast_pow, ← legendreSym.hom_apply, map_pow, legendreSym.hom_apply, hleg3,
        ← mul_pow]
      norm_num
    · by_cases hpq : p = q
      · subst hpq
        intro k
        rcases k with _ | k
        · simp [ratLFunction_one]
        · let _ : WeierstrassCurve.IsMinimal ℤ_[p] (((x024Iso3TwistInt p).baseChange ℚ).baseChange ℚ_[p]) := by
            rw [hbc_iso]; exact hmin_iso p
          have h0_iso : (x024Iso3Twist p).LFunction (p ^ (k + 1)) = 0 := by
            rw [← hbc_iso]
            refine ratLFunction_additive_prime_pow_succ (x024Iso3TwistInt p) p ?_ ?_ k
            · rw [hΔ_iso]; exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by decide)) _
            · rw [hc₄_iso]; exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by decide)) _
          have h0_alg : (x024AlgTwist p).LFunction (p ^ (k + 1)) = 0 := by
            rw [x024AlgTwist_LFunction_eq_legendreSym_mul p hq24 (p ^ (k + 1)),
              Nat.cast_pow, ← legendreSym.hom_apply, map_pow, legendreSym.hom_apply]
            have hp0 : legendreSym p (p : ℤ) = 0 := by
              rw [legendreSym.eq_zero_iff, Int.cast_natCast, ZMod.natCast_self]
            rw [hp0, zero_pow (Nat.succ_ne_zero k), zero_mul]
          rw [h0_iso, h0_alg]
      · -- Good prime `p ∉ {2, 3, q}`:
        let _ : WeierstrassCurve.IsMinimal ℤ_[p] (((x024Iso3TwistInt q).baseChange ℚ).baseChange ℚ_[p]) := by
          rw [hbc_iso]; exact hmin_iso p
        let _ : WeierstrassCurve.IsMinimal ℤ_[p] (((x024AlgTwistInt q).baseChange ℚ).baseChange ℚ_[p]) := by
          rw [hbc_alg]; exact hmin_alg p
        have hndq : ¬ (p ∣ q) := fun hd ↦
          hpq ((hq.1.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
        have hnot_dvd_iso : ¬ ((p : ℤ) ∣ (x024Iso3TwistInt q).Δ) := by
          rw [hΔ_iso]
          intro hd
          have hnat : p ∣ 82944 * q ^ 6 := by
            have hcast : ((82944 * q ^ 6 : ℕ) : ℤ) = 82944 * (q : ℤ) ^ 6 := by push_cast; ring
            rw [← hcast] at hd
            exact Int.natCast_dvd_natCast.mp hd
          rcases hp.dvd_mul.mp hnat with h8 | hq6
          · have hfac : (82944 : ℕ) = 2 ^ 10 * 3 ^ 4 := by norm_num
            rw [hfac] at h8
            rcases hp.dvd_mul.mp h8 with hd2 | hd3
            · exact hp2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p
                (hp.dvd_of_dvd_pow hd2)).resolve_left hp.ne_one)
            · exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
                (hp.dvd_of_dvd_pow hd3)).resolve_left hp.ne_one)
          · exact hndq (hp.dvd_of_dvd_pow hq6)
        have hnot_dvd_alg : ¬ ((p : ℤ) ∣ (x024AlgTwistInt q).Δ) := by
          rw [hΔ_alg]
          intro hd
          have hnat : p ∣ 2304 * q ^ 6 := by
            have hcast : ((2304 * q ^ 6 : ℕ) : ℤ) = 2304 * (q : ℤ) ^ 6 := by push_cast; ring
            rw [← hcast] at hd
            exact Int.natCast_dvd_natCast.mp hd
          rcases hp.dvd_mul.mp hnat with h2304 | hq6
          · have hfac : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
            rw [hfac] at h2304
            rcases hp.dvd_mul.mp h2304 with hd2 | hd3
            · exact hp2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p
                (hp.dvd_of_dvd_pow hd2)).resolve_left hp.ne_one)
            · exact hp3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p
                (hp.dvd_of_dvd_pow hd3)).resolve_left hp.ne_one)
          · exact hndq (hp.dvd_of_dvd_pow hq6)
        have hgood_iso := ratLFunction_good_prime_and_recurrence (x024Iso3TwistInt q) p hnot_dvd_iso
        have hgood_alg := ratLFunction_good_prime_and_recurrence (x024AlgTwistInt q) p hnot_dvd_alg
        have hLp : (x024Iso3Twist q).LFunction p = (x024AlgTwist q).LFunction p := by
          rw [← hbc_iso, ← hbc_alg, hgood_iso.1, hgood_alg.1,
            card_x024Iso3TwistInt_zmod_eq_x024AlgTwistInt hp2 hp3 hndq]
        intro k
        refine Nat.strong_induction_on k fun k ih ↦ ?_
        match k with
        | 0 => simp [ratLFunction_one]
        | 1 => simpa using hLp
        | m + 2 =>
          have hrec_iso := hgood_iso.2 m
          have hrec_alg := hgood_alg.2 m
          rw [hbc_iso] at hrec_iso
          rw [hbc_alg] at hrec_alg
          rw [hrec_iso, hrec_alg, hLp, ih (m + 1) (by omega), ih m (by omega)]

/-- Explicit Legendre-twist formula `(x024Iso3Twist q).LFunction n = legendreSym q n * x024AlgCurve.LFunction n`
across all `n : ℕ` for every prime `q` with `q % 24 = 5`. -/
theorem x024Iso3Twist_LFunction_eq_legendreSym_mul (q : ℕ) [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) (n : ℕ) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    (x024Iso3Twist q).LFunction n = legendreSym q (n : ℤ) * x024AlgCurve.LFunction n := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  rw [x024Iso3Twist_LFunction_eq_x024AlgTwist q hq24 n,
    x024AlgTwist_LFunction_eq_legendreSym_mul q hq24 n]

/-- Exact complex `LSeries` equality `(x024Iso3Twist q).LSeries s = (x024AlgTwist q).LSeries s`
for every prime `q` with `q % 24 = 5` and every `s : ℂ`. -/
theorem x024Iso3Twist_LSeries_eq_x024AlgTwist (q : ℕ) [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) (s : ℂ) :
    letI : NeZero q := ⟨hq.1.ne_zero⟩
    (x024Iso3Twist q).LSeries s = (x024AlgTwist q).LSeries s := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  unfold WeierstrassCurve.LSeries
  congr 1
  funext n
  dsimp only [Function.comp_apply]
  rw [x024Iso3Twist_LFunction_eq_x024AlgTwist q hq24 n]

/-- Entire Hasse–Weil `L`-function equivalence: `L_an` is an entire analytic continuation of
`(x024Iso3Twist q).LSeries` iff `L_an` is an entire analytic continuation of
`(x024AlgTwist q).LSeries`. -/
theorem hasEntireHasseWeilL_x024Iso3Twist_iff (q : ℕ) [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) (L_an : ℂ → ℂ) :
    HasEntireHasseWeilL (x024Iso3Twist q) L_an ↔
      HasEntireHasseWeilL (x024AlgTwist q) L_an := by
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  unfold HasEntireHasseWeilL
  simp_rw [x024Iso3Twist_LSeries_eq_x024AlgTwist q hq24]

/-- **Exact Archimedean Real-Period Halving `realPeriod x024Iso3Curve = (1 / 2) * realPeriod x024AlgCurve`**. -/
theorem realPeriod_x024Iso3Curve_eq_half :
    realPeriod x024Iso3Curve = (1 / 2 : ℝ) * realPeriod x024AlgCurve := by
  have h :=
    realPeriod_veluSplitTwoIsogeny_eq_half (e₁ := -2) (e₂ := 1) (e₃ := 2) (γ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  have hd1 : ((2 : ℚ) - 1 + (2 - -2) - 2 * 2) = 1 := by norm_num
  have hd2 : ((2 : ℚ) - 1 + (2 - -2) + 2 * 2) = 9 := by norm_num
  rw [hd1, hd2] at h
  exact h

/-- **Exact Archimedean Real-Period Halving Across All Twists `24a3^{(q)}`**:
For every `0 < q`, `realPeriod (x024Iso3Twist q) = (1 / 2 : ℝ) * realPeriod (x024AlgTwist q)`. -/
theorem realPeriod_x024Iso3Twist_eq_half {q : ℕ} (hq : 0 < q) :
    realPeriod (x024Iso3Twist q) = (1 / 2 : ℝ) * realPeriod (x024AlgTwist q) := by
  have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have h :=
    realPeriod_veluSplitTwoIsogeny_eq_half
      (e₁ := -2 * (q : ℚ)) (e₂ := (q : ℚ)) (e₃ := 2 * (q : ℚ)) (γ := 2 * (q : ℚ))
      (by linarith) (by linarith) (by linarith) (by ring)
  dsimp only at h
  have hd1 : (2 * (q : ℚ) - (q : ℚ) + (2 * (q : ℚ) - -2 * (q : ℚ)) - 2 * (2 * (q : ℚ))) =
      (q : ℚ) := by ring
  have hd2 : (2 * (q : ℚ) - (q : ℚ) + (2 * (q : ℚ) - -2 * (q : ℚ)) + 2 * (2 * (q : ℚ))) =
      9 * (q : ℚ) := by ring
  rw [hd1, hd2] at h
  exact h

end X024Iso3CurveAndTwistLFunctionAndPeriod

end TruthMines.StrongBsdAndTamagawa

end
