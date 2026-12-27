module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.IndexFormula
public import TruthMines.Core.NumberTheory.EllipticArithmetic.TwoIsogeny
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.ShaBaseChange

/-!
# Degree-two isogeny height, Kummer, regulator and Sha comparisons

Establishes the canonical-height, Mordell–Weil and Sha arithmetic comparisons for elliptic curves
`E_{a, b} = twoIsogenyCurve F a b` and `E'_{a, b} = twoIsogenyCodomain F a b` over an arbitrary
algebraic number field `F : IntermediateField ℚ ℂ` (`r = rank E_{a, b}(F) ≥ 0` arbitrary):

1. **Exact Canonical Height and Pairing Doubling (`numberFieldNeronTateHeight_twoIsogenyHom`)**:
   `ĥ_{E'/F}(φ(P)) = 2 ĥ_{E/F}(P)` and `⟨φ(P), φ(Q)⟩_{E'/F} = 2 ⟨P, Q⟩_{E/F}` (and symmetrically
   for the dual `2`-isogeny `φ̂`).
2. **Mordell–Weil Rank Invariance, Global Kummer Index Formula, and Cassels Regulator–Torsion Law**:
   - `finrank_twoIsogenyCodomain_eq`: `Module.finrank ℤ E'(F) = Module.finrank ℤ E(F)`.
   - `card_range_twoIsogenyKummerHom_mul_dual`:
     `#(im δ_φ) · #(im δ_{φ̂}) = 2 ^ (Module.finrank ℤ E(F) + 2)`.
   - `mordellWeilRegulator_twoIsogeny_kummer`:
     `#(im δ_φ) · (#E(F)_tors)² · Reg(E'/F) = #(im δ_{φ̂}) · (#E'(F)_tors)² · Reg(E/F)`.
3. **Tate–Shafarevich `pointSha` `2`-Isogeny Splitting (`pointShaTwoIsogenyHom`)**:
   - `finite_pointSha_twoIsogeny_iff`: `Finite (pointSha F E) ↔ Finite (pointSha F E')`.
   - `pointShaN_twoIsogeny_odd_equiv` & `pointShaPrimary_twoIsogeny_odd_equiv`:
     isomorphism of `m`-torsion (`Odd m`) and `p`-primary subgroups (`Odd p`) of `Ш(E/F)` and `Ш(E'/F)`.
   - `card_ker_mul_card_pointSha_twoIsogeny` & `exists_two_pow_card_pointSha_twoIsogeny`:
     exact kernel–cokernel `Ш`-ratio `#ker(Φ_Ш) · #Ш(E'/F) = #coker(Φ_Ш) · #Ш(E/F)` and `2`-power
     cardinality comparison.
The conditional analytic transfer of StrongBSD requires the local/global
L-series comparison and the Selmer-volume relation; neither is asserted here.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open CategoryTheory Filter Topology groupCohomology Matrix Module WeierstrassCurve
open WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.SingleFold
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Matrix Topology WeierstrassCurve.Affine

/-! ## Section 1: Canonical Height and Pairing Doubling Across Vélu `2`-Isogenies -/

section TwoIsogenyHeights

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

theorem twoIsogenyDualDisc_ne_zero {F : Type*} [Field F] {a b : F}
    (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) :
    (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
  have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : F) ^ 4 * b := by ring
  rw [hid]
  exact mul_ne_zero (pow_ne_zero 4 h2) hb

theorem naiveHeight_twoIsogenyHom_le {a b : K} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ P : (twoIsogenyCurve K a b).toAffine.Point,
      Point.naiveHeight (twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc P) ≤
        2 * Point.naiveHeight P + C₀ := by
  let W : ℝ := (Height.totalWeight K : ℝ) * Real.log 2
  have hW : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  let C₀ : ℝ := 2 * W + Height.logHeight₁ a + Height.logHeight₁ b
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    linarith [Height.zero_le_logHeight₁ a, Height.zero_le_logHeight₁ b]
  refine ⟨C₀, hC₀, fun P ↦ ?_⟩
  rcases P with _ | ⟨x, y, hns⟩
  · change Point.naiveHeight (twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc 0) ≤
      2 * Point.naiveHeight (0 : (twoIsogenyCurve K a b).toAffine.Point) + C₀
    rw [map_zero, nf_naiveHeight_zero_point, nf_naiveHeight_zero_point]
    linarith
  · by_cases hx : x = 0
    · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero (two_ne_zero : (2 : K) ≠ 0) hb hdisc hns hx]
      have horig : twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc
          (twoIsogenyOrigin (two_ne_zero : (2 : K) ≠ 0) hb hdisc) = 0 :=
        twoIsogenyFun_origin (two_ne_zero : (2 : K) ≠ 0) hb hdisc
      rw [horig, nf_naiveHeight_zero_point]
      linarith [nf_naiveHeight_nonneg_point (twoIsogenyCurve K a b)
        (twoIsogenyOrigin (two_ne_zero : (2 : K) ≠ 0) hb hdisc)]
    · have hpt : twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc (Point.some x y hns) =
          twoIsogenyFun (two_ne_zero : (2 : K) ≠ 0) hb hdisc (Point.some x y hns) := rfl
      rw [hpt, twoIsogenyFun_some_of_ne_zero (two_ne_zero : (2 : K) ≠ 0) hb hdisc hns hx,
        Point.naiveHeight_eq_logHeight₁, Point.naiveHeight_eq_logHeight₁]
      dsimp [Point.xRep, twoIsogenyX]
      rw [div_eq_mul_inv]
      have h1 := Height.logHeight₁_add_le (x + a) (b * x⁻¹)
      have h2 := Height.logHeight₁_add_le x a
      have h3 := Height.logHeight₁_mul_le b x⁻¹
      rw [Height.logHeight₁_inv] at h3
      dsimp [C₀, W]
      linarith

theorem numberFieldNeronTateHeight_twoIsogenyHom_le {a b : K}
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    letI : (twoIsogenyCurve K a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain K a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    numberFieldNeronTateHeight (twoIsogenyCodomain K a b)
      (twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc P) ≤
      2 * numberFieldNeronTateHeight (twoIsogenyCurve K a b) P := by
  let _ : (twoIsogenyCurve K a b).IsElliptic :=
    twoIsogenyCurve_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
  let _ : (twoIsogenyCodomain K a b).IsElliptic :=
    twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
  let φ := twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc
  obtain ⟨C₀, _, hC₀⟩ := naiveHeight_twoIsogenyHom_le hb hdisc
  have ht₁ := tendsto_numberFieldNeronTateHeight (twoIsogenyCodomain K a b) (φ P)
  have ht₂ : Tendsto
      (fun n : ℕ ↦ 2 * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * Point.naiveHeight ((2 ^ n) • P)) +
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * C₀)
      atTop (𝓝 (2 * numberFieldNeronTateHeight (twoIsogenyCurve K a b) P + 0)) := by
    refine ((tendsto_numberFieldNeronTateHeight (twoIsogenyCurve K a b) P).const_mul 2).add ?_
    have h4 : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (h4.const_mul (1 / 2 : ℝ)).mul_const C₀
  rw [add_zero] at ht₂
  refine le_of_tendsto_of_tendsto ht₁ ht₂ (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [← map_nsmul φ (2 ^ n) P]
  have hfac : 0 ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n :=
    mul_nonneg (by norm_num) (pow_nonneg (by norm_num) n)
  have hstep := mul_le_mul_of_nonneg_left (hC₀ ((2 ^ n) • P)) hfac
  linarith

theorem numberFieldNeronTateHeight_affineCurveEq {U V : WeierstrassCurve K}
    [U.IsElliptic] [V.IsElliptic] (h : U = V) (P : U.toAffine.Point) :
    numberFieldNeronTateHeight V
      (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine h) P) =
      numberFieldNeronTateHeight U P := by
  subst h
  have hsame : affineCurveEqPointEquiv (rfl : U.toAffine = U.toAffine) P = P := by
    cases P <;> rfl
  rw [hsame]

theorem numberFieldNeronTateHeight_dualTwoIsogenyHom_le {a b : K}
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (Q : (twoIsogenyCodomain K a b).toAffine.Point) :
    letI : (twoIsogenyCurve K a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain K a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    numberFieldNeronTateHeight (twoIsogenyCurve K a b)
      (dualTwoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc Q) ≤
      2 * numberFieldNeronTateHeight (twoIsogenyCodomain K a b) Q := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := twoIsogenyDualDisc_ne_zero h2 hb
  let _ : (twoIsogenyCurve K a b).IsElliptic := twoIsogenyCurve_isElliptic h2 hb hdisc
  let _ : (twoIsogenyCodomain K a b).IsElliptic := twoIsogenyCodomain_isElliptic h2 hb hdisc
  let _ : (twoIsogenyCodomain K (-2 * a) (a ^ 2 - 4 * b)).IsElliptic :=
    twoIsogenyCodomain_isElliptic h2 hdisc hdisc'
  let _ : (twoIsogenyHalfChange h2 • twoIsogenyCurve K a b).IsElliptic :=
    (twoIsogenyHalfChange_smul (a := a) (b := b) h2).symm ▸
      (inferInstance : (twoIsogenyCodomain K (-2 * a) (a ^ 2 - 4 * b)).IsElliptic)
  unfold dualTwoIsogenyHom
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [numberFieldNeronTateHeight_variableChange (twoIsogenyHalfChange h2) (twoIsogenyCurve K a b),
    numberFieldNeronTateHeight_affineCurveEq (twoIsogenyHalfChange_smul (a := a) (b := b) h2).symm]
  exact numberFieldNeronTateHeight_twoIsogenyHom_le hdisc hdisc' Q

/-- **Exact canonical height doubling under a Vélu `2`-isogeny**:
`ĥ_{E'/K}(φ(P)) = 2 · ĥ_{E/K}(P)` for all `P ∈ E_{a, b}(K)`. -/
theorem numberFieldNeronTateHeight_twoIsogenyHom {a b : K}
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    letI : (twoIsogenyCurve K a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain K a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    numberFieldNeronTateHeight (twoIsogenyCodomain K a b)
      (twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc P) =
      2 * numberFieldNeronTateHeight (twoIsogenyCurve K a b) P := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let _ : (twoIsogenyCurve K a b).IsElliptic := twoIsogenyCurve_isElliptic h2 hb hdisc
  let _ : (twoIsogenyCodomain K a b).IsElliptic := twoIsogenyCodomain_isElliptic h2 hb hdisc
  have hle₁ := numberFieldNeronTateHeight_twoIsogenyHom_le hb hdisc P
  have hle₂ := numberFieldNeronTateHeight_dualTwoIsogenyHom_le hb hdisc
    (twoIsogenyHom h2 hb hdisc P)
  rw [dualTwoIsogenyHom_comp_twoIsogenyHom h2 hb hdisc P,
    numberFieldNeronTateHeight_nsmul (twoIsogenyCurve K a b) 2 P] at hle₂
  norm_num at hle₂
  linarith

/-- **Exact canonical height doubling under the dual Vélu `2`-isogeny**:
`ĥ_{E/K}(φ̂(Q)) = 2 · ĥ_{E'/K}(Q)` for all `Q ∈ E'_{a, b}(K)`. -/
theorem numberFieldNeronTateHeight_dualTwoIsogenyHom {a b : K}
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (Q : (twoIsogenyCodomain K a b).toAffine.Point) :
    letI : (twoIsogenyCurve K a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain K a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    numberFieldNeronTateHeight (twoIsogenyCurve K a b)
      (dualTwoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc Q) =
      2 * numberFieldNeronTateHeight (twoIsogenyCodomain K a b) Q := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let _ : (twoIsogenyCurve K a b).IsElliptic := twoIsogenyCurve_isElliptic h2 hb hdisc
  let _ : (twoIsogenyCodomain K a b).IsElliptic := twoIsogenyCodomain_isElliptic h2 hb hdisc
  have hle₁ := numberFieldNeronTateHeight_dualTwoIsogenyHom_le hb hdisc Q
  have hle₂ := numberFieldNeronTateHeight_twoIsogenyHom_le hb hdisc
    (dualTwoIsogenyHom h2 hb hdisc Q)
  rw [twoIsogenyHom_comp_dualTwoIsogenyHom h2 hb hdisc Q,
    numberFieldNeronTateHeight_nsmul (twoIsogenyCodomain K a b) 2 Q] at hle₂
  norm_num at hle₂
  linarith

/-- **Exact Néron–Tate pairing doubling under a Vélu `2`-isogeny**:
`⟨φ(P), φ(Q)⟩_{E'/K} = 2 · ⟨P, Q⟩_{E/K}`. -/
theorem numberFieldNeronTatePairing_twoIsogenyHom {a b : K}
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P Q : (twoIsogenyCurve K a b).toAffine.Point) :
    letI : (twoIsogenyCurve K a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain K a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    numberFieldNeronTatePairing (twoIsogenyCodomain K a b)
      (twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc P)
      (twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc Q) =
      2 * numberFieldNeronTatePairing (twoIsogenyCurve K a b) P Q := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let _ : (twoIsogenyCurve K a b).IsElliptic := twoIsogenyCurve_isElliptic h2 hb hdisc
  let _ : (twoIsogenyCodomain K a b).IsElliptic := twoIsogenyCodomain_isElliptic h2 hb hdisc
  unfold numberFieldNeronTatePairing
  rw [← map_add (twoIsogenyHom h2 hb hdisc) P Q,
    numberFieldNeronTateHeight_twoIsogenyHom hb hdisc (P + Q),
    numberFieldNeronTateHeight_twoIsogenyHom hb hdisc P,
    numberFieldNeronTateHeight_twoIsogenyHom hb hdisc Q]
  ring

theorem numberFieldNeronTatePairing_dualTwoIsogenyHom {a b : K}
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P Q : (twoIsogenyCodomain K a b).toAffine.Point) :
    letI : (twoIsogenyCurve K a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain K a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    numberFieldNeronTatePairing (twoIsogenyCurve K a b)
      (dualTwoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc P)
      (dualTwoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc Q) =
      2 * numberFieldNeronTatePairing (twoIsogenyCodomain K a b) P Q := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let _ : (twoIsogenyCurve K a b).IsElliptic := twoIsogenyCurve_isElliptic h2 hb hdisc
  let _ : (twoIsogenyCodomain K a b).IsElliptic := twoIsogenyCodomain_isElliptic h2 hb hdisc
  unfold numberFieldNeronTatePairing
  rw [← map_add (dualTwoIsogenyHom h2 hb hdisc) P Q,
    numberFieldNeronTateHeight_dualTwoIsogenyHom hb hdisc (P + Q),
    numberFieldNeronTateHeight_dualTwoIsogenyHom hb hdisc P,
    numberFieldNeronTateHeight_dualTwoIsogenyHom hb hdisc Q]
  ring

end TwoIsogenyHeights

/-! ## Section 2: Abstract Isogeny Index Identity, Rank Invariance, and Cassels Regulator Ratio -/

section AbstractIsogenyIndices

/-- Second isomorphism cardinality identity for `R ⊔ K` when `K` is finite:
`#(R ⊓ K) · [R ⊔ K : R] = #K`. -/
private theorem card_inf_mul_relIndex_sup {B : Type*} [AddCommGroup B]
    (R K : AddSubgroup B) [Finite K] :
    Nat.card ↥(R ⊓ K) * R.relIndex (R ⊔ K) = Nat.card K := by
  have heq : (R ⊓ K).addSubgroupOf K = R.addSubgroupOf K := by
    ext x
    simp [AddSubgroup.mem_addSubgroupOf]
  rw [AddSubgroup.relIndex_sup_left]
  change Nat.card ↥(R ⊓ K) * (R.addSubgroupOf K).index = Nat.card K
  have hc : Nat.card ↥((R ⊓ K).addSubgroupOf K) = Nat.card ↥(R ⊓ K) :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe inf_le_right).toEquiv
  rw [← heq, ← hc]
  exact AddSubgroup.card_mul_index _

/-- Universal Herbrand-index multiplication theorem for composable homomorphisms `φ : A →+ B` and
`ψ : B →+ A` whose composite `ψ ∘ φ` has finite kernel:
`φ.range.index * ψ.range.index * #(ψ.comp φ).ker = (ψ.comp φ).range.index * #φ.ker * #ψ.ker`. -/
theorem index_mul_index_mul_card_ker_comp {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (ψ : B →+ A)
    [Finite (ψ.comp φ).ker] [Finite ψ.ker] :
    φ.range.index * ψ.range.index * Nat.card (ψ.comp φ).ker =
      (ψ.comp φ).range.index * Nat.card φ.ker * Nat.card ψ.ker := by
  let Rφ := φ.range
  let Rψ := ψ.range
  let Kψ := ψ.ker
  let R₂ := (ψ.comp φ).range
  let K₂ := (ψ.comp φ).ker
  have hR₂_le : R₂ ≤ Rψ := by
    rintro _ ⟨a, rfl⟩
    exact ⟨φ a, rfl⟩
  have hker_le : φ.ker ≤ K₂ := fun a ha ↦ by
    change ψ (φ a) = 0
    rw [ha, map_zero]
  have _ : Finite φ.ker :=
    Finite.of_injective _ (AddSubgroup.inclusion_injective hker_le)
  have hsup_eq : Rφ ⊔ Kψ = R₂.comap ψ := by
    ext b
    rw [AddSubgroup.mem_sup, AddSubgroup.mem_comap]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, k, hk, rfl⟩
      refine ⟨a, ?_⟩
      change ψ (φ a) = ψ (φ a + k)
      rw [map_add, hk, add_zero]
    · rintro ⟨a, ha⟩
      refine ⟨φ a, ⟨a, rfl⟩, b - φ a, ?_, add_sub_cancel _ _⟩
      change ψ (b - φ a) = 0
      have ha' : ψ (φ a) = ψ b := ha
      rw [map_sub, ha', sub_self]
  have hM_idx : (Rφ ⊔ Kψ).index = R₂.relIndex Rψ := by
    rw [hsup_eq]
    exact AddSubgroup.index_comap R₂ ψ
  have hrel_Kψ : Nat.card ↥(Rφ ⊓ Kψ) * Rφ.relIndex (Rφ ⊔ Kψ) = Nat.card Kψ :=
    card_inf_mul_relIndex_sup Rφ Kψ
  let α : K₂ →+ ↥(Rφ ⊓ Kψ) :=
    (φ.comp K₂.subtype).codRestrict (Rφ ⊓ Kψ) fun x ↦ ⟨⟨x.1, rfl⟩, x.2⟩
  have hα_surj : Function.Surjective α := by
    rintro ⟨b, ⟨a, rfl⟩, hb⟩
    exact ⟨⟨a, hb⟩, Subtype.ext rfl⟩
  have hα_ker : α.ker = φ.ker.addSubgroupOf K₂ := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, Subtype.ext_iff]
    rfl
  have hα_card_ker : Nat.card α.ker = Nat.card φ.ker := by
    rw [hα_ker]
    exact Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hker_le).toEquiv
  have hα_range : α.range = ⊤ := AddMonoidHom.range_eq_top.mpr hα_surj
  have hα_idx : α.ker.index = Nat.card ↥(Rφ ⊓ Kψ) := by
    calc α.ker.index
        = Nat.card α.range := AddSubgroup.index_ker α
      _ = Nat.card (⊤ : AddSubgroup ↥(Rφ ⊓ Kψ)) := by rw [hα_range]
      _ = Nat.card ↥(Rφ ⊓ Kψ) := Nat.card_congr AddSubgroup.topEquiv.toEquiv
  have hK₂_card : Nat.card φ.ker * Nat.card ↥(Rφ ⊓ Kψ) = Nat.card K₂ := by
    rw [← hα_card_ker, ← hα_idx]
    exact AddSubgroup.card_mul_index α.ker
  have hRφ_idx : Rφ.relIndex (Rφ ⊔ Kψ) * (Rφ ⊔ Kψ).index = Rφ.index :=
    AddSubgroup.relIndex_mul_index (le_sup_left : Rφ ≤ Rφ ⊔ Kψ)
  have hR₂_idx : R₂.relIndex Rψ * Rψ.index = R₂.index :=
    AddSubgroup.relIndex_mul_index hR₂_le
  calc Rφ.index * Rψ.index * Nat.card K₂
      = (Rφ.relIndex (Rφ ⊔ Kψ) * (Rφ ⊔ Kψ).index) * Rψ.index *
          (Nat.card φ.ker * Nat.card ↥(Rφ ⊓ Kψ)) := by
        rw [hRφ_idx, hK₂_card]
    _ = (R₂.relIndex Rψ * Rψ.index) * Nat.card φ.ker *
          (Nat.card ↥(Rφ ⊓ Kψ) * Rφ.relIndex (Rφ ⊔ Kψ)) := by
        rw [hM_idx]; ring
    _ = R₂.index * Nat.card φ.ker * Nat.card Kψ := by
        rw [hR₂_idx, hrel_Kψ]

end AbstractIsogenyIndices

section TwoIsogenyMordellWeilAndRegulator

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

theorem twoIsogenyOrigin_ne_zero {F : Type*} [Field F] {a b : F}
    (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    twoIsogenyOrigin h2 hb hdisc ≠ 0 := by
  dsimp [twoIsogenyOrigin]
  rintro ⟨⟩

theorem card_ker_twoIsogenyHom {F : Type*} [Field F] [DecidableEq F] {a b : F}
    (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (twoIsogenyHom h2 hb hdisc).ker = 2 := by
  let T₀ := twoIsogenyOrigin h2 hb hdisc
  have hT₀ : T₀ ≠ 0 := twoIsogenyOrigin_ne_zero h2 hb hdisc
  have hmem0 : (0 : (twoIsogenyCurve F a b).toAffine.Point) ∈
      (twoIsogenyHom h2 hb hdisc).ker := map_zero _
  have hmemT : T₀ ∈ (twoIsogenyHom h2 hb hdisc).ker :=
    (mem_ker_twoIsogenyHom_iff h2 hb hdisc T₀).mpr (Or.inr rfl)
  let e : Bool ≃ (twoIsogenyHom h2 hb hdisc).ker :=
    { toFun := fun b ↦ if b then ⟨T₀, hmemT⟩ else ⟨0, hmem0⟩
      invFun := fun x ↦ decide (x.1 ≠ 0)
      left_inv := fun b ↦ by cases b <;> simp [hT₀]
      right_inv := fun x ↦ by
        rcases (mem_ker_twoIsogenyHom_iff h2 hb hdisc x.1).mp x.2 with hx0 | hxT
        · apply Subtype.ext; simp [hx0]
        · apply Subtype.ext
          change (if decide (x.1 ≠ 0) = true then (⟨T₀, hmemT⟩ : (twoIsogenyHom h2 hb hdisc).ker)
            else ⟨0, hmem0⟩).1 = x.1
          rw [hxT, decide_eq_true hT₀, ite_eq_left rfl] }
  rw [← Nat.card_congr e]
  simp

theorem finite_ker_twoIsogenyHom {F : Type*} [Field F] [DecidableEq F] {a b : F}
    (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Finite (twoIsogenyHom h2 hb hdisc).ker :=
  Nat.finite_of_card_ne_zero (by rw [card_ker_twoIsogenyHom h2 hb hdisc]; decide)

theorem card_ker_dualTwoIsogenyHom {F : Type*} [Field F] [DecidableEq F] {a b : F}
    (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (dualTwoIsogenyHom h2 hb hdisc).ker = 2 := by
  have hdisc' := twoIsogenyDualDisc_ne_zero (a := a) h2 hb
  let T₀ := twoIsogenyOrigin h2 hdisc hdisc'
  have hT₀ : T₀ ≠ 0 := twoIsogenyOrigin_ne_zero h2 hdisc hdisc'
  have hmem0 : (0 : (twoIsogenyCodomain F a b).toAffine.Point) ∈
      (dualTwoIsogenyHom h2 hb hdisc).ker := map_zero _
  have hmemT : T₀ ∈ (dualTwoIsogenyHom h2 hb hdisc).ker :=
    (mem_ker_dualTwoIsogenyHom_iff h2 hb hdisc T₀).mpr (Or.inr rfl)
  let e : Bool ≃ (dualTwoIsogenyHom h2 hb hdisc).ker :=
    { toFun := fun b ↦ if b then ⟨T₀, hmemT⟩ else ⟨0, hmem0⟩
      invFun := fun x ↦ decide (x.1 ≠ 0)
      left_inv := fun b ↦ by cases b <;> simp [hT₀]
      right_inv := fun x ↦ by
        rcases (mem_ker_dualTwoIsogenyHom_iff h2 hb hdisc x.1).mp x.2 with hx0 | hxT
        · apply Subtype.ext; simp [hx0]
        · apply Subtype.ext
          change (if decide (x.1 ≠ 0) = true then (⟨T₀, hmemT⟩ : (dualTwoIsogenyHom h2 hb hdisc).ker)
            else ⟨0, hmem0⟩).1 = x.1
          rw [hxT, decide_eq_true hT₀, ite_eq_left rfl] }
  rw [← Nat.card_congr e]
  simp

theorem finite_ker_dualTwoIsogenyHom {F : Type*} [Field F] [DecidableEq F] {a b : F}
    (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Finite (dualTwoIsogenyHom h2 hb hdisc).ker :=
  Nat.finite_of_card_ne_zero (by rw [card_ker_dualTwoIsogenyHom h2 hb hdisc]; decide)

private theorem mem_torsion_iff_nsmul {M : Type*} [AddCommGroup M] (x : M) :
    x ∈ AddCommGroup.torsion M ↔ ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  change IsOfFinAddOrder x ↔ _
  exact isOfFinAddOrder_iff_nsmul_eq_zero

/-- Induced `ℤ`-linear map on Mordell–Weil lattices modulo torsion `E(K)/tors →ₗ[ℤ] E'(K)/tors`. -/
def twoIsogenyModTorsionLinearMap {a b : K} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    PointsModTorsion (twoIsogenyCurve K a b) →ₗ[ℤ]
      PointsModTorsion (twoIsogenyCodomain K a b) :=
  (QuotientAddGroup.lift (AddCommGroup.torsion (twoIsogenyCurve K a b).toAffine.Point)
    ((modTorsion (twoIsogenyCodomain K a b)).comp
      (twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc))
    fun P hP ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (AddCommGroup.le_comap_torsion (twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc) hP)).toIntLinearMap

def dualTwoIsogenyModTorsionLinearMap {a b : K} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    PointsModTorsion (twoIsogenyCodomain K a b) →ₗ[ℤ]
      PointsModTorsion (twoIsogenyCurve K a b) :=
  (QuotientAddGroup.lift (AddCommGroup.torsion (twoIsogenyCodomain K a b).toAffine.Point)
    ((modTorsion (twoIsogenyCurve K a b)).comp
      (dualTwoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc))
    fun Q hQ ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (AddCommGroup.le_comap_torsion (dualTwoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc) hQ)).toIntLinearMap

theorem twoIsogenyModTorsionLinearMap_injective {a b : K}
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Function.Injective (twoIsogenyModTorsionLinearMap hb hdisc) := by
  let _ : (twoIsogenyCurve K a b).IsElliptic :=
    twoIsogenyCurve_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  have hcomp : dualTwoIsogenyModTorsionLinearMap hb hdisc
      (twoIsogenyModTorsionLinearMap hb hdisc (modTorsion (twoIsogenyCurve K a b) P)) =
      (2 : ℕ) • modTorsion (twoIsogenyCurve K a b) P := by
    change modTorsion (twoIsogenyCurve K a b)
      (dualTwoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc
        (twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc P)) = _
    rw [dualTwoIsogenyHom_comp_twoIsogenyHom, map_nsmul]
  rw [LinearMap.mem_ker.mp hx, map_zero] at hcomp
  have h20 : (2 : ℤ) • modTorsion (twoIsogenyCurve K a b) P = 0 := by
    simpa using hcomp.symm
  exact (smul_eq_zero.mp h20).resolve_left (by decide)

theorem dualTwoIsogenyModTorsionLinearMap_injective {a b : K}
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Function.Injective (dualTwoIsogenyModTorsionLinearMap hb hdisc) := by
  let _ : (twoIsogenyCodomain K a b).IsElliptic :=
    twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨Q, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  have hcomp : twoIsogenyModTorsionLinearMap hb hdisc
      (dualTwoIsogenyModTorsionLinearMap hb hdisc (modTorsion (twoIsogenyCodomain K a b) Q)) =
      (2 : ℕ) • modTorsion (twoIsogenyCodomain K a b) Q := by
    change modTorsion (twoIsogenyCodomain K a b)
      (twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc
        (dualTwoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc Q)) = _
    rw [twoIsogenyHom_comp_dualTwoIsogenyHom, map_nsmul]
  rw [LinearMap.mem_ker.mp hy, map_zero] at hcomp
  have h20 : (2 : ℤ) • modTorsion (twoIsogenyCodomain K a b) Q = 0 := by
    simpa using hcomp.symm
  exact (smul_eq_zero.mp h20).resolve_left (by decide)

/-- **Mordell–Weil rank invariance across Vélu `2`-isogenies** over arbitrary number fields `K`. -/
theorem finrank_twoIsogenyCodomain_eq {a b : K} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    finrank ℤ (twoIsogenyCodomain K a b).toAffine.Point =
      finrank ℤ (twoIsogenyCurve K a b).toAffine.Point := by
  let _ : (twoIsogenyCurve K a b).IsElliptic :=
    twoIsogenyCurve_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
  let _ : (twoIsogenyCodomain K a b).IsElliptic :=
    twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
  rw [← finrank_pointsModTorsion (twoIsogenyCodomain K a b),
    ← finrank_pointsModTorsion (twoIsogenyCurve K a b)]
  exact le_antisymm
    (LinearMap.finrank_le_finrank_of_injective
      (dualTwoIsogenyModTorsionLinearMap_injective hb hdisc))
    (LinearMap.finrank_le_finrank_of_injective
      (twoIsogenyModTorsionLinearMap_injective hb hdisc))

/-- **Tate–Cassels Global `2`-Isogeny Rank–Cokernel Formula**:
`[E'(K) : φ(E(K))] · [E(K) : φ̂(E'(K))] = 2 ^ (rank E(K) + 2)`. -/
theorem index_range_twoIsogenyHom_mul_dual {a b : K} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc).range.index *
      (dualTwoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc).range.index =
      2 ^ (finrank ℤ (twoIsogenyCurve K a b).toAffine.Point + 2) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let E := twoIsogenyCurve K a b
  let E' := twoIsogenyCodomain K a b
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic h2 hb hdisc
  let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic h2 hb hdisc
  let φ := twoIsogenyHom h2 hb hdisc
  let ψ := dualTwoIsogenyHom h2 hb hdisc
  have hcomp_eq : ψ.comp φ = nsmulAddMonoidHom (α := E.toAffine.Point) 2 := by
    ext P
    exact dualTwoIsogenyHom_comp_twoIsogenyHom h2 hb hdisc P
  have _ : Finite (AddCommGroup.torsion E.toAffine.Point) :=
    WeierstrassCurve.Affine.finite_torsion
  have hK2_le_tors : (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker ≤
      AddCommGroup.torsion E.toAffine.Point := fun P hP ↦
    (mem_torsion_iff_nsmul P).mpr ⟨2, Nat.zero_lt_two, hP⟩
  have _ : Finite (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker :=
    Finite.of_injective _ (AddSubgroup.inclusion_injective hK2_le_tors)
  have _ : Finite (ψ.comp φ).ker := hcomp_eq.symm ▸ inferInstance
  have _ : Finite ψ.ker := finite_ker_dualTwoIsogenyHom h2 hb hdisc
  have hind := index_mul_index_mul_card_ker_comp φ ψ
  rw [hcomp_eq, index_nsmul_eq E (by decide : (2 : ℕ) ≠ 0),
    card_ker_twoIsogenyHom h2 hb hdisc, card_ker_dualTwoIsogenyHom h2 hb hdisc] at hind
  have hK2_pos : 0 < Nat.card (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker := Nat.card_pos
  have hrw : 2 ^ finrank ℤ E.toAffine.Point *
      Nat.card (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker * 2 * 2 =
      2 ^ (finrank ℤ E.toAffine.Point + 2) *
        Nat.card (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker := by
    rw [pow_add]
    ring
  rw [hrw] at hind
  exact Nat.eq_of_mul_eq_mul_right hK2_pos hind

/-- **Tate–Cassels Global `2`-Isogeny Kummer Product Formula**:
`#(im δ_φ) · #(im δ_{φ̂}) = 2 ^ (rank E(K) + 2)`, where
`δ_φ : E'(K) →+ Kˣ / (Kˣ)²` and `δ_{φ̂} : E(K) →+ Kˣ / (Kˣ)²` are the global Kummer maps. -/
theorem card_range_twoIsogenyKummerHom_mul_dual {a b : K}
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc)) *
      Nat.card (Set.range (dualTwoIsogenyKummerHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc)) =
      2 ^ (finrank ℤ (twoIsogenyCurve K a b).toAffine.Point + 2) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let _ : CommGroup (Descent.Classes K) := QuotientGroup.Quotient.commGroup (Descent.squares K)
  let δ₁ := twoIsogenyKummerHom h2 hb hdisc
  let δ₂ := dualTwoIsogenyKummerHom h2 hb hdisc
  have h1 : (twoIsogenyHom h2 hb hdisc).range.index = Nat.card (Set.range δ₁) := by
    rw [← ker_twoIsogenyKummerHom_eq_range_twoIsogenyHom h2 hb hdisc]
    exact AddSubgroup.index_ker δ₁
  have h2_eq : (dualTwoIsogenyHom h2 hb hdisc).range.index = Nat.card (Set.range δ₂) := by
    rw [← ker_dualTwoIsogenyKummerHom_eq_range_dualTwoIsogenyHom h2 hb hdisc]
    exact AddSubgroup.index_ker δ₂
  rw [← h1, ← h2_eq]
  exact index_range_twoIsogenyHom_mul_dual hb hdisc

/-- Exact index relation connecting `[E'(K)/tors : φ̄(E(K)/tors)]`, `[E'(K) : φ(E(K))]`,
`#E(K)_tors`, and `#E'(K)_tors`:
`2 · #E'(K)_tors · [E'(K)/tors : φ̄(E(K)/tors)] = [E'(K) : φ(E(K))] · #E(K)_tors`. -/
theorem two_mul_card_torsion_mul_modTorsion_index_twoIsogeny {a b : K}
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    2 * Nat.card (AddCommGroup.torsion (twoIsogenyCodomain K a b).toAffine.Point) *
      (twoIsogenyModTorsionLinearMap hb hdisc).toAddMonoidHom.range.index =
      (twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc).range.index *
        Nat.card (AddCommGroup.torsion (twoIsogenyCurve K a b).toAffine.Point) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let E := twoIsogenyCurve K a b
  let E' := twoIsogenyCodomain K a b
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic h2 hb hdisc
  let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic h2 hb hdisc
  let φ := twoIsogenyHom h2 hb hdisc
  let T := AddCommGroup.torsion E.toAffine.Point
  let T' := AddCommGroup.torsion E'.toAffine.Point
  have _ : Finite T := WeierstrassCurve.Affine.finite_torsion
  have _ : Finite T' := WeierstrassCurve.Affine.finite_torsion
  let φbar := (twoIsogenyModTorsionLinearMap hb hdisc).toAddMonoidHom
  have hsup_eq : φ.range ⊔ T' = φbar.range.comap (modTorsion E') := by
    ext Q
    rw [AddSubgroup.mem_sup, AddSubgroup.mem_comap]
    constructor
    · rintro ⟨_, ⟨P, rfl⟩, t', ht', rfl⟩
      refine ⟨modTorsion E P, ?_⟩
      have ht'0 : modTorsion E' t' = 0 := (QuotientAddGroup.eq_zero_iff t').mpr ht'
      rw [map_add, ht'0, add_zero]
      rfl
    · rintro ⟨q, hq⟩
      obtain ⟨P, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
      have hdiff : Q - φ P ∈ T' := by
        refine (QuotientAddGroup.eq_zero_iff (Q - φ P)).mp ?_
        change modTorsion E' (Q - φ P) = 0
        rw [map_sub]
        have hq' : modTorsion E' (φ P) = modTorsion E' Q := hq
        exact sub_eq_zero.mpr hq'.symm
      exact ⟨φ P, ⟨P, rfl⟩, Q - φ P, hdiff, add_sub_cancel _ _⟩
  have hmod_surj : (modTorsion E').range = ⊤ :=
    AddMonoidHom.range_eq_top.mpr (QuotientAddGroup.mk'_surjective _)
  have hsup_idx : (φ.range ⊔ T').index = φbar.range.index := by
    rw [hsup_eq, AddSubgroup.index_comap φbar.range (modTorsion E'), hmod_surj,
      AddSubgroup.relIndex_top_right]
  have hrel_T' : Nat.card ↥(φ.range ⊓ T') * φ.range.relIndex (φ.range ⊔ T') = Nat.card T' :=
    card_inf_mul_relIndex_sup φ.range T'
  have hker_le_T : φ.ker ≤ T := fun P hP ↦
    (mem_torsion_iff_nsmul P).mpr ⟨2, Nat.zero_lt_two, by
      rw [← dualTwoIsogenyHom_comp_twoIsogenyHom h2 hb hdisc P, hP, map_zero]⟩
  let β : T →+ ↥(φ.range ⊓ T') :=
    (φ.comp T.subtype).codRestrict (φ.range ⊓ T') fun t ↦
      ⟨⟨t.1, rfl⟩, AddCommGroup.le_comap_torsion φ t.2⟩
  have hβ_surj : Function.Surjective β := by
    rintro ⟨Q, ⟨P, rfl⟩, hQ⟩
    obtain ⟨n, hn, hnQ⟩ := (mem_torsion_iff_nsmul (φ P)).mp hQ
    have hP_tors : P ∈ T := by
      refine (mem_torsion_iff_nsmul P).mpr ⟨2 * n, Nat.mul_pos Nat.zero_lt_two hn, ?_⟩
      rw [mul_comm 2 n, mul_nsmul, ← dualTwoIsogenyHom_comp_twoIsogenyHom h2 hb hdisc (n • P),
        map_nsmul, hnQ, map_zero]
    exact ⟨⟨P, hP_tors⟩, Subtype.ext rfl⟩
  have hβ_ker : β.ker = φ.ker.addSubgroupOf T := by
    ext t
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, Subtype.ext_iff]
    rfl
  have hβ_card_ker : Nat.card β.ker = 2 := by
    rw [hβ_ker, Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hker_le_T).toEquiv,
      card_ker_twoIsogenyHom h2 hb hdisc]
  have hβ_range : β.range = ⊤ := AddMonoidHom.range_eq_top.mpr hβ_surj
  have hβ_idx : β.ker.index = Nat.card ↥(φ.range ⊓ T') := by
    calc β.ker.index
        = Nat.card β.range := AddSubgroup.index_ker β
      _ = Nat.card (⊤ : AddSubgroup ↥(φ.range ⊓ T')) := by rw [hβ_range]
      _ = Nat.card ↥(φ.range ⊓ T') := Nat.card_congr AddSubgroup.topEquiv.toEquiv
  have hT_card : 2 * Nat.card ↥(φ.range ⊓ T') = Nat.card T := by
    rw [← hβ_card_ker, ← hβ_idx]
    exact AddSubgroup.card_mul_index β.ker
  have hφ_idx : φ.range.relIndex (φ.range ⊔ T') * (φ.range ⊔ T').index = φ.range.index :=
    AddSubgroup.relIndex_mul_index (le_sup_left : φ.range ≤ φ.range ⊔ T')
  calc 2 * Nat.card T' * φbar.range.index
      = 2 * (Nat.card ↥(φ.range ⊓ T') * φ.range.relIndex (φ.range ⊔ T')) *
          (φ.range ⊔ T').index := by rw [← hrel_T', hsup_idx]
    _ = (φ.range.relIndex (φ.range ⊔ T') * (φ.range ⊔ T').index) *
          (2 * Nat.card ↥(φ.range ⊓ T')) := by ring
    _ = φ.range.index * Nat.card T := by rw [hφ_idx, hT_card]

/-- **Cassels' Global Regulator–Torsion Ratio Formula (Power-of-`2` Cokernel Form)**:
`[E'(K) : φ(E(K))]² · (#E(K)_tors)² · Reg(E'/K) = 2 ^ (rank E(K) + 2) · (#E'(K)_tors)² · Reg(E/K)`. -/
theorem mordellWeilRegulator_twoIsogeny_ratio {a b : K}
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    letI : (twoIsogenyCurve K a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain K a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    (((twoIsogenyHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc).range.index : ℝ) ^ 2) *
      ((Nat.card (AddCommGroup.torsion (twoIsogenyCurve K a b).toAffine.Point) : ℝ) ^ 2) *
      mordellWeilRegulator (twoIsogenyCodomain K a b) =
      (2 : ℝ) ^ (finrank ℤ (twoIsogenyCurve K a b).toAffine.Point + 2) *
        ((Nat.card (AddCommGroup.torsion (twoIsogenyCodomain K a b).toAffine.Point) : ℝ) ^ 2) *
        mordellWeilRegulator (twoIsogenyCurve K a b) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let E := twoIsogenyCurve K a b
  let E' := twoIsogenyCodomain K a b
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic h2 hb hdisc
  let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic h2 hb hdisc
  let φ := twoIsogenyHom h2 hb hdisc
  let φbar := twoIsogenyModTorsionLinearMap hb hdisc
  obtain ⟨P, hP_li, hP_top⟩ := exists_basis_modTorsion E
  have hRegE : numberFieldBsdRegulator E P = mordellWeilRegulator E := by
    rw [numberFieldBsdRegulator_eq_index_sq_mul E P hP_li, hP_top, AddSubgroup.index_top]
    simp
  let hr := (finrank_twoIsogenyCodomain_eq hb hdisc).symm
  let eFin : Fin (finrank ℤ E'.toAffine.Point) ≃ Fin (finrank ℤ E.toAffine.Point) :=
    finCongr hr.symm
  let Q : Fin (finrank ℤ E'.toAffine.Point) → E'.toAffine.Point := fun i ↦ φ (P (eFin i))
  have hQ_mod : ∀ i, modTorsion E' (Q i) = φbar (modTorsion E (P (eFin i))) := fun _ ↦ rfl
  have hQ_li : LinearIndependent ℤ Q := by
    rw [← linearIndependent_modTorsion_iff E' Q]
    have hcomp : modTorsion E' ∘ Q = φbar ∘ (modTorsion E ∘ P) ∘ eFin := funext hQ_mod
    rw [hcomp]
    have hP_mod_li : LinearIndependent ℤ (modTorsion E ∘ P) :=
      (linearIndependent_modTorsion_iff E P).mpr hP_li
    exact (hP_mod_li.comp eFin eFin.injective).map' φbar
      (LinearMap.ker_eq_bot.mpr (twoIsogenyModTorsionLinearMap_injective hb hdisc))
  have hQ_lat : pointLattice E' Q = φbar.toAddMonoidHom.range := by
    ext y
    rw [pointLattice_eq_span]
    constructor
    · intro hy
      have hrange : Set.range (modTorsion E' ∘ Q) ⊆ (φbar.range : Set (PointsModTorsion E')) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨modTorsion E (P (eFin i)), rfl⟩
      exact Submodule.span_le.mpr hrange hy
    · rintro ⟨x, rfl⟩
      have hx_top : x ∈ (⊤ : AddSubgroup (PointsModTorsion E)) := trivial
      rw [← hP_top, pointLattice_eq_span] at hx_top
      have hre : Set.range ((modTorsion E ∘ P) ∘ eFin) = Set.range (modTorsion E ∘ P) := by
        ext z
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨eFin i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨eFin.symm j, by simpa using hj⟩⟩
      have hmap : x ∈ Submodule.span ℤ (Set.range ((modTorsion E ∘ P) ∘ eFin)) := by
        rwa [hre]
      have himg := Submodule.apply_mem_span_image_of_mem_span φbar hmap
      have himg_eq : φbar '' Set.range ((modTorsion E ∘ P) ∘ eFin) =
          Set.range (modTorsion E' ∘ Q) := by
        rw [← Set.range_comp]
        rfl
      rwa [himg_eq] at himg
  have hmat : numberFieldBsdHeightMatrix E' Q =
      (2 : ℝ) • Matrix.reindex eFin.symm eFin.symm (numberFieldBsdHeightMatrix E P) := by
    ext i j
    dsimp [numberFieldBsdHeightMatrix, Q]
    simpa using numberFieldNeronTatePairing_twoIsogenyHom hb hdisc (P (eFin i)) (P (eFin j))
  have hdetQ : numberFieldBsdRegulator E' Q =
      (2 : ℝ) ^ finrank ℤ E.toAffine.Point * numberFieldBsdRegulator E P := by
    unfold numberFieldBsdRegulator
    rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_reindex_self,
      finrank_twoIsogenyCodomain_eq hb hdisc]
  have hRegQ := numberFieldBsdRegulator_eq_index_sq_mul E' Q hQ_li
  rw [hQ_lat, hdetQ, hRegE] at hRegQ
  have hind_nat := two_mul_card_torsion_mul_modTorsion_index_twoIsogeny hb hdisc
  have hind_R : (2 : ℝ) * (Nat.card (AddCommGroup.torsion E'.toAffine.Point) : ℝ) *
      (φbar.toAddMonoidHom.range.index : ℝ) =
      (φ.range.index : ℝ) * (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) := by
    exact_mod_cast hind_nat
  calc ((φ.range.index : ℝ) ^ 2) *
        ((Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ^ 2) *
        mordellWeilRegulator E'
      = ((φ.range.index : ℝ) * (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ)) ^ 2 *
          mordellWeilRegulator E' := by ring
    _ = ((2 : ℝ) * (Nat.card (AddCommGroup.torsion E'.toAffine.Point) : ℝ) *
          (φbar.toAddMonoidHom.range.index : ℝ)) ^ 2 * mordellWeilRegulator E' := by rw [← hind_R]
    _ = (2 : ℝ) ^ 2 * ((Nat.card (AddCommGroup.torsion E'.toAffine.Point) : ℝ) ^ 2) *
          (((φbar.toAddMonoidHom.range.index : ℝ) ^ 2) * mordellWeilRegulator E') := by ring
    _ = (2 : ℝ) ^ 2 * ((Nat.card (AddCommGroup.torsion E'.toAffine.Point) : ℝ) ^ 2) *
          ((2 : ℝ) ^ finrank ℤ E.toAffine.Point * mordellWeilRegulator E) := by rw [← hRegQ]
    _ = (2 : ℝ) ^ (finrank ℤ E.toAffine.Point + 2) *
          ((Nat.card (AddCommGroup.torsion E'.toAffine.Point) : ℝ) ^ 2) *
          mordellWeilRegulator E := by rw [pow_add]; ring

/-- **Cassels' Global Regulator–Torsion–Kummer Formula**:
`#(im δ_φ) · (#E(K)_tors)² · Reg(E'/K) = #(im δ_{φ̂}) · (#E'(K)_tors)² · Reg(E/K)`,
where `2 ^ (rank E(K) + 2)` cancels completely via `#(im δ_φ) · #(im δ_{φ̂}) = 2 ^ (r + 2)`. -/
theorem mordellWeilRegulator_twoIsogeny_kummer {a b : K}
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    letI : (twoIsogenyCurve K a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain K a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : K) ≠ 0) hb hdisc
    (Nat.card (Set.range (twoIsogenyKummerHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc)) : ℝ) *
      ((Nat.card (AddCommGroup.torsion (twoIsogenyCurve K a b).toAffine.Point) : ℝ) ^ 2) *
      mordellWeilRegulator (twoIsogenyCodomain K a b) =
      (Nat.card (Set.range (dualTwoIsogenyKummerHom (two_ne_zero : (2 : K) ≠ 0) hb hdisc)) : ℝ) *
        ((Nat.card (AddCommGroup.torsion (twoIsogenyCodomain K a b).toAffine.Point) : ℝ) ^ 2) *
        mordellWeilRegulator (twoIsogenyCurve K a b) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let E := twoIsogenyCurve K a b
  let E' := twoIsogenyCodomain K a b
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic h2 hb hdisc
  let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic h2 hb hdisc
  let δ₁ := twoIsogenyKummerHom h2 hb hdisc
  let δ₂ := dualTwoIsogenyKummerHom h2 hb hdisc
  let _ : CommGroup (Descent.Classes K) := QuotientGroup.Quotient.commGroup (Descent.squares K)
  have hkum₁ : (twoIsogenyHom h2 hb hdisc).range.index = Nat.card (Set.range δ₁) := by
    rw [← ker_twoIsogenyKummerHom_eq_range_twoIsogenyHom h2 hb hdisc]
    exact AddSubgroup.index_ker δ₁
  have hprod_nat := card_range_twoIsogenyKummerHom_mul_dual hb hdisc
  have hprod_ne : Nat.card (Set.range δ₁) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hprod_nat
    exact pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0) hprod_nat.symm
  have hkum₁_R_ne : (Nat.card (Set.range δ₁) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprod_ne
  have hprod_R : (Nat.card (Set.range δ₁) : ℝ) * (Nat.card (Set.range δ₂) : ℝ) =
      (2 : ℝ) ^ (finrank ℤ E.toAffine.Point + 2) := by
    exact_mod_cast hprod_nat
  have hrat := mordellWeilRegulator_twoIsogeny_ratio hb hdisc
  rw [hkum₁, ← hprod_R] at hrat
  apply mul_left_cancel₀ hkum₁_R_ne
  linear_combination hrat

end TwoIsogenyMordellWeilAndRegulator

/-! ## Section 3: Tate–Shafarevich `pointSha` `2`-Isogeny Splitting and Cardinality Ratios -/

section TwoIsogenySha

theorem baseChange_twoIsogenyCurve_eq {F Ω : Type*} [CommRing F] [CommRing Ω] [Algebra F Ω]
    (a b : F) :
    (twoIsogenyCurve F a b).baseChange Ω =
      twoIsogenyCurve Ω (algebraMap F Ω a) (algebraMap F Ω b) := by
  ext <;> simp [WeierstrassCurve.baseChange, twoIsogenyCurve]

theorem baseChange_twoIsogenyCodomain_eq {F Ω : Type*} [CommRing F] [CommRing Ω] [Algebra F Ω]
    (a b : F) :
    (twoIsogenyCodomain F a b).baseChange Ω =
      twoIsogenyCodomain Ω (algebraMap F Ω a) (algebraMap F Ω b) := by
  ext <;> simp [WeierstrassCurve.baseChange, twoIsogenyCurve, map_ofNat]

def baseChangedTwoIsogenyHom {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [DecidableEq Ω]
    [Algebra F Ω] {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    ((twoIsogenyCurve F a b).toAffine ⁄ Ω).Point →+
      ((twoIsogenyCodomain F a b).toAffine ⁄ Ω).Point :=
  have h2Ω : (2 : Ω) ≠ 0 := by
    have hmap : algebraMap F Ω (2 : F) = (2 : Ω) := map_ofNat (algebraMap F Ω) 2
    rw [← hmap]
    exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr two_ne_zero
  have hbΩ : algebraMap F Ω b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hb
  have hdiscΩ : (algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b ≠ 0 := by
    have hmap : algebraMap F Ω (a ^ 2 - 4 * b) = (algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hmap]
    exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hdisc
  have h₁ : ((twoIsogenyCurve F a b).toAffine ⁄ Ω) =
      (twoIsogenyCurve Ω (algebraMap F Ω a) (algebraMap F Ω b)).toAffine :=
    congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCurve_eq a b)
  have h₂ : (twoIsogenyCodomain Ω (algebraMap F Ω a) (algebraMap F Ω b)).toAffine =
      ((twoIsogenyCodomain F a b).toAffine ⁄ Ω) :=
    congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCodomain_eq a b).symm
  (affineCurveEqPointEquiv h₂).toAddMonoidHom.comp
    ((twoIsogenyHom h2Ω hbΩ hdiscΩ).comp (affineCurveEqPointEquiv h₁).toAddMonoidHom)

def baseChangedDualTwoIsogenyHom {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [DecidableEq Ω]
    [Algebra F Ω] {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    ((twoIsogenyCodomain F a b).toAffine ⁄ Ω).Point →+
      ((twoIsogenyCurve F a b).toAffine ⁄ Ω).Point :=
  have h2Ω : (2 : Ω) ≠ 0 := by
    have hmap : algebraMap F Ω (2 : F) = (2 : Ω) := map_ofNat (algebraMap F Ω) 2
    rw [← hmap]
    exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr two_ne_zero
  have hbΩ : algebraMap F Ω b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hb
  have hdiscΩ : (algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b ≠ 0 := by
    have hmap : algebraMap F Ω (a ^ 2 - 4 * b) = (algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b := by
      simp [map_sub, map_pow, map_mul, map_ofNat]
    rw [← hmap]
    exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr hdisc
  have h₁ : ((twoIsogenyCodomain F a b).toAffine ⁄ Ω) =
      (twoIsogenyCodomain Ω (algebraMap F Ω a) (algebraMap F Ω b)).toAffine :=
    congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCodomain_eq a b)
  have h₂ : (twoIsogenyCurve Ω (algebraMap F Ω a) (algebraMap F Ω b)).toAffine =
      ((twoIsogenyCurve F a b).toAffine ⁄ Ω) :=
    congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCurve_eq a b).symm
  (affineCurveEqPointEquiv h₂).toAddMonoidHom.comp
    ((dualTwoIsogenyHom h2Ω hbΩ hdiscΩ).comp (affineCurveEqPointEquiv h₁).toAddMonoidHom)

theorem affineCurveEqPointEquiv_comp_self_symm {F : Type*} [Field F] [DecidableEq F]
    {U V : WeierstrassCurve.Affine F} (h₁ : U = V) (h₂ : V = U) (P : U.Point) :
    affineCurveEqPointEquiv h₂ (affineCurveEqPointEquiv h₁ P) = P := by
  subst h₁
  cases P <;> rfl

theorem baseChangedDualTwoIsogenyHom_comp_twoIsogenyHom
    {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [DecidableEq Ω] [Algebra F Ω]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : ((twoIsogenyCurve F a b).toAffine ⁄ Ω).Point) :
    baseChangedDualTwoIsogenyHom hb hdisc (baseChangedTwoIsogenyHom hb hdisc P) = (2 : ℕ) • P := by
  unfold baseChangedDualTwoIsogenyHom baseChangedTwoIsogenyHom
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [affineCurveEqPointEquiv_comp_self_symm, dualTwoIsogenyHom_comp_twoIsogenyHom,
    map_nsmul, affineCurveEqPointEquiv_comp_self_symm]

theorem baseChangedTwoIsogenyHom_comp_dualTwoIsogenyHom
    {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [DecidableEq Ω] [Algebra F Ω]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (Q : ((twoIsogenyCodomain F a b).toAffine ⁄ Ω).Point) :
    baseChangedTwoIsogenyHom hb hdisc (baseChangedDualTwoIsogenyHom hb hdisc Q) = (2 : ℕ) • Q := by
  unfold baseChangedDualTwoIsogenyHom baseChangedTwoIsogenyHom
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [affineCurveEqPointEquiv_comp_self_symm, twoIsogenyHom_comp_dualTwoIsogenyHom,
    map_nsmul, affineCurveEqPointEquiv_comp_self_symm]

private theorem twoIsogenyHom_some_of_eq_zero {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x y : K} (hns : (twoIsogenyCurve K a b).toAffine.Nonsingular x y) (hx : x = 0) :
    twoIsogenyHom h2 hb hdisc (Point.some x y hns) = 0 := by
  change twoIsogenyFun h2 hb hdisc (Point.some x y hns) = 0
  rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx, twoIsogenyFun_origin]

private theorem twoIsogenyHom_some_of_ne_zero {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x y : K} (hns : (twoIsogenyCurve K a b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    twoIsogenyHom h2 hb hdisc (Point.some x y hns) =
      Point.some (twoIsogenyX a b x) (twoIsogenyY b x y)
        (twoIsogenyCodomain_nonsingular_of_point h2 hb hdisc hx
          ((twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns)) :=
  twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx

private theorem affineCurveEqPointEquiv_some_ex {K : Type*} [Field K] [DecidableEq K]
    {U V : WeierstrassCurve.Affine K} (h : U = V) {x y : K} (hns : U.Nonsingular x y) :
    ∃ hnsV : V.Nonsingular x y,
      affineCurveEqPointEquiv h (Point.some x y hns) = Point.some (W' := V) x y hnsV := by
  subst h; exact ⟨hns, rfl⟩

private theorem baseChangedTwoIsogenyHom_some_of_eq_zero
    {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [DecidableEq Ω] [Algebra F Ω]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {u v : Ω} (hu_ns : ((twoIsogenyCurve F a b).toAffine ⁄ Ω).Nonsingular u v) (hu0 : u = 0) :
    baseChangedTwoIsogenyHom hb hdisc (Point.some u v hu_ns) = 0 := by
  unfold baseChangedTwoIsogenyHom
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  obtain ⟨hns₁, h₁⟩ := affineCurveEqPointEquiv_some_ex _ hu_ns
  rw [h₁, twoIsogenyHom_some_of_eq_zero _ _ _ hns₁ hu0, map_zero]

private theorem baseChangedTwoIsogenyHom_some_of_ne_zero
    {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [DecidableEq Ω] [Algebra F Ω]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {u v : Ω} (hu_ns : ((twoIsogenyCurve F a b).toAffine ⁄ Ω).Nonsingular u v) (hune : u ≠ 0) :
    ∃ hns' : ((twoIsogenyCodomain F a b).toAffine ⁄ Ω).Nonsingular
        (twoIsogenyX (algebraMap F Ω a) (algebraMap F Ω b) u)
        (twoIsogenyY (algebraMap F Ω b) u v),
      baseChangedTwoIsogenyHom hb hdisc (Point.some u v hu_ns) =
        Point.some (W' := (twoIsogenyCodomain F a b).toAffine ⁄ Ω)
          (twoIsogenyX (algebraMap F Ω a) (algebraMap F Ω b) u)
          (twoIsogenyY (algebraMap F Ω b) u v) hns' := by
  unfold baseChangedTwoIsogenyHom
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  obtain ⟨hns₁, h₁⟩ := affineCurveEqPointEquiv_some_ex (K := Ω) _ hu_ns
  rw [h₁, twoIsogenyHom_some_of_ne_zero _ _ _ hns₁ hune]
  obtain ⟨hns₂, h₂⟩ := affineCurveEqPointEquiv_some_ex (K := Ω)
    (congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCodomain_eq a b).symm) _
  exact ⟨hns₂, h₂⟩

theorem baseChangedTwoIsogenyHom_comm_map
    {F Ω₁ Ω₂ : Type*} [Field F] [CharZero F] [Field Ω₁] [Field Ω₂]
    [DecidableEq Ω₁] [DecidableEq Ω₂] [Algebra F Ω₁] [Algebra F Ω₂]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (σ : Ω₁ →ₐ[F] Ω₂) (P : ((twoIsogenyCurve F a b).toAffine ⁄ Ω₁).Point) :
    baseChangedTwoIsogenyHom hb hdisc (Point.map (W' := (twoIsogenyCurve F a b).toAffine) σ P) =
      Point.map (W' := (twoIsogenyCodomain F a b).toAffine) σ
        (baseChangedTwoIsogenyHom hb hdisc P) := by
  rcases P with _ | ⟨x, y, hns⟩
  · change baseChangedTwoIsogenyHom hb hdisc 0 =
      Point.map (W' := (twoIsogenyCodomain F a b).toAffine) σ (baseChangedTwoIsogenyHom hb hdisc 0)
    simp
  · have hmap_ex : ∃ hnsσ : ((twoIsogenyCurve F a b).toAffine ⁄ Ω₂).Nonsingular (σ x) (σ y),
        Point.map (W' := (twoIsogenyCurve F a b).toAffine) σ (Point.some x y hns) =
          Point.some (σ x) (σ y) hnsσ := by
      rw [Point.map_some]
      exact ⟨_, rfl⟩
    obtain ⟨hnsσ, hmapP⟩ := hmap_ex
    by_cases hx : x = 0
    · have hσx : σ x = 0 := by rw [hx, map_zero]
      rw [hmapP, baseChangedTwoIsogenyHom_some_of_eq_zero hb hdisc hnsσ hσx,
        baseChangedTwoIsogenyHom_some_of_eq_zero hb hdisc hns hx, map_zero]
    · have hσx : σ x ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hx
      obtain ⟨hns₂, hLeq⟩ := baseChangedTwoIsogenyHom_some_of_ne_zero hb hdisc hnsσ hσx
      obtain ⟨hns₁, hReq⟩ := baseChangedTwoIsogenyHom_some_of_ne_zero hb hdisc hns hx
      rw [hmapP, hLeq, hReq, Point.map_some, Point.some.injEq]
      simp only [twoIsogenyX, twoIsogenyY, map_add, map_sub, map_mul, map_div₀, map_one, map_pow,
        AlgHom.commutes]
      exact ⟨trivial, trivial⟩

private theorem baseChangedDualTwoIsogenyHom_eq_eqVariableChange
    {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [DecidableEq Ω] [Algebra F Ω]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (R : ((twoIsogenyCodomain F a b).toAffine ⁄ Ω).Point) :
    baseChangedDualTwoIsogenyHom hb hdisc R =
      eqVariableChangePointEquiv (Ω := Ω)
        (twoIsogenyHalfChange (two_ne_zero : (2 : F) ≠ 0))
        (twoIsogenyHalfChange_smul (two_ne_zero : (2 : F) ≠ 0))
        (baseChangedTwoIsogenyHom hdisc
          (twoIsogenyDualDisc_ne_zero (two_ne_zero : (2 : F) ≠ 0) hb) R) := by
  let C : VariableChange F := twoIsogenyHalfChange (two_ne_zero : (2 : F) ≠ 0)
  have hC : C • twoIsogenyCurve F a b = twoIsogenyCodomain F (-2 * a) (a ^ 2 - 4 * b) :=
    twoIsogenyHalfChange_smul (two_ne_zero : (2 : F) ≠ 0)
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 :=
    twoIsogenyDualDisc_ne_zero (two_ne_zero : (2 : F) ≠ 0) hb
  have h2Ω : (2 : Ω) ≠ 0 := by
    rw [← map_ofNat (algebraMap F Ω) 2]
    exact (map_ne_zero_iff (algebraMap F Ω) (RingHom.injective _)).mpr two_ne_zero
  rcases R with _ | ⟨X, Y, hnsR⟩
  · change baseChangedDualTwoIsogenyHom hb hdisc 0 =
      eqVariableChangePointEquiv (Ω := Ω) C hC (baseChangedTwoIsogenyHom hdisc hdisc' 0)
    simp
  · by_cases hX : X = 0
    · have h1 : baseChangedDualTwoIsogenyHom hb hdisc (Point.some X Y hnsR) = 0 := by
        unfold baseChangedDualTwoIsogenyHom dualTwoIsogenyHom
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        obtain ⟨hns₁, h₁⟩ := affineCurveEqPointEquiv_some_ex _ hnsR
        rw [h₁, twoIsogenyHom_some_of_eq_zero _ _ _ hns₁ hX, map_zero, map_zero, map_zero]
      have h2 : baseChangedTwoIsogenyHom hdisc hdisc' (Point.some X Y hnsR) = 0 :=
        baseChangedTwoIsogenyHom_some_of_eq_zero hdisc hdisc' hnsR hX
      change baseChangedDualTwoIsogenyHom hb hdisc (Point.some X Y hnsR) =
        eqVariableChangePointEquiv (Ω := Ω) C hC
          (baseChangedTwoIsogenyHom hdisc hdisc' (Point.some X Y hnsR))
      rw [h1, h2, map_zero]
    · have hvc_some : ∀ {D : VariableChange Ω} {W : WeierstrassCurve Ω}
          {u v : Ω} (huv : (D • W).toAffine.Nonsingular u v),
          ∃ hns' : W.toAffine.Nonsingular (variableChangeX D u) (variableChangeY D u v),
            variableChangePointEquiv D W (Point.some u v huv) =
              Point.some (W' := W.toAffine) (variableChangeX D u) (variableChangeY D u v) hns' :=
        fun _ ↦ ⟨_, rfl⟩
      have h1_ex : ∃ hns₁,
          baseChangedDualTwoIsogenyHom hb hdisc (Point.some X Y hnsR) =
            Point.some (W' := (twoIsogenyCurve F a b).toAffine ⁄ Ω)
              (variableChangeX (twoIsogenyHalfChange h2Ω)
                (twoIsogenyX (-2 * algebraMap F Ω a)
                  ((algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b) X))
              (variableChangeY (twoIsogenyHalfChange h2Ω)
                (twoIsogenyX (-2 * algebraMap F Ω a)
                  ((algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b) X)
                (twoIsogenyY ((algebraMap F Ω a) ^ 2 - 4 * algebraMap F Ω b) X Y)) hns₁ := by
        unfold baseChangedDualTwoIsogenyHom dualTwoIsogenyHom
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        obtain ⟨hns_a, ha_eq⟩ := affineCurveEqPointEquiv_some_ex (K := Ω) _ hnsR
        rw [ha_eq, twoIsogenyHom_some_of_ne_zero _ _ _ hns_a hX]
        obtain ⟨hns_b, hb_eq⟩ := affineCurveEqPointEquiv_some_ex (K := Ω)
          (congrArg WeierstrassCurve.toAffine
            (twoIsogenyHalfChange_smul (a := algebraMap F Ω a) (b := algebraMap F Ω b) h2Ω).symm) _
        rw [hb_eq]
        obtain ⟨hns_c, hc_eq⟩ := hvc_some hns_b
        rw [hc_eq]
        obtain ⟨hns_d, hd_eq⟩ := affineCurveEqPointEquiv_some_ex _ hns_c
        exact ⟨hns_d, hd_eq⟩
      have h2_ex : ∃ hns₂,
          eqVariableChangePointEquiv (Ω := Ω) C hC
              (baseChangedTwoIsogenyHom hdisc hdisc' (Point.some X Y hnsR)) =
            Point.some (W' := (twoIsogenyCurve F a b).toAffine ⁄ Ω)
              (variableChangeX (C.baseChange Ω)
                (twoIsogenyX (algebraMap F Ω (-2 * a))
                  (algebraMap F Ω (a ^ 2 - 4 * b)) X))
              (variableChangeY (C.baseChange Ω)
                (twoIsogenyX (algebraMap F Ω (-2 * a))
                  (algebraMap F Ω (a ^ 2 - 4 * b)) X)
                (twoIsogenyY (algebraMap F Ω (a ^ 2 - 4 * b)) X Y)) hns₂ := by
        obtain ⟨hns_mid, hmid⟩ :=
          baseChangedTwoIsogenyHom_some_of_ne_zero hdisc hdisc' hnsR hX
        rw [hmid]
        unfold eqVariableChangePointEquiv baseChangedVariableChangePointEquiv
        simp only [AddEquiv.trans_apply]
        obtain ⟨hns_a, ha_eq⟩ := affineCurveEqPointEquiv_some_ex _ hns_mid
        rw [ha_eq]
        obtain ⟨hns_b, hb_eq⟩ := affineCurveEqPointEquiv_some_ex _ hns_a
        rw [hb_eq]
        obtain ⟨hns_c, hc_eq⟩ := hvc_some hns_b
        rw [hc_eq]
        obtain ⟨hns_d, hd_eq⟩ := affineCurveEqPointEquiv_some_ex _ hns_c
        exact ⟨hns_d, hd_eq⟩
      obtain ⟨_, h1⟩ := h1_ex
      obtain ⟨_, h2⟩ := h2_ex
      change baseChangedDualTwoIsogenyHom hb hdisc (Point.some X Y hnsR) =
        eqVariableChangePointEquiv (Ω := Ω) C hC
          (baseChangedTwoIsogenyHom hdisc hdisc' (Point.some X Y hnsR))
      rw [h1, h2, Point.some.injEq]
      have hu_val : ((C.baseChange Ω).u : Ω) = (2 : Ω)⁻¹ := by
        change (Units.map (algebraMap F Ω).toMonoidHom (Units.mk0 (2 : F) two_ne_zero)⁻¹ : Ω) =
          (2 : Ω)⁻¹
        rw [map_inv, Units.val_inv_eq_inv_val, Units.coe_map]
        simp [map_ofNat]
      have hr_val : (C.baseChange Ω).r = 0 := by
        simp [C, twoIsogenyHalfChange, VariableChange.baseChange, VariableChange.map]
      have hs_val : (C.baseChange Ω).s = 0 := by
        simp [C, twoIsogenyHalfChange, VariableChange.baseChange, VariableChange.map]
      have ht_val : (C.baseChange Ω).t = 0 := by
        simp [C, twoIsogenyHalfChange, VariableChange.baseChange, VariableChange.map]
      simp only [variableChangeX, variableChangeY, hu_val, hr_val, hs_val, ht_val,
        twoIsogenyHalfChange, Units.val_inv_eq_inv_val, Units.val_mk0,
        map_mul, map_neg, map_sub, map_pow, map_ofNat]
      exact ⟨trivial, trivial⟩

theorem baseChangedDualTwoIsogenyHom_comm_map
    {F Ω₁ Ω₂ : Type*} [Field F] [CharZero F] [Field Ω₁] [Field Ω₂]
    [DecidableEq Ω₁] [DecidableEq Ω₂] [Algebra F Ω₁] [Algebra F Ω₂]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (σ : Ω₁ →ₐ[F] Ω₂) (Q : ((twoIsogenyCodomain F a b).toAffine ⁄ Ω₁).Point) :
    baseChangedDualTwoIsogenyHom hb hdisc
        (Point.map (W' := (twoIsogenyCodomain F a b).toAffine) σ Q) =
      Point.map (W' := (twoIsogenyCurve F a b).toAffine) σ
        (baseChangedDualTwoIsogenyHom hb hdisc Q) := by
  rw [baseChangedDualTwoIsogenyHom_eq_eqVariableChange hb hdisc,
    baseChangedDualTwoIsogenyHom_eq_eqVariableChange hb hdisc,
    baseChangedTwoIsogenyHom_comm_map hdisc
      (twoIsogenyDualDisc_ne_zero (two_ne_zero : (2 : F) ≠ 0) hb) σ Q,
    ← eqVariableChangePointEquiv_comm_map
      (twoIsogenyHalfChange (two_ne_zero : (2 : F) ≠ 0))
      (twoIsogenyHalfChange_smul (two_ne_zero : (2 : F) ≠ 0)) σ]

section GaloisShaSplitting

attribute [local instance] qbAlg
open scoped Classical in
def pointRepTwoIsogenyHom (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    pointRep (twoIsogenyCurve F a b) ⟶ pointRep (twoIsogenyCodomain F a b) :=
  Rep.ofHom ⟨(baseChangedTwoIsogenyHom (Ω := qbar) hb hdisc).toIntLinearMap,
    fun g ↦ LinearMap.ext fun P ↦
      baseChangedTwoIsogenyHom_comm_map hb hdisc (GKEquiv F g).toAlgHom P⟩

open scoped Classical in
def pointRepDualTwoIsogenyHom (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    pointRep (twoIsogenyCodomain F a b) ⟶ pointRep (twoIsogenyCurve F a b) :=
  Rep.ofHom ⟨(baseChangedDualTwoIsogenyHom (Ω := qbar) hb hdisc).toIntLinearMap,
    fun g ↦ LinearMap.ext fun P ↦
      baseChangedDualTwoIsogenyHom_comm_map hb hdisc (GKEquiv F g).toAlgHom P⟩

open scoped Classical in
def absPointRepTwoIsogenyHom (F : IntermediateField ℚ ℂ) [NumberField F]
    (v : Place F) {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    absPointRep F v.Completion (twoIsogenyCurve F a b) ⟶
      absPointRep F v.Completion (twoIsogenyCodomain F a b) :=
  Rep.ofHom ⟨(baseChangedTwoIsogenyHom (Ω := AlgebraicClosure v.Completion) hb hdisc).toIntLinearMap,
    fun σ ↦ LinearMap.ext fun P ↦
      baseChangedTwoIsogenyHom_comm_map hb hdisc (absAutOver F v.Completion σ).toAlgHom P⟩

open scoped Classical in
def absPointRepDualTwoIsogenyHom (F : IntermediateField ℚ ℂ) [NumberField F]
    (v : Place F) {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    absPointRep F v.Completion (twoIsogenyCodomain F a b) ⟶
      absPointRep F v.Completion (twoIsogenyCurve F a b) :=
  Rep.ofHom
    ⟨(baseChangedDualTwoIsogenyHom (Ω := AlgebraicClosure v.Completion) hb hdisc).toIntLinearMap,
      fun σ ↦ LinearMap.ext fun P ↦
        baseChangedDualTwoIsogenyHom_comm_map hb hdisc (absAutOver F v.Completion σ).toAlgHom P⟩

open scoped Classical in
/-- Induced `2`-isogeny additive homomorphism `Φ_Ш : Ш(E_{a, b}/F) →+ Ш(E'_{a, b}/F)`. -/
def pointShaTwoIsogenyHom (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    pointSha F (twoIsogenyCurve F a b) →+ pointSha F (twoIsogenyCodomain F a b) where
  toFun x :=
    ⟨ConcreteCategory.hom (nativeCoeffMap (pointRepTwoIsogenyHom F hb hdisc)) x.1, fun v ↦
      placePointH1Map_nativeCoeffMap_eq_zero F v
        (pointRepTwoIsogenyHom F hb hdisc) (absPointRepTwoIsogenyHom F v hb hdisc)
        (fun P ↦ (baseChangedTwoIsogenyHom_comm_map hb hdisc (placeQbarMap F v) P).symm)
        x.1 (x.2 v)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)

open scoped Classical in
/-- Induced dual `2`-isogeny additive homomorphism `Ψ_Ш : Ш(E'_{a, b}/F) →+ Ш(E_{a, b}/F)`. -/
def pointShaDualTwoIsogenyHom (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    pointSha F (twoIsogenyCodomain F a b) →+ pointSha F (twoIsogenyCurve F a b) where
  toFun y :=
    ⟨ConcreteCategory.hom (nativeCoeffMap (pointRepDualTwoIsogenyHom F hb hdisc)) y.1, fun v ↦
      placePointH1Map_nativeCoeffMap_eq_zero F v
        (pointRepDualTwoIsogenyHom F hb hdisc) (absPointRepDualTwoIsogenyHom F v hb hdisc)
        (fun Q ↦ (baseChangedDualTwoIsogenyHom_comm_map hb hdisc (placeQbarMap F v) Q).symm)
        y.1 (y.2 v)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)

theorem nativeCoeffMap_comp_eq_two_nsmul
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A B : Rep ℤ G} (f : A ⟶ B) (g : B ⟶ A)
    (hA : ∀ a : A, IsLocallyConstant (fun s : G ↦ A.ρ s a))
    (hB : ∀ b : B, IsLocallyConstant (fun s : G ↦ B.ρ s b))
    (hfg : ∀ a : A, g.hom (f.hom a) = (2 : ℕ) • a)
    (x : nativeH1 A) :
    ConcreteCategory.hom (nativeCoeffMap g) (ConcreteCategory.hom (nativeCoeffMap f) x) =
      (2 : ℕ) • x := by
  apply (discreteH1Comparison A hA).injective
  rw [map_nsmul]
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff A _).mp (discreteH1Comparison A hA x).prop
  rw [discreteH1Comparison_natural g hB hA, discreteH1Comparison_natural f hA hB]
  change groupCohomology.map (MonoidHom.id G) g 1
    (groupCohomology.map (MonoidHom.id G) f 1 (discreteH1Comparison A hA x).val) =
    (2 : ℕ) • (discreteH1Comparison A hA x).val
  rw [← hz, groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_comp_map_apply, ← map_nsmul]
  congr 1
  apply Subtype.ext
  funext s
  exact hfg (z s)

open scoped Classical in
theorem pointShaDualTwoIsogenyHom_comp_twoIsogenyHom (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (x : pointSha F (twoIsogenyCurve F a b)) :
    pointShaDualTwoIsogenyHom F hb hdisc (pointShaTwoIsogenyHom F hb hdisc x) = (2 : ℕ) • x := by
  apply Subtype.ext
  exact nativeCoeffMap_comp_eq_two_nsmul
    (pointRepTwoIsogenyHom F hb hdisc) (pointRepDualTwoIsogenyHom F hb hdisc)
    (locallyConstant_pointOrbit (twoIsogenyCurve F a b))
    (locallyConstant_pointOrbit (twoIsogenyCodomain F a b))
    (baseChangedDualTwoIsogenyHom_comp_twoIsogenyHom (Ω := qbar) hb hdisc) x.1

open scoped Classical in
theorem pointShaTwoIsogenyHom_comp_dualTwoIsogenyHom (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (y : pointSha F (twoIsogenyCodomain F a b)) :
    pointShaTwoIsogenyHom F hb hdisc (pointShaDualTwoIsogenyHom F hb hdisc y) = (2 : ℕ) • y := by
  apply Subtype.ext
  exact nativeCoeffMap_comp_eq_two_nsmul
    (pointRepDualTwoIsogenyHom F hb hdisc) (pointRepTwoIsogenyHom F hb hdisc)
    (locallyConstant_pointOrbit (twoIsogenyCodomain F a b))
    (locallyConstant_pointOrbit (twoIsogenyCurve F a b))
    (baseChangedTwoIsogenyHom_comp_dualTwoIsogenyHom (Ω := qbar) hb hdisc) y.1

/-- **Unconditional `2`-Isogeny `Ш`-Finiteness Equivalence**:
Over every algebraic number field `F`, `Ш(E_{a, b}/F)` is finite if and only if `Ш(E'_{a, b}/F)` is
finite. -/
theorem finite_pointSha_twoIsogeny_iff (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Finite (pointSha F (twoIsogenyCurve F a b)) ↔
      Finite (pointSha F (twoIsogenyCodomain F a b)) := by
  let E := twoIsogenyCurve F a b
  let E' := twoIsogenyCodomain F a b
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  let Φ := pointShaTwoIsogenyHom F hb hdisc
  let Ψ := pointShaDualTwoIsogenyHom F hb hdisc
  constructor
  · intro hfin
    have _ : Finite (pointSha F E) := hfin
    let N := Nat.card (pointSha F E)
    have hN : 2 * N ≠ 0 := mul_ne_zero two_ne_zero Nat.card_pos.ne'
    refine (finite_pointSha_iff_bounded_exponent F E').mpr ⟨2 * N, hN, fun y ↦ ?_⟩
    rw [mul_nsmul, ← pointShaTwoIsogenyHom_comp_dualTwoIsogenyHom F hb hdisc y, ← map_nsmul,
      card_nsmul_eq_zero' (x := Ψ y), map_zero]
  · intro hfin'
    have _ : Finite (pointSha F E') := hfin'
    let N := Nat.card (pointSha F E')
    have hN : 2 * N ≠ 0 := mul_ne_zero two_ne_zero Nat.card_pos.ne'
    refine (finite_pointSha_iff_bounded_exponent F E).mpr ⟨2 * N, hN, fun x ↦ ?_⟩
    rw [mul_nsmul, ← pointShaDualTwoIsogenyHom_comp_twoIsogenyHom F hb hdisc x, ← map_nsmul,
      card_nsmul_eq_zero' (x := Φ x), map_zero]

/-- **Odd-Torsion Isomorphism `Ш(E/F)[m] ≃+ Ш(E'/F)[m]`** for every odd `m ≥ 1`. -/
def pointShaN_twoIsogeny_odd_equiv (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) {m : ℕ} (hm : Odd m) :
    pointShaN F (twoIsogenyCurve F a b) m ≃+ pointShaN F (twoIsogenyCodomain F a b) m :=
  torsionBy_odd_equiv_of_two_isogeny
    (pointShaTwoIsogenyHom F hb hdisc) (pointShaDualTwoIsogenyHom F hb hdisc)
    (pointShaTwoIsogenyHom_comp_dualTwoIsogenyHom F hb hdisc)
    (pointShaDualTwoIsogenyHom_comp_twoIsogenyHom F hb hdisc) hm

/-- **Odd-Primary Isomorphism `Ш(E/F)[p^∞] ≃+ Ш(E'/F)[p^∞]`** for every odd `p` (in particular
every odd prime `p`). -/
def pointShaPrimary_twoIsogeny_odd_equiv (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) {p : ℕ} (hp : Odd p) :
    pointPrimarySha F (twoIsogenyCurve F a b) p ≃+
      pointPrimarySha F (twoIsogenyCodomain F a b) p :=
  primary_odd_equiv_of_two_isogeny
    (pointShaTwoIsogenyHom F hb hdisc) (pointShaDualTwoIsogenyHom F hb hdisc)
    (pointShaTwoIsogenyHom_comp_dualTwoIsogenyHom F hb hdisc)
    (pointShaDualTwoIsogenyHom_comp_twoIsogenyHom F hb hdisc) hp
    (pointPrimarySha F (twoIsogenyCurve F a b) p) (fun _ ↦ AddCommGroup.mem_primaryComponent)
    (pointPrimarySha F (twoIsogenyCodomain F a b) p) (fun _ ↦ AddCommGroup.mem_primaryComponent)

/-- **`2`-Power Tate–Shafarevich Cardinality Ratio Across `2`-Isogenies**:
Whenever `Ш(E/F)` is finite, `Ш(E'/F)` is finite and `#Ш(E'/F)` differs from `#Ш(E/F)` solely by
powers of `2`. -/
theorem exists_two_pow_card_pointSha_twoIsogeny (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (hfin : Finite (pointSha F (twoIsogenyCurve F a b))) :
    ∃ u v : ℕ,
      2 ^ u * Nat.card (pointSha F (twoIsogenyCodomain F a b)) =
        2 ^ v * Nat.card (pointSha F (twoIsogenyCurve F a b)) := by
  have _ : Finite (pointSha F (twoIsogenyCurve F a b)) := hfin
  have _ : Finite (pointSha F (twoIsogenyCodomain F a b)) :=
    (finite_pointSha_twoIsogeny_iff F hb hdisc).mp hfin
  obtain ⟨v, u, huv⟩ := exists_two_pow_card_of_two_isogeny
    (pointShaTwoIsogenyHom F hb hdisc) (pointShaDualTwoIsogenyHom F hb hdisc)
    (pointShaTwoIsogenyHom_comp_dualTwoIsogenyHom F hb hdisc)
    (pointShaDualTwoIsogenyHom_comp_twoIsogenyHom F hb hdisc)
  exact ⟨u, v, huv.symm⟩

/-- **Exact Kernel–Cokernel `Ш`-Cardinality Identity**:
`#ker(Φ_Ш) · #Ш(E'/F) = [Ш(E'/F) : im(Φ_Ш)] · #Ш(E/F)` whenever `Ш(E/F)` is finite. -/
theorem card_ker_mul_card_pointSha_twoIsogeny (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (hfin : Finite (pointSha F (twoIsogenyCurve F a b))) :
    Nat.card (pointShaTwoIsogenyHom F hb hdisc).ker *
      Nat.card (pointSha F (twoIsogenyCodomain F a b)) =
      (pointShaTwoIsogenyHom F hb hdisc).range.index *
        Nat.card (pointSha F (twoIsogenyCurve F a b)) := by
  have _ : Finite (pointSha F (twoIsogenyCurve F a b)) := hfin
  have _ : Finite (pointSha F (twoIsogenyCodomain F a b)) :=
    (finite_pointSha_twoIsogeny_iff F hb hdisc).mp hfin
  let Φ := pointShaTwoIsogenyHom F hb hdisc
  have h1 : Nat.card Φ.ker * Φ.ker.index = Nat.card (pointSha F (twoIsogenyCurve F a b)) :=
    AddSubgroup.card_mul_index Φ.ker
  have h2 : Nat.card Φ.range * Φ.range.index = Nat.card (pointSha F (twoIsogenyCodomain F a b)) :=
    AddSubgroup.card_mul_index Φ.range
  have h3 : Φ.ker.index = Nat.card Φ.range := AddSubgroup.index_ker Φ
  calc Nat.card Φ.ker * Nat.card (pointSha F (twoIsogenyCodomain F a b))
      = Nat.card Φ.ker * (Nat.card Φ.range * Φ.range.index) := by rw [← h2]
    _ = Φ.range.index * (Nat.card Φ.ker * Φ.ker.index) := by rw [h3]; ring
    _ = Φ.range.index * Nat.card (pointSha F (twoIsogenyCurve F a b)) := by rw [h1]

/-- **Herbrand Quotient Identity on `Ш` Across Dual `2`-Isogenies**:
`[Ш(E'/F) : im(Φ_Ш)] · [Ш(E/F) : im(Ψ_Ш)] = #ker(Φ_Ш) · #ker(Ψ_Ш)` whenever `Ш(E/F)` is finite. -/
theorem index_range_mul_dual_pointSha_twoIsogeny (F : IntermediateField ℚ ℂ) [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (hfin : Finite (pointSha F (twoIsogenyCurve F a b))) :
    (pointShaTwoIsogenyHom F hb hdisc).range.index *
      (pointShaDualTwoIsogenyHom F hb hdisc).range.index =
      Nat.card (pointShaTwoIsogenyHom F hb hdisc).ker *
        Nat.card (pointShaDualTwoIsogenyHom F hb hdisc).ker := by
  have _ : Finite (pointSha F (twoIsogenyCurve F a b)) := hfin
  have _ : Finite (pointSha F (twoIsogenyCodomain F a b)) :=
    (finite_pointSha_twoIsogeny_iff F hb hdisc).mp hfin
  let Φ := pointShaTwoIsogenyHom F hb hdisc
  let Ψ := pointShaDualTwoIsogenyHom F hb hdisc
  let f2 := nsmulAddMonoidHom (α := pointSha F (twoIsogenyCurve F a b)) 2
  have hcomp : Ψ.comp Φ = f2 :=
    AddMonoidHom.ext fun x ↦ pointShaDualTwoIsogenyHom_comp_twoIsogenyHom F hb hdisc x
  have hind := index_mul_index_mul_card_ker_comp Φ Ψ
  rw [hcomp] at hind
  have hf2_card : Nat.card f2.ker = f2.range.index := by
    have hA : Nat.card f2.ker * f2.ker.index = Nat.card (pointSha F (twoIsogenyCurve F a b)) :=
      AddSubgroup.card_mul_index f2.ker
    have hB : Nat.card f2.range * f2.range.index = Nat.card (pointSha F (twoIsogenyCurve F a b)) :=
      AddSubgroup.card_mul_index f2.range
    have hC : f2.ker.index = Nat.card f2.range := AddSubgroup.index_ker f2
    have hpos : 0 < Nat.card f2.range := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc Nat.card f2.ker * Nat.card f2.range
        = Nat.card f2.ker * f2.ker.index := by rw [hC]
      _ = Nat.card f2.range * f2.range.index := hA.trans hB.symm
      _ = f2.range.index * Nat.card f2.range := mul_comm _ _
  rw [← hf2_card] at hind
  have hpos : 0 < Nat.card f2.ker := Nat.card_pos
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc Φ.range.index * Ψ.range.index * Nat.card f2.ker
      = Nat.card f2.ker * Nat.card Φ.ker * Nat.card Ψ.ker := hind
    _ = (Nat.card Φ.ker * Nat.card Ψ.ker) * Nat.card f2.ker := by ring

end GaloisShaSplitting

end TwoIsogenySha

/-! ## From an arbitrary Weierstrass model with a rational two-torsion point -/

/-- A nonzero rational point killed by two admits a Weierstrass coordinate
change putting the curve into the genuine Vélu normal form. -/
theorem exists_twoIsogeny_normalForm {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point)
    (hP : P ≠ 0) (h2P : (2 : ℕ) • P = 0) :
    ∃ (C : VariableChange K) (a b : K),
      ∃ (hc : C • W = twoIsogenyCurve K a b) (hb : b ≠ 0)
        (hd : a ^ 2 - 4 * b ≠ 0),
        variableChangePointEquiv C W
          (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine hc.symm)
            (twoIsogenyOrigin (two_ne_zero : (2 : K) ≠ 0) hb hd)) = P := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    have hsum : (Point.some x y h : W.toAffine.Point) + Point.some x y h = 0 := by
      simpa only [two_nsmul] using h2P
    have hn : (Point.some x y h : W.toAffine.Point) = -Point.some x y h := by
      calc (Point.some x y h : W.toAffine.Point) =
          (Point.some x y h + Point.some x y h) - Point.some x y h := by abel
        _ = -Point.some x y h := by rw [hsum, zero_sub]
    rw [Point.neg_some] at hn
    have hy := congrArg (fun Q : W.toAffine.Point =>
      match Q with
      | .zero => (0 : K)
      | .some _ z _ => z) hn
    change y = W.toAffine.negY x y at hy
    have hye : 2 * y + W.a₁ * x + W.a₃ = 0 := by
      rw [WeierstrassCurve.Affine.negY] at hy
      change y = -y - W.a₁ * x - W.a₃ at hy
      linear_combination hy
    have heq := (W.toAffine.equation_iff x y).mp h.1
    change y ^ 2 + W.a₁ * x * y + W.a₃ * y =
      x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ at heq
    let C : VariableChange K := ⟨1, x, -W.a₁ / 2, y⟩
    let a := (C • W).a₂
    let b := (C • W).a₄
    have ha₁ : (C • W).a₁ = 0 := by
      simp [C, variableChange_def]
      ring
    have ha₃ : (C • W).a₃ = 0 := by
      simp only [C, variableChange_def, inv_one, Units.val_one, one_pow, one_mul]
      linear_combination hye
    have ha₆ : (C • W).a₆ = 0 := by
      simp only [C, variableChange_def, inv_one, Units.val_one, one_pow, one_mul]
      linear_combination -heq
    have hc : C • W = twoIsogenyCurve K a b := by
      ext <;> simp [ha₁, ha₃, ha₆, a, b]
    have hd := (C • W).isUnit_Δ.ne_zero
    rw [hc, twoIsogenyCurve_delta] at hd
    have hb : b ≠ 0 := fun hb => hd (by rw [hb]; ring)
    have hdisc : a ^ 2 - 4 * b ≠ 0 := fun he => hd (by rw [he, mul_zero])
    refine ⟨C, a, b, hc, hb, hdisc, ?_⟩
    change Point.some (variableChangeX C 0) (variableChangeY C 0 0) _ = Point.some x y h
    simp [variableChangeX, variableChangeY, C]

/-- Actual degree-two point homomorphism on the original Weierstrass model. -/
def twoIsogenyFromModel {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve K) (C : VariableChange K) {a b : K}
    (hc : C • W = twoIsogenyCurve K a b) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    W.toAffine.Point →+ (twoIsogenyCodomain K a b).toAffine.Point :=
  (twoIsogenyHom two_ne_zero hb hd).comp
    ((variableChangePointEquiv C W).symm.trans
      (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine hc))).toAddMonoidHom

/-- On the original curve, the kernel of this Vélu map consists precisely
of zero and the transported distinguished point. -/
theorem mem_ker_twoIsogenyFromModel_iff {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve K) (C : VariableChange K) {a b : K}
    (hc : C • W = twoIsogenyCurve K a b) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (P Q : W.toAffine.Point)
    (hP : variableChangePointEquiv C W
      (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine hc.symm)
        (twoIsogenyOrigin (two_ne_zero : (2 : K) ≠ 0) hb hd)) = P) :
    Q ∈ (twoIsogenyFromModel W C hc hb hd).ker ↔ Q = 0 ∨ Q = P := by
  let e := (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine hc.symm)).trans
    (variableChangePointEquiv C W)
  have he : e (twoIsogenyOrigin (two_ne_zero : (2 : K) ≠ 0) hb hd) = P := hP
  have hsym :
      (variableChangePointEquiv C W).symm.trans
        (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine hc)) = e.symm := by
    ext Q
    cases Q <;> rfl
  change twoIsogenyHom two_ne_zero hb hd
    (((variableChangePointEquiv C W).symm.trans
      (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine hc))) Q) = 0 ↔ _
  rw [hsym]
  change e.symm Q ∈ (twoIsogenyHom two_ne_zero hb hd).ker ↔ _
  rw [mem_ker_twoIsogenyHom_iff]
  constructor
  · rintro (h | h)
    · left
      simpa only [e.apply_symm_apply, map_zero] using congrArg e h
    · right
      simpa only [e.apply_symm_apply, he] using congrArg e h
  · rintro (rfl | rfl)
    · exact Or.inl (map_zero e.symm)
    · right
      rw [← he, e.symm_apply_apply]

/-- The covariant map on Sha is the actual Vélu-induced map transported
by the coordinate equivalence. -/
def pointShaTwoIsogenyFromModel (F : IntermediateField ℚ ℂ) [NumberField F]
    {W : WeierstrassCurve F} (C : VariableChange F) {a b : F}
    (hc : C • W = twoIsogenyCurve F a b) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    pointSha F W →+ pointSha F (twoIsogenyCodomain F a b) :=
  (pointShaTwoIsogenyHom F hb hd).comp (pointShaEquiv_eqVariableChange F C hc).symm.toAddMonoidHom

/-- The transported dual Vélu-induced map on Sha. -/
def pointShaDualTwoIsogenyFromModel (F : IntermediateField ℚ ℂ) [NumberField F]
    {W : WeierstrassCurve F} (C : VariableChange F) {a b : F}
    (hc : C • W = twoIsogenyCurve F a b) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    pointSha F (twoIsogenyCodomain F a b) →+ pointSha F W :=
  (pointShaEquiv_eqVariableChange F C hc).toAddMonoidHom.comp (pointShaDualTwoIsogenyHom F hb hd)

/-- Over every field extension the actual Vélu map has precisely the
base-changed distinguished point and zero in its kernel. -/
theorem mem_ker_baseChangedTwoIsogenyHom_iff
    {K Ω : Type*} [Field K] [CharZero K] [DecidableEq K] [Field Ω] [DecidableEq Ω]
    [Algebra K Ω] {a b : K} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (Q : ((twoIsogenyCurve K a b).toAffine ⁄ Ω).Point) :
    Q ∈ (baseChangedTwoIsogenyHom hb hd).ker ↔ Q = 0 ∨ Q =
      baseChangePointHom Ω (twoIsogenyCurve K a b) (twoIsogenyOrigin two_ne_zero hb hd) := by
  have horg : ∃ hns : ((twoIsogenyCurve K a b).toAffine ⁄ Ω).Nonsingular 0 0,
      baseChangePointHom Ω (twoIsogenyCurve K a b) (twoIsogenyOrigin two_ne_zero hb hd) =
        Point.some 0 0 hns := by
    unfold twoIsogenyOrigin
    simpa only [map_zero] using baseChangePointHom_some Ω (twoIsogenyCurve K a b)
      ((twoIsogenyCurve_nonsingular_iff two_ne_zero hb hd 0 0).mpr (by ring))
  obtain ⟨horg_ns, horg_eq⟩ := horg
  rw [horg_eq]
  change baseChangedTwoIsogenyHom hb hd Q = 0 ↔ _
  cases Q with
  | zero =>
    change baseChangedTwoIsogenyHom hb hd 0 = 0 ↔ _
    simp <;> rfl
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      have hcurve : ((twoIsogenyCurve K a b).toAffine ⁄ Ω) =
          (twoIsogenyCurve Ω (algebraMap K Ω a) (algebraMap K Ω b)).toAffine :=
        congrArg WeierstrassCurve.toAffine (baseChange_twoIsogenyCurve_eq a b)
      have hn : (twoIsogenyCurve Ω (algebraMap K Ω a) (algebraMap K Ω b)).toAffine.Nonsingular 0 y :=
        hcurve ▸ h
      have h2Ω : (2 : Ω) ≠ 0 := by
        rw [← map_ofNat (algebraMap K Ω) 2]
        simpa only [map_zero] using (algebraMap K Ω).injective.ne (two_ne_zero : (2 : K) ≠ 0)
      have hbΩ : algebraMap K Ω b ≠ 0 := by
        simpa only [map_zero] using (algebraMap K Ω).injective.ne hb
      have hdΩ : (algebraMap K Ω a) ^ 2 - 4 * algebraMap K Ω b ≠ 0 := by
        simpa only [map_sub, map_pow, map_mul, map_ofNat, map_zero] using (algebraMap K Ω).injective.ne hd
      have hy : y = 0 := sq_eq_zero_iff.mp (by
        simpa using (twoIsogenyCurve_nonsingular_iff h2Ω hbΩ hdΩ 0 y).mp hn)
      subst y
      rw [baseChangedTwoIsogenyHom_some_of_eq_zero hb hd h rfl]
      simp
    · obtain ⟨_, hq⟩ := baseChangedTwoIsogenyHom_some_of_ne_zero hb hd h hx
      rw [hq]
      simp [Point.some.injEq, hx]

/-- Weierstrass coordinate transport commutes with the actual base-change
map on field-valued points. -/
theorem eqVariableChangePointEquiv_baseChangePointHom
    {K Ω : Type*} [Field K] [DecidableEq K] [Field Ω] [DecidableEq Ω] [Algebra K Ω]
    {W₁ W₂ : WeierstrassCurve K} (C : VariableChange K) (hc : C • W₂ = W₁)
    (P : W₁.toAffine.Point) :
    eqVariableChangePointEquiv (Ω := Ω) C hc (baseChangePointHom Ω W₁ P) =
      baseChangePointHom Ω W₂
        (variableChangePointEquiv C W₂
          (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine hc.symm) P)) := by
  cases P with
  | zero =>
    change eqVariableChangePointEquiv (Ω := Ω) C hc (baseChangePointHom Ω W₁ 0) =
      baseChangePointHom Ω W₂ (variableChangePointEquiv C W₂
        (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine hc.symm) 0))
    simp
  | some x y h =>
    obtain ⟨hL, hP⟩ := baseChangePointHom_some Ω W₁ h
    rw [hP]
    have hn : W₂.toAffine.Nonsingular (variableChangeX C x) (variableChangeY C x y) :=
      (variableChange_nonsingular_iff C W₂ x y).mp
        (congrArg WeierstrassCurve.toAffine hc.symm ▸ h)
    change Point.some (variableChangeX (C.baseChange Ω) (algebraMap K Ω x))
      (variableChangeY (C.baseChange Ω) (algebraMap K Ω x) (algebraMap K Ω y)) _ =
      baseChangePointHom Ω W₂ (Point.some (variableChangeX C x) (variableChangeY C x y) hn)
    obtain ⟨h', he⟩ := baseChangePointHom_some Ω W₂ hn
    rw [he, Point.some.injEq]
    simp only [variableChangeX, variableChangeY, VariableChange.baseChange, VariableChange.map,
      Units.coe_map, MonoidHom.coe_ofClass, map_add, map_mul, map_pow]
    exact ⟨trivial, trivial⟩

attribute [local instance] qbAlg

/-- The actual morphism of geometric point representations whose induced
map on Sha is the transported degree-two isogeny. -/
def pointRepTwoIsogenyFromModel (F : IntermediateField ℚ ℂ) [NumberField F]
    {W : WeierstrassCurve F} (C : VariableChange F) {a b : F}
    (hc : C • W = twoIsogenyCurve F a b) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    pointRep W ⟶ pointRep (twoIsogenyCodomain F a b) :=
  pointRepInv_eqVariableChange F C hc ≫ pointRepTwoIsogenyHom F hb hd

/-- The geometric kernel of the actual transported Vélu map is exactly
zero and the base change of the prescribed rational point. -/
theorem pointRepTwoIsogenyFromModel_kernel (F : IntermediateField ℚ ℂ) [NumberField F]
    {W : WeierstrassCurve F} (C : VariableChange F) {a b : F}
    (hc : C • W = twoIsogenyCurve F a b) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (P : W.toAffine.Point) (Q : GeometricPoints W)
    (hP : variableChangePointEquiv C W
      (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine hc.symm)
        (twoIsogenyOrigin (two_ne_zero : (2 : F) ≠ 0) hb hd)) = P) :
    (pointRepTwoIsogenyFromModel F C hc hb hd).hom Q = 0 ↔
      Q = 0 ∨ Q = baseChangePointHom qbar W P := by
  let e := eqVariableChangePointEquiv (Ω := qbar) C hc
  change e.symm Q ∈ (baseChangedTwoIsogenyHom hb hd).ker ↔ _
  rw [mem_ker_baseChangedTwoIsogenyHom_iff]
  have he : e (baseChangePointHom qbar (twoIsogenyCurve F a b)
      (twoIsogenyOrigin two_ne_zero hb hd)) = baseChangePointHom qbar W P := by
    rw [eqVariableChangePointEquiv_baseChangePointHom, hP]
  constructor
  · rintro (h | h)
    · left
      simpa only [e.apply_symm_apply, map_zero] using congrArg e h
    · right
      simpa only [e.apply_symm_apply, he] using congrArg e h
  · rintro (rfl | h)
    · exact Or.inl (map_zero e.symm)
    · right
      rw [h, ← he, e.symm_apply_apply]

/-- Compatibility with the induced cohomology map, not just an abstract
pair of homomorphisms composing to doubling. -/
theorem pointShaTwoIsogenyFromModel_coe (F : IntermediateField ℚ ℂ) [NumberField F]
    {W : WeierstrassCurve F} (C : VariableChange F) {a b : F}
    (hc : C • W = twoIsogenyCurve F a b) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (x : pointSha F W) :
    (pointShaTwoIsogenyFromModel F C hc hb hd x).1 =
      (nativeCoeffMap (pointRepTwoIsogenyFromModel F C hc hb hd)).hom x.1 := by
  change (nativeCoeffMap (pointRepTwoIsogenyHom F hb hd)).hom
    ((nativeCoeffMap (pointRepInv_eqVariableChange F C hc)).hom x.1) = _
  exact congrArg (fun f => f.hom x.1)
    (nativeCoeffMap_comp_int (pointRepInv_eqVariableChange F C hc) (pointRepTwoIsogenyHom F hb hd))

/-- The actual Vélu map has kernel generated by the selected rational
nonzero two-torsion point, and its induced Sha maps compose to doubling
on every original Weierstrass model. -/
theorem exists_twoIsogenySha_of_rational_twoTorsion
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] (P : W.toAffine.Point)
    (hP : P ≠ 0) (h2P : (2 : ℕ) • P = 0) :
    ∃ (C : VariableChange F) (a b : F)
      (hc : C • W = twoIsogenyCurve F a b) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0),
      (∀ Q, Q ∈ (twoIsogenyFromModel W C hc hb hd).ker ↔ Q = 0 ∨ Q = P) ∧
      (∀ Q : GeometricPoints W, (pointRepTwoIsogenyFromModel F C hc hb hd).hom Q = 0 ↔
        Q = 0 ∨ Q = baseChangePointHom qbar W P) ∧
      (∀ x, pointShaDualTwoIsogenyFromModel F C hc hb hd
        (pointShaTwoIsogenyFromModel F C hc hb hd x) = (2 : ℕ) • x) ∧
      (∀ y, pointShaTwoIsogenyFromModel F C hc hb hd
        (pointShaDualTwoIsogenyFromModel F C hc hb hd y) = (2 : ℕ) • y) := by
  obtain ⟨C, a, b, hc, hb, hd, hP'⟩ := exists_twoIsogeny_normalForm W P hP h2P
  let e := pointShaEquiv_eqVariableChange F C hc
  refine ⟨C, a, b, hc, hb, hd, fun Q => mem_ker_twoIsogenyFromModel_iff W C hc hb hd P Q hP',
    fun Q => pointRepTwoIsogenyFromModel_kernel F C hc hb hd P Q hP', ?_, ?_⟩
  · intro x
    change e (pointShaDualTwoIsogenyHom F hb hd
      (pointShaTwoIsogenyHom F hb hd (e.symm x))) = _
    rw [pointShaDualTwoIsogenyHom_comp_twoIsogenyHom, map_nsmul, e.apply_symm_apply]
  · intro y
    change pointShaTwoIsogenyHom F hb hd (e.symm
      (e (pointShaDualTwoIsogenyHom F hb hd y))) = _
    rw [e.symm_apply_apply, pointShaTwoIsogenyHom_comp_dualTwoIsogenyHom]

end TruthMines.Core.NumberTheory.EllipticArithmetic
