module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import TruthMines.Core.NumberTheory.Arith.Thesis.Mero
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.HasseWeilLSeries
public import TruthMines.Results.BirchSwinnertonDyer.ExtendedRegulator

/-!
# Analytic Germ Uniqueness, Positivity, and Classical Taylor Characterization of `StrongBSD`

Establishes unconditional structural properties of the flagship specification
`TruthMines.Results.BirchSwinnertonDyer.Statement`:

1. **Positivity Characterization of `bsdLeadingTerm F W`**:
   Because `(adelicTamagawaMeasure W Set.univ).toReal > 0`, `mordellWeilRegulator W > 0`, and
   `0 < Nat.card (AddCommGroup.torsion W.toAffine.Point)` hold unconditionally for every elliptic
   curve `W / F`, `0 < bsdLeadingTerm F W ↔ Finite (pointSha F W)` and
   `bsdLeadingTerm F W = 0 ↔ Infinite (pointSha F W)`. In particular, `StrongBSD F W` implies
   `0 < bsdLeadingTerm F W`.
2. **Non-Degeneracy and Canonical Germ Uniqueness of `HasMeromorphicHasseWeilL`**:
   By `weierstrassLSeries_ne_zero` at `s = 2` (`3 / 2 < 2`) and the meromorphic identity principle
   (`Thesis.mero_eq`), every meromorphic continuation `L` of `W.LSeries` satisfies `L 2 ≠ 0`,
   `meromorphicOrderAt L s ≠ ⊤`, and `meromorphicTrailingCoeffAt L s ≠ 0` at every `s : ℂ`, and any
   two continuations `L₁, L₂` holomorphic at `s = 1` share the same analytic germ `L₁ =ᶠ[𝓝 1] L₂`.
3. **Classical Tate Iterated-Derivative Equivalence (`strongBSD_iff_iteratedDeriv`)**:
   `StrongBSD F W` is equivalent to `Finite (pointSha F W)` together with the existence of a
   meromorphic continuation `L` holomorphic at `s = 1` such that `L^{(k)}(1) = 0` for all
   `k < rk_ℤ W(F)` and `L^{(r)}(1) / r! = bsdLeadingTerm F W`, specializing directly to the
   classical rank-`0`, rank-`1`, and rank-`2` formulas.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Results.BirchSwinnertonDyer

open Filter Set Topology WeierstrassCurve
open TruthMines.Core.NumberTheory.Arith.Thesis
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical

section LeadingTermPositivity

/-- The cardinality of the torsion subgroup `W(K)_tors` of an elliptic curve over a number field
is finite and strictly positive. -/
theorem card_torsion_pos {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    0 < Nat.card (AddCommGroup.torsion W.toAffine.Point) := by
  have _ : Finite (AddCommGroup.torsion W.toAffine.Point) := WeierstrassCurve.Affine.finite_torsion
  exact Nat.card_pos

/-- `bsdLeadingTerm F W` is always non-negative. -/
theorem bsdLeadingTerm_nonneg (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    0 ≤ bsdLeadingTerm F W := by
  unfold bsdLeadingTerm
  have hvol := (adelicTamagawaVolume_toReal_pos W).le
  have hreg := (mordellWeilRegulator_pos W).le
  positivity

/-- **Exact positivity criterion for `bsdLeadingTerm F W`**:
`0 < bsdLeadingTerm F W` holds if and only if the Tate–Shafarevich group `Ш(W/F)` is finite. -/
theorem bsdLeadingTerm_pos_iff_finite_sha (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    0 < bsdLeadingTerm F W ↔ Finite (pointSha F W) := by
  unfold bsdLeadingTerm
  have hvol : 0 < (adelicTamagawaMeasure W Set.univ).toReal := adelicTamagawaVolume_toReal_pos W
  have hreg : 0 < mordellWeilRegulator W := mordellWeilRegulator_pos W
  have htors : 0 < ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2) := by
    have hc : (0 : ℝ) < (Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) := by
      exact_mod_cast card_torsion_pos W
    exact sq_pos_of_pos hc
  constructor
  · intro hpos
    have hnum : 0 < (Nat.card (pointSha F W) : ℝ) *
        (adelicTamagawaMeasure W Set.univ).toReal * mordellWeilRegulator W :=
      (div_pos_iff_of_pos_right htors).mp hpos
    have hsha_real : 0 < (Nat.card (pointSha F W) : ℝ) := by
      have hprod : 0 < (adelicTamagawaMeasure W Set.univ).toReal * mordellWeilRegulator W :=
        mul_pos hvol hreg
      rw [mul_assoc] at hnum
      exact (mul_pos_iff_of_pos_right hprod).mp hnum
    have hsha_nat : 0 < Nat.card (pointSha F W) := by exact_mod_cast hsha_real
    exact (Nat.card_pos_iff.mp hsha_nat).2
  · intro hfin
    have hsha_nat : 0 < Nat.card (pointSha F W) := Nat.card_pos
    have hsha_real : 0 < (Nat.card (pointSha F W) : ℝ) := by exact_mod_cast hsha_nat
    exact div_pos (mul_pos (mul_pos hsha_real hvol) hreg) htors

/-- `bsdLeadingTerm F W = 0` holds if and only if `Ш(W/F)` is infinite. -/
theorem bsdLeadingTerm_eq_zero_iff_infinite_sha (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    bsdLeadingTerm F W = 0 ↔ Infinite (pointSha F W) := by
  rw [← not_finite_iff_infinite, ← bsdLeadingTerm_pos_iff_finite_sha F W]
  have hnn := bsdLeadingTerm_nonneg F W
  exact ⟨fun h0 hpos ↦ hpos.ne' h0, fun hnot ↦ le_antisymm (not_lt.mp hnot) hnn⟩

/-- Under `StrongBSD F W`, `bsdLeadingTerm F W` is strictly positive. -/
theorem StrongBSD.bsdLeadingTerm_pos {F : IntermediateField ℚ ℂ} [NumberField F]
    {W : WeierstrassCurve F} [W.IsElliptic] (h : StrongBSD F W) :
    0 < bsdLeadingTerm F W :=
  (bsdLeadingTerm_pos_iff_finite_sha F W).mpr h.1

end LeadingTermPositivity

section GermUniqueness

/-- Every meromorphic continuation `L` of `W.LSeries` satisfies `L 2 ≠ 0`. -/
theorem HasMeromorphicHasseWeilL.eval_two_ne_zero {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L : ℂ → ℂ} (hL : HasMeromorphicHasseWeilL W L) :
    L 2 ≠ 0 := by
  have h2 : (3 : ℝ) / 2 < (2 : ℂ).re := by norm_num
  rw [hL.2.2 2 h2]
  exact weierstrassLSeries_ne_zero W h2

/-- Every meromorphic continuation `L` of `W.LSeries` is analytic on `{s : ℂ | 3 / 2 < s.re}`. -/
theorem HasMeromorphicHasseWeilL.analyticAt_of_re_gt {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L : ℂ → ℂ} (hL : HasMeromorphicHasseWeilL W L)
    {s : ℂ} (hs : (3 : ℝ) / 2 < s.re) :
    AnalyticAt ℂ L s := by
  have hopen : IsOpen {z : ℂ | (3 : ℝ) / 2 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have heq : L =ᶠ[𝓝 s] W.LSeries := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact hL.2.2 z hz
  exact (analyticOnNhd_numberField_LSeries W s hs).congr heq.symm

/-- No meromorphic continuation `L` of `W.LSeries` vanishes identically around any point `s : ℂ`:
`meromorphicOrderAt L s ≠ ⊤` for all `s : ℂ`. -/
theorem HasMeromorphicHasseWeilL.meromorphicOrderAt_ne_top {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L : ℂ → ℂ} (hL : HasMeromorphicHasseWeilL W L) (s : ℂ) :
    meromorphicOrderAt L s ≠ ⊤ := by
  have han2 : AnalyticAt ℂ L 2 := hL.analyticAt_of_re_gt (by norm_num)
  have hord2 : meromorphicOrderAt L 2 = ((0 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff han2.meromorphicAt]
    exact ⟨L, han2, hL.eval_two_ne_zero, by filter_upwards with z; simp⟩
  exact hL.1.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 2) (mem_univ s) (by simp [hord2])

/-- The leading Laurent/Taylor coefficient `meromorphicTrailingCoeffAt L s` of any meromorphic
continuation `L` of `W.LSeries` is non-zero at every `s : ℂ`. -/
theorem HasMeromorphicHasseWeilL.meromorphicTrailingCoeffAt_ne_zero
    {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L : ℂ → ℂ} (hL : HasMeromorphicHasseWeilL W L) (s : ℂ) :
    meromorphicTrailingCoeffAt L s ≠ 0 :=
  (hL.1 s).meromorphicTrailingCoeffAt_ne_zero (hL.meromorphicOrderAt_ne_top s)

/-- Any two meromorphic continuations `L₁, L₂` of `W.LSeries` agree on `𝓝[≠] s` for every `s : ℂ`. -/
theorem HasMeromorphicHasseWeilL.eventuallyEq_nhdsNE
    {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L₁ L₂ : ℂ → ℂ}
    (hL₁ : HasMeromorphicHasseWeilL W L₁) (hL₂ : HasMeromorphicHasseWeilL W L₂) (s : ℂ) :
    L₁ =ᶠ[𝓝[≠] s] L₂ := by
  have hopen : IsOpen {z : ℂ | (3 : ℝ) / 2 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : L₁ =ᶠ[𝓝[≠] (2 : ℂ)] L₂ := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [hopen.mem_nhds (show (3 : ℝ) / 2 < (2 : ℂ).re by norm_num)] with z hz
    rw [hL₁.2.2 z hz, hL₂.2.2 z hz]
  exact mero_eq hL₁.1.meromorphicOn hL₂.1.meromorphicOn h2 s

/-- **Canonical Analytic Germ Uniqueness at `s = 1`**:
Any two meromorphic continuations `L₁, L₂` satisfying `HasMeromorphicHasseWeilL W Lᵢ` share the
exact same holomorphic germ at `s = 1` (`L₁ =ᶠ[𝓝 1] L₂`). -/
theorem HasMeromorphicHasseWeilL.eventuallyEq_nhds_one
    {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L₁ L₂ : ℂ → ℂ}
    (hL₁ : HasMeromorphicHasseWeilL W L₁) (hL₂ : HasMeromorphicHasseWeilL W L₂) :
    L₁ =ᶠ[𝓝 1] L₂ :=
  (hL₁.2.1.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hL₂.2.1.continuousAt).mp
    (hL₁.eventuallyEq_nhdsNE hL₂ 1)

theorem HasMeromorphicHasseWeilL.iteratedDeriv_eq_at_one
    {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L₁ L₂ : ℂ → ℂ}
    (hL₁ : HasMeromorphicHasseWeilL W L₁) (hL₂ : HasMeromorphicHasseWeilL W L₂) (k : ℕ) :
    iteratedDeriv k L₁ 1 = iteratedDeriv k L₂ 1 :=
  (hL₁.eventuallyEq_nhds_one hL₂).iteratedDeriv_eq k

theorem HasMeromorphicHasseWeilL.meromorphicOrderAt_one_eq
    {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L₁ L₂ : ℂ → ℂ}
    (hL₁ : HasMeromorphicHasseWeilL W L₁) (hL₂ : HasMeromorphicHasseWeilL W L₂) :
    meromorphicOrderAt L₁ 1 = meromorphicOrderAt L₂ 1 :=
  meromorphicOrderAt_congr (hL₁.eventuallyEq_nhdsNE hL₂ 1)

theorem HasMeromorphicHasseWeilL.meromorphicTrailingCoeffAt_one_eq
    {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} {L₁ L₂ : ℂ → ℂ}
    (hL₁ : HasMeromorphicHasseWeilL W L₁) (hL₂ : HasMeromorphicHasseWeilL W L₂) :
    meromorphicTrailingCoeffAt L₁ 1 = meromorphicTrailingCoeffAt L₂ 1 :=
  meromorphicTrailingCoeffAt_congr_nhdsNE (hL₁.eventuallyEq_nhdsNE hL₂ 1)

end GermUniqueness

section IteratedDerivCharacterization

/-- **Taylor / Iterated-Derivative Equivalence for Analytic Functions**:
For any function `L : ℂ → ℂ` analytic at `z₀ : ℂ`, any `r : ℕ`, and any non-zero `c : ℂ`,
`meromorphicOrderAt L z₀ = r ∧ meromorphicTrailingCoeffAt L z₀ = c` holds if and only if
`(∀ k < r, iteratedDeriv k L z₀ = 0) ∧ iteratedDeriv r L z₀ / r! = c`. -/
theorem analyticAt_meromorphicOrder_and_trailingCoeff_iff_iteratedDeriv
    {L : ℂ → ℂ} {z₀ : ℂ} (hL : AnalyticAt ℂ L z₀) (r : ℕ) {c : ℂ} (hc : c ≠ 0) :
    (meromorphicOrderAt L z₀ = ((r : ℤ) : WithTop ℤ) ∧ meromorphicTrailingCoeffAt L z₀ = c) ↔
      ((∀ k < r, iteratedDeriv k L z₀ = 0) ∧
        iteratedDeriv r L z₀ / (Nat.factorial r : ℂ) = c) := by
  let L₀ : ℂ → ℂ := fun w ↦ L (z₀ + w)
  have hL₀ : AnalyticAt ℂ L₀ 0 :=
    (by simpa using hL : AnalyticAt ℂ L (z₀ + 0)).comp (by fun_prop)
  have hderiv_shift : ∀ k : ℕ, iteratedDeriv k L₀ 0 = iteratedDeriv k L z₀ := by
    intro k
    have hcomp := iteratedDeriv_comp_const_add k L z₀
    simpa [L₀] using congrFun hcomp 0
  obtain ⟨F, hF_an, hF_eq⟩ := hL₀.exists_eventuallyEq_sum_add_pow_mul (r + 1)
  let g : ℂ → ℂ := fun z ↦
    iteratedDeriv r L z₀ / (Nat.factorial r : ℂ) + (z - z₀) * F (z - z₀)
  have hg_an : AnalyticAt ℂ g z₀ := by
    dsimp [g]
    let φ : ℂ → ℂ := fun z ↦ z - z₀
    have hφ0 : φ z₀ = 0 := sub_self z₀
    have hF_z : AnalyticAt ℂ F (φ z₀) := hφ0.symm ▸ hF_an
    have hsub : AnalyticAt ℂ φ z₀ := analyticAt_id.fun_sub analyticAt_const
    exact analyticAt_const.fun_add (hsub.fun_mul (hF_z.comp hsub))
  have hg_val : g z₀ = iteratedDeriv r L z₀ / (Nat.factorial r : ℂ) := by
    simp [g]
  have htaylor_nhds : ∀ᶠ z in 𝓝 z₀,
      L z = (∑ i ∈ Finset.range r, ((z - z₀) ^ i / (Nat.factorial i : ℂ)) *
        iteratedDeriv i L z₀) + (z - z₀) ^ r * g z := by
    have hmap : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝 z₀) (𝓝 0) := by
      have hc_sub : Continuous fun z : ℂ ↦ z - z₀ := continuous_id.sub continuous_const
      simpa only [sub_self] using hc_sub.tendsto z₀
    filter_upwards [hmap.eventually hF_eq] with z hz
    have hz_eq : L₀ (z - z₀) = L z := by dsimp [L₀]; rw [add_sub_cancel]
    rw [← hz_eq, hz, Finset.sum_range_succ]
    simp only [hderiv_shift, smul_eq_mul, g]
    ring
  constructor
  · rintro ⟨hord, htrail⟩
    obtain ⟨h, hh_an, hh_ne, hh_eq⟩ :=
      (meromorphicOrderAt_eq_int_iff hL.meromorphicAt).mp hord
    have htrail_eq : meromorphicTrailingCoeffAt L z₀ = h z₀ :=
      hh_an.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hh_ne hh_eq
    have hhz₀ : h z₀ = c := htrail_eq.symm.trans htrail
    have hh_nhds : ∀ᶠ z in 𝓝 z₀, L z = (z - z₀) ^ r • h z := by
      have hcont_rhs : ContinuousAt (fun z : ℂ ↦ (z - z₀) ^ r • h z) z₀ := by
        have : ContinuousAt (fun z : ℂ ↦ (z - z₀) ^ r * h z) z₀ :=
          ((continuousAt_id.sub continuousAt_const).pow r).mul hh_an.continuousAt
        simpa only [smul_eq_mul] using this
      refine (hL.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont_rhs).mp ?_
      filter_upwards [hh_eq] with z hz
      simpa [zpow_natCast] using hz
    have han_ord : analyticOrderAt L z₀ = (r : ℕ∞) :=
      (hL.analyticOrderAt_eq_natCast).mpr ⟨h, hh_an, hh_ne, hh_nhds⟩
    have hvan : ∀ k < r, iteratedDeriv k L z₀ = 0 :=
      ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hL).mp han_ord).1
    refine ⟨hvan, ?_⟩
    have hsum_zero : ∀ z : ℂ,
        ∑ i ∈ Finset.range r, ((z - z₀) ^ i / (Nat.factorial i : ℂ)) *
          iteratedDeriv i L z₀ = 0 := by
      intro z
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hvan i (Finset.mem_range.mp hi), mul_zero]
    have hgh_ne : g =ᶠ[𝓝[≠] z₀] h := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds htaylor_nhds,
        eventually_nhdsWithin_of_eventually_nhds hh_nhds, self_mem_nhdsWithin] with z hz1 hz2 hzne
      rw [hsum_zero z, zero_add] at hz1
      simp only [smul_eq_mul] at hz2
      have hpow_ne : (z - z₀) ^ r ≠ 0 := pow_ne_zero r (sub_ne_zero.mpr hzne)
      exact mul_left_cancel₀ hpow_ne (hz1.symm.trans hz2)
    have hgh_eq : g z₀ = h z₀ :=
      ((hg_an.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hh_an.continuousAt).mp
        hgh_ne).eq_of_nhds
    rw [← hg_val, hgh_eq, hhz₀]
  · rintro ⟨hvan, hlead⟩
    have hg_ne : g z₀ ≠ 0 := by rwa [hg_val, hlead]
    have h_nhdsNE : ∀ᶠ z in 𝓝[≠] z₀, L z = (z - z₀) ^ (r : ℤ) • g z := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds htaylor_nhds] with z hz
      have hsum_zero :
          ∑ i ∈ Finset.range r, ((z - z₀) ^ i / (Nat.factorial i : ℂ)) *
            iteratedDeriv i L z₀ = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hvan i (Finset.mem_range.mp hi), mul_zero]
      rw [hz, hsum_zero, zero_add, zpow_natCast, smul_eq_mul]
    refine ⟨(meromorphicOrderAt_eq_int_iff hL.meromorphicAt).mpr ⟨g, hg_an, hg_ne, h_nhdsNE⟩, ?_⟩
    rw [hg_an.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg_ne h_nhdsNE, hg_val, hlead]

/-- **Classical Tate (1965/66) Iterated-Derivative Formulation of `StrongBSD F W`**:
`StrongBSD F W` holds if and only if `Ш(W/F)` is finite and `W.LSeries` admits a meromorphic
continuation `L` holomorphic at `s = 1` whose derivatives `L^{(k)}(1)` vanish for all
`k < r = Module.finrank ℤ W(F)` and satisfy `L^{(r)}(1) / r! = bsdLeadingTerm F W`. -/
theorem strongBSD_iff_iteratedDeriv (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    StrongBSD F W ↔
      Finite (pointSha F W) ∧
      ∃ L : ℂ → ℂ,
        HasMeromorphicHasseWeilL W L ∧
        (∀ k < Module.finrank ℤ W.toAffine.Point, iteratedDeriv k L 1 = 0) ∧
        iteratedDeriv (Module.finrank ℤ W.toAffine.Point) L 1 /
          (Nat.factorial (Module.finrank ℤ W.toAffine.Point) : ℂ) =
          ((bsdLeadingTerm F W : ℝ) : ℂ) := by
  unfold StrongBSD
  refine and_congr_right fun hfin ↦ exists_congr fun L ↦ and_congr_right fun hL ↦ ?_
  have hpos : 0 < bsdLeadingTerm F W := (bsdLeadingTerm_pos_iff_finite_sha F W).mpr hfin
  have hne : ((bsdLeadingTerm F W : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  exact analyticAt_meromorphicOrder_and_trailingCoeff_iff_iteratedDeriv
    hL.2.1 (Module.finrank ℤ W.toAffine.Point) hne

/-- Rank-`0` specialization of `StrongBSD F W`: `L(1) = bsdLeadingTerm F W`. -/
theorem strongBSD_iff_of_finrank_eq_zero (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hr : Module.finrank ℤ W.toAffine.Point = 0) :
    StrongBSD F W ↔
      Finite (pointSha F W) ∧
      ∃ L : ℂ → ℂ, HasMeromorphicHasseWeilL W L ∧ L 1 = ((bsdLeadingTerm F W : ℝ) : ℂ) := by
  rw [strongBSD_iff_iteratedDeriv, hr]
  simp [Nat.factorial_zero]

/-- Rank-`1` specialization of `StrongBSD F W`: `L(1) = 0 ∧ L'(1) = bsdLeadingTerm F W`. -/
theorem strongBSD_iff_of_finrank_eq_one (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hr : Module.finrank ℤ W.toAffine.Point = 1) :
    StrongBSD F W ↔
      Finite (pointSha F W) ∧
      ∃ L : ℂ → ℂ,
        HasMeromorphicHasseWeilL W L ∧
        L 1 = 0 ∧ deriv L 1 = ((bsdLeadingTerm F W : ℝ) : ℂ) := by
  rw [strongBSD_iff_iteratedDeriv, hr]
  refine and_congr_right fun _ ↦ exists_congr fun L ↦ and_congr_right fun _ ↦ ?_
  simp [iteratedDeriv_one]

/-- Rank-`2` specialization of `StrongBSD F W`:
`L(1) = 0 ∧ L'(1) = 0 ∧ L''(1) / 2 = bsdLeadingTerm F W`. -/
theorem strongBSD_iff_of_finrank_eq_two (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hr : Module.finrank ℤ W.toAffine.Point = 2) :
    StrongBSD F W ↔
      Finite (pointSha F W) ∧
      ∃ L : ℂ → ℂ,
        HasMeromorphicHasseWeilL W L ∧
        L 1 = 0 ∧ deriv L 1 = 0 ∧
        iteratedDeriv 2 L 1 / 2 = ((bsdLeadingTerm F W : ℝ) : ℂ) := by
  rw [strongBSD_iff_iteratedDeriv, hr]
  refine and_congr_right fun _ ↦ exists_congr fun L ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hvan, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using hvan 0 (by decide)
    · simpa [iteratedDeriv_one] using hvan 1 (by decide)
    · simpa [Nat.factorial] using h2
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun k hk ↦ ?_, by simpa [Nat.factorial] using h2⟩
    interval_cases k
    · simpa using h0
    · simpa [iteratedDeriv_one] using h1

end IteratedDerivCharacterization

end TruthMines.Results.BirchSwinnertonDyer
