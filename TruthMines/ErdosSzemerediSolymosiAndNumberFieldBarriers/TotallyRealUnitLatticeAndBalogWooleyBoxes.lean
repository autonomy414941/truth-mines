import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Units.Regulator

/-!
# Totally Real Integer & Unit Lattice Boxes, High-Dimensional Balog–Wooley Sets, and Unit Equations

This module develops the pure-kernel algebraic-number-theoretic and geometry-of-numbers machinery
over arbitrary totally real number fields `K` underlying the high-dimensional Balog–Wooley
sum-product construction (`A = G · P`) and `h`-fold unit-box construction of
T. F. Bloom, W. Sawin, C. Schildkraut, and D. Zhelezov (*The sum-product conjecture is false for
real numbers*, `arXiv:2605.28781`, May 2026), tailored directly to Levent Alpöge's
`ErdosSzemeredi.lean` (`SumProductWith`, `ThreeSets`, `ManyFoldWith`):

1. **General Multi-Point Blichfeldt Difference-Set Theorem & Floor-Grid Separation Packing
   (`zLattice_measure_toReal_le_card_sub_mul_covolume`, `card_separated_real_box_le`,
   `volume_sumBoundedPiCube_ge`)**:
   - Proves on any `ℤ`-lattice `L` in a finite-dimensional real normed space `E` that for every
     measurable set `Ω ⊆ E` whose lattice differences `(Ω - Ω) ∩ L` lie in `S : Finset E`,
     `(volume Ω).toReal ≤ (S.card : ℝ) * ZLattice.covolume L`.
   - Proves via rescaled integer-floor injection (with zero measure theory) that every
     `δ`-separated finite family in `[-X, X]^ι` has cardinality at most
     `(2 * (X / δ) + 3) ^ Fintype.card ι`.
   - Proves via Fubini fiber-interval induction that the hyperplane-sum-bounded cube
     `{v : ι → ℝ | (∀ i, |v i| ≤ r) ∧ |s + ∑ i, v i| ≤ r}` (`|s| ≤ r`, `0 ≤ r`) has Lebesgue volume
     at least `(ENNReal.ofReal r) ^ Fintype.card ι` without external hyperplane-slice estimates.
2. **Two-Sided Additive Minkowski Integer-Box Bounds `B^+(K, X)`
   (`additiveIntegerBox`, `card_additiveIntegerBox_le`,
   `card_additiveIntegerBox_mul_sqrt_discr_ge`)**:
   Over every totally real number field `K` of degree `d = finrank ℚ K`,
   `X ^ d ≤ #(B^+(K, X)) * √|discr K|` and `#(B^+(K, X)) ≤ (2 * X + 3) ^ d`.
3. **Degree-Free Rational Unit Separation & Two-Sided Dirichlet Unit-Box Bounds `B^×(K, Y)`
   (`totallyReal_unit_eq_one_or_neg_one_of_two_thirds_three_halves`,
   `card_multiplicativeUnitBox_le`, `card_positiveUnitBox_mul_regulator_ge`)**:
   Proves by elementary integral-norm trapping on `u^2 + u⁻² - 2 ∈ 𝓞_K` that
   `(∀ w, 2 / 3 ≤ w u ∧ w u ≤ 3 / 2) → (u = 1 ∨ u = -1)`, yielding
   `(Y / 2) ^ (d - 1) ≤ #(B^×_+(K, Y)) * regulator K` and
   `#(B^×(K, Y)) ≤ 2 * (6 * Y + 3) ^ d`.
4. **Explicit High-Dimensional Balog–Wooley Set `A = G · P` & `h`-Fold Unit-Box Bounds
   (`balogWooleyFieldSet`, `balogWooleyFieldSet_bounds`, `manySums_unitFieldBox_card_le`,
   `manyProds_unitFieldBox_card_le`, `positiveRealUnitImage`)**:
   Establishes exact direct-product cardinality `#(G · P) = #G * #P` for
   `P = 10 M + B^+(K, M)` (`M ≥ 1`), together with explicit simultaneous upper bounds on `#(A + A)`,
   `#(A * A)`, `#(sums h U)`, and `#(prods h U)`.

## Attribution
The totally real number-field `A = G · P` construction, elementary unit-separation trick
(`u^2 + u⁻² - 2`), `h`-fold unit-box construction, and unit-equation application follow
T. F. Bloom, W. Sawin, C. Schildkraut, and D. Zhelezov, *The sum-product conjecture is false for
real numbers*, `arXiv:2605.28781` (2026), building on A. Balog and T. D. Wooley, *Quart. J. Math.
Oxford* 49 (1998), 267–273.
-/

set_option autoImplicit false

namespace TruthMines.ErdosSzemerediSolymosiAndNumberFieldBarriers

open scoped Classical Finset Pointwise BigOperators ENNReal NumberField
open MeasureTheory NumberField

/-! ## Section 1: Multi-Point Blichfeldt Theorem, Floor-Grid Separation, and Sum-Bounded Cubes -/

/-- Pointwise fiber-cardinality bound for multi-point Blichfeldt: if `(Ω - Ω) ∩ L ⊆ S`, then for
every `z : E` at most `S.card` lattice elements `g : L` satisfy `z ∈ (g : E) +ᵥ Ω`. -/
lemma tsum_indicator_vadd_le_card_mul_indicator
    {E : Type*} [AddCommGroup E]
    (L : Submodule ℤ E) (Ω F : Set E) (S : Finset E)
    (hsub : ∀ x ∈ Ω, ∀ y ∈ Ω, x - y ∈ (L : Set E) → x - y ∈ (S : Set E)) (z : E) :
    (∑' g : L, Set.indicator (((g : E) +ᵥ Ω) ∩ F) (1 : E → ℝ≥0∞) z) ≤
      (S.card : ℝ≥0∞) * Set.indicator F (1 : E → ℝ≥0∞) z := by
  by_cases hzF : z ∈ F
  · rw [Set.indicator_of_mem hzF, Pi.one_apply, mul_one]
    by_cases hex : ∃ g₀ : L, z ∈ ((g₀ : E) +ᵥ Ω) ∩ F
    · rcases hex with ⟨g₀, hg₀⟩
      rcases hg₀.1 with ⟨x₀, hx₀, hzx₀⟩
      have hx₀_eq : x₀ = z - (g₀ : E) := by
        dsimp [VAdd.vadd] at hzx₀
        exact eq_sub_of_add_eq' hzx₀
      let f_shift : L → E := fun g => (g : E) - (g₀ : E)
      let T : Finset L := S.preimage f_shift (fun g₁ _ g₂ _ h => Subtype.ext (sub_left_injective h))
      have hT_card : T.card ≤ S.card := by
        have hinj : Set.InjOn f_shift (T : Set L) :=
          fun g₁ _ g₂ _ h => Subtype.ext (sub_left_injective h)
        calc T.card = (T.image f_shift).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ S.card := Finset.card_le_card (by
              intro w hw
              rcases Finset.mem_image.mp hw with ⟨g, hgT, rfl⟩
              exact (Finset.mem_preimage (f := f_shift)).mp hgT)
      have hsupp : ∀ g : L, g ∉ T →
          Set.indicator (((g : E) +ᵥ Ω) ∩ F) (1 : E → ℝ≥0∞) z = 0 := by
        intro g hgT
        refine Set.indicator_of_notMem (fun hmem => hgT ?_) _
        rcases hmem.1 with ⟨x, hx, hzx⟩
        have hx_eq : x = z - (g : E) := by
          dsimp [VAdd.vadd] at hzx
          exact eq_sub_of_add_eq' hzx
        have hdiff_eq : x₀ - x = f_shift g := by
          dsimp [f_shift]
          rw [hx₀_eq, hx_eq]
          abel
        have hdiff_L : x₀ - x ∈ (L : Set E) := by
          rw [hdiff_eq]
          exact L.sub_mem g.2 g₀.2
        exact (Finset.mem_preimage (f := f_shift)).mpr (hdiff_eq ▸ hsub x₀ hx₀ x hx hdiff_L)
      rw [tsum_eq_sum hsupp]
      calc ∑ g ∈ T, Set.indicator (((g : E) +ᵥ Ω) ∩ F) (1 : E → ℝ≥0∞) z
          ≤ ∑ _g ∈ T, (1 : ℝ≥0∞) := by
            refine Finset.sum_le_sum fun g _ => ?_
            by_cases hm : z ∈ ((g : E) +ᵥ Ω) ∩ F
            · simp [Set.indicator_of_mem hm]
            · simp [Set.indicator_of_notMem hm]
        _ = (T.card : ℝ≥0∞) := by simp
        _ ≤ (S.card : ℝ≥0∞) := Nat.cast_le.mpr hT_card
    · push Not at hex
      have hzero : ∀ g : L, Set.indicator (((g : E) +ᵥ Ω) ∩ F) (1 : E → ℝ≥0∞) z = 0 :=
        fun g => Set.indicator_of_notMem (hex g) _
      simp [hzero]
  · rw [Set.indicator_of_notMem hzF, mul_zero]
    have hzero : ∀ g : L, Set.indicator (((g : E) +ᵥ Ω) ∩ F) (1 : E → ℝ≥0∞) z = 0 :=
      fun g => Set.indicator_of_notMem (fun hm => hzF hm.2) _
    simp [hzero]

/-- **General Multi-Point Blichfeldt Difference-Set Theorem on Any `ℤ`-Lattice**:
For any `ℤ`-lattice `L` in a finite-dimensional real normed space `E`, any measurable set
`Ω ⊆ E`, and any finite set `S : Finset E` containing `(Ω - Ω) ∩ L`,
`(volume Ω).toReal ≤ (S.card : ℝ) * ZLattice.covolume L`. -/
theorem zLattice_measure_toReal_le_card_sub_mul_covolume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (Ω : Set E) (hΩ : MeasurableSet Ω) (S : Finset E)
    (hsub : ∀ x ∈ Ω, ∀ y ∈ Ω, x - y ∈ (L : Set E) → x - y ∈ (S : Set E)) :
    (volume Ω).toReal ≤ (S.card : ℝ) * ZLattice.covolume L := by
  classical
  have : VAddInvariantMeasure L E volume :=
    ⟨fun c s _ => measure_preimage_add volume (c : E) s⟩
  let b := Module.Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)
  have hF_dom : IsAddFundamentalDomain L F volume :=
    ZLattice.isAddFundamentalDomain b volume
  have hF_meas : MeasurableSet F :=
    ZSpan.fundamentalDomain_measurableSet (b.ofZLatticeBasis ℝ L)
  have hcov : ZLattice.covolume L = (volume F).toReal := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hF_dom, measureReal_def]
  have hF_lt_top : volume F < ⊤ :=
    (ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ L)).measure_lt_top
  have hvol_le : volume Ω ≤ (S.card : ℝ≥0∞) * volume F := by
    rw [hF_dom.measure_eq_tsum Ω]
    have hterm : ∀ g : L,
        volume ((g +ᵥ Ω) ∩ F) =
          ∫⁻ z, Set.indicator (((g : E) +ᵥ Ω) ∩ F) (1 : E → ℝ≥0∞) z ∂volume := by
      intro g
      have hgm : MeasurableSet (((g : E) +ᵥ Ω) ∩ F) :=
        (hΩ.const_vadd (g : E)).inter hF_meas
      have hvadd : (g +ᵥ Ω : Set E) = (g : E) +ᵥ Ω := rfl
      rw [hvadd, lintegral_indicator hgm]
      simp
    simp_rw [hterm]
    rw [← lintegral_tsum (fun g => by
      have hgm : MeasurableSet (((g : E) +ᵥ Ω) ∩ F) :=
        (hΩ.const_vadd (g : E)).inter hF_meas
      exact measurable_one.indicator hgm |>.aemeasurable)]
    calc ∫⁻ z, (∑' g : L, Set.indicator (((g : E) +ᵥ Ω) ∩ F) (1 : E → ℝ≥0∞) z) ∂volume
        ≤ ∫⁻ z, (S.card : ℝ≥0∞) * Set.indicator F (1 : E → ℝ≥0∞) z ∂volume :=
          lintegral_mono (tsum_indicator_vadd_le_card_mul_indicator L Ω F S hsub)
      _ = (S.card : ℝ≥0∞) * ∫⁻ z, Set.indicator F (1 : E → ℝ≥0∞) z ∂volume :=
          lintegral_const_mul _ (measurable_one.indicator hF_meas)
      _ = (S.card : ℝ≥0∞) * volume F := by
          rw [lintegral_indicator hF_meas]
          simp
  have hrhs_ne_top : (S.card : ℝ≥0∞) * volume F ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top S.card) hF_lt_top.ne
  rw [hcov, ← ENNReal.toReal_natCast S.card, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hrhs_ne_top hvol_le

/-- Integer-floor injection bound: any `1`-separated finite family inside `[-M, M]^ι` (`M : ℕ`)
has cardinality at most `(2 * M + 1) ^ Fintype.card ι`. -/
theorem card_one_separated_nat_box_le
    {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (Φ : α → ι → ℝ) (M : ℕ)
    (hbox : ∀ a ∈ S, ∀ i : ι, |Φ a i| ≤ (M : ℝ))
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ i : ι, 1 ≤ |Φ a i - Φ b i|) :
    S.card ≤ (2 * M + 1) ^ Fintype.card ι := by
  classical
  let grid : Finset (ι → ℤ) :=
    Fintype.piFinset fun _ : ι => Finset.Icc (-(M : ℤ)) (M : ℤ)
  let q : α → ι → ℤ := fun a i => ⌊Φ a i⌋
  have hmem : ∀ a ∈ S, q a ∈ grid := by
    intro a ha
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hbd := abs_le.mp (hbox a ha i)
    refine ⟨?_, ?_⟩
    · exact Int.le_floor.mpr (by push_cast; linarith)
    · exact Int.floor_le_iff.mpr (by push_cast; linarith)
  have hinj : Set.InjOn q (S : Set α) := by
    intro a ha b hb hq
    by_contra hab
    rcases hsep a ha b hb hab with ⟨i, hi⟩
    have hqi : ⌊Φ a i⌋ = ⌊Φ b i⌋ := congrFun hq i
    have ha_lo : (⌊Φ a i⌋ : ℝ) ≤ Φ a i := Int.floor_le (Φ a i)
    have ha_hi : Φ a i < (⌊Φ a i⌋ : ℝ) + 1 := Int.lt_floor_add_one (Φ a i)
    have hb_lo : (⌊Φ a i⌋ : ℝ) ≤ Φ b i := hqi ▸ Int.floor_le (Φ b i)
    have hb_hi : Φ b i < (⌊Φ a i⌋ : ℝ) + 1 := hqi ▸ Int.lt_floor_add_one (Φ b i)
    rw [le_abs] at hi
    rcases hi with h1 | h2 <;> linarith
  have hgrid_card : grid.card = (2 * M + 1) ^ Fintype.card ι := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
    congr 1
    rw [Int.card_Icc]
    omega
  calc S.card = (S.image q).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ grid.card := Finset.card_le_card (by
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨a, ha, rfl⟩
        exact hmem a ha)
    _ = (2 * M + 1) ^ Fintype.card ι := hgrid_card

/-- Rescaled separation bound: any `δ`-separated (`0 < δ`) finite family inside `[-X, X]^ι`
(`0 ≤ X`) has cardinality at most `(2 * (X / δ) + 3) ^ Fintype.card ι`. -/
theorem card_separated_real_box_le
    {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (Φ : α → ι → ℝ) {X δ : ℝ} (hX : 0 ≤ X) (hδ : 0 < δ)
    (hbox : ∀ a ∈ S, ∀ i : ι, |Φ a i| ≤ X)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ i : ι, δ ≤ |Φ a i - Φ b i|) :
    (S.card : ℝ) ≤ (2 * (X / δ) + 3) ^ Fintype.card ι := by
  let M : ℕ := ⌈X / δ⌉₊
  let Ψ : α → ι → ℝ := fun a i => Φ a i / δ
  have hM_ge : X / δ ≤ (M : ℝ) := Nat.le_ceil (X / δ)
  have hM_le : (M : ℝ) ≤ X / δ + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (div_nonneg hX hδ.le))
  have hΨ_box : ∀ a ∈ S, ∀ i : ι, |Ψ a i| ≤ (M : ℝ) := by
    intro a ha i
    dsimp [Ψ]
    rw [abs_div, abs_of_pos hδ]
    exact (div_le_div_of_nonneg_right (hbox a ha i) hδ.le).trans hM_ge
  have hΨ_sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ i : ι, 1 ≤ |Ψ a i - Ψ b i| := by
    intro a ha b hb hab
    rcases hsep a ha b hb hab with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    dsimp [Ψ]
    rw [← sub_div, abs_div, abs_of_pos hδ]
    exact (le_div_iff₀ hδ).mpr (by linarith)
  have hnat := card_one_separated_nat_box_le S Ψ M hΨ_box hΨ_sep
  have hcast : (S.card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ Fintype.card ι := by
    exact_mod_cast hnat
  refine hcast.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  linarith

/-- The shifted hyperplane-sum-bounded cube
`{v : Fin n → ℝ | (∀ i, v i ∈ [-r, r]) ∧ s + ∑ i, v i ∈ [-r, r]}`. -/
def sumBoundedFinCube (n : ℕ) (r s : ℝ) : Set (Fin n → ℝ) :=
  {v : Fin n → ℝ | (∀ i : Fin n, v i ∈ Set.Icc (-r) r) ∧
    s + ∑ i : Fin n, v i ∈ Set.Icc (-r) r}

lemma measurableSet_sumBoundedFinCube (n : ℕ) (r s : ℝ) :
    MeasurableSet (sumBoundedFinCube n r s) := by
  have h1 : MeasurableSet {v : Fin n → ℝ | ∀ i : Fin n, v i ∈ Set.Icc (-r) r} := by
    have : {v : Fin n → ℝ | ∀ i : Fin n, v i ∈ Set.Icc (-r) r} =
        Set.pi Set.univ (fun _ => Set.Icc (-r) r) := by
      ext v
      exact ⟨fun h i _ => h i, fun h i => h i trivial⟩
    rw [this]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have h2 : MeasurableSet {v : Fin n → ℝ | s + ∑ i : Fin n, v i ∈ Set.Icc (-r) r} := by
    have hcont : Continuous (fun v : Fin n → ℝ => s + ∑ i : Fin n, v i) :=
      continuous_const.add (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
    exact hcont.measurable measurableSet_Icc
  exact h1.inter h2

/-- Fubini fiber-interval lower bound on `sumBoundedFinCube n r s`: for every `0 ≤ r` and
`s ∈ [-r, r]`, `volume (sumBoundedFinCube n r s) ≥ (ENNReal.ofReal r) ^ n`. -/
theorem volume_sumBoundedFinCube_ge :
    ∀ (n : ℕ) {r s : ℝ}, 0 ≤ r → s ∈ Set.Icc (-r) r →
      (ENNReal.ofReal r) ^ n ≤ volume (sumBoundedFinCube n r s)
  | 0, r, s, _, hs => by
      have huniv : sumBoundedFinCube 0 r s = Set.univ := by
        ext v
        simp [sumBoundedFinCube, hs]
      rw [pow_zero, huniv, volume_pi, Measure.pi_of_empty]
      simp
  | n + 1, r, s, hr, hs => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hmp : MeasurePreserving e volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      let J : Set ℝ := if 0 ≤ s then Set.Icc (-r) 0 else Set.Icc 0 r
      have hJ_meas : MeasurableSet J := by
        dsimp [J]
        split_ifs <;> exact measurableSet_Icc
      have hJ_sub : J ⊆ Set.Icc (-r) r := by
        intro x hx
        dsimp [J] at hx
        split_ifs at hx with hs0
        · exact ⟨hx.1, hx.2.trans hr⟩
        · exact ⟨(neg_nonpos.mpr hr).trans hx.1, hx.2⟩
      have hJ_shift : ∀ x ∈ J, s + x ∈ Set.Icc (-r) r := by
        intro x hx
        rcases hs with ⟨hs_lo, hs_hi⟩
        dsimp [J] at hx
        split_ifs at hx with hs0
        · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hJ_vol : volume J = ENNReal.ofReal r := by
        dsimp [J]
        split_ifs
        · simp [Real.volume_Icc]
        · simp [Real.volume_Icc]
      let W : Set (ℝ × (Fin n → ℝ)) :=
        {p | p.1 ∈ J ∧ p.2 ∈ sumBoundedFinCube n r (s + p.1)}
      have hW_sub : e ⁻¹' W ⊆ sumBoundedFinCube (n + 1) r s := by
        intro v hv
        rcases hv with ⟨hv0, hv_tail, hv_sum⟩
        refine ⟨?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact hJ_sub hv0
          · intro j
            exact hv_tail j
        · rw [Fin.sum_univ_succ, ← add_assoc]
          exact hv_sum
      have hvol_eq : volume (e ⁻¹' W) = volume W := hmp.measure_preimage_emb e.measurableEmbedding W
      have hW_meas : MeasurableSet W := by
        have h1 : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 ∈ J} :=
          measurable_fst hJ_meas
        have h2 : MeasurableSet {p : ℝ × (Fin n → ℝ) |
            ∀ j : Fin n, p.2 j ∈ Set.Icc (-r) r} := by
          have : {p : ℝ × (Fin n → ℝ) | ∀ j : Fin n, p.2 j ∈ Set.Icc (-r) r} =
              Prod.snd ⁻¹' Set.pi Set.univ (fun _ => Set.Icc (-r) r) := by
            ext p
            exact ⟨fun h j _ => h j, fun h j => h j trivial⟩
          rw [this]
          exact measurable_snd (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
        have h3 : MeasurableSet {p : ℝ × (Fin n → ℝ) |
            (s + p.1) + ∑ j : Fin n, p.2 j ∈ Set.Icc (-r) r} := by
          have hcont : Continuous (fun p : ℝ × (Fin n → ℝ) =>
              (s + p.1) + ∑ j : Fin n, p.2 j) :=
            (continuous_const.add continuous_fst).add
              (continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).comp continuous_snd)
          exact hcont.measurable measurableSet_Icc
        exact h1.inter (h2.inter h3)
      have hW_prod : volume W = ∫⁻ x, volume (Prod.mk x ⁻¹' W) ∂volume :=
        Measure.volume_eq_prod ℝ (Fin n → ℝ) ▸ Measure.prod_apply hW_meas
      calc (ENNReal.ofReal r) ^ (n + 1)
          = ENNReal.ofReal r * (ENNReal.ofReal r) ^ n := pow_succ' _ _
        _ = (∫⁻ x in J, (ENNReal.ofReal r) ^ n ∂volume) := by
            rw [setLIntegral_const, hJ_vol, mul_comm]
        _ ≤ ∫⁻ x in J, volume (Prod.mk x ⁻¹' W) ∂volume := by
            refine setLIntegral_mono' hJ_meas fun x hx => ?_
            have hpre : Prod.mk x ⁻¹' W = sumBoundedFinCube n r (s + x) := by
              ext u
              simp [W, hx]
            rw [hpre]
            exact volume_sumBoundedFinCube_ge n hr (hJ_shift x hx)
        _ ≤ ∫⁻ x, volume (Prod.mk x ⁻¹' W) ∂volume := setLIntegral_le_lintegral J _
        _ = volume W := hW_prod.symm
        _ = volume (e ⁻¹' W) := hvol_eq.symm
        _ ≤ volume (sumBoundedFinCube (n + 1) r s) := measure_mono hW_sub

/-- General indexed sum-bounded cube
`{v : ι → ℝ | (∀ i, v i ∈ [-r, r]) ∧ s + ∑ i, v i ∈ [-r, r]}`. -/
def sumBoundedPiCube (ι : Type*) [Fintype ι] (r s : ℝ) : Set (ι → ℝ) :=
  {v : ι → ℝ | (∀ i : ι, v i ∈ Set.Icc (-r) r) ∧
    s + ∑ i : ι, v i ∈ Set.Icc (-r) r}

lemma measurableSet_sumBoundedPiCube (ι : Type*) [Fintype ι] (r s : ℝ) :
    MeasurableSet (sumBoundedPiCube ι r s) := by
  have h1 : MeasurableSet {v : ι → ℝ | ∀ i : ι, v i ∈ Set.Icc (-r) r} := by
    have : {v : ι → ℝ | ∀ i : ι, v i ∈ Set.Icc (-r) r} =
        Set.pi Set.univ (fun _ => Set.Icc (-r) r) := by
      ext v
      exact ⟨fun h i _ => h i, fun h i => h i trivial⟩
    rw [this]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have h2 : MeasurableSet {v : ι → ℝ | s + ∑ i : ι, v i ∈ Set.Icc (-r) r} := by
    have hcont : Continuous (fun v : ι → ℝ => s + ∑ i : ι, v i) :=
      continuous_const.add (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
    exact hcont.measurable measurableSet_Icc
  exact h1.inter h2

/-- Volume lower bound for `sumBoundedPiCube ι r s` over any finite index type `ι`. -/
theorem volume_sumBoundedPiCube_ge (ι : Type*) [Fintype ι] {r s : ℝ}
    (hr : 0 ≤ r) (hs : s ∈ Set.Icc (-r) r) :
    (ENNReal.ofReal r) ^ Fintype.card ι ≤ volume (sumBoundedPiCube ι r s) := by
  let e_idx : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e : (Fin (Fintype.card ι) → ℝ) ≃ᵐ (ι → ℝ) :=
    MeasurableEquiv.arrowCongr' e_idx (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_arrowCongr' e_idx (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have he_apply : ∀ (v : Fin (Fintype.card ι) → ℝ) (i : ι), e v i = v (e_idx.symm i) :=
    fun _ _ => rfl
  have hpre : e ⁻¹' sumBoundedPiCube ι r s = sumBoundedFinCube (Fintype.card ι) r s := by
    ext v
    change ((∀ i : ι, e v i ∈ Set.Icc (-r) r) ∧ s + ∑ i : ι, e v i ∈ Set.Icc (-r) r) ↔
      ((∀ j : Fin (Fintype.card ι), v j ∈ Set.Icc (-r) r) ∧
        s + ∑ j : Fin (Fintype.card ι), v j ∈ Set.Icc (-r) r)
    have hsum_eq : ∑ i : ι, e v i = ∑ j : Fin (Fintype.card ι), v j := by
      simp_rw [he_apply]
      exact Fintype.sum_equiv e_idx.symm _ _ fun _ => rfl
    rw [hsum_eq]
    refine and_congr_left' ⟨fun h j => ?_, fun h i => ?_⟩
    · have := h (e_idx j)
      rwa [he_apply, Equiv.symm_apply_apply] at this
    · rw [he_apply]
      exact h (e_idx.symm i)
  rw [← hmp.measure_preimage_emb e.measurableEmbedding (sumBoundedPiCube ι r s), hpre]
  exact volume_sumBoundedFinCube_ge (Fintype.card ι) hr hs

/-! ## Section 2: Two-Sided Additive Minkowski Integer-Box Bounds `B^+(K, X)` -/

/-- Over a totally real number field `K`, the real embedding associated to `w : InfinitePlace K`. -/
noncomputable def totallyRealEmbedding
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (w : InfinitePlace K) : K →+* ℝ :=
  InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)

lemma abs_totallyRealEmbedding_apply
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (w : InfinitePlace K) (x : K) :
    |totallyRealEmbedding K w x| = w x := by
  simpa [totallyRealEmbedding, Real.norm_eq_abs] using
    InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w) x

/-- Over a totally real number field `K`, the covolume of `mixedEmbedding.integerLattice K` is
`√|discr K|`. -/
theorem totallyReal_covolume_integerLattice
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    ZLattice.covolume (mixedEmbedding.integerLattice K) =
      Real.sqrt |(NumberField.discr K : ℝ)| := by
  rw [mixedEmbedding.covolume_integerLattice, IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero,
    one_mul]

/-- Injective ring-of-integers map into `mixedSpace K`. -/
noncomputable def intToMixed (K : Type*) [Field K] [NumberField K] :
    𝓞 K → mixedEmbedding.mixedSpace K :=
  fun α => mixedEmbedding K (α : K)

lemma intToMixed_injective (K : Type*) [Field K] [NumberField K] :
    Function.Injective (intToMixed K) :=
  fun _ _ h => RingOfIntegers.ext (mixedEmbedding_injective K h)

lemma mem_integerLattice_iff_exists_intToMixed
    {K : Type*} [Field K] [NumberField K] (v : mixedEmbedding.mixedSpace K) :
    v ∈ mixedEmbedding.integerLattice K ↔ ∃ α : 𝓞 K, intToMixed K α = v := by
  rfl

lemma totallyReal_norm_mixedEmbedding_eq_iff_le
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    (x : K) {X : ℝ} (_hX : 0 ≤ X) :
    ‖mixedEmbedding K x‖ ≤ X ↔ ∀ w : InfinitePlace K, w x ≤ X := by
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
  simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left,
    mixedEmbedding.normAtPlace_apply]

lemma setFinite_additiveIntegerBox
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (X : ℝ) :
    {α : 𝓞 K | ∀ w : InfinitePlace K, w (α : K) ≤ X}.Finite := by
  by_cases hX : 0 ≤ X
  · have hlat :=
      ZSpan.setFinite_inter (mixedEmbedding.latticeBasis K)
        (Metric.isBounded_closedBall (x := (0 : mixedEmbedding.mixedSpace K)) (r := X))
    rw [mixedEmbedding.span_latticeBasis K] at hlat
    refine (hlat.preimage (intToMixed_injective K).injOn).subset ?_
    intro α hα
    refine ⟨?_, ⟨α, rfl⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖mixedEmbedding K (α : K)‖ ≤ X
    rw [totallyReal_norm_mixedEmbedding_eq_iff_le (α : K) hX]
    exact hα
  · obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
    convert Set.finite_empty
    ext α
    simp only [Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 : 0 ≤ w₀ (α : K) := apply_nonneg w₀ (α : K)
    have h1 : w₀ (α : K) ≤ X := h w₀
    linarith

/-- **The Additive Minkowski Integer Box `B^+(K, X)`**:
`{α ∈ 𝓞 K : ∀ w : InfinitePlace K, w (α : K) ≤ X}`. -/
noncomputable def additiveIntegerBox
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (X : ℝ) : Finset (𝓞 K) :=
  (setFinite_additiveIntegerBox K X).toFinset

theorem mem_additiveIntegerBox_iff
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (X : ℝ) (α : 𝓞 K) :
    α ∈ additiveIntegerBox K X ↔ ∀ w : InfinitePlace K, w (α : K) ≤ X := by
  simp [additiveIntegerBox]

/-- Distinct algebraic integers in a totally real number field are `1`-separated in `L^∞` across
real embeddings. -/
theorem totallyReal_one_separated_ringOfIntegers
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    {α β : 𝓞 K} (hne : α ≠ β) :
    ∃ w : InfinitePlace K,
      1 ≤ |totallyRealEmbedding K w (α : K) - totallyRealEmbedding K w (β : K)| := by
  by_contra hnot
  push Not at hnot
  have hlt : ∀ w : InfinitePlace K, w ((α - β : 𝓞 K) : K) < 1 := by
    intro w
    have hsub : totallyRealEmbedding K w ((α - β : 𝓞 K) : K) =
        totallyRealEmbedding K w (α : K) - totallyRealEmbedding K w (β : K) := by
      simp [map_sub]
    rw [← abs_totallyRealEmbedding_apply w ((α - β : 𝓞 K) : K), hsub]
    exact hnot w
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hge : 1 ≤ w₀ ((α - β : 𝓞 K) : K) :=
    InfinitePlace.one_le_of_lt_one (sub_ne_zero.mpr hne) (fun z _ => hlt z)
  linarith [hlt w₀]

/-- **Upper Bound on `#B^+(K, X)`**:
For every totally real number field `K` and `0 ≤ X`,
`((additiveIntegerBox K X).card : ℝ) ≤ (2 * X + 3) ^ Module.finrank ℚ K`. -/
theorem card_additiveIntegerBox_le
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] {X : ℝ} (hX : 0 ≤ X) :
    ((additiveIntegerBox K X).card : ℝ) ≤ (2 * X + 3) ^ Module.finrank ℚ K := by
  classical
  have hcard_places : Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
    rw [IsTotallyReal.finrank K, InfinitePlace.nrRealPlaces]
    exact (Fintype.card_congr
      (Equiv.subtypeUnivEquiv (fun w : InfinitePlace K => IsTotallyReal.isReal w))).symm
  have hbd := card_separated_real_box_le
    (additiveIntegerBox K X) (fun α w => totallyRealEmbedding K w (α : K)) hX zero_lt_one
    (fun α hα w => by
      rw [abs_totallyRealEmbedding_apply]
      exact (mem_additiveIntegerBox_iff X α).mp hα w)
    (fun α _ β _ hab => totallyReal_one_separated_ringOfIntegers hab)
  simpa [div_one, hcard_places] using hbd

/-- **Lower Bound on `#B^+(K, X)` via Multi-Point Blichfeldt**:
For every totally real number field `K` and `0 ≤ X`,
`X ^ Module.finrank ℚ K ≤ ((additiveIntegerBox K X).card : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|`. -/
theorem card_additiveIntegerBox_mul_sqrt_discr_ge
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] {X : ℝ} (hX : 0 ≤ X) :
    X ^ Module.finrank ℚ K ≤
      ((additiveIntegerBox K X).card : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)| := by
  classical
  let Ω₁ : Set ({w : InfinitePlace K // InfinitePlace.IsReal w} → ℝ) :=
    Set.pi Set.univ fun _ => Set.Icc (-(X / 2)) (X / 2)
  let Ω₂ : Set ({w : InfinitePlace K // InfinitePlace.IsComplex w} → ℂ) := Set.univ
  let Ω : Set (mixedEmbedding.mixedSpace K) := Ω₁ ×ˢ Ω₂
  have hΩ_meas : MeasurableSet Ω :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod MeasurableSet.univ
  have h_empty_c : IsEmpty {w : InfinitePlace K // InfinitePlace.IsComplex w} := by
    refine ⟨fun ⟨w, hw⟩ => ?_⟩
    exact InfinitePlace.not_isReal_iff_isComplex.mpr hw (IsTotallyReal.isReal w)
  have hΩ₂_vol : volume Ω₂ = 1 := by
    rw [volume_pi, Measure.pi_of_empty]
    simp [Ω₂]
  have hΩ₁_vol : volume Ω₁ = (ENNReal.ofReal X) ^ Module.finrank ℚ K := by
    rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Real.volume_Icc]
    have hlen : X / 2 - -(X / 2) = X := by ring
    rw [hlen, ← InfinitePlace.nrRealPlaces, ← IsTotallyReal.finrank K]
  have hΩ_vol : (volume Ω).toReal = X ^ Module.finrank ℚ K := by
    have hprod : volume Ω = volume Ω₁ * volume Ω₂ := Measure.prod_prod Ω₁ Ω₂
    rw [hprod, hΩ₂_vol, mul_one, hΩ₁_vol, ENNReal.toReal_pow, ENNReal.toReal_ofReal hX]
  let S : Finset (mixedEmbedding.mixedSpace K) :=
    (additiveIntegerBox K X).image (intToMixed K)
  have hS_card : S.card = (additiveIntegerBox K X).card :=
    Finset.card_image_of_injective _ (intToMixed_injective K)
  have hsub : ∀ x ∈ Ω, ∀ y ∈ Ω,
      x - y ∈ (mixedEmbedding.integerLattice K : Set (mixedEmbedding.mixedSpace K)) →
      x - y ∈ (S : Set (mixedEmbedding.mixedSpace K)) := by
    intro x hx y hy hxy
    rcases (mem_integerLattice_iff_exists_intToMixed (x - y)).mp hxy with ⟨α, hα⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨α, (mem_additiveIntegerBox_iff X α).mpr ?_, hα⟩
    intro w
    let wr : {w : InfinitePlace K // InfinitePlace.IsReal w} := ⟨w, IsTotallyReal.isReal w⟩
    have hx_w : x.1 wr ∈ Set.Icc (-(X / 2)) (X / 2) := hx.1 wr trivial
    have hy_w : y.1 wr ∈ Set.Icc (-(X / 2)) (X / 2) := hy.1 wr trivial
    have hcomp : (intToMixed K α).1 wr = x.1 wr - y.1 wr := by
      rw [hα]
      rfl
    have hemb : (intToMixed K α).1 wr = totallyRealEmbedding K w (α : K) := by
      simp [intToMixed, totallyRealEmbedding, wr]
    rw [← abs_totallyRealEmbedding_apply w (α : K), ← hemb, hcomp, abs_le]
    exact ⟨by linarith [hx_w.1, hy_w.2], by linarith [hx_w.2, hy_w.1]⟩
  have hblich := zLattice_measure_toReal_le_card_sub_mul_covolume
    (mixedEmbedding.integerLattice K) Ω hΩ_meas S hsub
  rwa [hΩ_vol, hS_card, totallyReal_covolume_integerLattice K] at hblich

/-! ## Section 3: Rational Unit Separation and Dirichlet Unit-Box Bounds `B^×(K, Y)` -/

/-- **Degree-Free Rational Unit Separation Lemma** (rational `[2/3, 3/2]` variant of
Bloom–Sawin–Schildkraut–Zhelezov `arXiv:2605.28781` Lemma 3.4):
If `u ∈ (𝓞 K)ˣ` in a totally real number field `K` satisfies `2 / 3 ≤ w (u : K) ≤ 3 / 2` at every
infinite place `w`, then `u = 1 ∨ u = -1`. -/
theorem totallyReal_unit_eq_one_or_neg_one_of_two_thirds_three_halves
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (u : (𝓞 K)ˣ)
    (hu : ∀ w : InfinitePlace K, (2 / 3 : ℝ) ≤ w (u : K) ∧ w (u : K) ≤ 3 / 2) :
    u = 1 ∨ u = -1 := by
  let α : 𝓞 K := (u : 𝓞 K) ^ 2 + ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ^ 2 - 2
  have hα_lt_one : ∀ w : InfinitePlace K, w (α : K) < 1 := by
    intro w
    let σ := totallyRealEmbedding K w
    let t : ℝ := σ (u : K)
    have ht_abs : |t| = w (u : K) := abs_totallyRealEmbedding_apply w (u : K)
    have ht_lo : (2 / 3 : ℝ) ≤ |t| := ht_abs ▸ (hu w).1
    have ht_hi : |t| ≤ 3 / 2 := ht_abs ▸ (hu w).2
    have ht_ne : t ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at ht_lo
      norm_num at ht_lo
    have htsq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht_ne
    have htsq_lo : (4 / 9 : ℝ) ≤ t ^ 2 := by
      have hpow : (2 / 3 : ℝ) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by norm_num) ht_lo 2
      rw [sq_abs] at hpow
      linarith
    have htsq_hi : t ^ 2 ≤ 9 / 4 := by
      have hpow : |t| ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht_hi 2
      rw [sq_abs] at hpow
      linarith
    have hu_inv : σ (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = t⁻¹ := by
      have hmul : t * σ (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
        dsimp [t]
        rw [← map_mul]
        have h1 : ((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
          norm_cast
          exact Units.mul_inv u
        rw [h1, map_one]
      exact eq_inv_of_mul_eq_one_right hmul
    have hσα : σ (α : K) = t ^ 2 + (t ^ 2)⁻¹ - 2 := by
      dsimp [α]
      push_cast
      rw [map_sub, map_add, map_pow, map_pow, hu_inv, inv_pow]
      have h2 : σ ((2 : 𝓞 K) : K) = 2 := by
        change σ (2 : K) = 2
        exact map_ofNat σ 2
      rw [h2]
    have hnonneg : 0 ≤ t ^ 2 + (t ^ 2)⁻¹ - 2 := by
      have hsq : 0 ≤ (t - t⁻¹) ^ 2 := sq_nonneg (t - t⁻¹)
      have hexp : (t - t⁻¹) ^ 2 = t ^ 2 + (t ^ 2)⁻¹ - 2 := by
        field_simp [ht_ne]
        ring
      linarith
    have hupper : t ^ 2 + (t ^ 2)⁻¹ - 2 ≤ 25 / 36 := by
      rw [← sub_nonpos]
      have hmul_le : t ^ 2 * (t ^ 2 + (t ^ 2)⁻¹ - 2 - 25 / 36) ≤ 0 := by
        have hident : t ^ 2 * (t ^ 2 + (t ^ 2)⁻¹ - 2 - 25 / 36) =
            (t ^ 2 - 4 / 9) * (t ^ 2 - 9 / 4) := by
          field_simp [htsq_pos.ne']
          ring
        rw [hident]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      exact nonpos_of_mul_nonpos_right hmul_le htsq_pos
    rw [← abs_totallyRealEmbedding_apply w (α : K)]
    change |σ (α : K)| < 1
    rw [hσα, abs_of_nonneg hnonneg]
    linarith
  have hα_zero : α = 0 := by
    by_contra hne
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have hge := InfinitePlace.one_le_of_lt_one (w := w₀) hne (fun z _ => hα_lt_one z)
    linarith [hα_lt_one w₀]
  have hu_sq_one : ((u : 𝓞 K) : K) ^ 2 = 1 := by
    let z : K := ((u : 𝓞 K) : K)
    have h1 : z * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
      dsimp [z]
      norm_cast
      exact Units.mul_inv u
    have hK0 : ((α : 𝓞 K) : K) = 0 := by simp [hα_zero]
    have hmul0 : z ^ 2 * ((α : 𝓞 K) : K) = 0 := by simp [hK0]
    have hsq0 : (z ^ 2 - 1) ^ 2 = 0 := by
      have ha : ((α : 𝓞 K) : K) =
          z ^ 2 + (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 - 2 := by
        dsimp [α, z]
        push_cast
        rfl
      have hexp : (z ^ 2 - 1) ^ 2 = z ^ 2 * ((α : 𝓞 K) : K) := by
        rw [ha]
        linear_combination -(z * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) + 1) * h1
      rw [hexp, hmul0]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  rcases sq_eq_one_iff.mp hu_sq_one with h1 | hm1
  · left
    exact Units.ext (RingOfIntegers.ext (by simpa using h1))
  · right
    exact Units.ext (RingOfIntegers.ext (by simpa using hm1))

/-- Explicit rational lower bound `1 / 3 < log (3 / 2)` (via `e < 27 / 8 = (3 / 2)^3`). -/
lemma one_third_lt_log_three_halves : (1 / 3 : ℝ) < Real.log (3 / 2) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp1 : Real.exp 1 < 27 / 8 :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  by_contra hnot
  have hge : (3 / 2 : ℝ) ≤ Real.exp (1 / 3) := le_of_not_gt hnot
  have hpow : (3 / 2 : ℝ) ^ 3 ≤ (Real.exp (1 / 3)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hge 3
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  linarith

lemma setFinite_multiplicativeUnitBox
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (Y : ℝ) :
    {u : (𝓞 K)ˣ | ∀ w : InfinitePlace K, |Real.log (w (u : K))| ≤ Y}.Finite := by
  by_cases hY : 0 ≤ Y
  · have hint : {u : (𝓞 K)ˣ | ((u : 𝓞 K) : K) ∈
        (↑(additiveIntegerBox K (Real.exp Y)) : Set (𝓞 K)).image
          (fun α : 𝓞 K => (α : K))}.Finite :=
      ((additiveIntegerBox K (Real.exp Y)).finite_toSet.image (fun α : 𝓞 K => (α : K))).preimage
        (fun u₁ _ u₂ _ h => Units.ext (RingOfIntegers.ext h))
    refine hint.subset ?_
    intro u hu
    refine ⟨(u : 𝓞 K), ?_, rfl⟩
    rw [Finset.mem_coe, mem_additiveIntegerBox_iff]
    intro w
    have hpos : 0 < w (u : K) := Units.pos_at_place u w
    have hlog : Real.log (w (u : K)) ≤ Y := (abs_le.mp (hu w)).2
    exact (Real.log_le_iff_le_exp hpos).mp hlog
  · obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
    convert Set.finite_empty
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 : 0 ≤ |Real.log (w₀ (u : K))| := abs_nonneg _
    linarith [h w₀]

lemma totallyReal_place_neg
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (w : InfinitePlace K) (x : K) :
    w (-x) = w x := by
  rw [← abs_totallyRealEmbedding_apply w (-x), ← abs_totallyRealEmbedding_apply w x,
    map_neg, abs_neg]

lemma totallyReal_place_add_le
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (w : InfinitePlace K) (x y : K) :
    w (x + y) ≤ w x + w y := by
  rw [← abs_totallyRealEmbedding_apply w (x + y), ← abs_totallyRealEmbedding_apply w x,
    ← abs_totallyRealEmbedding_apply w y, map_add]
  exact abs_add_le _ _

/-- **The Dirichlet Multiplicative Unit Box `B^×(K, Y)`**:
`{u ∈ (𝓞 K)ˣ : ∀ w : InfinitePlace K, |log (w u)| ≤ Y}`. -/
noncomputable def multiplicativeUnitBox
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (Y : ℝ) : Finset (𝓞 K)ˣ :=
  (setFinite_multiplicativeUnitBox K Y).toFinset

theorem mem_multiplicativeUnitBox_iff
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (Y : ℝ) (u : (𝓞 K)ˣ) :
    u ∈ multiplicativeUnitBox K Y ↔ ∀ w : InfinitePlace K, |Real.log (w (u : K))| ≤ Y := by
  simp [multiplicativeUnitBox]

/-- Units in `B^×(K, Y)` whose image under a given real embedding `σ : K →+* ℝ` is positive. -/
noncomputable def positiveUnitBox
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (σ : K →+* ℝ) (Y : ℝ) : Finset (𝓞 K)ˣ :=
  (multiplicativeUnitBox K Y).filter fun u => 0 < σ (u : K)

theorem mem_positiveUnitBox_iff
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    (σ : K →+* ℝ) (Y : ℝ) (u : (𝓞 K)ˣ) :
    u ∈ positiveUnitBox K σ Y ↔
      (∀ w : InfinitePlace K, |Real.log (w (u : K))| ≤ Y) ∧ 0 < σ (u : K) := by
  simp [positiveUnitBox, mem_multiplicativeUnitBox_iff]

/--Distinct `σ`-positive units in `K` are `(1 / 3)`-separated in `L^∞` across `w ↦ log (w u)`. -/
theorem positiveUnit_log_separated
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] (σ : K →+* ℝ)
    {u v : (𝓞 K)ˣ} (hu : 0 < σ (u : K)) (hv : 0 < σ (v : K)) (hne : u ≠ v) :
    ∃ w : InfinitePlace K, (1 / 3 : ℝ) ≤ |Real.log (w (u : K)) - Real.log (w (v : K))| := by
  by_contra hnot
  push Not at hnot
  have hbd : ∀ w : InfinitePlace K,
      (2 / 3 : ℝ) ≤ w (((u * v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ∧
      w (((u * v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ≤ 3 / 2 := by
    intro w
    have hu_pos : 0 < w (u : K) := Units.pos_at_place u w
    have hv_pos : 0 < w (v : K) := Units.pos_at_place v w
    have hmul_val : w (((u * v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = w (u : K) / w (v : K) := by
      have hK : (((u * v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (u : K) / (v : K) := by
        rw [div_eq_mul_inv]
        push_cast
        congr 1
        refine eq_inv_of_mul_eq_one_left ?_
        norm_cast
        exact Units.inv_mul v
      rw [hK, map_div₀]
    have hlog_lt : |Real.log (w (((u * v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K))| < Real.log (3 / 2) := by
      rw [hmul_val, Real.log_div hu_pos.ne' hv_pos.ne']
      exact lt_trans (hnot w) one_third_lt_log_three_halves
    have hval_pos : 0 < w (((u * v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) :=
      Units.pos_at_place (u * v⁻¹) w
    rcases abs_lt.mp hlog_lt with ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · have hneg : Real.log (2 / 3) = -Real.log (3 / 2) := by
        rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      exact le_of_lt ((Real.log_lt_log_iff (by norm_num) hval_pos).mp (hneg ▸ hlo))
    · exact le_of_lt ((Real.log_lt_log_iff hval_pos (by norm_num)).mp hhi)
  rcases totallyReal_unit_eq_one_or_neg_one_of_two_thirds_three_halves (u * v⁻¹) hbd with h1 | hm1
  · exact hne (mul_inv_eq_one.mp h1)
  · have hσ : σ (((u * v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = -1 := by
      rw [hm1]
      simp
    have hσ_pos : 0 < σ (((u * v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) := by
      have hK : (((u * v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (u : K) / (v : K) := by
        rw [div_eq_mul_inv]
        push_cast
        congr 1
        refine eq_inv_of_mul_eq_one_left ?_
        norm_cast
        exact Units.inv_mul v
      rw [hK, map_div₀]
      exact div_pos hu hv
    linarith

/-- **Upper Bound on `#B^×_+(K, σ, Y)`**:
For every totally real number field `K`, real embedding `σ : K →+* ℝ`, and `0 ≤ Y`,
`((positiveUnitBox K σ Y).card : ℝ) ≤ (6 * Y + 3) ^ Module.finrank ℚ K`. -/
theorem card_positiveUnitBox_le
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (σ : K →+* ℝ) {Y : ℝ} (hY : 0 ≤ Y) :
    ((positiveUnitBox K σ Y).card : ℝ) ≤ (6 * Y + 3) ^ Module.finrank ℚ K := by
  classical
  have hcard_places : Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
    rw [IsTotallyReal.finrank K, InfinitePlace.nrRealPlaces]
    exact (Fintype.card_congr
      (Equiv.subtypeUnivEquiv (fun w : InfinitePlace K => IsTotallyReal.isReal w))).symm
  have hbd := card_separated_real_box_le
    (positiveUnitBox K σ Y) (fun u w => Real.log (w (u : K))) hY (by norm_num : (0 : ℝ) < 1 / 3)
    (fun u hu w => ((mem_positiveUnitBox_iff σ Y u).mp hu).1 w)
    (fun u hu v hv huv =>
      positiveUnit_log_separated σ ((mem_positiveUnitBox_iff σ Y u).mp hu).2
        ((mem_positiveUnitBox_iff σ Y v).mp hv).2 huv)
  have hsimp : 2 * (Y / (1 / 3)) + 3 = 6 * Y + 3 := by ring
  rwa [hsimp, hcard_places] at hbd

/-- Exact `2 : 1` sign partition `B^×(K, Y) = B^×_+(K, σ, Y) ⊔ (- B^×_+(K, σ, Y))`. -/
theorem card_multiplicativeUnitBox_eq_two_mul_positiveUnitBox
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (σ : K →+* ℝ) (Y : ℝ) :
    (multiplicativeUnitBox K Y).card = 2 * (positiveUnitBox K σ Y).card := by
  classical
  let negBox : Finset (𝓞 K)ˣ := (positiveUnitBox K σ Y).image (fun u => -u)
  have hneg_inj : Function.Injective (fun u : (𝓞 K)ˣ => -u) := neg_injective
  have hdisj : Disjoint (positiveUnitBox K σ Y) negBox := by
    refine Finset.disjoint_left.mpr fun u hu hneg => ?_
    rcases Finset.mem_image.mp hneg with ⟨v, hv, rfl⟩
    have hu_pos : 0 < σ ((-v : (𝓞 K)ˣ) : K) := ((mem_positiveUnitBox_iff σ Y (-v)).mp hu).2
    have hv_pos : 0 < σ (v : K) := ((mem_positiveUnitBox_iff σ Y v).mp hv).2
    have hneg_map : σ ((-v : (𝓞 K)ˣ) : K) = -σ (v : K) := by
      push_cast
      exact map_neg σ (v : K)
    linarith
  have hunion : multiplicativeUnitBox K Y = positiveUnitBox K σ Y ∪ negBox := by
    ext u
    simp only [Finset.mem_union, negBox, Finset.mem_image, mem_positiveUnitBox_iff,
      mem_multiplicativeUnitBox_iff]
    constructor
    · intro hu
      have hne0 : σ (u : K) ≠ 0 := by
        intro h0
        have hu_ne : (u : K) ≠ 0 := fun h => Units.ne_zero u (RingOfIntegers.ext h)
        exact hu_ne ((map_eq_zero_iff σ σ.injective).mp h0)
      rcases lt_trichotomy (σ (u : K)) 0 with hlt | h0 | hgt
      · right
        refine ⟨-u, ⟨?_, ?_⟩, neg_neg u⟩
        · intro w
          have hw_neg : w ((-u : (𝓞 K)ˣ) : K) = w (u : K) := by
            push_cast
            exact totallyReal_place_neg w (u : K)
          rw [hw_neg]
          exact hu w
        · push_cast
          rw [map_neg]
          linarith
      · exact False.elim (hne0 h0)
      · left
        exact ⟨hu, hgt⟩
    · rintro (⟨hu, _⟩ | ⟨v, ⟨hv, _⟩, rfl⟩)
      · exact hu
      · intro w
        have hw_neg : w ((-v : (𝓞 K)ˣ) : K) = w (v : K) := by
          push_cast
          exact totallyReal_place_neg w (v : K)
        rw [hw_neg]
        exact hv w
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hneg_inj,
    two_mul]

/-- **Upper Bound on `#B^×(K, Y)`**:
For every totally real number field `K` and `0 ≤ Y`,
`((multiplicativeUnitBox K Y).card : ℝ) ≤ 2 * (6 * Y + 3) ^ Module.finrank ℚ K`. -/
theorem card_multiplicativeUnitBox_le
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] {Y : ℝ} (hY : 0 ≤ Y) :
    ((multiplicativeUnitBox K Y).card : ℝ) ≤ 2 * (6 * Y + 3) ^ Module.finrank ℚ K := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let σ := totallyRealEmbedding K w₀
  rw [card_multiplicativeUnitBox_eq_two_mul_positiveUnitBox K σ Y]
  push_cast
  exact mul_le_mul_of_nonneg_left (card_positiveUnitBox_le K σ hY) (by norm_num)

/-- **Lower Bound on `#B^×_+(K, σ, Y)` via Multi-Point Blichfeldt on `Units.unitLattice K`**:
For every totally real number field `K`, real embedding `σ : K →+* ℝ`, and `0 ≤ Y`,
`(Y / 2) ^ (Module.finrank ℚ K - 1) ≤ ((positiveUnitBox K σ Y).card : ℝ) * NumberField.Units.regulator K`. -/
theorem card_positiveUnitBox_mul_regulator_ge
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (σ : K →+* ℝ) {Y : ℝ} (hY : 0 ≤ Y) :
    (Y / 2) ^ (Module.finrank ℚ K - 1) ≤
      ((positiveUnitBox K σ Y).card : ℝ) * NumberField.Units.regulator K := by
  classical
  let ι := {w : InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀}
  have hcard_ι : Fintype.card ι = Module.finrank ℚ K - 1 := by
    have htot : Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
      rw [IsTotallyReal.finrank K, InfinitePlace.nrRealPlaces]
      exact (Fintype.card_congr
        (Equiv.subtypeUnivEquiv (fun w : InfinitePlace K => IsTotallyReal.isReal w))).symm
    let w0 : InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
    have hw0_card : Fintype.card {w : InfinitePlace K // w = w0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨w0, rfl⟩, fun x => Subtype.ext x.2⟩
    rw [Fintype.card_subtype_compl (fun w : InfinitePlace K => w = w0), hw0_card, htot]
  let Ω : Set (NumberField.Units.dirichletUnitTheorem.logSpace K) :=
    sumBoundedPiCube ι (Y / 2) 0
  have hΩ_meas : MeasurableSet Ω := measurableSet_sumBoundedPiCube ι (Y / 2) 0
  have hΩ_lt_top : volume Ω < ⊤ := by
    have hsub_cube : Ω ⊆ Set.pi Set.univ (fun _ : ι => Set.Icc (-(Y / 2)) (Y / 2)) :=
      fun _ hv => fun i _ => hv.1 i
    refine lt_of_le_of_lt (measure_mono hsub_cube) ?_
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
  have hΩ_vol : (Y / 2) ^ (Module.finrank ℚ K - 1) ≤ (volume Ω).toReal := by
    have hge := volume_sumBoundedPiCube_ge ι (r := Y / 2) (s := 0) (by linarith)
      ⟨by linarith, by linarith⟩
    rw [hcard_ι] at hge
    have hlhs : ((ENNReal.ofReal (Y / 2)) ^ (Module.finrank ℚ K - 1)).toReal =
        (Y / 2) ^ (Module.finrank ℚ K - 1) := by
      rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
    rw [← hlhs]
    exact ENNReal.toReal_mono hΩ_lt_top.ne hge
  let φ : (𝓞 K)ˣ → NumberField.Units.dirichletUnitTheorem.logSpace K :=
    fun u => NumberField.Units.logEmbedding K (Additive.ofMul u)
  let S : Finset (NumberField.Units.dirichletUnitTheorem.logSpace K) :=
    (positiveUnitBox K σ Y).image φ
  have hS_card : S.card ≤ (positiveUnitBox K σ Y).card := Finset.card_image_le
  have hsub : ∀ x ∈ Ω, ∀ y ∈ Ω,
      x - y ∈ (NumberField.Units.unitLattice K :
        Set (NumberField.Units.dirichletUnitTheorem.logSpace K)) →
      x - y ∈ (S : Set (NumberField.Units.dirichletUnitTheorem.logSpace K)) := by
    intro x hx y hy hxy
    rcases hxy with ⟨a, _, ha_eq⟩
    let u₀ : (𝓞 K)ˣ := Additive.toMul a
    have hφ_u₀ : φ u₀ = x - y := ha_eq
    have hu₀_box : ∀ w : InfinitePlace K, |Real.log (w (u₀ : K))| ≤ Y := by
      intro w
      by_cases hw : w = NumberField.Units.dirichletUnitTheorem.w₀
      · subst hw
        have hsum := NumberField.Units.dirichletUnitTheorem.sum_logEmbedding_component u₀
        rw [IsTotallyReal.mult_eq, Nat.cast_one, neg_one_mul] at hsum
        have hsum_xy : ∑ i : ι, φ u₀ i = (∑ i : ι, x i) - (∑ i : ι, y i) := by
          rw [hφ_u₀]
          simp [Finset.sum_sub_distrib]
        have hx_sum : ∑ i : ι, x i ∈ Set.Icc (-(Y / 2)) (Y / 2) := by
          simpa only [zero_add] using hx.2
        have hy_sum : ∑ i : ι, y i ∈ Set.Icc (-(Y / 2)) (Y / 2) := by
          simpa only [zero_add] using hy.2
        have hlog_eq : Real.log (NumberField.Units.dirichletUnitTheorem.w₀ (u₀ : K)) =
            -(∑ i : ι, x i - ∑ i : ι, y i) := by
          change ∑ i : ι, φ u₀ i = _ at hsum
          linarith
        rw [hlog_eq, abs_neg, abs_le]
        exact ⟨by linarith [hx_sum.1, hy_sum.2], by linarith [hx_sum.2, hy_sum.1]⟩
      · let iw : ι := ⟨w, hw⟩
        have hcomp : φ u₀ iw = Real.log (w (u₀ : K)) := by
          change (NumberField.Units.logEmbedding K (Additive.ofMul u₀)) iw = _
          rw [NumberField.Units.dirichletUnitTheorem.logEmbedding_component,
            IsTotallyReal.mult_eq, Nat.cast_one, one_mul]
        have hx_i : x iw ∈ Set.Icc (-(Y / 2)) (Y / 2) := hx.1 iw
        have hy_i : y iw ∈ Set.Icc (-(Y / 2)) (Y / 2) := hy.1 iw
        have hval : Real.log (w (u₀ : K)) = x iw - y iw := by
          rw [← hcomp, hφ_u₀]
          rfl
        rw [hval, abs_le]
        exact ⟨by linarith [hx_i.1, hy_i.2], by linarith [hx_i.2, hy_i.1]⟩
    have hne0 : σ (u₀ : K) ≠ 0 := by
      intro h0
      have hu_ne : (u₀ : K) ≠ 0 := fun h => Units.ne_zero u₀ (RingOfIntegers.ext h)
      exact hu_ne ((map_eq_zero_iff σ σ.injective).mp h0)
    rw [Finset.mem_coe, Finset.mem_image]
    rcases lt_trichotomy (σ (u₀ : K)) 0 with hlt | h0 | hgt
    · refine ⟨-u₀, (mem_positiveUnitBox_iff σ Y (-u₀)).mpr ⟨?_, ?_⟩, ?_⟩
      · intro w
        have hw_neg : w ((-u₀ : (𝓞 K)ˣ) : K) = w (u₀ : K) := by
          push_cast; exact totallyReal_place_neg w (u₀ : K)
        rw [hw_neg]; exact hu₀_box w
      · push_cast; rw [map_neg]; linarith
      · ext iw
        change (NumberField.Units.logEmbedding K (Additive.ofMul (-u₀))) iw = (x - y) iw
        rw [← hφ_u₀]
        dsimp [φ]
        have hneg : iw.val ((algebraMap (𝓞 K) K) (-↑u₀)) =
            iw.val ((algebraMap (𝓞 K) K) ↑u₀) := by
          rw [map_neg]
          exact totallyReal_place_neg iw.val _
        rw [hneg]
    · exact False.elim (hne0 h0)
    · exact ⟨u₀, (mem_positiveUnitBox_iff σ Y u₀).mpr ⟨hu₀_box, hgt⟩, hφ_u₀⟩
  have hblich := zLattice_measure_toReal_le_card_sub_mul_covolume
    (NumberField.Units.unitLattice K) Ω hΩ_meas S hsub
  have hreg_pos : 0 < NumberField.Units.regulator K :=
    NumberField.Units.regulator_pos K
  calc (Y / 2) ^ (Module.finrank ℚ K - 1)
      ≤ (volume Ω).toReal := hΩ_vol
    _ ≤ (S.card : ℝ) * ZLattice.covolume (NumberField.Units.unitLattice K) := hblich
    _ = (S.card : ℝ) * NumberField.Units.regulator K := rfl
    _ ≤ ((positiveUnitBox K σ Y).card : ℝ) * NumberField.Units.regulator K :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_card) hreg_pos.le

/-- **Lower Bound on `#B^×(K, Y)`**:
`2 * (Y / 2) ^ (Module.finrank ℚ K - 1) ≤ ((multiplicativeUnitBox K Y).card : ℝ) * NumberField.Units.regulator K`. -/
theorem card_multiplicativeUnitBox_mul_regulator_ge
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] {Y : ℝ} (hY : 0 ≤ Y) :
    2 * (Y / 2) ^ (Module.finrank ℚ K - 1) ≤
      ((multiplicativeUnitBox K Y).card : ℝ) * NumberField.Units.regulator K := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let σ := totallyRealEmbedding K w₀
  rw [card_multiplicativeUnitBox_eq_two_mul_positiveUnitBox K σ Y]
  push_cast
  calc 2 * (Y / 2) ^ (Module.finrank ℚ K - 1)
      ≤ 2 * (((positiveUnitBox K σ Y).card : ℝ) * NumberField.Units.regulator K) :=
        mul_le_mul_of_nonneg_left (card_positiveUnitBox_mul_regulator_ge K σ hY) (by norm_num)
    _ = 2 * ((positiveUnitBox K σ Y).card : ℝ) * NumberField.Units.regulator K := by ring

/-! ## Section 4: High-Dimensional Balog–Wooley Set `A = G · P` over Totally Real Fields -/

/-- The shifted integer box `P(K, M) = {10 M + α : α ∈ B^+(K, M)} ⊆ 𝓞 K` (`M : ℕ`). -/
noncomputable def shiftedIntegerBox
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (M : ℕ) : Finset (𝓞 K) :=
  (additiveIntegerBox K (M : ℝ)).image fun α => (10 * (M : 𝓞 K)) + α

theorem card_shiftedIntegerBox
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (M : ℕ) :
    (shiftedIntegerBox K M).card = (additiveIntegerBox K (M : ℝ)).card :=
  Finset.card_image_of_injective _ (add_right_injective _)

/-- Every `p ∈ shiftedIntegerBox K M` has `9 M ≤ σ_w(p) ≤ 11 M` at every real place `w`. -/
lemma shiftedIntegerBox_embedding_bounds
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    {M : ℕ} {p : 𝓞 K} (hp : p ∈ shiftedIntegerBox K M) (w : InfinitePlace K) :
    9 * (M : ℝ) ≤ totallyRealEmbedding K w (p : K) ∧
      totallyRealEmbedding K w (p : K) ≤ 11 * (M : ℝ) := by
  rcases Finset.mem_image.mp hp with ⟨α, hα, rfl⟩
  have hα_w : |totallyRealEmbedding K w (α : K)| ≤ (M : ℝ) := by
    rw [abs_totallyRealEmbedding_apply]
    exact (mem_additiveIntegerBox_iff (M : ℝ) α).mp hα w
  have hmap : totallyRealEmbedding K w (((10 * (M : 𝓞 K) + α : 𝓞 K) : K)) =
      10 * (M : ℝ) + totallyRealEmbedding K w (α : K) := by
    push_cast
    simp [map_ofNat]
  rw [hmap]
  rcases abs_le.mp hα_w with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

/-- **The High-Dimensional Balog–Wooley Subset `A(K, M, Y) = B^×(K, Y) · (10 M + B^+(K, M)) ⊆ K`**
(following Bloom–Sawin–Schildkraut–Zhelezov `arXiv:2605.28781` Lemma 4.1 with explicit rational
shift `ε = 1 / 10`). -/
noncomputable def balogWooleyFieldSet
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    (M : ℕ) (Y : ℝ) : Finset K :=
  ((multiplicativeUnitBox K Y) ×ˢ (shiftedIntegerBox K M)).image
    fun gp => ((gp.1 : 𝓞 K) : K) * (gp.2 : K)

theorem zero_not_mem_balogWooleyFieldSet
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    {M : ℕ} (hM : 1 ≤ M) (Y : ℝ) :
    (0 : K) ∉ balogWooleyFieldSet K M Y := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨⟨u, p⟩, hup, hmul0⟩
  rcases Finset.mem_product.mp hup with ⟨_, hp⟩
  rcases mul_eq_zero.mp hmul0 with hu0 | hp0
  · have hu_ne : ((u : 𝓞 K) : K) ≠ 0 := fun h => Units.ne_zero u (RingOfIntegers.ext h)
    exact hu_ne hu0
  · obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have hbd := (shiftedIntegerBox_embedding_bounds hp w₀).1
    rw [hp0, map_zero] at hbd
    have hM_pos : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith

theorem balogWooleyFieldSet_nonempty
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    (M : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    (balogWooleyFieldSet K M Y).Nonempty := by
  have h1_unit : (1 : (𝓞 K)ˣ) ∈ multiplicativeUnitBox K Y := by
    rw [mem_multiplicativeUnitBox_iff]
    intro w
    push_cast
    rw [map_one, Real.log_one, abs_zero]
    exact hY
  have h0_add : (0 : 𝓞 K) ∈ additiveIntegerBox K (M : ℝ) := by
    rw [mem_additiveIntegerBox_iff]
    intro w
    simp
  have hp_mem : (10 * (M : 𝓞 K)) ∈ shiftedIntegerBox K M := by
    refine Finset.mem_image.mpr ⟨0, h0_add, by simp⟩
  exact (Finset.Nonempty.product ⟨1, h1_unit⟩ ⟨10 * (M : 𝓞 K), hp_mem⟩).image _

/-- **Exact Direct-Product Cardinality `#(G · P) = #G * #P`**:
For every `1 ≤ M` and `Y : ℝ`, multiplication `(u, p) ↦ u * p` is injective on
`multiplicativeUnitBox K Y ×ˢ shiftedIntegerBox K M`. -/
theorem card_balogWooleyFieldSet_eq_mul
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    {M : ℕ} (hM : 1 ≤ M) (Y : ℝ) :
    (balogWooleyFieldSet K M Y).card =
      (multiplicativeUnitBox K Y).card * (additiveIntegerBox K (M : ℝ)).card := by
  have hinj : Set.InjOn (fun gp : (𝓞 K)ˣ × (𝓞 K) => ((gp.1 : 𝓞 K) : K) * (gp.2 : K))
      (((multiplicativeUnitBox K Y) ×ˢ (shiftedIntegerBox K M) : Finset _) : Set _) := by
    rintro ⟨u₁, p₁⟩ h₁ ⟨u₂, p₂⟩ h₂ heq
    dsimp at heq
    rcases Finset.mem_product.mp h₁ with ⟨_, hp₁⟩
    rcases Finset.mem_product.mp h₂ with ⟨_, hp₂⟩
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    let v : (𝓞 K)ˣ := u₁ * u₂⁻¹
    have hv_eq : ∀ w : InfinitePlace K,
        totallyRealEmbedding K w (((v : 𝓞 K) : K)) =
          totallyRealEmbedding K w (p₂ : K) / totallyRealEmbedding K w (p₁ : K) := by
      intro w
      let σ := totallyRealEmbedding K w
      have hp₁_pos : 0 < σ (p₁ : K) := by
        linarith [(shiftedIntegerBox_embedding_bounds hp₁ w).1]
      have hu₂_ne : σ ((u₂ : 𝓞 K) : K) ≠ 0 := by
        intro h0
        have : ((u₂ : 𝓞 K) : K) ≠ 0 := fun h => Units.ne_zero u₂ (RingOfIntegers.ext h)
        exact this ((map_eq_zero_iff σ σ.injective).mp h0)
      have hv_K : ((v : 𝓞 K) : K) = ((u₁ : 𝓞 K) : K) / ((u₂ : 𝓞 K) : K) := by
        dsimp [v]
        rw [div_eq_mul_inv]
        push_cast
        congr 1
        refine eq_inv_of_mul_eq_one_left ?_
        norm_cast
        exact Units.inv_mul u₂
      have hσ_eq : σ ((u₁ : 𝓞 K) : K) * σ (p₁ : K) = σ ((u₂ : 𝓞 K) : K) * σ (p₂ : K) := by
        simpa [map_mul] using congrArg σ heq
      rw [hv_K, map_div₀]
      rw [div_eq_div_iff hu₂_ne hp₁_pos.ne']
      linarith
    have hv_bd : ∀ w : InfinitePlace K,
        (2 / 3 : ℝ) ≤ w ((v : 𝓞 K) : K) ∧ w ((v : 𝓞 K) : K) ≤ 3 / 2 := by
      intro w
      have hp₁_bd := shiftedIntegerBox_embedding_bounds hp₁ w
      have hp₂_bd := shiftedIntegerBox_embedding_bounds hp₂ w
      have hp₁_pos : 0 < totallyRealEmbedding K w (p₁ : K) := by linarith
      have hp₂_pos : 0 < totallyRealEmbedding K w (p₂ : K) := by linarith
      have hq_pos : 0 < totallyRealEmbedding K w (p₂ : K) /
          totallyRealEmbedding K w (p₁ : K) := div_pos hp₂_pos hp₁_pos
      rw [← abs_totallyRealEmbedding_apply w ((v : 𝓞 K) : K), hv_eq w, abs_of_pos hq_pos]
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hp₁_pos]
        linarith
      · rw [div_le_iff₀ hp₁_pos]
        linarith
    have hu_eq : u₁ = u₂ := by
      rcases totallyReal_unit_eq_one_or_neg_one_of_two_thirds_three_halves v hv_bd with h1 | hm1
      · exact mul_inv_eq_one.mp h1
      · obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
        have hneg1 : totallyRealEmbedding K w₀ (((v : 𝓞 K) : K)) = -1 := by
          rw [hm1]; simp
        have hp₁_pos : 0 < totallyRealEmbedding K w₀ (p₁ : K) := by
          linarith [(shiftedIntegerBox_embedding_bounds hp₁ w₀).1]
        have hp₂_pos : 0 < totallyRealEmbedding K w₀ (p₂ : K) := by
          linarith [(shiftedIntegerBox_embedding_bounds hp₂ w₀).1]
        have hpos : 0 < totallyRealEmbedding K w₀ (((v : 𝓞 K) : K)) := by
          rw [hv_eq w₀]
          exact div_pos hp₂_pos hp₁_pos
        linarith
    subst hu_eq
    have hu₁_ne : ((u₁ : 𝓞 K) : K) ≠ 0 := fun h => Units.ne_zero u₁ (RingOfIntegers.ext h)
    have hp_eq : p₁ = p₂ := RingOfIntegers.ext (mul_left_cancel₀ hu₁_ne heq)
    subst hp_eq
    rfl
  rw [balogWooleyFieldSet, Finset.card_image_of_injOn hinj, Finset.card_product,
    card_shiftedIntegerBox]

/-- **Simultaneous Cardinality, Sumset, and Productset Bounds on `balogWooleyFieldSet K M Y`**
(pure-kernel formalization of Bloom–Sawin–Schildkraut–Zhelezov `arXiv:2605.28781` Lemma 4.1):
Over every totally real number field `K` (`d = finrank ℚ K`), for every `1 ≤ M` and `0 ≤ Y`:
1. `2 * (M : ℝ) ^ d * (Y / 2) ^ (d - 1) ≤ #A * (√|discr K| * regulator K)`
   and `#A ≤ 2 * ((6 * Y + 3) * (2 * M + 3)) ^ d`,
2. `#(A + A) ≤ (44 * M * exp Y + 3) ^ d`,
3. `#(A * A) ≤ 2 * (12 * Y + 3) ^ d * (#B^+(K, M)) ^ 2`. -/
theorem balogWooleyFieldSet_bounds
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    {M : ℕ} (hM : 1 ≤ M) {Y : ℝ} (hY : 0 ≤ Y) :
    let d := Module.finrank ℚ K
    let A := balogWooleyFieldSet K M Y
    2 * (M : ℝ) ^ d * (Y / 2) ^ (d - 1) ≤
        (A.card : ℝ) *
          (Real.sqrt |(NumberField.discr K : ℝ)| * NumberField.Units.regulator K) ∧
      (A.card : ℝ) ≤ 2 * ((6 * Y + 3) * (2 * (M : ℝ) + 3)) ^ d ∧
      ((A + A).card : ℝ) ≤ (44 * (M : ℝ) * Real.exp Y + 3) ^ d ∧
      ((A * A).card : ℝ) ≤
        2 * (12 * Y + 3) ^ d * ((additiveIntegerBox K (M : ℝ)).card : ℝ) ^ 2 := by
  intro d A
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hcardA : (A.card : ℝ) =
      ((multiplicativeUnitBox K Y).card : ℝ) * ((additiveIntegerBox K (M : ℝ)).card : ℝ) := by
    exact_mod_cast card_balogWooleyFieldSet_eq_mul K hM Y
  have hlo_P := card_additiveIntegerBox_mul_sqrt_discr_ge K hM_nn
  have hhi_P := card_additiveIntegerBox_le K hM_nn
  have hlo_G := card_multiplicativeUnitBox_mul_regulator_ge K hY
  have hhi_G := card_multiplicativeUnitBox_le K hY
  have hA_lo :
      2 * (M : ℝ) ^ d * (Y / 2) ^ (d - 1) ≤
        (A.card : ℝ) *
          (Real.sqrt |(NumberField.discr K : ℝ)| * NumberField.Units.regulator K) := by
    calc 2 * (M : ℝ) ^ d * (Y / 2) ^ (d - 1)
        = ((M : ℝ) ^ d) * (2 * (Y / 2) ^ (d - 1)) := by ring
      _ ≤ (((additiveIntegerBox K (M : ℝ)).card : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|) *
            (((multiplicativeUnitBox K Y).card : ℝ) * NumberField.Units.regulator K) :=
          mul_le_mul hlo_P hlo_G (by positivity) (by positivity)
      _ = (A.card : ℝ) *
            (Real.sqrt |(NumberField.discr K : ℝ)| * NumberField.Units.regulator K) := by
          rw [hcardA]; ring
  have hA_hi : (A.card : ℝ) ≤ 2 * ((6 * Y + 3) * (2 * (M : ℝ) + 3)) ^ d := by
    rw [hcardA]
    calc ((multiplicativeUnitBox K Y).card : ℝ) * ((additiveIntegerBox K (M : ℝ)).card : ℝ)
        ≤ (2 * (6 * Y + 3) ^ d) * (2 * (M : ℝ) + 3) ^ d :=
          mul_le_mul hhi_G hhi_P (Nat.cast_nonneg _) (by positivity)
      _ = 2 * ((6 * Y + 3) * (2 * (M : ℝ) + 3)) ^ d := by rw [mul_pow]; ring
  have hAA_sum : ((A + A).card : ℝ) ≤ (44 * (M : ℝ) * Real.exp Y + 3) ^ d := by
    let R : ℝ := 22 * (M : ℝ) * Real.exp Y
    have hR_nn : 0 ≤ R := by positivity
    have hsub_add : A + A ⊆ (additiveIntegerBox K R).image (fun α : 𝓞 K => (α : K)) := by
      intro z hz
      rcases Finset.mem_add.mp hz with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      rcases Finset.mem_image.mp ha₁ with ⟨⟨u₁, p₁⟩, h₁, rfl⟩
      rcases Finset.mem_image.mp ha₂ with ⟨⟨u₂, p₂⟩, h₂, rfl⟩
      rcases Finset.mem_product.mp h₁ with ⟨hu₁, hp₁⟩
      rcases Finset.mem_product.mp h₂ with ⟨hu₂, hp₂⟩
      let β : 𝓞 K := (u₁ : 𝓞 K) * p₁ + (u₂ : 𝓞 K) * p₂
      refine Finset.mem_image.mpr ⟨β, (mem_additiveIntegerBox_iff R β).mpr ?_, by simp [β]⟩
      intro w
      have hw_u₁ : w ((u₁ : 𝓞 K) : K) ≤ Real.exp Y :=
        (Real.log_le_iff_le_exp (Units.pos_at_place u₁ w)).mp
          (abs_le.mp ((mem_multiplicativeUnitBox_iff Y u₁).mp hu₁ w)).2
      have hw_u₂ : w ((u₂ : 𝓞 K) : K) ≤ Real.exp Y :=
        (Real.log_le_iff_le_exp (Units.pos_at_place u₂ w)).mp
          (abs_le.mp ((mem_multiplicativeUnitBox_iff Y u₂).mp hu₂ w)).2
      have hw_p₁ : w (p₁ : K) ≤ 11 * (M : ℝ) := by
        rw [← abs_totallyRealEmbedding_apply w (p₁ : K), abs_le]
        have hbd := shiftedIntegerBox_embedding_bounds hp₁ w
        exact ⟨by linarith, hbd.2⟩
      have hw_p₂ : w (p₂ : K) ≤ 11 * (M : ℝ) := by
        rw [← abs_totallyRealEmbedding_apply w (p₂ : K), abs_le]
        have hbd := shiftedIntegerBox_embedding_bounds hp₂ w
        exact ⟨by linarith, hbd.2⟩
      have hβ_K : (β : K) = ((u₁ : 𝓞 K) : K) * (p₁ : K) + ((u₂ : 𝓞 K) : K) * (p₂ : K) := by
        simp [β]
      rw [hβ_K]
      calc w (((u₁ : 𝓞 K) : K) * (p₁ : K) + ((u₂ : 𝓞 K) : K) * (p₂ : K))
          ≤ w (((u₁ : 𝓞 K) : K) * (p₁ : K)) + w (((u₂ : 𝓞 K) : K) * (p₂ : K)) :=
            totallyReal_place_add_le w _ _
        _ = w ((u₁ : 𝓞 K) : K) * w (p₁ : K) + w ((u₂ : 𝓞 K) : K) * w (p₂ : K) := by
            rw [map_mul, map_mul]
        _ ≤ Real.exp Y * (11 * (M : ℝ)) + Real.exp Y * (11 * (M : ℝ)) :=
            add_le_add (mul_le_mul hw_u₁ hw_p₁ (apply_nonneg w _) (Real.exp_pos Y).le)
              (mul_le_mul hw_u₂ hw_p₂ (apply_nonneg w _) (Real.exp_pos Y).le)
        _ = R := by dsimp [R]; ring
    have hcard_le : (A + A).card ≤ (additiveIntegerBox K R).card :=
      (Finset.card_le_card hsub_add).trans Finset.card_image_le
    calc ((A + A).card : ℝ)
        ≤ ((additiveIntegerBox K R).card : ℝ) := Nat.cast_le.mpr hcard_le
      _ ≤ (2 * R + 3) ^ d := card_additiveIntegerBox_le K hR_nn
      _ = (44 * (M : ℝ) * Real.exp Y + 3) ^ d := by dsimp [R]; ring_nf
  have hAA_mul : ((A * A).card : ℝ) ≤
      2 * (12 * Y + 3) ^ d * ((additiveIntegerBox K (M : ℝ)).card : ℝ) ^ 2 := by
    let G₂ : Finset (𝓞 K)ˣ := multiplicativeUnitBox K (2 * Y)
    let P : Finset (𝓞 K) := shiftedIntegerBox K M
    let PP : Finset (𝓞 K) := (P ×ˢ P).image fun q => q.1 * q.2
    have hsub_mul : A * A ⊆ (G₂ ×ˢ PP).image
        (fun gp => ((gp.1 : 𝓞 K) : K) * (gp.2 : K)) := by
      intro z hz
      rcases Finset.mem_mul.mp hz with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      rcases Finset.mem_image.mp ha₁ with ⟨⟨u₁, p₁⟩, h₁, rfl⟩
      rcases Finset.mem_image.mp ha₂ with ⟨⟨u₂, p₂⟩, h₂, rfl⟩
      rcases Finset.mem_product.mp h₁ with ⟨hu₁, hp₁⟩
      rcases Finset.mem_product.mp h₂ with ⟨hu₂, hp₂⟩
      refine Finset.mem_image.mpr ⟨⟨u₁ * u₂, p₁ * p₂⟩, Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · dsimp
        rw [mem_multiplicativeUnitBox_iff]
        intro w
        have h1w := (mem_multiplicativeUnitBox_iff Y u₁).mp hu₁ w
        have h2w := (mem_multiplicativeUnitBox_iff Y u₂).mp hu₂ w
        have hmul_u : (algebraMap (𝓞 K) K) ↑(u₁ * u₂) =
            (algebraMap (𝓞 K) K) ↑u₁ * (algebraMap (𝓞 K) K) ↑u₂ := by simp
        rw [hmul_u, map_mul,
          Real.log_mul (Units.pos_at_place u₁ w).ne' (Units.pos_at_place u₂ w).ne']
        exact (abs_add_le _ _).trans (by linarith)
      · dsimp
        exact Finset.mem_image.mpr ⟨⟨p₁, p₂⟩, Finset.mem_product.mpr ⟨hp₁, hp₂⟩, rfl⟩
      · push_cast; ring
    have hPP_le : PP.card ≤ (additiveIntegerBox K (M : ℝ)).card ^ 2 := by
      calc PP.card ≤ (P ×ˢ P).card := Finset.card_image_le
        _ = P.card * P.card := Finset.card_product P P
        _ = (additiveIntegerBox K (M : ℝ)).card ^ 2 := by
            rw [card_shiftedIntegerBox, sq]
    have hcard_le : (A * A).card ≤ G₂.card * (additiveIntegerBox K (M : ℝ)).card ^ 2 := by
      calc (A * A).card
          ≤ ((G₂ ×ˢ PP).image (fun gp => ((gp.1 : 𝓞 K) : K) * (gp.2 : K))).card :=
            Finset.card_le_card hsub_mul
        _ ≤ (G₂ ×ˢ PP).card := Finset.card_image_le
        _ = G₂.card * PP.card := Finset.card_product G₂ PP
        _ ≤ G₂.card * (additiveIntegerBox K (M : ℝ)).card ^ 2 := Nat.mul_le_mul_left _ hPP_le
    have hG₂_le := card_multiplicativeUnitBox_le K (Y := 2 * Y) (by linarith)
    calc ((A * A).card : ℝ)
        ≤ (G₂.card : ℝ) * ((additiveIntegerBox K (M : ℝ)).card : ℝ) ^ 2 := by
          exact_mod_cast hcard_le
      _ ≤ (2 * (6 * (2 * Y) + 3) ^ d) * ((additiveIntegerBox K (M : ℝ)).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hG₂_le (by positivity)
      _ = 2 * (12 * Y + 3) ^ d * ((additiveIntegerBox K (M : ℝ)).card : ℝ) ^ 2 := by ring
  exact ⟨hA_lo, hA_hi, hAA_sum, hAA_mul⟩

/-! ## Section 5: `h`-Fold Sums & Products on `B^×(K, Y)` and Linear Equations in `ℝˣ` -/

/-- `h`-fold sumset `hA = {∑_{i : Fin h} x_i : x ∈ A^h}`, matching Levent Alpöge's `sums` in
`ErdosSzemeredi.lean`. -/
def manySums {R : Type*} [AddCommMonoid R] [DecidableEq R] (h : ℕ) (A : Finset R) : Finset R :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i : Fin h, x i

/-- `h`-fold productset `A^{(h)} = {∏_{i : Fin h} x_i : x ∈ A^h}`, matching Levent Alpöge's
`prods` in `ErdosSzemeredi.lean`. -/
def manyProds {R : Type*} [CommMonoid R] [DecidableEq R] (h : ℕ) (A : Finset R) : Finset R :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i : Fin h, x i

/-- The unit box `B^×(K, Y)` embedded directly as a finite subset of `K`. -/
noncomputable def unitFieldBox
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K] (Y : ℝ) : Finset K :=
  (multiplicativeUnitBox K Y).image fun u : (𝓞 K)ˣ => ((u : 𝓞 K) : K)

theorem card_unitFieldBox
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K] (Y : ℝ) :
    (unitFieldBox K Y).card = (multiplicativeUnitBox K Y).card :=
  Finset.card_image_of_injective _ fun _ _ h => Units.ext (RingOfIntegers.ext h)

theorem unitFieldBox_nonempty
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K] {Y : ℝ} (hY : 0 ≤ Y) :
    (unitFieldBox K Y).Nonempty := by
  refine Finset.Nonempty.image ⟨1, ?_⟩ _
  rw [mem_multiplicativeUnitBox_iff]
  intro w
  push_cast
  rw [map_one, Real.log_one, abs_zero]
  exact hY

/-- `h`-fold productset bound on `unitFieldBox K Y` (`arXiv:2605.28781` Lemma 4.2):
`prods h (unitFieldBox K Y) ⊆ unitFieldBox K (h * Y)`, so
`((manyProds h (unitFieldBox K Y)).card : ℝ) ≤ 2 * (6 * h * Y + 3) ^ finrank ℚ K`. -/
theorem manyProds_unitFieldBox_card_le
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    (h : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    ((manyProds h (unitFieldBox K Y)).card : ℝ) ≤
      2 * (6 * (h : ℝ) * Y + 3) ^ Module.finrank ℚ K := by
  have hsub : manyProds h (unitFieldBox K Y) ⊆ unitFieldBox K ((h : ℝ) * Y) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    rw [Fintype.mem_piFinset] at hx
    choose u hu_mem hu_eq using fun i : Fin h => Finset.mem_image.mp (hx i)
    let u_prod : (𝓞 K)ˣ := ∏ i : Fin h, u i
    refine Finset.mem_image.mpr ⟨u_prod, (mem_multiplicativeUnitBox_iff _ u_prod).mpr ?_, ?_⟩
    · intro w
      have hval : w ((u_prod : 𝓞 K) : K) = ∏ i : Fin h, w ((u i : 𝓞 K) : K) := by
        dsimp [u_prod]
        push_cast
        exact map_prod w _ _
      have hlog : Real.log (w ((u_prod : 𝓞 K) : K)) =
          ∑ i : Fin h, Real.log (w ((u i : 𝓞 K) : K)) := by
        rw [hval, Real.log_prod]
        intro i _
        exact (Units.pos_at_place (u i) w).ne'
      rw [hlog]
      calc |∑ i : Fin h, Real.log (w ((u i : 𝓞 K) : K))|
          ≤ ∑ i : Fin h, |Real.log (w ((u i : 𝓞 K) : K))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin h, Y :=
            Finset.sum_le_sum fun i _ =>
              (mem_multiplicativeUnitBox_iff Y (u i)).mp (hu_mem i) w
        _ = (h : ℝ) * Y := by simp
    · dsimp [u_prod]
      push_cast
      exact Finset.prod_congr rfl fun i _ => hu_eq i
  have hle : (manyProds h (unitFieldBox K Y)).card ≤
      (multiplicativeUnitBox K ((h : ℝ) * Y)).card :=
    (Finset.card_le_card hsub).trans (le_of_eq (card_unitFieldBox K _))
  calc ((manyProds h (unitFieldBox K Y)).card : ℝ)
      ≤ ((multiplicativeUnitBox K ((h : ℝ) * Y)).card : ℝ) := Nat.cast_le.mpr hle
    _ ≤ 2 * (6 * ((h : ℝ) * Y) + 3) ^ Module.finrank ℚ K :=
        card_multiplicativeUnitBox_le K (mul_nonneg (Nat.cast_nonneg h) hY)
    _ = 2 * (6 * (h : ℝ) * Y + 3) ^ Module.finrank ℚ K := by ring_nf

/-- `h`-fold sumset bound on `unitFieldBox K Y` (`arXiv:2605.28781` Lemma 4.2):
`sums h (unitFieldBox K Y) ⊆ additiveIntegerBox K (h * exp Y)`, so
`((manySums h (unitFieldBox K Y)).card : ℝ) ≤ (2 * h * exp Y + 3) ^ finrank ℚ K`. -/
theorem manySums_unitFieldBox_card_le
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    (h : ℕ) {Y : ℝ} (_hY : 0 ≤ Y) :
    ((manySums h (unitFieldBox K Y)).card : ℝ) ≤
      (2 * (h : ℝ) * Real.exp Y + 3) ^ Module.finrank ℚ K := by
  let R : ℝ := (h : ℝ) * Real.exp Y
  have hR_nn : 0 ≤ R := mul_nonneg (Nat.cast_nonneg h) (Real.exp_pos Y).le
  have hsub : manySums h (unitFieldBox K Y) ⊆
      (additiveIntegerBox K R).image (fun α : 𝓞 K => (α : K)) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    rw [Fintype.mem_piFinset] at hx
    choose u hu_mem hu_eq using fun i : Fin h => Finset.mem_image.mp (hx i)
    let α_sum : 𝓞 K := ∑ i : Fin h, (u i : 𝓞 K)
    refine Finset.mem_image.mpr ⟨α_sum, (mem_additiveIntegerBox_iff R α_sum).mpr ?_, ?_⟩
    · intro w
      have hα_K : (α_sum : K) = ∑ i : Fin h, ((u i : 𝓞 K) : K) := by
        dsimp [α_sum]; push_cast; rfl
      rw [hα_K]
      have hsum_le : ∀ s : Finset (Fin h),
          w (∑ i ∈ s, ((u i : 𝓞 K) : K)) ≤ ∑ i ∈ s, w ((u i : 𝓞 K) : K) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (totallyReal_place_add_le w _ _).trans (add_le_add le_rfl ih)
      calc w (∑ i : Fin h, ((u i : 𝓞 K) : K))
          ≤ ∑ i : Fin h, w ((u i : 𝓞 K) : K) := hsum_le Finset.univ
        _ ≤ ∑ _i : Fin h, Real.exp Y := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact (Real.log_le_iff_le_exp (Units.pos_at_place (u i) w)).mp
              (abs_le.mp ((mem_multiplicativeUnitBox_iff Y (u i)).mp (hu_mem i) w)).2
        _ = R := by simp [R]
    · dsimp [α_sum]
      push_cast
      exact Finset.sum_congr rfl fun i _ => hu_eq i
  have hle : (manySums h (unitFieldBox K Y)).card ≤ (additiveIntegerBox K R).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  calc ((manySums h (unitFieldBox K Y)).card : ℝ)
      ≤ ((additiveIntegerBox K R).card : ℝ) := Nat.cast_le.mpr hle
    _ ≤ (2 * R + 3) ^ Module.finrank ℚ K := card_additiveIntegerBox_le K hR_nn
    _ = (2 * (h : ℝ) * Real.exp Y + 3) ^ Module.finrank ℚ K := by dsimp [R]; ring_nf

/-- Positive real image `σ(B^×_+(K, σ, Y)) ⊆ ℝ_{>0}` of the unit box under `σ : K →+* ℝ`. -/
noncomputable def positiveRealUnitImage
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (σ : K →+* ℝ) (Y : ℝ) : Finset ℝ :=
  (positiveUnitBox K σ Y).image fun u : (𝓞 K)ˣ => σ (u : K)

end TruthMines.ErdosSzemerediSolymosiAndNumberFieldBarriers
