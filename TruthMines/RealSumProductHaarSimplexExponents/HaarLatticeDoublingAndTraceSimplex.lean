import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Haar-Expectation Lattice Doubling, Orthant-Simplex Volume, and Unimodular Rescaled Packing

This module develops the pure-kernel geometry-of-numbers machinery underlying our Haar-simplex
improvement of the real sum-product exponent of T. F. Bloom, W. Sawin, C. Schildkraut, and
D. Zhelezov (*The sum-product conjecture is false for real numbers*, `arXiv:2605.28781`, May 2026).
-/

set_option autoImplicit false

namespace TruthMines.RealSumProductHaarSimplexExponents

open scoped Classical Finset Pointwise BigOperators ENNReal
open MeasureTheory

/-! ## Section 1: Multi-Point Blichfeldt Theorem and Unimodular Rescaled Packing -/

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
    exact (one_le_div hδ).mpr hi
  have hnat := card_one_separated_nat_box_le S Ψ M hΨ_box hΨ_sep
  have hbase_nonneg : 0 ≤ (2 * (M : ℝ) + 1) := by positivity
  calc (S.card : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) ^ Fintype.card ι := by
        exact_mod_cast hnat
    _ = (2 * (M : ℝ) + 1) ^ Fintype.card ι := by push_cast; rfl
    _ ≤ (2 * (X / δ) + 3) ^ Fintype.card ι :=
        pow_le_pow_left₀ hbase_nonneg (by linarith) _

private lemma prod_lt_one_of_forall_lt_one
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hnonneg : ∀ i ∈ s, 0 ≤ f i) (hlt : ∀ i ∈ s, f i < 1) :
    ∏ i ∈ s, f i < 1 := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp [hlt a (Finset.mem_singleton_self a)]
  | cons a t hat hne ih =>
    rw [Finset.prod_cons]
    have ha0 : 0 ≤ f a := hnonneg a (Finset.mem_cons_self a t)
    have ha1 : f a < 1 := hlt a (Finset.mem_cons_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => hnonneg i (Finset.mem_cons_of_mem hi)
    have ht1 : ∏ i ∈ t, f i < 1 :=
      ih (fun i hi => hnonneg i (Finset.mem_cons_of_mem hi))
        (fun i hi => hlt i (Finset.mem_cons_of_mem hi))
    nlinarith

/-- **Unimodular Trace-Zero Anisotropic Box Packing Theorem**:
If distinct elements of `S` satisfy `1 ≤ ∏ i, |Φ a i - Φ b i|` and lie in an anisotropic box
`|Φ a i| ≤ R * exp (u i)` with `∑ i, u i = 0`, then rescaling by `exp (-u i)` preserves
`1`-separation and bounds `(S.card : ℝ) ≤ (2 * R + 3) ^ Fintype.card ι` independently of `u`. -/
theorem card_unimodularRescaled_one_separated_le
    {α ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (S : Finset α) (Φ : α → ι → ℝ) (u : ι → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hsum : ∑ i : ι, u i = 0)
    (hbox : ∀ a ∈ S, ∀ i : ι, |Φ a i| ≤ R * Real.exp (u i))
    (hprod : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ∏ i : ι, |Φ a i - Φ b i|) :
    (S.card : ℝ) ≤ (2 * R + 3) ^ Fintype.card ι := by
  let Ψ : α → ι → ℝ := fun a i => Real.exp (-u i) * Φ a i
  have hΨ_box : ∀ a ∈ S, ∀ i : ι, |Ψ a i| ≤ R := by
    intro a ha i
    dsimp [Ψ]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-u i) * |Φ a i|
        ≤ Real.exp (-u i) * (R * Real.exp (u i)) :=
          mul_le_mul_of_nonneg_left (hbox a ha i) (Real.exp_pos _).le
      _ = R * (Real.exp (-u i) * Real.exp (u i)) := by ring
      _ = R * Real.exp (-u i + u i) := by rw [← Real.exp_add]
      _ = R := by simp
  have hΨ_sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ i : ι, 1 ≤ |Ψ a i - Ψ b i| := by
    intro a ha b hb hab
    by_contra hno
    push Not at hno
    have hprod_Ψ : 1 ≤ ∏ i : ι, |Ψ a i - Ψ b i| := by
      have heq : (∏ i : ι, |Ψ a i - Ψ b i|) =
          (∏ i : ι, Real.exp (-u i)) * (∏ i : ι, |Φ a i - Φ b i|) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [Ψ]
        rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [heq, ← Real.exp_sum, Finset.sum_neg_distrib, hsum, neg_zero, Real.exp_zero, one_mul]
      exact hprod a ha b hb hab
    have hlt_Ψ : ∏ i : ι, |Ψ a i - Ψ b i| < 1 :=
      prod_lt_one_of_forall_lt_one Finset.univ Finset.univ_nonempty
        (fun i => |Ψ a i - Ψ b i|) (fun i _ => abs_nonneg _) (fun i _ => hno i)
    linarith
  simpa [div_one] using card_separated_real_box_le S Ψ hR zero_lt_one hΨ_box hΨ_sep

/-! ## Section 2: Haar-Expectation Lattice Doubling and Fundamental-Domain Supremum Shifts -/

/-- Every bounded subset of a finite-dimensional real normed space intersects a discrete
`ℤ`-submodule in a finite set. -/
lemma zLattice_setFinite_inter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    {s : Set E} (hs : Bornology.IsBounded s) :
    Set.Finite (s ∩ (L : Set E)) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hclosed : IsClosed (L : Set E) := by
    rw [← L.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discreteTopology
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hs hclosed

private lemma isBounded_vadd_of_isBounded
    {E : Type*} [NormedAddCommGroup E] (w : E) {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    Bornology.IsBounded (w +ᵥ Ω) := by
  rw [Metric.isBounded_iff_subset_closedBall (c := (0 : E))] at hΩ ⊢
  rcases hΩ with ⟨R, hR⟩
  refine ⟨‖w‖ + |R|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hxR : ‖x‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  calc ‖w + x‖ ≤ ‖w‖ + ‖x‖ := norm_add_le w x
    _ ≤ ‖w‖ + |R| := add_le_add_right (hxR.trans (le_abs_self R)) ‖w‖

private lemma isBounded_two_smul_of_isBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    Bornology.IsBounded ((2 : ℝ) • Ω) := by
  rw [Metric.isBounded_iff_subset_closedBall (c := (0 : E))] at hΩ ⊢
  rcases hΩ with ⟨R, hR⟩
  refine ⟨2 * |R|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_ofNat]
  have hxR : ‖x‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  linarith [le_abs_self R]

/-- Finite set of lattice elements of `L` falling inside a bounded translate `w +ᵥ U`. -/
noncomputable def zLatticeShiftFinset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    (U : Set E) (hbdd : Bornology.IsBounded U) (w : E) : Finset L :=
  ((zLattice_setFinite_inter L (isBounded_vadd_of_isBounded w hbdd)).preimage
    Subtype.val_injective.injOn).toFinset

lemma mem_zLatticeShiftFinset_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    (U : Set E) (hbdd : Bornology.IsBounded U) (w : E) (g : L) :
    g ∈ zLatticeShiftFinset L U hbdd w ↔ (g : E) ∈ w +ᵥ U := by
  unfold zLatticeShiftFinset
  rw [Set.Finite.mem_toFinset]
  exact ⟨fun h => h.1, fun h => ⟨h, g.2⟩⟩

private lemma indicator_zLatticeShiftFinset_eq_tsum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    (F U : Set E) (hbdd : Bornology.IsBounded U) (v : E) :
    Set.indicator F (fun u => ((zLatticeShiftFinset L U hbdd (-u)).card : ℝ≥0∞)) v =
      ∑' g : L, Set.indicator ((((-g : L) : E) +ᵥ U) ∩ F) (1 : E → ℝ≥0∞) v := by
  by_cases hv : v ∈ F
  · rw [Set.indicator_of_mem hv]
    have hsupp : ∀ g : L, g ∉ zLatticeShiftFinset L U hbdd (-v) →
        Set.indicator ((((-g : L) : E) +ᵥ U) ∩ F) (1 : E → ℝ≥0∞) v = 0 := by
      intro g hg
      refine Set.indicator_of_notMem
        (fun hm => hg ((mem_zLatticeShiftFinset_iff L U hbdd (-v) g).mpr ?_)) _
      rcases hm.1 with ⟨x, hx, hvx⟩
      refine ⟨x, hx, ?_⟩
      dsimp [VAdd.vadd] at hvx ⊢
      rw [← hvx]
      abel
    rw [tsum_eq_sum hsupp]
    have hterm : ∀ g ∈ zLatticeShiftFinset L U hbdd (-v),
        Set.indicator ((((-g : L) : E) +ᵥ U) ∩ F) (1 : E → ℝ≥0∞) v = 1 := by
      intro g hg
      rcases (mem_zLatticeShiftFinset_iff L U hbdd (-v) g).mp hg with ⟨x, hx, hvx⟩
      have hmem_v : v ∈ (((-g : L) : E) +ᵥ U) ∩ F := by
        refine ⟨⟨x, hx, ?_⟩, hv⟩
        dsimp [VAdd.vadd] at hvx ⊢
        rw [← hvx]
        simp
      rw [Set.indicator_of_mem hmem_v, Pi.one_apply]
    rw [Finset.sum_congr rfl hterm]
    simp
  · rw [Set.indicator_of_notMem hv]
    have hzero : ∀ g : L,
        Set.indicator ((((-g : L) : E) +ᵥ U) ∩ F) (1 : E → ℝ≥0∞) v = 0 :=
      fun g => Set.indicator_of_notMem (fun hm => hv hm.2) _
    simp_rw [hzero]
    simp

private lemma aemeasurable_zLatticeShiftFinset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {F : Set E} (hF_meas : MeasurableSet F)
    (U : Set E) (hU : MeasurableSet U) (hbdd : Bornology.IsBounded U) :
    AEMeasurable
      (Set.indicator F (fun u => ((zLatticeShiftFinset L U hbdd (-u)).card : ℝ≥0∞)))
      volume := by
  classical
  have : Countable L :=
    (Module.Free.chooseBasis ℤ L).equivFun.toEquiv.countable_iff.mpr inferInstance
  have hfun :
      Set.indicator F (fun u => ((zLatticeShiftFinset L U hbdd (-u)).card : ℝ≥0∞)) =
        fun v => ∑' g : L, Set.indicator ((((-g : L) : E) +ᵥ U) ∩ F) (1 : E → ℝ≥0∞) v :=
    funext (indicator_zLatticeShiftFinset_eq_tsum L F U hbdd)
  rw [hfun]
  exact (Measurable.tsum fun g =>
    measurable_one.indicator ((hU.const_vadd ((-g : L) : E)).inter hF_meas)).aemeasurable

private lemma lintegral_zLatticeShiftFinset_eq_volume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {F : Set E} (hF_dom : IsAddFundamentalDomain L F volume) (hF_meas : MeasurableSet F)
    (U : Set E) (hU : MeasurableSet U) (hbdd : Bornology.IsBounded U) :
    (∫⁻ v, Set.indicator F
        (fun u => ((zLatticeShiftFinset L U hbdd (-u)).card : ℝ≥0∞)) v ∂volume) =
      volume U := by
  have : VAddInvariantMeasure L E volume :=
    ⟨fun c s _ => measure_preimage_add volume (c : E) s⟩
  simp_rw [indicator_zLatticeShiftFinset_eq_tsum L F U hbdd]
  rw [lintegral_tsum (fun g => by
    have hgm : MeasurableSet ((((-g : L) : E) +ᵥ U) ∩ F) :=
      (hU.const_vadd ((-g : L) : E)).inter hF_meas
    exact (measurable_one.indicator hgm).aemeasurable)]
  have hterm : ∀ g : L,
      (∫⁻ v, Set.indicator ((((-g : L) : E) +ᵥ U) ∩ F) (1 : E → ℝ≥0∞) v ∂volume) =
        volume (((-g : L) +ᵥ U) ∩ F) := by
    intro g
    have hgm : MeasurableSet ((((-g : L) : E) +ᵥ U) ∩ F) :=
      (hU.const_vadd ((-g : L) : E)).inter hF_meas
    have hvadd : ((-g : L) +ᵥ U : Set E) = ((-g : L) : E) +ᵥ U := rfl
    rw [hvadd, lintegral_indicator hgm]
    simp
  simp_rw [hterm]
  exact ((Equiv.neg L).tsum_eq (fun g : L => volume ((g +ᵥ U) ∩ F))).trans
    (hF_dom.measure_eq_tsum U).symm

/-- **Direct Fundamental-Domain Supremum Shift Theorem**:
For any `ℤ`-lattice `L` in a finite-dimensional real normed space `E` and any bounded measurable
set `Ω ⊆ E` of positive volume, there exists a shift `w₀ : E` and `S : Finset L` capturing
`(w₀ +ᵥ Ω) ∩ L` such that `(volume Ω).toReal ≤ (S.card : ℝ) * ZLattice.covolume L` without
halving `Ω` or requiring symmetry. -/
theorem zLattice_exists_shift_card_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (Ω : Set E) (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (hpos : 0 < (volume Ω).toReal) :
    ∃ (w₀ : E) (S : Finset L),
      (∀ g : L, g ∈ S ↔ (g : E) ∈ w₀ +ᵥ Ω) ∧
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
  have hΩ_lt_top : volume Ω < ⊤ := hbdd.measure_lt_top
  have hΩ_ne_zero : volume Ω ≠ 0 := by
    intro h0
    simp [h0] at hpos
  have hF_ne_zero : volume F ≠ 0 := by
    intro h0
    apply hΩ_ne_zero
    rw [hF_dom.measure_eq_tsum Ω]
    have hall : ∀ g : L, volume ((g +ᵥ Ω) ∩ F) = 0 := fun g =>
      nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_right).trans (le_of_eq h0))
    simp [hall]
  have hint := lintegral_zLatticeShiftFinset_eq_volume L hF_dom hF_meas Ω hΩ hbdd
  by_contra hno
  push Not at hno
  have hlt_pt : ∀ v ∈ F,
      ((zLatticeShiftFinset L Ω hbdd (-v)).card : ℝ) * ZLattice.covolume L <
        (volume Ω).toReal := fun v _ =>
    hno (-v) (zLatticeShiftFinset L Ω hbdd (-v)) (mem_zLatticeShiftFinset_iff L Ω hbdd (-v))
  let f : E → ℝ≥0∞ :=
    Set.indicator F (fun v => ((zLatticeShiftFinset L Ω hbdd (-v)).card : ℝ≥0∞) * volume F)
  let g : E → ℝ≥0∞ := Set.indicator F (fun _ => volume Ω)
  have hf_int : ∫⁻ v, f v ∂volume = volume Ω * volume F := by
    have hpull : ∀ v : E,
        f v = Set.indicator F
          (fun u => ((zLatticeShiftFinset L Ω hbdd (-u)).card : ℝ≥0∞)) v * volume F := by
      intro v
      by_cases hv : v ∈ F <;> simp [f, hv]
    simp_rw [hpull]
    rw [lintegral_mul_const'' _ (aemeasurable_zLatticeShiftFinset L hF_meas Ω hΩ hbdd), hint]
  have hg_int : ∫⁻ v, g v ∂volume = volume Ω * volume F := by
    dsimp [g]
    rw [lintegral_indicator hF_meas, setLIntegral_const]
  have hle_pt : ∀ v : E, f v ≤ g v := by
    intro v
    by_cases hv : v ∈ F
    · simp only [f, g, Set.indicator_of_mem hv]
      have hstrict := hlt_pt v hv
      rw [hcov] at hstrict
      have hfin_lhs : ((zLatticeShiftFinset L Ω hbdd (-v)).card : ℝ≥0∞) * volume F ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hF_lt_top.ne
      rw [← ENNReal.ofReal_toReal hfin_lhs, ← ENNReal.ofReal_toReal hΩ_lt_top.ne]
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
      exact ENNReal.ofReal_le_ofReal hstrict.le
    · simp [f, g, Set.indicator_of_notMem hv]
  have hf_ne_top : ∫⁻ v, f v ∂volume ≠ ⊤ := by
    rw [hf_int]
    exact ENNReal.mul_ne_top hΩ_lt_top.ne hF_lt_top.ne
  have hae := ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall hle_pt) hf_ne_top
    ((measurable_const.indicator hF_meas).aemeasurable) (by rw [hf_int, hg_int])
  have hF_sub : F ⊆ {v : E | f v ≠ g v} := by
    intro v hv heq
    simp only [f, g, Set.indicator_of_mem hv] at heq
    have hstrict := hlt_pt v hv
    rw [hcov] at hstrict
    have hto := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
    linarith
  have hF_zero : volume F = 0 :=
    measure_mono_null hF_sub (ae_iff.mp hae)
  exact hF_ne_zero hF_zero

private def intModTwoEquiv : (Fin (1 + 1) × ℤ) ≃ ℤ where
  toFun p := (p.1.val : ℤ) + (1 + 1) * p.2
  invFun z :=
    (⟨(z % (1 + 1)).toNat, by
        have h0 : 0 ≤ z % (1 + 1) := Int.emod_nonneg z (by omega)
        have h1 : z % (1 + 1) < 1 + 1 := Int.emod_lt_of_pos z (by omega)
        omega⟩,
      z / (1 + 1))
  left_inv := by
    rintro ⟨⟨r, hr⟩, q⟩
    ext <;> (dsimp; omega)
  right_inv := by
    intro z
    dsimp
    have h0 : 0 ≤ z % (1 + 1) := Int.emod_nonneg z (by omega)
    omega

/-- **Haar-Expectation Lattice Doubling Theorem**:
For any `ℤ`-lattice `L` in a finite-dimensional real normed space `E` and any bounded measurable
set `Ω ⊆ E` of positive volume, there exists a shift `w₀ : E` and finite sets `S₁, S₂ : Finset L`
capturing `(w₀ +ᵥ Ω) ∩ L` and `(((2 : ℝ) • w₀) +ᵥ ((2 : ℝ) • Ω)) ∩ L` such that simultaneously:
1. `(volume Ω).toReal ≤ 2 * (S₁.card : ℝ) * ZLattice.covolume L`, and
2. `S₂.card ≤ 2 ^ (Module.finrank ℝ E + 1) * S₁.card`. -/
theorem zLattice_exists_shift_card_ge_and_double_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (Ω : Set E) (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (hpos : 0 < (volume Ω).toReal) :
    ∃ (w₀ : E) (S₁ S₂ : Finset L),
      (∀ g : L, g ∈ S₁ ↔ (g : E) ∈ w₀ +ᵥ Ω) ∧
      (∀ g : L, g ∈ S₂ ↔ (g : E) ∈ ((2 : ℝ) • w₀) +ᵥ ((2 : ℝ) • Ω)) ∧
      (volume Ω).toReal ≤ 2 * (S₁.card : ℝ) * ZLattice.covolume L ∧
      S₂.card ≤ 2 ^ (Module.finrank ℝ E + 1) * S₁.card := by
  classical
  have : VAddInvariantMeasure L E volume :=
    ⟨fun c s _ => measure_preimage_add volume (c : E) s⟩
  let ι := Module.Free.ChooseBasisIndex ℤ L
  let b : Module.Basis ι ℤ L := Module.Free.chooseBasis ℤ L
  have hcard_ι : Fintype.card ι = Module.finrank ℝ E :=
    (Module.finrank_eq_card_basis (b.ofZLatticeBasis ℝ L)).symm
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)
  have hF_dom : IsAddFundamentalDomain L F volume :=
    ZLattice.isAddFundamentalDomain b volume
  have hF_meas : MeasurableSet F :=
    ZSpan.fundamentalDomain_measurableSet (b.ofZLatticeBasis ℝ L)
  have hcov : ZLattice.covolume L = (volume F).toReal := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hF_dom, measureReal_def]
  have hF_lt_top : volume F < ⊤ :=
    (ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ L)).measure_lt_top
  have hΩ_lt_top : volume Ω < ⊤ := hbdd.measure_lt_top
  have hΩ_ne_zero : volume Ω ≠ 0 := by
    intro h0; simp [h0] at hpos
  have hF_ne_zero : volume F ≠ 0 := by
    intro h0
    apply hΩ_ne_zero
    rw [hF_dom.measure_eq_tsum Ω]
    have hall : ∀ g : L, volume ((g +ᵥ Ω) ∩ F) = 0 := fun g =>
      nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_right).trans (le_of_eq h0))
    simp [hall]
  have hcov_pos : 0 < ZLattice.covolume L := by
    rw [hcov]
    exact ENNReal.toReal_pos hF_ne_zero hF_lt_top.ne
  have hbdd2 : Bornology.IsBounded ((2 : ℝ) • Ω) := isBounded_two_smul_of_isBounded hbdd
  let r_vec : (ι → Fin (1 + 1)) → L := fun ε => b.equivFun.symm (fun i => ((ε i).val : ℤ))
  have hr_vec_apply : ∀ (ε : ι → Fin (1 + 1)) (i : ι),
      b.equivFun (r_vec ε) i = ((ε i).val : ℤ) :=
    fun ε i => congrFun (b.equivFun.apply_symm_apply _) i
  let U_eps : (ι → Fin (1 + 1)) → Set E :=
    fun ε => (-((1 / 2 : ℝ) • (r_vec ε : E))) +ᵥ Ω
  have hU_bdd : ∀ ε, Bornology.IsBounded (U_eps ε) :=
    fun ε => isBounded_vadd_of_isBounded _ hbdd
  have hU_meas : ∀ ε, MeasurableSet (U_eps ε) :=
    fun ε => hΩ.const_vadd _
  have hU_vol : ∀ ε, volume (U_eps ε) = volume Ω := by
    intro ε
    have hpre : U_eps ε = (fun x : E => ((1 / 2 : ℝ) • (r_vec ε : E)) + x) ⁻¹' Ω := by
      ext y
      simp only [U_eps, Set.mem_vadd_set, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [VAdd.vadd] using hx
      · intro hy
        refine ⟨((1 / 2 : ℝ) • (r_vec ε : E)) + y, hy, ?_⟩
        dsimp [VAdd.vadd]
        abel
    rw [hpre]
    exact measure_preimage_add volume _ Ω
  let splitEquiv : ((ι → Fin (1 + 1)) × L) ≃ L :=
    { toFun := fun p => r_vec p.1 + (p.2 + p.2)
      invFun := fun g =>
        (fun i => (intModTwoEquiv.symm (b.equivFun g i)).1,
         b.equivFun.symm (fun i => (intModTwoEquiv.symm (b.equivFun g i)).2))
      left_inv := by
        rintro ⟨ε, q⟩
        have hcoord : ∀ i : ι,
            b.equivFun (r_vec ε + (q + q)) i =
              intModTwoEquiv (ε i, b.equivFun q i) := by
          intro i
          rw [map_add, map_add, Pi.add_apply, Pi.add_apply, hr_vec_apply]
          dsimp [intModTwoEquiv]
          omega
        refine Prod.ext ?_ ?_
        · funext i
          change (intModTwoEquiv.symm (b.equivFun (r_vec ε + (q + q)) i)).1 = ε i
          rw [hcoord i, Equiv.symm_apply_apply]
        · apply b.equivFun.injective
          funext i
          change b.equivFun (b.equivFun.symm
            (fun j => (intModTwoEquiv.symm (b.equivFun (r_vec ε + (q + q)) j)).2)) i =
              b.equivFun q i
          rw [b.equivFun.apply_symm_apply]
          rw [hcoord i, Equiv.symm_apply_apply]
      right_inv := by
        intro g
        apply b.equivFun.injective
        funext i
        let εg : ι → Fin (1 + 1) := fun j => (intModTwoEquiv.symm (b.equivFun g j)).1
        let qg : L := b.equivFun.symm (fun j => (intModTwoEquiv.symm (b.equivFun g j)).2)
        change b.equivFun (r_vec εg + (qg + qg)) i = b.equivFun g i
        have hqg : b.equivFun qg i = (intModTwoEquiv.symm (b.equivFun g i)).2 :=
          congrFun (b.equivFun.apply_symm_apply _) i
        rw [map_add, map_add, Pi.add_apply, Pi.add_apply, hr_vec_apply, hqg]
        have h := intModTwoEquiv.apply_symm_apply (b.equivFun g i)
        dsimp [εg, intModTwoEquiv] at h ⊢
        omega }
  have hcard_split : ∀ v : E,
      (zLatticeShiftFinset L ((2 : ℝ) • Ω) hbdd2 ((2 : ℝ) • (-v))).card =
        ∑ ε : (ι → Fin (1 + 1)),
          (zLatticeShiftFinset L (U_eps ε) (hU_bdd ε) (-v)).card := by
    intro v
    let img : (ι → Fin (1 + 1)) → Finset L := fun ε =>
      (zLatticeShiftFinset L (U_eps ε) (hU_bdd ε) (-v)).map
        ⟨fun q => splitEquiv (ε, q), fun q₁ q₂ h =>
          (Prod.mk.inj (splitEquiv.injective h)).2⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ι → Fin (1 + 1))) img := by
      intro ε₁ _ ε₂ _ hne
      change Disjoint (img ε₁) (img ε₂)
      rw [Finset.disjoint_left]
      intro g hg₁ hg₂
      rcases Finset.mem_map.mp hg₁ with ⟨q₁, _, hq₁⟩
      rcases Finset.mem_map.mp hg₂ with ⟨q₂, _, hq₂⟩
      exact hne (Prod.mk.inj (splitEquiv.injective (hq₁.trans hq₂.symm))).1
    have heq_set : zLatticeShiftFinset L ((2 : ℝ) • Ω) hbdd2 ((2 : ℝ) • (-v)) =
        Finset.univ.biUnion img := by
      ext g
      rw [mem_zLatticeShiftFinset_iff, Finset.mem_biUnion]
      constructor
      · intro hg
        obtain ⟨⟨ε, q⟩, rfl⟩ := splitEquiv.surjective g
        refine ⟨ε, Finset.mem_univ ε, Finset.mem_map.mpr ⟨q, ?_, rfl⟩⟩
        rw [mem_zLatticeShiftFinset_iff]
        rcases hg with ⟨y, ⟨x, hx, rfl⟩, hy⟩
        have hcast : ((splitEquiv (ε, q) : L) : E) = (r_vec ε : E) + (2 : ℝ) • (q : E) := by
          change ((r_vec ε + (q + q) : L) : E) = _
          rw [Submodule.coe_add, Submodule.coe_add, two_smul]
        rw [hcast] at hy
        dsimp [VAdd.vadd] at hy
        refine ⟨-((1 / 2 : ℝ) • (r_vec ε : E)) + x, ⟨x, hx, rfl⟩, ?_⟩
        dsimp [VAdd.vadd]
        have hy_half := congrArg ((1 / 2 : ℝ) • ·) hy
        simp only [smul_add, smul_smul] at hy_half
        norm_num at hy_half
        calc -v + (-((1 / 2 : ℝ) • (r_vec ε : E)) + x)
            = -((1 / 2 : ℝ) • (r_vec ε : E)) + (-v + x) := by abel
          _ = -((1 / 2 : ℝ) • (r_vec ε : E)) + ((1 / 2 : ℝ) • (r_vec ε : E) + (q : E)) := by
              rw [hy_half]
          _ = (q : E) := by abel
      · rintro ⟨ε, _, hg⟩
        rcases Finset.mem_map.mp hg with ⟨q, hq, rfl⟩
        rw [mem_zLatticeShiftFinset_iff] at hq
        rcases hq with ⟨z, ⟨x, hx, rfl⟩, hz⟩
        dsimp [VAdd.vadd] at hz
        have hcast : ((splitEquiv (ε, q) : L) : E) = (r_vec ε : E) + (2 : ℝ) • (q : E) := by
          change ((r_vec ε + (q + q) : L) : E) = _
          rw [Submodule.coe_add, Submodule.coe_add, two_smul]
        change ((splitEquiv (ε, q) : L) : E) ∈ ((2 : ℝ) • (-v)) +ᵥ ((2 : ℝ) • Ω)
        rw [hcast]
        refine ⟨(2 : ℝ) • x, ⟨x, hx, rfl⟩, ?_⟩
        dsimp [VAdd.vadd]
        have hz_two := congrArg ((2 : ℝ) • ·) hz
        simp only [smul_add, smul_neg, smul_smul] at hz_two
        norm_num at hz_two
        calc (2 : ℝ) • (-v) + (2 : ℝ) • x
            = (r_vec ε : E) + (-((2 : ℝ) • v) + (-(r_vec ε : E) + (2 : ℝ) • x)) := by
                rw [smul_neg]; abel
          _ = (r_vec ε : E) + (2 : ℝ) • (q : E) := by rw [hz_two]
    rw [heq_set, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun ε _ => Finset.card_map _
  have hmeas_S1 : AEMeasurable
      (Set.indicator F
        (fun u => ((zLatticeShiftFinset L Ω hbdd (-u)).card : ℝ≥0∞))) volume :=
    aemeasurable_zLatticeShiftFinset L hF_meas Ω hΩ hbdd
  have hmeas_U : ∀ ε, AEMeasurable
      (Set.indicator F
        (fun u => ((zLatticeShiftFinset L (U_eps ε) (hU_bdd ε) (-u)).card : ℝ≥0∞))) volume :=
    fun ε => aemeasurable_zLatticeShiftFinset L hF_meas (U_eps ε) (hU_meas ε) (hU_bdd ε)
  let n := Module.finrank ℝ E
  let f : E → ℝ≥0∞ :=
    Set.indicator F (fun v =>
      ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) * volume F *
        ((zLatticeShiftFinset L Ω hbdd (-v)).card : ℝ≥0∞))
  let g : E → ℝ≥0∞ :=
    Set.indicator F (fun v =>
      ((2 ^ n : ℕ) : ℝ≥0∞) * volume Ω +
        volume F * ((zLatticeShiftFinset L ((2 : ℝ) • Ω) hbdd2 ((2 : ℝ) • (-v))).card : ℝ≥0∞))
  have hf_int : ∫⁻ v, f v ∂volume = ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) * volume F * volume Ω := by
    have hpull : ∀ v : E,
        f v = (((2 ^ (n + 1) : ℕ) : ℝ≥0∞) * volume F) *
          Set.indicator F (fun u => ((zLatticeShiftFinset L Ω hbdd (-u)).card : ℝ≥0∞)) v := by
      intro v; by_cases hv : v ∈ F <;> simp [f, hv]
    simp_rw [hpull]
    rw [lintegral_const_mul'' _ hmeas_S1,
      lintegral_zLatticeShiftFinset_eq_volume L hF_dom hF_meas Ω hΩ hbdd]
  have hg_aemeas : AEMeasurable g volume := by
    have hpt_g : ∀ v : E,
        g v = Set.indicator F (fun _ => ((2 ^ n : ℕ) : ℝ≥0∞) * volume Ω) v +
          volume F * ∑ ε : (ι → Fin (1 + 1)),
            Set.indicator F
              (fun u => ((zLatticeShiftFinset L (U_eps ε) (hU_bdd ε) (-u)).card : ℝ≥0∞)) v := by
      intro v
      by_cases hv : v ∈ F
      · simp only [g, Set.indicator_of_mem hv, hcard_split v, Nat.cast_sum]
      · simp [g, Set.indicator_of_notMem hv]
    have hfun : g = _ := funext hpt_g
    rw [hfun]
    exact ((measurable_const.indicator hF_meas).aemeasurable).add
      ((Finset.aemeasurable_fun_sum Finset.univ fun ε _ => hmeas_U ε).const_mul (volume F))
  have hg_int : ∫⁻ v, g v ∂volume = ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) * volume F * volume Ω := by
    have hpt_g : ∀ v : E,
        g v = Set.indicator F (fun _ => ((2 ^ n : ℕ) : ℝ≥0∞) * volume Ω) v +
          volume F * ∑ ε : (ι → Fin (1 + 1)),
            Set.indicator F
              (fun u => ((zLatticeShiftFinset L (U_eps ε) (hU_bdd ε) (-u)).card : ℝ≥0∞)) v := by
      intro v
      by_cases hv : v ∈ F
      · simp only [g, Set.indicator_of_mem hv, hcard_split v, Nat.cast_sum]
      · simp [g, Set.indicator_of_notMem hv]
    simp_rw [hpt_g]
    rw [lintegral_add_left' ((measurable_const.indicator hF_meas).aemeasurable),
      lintegral_indicator hF_meas, setLIntegral_const,
      lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum Finset.univ fun ε _ => hmeas_U ε),
      lintegral_finsetSum' Finset.univ (fun ε _ => hmeas_U ε)]
    have hsum_U : (∑ ε : (ι → Fin (1 + 1)),
        ∫⁻ v, Set.indicator F
          (fun u => ((zLatticeShiftFinset L (U_eps ε) (hU_bdd ε) (-u)).card : ℝ≥0∞)) v ∂volume) =
        ((2 ^ n : ℕ) : ℝ≥0∞) * volume Ω := by
      simp_rw [lintegral_zLatticeShiftFinset_eq_volume L hF_dom hF_meas _ (hU_meas _) (hU_bdd _),
        hU_vol]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard_ι]
      dsimp [n]
      simp [nsmul_eq_mul]
    rw [hsum_U]
    have hpow : ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) = ((2 ^ n : ℕ) : ℝ≥0∞) + ((2 ^ n : ℕ) : ℝ≥0∞) := by
      rw [pow_succ, mul_two, Nat.cast_add]
    rw [hpow, add_mul, add_mul]
    congr 1
    · rw [mul_assoc, mul_comm (volume Ω) (volume F), ← mul_assoc]
    · rw [← mul_assoc, mul_comm (volume F) _]
  have hf_ne_top : ∫⁻ v, f v ∂volume ≠ ⊤ := by
    rw [hf_int]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hF_lt_top.ne)
      hΩ_lt_top.ne
  have hex_v : ∃ v₀ ∈ F, g v₀ ≤ f v₀ := by
    by_contra hno
    push Not at hno
    have hle_pt : ∀ v : E, f v ≤ g v := by
      intro v
      by_cases hv : v ∈ F
      · exact (hno v hv).le
      · simp [f, g, Set.indicator_of_notMem hv]
    have hae := ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall hle_pt)
      hf_ne_top hg_aemeas (by rw [hf_int, hg_int])
    have hF_sub : F ⊆ {v : E | f v ≠ g v} := fun v hv heq => (hno v hv).ne heq
    exact hF_ne_zero (measure_mono_null hF_sub (ae_iff.mp hae))
  rcases hex_v with ⟨v₀, hv₀, hgf⟩
  simp only [f, g, Set.indicator_of_mem hv₀] at hgf
  let w₀ : E := -v₀
  let S₁ := zLatticeShiftFinset L Ω hbdd w₀
  let S₂ := zLatticeShiftFinset L ((2 : ℝ) • Ω) hbdd2 ((2 : ℝ) • w₀)
  refine ⟨w₀, S₁, S₂,
    mem_zLatticeShiftFinset_iff L Ω hbdd w₀,
    mem_zLatticeShiftFinset_iff L ((2 : ℝ) • Ω) hbdd2 ((2 : ℝ) • w₀), ?_, ?_⟩
  · have hfin_rhs : ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) * volume F * (S₁.card : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hF_lt_top.ne)
        (ENNReal.natCast_ne_top _)
    have hreal := ENNReal.toReal_mono hfin_rhs hgf
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hΩ_lt_top.ne)
          (ENNReal.mul_ne_top hF_lt_top.ne (ENNReal.natCast_ne_top _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, ← hcov] at hreal
    have hnonneg2 : 0 ≤ ZLattice.covolume L * (S₂.card : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have hpow_succ : ((2 ^ (n + 1) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) * 2 := by
      rw [pow_succ]; push_cast; ring
    rw [hpow_succ] at hreal
    nlinarith
  · have hfin_rhs : ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) * volume F * (S₁.card : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hF_lt_top.ne)
        (ENNReal.natCast_ne_top _)
    have hreal := ENNReal.toReal_mono hfin_rhs hgf
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hΩ_lt_top.ne)
          (ENNReal.mul_ne_top hF_lt_top.ne (ENNReal.natCast_ne_top _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, ← hcov] at hreal
    have hnonneg1 : 0 ≤ ((2 ^ n : ℕ) : ℝ) * (volume Ω).toReal := by positivity
    have hle_mul : ZLattice.covolume L * (S₂.card : ℝ) ≤
        ZLattice.covolume L * (((2 ^ (n + 1) : ℕ) : ℝ) * (S₁.card : ℝ)) := by
      linarith
    have hle_real : (S₂.card : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) * (S₁.card : ℝ) :=
      le_of_mul_le_mul_left hle_mul hcov_pos
    exact_mod_cast hle_real

/-! ## Section 3: Exact Orthant-Simplex Volume and Base-`e` Factorial Ratio -/

/-- The standard `m`-dimensional orthant simplex `{y : Fin m → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ S}`. -/
def orthantFinSimplex (m : ℕ) (S : ℝ) : Set (Fin m → ℝ) :=
  {y | (∀ i : Fin m, 0 ≤ y i) ∧ (∑ i : Fin m, y i) ≤ S}

lemma measurableSet_orthantFinSimplex (m : ℕ) (S : ℝ) :
    MeasurableSet (orthantFinSimplex m S) := by
  have hclosed : IsClosed (orthantFinSimplex m S) := by
    unfold orthantFinSimplex
    have heq : {y : Fin m → ℝ | (∀ i : Fin m, 0 ≤ y i) ∧ (∑ i : Fin m, y i) ≤ S} =
        (⋂ i : Fin m, {y : Fin m → ℝ | 0 ≤ y i}) ∩ {y : Fin m → ℝ | (∑ i : Fin m, y i) ≤ S} := by
      ext y; simp
    rw [heq]
    refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
    exact isClosed_le (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
      continuous_const
  exact hclosed.measurableSet

lemma isBounded_orthantFinSimplex (m : ℕ) (S : ℝ) :
    Bornology.IsBounded (orthantFinSimplex m S) := by
  have hsub : orthantFinSimplex m S ⊆ Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) S) := by
    intro y hy i _
    refine ⟨hy.1 i, ?_⟩
    calc y i ≤ ∑ j : Fin m, y j :=
          Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)
      _ ≤ S := hy.2
  exact (Bornology.IsBounded.pi fun _ => Metric.isBounded_Icc 0 S).subset hsub

/-- Exact Lebesgue volume of the `m`-dimensional orthant simplex `orthantFinSimplex m S`
(`0 ≤ S`): `volume (orthantFinSimplex m S) = ENNReal.ofReal (S ^ m / m!)`. -/
theorem volume_orthantFinSimplex_eq :
    ∀ (m : ℕ) {S : ℝ}, 0 ≤ S →
      volume (orthantFinSimplex m S) = ENNReal.ofReal (S ^ m / (m.factorial : ℝ))
  | 0, S, hS => by
    have huniv : orthantFinSimplex 0 S = Set.univ := by
      ext y
      simp [orthantFinSimplex, hS]
    rw [huniv, volume_pi, Measure.pi_of_empty]
    simp
  | m + 1, S, hS => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hpres : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    let W : Set (ℝ × (Fin m → ℝ)) :=
      {p | p.1 ∈ Set.Icc (0 : ℝ) S ∧ p.2 ∈ orthantFinSimplex m (S - p.1)}
    have hpre : e ⁻¹' W = orthantFinSimplex (m + 1) S := by
      ext y
      have he1 : (e y).1 = y 0 := rfl
      have he2 : ∀ j : Fin m, (e y).2 j = y j.succ := fun _ => rfl
      simp only [Set.mem_preimage, W, Set.mem_ofPred_eq, he1, Set.mem_Icc,
        orthantFinSimplex, he2, Fin.sum_univ_succ]
      constructor
      · rintro ⟨⟨hy0, _⟩, hy_tail_nn, hy_sum⟩
        refine ⟨Fin.cases hy0 hy_tail_nn, by linarith⟩
      · rintro ⟨hy_nn, hy_sum⟩
        have htail_nn : ∀ j : Fin m, 0 ≤ y j.succ := fun j => hy_nn j.succ
        have htail_sum_nn : 0 ≤ ∑ j : Fin m, y j.succ :=
          Finset.sum_nonneg fun j _ => htail_nn j
        refine ⟨⟨hy_nn 0, by linarith⟩, htail_nn, by linarith⟩
    have hW_meas : MeasurableSet W := by
      have heq : W = e '' (orthantFinSimplex (m + 1) S) := by
        rw [← hpre, Set.image_preimage_eq _ e.surjective]
      rw [heq]
      exact e.measurableEmbedding.measurableSet_image.mpr
        (measurableSet_orthantFinSimplex (m + 1) S)
    rw [← hpre, hpres.measure_preimage hW_meas.nullMeasurableSet,
      Measure.volume_eq_prod ℝ (Fin m → ℝ), Measure.prod_apply hW_meas]
    have hslice : ∀ t : ℝ,
        volume (Prod.mk t ⁻¹' W) =
          Set.indicator (Set.Icc (0 : ℝ) S)
            (fun u => ENNReal.ofReal ((S - u) ^ m / (m.factorial : ℝ))) t := by
      intro t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) S
      · rw [Set.indicator_of_mem ht]
        have hfib : Prod.mk t ⁻¹' W = orthantFinSimplex m (S - t) := by
          ext z
          exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
        rw [hfib]
        exact volume_orthantFinSimplex_eq m (sub_nonneg.mpr ht.2)
      · rw [Set.indicator_of_notMem ht]
        have hfib : Prod.mk t ⁻¹' W = ∅ := by
          ext z
          exact ⟨fun h => False.elim (ht h.1), False.elim⟩
        simp [hfib]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc]
    have hcont : Continuous fun u : ℝ => (S - u) ^ m / (m.factorial : ℝ) :=
      ((continuous_const.sub continuous_id).pow m).div_const _
    have hint_on : IntegrableOn (fun u : ℝ => (S - u) ^ m / (m.factorial : ℝ))
        (Set.Icc (0 : ℝ) S) volume :=
      hcont.integrableOn_Icc
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) S)]
        fun u : ℝ => (S - u) ^ m / (m.factorial : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hsub_nn : 0 ≤ S - u := sub_nonneg.mpr hu.2
      positivity
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on hnn_ae]
    congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS]
    let prim : ℝ → ℝ := fun u => -((S - u) ^ (m + 1)) / ((m + 1).factorial : ℝ)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) S,
        HasDerivAt prim ((S - u) ^ m / (m.factorial : ℝ)) u := by
      intro u _
      have hsub : HasDerivAt (fun x : ℝ => S - x) (0 - 1 : ℝ) u :=
        (hasDerivAt_const u S).sub (hasDerivAt_id u)
      have hpow := (hsub.pow (m + 1)).neg.div_const ((m + 1).factorial : ℝ)
      convert hpow using 1
      rw [Nat.factorial_succ]
      push_cast
      have hfac_ne : (m.factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hfac_ne, hm1_ne]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 S)]
    dsimp [prim]
    rw [sub_self, zero_pow (Nat.succ_ne_zero m), sub_zero]
    ring

/-- The standard `ι`-indexed orthant simplex `{y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ S}`. -/
def orthantPiSimplex (ι : Type*) [Fintype ι] (S : ℝ) : Set (ι → ℝ) :=
  {y | (∀ i : ι, 0 ≤ y i) ∧ (∑ i : ι, y i) ≤ S}

lemma measurableSet_orthantPiSimplex (ι : Type*) [Fintype ι] (S : ℝ) :
    MeasurableSet (orthantPiSimplex ι S) := by
  have hclosed : IsClosed (orthantPiSimplex ι S) := by
    unfold orthantPiSimplex
    have heq : {y : ι → ℝ | (∀ i : ι, 0 ≤ y i) ∧ (∑ i : ι, y i) ≤ S} =
        (⋂ i : ι, {y : ι → ℝ | 0 ≤ y i}) ∩ {y : ι → ℝ | (∑ i : ι, y i) ≤ S} := by
      ext y; simp
    rw [heq]
    refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
    exact isClosed_le (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
      continuous_const
  exact hclosed.measurableSet

lemma isBounded_orthantPiSimplex (ι : Type*) [Fintype ι] (S : ℝ) :
    Bornology.IsBounded (orthantPiSimplex ι S) := by
  have hsub : orthantPiSimplex ι S ⊆ Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) S) := by
    intro y hy i _
    refine ⟨hy.1 i, ?_⟩
    calc y i ≤ ∑ j : ι, y j :=
          Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)
      _ ≤ S := hy.2
  exact (Bornology.IsBounded.pi fun _ => Metric.isBounded_Icc 0 S).subset hsub

/-- **Exact Volume of the `ι`-Indexed Orthant Simplex**:
For every finite index type `ι` and `0 ≤ S`,
`volume (orthantPiSimplex ι S) = ENNReal.ofReal (S ^ Fintype.card ι / (Fintype.card ι)!)`. -/
theorem volume_orthantPiSimplex_eq (ι : Type*) [Fintype ι] {S : ℝ} (hS : 0 ≤ S) :
    volume (orthantPiSimplex ι S) =
      ENNReal.ofReal (S ^ Fintype.card ι / ((Fintype.card ι).factorial : ℝ)) := by
  classical
  let e_idx : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e : (Fin (Fintype.card ι) → ℝ) ≃ᵐ (ι → ℝ) :=
    MeasurableEquiv.arrowCongr' e_idx (MeasurableEquiv.refl ℝ)
  have hpres : MeasurePreserving e volume volume :=
    volume_preserving_arrowCongr' e_idx (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have he_apply : ∀ (v : Fin (Fintype.card ι) → ℝ) (i : ι), e v i = v (e_idx.symm i) :=
    fun _ _ => rfl
  have hpre : e ⁻¹' (orthantPiSimplex ι S) = orthantFinSimplex (Fintype.card ι) S := by
    ext v
    change ((∀ i : ι, 0 ≤ e v i) ∧ (∑ i : ι, e v i) ≤ S) ↔
      ((∀ j : Fin (Fintype.card ι), 0 ≤ v j) ∧ (∑ j : Fin (Fintype.card ι), v j) ≤ S)
    have hsum_eq : ∑ i : ι, e v i = ∑ j : Fin (Fintype.card ι), v j := by
      simp_rw [he_apply]
      exact Fintype.sum_equiv e_idx.symm _ _ fun _ => rfl
    rw [hsum_eq]
    refine and_congr_left' ⟨fun h j => ?_, fun h i => ?_⟩
    · have := h (e_idx j)
      rwa [he_apply, Equiv.symm_apply_apply] at this
    · rw [he_apply]
      exact h (e_idx.symm i)
  rw [← hpres.measure_preimage (measurableSet_orthantPiSimplex ι S).nullMeasurableSet, hpre]
  exact volume_orthantFinSimplex_eq (Fintype.card ι) hS

/-- **Elementary Base-`e` Lower Bound on `d^(d-1) / (d-1)!`**:
For every integer `d ≥ 1`, `exp (d - 1) / d ≤ d ^ (d - 1) / (d - 1)!`. -/
theorem pow_pred_div_factorial_ge_exp_div :
    ∀ {d : ℕ}, 1 ≤ d →
      Real.exp ((d : ℝ) - 1) / (d : ℝ) ≤ (d : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) := by
  intro d hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction m with
  | zero =>
    simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hprev := ih hk1
    simp only [Nat.add_sub_cancel] at hprev ⊢
    -- Step inequality: `exp 1 ≤ ((k + 2) / (k + 1)) ^ (k + 2)` from `1 - 1/(k+2) ≤ exp(-1/(k+2))`.
    have hk2_pos : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hexp_step :
        (((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ)) ^ (k + 1 + 1) ≤ Real.exp (-1) := by
      have h1 : (((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ)) =
          -(1 / ((k + 1 + 1 : ℕ) : ℝ)) + 1 := by
        push_cast; field_simp; ring
      have hle := Real.add_one_le_exp (-(1 / ((k + 1 + 1 : ℕ) : ℝ)))
      rw [← h1] at hle
      calc (((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ)) ^ (k + 1 + 1)
          ≤ (Real.exp (-(1 / ((k + 1 + 1 : ℕ) : ℝ)))) ^ (k + 1 + 1) :=
            pow_le_pow_left₀ (by positivity) hle _
        _ = Real.exp (((k + 1 + 1 : ℕ) : ℝ) * (-(1 / ((k + 1 + 1 : ℕ) : ℝ)))) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (-1) := by
            congr 1
            field_simp [hk2_pos.ne']
    have hratio :
        Real.exp 1 ≤ (((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1 + 1) := by
      have hmul :
          Real.exp 1 * (((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ)) ^ (k + 1 + 1) ≤ 1 := by
        calc Real.exp 1 * (((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ)) ^ (k + 1 + 1)
            ≤ Real.exp 1 * Real.exp (-1) :=
              mul_le_mul_of_nonneg_left hexp_step (Real.exp_pos 1).le
          _ = Real.exp (1 + (-1)) := (Real.exp_add 1 (-1)).symm
          _ = 1 := by simp
      have hinv :
          (((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ)) ^ (k + 1 + 1) *
            (((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1 + 1) = 1 := by
        rw [← mul_pow]
        have h1 : (((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ)) *
            (((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) = 1 := by
          field_simp [hk1_pos.ne', hk2_pos.ne']
        rw [h1, one_pow]
      calc Real.exp 1
          = Real.exp 1 * ((((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ)) ^ (k + 1 + 1) *
              (((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1 + 1)) := by
              rw [hinv, mul_one]
        _ = (Real.exp 1 * (((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ)) ^ (k + 1 + 1)) *
              (((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1 + 1) := by ring
        _ ≤ 1 * (((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1 + 1) :=
              mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1 + 1) := one_mul _
    -- Combine `hprev` and `hratio`:
    have hexp_eq : Real.exp (((k + 1 + 1 : ℕ) : ℝ) - 1) =
        Real.exp (((k + 1 : ℕ) : ℝ) - 1) * Real.exp 1 := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_eq, Nat.factorial_succ]
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos k)
    calc Real.exp (((k + 1 : ℕ) : ℝ) - 1) * Real.exp 1 / ((k + 1 + 1 : ℕ) : ℝ)
        ≤ Real.exp (((k + 1 : ℕ) : ℝ) - 1) *
            ((((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1 + 1)) /
            ((k + 1 + 1 : ℕ) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hk2_pos.le
          exact mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le
      _ = (Real.exp (((k + 1 : ℕ) : ℝ) - 1) / ((k + 1 : ℕ) : ℝ)) *
            ((((k + 1 + 1 : ℕ) : ℝ) ^ (k + 1)) /
              (((k + 1 : ℕ) : ℝ) ^ (k + 1))) := by
          rw [div_pow, pow_succ (((k + 1 + 1 : ℕ) : ℝ)) (k + 1),
            pow_succ (((k + 1 : ℕ) : ℝ)) (k + 1)]
          have hp1 : (((k + 1 : ℕ) : ℝ) ^ (k + 1)) ≠ 0 := pow_ne_zero (k + 1) hk1_pos.ne'
          field_simp [hk1_pos.ne', hk2_pos.ne', hp1]
      _ ≤ (((k + 1 : ℕ) : ℝ) ^ k / (k.factorial : ℝ)) *
            ((((k + 1 + 1 : ℕ) : ℝ) ^ (k + 1)) /
              (((k + 1 : ℕ) : ℝ) ^ (k + 1))) :=
          mul_le_mul_of_nonneg_right hprev (by positivity)
      _ = ((k + 1 + 1 : ℕ) : ℝ) ^ (k + 1) /
            ((((k + 1 : ℕ) * k.factorial : ℕ) : ℝ)) := by
          rw [pow_succ (((k + 1 : ℕ) : ℝ)) k]
          push_cast
          have hpow_ne : (((k + 1 : ℕ) : ℝ) ^ k) ≠ 0 := pow_ne_zero k hk1_pos.ne'
          have hk1_cast_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hk1_cast_ne, hfac_pos.ne', hpow_ne]

end TruthMines.RealSumProductHaarSimplexExponents

