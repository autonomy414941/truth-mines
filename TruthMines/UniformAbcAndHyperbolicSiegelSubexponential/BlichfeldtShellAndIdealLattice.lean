import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import TruthMines.NumberFieldSubexponentialAbc.MinkowskiShellAndGenerators

/-!
# Blichfeldt Difference-Body Shells, Bounded-Norm Ideal Counts, and Adelic Fractional-Power Lattices

This module eliminates all non-explicit field constants (`NumberField.classNumber`,
`NumberField.regulator`, `Units.fundSystem`, and `shellArchFactor`) from the multi-center
number-field `abc` contraction by establishing three discriminant-explicit results in the geometry
of numbers over an arbitrary algebraic number field `K` (`[Field K] [NumberField K]`):

1. **Multi-Collision Blichfeldt Difference-Body Shell (`exists_blichfeldt_integer_shell`)**:
   Without choosing a short `ℤ`-basis or invoking LLL/Minkowski's second theorem, measures
   `convexBodyLT K (fun _ => B_arch / 2)` against `ZSpan.fundamentalDomain (latticeBasis K)`
   (covolume `2^{-r₂} √|discr K|`) to construct `M` pairwise distinct nonzero algebraic integers
   `α ∈ 𝓞 K \ {0}` satisfying `B_arch ^ (-n) ≤ w (α : K) ≤ B_arch` at every infinite place `w`,
   whenever `(M + 1) * √|discr K| < (B_arch / 2) ^ n`.
2. **Explicit `B ^ (n + 1)` Bounded-Norm Ideal Count (`card_nonzero_ideals_absNorm_le`)**:
   Uses the Dedekind two-generator theorem `IsDedekindDomain.exists_sup_span_eq` relative to
   `Ideal.span {(k : 𝓞 K)}` to prove that `𝓞 K` has at most `k ^ n` ideals of norm `k` (`k ≥ 1`),
   and hence at most `B ^ (n + 1)` nonzero integral ideals of norm `≤ B`.
3. **Adelic Minkowski Fractional-Power Lattice Approximation
   (`exists_fractional_power_lattice_approx`)**:
   Applies `NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_lt` directly to the fractional-power
   ideal `ℑ_j = ∏_{v ∈ P_y} 𝔭_v^{f(j, v)}` (`y = abcInvolution x`, exponent `1`) with product-formula
   calibrated radii `3 * |discr K|^{1/(2n)} * (w y)^{j / A} * exp(σ(j) / n)`, obtaining nonzero
   elements `Γ_j ∈ Kˣ` whose integral remainder ideals `𝔟_j = Γ_j · ℑ_j⁻¹ ⊆ 𝓞 K` satisfy
   `1 ≤ Ideal.absNorm 𝔟_j ≤ ⌊3^n * √|discr K|⌋₊` and whose archimedean log-slacks lie in
   `(0, n * log 3 + (1 / 2) * log |discr K|]`, completely avoiding `classNumber K` and
   `Units.fundSystem K`.
-/

set_option autoImplicit false

namespace TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

open scoped Classical Finset BigOperators NumberField nonZeroDivisors ENNReal NNReal Pointwise
open MeasureTheory NumberField NumberField.InfinitePlace
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Section 1: Multi-Collision Blichfeldt Difference-Body Shell Theorem -/

/-- Finite-sum measure multi-collision pigeonhole: if `∑ i ∈ T, μ (F ∩ S i)` strictly exceeds
`M * μ F` (`μ F ≠ ⊤`), then some point `y ∈ F` belongs to at least `M + 1` of the measurable sets
`S i` (`i ∈ T`). -/
lemma exists_mem_ge_card_of_mul_measure_lt_sum {E ι : Type*} [MeasurableSpace E]
    (μ : Measure E) {F : Set E} (hF_meas : MeasurableSet F)
    (T : Finset ι) (S : ι → Set E) (hS_meas : ∀ i ∈ T, MeasurableSet (S i))
    (M : ℕ) (hgt : (M : ℝ≥0∞) * μ F < ∑ i ∈ T, μ (F ∩ S i)) :
    ∃ y ∈ F, M + 1 ≤ (T.filter fun i => y ∈ S i).card := by
  by_contra hno
  push Not at hno
  have hpoint :
      ∀ y ∈ F,
        (∑ i ∈ T, (S i).indicator (1 : E → ℝ≥0∞) y) ≤ (M : ℝ≥0∞) := by
    intro y hy
    have hle : (T.filter fun i => y ∈ S i).card ≤ M := Nat.lt_succ_iff.mp (hno y hy)
    have hsum :
        (∑ i ∈ T, (S i).indicator (1 : E → ℝ≥0∞) y) =
          ((T.filter fun i => y ∈ S i).card : ℝ≥0∞) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : y ∈ S i <;> simp [Set.indicator, hi]
    rw [hsum]
    exact_mod_cast hle
  have hint_eq :
      (∑ i ∈ T, μ (F ∩ S i)) =
        ∫⁻ y in F, (∑ i ∈ T, (S i).indicator (1 : E → ℝ≥0∞) y) ∂μ := by
    rw [lintegral_finsetSum' _ (fun i hi => (measurable_one.indicator (hS_meas i hi)).aemeasurable)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [lintegral_indicator_one (hS_meas i hi), Measure.restrict_apply (hS_meas i hi),
      Set.inter_comm]
  have hint_le :
      (∫⁻ y in F, (∑ i ∈ T, (S i).indicator (1 : E → ℝ≥0∞) y) ∂μ) ≤
        (M : ℝ≥0∞) * μ F := by
    calc
      (∫⁻ y in F, (∑ i ∈ T, (S i).indicator (1 : E → ℝ≥0∞) y) ∂μ)
        ≤ ∫⁻ _ in F, (M : ℝ≥0∞) ∂μ :=
          setLIntegral_mono' hF_meas hpoint
      _ = (M : ℝ≥0∞) * μ F := by
          rw [setLIntegral_const]
  exact not_le_of_gt hgt (hint_eq.trans_le hint_le)

/-- For every nonzero algebraic integer `α : 𝓞 K` (`α ≠ 0`) satisfying `w (α : K) ≤ B` at every
infinite place `w` (`1 ≤ B`), the Product Formula forces `B ^ (-(Module.finrank ℚ K : ℝ)) ≤ w (α : K)`
at every infinite place `w`. -/
lemma infinitePlace_lower_of_ringOfIntegers_le {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (hα : α ≠ 0) {B : ℝ} (hB : 1 ≤ B)
    (hw_le : ∀ w : InfinitePlace K, w (α : K) ≤ B) (w₀ : InfinitePlace K) :
    B ^ (-(Module.finrank ℚ K : ℝ)) ≤ w₀ (α : K) := by
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  have hα_coe : (α : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hα
  have hw₀_pos : 0 < w₀ (α : K) := InfinitePlace.pos_iff.mpr hα_coe
  have hnorm_int : (1 : ℝ) ≤ |Algebra.norm ℚ (α : K)| := by
    have heq : Algebra.norm ℚ (α : K) = (Algebra.norm ℤ α : ℚ) := (Algebra.coe_norm_int α).symm
    have hnz_int : Algebra.norm ℤ α ≠ 0 := Algebra.norm_ne_zero_iff.mpr hα
    have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ α| := Int.one_le_abs hnz_int
    have hq : (1 : ℚ) ≤ |Algebra.norm ℚ (α : K)| := by
      rw [heq, ← Int.cast_abs]
      exact_mod_cast h1
    exact_mod_cast hq
  have hprod : ∏ w : InfinitePlace K, w (α : K) ^ w.mult = |Algebra.norm ℚ (α : K)| := by
    have h := InfinitePlace.prod_eq_abs_norm (α : K)
    exact_mod_cast h
  have hsplit :
      (∏ w : InfinitePlace K, w (α : K) ^ w.mult) =
        w₀ (α : K) ^ w₀.mult *
          ∏ w ∈ Finset.univ.erase w₀, w (α : K) ^ w.mult :=
    (Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace K => w (α : K) ^ w.mult)
      (Finset.mem_univ w₀)).symm
  have herase_le :
      (∏ w ∈ Finset.univ.erase w₀, w (α : K) ^ w.mult) ≤
        B ^ (∑ w ∈ Finset.univ.erase w₀, w.mult) := by
    calc
      (∏ w ∈ Finset.univ.erase w₀, w (α : K) ^ w.mult)
        ≤ ∏ w ∈ Finset.univ.erase w₀, B ^ w.mult := by
          gcongr with w _
          exact hw_le w
      _ = B ^ (∑ w ∈ Finset.univ.erase w₀, w.mult) := by
          rw [Finset.prod_pow_eq_pow_sum]
  have hsum_le_n : (∑ w ∈ Finset.univ.erase w₀, w.mult) ≤ Module.finrank ℚ K := by
    calc
      (∑ w ∈ Finset.univ.erase w₀, w.mult)
        ≤ ∑ w : InfinitePlace K, w.mult :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset w₀ Finset.univ)
      _ = Module.finrank ℚ K := InfinitePlace.sum_mult_eq
  have herase_le_Bn :
      (∏ w ∈ Finset.univ.erase w₀, w (α : K) ^ w.mult) ≤ B ^ (Module.finrank ℚ K) :=
    herase_le.trans (pow_le_pow_right₀ hB hsum_le_n)
  have hw₀_pow_ge : (1 : ℝ) ≤ w₀ (α : K) ^ w₀.mult * B ^ (Module.finrank ℚ K) := by
    calc
      (1 : ℝ) ≤ |Algebra.norm ℚ (α : K)| := hnorm_int
      _ = w₀ (α : K) ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w (α : K) ^ w.mult := by
          rw [← hprod, hsplit]
      _ ≤ w₀ (α : K) ^ w₀.mult * B ^ (Module.finrank ℚ K) :=
          mul_le_mul_of_nonneg_left herase_le_Bn (pow_nonneg hw₀_pos.le _)
  have hw₀_le_one_or : B ^ (-(Module.finrank ℚ K : ℝ)) ≤ w₀ (α : K) := by
    by_cases hw1 : 1 ≤ w₀ (α : K)
    · calc
        B ^ (-(Module.finrank ℚ K : ℝ))
          ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hB (neg_nonpos.mpr (Nat.cast_nonneg _))
        _ ≤ w₀ (α : K) := hw1
    · push Not at hw1
      have hmult_ge1 : 1 ≤ w₀.mult := Nat.pos_of_ne_zero w₀.mult_ne_zero
      have hpow_le_self : w₀ (α : K) ^ w₀.mult ≤ w₀ (α : K) := by
        calc
          w₀ (α : K) ^ w₀.mult ≤ w₀ (α : K) ^ 1 :=
            pow_le_pow_of_le_one hw₀_pos.le hw1.le hmult_ge1
          _ = w₀ (α : K) := pow_one _
      have h1 : (1 : ℝ) ≤ w₀ (α : K) * B ^ (Module.finrank ℚ K) :=
        hw₀_pow_ge.trans (mul_le_mul_of_nonneg_right hpow_le_self (by positivity))
      rw [Real.rpow_neg hB_pos.le, Real.rpow_natCast]
      rw [mul_comm] at h1
      exact (inv_le_iff_one_le_mul₀' (pow_pos hB_pos _)).mpr h1
  exact hw₀_le_one_or

/-- **Multi-Collision Blichfeldt Difference-Body Shell Theorem**:
For every number field `K` of degree `n = Module.finrank ℚ K`, every integer `M ≥ 1`, and every
archimedean radius `B_arch : ℝ` (`1 ≤ B_arch`) satisfying
`((M + 1 : ℕ) : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)| < (B_arch / 2) ^ n`,
there exists a finite set `B_shell : Finset (𝓞 K)` of cardinality `M` consisting of nonzero
algebraic integers satisfying `B_arch ^ (-(n : ℝ)) ≤ w (α : K) ∧ w (α : K) ≤ B_arch` at every
infinite place `w`. -/
theorem exists_blichfeldt_integer_shell {K : Type*} [Field K] [NumberField K]
    {M : ℕ} (hM : 1 ≤ M) {B_arch : ℝ} (hB1 : 1 ≤ B_arch)
    (hvol :
      ((M + 1 : ℕ) : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)| <
        (B_arch / 2) ^ (Module.finrank ℚ K)) :
    ∃ B_shell : Finset (𝓞 K),
      B_shell.card = M ∧
      (∀ α ∈ B_shell, α ≠ 0) ∧
      (∀ α ∈ B_shell, ∀ w : InfinitePlace K,
        B_arch ^ (-(Module.finrank ℚ K : ℝ)) ≤ w (α : K) ∧ w (α : K) ≤ B_arch) := by
  let b := mixedEmbedding.latticeBasis K
  let F_dom : Set (mixedEmbedding.mixedSpace K) := ZSpan.fundamentalDomain b
  have hB_pos : 0 < B_arch := zero_lt_one.trans_le hB1
  let r_half : ℝ≥0 := ⟨B_arch / 2, by positivity⟩
  let f_half : InfinitePlace K → ℝ≥0 := fun _ => r_half
  let s_body : Set (mixedEmbedding.mixedSpace K) := mixedEmbedding.convexBodyLT K f_half
  have hs_open : IsOpen s_body :=
    IsOpen.prod
      (isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball)
      (isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball)
  have hs_meas : MeasurableSet s_body := hs_open.measurableSet
  have hF_meas : MeasurableSet F_dom := ZSpan.fundamentalDomain_measurableSet b
  have hF_bdd : Bornology.IsBounded F_dom := ZSpan.fundamentalDomain_isBounded b
  have hs_bdd : Bornology.IsBounded s_body :=
    Bornology.IsBounded.prod
      (Bornology.isBounded_pi.mpr (Or.inr fun _ => Metric.isBounded_ball))
      (Bornology.isBounded_pi.mpr (Or.inr fun _ => Metric.isBounded_ball))
  -- Coordinate box bounding `ZSpan.floor b x` for `x ∈ s_body`
  obtain ⟨R_s, hRs_ball⟩ := hs_bdd.subset_closedBall (0 : mixedEmbedding.mixedSpace K)
  let R_pos : ℝ := max R_s 1
  have hR_pos : 0 < R_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C_coord : ℕ :=
    Nat.ceil ((Finset.univ.sup' Finset.univ_nonempty fun i =>
      ‖LinearMap.toContinuousLinearMap (b.coord i)‖) * R_pos) + 2
  let Box : Finset (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(C_coord : ℤ)) (C_coord : ℤ)
  let vecOf : (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ) → mixedEmbedding.mixedSpace K :=
    fun c => ∑ i, (c i : ℝ) • b i
  have hfloor_mem_Box : ∀ x ∈ s_body, (fun i => ⌊b.repr x i⌋) ∈ Box := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hx_norm : ‖x‖ ≤ R_pos := by
      have h1 : ‖x‖ ≤ R_s := by simpa using hRs_ball hx
      exact h1.trans (le_max_left _ _)
    have hrepr_abs : |b.repr x i| ≤ (C_coord : ℝ) - 1 := by
      have h1 : |b.repr x i| ≤ ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖x‖ := by
        simpa [Module.Basis.coord_apply] using
          (LinearMap.toContinuousLinearMap (b.coord i)).le_opNorm x
      have hsup :
          ‖LinearMap.toContinuousLinearMap (b.coord i)‖ ≤
            Finset.univ.sup' Finset.univ_nonempty fun j =>
              ‖LinearMap.toContinuousLinearMap (b.coord j)‖ :=
        Finset.le_sup' (fun j => ‖LinearMap.toContinuousLinearMap (b.coord j)‖)
          (Finset.mem_univ i)
      have h2 :
          ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖x‖ ≤
            (Finset.univ.sup' Finset.univ_nonempty fun j =>
              ‖LinearMap.toContinuousLinearMap (b.coord j)‖) * R_pos :=
        mul_le_mul hsup hx_norm (norm_nonneg _) ((norm_nonneg _).trans hsup)
      have h3 :
          (Finset.univ.sup' Finset.univ_nonempty fun j =>
            ‖LinearMap.toContinuousLinearMap (b.coord j)‖) * R_pos ≤
            (C_coord : ℝ) - 1 := by
        dsimp only [C_coord]
        push_cast
        linarith [Nat.le_ceil
          ((Finset.univ.sup' Finset.univ_nonempty fun j =>
            ‖LinearMap.toContinuousLinearMap (b.coord j)‖) * R_pos)]
      exact (h1.trans h2).trans h3
    obtain ⟨hlo, hhi⟩ := abs_le.mp hrepr_abs
    constructor
    · have hfl : (( -(C_coord : ℤ) : ℤ) : ℝ) ≤ (⌊b.repr x i⌋ : ℝ) := by
        push_cast
        linarith [Int.sub_one_lt_floor (b.repr x i)]
      exact_mod_cast hfl
    · have hfu : (⌊b.repr x i⌋ : ℝ) ≤ (C_coord : ℝ) :=
        (Int.floor_le (b.repr x i)).trans (by linarith)
      exact_mod_cast hfu
  -- Disjoint decomposition `s_body = ⋃ c ∈ Box, s_body ∩ (vecOf c +ᵥ F_dom)`
  let tile : (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ) → Set (mixedEmbedding.mixedSpace K) :=
    fun c => (fun y => vecOf c + y) ⁻¹' s_body
  have htile_meas : ∀ c ∈ Box, MeasurableSet (tile c) :=
    fun c _ => (measurable_const_add (vecOf c)) hs_meas
  have hcover :
      s_body = ⋃ c ∈ Box, (fun y => vecOf c + y) '' (F_dom ∩ tile c) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hx
      let c : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ := fun i => ⌊b.repr x i⌋
      refine ⟨c, hfloor_mem_Box x hx, x - vecOf c, ⟨?_, ?_⟩, add_sub_cancel _ _⟩
      · rw [ZSpan.mem_fundamentalDomain]
        intro i
        have hvec : b.repr (vecOf c) i = (c i : ℝ) := by
          dsimp only [vecOf]
          simp [map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
        rw [Set.mem_Ico, map_sub, Finsupp.coe_sub, Pi.sub_apply, hvec]
        exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
      · dsimp only [tile]
        rw [Set.mem_preimage, add_sub_cancel]
        exact hx
    · rintro ⟨c, _, y, ⟨_, hy_tile⟩, rfl⟩
      exact hy_tile
  have hdisj :
      Set.Pairwise (Box : Set (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ)) fun c₁ c₂ =>
        Disjoint ((fun y => vecOf c₁ + y) '' (F_dom ∩ tile c₁))
          ((fun y => vecOf c₂ + y) '' (F_dom ∩ tile c₂)) := by
    intro c₁ _ c₂ _ hne
    rw [Set.disjoint_left]
    rintro _ ⟨y₁, ⟨hy₁F, _⟩, rfl⟩ ⟨y₂, ⟨hy₂F, _⟩, heq⟩
    apply hne
    funext i
    have h1 : b.repr y₁ i ∈ Set.Ico (0 : ℝ) 1 := hy₁F i
    have h2 : b.repr y₂ i ∈ Set.Ico (0 : ℝ) 1 := hy₂F i
    rw [Set.mem_Ico] at h1 h2
    have hrepr_eq := congrArg (fun z => b.repr z i) heq
    have hv1 : b.repr (vecOf c₁) i = (c₁ i : ℝ) := by
      dsimp only [vecOf]; simp [map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
    have hv2 : b.repr (vecOf c₂) i = (c₂ i : ℝ) := by
      dsimp only [vecOf]; simp [map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [map_add, map_add, Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
      hv1, hv2] at hrepr_eq
    have hlt1 : ((c₁ i - c₂ i : ℤ) : ℝ) < 1 := by push_cast; linarith [h1.1, h2.2]
    have hgt1 : (-1 : ℝ) < ((c₁ i - c₂ i : ℤ) : ℝ) := by push_cast; linarith [h1.2, h2.1]
    have hi1 : c₁ i - c₂ i < 1 := by exact_mod_cast hlt1
    have hi2 : -1 < c₁ i - c₂ i := by exact_mod_cast hgt1
    omega
  have hvol_sum :
      volume s_body = ∑ c ∈ Box, volume (F_dom ∩ tile c) := by
    conv_lhs => rw [hcover]
    rw [measure_biUnion_finset hdisj]
    · refine Finset.sum_congr rfl fun c _ => ?_
      have himg : (fun y => vecOf c + y) '' (F_dom ∩ tile c) =
          (fun y => -vecOf c + y) ⁻¹' (F_dom ∩ tile c) := by
        ext z
        simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy,
          fun hz => ⟨-vecOf c + z, hz, by abel⟩⟩
      rw [himg, measure_preimage_add]
    · intro c hc
      have himg : (fun y => vecOf c + y) '' (F_dom ∩ tile c) =
          (fun y => -vecOf c + y) ⁻¹' (F_dom ∩ tile c) := by
        ext z
        simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy,
          fun hz => ⟨-vecOf c + z, hz, by abel⟩⟩
      rw [himg]
      exact (measurable_const_add (-vecOf c)) (hF_meas.inter (htile_meas c hc))
  -- Volume comparison: `(M : ℝ≥0∞) * volume F_dom < volume s_body`
  have hF_vol_le :
      volume F_dom ≤ ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
    dsimp only [F_dom, b]
    rw [mixedEmbedding.volume_fundamentalDomain_latticeBasis]
    have hinv_le : ((2 : ℝ≥0∞)⁻¹ ^ nrComplexPlaces K) ≤ 1 :=
      pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
    calc
      (2 : ℝ≥0∞)⁻¹ ^ nrComplexPlaces K * ↑(NNReal.sqrt ‖NumberField.discr K‖₊)
        ≤ 1 * ↑(NNReal.sqrt ‖NumberField.discr K‖₊) :=
          by gcongr
      _ = ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
          rw [one_mul, ← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]

  have hs_vol_ge :
      ENNReal.ofReal ((B_arch / 2) ^ (Module.finrank ℚ K)) ≤ volume s_body := by
    dsimp only [s_body]
    rw [mixedEmbedding.convexBodyLT_volume]
    have hfac : (1 : ℝ≥0∞) ≤ ↑(mixedEmbedding.convexBodyLTFactor K) := by
      exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor K
    have hprod_eq :
        ((∏ w : InfinitePlace K, f_half w ^ w.mult : ℝ≥0) : ℝ≥0∞) =
          ENNReal.ofReal ((B_arch / 2) ^ (Module.finrank ℚ K)) := by
      dsimp only [f_half]
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_pow]
      rfl
    rw [hprod_eq]
    calc
      ENNReal.ofReal ((B_arch / 2) ^ (Module.finrank ℚ K))
        = 1 * ENNReal.ofReal ((B_arch / 2) ^ (Module.finrank ℚ K)) := (one_mul _).symm
      _ ≤ ↑(mixedEmbedding.convexBodyLTFactor K) *
            ENNReal.ofReal ((B_arch / 2) ^ (Module.finrank ℚ K)) :=
          by gcongr
  have hM_vol_lt :
      (M : ℝ≥0∞) * volume F_dom < ∑ c ∈ Box, volume (F_dom ∩ tile c) := by
    rw [← hvol_sum]
    have hdiscr_pos : 0 < Real.sqrt |(NumberField.discr K : ℝ)| :=
      Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)))
    have hlt_real :
        (M : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)| <
          (B_arch / 2) ^ (Module.finrank ℚ K) := by
      have hM_le : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M
      exact (mul_le_mul_of_nonneg_right hM_le hdiscr_pos.le).trans_lt hvol
    calc
      (M : ℝ≥0∞) * volume F_dom
        ≤ (M : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) :=
          by gcongr
      _ = ENNReal.ofReal ((M : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
      _ < ENNReal.ofReal ((B_arch / 2) ^ (Module.finrank ℚ K)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_real
      _ ≤ volume s_body := hs_vol_ge
  -- Extract `y₀ ∈ F_dom` hitting at least `M + 1` translates in `Box`
  obtain ⟨y₀, _, hcard_ge⟩ :=
    exists_mem_ge_card_of_mul_measure_lt_sum volume hF_meas Box tile htile_meas M hM_vol_lt
  let Hit := Box.filter fun c => y₀ ∈ tile c
  have hHit_ge : M + 1 ≤ Hit.card := hcard_ge
  have hHit_ne : Hit.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c₀, hc₀⟩ := hHit_ne
  let HitRest := Hit.erase c₀
  have hRest_ge : M ≤ HitRest.card := by
    have h1 : HitRest.card = Hit.card - 1 := Finset.card_erase_of_mem hc₀
    omega
  obtain ⟨Sub, hSub_sub, hSub_card⟩ := Finset.exists_subset_card_eq hRest_ge
  -- Map each `c ∈ Sub` to `α(c) - α(c₀) ∈ 𝓞 K`
  let intOf : (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ) → 𝓞 K :=
    fun c => ∑ i, c i • NumberField.RingOfIntegers.basis K i
  have hmixed_intOf : ∀ c, mixedEmbedding K ((intOf c : 𝓞 K) : K) = vecOf c := by
    intro c
    dsimp only [intOf, vecOf]
    push_cast
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbasis : mixedEmbedding K ((NumberField.RingOfIntegers.basis K i : 𝓞 K) : K) = b i := by
      dsimp only [b]
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, ← NumberField.integralBasis_apply K i]
      exact (mixedEmbedding.latticeBasis_apply K i).symm
    rw [map_zsmul, ← hbasis, ← Int.cast_smul_eq_zsmul ℝ]
  have hintOf_inj : Function.Injective intOf := by
    intro c₁ c₂ heq
    have hm := congrArg (fun a : 𝓞 K => mixedEmbedding K (a : K)) heq
    rw [hmixed_intOf, hmixed_intOf] at hm
    funext i
    have hr := congrArg (fun z => b.repr z i) hm
    have hv1 : b.repr (vecOf c₁) i = (c₁ i : ℝ) := by
      dsimp only [vecOf]; simp [map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
    have hv2 : b.repr (vecOf c₂) i = (c₂ i : ℝ) := by
      dsimp only [vecOf]; simp [map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [hv1, hv2] at hr
    exact_mod_cast hr
  let diffMap : (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ) → 𝓞 K :=
    fun c => intOf c - intOf c₀
  have hdiff_inj : Function.Injective diffMap :=
    fun c₁ c₂ h => hintOf_inj (sub_left_inj.mp h)
  let B_shell : Finset (𝓞 K) := Sub.image diffMap
  refine ⟨B_shell, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hdiff_inj, hSub_card]
  · intro α hα
    rcases Finset.mem_image.mp hα with ⟨c, hcSub, rfl⟩
    have hcErase : c ∈ HitRest := hSub_sub hcSub
    have hc_ne : c ≠ c₀ := (Finset.mem_erase.mp hcErase).1
    intro hzero
    exact hc_ne (hintOf_inj (sub_eq_zero.mp hzero))
  · intro α hα w
    have hα_ne : α ≠ 0 := by
      rcases Finset.mem_image.mp hα with ⟨c, hcSub, rfl⟩
      have hc_ne : c ≠ c₀ := (Finset.mem_erase.mp (hSub_sub hcSub)).1
      exact fun hz => hc_ne (hintOf_inj (sub_eq_zero.mp hz))
    have hw_all : ∀ w' : InfinitePlace K, w' (α : K) ≤ B_arch := by
      intro w'
      rcases Finset.mem_image.mp hα with ⟨c, hcSub, rfl⟩
      have hcHit : c ∈ Hit := Finset.mem_of_mem_erase (hSub_sub hcSub)
      have hy_c : vecOf c + y₀ ∈ s_body := (Finset.mem_filter.mp hcHit).2
      have hy_c0 : vecOf c₀ + y₀ ∈ s_body := (Finset.mem_filter.mp hc₀).2
      -- Compare via `normAtPlace w'`
      have hnorm_lt : ∀ z ∈ s_body, mixedEmbedding.normAtPlace w' z < B_arch / 2 := by
        intro z hz
        by_cases hreal : w'.IsReal
        · have h1 := hz.1 ⟨w', hreal⟩ (Set.mem_univ _)
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h1
          rwa [mixedEmbedding.normAtPlace_apply_of_isReal hreal]
        · have hcomp : w'.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hreal
          have h1 := hz.2 ⟨w', hcomp⟩ (Set.mem_univ _)
          rw [Metric.mem_ball, dist_zero_right] at h1
          rwa [mixedEmbedding.normAtPlace_apply_of_isComplex hcomp]
      have h1 := hnorm_lt _ hy_c
      have h2 := hnorm_lt _ hy_c0
      have heq_vec :
          mixedEmbedding K (((diffMap c : 𝓞 K) : K)) =
            (vecOf c + y₀) + -(vecOf c₀ + y₀) := by
        dsimp only [diffMap]
        push_cast
        rw [map_sub, hmixed_intOf, hmixed_intOf]
        abel
      rw [← mixedEmbedding.normAtPlace_apply w' ((diffMap c : 𝓞 K) : K), heq_vec]
      calc
        mixedEmbedding.normAtPlace w' ((vecOf c + y₀) + -(vecOf c₀ + y₀))
          ≤ mixedEmbedding.normAtPlace w' (vecOf c + y₀) +
              mixedEmbedding.normAtPlace w' (-(vecOf c₀ + y₀)) :=
            mixedEmbedding.normAtPlace_add_le w' _ _
        _ = mixedEmbedding.normAtPlace w' (vecOf c + y₀) +
              mixedEmbedding.normAtPlace w' (vecOf c₀ + y₀) := by
            rw [mixedEmbedding.normAtPlace_neg]
        _ ≤ B_arch / 2 + B_arch / 2 := add_le_add h1.le h2.le
        _ = B_arch := by ring
    exact ⟨infinitePlace_lower_of_ringOfIntegers_le hα_ne hB1 hw_all w, hw_all w⟩

/-! ## Section 2: Explicit `B ^ (n + 1)` Bounded-Norm Integral Ideal Count -/

/-- For every number field `K` of degree `n = Module.finrank ℚ K` and every integer `k ≥ 1`,
any finite set `S : Finset (Ideal (𝓞 K))` of ideals of absolute norm `k` has cardinality at most
`k ^ n`, proved via Dedekind two-generation `J = Ideal.span {(k : 𝓞 K)} ⊔ Ideal.span {a}`. -/
lemma card_ideals_absNorm_eq_le {K : Type*} [Field K] [NumberField K]
    {k : ℕ} (hk : 1 ≤ k) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ J ∈ S, Ideal.absNorm J = k) :
    S.card ≤ k ^ (Module.finrank ℚ K) := by
  let I_k : Ideal (𝓞 K) := Ideal.span {(k : 𝓞 K)}
  have hk_ne : (k : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hIk_ne : I_k ≠ 0 := by
    dsimp only [I_k]
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact hk_ne
  have hIk_norm : Ideal.absNorm I_k = k ^ (Module.finrank ℚ K) := by
    dsimp only [I_k]
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  have hIk_pos : 0 < Ideal.absNorm I_k := by
    rw [hIk_norm]
    exact pow_pos (by omega) _
  have hIk_fin : Finite (𝓞 K ⧸ I_k) := (Ideal.absNorm_ne_zero_iff I_k).mp hIk_pos.ne'
  let _ : Fintype (𝓞 K ⧸ I_k) := Fintype.ofFinite (𝓞 K ⧸ I_k)
  have hcard_quot : Fintype.card (𝓞 K ⧸ I_k) = k ^ (Module.finrank ℚ K) := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply I_k, ← Ideal.absNorm_apply, hIk_norm]
  have hex_gen : ∀ J : {J // J ∈ S}, ∃ a : 𝓞 K, J.1 = I_k ⊔ Ideal.span {a} := by
    intro J
    have hle : I_k ≤ J.1 := by
      have h1 := Ideal.span_singleton_absNorm_le J.1
      rwa [hS J.1 J.2] at h1
    obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq hle hIk_ne
    exact ⟨a, ha.symm⟩
  choose gen hgen using hex_gen
  let φ : {J // J ∈ S} → (𝓞 K ⧸ I_k) := fun J => Ideal.Quotient.mk I_k (gen J)
  have hφ_inj : Function.Injective φ := by
    intro J₁ J₂ heq
    ext1
    rw [hgen J₁, hgen J₂]
    have hsub : gen J₁ - gen J₂ ∈ I_k := Ideal.Quotient.eq.mp heq
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rw [Ideal.span_singleton_le_iff_mem]
      have h1 : gen J₁ = (gen J₁ - gen J₂) + gen J₂ := by abel
      rw [h1]
      exact Submodule.add_mem_sup hsub (Ideal.mem_span_singleton_self (gen J₂))
    · refine sup_le le_sup_left ?_
      rw [Ideal.span_singleton_le_iff_mem]
      have h2 : gen J₂ = gen J₁ - (gen J₁ - gen J₂) := by abel
      rw [h2]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Ideal.mem_span_singleton_self (gen J₁)))
        (Submodule.mem_sup_left hsub)
  have hcard_le := Fintype.card_le_of_injective φ hφ_inj
  rwa [Fintype.card_coe, hcard_quot] at hcard_le

/-- Explicit polynomial bound `S.card ≤ B ^ (Module.finrank ℚ K + 1)` on any finite set
`S : Finset (Ideal (𝓞 K))` of nonzero integral ideals of norm at most `B` (`1 ≤ B`). -/
theorem card_nonzero_ideals_absNorm_le {K : Type*} [Field K] [NumberField K]
    {B : ℕ} (hB : 1 ≤ B) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ J ∈ S, 1 ≤ Ideal.absNorm J ∧ Ideal.absNorm J ≤ B) :
    S.card ≤ B ^ (Module.finrank ℚ K + 1) := by
  let n := Module.finrank ℚ K
  have hdecomp :
      S.card = ∑ k ∈ Finset.Icc 1 B, (S.filter fun J => Ideal.absNorm J = k).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext J
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro hJ
        exact ⟨Ideal.absNorm J, hS J hJ, hJ, rfl⟩
      · rintro ⟨_, _, hJ, _⟩
        exact hJ
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro J h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hdecomp]
  calc
    (∑ k ∈ Finset.Icc 1 B, (S.filter fun J => Ideal.absNorm J = k).card)
      ≤ ∑ k ∈ Finset.Icc 1 B, B ^ n := by
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hk1, hkB⟩ := Finset.mem_Icc.mp hk
        have hfk := card_ideals_absNorm_eq_le hk1
          (S.filter fun J => Ideal.absNorm J = k)
          (fun J hJ => (Finset.mem_filter.mp hJ).2)
        exact hfk.trans (Nat.pow_le_pow_left hkB n)
    _ = (Finset.Icc 1 B).card * B ^ n := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = B * B ^ n := by
        have hc : (Finset.Icc 1 B).card = B := by rw [Nat.card_Icc]; omega
        rw [hc]
    _ = B ^ (n + 1) := by
        rw [pow_succ']


/-! ## Section 3: Exact Finite-Place Valuation via `FractionalIdeal.count` & Adelic Fractional-Power Lattice Approximation -/

/-- For any nonzero ideal `I : Ideal (𝓞 K)` and height-one prime `v`, `FractionalIdeal.count K v I`
equals `(multiplicity v.asIdeal I : ℤ)`. -/
lemma fractionalIdeal_count_coe_eq_multiplicity {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) =
      (multiplicity v.asIdeal I : ℤ) := by
  rw [FractionalIdeal.count_coe K v hI]
  congr 1
  rw [Ideal.count_associates_factors_eq hI v.isPrime v.ne_bot]
  have hem := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hI
  rw [normalize_eq] at hem
  exact (multiplicity_eq_of_emultiplicity_eq_some hem).symm

/-- For every nonzero `z ∈ K` and finite place `v : FinitePlace K`,
`v z = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-FractionalIdeal.count K v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ z))`. -/
lemma finitePlace_eq_absNorm_zpow_neg_count {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {z : K} (hz : z ≠ 0) :
    v z =
      (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
        (-FractionalIdeal.count K v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ z)) := by
  obtain ⟨a, b, hb_mem, hz_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) z
  have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
  have hz_div : z = (a : K) / (b : K) := by
    simpa [RingOfIntegers.coe_eq_algebraMap] using hz_eq.symm
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hz
    rw [hz_div, ha0, RingOfIntegers.coe_eq_algebraMap, map_zero, zero_div]
  have hb_coe_ne : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb_ne
  have ha_coe_ne : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha_ne
  have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
  let m_a : ℕ := multiplicity v.maximalIdeal.asIdeal (Ideal.span {a})
  let m_b : ℕ := multiplicity v.maximalIdeal.asIdeal (Ideal.span {b})
  have hva : v (a : K) = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-(m_a : ℤ)) := by
    have hma := FinitePlace.apply_mul_absNorm_pow_eq_one v ha_ne
    rw [zpow_neg, zpow_natCast]
    apply mul_right_cancel₀ (pow_pos hN_pos m_a).ne'
    rw [inv_mul_cancel₀ (pow_pos hN_pos m_a).ne']
    exact hma
  have hvb : v (b : K) = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-(m_b : ℤ)) := by
    have hmb := FinitePlace.apply_mul_absNorm_pow_eq_one v hb_ne
    rw [zpow_neg, zpow_natCast]
    apply mul_right_cancel₀ (pow_pos hN_pos m_b).ne'
    rw [inv_mul_cancel₀ (pow_pos hN_pos m_b).ne']
    exact hmb
  have hspan_div :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ z =
        ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          (((Ideal.span {b} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
    rw [hz_div, map_div₀, div_eq_mul_inv]
    have hca : FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) =
        ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [RingOfIntegers.coe_eq_algebraMap, FractionalIdeal.coeIdeal_span_singleton]
    have hcb : FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) =
        ((Ideal.span {b} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [RingOfIntegers.coe_eq_algebraMap, FractionalIdeal.coeIdeal_span_singleton]
    rw [hca, hcb]
  have hIa_ne : (Ideal.span {a} : Ideal (𝓞 K)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact ha_ne
  have hIb_ne : (Ideal.span {b} : Ideal (𝓞 K)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact hb_ne
  have hcount :
      FractionalIdeal.count K v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ z) =
        (m_a : ℤ) - (m_b : ℤ) := by
    rw [hspan_div,
      FractionalIdeal.count_mul K v.maximalIdeal
        (FractionalIdeal.coeIdeal_ne_zero.mpr hIa_ne)
        (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hIb_ne)),
      FractionalIdeal.count_inv,
      fractionalIdeal_count_coe_eq_multiplicity v.maximalIdeal hIa_ne,
      fractionalIdeal_count_coe_eq_multiplicity v.maximalIdeal hIb_ne,
      sub_eq_add_neg]
  rw [hcount, hz_div, map_div₀, hva, hvb, ← zpow_sub₀ hN_pos.ne']
  congr 1
  ring

/-- Unit in `(FractionalIdeal (𝓞 K)⁰ K)ˣ` attached to a finite place `v : FinitePlace K`. -/
noncomputable def primeUnitIdeal {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  FractionalIdeal.mk0 K ⟨v.maximalIdeal.asIdeal,
    mem_nonZeroDivisors_iff_ne_zero.mpr v.maximalIdeal.ne_bot⟩

lemma primeUnitIdeal_coe {K : Type*} [Field K] [NumberField K] (v : FinitePlace K) :
    ((primeUnitIdeal v : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (v.maximalIdeal.asIdeal : FractionalIdeal (𝓞 K)⁰ K) :=
  rfl

lemma count_prod_primeUnitIdeal_zpow {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (e : FinitePlace K → ℤ) (v : FinitePlace K) :
    FractionalIdeal.count K v.maximalIdeal
      (((∏ u ∈ S, (primeUnitIdeal u) ^ (e u) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K)) =
      if v ∈ S then e v else 0 := by
  induction S using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, Units.val_one, FractionalIdeal.count_one (R := 𝓞 K)]
    simp
  | cons u T hu ih =>
    rw [Finset.prod_cons, Units.val_mul,
      FractionalIdeal.count_mul K v.maximalIdeal (Units.ne_zero _) (Units.ne_zero _),
      ih, Units.val_zpow_eq_zpow_val, primeUnitIdeal_coe, FractionalIdeal.count_zpow]
    by_cases hv : v = u
    · subst hv
      simp [hu, FractionalIdeal.count_self]
    · have hmax_ne : u.maximalIdeal ≠ v.maximalIdeal := fun h =>
        hv ((FinitePlace.mk_maximalIdeal v).symm.trans
          (h.symm ▸ FinitePlace.mk_maximalIdeal u))
      rw [FractionalIdeal.count_maximal_coprime K v.maximalIdeal hmax_ne, mul_zero, zero_add]
      simp [hv]

lemma absNorm_prod_primeUnitIdeal_zpow {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (e : FinitePlace K → ℤ) :
    ((FractionalIdeal.absNorm
      (((∏ u ∈ S, (primeUnitIdeal u) ^ (e u) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K)) : ℚ) : ℝ) =
      Real.exp (∑ u ∈ S, (e u : ℝ) * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) := by
  rw [Units.coe_prod, map_prod, Rat.cast_prod, Real.exp_sum]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Units.val_zpow_eq_zpow_val, primeUnitIdeal_coe, map_zpow₀,
    FractionalIdeal.coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast]
  have hN_pos : (0 : ℝ) < (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm u.maximalIdeal))
  rw [mul_comm (e u : ℝ), Real.exp_mul, Real.exp_log hN_pos, Real.rpow_intCast]

/-- Product-Formula total log-variation identity for any nonzero `y ∈ K`:
`(∑ w : InfinitePlace K, w.mult * |log (w y)|) + (∑ v ∈ S, |ord_v(y)| * log N(v)) = 2 * logHeight₁ y`
whenever `S` contains all finite places with `v y ≠ 1`. -/
lemma sum_abs_log_places_eq_two_mul_logHeight₁ {K : Type*} [Field K] [NumberField K]
    {y : K} (hy : y ≠ 0) (S : Finset (FinitePlace K))
    (hS : ∀ v : FinitePlace K, v y ≠ 1 → v ∈ S) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)|) +
      (∑ v ∈ S, |Real.log (v y)|) = 2 * Height.logHeight₁ y := by
  have hpf_prod := NumberField.prod_abs_eq_one hy
  have hfin_supp : (fun v : FinitePlace K => v y).mulSupport ⊆ (S : Set (FinitePlace K)) :=
    fun v hv => hS v hv
  have hfinprod_eq : (∏ᶠ v : FinitePlace K, v y) = ∏ v ∈ S, v y :=
    finprod_eq_prod_of_mulSupport_subset _ hfin_supp
  rw [hfinprod_eq] at hpf_prod
  have hw_pos : ∀ w : InfinitePlace K, 0 < w y := fun w => InfinitePlace.pos_iff.mpr hy
  have hv_pos : ∀ v : FinitePlace K, 0 < v y := fun v => FinitePlace.pos_iff.mpr hy
  have hprod_inf_pos : 0 < ∏ w : InfinitePlace K, w y ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hw_pos w) _
  have hprod_fin_pos : 0 < ∏ v ∈ S, v y := Finset.prod_pos fun v _ => hv_pos v
  have hlog_pf :
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) +
        (∑ v ∈ S, Real.log (v y)) = 0 := by
    have h1 := congrArg Real.log hpf_prod
    rw [Real.log_one, Real.log_mul hprod_inf_pos.ne' hprod_fin_pos.ne',
      Real.log_prod (fun w _ => (pow_pos (hw_pos w) _).ne'),
      Real.log_prod (fun v _ => (hv_pos v).ne')] at h1
    simpa [Real.log_pow] using h1
  have hposLog_id : ∀ u : ℝ, 0 < u → |Real.log u| + Real.log u = 2 * Real.posLog u := by
    intro u hu
    rw [Real.posLog_eq_log_max_one hu.le]
    by_cases h1 : 1 ≤ u
    · rw [max_eq_right h1, abs_of_nonneg (Real.log_nonneg h1)]
      ring
    · push Not at h1
      rw [max_eq_left h1.le, Real.log_one, abs_of_nonpos (Real.log_nonpos hu.le h1.le)]
      ring
  have hLH :
      Height.logHeight₁ y =
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w y)) +
          (∑ v ∈ S, Real.posLog (v y)) := by
    rw [NumberField.logHeight₁_eq y]
    congr 1
    refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
    rw [Function.mem_support] at hv
    apply hS v
    intro hv1
    apply hv
    rw [hv1, Real.posLog_one]
  have hinf_two :
      (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)|) +
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) =
        2 * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w y) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hid := hposLog_id (w y) (hw_pos w)
    linarith [congrArg ((w.mult : ℝ) * ·) hid]
  have hfin_two :
      (∑ v ∈ S, |Real.log (v y)|) + (∑ v ∈ S, Real.log (v y)) =
        2 * ∑ v ∈ S, Real.posLog (v y) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => hposLog_id (v y) (hv_pos v)
  linarith [hlog_pf, hLH, hinf_two, hfin_two]

/-- **Adelic Minkowski Fractional-Power Lattice Approximation Theorem**:
For every number field `K` of degree `n = Module.finrank ℚ K`, every `x ∈ K \ {0, 1}` with
`y = abcInvolution x` (`1 ≤ Height.logHeight₁ y`), and every radical bound `16 ≤ R_0` with
`logarithmicRadical x ≤ R_0`, there exist:
* an active finite-place valuation set `P_y : Finset (FinitePlace K)` (`∀ v, 1 < v x → v ∉ P_y`,
  `P_y.card ≤ 3 * n * R_0 / log R_0`), integer valuations `ord_y : FinitePlace K → ℤ`,
* a positive integer step denominator `A : ℕ` (`Height.logHeight₁ y ≤ A * R_0` and
  `A ≤ 5 * Height.logHeight₁ y`),
* rounded exponent vectors `f : ℕ → FinitePlace K → ℤ` and rounding errors
  `p_err : ℕ → FinitePlace K → ℝ` (`f j v = ord_y v * (j / A) + p_err j v`,
  `-1 / 2 < p_err j v ∧ p_err j v ≤ 1 / 2`),
* nonzero field elements `Γ : ℕ → K`, integral remainder ideals `𝔟 : ℕ → Ideal (𝓞 K)`, and
  archimedean slack profiles `δ_arch : ℕ → InfinitePlace K → ℝ`
such that for every `j : ℕ`:
1. `Γ j ≠ 0`, `1 ≤ Ideal.absNorm (𝔟 j)`, and
   `Ideal.absNorm (𝔟 j) ≤ Nat.floor ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)|)`;
2. for every `w : InfinitePlace K`,
   `0 < δ_arch j w ∧ δ_arch j w ≤ (n : ℝ) * Real.log 3 + (1 / 2) * Real.log |(NumberField.discr K : ℝ)|`,
   and
   `Real.log (w (Γ j)) = Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
     ((j : ℝ) / (A : ℝ)) * Real.log (w y) +
     (∑ u ∈ P_y, p_err j u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / (n : ℝ) -
     δ_arch j w / (w.mult : ℝ)`;
3. whenever `𝔟 j₁ = 𝔟 j₂`, the ratio `ϖ = Γ j₁ / Γ j₂` satisfies `v ϖ = 1` for every `v ∉ P_y`
   and `v ϖ = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-(f j₁ v - f j₂ v))` for every
   `v ∈ P_y`. -/
theorem exists_fractional_power_lattice_approx {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hHy1 : 1 ≤ Height.logHeight₁ (abcInvolution x))
    {R_0 : ℝ} (hR0 : 16 ≤ R_0) (hR_rad : logarithmicRadical x ≤ R_0) :
    let y : K := abcInvolution x
    let n : ℕ := Module.finrank ℚ K
    ∃ (P_y : Finset (FinitePlace K)) (ord_y : FinitePlace K → ℤ) (A : ℕ)
      (f : ℕ → FinitePlace K → ℤ) (p_err : ℕ → FinitePlace K → ℝ)
      (Γ : ℕ → K) (𝔟 : ℕ → Ideal (𝓞 K)) (δ_arch : ℕ → InfinitePlace K → ℝ),
      0 < A ∧
      (∀ v : FinitePlace K, (1 : ℝ) < v x → v ∉ P_y) ∧
      (∀ v : FinitePlace K, v ∉ P_y → v y = 1) ∧
      (∀ v ∈ P_y, v y = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-ord_y v)) ∧
      (P_y.card : ℝ) ≤ 3 * (n : ℝ) * R_0 / Real.log R_0 ∧
      (∑ u ∈ P_y, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) ≤ (n : ℝ) * R_0 ∧
      (∑ u ∈ P_y, ((ord_y u).natAbs : ℝ) * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) +
        (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)|) =
          2 * Height.logHeight₁ y ∧
      Height.logHeight₁ y ≤ (A : ℝ) * R_0 ∧
      (A : ℝ) ≤ 5 * Height.logHeight₁ y ∧
      (∀ j : ℕ, ∀ u ∈ P_y,
        (f j u : ℝ) = (ord_y u : ℝ) * ((j : ℝ) / (A : ℝ)) + p_err j u ∧
          -1 / 2 < p_err j u ∧ p_err j u ≤ 1 / 2) ∧
      (∀ j : ℕ, Γ j ≠ 0) ∧
      (∀ j : ℕ,
        1 ≤ Ideal.absNorm (𝔟 j) ∧
          Ideal.absNorm (𝔟 j) ≤
            Nat.floor ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)|)) ∧
      (∀ (j : ℕ) (w : InfinitePlace K),
        0 < δ_arch j w ∧
          δ_arch j w ≤
            (n : ℝ) * Real.log 3 + (1 / 2) * Real.log |(NumberField.discr K : ℝ)| ∧
          Real.log (w (Γ j)) =
            Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
              ((j : ℝ) / (A : ℝ)) * Real.log (w y) +
              (∑ u ∈ P_y, p_err j u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) /
                (n : ℝ) -
              δ_arch j w / (w.mult : ℝ)) ∧
      (∀ j₁ j₂ : ℕ, 𝔟 j₁ = 𝔟 j₂ →
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (Γ j₁ / Γ j₂) =
          ((∏ u ∈ P_y, (primeUnitIdeal u) ^ (f j₁ u - f j₂ u) :
            (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ∧
        (∀ v : FinitePlace K, v ∉ P_y → v (Γ j₁ / Γ j₂) = 1) ∧
        (∀ v ∈ P_y,
          v (Γ j₁ / Γ j₂) =
            (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-(f j₁ v - f j₂ v)))) := by
  intro y n
  have hy0 : y ≠ 0 := abcInvolution_ne_zero hx0 hx1
  have hn_pos : 0 < n := finrank_rat_pos K
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  let ord_y : FinitePlace K → ℤ :=
    fun v => FractionalIdeal.count K v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ y)
  have hvy_eq : ∀ v : FinitePlace K,
      v y = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-ord_y v) :=
    fun v => finitePlace_eq_absNorm_zpow_neg_count v hy0
  let P_y : Finset (FinitePlace K) :=
    (abcFinSupport x hx0 hx1).filter fun v => ord_y v ≠ 0
  have hvy_ne_iff : ∀ v : FinitePlace K, v y ≠ 1 ↔ v ∈ P_y := by
    intro v
    have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    constructor
    · intro hne
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [← abcFinSupport_abcInvolution_eq hx0 hx1, mem_abcFinSupport_iff]
        exact Or.inl hne
      · intro h0
        apply hne
        rw [hvy_eq v, h0, neg_zero, zpow_zero]
    · intro hv h1
      have hne0 := (Finset.mem_filter.mp hv).2
      rw [hvy_eq v] at h1
      have hz0 := (zpow_eq_one_iff_right₀ (zero_le_one.trans hgt.le) hgt.ne').mp h1
      exact hne0 (neg_eq_zero.mp hz0)
  have hvx_not_mem : ∀ v : FinitePlace K, (1 : ℝ) < v x → v ∉ P_y := by
    intro v hvx hm
    have hv1 : v (1 : K) = 1 := map_one v
    have hle1 : v x ≤ max (v (x - 1)) 1 := by
      have h := FinitePlace.add_le v (x - 1) 1
      rwa [sub_add_cancel, hv1] at h
    have hvx_le : v x ≤ v (x - 1) := by
      rcases le_max_iff.mp hle1 with h | h
      · exact h
      · linarith
    have hvsub_le : v (x - 1) ≤ v x := by
      have h := FinitePlace.add_le v x (-1)
      rw [← sub_eq_add_neg, map_neg_eq_map, hv1] at h
      exact h.trans (max_eq_left hvx.le).le
    have hvy1 : v y = 1 := by
      dsimp only [y, abcInvolution]
      rw [map_div₀, le_antisymm hvsub_le hvx_le, div_self (zero_lt_one.trans hvx).ne']
    exact (hvy_ne_iff v).mpr hm hvy1
  have hsum_Py_le :
      (∑ u ∈ P_y, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) ≤ (n : ℝ) * R_0 := by
    calc
      (∑ u ∈ P_y, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ))
        ≤ ∑ u ∈ abcFinSupport x hx0 hx1,
            Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => ?_
          have h1 : (1 : ℝ) ≤ (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) := by
            exact_mod_cast
              (NumberField.HeightOneSpectrum.one_lt_absNorm u.maximalIdeal).le
          exact Real.log_nonneg h1
      _ = (n : ℝ) * logarithmicRadical x := (finrank_mul_logarithmicRadical_eq hx0 hx1).symm
      _ ≤ (n : ℝ) * R_0 := mul_le_mul_of_nonneg_left hR_rad hn_rpos.le
  have hcard_Py : (P_y.card : ℝ) ≤ 3 * (n : ℝ) * R_0 / Real.log R_0 :=
    card_finset_finitePlace_le P_y hR0 hsum_Py_le
  have htot_var :
      (∑ u ∈ P_y, ((ord_y u).natAbs : ℝ) *
          Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) +
        (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)|) =
          2 * Height.logHeight₁ y := by
    have h1 := sum_abs_log_places_eq_two_mul_logHeight₁ hy0 P_y fun v hv => (hvy_ne_iff v).mp hv
    have hfin_eq :
        (∑ u ∈ P_y, |Real.log (u y)|) =
          ∑ u ∈ P_y, ((ord_y u).natAbs : ℝ) *
            Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hgt : (1 : ℝ) < (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm u.maximalIdeal
      rw [hvy_eq u, Real.log_zpow, abs_mul,
        abs_of_nonneg (Real.log_nonneg hgt.le), Int.cast_neg, abs_neg,
        ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    linarith
  -- Product formula on `y`: `∑ w, w.mult * log (w y) = ∑ u ∈ P_y, ord_y u * log N(u)`
  have hpf_y :
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) =
        ∑ u ∈ P_y, (ord_y u : ℝ) * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) := by
    have hpf_prod := NumberField.prod_abs_eq_one hy0
    have hfinprod_eq : (∏ᶠ v : FinitePlace K, v y) = ∏ v ∈ P_y, v y :=
      finprod_eq_prod_of_mulSupport_subset _ fun v hv => (hvy_ne_iff v).mp hv
    rw [hfinprod_eq] at hpf_prod
    have hw_pos : ∀ w : InfinitePlace K, 0 < w y := fun w => InfinitePlace.pos_iff.mpr hy0
    have hv_pos : ∀ v : FinitePlace K, 0 < v y := fun v => FinitePlace.pos_iff.mpr hy0
    have h1 := congrArg Real.log hpf_prod
    rw [Real.log_one,
      Real.log_mul
        (Finset.prod_pos fun w _ => pow_pos (hw_pos w) _).ne'
        (Finset.prod_pos fun v _ => hv_pos v).ne',
      Real.log_prod (fun w _ => (pow_pos (hw_pos w) _).ne'),
      Real.log_prod (fun v _ => (hv_pos v).ne')] at h1
    have h2 :
        (∑ u ∈ P_y, Real.log (u y)) =
          -(∑ u ∈ P_y, (ord_y u : ℝ) * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hvy_eq u, Real.log_zpow, Int.cast_neg, neg_mul]
    have hinf_rw :
        (∑ w : InfinitePlace K, Real.log (w y ^ w.mult)) =
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y) :=
      Finset.sum_congr rfl fun w _ => Real.log_pow _ _
    linarith
  -- Step denominator `A = max 1 ⌈2 * logHeight₁ y / log 2⌉₊`
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hm : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      calc
        (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
          ≤ Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; norm_num
    linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  let A : ℕ := max 1 (Nat.ceil (2 * Height.logHeight₁ y / Real.log 2))
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA_rpos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
  have hA_lower : Height.logHeight₁ y ≤ (A : ℝ) * R_0 := by
    have hceil : 2 * Height.logHeight₁ y / Real.log 2 ≤ (A : ℝ) := by
      have h1 : (Nat.ceil (2 * Height.logHeight₁ y / Real.log 2) : ℝ) ≤ (A : ℝ) := by
        exact_mod_cast le_max_right 1 _
      exact (Nat.le_ceil _).trans h1
    have hlog2_le : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : 2 * Height.logHeight₁ y ≤ (A : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp hceil
    calc
      Height.logHeight₁ y ≤ 2 * Height.logHeight₁ y := by linarith
      _ ≤ (A : ℝ) * Real.log 2 := h1
      _ ≤ (A : ℝ) * R_0 := mul_le_mul_of_nonneg_left (by linarith) hA_rpos.le
  have hA_upper : (A : ℝ) ≤ 5 * Height.logHeight₁ y := by
    have hdiv_ge1 : (1 : ℝ) ≤ 2 * Height.logHeight₁ y / Real.log 2 := by
      rw [one_le_div hlog2_pos]
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      linarith
    have hceil_ge1 : 1 ≤ Nat.ceil (2 * Height.logHeight₁ y / Real.log 2) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (zero_lt_one.trans_le hdiv_ge1)).ne'
    have hA_eq : A = Nat.ceil (2 * Height.logHeight₁ y / Real.log 2) := max_eq_right hceil_ge1
    have hlt := (Nat.ceil_lt_add_one (zero_le_one.trans hdiv_ge1)).le
    rw [← hA_eq] at hlt
    have h4 : 2 * Height.logHeight₁ y / Real.log 2 ≤ 4 * Height.logHeight₁ y := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    linarith
  -- Rounded exponent vector `f` and error `p_err`
  let f : ℕ → FinitePlace K → ℤ :=
    fun j u => ⌊(ord_y u : ℝ) * ((j : ℝ) / (A : ℝ)) + 1 / 2⌋
  let p_err : ℕ → FinitePlace K → ℝ :=
    fun j u => (f j u : ℝ) - (ord_y u : ℝ) * ((j : ℝ) / (A : ℝ))
  have hfp_bounds :
      ∀ (j : ℕ) (u : FinitePlace K),
        (f j u : ℝ) = (ord_y u : ℝ) * ((j : ℝ) / (A : ℝ)) + p_err j u ∧
          -1 / 2 < p_err j u ∧ p_err j u ≤ 1 / 2 := by
    intro j u
    refine ⟨by dsimp only [p_err]; ring, ?_, ?_⟩
    · dsimp only [p_err, f]
      linarith [Int.lt_floor_add_one ((ord_y u : ℝ) * ((j : ℝ) / (A : ℝ)) + 1 / 2)]
    · dsimp only [p_err, f]
      linarith [Int.floor_le ((ord_y u : ℝ) * ((j : ℝ) / (A : ℝ)) + 1 / 2)]
  -- Construct `Γ j` and `𝔟 j` for every `j : ℕ` via Minkowski's theorem on `ℑ_j`
  let ℑ : ℕ → (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    fun j => ∏ u ∈ P_y, (primeUnitIdeal u) ^ (f j u)
  let σ : ℕ → ℝ :=
    fun j => ∑ u ∈ P_y, p_err j u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)
  have hdiscr_abs_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]
    exact_mod_cast h1
  have hdiscr_pos : 0 < |(NumberField.discr K : ℝ)| := zero_lt_one.trans_le hdiscr_abs_ge1
  let rad_real : ℕ → InfinitePlace K → ℝ :=
    fun j w =>
      Real.exp
        (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
          ((j : ℝ) / (A : ℝ)) * Real.log (w y) + σ j / (n : ℝ))
  let rad_nn : ℕ → InfinitePlace K → ℝ≥0 :=
    fun j w => ⟨rad_real j w, (Real.exp_pos _).le⟩
  have hrad_prod :
      ∀ j : ℕ,
        (∏ w : InfinitePlace K, (rad_real j w) ^ w.mult) =
          (3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm ((ℑ j : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) := by
    intro j
    have hprod_exp :
        (∏ w : InfinitePlace K, (rad_real j w) ^ w.mult) =
          Real.exp
            (∑ w : InfinitePlace K,
              (w.mult : ℝ) *
                (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
                  ((j : ℝ) / (A : ℝ)) * Real.log (w y) + σ j / (n : ℝ))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      dsimp only [rad_real]
      rw [← Real.exp_nat_mul]
    rw [hprod_exp]
    have hsum_mult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (n : ℝ) := by
      exact_mod_cast (InfinitePlace.sum_mult_eq (K := K))
    have hsum_lin :
        (∑ w : InfinitePlace K,
          (w.mult : ℝ) *
            (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
              ((j : ℝ) / (A : ℝ)) * Real.log (w y) + σ j / (n : ℝ))) =
          (n : ℝ) * Real.log 3 + (1 / 2) * Real.log |(NumberField.discr K : ℝ)| +
            (((j : ℝ) / (A : ℝ)) *
              (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) + σ j) := by
      have hexpand :
          ∀ w : InfinitePlace K,
            (w.mult : ℝ) *
              (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
                ((j : ℝ) / (A : ℝ)) * Real.log (w y) + σ j / (n : ℝ)) =
            (w.mult : ℝ) * (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
              σ j / (n : ℝ)) +
              ((j : ℝ) / (A : ℝ)) * ((w.mult : ℝ) * Real.log (w y)) := fun _ => by ring
      simp_rw [hexpand]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_mult]
      field_simp [hn_rpos.ne']
      ring
    have hpf_f :
        ((j : ℝ) / (A : ℝ)) * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) + σ j =
          ∑ u ∈ P_y, (f j u : ℝ) * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) := by
      rw [hpf_y, Finset.mul_sum]
      dsimp only [σ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [(hfp_bounds j u).1]
      ring
    rw [hsum_lin, hpf_f, Real.exp_add, Real.exp_add]
    have h3 : Real.exp ((n : ℝ) * Real.log 3) = (3 : ℝ) ^ n := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hD : Real.exp ((1 / 2) * Real.log |(NumberField.discr K : ℝ)|) =
        Real.sqrt |(NumberField.discr K : ℝ)| := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiscr_pos]
      ring_nf
    rw [h3, hD, absNorm_prod_primeUnitIdeal_zpow]
  have hmink_lt :
      ∀ j : ℕ,
        mixedEmbedding.minkowskiBound K (ℑ j) <
          volume (mixedEmbedding.convexBodyLT K (rad_nn j)) := by
    intro j
    have hId_pos :
        0 < ((FractionalIdeal.absNorm ((ℑ j : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) := by
      rw [absNorm_prod_primeUnitIdeal_zpow]
      exact Real.exp_pos _
    have hlhs_le :
        mixedEmbedding.minkowskiBound K (ℑ j) ≤
          ENNReal.ofReal
            ((2 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
              ((FractionalIdeal.absNorm ((ℑ j : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
                FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)) := by
      dsimp only [mixedEmbedding.minkowskiBound]
      rw [mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
        mixedEmbedding.volume_fundamentalDomain_latticeBasis]
      have hfin_dim : Module.finrank ℝ (mixedEmbedding.mixedSpace K) = n :=
        mixedEmbedding.finrank K
      -- Verify via `ENNReal.ofReal`
      have hinv_le : ((2 : ℝ≥0∞)⁻¹ ^ nrComplexPlaces K) ≤ 1 :=
        pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
      have hsq :
          (↑(NNReal.sqrt ‖NumberField.discr K‖₊) : ℝ≥0∞) =
            ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
      have hpow2 : ((2 : ℝ≥0∞) ^ Module.finrank ℝ (mixedEmbedding.mixedSpace K)) =
          ENNReal.ofReal ((2 : ℝ) ^ n) := by
        rw [hfin_dim, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      calc
        ENNReal.ofReal ↑(FractionalIdeal.absNorm (ℑ j).1) *
            ((2 : ℝ≥0∞)⁻¹ ^ nrComplexPlaces K * ↑(NNReal.sqrt ‖NumberField.discr K‖₊)) *
            (2 : ℝ≥0∞) ^ Module.finrank ℝ (mixedEmbedding.mixedSpace K)
          ≤ ENNReal.ofReal ↑(FractionalIdeal.absNorm (ℑ j).1) *
              (1 * ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|)) *
              ENNReal.ofReal ((2 : ℝ) ^ n) := by
            rw [hsq, hpow2]
            gcongr
        _ = ENNReal.ofReal
              ((2 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm (ℑ j).1 : ℚ) : ℝ)) := by
            rw [one_mul, ← ENNReal.ofReal_mul hId_pos.le,
              ← ENNReal.ofReal_mul (mul_nonneg hId_pos.le (Real.sqrt_nonneg _))]
            congr 1
            ring
    have hrhs_ge :
        ENNReal.ofReal
          ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm (ℑ j).1 : ℚ) : ℝ)) ≤
          volume (mixedEmbedding.convexBodyLT K (rad_nn j)) := by
      rw [mixedEmbedding.convexBodyLT_volume]
      have hfac : (1 : ℝ≥0∞) ≤ ↑(mixedEmbedding.convexBodyLTFactor K) := by
        exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor K
      have hprod_nn :
          ((∏ w : InfinitePlace K, (rad_nn j w) ^ w.mult : ℝ≥0) : ℝ≥0∞) =
            ENNReal.ofReal
              ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm (ℑ j).1 : ℚ) : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        congr 1
        push_cast
        exact hrad_prod j
      rw [hprod_nn]
      calc
        ENNReal.ofReal
            ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
              ((FractionalIdeal.absNorm (ℑ j).1 : ℚ) : ℝ))
          = 1 * ENNReal.ofReal
              ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                ((FractionalIdeal.absNorm (ℑ j).1 : ℚ) : ℝ)) := (one_mul _).symm
        _ ≤ ↑(mixedEmbedding.convexBodyLTFactor K) *
              ENNReal.ofReal
                ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
                  ((FractionalIdeal.absNorm (ℑ j).1 : ℚ) : ℝ)) := by
            gcongr
    have h2lt3 : (2 : ℝ) ^ n < (3 : ℝ) ^ n :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) hn_pos.ne'
    have hstrict :
        (2 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm (ℑ j).1 : ℚ) : ℝ) <
          (3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm (ℑ j).1 : ℚ) : ℝ) := by
      have hpos : 0 < Real.sqrt |(NumberField.discr K : ℝ)| *
          ((FractionalIdeal.absNorm (ℑ j).1 : ℚ) : ℝ) :=
        mul_pos (Real.sqrt_pos.mpr hdiscr_pos) hId_pos
      nlinarith
    exact (hlhs_le.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict)).trans_le hrhs_ge
  have hex_Γ :
      ∀ j : ℕ, ∃ a ∈ ((ℑ j : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K),
        a ≠ 0 ∧ ∀ w : InfinitePlace K, w a < rad_real j w := by
    intro j
    obtain ⟨a, ha, hnz, hlt⟩ :=
      mixedEmbedding.exists_ne_zero_mem_ideal_lt K (ℑ j) (hmink_lt j)
    exact ⟨a, ha, hnz, fun w => hlt w⟩
  choose Γ hΓ_mem hΓ_ne hΓ_lt using hex_Γ
  -- Extract the remainder integral ideal `𝔟 j : Ideal (𝓞 K)` with `(𝔟 j : FractionalIdeal) = (Γ j) * (ℑ j)⁻¹`
  have hex_𝔟 :
      ∀ j : ℕ, ∃ B_id : Ideal (𝓞 K),
        (B_id : FractionalIdeal (𝓞 K)⁰ K) =
          FractionalIdeal.spanSingleton (𝓞 K)⁰ (Γ j) * ((ℑ j)⁻¹).1 := by
    intro j
    have hspan_le : FractionalIdeal.spanSingleton (𝓞 K)⁰ (Γ j) ≤ (ℑ j).1 :=
      FractionalIdeal.spanSingleton_le_iff_mem.mpr (hΓ_mem j)
    have hmul_le :
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (Γ j) * ((ℑ j)⁻¹).1 ≤ 1 := by
      calc
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (Γ j) * ((ℑ j)⁻¹).1
          ≤ (ℑ j).1 * ((ℑ j)⁻¹).1 :=
            FractionalIdeal.mul_le.mpr fun _ ha _ hb =>
              FractionalIdeal.mul_mem_mul (hspan_le ha) hb
        _ = ((ℑ j * (ℑ j)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := rfl
        _ = 1 := by rw [mul_inv_cancel, Units.val_one]
    obtain ⟨B_id, hB_eq⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hmul_le
    exact ⟨B_id, hB_eq⟩
  choose 𝔟 h𝔟_eq using hex_𝔟
  have h𝔟_norm :
      ∀ j : ℕ,
        1 ≤ Ideal.absNorm (𝔟 j) ∧
          (Ideal.absNorm (𝔟 j) : ℝ) <
            (3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| := by
    intro j
    have hB_ne : 𝔟 j ≠ 0 := by
      intro h0
      have hc : ((𝔟 j : FractionalIdeal (𝓞 K)⁰ K)) = 0 := by
        rw [h0, Submodule.zero_eq_bot, FractionalIdeal.coeIdeal_bot]
      rw [h𝔟_eq j] at hc
      have hsp_ne : FractionalIdeal.spanSingleton (𝓞 K)⁰ (Γ j) ≠ 0 :=
        FractionalIdeal.spanSingleton_ne_zero_iff.mpr (hΓ_ne j)
      exact mul_ne_zero hsp_ne (Units.ne_zero (ℑ j)⁻¹) hc
    have h1 : 1 ≤ Ideal.absNorm (𝔟 j) :=
      Nat.one_le_iff_ne_zero.mpr ((Ideal.absNorm_eq_zero_iff.not.mpr hB_ne))
    have hId_pos : 0 < ((FractionalIdeal.absNorm (ℑ j).1 : ℚ) : ℝ) := by
      rw [absNorm_prod_primeUnitIdeal_zpow]
      exact Real.exp_pos _
    have hnorm_id :
        (Ideal.absNorm (𝔟 j) : ℝ) * ((FractionalIdeal.absNorm (ℑ j).1 : ℚ) : ℝ) =
          ∏ w : InfinitePlace K, w (Γ j) ^ w.mult := by
      have hmul_id :
          ((𝔟 j : FractionalIdeal (𝓞 K)⁰ K)) * (ℑ j).1 =
            FractionalIdeal.spanSingleton (𝓞 K)⁰ (Γ j) := by
        rw [h𝔟_eq j, mul_assoc]
        have hinv : ((ℑ j)⁻¹).1 * (ℑ j).1 = 1 := by
          change (((ℑ j)⁻¹ * ℑ j : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = 1
          rw [inv_mul_cancel, Units.val_one]
        rw [hinv, mul_one]
      have hq := congrArg FractionalIdeal.absNorm hmul_id
      rw [map_mul, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.absNorm_span_singleton] at hq
      have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
      push_cast at hr
      rw [hr]
      have hprod := InfinitePlace.prod_eq_abs_norm (Γ j)
      exact_mod_cast hprod.symm
    have hprod_lt :
        (∏ w : InfinitePlace K, w (Γ j) ^ w.mult) <
          (3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| *
            ((FractionalIdeal.absNorm (ℑ j).1 : ℚ) : ℝ) := by
      rw [← hrad_prod j]
      have hpos_lhs : 0 < ∏ w : InfinitePlace K, w (Γ j) ^ w.mult :=
        Finset.prod_pos fun w _ => pow_pos (InfinitePlace.pos_iff.mpr (hΓ_ne j)) _
      have hpos_rhs : 0 < ∏ w : InfinitePlace K, (rad_real j w) ^ w.mult :=
        Finset.prod_pos fun w _ => pow_pos (Real.exp_pos _) _
      rw [← Real.exp_log hpos_lhs, ← Real.exp_log hpos_rhs]
      apply Real.exp_lt_exp.mpr
      rw [Real.log_prod (fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr (hΓ_ne j)) _).ne'),
        Real.log_prod (fun w _ => (pow_pos (Real.exp_pos _) _).ne')]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w _ =>
        Real.log_lt_log (pow_pos (InfinitePlace.pos_iff.mpr (hΓ_ne j)) _)
          (pow_lt_pow_left₀ (hΓ_lt j w) (apply_nonneg w _) w.mult_ne_zero)
    rw [← hnorm_id] at hprod_lt
    exact ⟨h1, lt_of_mul_lt_mul_right hprod_lt hId_pos.le⟩
  -- Archimedean slack `δ_arch j w`
  let δ_arch : ℕ → InfinitePlace K → ℝ :=
    fun j w => (w.mult : ℝ) * (Real.log (rad_real j w) - Real.log (w (Γ j)))
  refine ⟨P_y, ord_y, A, f, p_err, Γ, 𝔟, δ_arch,
    hA_pos, hvx_not_mem,
    fun v hv => by_contra fun hne => hv ((hvy_ne_iff v).mp hne),
    fun v _ => hvy_eq v,
    hcard_Py, hsum_Py_le, htot_var, hA_lower, hA_upper,
    fun j u _ => hfp_bounds j u, hΓ_ne, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨h1, hlt⟩ := h𝔟_norm j
    exact ⟨h1, Nat.le_floor hlt.le⟩
  · intro j w
    have hwΓ_pos : 0 < w (Γ j) := InfinitePlace.pos_iff.mpr (hΓ_ne j)
    have hrad_pos : 0 < rad_real j w := Real.exp_pos _
    have hmult_pos : (0 : ℝ) < (w.mult : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero w.mult_ne_zero)
    have hδ_pos : ∀ w' : InfinitePlace K, 0 < δ_arch j w' := by
      intro w'
      dsimp only [δ_arch]
      exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero w'.mult_ne_zero))
        (sub_pos.mpr (Real.log_lt_log (InfinitePlace.pos_iff.mpr (hΓ_ne j)) (hΓ_lt j w')))
    have hsum_δ :
        (∑ w' : InfinitePlace K, δ_arch j w') ≤
          (n : ℝ) * Real.log 3 + (1 / 2) * Real.log |(NumberField.discr K : ℝ)| := by
      have hsum_eq :
          (∑ w' : InfinitePlace K, δ_arch j w') =
            Real.log (∏ w' : InfinitePlace K, (rad_real j w') ^ w'.mult) -
              Real.log (∏ w' : InfinitePlace K, w' (Γ j) ^ w'.mult) := by
        rw [Real.log_prod (fun w' _ => (pow_pos (Real.exp_pos _) _).ne'),
          Real.log_prod (fun w' _ => (pow_pos (InfinitePlace.pos_iff.mpr (hΓ_ne j)) _).ne'),
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w' _ => ?_
        dsimp only [δ_arch]
        rw [Real.log_pow, Real.log_pow, mul_sub]
      have hId_pos : 0 < ((FractionalIdeal.absNorm (ℑ j).1 : ℚ) : ℝ) := by
        rw [absNorm_prod_primeUnitIdeal_zpow]; exact Real.exp_pos _
      have hnorm_ge :
          ((FractionalIdeal.absNorm (ℑ j).1 : ℚ) : ℝ) ≤
            ∏ w' : InfinitePlace K, w' (Γ j) ^ w'.mult := by
        have hmul_id :
            ((𝔟 j : FractionalIdeal (𝓞 K)⁰ K)) * (ℑ j).1 =
              FractionalIdeal.spanSingleton (𝓞 K)⁰ (Γ j) := by
          rw [h𝔟_eq j, mul_assoc]
          have hinv : ((ℑ j)⁻¹).1 * (ℑ j).1 = 1 := by
            change (((ℑ j)⁻¹ * ℑ j : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = 1
            rw [inv_mul_cancel, Units.val_one]
          rw [hinv, mul_one]
        have hq := congrArg FractionalIdeal.absNorm hmul_id
        rw [map_mul, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.absNorm_span_singleton] at hq
        have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
        push_cast at hr
        have hprod := InfinitePlace.prod_eq_abs_norm (Γ j)
        have hprod_r : (∏ w' : InfinitePlace K, w' (Γ j) ^ w'.mult) =
            |(Algebra.norm ℚ (Γ j) : ℝ)| := by exact_mod_cast hprod
        rw [hprod_r, ← hr]
        have hB1 : (1 : ℝ) ≤ (Ideal.absNorm (𝔟 j) : ℝ) := by exact_mod_cast (h𝔟_norm j).1
        exact le_mul_of_one_le_left hId_pos.le hB1
      have hlog_ge := Real.log_le_log hId_pos hnorm_ge
      rw [hsum_eq, hrad_prod j,
        Real.log_mul (mul_pos (by positivity) (Real.sqrt_pos.mpr hdiscr_pos)).ne' hId_pos.ne',
        Real.log_mul (by positivity) (Real.sqrt_pos.mpr hdiscr_pos).ne',
        Real.log_pow, Real.sqrt_eq_rpow, Real.log_rpow hdiscr_pos]
      linarith
    have hδ_le_sum : δ_arch j w ≤ ∑ w' : InfinitePlace K, δ_arch j w' :=
      Finset.single_le_sum (fun w' _ => (hδ_pos w').le) (Finset.mem_univ w)
    refine ⟨hδ_pos w, hδ_le_sum.trans hsum_δ, ?_⟩
    have hlog_rad :
        Real.log (rad_real j w) =
          Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
            ((j : ℝ) / (A : ℝ)) * Real.log (w y) + σ j / (n : ℝ) := by
      dsimp only [rad_real]
      exact Real.log_exp _
    have hdiv : δ_arch j w / (w.mult : ℝ) = Real.log (rad_real j w) - Real.log (w (Γ j)) := by
      dsimp only [δ_arch]
      exact mul_div_cancel_left₀ _ hmult_pos.ne'
    linarith
  · intro j₁ j₂ h𝔟_same
    have hspan_ratio :
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (Γ j₁ / Γ j₂) =
          ((ℑ j₁ * (ℑ j₂)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
      have h1 :
          FractionalIdeal.spanSingleton (𝓞 K)⁰ (Γ j₁) = ((𝔟 j₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) * (ℑ j₁).1 := by
        rw [h𝔟_eq j₁, mul_assoc]
        have hinv : ((ℑ j₁)⁻¹).1 * (ℑ j₁).1 = 1 := by
          change (((ℑ j₁)⁻¹ * ℑ j₁ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = 1
          rw [inv_mul_cancel, Units.val_one]
        rw [hinv, mul_one]
      have h2 :
          FractionalIdeal.spanSingleton (𝓞 K)⁰ (Γ j₂) = ((𝔟 j₂ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) * (ℑ j₂).1 := by
        rw [h𝔟_eq j₂, mul_assoc]
        have hinv : ((ℑ j₂)⁻¹).1 * (ℑ j₂).1 = 1 := by
          change (((ℑ j₂)⁻¹ * ℑ j₂ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = 1
          rw [inv_mul_cancel, Units.val_one]
        rw [hinv, mul_one]
      have hB_ne : ((𝔟 j₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
        rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
        exact Ideal.absNorm_eq_zero_iff.not.mp (by have := (h𝔟_norm j₁).1; omega)
      rw [map_div₀, div_eq_mul_inv, h1, h2, ← h𝔟_same]
      have hinv2 :
          (((𝔟 j₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) * (ℑ j₂).1)⁻¹ =
            ((ℑ j₂)⁻¹).1 * (((𝔟 j₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
        rw [mul_inv, mul_comm, Units.val_inv_eq_inv_val]
      rw [hinv2]
      calc
        (((𝔟 j₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) * (ℑ j₁).1) *
            (((ℑ j₂)⁻¹).1 * (((𝔟 j₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))⁻¹)
          = (((𝔟 j₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
              (((𝔟 j₁ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K))⁻¹) *
              ((ℑ j₁).1 * ((ℑ j₂)⁻¹).1) := by ring
        _ = 1 * ((ℑ j₁).1 * ((ℑ j₂)⁻¹).1) := by rw [mul_inv_cancel₀ hB_ne]
        _ = ((ℑ j₁ * (ℑ j₂)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [one_mul]; rfl
    have hprod_diff :
        (ℑ j₁ * (ℑ j₂)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
          ∏ u ∈ P_y, (primeUnitIdeal u) ^ (f j₁ u - f j₂ u) := by
      dsimp only [ℑ]
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [zpow_sub]
    have hratio_ne : Γ j₁ / Γ j₂ ≠ 0 := div_ne_zero (hΓ_ne j₁) (hΓ_ne j₂)
    refine ⟨hspan_ratio.trans (congrArg Units.val hprod_diff), ?_, ?_⟩
    · intro v hv_not
      rw [finitePlace_eq_absNorm_zpow_neg_count v hratio_ne, hspan_ratio, hprod_diff,
        count_prod_primeUnitIdeal_zpow]
      simp [hv_not]
    · intro v hv_in
      rw [finitePlace_eq_absNorm_zpow_neg_count v hratio_ne, hspan_ratio, hprod_diff,
        count_prod_primeUnitIdeal_zpow]
      simp [hv_in]


/-! ## Section 4: Discriminant-Explicit Adelic Ideal-Bucket & Blichfeldt Shell Pigeonhole -/

lemma coeIdeal_prod_pow {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (m : FinitePlace K → ℕ) :
    (((∏ u ∈ S, u.maximalIdeal.asIdeal ^ (m u) : Ideal (𝓞 K)) :
      FractionalIdeal (𝓞 K)⁰ K)) =
      ((∏ u ∈ S, (primeUnitIdeal u) ^ (m u : ℤ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) := by
  induction S using Finset.cons_induction with
  | empty =>
    simp [Ideal.one_eq_top]
  | cons u T hu ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Units.val_mul,
      FractionalIdeal.coeIdeal_mul, ih]
    congr 1
    rw [zpow_natCast, Units.val_pow_eq_pow_val, primeUnitIdeal_coe]
    clear ih hu T
    induction m u with
    | zero => simp [Ideal.one_eq_top]
    | succ k ihk => rw [pow_succ, pow_succ, FractionalIdeal.coeIdeal_mul, ihk]

/-- Coprime clearing of denominators away from `Q₀ = ∏ v ∈ S_fin, v.maximalIdeal ^ (e_fin v)`:
for any `ξ ≠ 0` whose principal fractional ideal is supported on `P_y` with `Disjoint S_fin P_y`,
there exist `a, b, a', b' ∈ 𝓞 K` such that `(a : K) = (b : K) * ξ`, `(a' : K) = (b' : K) * ξ⁻¹`,
`b ≡ 1 (mod Q₀)`, `b' ≡ 1 (mod Q₀)`, and `a * a' = b * b'`. -/
lemma exists_coprime_clearing_of_span_primeUnitIdeal {K : Type*} [Field K] [NumberField K]
    {P_y S_fin : Finset (FinitePlace K)} (hdisj : Disjoint S_fin P_y)
    (e_fin : FinitePlace K → ℕ) (d : FinitePlace K → ℤ)
    {ξ : K} (hξ : ξ ≠ 0)
    (hspan :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ξ =
        ((∏ u ∈ P_y, (primeUnitIdeal u) ^ (d u) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K)) :
    let Q₀ : Ideal (𝓞 K) := ∏ v ∈ S_fin, v.maximalIdeal.asIdeal ^ (e_fin v)
    ∃ a b a' b' : 𝓞 K,
      (a : K) = (b : K) * ξ ∧
      (a' : K) = (b' : K) * ξ⁻¹ ∧
      Ideal.Quotient.mk Q₀ b = 1 ∧
      Ideal.Quotient.mk Q₀ b' = 1 ∧
      a * a' = b * b' := by
  intro Q₀
  have haux :
      ∀ (d' : FinitePlace K → ℤ) (ξ' : K),
        FractionalIdeal.spanSingleton (𝓞 K)⁰ ξ' =
          ((∏ u ∈ P_y, (primeUnitIdeal u) ^ (d' u) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
            FractionalIdeal (𝓞 K)⁰ K) →
        ∃ a₀ b₀ : 𝓞 K, (a₀ : K) = (b₀ : K) * ξ' ∧ Ideal.Quotient.mk Q₀ b₀ = 1 := by
    intro d' ξ' hsp'
    let D_id : Ideal (𝓞 K) := ∏ u ∈ P_y, u.maximalIdeal.asIdeal ^ (-d' u).toNat
    have hcop : IsCoprime D_id Q₀ := by
      dsimp only [D_id, Q₀]
      refine IsCoprime.prod_left fun u hu => IsCoprime.pow_left ?_
      refine IsCoprime.prod_right fun v hv => IsCoprime.pow_right ?_
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne_top
      have h1 := u.maximalIdeal.isMaximal.eq_of_le hne_top le_sup_left
      have h2 := v.maximalIdeal.isMaximal.eq_of_le hne_top le_sup_right
      have huv_ne : u ≠ v := fun h => Finset.disjoint_left.mp hdisj (h ▸ hv) hu
      have hmax_ne : u.maximalIdeal ≠ v.maximalIdeal := fun hm =>
        huv_ne ((FinitePlace.mk_maximalIdeal u).symm.trans (hm ▸ FinitePlace.mk_maximalIdeal v))
      exact hmax_ne (IsDedekindDomain.HeightOneSpectrum.ext (h1.trans h2.symm))
    obtain ⟨b₀, hb₀_mem, q₀, hq₀_mem, hbq⟩ := Ideal.isCoprime_iff_exists.mp hcop
    have hb₀_mod : Ideal.Quotient.mk Q₀ b₀ = 1 := by
      rw [← map_one (Ideal.Quotient.mk Q₀), Ideal.Quotient.eq]
      have hsub : b₀ - 1 = -q₀ := by linear_combination hbq
      rw [hsub]
      exact Q₀.neg_mem hq₀_mem
    have hmul_mem_one :
        (b₀ : K) * ξ' ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      have hb_frac : (b₀ : K) ∈ (D_id : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [RingOfIntegers.coe_eq_algebraMap]
        exact FractionalIdeal.mem_coeIdeal_of_mem (S := (𝓞 K)⁰) hb₀_mem
      have hξ_frac : ξ' ∈ FractionalIdeal.spanSingleton (𝓞 K)⁰ ξ' :=
        FractionalIdeal.mem_spanSingleton_self _ _
      have hprod_mem :
          (b₀ : K) * ξ' ∈
            (D_id : FractionalIdeal (𝓞 K)⁰ K) * FractionalIdeal.spanSingleton (𝓞 K)⁰ ξ' :=
        FractionalIdeal.mul_mem_mul hb_frac hξ_frac
      let m_pos : FinitePlace K → ℕ := fun u => (((-d' u).toNat : ℤ) + d' u).toNat
      have hprod_eq :
          (D_id : FractionalIdeal (𝓞 K)⁰ K) * FractionalIdeal.spanSingleton (𝓞 K)⁰ ξ' =
            (((∏ u ∈ P_y, u.maximalIdeal.asIdeal ^ (m_pos u) : Ideal (𝓞 K)) :
              FractionalIdeal (𝓞 K)⁰ K)) := by
        dsimp only [D_id]
        rw [coeIdeal_prod_pow, hsp', coeIdeal_prod_pow, ← Units.val_mul,
          ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun u _ => ?_
        rw [← zpow_add]
        congr 1
        dsimp only [m_pos]
        exact (Int.toNat_of_nonneg (by omega)).symm
      rw [hprod_eq] at hprod_mem
      exact FractionalIdeal.coeIdeal_le_one hprod_mem
    obtain ⟨a₀, ha₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hmul_mem_one
    refine ⟨a₀, b₀, ?_, hb₀_mod⟩
    simpa [RingOfIntegers.coe_eq_algebraMap] using ha₀
  obtain ⟨a, b, hab, hb_mod⟩ := haux d ξ hspan
  have hspan_inv :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ξ⁻¹ =
        ((∏ u ∈ P_y, (primeUnitIdeal u) ^ (-d u) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) := by
    rw [map_inv₀, hspan, ← Units.val_inv_eq_inv_val]
    congr 1
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun u _ => (zpow_neg _ _).symm
  obtain ⟨a', b', hab', hb'_mod⟩ := haux (fun u => -d u) ξ⁻¹ hspan_inv
  have haa_eq : a * a' = b * b' := by
    apply IsFractionRing.injective (𝓞 K) K
    simp only [map_mul, ← RingOfIntegers.coe_eq_algebraMap]
    rw [hab, hab']
    calc
      ((b : K) * ξ) * ((b' : K) * ξ⁻¹)
        = (b : K) * (b' : K) * (ξ * ξ⁻¹) := by ring
      _ = (b : K) * (b' : K) := by rw [mul_inv_cancel₀ hξ, mul_one]
  exact ⟨a, b, a', b', hab, hab', hb_mod, hb'_mod, haa_eq⟩

/-- **Discriminant-Explicit Adelic Ideal-Bucket & Blichfeldt Shell Pigeonhole Theorem**:
Combines the multi-collision Blichfeldt shell (`exists_blichfeldt_integer_shell`), the explicit
polynomial Dedekind ideal-norm count (`card_nonzero_ideals_absNorm_le`), coprime denominator
clearing (`exists_coprime_clearing_of_span_primeUnitIdeal`), and the global Product Formula
(`NumberField.prod_abs_eq_one`) to extract a single collision fiber `Jset ⊆ [1, J]` and nonzero
algebraic integers `ρ_map : ℕ → 𝓞 K` on which:
* the remainder ideals `𝔟 j` are all equal (`𝔟 j₁ = 𝔟 j₂`), cancelling all class-group ambiguity;
* all rounding errors `p_err j u` (`u ∈ P_y`) agree within `1 / μ`;
* all finite places `v ∈ S_fin` and infinite places `w` with `0 < g_arch w` satisfy simultaneous
  `δ_fin v` and `exp (-g_arch w)` proximity; and
* the cardinality bound depends **solely on `[K : ℚ]` and `|NumberField.discr K|`**, with zero
  dependence on class number `h_K` or unit regulator `R_K`. -/
theorem exists_discriminant_explicit_shell_pigeonhole {K : Type*} [Field K] [NumberField K]
    (P_y : Finset (FinitePlace K))
    (Γ : ℕ → K) (hΓ_ne : ∀ j : ℕ, Γ j ≠ 0)
    (𝔟 : ℕ → Ideal (𝓞 K)) {B_id : ℕ}
    (h𝔟_norm : ∀ j : ℕ, 1 ≤ Ideal.absNorm (𝔟 j) ∧ Ideal.absNorm (𝔟 j) ≤ B_id)
    (f : ℕ → FinitePlace K → ℤ) (p_err : ℕ → FinitePlace K → ℝ)
    (hp_err : ∀ j : ℕ, ∀ u ∈ P_y, -1 / 2 < p_err j u ∧ p_err j u ≤ 1 / 2)
    (hspan_ratio : ∀ j₁ j₂ : ℕ, 𝔟 j₁ = 𝔟 j₂ →
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (Γ j₁ / Γ j₂) =
        ((∏ u ∈ P_y, (primeUnitIdeal u) ^ (f j₁ u - f j₂ u) :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ∧
      (∀ v : FinitePlace K, v ∉ P_y → v (Γ j₁ / Γ j₂) = 1))
    {J μ : ℕ} (hJ : 1 ≤ J) (hμ : 1 ≤ μ)
    (S_fin : Finset (FinitePlace K)) (e_fin : FinitePlace K → ℕ)
    (hdisj : Disjoint S_fin P_y)
    (g_arch : InfinitePlace K → ℝ) (hg_nn : ∀ w : InfinitePlace K, 0 ≤ g_arch w)
    {L_rel : ℝ} (hL_one : 1 ≤ L_rel)
    (hL_log : ∀ j₁ ∈ Finset.Icc 1 J, ∀ j₂ ∈ Finset.Icc 1 J, 𝔟 j₁ = 𝔟 j₂ →
      ∀ w : InfinitePlace K, 0 < g_arch w → |Real.log (w (Γ j₁ / Γ j₂))| ≤ L_rel)
    {M_shell : ℕ} (hM_pos : 1 ≤ M_shell)
    {B_arch : ℝ} (hB1 : 1 ≤ B_arch)
    (hvol_shell :
      ((M_shell + 1 : ℕ) : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)| <
        (B_arch / 2) ^ (Module.finrank ℚ K))
    (hG_gt :
      (Module.finrank ℚ K : ℝ) * Real.log (2 * B_arch) <
        (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) :
    let n : ℕ := Module.finrank ℚ K
    let δ_fin : FinitePlace K → ℝ :=
      fun v => (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹
    let G_tot : ℝ :=
      (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w
    let L_tot : ℝ := ((n : ℝ) + 1) * Real.log B_arch + L_rel
    ∃ (Jset : Finset ℕ) (ρ_map : ℕ → 𝓞 K),
      Jset.Nonempty ∧
      Jset ⊆ Finset.Icc 1 J ∧
      (J : ℝ) * (M_shell : ℝ) ≤
        (Jset.card : ℝ) *
          (((B_id : ℝ) ^ (n + 1)) * ((μ : ℝ) ^ P_y.card) *
            ((544 * L_tot) ^ n) * Real.exp G_tot) ∧
      (∀ j ∈ Jset, ρ_map j ≠ 0) ∧
      (∀ j ∈ Jset, ∀ w : InfinitePlace K,
        B_arch ^ (-(n : ℝ)) ≤ w ((ρ_map j : 𝓞 K) : K) ∧
          w ((ρ_map j : 𝓞 K) : K) ≤ B_arch) ∧
      (∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, 𝔟 j₁ = 𝔟 j₂) ∧
      (∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, ∀ u ∈ P_y,
        |p_err j₁ u - p_err j₂ u| ≤ 1 / (μ : ℝ)) ∧
      (∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, ∀ v ∈ S_fin,
        v (((ρ_map j₁ : 𝓞 K) : K) * (Γ j₁ / Γ j₂) - ((ρ_map j₂ : 𝓞 K) : K)) ≤ δ_fin v) ∧
      (∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, ∀ w : InfinitePlace K,
        0 < g_arch w →
          w ((((ρ_map j₁ : 𝓞 K) : K) * (Γ j₁ / Γ j₂)) /
            ((ρ_map j₂ : 𝓞 K) : K) - 1) ≤ Real.exp (-g_arch w)) := by
  intro n δ_fin G_tot L_tot
  obtain ⟨B_shell, hcard_shell, hα_ne, hw_bounds⟩ :=
    exists_blichfeldt_integer_shell (K := K) hM_pos hB1 hvol_shell
  have hB_pos : 0 < B_arch := zero_lt_one.trans_le hB1
  have hL_tot_ge1 : 1 ≤ L_tot := by
    dsimp only [L_tot]
    have hlogB_nn : 0 ≤ Real.log B_arch := Real.log_nonneg hB1
    nlinarith
  -- 1. Ideal buckets `IdealImages` of cardinality `≤ B_id ^ (n + 1)`
  have hB_id_ge1 : 1 ≤ B_id := (h𝔟_norm 0).1.trans (h𝔟_norm 0).2
  let IdealImages : Finset (Ideal (𝓞 K)) := (Finset.Icc 1 J).image 𝔟
  have hIdeal_card : IdealImages.card ≤ B_id ^ (n + 1) := by
    refine card_nonzero_ideals_absNorm_le hB_id_ge1 IdealImages fun I hI => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hI
    exact h𝔟_norm j
  have hId_ne : IdealImages.Nonempty := (Finset.nonempty_Icc.mpr hJ).image 𝔟
  have hId_pos : 0 < IdealImages.card := Finset.card_pos.mpr hId_ne
  let equiv_Id : IdealImages ≃ Fin IdealImages.card :=
    Fintype.card_coe IdealImages ▸ Fintype.equivFin IdealImages
  -- Base index `j₀ I ∈ [1, J]` for each ideal fiber `I`
  let j_base : Ideal (𝓞 K) → ℕ :=
    fun I => if h : ∃ j ∈ Finset.Icc 1 J, 𝔟 j = I then h.choose else 1
  have hj_base_spec :
      ∀ j ∈ Finset.Icc 1 J, j_base (𝔟 j) ∈ Finset.Icc 1 J ∧ 𝔟 (j_base (𝔟 j)) = 𝔟 j := by
    intro j hj
    have hex : ∃ k ∈ Finset.Icc 1 J, 𝔟 k = 𝔟 j := ⟨j, hj, rfl⟩
    dsimp only [j_base]
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec
  -- Relative ratio `ξ_rel j = Γ j / Γ (j_base (𝔟 j))`
  let ξ_rel : ℕ → K := fun j => Γ j / Γ (j_base (𝔟 j))
  have hξ_rel_ne : ∀ j : ℕ, ξ_rel j ≠ 0 :=
    fun j => div_ne_zero (hΓ_ne j) (hΓ_ne _)
  -- 2. Modulus `Q₀` and coprime integer representations of `ξ_rel j`
  let Q₀ : Ideal (𝓞 K) := ∏ v ∈ S_fin, v.maximalIdeal.asIdeal ^ (e_fin v)
  have hQ₀_norm :
      Ideal.absNorm Q₀ =
        ∏ v ∈ S_fin, (Ideal.absNorm v.maximalIdeal.asIdeal) ^ (e_fin v) := by
    dsimp only [Q₀]
    rw [map_prod]
    refine Finset.prod_congr rfl fun v _ => map_pow _ _ _
  have hQ₀_pos : 0 < Ideal.absNorm Q₀ := by
    rw [hQ₀_norm]
    refine Finset.prod_pos fun v _ => pow_pos ?_ _
    exact zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  have hQ₀_fin : Finite (𝓞 K ⧸ Q₀) :=
    (Ideal.absNorm_ne_zero_iff Q₀).mp hQ₀_pos.ne'
  have hcard_Q₀ : Nat.card (𝓞 K ⧸ Q₀) = Ideal.absNorm Q₀ :=
    (Submodule.cardQuot_apply Q₀).symm
  let equiv_Q₀ : (𝓞 K ⧸ Q₀) ≃ Fin (Ideal.absNorm Q₀) := by
    let _ : Finite (𝓞 K ⧸ Q₀) := hQ₀_fin
    exact hcard_Q₀ ▸ Finite.equivFin (𝓞 K ⧸ Q₀)
  have hex_clear :
      ∀ j : ℕ, ∃ a b a' b' : 𝓞 K,
        (j ∈ Finset.Icc 1 J →
          (a : K) = (b : K) * ξ_rel j ∧
          (a' : K) = (b' : K) * (ξ_rel j)⁻¹ ∧
          Ideal.Quotient.mk Q₀ b = 1 ∧
          Ideal.Quotient.mk Q₀ b' = 1 ∧
          a * a' = b * b') := by
    intro j
    by_cases hj : j ∈ Finset.Icc 1 J
    · have hsame : 𝔟 j = 𝔟 (j_base (𝔟 j)) := (hj_base_spec j hj).2.symm
      obtain ⟨a, b, a', b', h1, h2, h3, h4, h5⟩ :=
        exists_coprime_clearing_of_span_primeUnitIdeal hdisj e_fin
          (fun u => f j u - f (j_base (𝔟 j)) u) (hξ_rel_ne j) (hspan_ratio _ _ hsame).1
      exact ⟨a, b, a', b', fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, 0, 0, 0, fun h => False.elim (hj h)⟩
  choose a_num b_den a_inv b_inv hclear using hex_clear
  -- 3. Polar boxes and fractional rounding boxes
  let κ : InfinitePlace K → ℝ := fun w => 4 * Real.exp (g_arch w)
  let I_mag : InfinitePlace K → Finset ℤ :=
    fun w => Finset.Icc ⌊-κ w * L_tot⌋ ⌊κ w * L_tot⌋
  let I_arg : InfinitePlace K → Finset ℤ :=
    fun w =>
      if w.IsReal then ({0, ⌊κ w * Real.pi⌋} : Finset ℤ)
      else Finset.Icc ⌊-4 * κ w⌋ ⌊4 * κ w⌋
  let polarBox : InfinitePlace K → Finset (ℤ × ℤ) :=
    fun w => if 0 < g_arch w then I_mag w ×ˢ I_arg w else ({(0, 0)} : Finset (ℤ × ℤ))
  let ξ_val : ℕ → 𝓞 K → K := fun j α => ((α : 𝓞 K) : K) * ξ_rel j
  have hξ_val_ne : ∀ j (α : 𝓞 K), α ≠ 0 → ξ_val j α ≠ 0 :=
    fun j α hα => mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr hα) (hξ_rel_ne j)
  let P_idx := {u : FinitePlace K // u ∈ P_y}
  let Φ_id : ℕ × 𝓞 K → Fin IdealImages.card :=
    fun p => if h : 𝔟 p.1 ∈ IdealImages then equiv_Id ⟨𝔟 p.1, h⟩ else ⟨0, hId_pos⟩
  let Φ_res : ℕ × 𝓞 K → Fin (Ideal.absNorm Q₀) :=
    fun p => equiv_Q₀ (Ideal.Quotient.mk Q₀ (p.2 * a_num p.1))
  let Φ_arch : ℕ × 𝓞 K → (InfinitePlace K → ℤ × ℤ) :=
    fun p w =>
      if 0 < g_arch w then
        (⌊κ w * Real.log (w (ξ_val p.1 p.2))⌋,
         ⌊κ w * Complex.arg (w.embedding (ξ_val p.1 p.2))⌋)
      else (0, 0)
  let Φ_err : ℕ × 𝓞 K → (P_idx → ℤ) :=
    fun p u => ⌊(μ : ℝ) * (1 / 2 - p_err p.1 u.1)⌋
  let BucketSet :=
    (Finset.univ : Finset (Fin IdealImages.card)) ×ˢ
      ((Finset.univ : Finset (Fin (Ideal.absNorm Q₀))) ×ˢ
        (Fintype.piFinset polarBox ×ˢ
          Fintype.piFinset (fun (_ : P_idx) => Finset.Ico (0 : ℤ) (μ : ℤ))))
  let Φ := fun p : ℕ × 𝓞 K => (Φ_id p, (Φ_res p, (Φ_arch p, Φ_err p)))
  let Domain : Finset (ℕ × 𝓞 K) := Finset.Icc 1 J ×ˢ B_shell
  have hΦ_maps : ∀ p ∈ Domain, Φ p ∈ BucketSet := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hj_mem, hα_mem⟩
    refine Finset.mem_product.mpr
      ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩
    · refine Fintype.mem_piFinset.mpr fun w => ?_
      dsimp only [Φ, Φ_arch, polarBox]
      by_cases hgw : 0 < g_arch w
      · simp only [hgw, ↓reduceIte, Finset.mem_product]
        have hκ_pos : 0 < κ w := by dsimp only [κ]; positivity
        constructor
        · dsimp only [I_mag]
          rw [Finset.mem_Icc]
          have hwα := hw_bounds p.2 hα_mem w
          have hwα_pos : 0 < w ((p.2 : 𝓞 K) : K) :=
            InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr (hα_ne p.2 hα_mem))
          have hξr_pos : 0 < w (ξ_rel p.1) := InfinitePlace.pos_iff.mpr (hξ_rel_ne p.1)
          have hlog_ξ :
              Real.log (w (ξ_val p.1 p.2)) =
                Real.log (w ((p.2 : 𝓞 K) : K)) + Real.log (w (ξ_rel p.1)) := by
            dsimp only [ξ_val]
            rw [map_mul, Real.log_mul hwα_pos.ne' hξr_pos.ne']
          have hlog_α_low : -(n : ℝ) * Real.log B_arch ≤ Real.log (w ((p.2 : 𝓞 K) : K)) := by
            have h1 := Real.log_le_log (Real.rpow_pos_of_pos hB_pos _) hwα.1
            rwa [Real.log_rpow hB_pos] at h1
          have hlog_α_up : Real.log (w ((p.2 : 𝓞 K) : K)) ≤ Real.log B_arch :=
            Real.log_le_log hwα_pos hwα.2
          have hj0_spec := hj_base_spec p.1 hj_mem
          have hlog_rel :
              -L_rel ≤ Real.log (w (ξ_rel p.1)) ∧ Real.log (w (ξ_rel p.1)) ≤ L_rel :=
            abs_le.mp (hL_log p.1 hj_mem (j_base (𝔟 p.1)) hj0_spec.1 hj0_spec.2.symm w hgw)
          have hlogB_nn : 0 ≤ Real.log B_arch := Real.log_nonneg hB1
          have hlow : -L_tot ≤ Real.log (w (ξ_val p.1 p.2)) := by
            dsimp only [L_tot]
            linarith
          have hhigh : Real.log (w (ξ_val p.1 p.2)) ≤ L_tot := by
            dsimp only [L_tot]
            nlinarith
          constructor
          · have hm : -κ w * L_tot ≤ κ w * Real.log (w (ξ_val p.1 p.2)) := by nlinarith
            exact Int.floor_mono hm
          · exact Int.floor_mono (mul_le_mul_of_nonneg_left hhigh hκ_pos.le)
        · dsimp only [I_arg]
          by_cases hw_real : w.IsReal
          · simp only [hw_real, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
            set r : ℝ := w.embedding_of_isReal hw_real (ξ_val p.1 p.2)
            have hr_eq : (r : ℂ) = w.embedding (ξ_val p.1 p.2) :=
              InfinitePlace.embedding_of_isReal_apply hw_real _
            rw [← hr_eq]
            by_cases hr_nn : 0 ≤ r
            · left
              rw [Complex.arg_ofReal_of_nonneg hr_nn, mul_zero, Int.floor_zero]
            · right
              rw [Complex.arg_ofReal_of_neg (lt_of_not_ge hr_nn)]
          · simp only [hw_real, ↓reduceIte, Finset.mem_Icc]
            have harg1 : -4 ≤ Complex.arg (w.embedding (ξ_val p.1 p.2)) := by
              have h1 := Complex.neg_pi_lt_arg (w.embedding (ξ_val p.1 p.2))
              linarith [Real.pi_lt_four]
            have harg2 : Complex.arg (w.embedding (ξ_val p.1 p.2)) ≤ 4 :=
              (Complex.arg_le_pi _).trans Real.pi_lt_four.le
            constructor
            · exact Int.floor_mono (by nlinarith [hκ_pos, harg1, harg2])
            · exact Int.floor_mono (by nlinarith [hκ_pos, harg1, harg2])
      · simp only [hgw, ↓reduceIte, Finset.mem_singleton]
    · refine Fintype.mem_piFinset.mpr fun u => ?_
      dsimp only [Φ, Φ_err]
      rw [Finset.mem_Ico]
      have hp := hp_err p.1 u.1 u.2
      have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ)
      constructor
      · exact Int.floor_nonneg.mpr (by nlinarith)
      · rw [Int.floor_lt]
        push_cast
        nlinarith
  have hpolar_card :
      ∀ w : InfinitePlace K,
        ((polarBox w).card : ℝ) ≤ (544 * L_tot) * Real.exp ((w.mult : ℝ) * g_arch w) := by
    intro w
    dsimp only [polarBox]
    by_cases hgw : 0 < g_arch w
    · simp only [hgw, ↓reduceIte, Finset.card_product, Nat.cast_mul]
      have hexp_ge1 : 1 ≤ Real.exp (g_arch w) := Real.one_le_exp (hg_nn w)
      have hκ_eq : κ w = 4 * Real.exp (g_arch w) := rfl
      have hmag_le : ((I_mag w).card : ℝ) ≤ 16 * L_tot * Real.exp (g_arch w) := by
        dsimp only [I_mag]
        have huv : -κ w * L_tot ≤ κ w * L_tot := by
          rw [hκ_eq]; nlinarith [Real.exp_pos (g_arch w)]
        have hc := card_Icc_floor_le huv
        rw [hκ_eq] at hc
        nlinarith
      dsimp only [I_arg]
      by_cases hw_real : w.IsReal
      · simp only [hw_real, ↓reduceIte]
        have hmult1 : w.mult = 1 := hw_real.mult_eq_one
        rw [hmult1, Nat.cast_one, one_mul]
        have harg_le : (({0, ⌊κ w * Real.pi⌋} : Finset ℤ).card : ℝ) ≤ 2 := by
          have hnat : ({0, ⌊κ w * Real.pi⌋} : Finset ℤ).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          exact_mod_cast hnat
        have hmul := mul_le_mul hmag_le harg_le (Nat.cast_nonneg _) (by positivity)
        nlinarith [Real.exp_pos (g_arch w)]
      · simp only [hw_real, ↓reduceIte]
        have hw_comp : w.IsComplex :=
          (InfinitePlace.not_isReal_iff_isComplex).mp hw_real
        have hmult2 : w.mult = 2 := hw_comp.mult_eq_two
        rw [hmult2, Nat.cast_ofNat]
        have huv_arg : -4 * κ w ≤ 4 * κ w := by
          rw [hκ_eq]; linarith [Real.exp_pos (g_arch w)]
        have hc_arg := card_Icc_floor_le huv_arg
        rw [hκ_eq] at hc_arg
        have harg_le : ((Finset.Icc ⌊-4 * κ w⌋ ⌊4 * κ w⌋).card : ℝ) ≤
            34 * Real.exp (g_arch w) := by
          rw [hκ_eq]; linarith
        have hmul := mul_le_mul hmag_le harg_le (Nat.cast_nonneg _) (by positivity)
        have hexp2 : Real.exp (g_arch w) * Real.exp (g_arch w) = Real.exp (2 * g_arch w) := by
          rw [← Real.exp_add]; ring_nf
        nlinarith [Real.exp_pos (2 * g_arch w)]
    · simp only [hgw, ↓reduceIte, Finset.card_singleton, Nat.cast_one]
      have hexp_ge1 : 1 ≤ Real.exp ((w.mult : ℝ) * g_arch w) :=
        Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (hg_nn w))
      nlinarith
  have hBucket_le :
      (BucketSet.card : ℝ) ≤
        ((B_id : ℝ) ^ (n + 1)) * ((μ : ℝ) ^ P_y.card) *
          ((544 * L_tot) ^ n) * Real.exp G_tot := by
    dsimp only [BucketSet]
    rw [Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin,
      Fintype.card_piFinset, Fintype.card_piFinset,
      Finset.prod_const]
    have hIco : (Finset.Ico (0 : ℤ) (μ : ℤ)).card = μ := by simp [Int.card_Ico]
    have hP_card : (Finset.univ : Finset P_idx).card = P_y.card := by
      rw [Finset.card_univ, Fintype.card_coe]
    rw [hIco, hP_card]
    push_cast
    have hQ₀_exp :
        (Ideal.absNorm Q₀ : ℝ) =
          Real.exp (∑ v ∈ S_fin,
            (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
      rw [hQ₀_norm, Real.exp_sum]
      push_cast
      refine Finset.prod_congr rfl fun v _ => ?_
      have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast
          (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
      rw [mul_comm (e_fin v : ℝ), Real.exp_mul, Real.exp_log hN_pos, Real.rpow_natCast]
    have hpolar_prod :
        (∏ w : InfinitePlace K, ((polarBox w).card : ℝ)) ≤
          ((544 * L_tot) ^ n) *
            Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
      calc
        (∏ w : InfinitePlace K, ((polarBox w).card : ℝ))
          ≤ ∏ w : InfinitePlace K, ((544 * L_tot) * Real.exp ((w.mult : ℝ) * g_arch w)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun w _ => hpolar_card w
        _ = ((544 * L_tot) ^ (Fintype.card (InfinitePlace K))) *
              Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
        _ ≤ ((544 * L_tot) ^ n) *
              Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
            have hcard_inf : Fintype.card (InfinitePlace K) ≤ n := by
              calc
                Fintype.card (InfinitePlace K)
                  = ∑ _w : InfinitePlace K, 1 := by
                      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
                _ ≤ ∑ w : InfinitePlace K, w.mult :=
                      Finset.sum_le_sum fun _ _ => InfinitePlace.mult_pos
                _ = n := InfinitePlace.sum_mult_eq
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by linarith) hcard_inf) (Real.exp_pos _).le
    have hId_le : (IdealImages.card : ℝ) ≤ (B_id : ℝ) ^ (n + 1) := by exact_mod_cast hIdeal_card
    rw [hQ₀_exp]
    calc
      (IdealImages.card : ℝ) *
          (Real.exp (∑ v ∈ S_fin,
              (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) *
            ((∏ w : InfinitePlace K, ((polarBox w).card : ℝ)) * ((μ : ℝ) ^ P_y.card)))
        ≤ ((B_id : ℝ) ^ (n + 1)) *
            (Real.exp (∑ v ∈ S_fin,
                (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) *
              ((((544 * L_tot) ^ n) *
                  Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w)) *
                ((μ : ℝ) ^ P_y.card))) :=
          mul_le_mul hId_le
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpolar_prod (pow_nonneg (Nat.cast_nonneg _) _))
              (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
                (pow_nonneg (Nat.cast_nonneg _) _)))
            (pow_nonneg (Nat.cast_nonneg _) _)
      _ = ((B_id : ℝ) ^ (n + 1)) * ((μ : ℝ) ^ P_y.card) *
            ((544 * L_tot) ^ n) * Real.exp G_tot := by
          dsimp only [G_tot]
          rw [Real.exp_add]
          ring
  -- 4. Extract the winning pigeonhole fiber
  have hDom_card : Domain.card = J * M_shell := by
    dsimp only [Domain]
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, hcard_shell]
  have hDom_ne : Domain.Nonempty := by
    rw [← Finset.card_pos, hDom_card]
    exact Nat.mul_pos hJ hM_pos
  have hBucket_ne : BucketSet.Nonempty := by
    obtain ⟨p, hp⟩ := hDom_ne
    exact ⟨Φ p, hΦ_maps p hp⟩
  obtain ⟨b_win, _, hb_max⟩ :=
    Finset.exists_max_image BucketSet (fun b => (Domain.filter fun p => Φ p = b).card) hBucket_ne
  let Fiber : Finset (ℕ × 𝓞 K) := Domain.filter fun p => Φ p = b_win
  have hDom_le_mul : Domain.card ≤ BucketSet.card * Fiber.card := by
    rw [Finset.card_eq_sum_card_fiberwise hΦ_maps]
    calc
      ∑ b ∈ BucketSet, (Domain.filter fun p => Φ p = b).card
        ≤ ∑ _b ∈ BucketSet, Fiber.card := Finset.sum_le_sum fun b hb => hb_max b hb
      _ = BucketSet.card * Fiber.card := by rw [Finset.sum_const, smul_eq_mul]
  have hFiber_ne : Fiber.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    push Not at h0
    have hzero : Fiber.card = 0 := Nat.le_zero.mp h0
    rw [hzero, mul_zero] at hDom_le_mul
    exact (Nat.lt_of_lt_of_le (Finset.card_pos.mpr hDom_ne) hDom_le_mul).false
  -- Pairwise consequences on `Fiber`
  have hpair_id : ∀ {p₁ p₂ : ℕ × 𝓞 K}, p₁ ∈ Fiber → p₂ ∈ Fiber → 𝔟 p₁.1 = 𝔟 p₂.1 := by
    intro p₁ p₂ hp₁ hp₂
    have hj₁_mem : p₁.1 ∈ Finset.Icc 1 J :=
      (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
    have hj₂_mem : p₂.1 ∈ Finset.Icc 1 J :=
      (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
    have h₁ : 𝔟 p₁.1 ∈ IdealImages := Finset.mem_image_of_mem 𝔟 hj₁_mem
    have h₂ : 𝔟 p₂.1 ∈ IdealImages := Finset.mem_image_of_mem 𝔟 hj₂_mem
    have hΦ_eq : Φ p₁ = Φ p₂ := by
      rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
    have hid_fin : Φ_id p₁ = Φ_id p₂ := (Prod.mk.inj hΦ_eq).1
    dsimp only [Φ_id] at hid_fin
    simp only [h₁, h₂, ↓reduceDIte] at hid_fin
    exact congrArg Subtype.val (equiv_Id.injective hid_fin)
  have hpair_res :
      ∀ {p₁ p₂ : ℕ × 𝓞 K}, p₁ ∈ Fiber → p₂ ∈ Fiber →
        ∀ v ∈ S_fin,
          v (((p₁.2 : 𝓞 K) : K) * (Γ p₁.1 / Γ p₂.1) - ((p₂.2 : 𝓞 K) : K)) ≤ δ_fin v := by
    intro p₁ p₂ hp₁ hp₂ v hv
    have hj₁_mem : p₁.1 ∈ Finset.Icc 1 J :=
      (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
    have hj₂_mem : p₂.1 ∈ Finset.Icc 1 J :=
      (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
    have hid_eq : 𝔟 p₁.1 = 𝔟 p₂.1 := hpair_id hp₁ hp₂
    have hv_not_Py : v ∉ P_y := fun hvP => Finset.disjoint_left.mp hdisj hv hvP
    by_cases he0 : e_fin v = 0
    · dsimp only [δ_fin]
      rw [he0, pow_zero, inv_one]
      have hv_ratio : v (Γ p₁.1 / Γ p₂.1) = 1 := (hspan_ratio p₁.1 p₂.1 hid_eq).2 v hv_not_Py
      have hv_α₁ : v ((p₁.2 : 𝓞 K) : K) ≤ 1 := by
        rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
        exact FinitePlace.norm_le_one K v.maximalIdeal p₁.2
      have hv_α₂ : v ((p₂.2 : 𝓞 K) : K) ≤ 1 := by
        rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
        exact FinitePlace.norm_le_one K v.maximalIdeal p₂.2
      rw [sub_eq_add_neg]
      refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
      · rw [map_mul, hv_ratio, mul_one]; exact hv_α₁
      · rw [map_neg_eq_map]; exact hv_α₂
    · have he_pos : 1 ≤ e_fin v := Nat.one_le_iff_ne_zero.mpr he0
      have hΦ_eq : Φ p₁ = Φ p₂ := by
        rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
      have hres_eq : Ideal.Quotient.mk Q₀ (p₁.2 * a_num p₁.1) =
          Ideal.Quotient.mk Q₀ (p₂.2 * a_num p₂.1) :=
        equiv_Q₀.injective (Prod.mk.inj (Prod.mk.inj hΦ_eq).2).1
      obtain ⟨ha₁, _, hb₁_mod, _, _⟩ := hclear p₁.1 hj₁_mem
      obtain ⟨_, ha'₂, hb₂_mod, hb'₂_mod, haa₂⟩ := hclear p₂.1 hj₂_mem
      -- Multiply congruence by `a_inv p₂.1` modulo `Q₀`
      have hcongr_mul :
          Ideal.Quotient.mk Q₀ (p₁.2 * a_num p₁.1 * a_inv p₂.1) =
            Ideal.Quotient.mk Q₀ (p₂.2 * b_den p₁.1 * b_inv p₂.1) := by
        calc
          Ideal.Quotient.mk Q₀ (p₁.2 * a_num p₁.1 * a_inv p₂.1)
            = Ideal.Quotient.mk Q₀ (p₁.2 * a_num p₁.1) * Ideal.Quotient.mk Q₀ (a_inv p₂.1) :=
                map_mul _ _ _
          _ = Ideal.Quotient.mk Q₀ (p₂.2 * a_num p₂.1) * Ideal.Quotient.mk Q₀ (a_inv p₂.1) := by
                rw [hres_eq]
          _ = Ideal.Quotient.mk Q₀ p₂.2 * Ideal.Quotient.mk Q₀ (a_num p₂.1 * a_inv p₂.1) := by
                rw [← map_mul, ← map_mul, mul_assoc]
          _ = Ideal.Quotient.mk Q₀ p₂.2 *
                (Ideal.Quotient.mk Q₀ (b_den p₂.1) * Ideal.Quotient.mk Q₀ (b_inv p₂.1)) := by
                rw [haa₂, map_mul]
          _ = Ideal.Quotient.mk Q₀ p₂.2 := by
                rw [hb₂_mod, hb'₂_mod, mul_one, mul_one]
          _ = Ideal.Quotient.mk Q₀ p₂.2 *
                (Ideal.Quotient.mk Q₀ (b_den p₁.1) * Ideal.Quotient.mk Q₀ (b_inv p₂.1)) := by
                rw [hb₁_mod, hb'₂_mod, mul_one, mul_one]
          _ = Ideal.Quotient.mk Q₀ (p₂.2 * b_den p₁.1 * b_inv p₂.1) := by
                rw [← map_mul, ← map_mul, mul_assoc]
      let Δ_int : 𝓞 K := p₁.2 * a_num p₁.1 * a_inv p₂.1 - p₂.2 * b_den p₁.1 * b_inv p₂.1
      have hΔ_mem_Q₀ : Δ_int ∈ Q₀ := Ideal.Quotient.eq.mp hcongr_mul
      have hdvd_pow : v.maximalIdeal.asIdeal ^ (e_fin v) ∣ Q₀ :=
        Finset.dvd_prod_of_mem (fun u => u.maximalIdeal.asIdeal ^ (e_fin u)) hv
      have hΔ_mem_v : Δ_int ∈ v.maximalIdeal.asIdeal ^ (e_fin v) :=
        (Ideal.dvd_iff_le.mp hdvd_pow) hΔ_mem_Q₀
      have hv_Δ := finitePlace_le_of_mem_pow v (e_fin v) hΔ_mem_v
      -- Show `v ((b_den p₁.1 * b_inv p₂.1 : 𝓞 K) : K) = 1`
      let c_unit : 𝓞 K := b_den p₁.1 * b_inv p₂.1
      have hc_mod : Ideal.Quotient.mk Q₀ c_unit = 1 := by
        dsimp only [c_unit]
        rw [map_mul, hb₁_mod, hb'₂_mod, mul_one]
      have hc_not_mem : c_unit ∉ v.maximalIdeal.asIdeal := by
        intro hc_in
        have hc1_Q₀ : c_unit - 1 ∈ Q₀ := by
          rw [← map_one (Ideal.Quotient.mk Q₀)] at hc_mod
          exact Ideal.Quotient.eq.mp hc_mod
        have hdvd1 : v.maximalIdeal.asIdeal ∣ Q₀ :=
          (dvd_pow_self v.maximalIdeal.asIdeal he0).trans hdvd_pow
        have hc1_in : c_unit - 1 ∈ v.maximalIdeal.asIdeal :=
          (Ideal.dvd_iff_le.mp hdvd1) hc1_Q₀
        have h1_in : (1 : 𝓞 K) ∈ v.maximalIdeal.asIdeal := by
          have heq : (1 : 𝓞 K) = c_unit - (c_unit - 1) := by ring
          rw [heq]
          exact v.maximalIdeal.asIdeal.sub_mem hc_in hc1_in
        exact v.maximalIdeal.isMaximal.ne_top
          ((Ideal.eq_top_iff_one v.maximalIdeal.asIdeal).mpr h1_in)
      have hv_c_eq1 : v ((c_unit : 𝓞 K) : K) = 1 := by
        have hle1 : v ((c_unit : 𝓞 K) : K) ≤ 1 := by
          rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
          exact FinitePlace.norm_le_one K v.maximalIdeal c_unit
        have hnot_lt : ¬ (v ((c_unit : 𝓞 K) : K) < 1) := by
          rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap,
            FinitePlace.norm_lt_one_iff_mem]
          exact hc_not_mem
        linarith
      -- Relate `(Δ_int : K)` to `(c_unit : K) * ((p₁.2 : K) * (Γ p₁.1 / Γ p₂.1) - (p₂.2 : K))`
      have hξ_ratio : ξ_rel p₁.1 * (ξ_rel p₂.1)⁻¹ = Γ p₁.1 / Γ p₂.1 := by
        dsimp only [ξ_rel]
        rw [hid_eq]
        have hΓ₀_ne : Γ (j_base (𝔟 p₂.1)) ≠ 0 := hΓ_ne _
        have hΓ₂_ne : Γ p₂.1 ≠ 0 := hΓ_ne _
        field_simp [hΓ₀_ne, hΓ₂_ne]
      have hΔ_field :
          ((Δ_int : 𝓞 K) : K) =
            ((c_unit : 𝓞 K) : K) *
              (((p₁.2 : 𝓞 K) : K) * (Γ p₁.1 / Γ p₂.1) - ((p₂.2 : 𝓞 K) : K)) := by
        have ha₁' :
            algebraMap (𝓞 K) K (a_num p₁.1) =
              algebraMap (𝓞 K) K (b_den p₁.1) * ξ_rel p₁.1 := by
          simpa only [RingOfIntegers.coe_eq_algebraMap] using ha₁
        have ha'₂' :
            algebraMap (𝓞 K) K (a_inv p₂.1) =
              algebraMap (𝓞 K) K (b_inv p₂.1) * (ξ_rel p₂.1)⁻¹ := by
          simpa only [RingOfIntegers.coe_eq_algebraMap] using ha'₂
        simp only [RingOfIntegers.coe_eq_algebraMap]
        dsimp only [Δ_int, c_unit]
        simp only [map_sub, map_mul]
        rw [ha₁', ha'₂', ← hξ_ratio]
        ring
      rw [hΔ_field, map_mul, hv_c_eq1, one_mul] at hv_Δ
      exact hv_Δ
  have hpair_arch :
      ∀ {p₁ p₂ : ℕ × 𝓞 K}, p₁ ∈ Fiber → p₂ ∈ Fiber →
        ∀ w : InfinitePlace K, 0 < g_arch w →
          w ((((p₁.2 : 𝓞 K) : K) * (Γ p₁.1 / Γ p₂.1)) / ((p₂.2 : 𝓞 K) : K) - 1) ≤
            Real.exp (-g_arch w) := by
    intro p₁ p₂ hp₁ hp₂ w hgw
    have hα₁_mem : p₁.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
    have hα₂_mem : p₂.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
    have hξ₁_ne : ξ_val p₁.1 p₁.2 ≠ 0 := hξ_val_ne p₁.1 p₁.2 (hα_ne p₁.2 hα₁_mem)
    have hξ₂_ne : ξ_val p₂.1 p₂.2 ≠ 0 := hξ_val_ne p₂.1 p₂.2 (hα_ne p₂.2 hα₂_mem)
    have hid_eq : 𝔟 p₁.1 = 𝔟 p₂.1 := hpair_id hp₁ hp₂
    have hΦ_eq : Φ p₁ = Φ p₂ := by
      rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
    have harch_eq : Φ_arch p₁ w = Φ_arch p₂ w :=
      congr_fun (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hΦ_eq).2).2).1 w
    dsimp only [Φ_arch] at harch_eq
    simp only [hgw, ↓reduceIte, Prod.mk.injEq] at harch_eq
    have hκ_pos : 0 < κ w := by dsimp only [κ]; positivity
    have hκ_inv : (κ w)⁻¹ = (1 / 4) * Real.exp (-g_arch w) := by
      dsimp only [κ]; rw [Real.exp_neg]; field_simp
    have hfloor_diff : ∀ {a b : ℝ}, ⌊a⌋ = ⌊b⌋ → |a - b| ≤ 1 := by
      intro a b hfl
      have ha1 := Int.floor_le a
      have ha2 := (Int.lt_floor_add_one a).le
      have hb1 := Int.floor_le b
      have hb2 := (Int.lt_floor_add_one b).le
      rw [hfl] at ha1 ha2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hlog_close :
        |Real.log ‖w.embedding (ξ_val p₁.1 p₁.2)‖ -
          Real.log ‖w.embedding (ξ_val p₂.1 p₂.2)‖| ≤ (1 / 4) * Real.exp (-g_arch w) := by
      simp only [InfinitePlace.norm_embedding_eq]
      have hd := hfloor_diff harch_eq.1
      have hm := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hκ_pos.le)
      rw [mul_one, hκ_inv] at hm
      have hlhs :
          (κ w)⁻¹ * |κ w * Real.log (w (ξ_val p₁.1 p₁.2)) -
            κ w * Real.log (w (ξ_val p₂.1 p₂.2))| =
          |Real.log (w (ξ_val p₁.1 p₁.2)) - Real.log (w (ξ_val p₂.1 p₂.2))| := by
        rw [← mul_sub, abs_mul, abs_of_pos hκ_pos, inv_mul_cancel_left₀ hκ_pos.ne']
      rw [hκ_inv] at hlhs
      rwa [hlhs] at hm
    have harg_close :
        |Complex.arg (w.embedding (ξ_val p₁.1 p₁.2)) -
          Complex.arg (w.embedding (ξ_val p₂.1 p₂.2))| ≤ (1 / 4) * Real.exp (-g_arch w) := by
      have hd := hfloor_diff harch_eq.2
      have hm := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hκ_pos.le)
      rw [mul_one, hκ_inv] at hm
      have hlhs :
          (κ w)⁻¹ * |κ w * Complex.arg (w.embedding (ξ_val p₁.1 p₁.2)) -
            κ w * Complex.arg (w.embedding (ξ_val p₂.1 p₂.2))| =
          |Complex.arg (w.embedding (ξ_val p₁.1 p₁.2)) -
            Complex.arg (w.embedding (ξ_val p₂.1 p₂.2))| := by
        rw [← mul_sub, abs_mul, abs_of_pos hκ_pos, inv_mul_cancel_left₀ hκ_pos.ne']
      rw [hκ_inv] at hlhs
      rwa [hlhs] at hm
    have hemb₁_ne : w.embedding (ξ_val p₁.1 p₁.2) ≠ 0 :=
      (map_ne_zero w.embedding).mpr hξ₁_ne
    have hemb₂_ne : w.embedding (ξ_val p₂.1 p₂.2) ≠ 0 :=
      (map_ne_zero w.embedding).mpr hξ₂_ne
    have hpolar := complex_polar_ratio_sub_one_le hemb₁_ne hemb₂_ne (hg_nn w) hlog_close harg_close
    have hratio_eq :
        (((p₁.2 : 𝓞 K) : K) * (Γ p₁.1 / Γ p₂.1)) / ((p₂.2 : 𝓞 K) : K) =
          (ξ_val p₁.1 p₁.2) / (ξ_val p₂.1 p₂.2) := by
      dsimp only [ξ_val, ξ_rel]
      rw [hid_eq]
      have hΓ₀_ne : Γ (j_base (𝔟 p₂.1)) ≠ 0 := hΓ_ne _
      have hΓ₂_ne : Γ p₂.1 ≠ 0 := hΓ_ne _
      have hα₂_ne : ((p₂.2 : 𝓞 K) : K) ≠ 0 :=
        RingOfIntegers.coe_ne_zero_iff.mpr (hα_ne p₂.2 hα₂_mem)
      field_simp [hΓ₀_ne, hΓ₂_ne, hα₂_ne]
    rw [hratio_eq, ← InfinitePlace.norm_embedding_eq, map_sub, map_div₀, map_one]
    exact hpolar
  have hpair_err :
      ∀ {p₁ p₂ : ℕ × 𝓞 K}, p₁ ∈ Fiber → p₂ ∈ Fiber →
        ∀ u ∈ P_y, |p_err p₁.1 u - p_err p₂.1 u| ≤ 1 / (μ : ℝ) := by
    intro p₁ p₂ hp₁ hp₂ u hu
    have hΦ_eq : Φ p₁ = Φ p₂ := by
      rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
    have herr_eq : Φ_err p₁ ⟨u, hu⟩ = Φ_err p₂ ⟨u, hu⟩ :=
      congr_fun (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hΦ_eq).2).2).2 ⟨u, hu⟩
    dsimp only [Φ_err] at herr_eq
    have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ)
    have ha1 := Int.floor_le ((μ : ℝ) * (1 / 2 - p_err p₁.1 u))
    have ha2 := (Int.lt_floor_add_one ((μ : ℝ) * (1 / 2 - p_err p₁.1 u))).le
    have hb1 := Int.floor_le ((μ : ℝ) * (1 / 2 - p_err p₂.1 u))
    have hb2 := (Int.lt_floor_add_one ((μ : ℝ) * (1 / 2 - p_err p₂.1 u))).le
    rw [herr_eq] at ha1 ha2
    have hdiff : |(μ : ℝ) * (p_err p₁.1 u - p_err p₂.1 u)| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hμ_pos] at hdiff
    rwa [le_div_iff₀' hμ_pos]
  -- 5. Product-Formula injectivity of `Prod.fst` on `Fiber`
  have hfst_inj : Set.InjOn Prod.fst (Fiber : Set (ℕ × 𝓞 K)) := by
    intro p₁ hp₁ p₂ hp₂ hj_eq
    have hp₁F : p₁ ∈ Fiber := Finset.mem_coe.mp hp₁
    have hp₂F : p₂ ∈ Fiber := Finset.mem_coe.mp hp₂
    refine Prod.ext hj_eq ?_
    · by_contra hα_diff
      set Δα : 𝓞 K := p₁.2 - p₂.2
      have hΔ_ne : ((Δα : 𝓞 K) : K) ≠ 0 :=
        RingOfIntegers.coe_ne_zero_iff.mpr (sub_ne_zero.mpr hα_diff)
      have hfin_le :
          (∏ᶠ v : FinitePlace K, v ((Δα : 𝓞 K) : K)) ≤ ∏ v ∈ S_fin, δ_fin v := by
        have hpt_S : ∀ v ∈ S_fin, v ((Δα : 𝓞 K) : K) ≤ δ_fin v := by
          intro v hv
          have hr := hpair_res hp₁F hp₂F v hv
          rw [hj_eq, div_self (hΓ_ne p₂.1), mul_one] at hr
          dsimp only [Δα]
          push_cast
          exact hr
        have hpt_all : ∀ v : FinitePlace K, v ((Δα : 𝓞 K) : K) ≤ 1 := by
          intro v
          rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
          exact FinitePlace.norm_le_one K v.maximalIdeal Δα
        let U := S_fin ∪ (FinitePlace.hasFiniteMulSupport hΔ_ne).toFinset
        have hfp :
            (∏ᶠ v : FinitePlace K, v ((Δα : 𝓞 K) : K)) =
              ∏ v ∈ U, v ((Δα : 𝓞 K) : K) := by
          refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
          exact Finset.mem_coe.mpr (Finset.mem_union_right _
            ((Set.Finite.mem_toFinset _).mpr hv))
        rw [hfp]
        calc
          (∏ v ∈ U, v ((Δα : 𝓞 K) : K))
            ≤ ∏ v ∈ S_fin, v ((Δα : 𝓞 K) : K) := by
              rw [← Finset.prod_sdiff (Finset.subset_union_left (s₁ := S_fin))]
              have hsdiff_le : (∏ v ∈ U \ S_fin, v ((Δα : 𝓞 K) : K)) ≤ 1 :=
                Finset.prod_le_one₀ (fun v _ => apply_nonneg v _) fun v _ => hpt_all v
              have hS_nn : 0 ≤ ∏ v ∈ S_fin, v ((Δα : 𝓞 K) : K) :=
                Finset.prod_nonneg fun v _ => apply_nonneg v _
              nlinarith
          _ ≤ ∏ v ∈ S_fin, δ_fin v :=
              Finset.prod_le_prod₀ (fun v _ => apply_nonneg v _) hpt_S
      have hα₁_mem : p₁.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁F).1).2
      have hα₂_mem : p₂.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂F).1).2
      have harch_le :
          (∏ w : InfinitePlace K, w ((Δα : 𝓞 K) : K) ^ w.mult) ≤
            (2 * B_arch) ^ n *
              Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
        have hpt_w :
            ∀ w : InfinitePlace K,
              w ((Δα : 𝓞 K) : K) ≤ (2 * B_arch) * Real.exp (-g_arch w) := by
          intro w
          by_cases hgw : 0 < g_arch w
          · have ha := hpair_arch hp₁F hp₂F w hgw
            rw [hj_eq, div_self (hΓ_ne p₂.1), mul_one] at ha
            have hα₂_ne : ((p₂.2 : 𝓞 K) : K) ≠ 0 :=
              RingOfIntegers.coe_ne_zero_iff.mpr (hα_ne p₂.2 hα₂_mem)
            have hwα₂ : w ((p₂.2 : 𝓞 K) : K) ≤ B_arch := (hw_bounds p₂.2 hα₂_mem w).2
            have heq : ((Δα : 𝓞 K) : K) =
                (((p₁.2 : 𝓞 K) : K) / ((p₂.2 : 𝓞 K) : K) - 1) * ((p₂.2 : 𝓞 K) : K) := by
              dsimp only [Δα]
              push_cast
              field_simp [hα₂_ne]
            rw [heq, map_mul, mul_comm]
            calc
              w ((p₂.2 : 𝓞 K) : K) * w (((p₁.2 : 𝓞 K) : K) / ((p₂.2 : 𝓞 K) : K) - 1)
                ≤ B_arch * Real.exp (-g_arch w) :=
                  mul_le_mul hwα₂ ha (apply_nonneg w _) (by positivity)
              _ ≤ (2 * B_arch) * Real.exp (-g_arch w) :=
                  mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          · have hgw0 : g_arch w = 0 := le_antisymm (le_of_not_gt hgw) (hg_nn w)
            rw [hgw0, neg_zero, Real.exp_zero, mul_one]
            have hw1 := (hw_bounds p₁.2 hα₁_mem w).2
            have hw2 := (hw_bounds p₂.2 hα₂_mem w).2
            have hsub : ((Δα : 𝓞 K) : K) = ((p₁.2 : 𝓞 K) : K) + (-((p₂.2 : 𝓞 K) : K)) := by
              dsimp only [Δα]; push_cast; ring
            rw [hsub]
            have htri :
                w (((p₁.2 : 𝓞 K) : K) + (-((p₂.2 : 𝓞 K) : K))) ≤
                  w ((p₁.2 : 𝓞 K) : K) + w (-((p₂.2 : 𝓞 K) : K)) :=
              w.val.add_le _ _
            have hneg : w (-((p₂.2 : 𝓞 K) : K)) = w ((p₂.2 : 𝓞 K) : K) := w.val.map_neg _
            linarith
        calc
          (∏ w : InfinitePlace K, w ((Δα : 𝓞 K) : K) ^ w.mult)
            ≤ ∏ w : InfinitePlace K,
                ((2 * B_arch) ^ w.mult * Real.exp (-((w.mult : ℝ) * g_arch w))) := by
              refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) fun w _ => ?_
              have hp := pow_le_pow_left₀ (apply_nonneg w _) (hpt_w w) w.mult
              rw [mul_pow, ← Real.exp_nat_mul] at hp
              simpa [mul_neg] using hp
          _ = (2 * B_arch) ^ n *
                Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
              rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
                InfinitePlace.sum_mult_eq, ← Real.exp_sum, Finset.sum_neg_distrib]
      have hpf := NumberField.prod_abs_eq_one hΔ_ne
      have h1_le :
          (1 : ℝ) ≤
            (2 * B_arch) ^ n *
              Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) *
              ∏ v ∈ S_fin, δ_fin v := by
        have hm := mul_le_mul harch_le hfin_le
          (finprod_nonneg fun v => apply_nonneg v _)
          (mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le)
        rwa [hpf] at hm
      have hδ_exp :
          (∏ v ∈ S_fin, δ_fin v) =
            Real.exp (-∑ v ∈ S_fin,
              (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
        refine Finset.prod_congr rfl fun v _ => ?_
        dsimp only [δ_fin]
        have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
          exact_mod_cast
            (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
        rw [← neg_mul, mul_comm (-(e_fin v : ℝ)), Real.exp_mul, Real.exp_log hN_pos,
          Real.rpow_neg hN_pos.le, Real.rpow_natCast]
      rw [hδ_exp] at h1_le
      have h1_exp : (1 : ℝ) ≤ (2 * B_arch) ^ n * Real.exp (-G_tot) := by
        have hrw :
            (2 * B_arch) ^ n *
              Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) *
              Real.exp (-∑ v ∈ S_fin,
                (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
            (2 * B_arch) ^ n * Real.exp (-G_tot) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          dsimp only [G_tot]; ring
        rwa [hrw] at h1_le
      have hlog1 := Real.log_nonneg h1_exp
      rw [Real.log_mul (pow_pos (by positivity) _).ne' (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp] at hlog1
      linarith [hG_gt]
  -- 6. Project `Fiber` to `Jset` and define `ρ_map`
  let Jset : Finset ℕ := Fiber.image Prod.fst
  have hJset_ne : Jset.Nonempty := hFiber_ne.image Prod.fst
  have hJset_sub : Jset ⊆ Finset.Icc 1 J := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hJset_card_eq : Jset.card = Fiber.card := Finset.card_image_of_injOn hfst_inj
  have hJset_card_bound :
      (J : ℝ) * (M_shell : ℝ) ≤
        (Jset.card : ℝ) *
          (((B_id : ℝ) ^ (n + 1)) * ((μ : ℝ) ^ P_y.card) *
            ((544 * L_tot) ^ n) * Real.exp G_tot) := by
    have h1 : (Domain.card : ℝ) ≤ (BucketSet.card : ℝ) * (Fiber.card : ℝ) := by
      exact_mod_cast hDom_le_mul
    rw [hDom_card, ← hJset_card_eq] at h1
    push_cast at h1
    calc
      (J : ℝ) * (M_shell : ℝ)
        ≤ (BucketSet.card : ℝ) * (Jset.card : ℝ) := h1
      _ = (Jset.card : ℝ) * (BucketSet.card : ℝ) := mul_comm _ _
      _ ≤ (Jset.card : ℝ) *
            (((B_id : ℝ) ^ (n + 1)) * ((μ : ℝ) ^ P_y.card) *
              ((544 * L_tot) ^ n) * Real.exp G_tot) :=
          mul_le_mul_of_nonneg_left hBucket_le (Nat.cast_nonneg _)
  let ρ_map : ℕ → 𝓞 K :=
    fun j => if hj : j ∈ Jset then ((Finset.mem_image.mp hj).choose).2 else 0
  have hpair_mem : ∀ {j : ℕ} (hj : j ∈ Jset), (j, ρ_map j) ∈ Fiber := by
    intro j hj
    dsimp only [ρ_map]
    simp only [hj, ↓reduceDIte]
    have hspec := (Finset.mem_image.mp hj).choose_spec
    have heq : (j, ((Finset.mem_image.mp hj).choose).2) = (Finset.mem_image.mp hj).choose :=
      Prod.ext hspec.2.symm rfl
    rw [heq]
    exact hspec.1
  refine ⟨Jset, ρ_map, hJset_ne, hJset_sub, hJset_card_bound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact hα_ne (ρ_map j) (Finset.mem_product.mp (Finset.mem_filter.mp (hpair_mem hj)).1).2
  · intro j hj w
    exact hw_bounds (ρ_map j) (Finset.mem_product.mp (Finset.mem_filter.mp (hpair_mem hj)).1).2 w
  · intro j₁ hj₁ j₂ hj₂
    exact hpair_id (hpair_mem hj₁) (hpair_mem hj₂)
  · intro j₁ hj₁ j₂ hj₂ u hu
    exact hpair_err (hpair_mem hj₁) (hpair_mem hj₂) u hu
  · intro j₁ hj₁ j₂ hj₂ v hv
    exact hpair_res (hpair_mem hj₁) (hpair_mem hj₂) v hv
  · intro j₁ hj₁ j₂ hj₂ w hgw
    exact hpair_arch (hpair_mem hj₁) (hpair_mem hj₂) w hgw

end TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
