module

public import TruthMines.FanoThreefold43Manin.XZQuadPartition

/-!
# Step 4c-2a: Unified Regime 1 & Regime 2 Dyadic Sublattice-to-Integral Assembly

This module evaluates `discHypBranch1 B X_lo X_hi Z_lo Z_hi k g` and
`discHypBranch2 B X_lo X_hi Z_lo Z_hi k g` on every active dyadic box `(X_lo, X_hi] × (Z_lo, Z_hi]`
in both regimes (`X_lo ≤ Z_lo` via linear `z`-sublattices and `Z_lo < X_lo` via `XZQuadPartition`
cyclic `x`-sublattices, squarefull remainder bounds, Dual Pólya–Vinogradov character cancellation,
and mod-`m₂` double-counting period expectation), proving that **both** regimes converge to the
identical local density `xzLocalDensity (M₀ * n) * contHypInt` up to an error summing to
`O(B (log B)² (log log B)²)`.
-/

open scoped BigOperators Classical ENNReal Pointwise Topology
open MeasureTheory

@[expose] public noncomputable section

namespace TruthMines.FanoThreefold43Manin

/-! ### Section 1: Unified Dyadic Hyperbola Terms, Fubini Slices & Local Sieve Density -/

/-- Upper-half-plane `ℓ_∞`-annulus `{ p ∈ ℝ × ℝ | 0 < p.2 ∧ R_lo < ‖p‖_∞ ≤ R_hi }`. -/
def contHalfPlaneAnnulus (R_lo R_hi : ℕ) : Set (ℝ × ℝ) :=
  { p | 0 < p.2 ∧ (R_lo : ℝ) < realNorm2 p ∧ realNorm2 p ≤ (R_hi : ℝ) }

lemma measurableSet_contHalfPlaneAnnulus (R_lo R_hi : ℕ) :
    MeasurableSet (contHalfPlaneAnnulus R_lo R_hi) := by
  have hnorm : Continuous realNorm2 :=
    (continuous_fst.abs).max (continuous_snd.abs)
  have h1 : MeasurableSet { p : ℝ × ℝ | 0 < p.2 } :=
    isOpen_lt continuous_const continuous_snd |>.measurableSet
  have h2 : MeasurableSet { p : ℝ × ℝ | (R_lo : ℝ) < realNorm2 p } :=
    isOpen_lt continuous_const hnorm |>.measurableSet
  have h3 : MeasurableSet { p : ℝ × ℝ | realNorm2 p ≤ (R_hi : ℝ) } :=
    isClosed_le hnorm continuous_const |>.measurableSet
  exact h1.inter (h2.inter h3)

lemma volume_contHalfPlaneAnnulus_ne_top_and_le (R_lo R_hi : ℕ) :
    volume (contHalfPlaneAnnulus R_lo R_hi) ≠ ⊤ ∧
      MeasureTheory.volume.real (contHalfPlaneAnnulus R_lo R_hi) ≤ 4 * ((R_hi : ℝ) ^ 2) := by
  have hsub : contHalfPlaneAnnulus R_lo R_hi ⊆
      Set.Icc (-(R_hi : ℝ)) (R_hi : ℝ) ×ˢ Set.Icc (-(R_hi : ℝ)) (R_hi : ℝ) := by
    intro p ⟨_, _, hhi⟩
    exact ⟨abs_le.mp ((le_max_left _ _).trans hhi),
      abs_le.mp ((le_max_right _ _).trans hhi)⟩
  have hbox_vol :
      volume (Set.Icc (-(R_hi : ℝ)) (R_hi : ℝ) ×ˢ Set.Icc (-(R_hi : ℝ)) (R_hi : ℝ)) =
        ENNReal.ofReal (4 * ((R_hi : ℝ) ^ 2)) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by have : (0 : ℝ) ≤ (R_hi : ℝ) := Nat.cast_nonneg R_hi; linarith)]
    congr 1; ring
  have hfin : volume (contHalfPlaneAnnulus R_lo R_hi) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hbox_vol]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
  have hle : MeasureTheory.volume.real (contHalfPlaneAnnulus R_lo R_hi) ≤
      4 * ((R_hi : ℝ) ^ 2) := by
    calc MeasureTheory.volume.real (contHalfPlaneAnnulus R_lo R_hi)
        ≤ MeasureTheory.volume.real
            (Set.Icc (-(R_hi : ℝ)) (R_hi : ℝ) ×ˢ Set.Icc (-(R_hi : ℝ)) (R_hi : ℝ)) :=
          MeasureTheory.measureReal_mono hsub (by rw [hbox_vol]; exact ENNReal.ofReal_ne_top)
      _ = 4 * ((R_hi : ℝ) ^ 2) := by
          rw [MeasureTheory.measureReal_def, hbox_vol, ENNReal.toReal_ofReal (by positivity)]
  exact ⟨hfin, hle⟩

/-- Unified discrete dyadic hyperbola inner sum at congruence modulus `m` and scale `(E₀, c_inv, S_cut)`. -/
def discHypTerm (B : ℝ) (X_lo X_hi Z_lo Z_hi m : ℕ) (E₀ c_inv S_cut : ℝ) : ℝ :=
  ∑ xz ∈ (discDyadXZPairs X_lo X_hi Z_lo Z_hi m).filter
      (fun xz => S_cut ≤ |sQuadReal (intCast2 xz.2) (intCast2 xz.1)|),
    normShavedYArea B (Nat.floor B : ℝ)
      (hypScaleE E₀ c_inv (intCast2 xz.1) (intCast2 xz.2))
      (intCast2 xz.1) (intCast2 xz.2)

/-- Unified continuous dyadic hyperbola integral at scale `(E₀, c_inv, S_cut)`. -/
def contHypInt (B : ℝ) (X_lo X_hi Z_lo Z_hi : ℕ) (E₀ c_inv S_cut : ℝ) : ℝ :=
  ∫ p in (contDyadXZBox X_lo X_hi Z_lo Z_hi) ∩
      { p | S_cut ≤ |sQuadReal p.2 p.1| },
    normShavedYArea B (Nat.floor B : ℝ)
      (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2

lemma discHypBranch1_eq_sum_discHypTerm (B : ℝ) (X_lo X_hi Z_lo Z_hi k g : ℕ) :
    discHypBranch1 B X_lo X_hi Z_lo Z_hi k g =
      ∑ e₁ ∈ Finset.Icc 1 (hypNMax X_hi Z_hi (hypM0 k g)),
        (1 / (k : ℝ)) *
          discHypTerm B X_lo X_hi Z_lo Z_hi (hypM0 k g * e₁)
            ((dyPrime k g * e₁ : ℕ) : ℝ) 0 ((hypM0 k g * e₁ ^ 2 : ℕ) : ℝ) := by
  unfold discHypBranch1 discHypTerm
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  congr 1
  have hfilt :
      (discDyadXZPairs X_lo X_hi Z_lo Z_hi (hypM0 k g * e₁)).filter
        (fun xz => hypM0 k g * e₁ ^ 2 ≤ (sQuad xz.2 xz.1).natAbs) =
      (discDyadXZPairs X_lo X_hi Z_lo Z_hi (hypM0 k g * e₁)).filter
        (fun xz => ((hypM0 k g * e₁ ^ 2 : ℕ) : ℝ) ≤
          |sQuadReal (intCast2 xz.2) (intCast2 xz.1)|) := by
    refine Finset.filter_congr fun xz _ => ?_
    rw [sQuadReal_intCast2, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Nat.cast_le]
  rw [hfilt]
  refine Finset.sum_congr rfl fun xz _ => ?_
  simp [hypScaleE]

lemma discHypBranch2_eq_sum_discHypTerm (B : ℝ) (X_lo X_hi Z_lo Z_hi k g : ℕ) :
    discHypBranch2 B X_lo X_hi Z_lo Z_hi k g =
      ∑ q₁ ∈ Finset.Icc 1 (hypNMax X_hi Z_hi (hypM0 k g)),
        (1 / (k : ℝ)) *
          discHypTerm B X_lo X_hi Z_lo Z_hi (hypM0 k g * q₁)
            0 (1 / ((k * q₁ : ℕ) : ℝ)) ((hypM0 k g * q₁ * (q₁ + 1) : ℕ) : ℝ) := by
  unfold discHypBranch2 discHypTerm
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  congr 1
  have hfilt :
      (discDyadXZPairs X_lo X_hi Z_lo Z_hi (hypM0 k g * q₁)).filter
        (fun xz => hypM0 k g * q₁ * (q₁ + 1) ≤ (sQuad xz.2 xz.1).natAbs) =
      (discDyadXZPairs X_lo X_hi Z_lo Z_hi (hypM0 k g * q₁)).filter
        (fun xz => ((hypM0 k g * q₁ * (q₁ + 1) : ℕ) : ℝ) ≤
          |sQuadReal (intCast2 xz.2) (intCast2 xz.1)|) := by
    refine Finset.filter_congr fun xz _ => ?_
    rw [sQuadReal_intCast2, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Nat.cast_le]
  rw [hfilt]
  refine Finset.sum_congr rfl fun xz _ => ?_
  unfold hypScaleE
  ring_nf

private lemma integrable_indicator_contHypInt {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi : ℕ} (hX_lo : 1 ≤ X_lo) (hZ_lo : 2 ≤ Z_lo)
    (E₀ c_inv S_cut : ℝ) :
    let D_tot : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (contDyadXZBox X_lo X_hi Z_lo Z_hi) ∩ { p | S_cut ≤ |sQuadReal p.2 p.1| }
    MeasurableSet D_tot ∧
    Integrable (D_tot.indicator fun p =>
      normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2) volume := by
  intro D_tot
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hB1 : (1 : ℝ) ≤ B := le_trans (by norm_num : (1 : ℝ) ≤ 33)
    ((by norm_num : (33 : ℝ) ≤ 32 + 1).trans ((Real.add_one_le_exp 32).trans hB))
  have hH_pos : 0 < (Nat.floor B : ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr hB1
  have hH_hi : (Nat.floor B : ℝ) ≤ 2 * B :=
    (Nat.floor_le hB_pos.le).trans (by linarith)
  have hS_meas : MeasurableSet { p : (ℝ × ℝ) × (ℝ × ℝ) | S_cut ≤ |sQuadReal p.2 p.1| } := by
    have hcont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |sQuadReal p.2 p.1|) := by
      unfold sQuadReal
      have hx1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 := continuous_fst.comp continuous_fst
      have hx2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2 := continuous_snd.comp continuous_fst
      have hz1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1 := continuous_fst.comp continuous_snd
      have hz2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2 := continuous_snd.comp continuous_snd
      exact ((hz2.mul (hx1.pow 2)).sub (hz1.mul (hx2.pow 2))).abs
    exact isClosed_le continuous_const hcont |>.measurableSet
  have hD_meas : MeasurableSet D_tot :=
    (measurableSet_contDyadXZBox X_lo X_hi Z_lo Z_hi).inter hS_meas
  have hD_sub : D_tot ⊆ contHalfPlaneAnnulus X_lo X_hi ×ˢ contHalfPlaneAnnulus Z_lo Z_hi := by
    intro ⟨ξ, ζ⟩ ⟨⟨hξ2, hζ2, hξ_lo, hξ_hi, hζ_lo, hζ_hi⟩, _⟩
    exact ⟨⟨hξ2, hξ_lo, hξ_hi⟩, ⟨hζ2, hζ_lo, hζ_hi⟩⟩
  have hD_fin : volume D_tot ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hD_sub)
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (volume_contHalfPlaneAnnulus_ne_top_and_le X_lo X_hi).1
      (volume_contHalfPlaneAnnulus_ne_top_and_le Z_lo Z_hi).1
  have hf_meas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2) :=
    (measurable_normShavedYArea B (Nat.floor B : ℝ)).comp
      ((measurable_hypScaleE E₀ c_inv).prodMk measurable_id)
  let M_cap : ℝ := 64 * (Nat.floor B : ℝ) * Real.log B
  have hInt_on : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2) D_tot volume := by
    refine Integrable.mono' (integrableOn_const (hs := hD_fin) (C := M_cap))
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD_meas] with ⟨ξ, ζ⟩ ⟨⟨_, _, hξ_lo, _, hζ_lo, _⟩, _⟩
    have hξ1 : 1 ≤ realNorm2 ξ := (by exact_mod_cast hX_lo : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ_lo.le
    have hζ2_ge : 2 ≤ realNorm2 ζ := (by exact_mod_cast hZ_lo : (2 : ℝ) ≤ (Z_lo : ℝ)).trans hζ_lo.le
    rw [Real.norm_eq_abs, abs_of_nonneg (normShavedYArea_nonneg _ _ _ _ _)]
    calc normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ
        ≤ M_cap / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) :=
          normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ2_ge
      _ ≤ M_cap / 1 := div_le_div_of_nonneg_left (by dsimp [M_cap]; positivity) zero_lt_one
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hξ1) (one_le_pow₀ (by linarith : (1 : ℝ) ≤ realNorm2 ζ)))
      _ = M_cap := div_one _
  exact ⟨hD_meas, (integrable_indicator_iff hD_meas).mpr hInt_on⟩

/-- Iterated Fubini representation of `contHypInt` integrating `ζ ∈ contZSliceSet` inside `ξ`. -/
lemma contHypInt_eq_iterated_z {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi : ℕ} (hX_lo : 1 ≤ X_lo) (hZ_lo : 2 ≤ Z_lo)
    (E₀ c_inv S_cut : ℝ) :
    contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut =
      ∫ ξ in contHalfPlaneAnnulus X_lo X_hi,
        ∫ ζ in contZSliceSet Z_lo Z_hi S_cut ξ,
          normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ := by
  obtain ⟨hD_meas, hInt⟩ := integrable_indicator_contHypInt hB hX_lo hZ_lo E₀ c_inv S_cut
  let D_tot : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (contDyadXZBox X_lo X_hi Z_lo Z_hi) ∩ { p | S_cut ≤ |sQuadReal p.2 p.1| }
  unfold contHypInt
  change ∫ p in D_tot, _ = _
  rw [← MeasureTheory.integral_indicator hD_meas, Measure.volume_eq_prod,
      MeasureTheory.integral_prod _ hInt,
      ← MeasureTheory.integral_indicator (measurableSet_contHalfPlaneAnnulus X_lo X_hi)]
  refine congrArg (fun fn : (ℝ × ℝ) → ℝ => ∫ ξ, fn ξ) (funext fun ξ => ?_)
  by_cases hξ : ξ ∈ contHalfPlaneAnnulus X_lo X_hi
  · rw [Set.indicator_of_mem hξ,
        ← MeasureTheory.integral_indicator (measurableSet_contZSliceSet Z_lo Z_hi S_cut ξ)]
    refine congrArg (fun fn : (ℝ × ℝ) → ℝ => ∫ ζ, fn ζ) (funext fun ζ => ?_)
    have hiff : (ξ, ζ) ∈ D_tot ↔ ζ ∈ contZSliceSet Z_lo Z_hi S_cut ξ := by
      obtain ⟨h1, h2, h3⟩ := hξ
      simp only [D_tot, contDyadXZBox, contZSliceSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    by_cases hζ : ζ ∈ contZSliceSet Z_lo Z_hi S_cut ξ
    · rw [Set.indicator_of_mem (hiff.mpr hζ), Set.indicator_of_mem hζ]
    · rw [Set.indicator_of_notMem (mt hiff.mp hζ), Set.indicator_of_notMem hζ]
  · rw [Set.indicator_of_notMem hξ]
    have hzero : (fun ζ : ℝ × ℝ =>
        (D_tot.indicator (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
          normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2)) (ξ, ζ)) =
        fun _ => (0 : ℝ) := by
      ext ζ
      exact Set.indicator_of_notMem (fun (hmem : (ξ, ζ) ∈ D_tot) => hξ ⟨hmem.1.1, hmem.1.2.2.1, hmem.1.2.2.2.1⟩) _
    rw [hzero, MeasureTheory.integral_zero]

/-- Iterated Fubini representation of `contHypInt` integrating `ξ ∈ contXSliceSet` inside `ζ`. -/
lemma contHypInt_eq_iterated_x {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi : ℕ} (hX_lo : 1 ≤ X_lo) (hZ_lo : 2 ≤ Z_lo)
    (E₀ c_inv S_cut : ℝ) :
    contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut =
      ∫ ζ in contHalfPlaneAnnulus Z_lo Z_hi,
        ∫ ξ in contXSliceSet X_lo X_hi S_cut ζ,
          normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ := by
  obtain ⟨hD_meas, hInt⟩ := integrable_indicator_contHypInt hB hX_lo hZ_lo E₀ c_inv S_cut
  let D_tot : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (contDyadXZBox X_lo X_hi Z_lo Z_hi) ∩ { p | S_cut ≤ |sQuadReal p.2 p.1| }
  unfold contHypInt
  change ∫ p in D_tot, _ = _
  rw [← MeasureTheory.integral_indicator hD_meas, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_symm _ hInt,
      ← MeasureTheory.integral_indicator (measurableSet_contHalfPlaneAnnulus Z_lo Z_hi)]
  refine congrArg (fun fn : (ℝ × ℝ) → ℝ => ∫ ζ, fn ζ) (funext fun ζ => ?_)
  by_cases hζ : ζ ∈ contHalfPlaneAnnulus Z_lo Z_hi
  · rw [Set.indicator_of_mem hζ,
        ← MeasureTheory.integral_indicator (measurableSet_contXSliceSet X_lo X_hi S_cut ζ)]
    refine congrArg (fun fn : (ℝ × ℝ) → ℝ => ∫ ξ, fn ξ) (funext fun ξ => ?_)
    have hiff : (ξ, ζ) ∈ D_tot ↔ ξ ∈ contXSliceSet X_lo X_hi S_cut ζ := by
      obtain ⟨h1, h2, h3⟩ := hζ
      simp only [D_tot, contDyadXZBox, contXSliceSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    by_cases hξ : ξ ∈ contXSliceSet X_lo X_hi S_cut ζ
    · rw [Set.indicator_of_mem (hiff.mpr hξ), Set.indicator_of_mem hξ]
    · rw [Set.indicator_of_notMem (mt hiff.mp hξ), Set.indicator_of_notMem hξ]
  · rw [Set.indicator_of_notMem hζ]
    have hzero : (fun ξ : ℝ × ℝ =>
        (D_tot.indicator (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
          normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2)) (ξ, ζ)) =
        fun _ => (0 : ℝ) := by
      ext ξ
      exact Set.indicator_of_notMem (fun (hmem : (ξ, ζ) ∈ D_tot) => hζ ⟨hmem.1.2.1, hmem.1.2.2.2.2.1, hmem.1.2.2.2.2.2⟩) _
    rw [hzero, MeasureTheory.integral_zero]

/-! ### Subsection 1.2: `primLatConst`, `xzLocalDensity` & Finite-Prime-Set Möbius Series -/

/-- General term `μ(ℓ) / ℓ²` (`0` at `ℓ = 0`) of the primitive 2D lattice density `6 / π²`. -/
def primLatTerm (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then 0 else (ArithmeticFunction.moebius ℓ : ℝ) / ((ℓ : ℝ) ^ 2)

/-- Infinite primitive lattice density `∑'_{ℓ = 1}^∞ μ(ℓ) / ℓ² = ∏_p (1 - 1 / p²)`. -/
def primLatConst : ℝ :=
  ∑' ℓ : ℕ, primLatTerm ℓ

/-- Local `(x, z)` congruence density `D(m) = (primLatConst² / m) * ∏_{p ∣ m} (p / (p + 1))`. -/
def xzLocalDensity (m : ℕ) : ℝ :=
  if m = 0 then 0
  else (primLatConst ^ 2 / (m : ℝ)) *
    ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))

lemma summable_primLatTerm : Summable primLatTerm := by
  refine Summable.of_norm_bounded (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)) fun ℓ => ?_
  rw [Real.norm_eq_abs]
  unfold primLatTerm
  by_cases h0 : ℓ = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ℓ)]
    calc |(ArithmeticFunction.moebius ℓ : ℝ)| / ((ℓ : ℝ) ^ 2)
        ≤ 1 / ((ℓ : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (abs_moebius_cast_le_one ℓ) (sq_nonneg _)
      _ = ((ℓ : ℝ) ^ 2)⁻¹ := one_div _

lemma sum_inv_sq_Ioc_le {L N : ℕ} (hL : 1 ≤ L) :
    (∑ ℓ ∈ Finset.Ioc L N, (1 : ℝ) / ((ℓ : ℝ) ^ 2)) ≤ 1 / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  by_cases hLN : L < N
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, N = L + d := ⟨N - L, by omega⟩
    clear hLN
    suffices h : ∀ t : ℕ,
        (∑ ℓ ∈ Finset.Ioc L (L + t), (1 : ℝ) / ((ℓ : ℝ) ^ 2)) ≤
          (1 : ℝ) / (L : ℝ) - (1 : ℝ) / ((L + t : ℕ) : ℝ) by
      refine (h d).trans ?_
      have : (0 : ℝ) ≤ (1 : ℝ) / ((L + d : ℕ) : ℝ) := by positivity
      linarith
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hsplit : Finset.Ioc L (L + (t + 1)) =
          insert (L + t + 1) (Finset.Ioc L (L + t)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : (L + t + 1) ∉ Finset.Ioc L (L + t) := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hp1 : (0 : ℝ) < ((L + t : ℕ) : ℝ) := by positivity
      have hp2 : (0 : ℝ) < ((L + t + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / (((L + t + 1 : ℕ) : ℝ) ^ 2) ≤
          (1 : ℝ) / ((L + t : ℕ) : ℝ) - (1 : ℝ) / ((L + t + 1 : ℕ) : ℝ) := by
        have hdiff : (1 : ℝ) / ((L + t : ℕ) : ℝ) - (1 : ℝ) / ((L + t + 1 : ℕ) : ℝ) =
            (1 : ℝ) / (((L + t : ℕ) : ℝ) * ((L + t + 1 : ℕ) : ℝ)) := by
          field_simp [hp1.ne', hp2.ne']; push_cast; ring
        rw [hdiff]
        refine div_le_div_of_nonneg_left zero_le_one (mul_pos hp1 hp2) ?_
        have : ((L + t : ℕ) : ℝ) ≤ ((L + t + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ _)
        nlinarith
      have hcast_eq : ((L + (t + 1) : ℕ) : ℝ) = ((L + t + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show L + (t + 1) = L + t + 1 by omega)
      rw [hcast_eq]
      linarith
  · rw [Finset.Ioc_eq_empty hLN, Finset.sum_empty]
    positivity

lemma sum_gcd_div_sq_Ioc_le_reg {m L N : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    (∑ ℓ ∈ Finset.Ioc L N, (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) ≤
      (2 * (m.divisors.card : ℝ)) / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hpt : ∀ ℓ ∈ Finset.Ioc L N,
      (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2) ≤
        ∑ d ∈ m.divisors, if d ∣ ℓ then (d : ℝ) / ((ℓ : ℝ) ^ 2) else 0 := by
    intro ℓ _
    have hg_mem : Nat.gcd m ℓ ∈ m.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m ℓ, by omega⟩
    have hg_dvd : Nat.gcd m ℓ ∣ ℓ := Nat.gcd_dvd_right m ℓ
    have hle := Finset.single_le_sum
      (f := fun d : ℕ => if d ∣ ℓ then (d : ℝ) / ((ℓ : ℝ) ^ 2) else 0)
      (fun _ _ => by split_ifs <;> positivity) hg_mem
    simpa [hg_dvd] using hle
  calc (∑ ℓ ∈ Finset.Ioc L N, (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2))
      ≤ ∑ ℓ ∈ Finset.Ioc L N,
          ∑ d ∈ m.divisors, if d ∣ ℓ then (d : ℝ) / ((ℓ : ℝ) ^ 2) else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ d ∈ m.divisors,
          ∑ ℓ ∈ Finset.Ioc L N, if d ∣ ℓ then (d : ℝ) / ((ℓ : ℝ) ^ 2) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ _d ∈ m.divisors, (2 : ℝ) / (L : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        let S_d := (Finset.Ioc L N).filter (fun ℓ => d ∣ ℓ)
        rw [← Finset.sum_filter]
        change (∑ ℓ ∈ S_d, (d : ℝ) / ((ℓ : ℝ) ^ 2)) ≤ _
        by_cases hLd : d ≤ L
        · let K_lo : ℕ := L / d
          have hK1 : 1 ≤ K_lo := (Nat.le_div_iff_mul_le hd1).mpr (by simpa using hLd)
          have hinj : Set.InjOn (fun ℓ : ℕ => ℓ / d) (S_d : Set ℕ) := by
            intro a ha b hb heq
            dsimp only at heq
            have hda := (Finset.mem_filter.mp ha).2
            have hdb := (Finset.mem_filter.mp hb).2
            rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, heq]
          have himg_sub : S_d.image (fun ℓ => ℓ / d) ⊆ Finset.Ioc K_lo (N / d) := by
            intro r hr
            obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hr
            obtain ⟨hℓ_ioc, hdℓ⟩ := Finset.mem_filter.mp hℓ
            obtain ⟨hLℓ, hℓN⟩ := Finset.mem_Ioc.mp hℓ_ioc
            refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hℓN⟩
            by_contra hle_k
            have h1 : (ℓ / d) * d ≤ K_lo * d := Nat.mul_le_mul_right d (by omega)
            rw [Nat.div_mul_cancel hdℓ] at h1
            have h2 : K_lo * d ≤ L := Nat.div_mul_le_self L d
            omega
          have hrew : ∀ ℓ ∈ S_d,
              (d : ℝ) / ((ℓ : ℝ) ^ 2) =
                ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (((ℓ / d : ℕ) : ℝ) ^ 2)) := by
            intro ℓ hℓ
            have hdℓ := (Finset.mem_filter.mp hℓ).2
            have hmul : (ℓ : ℝ) = (d : ℝ) * ((ℓ / d : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mul_div_cancel' hdℓ).symm
            rw [hmul]; field_simp [hd_pos.ne']
          rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum,
            ← Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / ((r : ℝ) ^ 2)) hinj]
          have hsub_le :
              (∑ r ∈ S_d.image (fun ℓ => ℓ / d), (1 : ℝ) / ((r : ℝ) ^ 2)) ≤
                1 / (K_lo : ℝ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity).trans
              (sum_inv_sq_Ioc_le hK1)
          have hKd_gt : (L : ℝ) < (2 : ℝ) * (d : ℝ) * (K_lo : ℝ) := by
            have hlt : L < d * (K_lo + 1) := Nat.lt_mul_div_succ L hd1
            have hle2 : K_lo + 1 ≤ 2 * K_lo := by omega
            have hlt2 : L < d * (2 * K_lo) := lt_of_lt_of_le hlt (Nat.mul_le_mul_left d hle2)
            have hr : (L : ℝ) < ((d * (2 * K_lo) : ℕ) : ℝ) := by exact_mod_cast hlt2
            push_cast at hr; linarith
          have hK_pos : (0 : ℝ) < (K_lo : ℝ) := by exact_mod_cast hK1
          calc ((1 : ℝ) / (d : ℝ)) *
                (∑ r ∈ S_d.image (fun ℓ => ℓ / d), (1 : ℝ) / ((r : ℝ) ^ 2))
              ≤ ((1 : ℝ) / (d : ℝ)) * (1 / (K_lo : ℝ)) :=
                mul_le_mul_of_nonneg_left hsub_le (by positivity)
            _ = 1 / ((d : ℝ) * (K_lo : ℝ)) := by ring
            _ ≤ 2 / (L : ℝ) := by
                rw [div_le_div_iff₀ (mul_pos hd_pos hK_pos) hL_pos]
                linarith
        · have hL_lt_d : (L : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hLd)
          have hinj : Set.InjOn (fun ℓ : ℕ => ℓ / d) (S_d : Set ℕ) := by
            intro a ha b hb heq
            dsimp only at heq
            have hda := (Finset.mem_filter.mp ha).2
            have hdb := (Finset.mem_filter.mp hb).2
            rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, heq]
          have himg_sub : S_d.image (fun ℓ => ℓ / d) ⊆ Finset.Icc 1 (N / d) := by
            intro r hr
            obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hr
            obtain ⟨hℓ_ioc, hdℓ⟩ := Finset.mem_filter.mp hℓ
            obtain ⟨hLℓ, hℓN⟩ := Finset.mem_Ioc.mp hℓ_ioc
            refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hℓN⟩
            have hℓ_pos : 1 ≤ ℓ := by omega
            exact Nat.div_pos (Nat.le_of_dvd hℓ_pos hdℓ) hd1
          have hrew : ∀ ℓ ∈ S_d,
              (d : ℝ) / ((ℓ : ℝ) ^ 2) =
                ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (((ℓ / d : ℕ) : ℝ) ^ 2)) := by
            intro ℓ hℓ
            have hdℓ := (Finset.mem_filter.mp hℓ).2
            have hmul : (ℓ : ℝ) = (d : ℝ) * ((ℓ / d : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mul_div_cancel' hdℓ).symm
            rw [hmul]; field_simp [hd_pos.ne']
          rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum,
            ← Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / ((r : ℝ) ^ 2)) hinj]
          have hsub_le :
              (∑ r ∈ S_d.image (fun ℓ => ℓ / d), (1 : ℝ) / ((r : ℝ) ^ 2)) ≤ 2 :=
            (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity).trans
              (sum_inv_sq_Icc_le_two (N / d))
          calc ((1 : ℝ) / (d : ℝ)) *
                (∑ r ∈ S_d.image (fun ℓ => ℓ / d), (1 : ℝ) / ((r : ℝ) ^ 2))
              ≤ ((1 : ℝ) / (d : ℝ)) * 2 :=
                mul_le_mul_of_nonneg_left hsub_le (by positivity)
            _ = 2 / (d : ℝ) := by ring
            _ ≤ 2 / (L : ℝ) := div_le_div_of_nonneg_left (by norm_num) hL_pos hL_lt_d.le
    _ = (2 * (m.divisors.card : ℝ)) / (L : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma summable_primLatTerm_mul_bounded {w : ℕ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hw : ∀ ℓ : ℕ, |w ℓ| ≤ C) :
    Summable (fun ℓ : ℕ => primLatTerm ℓ * w ℓ) := by
  refine Summable.of_norm_bounded
    ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left C) fun ℓ => ?_
  rw [Real.norm_eq_abs, abs_mul]
  unfold primLatTerm
  by_cases h0 : ℓ = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ℓ)]
    calc (|(ArithmeticFunction.moebius ℓ : ℝ)| / ((ℓ : ℝ) ^ 2)) * |w ℓ|
        ≤ (1 / ((ℓ : ℝ) ^ 2)) * C :=
          mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_cast_le_one ℓ) (sq_nonneg _))
            (hw ℓ) (abs_nonneg _) (by positivity)
      _ = C * (((ℓ : ℝ) ^ 2)⁻¹) := by ring

/-- Master finite-prime-set Möbius `tsum` factorization:
for any finite set of primes `S` and weights `a, b : ℕ → ℝ`,
`∑' ℓ, primLatTerm ℓ * ∏_{p ∈ S} (if p ∣ ℓ then b p else a p) =
  primLatConst * ∏_{p ∈ S} ((a p - b p / p²) / (1 - 1 / p²))`. -/
lemma tsum_primLatTerm_mul_prod_eq (a b : ℕ → ℝ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    (∑' ℓ : ℕ, primLatTerm ℓ * ∏ p ∈ S, (if p ∣ ℓ then b p else a p)) =
      primLatConst * ∏ p ∈ S, ((a p - b p / ((p : ℝ) ^ 2)) / (1 - 1 / ((p : ℝ) ^ 2))) := by
  induction S using Finset.cons_induction with
  | empty =>
    simp [primLatConst]
  | cons p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    let Fs : ℕ → ℝ := fun ℓ => primLatTerm ℓ * ∏ q ∈ s, (if q ∣ ℓ then b q else a q)
    let Cs : ℝ := ∏ q ∈ s, (|a q| + |b q|)
    have hCs_nn : 0 ≤ Cs := Finset.prod_nonneg fun q _ => by positivity
    have hws_le : ∀ ℓ : ℕ, |(∏ q ∈ s, if q ∣ ℓ then b q else a q)| ≤ Cs := by
      intro ℓ
      rw [Finset.abs_prod]
      have hprod_le : ∀ (T : Finset ℕ) (f₁ f₂ : ℕ → ℝ),
          (∀ q ∈ T, 0 ≤ f₁ q) → (∀ q ∈ T, f₁ q ≤ f₂ q) →
          (∏ q ∈ T, f₁ q) ≤ ∏ q ∈ T, f₂ q := by
        intro T f₁ f₂ hnn hle
        induction T using Finset.cons_induction with
        | empty => simp
        | cons r rs hrs ihr =>
          rw [Finset.prod_cons, Finset.prod_cons]
          have h1 := hle r (Finset.mem_cons_self r rs)
          have h2 := ihr (fun q hq => hnn q (Finset.mem_cons_of_mem hq))
            (fun q hq => hle q (Finset.mem_cons_of_mem hq))
          exact mul_le_mul h1 h2
            (Finset.prod_nonneg fun q hq => hnn q (Finset.mem_cons_of_mem hq))
            ((hnn r (Finset.mem_cons_self r rs)).trans h1)
      exact hprod_le s _ _ (fun _ _ => abs_nonneg _) fun q _ => by
        split_ifs
        · exact le_add_of_nonneg_left (abs_nonneg _)
        · exact le_add_of_nonneg_right (abs_nonneg _)
    let G : ℕ → ℝ := fun ℓ => if p ∣ ℓ then 0 else Fs ℓ
    have hG_sum : Summable G := by
      have heq : G = fun ℓ => primLatTerm ℓ *
          (if p ∣ ℓ then 0 else ∏ q ∈ s, if q ∣ ℓ then b q else a q) := by
        ext ℓ; dsimp [G, Fs]; split_ifs <;> ring
      rw [heq]
      exact summable_primLatTerm_mul_bounded hCs_nn fun ℓ => by
        split_ifs
        · simpa using hCs_nn
        · exact hws_le ℓ
    have hstep : ∀ (u v : ℝ),
        (∑' ℓ : ℕ, Fs ℓ * (if p ∣ ℓ then v else u)) =
          (u - v / ((p : ℝ) ^ 2)) * (∑' r : ℕ, G r) := by
      intro u v
      let K : ℕ → ℝ := fun ℓ => if p ∣ ℓ then v * Fs ℓ else 0
      have hK_sum : Summable K := by
        have heq : K = fun ℓ => primLatTerm ℓ *
            (if p ∣ ℓ then v * (∏ q ∈ s, if q ∣ ℓ then b q else a q) else 0) := by
          ext ℓ; dsimp [K, Fs]; split_ifs <;> ring
        rw [heq]
        exact summable_primLatTerm_mul_bounded (mul_nonneg (abs_nonneg v) hCs_nn) fun ℓ => by
          split_ifs
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hws_le ℓ) (abs_nonneg v)
          · rw [abs_zero]; exact mul_nonneg (abs_nonneg v) hCs_nn
      have hsplit : (fun ℓ : ℕ => Fs ℓ * (if p ∣ ℓ then v else u)) =
          fun ℓ : ℕ => u * G ℓ + K ℓ := by
        ext ℓ; dsimp [G, K]; split_ifs <;> ring
      have hK_tsum : (∑' ℓ : ℕ, K ℓ) = -(v / ((p : ℝ) ^ 2)) * (∑' r : ℕ, G r) := by
        have hinj : Function.Injective (fun r : ℕ => p * r) := mul_right_injective₀ hp.ne_zero
        have hsupp : Function.support K ⊆ Set.range (fun r : ℕ => p * r) := by
          intro ℓ hne
          rw [Function.mem_support] at hne
          dsimp [K] at hne
          by_cases hdv : p ∣ ℓ
          · exact ⟨ℓ / p, Nat.mul_div_cancel' hdv⟩
          · simp [hdv] at hne
        rw [← hinj.tsum_eq hsupp]
        have hterm_pr : ∀ r : ℕ, K (p * r) = -(v / ((p : ℝ) ^ 2)) * G r := by
          intro r
          dsimp [K, G]
          simp only [dvd_mul_right p r, ↓reduceIte]
          by_cases hr0 : r = 0
          · subst hr0; simp [Fs, primLatTerm]
          · by_cases hpr : p ∣ r
            · simp only [hpr, ↓reduceIte, mul_zero]
              have hnsq : ¬ Squarefree (p * r) := fun hsq =>
                hp.not_isUnit (hsq p (mul_dvd_mul_left p hpr))
              have hm0 : ArithmeticFunction.moebius (p * r) = 0 :=
                ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
              dsimp [Fs, primLatTerm]
              simp [hm0]
            · simp only [hpr, ↓reduceIte]
              have hcop : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hpr
              have hmoeb : (ArithmeticFunction.moebius (p * r) : ℝ) =
                  -(ArithmeticFunction.moebius r : ℝ) := by
                have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
                rw [hm, ArithmeticFunction.moebius_apply_prime hp]
                push_cast; ring
              have hprod_eq :
                  (∏ q ∈ s, if q ∣ p * r then b q else a q) =
                    ∏ q ∈ s, if q ∣ r then b q else a q := by
                refine Finset.prod_congr rfl fun q hq => ?_
                have hq_pr : q.Prime := hs q hq
                have hcop_qp : Nat.Coprime q p :=
                  hq_pr.coprime_iff_not_dvd.mpr fun hdv =>
                    hps (((Nat.prime_dvd_prime_iff_eq hq_pr hp).mp hdv).symm ▸ hq)
                have hiff : q ∣ p * r ↔ q ∣ r :=
                  ⟨fun h => hcop_qp.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h p⟩
                by_cases hqr : q ∣ r
                · simp [hqr, hiff.mpr hqr]
                · have hnot_pr : ¬ (q ∣ p * r) := mt hiff.mp hqr
                  simp [hqr, hnot_pr]
              have hpr_ne : p * r ≠ 0 := mul_ne_zero hp.ne_zero hr0
              dsimp [Fs, primLatTerm]
              simp only [hpr_ne, hr0, ↓reduceIte]
              rw [hmoeb, hprod_eq]
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
              have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
              push_cast; field_simp [hp_pos.ne', hr_pos.ne']
        simp_rw [hterm_pr]
        exact tsum_mul_left
      rw [hsplit, Summable.tsum_add (hG_sum.mul_left u) hK_sum, tsum_mul_left, hK_tsum]
      ring
    have h11 := hstep 1 1
    simp only [ite_self, mul_one] at h11
    have hab := hstep (a p) (b p)
    have hlhs :
        (fun ℓ : ℕ => primLatTerm ℓ *
          ∏ q ∈ Finset.cons p s hps, (if q ∣ ℓ then b q else a q)) =
        fun ℓ : ℕ => Fs ℓ * (if p ∣ ℓ then b p else a p) := by
      ext ℓ; dsimp [Fs]; rw [Finset.prod_cons]; ring
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hden_ne : 1 - 1 / ((p : ℝ) ^ 2) ≠ 0 := by
      have : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have : 1 / ((p : ℝ) ^ 2) ≤ 1 / 4 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) this
      linarith
    rw [hlhs, hab, Finset.prod_cons]
    have hG_val : (∑' r : ℕ, G r) = (∑' ℓ : ℕ, Fs ℓ) / (1 - 1 / ((p : ℝ) ^ 2)) := by
      rw [h11, mul_div_cancel_left₀ _ hden_ne]
    rw [hG_val, ih hs]
    field_simp [hden_ne]

/-- Exact coprime-restricted Möbius series identity:
`(∏_{p ∣ m} (1 - 1 / p²)) * (∑'_{Coprime ℓ m} μ(ℓ) / ℓ²) = primLatConst`. -/
theorem prod_one_sub_inv_sq_mul_tsum_coprime_eq {m : ℕ} (hm : 1 ≤ m) :
    (∏ p ∈ m.primeFactors, (1 - 1 / ((p : ℝ) ^ 2))) *
      (∑' ℓ : ℕ, if Nat.Coprime ℓ m then primLatTerm ℓ else 0) =
      primLatConst := by
  have hm0 : m ≠ 0 := by omega
  have hpr : ∀ p ∈ m.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hfun :
      (fun ℓ : ℕ => if Nat.Coprime ℓ m then primLatTerm ℓ else 0) =
        fun ℓ : ℕ => primLatTerm ℓ *
          ∏ p ∈ m.primeFactors, (if p ∣ ℓ then (0 : ℝ) else 1) := by
    ext ℓ
    by_cases h0 : ℓ = 0
    · subst h0; have hz0 : primLatTerm 0 = 0 := rfl; rw [hz0, ite_self, zero_mul]
    · split_ifs with hcop
      · have hnd : ∀ p ∈ m.primeFactors, ¬ (p ∣ ℓ) := by
          intro p hp hdv
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hpm := Nat.dvd_of_mem_primeFactors hp
          have : p ∣ Nat.gcd ℓ m := Nat.dvd_gcd hdv hpm
          rw [hcop.gcd_eq_one] at this
          exact hp_pr.not_dvd_one this
        rw [Finset.prod_eq_one fun p hp => by simp [hnd p hp], mul_one]
      · have hex : ∃ p ∈ m.primeFactors, p ∣ ℓ := by
          have hg1 : Nat.gcd ℓ m ≠ 1 := hcop
          obtain ⟨p, hp_pr, hpg⟩ := Nat.exists_prime_and_dvd hg1
          exact ⟨p, Nat.mem_primeFactors.mpr
            ⟨hp_pr, hpg.trans (Nat.gcd_dvd_right ℓ m), hm0⟩,
            hpg.trans (Nat.gcd_dvd_left ℓ m)⟩
        obtain ⟨p₀, hp₀_m, hp₀_l⟩ := hex
        rw [Finset.prod_eq_zero hp₀_m (by simp [hp₀_l]), mul_zero]
  have hden_prod : ∏ p ∈ m.primeFactors, (1 - 1 / ((p : ℝ) ^ 2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hpr p hp).two_le
    have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have : 1 / ((p : ℝ) ^ 2) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) h4
    linarith
  rw [hfun, tsum_primLatTerm_mul_prod_eq (fun _ => 1) (fun _ => 0) m.primeFactors hpr]
  simp only [zero_div, sub_zero]
  rw [Finset.prod_div_distrib, Finset.prod_const_one]
  field_simp [hden_prod]

/-- Exact quotient-GCD Möbius series identity:
`∑'_{ℓ ≥ 1} μ(ℓ) / ((m / gcd(m, ℓ)) * ℓ²) = (primLatConst / m) * ∏_{p ∣ m} (p / (p + 1))`. -/
theorem tsum_moebius_div_quot_gcd_sq_eq {m : ℕ} (hm : 1 ≤ m) :
    (∑' ℓ : ℕ, if ℓ = 0 then 0
      else (ArithmeticFunction.moebius ℓ : ℝ) /
        (((m / Nat.gcd m ℓ : ℕ) : ℝ) * ((ℓ : ℝ) ^ 2))) =
      (primLatConst / (m : ℝ)) *
        ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) + 1)) := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpr : ∀ p ∈ m.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hfun :
      (fun ℓ : ℕ => if ℓ = 0 then 0
        else (ArithmeticFunction.moebius ℓ : ℝ) /
          (((m / Nat.gcd m ℓ : ℕ) : ℝ) * ((ℓ : ℝ) ^ 2))) =
      fun ℓ : ℕ => (1 / (m : ℝ)) *
        (primLatTerm ℓ * ∏ p ∈ m.primeFactors, (if p ∣ ℓ then (p : ℝ) else 1)) := by
    ext ℓ
    by_cases h0 : ℓ = 0
    · simp [h0, primLatTerm]
    · simp only [h0, ↓reduceIte, primLatTerm]
      by_cases hsq : Squarefree ℓ
      · set g := Nat.gcd m ℓ
        have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left m ℓ) hm
        have hg0 : g ≠ 0 := by omega
        have hg_sq : Squarefree g := fun d hd =>
          hsq d (hd.trans (Nat.gcd_dvd_right m ℓ))
        have hg_prod : (∏ p ∈ g.primeFactors, p) = g := by
          have h1 : (∏ p ∈ g.primeFactors, p ^ (g.factorization p)) = g := by
            simpa [Finsupp.prod, Nat.support_factorization] using
              Nat.prod_factorization_pow_eq_self hg0
          conv_rhs => rw [← h1]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have ha1 : 1 ≤ g.factorization p :=
            Nat.Prime.factorization_pos_of_dvd hp_pr hg0 (Nat.dvd_of_mem_primeFactors hp)
          have ha_le1 : g.factorization p ≤ 1 := by
            by_contra hgt1
            have h2 : p ^ 2 ∣ g :=
              (hp_pr.pow_dvd_iff_le_factorization hg0).mpr (by omega)
            exact hp_pr.not_isUnit (hg_sq p (by simpa [sq] using h2))
          have ha_eq : g.factorization p = 1 := by omega
          rw [ha_eq, pow_one]
        have hpf_eq : g.primeFactors = m.primeFactors.filter (fun p => p ∣ ℓ) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_filter]
          refine ⟨fun ⟨hp_pr, hpg, _⟩ =>
            ⟨⟨hp_pr, hpg.trans (Nat.gcd_dvd_left m ℓ), hm0⟩,
             hpg.trans (Nat.gcd_dvd_right m ℓ)⟩,
            fun ⟨⟨hp_pr, hpm, _⟩, hpl⟩ => ⟨hp_pr, Nat.dvd_gcd hpm hpl, hg0⟩⟩
        have hprod_g :
            (∏ p ∈ m.primeFactors, (if p ∣ ℓ then (p : ℝ) else 1)) = (g : ℝ) := by
          rw [← Finset.prod_filter, ← hpf_eq, ← Nat.cast_prod]
          exact_mod_cast hg_prod
        have hqm_eq : ((m / g : ℕ) : ℝ) * (g : ℝ) = (m : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left m ℓ)
        have hqm_pos : (0 : ℝ) < ((m / g : ℕ) : ℝ) := by
          have : 1 ≤ m / g := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m ℓ)) hg_pos
          exact_mod_cast this
        have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
        rw [hprod_g]
        field_simp [hm_pos.ne', hqm_pos.ne', hℓ_pos.ne']
        rw [← hqm_eq]
      · have hm_z : ArithmeticFunction.moebius ℓ = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
        simp [hm_z]
  rw [hfun, tsum_mul_left,
      tsum_primLatTerm_mul_prod_eq (fun _ => 1) (fun p => (p : ℝ)) m.primeFactors hpr]
  have hp_rat : ∀ p ∈ m.primeFactors,
      (1 - (p : ℝ) / ((p : ℝ) ^ 2)) / (1 - 1 / ((p : ℝ) ^ 2)) =
        (p : ℝ) / ((p : ℝ) + 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hpr p hp).two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hden : 1 - 1 / ((p : ℝ) ^ 2) ≠ 0 := by
      have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have : 1 / ((p : ℝ) ^ 2) ≤ 1 / 4 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) h4
      linarith
    have h1 : 1 - (p : ℝ) / ((p : ℝ) ^ 2) = ((p : ℝ) - 1) / (p : ℝ) := by
      field_simp [hp_pos.ne']
    have h2 : 1 - 1 / ((p : ℝ) ^ 2) = (((p : ℝ) - 1) * ((p : ℝ) + 1)) / ((p : ℝ) ^ 2) := by
      field_simp [hp_pos.ne']; ring
    rw [h1, h2]
    field_simp [hp_pos.ne', hp1_pos.ne', hpm1]
  rw [Finset.prod_congr rfl hp_rat]
  ring

/-- Explicit tail bound for `∑_{ℓ = 1}^L (if Coprime ℓ m then μ(ℓ) / ℓ² else 0)`. -/
lemma abs_tsum_coprime_sub_sum_le (m : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    |(∑' ℓ : ℕ, if Nat.Coprime ℓ m then primLatTerm ℓ else 0) -
      ∑ ℓ ∈ Finset.Icc 1 L,
        (if Nat.Coprime ℓ m then (ArithmeticFunction.moebius ℓ : ℝ) / ((ℓ : ℝ) ^ 2) else 0)| ≤
      1 / (L : ℝ) := by
  let fn : ℕ → ℝ := fun ℓ => if Nat.Coprime ℓ m then primLatTerm ℓ else 0
  have hfn_sum : Summable fn := by
    refine Summable.of_norm_bounded (summable_primLatTerm.abs) fun ℓ => ?_
    rw [Real.norm_eq_abs]; dsimp [fn]; split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  let S_L : ℝ := ∑ ℓ ∈ Finset.Icc 1 L,
    (if Nat.Coprime ℓ m then (ArithmeticFunction.moebius ℓ : ℝ) / ((ℓ : ℝ) ^ 2) else 0)
  have hSL_range : S_L = ∑ ℓ ∈ Finset.range (L + 1), fn ℓ := by
    have hr : Finset.range (L + 1) = insert 0 (Finset.Icc 1 L) := by
      ext ℓ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp)]
    have h0 : fn 0 = 0 := by simp [fn, primLatTerm]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hne : ℓ ≠ 0 := by have := (Finset.mem_Icc.mp hℓ).1; omega
    simp [fn, primLatTerm, hne]
  have hsum_tendsto := (hfn_sum.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have hf_tendsto :=
    (continuous_abs.tendsto ((∑' ℓ : ℕ, fn ℓ) - S_L)).comp
      (hsum_tendsto.sub tendsto_const_nhds)
  refine le_of_tendsto hf_tendsto (Filter.eventually_atTop.mpr ⟨L, fun N hNL => ?_⟩)
  have hunion : Finset.range (N + 1) = Finset.range (L + 1) ∪ Finset.Ioc L N := by
    ext ℓ; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.range (L + 1)) (Finset.Ioc L N) := by
    rw [Finset.disjoint_left]; intro ℓ h1 h2
    have := Finset.mem_range.mp h1; have := (Finset.mem_Ioc.mp h2).1; omega
  dsimp only [Function.comp]
  rw [hunion, Finset.sum_union hdisj, ← hSL_range, add_sub_cancel_left]
  have hpt : ∀ ℓ ∈ Finset.Ioc L N, |fn ℓ| ≤ (1 : ℝ) / ((ℓ : ℝ) ^ 2) := by
    intro ℓ hℓ
    have hne : ℓ ≠ 0 := by have := (Finset.mem_Ioc.mp hℓ).1; omega
    dsimp [fn, primLatTerm]
    simp only [hne, ↓reduceIte]
    split_ifs
    · simp only [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ℓ)]
      exact div_le_div_of_nonneg_right (abs_moebius_cast_le_one ℓ) (sq_nonneg _)
    · rw [abs_zero]; positivity
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpt).trans (sum_inv_sq_Ioc_le hL))

/-- Explicit tail bound for `primLatConst - ∑_{ℓ = 1}^L μ(ℓ) / ℓ²`. -/
lemma abs_primLatConst_sub_sum_le {L : ℕ} (hL : 1 ≤ L) :
    |primLatConst - ∑ ℓ ∈ Finset.Icc 1 L, (ArithmeticFunction.moebius ℓ : ℝ) / ((ℓ : ℝ) ^ 2)| ≤
      1 / (L : ℝ) := by
  simpa [primLatConst] using abs_tsum_coprime_sub_sum_le 1 hL

/-- Explicit tail bound for `∑_{ℓ = 1}^L μ(ℓ) / ((m / gcd(m, ℓ)) * ℓ²)`. -/
lemma abs_tsum_moebius_div_quot_gcd_sq_sub_sum_le {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    |((primLatConst / (m : ℝ)) * ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) -
      ∑ ℓ ∈ Finset.Icc 1 L,
        (ArithmeticFunction.moebius ℓ : ℝ) /
          (((m / Nat.gcd m ℓ : ℕ) : ℝ) * ((ℓ : ℝ) ^ 2))| ≤
      (2 * (m.divisors.card : ℝ)) / ((m : ℝ) * (L : ℝ)) := by
  rw [← tsum_moebius_div_quot_gcd_sq_eq hm]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let fn : ℕ → ℝ := fun ℓ =>
    if ℓ = 0 then 0
    else (ArithmeticFunction.moebius ℓ : ℝ) /
      (((m / Nat.gcd m ℓ : ℕ) : ℝ) * ((ℓ : ℝ) ^ 2))
  have hfn_bound : ∀ ℓ : ℕ, ℓ ≠ 0 →
      |fn ℓ| ≤ ((1 : ℝ) / (m : ℝ)) * ((Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) := by
    intro ℓ hne
    set g := Nat.gcd m ℓ
    have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left m ℓ) hm
    have hqm_pos : (0 : ℝ) < ((m / g : ℕ) : ℝ) := by
      have : 1 ≤ m / g := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m ℓ)) hg_pos
      exact_mod_cast this
    have hqm_eq : ((m / g : ℕ) : ℝ) * (g : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left m ℓ)
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne)
    dsimp [fn]
    simp only [hne, ↓reduceIte, abs_div, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m / Nat.gcd m ℓ)), abs_of_pos hℓ_pos]
    change |(ArithmeticFunction.moebius ℓ : ℝ)| / (((m / g : ℕ) : ℝ) * ((ℓ : ℝ) ^ 2)) ≤ _
    calc |(ArithmeticFunction.moebius ℓ : ℝ)| / (((m / g : ℕ) : ℝ) * ((ℓ : ℝ) ^ 2))
        ≤ 1 / (((m / g : ℕ) : ℝ) * ((ℓ : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_right (abs_moebius_cast_le_one ℓ) (by positivity)
      _ = ((1 : ℝ) / (m : ℝ)) * ((g : ℝ) / ((ℓ : ℝ) ^ 2)) := by
          field_simp [hm_pos.ne', hqm_pos.ne', hℓ_pos.ne']
          rw [← hqm_eq]
  have hfn_sum : Summable fn := by
    refine Summable.of_norm_bounded
      ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))) fun ℓ => ?_
    rw [Real.norm_eq_abs]
    by_cases h0 : ℓ = 0
    · simp [fn, h0]
    ·refine (hfn_bound ℓ h0).trans ?_
     have hgcd_le : (Nat.gcd m ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.gcd_le_left ℓ hm
     calc ((1 : ℝ) / (m : ℝ)) * ((Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2))
         ≤ ((1 : ℝ) / (m : ℝ)) * ((m : ℝ) / ((ℓ : ℝ) ^ 2)) :=
           mul_le_mul_of_nonneg_left
             (div_le_div_of_nonneg_right hgcd_le (sq_nonneg _)) (by positivity)
       _ = (((ℓ : ℝ) ^ 2)⁻¹) := by field_simp [hm_pos.ne']
  let S_L : ℝ := ∑ ℓ ∈ Finset.Icc 1 L,
    (ArithmeticFunction.moebius ℓ : ℝ) / (((m / Nat.gcd m ℓ : ℕ) : ℝ) * ((ℓ : ℝ) ^ 2))
  have hSL_range : S_L = ∑ ℓ ∈ Finset.range (L + 1), fn ℓ := by
    have hr : Finset.range (L + 1) = insert 0 (Finset.Icc 1 L) := by
      ext ℓ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp)]
    have h0 : fn 0 = 0 := by simp [fn]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hne : ℓ ≠ 0 := by have := (Finset.mem_Icc.mp hℓ).1; omega
    simp [fn, hne]
  have hsum_tendsto := (hfn_sum.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have hf_tendsto :=
    (continuous_abs.tendsto ((∑' ℓ : ℕ, fn ℓ) - S_L)).comp
      (hsum_tendsto.sub tendsto_const_nhds)
  refine le_of_tendsto hf_tendsto (Filter.eventually_atTop.mpr ⟨L, fun N hNL => ?_⟩)
  have hunion : Finset.range (N + 1) = Finset.range (L + 1) ∪ Finset.Ioc L N := by
    ext ℓ; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.range (L + 1)) (Finset.Ioc L N) := by
    rw [Finset.disjoint_left]; intro ℓ h1 h2
    have := Finset.mem_range.mp h1; have := (Finset.mem_Ioc.mp h2).1; omega
  dsimp only [Function.comp]
  rw [hunion, Finset.sum_union hdisj, ← hSL_range, add_sub_cancel_left]
  calc |(∑ ℓ ∈ Finset.Ioc L N, fn ℓ)|
      ≤ ∑ ℓ ∈ Finset.Ioc L N, |fn ℓ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ℓ ∈ Finset.Ioc L N,
          ((1 : ℝ) / (m : ℝ)) * ((Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun ℓ hℓ => hfn_bound ℓ ?_
        have := (Finset.mem_Ioc.mp hℓ).1; omega
    _ = ((1 : ℝ) / (m : ℝ)) *
          ∑ ℓ ∈ Finset.Ioc L N, (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ ((1 : ℝ) / (m : ℝ)) * ((2 * (m.divisors.card : ℝ)) / (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_gcd_div_sq_Ioc_le_reg hm hL) (by positivity)
    _ = (2 * (m.divisors.card : ℝ)) / ((m : ℝ) * (L : ℝ)) := by ring

/-- Standard unit basis `((1, 0), (0, 1))` of the full lattice `ℤ × ℤ = {p | 1 ∣ F1Int (1, 0) p}`. -/
lemma unitSublatticeBasis_props :
    IsSublatticeBasis (1, 0) 1 (1, 0) (0, 1) ∧
    F1Int (1, 0) (0, 1) = (1 : ℤ) ∧
    1 ≤ MaxNorm2 (1, 0) ∧
    (MaxNorm2 (1, 0) : ℝ) ≤ 2 * (MaxNorm2 (0, 1) : ℝ) ∧
    (∀ a b : ℝ,
      (1 / 2 : ℝ) * max (|a| * (MaxNorm2 (1, 0) : ℝ)) (|b| * (MaxNorm2 (0, 1) : ℝ)) ≤
        realNorm2 (shearLin ((1 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((1 : ℤ) : ℝ) (a, b))) := by
  refine ⟨⟨?_, by simp [F1Int]⟩, by simp [F1Int], by simp [MaxNorm2],
    by simp [MaxNorm2], ?_⟩
  · intro p
    refine ⟨fun _ => ⟨p.1, p.2, ?_⟩, fun _ => one_dvd _⟩
    ext <;> dsimp <;> ring
  · intro a b
    have h1 : MaxNorm2 (1, 0) = 1 := by simp [MaxNorm2]
    have h2 : MaxNorm2 (0, 1) = 1 := by simp [MaxNorm2]
    rw [h1, h2, Nat.cast_one, mul_one, mul_one, shearLin_apply]
    unfold realNorm2; dsimp
    have : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
    push_cast
    simp only [one_mul, zero_mul, add_zero, zero_add]
    linarith


/-! ### Section 2: Regime 1 (`X_lo ≤ Z_lo`) Linear `z`-Sublattice-to-Integral Assembly -/

/-- Sublattice Möbius truncation cutoff `⌊(log B)⁸⁰⌋₊`. -/
def L_sub (B : ℝ) : ℕ :=
  Nat.floor ((Real.log B) ^ 80)

lemma L_sub_bounds {B : ℝ} (hB : Real.exp 32 ≤ B) :
    1 ≤ L_sub B ∧
    ((Real.log B) ^ 80) / 2 ≤ (L_sub B : ℝ) ∧
    (L_sub B : ℝ) ≤ (Real.log B) ^ 80 := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have h2 : (2 : ℝ) ≤ (Real.log B) ^ 80 := by
    calc (2 : ℝ) ≤ 32 ^ 1 := by norm_num
      _ ≤ (Real.log B) ^ 1 := pow_le_pow_left₀ (by norm_num) hL 1
      _ ≤ (Real.log B) ^ 80 := pow_le_pow_right₀ (by linarith) (by omega)
  unfold L_sub
  refine ⟨Nat.floor_pos.mpr (by linarith), ?_, Nat.floor_le (by positivity)⟩
  have hlt := Nat.lt_floor_add_one ((Real.log B) ^ 80)
  linarith

lemma isCanon2_iff_of_one_lt_maxNorm2 {p : ℤ × ℤ} (hp : 1 < MaxNorm2 p) :
    IsCanon2 p ↔ Int.gcd p.1 p.2 = 1 ∧ 0 < p.2 := by
  unfold IsCanon2
  refine ⟨fun ⟨hg, h2⟩ => ⟨hg, ?_⟩, fun ⟨hg, h2⟩ => ⟨hg, Or.inl h2⟩⟩
  rcases h2 with hpos | ⟨h02, h01⟩
  · exact hpos
  · exfalso
    have h1 : MaxNorm2 p = 1 := by
      unfold MaxNorm2; rw [h01, h02]; simp
    omega

private lemma isSquare_of_coprime_mul_isSquare {x y : ℕ}
    (hx_pos : 0 < x) (hy_pos : 0 < y) (hcop : Nat.Coprime x y)
    (hsq : IsSquare (x * y)) : IsSquare x ∧ IsSquare y := by
  obtain ⟨t, ht⟩ := hsq
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, mul_zero] at ht
    have hxy_pos : 0 < x * y := Nat.mul_pos hx_pos hy_pos
    omega
  set a := Nat.gcd x t
  set b := Nat.gcd y t
  have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left t hx_pos
  have hb_pos : 0 < b := Nat.gcd_pos_of_pos_left t hy_pos
  have hab_cop : Nat.Coprime a b :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_left x t)).coprime_dvd_right (Nat.gcd_dvd_left y t)
  have hxb : x * b = a * t := by
    calc x * b = Nat.gcd (x * y) (x * t) := (Nat.gcd_mul_left x y t).symm
      _ = Nat.gcd (t * t) (x * t) := by rw [ht]
      _ = Nat.gcd t x * t := Nat.gcd_mul_right t t x
      _ = a * t := by rw [Nat.gcd_comm]
  have hya : y * a = b * t := by
    calc y * a = Nat.gcd (y * x) (y * t) := (Nat.gcd_mul_left y x t).symm
      _ = Nat.gcd (t * t) (y * t) := by rw [mul_comm y x, ht]
      _ = Nat.gcd t y * t := Nat.gcd_mul_right t t y
      _ = b * t := by rw [Nat.gcd_comm]
  have hab_t : a * b = t := by
    calc a * b = Nat.gcd (x * b) (t * b) := (Nat.gcd_mul_right x b t).symm
      _ = Nat.gcd (a * t) (b * t) := by rw [hxb, mul_comm t b]
      _ = Nat.gcd a b * t := Nat.gcd_mul_right a t b
      _ = t := by rw [hab_cop.gcd_eq_one, one_mul]
  have hx_eq : x = a * a := by
    apply Nat.eq_of_mul_eq_mul_right hb_pos
    calc x * b = a * t := hxb
      _ = a * (a * b) := by rw [← hab_t]
      _ = (a * a) * b := by ring
  have hy_eq : y = b * b := by
    apply Nat.eq_of_mul_eq_mul_right ha_pos
    calc y * a = b * t := hya
      _ = b * (a * b) := by rw [← hab_t]
      _ = (b * b) * a := by ring
  exact ⟨⟨a, hx_eq⟩, ⟨b, hy_eq⟩⟩

/-- Number of canonical integer pairs `z ∈ intBox2 R` with `1 < ‖z‖_∞` and `IsSquare (z₁ z₂)`
is at most `R` (`z = (a², b²)` with `1 ≤ a, b ≤ √R`). -/
lemma card_canon_isSquare_intBox2_le (R : ℕ) :
    (((intBox2 R).filter (fun z => IsCanon2 z ∧ 1 < MaxNorm2 z ∧ IsSquare (z.1 * z.2))).card : ℝ) ≤
      (R : ℝ) := by
  let S := (intBox2 R).filter fun z => IsCanon2 z ∧ 1 < MaxNorm2 z ∧ IsSquare (z.1 * z.2)
  let K := Nat.sqrt R
  let Grid : Finset (ℕ × ℕ) := Finset.Icc 1 K ×ˢ Finset.Icc 1 K
  have hsub : S ⊆ Grid.image (fun ab : ℕ × ℕ => (((ab.1 ^ 2 : ℕ) : ℤ), ((ab.2 ^ 2 : ℕ) : ℤ))) := by
    intro z hz
    obtain ⟨hz_box, hcan, hgt1, ⟨t, hsq⟩⟩ := Finset.mem_filter.mp hz
    obtain ⟨hgcd, hz2_pos⟩ := (isCanon2_iff_of_one_lt_maxNorm2 hgt1).mp hcan
    have hnorm : MaxNorm2 z ≤ R := mem_intBox2_iff.mp hz_box
    have hz1_ne0 : z.1 ≠ 0 := by
      intro h0
      have hg1 : z.2.natAbs = 1 := by simpa [Int.gcd, h0] using hgcd
      have hz2_eq1 : z.2 = 1 := by omega
      have hmn : MaxNorm2 z = 1 := by
        unfold MaxNorm2; rw [h0, hz2_eq1]; simp
      omega
    have hz1_pos : 0 < z.1 := by
      have hprod_nn : 0 ≤ z.1 * z.2 := by rw [hsq]; exact mul_self_nonneg t
      by_contra hle
      have hz1_neg : z.1 < 0 := lt_of_le_of_ne (not_lt.mp hle) hz1_ne0
      have : z.1 * z.2 < 0 := mul_neg_of_neg_of_pos hz1_neg hz2_pos
      linarith
    have hcop_nat : Nat.Coprime z.1.natAbs z.2.natAbs := hgcd
    have hsq_nat : IsSquare (z.1.natAbs * z.2.natAbs) := by
      refine ⟨t.natAbs, ?_⟩
      rw [← Int.natAbs_mul, hsq, Int.natAbs_mul]
    have hboth := isSquare_of_coprime_mul_isSquare
      (Int.natAbs_pos.mpr hz1_ne0) (Int.natAbs_pos.mpr hz2_pos.ne') hcop_nat hsq_nat
    obtain ⟨a, ha⟩ := hboth.1
    obtain ⟨b, hb⟩ := hboth.2
    have ha_sq : a ^ 2 = z.1.natAbs := by rw [sq, ha]
    have hb_sq : b ^ 2 = z.2.natAbs := by rw [sq, hb]
    have ha_pos : 1 ≤ a := by
      by_contra h0; have : a = 0 := by omega
      rw [this] at ha_sq; simp at ha_sq; omega
    have hb_pos : 1 ≤ b := by
      by_contra h0; have : b = 0 := by omega
      rw [this] at hb_sq; simp at hb_sq; omega
    have ha_K : a ≤ K := Nat.le_sqrt.mpr (by rw [← sq, ha_sq]; exact (le_max_left _ _).trans hnorm)
    have hb_K : b ≤ K := Nat.le_sqrt.mpr (by rw [← sq, hb_sq]; exact (le_max_right _ _).trans hnorm)
    refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_K⟩, Finset.mem_Icc.mpr ⟨hb_pos, hb_K⟩⟩, ?_⟩
    ext
    · dsimp; norm_cast; rw [ha_sq]; exact Int.natAbs_of_nonneg hz1_pos.le
    · dsimp; norm_cast; rw [hb_sq]; exact Int.natAbs_of_nonneg hz2_pos.le
  have hcard : S.card ≤ R := by
    calc S.card ≤ (Grid.image _).card := Finset.card_le_card hsub
      _ ≤ Grid.card := Finset.card_image_le
      _ = (Finset.Icc 1 K).card * (Finset.Icc 1 K).card := Finset.card_product _ _
      _ ≤ K * K := by simp [Nat.card_Icc]
      _ ≤ R := Nat.sqrt_le R
  exact_mod_cast hcard

/-- Telescoping tail bound `∑_{d = M + 1}^N 1 / (d √d) ≤ 2 / √M` for `M ≥ 1`. -/
lemma sum_Ioc_inv_mul_sqrt_le {M N : ℕ} (hM : 1 ≤ M) :
    (∑ d ∈ Finset.Ioc M N, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) ≤
      2 / Real.sqrt (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  by_cases hMN : M < N
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, N = M + t := ⟨N - M, by omega⟩
    clear hMN
    suffices h : ∀ k : ℕ,
        (∑ d ∈ Finset.Ioc M (M + k), (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) ≤
          2 / Real.sqrt (M : ℝ) - 2 / Real.sqrt ((M + k : ℕ) : ℝ) by
      refine (h t).trans ?_
      have : (0 : ℝ) ≤ 2 / Real.sqrt ((M + t : ℕ) : ℝ) := by positivity
      linarith
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Ioc M (M + (k + 1)) =
          insert (M + k + 1) (Finset.Ioc M (M + k)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : (M + k + 1) ∉ Finset.Ioc M (M + k) := by simp
      rw [hsplit, Finset.sum_insert hnot]
      set d := M + k + 1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hd1_pos : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by positivity
      have hs1 : 0 < Real.sqrt ((M + k : ℕ) : ℝ) := Real.sqrt_pos.mpr hd1_pos
      have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
      have hstep : (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤
          2 / Real.sqrt ((M + k : ℕ) : ℝ) - 2 / Real.sqrt (d : ℝ) := by
        have hdiff : 2 / Real.sqrt ((M + k : ℕ) : ℝ) - 2 / Real.sqrt (d : ℝ) =
            (2 * (Real.sqrt (d : ℝ) - Real.sqrt ((M + k : ℕ) : ℝ))) /
              (Real.sqrt ((M + k : ℕ) : ℝ) * Real.sqrt (d : ℝ)) := by
          field_simp [hs1.ne', hsd.ne']
        rw [hdiff, div_le_div_iff₀ (mul_pos hd_pos hsd) (mul_pos hs1 hsd)]
        have hconj : (Real.sqrt (d : ℝ) - Real.sqrt ((M + k : ℕ) : ℝ)) *
            (Real.sqrt (d : ℝ) + Real.sqrt ((M + k : ℕ) : ℝ)) = 1 := by
          calc (Real.sqrt (d : ℝ) - Real.sqrt ((M + k : ℕ) : ℝ)) *
                (Real.sqrt (d : ℝ) + Real.sqrt ((M + k : ℕ) : ℝ))
              = (Real.sqrt (d : ℝ)) ^ 2 - (Real.sqrt ((M + k : ℕ) : ℝ)) ^ 2 := by ring
            _ = (d : ℝ) - ((M + k : ℕ) : ℝ) := by
                rw [Real.sq_sqrt hd_pos.le, Real.sq_sqrt hd1_pos.le]
            _ = 1 := by dsimp [d]; push_cast; ring
        have hsum_pos : 0 < Real.sqrt (d : ℝ) + Real.sqrt ((M + k : ℕ) : ℝ) := add_pos hsd hs1
        have hle_sum : Real.sqrt ((M + k : ℕ) : ℝ) *
            (Real.sqrt (d : ℝ) + Real.sqrt ((M + k : ℕ) : ℝ)) ≤ 2 * (d : ℝ) := by
          have hle_sq : Real.sqrt ((M + k : ℕ) : ℝ) ≤ Real.sqrt (d : ℝ) :=
            Real.sqrt_le_sqrt (by dsimp [d]; exact_mod_cast (Nat.le_succ (M + k)))
          calc Real.sqrt ((M + k : ℕ) : ℝ) *
                (Real.sqrt (d : ℝ) + Real.sqrt ((M + k : ℕ) : ℝ))
              ≤ Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) + Real.sqrt (d : ℝ)) :=
                mul_le_mul hle_sq (add_le_add le_rfl hle_sq) (by positivity) (by positivity)
            _ = 2 * (Real.sqrt (d : ℝ)) ^ 2 := by ring
            _ = 2 * (d : ℝ) := by rw [Real.sq_sqrt hd_pos.le]
        have hkey : 1 * (Real.sqrt ((M + k : ℕ) : ℝ) * Real.sqrt (d : ℝ)) *
            (Real.sqrt (d : ℝ) + Real.sqrt ((M + k : ℕ) : ℝ)) ≤
            (2 * (Real.sqrt (d : ℝ) - Real.sqrt ((M + k : ℕ) : ℝ)) *
              ((d : ℝ) * Real.sqrt (d : ℝ))) *
            (Real.sqrt (d : ℝ) + Real.sqrt ((M + k : ℕ) : ℝ)) := by
          calc 1 * (Real.sqrt ((M + k : ℕ) : ℝ) * Real.sqrt (d : ℝ)) *
                (Real.sqrt (d : ℝ) + Real.sqrt ((M + k : ℕ) : ℝ))
              = Real.sqrt (d : ℝ) * (Real.sqrt ((M + k : ℕ) : ℝ) *
                  (Real.sqrt (d : ℝ) + Real.sqrt ((M + k : ℕ) : ℝ))) := by ring
            _ ≤ Real.sqrt (d : ℝ) * (2 * (d : ℝ)) :=
                mul_le_mul_of_nonneg_left hle_sum hsd.le
            _ = 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) * 1 := by ring
            _ = 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) *
                  ((Real.sqrt (d : ℝ) - Real.sqrt ((M + k : ℕ) : ℝ)) *
                    (Real.sqrt (d : ℝ) + Real.sqrt ((M + k : ℕ) : ℝ))) := by rw [hconj]
            _ = (2 * (Real.sqrt (d : ℝ) - Real.sqrt ((M + k : ℕ) : ℝ)) *
                  ((d : ℝ) * Real.sqrt (d : ℝ))) *
                (Real.sqrt (d : ℝ) + Real.sqrt ((M + k : ℕ) : ℝ)) := by ring
        exact le_of_mul_le_mul_right hkey hsum_pos
      have hcast_eq : ((M + (k + 1) : ℕ) : ℝ) = (d : ℝ) := by
        dsimp [d]; exact_mod_cast (show M + (k + 1) = M + k + 1 by omega)
      rw [hcast_eq]
      linarith
  · rw [Finset.Ioc_eq_empty hMN, Finset.sum_empty]
    positivity

lemma divisors_card_pow4_le_q4_reg {n : ℕ} (hn : 1 ≤ n) :
    ((n.divisors.card : ℝ) ^ 4) ≤
      divisorsPow16Const * Real.sqrt (Real.sqrt (n : ℝ)) := by
  have hC1 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have h16 : ((n.divisors.card : ℝ) ^ 16) ≤ divisorsPow16Const * (n : ℝ) :=
    (exists_divisors_pow_le_real 16 (by omega)).choose_spec.2 n hn
  set q := Real.sqrt (Real.sqrt (n : ℝ))
  have hq4 : q ^ 4 = (n : ℝ) := by
    have h2 : q ^ 4 = (q ^ 2) ^ 2 := by ring
    rw [h2, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg n)]
  have hC4 : divisorsPow16Const ≤ divisorsPow16Const ^ 4 := by
    simpa using pow_le_pow_right₀ hC1 (by omega : 1 ≤ 4)
  have hp4 : (((n.divisors.card : ℝ) ^ 4) ^ 4) ≤ (divisorsPow16Const * q) ^ 4 := by
    calc (((n.divisors.card : ℝ) ^ 4) ^ 4) = ((n.divisors.card : ℝ) ^ 16) := by ring
      _ ≤ divisorsPow16Const * (n : ℝ) := h16
      _ ≤ (divisorsPow16Const ^ 4) * (q ^ 4) := by
          rw [hq4]; exact mul_le_mul_of_nonneg_right hC4 (Nat.cast_nonneg n)
      _ = (divisorsPow16Const * q) ^ 4 := by ring
  exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (by positivity) hp4

lemma sum_Icc_inv_sqrt_le (N : ℕ) :
    (∑ r ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (r : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (N + 1) ∉ Finset.Icc 1 N := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hsd : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos
    have hstep : (1 : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt (N : ℝ) := by
      have hle_s : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ N))
      have hconj : (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) *
          (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) = 1 := by
        calc (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) *
              (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ))
            = (Real.sqrt ((N + 1 : ℕ) : ℝ)) ^ 2 - (Real.sqrt (N : ℝ)) ^ 2 := by ring
          _ = ((N + 1 : ℕ) : ℝ) - (N : ℝ) := by
              rw [Real.sq_sqrt hpos.le, Real.sq_sqrt (Nat.cast_nonneg N)]
          _ = 1 := by push_cast; ring
      have hsum_le : Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ) ≤
          2 * Real.sqrt ((N + 1 : ℕ) : ℝ) := by linarith
      rw [div_le_iff₀ hsd]
      calc (1 : ℝ) = (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) *
              (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) := hconj.symm
        _ ≤ (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) *
              (2 * Real.sqrt ((N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (by linarith)
        _ = (2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt (N : ℝ)) *
              Real.sqrt ((N + 1 : ℕ) : ℝ) := by ring
    linarith

/-- Positive-upper-half-plane primitive normalization `p / gcd(p₁, p₂)` for `0 < p.2`. -/
def posPrimVec2 (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 / (Int.gcd p.1 p.2 : ℤ), p.2 / (Int.gcd p.1 p.2 : ℤ))

lemma posPrimVec2_spec {p : ℤ × ℤ} (hp2 : 0 < p.2) :
    let d := Int.gcd p.1 p.2
    let u := posPrimVec2 p
    1 ≤ d ∧
    p = ((d : ℤ) * u.1, (d : ℤ) * u.2) ∧
    0 < u.2 ∧
    IsCanon2 u ∧
    MaxNorm2 p = d * MaxNorm2 u ∧
    (IsSquare (p.1 * p.2) ↔ IsSquare (u.1 * u.2)) := by
  dsimp only
  set d := Int.gcd p.1 p.2
  have hd_pos : 1 ≤ d := by
    apply Nat.pos_of_ne_zero; intro h0
    have := (Int.gcd_eq_zero_iff.mp h0).2; omega
  have hd_z_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
  have h1 : (d : ℤ) * (posPrimVec2 p).1 = p.1 := by
    dsimp [posPrimVec2]; exact Int.mul_ediv_cancel' (Int.gcd_dvd_left p.1 p.2)
  have h2 : (d : ℤ) * (posPrimVec2 p).2 = p.2 := by
    dsimp [posPrimVec2]; exact Int.mul_ediv_cancel' (Int.gcd_dvd_right p.1 p.2)
  have hp_eq : p = ((d : ℤ) * (posPrimVec2 p).1, (d : ℤ) * (posPrimVec2 p).2) := by
    ext <;> [exact h1.symm; exact h2.symm]
  have hu2_pos : 0 < (posPrimVec2 p).2 := by
    by_contra hle
    have : (d : ℤ) * (posPrimVec2 p).2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd_z_pos.le (not_lt.mp hle)
    linarith
  have hgcd_u : Int.gcd (posPrimVec2 p).1 (posPrimVec2 p).2 = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    have hmul : d * Int.gcd (posPrimVec2 p).1 (posPrimVec2 p).2 =
        Int.gcd ((d : ℤ) * (posPrimVec2 p).1) ((d : ℤ) * (posPrimVec2 p).2) := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    rw [hmul, h1, h2, mul_one]
  have hnorm : MaxNorm2 p = d * MaxNorm2 (posPrimVec2 p) := by
    conv_lhs => rw [hp_eq]
    unfold MaxNorm2; dsimp
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
  have hsq_iff : IsSquare (p.1 * p.2) ↔ IsSquare ((posPrimVec2 p).1 * (posPrimVec2 p).2) := by
    constructor
    · rintro ⟨t, hsq⟩
      have hd2_dvd : ((d : ℤ) ^ 2) ∣ t ^ 2 := by
        refine ⟨(posPrimVec2 p).1 * (posPrimVec2 p).2, ?_⟩
        rw [sq t, ← hsq, ← h1, ← h2]; ring
      have hd_dvd_t : (d : ℤ) ∣ t := by
        have htsq : t ^ 2 = ((t.natAbs ^ 2 : ℕ) : ℤ) := by
          rcases Int.natAbs_eq t with ht | ht
          · conv_lhs => rw [ht]
            push_cast; rfl
          · conv_lhs => rw [ht]
            push_cast; ring
        have hnat : d ^ 2 ∣ t.natAbs ^ 2 := by
          apply Int.ofNat_dvd.mp
          have h' : (((d ^ 2 : ℕ) : ℤ)) ∣ ((t.natAbs ^ 2 : ℕ) : ℤ) := by
            rw [← htsq]; push_cast; exact hd2_dvd
          exact h'
        exact Int.ofNat_dvd_left.mpr ((Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp hnat)
      obtain ⟨s, rfl⟩ := hd_dvd_t
      refine ⟨s, ?_⟩
      have hd2_ne : ((d : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 hd_z_pos.ne'
      apply mul_left_cancel₀ hd2_ne
      calc ((d : ℤ) ^ 2) * ((posPrimVec2 p).1 * (posPrimVec2 p).2)
          = ((d : ℤ) * (posPrimVec2 p).1) * ((d : ℤ) * (posPrimVec2 p).2) := by ring
        _ = p.1 * p.2 := by rw [h1, h2]
        _ = ((d : ℤ) * s) * ((d : ℤ) * s) := hsq
        _ = ((d : ℤ) ^ 2) * (s * s) := by ring
    · rintro ⟨s, hs⟩
      refine ⟨(d : ℤ) * s, ?_⟩
      calc p.1 * p.2 = ((d : ℤ) * (posPrimVec2 p).1) * ((d : ℤ) * (posPrimVec2 p).2) := by
            rw [h1, h2]
        _ = ((d : ℤ) ^ 2) * ((posPrimVec2 p).1 * (posPrimVec2 p).2) := by ring
        _ = ((d : ℤ) ^ 2) * (s * s) := by rw [hs]
        _ = ((d : ℤ) * s) * ((d : ℤ) * s) := by ring
  exact ⟨hd_pos, hp_eq, hu2_pos, ⟨hgcd_u, Or.inl hu2_pos⟩, hnorm, hsq_iff⟩

lemma dyadic_quot_shell_bounds {R_lo R_hi r m : ℕ}
    (hr : 1 ≤ r) (hhi : R_hi ≤ 2 * R_lo)
    (hlo_lt : R_lo < r * m) (hhi_le : r * m ≤ R_hi) :
    R_lo / r + 1 ≤ m ∧ m < 2 * (R_lo / r + 1) ∧
      ((R_lo / r + 1 : ℕ) : ℝ) ≤ (3 * (R_lo : ℝ)) / (r : ℝ) := by
  have h1 : R_lo / r + 1 ≤ m := by
    by_contra hlt
    have hm_le : m ≤ R_lo / r := by omega
    have hrm : r * m ≤ r * (R_lo / r) := Nat.mul_le_mul_left r hm_le
    have hrd : r * (R_lo / r) ≤ R_lo := Nat.mul_div_le R_lo r
    omega
  have h2 : m < 2 * (R_lo / r + 1) := by
    by_contra hge
    have hm_ge : 2 * (R_lo / r + 1) ≤ m := by omega
    have hrm : r * (2 * (R_lo / r + 1)) ≤ r * m := Nat.mul_le_mul_left r hm_ge
    have hgt : R_lo < r * (R_lo / r + 1) := by
      have hmod := Nat.div_add_mod R_lo r
      have hlt_r := Nat.mod_lt R_lo hr
      nlinarith
    nlinarith
  have h3 : ((R_lo / r + 1 : ℕ) : ℝ) ≤ (3 * (R_lo : ℝ)) / (r : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hr_le : r ≤ 2 * R_lo := by
      have hm1 : 1 ≤ m := by omega
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * m := Nat.mul_le_mul_left r hm1
        _ ≤ 2 * R_lo := hhi_le.trans hhi
    rw [le_div_iff₀ hr_pos]
    have hq_le : (R_lo / r) * r ≤ R_lo := Nat.div_mul_le_self R_lo r
    exact_mod_cast (show (R_lo / r + 1) * r ≤ 3 * R_lo by nlinarith)
  exact ⟨h1, h2, h3⟩

/-- Canonical integer annulus `{ p ∈ intBox2 R_hi | IsCanon2 p ∧ R_lo < ‖p‖_∞ ≤ R_hi }`. -/
def canonAnnulusFinset (R_lo R_hi : ℕ) : Finset (ℤ × ℤ) :=
  (intBox2 R_hi).filter fun p => IsCanon2 p ∧ R_lo < MaxNorm2 p ∧ MaxNorm2 p ≤ R_hi

/-- Full discrete dyadic hyperbola inner sum at modulus `m` without the `¬ IsSquare (z₁ z₂)` filter. -/
def fullDiscHypTerm (B : ℝ) (X_lo X_hi Z_lo Z_hi m : ℕ) (E₀ c_inv S_cut : ℝ) : ℝ :=
  ∑ xz ∈ (canonAnnulusFinset X_lo X_hi ×ˢ canonAnnulusFinset Z_lo Z_hi).filter
      (fun xz => (m : ℤ) ∣ sQuad xz.2 xz.1 ∧
        S_cut ≤ |sQuadReal (intCast2 xz.2) (intCast2 xz.1)|),
    normShavedYArea B (Nat.floor B : ℝ)
      (hypScaleE E₀ c_inv (intCast2 xz.1) (intCast2 xz.2))
      (intCast2 xz.1) (intCast2 xz.2)

/-- **Step R1-1**: Restoring `IsSquare (z₁ z₂)` points to `discHypTerm` in Regime 1 (`X_lo ≤ Z_lo`)
contributes `O(B / (log B)²)` summed over all `1 ≤ n ≤ N_max`. -/
lemma abs_regime1_restore_sq_z_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    (hXZ : X_lo ≤ Z_lo) (hM₀ : 1 ≤ M₀)
    {E₀ c_inv S_cut : ℕ → ℝ} (hS_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ S_cut n) :
    |(∑ n ∈ Finset.Icc 1 N_max,
        discHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) (E₀ n) (c_inv n) (S_cut n)) -
      (∑ n ∈ Finset.Icc 1 N_max,
        fullDiscHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) (E₀ n) (c_inv n) (S_cut n))| ≤
      (6400 * divisorsPow16Const * B) / ((Real.log B) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hX_ge1 : 1 ≤ X_lo := by
    refine le_trans ?_ hX_cut; unfold X_cut
    exact Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith); linarith)
  have hZ_ge2 : 2 ≤ Z_lo := by
    refine le_trans ?_ hZ_cut; unfold Z_cut
    exact Nat.le_floor (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); push_cast; linarith)
  have hH_pos : 0 < (Nat.floor B : ℝ) := by
    have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
    exact_mod_cast Nat.floor_pos.mpr this
  have hH_hi : (Nat.floor B : ℝ) ≤ 2 * B := (Nat.floor_le hB_pos.le).trans (by linarith)
  let XSet := canonAnnulusFinset X_lo X_hi
  let ZSq := (canonAnnulusFinset Z_lo Z_hi).filter fun z => IsSquare (z.1 * z.2)
  let BaseSq := (XSet ×ˢ ZSq).filter fun xz => sQuad xz.2 xz.1 ≠ 0
  have hterm_diff : ∀ n ∈ Finset.Icc 1 N_max,
      fullDiscHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) (E₀ n) (c_inv n) (S_cut n) -
        discHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) (E₀ n) (c_inv n) (S_cut n) =
      ∑ xz ∈ BaseSq,
        if ((M₀ * n : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 ∧
            S_cut n ≤ |sQuadReal (intCast2 xz.2) (intCast2 xz.1)| then
          normShavedYArea B (Nat.floor B : ℝ)
            (hypScaleE (E₀ n) (c_inv n) (intCast2 xz.1) (intCast2 xz.2))
            (intCast2 xz.1) (intCast2 xz.2)
        else 0 := by
    intro n hn
    have hS1 := hS_ge1 n hn
    let Full_n := (canonAnnulusFinset X_lo X_hi ×ˢ canonAnnulusFinset Z_lo Z_hi).filter
      (fun xz => ((M₀ * n : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 ∧
        S_cut n ≤ |sQuadReal (intCast2 xz.2) (intCast2 xz.1)|)
    have hnsq_eq :
        (discDyadXZPairs X_lo X_hi Z_lo Z_hi (M₀ * n)).filter
          (fun xz => S_cut n ≤ |sQuadReal (intCast2 xz.2) (intCast2 xz.1)|) =
        Full_n.filter (fun xz => ¬ IsSquare (xz.2.1 * xz.2.2)) := by
      ext ⟨x, z⟩
      simp only [Full_n, discDyadXZPairs, canonAnnulusFinset, Finset.mem_filter, Finset.mem_product]
      tauto
    have hsq_eq :
        Full_n.filter (fun xz => IsSquare (xz.2.1 * xz.2.2)) =
        BaseSq.filter (fun xz => ((M₀ * n : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 ∧
          S_cut n ≤ |sQuadReal (intCast2 xz.2) (intCast2 xz.1)|) := by
      ext ⟨x, z⟩
      simp only [Full_n, BaseSq, XSet, ZSq, canonAnnulusFinset, Finset.mem_filter, Finset.mem_product]
      refine ⟨fun ⟨⟨⟨hx, hz⟩, hd, hs⟩, hsq⟩ => ?_, fun ⟨⟨⟨hx, hz, hsq⟩, _⟩, hd, hs⟩ => ⟨⟨⟨hx, hz⟩, hd, hs⟩, hsq⟩⟩
      refine ⟨⟨⟨hx, hz, hsq⟩, ?_⟩, hd, hs⟩
      intro h0
      rw [sQuadReal_intCast2, h0, Int.cast_zero, abs_zero] at hs
      linarith
    unfold fullDiscHypTerm discHypTerm
    change (∑ xz ∈ Full_n, _) - (∑ xz ∈ (discDyadXZPairs _ _ _ _ _).filter _, _) = _
    rw [hnsq_eq]
    have hpart := Finset.sum_filter_add_sum_filter_not Full_n (fun xz => IsSquare (xz.2.1 * xz.2.2))
      (fun xz => normShavedYArea B (Nat.floor B : ℝ)
        (hypScaleE (E₀ n) (c_inv n) (intCast2 xz.1) (intCast2 xz.2))
        (intCast2 xz.1) (intCast2 xz.2))
    rw [← hpart, add_sub_cancel_right, hsq_eq, Finset.sum_filter]
  have hdiff_nn :
      0 ≤ (∑ n ∈ Finset.Icc 1 N_max,
            fullDiscHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) (E₀ n) (c_inv n) (S_cut n)) -
          (∑ n ∈ Finset.Icc 1 N_max,
            discHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) (E₀ n) (c_inv n) (S_cut n)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm_diff]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact normShavedYArea_nonneg _ _ _ _ _
      · exact le_rfl
  rw [abs_sub_comm, abs_of_nonneg hdiff_nn, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl hterm_diff, Finset.sum_comm]
  let M_sup : ℝ := (64 * B * Real.log B) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
  let qZ := Real.sqrt (Real.sqrt (Z_lo : ℝ))
  have hxz_le : ∀ xz ∈ BaseSq,
      (∑ n ∈ Finset.Icc 1 N_max,
        if ((M₀ * n : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 ∧
            S_cut n ≤ |sQuadReal (intCast2 xz.2) (intCast2 xz.1)| then
          normShavedYArea B (Nat.floor B : ℝ)
            (hypScaleE (E₀ n) (c_inv n) (intCast2 xz.1) (intCast2 xz.2))
            (intCast2 xz.1) (intCast2 xz.2)
        else 0) ≤
        M_sup * (2 * divisorsPow16Const * (qZ ^ 3)) := by
    intro ⟨x, z⟩ hxz
    obtain ⟨hprod, hs_ne⟩ := Finset.mem_filter.mp hxz
    obtain ⟨hx, hz_sq⟩ := Finset.mem_product.mp hprod
    obtain ⟨hz, _⟩ := Finset.mem_filter.mp hz_sq
    obtain ⟨_, _, hx_lo, hx_hi⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, _, hz_lo, hz_hi⟩ := Finset.mem_filter.mp hz
    have hξ_ge : (X_lo : ℝ) ≤ realNorm2 (intCast2 x) := by
      rw [realNorm2_intCast2]; exact_mod_cast hx_lo.le
    have hζ_ge : (Z_lo : ℝ) ≤ realNorm2 (intCast2 z) := by
      rw [realNorm2_intCast2]; exact_mod_cast hz_lo.le
    have hξ1 : 1 ≤ realNorm2 (intCast2 x) := (by exact_mod_cast hX_ge1 : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ_ge
    have hζ2 : 2 ≤ realNorm2 (intCast2 z) := (by exact_mod_cast hZ_ge2 : (2 : ℝ) ≤ (Z_lo : ℝ)).trans hζ_ge
    have hnorm_le : ∀ n : ℕ,
        normShavedYArea B (Nat.floor B : ℝ)
          (hypScaleE (E₀ n) (c_inv n) (intCast2 x) (intCast2 z)) (intCast2 x) (intCast2 z) ≤
          M_sup := by
      intro n
      calc normShavedYArea B (Nat.floor B : ℝ) _ (intCast2 x) (intCast2 z)
          ≤ (64 * (Nat.floor B : ℝ) * Real.log B) /
              ((realNorm2 (intCast2 x)) ^ 2 * (realNorm2 (intCast2 z)) ^ 2) :=
            normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ2
        _ ≤ (64 * B * Real.log B) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Nat.floor_le hB_pos.le) (by norm_num)) hL_pos.le)
              (by positivity)
              (mul_le_mul (pow_le_pow_left₀ (by positivity) hξ_ge 2)
                (pow_le_pow_left₀ (by positivity) hζ_ge 2) (by positivity) (by positivity))
    let S_nat := (sQuad z x).natAbs
    have hS_pos : 1 ≤ S_nat := Int.natAbs_pos.mpr hs_ne
    have hS_hi : S_nat ≤ 16 * Z_lo ^ 3 := by
      have h1 : S_nat ≤ 2 * X_hi ^ 2 * Z_hi := by
        unfold S_nat sQuad
        calc (z.2 * x.1 ^ 2 - z.1 * x.2 ^ 2).natAbs
            ≤ (z.2 * x.1 ^ 2).natAbs + (z.1 * x.2 ^ 2).natAbs := Int.natAbs_sub_le _ _
          _ = z.2.natAbs * x.1.natAbs ^ 2 + z.1.natAbs * x.2.natAbs ^ 2 := by
              simp [Int.natAbs_mul, Int.natAbs_pow]
          _ ≤ Z_hi * X_hi ^ 2 + Z_hi * X_hi ^ 2 :=
              Nat.add_le_add
                (Nat.mul_le_mul ((le_max_right _ _).trans hz_hi)
                  (Nat.pow_le_pow_left ((le_max_left _ _).trans hx_hi) 2))
                (Nat.mul_le_mul ((le_max_left _ _).trans hz_hi)
                  (Nat.pow_le_pow_left ((le_max_right _ _).trans hx_hi) 2))
          _ = 2 * X_hi ^ 2 * Z_hi := by ring
      have hXhi_Z : X_hi ≤ 2 * Z_lo := hX_hi.trans (Nat.mul_le_mul_left 2 hXZ)
      calc S_nat ≤ 2 * X_hi ^ 2 * Z_hi := h1
        _ ≤ 2 * (2 * Z_lo) ^ 2 * (2 * Z_lo) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hXhi_Z 2)) hZ_hi
        _ = 16 * Z_lo ^ 3 := by ring
    let N_div := (Finset.Icc 1 N_max).filter (fun n => ((M₀ * n : ℕ) : ℤ) ∣ sQuad z x)
    have hcard_N : N_div.card ≤ S_nat.divisors.card := by
      have hinj : Set.InjOn (fun n : ℕ => M₀ * n) (N_div : Set ℕ) :=
        fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hM₀ h
      have hsub : N_div.image (fun n => M₀ * n) ⊆ S_nat.divisors := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        have hdvd := (Finset.mem_filter.mp hn).2
        exact Nat.mem_divisors.mpr ⟨Int.ofNat_dvd_left.mp hdvd, by omega⟩
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have htau_le : (S_nat.divisors.card : ℝ) ≤ 2 * divisorsPow16Const * (qZ ^ 3) := by
      have h1 : (1 : ℝ) ≤ (S_nat.divisors.card : ℝ) := by
        have : 1 ≤ S_nat.divisors.card :=
          Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩
        exact_mod_cast this
      have hp4 : (S_nat.divisors.card : ℝ) ≤ ((S_nat.divisors.card : ℝ) ^ 4) := by
        simpa using pow_le_pow_right₀ h1 (by omega : 1 ≤ 4)
      have hqS : Real.sqrt (Real.sqrt (S_nat : ℝ)) ≤ 2 * (qZ ^ 3) := by
        have hSr : (S_nat : ℝ) ≤ ((2 * qZ ^ 3) ^ 2) ^ 2 := by
          have hqZ4 : qZ ^ 4 = (Z_lo : ℝ) := by
            have h2 : qZ ^ 4 = (qZ ^ 2) ^ 2 := by ring
            dsimp [qZ]; rw [h2, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
          have hpow12 : ((2 * qZ ^ 3) ^ 2) ^ 2 = 16 * ((Z_lo : ℝ) ^ 3) := by
            calc ((2 * qZ ^ 3) ^ 2) ^ 2 = 16 * ((qZ ^ 4) ^ 3) := by ring
              _ = 16 * ((Z_lo : ℝ) ^ 3) := by rw [hqZ4]
          rw [hpow12]; exact_mod_cast hS_hi
        calc Real.sqrt (Real.sqrt (S_nat : ℝ))
            ≤ Real.sqrt (Real.sqrt (((2 * qZ ^ 3) ^ 2) ^ 2)) :=
              Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hSr)
          _ = 2 * qZ ^ 3 := by
              rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by dsimp [qZ]; positivity)]
      calc (S_nat.divisors.card : ℝ) ≤ ((S_nat.divisors.card : ℝ) ^ 4) := hp4
        _ ≤ divisorsPow16Const * Real.sqrt (Real.sqrt (S_nat : ℝ)) :=
            divisors_card_pow4_le_q4_reg hS_pos
        _ ≤ divisorsPow16Const * (2 * qZ ^ 3) :=
            mul_le_mul_of_nonneg_left hqS (divisorsPow16Const_ge_one.trans' zero_le_one)
        _ = 2 * divisorsPow16Const * (qZ ^ 3) := by ring
    calc (∑ n ∈ Finset.Icc 1 N_max,
            if ((M₀ * n : ℕ) : ℤ) ∣ sQuad z x ∧
                S_cut n ≤ |sQuadReal (intCast2 z) (intCast2 x)| then
              normShavedYArea B (Nat.floor B : ℝ)
                (hypScaleE (E₀ n) (c_inv n) (intCast2 x) (intCast2 z)) (intCast2 x) (intCast2 z)
            else 0)
        ≤ ∑ n ∈ Finset.Icc 1 N_max,
            if ((M₀ * n : ℕ) : ℤ) ∣ sQuad z x then M_sup else 0 := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases hdvd : ((M₀ * n : ℕ) : ℤ) ∣ sQuad z x
          · by_cases hcut : S_cut n ≤ |sQuadReal (intCast2 z) (intCast2 x)|
            · simp only [hdvd, hcut, and_self, ↓reduceIte]; exact hnorm_le n
            · simp only [hdvd, hcut, and_false, ↓reduceIte]; dsimp [M_sup]; positivity
          · simp only [hdvd, false_and, ↓reduceIte]; exact le_rfl
      _ = (N_div.card : ℝ) * M_sup := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S_nat.divisors.card : ℝ) * M_sup :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_N) (by dsimp [M_sup]; positivity)
      _ ≤ (2 * divisorsPow16Const * (qZ ^ 3)) * M_sup :=
          mul_le_mul_of_nonneg_right htau_le (by dsimp [M_sup]; positivity)
      _ = M_sup * (2 * divisorsPow16Const * (qZ ^ 3)) := by ring
  have hcard_X : (XSet.card : ℝ) ≤ 25 * ((X_lo : ℝ) ^ 2) := by
    have hsub : XSet ⊆ intBox2 X_hi := Finset.filter_subset _ _
    have h1 : XSet.card ≤ (intBox2 X_hi).card := Finset.card_le_card hsub
    have h2 : (intBox2 X_hi).card = (2 * X_hi + 1) * (2 * X_hi + 1) := by
      unfold intBox2
      rw [Finset.card_product]
      have hc : (Finset.Icc (-(X_hi : ℤ)) (X_hi : ℤ)).card = 2 * X_hi + 1 := by
        rw [Int.card_Icc]; omega
      rw [hc]
    have h3 : 2 * X_hi + 1 ≤ 5 * X_lo := by omega
    have h4 : XSet.card ≤ 25 * X_lo ^ 2 := by
      calc XSet.card ≤ (2 * X_hi + 1) * (2 * X_hi + 1) := h2 ▸ h1
        _ ≤ (5 * X_lo) * (5 * X_lo) := Nat.mul_le_mul h3 h3
        _ = 25 * X_lo ^ 2 := by ring
    exact_mod_cast h4
  have hcard_ZSq : (ZSq.card : ℝ) ≤ 2 * (Z_lo : ℝ) := by
    have hsub : ZSq ⊆ (intBox2 Z_hi).filter
        (fun z => IsCanon2 z ∧ 1 < MaxNorm2 z ∧ IsSquare (z.1 * z.2)) := by
      intro z hz
      obtain ⟨hz_ann, hsq⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz_box, hcan, hz_lo, _⟩ := Finset.mem_filter.mp hz_ann
      exact Finset.mem_filter.mpr ⟨hz_box, hcan, by omega, hsq⟩
    calc (ZSq.card : ℝ)
        ≤ (((intBox2 Z_hi).filter
            (fun z => IsCanon2 z ∧ 1 < MaxNorm2 z ∧ IsSquare (z.1 * z.2))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (Z_hi : ℝ) := card_canon_isSquare_intBox2_le Z_hi
      _ ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
  have hcard_Base : (BaseSq.card : ℝ) ≤ 50 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ) := by
    have h1 : BaseSq.card ≤ (XSet ×ˢ ZSq).card := Finset.card_le_card (Finset.filter_subset _ _)
    calc (BaseSq.card : ℝ) ≤ ((XSet ×ˢ ZSq).card : ℝ) := by exact_mod_cast h1
      _ = (XSet.card : ℝ) * (ZSq.card : ℝ) := by rw [Finset.card_product]; push_cast; rfl
      _ ≤ (25 * ((X_lo : ℝ) ^ 2)) * (2 * (Z_lo : ℝ)) :=
          mul_le_mul hcard_X hcard_ZSq (Nat.cast_nonneg _) (by positivity)
      _ = 50 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ) := by ring
  have hqZ_ge : (Real.log B) ^ 40 ≤ qZ := by
    have hZ_L : (Real.log B) ^ 160 ≤ (Z_lo : ℝ) := by
      have hzc : (Real.log B) ^ 160 ≤ (Z_cut B : ℝ) := by
        unfold Z_cut
        have hlt := Nat.lt_floor_add_one (32 * (Real.log B) ^ 160)
        have h1 : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith)
        linarith
      exact hzc.trans (by exact_mod_cast hZ_cut)
    have hp160 : ((Real.log B) ^ 40) ^ 2 ^ 2 = (Real.log B) ^ 160 := by ring
    dsimp [qZ]
    calc (Real.log B) ^ 40
        = Real.sqrt (Real.sqrt ((((Real.log B) ^ 40) ^ 2) ^ 2)) := by
            rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt (Real.sqrt (Z_lo : ℝ)) :=
            Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by
              have : (((Real.log B) ^ 40) ^ 2) ^ 2 = (Real.log B) ^ 160 := by ring
              rw [this]; exact hZ_L))
  have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_ge1
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
  have hqZ_pos : 0 < qZ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hZ_pos)
  have hqZ4 : qZ ^ 4 = (Z_lo : ℝ) := by
    have h2 : qZ ^ 4 = (qZ ^ 2) ^ 2 := by ring
    dsimp [qZ]; rw [h2, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hZ_pos.le]
  calc (∑ xz ∈ BaseSq,
          ∑ n ∈ Finset.Icc 1 N_max,
            if ((M₀ * n : ℕ) : ℤ) ∣ sQuad xz.2 xz.1 ∧
                S_cut n ≤ |sQuadReal (intCast2 xz.2) (intCast2 xz.1)| then
              normShavedYArea B (Nat.floor B : ℝ)
                (hypScaleE (E₀ n) (c_inv n) (intCast2 xz.1) (intCast2 xz.2))
                (intCast2 xz.1) (intCast2 xz.2)
            else 0)
      ≤ ∑ _xz ∈ BaseSq, M_sup * (2 * divisorsPow16Const * (qZ ^ 3)) :=
        Finset.sum_le_sum hxz_le
    _ = (BaseSq.card : ℝ) * (M_sup * (2 * divisorsPow16Const * (qZ ^ 3))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (50 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) *
          (M_sup * (2 * divisorsPow16Const * (qZ ^ 3))) :=
        mul_le_mul_of_nonneg_right hcard_Base
          (mul_nonneg (by dsimp [M_sup]; positivity)
            (mul_nonneg (mul_nonneg zero_le_two (divisorsPow16Const_ge_one.trans' zero_le_one))
              (by positivity)))
    _ = (6400 * divisorsPow16Const * B * Real.log B) / qZ := by
        dsimp [M_sup]
        rw [← hqZ4]
        field_simp [hX_pos.ne', hqZ_pos.ne']; ring
    _ ≤ (6400 * divisorsPow16Const * B * Real.log B) / ((Real.log B) ^ 40) :=
        div_le_div_of_nonneg_left
          (by have := divisorsPow16Const_ge_one; positivity)
          (by positivity) hqZ_ge
    _ ≤ (6400 * divisorsPow16Const * B) / ((Real.log B) ^ 2) := by
        rw [show (6400 * divisorsPow16Const * B * Real.log B) / ((Real.log B) ^ 40) =
              (6400 * divisorsPow16Const * B) / ((Real.log B) ^ 39) by
            have h40 : (Real.log B) ^ 40 = (Real.log B) ^ 39 * Real.log B := by ring
            rw [h40]; field_simp [hL_pos.ne']]
        exact div_le_div_of_nonneg_left
          (by have := divisorsPow16Const_ge_one; positivity)
          (by positivity)
          (pow_le_pow_right₀ (by linarith : 1 ≤ Real.log B) (by omega : 2 ≤ 39))



/-- Submultiplicativity of divisor counts `τ(a b) ≤ τ(a) τ(b)`. -/
lemma divisors_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rcases eq_zero_or_pos a with rfl | ha_pos
  · simp
  rcases eq_zero_or_pos b with rfl | hb_pos
  · simp
  let φ (d : ℕ) : ℕ × ℕ := (Nat.gcd d a, d / Nat.gcd d a)
  have hsub : (a * b).divisors.image φ ⊆ a.divisors ×ˢ b.divisors := by
    intro uv huv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp huv
    have hd_dvd : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    set g := Nat.gcd d a
    have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right d a) ha_pos
    have hg_a : g ∈ a.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, by omega⟩
    have hcop : Nat.Coprime (d / g) (a / g) :=
      Nat.coprime_div_gcd_div_gcd hg_pos
    have hd_ab : (d / g) ∣ (a / g) * b := by
      obtain ⟨k, hk⟩ := hd_dvd
      have h1 : g * ((d / g) * k) = g * ((a / g) * b) := by
        calc g * ((d / g) * k) = (g * (d / g)) * k := by ring
          _ = d * k := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)]
          _ = a * b := hk.symm
          _ = (g * (a / g)) * b := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)]
          _ = g * ((a / g) * b) := by ring
      exact ⟨k, (Nat.eq_of_mul_eq_mul_left hg_pos h1).symm⟩
    have hqb : d / g ∈ b.divisors :=
      Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_left hd_ab, by omega⟩
    exact Finset.mem_product.mpr ⟨hg_a, hqb⟩
  have hinj : Set.InjOn φ ((a * b).divisors : Set ℕ) := by
    intro d₁ _ d₂ _ h
    have h1 : (φ d₁).1 = (φ d₂).1 := congrArg Prod.fst h
    have h2 : (φ d₁).2 = (φ d₂).2 := congrArg Prod.snd h
    dsimp [φ] at h1 h2
    calc d₁ = Nat.gcd d₁ a * (d₁ / Nat.gcd d₁ a) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ a)).symm
      _ = Nat.gcd d₂ a * (d₂ / Nat.gcd d₂ a) := by rw [h2, h1]
      _ = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ a)
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_product]
  exact Finset.card_le_card hsub

/-- Harmonic sum bound `∑_{n = 1}^N 1 / n ≤ 1 + log N` for `N ≥ 1`. -/
lemma sum_inv_Icc_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = 1 + k := ⟨N - 1, by omega⟩
  clear hN
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (1 + (k + 1)) =
        insert (1 + k + 1) (Finset.Icc 1 (1 + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    set m := 1 + k
    have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
        Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hexp2 := Real.add_one_le_exp (-((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))
      have hlhs : -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hm1_pos.ne']; ring
      rw [hlhs] at hexp2
      have hlog := Real.log_le_log (div_pos hm_pos hm1_pos) hexp2
      rw [Real.log_exp, Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
      linarith
    have hcast : ((1 + (k + 1) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      dsimp [m]; exact_mod_cast (show 1 + (k + 1) = 1 + k + 1 by omega)
    rw [hcast]
    have hcast2 : (1 + k + 1 : ℕ) = m + 1 := rfl
    rw [hcast2]
    linarith

lemma sum_gcd_div_sq_Icc_le {m L : ℕ} (hm : 1 ≤ m) :
    (∑ ℓ ∈ Finset.Icc 1 L, (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) ≤
      2 * (∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ)) := by
  have hmaps : ∀ ℓ ∈ Finset.Icc 1 L, Nat.gcd m ℓ ∈ m.divisors := fun ℓ _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m ℓ, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd).1
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hm
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  let Fib := (Finset.Icc 1 L).filter (fun ℓ => Nat.gcd m ℓ = d)
  change (∑ ℓ ∈ Fib, (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) ≤ 2 * ((1 : ℝ) / (d : ℝ))
  have hsub : Fib.image (fun ℓ => ℓ / d) ⊆ Finset.Icc 1 L := by
    intro q hq
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hℓ_icc, hgcd⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hℓ1, hℓL⟩ := Finset.mem_Icc.mp hℓ_icc
    have hd_ℓ : d ∣ ℓ := hgcd ▸ Nat.gcd_dvd_right m ℓ
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hℓ1 hd_ℓ) hd_pos,
      (Nat.div_le_self ℓ d).trans hℓL⟩
  have hinj : Set.InjOn (fun ℓ : ℕ => ℓ / d) (Fib : Set ℕ) := by
    intro ℓ₁ h1 ℓ₂ h2 heq
    dsimp at heq
    have hd1 : d ∣ ℓ₁ := (Finset.mem_filter.mp h1).2 ▸ Nat.gcd_dvd_right m ℓ₁
    have hd2 : d ∣ ℓ₂ := (Finset.mem_filter.mp h2).2 ▸ Nat.gcd_dvd_right m ℓ₂
    calc ℓ₁ = d * (ℓ₁ / d) := (Nat.mul_div_cancel' hd1).symm
      _ = d * (ℓ₂ / d) := by rw [heq]
      _ = ℓ₂ := Nat.mul_div_cancel' hd2
  have hfib_eq :
      (∑ ℓ ∈ Fib, (Nat.gcd m ℓ : ℝ) / ((ℓ : ℝ) ^ 2)) =
        ((1 : ℝ) / (d : ℝ)) *
          ∑ q ∈ Fib.image (fun ℓ => ℓ / d), (1 : ℝ) / ((q : ℝ) ^ 2) := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hgcd : Nat.gcd m ℓ = d := (Finset.mem_filter.mp hℓ).2
    have hd_ℓ : d ∣ ℓ := hgcd ▸ Nat.gcd_dvd_right m ℓ
    have hmul : (d : ℝ) * ((ℓ / d : ℕ) : ℝ) = (ℓ : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hd_ℓ
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
    have hq_pos : (0 : ℝ) < ((ℓ / d : ℕ) : ℝ) := by nlinarith
    rw [hgcd, ← hmul]
    field_simp [hd_r.ne', hq_pos.ne']
  rw [hfib_eq, mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (sum_inv_sq_Icc_le_two L)

lemma sum_inv_divisors_mul_Icc_le {M₀ N : ℕ} (hM₀ : 1 ≤ M₀) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N,
      (∑ d ∈ (M₀ * n).divisors, (1 : ℝ) / (d : ℝ)) / (n : ℝ)) ≤
      2 * (1 + Real.log (M₀ : ℝ)) * (1 + Real.log (N : ℝ)) := by
  have hpt : ∀ n ∈ Finset.Icc 1 N,
      (∑ d ∈ (M₀ * n).divisors, (1 : ℝ) / (d : ℝ)) ≤
        (∑ d₁ ∈ M₀.divisors, (1 : ℝ) / (d₁ : ℝ)) *
          (∑ d₂ ∈ n.divisors, (1 : ℝ) / (d₂ : ℝ)) := by
    intro n hn
    have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [Finset.sum_mul_sum]
    let φ (d : ℕ) : ℕ × ℕ := (Nat.gcd d M₀, d / Nat.gcd d M₀)
    let gfn (uv : ℕ × ℕ) : ℝ := ((1 : ℝ) / (uv.1 : ℝ)) * ((1 : ℝ) / (uv.2 : ℝ))
    have hsub : (M₀ * n).divisors.image φ ⊆ M₀.divisors ×ˢ n.divisors := by
      intro uv huv
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp huv
      have hd_dvd : d ∣ M₀ * n := (Nat.mem_divisors.mp hd).1
      set g := Nat.gcd d M₀
      have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right d M₀) hM₀
      have hcop : Nat.Coprime (d / g) (M₀ / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hd_mn : (d / g) ∣ (M₀ / g) * n := by
        obtain ⟨k, hk⟩ := hd_dvd
        have h1 : g * ((d / g) * k) = g * ((M₀ / g) * n) := by
          calc g * ((d / g) * k) = (g * (d / g)) * k := by ring
            _ = d * k := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d M₀)]
            _ = M₀ * n := hk.symm
            _ = (g * (M₀ / g)) * n := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right d M₀)]
            _ = g * ((M₀ / g) * n) := by ring
        exact ⟨k, (Nat.eq_of_mul_eq_mul_left hg_pos h1).symm⟩
      exact Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d M₀, by omega⟩,
         Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_left hd_mn, by omega⟩⟩
    have hinj : Set.InjOn φ ((M₀ * n).divisors : Set ℕ) := by
      intro d₁ _ d₂ _ h
      have h1 : (φ d₁).1 = (φ d₂).1 := congrArg Prod.fst h
      have h2 : (φ d₁).2 = (φ d₂).2 := congrArg Prod.snd h
      dsimp [φ] at h1 h2
      calc d₁ = Nat.gcd d₁ M₀ * (d₁ / Nat.gcd d₁ M₀) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ M₀)).symm
        _ = Nat.gcd d₂ M₀ * (d₂ / Nat.gcd d₂ M₀) := by rw [h2, h1]
        _ = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ M₀)
    calc (∑ d ∈ (M₀ * n).divisors, (1 : ℝ) / (d : ℝ))
        = ∑ d ∈ (M₀ * n).divisors, gfn (φ d) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          dsimp [gfn]
          have hmul : ((φ d).1 : ℝ) * ((φ d).2 : ℝ) = (d : ℝ) := by
            dsimp [φ]
            exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left d M₀)
          rw [one_div_mul_one_div, hmul]
      _ = ∑ uv ∈ (M₀ * n).divisors.image φ, gfn uv :=
          (Finset.sum_image (f := gfn) hinj).symm
      _ ≤ ∑ uv ∈ M₀.divisors ×ˢ n.divisors, gfn uv :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [gfn]; positivity)
      _ = ∑ d₁ ∈ M₀.divisors, ∑ d₂ ∈ n.divisors,
            ((1 : ℝ) / (d₁ : ℝ)) * ((1 : ℝ) / (d₂ : ℝ)) :=
          Finset.sum_product _ _ _
  have hM₀_sum : (∑ d₁ ∈ M₀.divisors, (1 : ℝ) / (d₁ : ℝ)) ≤ 1 + Real.log (M₀ : ℝ) := by
    have hsub : M₀.divisors ⊆ Finset.Icc 1 M₀ := fun d hd => by
      have hd_dvd := (Nat.mem_divisors.mp hd).1
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd_dvd hM₀, Nat.le_of_dvd hM₀ hd_dvd⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (sum_inv_Icc_le_one_add_log hM₀)
  have hN_sum :
      (∑ n ∈ Finset.Icc 1 N, (∑ d₂ ∈ n.divisors, (1 : ℝ) / (d₂ : ℝ)) / (n : ℝ)) ≤
        2 * (1 + Real.log (N : ℝ)) := by
    let Pairs := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun dn => dn.1 ∣ dn.2)
    have hlhs :
        (∑ n ∈ Finset.Icc 1 N, (∑ d₂ ∈ n.divisors, (1 : ℝ) / (d₂ : ℝ)) / (n : ℝ)) =
          ∑ dn ∈ Pairs, (1 : ℝ) / ((dn.1 : ℝ) * (dn.2 : ℝ)) := by
      have hmaps : ∀ dn ∈ Pairs, dn.2 ∈ Finset.Icc 1 N := fun dn hdn =>
        (Finset.mem_product.mp (Finset.mem_filter.mp hdn).1).2
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnL : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hfib : Pairs.filter (fun dn => dn.2 = n) =
          n.divisors.image (fun d₂ => (d₂, n)) := by
        ext ⟨d₂, n'⟩
        simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_image, Nat.mem_divisors, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, hdv⟩, hneq⟩
          subst hneq
          exact ⟨d₂, ⟨hdv, by omega⟩, rfl, rfl⟩
        · rintro ⟨d', ⟨hdv, _⟩, rfl, rfl⟩
          exact ⟨⟨⟨⟨Nat.pos_of_dvd_of_pos hdv hn1, (Nat.le_of_dvd hn1 hdv).trans hnL⟩,
            ⟨hn1, hnL⟩⟩, hdv⟩, rfl⟩
      rw [hfib, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1), Finset.sum_div]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      rw [div_div]
    rw [hlhs]
    have hmaps1 : ∀ dn ∈ Pairs, dn.1 ∈ Finset.Icc 1 N := fun dn hdn =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hdn).1).1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps1]
    have hd_bound : ∀ d₀ ∈ Finset.Icc 1 N,
        (∑ dn ∈ Pairs.filter (fun dn => dn.1 = d₀), (1 : ℝ) / ((dn.1 : ℝ) * (dn.2 : ℝ))) ≤
          ((1 : ℝ) / ((d₀ : ℝ) ^ 2)) * (1 + Real.log (N : ℝ)) := by
      intro d₀ hd
      have hd1 : 1 ≤ d₀ := (Finset.mem_Icc.mp hd).1
      have hd_r : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd1
      let Fib := Pairs.filter (fun dn => dn.1 = d₀)
      have hsub : Fib.image (fun dn => dn.2 / d₀) ⊆ Finset.Icc 1 N := by
        intro q hq
        obtain ⟨⟨d', n⟩, hdn, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hp, hd_eq⟩ := Finset.mem_filter.mp hdn
        dsimp at hd_eq
        obtain ⟨hprod, hdv⟩ := Finset.mem_filter.mp hp
        rw [hd_eq] at hdv
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdv) hd1,
          (Nat.div_le_self n d₀).trans hnN⟩
      have hinj : Set.InjOn (fun dn : ℕ × ℕ => dn.2 / d₀) (Fib : Set (ℕ × ℕ)) := by
        intro ⟨d₁, n₁⟩ h1 ⟨d₂, n₂⟩ h2 heq
        have he1 : d₁ = d₀ := (Finset.mem_filter.mp h1).2
        have he2 : d₂ = d₀ := (Finset.mem_filter.mp h2).2
        have hdv1 : d₁ ∣ n₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have hdv2 : d₂ ∣ n₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        rw [he1] at hdv1; rw [he2] at hdv2
        ext
        · exact he1.trans he2.symm
        · dsimp at heq
          calc n₁ = d₀ * (n₁ / d₀) := (Nat.mul_div_cancel' hdv1).symm
            _ = d₀ * (n₂ / d₀) := by rw [heq]
            _ = n₂ := Nat.mul_div_cancel' hdv2
      have hfib_eq :
          (∑ dn ∈ Fib, (1 : ℝ) / ((dn.1 : ℝ) * (dn.2 : ℝ))) =
            ((1 : ℝ) / ((d₀ : ℝ) ^ 2)) *
              ∑ q ∈ Fib.image (fun dn => dn.2 / d₀), (1 : ℝ) / (q : ℝ) := by
        rw [Finset.sum_image (f := fun q : ℕ => (1 : ℝ) / (q : ℝ)) hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ⟨d', n⟩ hdn => ?_
        have hd_eq : d' = d₀ := (Finset.mem_filter.mp hdn).2
        have hdv : d' ∣ n := (Finset.mem_filter.mp (Finset.mem_filter.mp hdn).1).2
        rw [hd_eq] at hdv
        dsimp
        rw [hd_eq]
        have hmul : (d₀ : ℝ) * ((n / d₀ : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hdv
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have hn1 := (Finset.mem_Icc.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp hdn).1).1).2).1
          exact_mod_cast hn1
        have hq_pos : (0 : ℝ) < ((n / d₀ : ℕ) : ℝ) := by nlinarith
        rw [← hmul]
        field_simp [hd_r.ne', hq_pos.ne']
      rw [hfib_eq]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
          (sum_inv_Icc_le_one_add_log hN))
        (by positivity)
    calc (∑ d₀ ∈ Finset.Icc 1 N,
            ∑ dn ∈ Pairs.filter (fun dn => dn.1 = d₀), (1 : ℝ) / ((dn.1 : ℝ) * (dn.2 : ℝ)))
        ≤ ∑ d₀ ∈ Finset.Icc 1 N, ((1 : ℝ) / ((d₀ : ℝ) ^ 2)) * (1 + Real.log (N : ℝ)) :=
          Finset.sum_le_sum hd_bound
      _ = (∑ d₀ ∈ Finset.Icc 1 N, (1 : ℝ) / ((d₀ : ℝ) ^ 2)) * (1 + Real.log (N : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ 2 * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_inv_sq_Icc_le_two N)
            (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hN)))
  calc (∑ n ∈ Finset.Icc 1 N,
          (∑ d ∈ (M₀ * n).divisors, (1 : ℝ) / (d : ℝ)) / (n : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 N,
          ((∑ d₁ ∈ M₀.divisors, (1 : ℝ) / (d₁ : ℝ)) *
            (∑ d₂ ∈ n.divisors, (1 : ℝ) / (d₂ : ℝ))) / (n : ℝ) := by
        refine Finset.sum_le_sum fun n hn =>
          div_le_div_of_nonneg_right (hpt n hn) (Nat.cast_nonneg n)
    _ = (∑ d₁ ∈ M₀.divisors, (1 : ℝ) / (d₁ : ℝ)) *
          ∑ n ∈ Finset.Icc 1 N,
            (∑ d₂ ∈ n.divisors, (1 : ℝ) / (d₂ : ℝ)) / (n : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
    _ ≤ (1 + Real.log (M₀ : ℝ)) * (2 * (1 + Real.log (N : ℝ))) :=
        mul_le_mul hM₀_sum hN_sum
          (Finset.sum_nonneg fun _ _ => div_nonneg
            (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _))
          (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hM₀)))
    _ = 2 * (1 + Real.log (M₀ : ℝ)) * (1 + Real.log (N : ℝ)) := by ring

/-- Sublattice inner `z'`-sum at Möbius scale `ℓ_z` for fixed modulus `m`. -/
def zSublatHypTerm (B : ℝ) (X_lo X_hi Z_lo Z_hi m ℓ_z : ℕ) (E₀ c_inv S_cut : ℝ) : ℝ :=
  ∑ x ∈ canonAnnulusFinset X_lo X_hi,
    ∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
        ((ℓ_z : ℝ) • intCast2 z') ∈ contZSliceSet Z_lo Z_hi S_cut (intCast2 x) ∧
          (((m / Nat.gcd m ℓ_z : ℕ) : ℤ) ∣ F1Int (x.1 ^ 2, x.2 ^ 2) z')),
      normShavedYArea B (Nat.floor B : ℝ)
        (hypScaleE E₀ c_inv (intCast2 x) ((ℓ_z : ℝ) • intCast2 z'))
        (intCast2 x) ((ℓ_z : ℝ) • intCast2 z')

lemma dvd_mul_sQuad_iff_quot_dvd_F1Int {m ℓ_z : ℕ} (hm : 1 ≤ m) (_hℓ : 1 ≤ ℓ_z)
    (x z' : ℤ × ℤ) :
    ((m : ℤ) ∣ sQuad (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) x) ↔
      (((m / Nat.gcd m ℓ_z : ℕ) : ℤ) ∣ F1Int (x.1 ^ 2, x.2 ^ 2) z') := by
  have hs : sQuad (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) x =
      (ℓ_z : ℤ) * F1Int (x.1 ^ 2, x.2 ^ 2) z' := by
    unfold sQuad F1Int; dsimp; ring
  rw [hs]
  set g := Nat.gcd m ℓ_z
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left m ℓ_z) hm
  set m' := m / g
  set ℓ' := ℓ_z / g
  have hm_eq : m = g * m' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m ℓ_z)).symm
  have hℓ_eq : ℓ_z = g * ℓ' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m ℓ_z)).symm
  have hcop : Nat.Coprime m' ℓ' := Nat.coprime_div_gcd_div_gcd hg_pos
  set F_nat := (F1Int (x.1 ^ 2, x.2 ^ 2) z').natAbs
  constructor
  · intro hdv
    have hnat : m ∣ ℓ_z * F_nat := by
      have h1 := Int.ofNat_dvd_left.mp hdv
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
    obtain ⟨k, hk⟩ := hnat
    have hmul : g * (ℓ' * F_nat) = g * (m' * k) := by
      calc g * (ℓ' * F_nat) = (g * ℓ') * F_nat := by ring
        _ = ℓ_z * F_nat := by rw [← hℓ_eq]
        _ = m * k := hk
        _ = (g * m') * k := by rw [← hm_eq]
        _ = g * (m' * k) := by ring
    have hdvd_mul : m' ∣ ℓ' * F_nat := ⟨k, Nat.eq_of_mul_eq_mul_left hg_pos hmul⟩
    exact Int.ofNat_dvd_left.mpr (hcop.dvd_of_dvd_mul_left hdvd_mul)
  · intro hdv
    have hnat : m' ∣ F_nat := Int.ofNat_dvd_left.mp hdv
    obtain ⟨k, hk⟩ := hnat
    have hnat2 : m ∣ ((ℓ_z : ℤ) * F1Int (x.1 ^ 2, x.2 ^ 2) z').natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      change m ∣ ℓ_z * F_nat
      refine ⟨ℓ' * k, ?_⟩
      rw [hm_eq, hℓ_eq, hk]; ring
    exact Int.ofNat_dvd_left.mpr hnat2

/-- Exact Möbius expansion of `fullDiscHypTerm` into linear `z`-sublattices `zSublatHypTerm`. -/
lemma fullDiscHypTerm_eq_sum_moebius_zSublat (B : ℝ)
    {X_lo X_hi Z_lo Z_hi m : ℕ} (hZ_lo : 1 ≤ Z_lo) (hm : 1 ≤ m)
    (E₀ c_inv S_cut : ℝ) :
    fullDiscHypTerm B X_lo X_hi Z_lo Z_hi m E₀ c_inv S_cut =
      ∑ ℓ_z ∈ Finset.Icc 1 Z_hi,
        (ArithmeticFunction.moebius ℓ_z : ℝ) *
          zSublatHypTerm B X_lo X_hi Z_lo Z_hi m ℓ_z E₀ c_inv S_cut := by
  let XSet := canonAnnulusFinset X_lo X_hi
  let ZAll := (intBox2 Z_hi).filter fun z =>
    0 < z.2 ∧ Z_lo < MaxNorm2 z ∧ MaxNorm2 z ≤ Z_hi
  have hZ_can : canonAnnulusFinset Z_lo Z_hi =
      ZAll.filter (fun z => Int.gcd z.1 z.2 = 1) := by
    ext z
    simp only [canonAnnulusFinset, ZAll, Finset.mem_filter]
    constructor
    · rintro ⟨hbox, hcan, hlo, hhi⟩
      have hgt1 : 1 < MaxNorm2 z := lt_of_le_of_lt hZ_lo hlo
      obtain ⟨hgcd, hz2⟩ := (isCanon2_iff_of_one_lt_maxNorm2 hgt1).mp hcan
      exact ⟨⟨hbox, hz2, hlo, hhi⟩, hgcd⟩
    · rintro ⟨⟨hbox, hz2, hlo, hhi⟩, hgcd⟩
      exact ⟨hbox, ⟨hgcd, Or.inl hz2⟩, hlo, hhi⟩
  have hmoeb : ∀ z ∈ ZAll,
      (if Int.gcd z.1 z.2 = 1 then (1 : ℝ) else 0) =
        ∑ ℓ_z ∈ Finset.Icc 1 Z_hi,
          if ((ℓ_z : ℤ) ∣ z.1 ∧ (ℓ_z : ℤ) ∣ z.2) then
            (ArithmeticFunction.moebius ℓ_z : ℝ)
          else 0 := by
    intro z hz
    obtain ⟨_, hz2_pos, _, hz_hi⟩ := Finset.mem_filter.mp hz
    set g := Int.gcd z.1 z.2
    have hg_pos : 1 ≤ g := by
      apply Nat.pos_of_ne_zero; intro h0
      have := (Int.gcd_eq_zero_iff.mp h0).2; omega
    have hg_hi : g ≤ Z_hi := by
      have h1 : g ≤ z.2.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz2_pos.ne')
        (Int.gcd_dvd_natAbs_right z.1 z.2)
      exact h1.trans ((le_max_right _ _).trans hz_hi)
    have hfilt : (Finset.Icc (1 : ℕ) Z_hi).filter
        (fun ℓ_z : ℕ => ((ℓ_z : ℤ) ∣ z.1 ∧ (ℓ_z : ℤ) ∣ z.2)) = g.divisors := by
      ext ℓ_z
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨Nat.dvd_gcd (Int.ofNat_dvd_left.mp h1) (Int.ofNat_dvd_left.mp h2), by omega⟩
      · rintro ⟨hdvd, _⟩
        have hd1 : ℓ_z ∣ z.1.natAbs := dvd_trans hdvd (Nat.gcd_dvd_left _ _)
        have hd2 : ℓ_z ∣ z.2.natAbs := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hg_pos, (Nat.le_of_dvd hg_pos hdvd).trans hg_hi⟩,
          Int.ofNat_dvd_left.mpr hd1, Int.ofNat_dvd_left.mpr hd2⟩
    rw [← Finset.sum_filter, hfilt]
    have hmz :=
      congrArg (fun f : ArithmeticFunction ℤ => f g) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
    have hc := congrArg (Int.cast (R := ℝ)) hmz
    by_cases hg1 : g = 1
    · simp only [hg1, ↓reduceIte] at hc ⊢; push_cast at hc; exact hc.symm
    · simp only [hg1, ↓reduceIte] at hc ⊢; push_cast at hc; exact hc.symm
  unfold fullDiscHypTerm zSublatHypTerm
  change (∑ xz ∈ (XSet ×ˢ canonAnnulusFinset Z_lo Z_hi).filter _, _) = _
  rw [Finset.sum_filter, Finset.sum_product, hZ_can]
  have hlhs :
      (∑ x ∈ XSet, ∑ z ∈ ZAll.filter (fun z => Int.gcd z.1 z.2 = 1),
        if (m : ℤ) ∣ sQuad z x ∧ S_cut ≤ |sQuadReal (intCast2 z) (intCast2 x)| then
          normShavedYArea B (Nat.floor B : ℝ)
            (hypScaleE E₀ c_inv (intCast2 x) (intCast2 z)) (intCast2 x) (intCast2 z)
        else 0) =
      ∑ ℓ_z ∈ Finset.Icc 1 Z_hi,
        (ArithmeticFunction.moebius ℓ_z : ℝ) *
          ∑ x ∈ XSet,
            ∑ z ∈ ZAll.filter (fun z => (ℓ_z : ℤ) ∣ z.1 ∧ (ℓ_z : ℤ) ∣ z.2),
              if (m : ℤ) ∣ sQuad z x ∧ S_cut ≤ |sQuadReal (intCast2 z) (intCast2 x)| then
                normShavedYArea B (Nat.floor B : ℝ)
                  (hypScaleE E₀ c_inv (intCast2 x) (intCast2 z)) (intCast2 x) (intCast2 z)
              else 0 := by
    calc (∑ x ∈ XSet, ∑ z ∈ ZAll.filter (fun z => Int.gcd z.1 z.2 = 1),
            if (m : ℤ) ∣ sQuad z x ∧ S_cut ≤ |sQuadReal (intCast2 z) (intCast2 x)| then
              normShavedYArea B (Nat.floor B : ℝ)
                (hypScaleE E₀ c_inv (intCast2 x) (intCast2 z)) (intCast2 x) (intCast2 z)
            else 0)
        = ∑ x ∈ XSet, ∑ z ∈ ZAll,
            (if Int.gcd z.1 z.2 = 1 then (1 : ℝ) else 0) *
              (if (m : ℤ) ∣ sQuad z x ∧ S_cut ≤ |sQuadReal (intCast2 z) (intCast2 x)| then
                normShavedYArea B (Nat.floor B : ℝ)
                  (hypScaleE E₀ c_inv (intCast2 x) (intCast2 z)) (intCast2 x) (intCast2 z)
              else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      _ = ∑ x ∈ XSet, ∑ z ∈ ZAll,
            (∑ ℓ_z ∈ Finset.Icc 1 Z_hi,
              if ((ℓ_z : ℤ) ∣ z.1 ∧ (ℓ_z : ℤ) ∣ z.2) then
                (ArithmeticFunction.moebius ℓ_z : ℝ)
              else 0) *
              (if (m : ℤ) ∣ sQuad z x ∧ S_cut ≤ |sQuadReal (intCast2 z) (intCast2 x)| then
                normShavedYArea B (Nat.floor B : ℝ)
                  (hypScaleE E₀ c_inv (intCast2 x) (intCast2 z)) (intCast2 x) (intCast2 z)
              else 0) := by
          refine Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun z hz => by rw [hmoeb z hz]
      _ = ∑ ℓ_z ∈ Finset.Icc 1 Z_hi,
            (ArithmeticFunction.moebius ℓ_z : ℝ) *
              ∑ x ∈ XSet,
                ∑ z ∈ ZAll.filter (fun z => (ℓ_z : ℤ) ∣ z.1 ∧ (ℓ_z : ℤ) ∣ z.2),
                  if (m : ℤ) ∣ sQuad z x ∧ S_cut ≤ |sQuadReal (intCast2 z) (intCast2 x)| then
                    normShavedYArea B (Nat.floor B : ℝ)
                      (hypScaleE E₀ c_inv (intCast2 x) (intCast2 z)) (intCast2 x) (intCast2 z)
                  else 0 := by
          simp_rw [Finset.sum_mul]
          conv_lhs =>
            arg 2; ext x
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ_z _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          conv_rhs => rw [Finset.sum_filter (s := ZAll)]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  rw [hlhs]
  refine Finset.sum_congr rfl fun ℓ_z hℓ => ?_
  have hℓ1 : 1 ≤ ℓ_z := (Finset.mem_Icc.mp hℓ).1
  have hℓ_z_pos : (0 : ℤ) < (ℓ_z : ℤ) := by exact_mod_cast hℓ1
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter]
  let Src := (ZAll.filter (fun z => (ℓ_z : ℤ) ∣ z.1 ∧ (ℓ_z : ℤ) ∣ z.2)).filter
    (fun z => (m : ℤ) ∣ sQuad z x ∧ S_cut ≤ |sQuadReal (intCast2 z) (intCast2 x)|)
  let Tgt := (intBox2 Z_hi).filter (fun z' =>
    ((ℓ_z : ℝ) • intCast2 z') ∈ contZSliceSet Z_lo Z_hi S_cut (intCast2 x) ∧
      (((m / Nat.gcd m ℓ_z : ℕ) : ℤ) ∣ F1Int (x.1 ^ 2, x.2 ^ 2) z'))
  change (∑ z ∈ Src, _) = ∑ z' ∈ Tgt, _
  refine Finset.sum_bij (fun z _ => (z.1 / (ℓ_z : ℤ), z.2 / (ℓ_z : ℤ))) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hz_f1, hm_dvd, hs_cut⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz_all, hdv1, hdv2⟩ := Finset.mem_filter.mp hz_f1
    obtain ⟨_, hz2_pos, hz_lo, hz_hi⟩ := Finset.mem_filter.mp hz_all
    let z' : ℤ × ℤ := (z.1 / (ℓ_z : ℤ), z.2 / (ℓ_z : ℤ))
    have hz_eq : z = ((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2) := by
      ext <;> dsimp [z']
      · exact (Int.mul_ediv_cancel' hdv1).symm
      · exact (Int.mul_ediv_cancel' hdv2).symm
    have hcast_eq : intCast2 z = (ℓ_z : ℝ) • intCast2 z' := by
      conv_lhs => rw [hz_eq]
      unfold intCast2; ext <;> dsimp <;> push_cast <;> ring
    have hnorm_z : MaxNorm2 z = ℓ_z * MaxNorm2 z' := by
      conv_lhs => rw [hz_eq]
      unfold MaxNorm2; dsimp
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
    have hz'_box : z' ∈ intBox2 Z_hi := by
      rw [mem_intBox2_iff]
      calc MaxNorm2 z' ≤ ℓ_z * MaxNorm2 z' := Nat.le_mul_of_pos_left _ hℓ1
        _ = MaxNorm2 z := hnorm_z.symm
        _ ≤ Z_hi := hz_hi
    refine Finset.mem_filter.mpr ⟨hz'_box, ?_, ?_⟩
    · rw [← hcast_eq]
      refine ⟨by unfold intCast2; dsimp; exact_mod_cast hz2_pos, ?_, ?_, hs_cut⟩
      · rw [realNorm2_intCast2]; exact_mod_cast hz_lo
      · rw [realNorm2_intCast2]; exact_mod_cast hz_hi
    · rw [← dvd_mul_sQuad_iff_quot_dvd_F1Int hm hℓ1, ← hz_eq]
      exact hm_dvd
  · intro z₁ hz₁ z₂ hz₂ heq
    obtain ⟨hz1_f, _⟩ := Finset.mem_filter.mp hz₁
    obtain ⟨_, h11, h12⟩ := Finset.mem_filter.mp hz1_f
    obtain ⟨hz2_f, _⟩ := Finset.mem_filter.mp hz₂
    obtain ⟨_, h21, h22⟩ := Finset.mem_filter.mp hz2_f
    have he1 : z₁.1 / (ℓ_z : ℤ) = z₂.1 / (ℓ_z : ℤ) := congrArg Prod.fst heq
    have he2 : z₁.2 / (ℓ_z : ℤ) = z₂.2 / (ℓ_z : ℤ) := congrArg Prod.snd heq
    ext
    · calc z₁.1 = (ℓ_z : ℤ) * (z₁.1 / (ℓ_z : ℤ)) := (Int.mul_ediv_cancel' h11).symm
        _ = (ℓ_z : ℤ) * (z₂.1 / (ℓ_z : ℤ)) := by rw [he1]
        _ = z₂.1 := Int.mul_ediv_cancel' h21
    · calc z₁.2 = (ℓ_z : ℤ) * (z₁.2 / (ℓ_z : ℤ)) := (Int.mul_ediv_cancel' h12).symm
        _ = (ℓ_z : ℤ) * (z₂.2 / (ℓ_z : ℤ)) := by rw [he2]
        _ = z₂.2 := Int.mul_ediv_cancel' h22
  · intro z' hz'
    obtain ⟨_, hslice, hquot_dvd⟩ := Finset.mem_filter.mp hz'
    obtain ⟨h2_pos, hlo_r, hhi_r, hs_cut⟩ := hslice
    let z : ℤ × ℤ := ((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)
    have hcast_eq : intCast2 z = (ℓ_z : ℝ) • intCast2 z' := by
      unfold intCast2; ext <;> dsimp [z] <;> push_cast <;> ring
    have hz_lo : Z_lo < MaxNorm2 z := by
      rw [← hcast_eq, realNorm2_intCast2] at hlo_r
      exact_mod_cast hlo_r
    have hz_hi : MaxNorm2 z ≤ Z_hi := by
      rw [← hcast_eq, realNorm2_intCast2] at hhi_r
      exact_mod_cast hhi_r
    have hz2_pos : 0 < z.2 := by
      rw [← hcast_eq] at h2_pos
      unfold intCast2 at h2_pos; dsimp at h2_pos
      exact_mod_cast h2_pos
    refine ⟨z, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hz_hi, hz2_pos, hz_lo, hz_hi⟩,
        ⟨z'.1, rfl⟩, ⟨z'.2, rfl⟩⟩,
       (dvd_mul_sQuad_iff_quot_dvd_F1Int hm hℓ1 x z').mpr hquot_dvd,
       by rwa [hcast_eq]⟩, ?_⟩
    ext <;> dsimp [z] <;> exact Int.mul_ediv_cancel_left _ hℓ_z_pos.ne'
  · intro z hz
    obtain ⟨hz_f1, _⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, hdv1, hdv2⟩ := Finset.mem_filter.mp hz_f1
    have hcast_eq : intCast2 z =
        (ℓ_z : ℝ) • intCast2 (z.1 / (ℓ_z : ℤ), z.2 / (ℓ_z : ℤ)) := by
      have hz1 : z.1 = (ℓ_z : ℤ) * (z.1 / (ℓ_z : ℤ)) := (Int.mul_ediv_cancel' hdv1).symm
      have hz2 : z.2 = (ℓ_z : ℤ) * (z.2 / (ℓ_z : ℤ)) := (Int.mul_ediv_cancel' hdv2).symm
      unfold intCast2; ext <;> dsimp
      · conv_lhs => rw [hz1]
        push_cast; ring
      · conv_lhs => rw [hz2]
        push_cast; ring
    rw [← hcast_eq]

/-- **Step R1-2**: Truncating the `z`-Möbius expansion at `ℓ_z > L_sub B = ⌊(log B)⁸⁰⌋₊`
contributes `O(B / (log B)⁶)` summed over all `1 ≤ n ≤ N_max`. -/
lemma abs_regime1_z_moebius_tail_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo) (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₀ : 1 ≤ M₀)
    {E₀ c_inv S_cut : ℕ → ℝ} (hS_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ S_cut n) :
    |(∑ n ∈ Finset.Icc 1 N_max,
        ∑ ℓ_z ∈ Finset.Ioc (L_sub B) Z_hi,
          (ArithmeticFunction.moebius ℓ_z : ℝ) *
            zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n))| ≤
      ((10 : ℝ) ^ 48 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 6) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  by_cases hbox_ne : X_lo < X_hi ∧ Z_lo < Z_hi
  · obtain ⟨hX_lt, hZ_lt⟩ := hbox_ne
    have hX_ge1 : 1 ≤ X_lo := by
      refine le_trans ?_ hX_cut; unfold X_cut
      exact Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith); linarith)
    have hZ_ge2 : 2 ≤ Z_lo := by
      refine le_trans ?_ hZ_cut; unfold Z_cut
      exact Nat.le_floor (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); push_cast; linarith)
    have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_ge1
    have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
    have hH_pos : 0 < (Nat.floor B : ℝ) := by
      have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
      exact_mod_cast Nat.floor_pos.mpr this
    have hH_hi : (Nat.floor B : ℝ) ≤ 2 * B := (Nat.floor_le hB_pos.le).trans (by linarith)
    let M_sup : ℝ := (64 * B * Real.log B) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
    have hMsup_nn : 0 ≤ M_sup := by dsimp [M_sup]; positivity
    let X₀ := X_lo + 1
    have hX₀_ge2 : 2 ≤ X₀ := by omega
    have hX₀_B : X₀ ≤ Nat.floor B := (by omega : X₀ ≤ X_hi).trans hX_B
    have hX₀_r : (X₀ : ℝ) ≤ 2 * (X_lo : ℝ) := by
      dsimp [X₀]; exact_mod_cast (show X_lo + 1 ≤ 2 * X_lo by omega)
    let X_shell := (intBox2 (2 * X₀)).filter fun x =>
      IsCanon2 x ∧ X₀ ≤ MaxNorm2 x ∧ MaxNorm2 x < 2 * X₀
    have hX_sub : canonAnnulusFinset X_lo X_hi ⊆ X_shell := by
      intro x hx
      obtain ⟨_, hcan, hlo, hhi⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr (by omega), hcan, by omega, by omega⟩
    let Active (n ℓ_z : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
      (canonAnnulusFinset X_lo X_hi ×ˢ intBox2 Z_hi).filter fun xz' =>
        ((ℓ_z : ℝ) • intCast2 xz'.2) ∈ contZSliceSet Z_lo Z_hi (S_cut n) (intCast2 xz'.1) ∧
          ((((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z : ℕ) : ℤ) ∣ F1Int (xz'.1.1 ^ 2, xz'.1.2 ^ 2) xz'.2)
    have hterm_le : ∀ n ∈ Finset.Icc 1 N_max, ∀ ℓ_z ∈ Finset.Ioc (L_sub B) Z_hi,
        |(ArithmeticFunction.moebius ℓ_z : ℝ) *
            zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n)| ≤
          ((Active n ℓ_z).card : ℝ) * M_sup := by
      intro n _ ℓ_z _
      rw [abs_mul]
      have hmoeb1 : |(ArithmeticFunction.moebius ℓ_z : ℝ)| ≤ 1 := abs_moebius_cast_le_one ℓ_z
      have hz_nn : 0 ≤ zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normShavedYArea_nonneg _ _ _ _ _
      rw [abs_of_nonneg hz_nn]
      calc |(ArithmeticFunction.moebius ℓ_z : ℝ)| *
              zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n)
          ≤ 1 * zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n) :=
            mul_le_mul_of_nonneg_right hmoeb1 hz_nn
        _ = ∑ xz' ∈ Active n ℓ_z,
              normShavedYArea B (Nat.floor B : ℝ)
                (hypScaleE (E₀ n) (c_inv n) (intCast2 xz'.1) ((ℓ_z : ℝ) • intCast2 xz'.2))
                (intCast2 xz'.1) ((ℓ_z : ℝ) • intCast2 xz'.2) := by
            rw [one_mul]; unfold zSublatHypTerm Active
            rw [Finset.sum_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
        _ ≤ ∑ _xz' ∈ Active n ℓ_z, M_sup := by
            refine Finset.sum_le_sum fun ⟨x, z'⟩ hxz' => ?_
            obtain ⟨hprod, hslice, _⟩ := Finset.mem_filter.mp hxz'
            obtain ⟨hx, _⟩ := Finset.mem_product.mp hprod
            obtain ⟨_, _, hx_lo, _⟩ := Finset.mem_filter.mp hx
            have hξ_ge : (X_lo : ℝ) ≤ realNorm2 (intCast2 x) := by
              rw [realNorm2_intCast2]; exact_mod_cast hx_lo.le
            have hζ_ge : (Z_lo : ℝ) ≤ realNorm2 ((ℓ_z : ℝ) • intCast2 z') := hslice.2.1.le
            have hξ1 : 1 ≤ realNorm2 (intCast2 x) :=
              (by exact_mod_cast hX_ge1 : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ_ge
            have hζ2 : 2 ≤ realNorm2 ((ℓ_z : ℝ) • intCast2 z') :=
              (by exact_mod_cast hZ_ge2 : (2 : ℝ) ≤ (Z_lo : ℝ)).trans hζ_ge
            calc normShavedYArea B (Nat.floor B : ℝ) _ (intCast2 x) ((ℓ_z : ℝ) • intCast2 z')
                ≤ (64 * (Nat.floor B : ℝ) * Real.log B) /
                    ((realNorm2 (intCast2 x)) ^ 2 * (realNorm2 ((ℓ_z : ℝ) • intCast2 z')) ^ 2) :=
                  normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ2
              _ ≤ M_sup :=
                  div_le_div₀ (by positivity)
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (Nat.floor_le hB_pos.le) (by norm_num)) hL_pos.le)
                    (by positivity)
                    (mul_le_mul (pow_le_pow_left₀ (by positivity) hξ_ge 2)
                      (pow_le_pow_left₀ (by positivity) hζ_ge 2) (by positivity) (by positivity))
        _ = ((Active n ℓ_z).card : ℝ) * M_sup := by
            rw [Finset.sum_const, nsmul_eq_mul]
    let U_shell (r : ℕ) := (intBox2 (2 * (Z_lo / r + 1))).filter fun u =>
      Z_lo / r + 1 ≤ MaxNorm2 u ∧ MaxNorm2 u < 2 * (Z_lo / r + 1)
    let Pairs_r (r : ℕ) := (X_shell ×ˢ U_shell r).filter fun xu => sQuad xu.2 xu.1 ≠ 0
    let NLGrid : Finset (ℕ × ℕ) := Finset.Icc 1 N_max ×ˢ Finset.Ioc (L_sub B) Z_hi
    let TotalActive : Finset ((ℕ × ℕ) × ((ℤ × ℤ) × (ℤ × ℤ))) :=
      NLGrid.biUnion fun nl => (Active nl.1 nl.2).image (fun xz' => (nl, xz'))
    have hcard_tot :
        (∑ n ∈ Finset.Icc 1 N_max, ∑ ℓ_z ∈ Finset.Ioc (L_sub B) Z_hi,
          ((Active n ℓ_z).card : ℝ)) = (TotalActive.card : ℝ) := by
      have hdisj : Set.PairwiseDisjoint (NLGrid : Set (ℕ × ℕ))
          (fun nl => (Active nl.1 nl.2).image (fun xz' => (nl, xz'))) := by
        intro nl₁ _ nl₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
        exact hne (congrArg Prod.fst heq).symm
      dsimp [TotalActive]
      rw [Finset.card_biUnion hdisj]
      dsimp [NLGrid]
      rw [Finset.sum_product]
      push_cast
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun ℓ_z _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    let Target : Finset (ℕ × ((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × ℕ)) :=
      (Finset.Ioc (L_sub B) Z_hi).biUnion fun r =>
        (Pairs_r r).biUnion fun xu =>
          (r.divisors ×ˢ (r * (sQuad xu.2 xu.1).natAbs).divisors).image fun lm =>
            (r, xu, lm)
    let Φ (p : (ℕ × ℕ) × ((ℤ × ℤ) × (ℤ × ℤ))) :
        ℕ × ((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × ℕ) :=
      let n := p.1.1
      let ℓ_z := p.1.2
      let x := p.2.1
      let z' := p.2.2
      let r := ℓ_z * Int.gcd z'.1 z'.2
      (r, (x, posPrimVec2 z'), (ℓ_z, M₀ * n))
    have hΦ_maps : TotalActive.image Φ ⊆ Target := by
      intro q hq
      obtain ⟨⟨⟨n, ℓ_z⟩, ⟨x, z'⟩⟩, hp_mem, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨nl', hnl', hp_img⟩ := Finset.mem_biUnion.mp hp_mem
      obtain ⟨xz'', hxz'', hpair_eq⟩ := Finset.mem_image.mp hp_img
      have hnl_eq : nl' = (n, ℓ_z) := congrArg Prod.fst hpair_eq
      have hxz_eq : xz'' = (x, z') := congrArg Prod.snd hpair_eq
      subst hnl_eq; subst hxz_eq
      obtain ⟨hn_icc, hℓ_ioc⟩ := Finset.mem_product.mp hnl'
      obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn_icc
      obtain ⟨hℓ_gt, _⟩ := Finset.mem_Ioc.mp hℓ_ioc
      have hℓ_pos : 1 ≤ ℓ_z := by omega
      obtain ⟨hprod, hslice, hquot_dvd⟩ := Finset.mem_filter.mp hxz''
      obtain ⟨hx_ann, _⟩ := Finset.mem_product.mp hprod
      obtain ⟨hz'2_r, hlo_r, hhi_r, hs_cut⟩ := hslice
      have hz'2_pos : 0 < z'.2 := by
        unfold intCast2 at hz'2_r; dsimp at hz'2_r
        have hℓ_r : (0 : ℝ) < (ℓ_z : ℝ) := by exact_mod_cast hℓ_pos
        exact_mod_cast (pos_of_mul_pos_right hz'2_r hℓ_r.le)
      obtain ⟨hd_pos, hz'_rep, _, _, _, _⟩ := posPrimVec2_spec hz'2_pos
      set d' := Int.gcd z'.1 z'.2
      set u := posPrimVec2 z'
      set r := ℓ_z * d'
      have hr_gt : L_sub B < r := lt_of_lt_of_le hℓ_gt (Nat.le_mul_of_pos_right _ hd_pos)
      have hcast_ru : (ℓ_z : ℝ) • intCast2 z' = intCast2 (((r : ℤ) * u.1, (r : ℤ) * u.2)) := by
        conv_lhs => rw [hz'_rep]
        unfold intCast2; dsimp [r]; ext <;> dsimp <;> push_cast <;> ring
      have hnorm_ru : MaxNorm2 (((r : ℤ) * u.1, (r : ℤ) * u.2)) = r * MaxNorm2 u := by
        unfold MaxNorm2; dsimp
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
      have hru_lo : Z_lo < r * MaxNorm2 u := by
        rw [hcast_ru, realNorm2_intCast2, hnorm_ru] at hlo_r
        exact_mod_cast hlo_r
      have hru_hi : r * MaxNorm2 u ≤ Z_hi := by
        rw [hcast_ru, realNorm2_intCast2, hnorm_ru] at hhi_r
        exact_mod_cast hhi_r
      have hr_pos : 1 ≤ r := Nat.mul_pos hℓ_pos hd_pos
      have hu_pos : 1 ≤ MaxNorm2 u := by
        by_contra h0; have hu0 : MaxNorm2 u = 0 := by omega
        rw [hu0, mul_zero] at hru_lo; omega
      have hr_hi : r ≤ Z_hi :=
        (Nat.le_mul_of_pos_right r hu_pos).trans hru_hi
      obtain ⟨hu_lo, hu_hi, _⟩ := dyadic_quot_shell_bounds hr_pos hZ_hi hru_lo hru_hi
      have hs_ru : sQuad (((r : ℤ) * u.1, (r : ℤ) * u.2)) x = (r : ℤ) * sQuad u x := by
        unfold sQuad; dsimp; ring
      have hs_ne0 : sQuad u x ≠ 0 := by
        intro h0
        have hS1 : 1 ≤ S_cut n := hS_ge1 n hn_icc
        rw [hcast_ru, sQuadReal_intCast2, hs_ru, h0, mul_zero, Int.cast_zero, abs_zero] at hs_cut
        linarith
      have hm_dvd_ru : ((M₀ * n : ℕ) : ℤ) ∣ (r : ℤ) * sQuad u x := by
        have hm1 : ((M₀ * n : ℕ) : ℤ) ∣ sQuad (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) x :=
          (dvd_mul_sQuad_iff_quot_dvd_F1Int (Nat.mul_pos hM₀ hn1) hℓ_pos x z').mpr hquot_dvd
        have heq_z : (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) = (((r : ℤ) * u.1, (r : ℤ) * u.2)) := by
          have hr_z : (r : ℤ) = (ℓ_z : ℤ) * (d' : ℤ) := Nat.cast_mul ℓ_z d'
          conv_lhs => rw [hz'_rep]
          rw [hr_z]; ext <;> dsimp <;> ring
        rw [heq_z, hs_ru] at hm1
        exact hm1
      have hm_nat_dvd : M₀ * n ∣ r * (sQuad u x).natAbs := by
        have h1 : (M₀ * n) ∣ ((r : ℤ) * sQuad u x).natAbs :=
          Int.ofNat_dvd_left.mp hm_dvd_ru
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Ioc.mpr ⟨hr_gt, hr_hi⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨(x, u),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hX_sub hx_ann,
          Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr (le_of_lt hu_hi), hu_lo, hu_hi⟩⟩, hs_ne0⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨(ℓ_z, M₀ * n), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨⟨d', rfl⟩, by omega⟩,
         Nat.mem_divisors.mpr ⟨hm_nat_dvd, by
           have : 1 ≤ (sQuad u x).natAbs := Int.natAbs_pos.mpr hs_ne0
           exact (Nat.mul_pos hr_pos this).ne'⟩⟩, rfl⟩
    have hΦ_inj : Set.InjOn Φ (TotalActive : Set ((ℕ × ℕ) × ((ℤ × ℤ) × (ℤ × ℤ)))) := by
      intro ⟨⟨n₁, ℓ₁⟩, ⟨x₁, z₁'⟩⟩ h1 ⟨⟨n₂, ℓ₂⟩, ⟨x₂, z₂'⟩⟩ h2 heq
      dsimp [Φ] at heq
      have hr_eq : ℓ₁ * Int.gcd z₁'.1 z₁'.2 = ℓ₂ * Int.gcd z₂'.1 z₂'.2 :=
        congrArg Prod.fst heq
      have hxu_eq := congrArg (fun t => t.2.1) heq
      have hlm_eq := congrArg (fun t => t.2.2) heq
      have hx_eq : x₁ = x₂ := congrArg Prod.fst hxu_eq
      have hu_eq : posPrimVec2 z₁' = posPrimVec2 z₂' := congrArg Prod.snd hxu_eq
      have hℓ_eq : ℓ₁ = ℓ₂ := congrArg Prod.fst hlm_eq
      have hm_eq : M₀ * n₁ = M₀ * n₂ := congrArg Prod.snd hlm_eq
      have hn_eq : n₁ = n₂ := Nat.eq_of_mul_eq_mul_left hM₀ hm_eq
      subst hℓ_eq; subst hn_eq; subst hx_eq
      obtain ⟨nl₁, hnl₁, hp1⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨xz₁, hxz₁, hpe1⟩ := Finset.mem_image.mp hp1
      have hnl1_eq : nl₁ = (n₁, ℓ₁) := congrArg Prod.fst hpe1
      have hxz1_eq : xz₁ = (x₁, z₁') := congrArg Prod.snd hpe1
      subst hnl1_eq; subst hxz1_eq
      obtain ⟨nl₂, _, hp2⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨xz₂, hxz₂, hpe2⟩ := Finset.mem_image.mp hp2
      have hnl2_eq : nl₂ = (n₁, ℓ₁) := congrArg Prod.fst hpe2
      have hxz2_eq : xz₂ = (x₁, z₂') := congrArg Prod.snd hpe2
      subst hnl2_eq; subst hxz2_eq
      have hℓ_pos : 1 ≤ ℓ₁ := by
        have := (Finset.mem_Ioc.mp (Finset.mem_product.mp hnl₁).2).1; omega
      have hd_eq : Int.gcd z₁'.1 z₁'.2 = Int.gcd z₂'.1 z₂'.2 :=
        Nat.eq_of_mul_eq_mul_left hℓ_pos hr_eq
      have hℓ_r : (0 : ℝ) < (ℓ₁ : ℝ) := by exact_mod_cast hℓ_pos
      have hz1_pos : 0 < z₁'.2 := by
        have h2p := (Finset.mem_filter.mp hxz₁).2.1.1
        unfold intCast2 at h2p; dsimp at h2p
        exact_mod_cast (pos_of_mul_pos_right h2p hℓ_r.le)
      have hz2_pos : 0 < z₂'.2 := by
        have h2p := (Finset.mem_filter.mp hxz₂).2.1.1
        unfold intCast2 at h2p; dsimp at h2p
        exact_mod_cast (pos_of_mul_pos_right h2p hℓ_r.le)
      have hrep1 := (posPrimVec2_spec hz1_pos).2.1
      have hrep2 := (posPrimVec2_spec hz2_pos).2.1
      have hz'_eq : z₁' = z₂' := by
        rw [hrep1, hrep2, hd_eq, hu_eq]
      rw [hz'_eq]
    have hcard_le_target : (TotalActive.card : ℝ) ≤
        ∑ r ∈ Finset.Ioc (L_sub B) Z_hi,
          ((r.divisors.card : ℝ) ^ 2) *
            ∑ xu ∈ Pairs_r r, ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ) := by
      have h1 : TotalActive.card ≤ Target.card := by
        rw [← Finset.card_image_of_injOn hΦ_inj]
        exact Finset.card_le_card hΦ_maps
      have h2 : Target.card ≤
          ∑ r ∈ Finset.Ioc (L_sub B) Z_hi,
            ∑ xu ∈ Pairs_r r,
              (r.divisors.card ^ 2) * (sQuad xu.2 xu.1).natAbs.divisors.card := by
        dsimp [Target]
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun xu _ => ?_)
        calc ((r.divisors ×ˢ (r * (sQuad xu.2 xu.1).natAbs).divisors).image _).card
            ≤ (r.divisors ×ˢ (r * (sQuad xu.2 xu.1).natAbs).divisors).card :=
              Finset.card_image_le
          _ = r.divisors.card * (r * (sQuad xu.2 xu.1).natAbs).divisors.card :=
              Finset.card_product _ _
          _ ≤ r.divisors.card * (r.divisors.card * (sQuad xu.2 xu.1).natAbs.divisors.card) :=
              Nat.mul_le_mul_left _ (divisors_card_mul_le r _)
          _ = (r.divisors.card ^ 2) * (sQuad xu.2 xu.1).natAbs.divisors.card := by ring
      calc (TotalActive.card : ℝ)
          ≤ ((∑ r ∈ Finset.Ioc (L_sub B) Z_hi,
                ∑ xu ∈ Pairs_r r,
                  (r.divisors.card ^ 2) * (sQuad xu.2 xu.1).natAbs.divisors.card : ℕ) : ℝ) := by
            exact_mod_cast (h1.trans h2)
        _ = ∑ r ∈ Finset.Ioc (L_sub B) Z_hi,
              ((r.divisors.card : ℝ) ^ 2) *
                ∑ xu ∈ Pairs_r r, ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ) := by
            push_cast
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
    have h10_nn : ∀ m : ℕ, 0 ≤ (10 : ℝ) ^ m := fun m =>
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 10) m
    have hc_add_const :
        (36 * 64 * (10 : ℝ) ^ 38 + 24 * 64 * (10 : ℝ) ^ 42) ≤ (10 : ℝ) ^ 46 := by
      have hp : (10 : ℝ) ^ 38 ≤ (10 : ℝ) ^ 42 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hsmall : (36 * 64 + 24 * 64 : ℝ) ≤ (10 : ℝ) ^ 4 := by norm_num
      calc 36 * 64 * (10 : ℝ) ^ 38 + 24 * 64 * (10 : ℝ) ^ 42
          ≤ 36 * 64 * (10 : ℝ) ^ 42 + 24 * 64 * (10 : ℝ) ^ 42 :=
            add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num)) le_rfl
        _ = (36 * 64 + 24 * 64 : ℝ) * (10 : ℝ) ^ 42 := by ring
        _ ≤ (10 : ℝ) ^ 4 * (10 : ℝ) ^ 42 :=
            mul_le_mul_of_nonneg_right hsmall (h10_nn 42)
        _ = (10 : ℝ) ^ (4 + 42) := (pow_add (10 : ℝ) 4 42).symm
    have hc_4_46 : 4 * (10 : ℝ) ^ 46 ≤ (10 : ℝ) ^ 48 := by
      have hsmall : (4 : ℝ) ≤ (10 : ℝ) ^ 2 := by norm_num
      calc 4 * (10 : ℝ) ^ 46 ≤ (10 : ℝ) ^ 2 * (10 : ℝ) ^ 46 :=
            mul_le_mul_of_nonneg_right hsmall (h10_nn 46)
        _ = (10 : ℝ) ^ (2 + 46) := (pow_add (10 : ℝ) 2 46).symm
    have hr_fiber_le : ∀ r ∈ Finset.Ioc (L_sub B) Z_hi,
        ((r.divisors.card : ℝ) ^ 2) *
          (∑ xu ∈ Pairs_r r, ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ)) * M_sup ≤
          ((10 : ℝ) ^ 46 * (divisorsPow16Const ^ 2) * B * ((Real.log B) ^ 31)) *
            ((1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) := by
      intro r hr_mem
      obtain ⟨_, hr_hi⟩ := Finset.mem_Ioc.mp hr_mem
      have hr1 : 1 ≤ r := by have := (L_sub_bounds hB).1; omega
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      let U₀ := Z_lo / r + 1
      have hU₀_ge1 : 1 ≤ U₀ := Nat.succ_pos (Z_lo / r)
      have hU₀_B : U₀ ≤ Nat.floor B := by
        have h1 : Z_lo / r ≤ Z_lo := Nat.div_le_self Z_lo r
        have h2 : Z_lo + 1 ≤ Z_hi := hZ_lt
        exact (Nat.add_le_add_right h1 1).trans (h2.trans hZ_B)
      have hU₀_r : (U₀ : ℝ) ≤ (3 * (Z_lo : ℝ)) / (r : ℝ) := by
        have hq_le : (Z_lo / r) * r ≤ Z_lo := Nat.div_mul_le_self Z_lo r
        have hr_le : r ≤ 2 * Z_lo := hr_hi.trans hZ_hi
        rw [le_div_iff₀ hr_pos]
        dsimp [U₀]
        exact_mod_cast (show (Z_lo / r + 1) * r ≤ 3 * Z_lo by nlinarith)
      let U_nsq := (intBox2 (2 * U₀)).filter fun u =>
        U₀ ≤ MaxNorm2 u ∧ MaxNorm2 u < 2 * U₀ ∧ ¬ IsSquare (u.1 * u.2)
      let U_sq := (intBox2 (2 * U₀)).filter fun u =>
        U₀ ≤ MaxNorm2 u ∧ MaxNorm2 u < 2 * U₀ ∧ IsSquare (u.1 * u.2)
      have hsplit_u :
          (∑ xu ∈ Pairs_r r, ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ)) ≤
            (∑ xu ∈ X_shell ×ˢ U_nsq,
              ((∑ m ∈ (sQuad xu.2 xu.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) +
            (∑ xu ∈ (X_shell ×ˢ U_sq).filter (fun xu => sQuad xu.2 xu.1 ≠ 0),
              ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Pairs_r r)
          (fun xu => IsSquare (xu.2.1 * xu.2.2)), add_comm]
        refine add_le_add ?_ ?_
        · have hsub1 : (Pairs_r r).filter (fun xu => ¬ IsSquare (xu.2.1 * xu.2.2)) ⊆
              X_shell ×ˢ U_nsq := by
            intro ⟨x, u⟩ hxu
            obtain ⟨hp, hnsq⟩ := Finset.mem_filter.mp hxu
            obtain ⟨hx, hu⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            obtain ⟨hub, hu1, hu2⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_product.mpr ⟨hx, Finset.mem_filter.mpr ⟨hub, hu1, hu2, hnsq⟩⟩
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity)).trans ?_
          refine Finset.sum_le_sum fun xu _ => ?_
          exact_mod_cast divisors_card_le_sum_divisors_card (sQuad xu.2 xu.1).natAbs
        · have hsub2 : (Pairs_r r).filter (fun xu => IsSquare (xu.2.1 * xu.2.2)) ⊆
              (X_shell ×ˢ U_sq).filter (fun xu => sQuad xu.2 xu.1 ≠ 0) := by
            intro ⟨x, u⟩ hxu
            obtain ⟨hp, hsq⟩ := Finset.mem_filter.mp hxu
            obtain ⟨hprod, hs_ne⟩ := Finset.mem_filter.mp hp
            obtain ⟨hx, hu⟩ := Finset.mem_product.mp hprod
            obtain ⟨hub, hu1, hu2⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_filter.mpr ⟨hub, hu1, hu2, hsq⟩⟩, hs_ne⟩
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
      have hnsq_le := sum_tau2_sQuad_any_nonSquare_u_le hB (le_trans (by omega) hX₀_ge2)
        hU₀_ge1 hX₀_B hU₀_B
      have hsq_le := sum_tau_sQuad_isSquare_ne_zero_le hB hX₀_ge2 hU₀_ge1 hX₀_B hU₀_B
      have hC16_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one hC16
      have hL24_nn : 0 ≤ (Real.log B) ^ 24 := pow_nonneg hL_pos.le 24
      have hL30_nn : 0 ≤ (Real.log B) ^ 30 := pow_nonneg hL_pos.le 30
      have hL31_nn : 0 ≤ (Real.log B) ^ 31 := pow_nonneg hL_pos.le 31
      have hnsq_prod :
          (∑ xu ∈ X_shell ×ˢ U_nsq,
              ((∑ m ∈ (sQuad xu.2 xu.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) * M_sup ≤
            (36 * 64 * (10 : ℝ) ^ 38 * divisorsPow16Const * B * ((Real.log B) ^ 25)) /
              ((r : ℝ) ^ 2) := by
        have hcoeff_nn : 0 ≤ (10 : ℝ) ^ 38 * divisorsPow16Const * ((Real.log B) ^ 24) :=
          mul_nonneg (mul_nonneg (h10_nn 38) hC16_nn) hL24_nn
        have hgeom :
            (((2 * (X_lo : ℝ)) ^ 2) * (((3 * (Z_lo : ℝ)) / (r : ℝ)) ^ 2)) * M_sup =
              (36 * 64 * B * Real.log B) / ((r : ℝ) ^ 2) := by
          dsimp [M_sup]
          field_simp [hX_pos.ne', hZ_pos.ne', hr_pos.ne']; ring
        have hp25 : ((Real.log B) ^ 24) * Real.log B = (Real.log B) ^ 25 := by
          rw [← pow_succ]
        calc (∑ xu ∈ X_shell ×ˢ U_nsq,
                ((∑ m ∈ (sQuad xu.2 xu.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) * M_sup
            ≤ ((10 : ℝ) ^ 38 * divisorsPow16Const * ((Real.log B) ^ 24) *
                (((X₀ : ℝ) ^ 2) * ((U₀ : ℝ) ^ 2))) * M_sup :=
              mul_le_mul_of_nonneg_right hnsq_le hMsup_nn
          _ ≤ ((10 : ℝ) ^ 38 * divisorsPow16Const * ((Real.log B) ^ 24) *
                (((2 * (X_lo : ℝ)) ^ 2) * (((3 * (Z_lo : ℝ)) / (r : ℝ)) ^ 2))) * M_sup :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hX₀_r 2)
                    (pow_le_pow_left₀ (Nat.cast_nonneg _) hU₀_r 2) (by positivity) (by positivity))
                  hcoeff_nn)
                hMsup_nn
          _ = ((10 : ℝ) ^ 38 * divisorsPow16Const * ((Real.log B) ^ 24)) *
                ((((2 * (X_lo : ℝ)) ^ 2) * (((3 * (Z_lo : ℝ)) / (r : ℝ)) ^ 2)) * M_sup) :=
              mul_assoc _ _ _
          _ = ((10 : ℝ) ^ 38 * divisorsPow16Const * ((Real.log B) ^ 24)) *
                ((36 * 64 * B * Real.log B) / ((r : ℝ) ^ 2)) := by rw [hgeom]
          _ = (36 * 64 * (10 : ℝ) ^ 38 * divisorsPow16Const * B *
                (((Real.log B) ^ 24) * Real.log B)) / ((r : ℝ) ^ 2) := by
              rw [mul_div_assoc']; congr 1
              generalize (10 : ℝ) ^ 38 = c10; generalize (Real.log B) ^ 24 = l24; ring
          _ = (36 * 64 * (10 : ℝ) ^ 38 * divisorsPow16Const * B * ((Real.log B) ^ 25)) /
                ((r : ℝ) ^ 2) := by rw [hp25]
      have hsq_prod :
          (∑ xu ∈ (X_shell ×ˢ U_sq).filter (fun xu => sQuad xu.2 xu.1 ≠ 0),
              ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ)) * M_sup ≤
            (24 * 64 * (10 : ℝ) ^ 42 * divisorsPow16Const * B * ((Real.log B) ^ 31)) /
              ((r : ℝ) ^ 2) := by
        have hr_le_2Z : (r : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast (hr_hi.trans hZ_hi)
        have hZr_inv : 1 / ((Z_lo : ℝ) * (r : ℝ)) ≤ 2 / ((r : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (mul_pos hZ_pos hr_pos) (sq_pos_of_pos hr_pos)]
          nlinarith
        have hgeom :
            (((2 * (X_lo : ℝ)) ^ 2) * ((3 * (Z_lo : ℝ)) / (r : ℝ))) * M_sup =
              (12 * 64 * B * Real.log B) * (1 / ((Z_lo : ℝ) * (r : ℝ))) := by
          dsimp [M_sup]
          field_simp [hX_pos.ne', hZ_pos.ne', hr_pos.ne']; ring
        have hp31 : ((Real.log B) ^ 30) * Real.log B = (Real.log B) ^ 31 := by
          rw [← pow_succ]
        have hcoeff_nn : 0 ≤ (10 : ℝ) ^ 42 * divisorsPow16Const * ((Real.log B) ^ 30) :=
          mul_nonneg (mul_nonneg (h10_nn 42) hC16_nn) hL30_nn
        calc (∑ xu ∈ (X_shell ×ˢ U_sq).filter (fun xu => sQuad xu.2 xu.1 ≠ 0),
                ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ)) * M_sup
            ≤ ((10 : ℝ) ^ 42 * ((Real.log B) ^ 30) * (((X₀ : ℝ) ^ 2) * (U₀ : ℝ))) * M_sup :=
              mul_le_mul_of_nonneg_right hsq_le hMsup_nn
          _ ≤ ((10 : ℝ) ^ 42 * divisorsPow16Const * ((Real.log B) ^ 30) *
                (((2 * (X_lo : ℝ)) ^ 2) * ((3 * (Z_lo : ℝ)) / (r : ℝ)))) * M_sup := by
              refine mul_le_mul_of_nonneg_right ?_ hMsup_nn
              have h1 : (10 : ℝ) ^ 42 * ((Real.log B) ^ 30) ≤
                  (10 : ℝ) ^ 42 * divisorsPow16Const * ((Real.log B) ^ 30) := by
                calc (10 : ℝ) ^ 42 * ((Real.log B) ^ 30)
                    = (10 : ℝ) ^ 42 * 1 * ((Real.log B) ^ 30) := by
                      generalize (10 : ℝ) ^ 42 = c; generalize (Real.log B) ^ 30 = l; ring
                  _ ≤ (10 : ℝ) ^ 42 * divisorsPow16Const * ((Real.log B) ^ 30) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hC16 (h10_nn 42)) hL30_nn
              exact mul_le_mul h1
                (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hX₀_r 2) hU₀_r
                  (Nat.cast_nonneg _) (by positivity))
                (by positivity) hcoeff_nn
          _ = ((10 : ℝ) ^ 42 * divisorsPow16Const * ((Real.log B) ^ 30)) *
                ((((2 * (X_lo : ℝ)) ^ 2) * ((3 * (Z_lo : ℝ)) / (r : ℝ))) * M_sup) :=
              mul_assoc _ _ _
          _ = ((10 : ℝ) ^ 42 * divisorsPow16Const * ((Real.log B) ^ 30)) *
                ((12 * 64 * B * Real.log B) * (1 / ((Z_lo : ℝ) * (r : ℝ)))) := by rw [hgeom]
          _ ≤ ((10 : ℝ) ^ 42 * divisorsPow16Const * ((Real.log B) ^ 30)) *
                ((12 * 64 * B * Real.log B) * (2 / ((r : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hZr_inv (by positivity)) hcoeff_nn
          _ = (24 * 64 * (10 : ℝ) ^ 42 * divisorsPow16Const * B *
                (((Real.log B) ^ 30) * Real.log B)) / ((r : ℝ) ^ 2) := by
              generalize (10 : ℝ) ^ 42 = c; generalize (Real.log B) ^ 30 = l; ring
          _ = (24 * 64 * (10 : ℝ) ^ 42 * divisorsPow16Const * B * ((Real.log B) ^ 31)) /
                ((r : ℝ) ^ 2) := by rw [hp31]
      have htau_r2 : ((r.divisors.card : ℝ) ^ 2) ≤ divisorsPow16Const * Real.sqrt (r : ℝ) := by
        have h1 : (1 : ℝ) ≤ (r.divisors.card : ℝ) := by
          have : 1 ≤ r.divisors.card :=
            Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd r, by omega⟩⟩
          exact_mod_cast this
        calc ((r.divisors.card : ℝ) ^ 2) ≤ ((r.divisors.card : ℝ) ^ 4) :=
              pow_le_pow_right₀ h1 (by omega)
          _ ≤ divisorsPow16Const * Real.sqrt (Real.sqrt (r : ℝ)) :=
              divisors_card_pow4_le_q4_reg hr1
          _ ≤ divisorsPow16Const * Real.sqrt (r : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC16_nn
              have hsr : 1 ≤ Real.sqrt (r : ℝ) := by
                rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hr1)
              nlinarith [Real.sq_sqrt hr_pos.le]
      have hCB31_nn : 0 ≤ divisorsPow16Const * B * ((Real.log B) ^ 31) :=
        mul_nonneg (mul_nonneg hC16_nn hB_pos.le) hL31_nn
      have hsum_both :
          (∑ xu ∈ Pairs_r r, ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ)) * M_sup ≤
            ((10 : ℝ) ^ 46 * divisorsPow16Const * B * ((Real.log B) ^ 31)) / ((r : ℝ) ^ 2) := by
        have hL25_31 : (Real.log B) ^ 25 ≤ (Real.log B) ^ 31 :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have hc38_nn : 0 ≤ 36 * 64 * (10 : ℝ) ^ 38 * divisorsPow16Const * B :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (h10_nn 38)) hC16_nn) hB_pos.le
        calc (∑ xu ∈ Pairs_r r, ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ)) * M_sup
            ≤ (36 * 64 * (10 : ℝ) ^ 38 * divisorsPow16Const * B * ((Real.log B) ^ 25)) /
                ((r : ℝ) ^ 2) +
              (24 * 64 * (10 : ℝ) ^ 42 * divisorsPow16Const * B * ((Real.log B) ^ 31)) /
                ((r : ℝ) ^ 2) := by
              have := mul_le_mul_of_nonneg_right hsplit_u hMsup_nn
              rw [add_mul] at this
              exact this.trans (add_le_add hnsq_prod hsq_prod)
          _ ≤ (36 * 64 * (10 : ℝ) ^ 38 * divisorsPow16Const * B * ((Real.log B) ^ 31)) /
                ((r : ℝ) ^ 2) +
              (24 * 64 * (10 : ℝ) ^ 42 * divisorsPow16Const * B * ((Real.log B) ^ 31)) /
                ((r : ℝ) ^ 2) :=
              add_le_add
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hL25_31 hc38_nn) (sq_nonneg _))
                le_rfl
          _ = ((36 * 64 * (10 : ℝ) ^ 38 + 24 * 64 * (10 : ℝ) ^ 42) *
                (divisorsPow16Const * B * ((Real.log B) ^ 31))) / ((r : ℝ) ^ 2) := by
              generalize (10 : ℝ) ^ 38 = c1; generalize (10 : ℝ) ^ 42 = c2
              generalize (Real.log B) ^ 31 = l; ring
          _ ≤ ((10 : ℝ) ^ 46 * divisorsPow16Const * B * ((Real.log B) ^ 31)) / ((r : ℝ) ^ 2) := by
              refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
              calc (36 * 64 * (10 : ℝ) ^ 38 + 24 * 64 * (10 : ℝ) ^ 42) *
                    (divisorsPow16Const * B * ((Real.log B) ^ 31))
                  ≤ (10 : ℝ) ^ 46 * (divisorsPow16Const * B * ((Real.log B) ^ 31)) :=
                    mul_le_mul_of_nonneg_right hc_add_const hCB31_nn
                _ = (10 : ℝ) ^ 46 * divisorsPow16Const * B * ((Real.log B) ^ 31) := by
                    generalize (10 : ℝ) ^ 46 = c; generalize (Real.log B) ^ 31 = l; ring
      have hsr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
      have hsr_id : Real.sqrt (r : ℝ) / ((r : ℝ) ^ 2) =
          (1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
        rw [div_eq_div_iff (pow_ne_zero 2 hr_pos.ne') (mul_ne_zero hr_pos.ne' hsr_pos.ne')]
        have hsq_sr : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
        calc Real.sqrt (r : ℝ) * ((r : ℝ) * Real.sqrt (r : ℝ))
            = (r : ℝ) * (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) := by ring
          _ = 1 * ((r : ℝ) ^ 2) := by rw [hsq_sr]; ring
      calc ((r.divisors.card : ℝ) ^ 2) *
              (∑ xu ∈ Pairs_r r, ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ)) * M_sup
          = ((r.divisors.card : ℝ) ^ 2) *
              ((∑ xu ∈ Pairs_r r, ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ)) * M_sup) :=
            mul_assoc _ _ _
        _ ≤ (divisorsPow16Const * Real.sqrt (r : ℝ)) *
              (((10 : ℝ) ^ 46 * divisorsPow16Const * B * ((Real.log B) ^ 31)) / ((r : ℝ) ^ 2)) :=
            mul_le_mul htau_r2 hsum_both
              (mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hMsup_nn)
              (mul_nonneg hC16_nn hsr_pos.le)
        _ = ((10 : ℝ) ^ 46 * (divisorsPow16Const ^ 2) * B * ((Real.log B) ^ 31)) *
              (Real.sqrt (r : ℝ) / ((r : ℝ) ^ 2)) := by
            generalize (10 : ℝ) ^ 46 = c; generalize (Real.log B) ^ 31 = l; ring
        _ = ((10 : ℝ) ^ 46 * (divisorsPow16Const ^ 2) * B * ((Real.log B) ^ 31)) *
              ((1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) := by rw [hsr_id]
    obtain ⟨hLs_pos, hLs_lo, _⟩ := L_sub_bounds hB
    have hsqrt_Ls : ((Real.log B) ^ 40) / 2 ≤ Real.sqrt (L_sub B : ℝ) := by
      have hL40_nn : 0 ≤ ((Real.log B) ^ 40) / 2 := div_nonneg (pow_nonneg hL_pos.le 40) zero_le_two
      have hsq : (((Real.log B) ^ 40) / 2) ^ 2 ≤ (L_sub B : ℝ) := by
        have h40_80 : (((Real.log B) ^ 40) / 2) ^ 2 = ((Real.log B) ^ 80) / 4 := by
          have : ((Real.log B) ^ 40) ^ 2 = (Real.log B) ^ (40 * 2) := (pow_mul _ 40 2).symm
          rw [div_pow, this]; norm_num
        rw [h40_80]
        have h80_nn : 0 ≤ (Real.log B) ^ 80 := pow_nonneg hL_pos.le 80
        linarith
      calc ((Real.log B) ^ 40) / 2
          = Real.sqrt ((((Real.log B) ^ 40) / 2) ^ 2) := (Real.sqrt_sq hL40_nn).symm
        _ ≤ Real.sqrt (L_sub B : ℝ) := Real.sqrt_le_sqrt hsq
    have hBig_nn : 0 ≤ (10 : ℝ) ^ 46 * (divisorsPow16Const ^ 2) * B * ((Real.log B) ^ 31) :=
      mul_nonneg (mul_nonneg (mul_nonneg (h10_nn 46) (sq_nonneg _)) hB_pos.le)
        (pow_nonneg hL_pos.le 31)
    have hL40_pos : 0 < ((Real.log B) ^ 40) / 2 := div_pos (pow_pos hL_pos 40) zero_lt_two
    calc |(∑ n ∈ Finset.Icc 1 N_max,
            ∑ ℓ_z ∈ Finset.Ioc (L_sub B) Z_hi,
              (ArithmeticFunction.moebius ℓ_z : ℝ) *
                zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n))|
        ≤ ∑ n ∈ Finset.Icc 1 N_max,
            ∑ ℓ_z ∈ Finset.Ioc (L_sub B) Z_hi,
              |(ArithmeticFunction.moebius ℓ_z : ℝ) *
                zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ n ∈ Finset.Icc 1 N_max,
            ∑ ℓ_z ∈ Finset.Ioc (L_sub B) Z_hi, ((Active n ℓ_z).card : ℝ) * M_sup :=
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun ℓ_z hℓ => hterm_le n hn ℓ_z hℓ
      _ = (TotalActive.card : ℝ) * M_sup := by
          simp_rw [← Finset.sum_mul]; rw [hcard_tot]
      _ ≤ ∑ r ∈ Finset.Ioc (L_sub B) Z_hi,
            ((r.divisors.card : ℝ) ^ 2) *
              (∑ xu ∈ Pairs_r r, ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ)) * M_sup := by
          have := mul_le_mul_of_nonneg_right hcard_le_target hMsup_nn
          rwa [Finset.sum_mul] at this
      _ ≤ ∑ r ∈ Finset.Ioc (L_sub B) Z_hi,
            ((10 : ℝ) ^ 46 * (divisorsPow16Const ^ 2) * B * ((Real.log B) ^ 31)) *
              ((1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) :=
          Finset.sum_le_sum hr_fiber_le
      _ = ((10 : ℝ) ^ 46 * (divisorsPow16Const ^ 2) * B * ((Real.log B) ^ 31)) *
            ∑ r ∈ Finset.Ioc (L_sub B) Z_hi, (1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ ((10 : ℝ) ^ 46 * (divisorsPow16Const ^ 2) * B * ((Real.log B) ^ 31)) *
            (2 / Real.sqrt (L_sub B : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Ioc_inv_mul_sqrt_le hLs_pos) hBig_nn
      _ ≤ ((10 : ℝ) ^ 46 * (divisorsPow16Const ^ 2) * B * ((Real.log B) ^ 31)) *
            (2 / (((Real.log B) ^ 40) / 2)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left zero_le_two hL40_pos hsqrt_Ls)
            hBig_nn
      _ = (4 * (10 : ℝ) ^ 46 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 9) := by
          have hL_id : ((Real.log B) ^ 31) * (2 / (((Real.log B) ^ 40) / 2)) =
              4 / ((Real.log B) ^ 9) := by
            have h40 : (Real.log B) ^ 40 = (Real.log B) ^ 31 * (Real.log B) ^ 9 := by
              rw [← pow_add]
            rw [h40]
            have h31_ne : (Real.log B) ^ 31 ≠ 0 := pow_ne_zero 31 hL_pos.ne'
            have h9_ne : (Real.log B) ^ 9 ≠ 0 := pow_ne_zero 9 hL_pos.ne'
            generalize (Real.log B) ^ 31 = a at h31_ne ⊢
            generalize (Real.log B) ^ 9 = b at h9_ne ⊢
            field_simp [h31_ne, h9_ne]; ring
          calc ((10 : ℝ) ^ 46 * (divisorsPow16Const ^ 2) * B * ((Real.log B) ^ 31)) *
                  (2 / (((Real.log B) ^ 40) / 2))
              = ((10 : ℝ) ^ 46 * (divisorsPow16Const ^ 2) * B) *
                  (((Real.log B) ^ 31) * (2 / (((Real.log B) ^ 40) / 2))) :=
                mul_assoc _ _ _
            _ = ((10 : ℝ) ^ 46 * (divisorsPow16Const ^ 2) * B) * (4 / ((Real.log B) ^ 9)) := by
                rw [hL_id]
            _ = (4 * (10 : ℝ) ^ 46 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 9) := by
                generalize (10 : ℝ) ^ 46 = c; generalize (Real.log B) ^ 9 = l; ring
      _ ≤ ((10 : ℝ) ^ 48 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 6) := by
          have h2 : (Real.log B) ^ 6 ≤ (Real.log B) ^ 9 :=
            pow_le_pow_right₀ (by linarith) (by omega)
          exact div_le_div₀
            (mul_nonneg (mul_nonneg (h10_nn 48) (sq_nonneg _)) hB_pos.le)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc_4_46 (sq_nonneg _)) hB_pos.le)
            (pow_pos hL_pos 6) h2
  · have hzero : ∀ n ℓ_z : ℕ,
        zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n) = 0 := by
      intro n ℓ_z
      unfold zSublatHypTerm
      by_cases hX : X_lo < X_hi
      · have hZ : ¬ Z_lo < Z_hi := fun h => hbox_ne ⟨hX, h⟩
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun z' hz' => ?_
        obtain ⟨_, ⟨_, hlo, hhi, _⟩, _⟩ := Finset.mem_filter.mp hz'
        exfalso
        have : (Z_lo : ℝ) < (Z_hi : ℝ) := lt_of_lt_of_le hlo hhi
        have : Z_lo < Z_hi := by exact_mod_cast this
        exact hZ this
      · refine Finset.sum_eq_zero fun x hx => ?_
        obtain ⟨_, _, hlo, hhi⟩ := Finset.mem_filter.mp hx
        exfalso; exact hX (lt_of_lt_of_le hlo hhi)
    simp only [hzero, mul_zero, Finset.sum_const_zero, abs_zero]
    positivity



/-- Reusable polylog-vs-root bound (pure `Real.sqrt`, zero `rpow`):
for `R ≥ 1`, `(log (exp 32 * (3 R)))³⁰ ≤ 546³⁰ * R^{1/16}` (`4` nested `Real.sqrt`s). -/
lemma log_exp32_mul_pow30_le_q16 {R : ℕ} (hR : 1 ≤ R) :
    (Real.log (Real.exp 32 * (3 * (R : ℝ)))) ^ 30 ≤
      ((546 : ℝ) ^ 30) *
        Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (R : ℝ)))) := by
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le zero_lt_one hR1
  set q4 := Real.sqrt (Real.sqrt (R : ℝ))
  set q16 := Real.sqrt (Real.sqrt q4)
  set s := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt q16))))
  have hs1 : 1 ≤ s := by
    have h1 : ∀ {x : ℝ}, 1 ≤ x → 1 ≤ Real.sqrt x := fun hx => by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
    exact h1 (h1 (h1 (h1 (h1 (h1 (h1 (h1 (h1 hR1))))))))
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hsq_step : ∀ (x : ℝ), 0 ≤ x → ∀ (k : ℕ),
      (Real.sqrt x) ^ (2 * k) = x ^ k := fun x hx k => by
    rw [pow_mul, Real.sq_sqrt hx]
  have hs32 : s ^ 32 = q16 := by
    dsimp [s]
    calc (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt q16))))) ^ 32
        = (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt q16)))) ^ 16 :=
            hsq_step _ (Real.sqrt_nonneg _) 16
      _ = (Real.sqrt (Real.sqrt (Real.sqrt q16))) ^ 8 :=
            hsq_step _ (Real.sqrt_nonneg _) 8
      _ = (Real.sqrt (Real.sqrt q16)) ^ 4 :=
            hsq_step _ (Real.sqrt_nonneg _) 4
      _ = (Real.sqrt q16) ^ 2 :=
            hsq_step _ (Real.sqrt_nonneg _) 2
      _ = q16 := by rw [show (2 : ℕ) = 2 * 1 from rfl, hsq_step q16 (Real.sqrt_nonneg _) 1, pow_one]
  have hq16_16 : q16 ^ 16 = (R : ℝ) := by
    dsimp [q16, q4]
    calc (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (R : ℝ))))) ^ 16
        = (Real.sqrt (Real.sqrt (Real.sqrt (R : ℝ)))) ^ 8 :=
            hsq_step _ (Real.sqrt_nonneg _) 8
      _ = (Real.sqrt (Real.sqrt (R : ℝ))) ^ 4 :=
            hsq_step _ (Real.sqrt_nonneg _) 4
      _ = (Real.sqrt (R : ℝ)) ^ 2 :=
            hsq_step _ (Real.sqrt_nonneg _) 2
      _ = (R : ℝ) := by rw [show (2 : ℕ) = 2 * 1 from rfl, hsq_step (R : ℝ) hR_pos.le 1, pow_one]
  have hs512 : s ^ 512 = (R : ℝ) := by
    calc s ^ 512 = (s ^ 32) ^ 16 := by rw [← pow_mul]
      _ = q16 ^ 16 := by rw [hs32]
      _ = (R : ℝ) := hq16_16
  have hlog_s : Real.log s ≤ s := by
    have h1 : s ≤ Real.exp s := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp s)
    calc Real.log s ≤ Real.log (Real.exp s) := Real.log_le_log hs_pos h1
      _ = s := Real.log_exp s
  have hlog_3 : Real.log 3 ≤ 2 := by
    have h1 : (3 : ℝ) ≤ Real.exp 2 := by
      calc (3 : ℝ) = 2 + 1 := by norm_num
        _ ≤ Real.exp 2 := Real.add_one_le_exp 2
    calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h1
      _ = 2 := Real.log_exp 2
  have hlog_tot : Real.log (Real.exp 32 * (3 * (R : ℝ))) ≤ 546 * s := by
    rw [Real.log_mul (Real.exp_pos 32).ne' (by positivity), Real.log_exp,
        Real.log_mul (by norm_num) hR_pos.ne', ← hs512, Real.log_pow]
    push_cast
    linarith
  have hlog_nn : 0 ≤ Real.log (Real.exp 32 * (3 * (R : ℝ))) := by
    refine Real.log_nonneg ?_
    have h1 : (1 : ℝ) ≤ Real.exp 32 := (by norm_num : (1 : ℝ) ≤ 32 + 1).trans (Real.add_one_le_exp 32)
    have h3 : (1 : ℝ) ≤ 3 * (R : ℝ) := by linarith
    exact one_le_mul_of_one_le_of_one_le h1 h3
  calc (Real.log (Real.exp 32 * (3 * (R : ℝ)))) ^ 30
      ≤ (546 * s) ^ 30 := pow_le_pow_left₀ hlog_nn hlog_tot 30
    _ = ((546 : ℝ) ^ 30) * (s ^ 30) := mul_pow 546 s 30
    _ ≤ ((546 : ℝ) ^ 30) * (s ^ 32) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1 (by omega))
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 546) 30)
    _ = ((546 : ℝ) ^ 30) * q16 := by rw [hs32]

lemma primLatConst_bounds : 0 ≤ primLatConst ∧ primLatConst ≤ 2 := by
  have h := abs_primLatConst_sub_sum_le (L := 1) (le_rfl)
  simp only [Finset.Icc_self, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, Nat.cast_one, one_pow, div_one] at h
  exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

lemma sum_divisors_card_div_Icc_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℕ) : ℝ) / (n : ℝ)) ≤
      (1 + Real.log (N : ℝ)) ^ 2 := by
  let Pairs := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun dn => dn.1 ∣ dn.2)
  have hlhs :
      (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℕ) : ℝ) / (n : ℝ)) =
        ∑ dn ∈ Pairs, (1 : ℝ) / (dn.2 : ℝ) := by
    have hmaps : ∀ dn ∈ Pairs, dn.2 ∈ Finset.Icc 1 N := fun dn hdn =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hdn).1).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hfib : Pairs.filter (fun dn => dn.2 = n) =
        n.divisors.image (fun d => (d, n)) := by
      ext ⟨d, n'⟩
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_image, Nat.mem_divisors, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, hdv⟩, hneq⟩
        subst hneq; exact ⟨d, ⟨hdv, by omega⟩, rfl, rfl⟩
      · rintro ⟨d', ⟨hdv, _⟩, rfl, rfl⟩
        exact ⟨⟨⟨⟨Nat.pos_of_dvd_of_pos hdv hn1, (Nat.le_of_dvd hn1 hdv).trans hnN⟩,
          ⟨hn1, hnN⟩⟩, hdv⟩, rfl⟩
    rw [hfib, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    dsimp
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hlhs]
  have hmaps1 : ∀ dn ∈ Pairs, dn.1 ∈ Finset.Icc 1 N := fun dn hdn =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hdn).1).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps1]
  have hd_le : ∀ d₀ ∈ Finset.Icc 1 N,
      (∑ dn ∈ Pairs.filter (fun dn => dn.1 = d₀), (1 : ℝ) / (dn.2 : ℝ)) ≤
        ((1 : ℝ) / (d₀ : ℝ)) * (1 + Real.log (N : ℝ)) := by
    intro d₀ hd₀
    have hd1 : 1 ≤ d₀ := (Finset.mem_Icc.mp hd₀).1
    have hd_r : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd1
    let Fib := Pairs.filter (fun dn => dn.1 = d₀)
    have hsub : Fib.image (fun dn => dn.2 / d₀) ⊆ Finset.Icc 1 N := by
      intro q hq
      obtain ⟨⟨d', n⟩, hdn, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hp, hd_eq⟩ := Finset.mem_filter.mp hdn
      obtain ⟨hprod, hdv⟩ := Finset.mem_filter.mp hp
      dsimp at hd_eq; rw [hd_eq] at hdv
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdv) hd1,
        (Nat.div_le_self n d₀).trans hnN⟩
    have hinj : Set.InjOn (fun dn : ℕ × ℕ => dn.2 / d₀) (Fib : Set (ℕ × ℕ)) := by
      intro ⟨d₁, n₁⟩ h1 ⟨d₂, n₂⟩ h2 heq
      have he1 : d₁ = d₀ := (Finset.mem_filter.mp h1).2
      have he2 : d₂ = d₀ := (Finset.mem_filter.mp h2).2
      have hdv1 : d₁ ∣ n₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hdv2 : d₂ ∣ n₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      rw [he1] at hdv1; rw [he2] at hdv2
      ext
      · exact he1.trans he2.symm
      · dsimp at heq
        calc n₁ = d₀ * (n₁ / d₀) := (Nat.mul_div_cancel' hdv1).symm
          _ = d₀ * (n₂ / d₀) := by rw [heq]
          _ = n₂ := Nat.mul_div_cancel' hdv2
    have hfib_eq :
        (∑ dn ∈ Fib, (1 : ℝ) / (dn.2 : ℝ)) =
          ((1 : ℝ) / (d₀ : ℝ)) *
            ∑ q ∈ Fib.image (fun dn => dn.2 / d₀), (1 : ℝ) / (q : ℝ) := by
      rw [Finset.sum_image (f := fun q : ℕ => (1 : ℝ) / (q : ℝ)) hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨d', n⟩ hdn => ?_
      have hd_eq : d' = d₀ := (Finset.mem_filter.mp hdn).2
      have hdv : d' ∣ n := (Finset.mem_filter.mp (Finset.mem_filter.mp hdn).1).2
      rw [hd_eq] at hdv
      have hmul : (d₀ : ℝ) * ((n / d₀ : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdv
      dsimp; rw [← hmul, one_div_mul_one_div]
    rw [hfib_eq]
    exact mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (sum_inv_Icc_le_one_add_log hN))
      (by positivity)
  calc (∑ d₀ ∈ Finset.Icc 1 N,
          ∑ dn ∈ Pairs.filter (fun dn => dn.1 = d₀), (1 : ℝ) / (dn.2 : ℝ))
      ≤ ∑ d₀ ∈ Finset.Icc 1 N, ((1 : ℝ) / (d₀ : ℝ)) * (1 + Real.log (N : ℝ)) :=
        Finset.sum_le_sum hd_le
    _ = (∑ d₀ ∈ Finset.Icc 1 N, (1 : ℝ) / (d₀ : ℝ)) * (1 + Real.log (N : ℝ)) := by
        rw [← Finset.sum_mul]
    _ ≤ (1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (sum_inv_Icc_le_one_add_log hN)
          (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hN)))
    _ = (1 + Real.log (N : ℝ)) ^ 2 := (sq _).symm

/-- Discrete-`x`, continuous-`ζ` dyadic hyperbola slice sum. -/
def xDiscZContTerm (B : ℝ) (X_lo X_hi Z_lo Z_hi : ℕ) (E₀ c_inv S_cut : ℝ) : ℝ :=
  ∑ x ∈ canonAnnulusFinset X_lo X_hi,
    ∫ ζ in contZSliceSet Z_lo Z_hi S_cut (intCast2 x),
      normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv (intCast2 x) ζ) (intCast2 x) ζ

/-- Single-scale outer `x`-lattice-to-integral bound via Fubini and `abs_xSublattice_sum_sub_integral_le`. -/
lemma abs_xDiscZContTerm_sub_primLatConst_contHypInt_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_le : X_lo ≤ X_hi) (hX_hi : X_hi ≤ 2 * X_lo)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    {E₀ c_inv S_cut : ℝ} (hE₀_nn : 0 ≤ E₀) (hc_nn : 0 ≤ c_inv)
    (hS_nn : 0 ≤ S_cut) (hE_ge1 : 1 ≤ E₀ + c_inv * S_cut) :
    |xDiscZContTerm B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut -
        primLatConst * contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut| ≤
      (6000000 * B) / ((Real.log B) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hX_ge1 : 1 ≤ X_lo := by
    refine le_trans ?_ hX_cut; unfold X_cut
    exact Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith); linarith)
  have hZ_ge2 : 2 ≤ Z_lo := by
    refine le_trans ?_ hZ_cut; unfold Z_cut
    exact Nat.le_floor (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); push_cast; linarith)
  have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_ge1
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
  have hH_pos : 0 < (Nat.floor B : ℝ) := by
    have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
    exact_mod_cast Nat.floor_pos.mpr this
  have hH_hi : (Nat.floor B : ℝ) ≤ 2 * B := (Nat.floor_le hB_pos.le).trans (by linarith)
  let M_sup : ℝ := (64 * B * Real.log B) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
  have hMsup_nn : 0 ≤ M_sup := by dsimp [M_sup]; positivity
  -- Helper: for any `ξ` with `X_lo ≤ ‖ξ‖_∞`, `0 ≤ ∫_{contZSliceSet} normShavedYArea ≤ 1024 B log B / X_lo²`.
  let zSliceInt (ξ : ℝ × ℝ) : ℝ :=
    ∫ ζ in contZSliceSet Z_lo Z_hi S_cut ξ,
      normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ
  have hzSlice_bounds : ∀ ξ : ℝ × ℝ, (X_lo : ℝ) ≤ realNorm2 ξ →
      0 ≤ zSliceInt ξ ∧ zSliceInt ξ ≤ (1024 * B * Real.log B) / ((X_lo : ℝ) ^ 2) := by
    intro ξ hξ_ge
    refine ⟨MeasureTheory.setIntegral_nonneg (measurableSet_contZSliceSet Z_lo Z_hi S_cut ξ)
      (fun _ _ => normShavedYArea_nonneg _ _ _ _ _), ?_⟩
    have hsub_ann : contZSliceSet Z_lo Z_hi S_cut ξ ⊆ contHalfPlaneAnnulus Z_lo Z_hi :=
      fun _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩
    obtain ⟨hann_fin, hann_vol⟩ := volume_contHalfPlaneAnnulus_ne_top_and_le Z_lo Z_hi
    have hslice_fin : volume (contZSliceSet Z_lo Z_hi S_cut ξ) ≠ ⊤ :=
      ne_top_of_le_ne_top hann_fin (measure_mono hsub_ann)
    have hξ1 : 1 ≤ realNorm2 ξ := (by exact_mod_cast hX_ge1 : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ_ge
    have hpt : ∀ ζ ∈ contZSliceSet Z_lo Z_hi S_cut ξ,
        normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ ≤ M_sup := by
      intro ζ ⟨_, hζ_lo, _, _⟩
      have hζ2 : 2 ≤ realNorm2 ζ := (by exact_mod_cast hZ_ge2 : (2 : ℝ) ≤ (Z_lo : ℝ)).trans hζ_lo.le
      calc normShavedYArea B (Nat.floor B : ℝ) _ ξ ζ
          ≤ (64 * (Nat.floor B : ℝ) * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) :=
            normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ2
        _ ≤ M_sup :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Nat.floor_le hB_pos.le) (by norm_num)) hL_pos.le)
              (by positivity)
              (mul_le_mul (pow_le_pow_left₀ (by positivity) hξ_ge 2)
                (pow_le_pow_left₀ (by positivity) hζ_lo.le 2) (by positivity) (by positivity))
    have hf_meas : Measurable (fun ζ : ℝ × ℝ =>
        normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ) :=
      (measurable_normShavedYArea B (Nat.floor B : ℝ)).comp
        (((measurable_hypScaleE E₀ c_inv).comp (measurable_const.prodMk measurable_id)).prodMk
          (measurable_const.prodMk measurable_id))
    have hInt : IntegrableOn (fun ζ : ℝ × ℝ =>
        normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ)
        (contZSliceSet Z_lo Z_hi S_cut ξ) volume := by
      refine Integrable.mono' (integrableOn_const (hs := hslice_fin) (C := M_sup))
        hf_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_contZSliceSet Z_lo Z_hi S_cut ξ)] with ζ hζ
      rw [Real.norm_eq_abs, abs_of_nonneg (normShavedYArea_nonneg _ _ _ _ _)]
      exact hpt ζ hζ
    have hZhi_r : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
    calc zSliceInt ξ ≤ ∫ _ζ in contZSliceSet Z_lo Z_hi S_cut ξ, M_sup :=
          MeasureTheory.setIntegral_mono_on hInt (integrableOn_const (hs := hslice_fin))
            (measurableSet_contZSliceSet Z_lo Z_hi S_cut ξ) hpt
      _ = MeasureTheory.volume.real (contZSliceSet Z_lo Z_hi S_cut ξ) * M_sup := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ ≤ (4 * ((Z_hi : ℝ) ^ 2)) * M_sup :=
          mul_le_mul_of_nonneg_right
            ((MeasureTheory.measureReal_mono hsub_ann hann_fin).trans hann_vol) hMsup_nn
      _ ≤ (16 * ((Z_lo : ℝ) ^ 2)) * M_sup :=
          mul_le_mul_of_nonneg_right
            (by nlinarith [hZhi_r, hZ_pos]) hMsup_nn
      _ = (1024 * B * Real.log B) / ((X_lo : ℝ) ^ 2) := by
          dsimp [M_sup]; field_simp [hX_pos.ne', hZ_pos.ne']; ring
  -- Möbius expansion of `xDiscZContTerm` over `1 ≤ ℓ_x ≤ X_hi`.
  let xSublatSet (ℓ_x : ℕ) : Finset (ℤ × ℤ) :=
    (intBox2 X_hi).filter fun x' =>
      ((ℓ_x : ℝ) • intCast2 x') ∈ contHalfPlaneAnnulus X_lo X_hi
  have hxDisc_moeb :
      xDiscZContTerm B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut =
        ∑ ℓ_x ∈ Finset.Icc 1 X_hi,
          (ArithmeticFunction.moebius ℓ_x : ℝ) *
            ∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x') := by
    let XAll := (intBox2 X_hi).filter fun x =>
      0 < x.2 ∧ X_lo < MaxNorm2 x ∧ MaxNorm2 x ≤ X_hi
    have hX_can : canonAnnulusFinset X_lo X_hi =
        XAll.filter (fun x => Int.gcd x.1 x.2 = 1) := by
      ext x
      simp only [canonAnnulusFinset, XAll, Finset.mem_filter]
      constructor
      · rintro ⟨hbox, hcan, hlo, hhi⟩
        obtain ⟨hgcd, hx2⟩ := (isCanon2_iff_of_one_lt_maxNorm2 (lt_of_le_of_lt hX_ge1 hlo)).mp hcan
        exact ⟨⟨hbox, hx2, hlo, hhi⟩, hgcd⟩
      · rintro ⟨⟨hbox, hx2, hlo, hhi⟩, hgcd⟩
        exact ⟨hbox, ⟨hgcd, Or.inl hx2⟩, hlo, hhi⟩
    have hmoeb : ∀ x ∈ XAll,
        (if Int.gcd x.1 x.2 = 1 then (1 : ℝ) else 0) =
          ∑ ℓ_x ∈ Finset.Icc 1 X_hi,
            if ((ℓ_x : ℤ) ∣ x.1 ∧ (ℓ_x : ℤ) ∣ x.2) then
              (ArithmeticFunction.moebius ℓ_x : ℝ)
            else 0 := by
      intro x hx
      obtain ⟨_, hx2_pos, _, hx_hi⟩ := Finset.mem_filter.mp hx
      set g := Int.gcd x.1 x.2
      have hg_pos : 1 ≤ g := by
        apply Nat.pos_of_ne_zero; intro h0
        have := (Int.gcd_eq_zero_iff.mp h0).2; omega
      have hg_hi : g ≤ X_hi :=
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hx2_pos.ne')
          (Int.gcd_dvd_natAbs_right x.1 x.2)).trans ((le_max_right _ _).trans hx_hi)
      have hfilt : (Finset.Icc (1 : ℕ) X_hi).filter
          (fun ℓ_x : ℕ => ((ℓ_x : ℤ) ∣ x.1 ∧ (ℓ_x : ℤ) ∣ x.2)) = g.divisors := by
        ext ℓ_x
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨_, h1, h2⟩ =>
          ⟨Nat.dvd_gcd (Int.ofNat_dvd_left.mp h1) (Int.ofNat_dvd_left.mp h2), by omega⟩,
          fun ⟨hdvd, _⟩ =>
          ⟨⟨Nat.pos_of_dvd_of_pos hdvd hg_pos, (Nat.le_of_dvd hg_pos hdvd).trans hg_hi⟩,
            Int.ofNat_dvd_left.mpr (dvd_trans hdvd (Nat.gcd_dvd_left _ _)),
            Int.ofNat_dvd_left.mpr (dvd_trans hdvd (Nat.gcd_dvd_right _ _))⟩⟩
      rw [← Finset.sum_filter, hfilt]
      have hmz :=
        congrArg (fun f : ArithmeticFunction ℤ => f g) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
      have hc := congrArg (Int.cast (R := ℝ)) hmz
      by_cases hg1 : g = 1 <;> (simp only [hg1, ↓reduceIte] at hc ⊢; push_cast at hc; exact hc.symm)
    unfold xDiscZContTerm
    change (∑ x ∈ canonAnnulusFinset X_lo X_hi, zSliceInt (intCast2 x)) = _
    rw [hX_can]
    have hlhs :
        (∑ x ∈ XAll.filter (fun x => Int.gcd x.1 x.2 = 1), zSliceInt (intCast2 x)) =
          ∑ ℓ_x ∈ Finset.Icc 1 X_hi,
            (ArithmeticFunction.moebius ℓ_x : ℝ) *
              ∑ x ∈ XAll.filter (fun x => (ℓ_x : ℤ) ∣ x.1 ∧ (ℓ_x : ℤ) ∣ x.2),
                zSliceInt (intCast2 x) := by
      calc (∑ x ∈ XAll.filter (fun x => Int.gcd x.1 x.2 = 1), zSliceInt (intCast2 x))
          = ∑ x ∈ XAll, (if Int.gcd x.1 x.2 = 1 then (1 : ℝ) else 0) * zSliceInt (intCast2 x) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        _ = ∑ x ∈ XAll,
              (∑ ℓ_x ∈ Finset.Icc 1 X_hi,
                if ((ℓ_x : ℤ) ∣ x.1 ∧ (ℓ_x : ℤ) ∣ x.2) then
                  (ArithmeticFunction.moebius ℓ_x : ℝ)
                else 0) * zSliceInt (intCast2 x) :=
            Finset.sum_congr rfl fun x hx => by rw [hmoeb x hx]
        _ = ∑ ℓ_x ∈ Finset.Icc 1 X_hi,
              (ArithmeticFunction.moebius ℓ_x : ℝ) *
                ∑ x ∈ XAll.filter (fun x => (ℓ_x : ℤ) ∣ x.1 ∧ (ℓ_x : ℤ) ∣ x.2),
                  zSliceInt (intCast2 x) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ℓ_x _ => ?_
            conv_rhs => rw [Finset.sum_filter (s := XAll)]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hlhs]
    refine Finset.sum_congr rfl fun ℓ_x hℓ => ?_
    have hℓ1 : 1 ≤ ℓ_x := (Finset.mem_Icc.mp hℓ).1
    have hℓ_z_pos : (0 : ℤ) < (ℓ_x : ℤ) := by exact_mod_cast hℓ1
    congr 1
    refine Finset.sum_bij (fun x _ => (x.1 / (ℓ_x : ℤ), x.2 / (ℓ_x : ℤ))) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx_all, hdv1, hdv2⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hx2_pos, hx_lo, hx_hi⟩ := Finset.mem_filter.mp hx_all
      let x' : ℤ × ℤ := (x.1 / (ℓ_x : ℤ), x.2 / (ℓ_x : ℤ))
      have hx_eq : x = ((ℓ_x : ℤ) * x'.1, (ℓ_x : ℤ) * x'.2) := by
        ext <;> dsimp [x'] <;> [exact (Int.mul_ediv_cancel' hdv1).symm; exact (Int.mul_ediv_cancel' hdv2).symm]
      have hcast_eq : intCast2 x = (ℓ_x : ℝ) • intCast2 x' := by
        conv_lhs => rw [hx_eq]
        unfold intCast2; ext <;> dsimp <;> push_cast <;> ring
      have hnorm_x : MaxNorm2 x = ℓ_x * MaxNorm2 x' := by
        conv_lhs => rw [hx_eq]
        unfold MaxNorm2; dsimp
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
      refine Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr ?_, ?_⟩
      · calc MaxNorm2 x' ≤ ℓ_x * MaxNorm2 x' := Nat.le_mul_of_pos_left _ hℓ1
          _ = MaxNorm2 x := hnorm_x.symm
          _ ≤ X_hi := hx_hi
      · rw [← hcast_eq]
        refine ⟨by unfold intCast2; dsimp; exact_mod_cast hx2_pos, ?_, ?_⟩
        · rw [realNorm2_intCast2]; exact_mod_cast hx_lo
        · rw [realNorm2_intCast2]; exact_mod_cast hx_hi
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨_, h11, h12⟩ := Finset.mem_filter.mp hx₁
      obtain ⟨_, h21, h22⟩ := Finset.mem_filter.mp hx₂
      have he1 : x₁.1 / (ℓ_x : ℤ) = x₂.1 / (ℓ_x : ℤ) := congrArg Prod.fst heq
      have he2 : x₁.2 / (ℓ_x : ℤ) = x₂.2 / (ℓ_x : ℤ) := congrArg Prod.snd heq
      ext
      · calc x₁.1 = (ℓ_x : ℤ) * (x₁.1 / (ℓ_x : ℤ)) := (Int.mul_ediv_cancel' h11).symm
          _ = (ℓ_x : ℤ) * (x₂.1 / (ℓ_x : ℤ)) := by rw [he1]
          _ = x₂.1 := Int.mul_ediv_cancel' h21
      · calc x₁.2 = (ℓ_x : ℤ) * (x₁.2 / (ℓ_x : ℤ)) := (Int.mul_ediv_cancel' h12).symm
          _ = (ℓ_x : ℤ) * (x₂.2 / (ℓ_x : ℤ)) := by rw [he2]
          _ = x₂.2 := Int.mul_ediv_cancel' h22
    · intro x' hx'
      obtain ⟨_, h2_pos, hlo_r, hhi_r⟩ := Finset.mem_filter.mp hx'
      let x : ℤ × ℤ := ((ℓ_x : ℤ) * x'.1, (ℓ_x : ℤ) * x'.2)
      have hcast_eq : intCast2 x = (ℓ_x : ℝ) • intCast2 x' := by
        unfold intCast2; ext <;> dsimp [x] <;> push_cast <;> ring
      have hx_lo : X_lo < MaxNorm2 x := by rw [← hcast_eq, realNorm2_intCast2] at hlo_r; exact_mod_cast hlo_r
      have hx_hi : MaxNorm2 x ≤ X_hi := by rw [← hcast_eq, realNorm2_intCast2] at hhi_r; exact_mod_cast hhi_r
      have hx2_pos : 0 < x.2 := by
        rw [← hcast_eq] at h2_pos; unfold intCast2 at h2_pos; dsimp at h2_pos; exact_mod_cast h2_pos
      refine ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr hx_hi, hx2_pos, hx_lo, hx_hi⟩,
          ⟨x'.1, rfl⟩, ⟨x'.2, rfl⟩⟩, ?_⟩
      ext <;> dsimp [x] <;> exact Int.mul_ediv_cancel_left _ hℓ_z_pos.ne'
    · intro x hx
      obtain ⟨_, hdv1, hdv2⟩ := Finset.mem_filter.mp hx
      have hcast_eq : intCast2 x = (ℓ_x : ℝ) • intCast2 (x.1 / (ℓ_x : ℤ), x.2 / (ℓ_x : ℤ)) := by
        have hx1 : x.1 = (ℓ_x : ℤ) * (x.1 / (ℓ_x : ℤ)) := (Int.mul_ediv_cancel' hdv1).symm
        have hx2 : x.2 = (ℓ_x : ℤ) * (x.2 / (ℓ_x : ℤ)) := (Int.mul_ediv_cancel' hdv2).symm
        unfold intCast2; ext <;> dsimp
        · conv_lhs => rw [hx1]
          push_cast; ring
        · conv_lhs => rw [hx2]
          push_cast; ring
      rw [← hcast_eq]
  -- Extend `Icc 1 X_hi` to `Icc 1 (max (L_sub B) X_hi)` since `xSublatSet ℓ_x = ∅` for `ℓ_x > X_hi`.
  have hxSublat_empty : ∀ ℓ_x : ℕ, X_hi < ℓ_x → xSublatSet ℓ_x = ∅ := by
    intro ℓ_x hgt
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x' hx'
    obtain ⟨_, h2_pos, _, hhi_r⟩ := Finset.mem_filter.mp hx'
    have hℓ_r : (0 : ℝ) < (ℓ_x : ℝ) := by exact_mod_cast (by omega : 0 < ℓ_x)
    have hx'2_pos : 0 < x'.2 := by
      unfold intCast2 at h2_pos; dsimp at h2_pos
      exact_mod_cast (pos_of_mul_pos_right h2_pos hℓ_r.le)
    have hx'_norm : 1 ≤ MaxNorm2 x' := le_trans (by omega : 1 ≤ x'.2.natAbs) (le_max_right _ _)
    have h1 : (ℓ_x : ℝ) ≤ realNorm2 ((ℓ_x : ℝ) • intCast2 x') := by
      rw [realNorm2_smul_nonneg hℓ_r.le, realNorm2_intCast2]
      calc (ℓ_x : ℝ) = (ℓ_x : ℝ) * 1 := (mul_one _).symm
        _ ≤ (ℓ_x : ℝ) * (MaxNorm2 x' : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hx'_norm) hℓ_r.le
    have : (ℓ_x : ℝ) ≤ (X_hi : ℝ) := h1.trans hhi_r
    have : ℓ_x ≤ X_hi := by exact_mod_cast this
    omega
  let M_top := max (L_sub B) X_hi
  have hxDisc_split :
      xDiscZContTerm B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut =
        (∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
          (ArithmeticFunction.moebius ℓ_x : ℝ) *
            ∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')) +
        (∑ ℓ_x ∈ Finset.Ioc (L_sub B) M_top,
          (ArithmeticFunction.moebius ℓ_x : ℝ) *
            ∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')) := by
    rw [hxDisc_moeb]
    have hext :
        (∑ ℓ_x ∈ Finset.Icc 1 X_hi,
          (ArithmeticFunction.moebius ℓ_x : ℝ) *
            ∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')) =
        (∑ ℓ_x ∈ Finset.Icc 1 M_top,
          (ArithmeticFunction.moebius ℓ_x : ℝ) *
            ∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun ℓ_x h1 h2 => ?_
      have hgt : X_hi < ℓ_x := by
        obtain ⟨hlo, _⟩ := Finset.mem_Icc.mp h1
        rw [Finset.mem_Icc] at h2; omega
      rw [hxSublat_empty ℓ_x hgt, Finset.sum_empty, mul_zero]
    rw [hext]
    have hunion : Finset.Icc 1 M_top = Finset.Icc 1 (L_sub B) ∪ Finset.Ioc (L_sub B) M_top := by
      ext ℓ_x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have : L_sub B ≤ M_top := le_max_left _ _
      omega
    have hdisj : Disjoint (Finset.Icc 1 (L_sub B)) (Finset.Ioc (L_sub B) M_top) := by
      rw [Finset.disjoint_left]; intro ℓ_x h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hunion, Finset.sum_union hdisj]
  -- Bound the tail `ℓ_x ∈ Ioc (L_sub B) M_top`:
  obtain ⟨hLs_pos, hLs_lo, hLs_hi⟩ := L_sub_bounds hB
  have htail_le :
      |(∑ ℓ_x ∈ Finset.Ioc (L_sub B) M_top,
          (ArithmeticFunction.moebius ℓ_x : ℝ) *
            ∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x'))| ≤
        (100000 * B) / ((Real.log B) ^ 2) := by
    have hpt : ∀ ℓ_x ∈ Finset.Ioc (L_sub B) M_top,
        |(ArithmeticFunction.moebius ℓ_x : ℝ) *
            ∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')| ≤
          (36864 * B * Real.log B) * ((1 : ℝ) / ((ℓ_x : ℝ) ^ 2)) := by
      intro ℓ_x hℓ
      have hℓ1 : 1 ≤ ℓ_x := by have := (Finset.mem_Ioc.mp hℓ).1; omega
      have hℓ_r : (0 : ℝ) < (ℓ_x : ℝ) := by exact_mod_cast hℓ1
      by_cases hle_X : ℓ_x ≤ X_hi
      · have hcard : ((xSublatSet ℓ_x).card : ℝ) ≤ (36 * ((X_lo : ℝ) ^ 2)) / ((ℓ_x : ℝ) ^ 2) := by
          let Q := X_hi / ℓ_x
          have hQ1 : 1 ≤ Q := Nat.div_pos hle_X hℓ1
          have hsub : xSublatSet ℓ_x ⊆ intBox2 Q := by
            intro x' hx'
            obtain ⟨_, _, _, hhi_r⟩ := Finset.mem_filter.mp hx'
            rw [realNorm2_smul_nonneg hℓ_r.le, realNorm2_intCast2] at hhi_r
            have hmul : ℓ_x * MaxNorm2 x' ≤ X_hi := by exact_mod_cast hhi_r
            exact mem_intBox2_iff.mpr ((Nat.le_div_iff_mul_le hℓ1).mpr (by rwa [mul_comm]))
          have hc_box : (intBox2 Q).card = (2 * Q + 1) * (2 * Q + 1) := by
            unfold intBox2; rw [Finset.card_product]
            have : (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).card = 2 * Q + 1 := by rw [Int.card_Icc]; omega
            rw [this]
          have h2Q1 : 2 * Q + 1 ≤ 3 * Q := by omega
          have hQ_r : (Q : ℝ) ≤ (2 * (X_lo : ℝ)) / (ℓ_x : ℝ) := by
            rw [le_div_iff₀ hℓ_r]
            have h1 : Q * ℓ_x ≤ 2 * X_lo := (Nat.div_mul_le_self X_hi ℓ_x).trans hX_hi
            exact_mod_cast h1
          calc ((xSublatSet ℓ_x).card : ℝ)
              ≤ ((intBox2 Q).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
            _ = (((2 * Q + 1) * (2 * Q + 1) : ℕ) : ℝ) := by rw [hc_box]
            _ ≤ (((3 * Q) * (3 * Q) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul h2Q1 h2Q1
            _ = 9 * ((Q : ℝ) ^ 2) := by push_cast; ring
            _ ≤ 9 * (((2 * (X_lo : ℝ)) / (ℓ_x : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_r 2) (by norm_num)
            _ = (36 * ((X_lo : ℝ) ^ 2)) / ((ℓ_x : ℝ) ^ 2) := by ring
        rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun x' hx' =>
          (hzSlice_bounds _ (Finset.mem_filter.mp hx').2.2.1.le).1)]
        calc |(ArithmeticFunction.moebius ℓ_x : ℝ)| *
                ∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')
            ≤ 1 * ∑ _x' ∈ xSublatSet ℓ_x, ((1024 * B * Real.log B) / ((X_lo : ℝ) ^ 2)) :=
              mul_le_mul (abs_moebius_cast_le_one ℓ_x)
                (Finset.sum_le_sum fun x' hx' =>
                  (hzSlice_bounds _ (Finset.mem_filter.mp hx').2.2.1.le).2)
                (Finset.sum_nonneg fun x' hx' =>
                  (hzSlice_bounds _ (Finset.mem_filter.mp hx').2.2.1.le).1) zero_le_one
          _ = ((xSublatSet ℓ_x).card : ℝ) * ((1024 * B * Real.log B) / ((X_lo : ℝ) ^ 2)) := by
              rw [one_mul, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((36 * ((X_lo : ℝ) ^ 2)) / ((ℓ_x : ℝ) ^ 2)) *
                ((1024 * B * Real.log B) / ((X_lo : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (36864 * B * Real.log B) * ((1 : ℝ) / ((ℓ_x : ℝ) ^ 2)) := by
              field_simp [hX_pos.ne', hℓ_r.ne']; ring
      · rw [hxSublat_empty ℓ_x (not_le.mp hle_X), Finset.sum_empty, mul_zero, abs_zero]
        positivity
    calc |(∑ ℓ_x ∈ Finset.Ioc (L_sub B) M_top,
            (ArithmeticFunction.moebius ℓ_x : ℝ) *
              ∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x'))|
        ≤ ∑ ℓ_x ∈ Finset.Ioc (L_sub B) M_top,
            (36864 * B * Real.log B) * ((1 : ℝ) / ((ℓ_x : ℝ) ^ 2)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
      _ = (36864 * B * Real.log B) *
            ∑ ℓ_x ∈ Finset.Ioc (L_sub B) M_top, (1 : ℝ) / ((ℓ_x : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ (36864 * B * Real.log B) * (1 / (L_sub B : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le hLs_pos) (by positivity)
      _ ≤ (36864 * B * Real.log B) * (1 / (((Real.log B) ^ 80) / 2)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left zero_le_one (div_pos (pow_pos hL_pos 80) zero_lt_two) hLs_lo)
            (by positivity)
      _ = (73728 * B) / ((Real.log B) ^ 79) := by
          have h80 : (Real.log B) ^ 80 = (Real.log B) ^ 79 * Real.log B := by rw [← pow_succ]
          rw [h80]
          have h79_ne : (Real.log B) ^ 79 ≠ 0 := pow_ne_zero 79 hL_pos.ne'
          generalize (Real.log B) ^ 79 = a at h79_ne ⊢
          field_simp [h79_ne, hL_pos.ne']; ring
      _ ≤ (100000 * B) / ((Real.log B) ^ 2) :=
          div_le_div₀ (by positivity) (by linarith)
            (pow_pos hL_pos 2) (pow_le_pow_right₀ (by linarith) (by omega))
  -- Bound the head `1 ≤ ℓ_x ≤ L_sub B` by swapping `∑ x'` with `∫_{ζ ∈ contHalfPlaneAnnulus Z_lo Z_hi}`.
  obtain ⟨u_bas, u_det, u_pos, u_le2w, u_coerc⟩ := unitSublatticeBasis_props
  obtain ⟨hZann_fin, hZann_vol⟩ := volume_contHalfPlaneAnnulus_ne_top_and_le Z_lo Z_hi
  have hZann_meas := measurableSet_contHalfPlaneAnnulus Z_lo Z_hi
  have hhead_pt : ∀ ℓ_x ∈ Finset.Icc 1 (L_sub B),
      |(∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')) -
          (1 / ((ℓ_x : ℝ) ^ 2)) * contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut| ≤
        (2560000 * B) / (((ℓ_x : ℝ) ^ 2) * ((Real.log B) ^ 2)) := by
    intro ℓ_x hℓ
    obtain ⟨hℓ1, hℓ_hi⟩ := Finset.mem_Icc.mp hℓ
    have hℓ_r : (0 : ℝ) < (ℓ_x : ℝ) := by exact_mod_cast hℓ1
    let g_term (x' : ℤ × ℤ) (ζ : ℝ × ℝ) : ℝ :=
      if ((ℓ_x : ℝ) • intCast2 x') ∈ contXSliceSet X_lo X_hi S_cut ζ ∧
          (1 : ℤ) ∣ F1Int (1, 0) x' then
        normShavedYArea B (Nat.floor B : ℝ)
          (hypScaleE E₀ c_inv ((ℓ_x : ℝ) • intCast2 x') ζ) ((ℓ_x : ℝ) • intCast2 x') ζ
      else 0
    have hg_int : ∀ x' ∈ intBox2 X_hi,
        IntegrableOn (g_term x') (contHalfPlaneAnnulus Z_lo Z_hi) volume := by
      intro x' _
      set ξ := (ℓ_x : ℝ) • intCast2 x'
      let S_ζ : Set (ℝ × ℝ) := { ζ | ξ ∈ contXSliceSet X_lo X_hi S_cut ζ ∧ (1 : ℤ) ∣ F1Int (1, 0) x' }
      have hS_meas : MeasurableSet S_ζ := by
        have hsq_cont : Continuous (fun ζ : ℝ × ℝ => |sQuadReal ζ ξ|) := by
          unfold sQuadReal
          exact ((continuous_snd.mul continuous_const).sub
            (continuous_fst.mul continuous_const)).abs
        exact ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
          ((MeasurableSet.const _).inter (isClosed_le continuous_const hsq_cont).measurableSet))).inter
          (MeasurableSet.const _)
      have hfeq : g_term x' = S_ζ.indicator (fun ζ =>
          normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ) := by
        ext ζ; dsimp [g_term, S_ζ, Set.indicator]; split_ifs <;> rfl
      have hf_meas : Measurable (fun ζ : ℝ × ℝ =>
          normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ) :=
        (measurable_normShavedYArea B (Nat.floor B : ℝ)).comp
          (((measurable_hypScaleE E₀ c_inv).comp (measurable_const.prodMk measurable_id)).prodMk
            (measurable_const.prodMk measurable_id))
      refine Integrable.mono' (integrableOn_const (hs := hZann_fin) (C := M_sup))
        (by rw [hfeq]; exact (hf_meas.indicator hS_meas).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hZann_meas] with ζ ⟨_, hζ_lo, _⟩
      rw [Real.norm_eq_abs]
      dsimp [g_term]
      split_ifs with hc
      · rw [abs_of_nonneg (normShavedYArea_nonneg _ _ _ _ _)]
        have hξ_ge : (X_lo : ℝ) ≤ realNorm2 ξ := hc.1.2.1.le
        have hξ1 : 1 ≤ realNorm2 ξ := (by exact_mod_cast hX_ge1 : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ_ge
        have hζ2 : 2 ≤ realNorm2 ζ := (by exact_mod_cast hZ_ge2 : (2 : ℝ) ≤ (Z_lo : ℝ)).trans hζ_lo.le
        calc normShavedYArea B (Nat.floor B : ℝ) _ ξ ζ
            ≤ (64 * (Nat.floor B : ℝ) * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) :=
              normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ2
          _ ≤ M_sup :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (Nat.floor_le hB_pos.le) (by norm_num)) hL_pos.le)
                (by positivity)
                (mul_le_mul (pow_le_pow_left₀ (by positivity) hξ_ge 2)
                  (pow_le_pow_left₀ (by positivity) hζ_lo.le 2) (by positivity) (by positivity))
      · simp [hMsup_nn]
    have hsum_swap :
        (∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')) =
          ∫ ζ in contHalfPlaneAnnulus Z_lo Z_hi,
            ∑ x' ∈ (intBox2 X_hi).filter (fun x' =>
                ((ℓ_x : ℝ) • intCast2 x') ∈ contXSliceSet X_lo X_hi S_cut ζ ∧
                  (1 : ℤ) ∣ F1Int (1, 0) x'),
              normShavedYArea B (Nat.floor B : ℝ)
                (hypScaleE E₀ c_inv ((ℓ_x : ℝ) • intCast2 x') ζ) ((ℓ_x : ℝ) • intCast2 x') ζ := by
      have hext_x :
          (∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')) =
            ∑ x' ∈ intBox2 X_hi, ∫ ζ in contHalfPlaneAnnulus Z_lo Z_hi, g_term x' ζ := by
        have hsub_xbox : xSublatSet ℓ_x ⊆ intBox2 X_hi := Finset.filter_subset _ _
        rw [← Finset.sum_subset hsub_xbox]
        · refine Finset.sum_congr rfl fun x' hx' => ?_
          obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp hx'
          set ξ := (ℓ_x : ℝ) • intCast2 x'
          dsimp [zSliceInt]
          rw [← MeasureTheory.integral_indicator (measurableSet_contZSliceSet Z_lo Z_hi S_cut ξ),
              ← MeasureTheory.integral_indicator hZann_meas]
          refine congrArg (fun fn : ℝ × ℝ → ℝ => ∫ ζ, fn ζ) (funext fun ζ => ?_)
          by_cases hζ : ζ ∈ contHalfPlaneAnnulus Z_lo Z_hi
          · rw [Set.indicator_of_mem hζ]
            by_cases hs : S_cut ≤ |sQuadReal ζ ξ|
            · have hmemZ : ζ ∈ contZSliceSet Z_lo Z_hi S_cut ξ := ⟨hζ.1, hζ.2.1, hζ.2.2, hs⟩
              have hmemX : ((ℓ_x : ℝ) • intCast2 x') ∈ contXSliceSet X_lo X_hi S_cut ζ ∧
                  (1 : ℤ) ∣ F1Int (1, 0) x' := ⟨⟨h1, h2, h3, hs⟩, one_dvd _⟩
              rw [Set.indicator_of_mem hmemZ]; dsimp only [g_term]; rw [ite_eq_left_of_eq_true _ _ (eq_true hmemX)]
            · have hnZ : ζ ∉ contZSliceSet Z_lo Z_hi S_cut ξ := fun h => hs h.2.2.2
              have hnX : ¬ (((ℓ_x : ℝ) • intCast2 x') ∈ contXSliceSet X_lo X_hi S_cut ζ ∧
                  (1 : ℤ) ∣ F1Int (1, 0) x') := fun h => hs h.1.2.2.2
              rw [Set.indicator_of_notMem hnZ]; dsimp only [g_term]; rw [ite_eq_right_of_eq_false _ _ (eq_false hnX)]
          · rw [Set.indicator_of_notMem hζ]
            have hnZ : ζ ∉ contZSliceSet Z_lo Z_hi S_cut ξ :=
              fun h => hζ ⟨h.1, h.2.1, h.2.2.1⟩
            rw [Set.indicator_of_notMem hnZ]
        · intro x' hx_box hnot
          have hg0 : ∀ ζ : ℝ × ℝ, g_term x' ζ = 0 := by
            intro ζ; dsimp [g_term]; split_ifs with hc
            · exfalso; exact hnot (Finset.mem_filter.mpr ⟨hx_box, hc.1.1, hc.1.2.1, hc.1.2.2.1⟩)
            · rfl
          simp only [hg0, MeasureTheory.integral_zero]
      rw [hext_x, ← MeasureTheory.integral_finsetSum _ hg_int]
      refine MeasureTheory.setIntegral_congr_fun hZann_meas fun ζ _ => ?_
      rw [Finset.sum_filter]
    have hcont_int :
        IntegrableOn (fun ζ : ℝ × ℝ =>
          (1 / ((ℓ_x : ℝ) ^ 2)) *
            ∫ ξ in contXSliceSet X_lo X_hi S_cut ζ,
              normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ)
          (contHalfPlaneAnnulus Z_lo Z_hi) volume := by
      obtain ⟨hD_meas, hInt_prod⟩ :=
        integrable_indicator_contHypInt (X_hi := X_hi) (Z_hi := Z_hi) hB hX_ge1 hZ_ge2 E₀ c_inv S_cut
      let D_tot : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
        (contDyadXZBox X_lo X_hi Z_lo Z_hi) ∩ { p | S_cut ≤ |sQuadReal p.2 p.1| }
      have hint_symm := hInt_prod.integral_prod_right
      have heq_on : Set.EqOn
          (fun ζ : ℝ × ℝ => ∫ ξ : ℝ × ℝ,
            (D_tot.indicator (fun p =>
              normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2)) (ξ, ζ))
          (fun ζ : ℝ × ℝ =>
            ∫ ξ in contXSliceSet X_lo X_hi S_cut ζ,
              normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ)
          (contHalfPlaneAnnulus Z_lo Z_hi) := by
        intro ζ hζ
        dsimp only
        rw [← MeasureTheory.integral_indicator (measurableSet_contXSliceSet X_lo X_hi S_cut ζ)]
        refine congrArg (fun fn : ℝ × ℝ → ℝ => ∫ ξ, fn ξ) (funext fun ξ => ?_)
        have hiff : (ξ, ζ) ∈ D_tot ↔ ξ ∈ contXSliceSet X_lo X_hi S_cut ζ := by
          obtain ⟨h1, h2, h3⟩ := hζ
          simp only [D_tot, contDyadXZBox, contXSliceSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
          tauto
        by_cases hξ : ξ ∈ contXSliceSet X_lo X_hi S_cut ζ
        · rw [Set.indicator_of_mem (hiff.mpr hξ), Set.indicator_of_mem hξ]
        · rw [Set.indicator_of_notMem (mt hiff.mp hξ), Set.indicator_of_notMem hξ]
      exact (hint_symm.integrableOn.congr_fun heq_on hZann_meas).const_mul _
    have hsum_int :
        IntegrableOn (fun ζ : ℝ × ℝ =>
          ∑ x' ∈ (intBox2 X_hi).filter (fun x' =>
              ((ℓ_x : ℝ) • intCast2 x') ∈ contXSliceSet X_lo X_hi S_cut ζ ∧
                (1 : ℤ) ∣ F1Int (1, 0) x'),
            normShavedYArea B (Nat.floor B : ℝ)
              (hypScaleE E₀ c_inv ((ℓ_x : ℝ) • intCast2 x') ζ) ((ℓ_x : ℝ) • intCast2 x') ζ)
          (contHalfPlaneAnnulus Z_lo Z_hi) volume := by
      have heq_fn : (fun ζ : ℝ × ℝ =>
          ∑ x' ∈ (intBox2 X_hi).filter (fun x' =>
              ((ℓ_x : ℝ) • intCast2 x') ∈ contXSliceSet X_lo X_hi S_cut ζ ∧
                (1 : ℤ) ∣ F1Int (1, 0) x'),
            normShavedYArea B (Nat.floor B : ℝ)
              (hypScaleE E₀ c_inv ((ℓ_x : ℝ) • intCast2 x') ζ) ((ℓ_x : ℝ) • intCast2 x') ζ) =
          fun ζ => ∑ x' ∈ intBox2 X_hi, g_term x' ζ := by
        ext ζ; rw [Finset.sum_filter]
      rw [heq_fn]
      have hfn : IntegrableOn (∑ x' ∈ intBox2 X_hi, g_term x') (contHalfPlaneAnnulus Z_lo Z_hi) volume :=
        Finset.sum_induction _ (fun f => IntegrableOn f (contHalfPlaneAnnulus Z_lo Z_hi) volume)
          (fun _ _ h1 h2 => h1.add h2) integrableOn_zero hg_int
      have hfn_eq : (fun ζ : ℝ × ℝ => ∑ x' ∈ intBox2 X_hi, g_term x' ζ) = (∑ x' ∈ intBox2 X_hi, g_term x') := by
        ext ζ; simp [Finset.sum_apply]
      rwa [hfn_eq]
    have hwell_x : (1 / 2 : ℝ) * (ℓ_x : ℝ) *
        ((MaxNorm2 (1, 0) : ℝ) + (MaxNorm2 (0, 1) : ℝ)) ≤
        (X_lo : ℝ) / (512 * (Real.log B) ^ 11) := by
      have hm1 : MaxNorm2 (1, 0) = 1 := by simp [MaxNorm2]
      have hm2 : MaxNorm2 (0, 1) = 1 := by simp [MaxNorm2]
      rw [hm1, hm2]; push_cast
      have hX_L : 31 * ((Real.log B) ^ 100) ≤ (X_lo : ℝ) := by
        have hxc : 31 * ((Real.log B) ^ 100) ≤ (X_cut B : ℝ) := by
          unfold X_cut
          have hlt := Nat.lt_floor_add_one (32 * (Real.log B) ^ 100)
          have h1 : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith)
          linarith
        exact hxc.trans (by exact_mod_cast hX_cut)
      have hℓ_L : (ℓ_x : ℝ) ≤ (Real.log B) ^ 80 :=
        (by exact_mod_cast hℓ_hi : (ℓ_x : ℝ) ≤ (L_sub B : ℝ)).trans hLs_hi
      have h9 : (512 : ℝ) ≤ 31 * ((Real.log B) ^ 9) := by
        calc (512 : ℝ) ≤ 31 * (32 ^ 2) := by norm_num
          _ ≤ 31 * ((Real.log B) ^ 2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hL 2) (by norm_num)
          _ ≤ 31 * ((Real.log B) ^ 9) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by norm_num)
      rw [le_div_iff₀ (by positivity)]
      calc (1 / 2 : ℝ) * (ℓ_x : ℝ) * (1 + 1) * (512 * ((Real.log B) ^ 11))
          = 512 * (ℓ_x : ℝ) * ((Real.log B) ^ 11) := by ring
        _ ≤ 512 * ((Real.log B) ^ 80) * ((Real.log B) ^ 11) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_L (by norm_num)) (by positivity)
        _ = 512 * ((Real.log B) ^ 91) := by rw [mul_assoc, ← pow_add]
        _ ≤ (31 * ((Real.log B) ^ 9)) * ((Real.log B) ^ 91) :=
            mul_le_mul_of_nonneg_right h9 (by positivity)
        _ = 31 * ((Real.log B) ^ 100) := by rw [mul_assoc, ← pow_add]
        _ ≤ (X_lo : ℝ) := hX_L
    rw [hsum_swap, contHypInt_eq_iterated_x hB hX_ge1 hZ_ge2 E₀ c_inv S_cut,
        ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub hsum_int hcont_int]
    let C_err : ℝ := (160000 * (Nat.floor B : ℝ)) /
      ((1 : ℝ) * ((ℓ_x : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 2))
    have hZhi_r : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
    rw [← Real.norm_eq_abs]
    calc ‖∫ ζ in contHalfPlaneAnnulus Z_lo Z_hi,
            ((∑ x' ∈ (intBox2 X_hi).filter (fun x' =>
                ((ℓ_x : ℝ) • intCast2 x') ∈ contXSliceSet X_lo X_hi S_cut ζ ∧
                  (1 : ℤ) ∣ F1Int (1, 0) x'),
              normShavedYArea B (Nat.floor B : ℝ)
                (hypScaleE E₀ c_inv ((ℓ_x : ℝ) • intCast2 x') ζ) ((ℓ_x : ℝ) • intCast2 x') ζ) -
             (1 / ((ℓ_x : ℝ) ^ 2)) *
              ∫ ξ in contXSliceSet X_lo X_hi S_cut ζ,
                normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ)‖
        ≤ ∫ ζ in contHalfPlaneAnnulus Z_lo Z_hi,
            ‖(∑ x' ∈ (intBox2 X_hi).filter (fun x' =>
                ((ℓ_x : ℝ) • intCast2 x') ∈ contXSliceSet X_lo X_hi S_cut ζ ∧
                  (1 : ℤ) ∣ F1Int (1, 0) x'),
              normShavedYArea B (Nat.floor B : ℝ)
                (hypScaleE E₀ c_inv ((ℓ_x : ℝ) • intCast2 x') ζ) ((ℓ_x : ℝ) • intCast2 x') ζ) -
             (1 / ((ℓ_x : ℝ) ^ 2)) *
              ∫ ξ in contXSliceSet X_lo X_hi S_cut ζ,
                normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _ζ in contHalfPlaneAnnulus Z_lo Z_hi, C_err := by
          refine MeasureTheory.setIntegral_mono_on (hsum_int.sub hcont_int).norm
            (integrableOn_const (hs := hZann_fin)) hZann_meas fun ζ ⟨_, hζ_lo, hζ_hi⟩ => ?_
          rw [Real.norm_eq_abs]
          dsimp only [C_err]
          simpa only [Nat.cast_one, one_mul] using
            abs_xSublattice_sum_sub_integral_le hB hH_pos hH_hi hX_cut hX_le hX_hi hZ_cut hZ_hi
              hE₀_nn hc_nn hS_nn hE_ge1 hζ_lo.le hζ_hi (le_rfl : 1 ≤ 1) hℓ1
              u_bas u_det u_pos u_le2w u_coerc hwell_x
      _ = MeasureTheory.volume.real (contHalfPlaneAnnulus Z_lo Z_hi) * C_err := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ ≤ (16 * ((Z_lo : ℝ) ^ 2)) *
            ((160000 * B) / ((1 : ℝ) * ((ℓ_x : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 2))) :=
          mul_le_mul (hZann_vol.trans (by nlinarith [hZhi_r, hZ_pos]))
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Nat.floor_le hB_pos.le) (by norm_num)) (by positivity))
            (by dsimp [C_err]; positivity) (by positivity)
      _ = (2560000 * B) / (((ℓ_x : ℝ) ^ 2) * ((Real.log B) ^ 2)) := by
          field_simp [hZ_pos.ne', hℓ_r.ne', hL_pos.ne']; ring
  -- Bound `contHypInt ≤ 16384 B log B` for the `primLatConst` series tail `1 / L_sub B`:
  have hcont_le :
      0 ≤ contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut ∧
      contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut ≤ 16384 * B * Real.log B := by
    rw [contHypInt_eq_iterated_z hB hX_ge1 hZ_ge2 E₀ c_inv S_cut]
    obtain ⟨hXann_fin, hXann_vol⟩ := volume_contHalfPlaneAnnulus_ne_top_and_le X_lo X_hi
    have hXann_meas := measurableSet_contHalfPlaneAnnulus X_lo X_hi
    refine ⟨MeasureTheory.setIntegral_nonneg hXann_meas
      (fun ξ hξ => (hzSlice_bounds ξ hξ.2.1.le).1), ?_⟩
    obtain ⟨_, hInt_prod⟩ := integrable_indicator_contHypInt (X_hi := X_hi) (Z_hi := Z_hi) hB hX_ge1 hZ_ge2 E₀ c_inv S_cut
    let D_tot : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (contDyadXZBox X_lo X_hi Z_lo Z_hi) ∩ { p | S_cut ≤ |sQuadReal p.2 p.1| }
    have heq_on : Set.EqOn
        (fun ξ : ℝ × ℝ => ∫ ζ : ℝ × ℝ,
          (D_tot.indicator (fun p =>
            normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2)) (ξ, ζ))
        zSliceInt (contHalfPlaneAnnulus X_lo X_hi) := by
      intro ξ hξ
      dsimp [zSliceInt]
      rw [← MeasureTheory.integral_indicator (measurableSet_contZSliceSet Z_lo Z_hi S_cut ξ)]
      refine congrArg (fun fn : ℝ × ℝ → ℝ => ∫ ζ, fn ζ) (funext fun ζ => ?_)
      have hiff : (ξ, ζ) ∈ D_tot ↔ ζ ∈ contZSliceSet Z_lo Z_hi S_cut ξ := by
        obtain ⟨h1, h2, h3⟩ := hξ
        simp only [D_tot, contDyadXZBox, contZSliceSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
        tauto
      by_cases hζ : ζ ∈ contZSliceSet Z_lo Z_hi S_cut ξ
      · rw [Set.indicator_of_mem (hiff.mpr hζ), Set.indicator_of_mem hζ]
      · rw [Set.indicator_of_notMem (mt hiff.mp hζ), Set.indicator_of_notMem hζ]
    have hz_int : IntegrableOn zSliceInt (contHalfPlaneAnnulus X_lo X_hi) volume :=
      hInt_prod.integral_prod_left.integrableOn.congr_fun heq_on hXann_meas
    have hXhi_r : (X_hi : ℝ) ≤ 2 * (X_lo : ℝ) := by exact_mod_cast hX_hi
    calc (∫ ξ in contHalfPlaneAnnulus X_lo X_hi, zSliceInt ξ)
        ≤ ∫ _ξ in contHalfPlaneAnnulus X_lo X_hi, ((1024 * B * Real.log B) / ((X_lo : ℝ) ^ 2)) :=
          MeasureTheory.setIntegral_mono_on hz_int (integrableOn_const (hs := hXann_fin))
            hXann_meas (fun ξ hξ => (hzSlice_bounds ξ hξ.2.1.le).2)
      _ = MeasureTheory.volume.real (contHalfPlaneAnnulus X_lo X_hi) *
            ((1024 * B * Real.log B) / ((X_lo : ℝ) ^ 2)) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ ≤ (16 * ((X_lo : ℝ) ^ 2)) * ((1024 * B * Real.log B) / ((X_lo : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (hXann_vol.trans (by nlinarith [hXhi_r, hX_pos])) (by positivity)
      _ = 16384 * B * Real.log B := by field_simp [hX_pos.ne']; ring
  have hhead_le :
      |(∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
          (ArithmeticFunction.moebius ℓ_x : ℝ) *
            ∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')) -
        (∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
          (ArithmeticFunction.moebius ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)) *
          contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut| ≤
        (5120000 * B) / ((Real.log B) ^ 2) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc |∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
            ((ArithmeticFunction.moebius ℓ_x : ℝ) *
              (∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')) -
             ((ArithmeticFunction.moebius ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)) *
              contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut)|
        ≤ ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
            |(ArithmeticFunction.moebius ℓ_x : ℝ)| *
              |(∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')) -
                (1 / ((ℓ_x : ℝ) ^ 2)) * contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ_x _ => ?_)
          have : (ArithmeticFunction.moebius ℓ_x : ℝ) *
              (∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')) -
             ((ArithmeticFunction.moebius ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)) *
              contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut =
            (ArithmeticFunction.moebius ℓ_x : ℝ) *
              ((∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')) -
                (1 / ((ℓ_x : ℝ) ^ 2)) * contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut) := by ring
          rw [this, abs_mul]
      _ ≤ ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
            1 * ((2560000 * B) / (((ℓ_x : ℝ) ^ 2) * ((Real.log B) ^ 2))) :=
          Finset.sum_le_sum fun ℓ_x hℓ =>
            mul_le_mul (abs_moebius_cast_le_one ℓ_x) (hhead_pt ℓ_x hℓ) (abs_nonneg _) zero_le_one
      _ = ((2560000 * B) / ((Real.log B) ^ 2)) *
            ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B), (1 : ℝ) / ((ℓ_x : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ_x _ => by ring
      _ ≤ ((2560000 * B) / ((Real.log B) ^ 2)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two (L_sub B)) (by positivity)
      _ = (5120000 * B) / ((Real.log B) ^ 2) := by ring
  have hprim_tail :
      |((∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
          (ArithmeticFunction.moebius ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)) - primLatConst) *
        contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut| ≤
        (100000 * B) / ((Real.log B) ^ 2) := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg hcont_le.1]
    calc |primLatConst - ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
            (ArithmeticFunction.moebius ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)| *
            contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut
        ≤ (1 / (L_sub B : ℝ)) * (16384 * B * Real.log B) :=
          mul_le_mul (abs_primLatConst_sub_sum_le hLs_pos) hcont_le.2 hcont_le.1 (by positivity)
      _ ≤ (1 / (((Real.log B) ^ 80) / 2)) * (16384 * B * Real.log B) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left zero_le_one (div_pos (pow_pos hL_pos 80) zero_lt_two) hLs_lo)
            (by positivity)
      _ = (32768 * B) / ((Real.log B) ^ 79) := by
          have h80 : (Real.log B) ^ 80 = (Real.log B) ^ 79 * Real.log B := by rw [← pow_succ]
          rw [h80]
          have h79_ne : (Real.log B) ^ 79 ≠ 0 := pow_ne_zero 79 hL_pos.ne'
          generalize (Real.log B) ^ 79 = a at h79_ne ⊢
          field_simp [h79_ne, hL_pos.ne']; ring
      _ ≤ (100000 * B) / ((Real.log B) ^ 2) :=
          div_le_div₀ (by positivity) (by linarith)
            (pow_pos hL_pos 2) (pow_le_pow_right₀ (by linarith) (by omega))
  rw [hxDisc_split]
  set H1 := ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
    (ArithmeticFunction.moebius ℓ_x : ℝ) *
      ∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')
  set T1 := ∑ ℓ_x ∈ Finset.Ioc (L_sub B) M_top,
    (ArithmeticFunction.moebius ℓ_x : ℝ) *
      ∑ x' ∈ xSublatSet ℓ_x, zSliceInt ((ℓ_x : ℝ) • intCast2 x')
  set S_prim := ∑ ℓ_x ∈ Finset.Icc 1 (L_sub B),
    (ArithmeticFunction.moebius ℓ_x : ℝ) / ((ℓ_x : ℝ) ^ 2)
  set C_int := contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut
  have hdecomp : (H1 + T1) - primLatConst * C_int =
      (H1 - S_prim * C_int) + ((S_prim - primLatConst) * C_int + T1) := by ring
  rw [hdecomp]
  calc |(H1 - S_prim * C_int) + ((S_prim - primLatConst) * C_int + T1)|
      ≤ |H1 - S_prim * C_int| + (|(S_prim - primLatConst) * C_int| + |T1|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ (5120000 * B) / ((Real.log B) ^ 2) +
          ((100000 * B) / ((Real.log B) ^ 2) + (100000 * B) / ((Real.log B) ^ 2)) :=
        add_le_add hhead_le (add_le_add hprim_tail htail_le)
    _ ≤ (6000000 * B) / ((Real.log B) ^ 2) := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- **Step R1-4**: Summing `D_z(M₀ * n) * xDiscZContTerm - xzLocalDensity (M₀ * n) * contHypInt`
over `1 ≤ n ≤ N_max ≤ hypNMax X_hi Z_hi M₀` gives `O(B / (M₀ * log B))`. -/
lemma abs_regime1_x_sum_sub_contHypInt_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_le : X_lo ≤ X_hi) (hX_hi : X_hi ≤ 2 * X_lo)
    (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₀ : 1 ≤ M₀) (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀)
    {E₀ c_inv S_cut : ℕ → ℝ}
    (hE₀_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ E₀ n)
    (hc_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ c_inv n)
    (hS_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ S_cut n)
    (hE_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ E₀ n + c_inv n * S_cut n) :
    |(∑ n ∈ Finset.Icc 1 N_max,
        (((primLatConst / ((M₀ * n : ℕ) : ℝ)) *
          ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
          xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) -
         xzLocalDensity (M₀ * n) *
          contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)))| ≤
      (60000000 * B) / ((M₀ : ℝ) * Real.log B) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  rcases eq_zero_or_pos N_max with rfl | hN_pos
  · simp; positivity
  · obtain ⟨hprim_nn, hprim_le2⟩ := primLatConst_bounds
    have hpt : ∀ n ∈ Finset.Icc 1 N_max,
        |(((primLatConst / ((M₀ * n : ℕ) : ℝ)) *
            ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
            xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) -
           xzLocalDensity (M₀ * n) *
            contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n))| ≤
          ((12000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) * ((1 : ℝ) / (n : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hmn_ne : M₀ * n ≠ 0 := (Nat.mul_pos hM₀ hn1).ne'
      have hdens_eq : xzLocalDensity (M₀ * n) =
          ((primLatConst / ((M₀ * n : ℕ) : ℝ)) *
            ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) * primLatConst := by
        unfold xzLocalDensity; simp only [hmn_ne, ↓reduceIte]; ring
      have hfac :
          ((primLatConst / ((M₀ * n : ℕ) : ℝ)) *
            ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
            xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) -
           xzLocalDensity (M₀ * n) *
            contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) =
          ((primLatConst / ((M₀ * n : ℕ) : ℝ)) *
            ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
            (xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) -
              primLatConst * contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)) := by
        rw [hdens_eq]; ring
      rw [hfac, abs_mul]
      have hprod_le1 : 0 ≤ (∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) ∧
          (∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) ≤ 1 := by
        refine ⟨Finset.prod_nonneg fun p _ => by positivity, ?_⟩
        refine Finset.induction_on (M₀ * n).primeFactors le_rfl fun p s hp ih => ?_
        rw [Finset.prod_insert hp]
        have hp1 : ((p : ℝ) / ((p : ℝ) + 1)) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        exact (mul_le_mul hp1 ih (Finset.prod_nonneg fun q _ => by positivity) zero_le_one).trans
          (by norm_num)
      have hDz_nn : 0 ≤ (primLatConst / ((M₀ * n : ℕ) : ℝ)) *
          ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1)) :=
        mul_nonneg (div_nonneg hprim_nn (Nat.cast_nonneg _)) hprod_le1.1
      have hDz_le : (primLatConst / ((M₀ * n : ℕ) : ℝ)) *
          ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1)) ≤
          2 / ((M₀ : ℝ) * (n : ℝ)) := by
        calc (primLatConst / ((M₀ * n : ℕ) : ℝ)) *
                ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))
            ≤ (2 / ((M₀ * n : ℕ) : ℝ)) * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right hprim_le2 (Nat.cast_nonneg _))
                hprod_le1.2 hprod_le1.1 (by positivity)
          _ = 2 / ((M₀ : ℝ) * (n : ℝ)) := by push_cast; ring
      rw [abs_of_nonneg hDz_nn]
      calc ((primLatConst / ((M₀ * n : ℕ) : ℝ)) *
              ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
              |xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) -
                primLatConst * contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)|
          ≤ (2 / ((M₀ : ℝ) * (n : ℝ))) * ((6000000 * B) / ((Real.log B) ^ 2)) :=
            mul_le_mul hDz_le
              (abs_xDiscZContTerm_sub_primLatConst_contHypInt_le hB hX_cut hX_le hX_hi
                hZ_cut hZ_hi (hE₀_nn n hn) (hc_nn n hn)
                (zero_le_one.trans (hS_ge1 n hn)) (hE_ge1 n hn))
              (abs_nonneg _) (by positivity)
        _ = ((12000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) * ((1 : ℝ) / (n : ℝ)) := by ring
    have hlogN : 1 + Real.log (N_max : ℝ) ≤ 5 * Real.log B := by
      have hN_hi : (N_max : ℝ) ≤ B ^ 4 := by
        have h1 : N_max ≤ 2 * X_hi ^ 2 * Z_hi := by
          refine hN_max.trans ?_
          unfold hypNMax
          exact (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
        have hB1 : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
        have hXr : (X_hi : ℝ) ≤ B := (by exact_mod_cast hX_B : (X_hi : ℝ) ≤ (Nat.floor B : ℝ)).trans
          (Nat.floor_le hB_pos.le)
        have hZr : (Z_hi : ℝ) ≤ B := (by exact_mod_cast hZ_B : (Z_hi : ℝ) ≤ (Nat.floor B : ℝ)).trans
          (Nat.floor_le hB_pos.le)
        have h2B : (2 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
        calc (N_max : ℝ) ≤ ((2 * X_hi ^ 2 * Z_hi : ℕ) : ℝ) := by exact_mod_cast h1
          _ = 2 * ((X_hi : ℝ) ^ 2) * (Z_hi : ℝ) := by push_cast; ring
          _ ≤ B * (B ^ 2) * B :=
              mul_le_mul (mul_le_mul h2B (pow_le_pow_left₀ (Nat.cast_nonneg _) hXr 2)
                (by positivity) hB_pos.le) hZr (Nat.cast_nonneg _) (by positivity)
          _ = B ^ 4 := by ring
      have hlog_le : Real.log (N_max : ℝ) ≤ 4 * Real.log B := by
        calc Real.log (N_max : ℝ) ≤ Real.log (B ^ 4) :=
              Real.log_le_log (by exact_mod_cast hN_pos) hN_hi
          _ = 4 * Real.log B := by rw [Real.log_pow]; norm_num
      linarith
    calc |(∑ n ∈ Finset.Icc 1 N_max,
            (((primLatConst / ((M₀ * n : ℕ) : ℝ)) *
              ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
              xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) -
             xzLocalDensity (M₀ * n) *
              contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)))|
        ≤ ∑ n ∈ Finset.Icc 1 N_max,
            ((12000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) * ((1 : ℝ) / (n : ℝ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
      _ = ((12000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) *
            ∑ n ∈ Finset.Icc 1 N_max, (1 : ℝ) / (n : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ ((12000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) * (5 * Real.log B) :=
          mul_le_mul_of_nonneg_left ((sum_inv_Icc_le_one_add_log hN_pos).trans hlogN) (by positivity)
      _ = (60000000 * B) / ((M₀ : ℝ) * Real.log B) := by
          field_simp [hM₀_pos.ne', hL_pos.ne']; ring


/-! ### Subsection 2.2: Step R1-3 (`z`-Head Sublattice-to-Slice) & Full Regime 1 Assembly -/

private lemma pow_add_eq {a : ℝ} {m n k : ℕ} (h : m + n = k) :
    a ^ m * a ^ n = a ^ k := by
  subst h; exact (pow_add a m n).symm

private lemma pow_mul_eq {a : ℝ} {m n k : ℕ} (h : m * n = k) :
    (a ^ m) ^ n = a ^ k := by
  subst h; exact (pow_mul a m n).symm

private def zSublatXSlice (B : ℝ) (Z_lo Z_hi m' ℓ_z : ℕ) (E₀ c_inv S_cut : ℝ) (x : ℤ × ℤ) : ℝ :=
  ∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
      ((ℓ_z : ℝ) • intCast2 z') ∈ contZSliceSet Z_lo Z_hi S_cut (intCast2 x) ∧
        (m' : ℤ) ∣ F1Int (x.1 ^ 2, x.2 ^ 2) z'),
    normShavedYArea B (Nat.floor B : ℝ)
      (hypScaleE E₀ c_inv (intCast2 x) ((ℓ_z : ℝ) • intCast2 z'))
      (intCast2 x) ((ℓ_z : ℝ) • intCast2 z')

private def zContXSlice (B : ℝ) (Z_lo Z_hi : ℕ) (E₀ c_inv S_cut : ℝ) (x : ℤ × ℤ) : ℝ :=
  ∫ ζ in contZSliceSet Z_lo Z_hi S_cut (intCast2 x),
    normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv (intCast2 x) ζ) (intCast2 x) ζ

private lemma zContXSlice_bounds {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo Z_lo Z_hi : ℕ} (hX_ge1 : 1 ≤ X_lo) (hZ_ge2 : 2 ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    (E₀ c_inv S_cut : ℝ) {x : ℤ × ℤ} (hx_lo : X_lo ≤ MaxNorm2 x) :
    0 ≤ zContXSlice B Z_lo Z_hi E₀ c_inv S_cut x ∧
    zContXSlice B Z_lo Z_hi E₀ c_inv S_cut x ≤
      (1024 * B * Real.log B) / ((X_lo : ℝ) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_ge1
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
  have hH_pos : 0 < (Nat.floor B : ℝ) := by
    have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
    exact_mod_cast Nat.floor_pos.mpr this
  have hH_hi : (Nat.floor B : ℝ) ≤ 2 * B := (Nat.floor_le hB_pos.le).trans (by linarith)
  set ξ := intCast2 x
  have hξ_ge : (X_lo : ℝ) ≤ realNorm2 ξ := by
    dsimp [ξ]; rw [realNorm2_intCast2]; exact_mod_cast hx_lo
  have hξ1 : 1 ≤ realNorm2 ξ := (by exact_mod_cast hX_ge1 : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ_ge
  let M_sup : ℝ := (64 * B * Real.log B) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
  refine ⟨MeasureTheory.setIntegral_nonneg (measurableSet_contZSliceSet Z_lo Z_hi S_cut ξ)
    (fun _ _ => normShavedYArea_nonneg _ _ _ _ _), ?_⟩
  have hsub_ann : contZSliceSet Z_lo Z_hi S_cut ξ ⊆ contHalfPlaneAnnulus Z_lo Z_hi :=
    fun _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩
  obtain ⟨hann_fin, hann_vol⟩ := volume_contHalfPlaneAnnulus_ne_top_and_le Z_lo Z_hi
  have hslice_fin : volume (contZSliceSet Z_lo Z_hi S_cut ξ) ≠ ⊤ :=
    ne_top_of_le_ne_top hann_fin (measure_mono hsub_ann)
  have hpt : ∀ ζ ∈ contZSliceSet Z_lo Z_hi S_cut ξ,
      normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ ≤ M_sup := by
    intro ζ ⟨_, hζ_lo, _, _⟩
    have hζ2 : 2 ≤ realNorm2 ζ := (by exact_mod_cast hZ_ge2 : (2 : ℝ) ≤ (Z_lo : ℝ)).trans hζ_lo.le
    calc normShavedYArea B (Nat.floor B : ℝ) _ ξ ζ
        ≤ (64 * (Nat.floor B : ℝ) * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) :=
          normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ2
      _ ≤ M_sup :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Nat.floor_le hB_pos.le) (by norm_num)) hL_pos.le)
            (by positivity)
            (mul_le_mul (pow_le_pow_left₀ (by positivity) hξ_ge 2)
              (pow_le_pow_left₀ (by positivity) hζ_lo.le 2) (by positivity) (by positivity))
  have hf_meas : Measurable (fun ζ : ℝ × ℝ =>
      normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ) :=
    (measurable_normShavedYArea B (Nat.floor B : ℝ)).comp
      (((measurable_hypScaleE E₀ c_inv).comp (measurable_const.prodMk measurable_id)).prodMk
        (measurable_const.prodMk measurable_id))
  have hInt : IntegrableOn (fun ζ : ℝ × ℝ =>
      normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ)
      (contZSliceSet Z_lo Z_hi S_cut ξ) volume := by
    refine Integrable.mono' (integrableOn_const (hs := hslice_fin) (C := M_sup))
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_contZSliceSet Z_lo Z_hi S_cut ξ)] with ζ hζ
    rw [Real.norm_eq_abs, abs_of_nonneg (normShavedYArea_nonneg _ _ _ _ _)]
    exact hpt ζ hζ
  have hZhi_r : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
  unfold zContXSlice
  calc (∫ ζ in contZSliceSet Z_lo Z_hi S_cut ξ,
          normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ)
      ≤ ∫ _ζ in contZSliceSet Z_lo Z_hi S_cut ξ, M_sup :=
        MeasureTheory.setIntegral_mono_on hInt (integrableOn_const (hs := hslice_fin))
          (measurableSet_contZSliceSet Z_lo Z_hi S_cut ξ) hpt
    _ = MeasureTheory.volume.real (contZSliceSet Z_lo Z_hi S_cut ξ) * M_sup := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    _ ≤ (16 * ((Z_lo : ℝ) ^ 2)) * M_sup :=
        mul_le_mul_of_nonneg_right
          (((MeasureTheory.measureReal_mono hsub_ann hann_fin).trans hann_vol).trans
            (by nlinarith [hZhi_r, hZ_pos]))
          (by dsimp [M_sup]; positivity)
    _ = (1024 * B * Real.log B) / ((X_lo : ℝ) ^ 2) := by
        dsimp [M_sup]; field_simp [hX_pos.ne', hZ_pos.ne']; ring

/-- **Step R1-3a**: Completing the `ℓ_z` Möbius series `∑_{ℓ_z = 1}^{L_sub B} μ(ℓ_z) / (m' ℓ_z²)`
to `D_z(M₀ * n)` across `1 ≤ n ≤ N_max` contributes `O(B / (log B)⁶)`. -/
private lemma abs_regime1_moebius_series_tail_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo) (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₀ : 1 ≤ M₀) (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀)
    (E₀ c_inv S_cut : ℕ → ℝ) :
    |(∑ n ∈ Finset.Icc 1 N_max,
        ((∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
            (ArithmeticFunction.moebius ℓ_z : ℝ) /
              ((((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z : ℕ) : ℝ) * ((ℓ_z : ℝ) ^ 2))) -
          ((primLatConst / ((M₀ * n : ℕ) : ℝ)) *
            ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1)))) *
          xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n))| ≤
      (10000000 * B) / ((Real.log B) ^ 6) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  rcases eq_zero_or_pos N_max with rfl | hN_pos
  · simp; positivity
  · have hX_ge1 : 1 ≤ X_lo := by
      refine le_trans ?_ hX_cut; unfold X_cut
      exact Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith); linarith)
    have hZ_ge2 : 2 ≤ Z_lo := by
      refine le_trans ?_ hZ_cut; unfold Z_cut
      exact Nat.le_floor (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); push_cast; linarith)
    have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_ge1
    obtain ⟨hLs_pos, hLs_lo, _⟩ := L_sub_bounds hB
    have hcard_X : ((canonAnnulusFinset X_lo X_hi).card : ℝ) ≤ 25 * ((X_lo : ℝ) ^ 2) := by
      have h1 : (canonAnnulusFinset X_lo X_hi).card ≤ (intBox2 X_hi).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (intBox2 X_hi).card = (2 * X_hi + 1) * (2 * X_hi + 1) := by
        unfold intBox2; rw [Finset.card_product]
        have : (Finset.Icc (-(X_hi : ℤ)) (X_hi : ℤ)).card = 2 * X_hi + 1 := by rw [Int.card_Icc]; omega
        rw [this]
      have h3 : 2 * X_hi + 1 ≤ 5 * X_lo := by omega
      exact_mod_cast (h2 ▸ h1).trans ((Nat.mul_le_mul h3 h3).trans_eq (by ring))
    have hxDisc_le : ∀ n : ℕ,
        0 ≤ xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) ∧
        xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) ≤
          25600 * B * Real.log B := by
      intro n
      unfold xDiscZContTerm
      change 0 ≤ ∑ x ∈ canonAnnulusFinset X_lo X_hi, zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x ∧ _
      refine ⟨Finset.sum_nonneg fun x hx =>
        (zContXSlice_bounds hB hX_ge1 hZ_ge2 hZ_hi _ _ _ (Finset.mem_filter.mp hx).2.2.1.le).1, ?_⟩
      calc (∑ x ∈ canonAnnulusFinset X_lo X_hi,
              zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x)
          ≤ ∑ _x ∈ canonAnnulusFinset X_lo X_hi, ((1024 * B * Real.log B) / ((X_lo : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun x hx =>
              (zContXSlice_bounds hB hX_ge1 hZ_ge2 hZ_hi _ _ _ (Finset.mem_filter.mp hx).2.2.1.le).2
        _ = ((canonAnnulusFinset X_lo X_hi).card : ℝ) *
              ((1024 * B * Real.log B) / ((X_lo : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (25 * ((X_lo : ℝ) ^ 2)) * ((1024 * B * Real.log B) / ((X_lo : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcard_X (by positivity)
        _ = 25600 * B * Real.log B := by field_simp [hX_pos.ne']; ring
    have hM₀_tau : (M₀.divisors.card : ℝ) ≤ (M₀ : ℝ) := by
      have hsub : M₀.divisors ⊆ Finset.Icc 1 M₀ := fun d hd => by
        have hdv := (Nat.mem_divisors.mp hd).1
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdv hM₀, Nat.le_of_dvd hM₀ hdv⟩
      have hcard : M₀.divisors.card ≤ M₀ := (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
      exact_mod_cast hcard
    have hpt : ∀ n ∈ Finset.Icc 1 N_max,
        |(((∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
              (ArithmeticFunction.moebius ℓ_z : ℝ) /
                ((((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z : ℕ) : ℝ) * ((ℓ_z : ℝ) ^ 2))) -
            ((primLatConst / ((M₀ * n : ℕ) : ℝ)) *
              ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1)))) *
            xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n))| ≤
          ((51200 * B * Real.log B) / (L_sub B : ℝ)) *
            (((n.divisors.card : ℕ) : ℝ) / (n : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (hxDisc_le n).1]
      have hser := abs_tsum_moebius_div_quot_gcd_sq_sub_sum_le (Nat.mul_pos hM₀ hn1) hLs_pos
      have htau_div :
          (2 * (((M₀ * n).divisors.card : ℕ) : ℝ)) / (((M₀ * n : ℕ) : ℝ) * (L_sub B : ℝ)) ≤
            (2 / (L_sub B : ℝ)) * (((n.divisors.card : ℕ) : ℝ) / (n : ℝ)) := by
        have hmul_tau : (((M₀ * n).divisors.card : ℕ) : ℝ) ≤ (M₀ : ℝ) * ((n.divisors.card : ℕ) : ℝ) := by
          calc (((M₀ * n).divisors.card : ℕ) : ℝ)
              ≤ ((M₀.divisors.card : ℕ) : ℝ) * ((n.divisors.card : ℕ) : ℝ) := by
                exact_mod_cast divisors_card_mul_le M₀ n
            _ ≤ (M₀ : ℝ) * ((n.divisors.card : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hM₀_tau (Nat.cast_nonneg _)
        calc (2 * (((M₀ * n).divisors.card : ℕ) : ℝ)) / (((M₀ * n : ℕ) : ℝ) * (L_sub B : ℝ))
            ≤ (2 * ((M₀ : ℝ) * ((n.divisors.card : ℕ) : ℝ))) /
                (((M₀ : ℝ) * (n : ℝ)) * (L_sub B : ℝ)) := by
              push_cast
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = (2 / (L_sub B : ℝ)) * (((n.divisors.card : ℕ) : ℝ) / (n : ℝ)) := by
              field_simp [hM₀_pos.ne', hn_pos.ne']
      calc |_ - _| * xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)
          ≤ ((2 / (L_sub B : ℝ)) * (((n.divisors.card : ℕ) : ℝ) / (n : ℝ))) *
              (25600 * B * Real.log B) :=
            mul_le_mul (hser.trans htau_div) (hxDisc_le n).2 (hxDisc_le n).1 (by positivity)
        _ = ((51200 * B * Real.log B) / (L_sub B : ℝ)) *
              (((n.divisors.card : ℕ) : ℝ) / (n : ℝ)) := by ring
    have hlogN : 1 + Real.log (N_max : ℝ) ≤ 5 * Real.log B := by
      have h1 : N_max ≤ 2 * X_hi ^ 2 * Z_hi :=
        hN_max.trans ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _))
      have hXr : (X_hi : ℝ) ≤ B := (by exact_mod_cast hX_B : (X_hi : ℝ) ≤ (Nat.floor B : ℝ)).trans
        (Nat.floor_le hB_pos.le)
      have hZr : (Z_hi : ℝ) ≤ B := (by exact_mod_cast hZ_B : (Z_hi : ℝ) ≤ (Nat.floor B : ℝ)).trans
        (Nat.floor_le hB_pos.le)
      have h2B : (2 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
      have hN_hi : (N_max : ℝ) ≤ B ^ 4 := by
        calc (N_max : ℝ) ≤ ((2 * X_hi ^ 2 * Z_hi : ℕ) : ℝ) := by exact_mod_cast h1
          _ = 2 * ((X_hi : ℝ) ^ 2) * (Z_hi : ℝ) := by push_cast; ring
          _ ≤ B * (B ^ 2) * B :=
              mul_le_mul (mul_le_mul h2B (pow_le_pow_left₀ (Nat.cast_nonneg _) hXr 2)
                (by positivity) hB_pos.le) hZr (Nat.cast_nonneg _) (by positivity)
          _ = B ^ 4 := by ring
      have hlog_le : Real.log (N_max : ℝ) ≤ 4 * Real.log B := by
        calc Real.log (N_max : ℝ) ≤ Real.log (B ^ 4) :=
              Real.log_le_log (by exact_mod_cast hN_pos) hN_hi
          _ = 4 * Real.log B := by rw [Real.log_pow]; norm_num
      linarith
    calc |(∑ n ∈ Finset.Icc 1 N_max, _)|
        ≤ ∑ n ∈ Finset.Icc 1 N_max,
            ((51200 * B * Real.log B) / (L_sub B : ℝ)) *
              (((n.divisors.card : ℕ) : ℝ) / (n : ℝ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
      _ = ((51200 * B * Real.log B) / (L_sub B : ℝ)) *
            ∑ n ∈ Finset.Icc 1 N_max, ((n.divisors.card : ℕ) : ℝ) / (n : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ ((51200 * B * Real.log B) / (((Real.log B) ^ 80) / 2)) * ((5 * Real.log B) ^ 2) :=
          mul_le_mul
            (div_le_div_of_nonneg_left (by positivity) (div_pos (pow_pos hL_pos 80) zero_lt_two) hLs_lo)
            ((sum_divisors_card_div_Icc_le hN_pos).trans
              (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hN_pos))) hlogN 2))
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (2560000 * B) / ((Real.log B) ^ 77) := by
          have h80 : (Real.log B) ^ 80 = (Real.log B) ^ 77 * ((Real.log B) ^ 3) :=
            (pow_add_eq (by omega)).symm
          rw [h80]
          have h77_ne : (Real.log B) ^ 77 ≠ 0 := pow_ne_zero 77 hL_pos.ne'
          generalize (Real.log B) ^ 77 = a at h77_ne ⊢
          field_simp [h77_ne, hL_pos.ne']; ring
      _ ≤ (10000000 * B) / ((Real.log B) ^ 6) :=
          div_le_div₀ (by positivity) (by linarith)
            (pow_pos hL_pos 6) (pow_le_pow_right₀ (by linarith) (by omega))

/-- Deterministic Gauss-reduced sublattice basis selector for `(v, m')`. -/
private def canonGaussBasis (v : ℤ × ℤ) (m' : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  if h : Int.gcd v.1 v.2 = 1 ∧ 1 ≤ m' then
    let hex := exists_gaussReducedBasis h.1 h.2
    (hex.choose, hex.choose_spec.choose)
  else ((1, 0), (0, 1))

private lemma canonGaussBasis_spec (v : ℤ × ℤ) (hv : Int.gcd v.1 v.2 = 1)
    {m' : ℕ} (hm' : 1 ≤ m') :
    let uw := canonGaussBasis v m'
    IsSublatticeBasis v m' uw.1 uw.2 ∧
    F1Int uw.1 uw.2 = (m' : ℤ) ∧
    ((m' : ℤ) ∣ F1Int v uw.1) ∧
    1 ≤ MaxNorm2 uw.1 ∧
    (MaxNorm2 uw.1 : ℝ) ≤ Real.sqrt (2 * (m' : ℝ)) ∧
    (MaxNorm2 uw.1 : ℝ) ≤ 2 * (MaxNorm2 uw.2 : ℝ) ∧
    (1 / 2 : ℝ) * (MaxNorm2 uw.1 : ℝ) * (MaxNorm2 uw.2 : ℝ) ≤ (m' : ℝ) ∧
    (MaxNorm2 uw.1 : ℝ) * (MaxNorm2 uw.2 : ℝ) ≤ 2 * (m' : ℝ) ∧
    (∀ a b : ℝ,
      (1 / 2 : ℝ) * max (|a| * (MaxNorm2 uw.1 : ℝ)) (|b| * (MaxNorm2 uw.2 : ℝ)) ≤
        realNorm2 (shearLin (uw.1.1 : ℝ) (uw.1.2 : ℝ) (uw.2.1 : ℝ) (uw.2.2 : ℝ) (a, b))) := by
  have hc : Int.gcd v.1 v.2 = 1 ∧ 1 ≤ m' := ⟨hv, hm'⟩
  dsimp only [canonGaussBasis]
  rw [dite_eq_left_of_eq_true (eq_true hc)]
  exact (exists_gaussReducedBasis hc.1 hc.2).choose_spec.choose_spec

private def isWellZBasis (B : ℝ) (Z_lo ℓ_z : ℕ) (v : ℤ × ℤ) (m' : ℕ) : Prop :=
  let uw := canonGaussBasis v m'
  (1 / 2 : ℝ) * (ℓ_z : ℝ) * ((MaxNorm2 uw.1 : ℝ) + (MaxNorm2 uw.2 : ℝ)) ≤
    (Z_lo : ℝ) / (512 * (Real.log B) ^ 6)

private lemma gcd_sq_pair_eq_one {x : ℤ × ℤ} (hcan : IsCanon2 x) :
    Int.gcd (x.1 ^ 2) (x.2 ^ 2) = 1 := by
  have hcop : Nat.Coprime x.1.natAbs x.2.natAbs := hcan.1
  have hcop2 : Nat.Coprime (x.1.natAbs ^ 2) (x.2.natAbs ^ 2) := hcop.pow 2 2
  simpa only [Int.gcd, Int.natAbs_pow] using hcop2

private lemma canonGaussBasis_sq_spec {x : ℤ × ℤ} (hcan : IsCanon2 x)
    {m' : ℕ} (hm' : 1 ≤ m') :
    let uw := canonGaussBasis (x.1 ^ 2, x.2 ^ 2) m'
    IsSublatticeBasis (x.1 ^ 2, x.2 ^ 2) m' uw.1 uw.2 ∧
    F1Int uw.1 uw.2 = (m' : ℤ) ∧
    ((m' : ℤ) ∣ F1Int (x.1 ^ 2, x.2 ^ 2) uw.1) ∧
    1 ≤ MaxNorm2 uw.1 ∧
    (MaxNorm2 uw.1 : ℝ) ≤ Real.sqrt (2 * (m' : ℝ)) ∧
    (MaxNorm2 uw.1 : ℝ) ≤ 2 * (MaxNorm2 uw.2 : ℝ) ∧
    (1 / 2 : ℝ) * (MaxNorm2 uw.1 : ℝ) * (MaxNorm2 uw.2 : ℝ) ≤ (m' : ℝ) ∧
    (MaxNorm2 uw.1 : ℝ) * (MaxNorm2 uw.2 : ℝ) ≤ 2 * (m' : ℝ) ∧
    (∀ a b : ℝ,
      (1 / 2 : ℝ) * max (|a| * (MaxNorm2 uw.1 : ℝ)) (|b| * (MaxNorm2 uw.2 : ℝ)) ≤
        realNorm2 (shearLin (uw.1.1 : ℝ) (uw.1.2 : ℝ) (uw.2.1 : ℝ) (uw.2.2 : ℝ) (a, b))) :=
  canonGaussBasis_spec (x.1 ^ 2, x.2 ^ 2) (gcd_sq_pair_eq_one hcan) hm'

/-- **Step R1-3b**: Total error over all well-conditioned `z`-sublattices (`isWellZBasis`)
is `O(B (1 + log M₀) / (M₀ log B))`. -/
private lemma abs_regime1_well_sublat_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo) (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_le : Z_lo ≤ Z_hi) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₀ : 1 ≤ M₀) (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀)
    {E₀ c_inv S_cut : ℕ → ℝ}
    (hE₀_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ E₀ n)
    (hc_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ c_inv n)
    (hS_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ S_cut n)
    (hE_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ E₀ n + c_inv n * S_cut n) :
    (∑ n ∈ Finset.Icc 1 N_max,
      ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
        ∑ x ∈ canonAnnulusFinset X_lo X_hi,
          if isWellZBasis B Z_lo ℓ_z (x.1 ^ 2, x.2 ^ 2) ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z) then
            |zSublatXSlice B Z_lo Z_hi ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z) ℓ_z
                (E₀ n) (c_inv n) (S_cut n) x -
              (1 / ((((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z : ℕ) : ℝ) * ((ℓ_z : ℝ) ^ 2))) *
                zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x|
          else 0) ≤
      (80000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  rcases eq_zero_or_pos N_max with rfl | hN_pos
  · simp
    exact div_nonneg (mul_nonneg (by positivity)
      (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hM₀)))) (by positivity)
  · have hX_ge1 : 1 ≤ X_lo := by
      refine le_trans ?_ hX_cut; unfold X_cut
      exact Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith); linarith)
    have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_ge1
    have hH_pos : 0 < (Nat.floor B : ℝ) := by
      have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
      exact_mod_cast Nat.floor_pos.mpr this
    have hH_hi : (Nat.floor B : ℝ) ≤ 2 * B := (Nat.floor_le hB_pos.le).trans (by linarith)
    have hcard_X : ((canonAnnulusFinset X_lo X_hi).card : ℝ) ≤ 25 * ((X_lo : ℝ) ^ 2) := by
      have h1 : (canonAnnulusFinset X_lo X_hi).card ≤ (intBox2 X_hi).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (intBox2 X_hi).card = (2 * X_hi + 1) * (2 * X_hi + 1) := by
        unfold intBox2; rw [Finset.card_product]
        have : (Finset.Icc (-(X_hi : ℤ)) (X_hi : ℤ)).card = 2 * X_hi + 1 := by rw [Int.card_Icc]; omega
        rw [this]
      have h3 : 2 * X_hi + 1 ≤ 5 * X_lo := by omega
      exact_mod_cast (h2 ▸ h1).trans ((Nat.mul_le_mul h3 h3).trans_eq (by ring))
    have hpt : ∀ n ∈ Finset.Icc 1 N_max, ∀ ℓ_z ∈ Finset.Icc 1 (L_sub B),
        ∀ x ∈ canonAnnulusFinset X_lo X_hi,
          (if isWellZBasis B Z_lo ℓ_z (x.1 ^ 2, x.2 ^ 2) ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z) then
            |zSublatXSlice B Z_lo Z_hi ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z) ℓ_z
                (E₀ n) (c_inv n) (S_cut n) x -
              (1 / ((((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z : ℕ) : ℝ) * ((ℓ_z : ℝ) ^ 2))) *
                zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x|
          else 0) ≤
          ((160000 * B) / ((M₀ : ℝ) * ((X_lo : ℝ) ^ 2) * ((Real.log B) ^ 2))) *
            ((Nat.gcd (M₀ * n) ℓ_z : ℝ) / ((n : ℝ) * ((ℓ_z : ℝ) ^ 2))) := by
      intro n hn ℓ_z hℓ x hx
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hℓ1 : 1 ≤ ℓ_z := (Finset.mem_Icc.mp hℓ).1
      obtain ⟨_, hcan_x, hx_lo, hx_hi⟩ := Finset.mem_filter.mp hx
      split_ifs with hwell
      · set m := M₀ * n
        have hm_pos : 1 ≤ m := Nat.mul_pos hM₀ hn1
        set g := Nat.gcd m ℓ_z
        have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left m ℓ_z) hm_pos
        set m' := m / g
        have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m ℓ_z)) hg_pos
        obtain ⟨hbas, hdet, _, hu_pos, _, hu_le2w, _, _, hcoerc⟩ :=
          canonGaussBasis_sq_spec hcan_x hm'_pos
        have hξ_lo : (X_lo : ℝ) ≤ realNorm2 (intCast2 x) := by
          rw [realNorm2_intCast2]; exact_mod_cast hx_lo.le
        have hξ_hi : realNorm2 (intCast2 x) ≤ (X_hi : ℝ) := by
          rw [realNorm2_intCast2]; exact_mod_cast hx_hi
        have hs0 : MaxNorm2 (0, 0) < ℓ_z := by
          have : MaxNorm2 (0, 0) = 0 := by simp [MaxNorm2]
          omega
        have hz_app := abs_zSublattice_sum_sub_integral_le hB hH_pos hH_hi
          hX_cut hX_hi hZ_cut hZ_le hZ_hi
          (hE₀_nn n hn) (hc_nn n hn) (zero_le_one.trans (hS_ge1 n hn)) (hE_ge1 n hn)
          hξ_lo hξ_hi hm'_pos hℓ1 hs0 hbas hdet hu_pos hu_le2w hcoerc hwell
        have hint0 : intCast2 (0, 0) = (0 : ℝ × ℝ) := by
          unfold intCast2; ext <;> simp
        simp only [hint0, zero_add] at hz_app
        have hm'_eq : (m' : ℝ) * (g : ℝ) = (M₀ : ℝ) * (n : ℝ) := by
          have : m' * g = M₀ * n := Nat.div_mul_cancel (Nat.gcd_dvd_left m ℓ_z)
          exact_mod_cast this
        have hm'_r : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'_pos
        have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hℓ_r : (0 : ℝ) < (ℓ_z : ℝ) := by exact_mod_cast hℓ1
        unfold zSublatXSlice zContXSlice
        refine hz_app.trans ?_
        calc (160000 * (Nat.floor B : ℝ)) /
                ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2) * ((Real.log B) ^ 2))
            ≤ (160000 * B) /
                ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2) * ((Real.log B) ^ 2)) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Nat.floor_le hB_pos.le) (by norm_num)) (by positivity)
          _ = ((160000 * B) / ((M₀ : ℝ) * ((X_lo : ℝ) ^ 2) * ((Real.log B) ^ 2))) *
                ((g : ℝ) / ((n : ℝ) * ((ℓ_z : ℝ) ^ 2))) := by
              field_simp [hm'_r.ne', hM₀_pos.ne', hn_r.ne', hℓ_r.ne', hX_pos.ne', hL_pos.ne']
              rw [hm'_eq]
      · positivity
    have hlogN : 1 + Real.log (N_max : ℝ) ≤ 5 * Real.log B := by
      have h1 : N_max ≤ 2 * X_hi ^ 2 * Z_hi :=
        hN_max.trans ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _))
      have hXr : (X_hi : ℝ) ≤ B := (by exact_mod_cast hX_B : (X_hi : ℝ) ≤ (Nat.floor B : ℝ)).trans
        (Nat.floor_le hB_pos.le)
      have hZr : (Z_hi : ℝ) ≤ B := (by exact_mod_cast hZ_B : (Z_hi : ℝ) ≤ (Nat.floor B : ℝ)).trans
        (Nat.floor_le hB_pos.le)
      have h2B : (2 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
      have hN_hi : (N_max : ℝ) ≤ B ^ 4 := by
        calc (N_max : ℝ) ≤ ((2 * X_hi ^ 2 * Z_hi : ℕ) : ℝ) := by exact_mod_cast h1
          _ = 2 * ((X_hi : ℝ) ^ 2) * (Z_hi : ℝ) := by push_cast; ring
          _ ≤ B * (B ^ 2) * B :=
              mul_le_mul (mul_le_mul h2B (pow_le_pow_left₀ (Nat.cast_nonneg _) hXr 2)
                (by positivity) hB_pos.le) hZr (Nat.cast_nonneg _) (by positivity)
          _ = B ^ 4 := by ring
      have hlog_le : Real.log (N_max : ℝ) ≤ 4 * Real.log B := by
        calc Real.log (N_max : ℝ) ≤ Real.log (B ^ 4) :=
              Real.log_le_log (by exact_mod_cast hN_pos) hN_hi
          _ = 4 * Real.log B := by rw [Real.log_pow]; norm_num
      linarith
    calc (∑ n ∈ Finset.Icc 1 N_max,
            ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
              ∑ x ∈ canonAnnulusFinset X_lo X_hi, _)
        ≤ ∑ n ∈ Finset.Icc 1 N_max,
            ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
              ∑ _x ∈ canonAnnulusFinset X_lo X_hi,
                ((160000 * B) / ((M₀ : ℝ) * ((X_lo : ℝ) ^ 2) * ((Real.log B) ^ 2))) *
                  ((Nat.gcd (M₀ * n) ℓ_z : ℝ) / ((n : ℝ) * ((ℓ_z : ℝ) ^ 2))) :=
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun ℓ_z hℓ =>
            Finset.sum_le_sum fun x hx => hpt n hn ℓ_z hℓ x hx
      _ ≤ ∑ n ∈ Finset.Icc 1 N_max,
            ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
              ((4000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) *
                ((Nat.gcd (M₀ * n) ℓ_z : ℝ) / ((n : ℝ) * ((ℓ_z : ℝ) ^ 2))) := by
          refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun ℓ_z _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          calc ((canonAnnulusFinset X_lo X_hi).card : ℝ) *
                  (((160000 * B) / ((M₀ : ℝ) * ((X_lo : ℝ) ^ 2) * ((Real.log B) ^ 2))) *
                    ((Nat.gcd (M₀ * n) ℓ_z : ℝ) / ((n : ℝ) * ((ℓ_z : ℝ) ^ 2))))
              ≤ (25 * ((X_lo : ℝ) ^ 2)) *
                  (((160000 * B) / ((M₀ : ℝ) * ((X_lo : ℝ) ^ 2) * ((Real.log B) ^ 2))) *
                    ((Nat.gcd (M₀ * n) ℓ_z : ℝ) / ((n : ℝ) * ((ℓ_z : ℝ) ^ 2)))) :=
                mul_le_mul_of_nonneg_right hcard_X (by positivity)
            _ = ((4000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) *
                  ((Nat.gcd (M₀ * n) ℓ_z : ℝ) / ((n : ℝ) * ((ℓ_z : ℝ) ^ 2))) := by
                field_simp [hX_pos.ne', hM₀_pos.ne', hL_pos.ne']; ring
      _ = ((4000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) *
            ∑ n ∈ Finset.Icc 1 N_max,
              ((1 : ℝ) / (n : ℝ)) *
                ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B), (Nat.gcd (M₀ * n) ℓ_z : ℝ) / ((ℓ_z : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ_z _ => by ring
      _ ≤ ((4000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) *
            ∑ n ∈ Finset.Icc 1 N_max,
              ((1 : ℝ) / (n : ℝ)) * (2 * ∑ d ∈ (M₀ * n).divisors, (1 : ℝ) / (d : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (sum_gcd_div_sq_Icc_le (Nat.mul_pos hM₀ (Finset.mem_Icc.mp hn).1)) (by positivity)
      _ = ((8000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) *
            ∑ n ∈ Finset.Icc 1 N_max,
              (∑ d ∈ (M₀ * n).divisors, (1 : ℝ) / (d : ℝ)) / (n : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ ((8000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) *
            (2 * (1 + Real.log (M₀ : ℝ)) * (5 * Real.log B)) :=
          mul_le_mul_of_nonneg_left
            ((sum_inv_divisors_mul_Icc_le hM₀ hN_pos).trans
              (mul_le_mul_of_nonneg_left hlogN
                (mul_nonneg zero_le_two (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hM₀))))))
            (by positivity)
      _ = (80000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) := by
          field_simp [hM₀_pos.ne', hL_pos.ne']; ring

private lemma maxNorm2_canon_ge_sq_of_sQuad_zero {x u₀ : ℤ × ℤ}
    (hx_can : IsCanon2 x) (hx_gt1 : 1 < MaxNorm2 x)
    (hu_can : IsCanon2 u₀) (hs0 : sQuad u₀ x = 0) :
    (MaxNorm2 x) ^ 2 ≤ MaxNorm2 u₀ := by
  have heq : u₀.2 * (x.1 ^ 2) = u₀.1 * (x.2 ^ 2) := by
    unfold sQuad at hs0; linarith
  have hnat_eq : u₀.2.natAbs * (x.1.natAbs ^ 2) = u₀.1.natAbs * (x.2.natAbs ^ 2) := by
    have := congrArg Int.natAbs heq
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using this
  obtain ⟨hcop_x, hx2_pos⟩ := (isCanon2_iff_of_one_lt_maxNorm2 hx_gt1).mp hx_can
  have hx1_ne0 : x.1 ≠ 0 := by
    intro h0
    have hg1 : x.2.natAbs = 1 := by simpa [Int.gcd, h0] using hcop_x
    have hx2_1 : x.2 = 1 := by omega
    have hmn : MaxNorm2 x = 1 := by unfold MaxNorm2; rw [h0, hx2_1]; simp
    omega
  have hu2_ne0 : u₀.2.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hnat_eq
    have hu1_0 : u₀.1.natAbs = 0 := by
      rcases mul_eq_zero.mp hnat_eq.symm with h1 | h2
      · exact h1
      · exfalso
        have hx2_pos_n : 0 < x.2.natAbs ^ 2 := pow_pos (Int.natAbs_pos.mpr hx2_pos.ne') 2
        omega
    have hg0 : Int.gcd u₀.1 u₀.2 = 0 := by
      unfold Int.gcd; rw [hu1_0, h0]; simp
    have := hu_can.1; omega
  have hu1_ne0 : u₀.1.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hnat_eq
    have : 0 < u₀.2.natAbs * (x.1.natAbs ^ 2) :=
      Nat.mul_pos (Nat.pos_of_ne_zero hu2_ne0) (pow_pos (Int.natAbs_pos.mpr hx1_ne0) 2)
    omega
  have hcop2 : Nat.Coprime (x.1.natAbs ^ 2) (x.2.natAbs ^ 2) :=
    (show Nat.Coprime x.1.natAbs x.2.natAbs from hcop_x).pow 2 2
  have hdvd1 : x.1.natAbs ^ 2 ∣ u₀.1.natAbs :=
    hcop2.dvd_of_dvd_mul_right ⟨u₀.2.natAbs, by rw [← hnat_eq, mul_comm]⟩
  have hdvd2 : x.2.natAbs ^ 2 ∣ u₀.2.natAbs :=
    hcop2.symm.dvd_of_dvd_mul_right ⟨u₀.1.natAbs, by rw [hnat_eq, mul_comm]⟩
  have hle1 : x.1.natAbs ^ 2 ≤ u₀.1.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hu1_ne0) hdvd1
  have hle2 : x.2.natAbs ^ 2 ≤ u₀.2.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hu2_ne0) hdvd2
  unfold MaxNorm2
  rcases max_choice x.1.natAbs x.2.natAbs with hm | hm
  · rw [hm]; exact hle1.trans (le_max_left _ _)
  · rw [hm]; exact hle2.trans (le_max_right _ _)

private lemma skew_fib_algebra (t c1 K c2 q X U B L7 l d Z : ℝ)
    (hX : X ≠ 0) (hU : U ≠ 0) :
    (t * (8 * c1 * K * (c2 * q) * (X ^ 2 * U ^ 2))) *
      ((40000000 * B * L7) / (l * (d * U) * X ^ 2 * Z)) =
    (320000000 * c1 * c2 * K * B) * (L7 * q * (U / Z)) * (1 / d) * (t / l) := by
  by_cases hl : l = 0
  · simp [hl]
  by_cases hd : d = 0
  · simp [hd]
  by_cases hZ : Z = 0
  · simp [hZ]
  field_simp [hX, hU, hl, hd, hZ]; ring

private lemma abs_regime1_skewed_sublat_pt_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_ge1 : 1 ≤ X_lo) (hZ_ge2 : 2 ≤ Z_lo) (hZ_hi : Z_lo ≤ Z_hi → True) (hZ_hi2 : Z_hi ≤ 2 * Z_lo)
    (hM₀ : 1 ≤ M₀) (E₀ c_inv S_cut : ℕ → ℝ) :
    ∀ n ∈ Finset.Icc 1 N_max, ∀ ℓ_z ∈ Finset.Icc 1 (L_sub B),
      ∀ x ∈ canonAnnulusFinset X_lo X_hi,
        ¬ isWellZBasis B Z_lo ℓ_z (x.1 ^ 2, x.2 ^ 2) ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z) →
        let m' := (M₀ * n) / Nat.gcd (M₀ * n) ℓ_z
        let u := (canonGaussBasis (x.1 ^ 2, x.2 ^ 2) m').1
        |zSublatXSlice B Z_lo Z_hi m' ℓ_z (E₀ n) (c_inv n) (S_cut n) x -
          (1 / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2))) *
            zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x| ≤
          (40000000 * B * ((Real.log B) ^ 7)) /
            ((ℓ_z : ℝ) * (MaxNorm2 u : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) := by
  have _ := hZ_hi
  have hZ_hi := hZ_hi2
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_ge1
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
  have hH_pos : 0 < (Nat.floor B : ℝ) := by
    have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
    exact_mod_cast Nat.floor_pos.mpr this
  have hH_hi : (Nat.floor B : ℝ) ≤ 2 * B := (Nat.floor_le hB_pos.le).trans (by linarith)
  let M_sup : ℝ := (64 * B * Real.log B) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
  have hMsup_nn : 0 ≤ M_sup := by dsimp [M_sup]; positivity
  intro n hn ℓ_z hℓ x hx hnot_well
  dsimp only
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hℓ1 : 1 ≤ ℓ_z := (Finset.mem_Icc.mp hℓ).1
  have hℓ_r : (0 : ℝ) < (ℓ_z : ℝ) := by exact_mod_cast hℓ1
  obtain ⟨_, hcan_x, hx_lo, _⟩ := Finset.mem_filter.mp hx
  set m := M₀ * n
  have hm_pos : 1 ≤ m := Nat.mul_pos hM₀ hn1
  set m' := m / Nat.gcd m ℓ_z
  have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m ℓ_z))
    (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left m ℓ_z) hm_pos)
  have hm'_r : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'_pos
  obtain ⟨hbas, _, _, hu_pos, _, hu_le2w, hprod_ge, _, hcoerc⟩ :=
    canonGaussBasis_sq_spec hcan_x hm'_pos
  set u := (canonGaussBasis (x.1 ^ 2, x.2 ^ 2) m').1
  set w := (canonGaussBasis (x.1 ^ 2, x.2 ^ 2) m').2
  have hu_r : (0 : ℝ) < (MaxNorm2 u : ℝ) := by exact_mod_cast hu_pos
  have hw_gt : (Z_lo : ℝ) / (768 * (ℓ_z : ℝ) * ((Real.log B) ^ 6)) < (MaxNorm2 w : ℝ) := by
    unfold isWellZBasis at hnot_well
    have hgt := not_le.mp hnot_well
    change (Z_lo : ℝ) / (512 * (Real.log B) ^ 6) <
      (1 / 2 : ℝ) * (ℓ_z : ℝ) * ((MaxNorm2 u : ℝ) + (MaxNorm2 w : ℝ)) at hgt
    have hsum_le : (MaxNorm2 u : ℝ) + (MaxNorm2 w : ℝ) ≤ 3 * (MaxNorm2 w : ℝ) := by
      linarith [hu_le2w]
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hgt
    nlinarith
  have hm'_inv : 1 / (m' : ℝ) ≤
      (1536 * (ℓ_z : ℝ) * ((Real.log B) ^ 6)) / ((MaxNorm2 u : ℝ) * (Z_lo : ℝ)) := by
    rw [div_le_div_iff₀ hm'_r (mul_pos hu_r hZ_pos)]
    have hw_ge2 : (Z_lo : ℝ) ≤ 768 * (ℓ_z : ℝ) * ((Real.log B) ^ 6) * (MaxNorm2 w : ℝ) := by
      have := (div_lt_iff₀ (by positivity)).mp hw_gt
      linarith
    calc 1 * ((MaxNorm2 u : ℝ) * (Z_lo : ℝ))
        ≤ (MaxNorm2 u : ℝ) * (768 * (ℓ_z : ℝ) * ((Real.log B) ^ 6) * (MaxNorm2 w : ℝ)) :=
          by rw [one_mul]; exact mul_le_mul_of_nonneg_left hw_ge2 hu_r.le
      _ = (1536 * (ℓ_z : ℝ) * ((Real.log B) ^ 6)) *
            ((1 / 2 : ℝ) * (MaxNorm2 u : ℝ) * (MaxNorm2 w : ℝ)) := by ring
      _ ≤ (1536 * (ℓ_z : ℝ) * ((Real.log B) ^ 6)) * (m' : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_ge (by positivity)
  obtain ⟨hzCont_nn, hzCont_le⟩ := zContXSlice_bounds hB hX_ge1 hZ_ge2 hZ_hi
    (E₀ n) (c_inv n) (S_cut n) hx_lo.le
  have hcont_part :
      (1 / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2))) *
        zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x ≤
        (1024 * B * Real.log B) / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2)) := by
    calc (1 / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2))) *
            zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x
        ≤ (1 / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2))) *
            ((1024 * B * Real.log B) / ((X_lo : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hzCont_le (by positivity)
      _ = (1024 * B * Real.log B) / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2)) := by
          ring
  have hdisc_part :
      zSublatXSlice B Z_lo Z_hi m' ℓ_z (E₀ n) (c_inv n) (S_cut n) x ≤
        (24576 * B * Real.log B) / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2)) +
        (2560 * B * Real.log B) /
          ((ℓ_z : ℝ) * (MaxNorm2 u : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) := by
    unfold zSublatXSlice
    let Filt := (intBox2 Z_hi).filter (fun z' =>
      ((ℓ_z : ℝ) • intCast2 z') ∈ contZSliceSet Z_lo Z_hi (S_cut n) (intCast2 x) ∧
        (m' : ℤ) ∣ F1Int (x.1 ^ 2, x.2 ^ 2) z')
    change (∑ z' ∈ Filt, _) ≤ _
    by_cases hle_Z : ℓ_z ≤ Z_hi
    · let R := Z_hi / ℓ_z
      have hR1 : 1 ≤ R := Nat.div_pos hle_Z hℓ1
      have hR_r : (R : ℝ) ≤ (2 * (Z_lo : ℝ)) / (ℓ_z : ℝ) := by
        rw [le_div_iff₀ hℓ_r]
        have h1 : R * ℓ_z ≤ 2 * Z_lo := (Nat.div_mul_le_self Z_hi ℓ_z).trans hZ_hi
        exact_mod_cast h1
      have hsub : Filt ⊆ (intBox2 R).filter
          (fun p => 1 ≤ MaxNorm2 p ∧ (m' : ℤ) ∣ F1Int (x.1 ^ 2, x.2 ^ 2) p) := by
        intro z' hz'
        obtain ⟨_, ⟨_, hlo_r, hhi_r, _⟩, hdv⟩ := Finset.mem_filter.mp hz'
        rw [realNorm2_smul_nonneg hℓ_r.le, realNorm2_intCast2] at hlo_r hhi_r
        have hmul_hi : ℓ_z * MaxNorm2 z' ≤ Z_hi := by exact_mod_cast hhi_r
        have hmul_lo : Z_lo < ℓ_z * MaxNorm2 z' := by exact_mod_cast hlo_r
        have hnorm1 : 1 ≤ MaxNorm2 z' := by
          by_contra h0; have hz0 : MaxNorm2 z' = 0 := by omega
          rw [hz0, mul_zero] at hmul_lo; omega
        exact Finset.mem_filter.mpr
          ⟨mem_intBox2_iff.mpr ((Nat.le_div_iff_mul_le hℓ1).mpr (by rwa [mul_comm])),
            hnorm1, hdv⟩
      have hcard_le : (Filt.card : ℝ) ≤
          (384 * ((Z_lo : ℝ) ^ 2)) / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2)) +
            (40 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (MaxNorm2 u : ℝ)) := by
        calc (Filt.card : ℝ)
            ≤ (((intBox2 R).filter
                (fun p => 1 ≤ MaxNorm2 p ∧ (m' : ℤ) ∣ F1Int (x.1 ^ 2, x.2 ^ 2) p)).card : ℝ) :=
              by exact_mod_cast Finset.card_le_card hsub
          _ ≤ (96 * ((R : ℝ) ^ 2)) / (m' : ℝ) + (20 * (R : ℝ)) / (MaxNorm2 u : ℝ) :=
              card_sublattice_intBox2_le hm'_pos hR1 hbas hu_pos hu_le2w hprod_ge hcoerc
          _ ≤ (96 * (((2 * (Z_lo : ℝ)) / (ℓ_z : ℝ)) ^ 2)) / (m' : ℝ) +
                (20 * ((2 * (Z_lo : ℝ)) / (ℓ_z : ℝ))) / (MaxNorm2 u : ℝ) :=
              add_le_add
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_r 2) (by norm_num))
                  hm'_r.le)
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hR_r (by norm_num)) hu_r.le)
          _ = (384 * ((Z_lo : ℝ) ^ 2)) / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2)) +
                (40 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (MaxNorm2 u : ℝ)) := by ring
      have hpt_z' : ∀ z' ∈ Filt,
          normShavedYArea B (Nat.floor B : ℝ)
            (hypScaleE (E₀ n) (c_inv n) (intCast2 x) ((ℓ_z : ℝ) • intCast2 z'))
            (intCast2 x) ((ℓ_z : ℝ) • intCast2 z') ≤ M_sup := by
        intro z' hz'
        obtain ⟨_, ⟨_, hζ_lo, _, _⟩, _⟩ := Finset.mem_filter.mp hz'
        have hξ_ge : (X_lo : ℝ) ≤ realNorm2 (intCast2 x) := by
          rw [realNorm2_intCast2]; exact_mod_cast hx_lo.le
        have hξ1 : 1 ≤ realNorm2 (intCast2 x) :=
          (by exact_mod_cast hX_ge1 : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ_ge
        have hζ2 : 2 ≤ realNorm2 ((ℓ_z : ℝ) • intCast2 z') :=
          (by exact_mod_cast hZ_ge2 : (2 : ℝ) ≤ (Z_lo : ℝ)).trans hζ_lo.le
        calc normShavedYArea B (Nat.floor B : ℝ) _ (intCast2 x) ((ℓ_z : ℝ) • intCast2 z')
            ≤ (64 * (Nat.floor B : ℝ) * Real.log B) /
                ((realNorm2 (intCast2 x)) ^ 2 * (realNorm2 ((ℓ_z : ℝ) • intCast2 z')) ^ 2) :=
              normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ2
          _ ≤ M_sup :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (Nat.floor_le hB_pos.le) (by norm_num)) hL_pos.le)
                (by positivity)
                (mul_le_mul (pow_le_pow_left₀ (by positivity) hξ_ge 2)
                  (pow_le_pow_left₀ (by positivity) hζ_lo.le 2) (by positivity) (by positivity))
      calc (∑ z' ∈ Filt, _) ≤ ∑ _z' ∈ Filt, M_sup := Finset.sum_le_sum hpt_z'
        _ = (Filt.card : ℝ) * M_sup := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((384 * ((Z_lo : ℝ) ^ 2)) / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2)) +
              (40 * (Z_lo : ℝ)) / ((ℓ_z : ℝ) * (MaxNorm2 u : ℝ))) * M_sup :=
            mul_le_mul_of_nonneg_right hcard_le hMsup_nn
        _ = (24576 * B * Real.log B) / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2)) +
              (2560 * B * Real.log B) /
                ((ℓ_z : ℝ) * (MaxNorm2 u : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) := by
            dsimp [M_sup]
            field_simp [hm'_r.ne', hℓ_r.ne', hu_r.ne', hX_pos.ne', hZ_pos.ne']; ring
    · have hempty : Filt = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z' hz'
        obtain ⟨_, ⟨_, hlo_r, hhi_r, _⟩, _⟩ := Finset.mem_filter.mp hz'
        rw [realNorm2_smul_nonneg hℓ_r.le, realNorm2_intCast2] at hlo_r hhi_r
        have hmul_hi : ℓ_z * MaxNorm2 z' ≤ Z_hi := by exact_mod_cast hhi_r
        have hmul_lo : Z_lo < ℓ_z * MaxNorm2 z' := by exact_mod_cast hlo_r
        have h1 : 1 ≤ MaxNorm2 z' := by
          by_contra h0; have hz0 : MaxNorm2 z' = 0 := by omega
          rw [hz0, mul_zero] at hmul_lo; omega
        have : ℓ_z ≤ Z_hi := (Nat.le_mul_of_pos_right ℓ_z h1).trans hmul_hi
        exact hle_Z this
      rw [hempty, Finset.sum_empty]
      positivity
  have hdisc_nn : 0 ≤ zSublatXSlice B Z_lo Z_hi m' ℓ_z (E₀ n) (c_inv n) (S_cut n) x :=
    Finset.sum_nonneg fun _ _ => normShavedYArea_nonneg _ _ _ _ _
  have htri :
      |zSublatXSlice B Z_lo Z_hi m' ℓ_z (E₀ n) (c_inv n) (S_cut n) x -
        (1 / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2))) *
          zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x| ≤
      zSublatXSlice B Z_lo Z_hi m' ℓ_z (E₀ n) (c_inv n) (S_cut n) x +
        (1 / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2))) *
          zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x := by
    have hc_nn2 : 0 ≤ (1 / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2))) *
        zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x :=
      mul_nonneg (by positivity) hzCont_nn
    rw [abs_le]; constructor <;> linarith
  have hcomb1 :
      (25600 * B * Real.log B) / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2)) ≤
        (39321600 * B * ((Real.log B) ^ 7)) /
          ((ℓ_z : ℝ) * (MaxNorm2 u : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) := by
    calc (25600 * B * Real.log B) / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2))
        = ((25600 * B * Real.log B) / (((ℓ_z : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2))) *
            (1 / (m' : ℝ)) := by ring
      _ ≤ ((25600 * B * Real.log B) / (((ℓ_z : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2))) *
            ((1536 * (ℓ_z : ℝ) * ((Real.log B) ^ 6)) / ((MaxNorm2 u : ℝ) * (Z_lo : ℝ))) :=
          mul_le_mul_of_nonneg_left hm'_inv (by positivity)
      _ = (39321600 * B * ((Real.log B) ^ 7)) /
            ((ℓ_z : ℝ) * (MaxNorm2 u : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) := by
          field_simp [hℓ_r.ne', hu_r.ne', hX_pos.ne', hZ_pos.ne']; ring
  have hL1_7 : Real.log B ≤ (Real.log B) ^ 7 := by
    simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log B) (by omega : 1 ≤ 7)
  calc |zSublatXSlice B Z_lo Z_hi m' ℓ_z (E₀ n) (c_inv n) (S_cut n) x - _|
      ≤ ((24576 * B * Real.log B) / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2)) +
          (2560 * B * Real.log B) /
            ((ℓ_z : ℝ) * (MaxNorm2 u : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ))) +
        (1024 * B * Real.log B) / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2)) :=
        htri.trans (add_le_add hdisc_part hcont_part)
    _ = (25600 * B * Real.log B) / ((m' : ℝ) * ((ℓ_z : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2)) +
          (2560 * B * Real.log B) /
            ((ℓ_z : ℝ) * (MaxNorm2 u : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) := by ring
    _ ≤ (39321600 * B * ((Real.log B) ^ 7)) /
          ((ℓ_z : ℝ) * (MaxNorm2 u : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) +
        (2560 * B * ((Real.log B) ^ 7)) /
          ((ℓ_z : ℝ) * (MaxNorm2 u : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) :=
        add_le_add hcomb1
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL1_7 (by positivity)) (by positivity))
    _ ≤ (40000000 * B * ((Real.log B) ^ 7)) /
          ((ℓ_z : ℝ) * (MaxNorm2 u : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) := by
        rw [← add_div]
        have hnum4 : 39321600 * B * ((Real.log B) ^ 7) + 2560 * B * ((Real.log B) ^ 7) ≤
            40000000 * B * ((Real.log B) ^ 7) := by
          have he1 : 39321600 * B * ((Real.log B) ^ 7) + 2560 * B * ((Real.log B) ^ 7) =
              39324160 * (B * ((Real.log B) ^ 7)) := by ring
          have he2 : 40000000 * B * ((Real.log B) ^ 7) =
              40000000 * (B * ((Real.log B) ^ 7)) := by ring
          rw [he1, he2]
          exact mul_le_mul_of_nonneg_right (by norm_num)
            (mul_nonneg hB_pos.le (pow_nonneg hL_pos.le 7))
        exact div_le_div_of_nonneg_right hnum4 (by positivity)

/-- **Step R1-3c**: Total error over all skewed `z`-sublattices (`¬ isWellZBasis`) in Regime 1
(`X_lo ≤ Z_lo`, `M₀ ≤ (log B)⁴⁰`) is `O(B / (log B)⁶)`. -/
private lemma abs_regime1_skewed_sublat_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo) (_hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_le : Z_lo ≤ Z_hi) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hXZ : X_lo ≤ Z_lo)
    (hM₀ : 1 ≤ M₀) (hM₀_hi : (M₀ : ℝ) ≤ (Real.log B) ^ 40)
    (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀)
    (E₀ c_inv S_cut : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N_max,
      ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
        ∑ x ∈ canonAnnulusFinset X_lo X_hi,
          if ¬ isWellZBasis B Z_lo ℓ_z (x.1 ^ 2, x.2 ^ 2) ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z) then
            |zSublatXSlice B Z_lo Z_hi ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z) ℓ_z
                (E₀ n) (c_inv n) (S_cut n) x -
              (1 / ((((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z : ℕ) : ℝ) * ((ℓ_z : ℝ) ^ 2))) *
                zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x|
          else 0) ≤
      ((10 : ℝ) ^ 150 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 6) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hC16_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one hC16
  have h10_nn : ∀ k : ℕ, 0 ≤ (10 : ℝ) ^ k := fun k => pow_nonneg (by norm_num) k
  by_cases hX_lt : X_lo < X_hi
  · rcases eq_zero_or_pos N_max with rfl | hN_pos
    · simp
      exact div_nonneg (mul_nonneg (mul_nonneg (h10_nn 150) (sq_nonneg _)) hB_pos.le)
        (pow_nonneg hL_pos.le 6)
    · have hX_ge1 : 1 ≤ X_lo := by
        refine le_trans ?_ hX_cut; unfold X_cut
        exact Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith); linarith)
      have hZ_ge2 : 2 ≤ Z_lo := by
        refine le_trans ?_ hZ_cut; unfold Z_cut
        exact Nat.le_floor (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); push_cast; linarith)
      have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_ge1
      have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
      have hpt_skew := abs_regime1_skewed_sublat_pt_le (X_hi := X_hi) (N_max := N_max)
        hB hX_ge1 hZ_ge2 (fun _ => trivial) hZ_hi hM₀ E₀ c_inv S_cut
      set qZ := Real.sqrt (Real.sqrt (Z_lo : ℝ))
      set q16 := Real.sqrt (Real.sqrt qZ)
      have hZ_L : (Real.log B) ^ 160 ≤ (Z_lo : ℝ) := by
        have hzc : (Real.log B) ^ 160 ≤ (Z_cut B : ℝ) := by
          unfold Z_cut
          have hlt := Nat.lt_floor_add_one (32 * (Real.log B) ^ 160)
          have h1 : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith)
          linarith
        exact hzc.trans (by exact_mod_cast hZ_cut)
      have hqZ4 : qZ ^ 4 = (Z_lo : ℝ) := by
        have h2 : qZ ^ 4 = (qZ ^ 2) ^ 2 := by ring
        dsimp [qZ]; rw [h2, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hZ_pos.le]
      have hq16_4 : q16 ^ 4 = qZ := by
        have h2 : q16 ^ 4 = (q16 ^ 2) ^ 2 := by ring
        dsimp [q16]; rw [h2, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _)]
      have hq16_ge : (Real.log B) ^ 10 ≤ q16 := by
        dsimp [q16, qZ]
        calc (Real.log B) ^ 10
            = Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt ((((((Real.log B) ^ 10) ^ 2) ^ 2) ^ 2) ^ 2)))) := by
                rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity),
                    Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
          _ ≤ Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (Z_lo : ℝ)))) :=
                Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by
                  have h160 : ((((((Real.log B) ^ 10) ^ 2) ^ 2) ^ 2) ^ 2) = (Real.log B) ^ 160 := by ring
                  rw [h160]; exact hZ_L))))
      have hqZ_ge : (Real.log B) ^ 40 ≤ qZ := by
        calc (Real.log B) ^ 40 = ((Real.log B) ^ 10) ^ 4 := by ring
          _ ≤ q16 ^ 4 := pow_le_pow_left₀ (by positivity) hq16_ge 4
          _ = qZ := hq16_4
      have hu_upper : ∀ n ∈ Finset.Icc 1 N_max, ∀ ℓ_z ∈ Finset.Icc 1 (L_sub B),
          ∀ x ∈ canonAnnulusFinset X_lo X_hi,
            let m' := (M₀ * n) / Nat.gcd (M₀ * n) ℓ_z
            let u := (canonGaussBasis (x.1 ^ 2, x.2 ^ 2) m').1
            (MaxNorm2 u : ℝ) ≤ 3 * ((Real.log B) ^ 10) * (qZ ^ 3) ∧
              MaxNorm2 u ≤ Z_lo := by
        intro n hn ℓ_z _ x hx
        dsimp only
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_hi : n ≤ N_max := (Finset.mem_Icc.mp hn).2
        obtain ⟨_, hcan_x, _, _⟩ := Finset.mem_filter.mp hx
        set m := M₀ * n
        have hm_pos : 1 ≤ m := Nat.mul_pos hM₀ hn1
        set m' := m / Nat.gcd m ℓ_z
        have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m ℓ_z))
          (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left m ℓ_z) hm_pos)
        obtain ⟨_, _, _, _, hu_sqrt, _, _, _, _⟩ :=
          canonGaussBasis_sq_spec hcan_x hm'_pos
        set u := (canonGaussBasis (x.1 ^ 2, x.2 ^ 2) m').1
        have hMn2 : M₀ * n ^ 2 ≤ 16 * Z_lo ^ 3 := by
          have hn_sq : n ^ 2 ≤ (2 * X_hi ^ 2 * Z_hi) / M₀ := by
            have h1 : n ≤ Nat.sqrt ((2 * X_hi ^ 2 * Z_hi) / M₀) := hn_hi.trans hN_max
            rw [sq]; exact (Nat.mul_le_mul h1 h1).trans (Nat.sqrt_le _)
          have hXhi_Z : X_hi ≤ 2 * Z_lo := hX_hi.trans (Nat.mul_le_mul_left 2 hXZ)
          calc M₀ * n ^ 2 ≤ M₀ * ((2 * X_hi ^ 2 * Z_hi) / M₀) := Nat.mul_le_mul_left M₀ hn_sq
            _ ≤ 2 * X_hi ^ 2 * Z_hi := Nat.mul_div_le _ M₀
            _ ≤ 2 * (2 * Z_lo) ^ 2 * (2 * Z_lo) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hXhi_Z 2)) hZ_hi
            _ = 16 * Z_lo ^ 3 := by ring
        have hm'_le_r : 2 * (m' : ℝ) ≤ (3 * ((Real.log B) ^ 10) * (qZ ^ 3)) ^ 2 := by
          have hm'_m : m' ≤ M₀ * n := Nat.div_le_self _ _
          have hm_sq : ((M₀ * n : ℕ) : ℝ) ^ 2 ≤ 16 * ((Real.log B) ^ 40) * (qZ ^ 12) := by
            have h1 : ((M₀ * (M₀ * n ^ 2) : ℕ) : ℝ) ≤ ((Real.log B) ^ 40) * (16 * ((Z_lo : ℝ) ^ 3)) := by
              push_cast
              exact mul_le_mul hM₀_hi (by exact_mod_cast hMn2) (by positivity) (by positivity)
            calc ((M₀ * n : ℕ) : ℝ) ^ 2 = ((M₀ * (M₀ * n ^ 2) : ℕ) : ℝ) := by push_cast; ring
              _ ≤ ((Real.log B) ^ 40) * (16 * ((Z_lo : ℝ) ^ 3)) := h1
              _ = 16 * ((Real.log B) ^ 40) * (qZ ^ 12) := by rw [← hqZ4]; ring
          have hm_r : ((M₀ * n : ℕ) : ℝ) ≤ 4 * ((Real.log B) ^ 20) * (qZ ^ 6) := by
            have hsq : ((M₀ * n : ℕ) : ℝ) ^ 2 ≤ (4 * ((Real.log B) ^ 20) * (qZ ^ 6)) ^ 2 := by
              calc ((M₀ * n : ℕ) : ℝ) ^ 2 ≤ 16 * ((Real.log B) ^ 40) * (qZ ^ 12) := hm_sq
                _ = (4 * ((Real.log B) ^ 20) * (qZ ^ 6)) ^ 2 := by ring
            exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (by dsimp [qZ]; positivity) hsq
          calc 2 * (m' : ℝ) ≤ 2 * ((M₀ * n : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast hm'_m) zero_le_two
            _ ≤ 8 * ((Real.log B) ^ 20) * (qZ ^ 6) := by linarith
            _ ≤ 9 * ((Real.log B) ^ 20) * (qZ ^ 6) := by
                have : 0 ≤ ((Real.log B) ^ 20) * (qZ ^ 6) := by dsimp [qZ]; positivity
                linarith
            _ = (3 * ((Real.log B) ^ 10) * (qZ ^ 3)) ^ 2 := by ring
        have hu_le1 : (MaxNorm2 u : ℝ) ≤ 3 * ((Real.log B) ^ 10) * (qZ ^ 3) := by
          calc (MaxNorm2 u : ℝ) ≤ Real.sqrt (2 * (m' : ℝ)) := hu_sqrt
            _ ≤ Real.sqrt ((3 * ((Real.log B) ^ 10) * (qZ ^ 3)) ^ 2) := Real.sqrt_le_sqrt hm'_le_r
            _ = 3 * ((Real.log B) ^ 10) * (qZ ^ 3) := Real.sqrt_sq (by dsimp [qZ]; positivity)
        have h3_qZ : 3 * ((Real.log B) ^ 10) ≤ qZ := by
          have h3_40 : 3 * ((Real.log B) ^ 10) ≤ (Real.log B) ^ 40 := by
            calc 3 * ((Real.log B) ^ 10) ≤ (Real.log B) * ((Real.log B) ^ 10) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (Real.log B) ^ 11 := by ring
              _ ≤ (Real.log B) ^ 40 := pow_le_pow_right₀ (by linarith) (by omega)
          exact h3_40.trans hqZ_ge
        have hu_leZ : (MaxNorm2 u : ℝ) ≤ (Z_lo : ℝ) := by
          calc (MaxNorm2 u : ℝ) ≤ (3 * ((Real.log B) ^ 10)) * (qZ ^ 3) := by linarith
            _ ≤ qZ * (qZ ^ 3) := mul_le_mul_of_nonneg_right h3_qZ (pow_nonneg (Real.sqrt_nonneg _) 3)
            _ = (Z_lo : ℝ) := by rw [← hqZ4]; ring
        exact ⟨hu_le1, by exact_mod_cast hu_leZ⟩
      let u0Of (n ℓ_z : ℕ) (x : ℤ × ℤ) : ℤ × ℤ :=
        canonVec2 (canonGaussBasis (x.1 ^ 2, x.2 ^ 2) ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z)).1
      let uOf (n ℓ_z : ℕ) (x : ℤ × ℤ) : ℤ × ℤ :=
        (canonGaussBasis (x.1 ^ 2, x.2 ^ 2) ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z)).1
      obtain ⟨hLs_pos, _, hLs_hi⟩ := L_sub_bounds hB
      have hlog_Ls81 : 1 + Real.log (L_sub B : ℝ) ≤ 81 * Real.log B := by
        have hlog_Ls : Real.log (L_sub B : ℝ) ≤ 80 * Real.log B := by
          calc Real.log (L_sub B : ℝ) ≤ Real.log ((Real.log B) ^ 80) :=
                Real.log_le_log (by exact_mod_cast hLs_pos) hLs_hi
            _ = 80 * Real.log (Real.log B) := by rw [Real.log_pow]; norm_num
            _ ≤ 80 * Real.log B := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                have : Real.log B ≤ Real.exp (Real.log B) :=
                  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
                calc Real.log (Real.log B) ≤ Real.log (Real.exp (Real.log B)) :=
                      Real.log_le_log hL_pos this
                  _ = Real.log B := Real.log_exp _
        linarith
      have hsubA_le :
          (∑ n ∈ Finset.Icc 1 N_max,
            ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
              ∑ x ∈ canonAnnulusFinset X_lo X_hi,
                if sQuad (u0Of n ℓ_z x) x = 0 then
                  (40000000 * B * ((Real.log B) ^ 7)) /
                    ((ℓ_z : ℝ) * (MaxNorm2 (uOf n ℓ_z x) : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ))
                else 0) ≤
            ((10 : ℝ) ^ 15 * B) / ((Real.log B) ^ 6) := by
        have hptA : ∀ n ∈ Finset.Icc 1 N_max, ∀ ℓ_z ∈ Finset.Icc 1 (L_sub B),
            ∀ x ∈ canonAnnulusFinset X_lo X_hi,
              (if sQuad (u0Of n ℓ_z x) x = 0 then
                (40000000 * B * ((Real.log B) ^ 7)) /
                  ((ℓ_z : ℝ) * (MaxNorm2 (uOf n ℓ_z x) : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ))
              else 0) ≤
              ((40000000 * B * ((Real.log B) ^ 7)) / (((X_lo : ℝ) ^ 4) * (Z_lo : ℝ))) *
                ((1 : ℝ) / (ℓ_z : ℝ)) := by
          intro n hn ℓ_z hℓ x hx
          split_ifs with hs0
          · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have hℓ1 : 1 ≤ ℓ_z := (Finset.mem_Icc.mp hℓ).1
            have hℓ_r : (0 : ℝ) < (ℓ_z : ℝ) := by exact_mod_cast hℓ1
            obtain ⟨_, hcan_x, hx_lo, _⟩ := Finset.mem_filter.mp hx
            set m := M₀ * n
            have hm_pos : 1 ≤ m := Nat.mul_pos hM₀ hn1
            set m' := m / Nat.gcd m ℓ_z
            have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m ℓ_z))
              (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left m ℓ_z) hm_pos)
            obtain ⟨_, hdet, hdvd_vu, hu_pos, _, _, _, _, _⟩ :=
              canonGaussBasis_sq_spec hcan_x hm'_pos
            obtain ⟨hd1, _, _, hu0_can, hu_norm_eq, _⟩ :=
              gaussBasis_canonVec_dvd hm'_pos hdet hdvd_vu hu_pos
            have hx_gt1 : 1 < MaxNorm2 x := lt_of_le_of_lt hX_ge1 hx_lo
            have hu0_ge : X_lo ^ 2 ≤ MaxNorm2 (u0Of n ℓ_z x) :=
              (Nat.pow_le_pow_left hx_lo.le 2).trans
                (maxNorm2_canon_ge_sq_of_sQuad_zero hcan_x hx_gt1 hu0_can hs0)
            have hu_ge : X_lo ^ 2 ≤ MaxNorm2 (uOf n ℓ_z x) := by
              dsimp [uOf, u0Of] at hu_norm_eq hu0_ge ⊢
              rw [hu_norm_eq]
              exact hu0_ge.trans (Nat.le_mul_of_pos_left _ hd1)
            calc (40000000 * B * ((Real.log B) ^ 7)) /
                    ((ℓ_z : ℝ) * (MaxNorm2 (uOf n ℓ_z x) : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ))
                ≤ (40000000 * B * ((Real.log B) ^ 7)) /
                    ((ℓ_z : ℝ) * ((X_lo : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left (by exact_mod_cast hu_ge) hℓ_r.le)
                        (sq_nonneg _))
                      hZ_pos.le)
              _ = ((40000000 * B * ((Real.log B) ^ 7)) / (((X_lo : ℝ) ^ 4) * (Z_lo : ℝ))) *
                    ((1 : ℝ) / (ℓ_z : ℝ)) := by ring
          · positivity
        have hN_le : (N_max : ℝ) ≤ 4 * (X_lo : ℝ) * Real.sqrt (Z_lo : ℝ) := by
          have h1 : N_max ^ 2 ≤ 16 * X_lo ^ 2 * Z_lo := by
            have h2 : N_max ≤ Nat.sqrt ((2 * X_hi ^ 2 * Z_hi) / M₀) := hN_max
            rw [sq]
            calc N_max * N_max ≤ (2 * X_hi ^ 2 * Z_hi) / M₀ :=
                  (Nat.mul_le_mul h2 h2).trans (Nat.sqrt_le _)
              _ ≤ 2 * X_hi ^ 2 * Z_hi := Nat.div_le_self _ _
              _ ≤ 2 * (2 * X_lo) ^ 2 * (2 * Z_lo) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hX_hi 2)) hZ_hi
              _ = 16 * X_lo ^ 2 * Z_lo := by ring
          have hsq : (N_max : ℝ) ^ 2 ≤ (4 * (X_lo : ℝ) * Real.sqrt (Z_lo : ℝ)) ^ 2 := by
            calc (N_max : ℝ) ^ 2 ≤ ((16 * X_lo ^ 2 * Z_lo : ℕ) : ℝ) := by exact_mod_cast h1
              _ = 16 * ((X_lo : ℝ) ^ 2) * ((Real.sqrt (Z_lo : ℝ)) ^ 2) := by
                  rw [Real.sq_sqrt hZ_pos.le]; push_cast; ring
              _ = (4 * (X_lo : ℝ) * Real.sqrt (Z_lo : ℝ)) ^ 2 := by ring
          exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (by positivity) hsq
        have hcard_X : ((canonAnnulusFinset X_lo X_hi).card : ℝ) ≤ 25 * ((X_lo : ℝ) ^ 2) := by
          have h1 : (canonAnnulusFinset X_lo X_hi).card ≤ (intBox2 X_hi).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have h2 : (intBox2 X_hi).card = (2 * X_hi + 1) * (2 * X_hi + 1) := by
            unfold intBox2; rw [Finset.card_product]
            have : (Finset.Icc (-(X_hi : ℤ)) (X_hi : ℤ)).card = 2 * X_hi + 1 := by rw [Int.card_Icc]; omega
            rw [this]
          have h3 : 2 * X_hi + 1 ≤ 5 * X_lo := by omega
          exact_mod_cast (h2 ▸ h1).trans ((Nat.mul_le_mul h3 h3).trans_eq (by ring))
        have hsum_ℓ : (∑ ℓ_z ∈ Finset.Icc 1 (L_sub B), (1 : ℝ) / (ℓ_z : ℝ)) ≤ 81 * Real.log B :=
          (sum_inv_Icc_le_one_add_log hLs_pos).trans hlog_Ls81
        have hX_L : (Real.log B) ^ 100 ≤ (X_lo : ℝ) := by
          have hxc : (Real.log B) ^ 100 ≤ (X_cut B : ℝ) := by
            unfold X_cut
            have hlt := Nat.lt_floor_add_one (32 * (Real.log B) ^ 100)
            have h1 : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith)
            linarith
          exact hxc.trans (by exact_mod_cast hX_cut)
        have hsz_ge : (Real.log B) ^ 80 ≤ Real.sqrt (Z_lo : ℝ) := by
          calc (Real.log B) ^ 80 = ((Real.log B) ^ 40) ^ 2 := by ring
            _ ≤ qZ ^ 2 := pow_le_pow_left₀ (by positivity) hqZ_ge 2
            _ = Real.sqrt (Z_lo : ℝ) := by dsimp [qZ]; rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        calc (∑ n ∈ Finset.Icc 1 N_max,
                ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
                  ∑ x ∈ canonAnnulusFinset X_lo X_hi, _)
            ≤ ∑ _n ∈ Finset.Icc 1 N_max,
                ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
                  ∑ _x ∈ canonAnnulusFinset X_lo X_hi,
                    ((40000000 * B * ((Real.log B) ^ 7)) / (((X_lo : ℝ) ^ 4) * (Z_lo : ℝ))) *
                      ((1 : ℝ) / (ℓ_z : ℝ)) :=
              Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun ℓ_z hℓ =>
                Finset.sum_le_sum fun x hx => hptA n hn ℓ_z hℓ x hx
          _ = (N_max : ℝ) * ((canonAnnulusFinset X_lo X_hi).card : ℝ) *
                ((40000000 * B * ((Real.log B) ^ 7)) / (((X_lo : ℝ) ^ 4) * (Z_lo : ℝ))) *
                (∑ ℓ_z ∈ Finset.Icc 1 (L_sub B), (1 : ℝ) / (ℓ_z : ℝ)) := by
              simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
              rw [Nat.card_Icc, show N_max + 1 - 1 = N_max by omega]
              ring
          _ ≤ (4 * (X_lo : ℝ) * Real.sqrt (Z_lo : ℝ)) * (25 * ((X_lo : ℝ) ^ 2)) *
                ((40000000 * B * ((Real.log B) ^ 7)) / (((X_lo : ℝ) ^ 4) * (Z_lo : ℝ))) *
                (81 * Real.log B) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul hN_le hcard_X (Nat.cast_nonneg _) (by positivity)) (by positivity))
                hsum_ℓ (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = (324000000000 * B * ((Real.log B) ^ 8)) /
                ((X_lo : ℝ) * Real.sqrt (Z_lo : ℝ)) := by
              have hsz_pos : 0 < Real.sqrt (Z_lo : ℝ) := Real.sqrt_pos.mpr hZ_pos
              have hsq_z : (Z_lo : ℝ) = (Real.sqrt (Z_lo : ℝ)) ^ 2 := (Real.sq_sqrt hZ_pos.le).symm
              set sz := Real.sqrt (Z_lo : ℝ)
              rw [hsq_z]
              field_simp [hX_pos.ne', hsz_pos.ne']; norm_num
          _ ≤ ((10 : ℝ) ^ 15 * B * ((Real.log B) ^ 8)) / ((Real.log B) ^ 180) := by
              have hden : (Real.log B) ^ 180 ≤ (X_lo : ℝ) * Real.sqrt (Z_lo : ℝ) := by
                calc (Real.log B) ^ 180 = ((Real.log B) ^ 100) * ((Real.log B) ^ 80) := (pow_add_eq (by omega)).symm
                  _ ≤ (X_lo : ℝ) * Real.sqrt (Z_lo : ℝ) :=
                      mul_le_mul hX_L hsz_ge (by positivity) hX_pos.le
              have hc15 : (324000000000 : ℝ) ≤ (10 : ℝ) ^ 15 := by norm_num
              exact div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc15 hB_pos.le) (by positivity))
                (pow_pos hL_pos 180) hden
          _ ≤ ((10 : ℝ) ^ 15 * B) / ((Real.log B) ^ 6) := by
              have h180 : (Real.log B) ^ 180 = (Real.log B) ^ 172 * ((Real.log B) ^ 8) :=
                (pow_add_eq (by omega)).symm
              rw [h180]
              have h8_ne : (Real.log B) ^ 8 ≠ 0 := pow_ne_zero 8 hL_pos.ne'
              have h172_ne : (Real.log B) ^ 172 ≠ 0 := pow_ne_zero 172 hL_pos.ne'
              have heq_d : ((10 : ℝ) ^ 15 * B * ((Real.log B) ^ 8)) /
                  (((Real.log B) ^ 172) * ((Real.log B) ^ 8)) =
                  ((10 : ℝ) ^ 15 * B) / ((Real.log B) ^ 172) := by
                generalize (Real.log B) ^ 172 = a at h172_ne ⊢
                generalize (Real.log B) ^ 8 = b at h8_ne ⊢
                field_simp [h172_ne, h8_ne]
              rw [heq_d]
              exact div_le_div₀ (by positivity) le_rfl
                (pow_pos hL_pos 6) (pow_le_pow_right₀ (by linarith) (by omega))
      let X₀ := X_lo + 1
      have hX₀_ge2 : 2 ≤ X₀ := by omega
      have hX₀_r : (X₀ : ℝ) ≤ 2 * (X_lo : ℝ) := by
        dsimp [X₀]; exact_mod_cast (show X_lo + 1 ≤ 2 * X_lo by omega)
      let X_shell := (intBox2 (2 * X₀)).filter fun x =>
        IsCanon2 x ∧ X₀ ≤ MaxNorm2 x ∧ MaxNorm2 x < 2 * X₀
      have hX_sub : canonAnnulusFinset X_lo X_hi ⊆ X_shell := by
        intro x hx
        obtain ⟨_, hcan, hlo, hhi⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr (by omega), hcan, by omega, by omega⟩
      let B_shell : ℝ := Real.exp 32 * (3 * (Z_lo : ℝ))
      have hBs_ge : Real.exp 32 ≤ B_shell := by
        dsimp [B_shell]
        have hZ1 : (1 : ℝ) ≤ (Z_lo : ℝ) := by exact_mod_cast (by omega : 1 ≤ Z_lo)
        have : (1 : ℝ) ≤ 3 * (Z_lo : ℝ) := by linarith only [hZ1]
        exact le_mul_of_one_le_right (Real.exp_pos 32).le this
      have h2Z_Bs : 2 * Z_lo ≤ Nat.floor B_shell := by
        refine Nat.le_floor ?_
        dsimp [B_shell]
        have he : (33 : ℝ) ≤ Real.exp 32 :=
          (by norm_num : (33 : ℝ) ≤ 32 + 1).trans (Real.add_one_le_exp 32)
        have hZ0 : (0 : ℝ) ≤ (Z_lo : ℝ) := Nat.cast_nonneg Z_lo
        push_cast; nlinarith only [he, hZ0]
      have hX₀_Bs : X₀ ≤ Nat.floor B_shell :=
        (show X₀ ≤ 2 * Z_lo by omega).trans h2Z_Bs
      have hlog_Bs30 : (Real.log B_shell) ^ 30 ≤ ((546 : ℝ) ^ 30) * q16 :=
        log_exp32_mul_pow30_le_q16 (by omega : 1 ≤ Z_lo)
      have hlog_Bs24 : (Real.log B_shell) ^ 24 ≤ ((546 : ℝ) ^ 30) * q16 := by
        have hBs_log1 : 1 ≤ Real.log B_shell := by
          have : 32 ≤ Real.log B_shell := by
            rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hBs_ge
          linarith
        exact (pow_le_pow_right₀ hBs_log1 (by omega : 24 ≤ 30)).trans hlog_Bs30
      have h546_10 : ((546 : ℝ) ^ 30) ≤ (10 : ℝ) ^ 90 := by
        calc (546 : ℝ) ^ 30 ≤ ((10 : ℝ) ^ 3) ^ 30 :=
              pow_le_pow_left₀ (by norm_num) (by norm_num : (546 : ℝ) ≤ 10 ^ 3) 30
          _ = (10 : ℝ) ^ 90 := pow_mul_eq (by omega)
      let dOf (n ℓ_z : ℕ) (x : ℤ × ℤ) : ℕ :=
        Int.gcd (uOf n ℓ_z x).1 (uOf n ℓ_z x).2
      let jOf (n ℓ_z : ℕ) (x : ℤ × ℤ) : ℕ :=
        Nat.log 2 (MaxNorm2 (u0Of n ℓ_z x))
      let J_grid := (Finset.range (Nat.log 2 Z_lo + 1)).filter
        (fun j => ((2 ^ j : ℕ) : ℝ) ≤ 3 * ((Real.log B) ^ 10) * (qZ ^ 3) ∧ 2 ^ j ≤ Z_lo)
      have hJ_card : (J_grid.card : ℝ) ≤ 8 * Real.log B := by
        have h1 : J_grid.card ≤ (Finset.range (Nat.log 2 Z_lo + 1)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : Nat.log 2 Z_lo + 1 ≤ dyadSteps B := by
          unfold dyadSteps
          exact Nat.add_le_add_right (Nat.log_mono_right ((le_trans (by omega : Z_lo ≤ Z_hi) hZ_B))) 1
        calc (J_grid.card : ℝ) ≤ ((Nat.log 2 Z_lo + 1 : ℕ) : ℝ) := by
              rw [Finset.card_range] at h1; exact_mod_cast h1
          _ ≤ (dyadSteps B : ℝ) := by exact_mod_cast h2
          _ ≤ 8 * Real.log B := dyadSteps_le_eight_log hB
      have hsum_d : (∑ d_u ∈ Finset.Icc 1 Z_lo, (1 : ℝ) / (d_u : ℝ)) ≤ 2 * Real.log B := by
        have hZr : (Z_lo : ℝ) ≤ B :=
          (by exact_mod_cast (le_trans (by omega : Z_lo ≤ Z_hi) hZ_B) : (Z_lo : ℝ) ≤ (Nat.floor B : ℝ)).trans
            (Nat.floor_le hB_pos.le)
        have hlogZ : Real.log (Z_lo : ℝ) ≤ Real.log B := Real.log_le_log hZ_pos hZr
        exact (sum_inv_Icc_le_one_add_log (by omega : 1 ≤ Z_lo)).trans (by linarith)
      have hsubB_le :
          (∑ n ∈ Finset.Icc 1 N_max,
            ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
              ∑ x ∈ canonAnnulusFinset X_lo X_hi,
                if sQuad (u0Of n ℓ_z x) x ≠ 0 then
                  (40000000 * B * ((Real.log B) ^ 7)) /
                    ((ℓ_z : ℝ) * (MaxNorm2 (uOf n ℓ_z x) : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ))
                else 0) ≤
            ((10 : ℝ) ^ 148 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 6) := by
        rw [Finset.sum_comm]
        have hℓ_fiber : ∀ ℓ_z ∈ Finset.Icc 1 (L_sub B),
            (∑ n ∈ Finset.Icc 1 N_max,
              ∑ x ∈ canonAnnulusFinset X_lo X_hi,
                if sQuad (u0Of n ℓ_z x) x ≠ 0 then
                  (40000000 * B * ((Real.log B) ^ 7)) /
                    ((ℓ_z : ℝ) * (MaxNorm2 (uOf n ℓ_z x) : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ))
                else 0) ≤
              (((10 : ℝ) ^ 143 * divisorsPow16Const * B) / ((Real.log B) ^ 11)) *
                (((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ)) := by
          intro ℓ_z hℓ
          have hℓ1 : 1 ≤ ℓ_z := (Finset.mem_Icc.mp hℓ).1
          have hℓ_r : (0 : ℝ) < (ℓ_z : ℝ) := by exact_mod_cast hℓ1
          let NX_B := (Finset.Icc 1 N_max ×ˢ canonAnnulusFinset X_lo X_hi).filter
            (fun nx => sQuad (u0Of nx.1 ℓ_z nx.2) nx.2 ≠ 0)
          have hlhs_nx :
              (∑ n ∈ Finset.Icc 1 N_max,
                ∑ x ∈ canonAnnulusFinset X_lo X_hi,
                  if sQuad (u0Of n ℓ_z x) x ≠ 0 then
                    (40000000 * B * ((Real.log B) ^ 7)) /
                      ((ℓ_z : ℝ) * (MaxNorm2 (uOf n ℓ_z x) : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ))
                  else 0) =
              ∑ nx ∈ NX_B,
                (40000000 * B * ((Real.log B) ^ 7)) /
                  ((ℓ_z : ℝ) * (MaxNorm2 (uOf nx.1 ℓ_z nx.2) : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) := by
            dsimp [NX_B]
            rw [Finset.sum_filter, Finset.sum_product]
          rw [hlhs_nx]
          have hmaps_dj : ∀ nx ∈ NX_B,
              (dOf nx.1 ℓ_z nx.2, jOf nx.1 ℓ_z nx.2) ∈ Finset.Icc 1 Z_lo ×ˢ J_grid := by
            intro ⟨n, x⟩ hnx
            dsimp only
            obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hnx
            obtain ⟨hn, hx⟩ := Finset.mem_product.mp hprod
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            obtain ⟨_, hcan_x, _, _⟩ := Finset.mem_filter.mp hx
            set m := M₀ * n
            have hm_pos : 1 ≤ m := Nat.mul_pos hM₀ hn1
            set m' := m / Nat.gcd m ℓ_z
            have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m ℓ_z))
              (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left m ℓ_z) hm_pos)
            obtain ⟨_, hdet, hdvd_vu, hu_pos, _, _, _, _, _⟩ :=
              canonGaussBasis_sq_spec hcan_x hm'_pos
            obtain ⟨hd1, _, _, _, hu_norm_eq, _⟩ :=
              gaussBasis_canonVec_dvd hm'_pos hdet hdvd_vu hu_pos
            obtain ⟨hu_up_r, hu_up_Z⟩ := hu_upper n hn ℓ_z hℓ x hx
            have hu0_pos : 1 ≤ MaxNorm2 (u0Of n ℓ_z x) := by
              by_contra h0; have hz0 : MaxNorm2 (u0Of n ℓ_z x) = 0 := by omega
              dsimp [uOf, u0Of] at hu_norm_eq hz0 hu_pos
              rw [hu_norm_eq, hz0, mul_zero] at hu_pos; omega
            have hd_hi : dOf n ℓ_z x ≤ Z_lo := by
              dsimp [dOf, uOf, u0Of] at hu_norm_eq hu0_pos hu_up_Z ⊢
              exact (Nat.le_mul_of_pos_right _ hu0_pos).trans (hu_norm_eq ▸ hu_up_Z)
            have hu0_hi : MaxNorm2 (u0Of n ℓ_z x) ≤ Z_lo := by
              dsimp [uOf, u0Of] at hu_norm_eq hd1 hu_up_Z ⊢
              exact (Nat.le_mul_of_pos_left _ hd1).trans (hu_norm_eq ▸ hu_up_Z)
            have hu0_up_r : (MaxNorm2 (u0Of n ℓ_z x) : ℝ) ≤ 3 * ((Real.log B) ^ 10) * (qZ ^ 3) := by
              have h1 : MaxNorm2 (u0Of n ℓ_z x) ≤ MaxNorm2 (uOf n ℓ_z x) := by
                dsimp [uOf, u0Of] at hu_norm_eq hd1 ⊢
                rw [hu_norm_eq]; exact Nat.le_mul_of_pos_left _ hd1
              exact (by exact_mod_cast h1 : (MaxNorm2 (u0Of n ℓ_z x) : ℝ) ≤ _).trans hu_up_r
            have hj_le : jOf n ℓ_z x ≤ Nat.log 2 Z_lo := Nat.log_mono_right hu0_hi
            have h2j_le_u0 : 2 ^ (jOf n ℓ_z x) ≤ MaxNorm2 (u0Of n ℓ_z x) :=
              Nat.pow_log_le_self 2 (by omega)
            refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_hi⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                (by exact_mod_cast h2j_le_u0 : ((2 ^ (jOf n ℓ_z x) : ℕ) : ℝ) ≤ _).trans hu0_up_r,
                h2j_le_u0.trans hu0_hi⟩⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps_dj]
          have hdj_bound : ∀ dj ∈ Finset.Icc 1 Z_lo ×ˢ J_grid,
              (∑ nx ∈ NX_B.filter (fun nx => (dOf nx.1 ℓ_z nx.2, jOf nx.1 ℓ_z nx.2) = dj),
                (40000000 * B * ((Real.log B) ^ 7)) /
                  ((ℓ_z : ℝ) * (MaxNorm2 (uOf nx.1 ℓ_z nx.2) : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ))) ≤
              (((10 : ℝ) ^ 141 * divisorsPow16Const * B) / ((Real.log B) ^ 13)) *
                ((1 : ℝ) / (dj.1 : ℝ)) * (((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ)) := by
            intro ⟨d_u, j⟩ hdj
            obtain ⟨hd_icc, hj_mem⟩ := Finset.mem_product.mp hdj
            obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd_icc
            obtain ⟨_, hU₀_qZ, hU₀_Z⟩ := Finset.mem_filter.mp hj_mem
            have hd_r : (0 : ℝ) < (d_u : ℝ) := by exact_mod_cast hd1
            let U₀ := 2 ^ j
            have hU₀_pos : 1 ≤ U₀ := Nat.one_le_pow j 2 (by norm_num)
            have hU₀_r : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast hU₀_pos
            have hU₀_Bs : U₀ ≤ Nat.floor B_shell :=
              (hU₀_Z.trans (Nat.le_mul_of_pos_left Z_lo (by norm_num : 0 < 2))).trans h2Z_Bs
            let Fib_dj := NX_B.filter (fun nx => (dOf nx.1 ℓ_z nx.2, jOf nx.1 ℓ_z nx.2) = (d_u, j))
            let U_sh := (intBox2 (2 * U₀)).filter fun u => U₀ ≤ MaxNorm2 u ∧ MaxNorm2 u < 2 * U₀
            let XU_sh := (X_shell ×ˢ U_sh).filter fun xu => sQuad xu.2 xu.1 ≠ 0
            let Tgt_dj : Finset (((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × ℕ)) :=
              XU_sh.biUnion fun xu =>
                ((sQuad xu.2 xu.1).natAbs.divisors ×ˢ ℓ_z.divisors).image fun qg => (xu, qg)
            let ψ (nx : ℕ × (ℤ × ℤ)) : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × ℕ) :=
              let m := M₀ * nx.1
              let g_ℓ := Nat.gcd m ℓ_z
              let m' := m / g_ℓ
              ((nx.2, u0Of nx.1 ℓ_z nx.2), (m' / d_u, g_ℓ))
            have hψ_maps : Fib_dj.image ψ ⊆ Tgt_dj := by
              intro y hy
              obtain ⟨⟨n, x⟩, hfib, rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨hnx, hdjeq⟩ := Finset.mem_filter.mp hfib
              have hd_eq : dOf n ℓ_z x = d_u := congrArg Prod.fst hdjeq
              have hj_eq : jOf n ℓ_z x = j := congrArg Prod.snd hdjeq
              obtain ⟨hprod, hs_ne⟩ := Finset.mem_filter.mp hnx
              obtain ⟨hn, hx⟩ := Finset.mem_product.mp hprod
              have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              obtain ⟨_, hcan_x, _, _⟩ := Finset.mem_filter.mp hx
              set m := M₀ * n
              have hm_pos : 1 ≤ m := Nat.mul_pos hM₀ hn1
              set g_ℓ := Nat.gcd m ℓ_z
              set m' := m / g_ℓ
              have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m ℓ_z))
                (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left m ℓ_z) hm_pos)
              obtain ⟨_, hdet, hdvd_vu, hu_pos, _, _, _, _, _⟩ :=
                canonGaussBasis_sq_spec hcan_x hm'_pos
              obtain ⟨_, _, _, _, hu_norm_eq, hq_dvd⟩ :=
                gaussBasis_canonVec_dvd hm'_pos hdet hdvd_vu hu_pos
              have hF1_eq : F1Int (x.1 ^ 2, x.2 ^ 2) (u0Of n ℓ_z x) = sQuad (u0Of n ℓ_z x) x := by
                unfold F1Int sQuad; dsimp; ring
              have hq_nat : (m' / d_u) ∣ (sQuad (u0Of n ℓ_z x) x).natAbs := by
                dsimp [dOf, uOf, u0Of] at hd_eq hq_dvd
                rw [hd_eq, hF1_eq] at hq_dvd
                exact Int.ofNat_dvd_left.mp hq_dvd
              have hu0_pos : 1 ≤ MaxNorm2 (u0Of n ℓ_z x) := by
                by_contra h0; have hz0 : MaxNorm2 (u0Of n ℓ_z x) = 0 := by omega
                dsimp [uOf, u0Of] at hu_norm_eq hz0 hu_pos
                rw [hu_norm_eq, hz0, mul_zero] at hu_pos; omega
              have hu0_lo : U₀ ≤ MaxNorm2 (u0Of n ℓ_z x) := by
                dsimp [U₀]; rw [← hj_eq]; exact Nat.pow_log_le_self 2 (by omega)
              have hu0_hi : MaxNorm2 (u0Of n ℓ_z x) < 2 * U₀ := by
                dsimp [U₀]; rw [← hj_eq, mul_comm 2, ← pow_succ]
                exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
              refine Finset.mem_biUnion.mpr ⟨(x, u0Of n ℓ_z x),
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hX_sub hx,
                  Finset.mem_filter.mpr ⟨mem_intBox2_iff.mpr (le_of_lt hu0_hi), hu0_lo, hu0_hi⟩⟩,
                  hs_ne⟩, ?_⟩
              refine Finset.mem_image.mpr ⟨(m' / d_u, g_ℓ), Finset.mem_product.mpr
                ⟨Nat.mem_divisors.mpr ⟨hq_nat, Int.natAbs_ne_zero.mpr hs_ne⟩,
                 Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m ℓ_z, by omega⟩⟩, rfl⟩
            have hψ_inj : Set.InjOn ψ (Fib_dj : Set (ℕ × (ℤ × ℤ))) := by
              intro ⟨n₁, x₁⟩ h1 ⟨n₂, x₂⟩ h2 heq
              have hx_eq : x₁ = x₂ := congrArg (fun t => t.1.1) heq
              have hq_eq := congrArg (fun t => t.2.1) heq
              have hg_eq := congrArg (fun t => t.2.2) heq
              dsimp [ψ] at hq_eq hg_eq
              subst hx_eq
              obtain ⟨hnx1, hdj1⟩ := Finset.mem_filter.mp h1
              obtain ⟨hnx2, hdj2⟩ := Finset.mem_filter.mp h2
              have hn1 : 1 ≤ n₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hnx1).1).1).1
              have hn2 : 1 ≤ n₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hnx2).1).1).1
              have hx_mem := (Finset.mem_product.mp (Finset.mem_filter.mp hnx1).1).2
              obtain ⟨_, hcan_x, _, _⟩ := Finset.mem_filter.mp hx_mem
              have hd_eq1 : dOf n₁ ℓ_z x₁ = d_u := congrArg Prod.fst hdj1
              have hd_eq2 : dOf n₂ ℓ_z x₁ = d_u := congrArg Prod.fst hdj2
              set m₁ := M₀ * n₁; set m₂ := M₀ * n₂
              have hm1_pos : 1 ≤ m₁ := Nat.mul_pos hM₀ hn1
              have hm2_pos : 1 ≤ m₂ := Nat.mul_pos hM₀ hn2
              set m₁' := m₁ / Nat.gcd m₁ ℓ_z; set m₂' := m₂ / Nat.gcd m₂ ℓ_z
              have hm1'_pos : 1 ≤ m₁' := Nat.div_pos (Nat.le_of_dvd hm1_pos (Nat.gcd_dvd_left m₁ ℓ_z))
                (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left m₁ ℓ_z) hm1_pos)
              have hm2'_pos : 1 ≤ m₂' := Nat.div_pos (Nat.le_of_dvd hm2_pos (Nat.gcd_dvd_left m₂ ℓ_z))
                (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left m₂ ℓ_z) hm2_pos)
              obtain ⟨_, hdet1, hdvd1, hup1, _, _, _, _, _⟩ :=
                canonGaussBasis_sq_spec hcan_x hm1'_pos
              obtain ⟨_, hd_dvd1, _, _, _, _⟩ := gaussBasis_canonVec_dvd hm1'_pos hdet1 hdvd1 hup1
              obtain ⟨_, hdet2, hdvd2, hup2, _, _, _, _, _⟩ :=
                canonGaussBasis_sq_spec hcan_x hm2'_pos
              obtain ⟨_, hd_dvd2, _, _, _, _⟩ := gaussBasis_canonVec_dvd hm2'_pos hdet2 hdvd2 hup2
              dsimp [dOf, uOf] at hd_eq1 hd_eq2
              rw [hd_eq1] at hd_dvd1; rw [hd_eq2] at hd_dvd2
              have hm'_eq : m₁' = m₂' := by
                calc m₁' = d_u * (m₁' / d_u) := (Nat.mul_div_cancel' hd_dvd1).symm
                  _ = d_u * (m₂' / d_u) := by rw [hq_eq]
                  _ = m₂' := Nat.mul_div_cancel' hd_dvd2
              have hm_eq : m₁ = m₂ := by
                calc m₁ = m₁' * Nat.gcd m₁ ℓ_z := (Nat.div_mul_cancel (Nat.gcd_dvd_left m₁ ℓ_z)).symm
                  _ = m₂' * Nat.gcd m₂ ℓ_z := by rw [hm'_eq, hg_eq]
                  _ = m₂ := Nat.div_mul_cancel (Nat.gcd_dvd_left m₂ ℓ_z)
              exact Prod.ext (Nat.eq_of_mul_eq_mul_left hM₀ hm_eq) rfl
            have hcard_fib : (Fib_dj.card : ℝ) ≤
                ((ℓ_z.divisors.card : ℕ) : ℝ) *
                  ∑ xu ∈ XU_sh, ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ) := by
              have h1 : Fib_dj.card ≤ Tgt_dj.card := by
                rw [← Finset.card_image_of_injOn hψ_inj]; exact Finset.card_le_card hψ_maps
              have h2 : Tgt_dj.card ≤ ∑ xu ∈ XU_sh,
                  (sQuad xu.2 xu.1).natAbs.divisors.card * ℓ_z.divisors.card := by
                dsimp [Tgt_dj]
                refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun xu _ => ?_)
                exact Finset.card_image_le.trans (Finset.card_product _ _).le
              calc (Fib_dj.card : ℝ)
                  ≤ ((∑ xu ∈ XU_sh,
                      (sQuad xu.2 xu.1).natAbs.divisors.card * ℓ_z.divisors.card : ℕ) : ℝ) := by
                    exact_mod_cast (h1.trans h2)
                _ = ((ℓ_z.divisors.card : ℕ) : ℝ) *
                      ∑ xu ∈ XU_sh, ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ) := by
                    push_cast; rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
            have hxu_tau :
                (∑ xu ∈ XU_sh, ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ)) ≤
                  8 * (10 : ℝ) ^ 42 * divisorsPow16Const * ((10 : ℝ) ^ 90 * q16) *
                    (((X_lo : ℝ) ^ 2) * ((U₀ : ℝ) ^ 2)) := by
              let U_nsq := (intBox2 (2 * U₀)).filter fun u =>
                U₀ ≤ MaxNorm2 u ∧ MaxNorm2 u < 2 * U₀ ∧ ¬ IsSquare (u.1 * u.2)
              let U_sq := (intBox2 (2 * U₀)).filter fun u =>
                U₀ ≤ MaxNorm2 u ∧ MaxNorm2 u < 2 * U₀ ∧ IsSquare (u.1 * u.2)
              have hsplit_u :
                  (∑ xu ∈ XU_sh, ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ)) ≤
                    (∑ xu ∈ X_shell ×ˢ U_nsq,
                      ((∑ m ∈ (sQuad xu.2 xu.1).natAbs.divisors, m.divisors.card : ℕ) : ℝ)) +
                    (∑ xu ∈ (X_shell ×ˢ U_sq).filter (fun xu => sQuad xu.2 xu.1 ≠ 0),
                      ((sQuad xu.2 xu.1).natAbs.divisors.card : ℝ)) := by
                rw [← Finset.sum_filter_add_sum_filter_not XU_sh
                  (fun xu => IsSquare (xu.2.1 * xu.2.2)), add_comm]
                refine add_le_add ?_ ?_
                · have hs1 : XU_sh.filter (fun xu => ¬ IsSquare (xu.2.1 * xu.2.2)) ⊆
                      X_shell ×ˢ U_nsq := by
                    intro ⟨x, u⟩ hxu
                    obtain ⟨hp, hnsq⟩ := Finset.mem_filter.mp hxu
                    obtain ⟨hx, hu⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                    obtain ⟨hub, hu1, hu2⟩ := Finset.mem_filter.mp hu
                    exact Finset.mem_product.mpr ⟨hx, Finset.mem_filter.mpr ⟨hub, hu1, hu2, hnsq⟩⟩
                  exact le_trans
                    (Finset.sum_le_sum_of_subset_of_nonneg hs1 (fun _ _ _ => Nat.cast_nonneg _))
                    (Finset.sum_le_sum fun xu _ =>
                      Nat.cast_le.mpr (divisors_card_le_sum_divisors_card (sQuad xu.2 xu.1).natAbs))
                · have hs2 : XU_sh.filter (fun xu => IsSquare (xu.2.1 * xu.2.2)) ⊆
                      (X_shell ×ˢ U_sq).filter (fun xu => sQuad xu.2 xu.1 ≠ 0) := by
                    intro ⟨x, u⟩ hxu
                    obtain ⟨hp, hsq⟩ := Finset.mem_filter.mp hxu
                    obtain ⟨hprod, hs_ne⟩ := Finset.mem_filter.mp hp
                    obtain ⟨hx, hu⟩ := Finset.mem_product.mp hprod
                    obtain ⟨hub, hu1, hu2⟩ := Finset.mem_filter.mp hu
                    exact Finset.mem_filter.mpr
                      ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_filter.mpr ⟨hub, hu1, hu2, hsq⟩⟩, hs_ne⟩
                  exact Finset.sum_le_sum_of_subset_of_nonneg hs2 (fun _ _ _ => Nat.cast_nonneg _)
              have hnsq := sum_tau2_sQuad_any_nonSquare_u_le hBs_ge (le_trans (by omega) hX₀_ge2)
                hU₀_pos hX₀_Bs hU₀_Bs
              have hsq := sum_tau_sQuad_isSquare_ne_zero_le hBs_ge hX₀_ge2 hU₀_pos hX₀_Bs hU₀_Bs
              have h10_38_42 : (10 : ℝ) ^ 38 ≤ (10 : ℝ) ^ 42 :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have hlog24_90 : (Real.log B_shell) ^ 24 ≤ (10 : ℝ) ^ 90 * q16 :=
                hlog_Bs24.trans (mul_le_mul_of_nonneg_right h546_10 (Real.sqrt_nonneg _))
              have hlog30_90 : (Real.log B_shell) ^ 30 ≤ (10 : ℝ) ^ 90 * q16 :=
                hlog_Bs30.trans (mul_le_mul_of_nonneg_right h546_10 (Real.sqrt_nonneg _))
              have hU1_U2 : (U₀ : ℝ) ≤ (U₀ : ℝ) ^ 2 := by
                have h1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀_pos
                nlinarith only [h1]
              have hX0_4 : ((X₀ : ℝ) ^ 2) ≤ 4 * ((X_lo : ℝ) ^ 2) := by
                have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX₀_r 2
                linarith only [h1]
              have hterm1 :
                  (10 : ℝ) ^ 38 * divisorsPow16Const * ((Real.log B_shell) ^ 24) *
                    (((X₀ : ℝ) ^ 2) * ((U₀ : ℝ) ^ 2)) ≤
                  4 * (10 : ℝ) ^ 42 * divisorsPow16Const * ((10 : ℝ) ^ 90 * q16) *
                    (((X_lo : ℝ) ^ 2) * ((U₀ : ℝ) ^ 2)) := by
                have ha : (10 : ℝ) ^ 38 * divisorsPow16Const * ((Real.log B_shell) ^ 24) ≤
                    (10 : ℝ) ^ 42 * divisorsPow16Const * ((10 : ℝ) ^ 90 * q16) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right h10_38_42 hC16_nn) hlog24_90
                    (pow_nonneg (Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 32 + 1).trans
                      ((Real.add_one_le_exp 32).trans hBs_ge))) 24)
                    (mul_nonneg (h10_nn 42) hC16_nn)
                have hb : ((X₀ : ℝ) ^ 2) * ((U₀ : ℝ) ^ 2) ≤ 4 * (((X_lo : ℝ) ^ 2) * ((U₀ : ℝ) ^ 2)) := by
                  nlinarith only [hX0_4, sq_nonneg (U₀ : ℝ)]
                calc (10 : ℝ) ^ 38 * divisorsPow16Const * ((Real.log B_shell) ^ 24) *
                        (((X₀ : ℝ) ^ 2) * ((U₀ : ℝ) ^ 2))
                    ≤ ((10 : ℝ) ^ 42 * divisorsPow16Const * ((10 : ℝ) ^ 90 * q16)) *
                        (4 * (((X_lo : ℝ) ^ 2) * ((U₀ : ℝ) ^ 2))) :=
                      mul_le_mul ha hb (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                        (mul_nonneg (mul_nonneg (h10_nn 42) hC16_nn)
                          (mul_nonneg (h10_nn 90) (Real.sqrt_nonneg _)))
                  _ = 4 * (10 : ℝ) ^ 42 * divisorsPow16Const * ((10 : ℝ) ^ 90 * q16) *
                        (((X_lo : ℝ) ^ 2) * ((U₀ : ℝ) ^ 2)) := by
                      generalize (10 : ℝ) ^ 42 = c1; generalize (10 : ℝ) ^ 90 = c2; ring
              have hterm2 :
                  (10 : ℝ) ^ 42 * ((Real.log B_shell) ^ 30) * (((X₀ : ℝ) ^ 2) * (U₀ : ℝ)) ≤
                  4 * (10 : ℝ) ^ 42 * divisorsPow16Const * ((10 : ℝ) ^ 90 * q16) *
                    (((X_lo : ℝ) ^ 2) * ((U₀ : ℝ) ^ 2)) := by
                have ha : (10 : ℝ) ^ 42 * ((Real.log B_shell) ^ 30) ≤
                    (10 : ℝ) ^ 42 * divisorsPow16Const * ((10 : ℝ) ^ 90 * q16) := by
                  have h1 : (10 : ℝ) ^ 42 ≤ (10 : ℝ) ^ 42 * divisorsPow16Const :=
                    le_mul_of_one_le_right (h10_nn 42) hC16
                  exact mul_le_mul h1 hlog30_90
                    (pow_nonneg (Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 32 + 1).trans
                      ((Real.add_one_le_exp 32).trans hBs_ge))) 30)
                    (mul_nonneg (h10_nn 42) hC16_nn)
                have hb : ((X₀ : ℝ) ^ 2) * (U₀ : ℝ) ≤ 4 * (((X_lo : ℝ) ^ 2) * ((U₀ : ℝ) ^ 2)) := by
                  calc ((X₀ : ℝ) ^ 2) * (U₀ : ℝ) ≤ (4 * ((X_lo : ℝ) ^ 2)) * ((U₀ : ℝ) ^ 2) :=
                        mul_le_mul hX0_4 hU1_U2 (Nat.cast_nonneg _) (by positivity)
                    _ = 4 * (((X_lo : ℝ) ^ 2) * ((U₀ : ℝ) ^ 2)) := by ring
                calc (10 : ℝ) ^ 42 * ((Real.log B_shell) ^ 30) * (((X₀ : ℝ) ^ 2) * (U₀ : ℝ))
                    ≤ ((10 : ℝ) ^ 42 * divisorsPow16Const * ((10 : ℝ) ^ 90 * q16)) *
                        (4 * (((X_lo : ℝ) ^ 2) * ((U₀ : ℝ) ^ 2))) :=
                      mul_le_mul ha hb (by exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
                        (mul_nonneg (mul_nonneg (h10_nn 42) hC16_nn)
                          (mul_nonneg (h10_nn 90) (Real.sqrt_nonneg _)))
                  _ = 4 * (10 : ℝ) ^ 42 * divisorsPow16Const * ((10 : ℝ) ^ 90 * q16) *
                        (((X_lo : ℝ) ^ 2) * ((U₀ : ℝ) ^ 2)) := by
                      generalize (10 : ℝ) ^ 42 = c1; generalize (10 : ℝ) ^ 90 = c2; ring
              refine hsplit_u.trans ((add_le_add (hnsq.trans hterm1) (hsq.trans hterm2)).trans_eq ?_)
              generalize (10 : ℝ) ^ 42 = c1; generalize (10 : ℝ) ^ 90 = c2; ring
            have hu_fib_ge : ∀ nx ∈ Fib_dj,
                (d_u : ℝ) * (U₀ : ℝ) ≤ (MaxNorm2 (uOf nx.1 ℓ_z nx.2) : ℝ) := by
              intro ⟨n, x⟩ hfib
              obtain ⟨hnx, hdjeq⟩ := Finset.mem_filter.mp hfib
              have hd_eq : dOf n ℓ_z x = d_u := congrArg Prod.fst hdjeq
              have hj_eq : jOf n ℓ_z x = j := congrArg Prod.snd hdjeq
              obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hnx
              obtain ⟨hn, hx⟩ := Finset.mem_product.mp hprod
              have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              obtain ⟨_, hcan_x, _, _⟩ := Finset.mem_filter.mp hx
              set m := M₀ * n
              have hm_pos : 1 ≤ m := Nat.mul_pos hM₀ hn1
              set m' := m / Nat.gcd m ℓ_z
              have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m ℓ_z))
                (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left m ℓ_z) hm_pos)
              obtain ⟨_, hdet, hdvd_vu, hu_pos, _, _, _, _, _⟩ :=
                canonGaussBasis_sq_spec hcan_x hm'_pos
              obtain ⟨_, _, _, _, hu_norm_eq, _⟩ :=
                gaussBasis_canonVec_dvd hm'_pos hdet hdvd_vu hu_pos
              have hu0_pos : 1 ≤ MaxNorm2 (u0Of n ℓ_z x) := by
                by_contra h0; have hz0 : MaxNorm2 (u0Of n ℓ_z x) = 0 := by omega
                dsimp [uOf, u0Of] at hu_norm_eq hz0 hu_pos
                rw [hu_norm_eq, hz0, mul_zero] at hu_pos; omega
              have hu0_lo : U₀ ≤ MaxNorm2 (u0Of n ℓ_z x) := by
                dsimp [U₀]; rw [← hj_eq]; exact Nat.pow_log_le_self 2 (by omega)
              have hnat : d_u * U₀ ≤ MaxNorm2 (uOf n ℓ_z x) := by
                dsimp [dOf, uOf, u0Of] at hd_eq hu_norm_eq ⊢
                rw [hu_norm_eq, hd_eq]; exact Nat.mul_le_mul_left d_u hu0_lo
              exact_mod_cast hnat
            have hq16_pos : 0 < q16 := lt_of_lt_of_le (pow_pos hL_pos 10) hq16_ge
            have hqZ_pos : 0 < qZ := lt_of_lt_of_le (pow_pos hL_pos 40) hqZ_ge
            have hratio_L :
                ((Real.log B) ^ 7) * q16 * ((U₀ : ℝ) / (Z_lo : ℝ)) ≤
                  3 / ((Real.log B) ^ 13) := by
              have hUZ : (U₀ : ℝ) / (Z_lo : ℝ) ≤ (3 * ((Real.log B) ^ 10)) / (q16 ^ 4) := by
                calc (U₀ : ℝ) / (Z_lo : ℝ)
                    ≤ (3 * ((Real.log B) ^ 10) * (qZ ^ 3)) / (qZ ^ 4) := by
                      rw [hqZ4]; exact div_le_div_of_nonneg_right hU₀_qZ hZ_pos.le
                  _ = (3 * ((Real.log B) ^ 10)) / qZ := by
                      field_simp [hqZ_pos.ne']
                  _ = (3 * ((Real.log B) ^ 10)) / (q16 ^ 4) := by rw [hq16_4]
              have hq16_3 : (Real.log B) ^ 30 ≤ q16 ^ 3 := by
                calc (Real.log B) ^ 30 = ((Real.log B) ^ 10) ^ 3 := by ring
                  _ ≤ q16 ^ 3 := pow_le_pow_left₀ (by positivity) hq16_ge 3
              calc ((Real.log B) ^ 7) * q16 * ((U₀ : ℝ) / (Z_lo : ℝ))
                  ≤ ((Real.log B) ^ 7) * q16 * ((3 * ((Real.log B) ^ 10)) / (q16 ^ 4)) :=
                    mul_le_mul_of_nonneg_left hUZ (mul_nonneg (pow_nonneg hL_pos.le 7) (Real.sqrt_nonneg _))
                _ = (3 * ((Real.log B) ^ 17)) / (q16 ^ 3) := by
                    field_simp [hq16_pos.ne']
                _ ≤ (3 * ((Real.log B) ^ 17)) / ((Real.log B) ^ 30) :=
                    div_le_div_of_nonneg_left (by positivity) (pow_pos hL_pos 30) hq16_3
                _ = 3 / ((Real.log B) ^ 13) := by
                    have h30 : (Real.log B) ^ 30 = (Real.log B) ^ 17 * ((Real.log B) ^ 13) :=
                      (pow_add_eq (by omega)).symm
                    rw [h30]
                    have h17_ne : (Real.log B) ^ 17 ≠ 0 := pow_ne_zero 17 hL_pos.ne'
                    have h13_ne : (Real.log B) ^ 13 ≠ 0 := pow_ne_zero 13 hL_pos.ne'
                    generalize (Real.log B) ^ 17 = a at h17_ne ⊢
                    generalize (Real.log B) ^ 13 = b at h13_ne ⊢
                    field_simp [h17_ne, h13_ne]
            have hc_141 : (960000000 : ℝ) * (10 : ℝ) ^ 42 * (10 : ℝ) ^ 90 ≤ (10 : ℝ) ^ 141 := by
              have h9 : (960000000 : ℝ) ≤ (10 : ℝ) ^ 9 := by norm_num
              calc (960000000 : ℝ) * (10 : ℝ) ^ 42 * (10 : ℝ) ^ 90
                  ≤ (10 : ℝ) ^ 9 * (10 : ℝ) ^ 42 * (10 : ℝ) ^ 90 :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right h9 (h10_nn 42)) (h10_nn 90)
                _ = (10 : ℝ) ^ 141 := by rw [pow_add_eq (by omega : 9 + 42 = 51), pow_add_eq (by omega : 51 + 90 = 141)]
            change (∑ nx ∈ Fib_dj, _) ≤
              (((10 : ℝ) ^ 141 * divisorsPow16Const * B) / ((Real.log B) ^ 13)) *
                ((1 : ℝ) / (d_u : ℝ)) * (((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ))
            calc (∑ nx ∈ Fib_dj,
                    (40000000 * B * ((Real.log B) ^ 7)) /
                      ((ℓ_z : ℝ) * (MaxNorm2 (uOf nx.1 ℓ_z nx.2) : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)))
                ≤ ∑ _nx ∈ Fib_dj,
                    (40000000 * B * ((Real.log B) ^ 7)) /
                      ((ℓ_z : ℝ) * ((d_u : ℝ) * (U₀ : ℝ)) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) := by
                  refine Finset.sum_le_sum fun nx hnx =>
                    div_le_div_of_nonneg_left (by positivity) (by positivity)
                      (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left (hu_fib_ge nx hnx) hℓ_r.le)
                          (sq_nonneg _)) hZ_pos.le)
              _ = (Fib_dj.card : ℝ) *
                    ((40000000 * B * ((Real.log B) ^ 7)) /
                      ((ℓ_z : ℝ) * ((d_u : ℝ) * (U₀ : ℝ)) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (((ℓ_z.divisors.card : ℕ) : ℝ) *
                    (8 * (10 : ℝ) ^ 42 * divisorsPow16Const * ((10 : ℝ) ^ 90 * q16) *
                      (((X_lo : ℝ) ^ 2) * ((U₀ : ℝ) ^ 2)))) *
                    ((40000000 * B * ((Real.log B) ^ 7)) /
                      ((ℓ_z : ℝ) * ((d_u : ℝ) * (U₀ : ℝ)) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ))) :=
                  mul_le_mul_of_nonneg_right
                    (hcard_fib.trans (mul_le_mul_of_nonneg_left hxu_tau (Nat.cast_nonneg _)))
                    (by positivity)
              _ = (320000000 * (10 : ℝ) ^ 42 * (10 : ℝ) ^ 90 * divisorsPow16Const * B) *
                    (((Real.log B) ^ 7) * q16 * ((U₀ : ℝ) / (Z_lo : ℝ))) *
                    ((1 : ℝ) / (d_u : ℝ)) * (((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ)) :=
                  skew_fib_algebra _ _ _ _ _ _ _ _ _ _ _ _ hX_pos.ne' hU₀_r.ne'
              _ ≤ (320000000 * (10 : ℝ) ^ 42 * (10 : ℝ) ^ 90 * divisorsPow16Const * B) *
                    (3 / ((Real.log B) ^ 13)) *
                    ((1 : ℝ) / (d_u : ℝ)) * (((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hratio_L
                        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (h10_nn 42))
                          (h10_nn 90)) hC16_nn) hB_pos.le))
                      (by positivity))
                    (by positivity)
              _ = (((960000000 : ℝ) * (10 : ℝ) ^ 42 * (10 : ℝ) ^ 90 * divisorsPow16Const * B) /
                    ((Real.log B) ^ 13)) *
                    ((1 : ℝ) / (d_u : ℝ)) * (((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ)) := by
                  generalize (10 : ℝ) ^ 42 = c1; generalize (10 : ℝ) ^ 90 = c2
                  generalize (Real.log B) ^ 13 = l13; ring
              _ ≤ (((10 : ℝ) ^ 141 * divisorsPow16Const * B) / ((Real.log B) ^ 13)) *
                    ((1 : ℝ) / (d_u : ℝ)) * (((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (div_le_div_of_nonneg_right
                        (mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_right hc_141 hC16_nn) hB_pos.le)
                        (pow_nonneg hL_pos.le 13))
                      (by positivity))
                    (by positivity)
          have hc_143 : 16 * (10 : ℝ) ^ 141 ≤ (10 : ℝ) ^ 143 := by
            have h2 : (16 : ℝ) ≤ (10 : ℝ) ^ 2 := by norm_num
            calc 16 * (10 : ℝ) ^ 141 ≤ (10 : ℝ) ^ 2 * (10 : ℝ) ^ 141 :=
                  mul_le_mul_of_nonneg_right h2 (h10_nn 141)
              _ = (10 : ℝ) ^ 143 := pow_add_eq (by omega)
          calc (∑ dj ∈ Finset.Icc 1 Z_lo ×ˢ J_grid, _)
              ≤ ∑ dj ∈ Finset.Icc 1 Z_lo ×ˢ J_grid,
                  (((10 : ℝ) ^ 141 * divisorsPow16Const * B) / ((Real.log B) ^ 13)) *
                    ((1 : ℝ) / (dj.1 : ℝ)) * (((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ)) :=
                Finset.sum_le_sum hdj_bound
            _ = (((10 : ℝ) ^ 141 * divisorsPow16Const * B) / ((Real.log B) ^ 13)) *
                  (∑ d_u ∈ Finset.Icc 1 Z_lo, (1 : ℝ) / (d_u : ℝ)) * (J_grid.card : ℝ) *
                  (((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ)) := by
                generalize ((10 : ℝ) ^ 141 * divisorsPow16Const * B) / ((Real.log B) ^ 13) = A
                generalize ((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ) = T
                rw [Finset.sum_product]
                simp_rw [Finset.sum_const, nsmul_eq_mul]
                rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ (((10 : ℝ) ^ 141 * divisorsPow16Const * B) / ((Real.log B) ^ 13)) *
                  (2 * Real.log B) * (8 * Real.log B) *
                  (((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ)) := by
                have hA_nn : 0 ≤ ((10 : ℝ) ^ 141 * divisorsPow16Const * B) / ((Real.log B) ^ 13) :=
                  div_nonneg (mul_nonneg (mul_nonneg (h10_nn 141) hC16_nn) hB_pos.le)
                    (pow_nonneg hL_pos.le 13)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul
                    (mul_le_mul_of_nonneg_left hsum_d hA_nn) hJ_card
                    (Nat.cast_nonneg _) (mul_nonneg hA_nn (by positivity)))
                  (by positivity)
            _ = (((16 * (10 : ℝ) ^ 141 * divisorsPow16Const * B) / ((Real.log B) ^ 11)) *
                  (((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ))) := by
                have h13 : (Real.log B) ^ 13 = (Real.log B) ^ 11 * ((Real.log B) ^ 2) :=
                  (pow_add_eq (by omega)).symm
                rw [h13]
                have h11_ne : (Real.log B) ^ 11 ≠ 0 := pow_ne_zero 11 hL_pos.ne'
                have h2_ne : (Real.log B) ^ 2 ≠ 0 := pow_ne_zero 2 hL_pos.ne'
                generalize (10 : ℝ) ^ 141 = c141
                generalize ((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ) = T
                rw [show ((c141 * divisorsPow16Const * B) / (((Real.log B) ^ 11) * ((Real.log B) ^ 2))) *
                    (2 * Real.log B) * (8 * Real.log B) * T =
                    (((16 * c141 * divisorsPow16Const * B) * ((Real.log B) ^ 2)) /
                      (((Real.log B) ^ 11) * ((Real.log B) ^ 2))) * T by ring]
                rw [mul_div_mul_right _ _ h2_ne]
            _ ≤ (((10 : ℝ) ^ 143 * divisorsPow16Const * B) / ((Real.log B) ^ 11)) *
                  (((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hc_143 hC16_nn) hB_pos.le)
                    (pow_nonneg hL_pos.le 11))
                  (by positivity)
        have hc_148 : (81 ^ 2 : ℝ) * (10 : ℝ) ^ 143 ≤ (10 : ℝ) ^ 148 := by
          have h5 : (81 ^ 2 : ℝ) ≤ (10 : ℝ) ^ 5 := by norm_num
          calc (81 ^ 2 : ℝ) * (10 : ℝ) ^ 143 ≤ (10 : ℝ) ^ 5 * (10 : ℝ) ^ 143 :=
                mul_le_mul_of_nonneg_right h5 (h10_nn 143)
            _ = (10 : ℝ) ^ 148 := pow_add_eq (by omega)
        have hA143_nn : 0 ≤ ((10 : ℝ) ^ 143 * divisorsPow16Const * B) / ((Real.log B) ^ 11) :=
          div_nonneg (mul_nonneg (mul_nonneg (h10_nn 143) hC16_nn) hB_pos.le)
            (pow_nonneg hL_pos.le 11)
        calc (∑ ℓ_z ∈ Finset.Icc 1 (L_sub B), _)
            ≤ ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
                (((10 : ℝ) ^ 143 * divisorsPow16Const * B) / ((Real.log B) ^ 11)) *
                  (((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ)) :=
              Finset.sum_le_sum hℓ_fiber
          _ = (((10 : ℝ) ^ 143 * divisorsPow16Const * B) / ((Real.log B) ^ 11)) *
                ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B), ((ℓ_z.divisors.card : ℕ) : ℝ) / (ℓ_z : ℝ) := by
              rw [← Finset.mul_sum]
          _ ≤ (((10 : ℝ) ^ 143 * divisorsPow16Const * B) / ((Real.log B) ^ 11)) *
                ((81 * Real.log B) ^ 2) :=
              mul_le_mul_of_nonneg_left
                ((sum_divisors_card_div_Icc_le hLs_pos).trans
                  (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hLs_pos)))
                    hlog_Ls81 2))
                hA143_nn
          _ = (((81 ^ 2 : ℝ) * (10 : ℝ) ^ 143 * divisorsPow16Const * B) / ((Real.log B) ^ 9)) := by
              have h11 : (Real.log B) ^ 11 = (Real.log B) ^ 9 * ((Real.log B) ^ 2) :=
                (pow_add_eq (by omega)).symm
              rw [h11]
              have h2_ne : (Real.log B) ^ 2 ≠ 0 := pow_ne_zero 2 hL_pos.ne'
              generalize (10 : ℝ) ^ 143 = c143
              rw [show ((c143 * divisorsPow16Const * B) / (((Real.log B) ^ 9) * ((Real.log B) ^ 2))) *
                  ((81 * Real.log B) ^ 2) =
                  (((81 ^ 2 : ℝ) * c143 * divisorsPow16Const * B) * ((Real.log B) ^ 2)) /
                    (((Real.log B) ^ 9) * ((Real.log B) ^ 2)) by ring]
              exact mul_div_mul_right _ _ h2_ne
          _ ≤ ((10 : ℝ) ^ 148 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 6) := by
              have hC1_2 : divisorsPow16Const ≤ divisorsPow16Const ^ 2 := by
                nlinarith only [hC16]
              have hnum : (81 ^ 2 : ℝ) * (10 : ℝ) ^ 143 * divisorsPow16Const * B ≤
                  (10 : ℝ) ^ 148 * (divisorsPow16Const ^ 2) * B :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hc_148 hC1_2 hC16_nn (h10_nn 148)) hB_pos.le
              exact div_le_div₀
                (mul_nonneg (mul_nonneg (h10_nn 148) (sq_nonneg _)) hB_pos.le)
                hnum (pow_pos hL_pos 6) (pow_le_pow_right₀ (by linarith only [hL]) (by omega))
      have htot_split :
          (∑ n ∈ Finset.Icc 1 N_max,
            ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
              ∑ x ∈ canonAnnulusFinset X_lo X_hi,
                if ¬ isWellZBasis B Z_lo ℓ_z (x.1 ^ 2, x.2 ^ 2) ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z) then
                  |zSublatXSlice B Z_lo Z_hi ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z) ℓ_z
                      (E₀ n) (c_inv n) (S_cut n) x -
                    (1 / ((((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z : ℕ) : ℝ) * ((ℓ_z : ℝ) ^ 2))) *
                      zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x|
                else 0) ≤
          (∑ n ∈ Finset.Icc 1 N_max,
            ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
              ∑ x ∈ canonAnnulusFinset X_lo X_hi,
                if sQuad (u0Of n ℓ_z x) x = 0 then
                  (40000000 * B * ((Real.log B) ^ 7)) /
                    ((ℓ_z : ℝ) * (MaxNorm2 (uOf n ℓ_z x) : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ))
                else 0) +
          (∑ n ∈ Finset.Icc 1 N_max,
            ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
              ∑ x ∈ canonAnnulusFinset X_lo X_hi,
                if sQuad (u0Of n ℓ_z x) x ≠ 0 then
                  (40000000 * B * ((Real.log B) ^ 7)) /
                    ((ℓ_z : ℝ) * (MaxNorm2 (uOf n ℓ_z x) : ℝ) * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ))
                else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun ℓ_z hℓ =>
          Finset.sum_le_sum fun x hx => ?_
        by_cases hnw : ¬ isWellZBasis B Z_lo ℓ_z (x.1 ^ 2, x.2 ^ 2) ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hnw)]
          have hp := hpt_skew n hn ℓ_z hℓ x hx hnw
          by_cases hs : sQuad (u0Of n ℓ_z x) x = 0
          · simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]; exact hp
          · simp only [hs, ne_eq, not_false_eq_true, ↓reduceIte, zero_add]; exact hp
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hnw)]
          by_cases hs : sQuad (u0Of n ℓ_z x) x = 0
          · simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]; positivity
          · simp only [hs, ne_eq, not_false_eq_true, ↓reduceIte, zero_add]; positivity
      have hc_150 : (10 : ℝ) ^ 15 + (10 : ℝ) ^ 148 ≤ (10 : ℝ) ^ 150 := by
        have hp1 : (10 : ℝ) ^ 15 ≤ (10 : ℝ) ^ 148 := pow_le_pow_right₀ (by norm_num) (by omega)
        have hp2 : (2 : ℝ) ≤ (10 : ℝ) ^ 2 := by norm_num
        calc (10 : ℝ) ^ 15 + (10 : ℝ) ^ 148 ≤ (10 : ℝ) ^ 148 + (10 : ℝ) ^ 148 :=
              add_le_add hp1 le_rfl
          _ = 2 * (10 : ℝ) ^ 148 := by generalize (10 : ℝ) ^ 148 = c; ring
          _ ≤ (10 : ℝ) ^ 2 * (10 : ℝ) ^ 148 := mul_le_mul_of_nonneg_right hp2 (h10_nn 148)
          _ = (10 : ℝ) ^ 150 := pow_add_eq (by omega)
      have hC2_1 : (1 : ℝ) ≤ divisorsPow16Const ^ 2 := by nlinarith only [hC16]
      refine htot_split.trans ((add_le_add hsubA_le hsubB_le).trans ?_)
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hL_pos.le 6)
      have hA_c : (10 : ℝ) ^ 15 * B ≤ (10 : ℝ) ^ 15 * (divisorsPow16Const ^ 2) * B := by
        calc (10 : ℝ) ^ 15 * B = (10 : ℝ) ^ 15 * 1 * B := by generalize (10 : ℝ) ^ 15 = c; ring
          _ ≤ (10 : ℝ) ^ 15 * (divisorsPow16Const ^ 2) * B :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2_1 (h10_nn 15)) hB_pos.le
      calc (10 : ℝ) ^ 15 * B + (10 : ℝ) ^ 148 * (divisorsPow16Const ^ 2) * B
          ≤ (10 : ℝ) ^ 15 * (divisorsPow16Const ^ 2) * B +
              (10 : ℝ) ^ 148 * (divisorsPow16Const ^ 2) * B := add_le_add hA_c le_rfl
        _ = ((10 : ℝ) ^ 15 + (10 : ℝ) ^ 148) * ((divisorsPow16Const ^ 2) * B) := by
            generalize (10 : ℝ) ^ 15 = c1; generalize (10 : ℝ) ^ 148 = c2; ring
        _ ≤ (10 : ℝ) ^ 150 * ((divisorsPow16Const ^ 2) * B) :=
            mul_le_mul_of_nonneg_right hc_150 (mul_nonneg (sq_nonneg _) hB_pos.le)
        _ = (10 : ℝ) ^ 150 * (divisorsPow16Const ^ 2) * B := by
            generalize (10 : ℝ) ^ 150 = c; ring
  · have hempty : canonAnnulusFinset X_lo X_hi = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨_, _, hlo, hhi⟩ := Finset.mem_filter.mp hx
      exact hX_lt (lt_of_lt_of_le hlo hhi)
    simp only [hempty, Finset.sum_empty, Finset.sum_const_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (h10_nn 150) (sq_nonneg _)) hB_pos.le)
      (pow_nonneg hL_pos.le 6)

/-- **Step R1-3**: Combining well-conditioned sublattices, skewed sublattices, and `ℓ_z` series
completion for the `z`-Möbius head `1 ≤ ℓ_z ≤ L_sub B` in Regime 1 (`X_lo ≤ Z_lo`). -/
lemma abs_regime1_z_head_sub_slice_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo) (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_le : Z_lo ≤ Z_hi) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    (hZ_B : Z_hi ≤ Nat.floor B)
    (hXZ : X_lo ≤ Z_lo)
    (hM₀ : 1 ≤ M₀) (hM₀_hi : (M₀ : ℝ) ≤ (Real.log B) ^ 40)
    (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀)
    {E₀ c_inv S_cut : ℕ → ℝ}
    (hE₀_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ E₀ n)
    (hc_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ c_inv n)
    (hS_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ S_cut n)
    (hE_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ E₀ n + c_inv n * S_cut n) :
    |(∑ n ∈ Finset.Icc 1 N_max,
        ((∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
            (ArithmeticFunction.moebius ℓ_z : ℝ) *
              zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n)) -
          ((primLatConst / ((M₀ * n : ℕ) : ℝ)) *
            ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
            xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)))| ≤
      (80000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
        ((10 : ℝ) ^ 151 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 6) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have h10_nn : ∀ k : ℕ, 0 ≤ (10 : ℝ) ^ k := fun k => pow_nonneg (by norm_num) k
  let S_trunc (n : ℕ) : ℝ :=
    ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
      (ArithmeticFunction.moebius ℓ_z : ℝ) /
        ((((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z : ℕ) : ℝ) * ((ℓ_z : ℝ) ^ 2))
  let D_z (n : ℕ) : ℝ :=
    (primLatConst / ((M₀ * n : ℕ) : ℝ)) *
      ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))
  have hsplit :
      (∑ n ∈ Finset.Icc 1 N_max,
        ((∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
            (ArithmeticFunction.moebius ℓ_z : ℝ) *
              zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n)) -
          D_z n * xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n))) =
      (∑ n ∈ Finset.Icc 1 N_max,
        ((∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
            (ArithmeticFunction.moebius ℓ_z : ℝ) *
              zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n)) -
          S_trunc n * xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n))) +
      (∑ n ∈ Finset.Icc 1 N_max,
        (S_trunc n - D_z n) * xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hsublat_le :
      |(∑ n ∈ Finset.Icc 1 N_max,
        ((∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
            (ArithmeticFunction.moebius ℓ_z : ℝ) *
              zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n)) -
          S_trunc n * xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)))| ≤
      (∑ n ∈ Finset.Icc 1 N_max,
        ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
          ∑ x ∈ canonAnnulusFinset X_lo X_hi,
            if isWellZBasis B Z_lo ℓ_z (x.1 ^ 2, x.2 ^ 2) ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z) then
              |zSublatXSlice B Z_lo Z_hi ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z) ℓ_z
                  (E₀ n) (c_inv n) (S_cut n) x -
                (1 / ((((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z : ℕ) : ℝ) * ((ℓ_z : ℝ) ^ 2))) *
                  zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x|
            else 0) +
      (∑ n ∈ Finset.Icc 1 N_max,
        ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
          ∑ x ∈ canonAnnulusFinset X_lo X_hi,
            if ¬ isWellZBasis B Z_lo ℓ_z (x.1 ^ 2, x.2 ^ 2) ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z) then
              |zSublatXSlice B Z_lo Z_hi ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z) ℓ_z
                  (E₀ n) (c_inv n) (S_cut n) x -
                (1 / ((((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z : ℕ) : ℝ) * ((ℓ_z : ℝ) ^ 2))) *
                  zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x|
            else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    have hn_eq :
        (∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
          (ArithmeticFunction.moebius ℓ_z : ℝ) *
            zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n)) -
        S_trunc n * xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) =
        ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
          (ArithmeticFunction.moebius ℓ_z : ℝ) *
            ∑ x ∈ canonAnnulusFinset X_lo X_hi,
              (zSublatXSlice B Z_lo Z_hi ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z) ℓ_z
                  (E₀ n) (c_inv n) (S_cut n) x -
                (1 / ((((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z : ℕ) : ℝ) * ((ℓ_z : ℝ) ^ 2))) *
                  zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x) := by
      have hz_sl : ∀ ℓ_z,
          zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n) =
            ∑ x ∈ canonAnnulusFinset X_lo X_hi,
              zSublatXSlice B Z_lo Z_hi ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z) ℓ_z
                (E₀ n) (c_inv n) (S_cut n) x := fun _ => rfl
      have hx_sl :
          xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) =
            ∑ x ∈ canonAnnulusFinset X_lo X_hi,
              zContXSlice B Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) x := rfl
      dsimp only [S_trunc]
      simp_rw [hz_sl, hx_sl]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ_z _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hn_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ_z _ => ?_)
    rw [abs_mul]
    calc |(ArithmeticFunction.moebius ℓ_z : ℝ)| * |∑ x ∈ canonAnnulusFinset X_lo X_hi, _|
        ≤ 1 * ∑ x ∈ canonAnnulusFinset X_lo X_hi, |_| :=
          mul_le_mul (abs_moebius_cast_le_one ℓ_z) (Finset.abs_sum_le_sum_abs _ _)
            (abs_nonneg _) zero_le_one
      _ = ∑ x ∈ canonAnnulusFinset X_lo X_hi, _ := by
          rw [one_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hw : isWellZBasis B Z_lo ℓ_z (x.1 ^ 2, x.2 ^ 2) ((M₀ * n) / Nat.gcd (M₀ * n) ℓ_z)
          · simp [hw]
          · simp [hw]
  have hser := abs_regime1_moebius_series_tail_le hB hX_cut hX_hi hX_B hZ_cut hZ_hi hZ_B hM₀ hN_max
    E₀ c_inv S_cut
  have hwell := abs_regime1_well_sublat_le hB hX_cut hX_hi hX_B hZ_cut hZ_le hZ_hi hZ_B hM₀ hN_max
    hE₀_nn hc_nn hS_ge1 hE_ge1
  have hskew := abs_regime1_skewed_sublat_le hB hX_cut hX_hi hX_B hZ_cut hZ_le hZ_hi hZ_B hXZ
    hM₀ hM₀_hi hN_max E₀ c_inv S_cut
  have hc_151 : (10 : ℝ) ^ 150 + (10000000 : ℝ) ≤ (10 : ℝ) ^ 151 := by
    have h7 : (10000000 : ℝ) ≤ (10 : ℝ) ^ 150 :=
      (by norm_num : (10000000 : ℝ) ≤ (10 : ℝ) ^ 7).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have h2 : (2 : ℝ) ≤ (10 : ℝ) ^ 1 := by norm_num
    calc (10 : ℝ) ^ 150 + (10000000 : ℝ) ≤ (10 : ℝ) ^ 150 + (10 : ℝ) ^ 150 := add_le_add le_rfl h7
      _ = 2 * (10 : ℝ) ^ 150 := by generalize (10 : ℝ) ^ 150 = c; ring
      _ ≤ (10 : ℝ) ^ 1 * (10 : ℝ) ^ 150 := mul_le_mul_of_nonneg_right h2 (h10_nn 150)
      _ = (10 : ℝ) ^ 151 := pow_add_eq (by omega)
  have hC2_1 : (1 : ℝ) ≤ divisorsPow16Const ^ 2 := by nlinarith only [hC16]
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add (hsublat_le.trans (add_le_add hwell hskew)) hser).trans ?_)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hL_pos.le 6)
  have hser_c : (10000000 : ℝ) * B ≤ (10000000 : ℝ) * (divisorsPow16Const ^ 2) * B :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hC2_1) hB_pos.le
  calc (10 : ℝ) ^ 150 * (divisorsPow16Const ^ 2) * B + (10000000 : ℝ) * B
      ≤ (10 : ℝ) ^ 150 * (divisorsPow16Const ^ 2) * B +
          (10000000 : ℝ) * (divisorsPow16Const ^ 2) * B := add_le_add le_rfl hser_c
    _ = ((10 : ℝ) ^ 150 + (10000000 : ℝ)) * ((divisorsPow16Const ^ 2) * B) := by
        generalize (10 : ℝ) ^ 150 = c; ring
    _ ≤ (10 : ℝ) ^ 151 * ((divisorsPow16Const ^ 2) * B) :=
        mul_le_mul_of_nonneg_right hc_151 (mul_nonneg (sq_nonneg _) hB_pos.le)
    _ = (10 : ℝ) ^ 151 * (divisorsPow16Const ^ 2) * B := by
        generalize (10 : ℝ) ^ 151 = c; ring

/-- **Theorem (Regime 1 Full Dyadic Assembly, `X_lo ≤ Z_lo`)**:
Summing `discHypTerm - xzLocalDensity (M₀ * n) * contHypInt` over `1 ≤ n ≤ N_max` in Regime 1
is bounded by `O(B (1 + log M₀) / (M₀ log B) + B / (log B)²)`. -/
theorem abs_discHypSum_sub_cont_of_x_le_z {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_le : X_lo ≤ X_hi) (hX_hi : X_hi ≤ 2 * X_lo)
    (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_le : Z_lo ≤ Z_hi) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    (hZ_B : Z_hi ≤ Nat.floor B)
    (hXZ : X_lo ≤ Z_lo)
    (hM₀ : 1 ≤ M₀) (hM₀_hi : (M₀ : ℝ) ≤ (Real.log B) ^ 40)
    (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀)
    {E₀ c_inv S_cut : ℕ → ℝ}
    (hE₀_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ E₀ n)
    (hc_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ c_inv n)
    (hS_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ S_cut n)
    (hE_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ E₀ n + c_inv n * S_cut n) :
    |(∑ n ∈ Finset.Icc 1 N_max,
        (discHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) (E₀ n) (c_inv n) (S_cut n) -
         xzLocalDensity (M₀ * n) *
          contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)))| ≤
      (140000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
        ((10 : ℝ) ^ 152 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have h10_nn : ∀ k : ℕ, 0 ≤ (10 : ℝ) ^ k := fun k => pow_nonneg (by norm_num) k
  have hZ_ge1 : 1 ≤ Z_lo := by
    refine le_trans ?_ hZ_cut; unfold Z_cut
    exact Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); linarith)
  have hLs_le_Z : L_sub B ≤ Z_hi := by
    have h1 : L_sub B ≤ Z_cut B := by
      unfold L_sub Z_cut
      refine Nat.floor_mono ?_
      calc (Real.log B) ^ 80 ≤ (Real.log B) ^ 160 := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ 32 * (Real.log B) ^ 160 := by
            have : (0 : ℝ) ≤ (Real.log B) ^ 160 := by positivity
            linarith
    exact (h1.trans hZ_cut).trans hZ_le
  have hfull_moeb : ∀ n ∈ Finset.Icc 1 N_max,
      fullDiscHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) (E₀ n) (c_inv n) (S_cut n) =
        (∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
          (ArithmeticFunction.moebius ℓ_z : ℝ) *
            zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n)) +
        (∑ ℓ_z ∈ Finset.Ioc (L_sub B) Z_hi,
          (ArithmeticFunction.moebius ℓ_z : ℝ) *
            zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n)) := by
    intro n hn
    rw [fullDiscHypTerm_eq_sum_moebius_zSublat B hZ_ge1
      (Nat.mul_pos hM₀ (Finset.mem_Icc.mp hn).1)]
    have hunion : Finset.Icc 1 Z_hi = Finset.Icc 1 (L_sub B) ∪ Finset.Ioc (L_sub B) Z_hi := by
      ext ℓ_z; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (L_sub B)) (Finset.Ioc (L_sub B) Z_hi) := by
      rw [Finset.disjoint_left]; intro ℓ_z h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hunion, Finset.sum_union hdisj]
  have hr1 := abs_regime1_restore_sq_z_le (E₀ := E₀) (c_inv := c_inv)
    hB hX_cut hX_hi hZ_cut hZ_hi hXZ hM₀ hS_ge1
  have hr2 := abs_regime1_z_moebius_tail_le (E₀ := E₀) (c_inv := c_inv)
    hB hX_cut hX_hi hX_B hZ_cut hZ_hi hZ_B hM₀ hS_ge1
  have hr3 := abs_regime1_z_head_sub_slice_le hB hX_cut hX_hi hX_B hZ_cut hZ_le hZ_hi hZ_B hXZ
    hM₀ hM₀_hi hN_max hE₀_nn hc_nn hS_ge1 hE_ge1
  have hr4 := abs_regime1_x_sum_sub_contHypInt_le hB hX_cut hX_le hX_hi hX_B hZ_cut hZ_hi hZ_B
    hM₀ hN_max hE₀_nn hc_nn hS_ge1 hE_ge1
  set S_disc := ∑ n ∈ Finset.Icc 1 N_max,
    discHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) (E₀ n) (c_inv n) (S_cut n)
  set S_full := ∑ n ∈ Finset.Icc 1 N_max,
    fullDiscHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) (E₀ n) (c_inv n) (S_cut n)
  set S_head := ∑ n ∈ Finset.Icc 1 N_max,
    ∑ ℓ_z ∈ Finset.Icc 1 (L_sub B),
      (ArithmeticFunction.moebius ℓ_z : ℝ) *
        zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n)
  set S_tail := ∑ n ∈ Finset.Icc 1 N_max,
    ∑ ℓ_z ∈ Finset.Ioc (L_sub B) Z_hi,
      (ArithmeticFunction.moebius ℓ_z : ℝ) *
        zSublatHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) ℓ_z (E₀ n) (c_inv n) (S_cut n)
  set S_mid := ∑ n ∈ Finset.Icc 1 N_max,
    ((primLatConst / ((M₀ * n : ℕ) : ℝ)) *
      ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
      xDiscZContTerm B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)
  set S_cont := ∑ n ∈ Finset.Icc 1 N_max,
    xzLocalDensity (M₀ * n) *
      contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)
  have hfull_eq : S_full = S_head + S_tail := by
    dsimp [S_full, S_head, S_tail]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hfull_moeb
  rw [Finset.sum_sub_distrib]
  change |S_disc - S_cont| ≤ _
  have h4way : S_disc - S_cont =
      (S_disc - S_full) + S_tail + (S_head - S_mid) + (S_mid - S_cont) := by
    rw [hfull_eq]; ring
  rw [h4way]
  have htri :
      |(S_disc - S_full) + S_tail + (S_head - S_mid) + (S_mid - S_cont)| ≤
        |S_disc - S_full| + |S_tail| + |S_head - S_mid| + |S_mid - S_cont| := by
    calc |(((S_disc - S_full) + S_tail) + (S_head - S_mid)) + (S_mid - S_cont)|
        ≤ |((S_disc - S_full) + S_tail) + (S_head - S_mid)| + |S_mid - S_cont| := abs_add_le _ _
      _ ≤ (|(S_disc - S_full) + S_tail| + |S_head - S_mid|) + |S_mid - S_cont| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |S_disc - S_full| + |S_tail| + |S_head - S_mid| + |S_mid - S_cont| := by
          linarith [abs_add_le (S_disc - S_full) S_tail]
  have hr4' : |S_mid - S_cont| ≤
      (60000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) := by
    have h1 : |S_mid - S_cont| ≤ (60000000 * B) / ((M₀ : ℝ) * Real.log B) := by
      dsimp [S_mid, S_cont]; rw [← Finset.sum_sub_distrib]; exact hr4
    refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hlogM_nn : 0 ≤ Real.log (M₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hM₀)
    nlinarith only [hB_pos, hlogM_nn]
  have hr3' : |S_head - S_mid| ≤
      (80000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
        ((10 : ℝ) ^ 151 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 2) := by
    have h1 : |S_head - S_mid| ≤
        (80000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
          ((10 : ℝ) ^ 151 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 6) := by
      dsimp [S_head, S_mid]; rw [← Finset.sum_sub_distrib]; exact hr3
    refine h1.trans (add_le_add le_rfl ?_)
    exact div_le_div₀
      (mul_nonneg (mul_nonneg (h10_nn 151) (sq_nonneg _)) hB_pos.le)
      le_rfl (pow_pos hL_pos 2) (pow_le_pow_right₀ (by linarith only [hL]) (by omega))
  have hr2' : |S_tail| ≤
      ((10 : ℝ) ^ 48 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 2) :=
    hr2.trans (div_le_div₀
      (mul_nonneg (mul_nonneg (h10_nn 48) (sq_nonneg _)) hB_pos.le)
      le_rfl (pow_pos hL_pos 2) (pow_le_pow_right₀ (by linarith only [hL]) (by omega)))
  have hr1' : |S_disc - S_full| ≤
      (6400 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 2) := by
    refine hr1.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have hC12 : divisorsPow16Const ≤ divisorsPow16Const ^ 2 := by nlinarith only [hC16]
    nlinarith only [hB_pos, hC12]
  have hc_152 : (6400 : ℝ) + (10 : ℝ) ^ 48 + (10 : ℝ) ^ 151 ≤ (10 : ℝ) ^ 152 := by
    have ha : (6400 : ℝ) ≤ (10 : ℝ) ^ 151 :=
      (by norm_num : (6400 : ℝ) ≤ (10 : ℝ) ^ 4).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hb : (10 : ℝ) ^ 48 ≤ (10 : ℝ) ^ 151 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (3 : ℝ) ≤ (10 : ℝ) ^ 1 := by norm_num
    calc (6400 : ℝ) + (10 : ℝ) ^ 48 + (10 : ℝ) ^ 151
        ≤ (10 : ℝ) ^ 151 + (10 : ℝ) ^ 151 + (10 : ℝ) ^ 151 :=
          add_le_add (add_le_add ha hb) le_rfl
      _ = 3 * (10 : ℝ) ^ 151 := by generalize (10 : ℝ) ^ 151 = c; ring
      _ ≤ (10 : ℝ) ^ 1 * (10 : ℝ) ^ 151 := mul_le_mul_of_nonneg_right h3 (h10_nn 151)
      _ = (10 : ℝ) ^ 152 := pow_add_eq (by omega)
  refine htri.trans ((add_le_add (add_le_add (add_le_add hr1' hr2') hr3') hr4').trans ?_)
  have hrearr :
      (6400 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 2) +
        ((10 : ℝ) ^ 48 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 2) +
        ((80000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
          ((10 : ℝ) ^ 151 * (divisorsPow16Const ^ 2) * B) / ((Real.log B) ^ 2)) +
        (60000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) =
      (140000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
        (((6400 : ℝ) + (10 : ℝ) ^ 48 + (10 : ℝ) ^ 151) * ((divisorsPow16Const ^ 2) * B)) /
          ((Real.log B) ^ 2) := by
    generalize (10 : ℝ) ^ 48 = c48; generalize (10 : ℝ) ^ 151 = c151
    ring
  rw [hrearr]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  calc ((6400 : ℝ) + (10 : ℝ) ^ 48 + (10 : ℝ) ^ 151) * ((divisorsPow16Const ^ 2) * B)
      ≤ (10 : ℝ) ^ 152 * ((divisorsPow16Const ^ 2) * B) :=
        mul_le_mul_of_nonneg_right hc_152 (mul_nonneg (sq_nonneg _) hB_pos.le)
    _ = (10 : ℝ) ^ 152 * (divisorsPow16Const ^ 2) * B := by
        generalize (10 : ℝ) ^ 152 = c; ring

end TruthMines.FanoThreefold43Manin

end
