module

public import TruthMines.Results.DegreeTwoIndexTwoManin.TailTruncation
public import TruthMines.Core.NumberTheory.Sieve.DivisorSubpower

/-!
# 3D Congruence-Lattice Volume Approximation, Cusp Removal, and Adelic Sieve Completion

This module evaluates the truncated triple-Möbius lattice sum `truncSieveSum d B`
(`TailTruncation.lean`) for every non-square integer `d : ℤ` and `B ≥ 2^224`:

1. **Shaved compact cone `realConeCutoff` and `DecompOrdConnected` 1D fibers**:
   Intersects `realConePos d Λ` with `{1 ≤ x₀ ∧ 1 ≤ |x₁|}`, confining all points to the compact box
   `[1, Λ^{1/3}] × [-Λ^{1/3}, Λ^{1/3}] × [-2 Λ^{1/3}, 2 Λ^{1/3}]` while keeping every integer point
   with `X₀ > 0, X₁ ≠ 0`, and decomposes every 1D coordinate fiber into at most `2` disjoint
   `OrdConnected` intervals.
2. **3-axis Fubini congruence-lattice approximation & cusp removal**:
   Approximates `#(rawLatticeSet d B G (G * h) k)` by
   `localPairDensity d (G * h) k · ((G B²)^{3/4} · alphaBT · omegaInfty d)` up to
   `O_d(G^{5/3} h k⁻² B^{4/3} + G^{5/8} k⁻³ B^{5/4})`, contributing `O_d(B^{3/2 - 1/800})` across
   `1 ≤ G ≤ T_G`, `1 ≤ h ≤ T_h`, `1 ≤ k ≤ T_k`.
3. **CRT multiplicativity and `(k, h, G)` series completion**:
   Completes the `k`-, `h`-, and `G`-sums with explicit `O_d(B^{3/2 - 1/800})` tails, telescopes the
   completed `k`-densities `σ̃_p(e; d) - σ̃_p(e + 1; d) = padicShellDensity d p e`, and identifies the
   completed `G`-series with `eulerProductAdic d`, yielding `batyrevTschinkelConstant d · B^{3/2}`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set Finset Real ArithmeticFunction
open scoped Topology ENNReal Classical ArithmeticFunction.Moebius

noncomputable section

namespace TruthMines.Results.DegreeTwoIndexTwoManin

/-! ### Section 1: Shaved Compact Cone `realConeCutoff` and `DecompOrdConnected` Slices -/

/-- Shaved compact sub-cone `{ x ∈ realConePos d Λ | 1 ≤ x₀ ∧ 1 ≤ |x₁| }`, which contains every
integer lattice point `(X₀, X₁, X₂)` in `realConePos d Λ` with `X₀ > 0` and `X₁ ≠ 0`. -/
def realConeCutoff (d : ℤ) (Λ : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  { x | x ∈ realConePos d Λ ∧ 1 ≤ x.1 ∧ 1 ≤ |x.2.1| }

lemma measurableSet_realConeCutoff (d : ℤ) (Λ : ℝ) :
    MeasurableSet (realConeCutoff d Λ) := by
  have hm1 : MeasurableSet { x : ℝ × (ℝ × ℝ) | 1 ≤ x.1 } :=
    measurableSet_Ici.preimage measurable_fst
  have hm2 : MeasurableSet { x : ℝ × (ℝ × ℝ) | 1 ≤ |x.2.1| } :=
    measurableSet_Ici.preimage (continuous_abs.measurable.comp (measurable_fst.comp measurable_snd))
  exact (measurableSet_realConePos d Λ).inter (hm1.inter hm2)

/-- Every point of `realConeCutoff d Λ` (`d ≠ 0`, `Λ ≥ 1`) lies in the compact box
`[-2 Λ^{1/3}, 2 Λ^{1/3}]³` (with `1 ≤ x₀ ≤ Λ^{1/3}` and `|x₁| ≤ Λ^{1/3}`). -/
lemma realConeCutoff_subset_box {d : ℤ} (hd : d ≠ 0) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    realConeCutoff d Λ ⊆
      Set.Icc (-2 * Λ ^ ((1 : ℝ) / 3)) (2 * Λ ^ ((1 : ℝ) / 3)) ×ˢ
        (Set.Icc (-2 * Λ ^ ((1 : ℝ) / 3)) (2 * Λ ^ ((1 : ℝ) / 3)) ×ˢ
          Set.Icc (-2 * Λ ^ ((1 : ℝ) / 3)) (2 * Λ ^ ((1 : ℝ) / 3))) := by
  intro ⟨x0, x1, x2⟩ hx
  rcases hx with ⟨⟨hx0_pos, hmax_le⟩, hx0_ge1, hx1_ge1⟩
  have hΛ0 : 0 ≤ Λ := le_trans zero_le_one hΛ
  set L : ℝ := Λ ^ ((1 : ℝ) / 3)
  have hL_ge1 : 1 ≤ L := Real.one_le_rpow hΛ (by norm_num)
  have hL_nn : 0 ≤ L := le_trans zero_le_one hL_ge1
  have hL3 : L ^ 3 = Λ := by
    dsimp [L]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hΛ0]
    norm_num
  have hA_le : x0 * |x1| * (max x0 (max |x1| |x2|)) ^ 2 ≤ Λ :=
    le_trans (le_max_left _ _) hmax_le
  have hB_le : (x0 ^ 2 - (d : ℝ) * x2 ^ 2) ^ 2 ≤ Λ :=
    le_trans (le_max_right _ _) hmax_le
  set M3 : ℝ := max x0 (max |x1| |x2|)
  have hx0_le_M3 : x0 ≤ M3 := le_max_left _ _
  have hx1_le_M3 : |x1| ≤ M3 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hx0_cube : x0 ^ 3 ≤ L ^ 3 := by
    rw [hL3]
    calc x0 ^ 3 = x0 * 1 * x0 ^ 2 := by ring
      _ ≤ x0 * |x1| * M3 ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx1_ge1 hx0_pos.le)
            (pow_le_pow_left₀ hx0_pos.le hx0_le_M3 2) (sq_nonneg _) (by positivity)
      _ ≤ Λ := hA_le
  have hx0_le_L : x0 ≤ L := by
    by_contra hgt
    have : L ^ 3 < x0 ^ 3 := pow_lt_pow_left₀ (lt_of_not_ge hgt) hL_nn (by norm_num)
    linarith
  have hx1_cube : |x1| ^ 3 ≤ L ^ 3 := by
    rw [hL3]
    calc |x1| ^ 3 = 1 * |x1| * |x1| ^ 2 := by ring
      _ ≤ x0 * |x1| * M3 ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hx0_ge1 (abs_nonneg x1))
            (pow_le_pow_left₀ (abs_nonneg x1) hx1_le_M3 2) (sq_nonneg _) (by positivity)
      _ ≤ Λ := hA_le
  have hx1_le_L : |x1| ≤ L := by
    by_contra hgt
    have : L ^ 3 < |x1| ^ 3 := pow_lt_pow_left₀ (lt_of_not_ge hgt) hL_nn (by norm_num)
    linarith
  have hd_ge1 : (1 : ℝ) ≤ |(d : ℝ)| := one_le_abs_intCast_of_ne_zero hd
  have hnorm_abs : |x0 ^ 2 - (d : ℝ) * x2 ^ 2| ≤ Λ ^ ((1 : ℝ) / 2) := by
    have hsq : |x0 ^ 2 - (d : ℝ) * x2 ^ 2| ^ 2 ≤ (Λ ^ ((1 : ℝ) / 2)) ^ 2 := by
      rw [sq_abs, ← Real.rpow_natCast (Λ ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hΛ0]
      norm_num
      exact hB_le
    by_contra hgt
    have : (Λ ^ ((1 : ℝ) / 2)) ^ 2 < |x0 ^ 2 - (d : ℝ) * x2 ^ 2| ^ 2 :=
      pow_lt_pow_left₀ (lt_of_not_ge hgt) (Real.rpow_nonneg hΛ0 _) (by norm_num)
    linarith
  have hhalf_le : Λ ^ ((1 : ℝ) / 2) ≤ L ^ 2 := by
    dsimp [L]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hΛ0]
    exact Real.rpow_le_rpow_of_exponent_le hΛ (by norm_num)
  have hx2_sq : |x2| ^ 2 ≤ (2 * L) ^ 2 := by
    rw [sq_abs]
    have hdx2 : x2 ^ 2 ≤ |(d : ℝ) * x2 ^ 2| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x2)]
      exact le_mul_of_one_le_left (sq_nonneg x2) hd_ge1
    have htri : |(d : ℝ) * x2 ^ 2| ≤ x0 ^ 2 + |x0 ^ 2 - (d : ℝ) * x2 ^ 2| := by
      have := abs_sub_abs_le_abs_sub ((d : ℝ) * x2 ^ 2) (x0 ^ 2)
      rw [abs_sub_comm, abs_of_nonneg (sq_nonneg x0)] at this
      linarith
    have hx0_sq : x0 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hx0_pos.le hx0_le_L 2
    nlinarith
  have hx2_le_2L : |x2| ≤ 2 * L := by
    by_contra hgt
    have : (2 * L) ^ 2 < |x2| ^ 2 := pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity) (by norm_num)
    linarith
  have hneg2L : -2 * L = -(2 * L) := by ring
  change x0 ∈ Set.Icc (-2 * L) (2 * L) ∧
    (x1 ∈ Set.Icc (-2 * L) (2 * L) ∧ x2 ∈ Set.Icc (-2 * L) (2 * L))
  rw [hneg2L]
  refine ⟨⟨by linarith, by linarith⟩, ?_, abs_le.mp hx2_le_2L⟩
  exact abs_le.mp (le_trans hx1_le_L (by linarith))

/-- Decomposition of a `1D` real set into `m` pairwise disjoint `OrdConnected` pieces. -/
def DecompOrdConnected (m : ℕ) (S : Set ℝ) : Prop :=
  ∃ I : Fin m → Set ℝ,
    (∀ i, (I i).OrdConnected) ∧
    Pairwise (fun i j => Disjoint (I i) (I j)) ∧
    S = ⋃ i, I i

private lemma ordConnected_inter_preimage_monoOn {J T : Set ℝ} {f : ℝ → ℝ}
    (hJ : J.OrdConnected) (hT : T.OrdConnected) (hf : MonotoneOn f J) :
    (J ∩ f ⁻¹' T).OrdConnected := by
  refine ⟨fun x hx z hz y hy => ⟨hJ.out hx.1 hz.1 hy, ?_⟩⟩
  exact hT.out hx.2 hz.2 ⟨hf hx.1 (hJ.out hx.1 hz.1 hy) hy.1, hf (hJ.out hx.1 hz.1 hy) hz.1 hy.2⟩

private lemma ordConnected_inter_preimage_antitoneOn {J T : Set ℝ} {f : ℝ → ℝ}
    (hJ : J.OrdConnected) (hT : T.OrdConnected) (hf : AntitoneOn f J) :
    (J ∩ f ⁻¹' T).OrdConnected := by
  refine ⟨fun x hx z hz y hy => ⟨hJ.out hx.1 hz.1 hy, ?_⟩⟩
  exact hT.out hz.2 hx.2 ⟨hf (hJ.out hx.1 hz.1 hy) hz.1 hy.2, hf hx.1 (hJ.out hx.1 hz.1 hy) hy.1⟩

private lemma sq_le_iff_mem_Icc_sqrt {u Λ : ℝ} :
    u ^ 2 ≤ Λ ↔ (0 ≤ Λ ∧ u ∈ Set.Icc (-Real.sqrt Λ) (Real.sqrt Λ)) := by
  constructor
  · intro h
    have hΛ : 0 ≤ Λ := le_trans (sq_nonneg u) h
    refine ⟨hΛ, abs_le.mp ?_⟩
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h
  · rintro ⟨hΛ, h1, h2⟩
    have habs : |u| ≤ Real.sqrt Λ := abs_le.mpr ⟨h1, h2⟩
    calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ ≤ (Real.sqrt Λ) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) habs 2
      _ = Λ := Real.sq_sqrt hΛ

private lemma decompOrdConnected_two_of_split {S A B : Set ℝ}
    (hdisj : Disjoint A B) (hcov : S ⊆ A ∪ B)
    (hA : (S ∩ A).OrdConnected) (hB : (S ∩ B).OrdConnected) :
    DecompOrdConnected 2 S := by
  refine ⟨![S ∩ A, S ∩ B], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hA
    · exact hB
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdisj.mono Set.inter_subset_right Set.inter_subset_right
    · exact hdisj.symm.mono Set.inter_subset_right Set.inter_subset_right
    · exact (hij rfl).elim
  · ext x
    simp only [Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_inter_iff]
    constructor
    · intro hx
      rcases hcov hx with hxA | hxB
      · exact Or.inl ⟨hx, hxA⟩
      · exact Or.inr ⟨hx, hxB⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

lemma decompOrdConnected_cutoff_x2 (d : ℤ) (Λ x0 x1 : ℝ) :
    DecompOrdConnected 2 { x2 : ℝ | (x0, (x1, x2)) ∈ realConeCutoff d Λ } := by
  set S : Set ℝ := { x2 : ℝ | (x0, (x1, x2)) ∈ realConeCutoff d Λ }
  by_cases hbase : 1 ≤ x0 ∧ 1 ≤ |x1| ∧ 0 ≤ Λ
  · rcases hbase with ⟨hx0_ge1, hx1_ge1, hΛ0⟩
    have hx0_pos : 0 < x0 := lt_of_lt_of_le zero_lt_one hx0_ge1
    have hdisj : Disjoint (Set.Ici (0 : ℝ)) (Set.Iio (0 : ℝ)) :=
      Set.disjoint_left.mpr fun z hz1 hz2 =>
        not_lt_of_ge (Set.mem_Ici.mp hz1) (Set.mem_Iio.mp hz2)
    have hcov : S ⊆ Set.Ici 0 ∪ Set.Iio 0 := fun z _ => le_or_gt 0 z
    refine decompOrdConnected_two_of_split hdisj hcov ?_ ?_
    · -- On x2 ≥ 0
      let fA : ℝ → ℝ := fun z => x0 * |x1| * (max x0 (max |x1| z)) ^ 2
      let fB : ℝ → ℝ := fun z => x0 ^ 2 - (d : ℝ) * z ^ 2
      have hfA_mono : MonotoneOn fA (Set.Ici 0) := by
        intro a ha b hb hab
        dsimp [fA]
        have hm1 : max |x1| a ≤ max |x1| b := max_le_max_left |x1| hab
        have hm2 : max x0 (max |x1| a) ≤ max x0 (max |x1| b) := max_le_max_left x0 hm1
        have hm_nn : 0 ≤ max x0 (max |x1| a) := le_trans hx0_pos.le (le_max_left _ _)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_nn hm2 2) (by positivity)
      have h1 : (Set.Ici (0 : ℝ) ∩ fA ⁻¹' Set.Iic Λ).OrdConnected :=
        ordConnected_inter_preimage_monoOn Set.ordConnected_Ici Set.ordConnected_Iic hfA_mono
      have h2 : (Set.Ici (0 : ℝ) ∩ fB ⁻¹' Set.Icc (-Real.sqrt Λ) (Real.sqrt Λ)).OrdConnected := by
        rcases le_or_gt 0 (d : ℝ) with hd_nn | hd_neg
        · refine ordConnected_inter_preimage_antitoneOn Set.ordConnected_Ici Set.ordConnected_Icc ?_
          intro a ha b _ hab
          dsimp [fB]
          have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
          nlinarith
        · refine ordConnected_inter_preimage_monoOn Set.ordConnected_Ici Set.ordConnected_Icc ?_
          intro a ha b _ hab
          dsimp [fB]
          have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
          nlinarith
      have hEq : S ∩ Set.Ici 0 =
          (Set.Ici (0 : ℝ) ∩ fA ⁻¹' Set.Iic Λ) ∩
            (Set.Ici (0 : ℝ) ∩ fB ⁻¹' Set.Icc (-Real.sqrt Λ) (Real.sqrt Λ)) := by
        ext z
        simp only [S, realConeCutoff, realConePos, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_Ici, Set.mem_preimage, Set.mem_Iic, max_le_iff, fA, fB]
        constructor
        · rintro ⟨⟨⟨_, hA, hB⟩, _, _⟩, hz0⟩
          rw [abs_of_nonneg hz0] at hA
          exact ⟨⟨hz0, hA⟩, ⟨hz0, (sq_le_iff_mem_Icc_sqrt.mp hB).2⟩⟩
        · rintro ⟨⟨hz0, hA⟩, ⟨_, hB⟩⟩
          rw [← abs_of_nonneg hz0] at hA
          exact ⟨⟨⟨hx0_pos, hA, sq_le_iff_mem_Icc_sqrt.mpr ⟨hΛ0, hB⟩⟩, hx0_ge1, hx1_ge1⟩, hz0⟩
      rw [hEq]
      exact h1.inter h2
    · -- On x2 < 0
      let fA : ℝ → ℝ := fun z => x0 * |x1| * (max x0 (max |x1| (-z))) ^ 2
      let fB : ℝ → ℝ := fun z => x0 ^ 2 - (d : ℝ) * z ^ 2
      have hfA_anti : AntitoneOn fA (Set.Iio 0) := by
        intro a _ b hb hab
        dsimp [fA]
        have hm1 : max |x1| (-b) ≤ max |x1| (-a) := max_le_max_left |x1| (neg_le_neg hab)
        have hm2 : max x0 (max |x1| (-b)) ≤ max x0 (max |x1| (-a)) := max_le_max_left x0 hm1
        have hm_nn : 0 ≤ max x0 (max |x1| (-b)) := le_trans hx0_pos.le (le_max_left _ _)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_nn hm2 2) (by positivity)
      have h1 : (Set.Iio (0 : ℝ) ∩ fA ⁻¹' Set.Iic Λ).OrdConnected :=
        ordConnected_inter_preimage_antitoneOn Set.ordConnected_Iio Set.ordConnected_Iic hfA_anti
      have h2 : (Set.Iio (0 : ℝ) ∩ fB ⁻¹' Set.Icc (-Real.sqrt Λ) (Real.sqrt Λ)).OrdConnected := by
        rcases le_or_gt 0 (d : ℝ) with hd_nn | hd_neg
        · refine ordConnected_inter_preimage_monoOn Set.ordConnected_Iio Set.ordConnected_Icc ?_
          intro a _ b hb hab
          dsimp [fB]
          have hba : (-b) ^ 2 ≤ (-a) ^ 2 :=
            pow_le_pow_left₀ (by linarith [Set.mem_Iio.mp hb]) (neg_le_neg hab) 2
          nlinarith
        · refine ordConnected_inter_preimage_antitoneOn Set.ordConnected_Iio Set.ordConnected_Icc ?_
          intro a _ b hb hab
          dsimp [fB]
          have hba : (-b) ^ 2 ≤ (-a) ^ 2 :=
            pow_le_pow_left₀ (by linarith [Set.mem_Iio.mp hb]) (neg_le_neg hab) 2
          nlinarith
      have hEq : S ∩ Set.Iio 0 =
          (Set.Iio (0 : ℝ) ∩ fA ⁻¹' Set.Iic Λ) ∩
            (Set.Iio (0 : ℝ) ∩ fB ⁻¹' Set.Icc (-Real.sqrt Λ) (Real.sqrt Λ)) := by
        ext z
        simp only [S, realConeCutoff, realConePos, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_Iio, Set.mem_preimage, Set.mem_Iic, max_le_iff, fA, fB]
        constructor
        · rintro ⟨⟨⟨_, hA, hB⟩, _, _⟩, hz0⟩
          rw [abs_of_neg hz0] at hA
          exact ⟨⟨hz0, hA⟩, ⟨hz0, (sq_le_iff_mem_Icc_sqrt.mp hB).2⟩⟩
        · rintro ⟨⟨hz0, hA⟩, ⟨_, hB⟩⟩
          rw [← abs_of_neg hz0] at hA
          exact ⟨⟨⟨hx0_pos, hA, sq_le_iff_mem_Icc_sqrt.mpr ⟨hΛ0, hB⟩⟩, hx0_ge1, hx1_ge1⟩, hz0⟩
      rw [hEq]
      exact h1.inter h2
  · have hemp : S = ∅ := by
      ext z
      simp only [S, realConeCutoff, realConePos, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨⟨_, hmax⟩, hx0, hx1⟩
      have hΛ0 : 0 ≤ Λ := le_trans (le_trans (sq_nonneg _) (le_max_right _ _)) hmax
      exact hbase ⟨hx0, hx1, hΛ0⟩
    rw [hemp]
    exact ⟨fun _ => ∅, fun _ => Set.ordConnected_empty,
      fun _ _ _ => disjoint_bot_left, by simp⟩

lemma decompOrdConnected_cutoff_x1 (d : ℤ) (Λ x0 x2 : ℝ) :
    DecompOrdConnected 2 { x1 : ℝ | (x0, (x1, x2)) ∈ realConeCutoff d Λ } := by
  set S : Set ℝ := { x1 : ℝ | (x0, (x1, x2)) ∈ realConeCutoff d Λ }
  by_cases hbase : 1 ≤ x0 ∧ (x0 ^ 2 - (d : ℝ) * x2 ^ 2) ^ 2 ≤ Λ
  · rcases hbase with ⟨hx0_ge1, hB_le⟩
    have hx0_pos : 0 < x0 := lt_of_lt_of_le zero_lt_one hx0_ge1
    have hdisj : Disjoint (Set.Ici (1 : ℝ)) (Set.Iic (-1 : ℝ)) :=
      Set.disjoint_left.mpr fun z hz1 hz2 => by
        rw [Set.mem_Ici] at hz1; rw [Set.mem_Iic] at hz2; linarith
    have hcov : S ⊆ Set.Ici 1 ∪ Set.Iic (-1) := by
      intro z hz
      have h1 : 1 ≤ |z| := hz.2.2
      rcases le_or_gt 0 z with hnn | hneg
      · rw [abs_of_nonneg hnn] at h1; exact Or.inl h1
      · rw [abs_of_neg hneg] at h1; exact Or.inr (Set.mem_Iic.mpr (by linarith))
    refine decompOrdConnected_two_of_split hdisj hcov ?_ ?_
    · let fA : ℝ → ℝ := fun z => x0 * z * (max x0 (max z |x2|)) ^ 2
      have hfA : MonotoneOn fA (Set.Ici 1) := by
        intro a ha b _ hab
        dsimp [fA]
        have ha_nn : 0 ≤ a := le_trans zero_le_one ha
        have hm1 : max a |x2| ≤ max b |x2| := max_le_max_right |x2| hab
        have hm2 : max x0 (max a |x2|) ≤ max x0 (max b |x2|) := max_le_max_left x0 hm1
        have hm_nn : 0 ≤ max x0 (max a |x2|) := le_trans hx0_pos.le (le_max_left _ _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hab hx0_pos.le)
          (pow_le_pow_left₀ hm_nn hm2 2) (sq_nonneg _) (mul_nonneg hx0_pos.le (le_trans ha_nn hab))
      have hEq : S ∩ Set.Ici 1 = Set.Ici 1 ∩ fA ⁻¹' Set.Iic Λ := by
        ext z
        simp only [S, realConeCutoff, realConePos, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_Ici, Set.mem_preimage, Set.mem_Iic, max_le_iff, fA]
        constructor
        · rintro ⟨⟨⟨_, hA, _⟩, _, _⟩, hz1⟩
          rw [abs_of_nonneg (le_trans zero_le_one hz1)] at hA
          exact ⟨hz1, hA⟩
        · rintro ⟨hz1, hA⟩
          have hznn : 0 ≤ z := le_trans zero_le_one hz1
          rw [← abs_of_nonneg hznn] at hA
          exact ⟨⟨⟨hx0_pos, hA, hB_le⟩, hx0_ge1, by rwa [abs_of_nonneg hznn]⟩, hz1⟩
      rw [hEq]
      exact ordConnected_inter_preimage_monoOn Set.ordConnected_Ici Set.ordConnected_Iic hfA
    · let fA : ℝ → ℝ := fun z => x0 * (-z) * (max x0 (max (-z) |x2|)) ^ 2
      have hfA : AntitoneOn fA (Set.Iic (-1)) := by
        intro a _ b hb hab
        dsimp [fA]
        have hb_nn : 0 ≤ -b := by have := Set.mem_Iic.mp hb; linarith
        have hm1 : max (-b) |x2| ≤ max (-a) |x2| := max_le_max_right |x2| (neg_le_neg hab)
        have hm2 : max x0 (max (-b) |x2|) ≤ max x0 (max (-a) |x2|) := max_le_max_left x0 hm1
        have hm_nn : 0 ≤ max x0 (max (-b) |x2|) := le_trans hx0_pos.le (le_max_left _ _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (neg_le_neg hab) hx0_pos.le)
          (pow_le_pow_left₀ hm_nn hm2 2) (sq_nonneg _)
          (mul_nonneg hx0_pos.le (le_trans hb_nn (neg_le_neg hab)))
      have hEq : S ∩ Set.Iic (-1) = Set.Iic (-1) ∩ fA ⁻¹' Set.Iic Λ := by
        ext z
        simp only [S, realConeCutoff, realConePos, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_Iic, Set.mem_preimage, max_le_iff, fA]
        constructor
        · rintro ⟨⟨⟨_, hA, _⟩, _, _⟩, hz1⟩
          rw [abs_of_neg (by linarith)] at hA
          exact ⟨hz1, hA⟩
        · rintro ⟨hz1, hA⟩
          have hzneg : z < 0 := by linarith
          rw [← abs_of_neg hzneg] at hA
          exact ⟨⟨⟨hx0_pos, hA, hB_le⟩, hx0_ge1, by rw [abs_of_neg hzneg]; linarith⟩, hz1⟩
      rw [hEq]
      exact ordConnected_inter_preimage_antitoneOn Set.ordConnected_Iic Set.ordConnected_Iic hfA
  · have hemp : S = ∅ := by
      ext z
      simp only [S, realConeCutoff, realConePos, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨⟨_, hmax⟩, hx0, _⟩
      exact hbase ⟨hx0, le_trans (le_max_right _ _) hmax⟩
    rw [hemp]
    exact ⟨fun _ => ∅, fun _ => Set.ordConnected_empty,
      fun _ _ _ => disjoint_bot_left, by simp⟩

lemma decompOrdConnected_cutoff_x0 (d : ℤ) (Λ x1 x2 : ℝ) :
    DecompOrdConnected 1 { x0 : ℝ | (x0, (x1, x2)) ∈ realConeCutoff d Λ } := by
  set S : Set ℝ := { x0 : ℝ | (x0, (x1, x2)) ∈ realConeCutoff d Λ }
  have hord : S.OrdConnected := by
    by_cases hbase : 1 ≤ |x1| ∧ 0 ≤ Λ
    · rcases hbase with ⟨hx1_ge1, hΛ0⟩
      let fA : ℝ → ℝ := fun z => z * |x1| * (max z (max |x1| |x2|)) ^ 2
      let fB : ℝ → ℝ := fun z => z ^ 2 - (d : ℝ) * x2 ^ 2
      have hfA : MonotoneOn fA (Set.Ici 1) := by
        intro a ha b _ hab
        dsimp [fA]
        have ha_nn : 0 ≤ a := le_trans zero_le_one ha
        have hm : max a (max |x1| |x2|) ≤ max b (max |x1| |x2|) :=
          max_le_max_right (max |x1| |x2|) hab
        have hm_nn : 0 ≤ max a (max |x1| |x2|) := le_trans ha_nn (le_max_left _ _)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hab (abs_nonneg x1))
          (pow_le_pow_left₀ hm_nn hm 2) (sq_nonneg _)
          (mul_nonneg (le_trans ha_nn hab) (abs_nonneg x1))
      have hfB : MonotoneOn fB (Set.Ici 1) := by
        intro a ha b _ hab
        dsimp [fB]
        have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (le_trans zero_le_one ha) hab 2
        linarith
      have h1 : (Set.Ici (1 : ℝ) ∩ fA ⁻¹' Set.Iic Λ).OrdConnected :=
        ordConnected_inter_preimage_monoOn Set.ordConnected_Ici Set.ordConnected_Iic hfA
      have h2 : (Set.Ici (1 : ℝ) ∩ fB ⁻¹' Set.Icc (-Real.sqrt Λ) (Real.sqrt Λ)).OrdConnected :=
        ordConnected_inter_preimage_monoOn Set.ordConnected_Ici Set.ordConnected_Icc hfB
      have hEq : S =
          (Set.Ici (1 : ℝ) ∩ fA ⁻¹' Set.Iic Λ) ∩
            (Set.Ici (1 : ℝ) ∩ fB ⁻¹' Set.Icc (-Real.sqrt Λ) (Real.sqrt Λ)) := by
        ext z
        simp only [S, realConeCutoff, realConePos, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_Ici, Set.mem_preimage, Set.mem_Iic, max_le_iff, fA, fB]
        constructor
        · rintro ⟨⟨_, hA, hB⟩, hz1, _⟩
          exact ⟨⟨hz1, hA⟩, ⟨hz1, (sq_le_iff_mem_Icc_sqrt.mp hB).2⟩⟩
        · rintro ⟨⟨hz1, hA⟩, ⟨_, hB⟩⟩
          exact ⟨⟨lt_of_lt_of_le zero_lt_one hz1, hA, sq_le_iff_mem_Icc_sqrt.mpr ⟨hΛ0, hB⟩⟩,
            hz1, hx1_ge1⟩
      rw [hEq]
      exact h1.inter h2
    · have hemp : S = ∅ := by
        ext z
        simp only [S, realConeCutoff, realConePos, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨_, hmax⟩, _, hx1⟩
        have hΛ0 : 0 ≤ Λ := le_trans (le_trans (sq_nonneg _) (le_max_right _ _)) hmax
        exact hbase ⟨hx1, hΛ0⟩
      rw [hemp]
      exact Set.ordConnected_empty
  refine ⟨fun _ => S, fun _ => hord, fun i j hij => (hij (Subsingleton.elim i j)).elim, ?_⟩
  ext x; simp

/-! ### Section 2: 1D `OrdConnected` Lattice Approximation and 3-Axis Fubini -/

private lemma ordConnected_measurable_and_lattice_approx {J : Set ℝ} {R : ℝ}
    (_hR : 0 ≤ R) (hJ_ord : J.OrdConnected) (hJ_sub : J ⊆ Set.Icc (-R) R) :
    MeasurableSet J ∧
      ∀ {δ : ℝ} (_hδ : 0 < δ) (θ : ℝ) (B_int : Finset ℤ),
        (∀ n : ℤ, θ + (n : ℝ) * δ ∈ J → n ∈ B_int) →
          |δ * (#(B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ J)) : ℝ) - volume.real J| ≤ δ := by
  by_cases hJ_ne : J.Nonempty
  · have hJ_bddB : BddBelow J := ⟨-R, fun x hx => (hJ_sub hx).1⟩
    have hJ_bddA : BddAbove J := ⟨R, fun x hx => (hJ_sub hx).2⟩
    set a : ℝ := sInf J
    set b : ℝ := sSup J
    have hab : a ≤ b :=
      le_trans (csInf_le hJ_bddB hJ_ne.some_mem) (le_csSup hJ_bddA hJ_ne.some_mem)
    have hJ_le_Icc : J ⊆ Set.Icc a b := fun x hx => ⟨csInf_le hJ_bddB hx, le_csSup hJ_bddA hx⟩
    have hIoo_sub : Set.Ioo a b ⊆ J := by
      intro y hy
      obtain ⟨x, hxJ, hxy⟩ := (csInf_lt_iff hJ_bddB hJ_ne).mp hy.1
      obtain ⟨z, hzJ, hyz⟩ := (lt_csSup_iff hJ_bddA hJ_ne).mp hy.2
      exact hJ_ord.out hxJ hzJ ⟨hxy.le, hyz.le⟩
    have hJ_decomp : J = Set.Ioo a b ∪ (J ∩ ({a} ∪ {b})) := by
      ext y
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro hy
        have ⟨hay, hyb⟩ := hJ_le_Icc hy
        rcases eq_or_lt_of_le hay with rfl | hlt1
        · exact Or.inr ⟨hy, Or.inl rfl⟩
        · rcases eq_or_lt_of_le hyb with rfl | hlt2
          · exact Or.inr ⟨hy, Or.inr rfl⟩
          · exact Or.inl ⟨hlt1, hlt2⟩
      · rintro (hy | ⟨hy, _⟩)
        · exact hIoo_sub hy
        · exact hy
    have hJa_meas : MeasurableSet (J ∩ {a}) := by
      by_cases ha : a ∈ J
      · have : J ∩ {a} = {a} := by ext y; simp [ha]
        rw [this]; exact measurableSet_singleton a
      · have : J ∩ {a} = ∅ := by ext y; simp; rintro hy rfl; exact ha hy
        rw [this]; exact MeasurableSet.empty
    have hJb_meas : MeasurableSet (J ∩ {b}) := by
      by_cases hb : b ∈ J
      · have : J ∩ {b} = {b} := by ext y; simp [hb]
        rw [this]; exact measurableSet_singleton b
      · have : J ∩ {b} = ∅ := by ext y; simp; rintro hy rfl; exact hb hy
        rw [this]; exact MeasurableSet.empty
    have hJ_meas : MeasurableSet J := by
      rw [hJ_decomp, Set.inter_union_distrib_left]
      exact measurableSet_Ioo.union (hJa_meas.union hJb_meas)
    have hJ_vol : volume J = ENNReal.ofReal (b - a) := by
      have h1 : ENNReal.ofReal (b - a) ≤ volume J := by
        rw [← Real.volume_Ioo]; exact measure_mono hIoo_sub
      have h2 : volume J ≤ ENNReal.ofReal (b - a) := by
        rw [← Real.volume_Icc]; exact measure_mono hJ_le_Icc
      exact le_antisymm h2 h1
    have hJ_vol_real : volume.real J = b - a := by
      rw [Measure.real, hJ_vol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    refine ⟨hJ_meas, fun {δ} hδ θ B_int hB_cov => ?_⟩
    rw [hJ_vol_real]
    set S_Z := B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ J)
    have hhi : δ * (#S_Z : ℝ) ≤ (b - a) + δ := by
      by_cases hS_ne : S_Z.Nonempty
      · set nmin := S_Z.min' hS_ne
        set nmax := S_Z.max' hS_ne
        have hnmin_J : θ + (nmin : ℝ) * δ ∈ J :=
          (Finset.mem_filter.mp (Finset.min'_mem S_Z hS_ne)).2
        have hnmax_J : θ + (nmax : ℝ) * δ ∈ J :=
          (Finset.mem_filter.mp (Finset.max'_mem S_Z hS_ne)).2
        have ha_le : a ≤ θ + (nmin : ℝ) * δ := (hJ_le_Icc hnmin_J).1
        have hle_b : θ + (nmax : ℝ) * δ ≤ b := (hJ_le_Icc hnmax_J).2
        have hmin_le_max : nmin ≤ nmax := Finset.min'_le S_Z nmax (Finset.max'_mem S_Z hS_ne)
        have hsub_Icc : S_Z ⊆ Finset.Icc nmin nmax := fun n hn =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le S_Z n hn, Finset.le_max' S_Z n hn⟩
        have hcard_Icc : (#(Finset.Icc nmin nmax) : ℝ) = (nmax : ℝ) - (nmin : ℝ) + 1 := by
          rw [Int.card_Icc]
          have hnn : 0 ≤ nmax + 1 - nmin := by omega
          have hcast : ((nmax + 1 - nmin).toNat : ℤ) = nmax + 1 - nmin := Int.toNat_of_nonneg hnn
          have hr : (((nmax + 1 - nmin).toNat : ℕ) : ℝ) = ((nmax + 1 - nmin : ℤ) : ℝ) := by
            exact_mod_cast hcast
          rw [hr]; push_cast; ring
        have hcard_le : (#S_Z : ℝ) ≤ (nmax : ℝ) - (nmin : ℝ) + 1 :=
          le_trans (by exact_mod_cast Finset.card_le_card hsub_Icc) (le_of_eq hcard_Icc)
        calc δ * (#S_Z : ℝ) ≤ δ * ((nmax : ℝ) - (nmin : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hcard_le hδ.le
          _ = (θ + (nmax : ℝ) * δ) - (θ + (nmin : ℝ) * δ) + δ := by ring
          _ ≤ (b - a) + δ := by linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne, Finset.card_empty, Nat.cast_zero, mul_zero]
        linarith
    have hlo : (b - a) - δ ≤ δ * (#S_Z : ℝ) := by
      rcases le_or_gt (b - a) δ with hsmall | hlarge
      · have : 0 ≤ δ * (#S_Z : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg _)
        linarith
      · set n1 : ℤ := ⌊(a - θ) / δ⌋ + 1
        set n2 : ℤ := ⌈(b - θ) / δ⌉ - 1
        have hn1_gt : (a - θ) / δ < (n1 : ℝ) := by
          dsimp [n1]; push_cast; exact Int.lt_floor_add_one _
        have hn1_le : (n1 : ℝ) ≤ (a - θ) / δ + 1 := by
          dsimp [n1]; push_cast; linarith [Int.floor_le ((a - θ) / δ)]
        have hn2_lt : (n2 : ℝ) < (b - θ) / δ := by
          dsimp [n2]; push_cast; linarith [Int.ceil_lt_add_one ((b - θ) / δ)]
        have hn2_ge : (b - θ) / δ - 1 ≤ (n2 : ℝ) := by
          dsimp [n2]; push_cast; linarith [Int.le_ceil ((b - θ) / δ)]
        have hn1_lt_n2 : (n1 : ℝ) - 1 < (n2 : ℝ) := by
          have hdiff_div : 1 < (b - θ) / δ - (a - θ) / δ := by
            rw [← sub_div, show (b - θ) - (a - θ) = b - a by ring]
            exact (one_lt_div hδ).mpr hlarge
          linarith
        have hn12 : n1 ≤ n2 := by
          have : n1 - 1 < n2 := by exact_mod_cast hn1_lt_n2
          omega
        have hIcc_sub : Finset.Icc n1 n2 ⊆ S_Z := by
          intro n hn
          rw [Finset.mem_Icc] at hn
          have hn_ge : (n1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
          have hn_le : (n : ℝ) ≤ (n2 : ℝ) := by exact_mod_cast hn.2
          have ha_lt : a < θ + (n : ℝ) * δ := by
            have := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hn1_gt hn_ge)
            linarith
          have hlt_b : θ + (n : ℝ) * δ < b := by
            have := (lt_div_iff₀ hδ).mp (lt_of_le_of_lt hn_le hn2_lt)
            linarith
          have hmemJ : θ + (n : ℝ) * δ ∈ J := hIoo_sub ⟨ha_lt, hlt_b⟩
          exact Finset.mem_filter.mpr ⟨hB_cov n hmemJ, hmemJ⟩
        have hcard_ge : (n2 : ℝ) - (n1 : ℝ) + 1 ≤ (#S_Z : ℝ) := by
          have hcard_Icc : (#(Finset.Icc n1 n2) : ℝ) = (n2 : ℝ) - (n1 : ℝ) + 1 := by
            rw [Int.card_Icc]
            have hnn : 0 ≤ n2 + 1 - n1 := by omega
            have hcast : ((n2 + 1 - n1).toNat : ℤ) = n2 + 1 - n1 := Int.toNat_of_nonneg hnn
            have hr : (((n2 + 1 - n1).toNat : ℕ) : ℝ) = ((n2 + 1 - n1 : ℤ) : ℝ) := by
              exact_mod_cast hcast
            rw [hr]; push_cast; ring
          exact le_trans (le_of_eq hcard_Icc.symm) (by exact_mod_cast Finset.card_le_card hIcc_sub)
        have hspan : (b - a) / δ - 1 ≤ (n2 : ℝ) - (n1 : ℝ) + 1 := by
          have : (b - θ) / δ - (a - θ) / δ = (b - a) / δ := by
            rw [← sub_div, show (b - θ) - (a - θ) = b - a by ring]
          linarith
        calc (b - a) - δ = δ * ((b - a) / δ - 1) := by
              rw [mul_sub, mul_div_cancel₀ _ hδ.ne', mul_one]
          _ ≤ δ * ((n2 : ℝ) - (n1 : ℝ) + 1) := mul_le_mul_of_nonneg_left hspan hδ.le
          _ ≤ δ * (#S_Z : ℝ) := mul_le_mul_of_nonneg_left hcard_ge hδ.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hJ_emp : J = ∅ := Set.not_nonempty_iff_eq_empty.mp hJ_ne
    subst hJ_emp
    refine ⟨MeasurableSet.empty, fun {δ} hδ _ _ _ => ?_⟩
    simp only [Set.notMem_empty, Finset.filter_false, Finset.card_empty,
      Nat.cast_zero, mul_zero, Measure.real, measure_empty, ENNReal.toReal_zero, sub_zero, abs_zero]
    exact hδ.le

private lemma decompOrdConnected_lattice_approx {m : ℕ} {S : Set ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hS_dec : DecompOrdConnected m S) (hS_sub : S ⊆ Set.Icc (-R) R) :
    MeasurableSet S ∧
      ∀ {δ : ℝ} (_hδ : 0 < δ) (θ : ℝ) (B_int : Finset ℤ),
        (∀ n : ℤ, θ + (n : ℝ) * δ ∈ S → n ∈ B_int) →
          |δ * (#(B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ S)) : ℝ) - volume.real S| ≤
            (m : ℝ) * δ := by
  rcases hS_dec with ⟨I, hord, hdisj, hEq⟩
  have hI_sub : ∀ i, I i ⊆ Set.Icc (-R) R := fun i =>
    Set.Subset.trans (by rw [hEq]; exact Set.subset_iUnion I i) hS_sub
  have hI_spec := fun i => ordConnected_measurable_and_lattice_approx hR (hord i) (hI_sub i)
  have hI_meas : ∀ i, MeasurableSet (I i) := fun i => (hI_spec i).1
  have hS_meas : MeasurableSet S := by
    rw [hEq]; exact MeasurableSet.iUnion hI_meas
  have hBox_fin : volume (Set.Icc (-R) R) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hI_fin : ∀ i, volume (I i) < ⊤ := fun i =>
    lt_of_le_of_lt (measure_mono (hI_sub i)) hBox_fin
  have hvol_sum : volume.real S = ∑ i : Fin m, volume.real (I i) := by
    rw [hEq, Measure.real, measure_iUnion hdisj hI_meas,
      tsum_fintype, ENNReal.toReal_sum (fun i _ => (hI_fin i).ne)]
    rfl
  refine ⟨hS_meas, fun {δ} hδ θ B_int hB_cov => ?_⟩
  have hcard_sum :
      (#(B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ S)) : ℝ) =
        ∑ i : Fin m, (#(B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ I i)) : ℝ) := by
    have hunion_fin :
        B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ S) =
          Finset.univ.biUnion
            (fun i : Fin m => B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ I i)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, hEq,
        Set.mem_iUnion]
      exact ⟨fun ⟨hb, i, hi⟩ => ⟨i, hb, hi⟩, fun ⟨i, hb, hi⟩ => ⟨hb, i, hi⟩⟩
    have hpdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        (fun i => B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ I i)) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro n h1 h2
      exact Set.disjoint_left.mp (hdisj hij)
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hunion_fin, Finset.card_biUnion hpdisj, Nat.cast_sum]
  rw [hcard_sum, hvol_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin m, (δ * (#(B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ I i)) : ℝ) -
          volume.real (I i))|
      ≤ ∑ i : Fin m, |δ * (#(B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ I i)) : ℝ) -
          volume.real (I i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, δ := by
        refine Finset.sum_le_sum fun i _ => (hI_spec i).2 hδ θ B_int fun n hn =>
          hB_cov n (by rw [hEq]; exact Set.mem_iUnion.mpr ⟨i, hn⟩)
    _ = (m : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma decompOrdConnected_ap_approx {m q : ℕ} (hq : 1 ≤ q) [NeZero q] (r : ZMod q)
    {R : ℝ} (hR : 0 ≤ R) {S : Set ℝ} (hS_dec : DecompOrdConnected m S)
    (hS_sub : S ⊆ Set.Icc (-R) R)
    (B_int : Finset ℤ) (hB_cov : ∀ n : ℤ, (n : ℝ) ∈ S → n ∈ B_int) :
    |(#(B_int.filter (fun n : ℤ => (n : ZMod q) = r ∧ (n : ℝ) ∈ S)) : ℝ) -
        (1 / (q : ℝ)) * volume.real S| ≤ (m : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  set θ : ℝ := (r.val : ℝ)
  let Q_box : Finset ℤ := B_int.image (fun n : ℤ => (n - (r.val : ℤ)) / (q : ℤ))
  have hbij : #(B_int.filter (fun n : ℤ => (n : ZMod q) = r ∧ (n : ℝ) ∈ S)) =
      #(Q_box.filter (fun t : ℤ => θ + (t : ℝ) * (q : ℝ) ∈ S)) := by
    refine Finset.card_bij (fun n _ => (n - (r.val : ℤ)) / (q : ℤ)) ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnB, hmod, hnS⟩
      have hdvd : (q : ℤ) ∣ (n - (r.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [hmod, ZMod.natCast_zmod_val, sub_self]
      set t := (n - (r.val : ℤ)) / (q : ℤ)
      have hnt : n = (r.val : ℤ) + (q : ℤ) * t := by
        linarith [Int.mul_ediv_cancel' hdvd]
      have hcoord : θ + (t : ℝ) * (q : ℝ) = (n : ℝ) := by
        dsimp [θ]; rw [hnt]; push_cast; ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hnB, hcoord.symm ▸ hnS⟩
    · intro n1 hn1 n2 hn2 heq
      have hmod1 := (Finset.mem_filter.mp hn1).2.1
      have hmod2 := (Finset.mem_filter.mp hn2).2.1
      have hd1 : (q : ℤ) ∣ (n1 - (r.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [hmod1, ZMod.natCast_zmod_val, sub_self]
      have hd2 : (q : ℤ) ∣ (n2 - (r.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [hmod2, ZMod.natCast_zmod_val, sub_self]
      have h1 := Int.mul_ediv_cancel' hd1
      have h2 := Int.mul_ediv_cancel' hd2
      have heq' : (n1 - (r.val : ℤ)) / (q : ℤ) = (n2 - (r.val : ℤ)) / (q : ℤ) := heq
      rw [heq'] at h1
      linarith
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨_, htS⟩
      set n : ℤ := (r.val : ℤ) + (q : ℤ) * t
      have hn_real : (n : ℝ) = θ + (t : ℝ) * (q : ℝ) := by dsimp [n, θ]; push_cast; ring
      have hnS : (n : ℝ) ∈ S := hn_real.symm ▸ htS
      have hn_mod : (n : ZMod q) = r := by
        dsimp [n]; push_cast
        rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
      have hn_div : (n - (r.val : ℤ)) / (q : ℤ) = t := by
        have hsub : n - (r.val : ℤ) = t * (q : ℤ) := by dsimp [n]; ring
        rw [hsub]
        exact Int.mul_ediv_cancel t (by omega : (q : ℤ) ≠ 0)
      exact ⟨n, Finset.mem_filter.mpr ⟨hB_cov n hnS, hn_mod, hnS⟩, hn_div⟩
  have hQ_cov : ∀ t : ℤ, θ + (t : ℝ) * (q : ℝ) ∈ S → t ∈ Q_box := by
    intro t htS
    set n : ℤ := (r.val : ℤ) + (q : ℤ) * t
    have hn_real : (n : ℝ) = θ + (t : ℝ) * (q : ℝ) := by dsimp [n, θ]; push_cast; ring
    have hnB : n ∈ B_int := hB_cov n (hn_real.symm ▸ htS)
    have hn_div : (n - (r.val : ℤ)) / (q : ℤ) = t := by
      have hsub : n - (r.val : ℤ) = t * (q : ℤ) := by dsimp [n]; ring
      rw [hsub]
      exact Int.mul_ediv_cancel t (by omega : (q : ℤ) ≠ 0)
    exact Finset.mem_image.mpr ⟨n, hnB, hn_div⟩
  have hlat := (decompOrdConnected_lattice_approx hR hS_dec hS_sub).2 hq_pos θ Q_box hQ_cov
  rw [hbij]
  have hmul : (q : ℝ) * (|(#(Q_box.filter (fun t : ℤ => θ + (t : ℝ) * (q : ℝ) ∈ S)) : ℝ) -
      (1 / (q : ℝ)) * volume.real S|) ≤ (q : ℝ) * (m : ℝ) := by
    have hsimp : (q : ℝ) * ((1 / (q : ℝ)) * volume.real S) = volume.real S := by
      field_simp [hq_pos.ne']
    calc (q : ℝ) * (|(#(Q_box.filter (fun t : ℤ => θ + (t : ℝ) * (q : ℝ) ∈ S)) : ℝ) -
            (1 / (q : ℝ)) * volume.real S|)
        = |(q : ℝ)| * (|(#(Q_box.filter (fun t : ℤ => θ + (t : ℝ) * (q : ℝ) ∈ S)) : ℝ) -
            (1 / (q : ℝ)) * volume.real S|) := by rw [abs_of_pos hq_pos]
      _ = |(q : ℝ) * (#(Q_box.filter (fun t : ℤ => θ + (t : ℝ) * (q : ℝ) ∈ S)) : ℝ) -
            volume.real S| := by rw [← abs_mul, mul_sub, hsimp]
      _ ≤ (m : ℝ) * (q : ℝ) := hlat
      _ = (q : ℝ) * (m : ℝ) := mul_comm _ _
  exact le_of_mul_le_mul_left hmul hq_pos

private lemma card_ap_Icc_le {q : ℕ} (hq : 1 ≤ q) [NeZero q] (r : ZMod q)
    {a b : ℤ} (hab : a ≤ b) :
    (#((Finset.Icc a b).filter (fun n : ℤ => (n : ZMod q) = r)) : ℝ) ≤
      ((b - a : ℤ) : ℝ) / (q : ℝ) + 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hba_nn : (0 : ℝ) ≤ ((b - a : ℤ) : ℝ) := by
    have : (0 : ℤ) ≤ b - a := by omega
    exact_mod_cast this
  set F := (Finset.Icc a b).filter (fun n : ℤ => (n : ZMod q) = r)
  by_cases hne : F.Nonempty
  · set nmin := F.min' hne
    set nmax := F.max' hne
    have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem F hne)
    have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem F hne)
    have ha_le : a ≤ nmin := (Finset.mem_Icc.mp hmin_mem.1).1
    have hle_b : nmax ≤ b := (Finset.mem_Icc.mp hmax_mem.1).2
    have hmin_le_max : nmin ≤ nmax := Finset.min'_le F nmax (Finset.max'_mem F hne)
    set Q : ℤ := (nmax - nmin) / (q : ℤ)
    have hQ_nn : 0 ≤ Q := Int.ediv_nonneg (by omega) (by omega)
    have hmaps : ∀ n ∈ F, (n - nmin) / (q : ℤ) ∈ Finset.Icc 0 Q := by
      intro n hn
      have hn_min : nmin ≤ n := Finset.min'_le F n hn
      have hn_max : n ≤ nmax := Finset.le_max' F n hn
      exact Finset.mem_Icc.mpr
        ⟨Int.ediv_nonneg (by omega) (by omega),
          Int.ediv_le_ediv (by omega) (by omega)⟩
    have hinj : Set.InjOn (fun n : ℤ => (n - nmin) / (q : ℤ)) (F : Set ℤ) := by
      intro n1 hn1 n2 hn2 heq
      have hm1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn1)).2
      have hm2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn2)).2
      have hd1 : (q : ℤ) ∣ (n1 - nmin) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [hm1, hmin_mem.2, sub_self]
      have hd2 : (q : ℤ) ∣ (n2 - nmin) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [hm2, hmin_mem.2, sub_self]
      have h1 := Int.mul_ediv_cancel' hd1
      have h2 := Int.mul_ediv_cancel' hd2
      have heq' : (n1 - nmin) / (q : ℤ) = (n2 - nmin) / (q : ℤ) := heq
      rw [heq'] at h1
      linarith
    have hcard_le_Q : (#F : ℝ) ≤ (Q : ℝ) + 1 := by
      have hnat := Finset.card_le_card_of_injOn (fun n : ℤ => (n - nmin) / (q : ℤ))
        (fun n hn => Finset.mem_coe.mpr (hmaps n (Finset.mem_coe.mp hn))) hinj
      rw [Int.card_Icc] at hnat
      have hcast : ((Q + 1 - 0).toNat : ℤ) = Q + 1 - 0 := Int.toNat_of_nonneg (by omega)
      have hr : (((Q + 1 - 0).toNat : ℕ) : ℝ) = ((Q + 1 - 0 : ℤ) : ℝ) := by exact_mod_cast hcast
      have hnat_r : (#F : ℝ) ≤ (((Q + 1 - 0).toNat : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hr] at hnat_r
      push_cast at hnat_r
      linarith
    have hQ_le : (Q : ℝ) ≤ ((b - a : ℤ) : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      have hmul_le : Q * (q : ℤ) ≤ nmax - nmin :=
        Int.ediv_mul_le _ (by omega : (q : ℤ) ≠ 0)
      have hle_ba : Q * (q : ℤ) ≤ b - a := by omega
      have hr : ((Q * (q : ℤ) : ℤ) : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast hle_ba
      simpa using hr
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma integrable_indicator_one_of_lt_top {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {E : Set α} (hE : MeasurableSet E) (hfin : ν E < ⊤) :
    Integrable (E.indicator (fun _ : α => (1 : ℝ))) ν ∧
      (∫ x, E.indicator (fun _ : α => (1 : ℝ)) x ∂ν) = ν.real E := by
  have hintOn : IntegrableOn (fun _ : α => (1 : ℝ)) E ν :=
    integrableOn_const (hs := hfin.ne)
  have hint : Integrable (E.indicator (fun _ : α => (1 : ℝ))) ν :=
    (integrable_indicator_iff hE).mpr hintOn
  have hval : (∫ x, E.indicator (fun _ : α => (1 : ℝ)) x ∂ν) = ν.real E := by
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  exact ⟨hint, hval⟩

private lemma abs_integral_le_of_support_subset {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {Box : Set α} (hBox : MeasurableSet Box) (hfin : ν Box < ⊤)
    {f : α → ℝ} (hf : Integrable f ν) {ε : ℝ} (_hε : 0 ≤ ε)
    (hsupp : ∀ x, x ∉ Box → f x = 0)
    (hbound : ∀ x ∈ Box, |f x| ≤ ε) :
    |∫ x, f x ∂ν| ≤ ν.real Box * ε := by
  have hBox_int : Integrable (Box.indicator (fun _ : α => ε)) ν :=
    (integrable_indicator_iff hBox).mpr (integrableOn_const (hs := hfin.ne))
  have hpt : ∀ x, |f x| ≤ Box.indicator (fun _ : α => ε) x := fun x => by
    by_cases hx : x ∈ Box
    · rw [Set.indicator_of_mem hx]; exact hbound x hx
    · rw [Set.indicator_of_notMem hx, hsupp x hx, abs_zero]
  calc |∫ x, f x ∂ν| = ‖∫ x, f x ∂ν‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖f x‖ ∂ν := norm_integral_le_integral_norm f
    _ = ∫ x, |f x| ∂ν := by simp_rw [Real.norm_eq_abs]
    _ ≤ ∫ x, Box.indicator (fun _ : α => ε) x ∂ν :=
        integral_mono hf.abs hBox_int hpt
    _ = ν.real Box * ε := by
        rw [integral_indicator hBox, setIntegral_const, smul_eq_mul]

/-- **3-Axis Congruence-Sublattice Volume Approximation on `realConeCutoff d Λ`**:
For `d ≠ 0`, `1 ≤ Λ`, `1 ≤ q` with `(q : ℝ) ≤ Λ^{1/3}`, and any residue triple
`r = (r₀, r₁, r₂) ∈ (ZMod q)³`, the number of integer triples in `[-N_box, N_box]³`
(`N_box = ⌊2 Λ^{1/3}⌋`) congruent to `r` mod `q` and lying in `realConeCutoff d Λ` differs from
`(1 / q³) · volume.real (realConeCutoff d Λ)` by at most `120 · Λ^{2/3} / q²`. -/
lemma card_res_realConeCutoff_approx {d : ℤ} (hd : d ≠ 0) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {q : ℕ} (hq : 1 ≤ q) [NeZero q] (hql : (q : ℝ) ≤ Λ ^ ((1 : ℝ) / 3))
    (r : ZMod q × ZMod q × ZMod q) :
    let N_box : ℤ := ⌊2 * Λ ^ ((1 : ℝ) / 3)⌋
    let B1 : Finset ℤ := Finset.Icc (-N_box) N_box
    let pts := (B1 ×ˢ (B1 ×ˢ B1)).filter fun X : ℤ × ℤ × ℤ =>
      ((X.1 : ZMod q), (X.2.1 : ZMod q), (X.2.2 : ZMod q)) = r ∧
      ((X.1 : ℝ), ((X.2.1 : ℝ), (X.2.2 : ℝ))) ∈ realConeCutoff d Λ
    |(#pts : ℝ) - (1 / ((q : ℝ) ^ 3)) * volume.real (realConeCutoff d Λ)| ≤
      120 * Λ ^ ((2 : ℝ) / 3) / ((q : ℝ) ^ 2) := by
  intro N_box B1 pts
  have hΛ0 : 0 ≤ Λ := le_trans zero_le_one hΛ
  set L : ℝ := Λ ^ ((1 : ℝ) / 3)
  have hL_ge1 : 1 ≤ L := Real.one_le_rpow hΛ (by norm_num)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  set R : ℝ := 2 * L
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1_le_Lq : 1 ≤ L / (q : ℝ) := (one_le_div hq_pos).mpr hql
  have h2L_nn : 0 ≤ 2 * Λ ^ ((1 : ℝ) / 3) :=
    mul_nonneg zero_le_two (Real.rpow_nonneg hΛ0 _)
  have hN_le_2L : (N_box : ℝ) ≤ 2 * L := Int.floor_le (2 * Λ ^ ((1 : ℝ) / 3))
  have hN_nn : 0 ≤ N_box := Int.floor_nonneg.mpr h2L_nn
  set K : Set (ℝ × (ℝ × ℝ)) := realConeCutoff d Λ
  have hK_meas : MeasurableSet K := measurableSet_realConeCutoff d Λ
  have hK_sub_box := realConeCutoff_subset_box hd hΛ
  have hNegR : -2 * L = -R := by dsimp [R]; ring
  have hK_sub : K ⊆ Set.Icc (-R) R ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) := by
    intro z hz
    have h := hK_sub_box hz
    simpa only [L, R, hNegR] using h
  have hfl_cov : ∀ z : ℤ, (z : ℝ) ∈ Set.Icc (-R) R → z ∈ B1 := by
    intro z hz
    rw [Set.mem_Icc] at hz
    refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr hz.2⟩
    have hnegz : ((-z : ℤ) : ℝ) ≤ 2 * Λ ^ ((1 : ℝ) / 3) := by
      push_cast; dsimp [R, L] at hz; linarith
    have h1 : -z ≤ N_box := Int.le_floor.mpr hnegz
    omega
  set AP0 : Finset ℤ := B1.filter (fun n : ℤ => (n : ZMod q) = r.1)
  set AP1 : Finset ℤ := B1.filter (fun n : ℤ => (n : ZMod q) = r.2.1)
  have hAP_card : ∀ r_i : ZMod q,
      (#(B1.filter (fun n : ℤ => (n : ZMod q) = r_i)) : ℝ) ≤ 5 * L / (q : ℝ) := by
    intro r_i
    have h1 := card_ap_Icc_le hq r_i (a := -N_box) (b := N_box) (by omega)
    have h2N : ((N_box - -N_box : ℤ) : ℝ) ≤ 4 * L := by
      push_cast; linarith
    have hdiv : ((N_box - -N_box : ℤ) : ℝ) / (q : ℝ) ≤ 4 * L / (q : ℝ) :=
      div_le_div_of_nonneg_right h2N hq_pos.le
    calc (#(B1.filter (fun n : ℤ => (n : ZMod q) = r_i)) : ℝ)
        ≤ 4 * L / (q : ℝ) + 1 := by linarith
      _ ≤ 4 * L / (q : ℝ) + L / (q : ℝ) := by linarith
      _ = 5 * L / (q : ℝ) := by ring
  have hAP0_le : (#AP0 : ℝ) ≤ 5 * L / (q : ℝ) := hAP_card r.1
  have hAP1_le : (#AP1 : ℝ) ≤ 5 * L / (q : ℝ) := hAP_card r.2.1
  set Box1D : Set ℝ := Set.Icc (-R) R
  set Box2D : Set (ℝ × ℝ) := Box1D ×ˢ Box1D
  have hBox1D_meas : MeasurableSet Box1D := measurableSet_Icc
  have hBox1D_fin : volume Box1D < ⊤ := by
    dsimp [Box1D]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hBox1D_real : volume.real Box1D = 4 * L := by
    dsimp [Box1D, R]
    rw [Measure.real, Real.volume_Icc, show 2 * L - -(2 * L) = 4 * L by ring,
      ENNReal.toReal_ofReal (by positivity)]
  have hBox2D_meas : MeasurableSet Box2D := hBox1D_meas.prod hBox1D_meas
  have hBox2D_fin : volume Box2D < ⊤ := by
    change (volume.prod volume) (Box1D ×ˢ Box1D) < ⊤
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hBox1D_fin hBox1D_fin
  have hBox2D_real : volume.real Box2D = 16 * L ^ 2 := by
    change (volume.prod volume).real (Box1D ×ˢ Box1D) = 16 * L ^ 2
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    change volume.real Box1D * volume.real Box1D = 16 * L ^ 2
    rw [hBox1D_real]; ring
  have hBox3D_fin : volume (Box1D ×ˢ Box2D) < ⊤ := by
    change (volume.prod (volume : Measure (ℝ × ℝ))) (Box1D ×ˢ Box2D) < ⊤
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hBox1D_fin hBox2D_fin
  have hK_fin : volume K < ⊤ := lt_of_le_of_lt (measure_mono hK_sub) hBox3D_fin
  -- Step 1: 2D fiber approximation for each fixed n0 ∈ AP0
  let pts2D : ℤ → Finset (ℤ × ℤ) := fun n0 =>
    (B1 ×ˢ B1).filter fun p : ℤ × ℤ =>
      (p.1 : ZMod q) = r.2.1 ∧ (p.2 : ZMod q) = r.2.2 ∧
      ((n0 : ℝ), ((p.1 : ℝ), (p.2 : ℝ))) ∈ K
  have hpts_eq : (#pts : ℝ) = ∑ n0 ∈ AP0, (#(pts2D n0) : ℝ) := by
    have hbij : pts = AP0.biUnion (fun n0 => (pts2D n0).image (fun p => (n0, p))) := by
      ext ⟨n0, n1, n2⟩
      simp only [pts, K, AP0, pts2D, Finset.mem_filter, Finset.mem_product,
        Finset.mem_biUnion, Finset.mem_image]
      rcases r with ⟨r0, r1, r2⟩
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hb0, hb1, hb2⟩, ⟨hr0, hr1, hr2⟩, hK_mem⟩
        exact ⟨n0, ⟨hb0, hr0⟩, (n1, n2), ⟨⟨hb1, hb2⟩, hr1, hr2, hK_mem⟩, rfl, rfl⟩
      · rintro ⟨n0', ⟨hb0, hr0⟩, ⟨n1', n2'⟩, ⟨⟨hb1, hb2⟩, hr1, hr2, hK_mem⟩, rfl, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨hb0, hb1, hb2⟩, ⟨hr0, hr1, hr2⟩, hK_mem⟩
    have hpdisj : (AP0 : Set ℤ).PairwiseDisjoint
        (fun n0 => (pts2D n0).image (fun p => (n0, p))) := by
      intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact hab (Prod.mk.injEq _ _ _ _ |>.mp heq).1.symm
    rw [hbij, Finset.card_biUnion hpdisj, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n0 _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.injEq _ _ _ _ |>.mp h).2)]
  have h2D_approx : ∀ n0 : ℤ,
      |(#(pts2D n0) : ℝ) - (1 / ((q : ℝ) ^ 2)) * volume.real { p : ℝ × ℝ | ((n0 : ℝ), p) ∈ K }| ≤
        18 * L / (q : ℝ) := by
    intro n0
    set K0 : Set (ℝ × ℝ) := { p : ℝ × ℝ | ((n0 : ℝ), p) ∈ K }
    have hK0_meas : MeasurableSet K0 := hK_meas.preimage (measurable_const.prodMk measurable_id)
    have hK0_sub : K0 ⊆ Box2D := fun p hp => (hK_sub hp).2
    have hK0_fin : volume K0 < ⊤ := lt_of_le_of_lt (measure_mono hK0_sub) hBox2D_fin
    obtain ⟨hK0_int, hK0_vol⟩ := integrable_indicator_one_of_lt_top hK0_meas hK0_fin
    let fib2 : ℤ → Finset ℤ := fun n1 =>
      B1.filter fun n2 : ℤ => (n2 : ZMod q) = r.2.2 ∧ ((n0 : ℝ), ((n1 : ℝ), (n2 : ℝ))) ∈ K
    have hpts2D_sum : (#(pts2D n0) : ℝ) = ∑ n1 ∈ AP1, (#(fib2 n1) : ℝ) := by
      have hbij : pts2D n0 = AP1.biUnion (fun n1 => (fib2 n1).image (fun n2 => (n1, n2))) := by
        ext ⟨n1, n2⟩
        simp only [pts2D, AP1, fib2, Finset.mem_filter, Finset.mem_product,
          Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hb1, hb2⟩, hr1, hr2, hk⟩
          exact ⟨n1, ⟨hb1, hr1⟩, n2, ⟨hb2, hr2, hk⟩, rfl, rfl⟩
        · rintro ⟨n1', ⟨hb1, hr1⟩, n2', ⟨hb2, hr2, hk⟩, rfl, rfl⟩
          exact ⟨⟨hb1, hb2⟩, hr1, hr2, hk⟩
      have hpdisj : (AP1 : Set ℤ).PairwiseDisjoint
          (fun n1 => (fib2 n1).image (fun n2 => (n1, n2))) := by
        intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact hab (Prod.mk.injEq _ _ _ _ |>.mp heq).1.symm
      rw [hbij, Finset.card_biUnion hpdisj, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n1 _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.injEq _ _ _ _ |>.mp h).2)]
    have hstepA_pt : ∀ n1 : ℤ,
        |(#(fib2 n1) : ℝ) - (1 / (q : ℝ)) *
          volume.real { x2 : ℝ | ((n0 : ℝ), ((n1 : ℝ), x2)) ∈ K }| ≤ 2 := by
      intro n1
      have hdec2 := decompOrdConnected_cutoff_x2 d Λ (n0 : ℝ) (n1 : ℝ)
      have hsub2 : { x2 : ℝ | ((n0 : ℝ), ((n1 : ℝ), x2)) ∈ K } ⊆ Box1D :=
        fun x2 hx2 => (hK_sub hx2).2.2
      have hap2 := decompOrdConnected_ap_approx hq r.2.2 hR_pos.le hdec2 hsub2 B1
        (fun n2 hn2 => hfl_cov n2 (hsub2 hn2))
      have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hcast2] at hap2
      exact hap2
    have hstepA :
        |(#(pts2D n0) : ℝ) - (1 / (q : ℝ)) *
          ∑ n1 ∈ AP1, volume.real { x2 : ℝ | ((n0 : ℝ), ((n1 : ℝ), x2)) ∈ K }| ≤
          10 * L / (q : ℝ) := by
      rw [hpts2D_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ n1 ∈ AP1, ((#(fib2 n1) : ℝ) - (1 / (q : ℝ)) *
              volume.real { x2 : ℝ | ((n0 : ℝ), ((n1 : ℝ), x2)) ∈ K })|
          ≤ ∑ n1 ∈ AP1, |(#(fib2 n1) : ℝ) - (1 / (q : ℝ)) *
              volume.real { x2 : ℝ | ((n0 : ℝ), ((n1 : ℝ), x2)) ∈ K }| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n1 ∈ AP1, (2 : ℝ) := Finset.sum_le_sum fun n1 _ => hstepA_pt n1
        _ = (#AP1 : ℝ) * 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (5 * L / (q : ℝ)) * 2 := mul_le_mul_of_nonneg_right hAP1_le (by norm_num)
        _ = 10 * L / (q : ℝ) := by ring
    let ind2D : ℝ × ℝ → ℝ := K0.indicator (fun _ => (1 : ℝ))
    have hslice_x2 : ∀ x1 : ℝ,
        Integrable (fun x2 : ℝ => ind2D (x1, x2)) ∧
          (∫ x2 : ℝ, ind2D (x1, x2)) = volume.real { x2 : ℝ | ((n0 : ℝ), (x1, x2)) ∈ K } := by
      intro x1
      set S2 : Set ℝ := { x2 : ℝ | ((n0 : ℝ), (x1, x2)) ∈ K }
      have hS2_meas : MeasurableSet S2 := hK0_meas.preimage (measurable_const.prodMk measurable_id)
      have hS2_sub : S2 ⊆ Box1D := fun x2 hx2 => (hK_sub hx2).2.2
      obtain ⟨hi, hv⟩ := integrable_indicator_one_of_lt_top hS2_meas
        (lt_of_le_of_lt (measure_mono hS2_sub) hBox1D_fin)
      have hfn : (fun x2 : ℝ => ind2D (x1, x2)) = S2.indicator (fun _ => (1 : ℝ)) := by
        ext x2; dsimp [ind2D, S2, K0]; by_cases h : ((n0 : ℝ), (x1, x2)) ∈ K <;> simp [h]
      rw [hfn]; exact ⟨hi, hv⟩
    have hslice_x1 : ∀ x2 : ℝ,
        (∫ x1 : ℝ, ind2D (x1, x2)) = volume.real { x1 : ℝ | ((n0 : ℝ), (x1, x2)) ∈ K } := by
      intro x2
      set S1 : Set ℝ := { x1 : ℝ | ((n0 : ℝ), (x1, x2)) ∈ K }
      have hS1_meas : MeasurableSet S1 := hK0_meas.preimage (measurable_id.prodMk measurable_const)
      have hS1_sub : S1 ⊆ Box1D := fun x1 hx1 => (hK_sub hx1).2.1
      obtain ⟨_, hv⟩ := integrable_indicator_one_of_lt_top hS1_meas
        (lt_of_le_of_lt (measure_mono hS1_sub) hBox1D_fin)
      have hfn : (fun x1 : ℝ => ind2D (x1, x2)) = S1.indicator (fun _ => (1 : ℝ)) := by
        ext x1; dsimp [ind2D, S1, K0]; by_cases h : ((n0 : ℝ), (x1, x2)) ∈ K <;> simp [h]
      rw [hfn]; exact hv
    have hK0_fubini : volume.real K0 =
        ∫ x2 : ℝ, volume.real { x1 : ℝ | ((n0 : ℝ), (x1, x2)) ∈ K } := by
      rw [← hK0_vol]
      change (∫ p : ℝ × ℝ, ind2D p ∂(volume.prod volume)) = _
      rw [MeasureTheory.integral_prod_symm ind2D hK0_int]
      exact integral_congr_ae (Filter.Eventually.of_forall hslice_x1)
    have hK0_right_int : Integrable (fun x2 : ℝ =>
        volume.real { x1 : ℝ | ((n0 : ℝ), (x1, x2)) ∈ K }) :=
      (hK0_int.swap.integral_prod_left).congr (Filter.Eventually.of_forall hslice_x1)
    let diff1 : ℝ → ℝ := fun x2 =>
      (∑ n1 ∈ AP1, ind2D ((n1 : ℝ), x2)) -
        (1 / (q : ℝ)) * volume.real { x1 : ℝ | ((n0 : ℝ), (x1, x2)) ∈ K }
    have hdiff1_int : Integrable diff1 :=
      (integrable_finsetSum AP1 (fun n1 _ => (hslice_x2 (n1 : ℝ)).1)).sub
        (hK0_right_int.const_mul _)
    have hdiff1_val : (∫ x2 : ℝ, diff1 x2) =
        (∑ n1 ∈ AP1, volume.real { x2 : ℝ | ((n0 : ℝ), ((n1 : ℝ), x2)) ∈ K }) -
          (1 / (q : ℝ)) * volume.real K0 := by
      dsimp [diff1]
      rw [integral_sub
          (integrable_finsetSum AP1 (fun n1 _ => (hslice_x2 (n1 : ℝ)).1))
          (hK0_right_int.const_mul _),
        integral_finsetSum AP1 (fun n1 _ => (hslice_x2 (n1 : ℝ)).1),
        integral_const_mul, hK0_fubini]
      congr 1
      exact Finset.sum_congr rfl fun n1 _ => (hslice_x2 (n1 : ℝ)).2
    have hdiff1_supp : ∀ x2 : ℝ, x2 ∉ Box1D → diff1 x2 = 0 := fun x2 hx2 => by
      dsimp [diff1]
      have hsum0 : ∑ n1 ∈ AP1, ind2D ((n1 : ℝ), x2) = 0 :=
        Finset.sum_eq_zero fun n1 _ => Set.indicator_of_notMem
          (fun hmem => hx2 (hK0_sub hmem).2) _
      have hemp : { x1 : ℝ | ((n0 : ℝ), (x1, x2)) ∈ K } = ∅ := by
        ext x1; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hmem; exact hx2 (hK0_sub hmem).2
      rw [hsum0, hemp]; simp [Measure.real]
    have hdiff1_bd : ∀ x2 ∈ Box1D, |diff1 x2| ≤ 2 := fun x2 _ => by
      dsimp [diff1]
      set S1 : Set ℝ := { x1 : ℝ | ((n0 : ℝ), (x1, x2)) ∈ K }
      have hsub1 : S1 ⊆ Box1D := fun x1 hx1 => (hK_sub hx1).2.1
      have hdec1 := decompOrdConnected_cutoff_x1 d Λ (n0 : ℝ) x2
      have hsum_card : ∑ n1 ∈ AP1, ind2D ((n1 : ℝ), x2) =
          (#(B1.filter (fun n1 : ℤ => (n1 : ZMod q) = r.2.1 ∧ (n1 : ℝ) ∈ S1)) : ℝ) := by
        have hflt : AP1.filter (fun n1 : ℤ => (n1 : ℝ) ∈ S1) =
            B1.filter (fun n1 : ℤ => (n1 : ZMod q) = r.2.1 ∧ (n1 : ℝ) ∈ S1) := by
          ext n1; simp only [AP1, Finset.mem_filter, and_assoc]
        rw [← hflt, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n1 _ => ?_
        dsimp [ind2D, S1, K0]
        by_cases h : ((n0 : ℝ), ((n1 : ℝ), x2)) ∈ K <;> simp [h]
      rw [hsum_card]
      have hap1 := decompOrdConnected_ap_approx hq r.2.1 hR_pos.le hdec1 hsub1 B1
        (fun n1 hn1 => hfl_cov n1 (hsub1 hn1))
      simpa only [Nat.cast_ofNat] using hap1
    have hint_bd := abs_integral_le_of_support_subset hBox1D_meas hBox1D_fin hdiff1_int
      (by norm_num : (0 : ℝ) ≤ 2) hdiff1_supp hdiff1_bd
    rw [hdiff1_val, hBox1D_real] at hint_bd
    have hstepB :
        |(1 / (q : ℝ)) * ∑ n1 ∈ AP1, volume.real { x2 : ℝ | ((n0 : ℝ), ((n1 : ℝ), x2)) ∈ K } -
          (1 / ((q : ℝ) ^ 2)) * volume.real K0| ≤ 8 * L / (q : ℝ) := by
      have hfactor :
          (1 / (q : ℝ)) * ∑ n1 ∈ AP1, volume.real { x2 : ℝ | ((n0 : ℝ), ((n1 : ℝ), x2)) ∈ K } -
            (1 / ((q : ℝ) ^ 2)) * volume.real K0 =
          (1 / (q : ℝ)) *
            ((∑ n1 ∈ AP1, volume.real { x2 : ℝ | ((n0 : ℝ), ((n1 : ℝ), x2)) ∈ K }) -
              (1 / (q : ℝ)) * volume.real K0) := by ring
      rw [hfactor, abs_mul, abs_of_pos (one_div_pos.mpr hq_pos)]
      calc (1 / (q : ℝ)) *
              |(∑ n1 ∈ AP1, volume.real { x2 : ℝ | ((n0 : ℝ), ((n1 : ℝ), x2)) ∈ K }) -
                (1 / (q : ℝ)) * volume.real K0|
          ≤ (1 / (q : ℝ)) * (4 * L * 2) :=
            mul_le_mul_of_nonneg_left hint_bd (by positivity)
        _ = 8 * L / (q : ℝ) := by ring
    have htri := abs_add_le
      ((#(pts2D n0) : ℝ) -
        (1 / (q : ℝ)) * ∑ n1 ∈ AP1, volume.real { x2 : ℝ | ((n0 : ℝ), ((n1 : ℝ), x2)) ∈ K })
      ((1 / (q : ℝ)) * ∑ n1 ∈ AP1, volume.real { x2 : ℝ | ((n0 : ℝ), ((n1 : ℝ), x2)) ∈ K } -
        (1 / ((q : ℝ) ^ 2)) * volume.real K0)
    have hadd_eq :
        ((#(pts2D n0) : ℝ) -
          (1 / (q : ℝ)) * ∑ n1 ∈ AP1, volume.real { x2 : ℝ | ((n0 : ℝ), ((n1 : ℝ), x2)) ∈ K }) +
        ((1 / (q : ℝ)) * ∑ n1 ∈ AP1, volume.real { x2 : ℝ | ((n0 : ℝ), ((n1 : ℝ), x2)) ∈ K } -
          (1 / ((q : ℝ) ^ 2)) * volume.real K0) =
        (#(pts2D n0) : ℝ) - (1 / ((q : ℝ) ^ 2)) * volume.real K0 := by ring
    rw [hadd_eq] at htri
    change |(#(pts2D n0) : ℝ) - (1 / ((q : ℝ) ^ 2)) * volume.real K0| ≤ 18 * L / (q : ℝ)
    have h10_8 : 10 * L / (q : ℝ) + 8 * L / (q : ℝ) = 18 * L / (q : ℝ) := by ring
    linarith
  -- Step 2: Sum over n0 ∈ AP0 and apply Fubini along x0 vs (x1, x2) ∈ Box2D
  have hstep1 :
      |(#pts : ℝ) - (1 / ((q : ℝ) ^ 2)) *
        ∑ n0 ∈ AP0, volume.real { p : ℝ × ℝ | ((n0 : ℝ), p) ∈ K }| ≤
        90 * L ^ 2 / ((q : ℝ) ^ 2) := by
    rw [hpts_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ n0 ∈ AP0, ((#(pts2D n0) : ℝ) -
            (1 / ((q : ℝ) ^ 2)) * volume.real { p : ℝ × ℝ | ((n0 : ℝ), p) ∈ K })|
        ≤ ∑ n0 ∈ AP0, |(#(pts2D n0) : ℝ) -
            (1 / ((q : ℝ) ^ 2)) * volume.real { p : ℝ × ℝ | ((n0 : ℝ), p) ∈ K }| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n0 ∈ AP0, (18 * L / (q : ℝ)) := Finset.sum_le_sum fun n0 _ => h2D_approx n0
      _ = (#AP0 : ℝ) * (18 * L / (q : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * L / (q : ℝ)) * (18 * L / (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hAP0_le (by positivity)
      _ = 90 * L ^ 2 / ((q : ℝ) ^ 2) := by ring
  obtain ⟨hK_int, hK_vol⟩ := integrable_indicator_one_of_lt_top hK_meas hK_fin
  let ind3D : ℝ × (ℝ × ℝ) → ℝ := K.indicator (fun _ => (1 : ℝ))
  have hslice_p : ∀ x0 : ℝ,
      Integrable (fun p : ℝ × ℝ => ind3D (x0, p)) ∧
        (∫ p : ℝ × ℝ, ind3D (x0, p)) = volume.real { p : ℝ × ℝ | (x0, p) ∈ K } := by
    intro x0
    set Sp : Set (ℝ × ℝ) := { p : ℝ × ℝ | (x0, p) ∈ K }
    have hSp_meas : MeasurableSet Sp := hK_meas.preimage (measurable_const.prodMk measurable_id)
    have hSp_sub : Sp ⊆ Box2D := fun p hp => (hK_sub hp).2
    obtain ⟨hi, hv⟩ := integrable_indicator_one_of_lt_top hSp_meas
      (lt_of_le_of_lt (measure_mono hSp_sub) hBox2D_fin)
    have hfn : (fun p : ℝ × ℝ => ind3D (x0, p)) = Sp.indicator (fun _ => (1 : ℝ)) := by
      ext p; dsimp [ind3D, Sp]; by_cases h : (x0, p) ∈ K <;> simp [h]
    rw [hfn]; exact ⟨hi, hv⟩
  have hslice_x0 : ∀ p : ℝ × ℝ,
      (∫ x0 : ℝ, ind3D (x0, p)) = volume.real { x0 : ℝ | (x0, p) ∈ K } := by
    intro p
    set S0 : Set ℝ := { x0 : ℝ | (x0, p) ∈ K }
    have hS0_meas : MeasurableSet S0 := hK_meas.preimage (measurable_id.prodMk measurable_const)
    have hS0_sub : S0 ⊆ Box1D := fun x0 hx0 => (hK_sub hx0).1
    obtain ⟨_, hv⟩ := integrable_indicator_one_of_lt_top hS0_meas
      (lt_of_le_of_lt (measure_mono hS0_sub) hBox1D_fin)
    have hfn : (fun x0 : ℝ => ind3D (x0, p)) = S0.indicator (fun _ => (1 : ℝ)) := by
      ext x0; dsimp [ind3D, S0]; by_cases h : (x0, p) ∈ K <;> simp [h]
    rw [hfn]; exact hv
  have hK_fubini : volume.real K =
      ∫ p : ℝ × ℝ, volume.real { x0 : ℝ | (x0, p) ∈ K } := by
    rw [← hK_vol]
    change (∫ z : ℝ × (ℝ × ℝ), ind3D z ∂(volume.prod (volume : Measure (ℝ × ℝ)))) = _
    rw [MeasureTheory.integral_prod_symm ind3D hK_int]
    exact integral_congr_ae (Filter.Eventually.of_forall hslice_x0)
  have hK_right_int : Integrable (fun p : ℝ × ℝ => volume.real { x0 : ℝ | (x0, p) ∈ K }) :=
    (hK_int.swap.integral_prod_left).congr (Filter.Eventually.of_forall hslice_x0)
  let diff0 : ℝ × ℝ → ℝ := fun p =>
    (∑ n0 ∈ AP0, ind3D ((n0 : ℝ), p)) -
      (1 / (q : ℝ)) * volume.real { x0 : ℝ | (x0, p) ∈ K }
  have hdiff0_int : Integrable diff0 :=
    (integrable_finsetSum AP0 (fun n0 _ => (hslice_p (n0 : ℝ)).1)).sub
      (hK_right_int.const_mul _)
  have hdiff0_val : (∫ p : ℝ × ℝ, diff0 p) =
      (∑ n0 ∈ AP0, volume.real { p : ℝ × ℝ | ((n0 : ℝ), p) ∈ K }) -
        (1 / (q : ℝ)) * volume.real K := by
    dsimp [diff0]
    rw [integral_sub
        (integrable_finsetSum AP0 (fun n0 _ => (hslice_p (n0 : ℝ)).1))
        (hK_right_int.const_mul _),
      integral_finsetSum AP0 (fun n0 _ => (hslice_p (n0 : ℝ)).1),
      integral_const_mul, hK_fubini]
    congr 1
    exact Finset.sum_congr rfl fun n0 _ => (hslice_p (n0 : ℝ)).2
  have hdiff0_supp : ∀ p : ℝ × ℝ, p ∉ Box2D → diff0 p = 0 := fun p hp => by
    dsimp [diff0]
    have hsum0 : ∑ n0 ∈ AP0, ind3D ((n0 : ℝ), p) = 0 :=
      Finset.sum_eq_zero fun n0 _ => Set.indicator_of_notMem
        (fun hmem => hp (hK_sub hmem).2) _
    have hemp : { x0 : ℝ | (x0, p) ∈ K } = ∅ := by
      ext x0; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hmem; exact hp (hK_sub hmem).2
    rw [hsum0, hemp]; simp [Measure.real]
  have hdiff0_bd : ∀ p ∈ Box2D, |diff0 p| ≤ 1 := fun ⟨x1, x2⟩ _ => by
    dsimp [diff0]
    set S0 : Set ℝ := { x0 : ℝ | (x0, (x1, x2)) ∈ K }
    have hsub0 : S0 ⊆ Box1D := fun x0 hx0 => (hK_sub hx0).1
    have hdec0 := decompOrdConnected_cutoff_x0 d Λ x1 x2
    have hsum_card : ∑ n0 ∈ AP0, ind3D ((n0 : ℝ), (x1, x2)) =
        (#(B1.filter (fun n0 : ℤ => (n0 : ZMod q) = r.1 ∧ (n0 : ℝ) ∈ S0)) : ℝ) := by
      have hflt : AP0.filter (fun n0 : ℤ => (n0 : ℝ) ∈ S0) =
          B1.filter (fun n0 : ℤ => (n0 : ZMod q) = r.1 ∧ (n0 : ℝ) ∈ S0) := by
        ext n0; simp only [AP0, Finset.mem_filter, and_assoc]
      rw [← hflt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n0 _ => ?_
      dsimp [ind3D, S0]
      by_cases h : ((n0 : ℝ), (x1, x2)) ∈ K <;> simp [h]
    rw [hsum_card]
    have hap0 := decompOrdConnected_ap_approx hq r.1 hR_pos.le hdec0 hsub0 B1
      (fun n0 hn0 => hfl_cov n0 (hsub0 hn0))
    simpa only [Nat.cast_one] using hap0
  have hint0_bd := abs_integral_le_of_support_subset hBox2D_meas hBox2D_fin hdiff0_int
    zero_le_one hdiff0_supp hdiff0_bd
  rw [hdiff0_val, hBox2D_real] at hint0_bd
  have hstep2 :
      |(1 / ((q : ℝ) ^ 2)) * ∑ n0 ∈ AP0, volume.real { p : ℝ × ℝ | ((n0 : ℝ), p) ∈ K } -
        (1 / ((q : ℝ) ^ 3)) * volume.real K| ≤
        16 * L ^ 2 / ((q : ℝ) ^ 2) := by
    have hfactor :
        (1 / ((q : ℝ) ^ 2)) * ∑ n0 ∈ AP0, volume.real { p : ℝ × ℝ | ((n0 : ℝ), p) ∈ K } -
          (1 / ((q : ℝ) ^ 3)) * volume.real K =
        (1 / ((q : ℝ) ^ 2)) *
          ((∑ n0 ∈ AP0, volume.real { p : ℝ × ℝ | ((n0 : ℝ), p) ∈ K }) -
            (1 / (q : ℝ)) * volume.real K) := by ring
    rw [hfactor, abs_mul, abs_of_pos (by positivity)]
    calc (1 / ((q : ℝ) ^ 2)) *
            |(∑ n0 ∈ AP0, volume.real { p : ℝ × ℝ | ((n0 : ℝ), p) ∈ K }) -
              (1 / (q : ℝ)) * volume.real K|
        ≤ (1 / ((q : ℝ) ^ 2)) * (16 * L ^ 2 * 1) :=
          mul_le_mul_of_nonneg_left hint0_bd (by positivity)
      _ = 16 * L ^ 2 / ((q : ℝ) ^ 2) := by ring
  have hL2_eq : L ^ 2 = Λ ^ ((2 : ℝ) / 3) := by
    dsimp [L]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hΛ0]
    congr 1; norm_num
  have htri := abs_add_le
    ((#pts : ℝ) -
      (1 / ((q : ℝ) ^ 2)) * ∑ n0 ∈ AP0, volume.real { p : ℝ × ℝ | ((n0 : ℝ), p) ∈ K })
    ((1 / ((q : ℝ) ^ 2)) * ∑ n0 ∈ AP0, volume.real { p : ℝ × ℝ | ((n0 : ℝ), p) ∈ K } -
      (1 / ((q : ℝ) ^ 3)) * volume.real K)
  have hadd_eq :
      ((#pts : ℝ) -
        (1 / ((q : ℝ) ^ 2)) * ∑ n0 ∈ AP0, volume.real { p : ℝ × ℝ | ((n0 : ℝ), p) ∈ K }) +
      ((1 / ((q : ℝ) ^ 2)) * ∑ n0 ∈ AP0, volume.real { p : ℝ × ℝ | ((n0 : ℝ), p) ∈ K } -
        (1 / ((q : ℝ) ^ 3)) * volume.real K) =
      (#pts : ℝ) - (1 / ((q : ℝ) ^ 3)) * volume.real K := by ring
  rw [hadd_eq] at htri
  change |(#pts : ℝ) - (1 / ((q : ℝ) ^ 3)) * volume.real K| ≤
    120 * Λ ^ ((2 : ℝ) / 3) / ((q : ℝ) ^ 2)
  rw [← hL2_eq]
  have hdiv_le : 106 * L ^ 2 / ((q : ℝ) ^ 2) ≤ 120 * L ^ 2 / ((q : ℝ) ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [sq_nonneg L]
  have h90_16 : 90 * L ^ 2 / ((q : ℝ) ^ 2) + 16 * L ^ 2 / ((q : ℝ) ^ 2) =
      106 * L ^ 2 / ((q : ℝ) ^ 2) := by ring
  linarith

/-- Modular admissibility predicate on `(ZMod q)³` for `M ∣ q` and `k ∣ q`:
`M ∣ x₀ x₁`, `M ∣ (x₀² - d x₂²)²`, and `k ∣ x₀, x₁, x₂`. -/
def isAdmissibleMod (d : ℤ) {M k q : ℕ} (hMq : M ∣ q) (hkq : k ∣ q)
    (r : ZMod q × ZMod q × ZMod q) : Prop :=
  let πM := ZMod.castHom hMq (ZMod M)
  let πk := ZMod.castHom hkq (ZMod k)
  πM r.1 * πM r.2.1 = 0 ∧
  (πM r.1 ^ 2 - (d : ZMod M) * πM r.2.2 ^ 2) ^ 2 = 0 ∧
  πk r.1 = 0 ∧ πk r.2.1 = 0 ∧ πk r.2.2 = 0

/-- Finite set of admissible residue classes modulo `q = lcm(k, M)`. -/
def admissibleResFinset (d : ℤ) (M k : ℕ) [NeZero (Nat.lcm k M)] :
    Finset (ZMod (Nat.lcm k M) × ZMod (Nat.lcm k M) × ZMod (Nat.lcm k M)) :=
  (Finset.univ : Finset _).filter
    (isAdmissibleMod d (Nat.dvd_lcm_right k M) (Nat.dvd_lcm_left k M))

/-- Local congruence density `#(admissibleResFinset d M k) / lcm(k, M)³` for `M, k ≥ 1`. -/
def localPairDensity (d : ℤ) (M k : ℕ) : ℝ :=
  if h : 1 ≤ M ∧ 1 ≤ k then
    let q := Nat.lcm k M
    let _ : NeZero q := ⟨(Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))).ne'⟩
    (#(admissibleResFinset d M k) : ℝ) / ((q : ℝ) ^ 3)
  else 0

lemma card_admissibleResFinset_le (d : ℤ) {M k : ℕ} (_hM : 1 ≤ M) (hk : 1 ≤ k)
    [NeZero (Nat.lcm k M)] :
    #(admissibleResFinset d M k) ≤ (Nat.lcm k M / k) ^ 3 := by
  set q : ℕ := Nat.lcm k M
  have hk_pos : 0 < k := hk
  have : NeZero k := ⟨hk_pos.ne'⟩
  have hkq : k ∣ q := Nat.dvd_lcm_left k M
  let K0 : Finset (ZMod q) :=
    (Finset.univ : Finset (ZMod q)).filter (fun z => ZMod.castHom hkq (ZMod k) z = 0)
  have hsub : admissibleResFinset d M k ⊆ K0 ×ˢ (K0 ×ˢ K0) := by
    intro r hr
    rw [admissibleResFinset, Finset.mem_filter] at hr
    rcases hr.2 with ⟨_, _, hk0, hk1, hk2⟩
    simp only [K0, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hk0, hk1, hk2⟩
  calc #(admissibleResFinset d M k)
      ≤ #(K0 ×ˢ (K0 ×ˢ K0)) := Finset.card_le_card hsub
    _ = (#K0) ^ 3 := by rw [Finset.card_product, Finset.card_product]; ring
    _ = (q / k) ^ 3 := by rw [card_fiber_castHom hk_pos hkq 0]

lemma localPairDensity_bounds (d : ℤ) {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    0 ≤ localPairDensity d M k ∧ localPairDensity d M k ≤ 1 / ((k : ℝ) ^ 3) := by
  unfold localPairDensity
  rw [dite_eq_left_of_eq_true (eq_true ⟨hM, hk⟩)]
  set q : ℕ := Nat.lcm k M
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have : NeZero q := ⟨hq_pos.ne'⟩
  refine ⟨by positivity, ?_⟩
  have hcard := card_admissibleResFinset_le d hM hk
  have hqk_mul : k * (q / k) = q := Nat.mul_div_cancel' (Nat.dvd_lcm_left k M)
  have hqk_real : ((q / k : ℕ) : ℝ) = (q : ℝ) / (k : ℝ) := by
    have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [eq_div_iff hk_rpos.ne']
    have : (((q / k) * k : ℕ) : ℝ) = (q : ℝ) := by
      rw [mul_comm]; exact_mod_cast hqk_mul
    simpa using this
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  calc (#(admissibleResFinset d M k) : ℝ) / ((q : ℝ) ^ 3)
      ≤ (((q / k) ^ 3 : ℕ) : ℝ) / ((q : ℝ) ^ 3) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = ((q / k : ℕ) : ℝ) ^ 3 / ((q : ℝ) ^ 3) := by push_cast; rfl
    _ = ((q : ℝ) / (k : ℝ)) ^ 3 / ((q : ℝ) ^ 3) := by rw [hqk_real]
    _ = 1 / ((k : ℝ) ^ 3) := by
        rw [div_pow]
        field_simp [hq_rpos.ne']

private lemma nat_dvd_natAbs_iff_castHom_zero {m q : ℕ} (hmq : m ∣ q) (a : ℤ) :
    m ∣ a.natAbs ↔ ZMod.castHom hmq (ZMod m) (a : ZMod q) = 0 := by
  rw [← Int.ofNat_dvd_left, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    map_intCast (ZMod.castHom hmq (ZMod m)) a]

private lemma mem_rawLatticeSet_iff_cutoff_and_res {d : ℤ} {B : ℝ} (hB : 1 ≤ B)
    {G M k : ℕ} (hG : 1 ≤ G) (hGM : G ≤ M) (_hk : 1 ≤ k)
    [NeZero (Nat.lcm k M)] (X : ℤ × ℤ × ℤ) :
    X ∈ rawLatticeSet d B G M k ↔
      (((X.1 : ℝ), ((X.2.1 : ℝ), (X.2.2 : ℝ))) ∈ realConeCutoff d ((G : ℝ) * B ^ 2) ∧
        ((X.1 : ZMod (Nat.lcm k M)), (X.2.1 : ZMod (Nat.lcm k M)),
          (X.2.2 : ZMod (Nat.lcm k M))) ∈ admissibleResFinset d M k) := by
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  set q : ℕ := Nat.lcm k M
  have hMq : M ∣ q := Nat.dvd_lcm_right k M
  have hkq : k ∣ q := Nat.dvd_lcm_left k M
  rw [mem_rawLatticeSet_iff hB0 hG hGM]
  have hpos_iff : (0 < X.1 ∧ X.2.1 ≠ 0) ↔ (1 ≤ (X.1 : ℝ) ∧ 1 ≤ |(X.2.1 : ℝ)|) := by
    constructor
    · rintro ⟨h0, h1⟩
      have h0' : (1 : ℤ) ≤ X.1 := h0
      have h1' : 1 ≤ X.2.1.natAbs := Int.natAbs_pos.mpr h1
      have hcast1 : ((X.2.1.natAbs : ℕ) : ℝ) = |(X.2.1 : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact ⟨by exact_mod_cast h0', by rw [← hcast1]; exact_mod_cast h1'⟩
    · rintro ⟨h0, h1⟩
      have h0' : (0 : ℤ) < X.1 := by
        have : (0 : ℝ) < (X.1 : ℝ) := lt_of_lt_of_le zero_lt_one h0
        exact_mod_cast this
      have h1' : X.2.1 ≠ 0 := by
        intro hzero; rw [hzero, Int.cast_zero, abs_zero] at h1; linarith
      exact ⟨h0', h1'⟩
  have hcast_abs : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hnum_eq : 0 < X.1 →
      ((chartNum d X : ℕ) : ℝ) =
        max ((X.1 : ℝ) * |(X.2.1 : ℝ)| *
              (max (X.1 : ℝ) (max |(X.2.1 : ℝ)| |(X.2.2 : ℝ)|)) ^ 2)
            (((X.1 : ℝ) ^ 2 - (d : ℝ) * (X.2.2 : ℝ) ^ 2) ^ 2) := by
    intro hX0
    have hx0_abs : |(X.1 : ℝ)| = (X.1 : ℝ) :=
      abs_of_pos (by exact_mod_cast hX0)
    unfold chartNum chartMax3
    push_cast
    rw [hcast_abs X.1, hcast_abs X.2.1, hcast_abs X.2.2,
      hcast_abs (X.1 ^ 2 - d * X.2.2 ^ 2), hx0_abs]
    congr 1
    push_cast
    exact sq_abs _
  have hdvd_M1 : M ∣ X.1.natAbs * X.2.1.natAbs ↔
      ZMod.castHom hMq (ZMod M) (X.1 : ZMod q) *
        ZMod.castHom hMq (ZMod M) (X.2.1 : ZMod q) = 0 := by
    rw [← Int.natAbs_mul, nat_dvd_natAbs_iff_castHom_zero hMq (X.1 * X.2.1)]
    push_cast; rw [map_mul]
  have hdvd_M2 : M ∣ (X.1 ^ 2 - d * X.2.2 ^ 2).natAbs ^ 2 ↔
      (ZMod.castHom hMq (ZMod M) (X.1 : ZMod q) ^ 2 -
        (d : ZMod M) * ZMod.castHom hMq (ZMod M) (X.2.2 : ZMod q) ^ 2) ^ 2 = 0 := by
    rw [← Int.natAbs_pow, nat_dvd_natAbs_iff_castHom_zero hMq ((X.1 ^ 2 - d * X.2.2 ^ 2) ^ 2)]
    push_cast
    simp only [map_pow, map_sub, map_mul, map_intCast]
  have hdvd_k0 := nat_dvd_natAbs_iff_castHom_zero hkq X.1
  have hdvd_k1 := nat_dvd_natAbs_iff_castHom_zero hkq X.2.1
  have hdvd_k2 := nat_dvd_natAbs_iff_castHom_zero hkq X.2.2
  simp only [admissibleResFinset, isAdmissibleMod, Finset.mem_filter, Finset.mem_univ, true_and,
    realConeCutoff, realConePos, Set.mem_ofPred_eq]
  rw [hdvd_M1, hdvd_M2, hdvd_k0, hdvd_k1, hdvd_k2]
  constructor
  · rintro ⟨h0, h1, hnum, hM1, hM2, hk0, hk1, hk2⟩
    have hge1 := hpos_iff.mp ⟨h0, h1⟩
    rw [hnum_eq h0] at hnum
    exact ⟨⟨⟨by exact_mod_cast h0, hnum⟩, hge1.1, hge1.2⟩, hM1, hM2, hk0, hk1, hk2⟩
  · rintro ⟨⟨⟨_, hnum⟩, hge0, hge1⟩, hM1, hM2, hk0, hk1, hk2⟩
    have ⟨h0, h1⟩ := hpos_iff.mpr ⟨hge0, hge1⟩
    rw [← hnum_eq h0] at hnum
    exact ⟨h0, h1, hnum, hM1, hM2, hk0, hk1, hk2⟩

/-- Pointwise lattice-to-cone approximation for `#(rawLatticeSet d B G (G * h) k)` across the
truncated sieve box `1 ≤ G ≤ cutoffTG B`, `1 ≤ h ≤ cutoffTh B`, `1 ≤ k ≤ cutoffTk B`. -/
lemma abs_card_rawLatticeSet_sub_cutoffVol_le {d : ℤ} (hd : d ≠ 0)
    {B : ℝ} (hB : (2 : ℝ) ^ (224 : ℕ) ≤ B)
    {G h k : ℕ} (hG1 : 1 ≤ G) (hG_le : G ≤ cutoffTG B)
    (hh1 : 1 ≤ h) (hh_le : h ≤ cutoffTh B)
    (hk1 : 1 ≤ k) (hk_le : k ≤ cutoffTk B) :
    |(#(rawLatticeSet d B G (G * h) k) : ℝ) -
        localPairDensity d (G * h) k * volume.real (realConeCutoff d ((G : ℝ) * B ^ 2))| ≤
      120 * (G : ℝ) ^ ((5 : ℝ) / 3) * (h : ℝ) * B ^ ((4 : ℝ) / 3) / ((k : ℝ) ^ 2) := by
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB
  have hB0 : 0 ≤ B := le_trans zero_le_one hB1
  set M : ℕ := G * h
  have hM1 : 1 ≤ M := Nat.mul_pos hG1 hh1
  have hGM : G ≤ M := Nat.le_mul_of_pos_right G hh1
  set q : ℕ := Nat.lcm k M
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have : NeZero q := ⟨by omega⟩
  set Λ : ℝ := (G : ℝ) * B ^ 2
  have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG1
  have hΛ1 : 1 ≤ Λ := by dsimp [Λ]; nlinarith [sq_nonneg (B - 1)]
  have hq_le_kGh : (q : ℝ) ≤ (k : ℝ) * (G : ℝ) * (h : ℝ) := by
    have hnat : q ≤ k * M := Nat.div_le_self (k * M) (Nat.gcd k M)
    have hr : (q : ℝ) ≤ ((k * (G * h) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hr
    linarith
  have hq_le_L : (q : ℝ) ≤ Λ ^ ((1 : ℝ) / 3) := by
    have hk_ub : (k : ℝ) ≤ B ^ ((1 : ℝ) / 28) :=
      le_trans (by exact_mod_cast hk_le) (Nat.floor_le (by positivity))
    have hG_ub : (G : ℝ) ≤ B ^ ((1 : ℝ) / 32) :=
      le_trans (by exact_mod_cast hG_le) (Nat.floor_le (by positivity))
    have hh_ub : (h : ℝ) ≤ B ^ ((1 : ℝ) / 224) :=
      le_trans (by exact_mod_cast hh_le) (Nat.floor_le (by positivity))
    calc (q : ℝ) ≤ (k : ℝ) * (G : ℝ) * (h : ℝ) := hq_le_kGh
      _ ≤ B ^ ((1 : ℝ) / 28) * B ^ ((1 : ℝ) / 32) * B ^ ((1 : ℝ) / 224) :=
          mul_le_mul (mul_le_mul hk_ub hG_ub (by positivity) (by positivity))
            hh_ub (by positivity) (by positivity)
      _ = B ^ ((1 : ℝ) / 14) := by
          have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
          rw [← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]
          congr 1; norm_num
      _ ≤ B ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
      _ = (B ^ 2) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB0]
          congr 1; norm_num
      _ ≤ Λ ^ ((1 : ℝ) / 3) := by
          dsimp [Λ]
          exact Real.rpow_le_rpow (sq_nonneg B) (le_mul_of_one_le_left (sq_nonneg B) hG_ge1)
            (by norm_num)
  set N_box : ℤ := ⌊2 * Λ ^ ((1 : ℝ) / 3)⌋
  set B1 : Finset ℤ := Finset.Icc (-N_box) N_box
  let ptsOf : ZMod q × ZMod q × ZMod q → Finset (ℤ × ℤ × ℤ) := fun r =>
    (B1 ×ˢ (B1 ×ˢ B1)).filter fun X : ℤ × ℤ × ℤ =>
      ((X.1 : ZMod q), (X.2.1 : ZMod q), (X.2.2 : ZMod q)) = r ∧
      ((X.1 : ℝ), ((X.2.1 : ℝ), (X.2.2 : ℝ))) ∈ realConeCutoff d Λ
  have hbox_cov : ∀ X : ℤ × ℤ × ℤ,
      ((X.1 : ℝ), ((X.2.1 : ℝ), (X.2.2 : ℝ))) ∈ realConeCutoff d Λ →
        X ∈ B1 ×ˢ (B1 ×ˢ B1) := by
    intro X hX
    have hsub := realConeCutoff_subset_box hd hΛ1 hX
    have h1D : ∀ z : ℤ,
        (z : ℝ) ∈ Set.Icc (-2 * Λ ^ ((1 : ℝ) / 3)) (2 * Λ ^ ((1 : ℝ) / 3)) → z ∈ B1 := by
      intro z hz
      rw [Set.mem_Icc] at hz
      refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr hz.2⟩
      have : -(z : ℝ) ≤ 2 * Λ ^ ((1 : ℝ) / 3) := by linarith
      have hle : -z ≤ N_box := Int.le_floor.mpr (by simpa using this)
      omega
    exact Finset.mem_product.mpr ⟨h1D X.1 hsub.1,
      Finset.mem_product.mpr ⟨h1D X.2.1 hsub.2.1, h1D X.2.2 hsub.2.2⟩⟩
  have hpart : rawLatticeSet d B G M k = (admissibleResFinset d M k).biUnion ptsOf := by
    ext X
    rw [mem_rawLatticeSet_iff_cutoff_and_res hB1 hG1 hGM hk1 X, Finset.mem_biUnion]
    constructor
    · rintro ⟨hcut, hres⟩
      exact ⟨((X.1 : ZMod q), (X.2.1 : ZMod q), (X.2.2 : ZMod q)), hres,
        Finset.mem_filter.mpr ⟨hbox_cov X hcut, rfl, hcut⟩⟩
    · rintro ⟨r, hres, hpts⟩
      rcases Finset.mem_filter.mp hpts with ⟨_, rfl, hcut⟩
      exact ⟨hcut, hres⟩
  have hdisj : ((admissibleResFinset d M k : Set _)).PairwiseDisjoint ptsOf := by
    intro r1 _ r2 _ hne
    refine Finset.disjoint_left.mpr fun X h1 h2 => ?_
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hcard_sum : (#(rawLatticeSet d B G M k) : ℝ) =
      ∑ r ∈ admissibleResFinset d M k, (#(ptsOf r) : ℝ) := by
    rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hd_eq : localPairDensity d M k =
      (#(admissibleResFinset d M k) : ℝ) * (1 / ((q : ℝ) ^ 3)) := by
    unfold localPairDensity
    rw [dite_eq_left_of_eq_true (eq_true ⟨hM1, hk1⟩)]
    ring
  rw [hcard_sum, hd_eq, mul_assoc,
    show (#(admissibleResFinset d M k) : ℝ) *
        ((1 / ((q : ℝ) ^ 3)) * volume.real (realConeCutoff d Λ)) =
      ∑ _r ∈ admissibleResFinset d M k,
        (1 / ((q : ℝ) ^ 3)) * volume.real (realConeCutoff d Λ) by
      rw [Finset.sum_const, nsmul_eq_mul],
    ← Finset.sum_sub_distrib]
  have hcard_adm_le : (#(admissibleResFinset d M k) : ℝ) ≤ ((q : ℝ) ^ 3) / ((k : ℝ) ^ 3) := by
    have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have h1 := (localPairDensity_bounds d hM1 hk1).2
    unfold localPairDensity at h1
    rw [dite_eq_left_of_eq_true (eq_true ⟨hM1, hk1⟩)] at h1
    rwa [div_le_iff₀ (pow_pos hq_rpos 3), div_mul_eq_mul_div, one_mul] at h1
  have hΛ23 : Λ ^ ((2 : ℝ) / 3) = (G : ℝ) ^ ((2 : ℝ) / 3) * B ^ ((4 : ℝ) / 3) := by
    dsimp [Λ]
    rw [Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg B),
      ← Real.rpow_natCast B 2, ← Real.rpow_mul hB0]
    congr 2; norm_num
  have hG_pow : (G : ℝ) * (G : ℝ) ^ ((2 : ℝ) / 3) = (G : ℝ) ^ ((5 : ℝ) / 3) := by
    have hG_rpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG1
    calc (G : ℝ) * (G : ℝ) ^ ((2 : ℝ) / 3)
        = (G : ℝ) ^ (1 : ℝ) * (G : ℝ) ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
      _ = (G : ℝ) ^ ((5 : ℝ) / 3) := by
          rw [← Real.rpow_add hG_rpos]; congr 1; norm_num
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  calc |∑ r ∈ admissibleResFinset d M k,
          ((#(ptsOf r) : ℝ) - (1 / ((q : ℝ) ^ 3)) * volume.real (realConeCutoff d Λ))|
      ≤ ∑ r ∈ admissibleResFinset d M k,
          |(#(ptsOf r) : ℝ) - (1 / ((q : ℝ) ^ 3)) * volume.real (realConeCutoff d Λ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ admissibleResFinset d M k, (120 * Λ ^ ((2 : ℝ) / 3) / ((q : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun r _ => card_res_realConeCutoff_approx hd hΛ1 hq1 hq_le_L r
    _ = (#(admissibleResFinset d M k) : ℝ) * (120 * Λ ^ ((2 : ℝ) / 3) / ((q : ℝ) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((q : ℝ) ^ 3) / ((k : ℝ) ^ 3)) * (120 * Λ ^ ((2 : ℝ) / 3) / ((q : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hcard_adm_le (by positivity)
    _ = 120 * (q : ℝ) * Λ ^ ((2 : ℝ) / 3) / ((k : ℝ) ^ 3) := by
        field_simp [hq_rpos.ne', hk_rpos.ne']
    _ ≤ 120 * ((k : ℝ) * (G : ℝ) * (h : ℝ)) * Λ ^ ((2 : ℝ) / 3) / ((k : ℝ) ^ 3) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hq_le_kGh (by norm_num)) (by positivity)
    _ = 120 * ((G : ℝ) * (G : ℝ) ^ ((2 : ℝ) / 3)) * (h : ℝ) * B ^ ((4 : ℝ) / 3) /
          ((k : ℝ) ^ 2) := by
        rw [hΛ23]
        field_simp [hk_rpos.ne']
    _ = 120 * (G : ℝ) ^ ((5 : ℝ) / 3) * (h : ℝ) * B ^ ((4 : ℝ) / 3) / ((k : ℝ) ^ 2) := by
        rw [hG_pow]

/-! ### Section 3: Cusp Volume Removal (`realConeCutoff` to `realConePos`) -/

private lemma integrable_cuspMajorant {d : ℤ} (hd : d ≠ 0) :
    Integrable (fun u : ℝ × ℝ =>
      (1 + |u.1| ^ (-(1 : ℝ) / 2)) * (archMax2D d u) ^ (-(5 : ℝ) / 8)) := by
  have hd_ge1 : (1 : ℝ) ≤ |(d : ℝ)| := one_le_abs_intCast_of_ne_zero hd
  set r : ℝ := (Real.sqrt (max 0 (d : ℝ)))⁻¹
  let G₁ : ℝ → ℝ := fun x =>
    (Set.Icc (-1 : ℝ) 1).indicator (fun t => 2 * |t| ^ (-(7 : ℝ) / 8)) x +
      (Set.Icc (-1 : ℝ) 1)ᶜ.indicator (fun t => 2 * |t| ^ (-(17 : ℝ) / 16)) x
  let G₂ : ℝ → ℝ := fun y =>
    (Set.Icc (-2 : ℝ) 2).indicator
        (fun v => 1 + |v - r| ^ (-(1 : ℝ) / 2) + |v - (-r)| ^ (-(1 : ℝ) / 2)) y +
      (Set.Icc (-2 : ℝ) 2)ᶜ.indicator (fun v => 4 * |v| ^ (-(13 : ℝ) / 12)) y
  have hG1 : Integrable G₁ := by
    have h1_in0 : Integrable ((Set.Icc (-1 : ℝ) 1).indicator fun t : ℝ => |t| ^ (-(7 : ℝ) / 8)) := by
      simpa [sub_zero] using
        integrable_abs_sub_rpow_Icc (p := -(7 : ℝ) / 8) (by norm_num) 0 1 zero_lt_one
    have h1_in : Integrable ((Set.Icc (-1 : ℝ) 1).indicator
        fun t : ℝ => 2 * |t| ^ (-(7 : ℝ) / 8)) := by
      refine (h1_in0.const_mul 2).congr (ae_of_all _ fun t => ?_)
      by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [ht]
    have h1_out0 := (integrable_abs_rpow_compl_Icc (p := -(17 : ℝ) / 16) (c := 1)
      (by norm_num) zero_lt_one).const_mul 2
    have h1_out : Integrable ((Set.Icc (-1 : ℝ) 1)ᶜ.indicator
        fun t : ℝ => 2 * |t| ^ (-(17 : ℝ) / 16)) := by
      refine h1_out0.congr (ae_of_all _ fun t => ?_)
      by_cases ht : t ∈ (Set.Icc (-1 : ℝ) 1)ᶜ <;> simp [ht]
    exact h1_in.add h1_out
  have hG2 : Integrable G₂ := by
    have h2a : Integrable ((Set.Icc (-2 : ℝ) 2).indicator fun _ : ℝ => (1 : ℝ)) := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (hs := measure_Icc_lt_top.ne)
    have h2b := integrable_abs_sub_rpow_Icc (p := -(1 : ℝ) / 2) (by norm_num) r 2 (by norm_num)
    have h2c := integrable_abs_sub_rpow_Icc (p := -(1 : ℝ) / 2) (by norm_num) (-r) 2 (by norm_num)
    have h2_in : Integrable ((Set.Icc (-2 : ℝ) 2).indicator
        fun v => 1 + |v - r| ^ (-(1 : ℝ) / 2) + |v - (-r)| ^ (-(1 : ℝ) / 2)) := by
      refine ((h2a.add h2b).add h2c).congr (ae_of_all _ fun v => ?_)
      by_cases hv : v ∈ Set.Icc (-2 : ℝ) 2 <;> simp [hv, add_assoc]
    have h2_out0 := (integrable_abs_rpow_compl_Icc (p := -(13 : ℝ) / 12) (c := 2)
      (by norm_num) (by norm_num)).const_mul 4
    have h2_out : Integrable ((Set.Icc (-2 : ℝ) 2)ᶜ.indicator
        fun v => 4 * |v| ^ (-(13 : ℝ) / 12)) := by
      refine h2_out0.congr (ae_of_all _ fun v => ?_)
      by_cases hv : v ∈ (Set.Icc (-2 : ℝ) 2)ᶜ <;> simp [hv]
    exact h2_in.add h2_out
  have hprod : Integrable (fun u : ℝ × ℝ => G₁ u.1 * G₂ u.2) := hG1.smul_prod hG2
  have hmeas : Measurable (fun u : ℝ × ℝ =>
      (1 + |u.1| ^ (-(1 : ℝ) / 2)) * (archMax2D d u) ^ (-(5 : ℝ) / 8)) :=
    (measurable_const.add ((continuous_abs.measurable.comp measurable_fst).pow_const _)).mul
      ((measurable_archMax2D d).pow_const _)
  have hae_good : ∀ᵐ u : ℝ × ℝ ∂volume, u.1 ≠ 0 ∧ 1 - (d : ℝ) * u.2 ^ 2 ≠ 0 := by
    rw [ae_iff]
    have hsub : {u : ℝ × ℝ | ¬ (u.1 ≠ 0 ∧ 1 - (d : ℝ) * u.2 ^ 2 ≠ 0)} ⊆
        (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ∪
          ((Set.univ : Set ℝ) ×ˢ ({r, -r} : Set ℝ)) := by
      rintro ⟨u1, u2⟩ hbad
      by_cases hu1 : u1 = 0
      · exact Or.inl ⟨Set.mem_singleton_iff.mpr hu1, trivial⟩
      · right
        refine ⟨trivial, ?_⟩
        have hu2 : 1 - (d : ℝ) * u2 ^ 2 = 0 := by
          change ¬ (u1 ≠ 0 ∧ 1 - (d : ℝ) * u2 ^ 2 ≠ 0) at hbad; tauto
        have hdu2 : (d : ℝ) * u2 ^ 2 = 1 := by linarith
        have hd_pos : 0 < (d : ℝ) := by
          by_contra hnp
          have : (d : ℝ) * u2 ^ 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hnp) (sq_nonneg u2)
          linarith
        have hr_sq : r ^ 2 = 1 / (d : ℝ) := by
          dsimp [r]; rw [inv_pow, max_eq_right hd_pos.le, Real.sq_sqrt hd_pos.le, one_div]
        have hu2_sq : u2 ^ 2 = r ^ 2 := by rw [hr_sq, eq_div_iff hd_pos.ne']; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2_sq with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
    have hnull1 : (volume : Measure (ℝ × ℝ)) (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hnull2 : (volume : Measure (ℝ × ℝ)) ((Set.univ : Set ℝ) ×ˢ ({r, -r} : Set ℝ)) = 0 := by
      have hpair : (volume : Measure ℝ) ({r, -r} : Set ℝ) = 0 :=
        measure_union_null (measure_singleton r) (measure_singleton (-r))
      rw [Measure.volume_eq_prod, Measure.prod_prod, hpair, mul_zero]
    exact measure_mono_null hsub (measure_union_null hnull1 hnull2)
  refine hprod.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hae_good] with ⟨x, y⟩ ⟨hx_ne, hy_ne⟩
  dsimp only at hx_ne hy_ne
  have hx_pos : 0 < |x| := abs_pos.mpr hx_ne
  have hM_nn : 0 ≤ (archMax2D d (x, y)) ^ (-(5 : ℝ) / 8) :=
    Real.rpow_nonneg (le_max_of_le_right (sq_nonneg _)) _
  have hnn : 0 ≤ (1 + |x| ^ (-(1 : ℝ) / 2)) * (archMax2D d (x, y)) ^ (-(5 : ℝ) / 8) :=
    mul_nonneg (by positivity) hM_nn
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  set A : ℝ := |x| * (max (1 : ℝ) (max |x| |y|)) ^ 2
  set B_y : ℝ := (1 - (d : ℝ) * y ^ 2) ^ 2
  have hM_ge1 : (1 : ℝ) ≤ max (1 : ℝ) (max |x| |y|) := le_max_left _ _
  have hAp : 0 < A := mul_pos hx_pos (pow_pos (lt_of_lt_of_le zero_lt_one hM_ge1) 2)
  have hBp : 0 < B_y := sq_pos_of_ne_zero hy_ne
  have hA_ge_x : |x| ≤ A :=
    le_mul_of_one_le_right hx_pos.le (by nlinarith)
  have hA_ge_x3 : |x| ^ 3 ≤ A := by
    dsimp [A]
    have hx_le_m : |x| ≤ max (1 : ℝ) (max |x| |y|) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    calc |x| ^ 3 = |x| * |x| ^ 2 := by ring
      _ ≤ |x| * (max (1 : ℝ) (max |x| |y|)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_pos.le hx_le_m 2) hx_pos.le
  have hB_quarter : B_y ^ (-(1 / 4 : ℝ)) = |1 - (d : ℝ) * y ^ 2| ^ (-(1 : ℝ) / 2) := by
    dsimp [B_y]
    rw [← sq_abs, ← Real.rpow_natCast |1 - (d : ℝ) * y ^ 2| 2,
      ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hfar_y : y ∉ Set.Icc (-2 : ℝ) 2 → (9 / 16 : ℝ) * y ^ 4 ≤ B_y := by
    intro hy_out
    have hy2 : 2 < |y| := by
      by_contra hle
      exact hy_out (abs_le.mp (not_lt.mp hle))
    have hy_sq : 4 ≤ y ^ 2 := by
      have : (2 : ℝ) ^ 2 < |y| ^ 2 := pow_lt_pow_left₀ hy2 (by norm_num) (by norm_num)
      rw [sq_abs] at this; linarith
    have hdy_ge : y ^ 2 ≤ |(d : ℝ) * y ^ 2| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
      exact le_mul_of_one_le_left (sq_nonneg y) hd_ge1
    have hsub_ge : (3 / 4 : ℝ) * y ^ 2 ≤ |1 - (d : ℝ) * y ^ 2| := by
      have htri : |(d : ℝ) * y ^ 2| - 1 ≤ |1 - (d : ℝ) * y ^ 2| := by
        rw [abs_sub_comm]
        have hsub_abs := abs_sub_abs_le_abs_sub ((d : ℝ) * y ^ 2) 1
        rwa [abs_one] at hsub_abs
      linarith
    dsimp [B_y]
    rw [← sq_abs]
    calc (9 / 16 : ℝ) * y ^ 4 = ((3 / 4 : ℝ) * y ^ 2) ^ 2 := by ring
      _ ≤ |1 - (d : ℝ) * y ^ 2| ^ 2 := pow_le_pow_left₀ (by positivity) hsub_ge 2
  have h916_le : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ((9 / 16 : ℝ)) ^ (-q) ≤ 4 := by
    intro q hq0 hq1
    calc ((9 / 16 : ℝ)) ^ (-q) ≤ ((1 / 4 : ℝ)) ^ (-q) :=
          rpow_neg_anti_of_pos (by norm_num) (by norm_num) hq0
      _ = (4 : ℝ) ^ q := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
      _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
      _ = 4 := Real.rpow_one 4
  by_cases hx_in : x ∈ Set.Icc (-1 : ℝ) 1
  · have hx_le1 : |x| ≤ 1 := abs_le.mpr hx_in
    have hG1_val : G₁ x = 2 * |x| ^ (-(7 : ℝ) / 8) := by
      dsimp [G₁]; simp [hx_in]
    rw [hG1_val]
    have h1_le_xhalf : 1 ≤ |x| ^ (-(1 : ℝ) / 2) := by
      have := rpow_neg_anti_of_pos hx_pos hx_le1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [Real.one_rpow, show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring] at this
    have hpref : 1 + |x| ^ (-(1 : ℝ) / 2) ≤ 2 * |x| ^ (-(1 : ℝ) / 2) := by linarith
    by_cases hy_in : y ∈ Set.Icc (-2 : ℝ) 2
    · have hG2_val : G₂ y =
          1 + |y - r| ^ (-(1 : ℝ) / 2) + |y - (-r)| ^ (-(1 : ℝ) / 2) := by
        dsimp [G₂]; simp [hy_in]
      rw [hG2_val]
      have hsplit : (archMax2D d (x, y)) ^ (-(5 : ℝ) / 8) ≤
          A ^ (-(3 / 8 : ℝ)) * B_y ^ (-(1 / 4 : ℝ)) := by
        change (max A B_y) ^ (-(5 : ℝ) / 8) ≤ _
        rw [show -(5 : ℝ) / 8 = -(3 / 8 + 1 / 4 : ℝ) by norm_num]
        exact max_rpow_neg_le_mul hAp hBp (by norm_num) (by norm_num)
      have hA_bd : A ^ (-(3 / 8 : ℝ)) ≤ |x| ^ (-(3 / 8 : ℝ)) :=
        rpow_neg_anti_of_pos hx_pos hA_ge_x (by norm_num)
      have hB_bd : B_y ^ (-(1 / 4 : ℝ)) ≤ G₂ y := by
        rw [hB_quarter, hG2_val]
        exact one_sub_mul_sq_rpow_neg_half_le hd y
      have hG2_nn : 0 ≤ G₂ y := le_trans (by positivity) hB_bd
      rw [← hG2_val]
      calc (1 + |x| ^ (-(1 : ℝ) / 2)) * (archMax2D d (x, y)) ^ (-(5 : ℝ) / 8)
          ≤ (2 * |x| ^ (-(1 : ℝ) / 2)) * (|x| ^ (-(3 / 8 : ℝ)) * G₂ y) :=
            mul_le_mul hpref
              (le_trans hsplit (mul_le_mul hA_bd hB_bd (by positivity) (by positivity)))
              hM_nn (by positivity)
        _ = (2 * (|x| ^ (-(1 : ℝ) / 2) * |x| ^ (-(3 / 8 : ℝ)))) * G₂ y := by ring
        _ = (2 * |x| ^ (-(7 : ℝ) / 8)) * G₂ y := by
            rw [← Real.rpow_add hx_pos]; congr 3; norm_num
    · have hG2_val : G₂ y = 4 * |y| ^ (-(13 : ℝ) / 12) := by
        dsimp [G₂]; simp [hy_in]
      rw [hG2_val]
      have hy_gt1 : 1 ≤ |y| := by
        by_contra hlt
        exact hy_in (abs_le.mp (by linarith))
      have hy_pos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy_gt1
      have hxhalf_le : |x| ^ (-(1 : ℝ) / 2) ≤ |x| ^ (-(7 : ℝ) / 8) := by
        have h1 : |x| ^ ((7 : ℝ) / 8) ≤ |x| ^ ((1 : ℝ) / 2) := by
          have hinv : 1 ≤ |x|⁻¹ := one_le_inv₀ hx_pos |>.mpr hx_le1
          have := Real.rpow_le_rpow_of_exponent_le hinv (by norm_num : (1 : ℝ) / 2 ≤ 7 / 8)
          rw [Real.inv_rpow hx_pos.le, Real.inv_rpow hx_pos.le] at this
          exact (inv_le_inv₀ (Real.rpow_pos_of_pos hx_pos _)
            (Real.rpow_pos_of_pos hx_pos _)).mp this
        rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
          show -(7 : ℝ) / 8 = -((7 : ℝ) / 8) by ring,
          Real.rpow_neg hx_pos.le, Real.rpow_neg hx_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _) h1
      have hM_bd : (archMax2D d (x, y)) ^ (-(5 : ℝ) / 8) ≤ 4 * |y| ^ (-(13 : ℝ) / 12) := by
        have h1 : B_y ≤ archMax2D d (x, y) := le_max_right A B_y
        have h2 : (9 / 16 : ℝ) * y ^ 4 ≤ archMax2D d (x, y) := le_trans (hfar_y hy_in) h1
        have hy4_pos : 0 < (9 / 16 : ℝ) * y ^ 4 := by
          have : 0 < y ^ 4 := by
            have : |y| ^ 4 = y ^ 4 := by
              calc |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
                _ = (y ^ 2) ^ 2 := by rw [sq_abs]
                _ = y ^ 4 := by ring
            rw [← this]; positivity
          positivity
        calc (archMax2D d (x, y)) ^ (-(5 : ℝ) / 8)
            ≤ ((9 / 16 : ℝ) * y ^ 4) ^ (-(5 / 8 : ℝ)) := by
              rw [show -(5 : ℝ) / 8 = -(5 / 8 : ℝ) by ring]
              exact rpow_neg_anti_of_pos hy4_pos h2 (by norm_num)
          _ = ((9 / 16 : ℝ)) ^ (-(5 / 8 : ℝ)) * (|y| ^ 4) ^ (-(5 / 8 : ℝ)) := by
              have hy4_abs : y ^ 4 = |y| ^ 4 := by
                calc y ^ 4 = (y ^ 2) ^ 2 := by ring
                  _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
                  _ = |y| ^ 4 := by ring
              rw [hy4_abs, Real.mul_rpow (by norm_num) (by positivity)]
          _ = ((9 / 16 : ℝ)) ^ (-(5 / 8 : ℝ)) * |y| ^ (-(5 : ℝ) / 2) := by
              rw [← Real.rpow_natCast |y| 4, ← Real.rpow_mul hy_pos.le]
              congr 2; norm_num
          _ ≤ 4 * |y| ^ (-(13 : ℝ) / 12) :=
              mul_le_mul (h916_le (5 / 8) (by norm_num) (by norm_num))
                (Real.rpow_le_rpow_of_exponent_le hy_gt1 (by norm_num))
                (by positivity) (by norm_num)
      exact mul_le_mul (le_trans hpref (mul_le_mul_of_nonneg_left hxhalf_le zero_le_two))
        hM_bd hM_nn (by positivity)
  · have hx_gt1 : 1 ≤ |x| := by
      by_contra hlt
      exact hx_in (abs_le.mp (by linarith))
    have hG1_val : G₁ x = 2 * |x| ^ (-(17 : ℝ) / 16) := by
      dsimp [G₁]; simp [hx_in]
    rw [hG1_val]
    have hpref : 1 + |x| ^ (-(1 : ℝ) / 2) ≤ 2 := by
      have : |x| ^ (-(1 : ℝ) / 2) ≤ |x| ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx_gt1 (by norm_num)
      rw [Real.rpow_zero] at this
      linarith
    by_cases hy_in : y ∈ Set.Icc (-2 : ℝ) 2
    · have hG2_val : G₂ y =
          1 + |y - r| ^ (-(1 : ℝ) / 2) + |y - (-r)| ^ (-(1 : ℝ) / 2) := by
        dsimp [G₂]; simp [hy_in]
      rw [hG2_val]
      have hsplit : (archMax2D d (x, y)) ^ (-(5 : ℝ) / 8) ≤
          A ^ (-(3 / 8 : ℝ)) * B_y ^ (-(1 / 4 : ℝ)) := by
        change (max A B_y) ^ (-(5 : ℝ) / 8) ≤ _
        rw [show -(5 : ℝ) / 8 = -(3 / 8 + 1 / 4 : ℝ) by norm_num]
        exact max_rpow_neg_le_mul hAp hBp (by norm_num) (by norm_num)
      have hA_bd : A ^ (-(3 / 8 : ℝ)) ≤ |x| ^ (-(17 : ℝ) / 16) := by
        calc A ^ (-(3 / 8 : ℝ)) ≤ (|x| ^ 3) ^ (-(3 / 8 : ℝ)) :=
              rpow_neg_anti_of_pos (pow_pos hx_pos 3) hA_ge_x3 (by norm_num)
          _ = |x| ^ (-(9 : ℝ) / 8) := by
              rw [← Real.rpow_natCast |x| 3, ← Real.rpow_mul hx_pos.le]
              congr 1; norm_num
          _ ≤ |x| ^ (-(17 : ℝ) / 16) :=
              Real.rpow_le_rpow_of_exponent_le hx_gt1 (by norm_num)
      have hB_bd : B_y ^ (-(1 / 4 : ℝ)) ≤ G₂ y := by
        rw [hB_quarter, hG2_val]
        exact one_sub_mul_sq_rpow_neg_half_le hd y
      have hG2_nn : 0 ≤ G₂ y := le_trans (by positivity) hB_bd
      rw [← hG2_val]
      calc (1 + |x| ^ (-(1 : ℝ) / 2)) * (archMax2D d (x, y)) ^ (-(5 : ℝ) / 8)
          ≤ 2 * (|x| ^ (-(17 : ℝ) / 16) * G₂ y) :=
            mul_le_mul hpref
              (le_trans hsplit (mul_le_mul hA_bd hB_bd (by positivity) (by positivity)))
              hM_nn zero_le_two
        _ = (2 * |x| ^ (-(17 : ℝ) / 16)) * G₂ y := by ring
    · have hG2_val : G₂ y = 4 * |y| ^ (-(13 : ℝ) / 12) := by
        dsimp [G₂]; simp [hy_in]
      rw [hG2_val]
      have hy_gt1 : 1 ≤ |y| := by
        by_contra hlt
        exact hy_in (abs_le.mp (by linarith))
      have hy_pos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy_gt1
      have hsplit : (archMax2D d (x, y)) ^ (-(5 : ℝ) / 8) ≤
          A ^ (-(17 / 48 : ℝ)) * B_y ^ (-(13 / 48 : ℝ)) := by
        change (max A B_y) ^ (-(5 : ℝ) / 8) ≤ _
        rw [show -(5 : ℝ) / 8 = -(17 / 48 + 13 / 48 : ℝ) by norm_num]
        exact max_rpow_neg_le_mul hAp hBp (by norm_num) (by norm_num)
      have hA_bd : A ^ (-(17 / 48 : ℝ)) ≤ |x| ^ (-(17 : ℝ) / 16) := by
        calc A ^ (-(17 / 48 : ℝ)) ≤ (|x| ^ 3) ^ (-(17 / 48 : ℝ)) :=
              rpow_neg_anti_of_pos (pow_pos hx_pos 3) hA_ge_x3 (by norm_num)
          _ = |x| ^ (-(17 : ℝ) / 16) := by
              rw [← Real.rpow_natCast |x| 3, ← Real.rpow_mul hx_pos.le]
              congr 1; norm_num
      have hB_bd : B_y ^ (-(13 / 48 : ℝ)) ≤ 4 * |y| ^ (-(13 : ℝ) / 12) := by
        have hy4_abs : y ^ 4 = |y| ^ 4 := by
          calc y ^ 4 = (y ^ 2) ^ 2 := by ring
            _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |y| ^ 4 := by ring
        have hy4_pos : 0 < (9 / 16 : ℝ) * y ^ 4 := by rw [hy4_abs]; positivity
        calc B_y ^ (-(13 / 48 : ℝ))
            ≤ ((9 / 16 : ℝ) * y ^ 4) ^ (-(13 / 48 : ℝ)) :=
              rpow_neg_anti_of_pos hy4_pos (hfar_y hy_in) (by norm_num)
          _ = ((9 / 16 : ℝ)) ^ (-(13 / 48 : ℝ)) * (|y| ^ 4) ^ (-(13 / 48 : ℝ)) := by
              rw [hy4_abs, Real.mul_rpow (by norm_num) (by positivity)]
          _ = ((9 / 16 : ℝ)) ^ (-(13 / 48 : ℝ)) * |y| ^ (-(13 : ℝ) / 12) := by
              rw [← Real.rpow_natCast |y| 4, ← Real.rpow_mul hy_pos.le]
              congr 2; norm_num
          _ ≤ 4 * |y| ^ (-(13 : ℝ) / 12) :=
              mul_le_mul_of_nonneg_right (h916_le (13 / 48) (by norm_num) (by norm_num))
                (by positivity)
      calc (1 + |x| ^ (-(1 : ℝ) / 2)) * (archMax2D d (x, y)) ^ (-(5 : ℝ) / 8)
          ≤ 2 * (|x| ^ (-(17 : ℝ) / 16) * (4 * |y| ^ (-(13 : ℝ) / 12))) :=
            mul_le_mul hpref
              (le_trans hsplit (mul_le_mul hA_bd hB_bd (by positivity) (by positivity)))
              hM_nn zero_le_two
        _ = (2 * |x| ^ (-(17 : ℝ) / 16)) * (4 * |y| ^ (-(13 : ℝ) / 12)) := by ring

/-- Power-saving `O_d(Λ^{5/8})` bound on the cusp volume removed from `realConePos d Λ` by
`realConeCutoff d Λ` for `Λ ≥ 1`. -/
lemma exists_cusp_volume_bound {d : ℤ} (hd : d ≠ 0) :
    ∃ C_cusp : ℝ, 0 < C_cusp ∧ ∀ Λ : ℝ, 1 ≤ Λ →
      |volume.real (realConePos d Λ) - volume.real (realConeCutoff d Λ)| ≤
        C_cusp * Λ ^ ((5 : ℝ) / 8) := by
  let maj : ℝ × ℝ → ℝ := fun u =>
    (1 + |u.1| ^ (-(1 : ℝ) / 2)) * (archMax2D d u) ^ (-(5 : ℝ) / 8)
  have hmaj_int : Integrable maj := integrable_cuspMajorant hd
  have hmaj_nn : ∀ u : ℝ × ℝ, 0 ≤ maj u := fun u =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (le_max_of_le_right (sq_nonneg _)) _)
  set I_maj : ℝ := ∫ u : ℝ × ℝ, maj u
  have hImaj_nn : 0 ≤ I_maj := integral_nonneg hmaj_nn
  refine ⟨I_maj / 3 + 1, by positivity, fun Λ hΛ => ?_⟩
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hsub_cone : realConeCutoff d Λ ⊆ realConePos d Λ := fun _ hx => hx.1
  have hvol_pos_fin : volume (realConePos d Λ) < ⊤ := by
    rw [volume_realConePos_eq hd hΛ_pos.le]
    exact ENNReal.ofReal_lt_top
  have hvol_cut_fin : volume (realConeCutoff d Λ) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub_cone) hvol_pos_fin
  have hdiff_eq :
      volume.real (realConePos d Λ) - volume.real (realConeCutoff d Λ) =
        volume.real (realConePos d Λ \ realConeCutoff d Λ) := by
    rw [Measure.real, Measure.real, Measure.real,
      measure_sdiff hsub_cone (measurableSet_realConeCutoff d Λ).nullMeasurableSet hvol_cut_fin.ne,
      ENNReal.toReal_sub_of_le (measure_mono hsub_cone) hvol_pos_fin.ne]
  have hcr_nn : 0 ≤ volume.real (realConePos d Λ \ realConeCutoff d Λ) := ENNReal.toReal_nonneg
  rw [hdiff_eq, abs_of_nonneg hcr_nn]
  set Cusp : Set (ℝ × (ℝ × ℝ)) := realConePos d Λ \ realConeCutoff d Λ
  have hCusp_meas : MeasurableSet Cusp :=
    (measurableSet_realConePos d Λ).diff (measurableSet_realConeCutoff d Λ)
  have hCusp_fin : volume Cusp < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) hvol_pos_fin
  have hae_u1 : ∀ᵐ u : ℝ × ℝ ∂volume, u.1 ≠ 0 := by
    rw [ae_iff]
    have hsub : {u : ℝ × ℝ | ¬ u.1 ≠ 0} = ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨u1, u2⟩; simp
    rw [hsub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hvol_le : volume Cusp ≤ ENNReal.ofReal ((Λ ^ ((5 : ℝ) / 8) / 3) * I_maj) := by
    rw [volume_eq_lintegral_proj hCusp_meas (fun z hz => hz.1.1)]
    have hae_le :
        ∀ᵐ u : ℝ × ℝ ∂volume,
          (∫⁻ x0 : ℝ,
            if 0 < x0 ∧ (x0, (x0 * u.1, x0 * u.2)) ∈ Cusp
            then ENNReal.ofReal (x0 ^ 2) else 0) ≤
          ENNReal.ofReal ((Λ ^ ((5 : ℝ) / 8) / 3) * maj u) := by
      filter_upwards [hae_u1] with ⟨u1, u2⟩ hu1_ne
      dsimp only at hu1_ne
      set M : ℝ := archMax2D d (u1, u2)
      have hM_pos : 0 < M := by
        have hm1 : 1 ≤ max (1 : ℝ) (max |u1| |u2|) := le_max_left _ _
        have hA_pos : 0 < |u1| * (max (1 : ℝ) (max |u1| |u2|)) ^ 2 :=
          mul_pos (abs_pos.mpr hu1_ne) (by nlinarith)
        exact lt_of_lt_of_le hA_pos (le_max_left _ _)
      set R : ℝ := (Λ / M) ^ ((1 : ℝ) / 4)
      have hΛM_pos : 0 < Λ / M := div_pos hΛ_pos hM_pos
      have hR_pos : 0 < R := Real.rpow_pos_of_pos hΛM_pos _
      have hR4 : R ^ 4 = Λ / M := by
        dsimp [R]
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hΛM_pos.le]
        norm_num
      set A_u : ℝ := max 1 |u1|⁻¹
      have hAu_pos : 0 < A_u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      set R_c : ℝ := min A_u R
      have hRc_pos : 0 < R_c := lt_min hAu_pos hR_pos
      have hcond_imp : ∀ x0 : ℝ,
          (0 < x0 ∧ (x0, (x0 * u1, x0 * u2)) ∈ Cusp) → (0 < x0 ∧ x0 ≤ R_c) := by
        rintro x0 ⟨hx0, hcone, hnot_cut⟩
        have habs1 : |x0 * u1| = x0 * |u1| := by rw [abs_mul, abs_of_pos hx0]
        have habs2 : |x0 * u2| = x0 * |u2| := by rw [abs_mul, abs_of_pos hx0]
        have hmax_in : max x0 (max |x0 * u1| |x0 * u2|) = x0 * max (1 : ℝ) (max |u1| |u2|) := by
          rw [habs1, habs2, ← real_mul_max_of_nonneg hx0.le,
            real_mul_max_of_nonneg hx0.le (b := 1), mul_one]
        have hscale : max (x0 * |x0 * u1| * (max x0 (max |x0 * u1| |x0 * u2|)) ^ 2)
            ((x0 ^ 2 - (d : ℝ) * (x0 * u2) ^ 2) ^ 2) = x0 ^ 4 * M := by
          have hA : x0 * |x0 * u1| * (max x0 (max |x0 * u1| |x0 * u2|)) ^ 2 =
              x0 ^ 4 * (|u1| * (max (1 : ℝ) (max |u1| |u2|)) ^ 2) := by
            rw [hmax_in, habs1]; ring
          have hB : (x0 ^ 2 - (d : ℝ) * (x0 * u2) ^ 2) ^ 2 =
              x0 ^ 4 * ((1 - (d : ℝ) * u2 ^ 2) ^ 2) := by ring
          rw [hA, hB, ← real_mul_max_of_nonneg (pow_nonneg hx0.le 4)]
          rfl
        have hx0_le_R : x0 ≤ R := by
          have hle := hcone.2
          rw [hscale] at hle
          have hx4 : x0 ^ 4 ≤ R ^ 4 := by rw [hR4, le_div_iff₀ hM_pos]; exact hle
          by_contra hgt
          have : R ^ 4 < x0 ^ 4 := pow_lt_pow_left₀ (lt_of_not_ge hgt) hR_pos.le (by norm_num)
          linarith
        have hx0_le_Au : x0 ≤ A_u := by
          have hnot_both : ¬ (1 ≤ x0 ∧ 1 ≤ |x0 * u1|) := fun hb => hnot_cut ⟨hcone, hb⟩
          by_cases hx1 : 1 ≤ x0
          · have hlt1 : |x0 * u1| < 1 := lt_of_not_ge fun hge => hnot_both ⟨hx1, hge⟩
            rw [habs1] at hlt1
            have hu1_pos : 0 < |u1| := abs_pos.mpr hu1_ne
            have : x0 ≤ |u1|⁻¹ := by
              rw [← one_div, le_div_iff₀ hu1_pos]
              linarith
            exact le_trans this (le_max_right _ _)
          · exact le_trans (le_of_not_ge hx1) (le_max_left _ _)
        exact ⟨hx0, le_min hx0_le_Au hx0_le_R⟩
      have hmono_x0 :
          (∫⁻ x0 : ℝ,
            if 0 < x0 ∧ (x0, (x0 * u1, x0 * u2)) ∈ Cusp
            then ENNReal.ofReal (x0 ^ 2) else 0) ≤
          ∫⁻ x0 : ℝ, if 0 < x0 ∧ x0 ≤ R_c then ENNReal.ofReal (x0 ^ 2) else 0 := by
        refine lintegral_mono fun x0 => ?_
        by_cases hc : 0 < x0 ∧ (x0, (x0 * u1, x0 * u2)) ∈ Cusp
        · simp only [hc, hcond_imp x0 hc]
          exact le_rfl
        · simp only [hc, ↓reduceIte, zero_le]
      refine le_trans hmono_x0 ?_
      rw [lintegral_x0_sq_Ioc hRc_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hRc_le : R_c ≤ A_u ^ ((1 : ℝ) / 6) * R ^ ((5 : ℝ) / 6) := by
        calc R_c = R_c ^ (1 : ℝ) := (Real.rpow_one R_c).symm
          _ = R_c ^ ((1 : ℝ) / 6 + (5 : ℝ) / 6) := by congr 1; norm_num
          _ = R_c ^ ((1 : ℝ) / 6) * R_c ^ ((5 : ℝ) / 6) := Real.rpow_add hRc_pos _ _
          _ ≤ A_u ^ ((1 : ℝ) / 6) * R ^ ((5 : ℝ) / 6) :=
              mul_le_mul (Real.rpow_le_rpow hRc_pos.le (min_le_left _ _) (by norm_num))
                (Real.rpow_le_rpow hRc_pos.le (min_le_right _ _) (by norm_num))
                (by positivity) (by positivity)
      have hAu_half : (A_u ^ ((1 : ℝ) / 6)) ^ 3 ≤ 1 + |u1| ^ (-(1 : ℝ) / 2) := by
        have heq : (A_u ^ ((1 : ℝ) / 6)) ^ 3 = A_u ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hAu_pos.le]
          congr 1; norm_num
        rw [heq]
        dsimp [A_u]
        rcases max_choice (1 : ℝ) |u1|⁻¹ with h1 | h2
        · rw [h1, Real.one_rpow]
          linarith [Real.rpow_nonneg (abs_nonneg u1) (-(1 : ℝ) / 2)]
        · rw [h2, Real.inv_rpow (abs_nonneg u1), ← Real.rpow_neg (abs_nonneg u1),
            show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring]
          linarith
      have hR_pow : (R ^ ((5 : ℝ) / 6)) ^ 3 = Λ ^ ((5 : ℝ) / 8) * M ^ (-(5 : ℝ) / 8) := by
        dsimp [R]
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hR_pos.le,
          ← Real.rpow_mul hΛM_pos.le,
          show ((1 : ℝ) / 4) * (((5 : ℝ) / 6) * (3 : ℕ)) = (5 : ℝ) / 8 by norm_num,
          Real.div_rpow hΛ_pos.le hM_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hM_pos.le, show -((5 : ℝ) / 8) = -(5 : ℝ) / 8 by ring]
      have hcube : R_c ^ 3 ≤
          Λ ^ ((5 : ℝ) / 8) * ((1 + |u1| ^ (-(1 : ℝ) / 2)) * M ^ (-(5 : ℝ) / 8)) := by
        calc R_c ^ 3 ≤ (A_u ^ ((1 : ℝ) / 6) * R ^ ((5 : ℝ) / 6)) ^ 3 :=
              pow_le_pow_left₀ hRc_pos.le hRc_le 3
          _ = (A_u ^ ((1 : ℝ) / 6)) ^ 3 * (R ^ ((5 : ℝ) / 6)) ^ 3 := mul_pow _ _ 3
          _ ≤ (1 + |u1| ^ (-(1 : ℝ) / 2)) * (Λ ^ ((5 : ℝ) / 8) * M ^ (-(5 : ℝ) / 8)) :=
              mul_le_mul hAu_half (le_of_eq hR_pow) (by positivity) (by positivity)
          _ = Λ ^ ((5 : ℝ) / 8) * ((1 + |u1| ^ (-(1 : ℝ) / 2)) * M ^ (-(5 : ℝ) / 8)) := by ring
      dsimp [maj, M]
      linarith
    refine le_trans (lintegral_mono_ae
      (g := fun u => ENNReal.ofReal ((Λ ^ ((5 : ℝ) / 8) / 3) * maj u))
      (hae_le.mono fun u hu => by convert hu)) ?_
    have hint_const : Integrable (fun u : ℝ × ℝ => (Λ ^ ((5 : ℝ) / 8) / 3) * maj u) :=
      hmaj_int.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_const
        (ae_of_all _ fun u => mul_nonneg (by positivity) (hmaj_nn u)),
      integral_const_mul]
  have hreal_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hImaj_nn)] at hreal_le
  change volume.real Cusp ≤ (Λ ^ ((5 : ℝ) / 8) / 3) * I_maj at hreal_le
  have hΛ58_pos : 0 < Λ ^ ((5 : ℝ) / 8) := Real.rpow_pos_of_pos hΛ_pos _
  nlinarith

/-- Truncated triple-Möbius sum with each discrete lattice count replaced by its exact
`3D` homogeneous height-cone volume `((G B²)^{3/4} · alphaBT · omegaInfty d)`. -/
def truncConeSum (d : ℤ) (B : ℝ) : ℝ :=
  (alphaBT * omegaInfty d * B ^ ((3 : ℝ) / 2)) *
    ∑ G ∈ Finset.Icc 1 (cutoffTG B),
      (G : ℝ) ^ ((3 : ℝ) / 4) *
        ∑ h ∈ Finset.Icc 1 (cutoffTh B),
          (μ h : ℝ) *
            ∑ k ∈ Finset.Icc 1 (cutoffTk B),
              (μ k : ℝ) * localPairDensity d (G * h) k

private lemma sum_Icc_inv_sq_le_two (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, 1 / ((k : ℝ) ^ 2)) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    norm_num
    rcases lt_or_ge N 2 with hlt | hge2
    · have : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty_of_lt hlt
      rw [this]; simp
    · have hterm : ∀ k ∈ Finset.Icc 2 N,
          ((k : ℝ) ^ 2)⁻¹ ≤ (((k - 1 : ℕ) : ℝ))⁻¹ - ((k : ℝ))⁻¹ := by
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          have : (k - 1 : ℕ) + 1 = k := by omega
          have hc : (((k - 1 : ℕ) + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast this
          push_cast at hc; linarith
        rw [hkm1_eq]
        have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hsub_pos : 0 < (k : ℝ) - 1 := by linarith
        have hk_pos : 0 < (k : ℝ) := by linarith
        rw [inv_sub_inv hsub_pos.ne' hk_pos.ne', inv_eq_one_div,
          div_le_div_iff₀ (pow_pos hk_pos 2) (mul_pos hsub_pos hk_pos)]
        nlinarith
      have htele : ∀ M : ℕ, 1 ≤ M →
          (∑ k ∈ Finset.Icc 2 M, ((((k - 1 : ℕ) : ℝ))⁻¹ - ((k : ℝ))⁻¹)) =
            1 - ((M : ℝ))⁻¹ := by
        intro M hM
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM
        induction m with
        | zero => simp
        | succ j ihj =>
          have hIcc : Finset.Icc 2 (1 + (j + 1)) = insert (1 + j + 1) (Finset.Icc 2 (1 + j)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ihj (Nat.le_add_right 1 j)]
          have hsub : 1 + j + 1 - 1 = 1 + j := by omega
          rw [hsub, show 1 + (j + 1) = 1 + j + 1 by omega]
          ring
      have htail : ∑ k ∈ Finset.Icc 2 N, ((k : ℝ) ^ 2)⁻¹ ≤ 1 :=
        calc ∑ k ∈ Finset.Icc 2 N, ((k : ℝ) ^ 2)⁻¹
            ≤ ∑ k ∈ Finset.Icc 2 N, ((((k - 1 : ℕ) : ℝ))⁻¹ - ((k : ℝ))⁻¹) :=
              Finset.sum_le_sum hterm
          _ = 1 - ((N : ℝ))⁻¹ := htele N (by omega)
          _ ≤ 1 := sub_le_self 1 (by positivity)
      linarith

private lemma sum3_prod_eq (c : ℝ) (s1 s2 s3 : Finset ℕ) (f g w : ℕ → ℝ) :
    (∑ G ∈ s1, ∑ h ∈ s2, ∑ k ∈ s3, (c * f G * g h) * w k) =
      c * (∑ G ∈ s1, f G) * (∑ h ∈ s2, g h) * (∑ k ∈ s3, w k) := by
  have h1 : ∀ G h, (∑ k ∈ s3, (c * f G * g h) * w k) =
      ((c * f G) * g h) * (∑ k ∈ s3, w k) := fun G h => (Finset.mul_sum _ _ _).symm
  simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Combined geometry-of-numbers & cusp-removal estimate: `truncSieveSum d B` is approximated by
`truncConeSum d B` up to `O_d(B^{3/2 - 1/800})` for all `B ≥ 2^224`. -/
lemma abs_truncSieveSum_sub_truncConeSum_le {d : ℤ} (hd : d ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, (2 : ℝ) ^ (224 : ℕ) ≤ B →
      |truncSieveSum d B - truncConeSum d B| ≤
        C * B ^ ((3 : ℝ) / 2 - 1 / 800) := by
  obtain ⟨C_cusp, hCcusp_pos, hcusp⟩ := exists_cusp_volume_bound hd
  refine ⟨240 + 2 * C_cusp, by positivity, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB
  have hB0 : 0 ≤ B := le_trans zero_le_one hB1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hvol_cone : ∀ G : ℕ, 1 ≤ G →
      volume.real (realConePos d ((G : ℝ) * B ^ 2)) =
        (alphaBT * omegaInfty d * B ^ ((3 : ℝ) / 2)) * (G : ℝ) ^ ((3 : ℝ) / 4) := by
    intro G _
    rw [Measure.real, volume_realConePos_eq hd (by positivity),
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by positivity)
        (by unfold alphaBT; norm_num)) (omegaInfty_pos hd).le),
      Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg B),
      ← Real.rpow_natCast B 2, ← Real.rpow_mul hB0,
      show (2 : ℕ) * ((3 : ℝ) / 4) = (3 : ℝ) / 2 by push_cast; norm_num]
    ring
  have hcone_rewrite :
      truncConeSum d B =
        ∑ G ∈ Finset.Icc 1 (cutoffTG B),
          ∑ h ∈ Finset.Icc 1 (cutoffTh B),
            ∑ k ∈ Finset.Icc 1 (cutoffTk B),
              (μ h : ℝ) * (μ k : ℝ) *
                (localPairDensity d (G * h) k *
                  volume.real (realConePos d ((G : ℝ) * B ^ 2))) := by
    unfold truncConeSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun G hG => ?_
    have hG1 : 1 ≤ G := (Finset.mem_Icc.mp hG).1
    rw [← mul_assoc, ← hvol_cone G hG1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_left_comm _ (μ h : ℝ), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  unfold truncSieveSum
  rw [hcone_rewrite, ← Finset.sum_sub_distrib]
  have habs_moeb : ∀ m : ℕ, |(μ m : ℝ)| ≤ 1 := fun m => by
    have := abs_moebius_le_one (n := m)
    exact_mod_cast this
  have hterm_bd : ∀ G ∈ Finset.Icc 1 (cutoffTG B),
      ∀ h ∈ Finset.Icc 1 (cutoffTh B),
        ∀ k ∈ Finset.Icc 1 (cutoffTk B),
          |(μ h : ℝ) * (μ k : ℝ) * (#(rawLatticeSet d B G (G * h) k) : ℝ) -
            (μ h : ℝ) * (μ k : ℝ) *
              (localPairDensity d (G * h) k *
                volume.real (realConePos d ((G : ℝ) * B ^ 2)))| ≤
          120 * (G : ℝ) ^ ((5 : ℝ) / 3) * (h : ℝ) * B ^ ((4 : ℝ) / 3) * (1 / ((k : ℝ) ^ 2)) +
            C_cusp * (G : ℝ) ^ ((5 : ℝ) / 8) * B ^ ((5 : ℝ) / 4) * (1 / ((k : ℝ) ^ 2)) := by
    intro G hG h hh k hk
    rcases Finset.mem_Icc.mp hG with ⟨hG1, hG_le⟩
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hh_le⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk_le⟩
    have hfactor :
        (μ h : ℝ) * (μ k : ℝ) * (#(rawLatticeSet d B G (G * h) k) : ℝ) -
          (μ h : ℝ) * (μ k : ℝ) *
            (localPairDensity d (G * h) k * volume.real (realConePos d ((G : ℝ) * B ^ 2))) =
        ((μ h : ℝ) * (μ k : ℝ)) *
          (((#(rawLatticeSet d B G (G * h) k) : ℝ) -
              localPairDensity d (G * h) k * volume.real (realConeCutoff d ((G : ℝ) * B ^ 2))) +
            localPairDensity d (G * h) k *
              (volume.real (realConeCutoff d ((G : ℝ) * B ^ 2)) -
                volume.real (realConePos d ((G : ℝ) * B ^ 2)))) := by ring
    rw [hfactor, abs_mul, abs_mul]
    have hmk_le1 : |(μ h : ℝ)| * |(μ k : ℝ)| ≤ 1 := by
      nlinarith [habs_moeb h, habs_moeb k, abs_nonneg (μ h : ℝ), abs_nonneg (μ k : ℝ)]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hmk_le1) ?_
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [← div_eq_mul_one_div]
      exact abs_card_rawLatticeSet_sub_cutoffVol_le hd hB hG1 hG_le hh1 hh_le hk1 hk_le
    · have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG1
      have hΛ1 : 1 ≤ (G : ℝ) * B ^ 2 := by nlinarith [sq_nonneg (B - 1)]
      have hlpd := localPairDensity_bounds d (Nat.mul_pos hG1 hh1) hk1
      rw [abs_mul, abs_of_nonneg hlpd.1, abs_sub_comm]
      have hk3_le_k2 : 1 / ((k : ℝ) ^ 3) ≤ 1 / ((k : ℝ) ^ 2) := by
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hk2_pos : 0 < (k : ℝ) ^ 2 := by positivity
        refine one_div_le_one_div_of_le hk2_pos ?_
        nlinarith
      have hΛ58 : ((G : ℝ) * B ^ 2) ^ ((5 : ℝ) / 8) =
          (G : ℝ) ^ ((5 : ℝ) / 8) * B ^ ((5 : ℝ) / 4) := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg B),
          ← Real.rpow_natCast B 2, ← Real.rpow_mul hB0]
        congr 2; push_cast; norm_num
      calc localPairDensity d (G * h) k *
              |volume.real (realConePos d ((G : ℝ) * B ^ 2)) -
                volume.real (realConeCutoff d ((G : ℝ) * B ^ 2))|
          ≤ (1 / ((k : ℝ) ^ 2)) * (C_cusp * ((G : ℝ) * B ^ 2) ^ ((5 : ℝ) / 8)) :=
            mul_le_mul (le_trans hlpd.2 hk3_le_k2) (hcusp _ hΛ1) (abs_nonneg _) (by positivity)
        _ = C_cusp * (G : ℝ) ^ ((5 : ℝ) / 8) * B ^ ((5 : ℝ) / 4) * (1 / ((k : ℝ) ^ 2)) := by
            rw [hΛ58]; ring
  have hk_sum := sum_Icc_inv_sq_le_two (cutoffTk B)
  have hTG_ub : (cutoffTG B : ℝ) ≤ B ^ ((1 : ℝ) / 32) := Nat.floor_le (by positivity)
  have hTh_ub : (cutoffTh B : ℝ) ≤ B ^ ((1 : ℝ) / 224) := Nat.floor_le (by positivity)
  have hsum_G1 : (∑ G ∈ Finset.Icc 1 (cutoffTG B), (G : ℝ) ^ ((5 : ℝ) / 3)) ≤
      B ^ ((1 : ℝ) / 12) := by
    have hpt : ∀ G ∈ Finset.Icc 1 (cutoffTG B),
        (G : ℝ) ^ ((5 : ℝ) / 3) ≤ (cutoffTG B : ℝ) ^ ((5 : ℝ) / 3) := fun G hG =>
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (Finset.mem_Icc.mp hG).2) (by norm_num)
    calc ∑ G ∈ Finset.Icc 1 (cutoffTG B), (G : ℝ) ^ ((5 : ℝ) / 3)
        ≤ ∑ _G ∈ Finset.Icc 1 (cutoffTG B), (cutoffTG B : ℝ) ^ ((5 : ℝ) / 3) :=
          Finset.sum_le_sum hpt
      _ = (cutoffTG B : ℝ) ^ (1 : ℝ) * (cutoffTG B : ℝ) ^ ((5 : ℝ) / 3) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Real.rpow_one]
      _ ≤ (B ^ ((1 : ℝ) / 32)) ^ (1 : ℝ) * (B ^ ((1 : ℝ) / 32)) ^ ((5 : ℝ) / 3) :=
          mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hTG_ub zero_le_one)
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hTG_ub (by norm_num))
            (by positivity) (by positivity)
      _ = B ^ ((1 : ℝ) / 12) := by
          rw [Real.rpow_one, ← Real.rpow_mul hB0, ← Real.rpow_add hB_pos]
          congr 1; norm_num
  have hsum_G2 : (∑ G ∈ Finset.Icc 1 (cutoffTG B), (G : ℝ) ^ ((5 : ℝ) / 8)) ≤
      B ^ ((13 : ℝ) / 256) := by
    have hpt : ∀ G ∈ Finset.Icc 1 (cutoffTG B),
        (G : ℝ) ^ ((5 : ℝ) / 8) ≤ (cutoffTG B : ℝ) ^ ((5 : ℝ) / 8) := fun G hG =>
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (Finset.mem_Icc.mp hG).2) (by norm_num)
    calc ∑ G ∈ Finset.Icc 1 (cutoffTG B), (G : ℝ) ^ ((5 : ℝ) / 8)
        ≤ ∑ _G ∈ Finset.Icc 1 (cutoffTG B), (cutoffTG B : ℝ) ^ ((5 : ℝ) / 8) :=
          Finset.sum_le_sum hpt
      _ = (cutoffTG B : ℝ) ^ (1 : ℝ) * (cutoffTG B : ℝ) ^ ((5 : ℝ) / 8) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Real.rpow_one]
      _ ≤ (B ^ ((1 : ℝ) / 32)) ^ (1 : ℝ) * (B ^ ((1 : ℝ) / 32)) ^ ((5 : ℝ) / 8) :=
          mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hTG_ub zero_le_one)
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hTG_ub (by norm_num))
            (by positivity) (by positivity)
      _ = B ^ ((13 : ℝ) / 256) := by
          rw [Real.rpow_one, ← Real.rpow_mul hB0, ← Real.rpow_add hB_pos]
          congr 1; norm_num
  have hsum_h1 : (∑ h ∈ Finset.Icc 1 (cutoffTh B), (h : ℝ)) ≤ B ^ ((1 : ℝ) / 112) := by
    have hpt : ∀ h ∈ Finset.Icc 1 (cutoffTh B), (h : ℝ) ≤ (cutoffTh B : ℝ) := fun h hh =>
      by exact_mod_cast (Finset.mem_Icc.mp hh).2
    calc ∑ h ∈ Finset.Icc 1 (cutoffTh B), (h : ℝ)
        ≤ ∑ _h ∈ Finset.Icc 1 (cutoffTh B), (cutoffTh B : ℝ) := Finset.sum_le_sum hpt
      _ = (cutoffTh B : ℝ) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, sq]
      _ ≤ (B ^ ((1 : ℝ) / 224)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hTh_ub 2
      _ = B ^ ((1 : ℝ) / 112) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hB0]
          congr 1; push_cast; norm_num
  have hsum_h2 : (∑ _h ∈ Finset.Icc 1 (cutoffTh B), (1 : ℝ)) ≤ B ^ ((1 : ℝ) / 224) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    exact hTh_ub
  calc |∑ G ∈ Finset.Icc 1 (cutoffTG B),
          (∑ h ∈ Finset.Icc 1 (cutoffTh B),
            ∑ k ∈ Finset.Icc 1 (cutoffTk B),
              (μ h : ℝ) * (μ k : ℝ) * (#(rawLatticeSet d B G (G * h) k) : ℝ) -
          ∑ h ∈ Finset.Icc 1 (cutoffTh B),
            ∑ k ∈ Finset.Icc 1 (cutoffTk B),
              (μ h : ℝ) * (μ k : ℝ) *
                (localPairDensity d (G * h) k *
                  volume.real (realConePos d ((G : ℝ) * B ^ 2))))|
      ≤ ∑ G ∈ Finset.Icc 1 (cutoffTG B),
          ∑ h ∈ Finset.Icc 1 (cutoffTh B),
            ∑ k ∈ Finset.Icc 1 (cutoffTk B),
              |(μ h : ℝ) * (μ k : ℝ) * (#(rawLatticeSet d B G (G * h) k) : ℝ) -
                (μ h : ℝ) * (μ k : ℝ) *
                  (localPairDensity d (G * h) k *
                    volume.real (realConePos d ((G : ℝ) * B ^ 2)))| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun G _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun h _ => ?_)
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ G ∈ Finset.Icc 1 (cutoffTG B),
          ∑ h ∈ Finset.Icc 1 (cutoffTh B),
            ∑ k ∈ Finset.Icc 1 (cutoffTk B),
              (120 * (G : ℝ) ^ ((5 : ℝ) / 3) * (h : ℝ) * B ^ ((4 : ℝ) / 3) * (1 / ((k : ℝ) ^ 2)) +
                C_cusp * (G : ℝ) ^ ((5 : ℝ) / 8) * B ^ ((5 : ℝ) / 4) * (1 / ((k : ℝ) ^ 2))) :=
        Finset.sum_le_sum fun G hG =>
          Finset.sum_le_sum fun h hh =>
            Finset.sum_le_sum fun k hk => hterm_bd G hG h hh k hk
    _ = 120 * B ^ ((4 : ℝ) / 3) *
          (∑ G ∈ Finset.Icc 1 (cutoffTG B), (G : ℝ) ^ ((5 : ℝ) / 3)) *
          (∑ h ∈ Finset.Icc 1 (cutoffTh B), (h : ℝ)) *
          (∑ k ∈ Finset.Icc 1 (cutoffTk B), 1 / ((k : ℝ) ^ 2)) +
        C_cusp * B ^ ((5 : ℝ) / 4) *
          (∑ G ∈ Finset.Icc 1 (cutoffTG B), (G : ℝ) ^ ((5 : ℝ) / 8)) *
          (∑ _h ∈ Finset.Icc 1 (cutoffTh B), (1 : ℝ)) *
          (∑ k ∈ Finset.Icc 1 (cutoffTk B), 1 / ((k : ℝ) ^ 2)) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · calc ∑ G ∈ Finset.Icc 1 (cutoffTG B),
                ∑ h ∈ Finset.Icc 1 (cutoffTh B),
                  ∑ k ∈ Finset.Icc 1 (cutoffTk B),
                    120 * (G : ℝ) ^ ((5 : ℝ) / 3) * (h : ℝ) * B ^ ((4 : ℝ) / 3) *
                      (1 / ((k : ℝ) ^ 2))
              = ∑ G ∈ Finset.Icc 1 (cutoffTG B),
                  ∑ h ∈ Finset.Icc 1 (cutoffTh B),
                    ∑ k ∈ Finset.Icc 1 (cutoffTk B),
                      ((120 * B ^ ((4 : ℝ) / 3)) * (G : ℝ) ^ ((5 : ℝ) / 3) * (h : ℝ)) *
                        (1 / ((k : ℝ) ^ 2)) :=
                Finset.sum_congr rfl fun G _ =>
                  Finset.sum_congr rfl fun h _ =>
                    Finset.sum_congr rfl fun k _ => by ring
            _ = (120 * B ^ ((4 : ℝ) / 3)) *
                  (∑ G ∈ Finset.Icc 1 (cutoffTG B), (G : ℝ) ^ ((5 : ℝ) / 3)) *
                  (∑ h ∈ Finset.Icc 1 (cutoffTh B), (h : ℝ)) *
                  (∑ k ∈ Finset.Icc 1 (cutoffTk B), 1 / ((k : ℝ) ^ 2)) :=
                sum3_prod_eq (120 * B ^ ((4 : ℝ) / 3)) _ _ _
                  (fun G => (G : ℝ) ^ ((5 : ℝ) / 3)) (fun h => (h : ℝ))
                  (fun k => 1 / ((k : ℝ) ^ 2))
        · calc ∑ G ∈ Finset.Icc 1 (cutoffTG B),
                ∑ h ∈ Finset.Icc 1 (cutoffTh B),
                  ∑ k ∈ Finset.Icc 1 (cutoffTk B),
                    C_cusp * (G : ℝ) ^ ((5 : ℝ) / 8) * B ^ ((5 : ℝ) / 4) *
                      (1 / ((k : ℝ) ^ 2))
              = ∑ G ∈ Finset.Icc 1 (cutoffTG B),
                  ∑ h ∈ Finset.Icc 1 (cutoffTh B),
                    ∑ k ∈ Finset.Icc 1 (cutoffTk B),
                      ((C_cusp * B ^ ((5 : ℝ) / 4)) * (G : ℝ) ^ ((5 : ℝ) / 8) * (1 : ℝ)) *
                        (1 / ((k : ℝ) ^ 2)) :=
                Finset.sum_congr rfl fun G _ =>
                  Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun k _ => by ring
            _ = (C_cusp * B ^ ((5 : ℝ) / 4)) *
                  (∑ G ∈ Finset.Icc 1 (cutoffTG B), (G : ℝ) ^ ((5 : ℝ) / 8)) *
                  (∑ _h ∈ Finset.Icc 1 (cutoffTh B), (1 : ℝ)) *
                  (∑ k ∈ Finset.Icc 1 (cutoffTk B), 1 / ((k : ℝ) ^ 2)) :=
                sum3_prod_eq (C_cusp * B ^ ((5 : ℝ) / 4)) _ _ _
                  (fun G => (G : ℝ) ^ ((5 : ℝ) / 8)) (fun _ => (1 : ℝ))
                  (fun k => 1 / ((k : ℝ) ^ 2))
    _ ≤ 120 * B ^ ((4 : ℝ) / 3) * B ^ ((1 : ℝ) / 12) * B ^ ((1 : ℝ) / 112) * 2 +
        C_cusp * B ^ ((5 : ℝ) / 4) * B ^ ((13 : ℝ) / 256) * B ^ ((1 : ℝ) / 224) * 2 := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul
            (mul_le_mul
              (mul_le_mul_of_nonneg_left hsum_G1 (by positivity))
              hsum_h1 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
            hk_sum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        · exact mul_le_mul
            (mul_le_mul
              (mul_le_mul_of_nonneg_left hsum_G2 (by positivity))
              hsum_h2 (Finset.sum_nonneg fun _ _ => zero_le_one) (by positivity))
            hk_sum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 240 * (B ^ ((4 : ℝ) / 3) * B ^ ((1 : ℝ) / 12) * B ^ ((1 : ℝ) / 112)) +
        (2 * C_cusp) * (B ^ ((5 : ℝ) / 4) * B ^ ((13 : ℝ) / 256) * B ^ ((1 : ℝ) / 224)) := by
        ring
    _ = 240 * B ^ ((4 : ℝ) / 3 + (1 : ℝ) / 12 + (1 : ℝ) / 112) +
        (2 * C_cusp) * B ^ ((5 : ℝ) / 4 + (13 : ℝ) / 256 + (1 : ℝ) / 224) := by
        rw [← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos,
          ← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]
    _ ≤ 240 * B ^ ((3 : ℝ) / 2 - 1 / 800) +
        (2 * C_cusp) * B ^ ((3 : ℝ) / 2 - 1 / 800) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)) (by norm_num))
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)) (by positivity))
    _ = (240 + 2 * C_cusp) * B ^ ((3 : ℝ) / 2 - 1 / 800) := by ring



/-! ### Section 4: CRT Multiplicativity, `k`-Series Completion, and Prime-Product Formula -/

/-- Completed `k`-Möbius local density `∑_{k ≥ 1} μ(k) · localPairDensity d M k`. -/
def completedKDensity (d : ℤ) (M : ℕ) : ℝ :=
  ∑' k : ℕ, (μ k : ℝ) * localPairDensity d M k

private lemma localPairDensity_zero_left (d : ℤ) (k : ℕ) :
    localPairDensity d 0 k = 0 := by
  unfold localPairDensity
  have hnot : ¬ (1 ≤ 0 ∧ 1 ≤ k) := by omega
  exact dite_eq_right_iff.mpr fun h => (hnot h).elim

private lemma summable_one_div_cube :
    Summable fun k : ℕ => 1 / ((k : ℝ) ^ 3) :=
  (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)).congr fun _ => (one_div _).symm

lemma summable_abs_moebius_localPairDensity (d : ℤ) (M : ℕ) :
    Summable fun k : ℕ => |(μ k : ℝ) * localPairDensity d M k| := by
  refine summable_one_div_cube.of_nonneg_of_le (fun _ => abs_nonneg _) fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · rw [localPairDensity_zero_left, mul_zero, abs_zero]
      positivity
    · have hmu : |(μ k : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := k)
      have hlpd := localPairDensity_bounds d hM hk
      rw [abs_mul, abs_of_nonneg hlpd.1]
      calc |(μ k : ℝ)| * localPairDensity d M k
          ≤ 1 * (1 / ((k : ℝ) ^ 3)) := mul_le_mul hmu hlpd.2 hlpd.1 zero_le_one
        _ = 1 / ((k : ℝ) ^ 3) := one_mul _

private lemma tsum_inv_cube_tail_le {N : ℕ} (hN : 1 ≤ N) :
    (∑' j : ℕ, 1 / (((j + (N + 1) : ℕ) : ℝ) ^ 3)) ≤ 1 / ((N : ℝ) ^ 2) := by
  have hsum : Summable fun j : ℕ => 1 / (((j + (N + 1) : ℕ) : ℝ) ^ 3) :=
    summable_one_div_cube.comp_injective (add_left_injective (N + 1))
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall fun m => ?_)
  have hterm : ∀ j ∈ Finset.range m,
      1 / (((j + (N + 1) : ℕ) : ℝ) ^ 3) ≤
        1 / (((j + N : ℕ) : ℝ) ^ 2) - 1 / (((j + 1 + N : ℕ) : ℝ) ^ 2) := by
    intro j _
    set x : ℝ := ((j + N : ℕ) : ℝ)
    have hx1 : (1 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ j + N by omega)
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hx1_pos : 0 < x + 1 := by linarith
    have hc1 : (((j + (N + 1) : ℕ) : ℝ)) = x + 1 := by dsimp [x]; push_cast; ring
    have hc2 : (((j + 1 + N : ℕ) : ℝ)) = x + 1 := by dsimp [x]; push_cast; ring
    rw [hc1, hc2]
    have hdiff : 1 / (x ^ 2) - 1 / ((x + 1) ^ 2) = (2 * x + 1) / (x ^ 2 * (x + 1) ^ 2) := by
      field_simp [hx_pos.ne', hx1_pos.ne']
      ring
    rw [hdiff, div_le_div_iff₀ (pow_pos hx1_pos 3) (mul_pos (pow_pos hx_pos 2) (pow_pos hx1_pos 2))]
    nlinarith
  calc ∑ j ∈ Finset.range m, 1 / (((j + (N + 1) : ℕ) : ℝ) ^ 3)
      ≤ ∑ j ∈ Finset.range m,
          (1 / (((j + N : ℕ) : ℝ) ^ 2) - 1 / (((j + 1 + N : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = 1 / (((0 + N : ℕ) : ℝ) ^ 2) - 1 / (((m + N : ℕ) : ℝ) ^ 2) :=
        Finset.sum_range_sub' (fun j => 1 / (((j + N : ℕ) : ℝ) ^ 2)) m
    _ ≤ 1 / ((N : ℝ) ^ 2) := by
        rw [Nat.zero_add]
        exact sub_le_self _ (by positivity)

private lemma abs_sum_moebius_localPairDensity_sub_completed_le (d : ℤ) (M : ℕ)
    {N : ℕ} (hN : 1 ≤ N) {S : Finset ℕ}
    (hsub : ∀ k : ℕ, 1 ≤ k → k ≤ N → Squarefree k → k ∈ S) :
    |(∑ k ∈ S, (μ k : ℝ) * localPairDensity d M k) - completedKDensity d M| ≤
      1 / ((N : ℝ) ^ 2) := by
  let a : ℕ → ℝ := fun k => (μ k : ℝ) * localPairDensity d M k
  let aOut : ℕ → ℝ := fun k => if k ∈ S then 0 else a k
  have ha_abs : Summable fun k : ℕ => |a k| := summable_abs_moebius_localPairDensity d M
  have ha_sum : Summable a := ha_abs.of_abs
  have haIn_sum : Summable fun k : ℕ => if k ∈ S then a k else 0 :=
    summable_of_ne_finset_zero (s := S)
      (fun k hk => ite_eq_right_iff.mpr fun h => (hk h).elim)
  have haOut_abs : Summable fun k : ℕ => |aOut k| :=
    ha_abs.of_nonneg_of_le (fun _ => abs_nonneg _) fun k => by
      dsimp [aOut]; by_cases hk : k ∈ S <;> simp [hk]
  have haOut_sum : Summable aOut := haOut_abs.of_abs
  have hsplit : ∀ k : ℕ, a k = (if k ∈ S then a k else 0) + aOut k := fun k => by
    dsimp [aOut]; by_cases hk : k ∈ S <;> simp [hk]
  have htsum_in : (∑' k : ℕ, if k ∈ S then a k else 0) = ∑ k ∈ S, a k := by
    rw [tsum_eq_sum (s := S) (fun k hk => ite_eq_right_iff.mpr fun h => (hk h).elim)]
    exact Finset.sum_congr rfl fun k hk => ite_eq_left_iff.mpr fun h => (h hk).elim
  have hcomp_eq : completedKDensity d M = (∑ k ∈ S, a k) + ∑' k : ℕ, aOut k := by
    unfold completedKDensity
    change (∑' k : ℕ, a k) = _
    rw [tsum_congr hsplit, Summable.tsum_add haIn_sum haOut_sum, htsum_in]
  have hdiff_eq : (∑ k ∈ S, a k) - completedKDensity d M = -(∑' k : ℕ, aOut k) := by
    linarith [hcomp_eq]
  rw [hdiff_eq, abs_neg]
  have hnorm_le : |∑' k : ℕ, aOut k| ≤ ∑' k : ℕ, |aOut k| := by
    have := norm_tsum_le_tsum_norm (f := aOut) (by simpa only [Real.norm_eq_abs] using haOut_abs)
    simpa only [Real.norm_eq_abs] using this
  have hzero_prefix : ∑ k ∈ Finset.range (N + 1), |aOut k| = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp [aOut, a]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp
    · by_cases hsf : Squarefree k
      · have hm : k ∈ S := hsub k hk1 hk_le hsf
        simp [hm]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
        simp
  have htail_eq : (∑' k : ℕ, |aOut k|) = ∑' j : ℕ, |aOut (j + (N + 1))| := by
    have h1 := haOut_abs.sum_add_tsum_nat_add (N + 1)
    rw [hzero_prefix, zero_add] at h1
    exact h1.symm
  have hterm_le : ∀ j : ℕ, |aOut (j + (N + 1))| ≤ 1 / (((j + (N + 1) : ℕ) : ℝ) ^ 3) := by
    intro j
    have hk1 : 1 ≤ j + (N + 1) := by omega
    have ha_le : |a (j + (N + 1))| ≤ 1 / (((j + (N + 1) : ℕ) : ℝ) ^ 3) := by
      dsimp [a]
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · rw [localPairDensity_zero_left, mul_zero, abs_zero]; positivity
      · have hmu : |(μ (j + (N + 1)) : ℝ)| ≤ 1 :=
          by exact_mod_cast abs_moebius_le_one (n := j + (N + 1))
        have hlpd := localPairDensity_bounds d hM hk1
        rw [abs_mul, abs_of_nonneg hlpd.1]
        calc |(μ (j + (N + 1)) : ℝ)| * localPairDensity d M (j + (N + 1))
            ≤ 1 * (1 / (((j + (N + 1) : ℕ) : ℝ) ^ 3)) :=
              mul_le_mul hmu hlpd.2 hlpd.1 zero_le_one
          _ = 1 / (((j + (N + 1) : ℕ) : ℝ) ^ 3) := one_mul _
    dsimp [aOut]
    by_cases hm : j + (N + 1) ∈ S
    · simp only [hm, ↓reduceIte, abs_zero]; positivity
    · simp only [hm, ↓reduceIte]; exact ha_le
  have hdom_shift : Summable fun j : ℕ => 1 / (((j + (N + 1) : ℕ) : ℝ) ^ 3) :=
    summable_one_div_cube.comp_injective (add_left_injective (N + 1))
  have haOut_shift : Summable fun j : ℕ => |aOut (j + (N + 1))| :=
    haOut_abs.comp_injective (add_left_injective (N + 1))
  calc |∑' k : ℕ, aOut k|
      ≤ ∑' k : ℕ, |aOut k| := hnorm_le
    _ = ∑' j : ℕ, |aOut (j + (N + 1))| := htail_eq
    _ ≤ ∑' j : ℕ, 1 / (((j + (N + 1) : ℕ) : ℝ) ^ 3) :=
        Summable.tsum_le_tsum hterm_le haOut_shift hdom_shift
    _ ≤ 1 / ((N : ℝ) ^ 2) := tsum_inv_cube_tail_le hN

private lemma ringHom_zmod_apply_eq {q m : ℕ} [NeZero q] (f g : ZMod q →+* ZMod m)
    (x : ZMod q) : f x = g x := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast, map_natCast]

private lemma lcm_mul_of_coprime {k₁ M₁ k₂ M₂ : ℕ}
    (hcop : Nat.Coprime (k₁ * M₁) (k₂ * M₂)) :
    Nat.lcm (k₁ * k₂) (M₁ * M₂) = Nat.lcm k₁ M₁ * Nat.lcm k₂ M₂ ∧
      Nat.Coprime (Nat.lcm k₁ M₁) (Nat.lcm k₂ M₂) := by
  set q₁ := Nat.lcm k₁ M₁
  set q₂ := Nat.lcm k₂ M₂
  have hq₁_dvd : q₁ ∣ k₁ * M₁ := Nat.lcm_dvd_mul k₁ M₁
  have hq₂_dvd : q₂ ∣ k₂ * M₂ := Nat.lcm_dvd_mul k₂ M₂
  have hcop_q : Nat.Coprime q₁ q₂ :=
    (hcop.coprime_dvd_left hq₁_dvd).coprime_dvd_right hq₂_dvd
  refine ⟨Nat.dvd_antisymm ?_ ?_, hcop_q⟩
  · exact Nat.lcm_dvd
      (Nat.mul_dvd_mul (Nat.dvd_lcm_left k₁ M₁) (Nat.dvd_lcm_left k₂ M₂))
      (Nat.mul_dvd_mul (Nat.dvd_lcm_right k₁ M₁) (Nat.dvd_lcm_right k₂ M₂))
  · refine hcop_q.mul_dvd_of_dvd_of_dvd ?_ ?_
    · exact Nat.lcm_dvd
        ((dvd_mul_right k₁ k₂).trans (Nat.dvd_lcm_left _ _))
        ((dvd_mul_right M₁ M₂).trans (Nat.dvd_lcm_right _ _))
    · exact Nat.lcm_dvd
        ((dvd_mul_left k₂ k₁).trans (Nat.dvd_lcm_left _ _))
        ((dvd_mul_left M₂ M₁).trans (Nat.dvd_lcm_right _ _))

/-- Joint Chinese Remainder multiplicativity of `localPairDensity d M k` across coprime factors
`Nat.Coprime (k₁ * M₁) (k₂ * M₂)`. -/
lemma localPairDensity_mul_of_coprime (d : ℤ) {M₁ M₂ k₁ k₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hcop : Nat.Coprime (k₁ * M₁) (k₂ * M₂)) :
    localPairDensity d (M₁ * M₂) (k₁ * k₂) =
      localPairDensity d M₁ k₁ * localPairDensity d M₂ k₂ := by
  have hM12 : 1 ≤ M₁ * M₂ := Nat.mul_pos hM₁ hM₂
  have hk12 : 1 ≤ k₁ * k₂ := Nat.mul_pos hk₁ hk₂
  obtain ⟨hlcm_eq, hcop_q⟩ := lcm_mul_of_coprime hcop
  set q₁ := Nat.lcm k₁ M₁
  set q₂ := Nat.lcm k₂ M₂
  set q := Nat.lcm (k₁ * k₂) (M₁ * M₂)
  have hq₁_pos : 0 < q₁ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hq₂_pos : 0 < q₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have : NeZero q₁ := ⟨hq₁_pos.ne'⟩
  have : NeZero q₂ := ⟨hq₂_pos.ne'⟩
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hcop_M : Nat.Coprime M₁ M₂ :=
    (hcop.coprime_dvd_left (dvd_mul_left M₁ k₁)).coprime_dvd_right (dvd_mul_left M₂ k₂)
  have hcop_k : Nat.Coprime k₁ k₂ :=
    (hcop.coprime_dvd_left (dvd_mul_right k₁ M₁)).coprime_dvd_right (dvd_mul_right k₂ M₂)
  have hq₁_dvd_q : q₁ ∣ q := hlcm_eq ▸ dvd_mul_right q₁ q₂
  have hq₂_dvd_q : q₂ ∣ q := hlcm_eq ▸ dvd_mul_left q₂ q₁
  let eQ0 : ZMod (q₁ * q₂) ≃+* ZMod q₁ × ZMod q₂ := ZMod.chineseRemainder hcop_q
  let eQ : ZMod q ≃+* ZMod q₁ × ZMod q₂ := (ZMod.ringEquivCongr hlcm_eq).trans eQ0
  let eM : ZMod (M₁ * M₂) ≃+* ZMod M₁ × ZMod M₂ := ZMod.chineseRemainder hcop_M
  let eK : ZMod (k₁ * k₂) ≃+* ZMod k₁ × ZMod k₂ := ZMod.chineseRemainder hcop_k
  have heQ_fst : ∀ x : ZMod q, (eQ x).1 = ZMod.castHom hq₁_dvd_q (ZMod q₁) x := fun x =>
    ringHom_zmod_apply_eq ((RingHom.fst (ZMod q₁) (ZMod q₂)).comp eQ.toRingHom)
      (ZMod.castHom hq₁_dvd_q (ZMod q₁)) x
  have heQ_snd : ∀ x : ZMod q, (eQ x).2 = ZMod.castHom hq₂_dvd_q (ZMod q₂) x := fun x =>
    ringHom_zmod_apply_eq ((RingHom.snd (ZMod q₁) (ZMod q₂)).comp eQ.toRingHom)
      (ZMod.castHom hq₂_dvd_q (ZMod q₂)) x
  have hM_zero_iff : ∀ y : ZMod (M₁ * M₂),
      y = 0 ↔ ZMod.castHom (dvd_mul_right M₁ M₂) (ZMod M₁) y = 0 ∧
        ZMod.castHom (dvd_mul_left M₂ M₁) (ZMod M₂) y = 0 := by
    intro y
    have h1 : (eM y).1 = ZMod.castHom (dvd_mul_right M₁ M₂) (ZMod M₁) y := by
      have : NeZero (M₁ * M₂) := ⟨(Nat.mul_pos hM₁ hM₂).ne'⟩
      exact ringHom_zmod_apply_eq ((RingHom.fst _ _).comp eM.toRingHom) _ y
    have h2 : (eM y).2 = ZMod.castHom (dvd_mul_left M₂ M₁) (ZMod M₂) y := by
      have : NeZero (M₁ * M₂) := ⟨(Nat.mul_pos hM₁ hM₂).ne'⟩
      exact ringHom_zmod_apply_eq ((RingHom.snd _ _).comp eM.toRingHom) _ y
    rw [← h1, ← h2]
    constructor
    · intro hy; rw [hy, _root_.map_zero]; exact ⟨rfl, rfl⟩
    · intro hpair; apply eM.injective; rw [_root_.map_zero]; exact Prod.ext hpair.1 hpair.2
  have hk_zero_iff : ∀ y : ZMod (k₁ * k₂),
      y = 0 ↔ ZMod.castHom (dvd_mul_right k₁ k₂) (ZMod k₁) y = 0 ∧
        ZMod.castHom (dvd_mul_left k₂ k₁) (ZMod k₂) y = 0 := by
    intro y
    have h1 : (eK y).1 = ZMod.castHom (dvd_mul_right k₁ k₂) (ZMod k₁) y := by
      have : NeZero (k₁ * k₂) := ⟨(Nat.mul_pos hk₁ hk₂).ne'⟩
      exact ringHom_zmod_apply_eq ((RingHom.fst _ _).comp eK.toRingHom) _ y
    have h2 : (eK y).2 = ZMod.castHom (dvd_mul_left k₂ k₁) (ZMod k₂) y := by
      have : NeZero (k₁ * k₂) := ⟨(Nat.mul_pos hk₁ hk₂).ne'⟩
      exact ringHom_zmod_apply_eq ((RingHom.snd _ _).comp eK.toRingHom) _ y
    rw [← h1, ← h2]
    constructor
    · intro hy; rw [hy, _root_.map_zero]; exact ⟨rfl, rfl⟩
    · intro hpair; apply eK.injective; rw [_root_.map_zero]; exact Prod.ext hpair.1 hpair.2
  let φ : ZMod q × ZMod q × ZMod q →
      (ZMod q₁ × ZMod q₁ × ZMod q₁) × (ZMod q₂ × ZMod q₂ × ZMod q₂) :=
    fun r => (((eQ r.1).1, (eQ r.2.1).1, (eQ r.2.2).1),
      ((eQ r.1).2, (eQ r.2.1).2, (eQ r.2.2).2))
  let ψ : (ZMod q₁ × ZMod q₁ × ZMod q₁) × (ZMod q₂ × ZMod q₂ × ZMod q₂) →
      ZMod q × ZMod q × ZMod q :=
    fun p => (eQ.symm (p.1.1, p.2.1), eQ.symm (p.1.2.1, p.2.2.1), eQ.symm (p.1.2.2, p.2.2.2))
  have hψφ : ∀ r, ψ (φ r) = r := by
    rintro ⟨r0, r1, r2⟩
    dsimp [φ, ψ]
    simp only [Prod.mk.eta, RingEquiv.symm_apply_apply]
  have hφψ : ∀ p, φ (ψ p) = p := by
    rintro ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩
    dsimp [φ, ψ]
    simp only [RingEquiv.apply_symm_apply]
  have hadm_iff : ∀ r : ZMod q × ZMod q × ZMod q,
      r ∈ admissibleResFinset d (M₁ * M₂) (k₁ * k₂) ↔
        φ r ∈ admissibleResFinset d M₁ k₁ ×ˢ admissibleResFinset d M₂ k₂ := by
    intro r
    simp only [admissibleResFinset, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, isAdmissibleMod]
    set πM := ZMod.castHom (Nat.dvd_lcm_right (k₁ * k₂) (M₁ * M₂)) (ZMod (M₁ * M₂))
    set πk := ZMod.castHom (Nat.dvd_lcm_left (k₁ * k₂) (M₁ * M₂)) (ZMod (k₁ * k₂))
    set πM1 := ZMod.castHom (Nat.dvd_lcm_right k₁ M₁) (ZMod M₁)
    set πk1 := ZMod.castHom (Nat.dvd_lcm_left k₁ M₁) (ZMod k₁)
    set πM2 := ZMod.castHom (Nat.dvd_lcm_right k₂ M₂) (ZMod M₂)
    set πk2 := ZMod.castHom (Nat.dvd_lcm_left k₂ M₂) (ZMod k₂)
    have hM1_eq : ∀ x : ZMod q,
        ZMod.castHom (dvd_mul_right M₁ M₂) (ZMod M₁) (πM x) = πM1 ((eQ x).1) := fun x => by
      rw [heQ_fst x]
      exact ringHom_zmod_apply_eq
        ((ZMod.castHom (dvd_mul_right M₁ M₂) (ZMod M₁)).comp πM)
        (πM1.comp (ZMod.castHom hq₁_dvd_q (ZMod q₁))) x
    have hM2_eq : ∀ x : ZMod q,
        ZMod.castHom (dvd_mul_left M₂ M₁) (ZMod M₂) (πM x) = πM2 ((eQ x).2) := fun x => by
      rw [heQ_snd x]
      exact ringHom_zmod_apply_eq
        ((ZMod.castHom (dvd_mul_left M₂ M₁) (ZMod M₂)).comp πM)
        (πM2.comp (ZMod.castHom hq₂_dvd_q (ZMod q₂))) x
    have hk1_eq : ∀ x : ZMod q,
        ZMod.castHom (dvd_mul_right k₁ k₂) (ZMod k₁) (πk x) = πk1 ((eQ x).1) := fun x => by
      rw [heQ_fst x]
      exact ringHom_zmod_apply_eq
        ((ZMod.castHom (dvd_mul_right k₁ k₂) (ZMod k₁)).comp πk)
        (πk1.comp (ZMod.castHom hq₁_dvd_q (ZMod q₁))) x
    have hk2_eq : ∀ x : ZMod q,
        ZMod.castHom (dvd_mul_left k₂ k₁) (ZMod k₂) (πk x) = πk2 ((eQ x).2) := fun x => by
      rw [heQ_snd x]
      exact ringHom_zmod_apply_eq
        ((ZMod.castHom (dvd_mul_left k₂ k₁) (ZMod k₂)).comp πk)
        (πk2.comp (ZMod.castHom hq₂_dvd_q (ZMod q₂))) x
    have hc1 : πM r.1 * πM r.2.1 = 0 ↔
        πM1 (φ r).1.1 * πM1 (φ r).1.2.1 = 0 ∧ πM2 (φ r).2.1 * πM2 (φ r).2.2.1 = 0 := by
      rw [hM_zero_iff]
      simp only [map_mul, hM1_eq, hM2_eq, φ]
    have hc2 : (πM r.1 ^ 2 - (d : ZMod (M₁ * M₂)) * πM r.2.2 ^ 2) ^ 2 = 0 ↔
        (πM1 (φ r).1.1 ^ 2 - (d : ZMod M₁) * πM1 (φ r).1.2.2 ^ 2) ^ 2 = 0 ∧
          (πM2 (φ r).2.1 ^ 2 - (d : ZMod M₂) * πM2 (φ r).2.2.2 ^ 2) ^ 2 = 0 := by
      rw [hM_zero_iff]
      simp only [map_pow, map_sub, map_mul, map_intCast, hM1_eq, hM2_eq, φ]
    have hc3 : πk r.1 = 0 ↔ πk1 (φ r).1.1 = 0 ∧ πk2 (φ r).2.1 = 0 := by
      rw [hk_zero_iff]; simp only [hk1_eq, hk2_eq, φ]
    have hc4 : πk r.2.1 = 0 ↔ πk1 (φ r).1.2.1 = 0 ∧ πk2 (φ r).2.2.1 = 0 := by
      rw [hk_zero_iff]; simp only [hk1_eq, hk2_eq, φ]
    have hc5 : πk r.2.2 = 0 ↔ πk1 (φ r).1.2.2 = 0 ∧ πk2 (φ r).2.2.2 = 0 := by
      rw [hk_zero_iff]; simp only [hk1_eq, hk2_eq, φ]
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨⟨(hc1.mp h1).1, (hc2.mp h2).1, (hc3.mp h3).1, (hc4.mp h4).1, (hc5.mp h5).1⟩,
       ⟨(hc1.mp h1).2, (hc2.mp h2).2, (hc3.mp h3).2, (hc4.mp h4).2, (hc5.mp h5).2⟩⟩,
      fun ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5⟩⟩ =>
        ⟨hc1.mpr ⟨a1, b1⟩, hc2.mpr ⟨a2, b2⟩, hc3.mpr ⟨a3, b3⟩, hc4.mpr ⟨a4, b4⟩, hc5.mpr ⟨a5, b5⟩⟩⟩
  have hcard_eq : #(admissibleResFinset d (M₁ * M₂) (k₁ * k₂)) =
      #(admissibleResFinset d M₁ k₁) * #(admissibleResFinset d M₂ k₂) := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun r _ => φ r)
      (fun r hr => (hadm_iff r).mp hr)
      (fun r₁ _ r₂ _ heq => by rw [← hψφ r₁, ← hψφ r₂, heq])
      (fun p hp => ⟨ψ p, (hadm_iff (ψ p)).mpr (by rwa [hφψ]), hφψ p⟩)
  unfold localPairDensity
  rw [dite_eq_left_of_eq_true (eq_true ⟨hM12, hk12⟩),
    dite_eq_left_of_eq_true (eq_true ⟨hM₁, hk₁⟩),
    dite_eq_left_of_eq_true (eq_true ⟨hM₂, hk₂⟩)]
  change (#(admissibleResFinset d (M₁ * M₂) (k₁ * k₂)) : ℝ) / ((q : ℝ) ^ 3) =
    ((#(admissibleResFinset d M₁ k₁) : ℝ) / ((q₁ : ℝ) ^ 3)) *
      ((#(admissibleResFinset d M₂ k₂) : ℝ) / ((q₂ : ℝ) ^ 3))
  have hq_cast : (q : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) := by exact_mod_cast hlcm_eq
  rw [hcard_eq, Nat.cast_mul, hq_cast, mul_pow]
  have hq₁_ne : (q₁ : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr hq₁_pos.ne')
  have hq₂_ne : (q₂ : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr hq₂_pos.ne')
  field_simp [hq₁_ne, hq₂_ne]

/-- Residual `p`-adic tail density `σ̃_p(e; d) = (1 - p⁻³) - ∑_{j < e} padicShellDensity d p j`. -/
def sigmaTilde (d : ℤ) (p e : ℕ) : ℝ :=
  (1 - 1 / ((p : ℝ) ^ 3)) - ∑ j ∈ Finset.range e, padicShellDensity d p j

lemma sigmaTilde_zero (d : ℤ) (p : ℕ) :
    sigmaTilde d p 0 = 1 - 1 / ((p : ℝ) ^ 3) := by
  simp [sigmaTilde]

lemma sigmaTilde_sub_succ (d : ℤ) (p e : ℕ) :
    sigmaTilde d p e - sigmaTilde d p (e + 1) = padicShellDensity d p e := by
  unfold sigmaTilde
  rw [Finset.sum_range_succ]
  ring

lemma sigmaTilde_eq_card_top_div (d : ℤ) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    sigmaTilde d p e =
      (((unimodularTriples (p ^ e)).filter
          fun x => localAnticanonicalGcd d (p ^ e) x = p ^ e).card : ℝ) /
        (((p ^ e : ℕ) : ℝ) ^ 3) := by
  let slice : ℕ → Finset (ZMod (p ^ e) × ZMod (p ^ e) × ZMod (p ^ e)) := fun j =>
    (unimodularTriples (p ^ e)).filter fun x => localAnticanonicalGcd d (p ^ e) x = p ^ j
  have hpart : unimodularTriples (p ^ e) = (Finset.range (e + 1)).biUnion slice := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · intro hx
      have hdvd : localAnticanonicalGcd d (p ^ e) x ∣ p ^ e := Nat.gcd_dvd_left _ _
      obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le),
        Finset.mem_filter.mpr ⟨hx, hj_eq⟩⟩
    · rintro ⟨j, _, hx⟩
      exact (Finset.mem_filter.mp hx).1
  have hdisj : (Finset.range (e + 1) : Set ℕ).PairwiseDisjoint slice := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    rw [Finset.mem_filter] at hx₁ hx₂
    exact hne (Nat.pow_right_injective hp.two_le (hx₁.2.symm.trans hx₂.2))
  have hcard_uni : ((unimodularTriples (p ^ e)).card : ℝ) =
      (∑ j ∈ Finset.range e, ((slice j).card : ℝ)) + ((slice e).card : ℝ) := by
    have hc : (unimodularTriples (p ^ e)).card =
        ∑ j ∈ Finset.range (e + 1), (slice j).card := by
      rw [hpart, Finset.card_biUnion hdisj]
    rw [hc, Finset.sum_range_succ]
    push_cast; rfl
  have huni_div := card_unimodularTriples_prime_pow hp he
  rw [hcard_uni, add_div, Finset.sum_div] at huni_div
  have hsum_shells :
      (∑ j ∈ Finset.range e, ((slice j).card : ℝ) / (((p ^ e : ℕ) : ℝ) ^ 3)) =
        ∑ j ∈ Finset.range e, padicShellDensity d p j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    exact card_levelSlice_div_eq_padicShellDensity d hp (Finset.mem_range.mp hj)
  rw [hsum_shells] at huni_div
  unfold sigmaTilde
  dsimp [slice] at huni_div
  linarith

private lemma localPairDensity_one_one (d : ℤ) : localPairDensity d 1 1 = 1 := by
  unfold localPairDensity
  rw [dite_eq_left_of_eq_true (eq_true ⟨le_rfl, le_rfl⟩)]
  have hl1 : Nat.lcm 1 1 = 1 := rfl
  have : NeZero (Nat.lcm 1 1) := ⟨by decide⟩
  change (#(admissibleResFinset d 1 1) : ℝ) / (((Nat.lcm 1 1 : ℕ) : ℝ) ^ 3) = 1
  have heq : admissibleResFinset d 1 1 = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro r
    simp only [admissibleResFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      isAdmissibleMod]
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [heq]; simp

/-- Prime-power evaluation of `localPairDensity d (p^e) 1 - localPairDensity d (p^e) p`. -/
lemma localPairDensity_prime_pow_sub (d : ℤ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    localPairDensity d (p ^ e) 1 - localPairDensity d (p ^ e) p = sigmaTilde d p e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [pow_zero, sigmaTilde_zero, localPairDensity_one_one]
    have hp1 : localPairDensity d 1 p = 1 / ((p : ℝ) ^ 3) := by
      unfold localPairDensity
      rw [dite_eq_left_of_eq_true (eq_true ⟨le_rfl, hp.pos⟩)]
      have hlp : Nat.lcm p 1 = p := Nat.lcm_one_right p
      have : NeZero (Nat.lcm p 1) := ⟨by rw [hlp]; exact hp.ne_zero⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      change (#(admissibleResFinset d 1 p) : ℝ) / (((Nat.lcm p 1 : ℕ) : ℝ) ^ 3) =
        1 / ((p : ℝ) ^ 3)
      have hcardp : #(admissibleResFinset d 1 p) = 1 := by
        have heq : admissibleResFinset d 1 p = {(0, 0, 0)} := by
          ext ⟨r0, r1, r2⟩
          simp only [admissibleResFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, isAdmissibleMod, Prod.mk.injEq]
          have hid : ∀ x : ZMod (Nat.lcm p 1),
              ZMod.castHom (Nat.dvd_lcm_left p 1) (ZMod p) x = 0 ↔ x = 0 := by
            intro x
            let eCongr : ZMod (Nat.lcm p 1) ≃+* ZMod p := ZMod.ringEquivCongr hlp
            have hx : ZMod.castHom (Nat.dvd_lcm_left p 1) (ZMod p) x = eCongr x :=
              ringHom_zmod_apply_eq _ eCongr.toRingHom x
            rw [hx]
            exact ⟨fun h0 => eCongr.injective (by rwa [_root_.map_zero]),
              fun h0 => by rw [h0, _root_.map_zero]⟩
          rw [hid r0, hid r1, hid r2]
          exact ⟨fun h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
            fun ⟨h0, h1, h2⟩ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, h0, h1, h2⟩⟩
        rw [heq, Finset.card_singleton]
      rw [hcardp, hlp]; push_cast; rfl
    rw [hp1]
  · have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
    have hl1 : Nat.lcm 1 (p ^ e) = p ^ e := Nat.lcm_one_left _
    have hlp : Nat.lcm p (p ^ e) = p ^ e :=
      Nat.lcm_eq_right (dvd_pow_self p (by omega : e ≠ 0))
    have : NeZero (p ^ e) := ⟨(Nat.pos_of_ne_zero (by omega)).ne'⟩
    have : NeZero (Nat.lcm 1 (p ^ e)) := ⟨by rw [hl1]; exact NeZero.ne (p ^ e)⟩
    have : NeZero (Nat.lcm p (p ^ e)) := ⟨by rw [hlp]; exact NeZero.ne (p ^ e)⟩
    let c1 : ZMod (Nat.lcm 1 (p ^ e)) ≃+* ZMod (p ^ e) := ZMod.ringEquivCongr hl1
    let cp : ZMod (Nat.lcm p (p ^ e)) ≃+* ZMod (p ^ e) := ZMod.ringEquivCongr hlp
    let Top : Finset (ZMod (p ^ e) × ZMod (p ^ e) × ZMod (p ^ e)) :=
      (Finset.univ : Finset _).filter fun x => localAnticanonicalGcd d (p ^ e) x = p ^ e
    let TopBad : Finset (ZMod (p ^ e) × ZMod (p ^ e) × ZMod (p ^ e)) :=
      Top.filter fun x => x ∉ unimodularTriples (p ^ e)
    have hgcd_iff : ∀ x : ZMod (p ^ e) × ZMod (p ^ e) × ZMod (p ^ e),
        localAnticanonicalGcd d (p ^ e) x = p ^ e ↔
          x.1 * x.2.1 = 0 ∧ (x.1 ^ 2 - (d : ZMod (p ^ e)) * x.2.2 ^ 2) ^ 2 = 0 := by
      intro x
      have hval0 : ∀ z : ZMod (p ^ e), p ^ e ∣ z.val ↔ z = 0 := fun z => by
        constructor
        · intro hdvd
          have hlt : z.val < p ^ e := ZMod.val_lt z
          have hz0 : z.val = 0 := by
            by_contra hne
            exact not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd) hlt
          apply ZMod.val_injective; simpa [ZMod.val_zero] using hz0
        · intro hz; rw [hz, ZMod.val_zero]; exact dvd_zero _
      constructor
      · intro hgeq
        have hgr : localAnticanonicalGcd d (p ^ e) x ∣
            Nat.gcd (x.1 * x.2.1).val (((x.1 ^ 2 - (d : ZMod (p ^ e)) * x.2.2 ^ 2) ^ 2).val) := by
          unfold localAnticanonicalGcd; exact Nat.gcd_dvd_right _ _
        rw [hgeq] at hgr
        exact ⟨(hval0 _).mp (hgr.trans (Nat.gcd_dvd_left _ _)),
          (hval0 _).mp (hgr.trans (Nat.gcd_dvd_right _ _))⟩
      · rintro ⟨h1, h2⟩
        unfold localAnticanonicalGcd
        rw [h1, h2, ZMod.val_zero, Nat.gcd_zero_left, Nat.gcd_zero_right]
    have hcard_adm1 : #(admissibleResFinset d (p ^ e) 1) = #Top := by
      refine Finset.card_bij (fun r _ => (c1 r.1, c1 r.2.1, c1 r.2.2)) ?_ ?_ ?_
      · intro r hr
        rw [admissibleResFinset, Finset.mem_filter] at hr
        rcases hr.2 with ⟨hm1, hm2, _, _, _⟩
        have hc1_eq : ∀ z, ZMod.castHom (Nat.dvd_lcm_right 1 (p ^ e)) (ZMod (p ^ e)) z = c1 z :=
          fun z => ringHom_zmod_apply_eq _ c1.toRingHom z
        rw [hc1_eq, hc1_eq] at hm1
        rw [hc1_eq, hc1_eq] at hm2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgcd_iff _).mpr ⟨hm1, hm2⟩⟩
      · rintro ⟨a0, a1, a2⟩ _ ⟨b0, b1, b2⟩ _ heq
        rcases Prod.mk.inj heq with ⟨h0, h12⟩
        rcases Prod.mk.inj h12 with ⟨h1, h2⟩
        exact Prod.ext (c1.injective h0) (Prod.ext (c1.injective h1) (c1.injective h2))
      · intro x hx
        refine ⟨(c1.symm x.1, c1.symm x.2.1, c1.symm x.2.2), ?_, by simp⟩
        rw [admissibleResFinset, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨hm1, hm2⟩ := (hgcd_iff x).mp (Finset.mem_filter.mp hx).2
        have hc1_symm : ∀ z,
            ZMod.castHom (Nat.dvd_lcm_right 1 (p ^ e)) (ZMod (p ^ e)) (c1.symm z) = z := fun z => by
          rw [ringHom_zmod_apply_eq _ c1.toRingHom (c1.symm z)]
          exact c1.apply_symm_apply z
        refine ⟨?_, ?_, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
        · change ZMod.castHom (Nat.dvd_lcm_right 1 (p ^ e)) (ZMod (p ^ e)) (c1.symm x.1) *
              ZMod.castHom (Nat.dvd_lcm_right 1 (p ^ e)) (ZMod (p ^ e)) (c1.symm x.2.1) = 0
          rwa [hc1_symm, hc1_symm]
        · change (ZMod.castHom (Nat.dvd_lcm_right 1 (p ^ e)) (ZMod (p ^ e)) (c1.symm x.1) ^ 2 -
              (d : ZMod (p ^ e)) *
                ZMod.castHom (Nat.dvd_lcm_right 1 (p ^ e)) (ZMod (p ^ e)) (c1.symm x.2.2) ^ 2) ^ 2 = 0
          rwa [hc1_symm, hc1_symm]
    have hp_zero_iff : ∀ z : ZMod (p ^ e),
        ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) z = 0 ↔ p ∣ z.val := by
      intro z
      have : NeZero p := ⟨hp.ne_zero⟩
      rw [← ZMod.val_eq_zero, val_castHom_eq_mod (dvd_pow_self p (by omega : e ≠ 0)) z]
      exact Nat.dvd_iff_mod_eq_zero.symm
    have hcard_admp : #(admissibleResFinset d (p ^ e) p) = #TopBad := by
      refine Finset.card_bij (fun r _ => (cp r.1, cp r.2.1, cp r.2.2)) ?_ ?_ ?_
      · intro r hr
        rw [admissibleResFinset, Finset.mem_filter] at hr
        rcases hr.2 with ⟨hm1, hm2, hk0, hk1, hk2⟩
        have hcp_eq : ∀ z, ZMod.castHom (Nat.dvd_lcm_right p (p ^ e)) (ZMod (p ^ e)) z = cp z :=
          fun z => ringHom_zmod_apply_eq _ cp.toRingHom z
        have hkp_eq : ∀ z, ZMod.castHom (Nat.dvd_lcm_left p (p ^ e)) (ZMod p) z =
            ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) (cp z) :=
          fun z => ringHom_zmod_apply_eq _
            ((ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)).comp cp.toRingHom) z
        rw [hcp_eq, hcp_eq] at hm1
        rw [hcp_eq, hcp_eq] at hm2
        rw [hkp_eq, hp_zero_iff] at hk0
        rw [hkp_eq, hp_zero_iff] at hk1
        rw [hkp_eq, hp_zero_iff] at hk2
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgcd_iff _).mpr ⟨hm1, hm2⟩⟩, ?_⟩
        rw [mem_unimodularTriples_prime_pow hp he, not_not]
        exact ⟨hk0, hk1, hk2⟩
      · rintro ⟨a0, a1, a2⟩ _ ⟨b0, b1, b2⟩ _ heq
        rcases Prod.mk.inj heq with ⟨h0, h12⟩
        rcases Prod.mk.inj h12 with ⟨h1, h2⟩
        exact Prod.ext (cp.injective h0) (Prod.ext (cp.injective h1) (cp.injective h2))
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hx_top, hx_not_uni⟩
        rw [mem_unimodularTriples_prime_pow hp he, not_not] at hx_not_uni
        obtain ⟨hm1, hm2⟩ := (hgcd_iff x).mp (Finset.mem_filter.mp hx_top).2
        refine ⟨(cp.symm x.1, cp.symm x.2.1, cp.symm x.2.2), ?_, by simp⟩
        rw [admissibleResFinset, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hcp_symm : ∀ z,
            ZMod.castHom (Nat.dvd_lcm_right p (p ^ e)) (ZMod (p ^ e)) (cp.symm z) = z := fun z => by
          rw [ringHom_zmod_apply_eq _ cp.toRingHom (cp.symm z)]
          exact cp.apply_symm_apply z
        have hkp_symm : ∀ z,
            ZMod.castHom (Nat.dvd_lcm_left p (p ^ e)) (ZMod p) (cp.symm z) =
              ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) z := fun z => by
          rw [ringHom_zmod_apply_eq _
            ((ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)).comp cp.toRingHom)
            (cp.symm z)]
          exact congrArg (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p))
            (cp.apply_symm_apply z)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · change ZMod.castHom (Nat.dvd_lcm_right p (p ^ e)) (ZMod (p ^ e)) (cp.symm x.1) *
              ZMod.castHom (Nat.dvd_lcm_right p (p ^ e)) (ZMod (p ^ e)) (cp.symm x.2.1) = 0
          rwa [hcp_symm, hcp_symm]
        · change (ZMod.castHom (Nat.dvd_lcm_right p (p ^ e)) (ZMod (p ^ e)) (cp.symm x.1) ^ 2 -
              (d : ZMod (p ^ e)) *
                ZMod.castHom (Nat.dvd_lcm_right p (p ^ e)) (ZMod (p ^ e)) (cp.symm x.2.2) ^ 2) ^ 2 = 0
          rwa [hcp_symm, hcp_symm]
        · change ZMod.castHom (Nat.dvd_lcm_left p (p ^ e)) (ZMod p) (cp.symm x.1) = 0
          rw [hkp_symm, hp_zero_iff]; exact hx_not_uni.1
        · change ZMod.castHom (Nat.dvd_lcm_left p (p ^ e)) (ZMod p) (cp.symm x.2.1) = 0
          rw [hkp_symm, hp_zero_iff]; exact hx_not_uni.2.1
        · change ZMod.castHom (Nat.dvd_lcm_left p (p ^ e)) (ZMod p) (cp.symm x.2.2) = 0
          rw [hkp_symm, hp_zero_iff]; exact hx_not_uni.2.2
    let TopGood : Finset (ZMod (p ^ e) × ZMod (p ^ e) × ZMod (p ^ e)) :=
      (unimodularTriples (p ^ e)).filter fun x => localAnticanonicalGcd d (p ^ e) x = p ^ e
    have hTop_split : #Top = #TopGood + #TopBad := by
      have h1 : Top.filter (fun x => x ∈ unimodularTriples (p ^ e)) = TopGood := by
        ext x
        simp only [Top, TopGood, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
      have h2 := Finset.card_filter_add_card_filter_not
        (s := Top) (p := fun x => x ∈ unimodularTriples (p ^ e))
      rw [h1] at h2
      exact h2.symm
    rw [sigmaTilde_eq_card_top_div d hp he]
    unfold localPairDensity
    rw [dite_eq_left_of_eq_true (eq_true ⟨hpe_pos, le_rfl⟩),
      dite_eq_left_of_eq_true (eq_true ⟨hpe_pos, hp.pos⟩)]
    change (#(admissibleResFinset d (p ^ e) 1) : ℝ) / (((Nat.lcm 1 (p ^ e) : ℕ) : ℝ) ^ 3) -
        (#(admissibleResFinset d (p ^ e) p) : ℝ) / (((Nat.lcm p (p ^ e) : ℕ) : ℝ) ^ 3) =
      (#TopGood : ℝ) / (((p ^ e : ℕ) : ℝ) ^ 3)
    rw [hcard_adm1, hcard_admp, hl1, hlp, ← sub_div, hTop_split]
    push_cast
    ring

lemma sigmaTilde_bounds (d : ℤ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    0 ≤ sigmaTilde d p e ∧ sigmaTilde d p e ≤ 1 - 1 / ((p : ℝ) ^ 3) := by
  have hhi : sigmaTilde d p e ≤ 1 - 1 / ((p : ℝ) ^ 3) := by
    unfold sigmaTilde
    exact sub_le_self _ (Finset.sum_nonneg fun j _ => padicShellDensity_nonneg d p j)
  refine ⟨?_, hhi⟩
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [sigmaTilde_zero]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 :=
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ zero_le_two hp2 3
    have : 1 / ((p : ℝ) ^ 3) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hp3
    linarith
  · rw [sigmaTilde_eq_card_top_div d hp he]
    positivity

lemma sigmaTilde_le_uniform (d : ℤ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigmaTilde d p e ≤ ((e : ℝ) + 1) / ((p : ℝ) ^ e) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [sigmaTilde_zero]
    simp only [Nat.cast_zero, zero_add, pow_zero, div_one]
    have : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 3) := by positivity
    linarith
  · rw [sigmaTilde_eq_card_top_div d hp he]
    have hcard := card_top_gcd_zmod_prime_pow d hp e
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hpe3_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) ^ 3 :=
      pow_pos (Nat.cast_pos.mpr (pow_pos hp.pos e)) 3
    have hpe_ne : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e hp_pos.ne'
    calc (((unimodularTriples (p ^ e)).filter
            fun x => localAnticanonicalGcd d (p ^ e) x = p ^ e).card : ℝ) /
          (((p ^ e : ℕ) : ℝ) ^ 3)
        ≤ (((e + 1) * (p ^ e) ^ 2 : ℕ) : ℝ) / (((p ^ e : ℕ) : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard) hpe3_pos.le
      _ = ((e : ℝ) + 1) / ((p : ℝ) ^ e) := by
          push_cast; field_simp [hpe_ne]

lemma sigmaTilde_le_unramified {d : ℤ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime)
    (hplarge : 2 * d.natAbs + 2 < p) {e : ℕ} (he : 1 ≤ e) :
    sigmaTilde d p e ≤ 5 / ((p : ℝ) ^ (e + 1)) := by
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by
    have : 3 ≤ p := by omega
    exact_mod_cast this
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have htele : ∀ K : ℕ,
      sigmaTilde d p e =
        (∑ j ∈ Finset.range K, padicShellDensity d p (e + j)) + sigmaTilde d p (e + K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ← sigmaTilde_sub_succ d p (e + K), Nat.add_assoc]
      linarith [ih]
  have hsum_le : ∀ K : ℕ,
      (∑ j ∈ Finset.range K, padicShellDensity d p (e + j)) ≤ 5 / ((p : ℝ) ^ (e + 1)) := by
    intro K
    have hpt : ∀ j ∈ Finset.range K,
        padicShellDensity d p (e + j) ≤ (3 / ((p : ℝ) ^ (e + 1))) * ((p : ℝ)⁻¹) ^ j := by
      intro j _
      have h1 := padicShellDensity_le_unramified hd hp hplarge (show 1 ≤ e + j by omega)
      refine le_trans h1 (le_of_eq ?_)
      rw [show e + j + 1 = (e + 1) + j by omega, pow_add, inv_pow]
      field_simp [hp_pos.ne']
    have hgeom_sum : Summable fun j : ℕ => ((p : ℝ)⁻¹) ^ j :=
      summable_geometric_of_lt_one (by positivity) hp_inv_lt1
    have hpart_geom : (∑ j ∈ Finset.range K, ((p : ℝ)⁻¹) ^ j) ≤ (3 : ℝ) / 2 := by
      calc ∑ j ∈ Finset.range K, ((p : ℝ)⁻¹) ^ j
          ≤ ∑' j : ℕ, ((p : ℝ)⁻¹) ^ j :=
            hgeom_sum.sum_le_tsum (Finset.range K) (fun _ _ => by positivity)
        _ = (1 - (p : ℝ)⁻¹)⁻¹ := tsum_geometric_of_lt_one (by positivity) hp_inv_lt1
        _ ≤ ((1 : ℝ) - 1 / 3)⁻¹ := by
            have : (p : ℝ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp_ge3
            exact inv_anti₀ (by norm_num) (by linarith)
        _ = 3 / 2 := by norm_num
    calc ∑ j ∈ Finset.range K, padicShellDensity d p (e + j)
        ≤ ∑ j ∈ Finset.range K, (3 / ((p : ℝ) ^ (e + 1))) * ((p : ℝ)⁻¹) ^ j :=
          Finset.sum_le_sum hpt
      _ = (3 / ((p : ℝ) ^ (e + 1))) * ∑ j ∈ Finset.range K, ((p : ℝ)⁻¹) ^ j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (3 / ((p : ℝ) ^ (e + 1))) * ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpart_geom (by positivity)
      _ = (9 / 2 : ℝ) / ((p : ℝ) ^ (e + 1)) := by ring
      _ ≤ 5 / ((p : ℝ) ^ (e + 1)) :=
          div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hp_pos.le _)
  have hrem_tendsto : Tendsto (fun K : ℕ => ((e + K : ℝ) + 1) / ((p : ℝ) ^ (e + K)))
      atTop (𝓝 0) := by
    set δ : ℝ := (p : ℝ) ^ ((1 : ℝ) / 2) - 1
    have hδ_pos : 0 < δ := sub_pos.mpr (Real.one_lt_rpow (by linarith) (by norm_num))
    set C : ℝ := (1 + δ⁻¹) * ((p : ℝ) ^ (-(e : ℝ) / 2))
    set s : ℝ := (p : ℝ) ^ (-(1 : ℝ) / 2)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hp_pos _
    have hs_lt1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
    have hgeom0 : Tendsto (fun K : ℕ => C * s ^ K) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hs_pos.le hs_lt1).const_mul C
    refine squeeze_zero (fun K => by positivity) (fun K => ?_) hgeom0
    have hbern : ((e + K : ℝ) + 1) ≤ (1 + δ⁻¹) * (1 + δ) ^ (e + K) := by
      have hb := bernoulli_one_add_mul_le hδ_pos.le (e + K)
      have h1_le : 1 ≤ (1 + δ) ^ (e + K) := one_le_pow₀ (by linarith)
      have hmul : (((e + K : ℕ) : ℝ) + 1) * δ ≤ (1 + δ) * (1 + δ) ^ (e + K) := by nlinarith
      rw [Nat.cast_add] at hmul
      have hdiv : ((e + K : ℝ) + 1) ≤ ((1 + δ) / δ) * (1 + δ) ^ (e + K) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]; linarith
      have hc : (1 + δ) / δ = 1 + δ⁻¹ := by field_simp [hδ_pos.ne']; ring
      rwa [hc] at hdiv
    have hpeK : ((1 + δ) ^ (e + K)) / ((p : ℝ) ^ (e + K)) =
        ((p : ℝ) ^ (-(e : ℝ) / 2)) * s ^ K := by
      have h1d : 1 + δ = (p : ℝ) ^ ((1 : ℝ) / 2) := by dsimp [δ]; ring
      rw [h1d, ← Real.rpow_natCast _ (e + K), ← Real.rpow_mul hp_pos.le,
        div_eq_mul_inv, ← Real.rpow_natCast (p : ℝ) (e + K), ← Real.rpow_neg hp_pos.le,
        ← Real.rpow_add hp_pos]
      dsimp [s]
      rw [← Real.rpow_natCast _ K, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
      congr 1; push_cast; ring
    calc ((e + K : ℝ) + 1) / ((p : ℝ) ^ (e + K))
        ≤ ((1 + δ⁻¹) * (1 + δ) ^ (e + K)) / ((p : ℝ) ^ (e + K)) :=
          div_le_div_of_nonneg_right hbern (by positivity)
      _ = (1 + δ⁻¹) * (((1 + δ) ^ (e + K)) / ((p : ℝ) ^ (e + K))) := by ring
      _ = C * s ^ K := by rw [hpeK]; dsimp [C]; ring
  have hub_tendsto :
      Tendsto (fun K : ℕ => 5 / ((p : ℝ) ^ (e + 1)) + ((e + K : ℝ) + 1) / ((p : ℝ) ^ (e + K)))
        atTop (𝓝 (5 / ((p : ℝ) ^ (e + 1)))) := by
    simpa only [add_zero] using tendsto_const_nhds.add hrem_tendsto
  refine ge_of_tendsto hub_tendsto (Eventually.of_forall fun K => ?_)
  have h1 := htele K
  have h2 := hsum_le K
  have h3 := sigmaTilde_le_uniform d hp (e + K)
  rw [Nat.cast_add] at h3
  linarith

/-- Finite set of primes `≤ N`. -/
def primesUpTo (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter Nat.Prime

/-- Convergent Euler product `∏_p (1 - p⁻³) = ζ(3)⁻¹ ∈ (0, 1]`. -/
def invZeta3 : ℝ :=
  Real.exp (∑' p : ℕ, if p.Prime then Real.log (1 - 1 / ((p : ℝ) ^ 3)) else 0)

lemma tendsto_prod_one_sub_inv_cube :
    Tendsto (fun N : ℕ => ∏ p ∈ primesUpTo N, (1 - 1 / ((p : ℝ) ^ 3)))
      atTop (𝓝 invZeta3) ∧
    0 < invZeta3 ∧ invZeta3 ≤ 1 := by
  let g : ℕ → ℝ := fun n => if n.Prime then Real.log (1 - 1 / ((n : ℝ) ^ 3)) else 0
  have h78 : ∀ {p : ℕ}, p.Prime → (7 / 8 : ℝ) ≤ 1 - 1 / ((p : ℝ) ^ 3) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 :=
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ zero_le_two hp2 3
    have : 1 / ((p : ℝ) ^ 3) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hp3
    linarith
  have hg_summable : Summable g := by
    have hpseries : Summable fun n : ℕ => (8 / 7 : ℝ) * (((n : ℝ) ^ 3)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)).mul_left (8 / 7 : ℝ)
    refine Summable.of_norm_bounded hpseries fun n => ?_
    rw [Real.norm_eq_abs]
    dsimp [g]
    by_cases hp : n.Prime
    · simp only [hp, ↓reduceIte]
      have hlo := h78 hp
      have hpos : 0 < 1 - 1 / ((n : ℝ) ^ 3) := lt_of_lt_of_le (by norm_num) hlo
      have hhi : 1 - 1 / ((n : ℝ) ^ 3) ≤ 1 := sub_le_self 1 (by positivity)
      have hlog_np : Real.log (1 - 1 / ((n : ℝ) ^ 3)) ≤ 0 := Real.log_nonpos hpos.le hhi
      rw [abs_of_nonpos hlog_np]
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hinv
      have hdiff : (1 - 1 / ((n : ℝ) ^ 3))⁻¹ - 1 =
          (1 / ((n : ℝ) ^ 3)) / (1 - 1 / ((n : ℝ) ^ 3)) := by
        field_simp [hpos.ne']; ring
      calc -Real.log (1 - 1 / ((n : ℝ) ^ 3))
          ≤ (1 / ((n : ℝ) ^ 3)) / (1 - 1 / ((n : ℝ) ^ 3)) := by linarith
        _ ≤ (1 / ((n : ℝ) ^ 3)) / (7 / 8 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hlo
        _ = (8 / 7 : ℝ) * (((n : ℝ) ^ 3)⁻¹) := by ring
    · simp only [hp, ↓reduceIte, abs_zero]; positivity
  have hsum_tendsto := hg_summable.hasSum.tendsto_sum_nat
  have hexp_tendsto :
      Tendsto (fun N : ℕ => Real.exp (∑ n ∈ Finset.range (N + 1), g n))
        atTop (𝓝 (Real.exp (∑' n : ℕ, g n))) :=
    (Real.continuous_exp.tendsto _).comp (hsum_tendsto.comp (tendsto_add_atTop_nat 1))
  have hprod_eq : ∀ N : ℕ,
      Real.exp (∑ n ∈ Finset.range (N + 1), g n) =
        ∏ p ∈ primesUpTo N, (1 - 1 / ((p : ℝ) ^ 3)) := by
    intro N
    have hfilt : (∑ n ∈ Finset.range (N + 1), g n) =
        ∑ p ∈ primesUpTo N, Real.log (1 - 1 / ((p : ℝ) ^ 3)) := by
      dsimp [g, primesUpTo]; rw [← Finset.sum_filter]
    rw [hfilt, Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    exact Real.exp_log (lt_of_lt_of_le (by norm_num) (h78 hp_pr))
  simp_rw [hprod_eq] at hexp_tendsto
  have hg_nonpos : ∀ n : ℕ, g n ≤ 0 := fun n => by
    dsimp [g]
    split_ifs with hp
    · exact Real.log_nonpos (lt_of_lt_of_le (by norm_num) (h78 hp)).le
        (sub_le_self 1 (by positivity))
    · exact le_rfl
  exact ⟨hexp_tendsto, Real.exp_pos _, Real.exp_le_one_iff.mpr (tsum_nonpos hg_nonpos)⟩

private lemma not_dvd_prod_primes_of_notMem {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p.Prime) (hp_not : p ∉ S) :
    ¬ (p ∣ ∏ q ∈ S, q) := by
  induction S using Finset.cons_induction with
  | empty => simp [hp.ne_one]
  | cons q S' hq ih =>
    rw [Finset.prod_cons, hp.dvd_mul]
    rintro (hpq | hpS')
    · have hq_pr : q.Prime := hS q (Finset.mem_cons_self q S')
      have heq : p = q := (Nat.dvd_prime hq_pr).mp hpq |>.resolve_left hp.ne_one
      exact hp_not (heq ▸ Finset.mem_cons_self q S')
    · exact ih (fun r hr => hS r (Finset.mem_cons_of_mem hr))
        (fun hm => hp_not (Finset.mem_cons_of_mem hm)) hpS'

private lemma prod_primeFactors_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn0 : n ≠ 0 := hn.ne_zero
    by_cases hn1 : n = 1
    · subst hn1; simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpd : p ∣ n := Nat.minFac_dvd n
      set m := n / p
      have hn_eq : n = p * m := (Nat.mul_div_cancel' hpd).symm
      have hm_sf : Squarefree m := hn.squarefree_of_dvd ⟨p, by rw [hn_eq, mul_comm]⟩
      have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
      have hnot_pm : ¬ (p ∣ m) := by
        intro hpm
        rcases hpm with ⟨k, hk⟩
        exact hp.not_isUnit (hn p ⟨k, by rw [hn_eq, hk]; ring⟩)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnot_pm
      have hp_not_pf : p ∉ m.primeFactors := fun h => hnot_pm (Nat.dvd_of_mem_primeFactors h)
      rw [hn_eq, hcop.primeFactors_mul, hp.primeFactors, Finset.singleton_union,
        Finset.prod_insert hp_not_pf, ih m hm_lt hm_sf]

private lemma sum_divisors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (f : ℕ → Bool → ℝ) :
    ∑ x ∈ (∏ p ∈ S, p).divisors, ∏ p ∈ S, f p (decide (p ∣ x)) =
      ∏ p ∈ S, (f p false + f p true) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p0 S' hp0_not ih =>
    have hp0 : p0.Prime := hS p0 (Finset.mem_cons_self p0 S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    set R' := ∏ q ∈ S', q
    have hR'_pos : 0 < R' := Finset.prod_pos fun q hq => (hS' q hq).pos
    have hp0_not_R' : ¬ (p0 ∣ R') := not_dvd_prod_primes_of_notMem hS' hp0 hp0_not
    have hdiv_eq : (p0 * R').divisors = R'.divisors ∪ R'.divisors.image (p0 * ·) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
      have hne1 : p0 * R' ≠ 0 := Nat.mul_ne_zero hp0.ne_zero hR'_pos.ne'
      have hne2 : R' ≠ 0 := hR'_pos.ne'
      constructor
      · rintro ⟨hdvd, _⟩
        by_cases hpx : p0 ∣ x
        · rcases hpx with ⟨y, rfl⟩
          exact Or.inr ⟨y, ⟨(Nat.mul_dvd_mul_iff_left hp0.pos).mp hdvd, hne2⟩, rfl⟩
        · have hcx : Nat.Coprime x p0 := (hp0.coprime_iff_not_dvd.mpr hpx).symm
          exact Or.inl ⟨hcx.dvd_of_dvd_mul_left hdvd, hne2⟩
      · rintro (⟨hdvd, _⟩ | ⟨y, ⟨hdvd, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hdvd p0, hne1⟩
        · exact ⟨Nat.mul_dvd_mul_left p0 hdvd, hne1⟩
    have hdisj : Disjoint R'.divisors (R'.divisors.image (p0 * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx2
      exact hp0_not_R' (dvd_trans (dvd_mul_right p0 y) (Nat.dvd_of_mem_divisors hx1))
    have hinj_mul : Function.Injective (p0 * ·) := fun a b h => Nat.mul_left_cancel hp0.pos h
    rw [Finset.prod_cons, hdiv_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => hinj_mul h), ← Finset.sum_add_distrib]
    have hterm : ∀ y ∈ R'.divisors,
        (∏ p ∈ Finset.cons p0 S' hp0_not, f p (decide (p ∣ y))) +
          (∏ p ∈ Finset.cons p0 S' hp0_not, f p (decide (p ∣ p0 * y))) =
        (f p0 false + f p0 true) * ∏ q ∈ S', f q (decide (q ∣ y)) := by
      intro y hy
      have hy_dvd : y ∣ R' := Nat.dvd_of_mem_divisors hy
      have hp0_ny : ¬ (p0 ∣ y) := fun h => hp0_not_R' (dvd_trans h hy_dvd)
      have hp0_py : p0 ∣ p0 * y := dvd_mul_right p0 y
      rw [Finset.prod_cons, Finset.prod_cons, decide_eq_false hp0_ny, decide_eq_true hp0_py]
      have hcongr_S' : ∏ q ∈ S', f q (decide (q ∣ p0 * y)) =
          ∏ q ∈ S', f q (decide (q ∣ y)) := by
        refine Finset.prod_congr rfl fun q hq => ?_
        have hq_pr : q.Prime := hS' q hq
        have hqp0 : q ≠ p0 := fun heq => hp0_not (heq ▸ hq)
        have hcop_qp0 : Nat.Coprime q p0 :=
          hq_pr.coprime_iff_not_dvd.mpr fun hd =>
            hqp0 ((Nat.dvd_prime hp0).mp hd |>.resolve_left hq_pr.ne_one)
        have hdvd_iff : (q ∣ p0 * y) ↔ (q ∣ y) := hcop_qp0.dvd_mul_left
        by_cases hqy : q ∣ y
        · rw [decide_eq_true (hdvd_iff.mpr hqy), decide_eq_true hqy]
        · rw [decide_eq_false (fun h => hqy (hdvd_iff.mp h)), decide_eq_false hqy]
      rw [hcongr_S', ← add_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih hS', Finset.prod_cons]

private lemma prod_pow_factorization_of_primeFactors_subset {S : Finset ℕ}
    (_hS : ∀ p ∈ S, p.Prime) {n : ℕ} (hn : 1 ≤ n) (hsub : n.primeFactors ⊆ S) :
    ∏ p ∈ S, p ^ (n.factorization p) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn_ne : n ≠ 0 := by omega
    by_cases hn1 : n = 1
    · subst hn1; simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      obtain ⟨e, m, hnm, hm_ne_or, hp_not_m⟩ :
          ∃ e m : ℕ, n = p ^ e * m ∧ 1 ≤ m ∧ ¬ (p ∣ m) := by
        obtain ⟨e, m, hnot, h_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn_ne p hp.ne_one
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => hn_ne (by rw [h_eq, h0, mul_zero])
        exact ⟨e, m, h_eq, hm1, hnot⟩
      have he1 : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with rfl | he
        · rw [pow_zero, one_mul] at hnm
          exact (hp_not_m (hnm ▸ Nat.minFac_dvd n)).elim
        · exact he
      have hm_lt : m < n := by
        rw [hnm]
        exact lt_mul_of_one_lt_left hm_ne_or (one_lt_pow₀ hp.one_lt (by omega))
      have hp_mem_S : p ∈ S :=
        hsub (Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn_ne⟩)
      have hm_sub : m.primeFactors ⊆ S := by
        intro q hq
        obtain ⟨hq_pr, hq_m, _⟩ := Nat.mem_primeFactors.mp hq
        exact hsub (Nat.mem_primeFactors.mpr ⟨hq_pr, hnm ▸ dvd_mul_of_dvd_right hq_m _, hn_ne⟩)
      have hfac_p : n.factorization p = e := by
        rw [hnm, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (by omega),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
          hp.factorization_self, smul_eq_mul, mul_one,
          Nat.factorization_eq_zero_of_not_dvd hp_not_m, add_zero]
      have hfac_q : ∀ q ∈ S.erase p, n.factorization q = m.factorization q := by
        intro q hq
        have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
        have hnpq : ¬ (q ∣ p ^ e) := fun hd =>
          hqp (((Nat.dvd_prime hp).mp
            ((Nat.prime_iff.mp (_hS q (Finset.mem_of_mem_erase hq))).dvd_of_dvd_pow hd)).resolve_left
              (_hS q (Finset.mem_of_mem_erase hq)).ne_one)
        rw [hnm, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (by omega),
          Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnpq, zero_add]
      have hprod_erase :
          (∏ x ∈ S.erase p, x ^ (n.factorization x)) =
            ∏ x ∈ S.erase p, x ^ (m.factorization x) :=
        Finset.prod_congr rfl fun q hq => by rw [hfac_q q hq]
      rw [← Finset.mul_prod_erase S _ hp_mem_S, hfac_p, hprod_erase]
      have hm_fac_p : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_not_m
      have hih := ih m hm_lt hm_ne_or hm_sub
      rw [← Finset.mul_prod_erase S _ hp_mem_S, hm_fac_p, pow_zero, one_mul] at hih
      rw [hih, hnm]

private lemma moebius_mul_localPairDensity_eq_prod (d : ℤ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    ∀ {M k : ℕ}, 1 ≤ M → M.primeFactors ⊆ S → k ∈ (∏ p ∈ S, p).divisors →
      (μ k : ℝ) * localPairDensity d M k =
        ∏ p ∈ S, (if decide (p ∣ k) then -localPairDensity d (p ^ (M.factorization p)) p
          else localPairDensity d (p ^ (M.factorization p)) 1) := by
  induction S using Finset.cons_induction with
  | empty =>
    intro M k hM hM_sub hk_div
    have hM1 : M = 1 := by
      have := prod_pow_factorization_of_primeFactors_subset
        (fun _ h => (Finset.notMem_empty _ h).elim) hM hM_sub
      simpa using this.symm
    subst hM1
    simp only [Finset.prod_empty, Nat.divisors_one, Finset.mem_singleton] at hk_div ⊢
    subst hk_div
    simp [localPairDensity_one_one]
  | cons p0 S' hp0_not ih =>
    intro M k hM hM_sub hk_div
    have hp0 : p0.Prime := hS p0 (Finset.mem_cons_self p0 S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    set e0 := M.factorization p0
    set M' := ∏ q ∈ S', q ^ (M.factorization q)
    have hM'_pos : 1 ≤ M' := Finset.prod_pos fun q hq => pow_pos (hS' q hq).pos _
    have hM_split : M = p0 ^ e0 * M' := by
      have := (prod_pow_factorization_of_primeFactors_subset hS hM hM_sub).symm
      rwa [Finset.prod_cons] at this
    have hM'_sub : M'.primeFactors ⊆ S' := by
      intro q hq
      obtain ⟨hq_pr, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
      rw [Prime.dvd_finsetProd_iff hq_pr.prime] at hq_dvd
      obtain ⟨r, hr_S', hq_r⟩ := hq_dvd
      have hr_pr : r.Prime := hS' r hr_S'
      have heq : q = r := (Nat.dvd_prime hr_pr).mp (hq_pr.dvd_of_dvd_pow hq_r)
        |>.resolve_left hq_pr.ne_one
      rwa [heq]
    have hp0_not_M' : ¬ (p0 ∣ M') := fun hdvd =>
      hp0_not (hM'_sub (Nat.mem_primeFactors.mpr ⟨hp0, hdvd, by omega⟩))
    have hfac_M' : ∀ q ∈ S', M'.factorization q = M.factorization q := by
      intro q hq
      have hqp0 : q ≠ p0 := fun heq => hp0_not (heq ▸ hq)
      have hnpq : ¬ (q ∣ p0 ^ e0) := fun hd =>
        hqp0 (((Nat.dvd_prime hp0).mp ((hS' q hq).dvd_of_dvd_pow hd)).resolve_left
          (hS' q hq).ne_one)
      rw [hM_split, Nat.factorization_mul (pow_ne_zero e0 hp0.ne_zero) (by omega),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnpq, zero_add]
    set R' := ∏ q ∈ S', q
    have hR'_pos : 1 ≤ R' := Finset.prod_pos fun q hq => (hS' q hq).pos
    have hp0_not_R' : ¬ (p0 ∣ R') := not_dvd_prod_primes_of_notMem hS' hp0 hp0_not
    rw [Finset.prod_cons] at hk_div
    rcases Nat.mem_divisors.mp hk_div with ⟨hk_dvd, _⟩
    have hk_pos : 1 ≤ k := Nat.pos_of_dvd_of_pos hk_dvd (Nat.mul_pos hp0.pos hR'_pos)
    by_cases hpk : p0 ∣ k
    · rcases hpk with ⟨k', rfl⟩
      have hk'_dvd : k' ∣ R' := (Nat.mul_dvd_mul_iff_left hp0.pos).mp hk_dvd
      have hk'_pos : 1 ≤ k' := Nat.pos_of_dvd_of_pos hk'_dvd hR'_pos
      have hk'_mem : k' ∈ R'.divisors := Nat.mem_divisors.mpr ⟨hk'_dvd, by omega⟩
      have hp0_nk' : ¬ (p0 ∣ k') := fun h => hp0_not_R' (dvd_trans h hk'_dvd)
      have hcop_pk' : Nat.Coprime p0 k' := hp0.coprime_iff_not_dvd.mpr hp0_nk'
      have hcop_all : Nat.Coprime (p0 * p0 ^ e0) (k' * M') := by
        have h1 : Nat.Coprime p0 (k' * M') :=
          hcop_pk'.mul_right (hp0.coprime_iff_not_dvd.mpr hp0_not_M')
        have h2 : Nat.Coprime (p0 ^ e0) (k' * M') := h1.pow_left e0
        exact h1.mul_left h2
      have hmu_mul : (μ (p0 * k') : ℝ) = -(μ k' : ℝ) := by
        have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pk'
        rw [ArithmeticFunction.moebius_apply_prime hp0] at hm
        have hc : ((μ (p0 * k') : ℤ) : ℝ) = ((-1 * μ k' : ℤ) : ℝ) := congrArg Int.cast hm
        push_cast at hc; linarith
      conv_lhs =>
        rw [hM_split, localPairDensity_mul_of_coprime d (Nat.one_le_pow e0 p0 hp0.pos)
          hM'_pos hp0.pos hk'_pos hcop_all, hmu_mul]
      rw [show -(μ k' : ℝ) * (localPairDensity d (p0 ^ e0) p0 * localPairDensity d M' k') =
          (-localPairDensity d (p0 ^ e0) p0) * ((μ k' : ℝ) * localPairDensity d M' k') by ring,
        ih hS' hM'_pos hM'_sub hk'_mem, Finset.prod_cons,
        decide_eq_true (dvd_mul_right p0 k')]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq_pr : q.Prime := hS' q hq
      have hqp0 : q ≠ p0 := fun heq => hp0_not (heq ▸ hq)
      have hcop_qp0 : Nat.Coprime q p0 :=
        hq_pr.coprime_iff_not_dvd.mpr fun hd =>
          hqp0 ((Nat.dvd_prime hp0).mp hd |>.resolve_left hq_pr.ne_one)
      have hd_iff : (q ∣ p0 * k') ↔ (q ∣ k') := hcop_qp0.dvd_mul_left
      rw [hfac_M' q hq]
      by_cases hqk' : q ∣ k'
      · rw [decide_eq_true hqk', decide_eq_true (hd_iff.mpr hqk')]
      · rw [decide_eq_false hqk', decide_eq_false (fun h => hqk' (hd_iff.mp h))]
    · have hcx : Nat.Coprime k p0 := (hp0.coprime_iff_not_dvd.mpr hpk).symm
      have hk_dvd_R' : k ∣ R' := hcx.dvd_of_dvd_mul_left hk_dvd
      have hk_mem : k ∈ R'.divisors := Nat.mem_divisors.mpr ⟨hk_dvd_R', by omega⟩
      have hcop_all : Nat.Coprime (1 * p0 ^ e0) (k * M') := by
        rw [one_mul]
        exact (hcx.symm.mul_right (hp0.coprime_iff_not_dvd.mpr hp0_not_M')).pow_left e0
      conv_lhs =>
        rw [hM_split, show k = 1 * k from (one_mul k).symm,
          localPairDensity_mul_of_coprime d (Nat.one_le_pow e0 p0 hp0.pos)
            hM'_pos le_rfl hk_pos hcop_all, one_mul]
      rw [show (μ k : ℝ) * (localPairDensity d (p0 ^ e0) 1 * localPairDensity d M' k) =
          localPairDensity d (p0 ^ e0) 1 * ((μ k : ℝ) * localPairDensity d M' k) by ring,
        ih hS' hM'_pos hM'_sub hk_mem, Finset.prod_cons,
        decide_eq_false hpk]
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [hfac_M' q hq]

private lemma sum_divisors_moebius_localPairDensity (d : ℤ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {M : ℕ} (hM : 1 ≤ M) (hsub : M.primeFactors ⊆ S) :
    ∑ k ∈ (∏ p ∈ S, p).divisors, (μ k : ℝ) * localPairDensity d M k =
      ∏ p ∈ S, sigmaTilde d p (M.factorization p) := by
  let f : ℕ → Bool → ℝ := fun p b =>
    if b then -localPairDensity d (p ^ (M.factorization p)) p
    else localPairDensity d (p ^ (M.factorization p)) 1
  calc ∑ k ∈ (∏ p ∈ S, p).divisors, (μ k : ℝ) * localPairDensity d M k
      = ∑ k ∈ (∏ p ∈ S, p).divisors, ∏ p ∈ S, f p (decide (p ∣ k)) :=
        Finset.sum_congr rfl fun k hk => moebius_mul_localPairDensity_eq_prod d hS hM hsub hk
    _ = ∏ p ∈ S, (f p false + f p true) := sum_divisors_prod_primes hS f
    _ = ∏ p ∈ S, sigmaTilde d p (M.factorization p) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        dsimp [f]
        rw [← sub_eq_add_neg]
        exact localPairDensity_prime_pow_sub d (hS p hp) (M.factorization p)

/-- **Exact closed-form finite prime-product formula for `completedKDensity d M`**:
For every `M ≥ 1` and every finite set of primes `S ⊇ M.primeFactors`,
`completedKDensity d M = invZeta3 * ∏_{p ∈ S} (sigmaTilde d p (M.factorization p) / (1 - p⁻³))`. -/
lemma completedKDensity_eq_invZeta3_mul_prod (d : ℤ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {M : ℕ} (hM : 1 ≤ M) (hsub : M.primeFactors ⊆ S) :
    completedKDensity d M =
      invZeta3 * ∏ p ∈ S,
        (sigmaTilde d p (M.factorization p) / (1 - 1 / ((p : ℝ) ^ 3))) := by
  have hM_ne : M ≠ 0 := by omega
  set N₀ : ℕ := max M (S.sup id)
  have hN₀_ge1 : 1 ≤ N₀ := le_trans hM (le_max_left _ _)
  have hS_sub_N : ∀ {N : ℕ}, N₀ ≤ N → S ⊆ primesUpTo N := by
    intro N hN p hp
    have hp_le : p ≤ S.sup id := Finset.le_sup (f := id) hp
    have hp_le_N : p ≤ N := le_trans hp_le (le_trans (le_max_right _ _) hN)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le_N), hS p hp⟩
  have hP_primes : ∀ N : ℕ, ∀ p ∈ primesUpTo N, p.Prime :=
    fun _ _ hp => (Finset.mem_filter.mp hp).2
  have hlhs_tendsto :
      Tendsto (fun N : ℕ => ∏ p ∈ primesUpTo N, sigmaTilde d p (M.factorization p))
        atTop (𝓝 (completedKDensity d M)) := by
    have hinv_zero : Tendsto (fun N : ℕ => 1 / ((N : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N : ℝ) ^ (2 : ℝ))⁻¹) atTop (𝓝 0) :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop.comp
          tendsto_natCast_atTop_atTop
      simpa only [one_div, Real.rpow_two] using h1
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hinv_zero ε hε, eventually_ge_atTop N₀] with N hNε hNN₀
    rw [Real.dist_eq] at hNε ⊢
    rw [sub_zero, abs_of_nonneg (by positivity)] at hNε
    have hN1 : 1 ≤ N := le_trans hN₀_ge1 hNN₀
    have hM_sub_PN : M.primeFactors ⊆ primesUpTo N := hsub.trans (hS_sub_N hNN₀)
    rw [← sum_divisors_moebius_localPairDensity d (hP_primes N) hM hM_sub_PN]
    have hdiv_cover : ∀ k : ℕ, 1 ≤ k → k ≤ N → Squarefree k →
        k ∈ (∏ p ∈ primesUpTo N, p).divisors := by
      intro k _ hk_le hsf
      have hk_pf_sub : k.primeFactors ⊆ primesUpTo N := by
        intro p hp
        obtain ⟨hp_pr, hp_dvd, hk0⟩ := Nat.mem_primeFactors.mp hp
        have hp_le : p ≤ N := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hp_dvd) hk_le
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le), hp_pr⟩
      have hk_dvd : k ∣ ∏ p ∈ primesUpTo N, p := by
        rw [← prod_primeFactors_of_squarefree hsf]
        exact Finset.prod_dvd_prod_of_subset k.primeFactors (primesUpTo N) id hk_pf_sub
      exact Nat.mem_divisors.mpr
        ⟨hk_dvd, (Finset.prod_pos fun p hp => (hP_primes N p hp).pos).ne'⟩
    exact lt_of_le_of_lt
      (abs_sum_moebius_localPairDensity_sub_completed_le d M hN1 hdiv_cover) hNε
  have hrhs_tendsto :
      Tendsto (fun N : ℕ => ∏ p ∈ primesUpTo N, sigmaTilde d p (M.factorization p))
        atTop (𝓝 (invZeta3 * ∏ p ∈ S,
          (sigmaTilde d p (M.factorization p) / (1 - 1 / ((p : ℝ) ^ 3))))) := by
    refine (tendsto_prod_one_sub_inv_cube.1.mul_const
      (∏ p ∈ S, (sigmaTilde d p (M.factorization p) / (1 - 1 / ((p : ℝ) ^ 3))))).congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hNN₀
    have hsub_SN : S ⊆ primesUpTo N := hS_sub_N hNN₀
    have h1m_ne : ∀ p ∈ primesUpTo N, (1 - 1 / ((p : ℝ) ^ 3)) ≠ 0 := by
      intro p hp
      have hp_pr := hP_primes N p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 :=
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ zero_le_two hp2 3
      have : 1 / ((p : ℝ) ^ 3) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hp3
      linarith
    have hsplit_PN :
        (∏ p ∈ primesUpTo N, (1 - 1 / ((p : ℝ) ^ 3))) =
          (∏ p ∈ S, (1 - 1 / ((p : ℝ) ^ 3))) *
            (∏ p ∈ primesUpTo N \ S, (1 - 1 / ((p : ℝ) ^ 3))) :=
      by rw [← Finset.prod_sdiff hsub_SN, mul_comm]
    have hsplit_sig :
        (∏ p ∈ primesUpTo N, sigmaTilde d p (M.factorization p)) =
          (∏ p ∈ S, sigmaTilde d p (M.factorization p)) *
            (∏ p ∈ primesUpTo N \ S, sigmaTilde d p (M.factorization p)) :=
      by rw [← Finset.prod_sdiff hsub_SN, mul_comm]
    have hsdiff_eq :
        (∏ p ∈ primesUpTo N \ S, sigmaTilde d p (M.factorization p)) =
          ∏ p ∈ primesUpTo N \ S, (1 - 1 / ((p : ℝ) ^ 3)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_not_S : p ∉ S := (Finset.mem_sdiff.mp hp).2
      have hp_not_pf : p ∉ M.primeFactors := fun h => hp_not_S (hsub h)
      have hndvd : ¬ (p ∣ M) := fun hd =>
        hp_not_pf (Nat.mem_primeFactors.mpr ⟨hP_primes N p (Finset.mem_sdiff.mp hp).1, hd, hM_ne⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, sigmaTilde_zero]
    have hS_ne : (∏ p ∈ S, (1 - 1 / ((p : ℝ) ^ 3))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => h1m_ne p (hsub_SN hp)
    rw [Finset.prod_div_distrib, hsplit_PN, hsplit_sig, hsdiff_eq]
    field_simp [hS_ne]
  exact tendsto_nhds_unique hlhs_tendsto hrhs_tendsto

lemma completedKDensity_nonneg (d : ℤ) (M : ℕ) :
    0 ≤ completedKDensity d M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · unfold completedKDensity
    simp [localPairDensity_zero_left]
  · rw [completedKDensity_eq_invZeta3_mul_prod d
      (fun _ hp => (Nat.mem_primeFactors.mp hp).1) hM Finset.Subset.rfl]
    refine mul_nonneg tendsto_prod_one_sub_inv_cube.2.1.le (Finset.prod_nonneg fun p hp => ?_)
    have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 :=
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ zero_le_two hp2 3
    have hden : 0 < 1 - 1 / ((p : ℝ) ^ 3) := by
      have : 1 / ((p : ℝ) ^ 3) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hp3
      linarith
    exact div_nonneg (sigmaTilde_bounds d hp_pr _).1 hden.le


/-! ### Section 5: Weighted `(G, h)`-Summability, Adelic Series Completion, and Main Asymptotic -/

/-- Finite set of `S`-smooth positive integers `n ≥ 1` with `v_p(n) ≤ E` for every `p ∈ S`. -/
private def smoothSet (S : Finset ℕ) (E : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (∏ p ∈ S, p ^ E)).filter fun n =>
    n.primeFactors ⊆ S ∧ ∀ p ∈ S, n.factorization p ≤ E

private lemma nat_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact Nat.mul_le_mul (h a (Finset.mem_cons_self a s'))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private lemma real_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (α : ℝ) :
    (∏ i ∈ s, f i) ^ α = ∏ i ∈ s, (f i) ^ α := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      Real.mul_rpow (hf a (Finset.mem_cons_self a s'))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_cons_self a s')
    have ha_le : f a ≤ g a := hfg a (Finset.mem_cons_self a s')
    exact mul_le_mul ha_le
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
        (fun i hi => hfg i (Finset.mem_cons_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi))
      (le_trans ha_nn ha_le)

private lemma mem_smoothSet_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (E n : ℕ) :
    n ∈ smoothSet S E ↔
      1 ≤ n ∧ n.primeFactors ⊆ S ∧ ∀ p ∈ S, n.factorization p ≤ E := by
  simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn1, _⟩, hsub, hexp⟩
    exact ⟨hn1, hsub, hexp⟩
  · rintro ⟨hn1, hsub, hexp⟩
    refine ⟨⟨hn1, ?_⟩, hsub, hexp⟩
    rw [← prod_pow_factorization_of_primeFactors_subset hS hn1 hsub]
    exact nat_prod_le_prod S (fun p => p ^ (n.factorization p)) (fun p => p ^ E)
      fun p hp => Nat.pow_le_pow_right (hS p hp).pos (hexp p hp)

private lemma Icc_subset_smoothSet_primesUpTo (N : ℕ) :
    Finset.Icc 1 N ⊆ smoothSet (primesUpTo N) N := by
  have hP : ∀ p ∈ primesUpTo N, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
  rw [mem_smoothSet_iff hP N n]
  refine ⟨hn1, ?_, ?_⟩
  · intro p hp
    obtain ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp_le : p ≤ N := le_trans (Nat.le_of_dvd hn1 hp_dvd) hnN
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le), hp_pr⟩
  · intro p hp
    have hp_pr : p.Prime := hP p hp
    have hdvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
    have hpow_le : p ^ (n.factorization p) ≤ N := le_trans (Nat.le_of_dvd hn1 hdvd) hnN
    have h2_le : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
      Nat.pow_le_pow_left hp_pr.two_le _
    exact le_of_lt (lt_of_lt_of_le (Nat.lt_pow_self one_lt_two) (le_trans h2_le hpow_le))

private lemma sum_smoothSet_prod_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (E : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ smoothSet S E, ∏ p ∈ S, f p (n.factorization p) =
      ∏ p ∈ S, ∑ e ∈ Finset.range (E + 1), f p e := by
  induction S using Finset.cons_induction with
  | empty =>
    have heq : smoothSet ∅ E = {1} := by
      ext n
      rw [mem_smoothSet_iff (fun _ h => (Finset.notMem_empty _ h).elim) E n, Finset.mem_singleton]
      constructor
      · rintro ⟨hn1, hsub, _⟩
        have := prod_pow_factorization_of_primeFactors_subset
          (fun _ h => (Finset.notMem_empty _ h).elim) hn1 hsub
        simpa using this.symm
      · rintro rfl; simp
    rw [heq]; simp
  | cons p0 S' hp0_not ih =>
    have hp0 : p0.Prime := hS p0 (Finset.mem_cons_self p0 S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    let slice : ℕ → Finset ℕ := fun e => (smoothSet S' E).image (fun m => p0 ^ e * m)
    have hp0_not_m : ∀ m ∈ smoothSet S' E, ¬ (p0 ∣ m) := by
      intro m hm hd
      rcases (mem_smoothSet_iff hS' E m).mp hm with ⟨hm1, hm_sub, _⟩
      exact hp0_not (hm_sub (Nat.mem_primeFactors.mpr ⟨hp0, hd, by omega⟩))
    have hfac_mul_p0 : ∀ e : ℕ, ∀ m ∈ smoothSet S' E,
        (p0 ^ e * m).factorization p0 = e := by
      intro e m hm
      rcases (mem_smoothSet_iff hS' E m).mp hm with ⟨hm1, _, _⟩
      rw [Nat.factorization_mul (pow_ne_zero e hp0.ne_zero) (by omega),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
        hp0.factorization_self, smul_eq_mul, mul_one,
        Nat.factorization_eq_zero_of_not_dvd (hp0_not_m m hm), add_zero]
    have hfac_mul_q : ∀ e : ℕ, ∀ m ∈ smoothSet S' E, ∀ q ∈ S',
        (p0 ^ e * m).factorization q = m.factorization q := by
      intro e m hm q hq
      rcases (mem_smoothSet_iff hS' E m).mp hm with ⟨hm1, _, _⟩
      have hqp0 : q ≠ p0 := fun heq => hp0_not (heq ▸ hq)
      have hnpq : ¬ (q ∣ p0 ^ e) := fun hd =>
        hqp0 (((Nat.dvd_prime hp0).mp ((hS' q hq).dvd_of_dvd_pow hd)).resolve_left
          (hS' q hq).ne_one)
      rw [Nat.factorization_mul (pow_ne_zero e hp0.ne_zero) (by omega),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnpq, zero_add]
    have hpart : smoothSet (Finset.cons p0 S' hp0_not) E =
        (Finset.range (E + 1)).biUnion slice := by
      ext n
      rw [mem_smoothSet_iff hS E n, Finset.mem_biUnion]
      constructor
      · rintro ⟨hn1, hsub, hexp⟩
        set e0 := n.factorization p0
        set m := ∏ q ∈ S', q ^ (n.factorization q)
        have hm1 : 1 ≤ m := Finset.prod_pos fun q hq => pow_pos (hS' q hq).pos _
        have hn_split : n = p0 ^ e0 * m := by
          have := (prod_pow_factorization_of_primeFactors_subset hS hn1 hsub).symm
          rwa [Finset.prod_cons] at this
        have hm_sub : m.primeFactors ⊆ S' := by
          intro q hq
          obtain ⟨hq_pr, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
          rw [Prime.dvd_finsetProd_iff hq_pr.prime] at hq_dvd
          obtain ⟨r, hr_S', hq_r⟩ := hq_dvd
          have hr_pr : r.Prime := hS' r hr_S'
          have heq : q = r := (Nat.dvd_prime hr_pr).mp (hq_pr.dvd_of_dvd_pow hq_r)
            |>.resolve_left hq_pr.ne_one
          rwa [heq]
        have hm_fac : ∀ q ∈ S', m.factorization q = n.factorization q := by
          intro q hq
          have hqp0 : q ≠ p0 := fun heq => hp0_not (heq ▸ hq)
          have hnpq : ¬ (q ∣ p0 ^ e0) := fun hd =>
            hqp0 (((Nat.dvd_prime hp0).mp ((hS' q hq).dvd_of_dvd_pow hd)).resolve_left
              (hS' q hq).ne_one)
          rw [hn_split, Nat.factorization_mul (pow_ne_zero e0 hp0.ne_zero) (by omega),
            Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnpq, zero_add]
        have hm_smooth : m ∈ smoothSet S' E := by
          rw [mem_smoothSet_iff hS' E m]
          exact ⟨hm1, hm_sub, fun q hq => by
            rw [hm_fac q hq]; exact hexp q (Finset.mem_cons_of_mem hq)⟩
        have he0_le : e0 ≤ E := hexp p0 (Finset.mem_cons_self p0 S')
        exact ⟨e0, Finset.mem_range.mpr (Nat.lt_succ_of_le he0_le),
          Finset.mem_image.mpr ⟨m, hm_smooth, hn_split.symm⟩⟩
      · rintro ⟨e, he_rng, hn_img⟩
        obtain ⟨m, hm_smooth, rfl⟩ := Finset.mem_image.mp hn_img
        rcases (mem_smoothSet_iff hS' E m).mp hm_smooth with ⟨hm1, hm_sub, hm_exp⟩
        refine ⟨Nat.mul_pos (pow_pos hp0.pos e) hm1, ?_, ?_⟩
        · intro q hq
          obtain ⟨hq_pr, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
          rcases hq_pr.dvd_mul.mp hq_dvd with hq_p0 | hq_m
          · have heq : q = p0 := (Nat.dvd_prime hp0).mp (hq_pr.dvd_of_dvd_pow hq_p0)
              |>.resolve_left hq_pr.ne_one
            rw [heq]; exact Finset.mem_cons_self p0 S'
          · exact Finset.mem_cons_of_mem (hm_sub (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_m, by omega⟩))
        · intro q hq
          rcases Finset.mem_cons.mp hq with rfl | hqS'
          · rw [hfac_mul_p0 e m hm_smooth]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp he_rng)
          · rw [hfac_mul_q e m hm_smooth q hqS']; exact hm_exp q hqS'
    have hdisj : (Finset.range (E + 1) : Set ℕ).PairwiseDisjoint slice := by
      intro e₁ _ e₂ _ hne
      refine Finset.disjoint_left.mpr fun n hn₁ hn₂ => ?_
      obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hn₁
      obtain ⟨m₂, hm₂, heq⟩ := Finset.mem_image.mp hn₂
      have hf1 := hfac_mul_p0 e₁ m₁ hm₁
      have hf2 := hfac_mul_p0 e₂ m₂ hm₂
      rw [heq] at hf2
      exact hne (hf1.symm.trans hf2)
    rw [hpart, Finset.sum_biUnion hdisj]
    have hslice_eq : ∀ e ∈ Finset.range (E + 1),
        (∑ n ∈ slice e, ∏ p ∈ Finset.cons p0 S' hp0_not, f p (n.factorization p)) =
          f p0 e * ∏ q ∈ S', ∑ e' ∈ Finset.range (E + 1), f q e' := by
      intro e _
      have hinj : Function.Injective (fun m : ℕ => p0 ^ e * m) :=
        fun a b h => Nat.mul_left_cancel (pow_pos hp0.pos e) h
      dsimp [slice]
      rw [Finset.sum_image fun a _ b _ h => hinj h]
      have hcongr : ∀ m ∈ smoothSet S' E,
          (∏ p ∈ Finset.cons p0 S' hp0_not, f p ((p0 ^ e * m).factorization p)) =
            f p0 e * ∏ q ∈ S', f q (m.factorization q) := by
        intro m hm
        rw [Finset.prod_cons, hfac_mul_p0 e m hm]
        congr 1
        exact Finset.prod_congr rfl fun q hq => by rw [hfac_mul_q e m hm q hq]
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, ih hS']
    rw [Finset.sum_congr rfl hslice_eq, ← Finset.sum_mul, Finset.prod_cons]

/-- Uniform `M^{29/32}`-weighted summability of `completedKDensity d M` (`d ≠ 0`). -/
lemma summable_rpow_completedKDensity {d : ℤ} (hd : d ≠ 0) :
    Summable fun M : ℕ => (M : ℝ) ^ ((29 : ℝ) / 32) * completedKDensity d M := by
  let g : ℕ → ℝ := fun M => (M : ℝ) ^ ((29 : ℝ) / 32) * completedKDensity d M
  have hg_nn : ∀ M : ℕ, 0 ≤ g M := fun M =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (completedKDensity_nonneg d M)
  have hg0 : g 0 = 0 := by
    dsimp [g]; rw [Nat.cast_zero, Real.zero_rpow (by norm_num : ((29 : ℝ) / 32) ≠ 0), zero_mul]
  set r2 : ℝ := (2 : ℝ) ^ (-(3 : ℝ) / 64)
  have hr2_pos : 0 < r2 := Real.rpow_pos_of_pos zero_lt_two _
  have hr2_lt1 : r2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  set δ2 : ℝ := (2 : ℝ) ^ ((3 : ℝ) / 64) - 1
  have hδ2_pos : 0 < δ2 := sub_pos.mpr (Real.one_lt_rpow one_lt_two (by norm_num))
  set C_lin : ℝ := 1 + δ2⁻¹
  set C_bad : ℝ := 1 + (8 / 7 : ℝ) * C_lin * (1 - r2)⁻¹
  have hC_bad_ge1 : 1 ≤ C_bad := by
    have : 0 ≤ (8 / 7 : ℝ) * C_lin * (1 - r2)⁻¹ :=
      mul_nonneg (mul_nonneg (by norm_num) (by dsimp [C_lin]; positivity))
        (inv_nonneg.mpr (by linarith))
    dsimp [C_bad]; linarith
  set r3 : ℝ := (2 : ℝ) ^ (-(3 : ℝ) / 32)
  have hr3_pos : 0 < r3 := Real.rpow_pos_of_pos zero_lt_two _
  have hr3_lt1 : r3 < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  set C_unr : ℝ := (40 / 7 : ℝ) * (1 - r3)⁻¹
  have hC_unr_nn : 0 ≤ C_unr :=
    mul_nonneg (by norm_num) (inv_nonneg.mpr (by linarith))
  have hsum_35 : Summable fun p : ℕ => C_unr * (((p : ℝ) ^ ((35 : ℝ) / 32))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 35 / 32)).mul_left C_unr
  set S_35 : ℝ := ∑' p : ℕ, C_unr * (((p : ℝ) ^ ((35 : ℝ) / 32))⁻¹)
  set P₀ : ℕ := 2 * d.natAbs + 2
  set C_tot : ℝ := C_bad ^ (P₀ + 1) * Real.exp S_35
  refine summable_of_sum_range_le (c := C_tot) hg_nn fun K => ?_
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · simp; dsimp [C_tot]
    exact mul_nonneg (pow_nonneg (le_trans zero_le_one hC_bad_ge1) _) (Real.exp_pos _).le
  · set N : ℕ := K
    have hN1 : 1 ≤ N := hK_pos
    have hrange_sub : (Finset.range K).erase 0 ⊆ Finset.Icc 1 N := by
      intro m hm
      rcases Finset.mem_erase.mp hm with ⟨hm0, hmr⟩
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, le_of_lt (Finset.mem_range.mp hmr)⟩
    have hsum_le_Icc : ∑ M ∈ Finset.range K, g M ≤ ∑ M ∈ Finset.Icc 1 N, g M := by
      have h0_mem : (0 : ℕ) ∈ Finset.range K := Finset.mem_range.mpr hK_pos
      rw [← Finset.add_sum_erase _ _ h0_mem, hg0, zero_add]
      exact Finset.sum_le_sum_of_subset_of_nonneg hrange_sub fun _ _ _ => hg_nn _
    have hP : ∀ p ∈ primesUpTo N, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
    let f_loc : ℕ → ℕ → ℝ := fun p e =>
      (((p ^ e : ℕ) : ℝ) ^ ((29 : ℝ) / 32)) *
        (sigmaTilde d p e / (1 - 1 / ((p : ℝ) ^ 3)))
    have hIcc_le_smooth : ∑ M ∈ Finset.Icc 1 N, g M ≤
        ∑ M ∈ smoothSet (primesUpTo N) N, ∏ p ∈ primesUpTo N, f_loc p (M.factorization p) := by
      refine le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_smoothSet_primesUpTo N)
          fun _ _ _ => hg_nn _)
        (Finset.sum_le_sum fun M hM_sm => ?_)
      rcases (mem_smoothSet_iff hP N M).mp hM_sm with ⟨hM1, hM_sub, _⟩
      dsimp [g]
      rw [completedKDensity_eq_invZeta3_mul_prod d hP hM1 hM_sub]
      have hMr : (M : ℝ) ^ ((29 : ℝ) / 32) =
          ∏ p ∈ primesUpTo N, (((p ^ (M.factorization p) : ℕ) : ℝ) ^ ((29 : ℝ) / 32)) := by
        conv_lhs => rw [← prod_pow_factorization_of_primeFactors_subset hP hM1 hM_sub]
        push_cast
        rw [real_prod_rpow (primesUpTo N)
          (fun p => ((p : ℝ) ^ (M.factorization p)))
          (fun _ _ => by positivity) ((29 : ℝ) / 32)]
      rw [hMr, ← mul_assoc, mul_comm _ invZeta3, mul_assoc, ← Finset.prod_mul_distrib]
      have hprod_nn : 0 ≤ ∏ p ∈ primesUpTo N, f_loc p (M.factorization p) := by
        refine Finset.prod_nonneg fun p hp => ?_
        have hp_pr := hP p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
        have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 :=
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ zero_le_two hp2 3
        have hden : 0 < 1 - 1 / ((p : ℝ) ^ 3) := by
          have : 1 / ((p : ℝ) ^ 3) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hp3
          linarith
        dsimp [f_loc]
        exact mul_nonneg (by positivity) (div_nonneg (sigmaTilde_bounds d hp_pr _).1 hden.le)
      calc invZeta3 * ∏ p ∈ primesUpTo N, f_loc p (M.factorization p)
          ≤ 1 * ∏ p ∈ primesUpTo N, f_loc p (M.factorization p) :=
            mul_le_mul_of_nonneg_right tendsto_prod_one_sub_inv_cube.2.2 hprod_nn
        _ = ∏ p ∈ primesUpTo N, f_loc p (M.factorization p) := one_mul _
    rw [sum_smoothSet_prod_eq hP N f_loc] at hIcc_le_smooth
    let F_N : ℕ → ℝ := fun p => ∑ e ∈ Finset.range (N + 1), f_loc p e
    have hF_ge1 : ∀ p ∈ primesUpTo N, 1 ≤ F_N p := by
      intro p hp
      have hp_pr := hP p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 :=
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ zero_le_two hp2 3
      have hden : 0 < 1 - 1 / ((p : ℝ) ^ 3) := by
        have : 1 / ((p : ℝ) ^ 3) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hp3
        linarith
      have h0_mem : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
      dsimp [F_N]
      rw [← Finset.add_sum_erase _ _ h0_mem]
      have hf0 : f_loc p 0 = 1 := by
        change (((p ^ 0 : ℕ) : ℝ) ^ ((29 : ℝ) / 32)) *
          (sigmaTilde d p 0 / (1 - 1 / ((p : ℝ) ^ 3))) = 1
        rw [pow_zero, Nat.cast_one, Real.one_rpow, one_mul,
          sigmaTilde_zero, div_self hden.ne']
      rw [hf0]
      have hrest : 0 ≤ ∑ e ∈ (Finset.range (N + 1)).erase 0, f_loc p e :=
        Finset.sum_nonneg fun e _ =>
          mul_nonneg (by positivity) (div_nonneg (sigmaTilde_bounds d hp_pr e).1 hden.le)
      linarith
    have hF_bad : ∀ p ∈ primesUpTo N, F_N p ≤ C_bad := by
      intro p hp
      have hp_pr := hP p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_two hp2
      have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 :=
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ zero_le_two hp2 3
      have hden78 : (7 / 8 : ℝ) ≤ 1 - 1 / ((p : ℝ) ^ 3) := by
        have : 1 / ((p : ℝ) ^ 3) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hp3
        linarith
      dsimp [F_N]
      rw [Finset.sum_range_succ']
      have hf0 : f_loc p 0 = 1 := by
        change (((p ^ 0 : ℕ) : ℝ) ^ ((29 : ℝ) / 32)) *
          (sigmaTilde d p 0 / (1 - 1 / ((p : ℝ) ^ 3))) = 1
        rw [pow_zero, Nat.cast_one, Real.one_rpow, one_mul,
          sigmaTilde_zero, div_self (by linarith)]
      rw [hf0, add_comm]
      have hterm_bad : ∀ j : ℕ, f_loc p (j + 1) ≤ (8 / 7 : ℝ) * C_lin * r2 ^ (j + 1) := by
        intro j
        set e := j + 1
        have hsig := sigmaTilde_le_uniform d hp_pr e
        have hdiv : sigmaTilde d p e / (1 - 1 / ((p : ℝ) ^ 3)) ≤
            (8 / 7 : ℝ) * (((e : ℝ) + 1) / ((p : ℝ) ^ e)) := by
          calc sigmaTilde d p e / (1 - 1 / ((p : ℝ) ^ 3))
              ≤ (((e : ℝ) + 1) / ((p : ℝ) ^ e)) / (7 / 8 : ℝ) :=
                div_le_div₀ (by positivity) hsig (by norm_num) hden78
            _ = (8 / 7 : ℝ) * (((e : ℝ) + 1) / ((p : ℝ) ^ e)) := by ring
        have hbern : (e : ℝ) + 1 ≤ C_lin * (1 + δ2) ^ e := by
          have hb := bernoulli_one_add_mul_le hδ2_pos.le e
          have h1_le : 1 ≤ (1 + δ2) ^ e := one_le_pow₀ (by linarith)
          have hmul : ((e : ℝ) + 1) * δ2 ≤ (1 + δ2) * (1 + δ2) ^ e := by nlinarith
          have hdiv2 : (e : ℝ) + 1 ≤ ((1 + δ2) / δ2) * (1 + δ2) ^ e := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hδ2_pos]; linarith
          have hc : (1 + δ2) / δ2 = C_lin := by dsimp [C_lin]; field_simp [hδ2_pos.ne']; ring
          rwa [hc] at hdiv2
        have hpow_le : (((p ^ e : ℕ) : ℝ) ^ ((29 : ℝ) / 32)) / ((p : ℝ) ^ e) ≤ (r2 ^ 2) ^ e := by
          push_cast
          rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp_pos.le,
            div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos,
            show (e : ℝ) * ((29 : ℝ) / 32) + -(e : ℝ) = (-(3 : ℝ) / 32) * (e : ℝ) by ring]
          have hp_le2 : (p : ℝ) ^ ((-(3 : ℝ) / 32) * (e : ℝ)) ≤
              (2 : ℝ) ^ ((-(3 : ℝ) / 32) * (e : ℝ)) := by
            rw [Real.rpow_mul hp_pos.le, Real.rpow_mul zero_le_two]
            exact Real.rpow_le_rpow (by positivity)
              (Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (by norm_num)) (Nat.cast_nonneg e)
          refine le_trans hp_le2 (le_of_eq ?_)
          dsimp [r2]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast _ e, ← Real.rpow_mul zero_le_two]
          congr 1; ring
        have hr2_inv : (1 + δ2) * r2 = 1 := by
          dsimp [δ2, r2]; rw [add_sub_cancel, ← Real.rpow_add zero_lt_two]; norm_num
        dsimp [f_loc]
        calc (((p ^ e : ℕ) : ℝ) ^ ((29 : ℝ) / 32)) * (sigmaTilde d p e / (1 - 1 / ((p : ℝ) ^ 3)))
            ≤ (((p ^ e : ℕ) : ℝ) ^ ((29 : ℝ) / 32)) * ((8 / 7 : ℝ) * (((e : ℝ) + 1) / ((p : ℝ) ^ e))) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (8 / 7 : ℝ) * ((e : ℝ) + 1) * ((((p ^ e : ℕ) : ℝ) ^ ((29 : ℝ) / 32)) / ((p : ℝ) ^ e)) := by
              ring
          _ ≤ (8 / 7 : ℝ) * (C_lin * (1 + δ2) ^ e) * ((r2 ^ 2) ^ e) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hbern (by norm_num))
                hpow_le (by positivity) (by dsimp [C_lin]; positivity)
          _ = (8 / 7 : ℝ) * C_lin * (((1 + δ2) * r2) ^ e * r2 ^ e) := by ring
          _ = (8 / 7 : ℝ) * C_lin * r2 ^ e := by rw [hr2_inv, one_pow, one_mul]
      have hgeom2 : Summable fun j : ℕ => r2 ^ j :=
        summable_geometric_of_lt_one hr2_pos.le hr2_lt1
      have hsum_r2 : (∑ j ∈ Finset.range N, r2 ^ (j + 1)) ≤ (1 - r2)⁻¹ := by
        calc ∑ j ∈ Finset.range N, r2 ^ (j + 1)
            ≤ ∑ j ∈ Finset.range N, r2 ^ j :=
              Finset.sum_le_sum fun j _ => by
                rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr2_pos.le j) hr2_lt1.le
          _ ≤ ∑' j : ℕ, r2 ^ j := hgeom2.sum_le_tsum _ fun _ _ => pow_nonneg hr2_pos.le _
          _ = (1 - r2)⁻¹ := tsum_geometric_of_lt_one hr2_pos.le hr2_lt1
      have h87_nn : 0 ≤ (8 / 7 : ℝ) * C_lin :=
        mul_nonneg (by norm_num) (add_nonneg zero_le_one (inv_nonneg.mpr hδ2_pos.le))
      calc 1 + ∑ k ∈ Finset.range N, f_loc p (k + 1)
          ≤ 1 + ∑ k ∈ Finset.range N, ((8 / 7 : ℝ) * C_lin) * r2 ^ (k + 1) :=
            add_le_add le_rfl (Finset.sum_le_sum fun k _ => by
              have hk := hterm_bad k; linarith)
        _ = 1 + ((8 / 7 : ℝ) * C_lin) * ∑ k ∈ Finset.range N, r2 ^ (k + 1) := by
            rw [← Finset.mul_sum]
        _ ≤ 1 + ((8 / 7 : ℝ) * C_lin) * (1 - r2)⁻¹ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_r2 h87_nn)
        _ = C_bad := by ring
    have hF_unr : ∀ p ∈ primesUpTo N, P₀ < p →
        F_N p ≤ Real.exp (C_unr * (((p : ℝ) ^ ((35 : ℝ) / 32))⁻¹)) := by
      intro p hp hplarge
      have hp_pr := hP p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_two hp2
      have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 :=
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ zero_le_two hp2 3
      have hden78 : (7 / 8 : ℝ) ≤ 1 - 1 / ((p : ℝ) ^ 3) := by
        have : 1 / ((p : ℝ) ^ 3) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hp3
        linarith
      dsimp [F_N]
      rw [Finset.sum_range_succ']
      have hf0 : f_loc p 0 = 1 := by
        change (((p ^ 0 : ℕ) : ℝ) ^ ((29 : ℝ) / 32)) *
          (sigmaTilde d p 0 / (1 - 1 / ((p : ℝ) ^ 3))) = 1
        rw [pow_zero, Nat.cast_one, Real.one_rpow, one_mul,
          sigmaTilde_zero, div_self (by linarith)]
      rw [hf0, add_comm]
      have hterm_unr : ∀ j : ℕ,
          f_loc p (j + 1) ≤ ((40 / 7 : ℝ) * (((p : ℝ) ^ ((35 : ℝ) / 32))⁻¹)) * r3 ^ j := by
        intro j
        set e := j + 1
        have hsig := sigmaTilde_le_unramified hd hp_pr hplarge (Nat.succ_pos j)
        have hdiv : sigmaTilde d p e / (1 - 1 / ((p : ℝ) ^ 3)) ≤
            (40 / 7 : ℝ) / ((p : ℝ) ^ (e + 1)) := by
          calc sigmaTilde d p e / (1 - 1 / ((p : ℝ) ^ 3))
              ≤ (5 / ((p : ℝ) ^ (e + 1))) / (7 / 8 : ℝ) :=
                div_le_div₀ (by positivity) hsig (by norm_num) hden78
            _ = (40 / 7 : ℝ) / ((p : ℝ) ^ (e + 1)) := by ring
        have hpow_unr : (((p ^ e : ℕ) : ℝ) ^ ((29 : ℝ) / 32)) / ((p : ℝ) ^ (e + 1)) ≤
            (((p : ℝ) ^ ((35 : ℝ) / 32))⁻¹) * r3 ^ j := by
          push_cast
          rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp_pos.le,
            div_eq_mul_inv, ← Real.rpow_natCast (p : ℝ) (e + 1), ← Real.rpow_neg hp_pos.le,
            ← Real.rpow_add hp_pos]
          have hexp_split :
              (e : ℝ) * ((29 : ℝ) / 32) + -((e + 1 : ℕ) : ℝ) =
                -(35 : ℝ) / 32 + (-(3 : ℝ) / 32) * (j : ℝ) := by
            dsimp [e]; push_cast; ring
          rw [hexp_split, Real.rpow_add hp_pos,
            show -(35 : ℝ) / 32 = -((35 : ℝ) / 32) by ring, Real.rpow_neg hp_pos.le]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Real.rpow_mul hp_pos.le, Real.rpow_natCast]
          have hp_r3 : (p : ℝ) ^ (-(3 : ℝ) / 32) ≤ r3 :=
            Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (by norm_num)
          exact pow_le_pow_left₀ (by positivity) hp_r3 j
        dsimp [f_loc]
        calc (((p ^ e : ℕ) : ℝ) ^ ((29 : ℝ) / 32)) * (sigmaTilde d p e / (1 - 1 / ((p : ℝ) ^ 3)))
            ≤ (((p ^ e : ℕ) : ℝ) ^ ((29 : ℝ) / 32)) * ((40 / 7 : ℝ) / ((p : ℝ) ^ (e + 1))) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (40 / 7 : ℝ) * ((((p ^ e : ℕ) : ℝ) ^ ((29 : ℝ) / 32)) / ((p : ℝ) ^ (e + 1))) := by
              ring
          _ ≤ (40 / 7 : ℝ) * ((((p : ℝ) ^ ((35 : ℝ) / 32))⁻¹) * r3 ^ j) :=
              mul_le_mul_of_nonneg_left hpow_unr (by norm_num)
          _ = ((40 / 7 : ℝ) * (((p : ℝ) ^ ((35 : ℝ) / 32))⁻¹)) * r3 ^ j := by ring
      have hgeom3 : Summable fun j : ℕ => r3 ^ j :=
        summable_geometric_of_lt_one hr3_pos.le hr3_lt1
      have hsum_r3 : (∑ j ∈ Finset.range N, r3 ^ j) ≤ (1 - r3)⁻¹ :=
        le_trans (hgeom3.sum_le_tsum _ fun _ _ => pow_nonneg hr3_pos.le _)
          (le_of_eq (tsum_geometric_of_lt_one hr3_pos.le hr3_lt1))
      have h40_nn : 0 ≤ (40 / 7 : ℝ) * (((p : ℝ) ^ ((35 : ℝ) / 32))⁻¹) :=
        mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.rpow_nonneg hp_pos.le _))
      calc 1 + ∑ j ∈ Finset.range N, f_loc p (j + 1)
          ≤ 1 + ∑ j ∈ Finset.range N, ((40 / 7 : ℝ) * (((p : ℝ) ^ ((35 : ℝ) / 32))⁻¹)) * r3 ^ j :=
            add_le_add le_rfl (Finset.sum_le_sum fun j _ => hterm_unr j)
        _ = 1 + ((40 / 7 : ℝ) * (((p : ℝ) ^ ((35 : ℝ) / 32))⁻¹)) * ∑ j ∈ Finset.range N, r3 ^ j := by
            rw [← Finset.mul_sum]
        _ ≤ 1 + ((40 / 7 : ℝ) * (((p : ℝ) ^ ((35 : ℝ) / 32))⁻¹)) * (1 - r3)⁻¹ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_r3 h40_nn)
        _ = (C_unr * (((p : ℝ) ^ ((35 : ℝ) / 32))⁻¹)) + 1 := by dsimp [C_unr]; ring
        _ ≤ Real.exp (C_unr * (((p : ℝ) ^ ((35 : ℝ) / 32))⁻¹)) := Real.add_one_le_exp _
    set S_bad := (primesUpTo N).filter (· ≤ P₀)
    set S_unr := (primesUpTo N).filter (fun p => ¬ (p ≤ P₀))
    have hsplit_prod :
        (∏ p ∈ primesUpTo N, F_N p) = (∏ p ∈ S_bad, F_N p) * (∏ p ∈ S_unr, F_N p) := by
      dsimp [S_bad, S_unr]
      exact (Finset.prod_filter_mul_prod_filter_not (primesUpTo N) (· ≤ P₀) F_N).symm
    have hbad_prod_le : (∏ p ∈ S_bad, F_N p) ≤ C_bad ^ (P₀ + 1) := by
      have hsub_bad : S_bad ⊆ Finset.range (P₀ + 1) := by
        intro p hp
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
      have hcard_bad : #S_bad ≤ P₀ + 1 :=
        le_trans (Finset.card_le_card hsub_bad) (le_of_eq (Finset.card_range (P₀ + 1)))
      calc ∏ p ∈ S_bad, F_N p
          ≤ ∏ _p ∈ S_bad, C_bad :=
            real_prod_le_prod S_bad F_N (fun _ => C_bad)
              (fun p hp => le_trans zero_le_one (hF_ge1 p (Finset.mem_filter.mp hp).1))
              (fun p hp => hF_bad p (Finset.mem_filter.mp hp).1)
        _ = C_bad ^ (#S_bad) := Finset.prod_const C_bad
        _ ≤ C_bad ^ (P₀ + 1) := pow_le_pow_right₀ hC_bad_ge1 hcard_bad
    have hunr_prod_le : (∏ p ∈ S_unr, F_N p) ≤ Real.exp S_35 := by
      calc ∏ p ∈ S_unr, F_N p
          ≤ ∏ p ∈ S_unr, Real.exp (C_unr * (((p : ℝ) ^ ((35 : ℝ) / 32))⁻¹)) :=
            real_prod_le_prod S_unr F_N _
              (fun p hp => le_trans zero_le_one (hF_ge1 p (Finset.mem_filter.mp hp).1))
              (fun p hp => by
                rcases Finset.mem_filter.mp hp with ⟨hpN, hgt⟩
                exact hF_unr p hpN (lt_of_not_ge hgt))
        _ = Real.exp (∑ p ∈ S_unr, C_unr * (((p : ℝ) ^ ((35 : ℝ) / 32))⁻¹)) :=
            (Real.exp_sum S_unr _).symm
        _ ≤ Real.exp S_35 :=
            Real.exp_le_exp.mpr
              (hsum_35.sum_le_tsum S_unr fun _ _ => mul_nonneg hC_unr_nn (by positivity))
    calc ∑ M ∈ Finset.range K, g M
        ≤ ∑ M ∈ Finset.Icc 1 N, g M := hsum_le_Icc
      _ ≤ ∏ p ∈ primesUpTo N, F_N p := hIcc_le_smooth
      _ = (∏ p ∈ S_bad, F_N p) * (∏ p ∈ S_unr, F_N p) := hsplit_prod
      _ ≤ C_bad ^ (P₀ + 1) * Real.exp S_35 :=
          mul_le_mul hbad_prod_le hunr_prod_le
            (Finset.prod_nonneg fun p hp =>
              le_trans zero_le_one (hF_ge1 p (Finset.mem_filter.mp hp).1))
            (pow_nonneg (le_trans zero_le_one hC_bad_ge1) _)

/-- Nonnegative `(G, h)` majorant `(G h)^{7/8} · completedKDensity d (G * h)` on `ℕ × ℕ`. -/
private def wGH (d : ℤ) (p : ℕ × ℕ) : ℝ :=
  if 1 ≤ p.1 ∧ 1 ≤ p.2 then
    (((p.1 * p.2 : ℕ) : ℝ) ^ ((7 : ℝ) / 8)) * completedKDensity d (p.1 * p.2)
  else 0

/-- Signed `(G, h)` series term `G^{3/4} μ(h) · completedKDensity d (G * h)` on `ℕ × ℕ`. -/
def termGH (d : ℤ) (p : ℕ × ℕ) : ℝ :=
  (p.1 : ℝ) ^ ((3 : ℝ) / 4) * (μ p.2 : ℝ) * completedKDensity d (p.1 * p.2)

private lemma wGH_nonneg (d : ℤ) (p : ℕ × ℕ) : 0 ≤ wGH d p := by
  unfold wGH
  split_ifs
  · exact mul_nonneg (by positivity) (completedKDensity_nonneg d _)
  · exact le_rfl

private lemma summable_wGH {d : ℤ} (hd : d ≠ 0) : Summable (wGH d) := by
  obtain ⟨C_div, hCdiv_ge1, hdiv_bd⟩ :=
    TruthMines.Core.NumberTheory.Sieve.card_divisors_le_rpow (by norm_num : (0 : ℝ) < 1 / 32)
  have hM_sum := (summable_rpow_completedKDensity hd).mul_left C_div
  set C_ub : ℝ := ∑' M : ℕ, C_div * ((M : ℝ) ^ ((29 : ℝ) / 32) * completedKDensity d M)
  refine summable_of_sum_le (c := C_ub) (wGH_nonneg d) fun u => ?_
  set uPos := u.filter fun p : ℕ × ℕ => 1 ≤ p.1 ∧ 1 ≤ p.2
  have hsum_u : ∑ p ∈ u, wGH d p =
      ∑ p ∈ uPos, (((p.1 * p.2 : ℕ) : ℝ) ^ ((7 : ℝ) / 8)) * completedKDensity d (p.1 * p.2) := by
    dsimp [uPos]
    unfold wGH
    rw [Finset.sum_ite]
    simp
  rw [hsum_u]
  set Ms : Finset ℕ := uPos.image fun p => p.1 * p.2
  let Sig : Finset (Σ _M : ℕ, ℕ) := Ms.sigma fun M => M.divisors
  let ψ : ℕ × ℕ → (Σ _M : ℕ, ℕ) := fun p => ⟨p.1 * p.2, p.1⟩
  have hinj_ψ : Set.InjOn ψ (uPos : Set (ℕ × ℕ)) := by
    rintro ⟨G₁, h₁⟩ hp₁ ⟨G₂, h₂⟩ hp₂ heq
    rcases (Finset.mem_filter.mp hp₁).2 with ⟨hG₁, _⟩
    dsimp [ψ] at heq
    have hM_eq : G₁ * h₁ = G₂ * h₂ := congrArg Sigma.fst heq
    have hG_eq : G₁ = G₂ := congrArg (fun s : Σ _ : ℕ, ℕ => s.2) heq
    subst hG_eq
    exact Prod.ext rfl (Nat.mul_left_cancel hG₁ hM_eq)
  have hmaps_ψ : ∀ p ∈ uPos, ψ p ∈ Sig := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hG1, hh1⟩
    have hM_ne : p.1 * p.2 ≠ 0 := (Nat.mul_pos hG1 hh1).ne'
    dsimp [Sig, ψ]
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩,
       Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, hM_ne⟩⟩
  let wtSig : (Σ _M : ℕ, ℕ) → ℝ := fun s =>
    ((s.1 : ℝ) ^ ((7 : ℝ) / 8)) * completedKDensity d s.1
  calc ∑ p ∈ uPos, (((p.1 * p.2 : ℕ) : ℝ) ^ ((7 : ℝ) / 8)) * completedKDensity d (p.1 * p.2)
      = ∑ p ∈ uPos, wtSig (ψ p) := rfl
    _ = ∑ s ∈ uPos.image ψ, wtSig s := (Finset.sum_image hinj_ψ).symm
    _ ≤ ∑ s ∈ Sig, wtSig s :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmaps_ψ)
          (fun _ _ _ => mul_nonneg (by positivity) (completedKDensity_nonneg d _))
    _ = ∑ M ∈ Ms, (#(M.divisors) : ℝ) * (((M : ℝ) ^ ((7 : ℝ) / 8)) * completedKDensity d M) := by
        dsimp [Sig]
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun M _ => ?_
        dsimp only [wtSig]
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ M ∈ Ms, C_div * ((M : ℝ) ^ ((29 : ℝ) / 32) * completedKDensity d M) := by
        refine Finset.sum_le_sum fun M hM_mem => ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hM_mem
        rcases (Finset.mem_filter.mp hp).2 with ⟨hG1, hh1⟩
        have hM1 : 1 ≤ p.1 * p.2 := Nat.mul_pos hG1 hh1
        have hM_pos : (0 : ℝ) < ((p.1 * p.2 : ℕ) : ℝ) := Nat.cast_pos.mpr hM1
        have hd_le := hdiv_bd (p.1 * p.2) hM1
        calc (#((p.1 * p.2).divisors) : ℝ) *
                ((((p.1 * p.2 : ℕ) : ℝ) ^ ((7 : ℝ) / 8)) * completedKDensity d (p.1 * p.2))
            ≤ (C_div * (((p.1 * p.2 : ℕ) : ℝ) ^ ((1 : ℝ) / 32))) *
                ((((p.1 * p.2 : ℕ) : ℝ) ^ ((7 : ℝ) / 8)) * completedKDensity d (p.1 * p.2)) :=
              mul_le_mul_of_nonneg_right hd_le
                (mul_nonneg (by positivity) (completedKDensity_nonneg d _))
          _ = C_div * (((((p.1 * p.2 : ℕ) : ℝ) ^ ((1 : ℝ) / 32)) *
                (((p.1 * p.2 : ℕ) : ℝ) ^ ((7 : ℝ) / 8))) * completedKDensity d (p.1 * p.2)) := by
              ring
          _ = C_div * ((((p.1 * p.2 : ℕ) : ℝ) ^ ((29 : ℝ) / 32)) *
                completedKDensity d (p.1 * p.2)) := by
              rw [← Real.rpow_add hM_pos]
              congr 3; norm_num
    _ ≤ C_ub :=
        hM_sum.sum_le_tsum Ms fun _ _ =>
          mul_nonneg (by linarith) (mul_nonneg (by positivity) (completedKDensity_nonneg d _))

private lemma abs_termGH_le_wGH (d : ℤ) (p : ℕ × ℕ) :
    |termGH d p| ≤ wGH d p := by
  rcases p with ⟨G, h⟩
  rcases Nat.eq_zero_or_pos G with rfl | hG1
  · unfold termGH wGH
    rw [Nat.cast_zero, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0),
      zero_mul, zero_mul, abs_zero]
    simp
  · rcases Nat.eq_zero_or_pos h with rfl | hh1
    · unfold termGH wGH
      simp
    · unfold termGH wGH
      have hcond : 1 ≤ G ∧ 1 ≤ h := ⟨hG1, hh1⟩
      simp only [hcond, and_self, ↓reduceIte]
      have hmu : |(μ h : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := h)
      have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG1
      have hle_Gh : (G : ℝ) ≤ ((G * h : ℕ) : ℝ) :=
        by exact_mod_cast Nat.le_mul_of_pos_right G hh1
      have hGh_ge1 : (1 : ℝ) ≤ ((G * h : ℕ) : ℝ) := le_trans hG_ge1 hle_Gh
      have hrpow_le : (G : ℝ) ^ ((3 : ℝ) / 4) ≤ ((G * h : ℕ) : ℝ) ^ ((7 : ℝ) / 8) :=
        calc (G : ℝ) ^ ((3 : ℝ) / 4)
            ≤ ((G * h : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
              Real.rpow_le_rpow (by positivity) hle_Gh (by norm_num)
          _ ≤ ((G * h : ℕ) : ℝ) ^ ((7 : ℝ) / 8) :=
              Real.rpow_le_rpow_of_exponent_le hGh_ge1 (by norm_num)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (completedKDensity_nonneg d _)]
      calc (G : ℝ) ^ ((3 : ℝ) / 4) * |(μ h : ℝ)| * completedKDensity d (G * h)
          ≤ (((G * h : ℕ) : ℝ) ^ ((7 : ℝ) / 8) * 1) * completedKDensity d (G * h) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hrpow_le hmu (abs_nonneg _) (by positivity))
              (completedKDensity_nonneg d _)
        _ = ((G * h : ℕ) : ℝ) ^ ((7 : ℝ) / 8) * completedKDensity d (G * h) := by ring

private lemma abs_sum_termGH_sub_tsum_le {d : ℤ} (hd : d ≠ 0)
    {F : Finset (ℕ × ℕ)} {ε : ℝ} (hε : 0 ≤ ε)
    (hout : ∀ G h : ℕ, 1 ≤ G → 1 ≤ h → Squarefree h → (G, h) ∉ F →
      (G : ℝ) ^ (-(1 : ℝ) / 8) * (h : ℝ) ^ (-(7 : ℝ) / 8) ≤ ε) :
    |(∑ p ∈ F, termGH d p) - ∑' p : ℕ × ℕ, termGH d p| ≤
      (∑' p : ℕ × ℕ, wGH d p) * ε := by
  have hw_sum : Summable (wGH d) := summable_wGH hd
  have ht_abs : Summable fun p : ℕ × ℕ => |termGH d p| :=
    hw_sum.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_termGH_le_wGH d)
  have ht_sum : Summable (termGH d) := ht_abs.of_abs
  let tOut : ℕ × ℕ → ℝ := fun p => if p ∈ F then 0 else termGH d p
  have htIn_sum : Summable fun p : ℕ × ℕ => if p ∈ F then termGH d p else 0 :=
    summable_of_ne_finset_zero (s := F)
      (fun p hp => ite_eq_right_iff.mpr fun h => (hp h).elim)
  have htOut_abs : Summable fun p : ℕ × ℕ => |tOut p| :=
    ht_abs.of_nonneg_of_le (fun _ => abs_nonneg _) fun p => by
      dsimp [tOut]; by_cases hp : p ∈ F <;> simp [hp]
  have hsplit : ∀ p : ℕ × ℕ, termGH d p = (if p ∈ F then termGH d p else 0) + tOut p := fun p => by
    dsimp [tOut]; by_cases hp : p ∈ F <;> simp [hp]
  have htsum_in : (∑' p : ℕ × ℕ, if p ∈ F then termGH d p else 0) = ∑ p ∈ F, termGH d p := by
    rw [tsum_eq_sum (s := F) (fun p hp => ite_eq_right_iff.mpr fun h => (hp h).elim)]
    exact Finset.sum_congr rfl fun p hp => ite_eq_left_iff.mpr fun h => (h hp).elim
  have htsum_eq : (∑' p : ℕ × ℕ, termGH d p) = (∑ p ∈ F, termGH d p) + ∑' p : ℕ × ℕ, tOut p := by
    rw [tsum_congr hsplit, Summable.tsum_add htIn_sum htOut_abs.of_abs, htsum_in]
  have hdiff : (∑ p ∈ F, termGH d p) - ∑' p : ℕ × ℕ, termGH d p = -(∑' p : ℕ × ℕ, tOut p) := by
    linarith [htsum_eq]
  rw [hdiff, abs_neg]
  have hnorm_le : |∑' p : ℕ × ℕ, tOut p| ≤ ∑' p : ℕ × ℕ, |tOut p| := by
    have := norm_tsum_le_tsum_norm (f := tOut) (by simpa only [Real.norm_eq_abs] using htOut_abs)
    simpa only [Real.norm_eq_abs] using this
  have hpt_le : ∀ p : ℕ × ℕ, |tOut p| ≤ wGH d p * ε := by
    rintro ⟨G, h⟩
    dsimp [tOut]
    by_cases hm : (G, h) ∈ F
    · simp only [hm, ↓reduceIte, abs_zero]
      exact mul_nonneg (wGH_nonneg d _) hε
    · simp only [hm, ↓reduceIte]
      rcases Nat.eq_zero_or_pos G with rfl | hG1
      · unfold termGH
        rw [Nat.cast_zero, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0),
          zero_mul, zero_mul, abs_zero]
        exact mul_nonneg (wGH_nonneg d _) hε
      · rcases Nat.eq_zero_or_pos h with rfl | hh1
        · unfold termGH; simp; exact mul_nonneg (wGH_nonneg d _) hε
        · by_cases hsf : Squarefree h
          · have hG_pos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG1
            have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
            have hmu : |(μ h : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := h)
            have hw_eq : wGH d (G, h) =
                ((G : ℝ) ^ ((7 : ℝ) / 8)) * ((h : ℝ) ^ ((7 : ℝ) / 8)) *
                  completedKDensity d (G * h) := by
              unfold wGH
              have hc : 1 ≤ G ∧ 1 ≤ h := ⟨hG1, hh1⟩
              simp only [hc, and_self, ↓reduceIte, Nat.cast_mul,
                Real.mul_rpow hG_pos.le hh_pos.le, mul_assoc]
            have hG34_eq : (G : ℝ) ^ ((3 : ℝ) / 4) =
                ((G : ℝ) ^ ((7 : ℝ) / 8)) * ((h : ℝ) ^ ((7 : ℝ) / 8)) *
                  ((G : ℝ) ^ (-(1 : ℝ) / 8) * (h : ℝ) ^ (-(7 : ℝ) / 8)) := by
              calc (G : ℝ) ^ ((3 : ℝ) / 4)
                  = ((G : ℝ) ^ ((7 : ℝ) / 8) * (G : ℝ) ^ (-(1 : ℝ) / 8)) *
                      ((h : ℝ) ^ ((7 : ℝ) / 8) * (h : ℝ) ^ (-(7 : ℝ) / 8)) := by
                    rw [← Real.rpow_add hG_pos, ← Real.rpow_add hh_pos]
                    norm_num
                _ = _ := by ring
            unfold termGH
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity),
              abs_of_nonneg (completedKDensity_nonneg d _)]
            calc (G : ℝ) ^ ((3 : ℝ) / 4) * |(μ h : ℝ)| * completedKDensity d (G * h)
                ≤ (G : ℝ) ^ ((3 : ℝ) / 4) * 1 * completedKDensity d (G * h) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hmu (by positivity))
                    (completedKDensity_nonneg d _)
              _ = (((G : ℝ) ^ ((7 : ℝ) / 8)) * ((h : ℝ) ^ ((7 : ℝ) / 8)) *
                    completedKDensity d (G * h)) *
                    ((G : ℝ) ^ (-(1 : ℝ) / 8) * (h : ℝ) ^ (-(7 : ℝ) / 8)) := by
                  rw [hG34_eq]; ring
              _ = wGH d (G, h) * ((G : ℝ) ^ (-(1 : ℝ) / 8) * (h : ℝ) ^ (-(7 : ℝ) / 8)) := by
                  rw [hw_eq]
              _ ≤ wGH d (G, h) * ε :=
                  mul_le_mul_of_nonneg_left (hout G h hG1 hh1 hsf hm) (wGH_nonneg d _)
          · unfold termGH
            rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
            simp
            exact mul_nonneg (wGH_nonneg d _) hε
  calc |∑' p : ℕ × ℕ, tOut p|
      ≤ ∑' p : ℕ × ℕ, |tOut p| := hnorm_le
    _ ≤ ∑' p : ℕ × ℕ, wGH d p * ε :=
        Summable.tsum_le_tsum hpt_le htOut_abs (hw_sum.mul_right ε)
    _ = (∑' p : ℕ × ℕ, wGH d p) * ε := tsum_mul_right

private lemma one_sub_sum_le_prod_and_le_one {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1) :
    1 - ∑ i ∈ s, (1 - r i) ≤ ∏ i ∈ s, r i ∧ ∏ i ∈ s, r i ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    have ha_b := hr a (Finset.mem_cons_self a s')
    obtain ⟨hlo', hhi'⟩ := ih fun i hi => hr i (Finset.mem_cons_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s', r i :=
      Finset.prod_nonneg fun i hi => (hr i (Finset.mem_cons_of_mem hi)).1
    rw [Finset.prod_cons, Finset.sum_cons]
    refine ⟨?_, by nlinarith [ha_b.1, ha_b.2, hprod_nn, hhi']⟩
    have h1 : 0 ≤ (1 - r a) * (1 - ∏ i ∈ s', r i) :=
      mul_nonneg (by linarith [ha_b.2]) (by linarith)
    have h2 : 1 - ((1 - r a) + (1 - ∏ i ∈ s', r i)) ≤ r a * ∏ i ∈ s', r i := by nlinarith
    linarith

private lemma moebius_eq_prod_primes_of_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∀ {h : ℕ}, h ∈ (∏ p ∈ S, p).divisors →
      (μ h : ℝ) = ∏ p ∈ S, (if decide (p ∣ h) then (-1 : ℝ) else 1) := by
  induction S using Finset.cons_induction with
  | empty =>
    intro h hh
    simp only [Finset.prod_empty, Nat.divisors_one, Finset.mem_singleton] at hh ⊢
    subst hh; simp
  | cons p0 S' hp0_not ih =>
    intro h hh
    have hp0 : p0.Prime := hS p0 (Finset.mem_cons_self p0 S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    set R' := ∏ q ∈ S', q
    have hR'_pos : 1 ≤ R' := Finset.prod_pos fun q hq => (hS' q hq).pos
    have hp0_not_R' : ¬ (p0 ∣ R') := not_dvd_prod_primes_of_notMem hS' hp0 hp0_not
    rw [Finset.prod_cons] at hh
    rcases Nat.mem_divisors.mp hh with ⟨hh_dvd, _⟩
    by_cases hph : p0 ∣ h
    · rcases hph with ⟨h', rfl⟩
      have hh'_dvd : h' ∣ R' := (Nat.mul_dvd_mul_iff_left hp0.pos).mp hh_dvd
      have hh'_mem : h' ∈ R'.divisors := Nat.mem_divisors.mpr ⟨hh'_dvd, by omega⟩
      have hp0_nh' : ¬ (p0 ∣ h') := fun hd => hp0_not_R' (dvd_trans hd hh'_dvd)
      have hcop : Nat.Coprime p0 h' := hp0.coprime_iff_not_dvd.mpr hp0_nh'
      have hmu_mul : (μ (p0 * h') : ℝ) = -(μ h' : ℝ) := by
        have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
        rw [ArithmeticFunction.moebius_apply_prime hp0] at hm
        have hc : ((μ (p0 * h') : ℤ) : ℝ) = ((-1 * μ h' : ℤ) : ℝ) := congrArg Int.cast hm
        push_cast at hc; linarith
      rw [hmu_mul, ih hS' hh'_mem, Finset.prod_cons, decide_eq_true (dvd_mul_right p0 h')]
      simp only [↓reduceIte, neg_one_mul, neg_inj]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq_pr : q.Prime := hS' q hq
      have hqp0 : q ≠ p0 := fun heq => hp0_not (heq ▸ hq)
      have hcop_qp0 : Nat.Coprime q p0 :=
        hq_pr.coprime_iff_not_dvd.mpr fun hd =>
          hqp0 ((Nat.dvd_prime hp0).mp hd |>.resolve_left hq_pr.ne_one)
      have hd_iff : (q ∣ p0 * h') ↔ (q ∣ h') := hcop_qp0.dvd_mul_left
      by_cases hqh' : q ∣ h'
      · rw [decide_eq_true hqh', decide_eq_true (hd_iff.mpr hqh')]
      · rw [decide_eq_false hqh', decide_eq_false (fun hd => hqh' (hd_iff.mp hd))]
    · have hcx : Nat.Coprime h p0 := (hp0.coprime_iff_not_dvd.mpr hph).symm
      have hh_dvd_R' : h ∣ R' := hcx.dvd_of_dvd_mul_left hh_dvd
      have hh_mem : h ∈ R'.divisors := Nat.mem_divisors.mpr ⟨hh_dvd_R', by omega⟩
      rw [ih hS' hh_mem, Finset.prod_cons, decide_eq_false hph]
      simp

/-- **Adelic completion identity**:
The completed double series `∑' (G, h) : ℕ × ℕ, G^{3/4} μ(h) · completedKDensity d (G * h)`
equals `eulerProductAdic d` for every `d ≠ 0`. -/
lemma tsum_termGH_eq_eulerProductAdic {d : ℤ} (hd : d ≠ 0) :
    (∑' p : ℕ × ℕ, termGH d p) = eulerProductAdic d := by
  let F : ℕ → Finset (ℕ × ℕ) := fun N =>
    smoothSet (primesUpTo N) N ×ˢ (∏ p ∈ primesUpTo N, p).divisors
  have hP : ∀ N : ℕ, ∀ p ∈ primesUpTo N, p.Prime :=
    fun _ _ hp => (Finset.mem_filter.mp hp).2
  -- 1. Finite algebraic identity on F N for every N ≥ 1
  have hfin_eq : ∀ N : ℕ,
      (∑ p ∈ F N, termGH d p) =
        (invZeta3 / ∏ p ∈ primesUpTo N, (1 - 1 / ((p : ℝ) ^ 3))) *
          ∏ p ∈ primesUpTo N,
            (∑ e ∈ Finset.range (N + 1),
              (((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) * padicShellDensity d p e) := by
    intro N
    dsimp [F]
    rw [Finset.sum_product]
    have hinner_G : ∀ G ∈ smoothSet (primesUpTo N) N,
        (∑ h ∈ (∏ p ∈ primesUpTo N, p).divisors, termGH d (G, h)) =
          invZeta3 * ∏ p ∈ primesUpTo N,
            ((((p ^ (G.factorization p) : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) *
              padicShellDensity d p (G.factorization p) / (1 - 1 / ((p : ℝ) ^ 3))) := by
      intro G hG_sm
      rcases (mem_smoothSet_iff (hP N) N G).mp hG_sm with ⟨hG1, hG_sub, _⟩
      have hGr : (G : ℝ) ^ ((3 : ℝ) / 4) =
          ∏ p ∈ primesUpTo N, (((p ^ (G.factorization p) : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by
        conv_lhs => rw [← prod_pow_factorization_of_primeFactors_subset (hP N) hG1 hG_sub]
        push_cast
        rw [real_prod_rpow (primesUpTo N)
          (fun p => ((p : ℝ) ^ (G.factorization p)))
          (fun _ _ => by positivity) ((3 : ℝ) / 4)]
      have hterm_h : ∀ h ∈ (∏ p ∈ primesUpTo N, p).divisors,
          (μ h : ℝ) * completedKDensity d (G * h) =
            invZeta3 * ∏ p ∈ primesUpTo N,
              ((if decide (p ∣ h) then
                  -sigmaTilde d p (G.factorization p + 1)
                else
                  sigmaTilde d p (G.factorization p)) / (1 - 1 / ((p : ℝ) ^ 3))) := by
        intro h hh_div
        rcases Nat.mem_divisors.mp hh_div with ⟨hh_dvd, hprod_ne⟩
        have hh1 : 1 ≤ h := Nat.pos_of_dvd_of_pos hh_dvd (Nat.pos_of_ne_zero hprod_ne)
        have hGh1 : 1 ≤ G * h := Nat.mul_pos hG1 hh1
        have hGh_sub : (G * h).primeFactors ⊆ primesUpTo N := by
          intro p hp
          obtain ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
          rcases hp_pr.dvd_mul.mp hp_dvd with hpG | hph
          · exact hG_sub (Nat.mem_primeFactors.mpr ⟨hp_pr, hpG, by omega⟩)
          · have hp_prod : p ∣ ∏ q ∈ primesUpTo N, q := dvd_trans hph hh_dvd
            rw [Prime.dvd_finsetProd_iff hp_pr.prime] at hp_prod
            obtain ⟨q, hq_PN, hp_q⟩ := hp_prod
            have heq : p = q := (Nat.dvd_prime (hP N q hq_PN)).mp hp_q
              |>.resolve_left hp_pr.ne_one
            rwa [heq]
        rw [completedKDensity_eq_invZeta3_mul_prod d (hP N) hGh1 hGh_sub,
          moebius_eq_prod_primes_of_dvd (hP N) hh_div,
          ← mul_assoc, mul_comm _ invZeta3, mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp_pr := hP N p hp
        have hfac_h : h.factorization p = if decide (p ∣ h) then 1 else 0 := by
          by_cases hph : p ∣ h
          · rw [decide_eq_true hph]
            simp only [↓reduceIte]
            rcases hph with ⟨h', rfl⟩
            have hp_not_h' : ¬ (p ∣ h') := by
              intro hph'
              have hp2_dvd : p * p ∣ ∏ q ∈ primesUpTo N, q :=
                dvd_trans (Nat.mul_dvd_mul_left p hph') hh_dvd
              have hp_not_erase : ¬ (p ∣ ∏ q ∈ (primesUpTo N).erase p, q) :=
                not_dvd_prod_primes_of_notMem
                  (fun q hq => hP N q (Finset.mem_of_mem_erase hq)) hp_pr
                  (Finset.notMem_erase p _)
              rw [← Finset.mul_prod_erase (primesUpTo N) (fun q => q) hp] at hp2_dvd
              exact hp_not_erase ((Nat.mul_dvd_mul_iff_left hp_pr.pos).mp hp2_dvd)
            have hh'_ne : h' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hh1; omega
            rw [Nat.factorization_mul hp_pr.ne_zero hh'_ne, Finsupp.add_apply,
              hp_pr.factorization_self, Nat.factorization_eq_zero_of_not_dvd hp_not_h', add_zero]
          · rw [decide_eq_false hph, Nat.factorization_eq_zero_of_not_dvd hph]; simp
        have hfac_Gh : (G * h).factorization p =
            G.factorization p + (if decide (p ∣ h) then 1 else 0) := by
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hfac_h]
        rw [hfac_Gh]
        by_cases hph : p ∣ h
        · rw [decide_eq_true hph]; simp only [↓reduceIte]; ring
        · rw [decide_eq_false hph]; simp
      have hfactor_G :
          (∑ h ∈ (∏ p ∈ primesUpTo N, p).divisors, termGH d (G, h)) =
            (G : ℝ) ^ ((3 : ℝ) / 4) *
              ∑ h ∈ (∏ p ∈ primesUpTo N, p).divisors, (μ h : ℝ) * completedKDensity d (G * h) := by
        unfold termGH
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hfactor_G]
      let f_h : ℕ → Bool → ℝ := fun p b =>
        (if b then -sigmaTilde d p (G.factorization p + 1)
          else sigmaTilde d p (G.factorization p)) / (1 - 1 / ((p : ℝ) ^ 3))
      have hsum_h :
          (∑ h ∈ (∏ p ∈ primesUpTo N, p).divisors, (μ h : ℝ) * completedKDensity d (G * h)) =
            invZeta3 * ∏ p ∈ primesUpTo N,
              (padicShellDensity d p (G.factorization p) / (1 - 1 / ((p : ℝ) ^ 3))) := by
        calc ∑ h ∈ (∏ p ∈ primesUpTo N, p).divisors, (μ h : ℝ) * completedKDensity d (G * h)
            = ∑ h ∈ (∏ p ∈ primesUpTo N, p).divisors,
                invZeta3 * ∏ p ∈ primesUpTo N, f_h p (decide (p ∣ h)) :=
              Finset.sum_congr rfl fun h hh => hterm_h h hh
          _ = invZeta3 * ∑ h ∈ (∏ p ∈ primesUpTo N, p).divisors,
                ∏ p ∈ primesUpTo N, f_h p (decide (p ∣ h)) := (Finset.mul_sum _ _ _).symm
          _ = invZeta3 * ∏ p ∈ primesUpTo N, (f_h p false + f_h p true) := by
              rw [sum_divisors_prod_primes (hP N) f_h]
          _ = invZeta3 * ∏ p ∈ primesUpTo N,
                (padicShellDensity d p (G.factorization p) / (1 - 1 / ((p : ℝ) ^ 3))) := by
              congr 1
              refine Finset.prod_congr rfl fun p _ => ?_
              dsimp [f_h]
              rw [← add_div, ← sub_eq_add_neg, sigmaTilde_sub_succ]
      rw [hsum_h, hGr, ← mul_assoc, mul_comm _ invZeta3, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm
    rw [Finset.sum_congr rfl hinner_G, ← Finset.mul_sum,
      sum_smoothSet_prod_eq (hP N) N
        (fun p e => (((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) *
          padicShellDensity d p e / (1 - 1 / ((p : ℝ) ^ 3)))]
    have hsum_div :
        (∏ p ∈ primesUpTo N,
          ∑ e ∈ Finset.range (N + 1),
            ((((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) * padicShellDensity d p e /
              (1 - 1 / ((p : ℝ) ^ 3)))) =
        (∏ p ∈ primesUpTo N,
          (∑ e ∈ Finset.range (N + 1),
            (((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) * padicShellDensity d p e)) /
          (∏ p ∈ primesUpTo N, (1 - 1 / ((p : ℝ) ^ 3))) := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun _ _ => (Finset.sum_div _ _ _).symm
    rw [hsum_div]; ring
  -- 2. LHS convergence: ∑ p ∈ F N, termGH d p → ∑' p, termGH d p
  have hlhs_tendsto :
      Tendsto (fun N : ℕ => ∑ p ∈ F N, termGH d p) atTop (𝓝 (∑' p : ℕ × ℕ, termGH d p)) := by
    set C_w : ℝ := ∑' p : ℕ × ℕ, wGH d p
    have hCw_nn : 0 ≤ C_w := tsum_nonneg (wGH_nonneg d)
    have hpow_zero : Tendsto (fun N : ℕ => C_w * ((N : ℝ) ^ (-(1 : ℝ) / 8))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 8)) atTop (𝓝 0) := by
        rw [show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring]
        exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
          tendsto_natCast_atTop_atTop
      simpa only [mul_zero] using h1.const_mul C_w
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hpow_zero ε hε, eventually_ge_atTop 1] with N hNε hN1
    rw [Real.dist_eq] at hNε ⊢
    rw [sub_zero, abs_of_nonneg (mul_nonneg hCw_nn (by positivity))] at hNε
    have hout_N : ∀ G h : ℕ, 1 ≤ G → 1 ≤ h → Squarefree h → (G, h) ∉ F N →
        (G : ℝ) ^ (-(1 : ℝ) / 8) * (h : ℝ) ^ (-(7 : ℝ) / 8) ≤ (N : ℝ) ^ (-(1 : ℝ) / 8) := by
      intro G h hG1 hh1 hsf hnot
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG1
      have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
      have hG_le1 : (G : ℝ) ^ (-(1 : ℝ) / 8) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hG_ge1 (by norm_num)
      have hh_le1 : (h : ℝ) ^ (-(7 : ℝ) / 8) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hh_ge1 (by norm_num)
      by_cases hGN : G ≤ N
      · have hG_mem : G ∈ smoothSet (primesUpTo N) N :=
          Icc_subset_smoothSet_primesUpTo N (Finset.mem_Icc.mpr ⟨hG1, hGN⟩)
        have hh_gt : N < h := by
          by_contra hh_not_lt
          have hh_le : h ≤ N := not_lt.mp hh_not_lt
          have hh_pf_sub : h.primeFactors ⊆ primesUpTo N := by
            intro p hp
            obtain ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
            have hp_le : p ≤ N := le_trans (Nat.le_of_dvd hh1 hp_dvd) hh_le
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le), hp_pr⟩
          have hh_dvd : h ∣ ∏ p ∈ primesUpTo N, p := by
            rw [← prod_primeFactors_of_squarefree hsf]
            exact Finset.prod_dvd_prod_of_subset h.primeFactors (primesUpTo N) id hh_pf_sub
          have hh_mem : h ∈ (∏ p ∈ primesUpTo N, p).divisors :=
            Nat.mem_divisors.mpr
              ⟨hh_dvd, (Finset.prod_pos fun p hp => (hP N p hp).pos).ne'⟩
          exact hnot (Finset.mem_product.mpr ⟨hG_mem, hh_mem⟩)
        have hNh : (N : ℝ) ≤ (h : ℝ) := by exact_mod_cast (le_of_lt hh_gt)
        calc (G : ℝ) ^ (-(1 : ℝ) / 8) * (h : ℝ) ^ (-(7 : ℝ) / 8)
            ≤ 1 * (N : ℝ) ^ (-(7 : ℝ) / 8) :=
              mul_le_mul hG_le1
                (Real.rpow_le_rpow_of_nonpos (by positivity) hNh (by norm_num))
                (by positivity) zero_le_one
          _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 8) := by
              rw [one_mul]
              exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      · have hNG : (N : ℝ) ≤ (G : ℝ) := by exact_mod_cast (le_of_not_ge hGN)
        calc (G : ℝ) ^ (-(1 : ℝ) / 8) * (h : ℝ) ^ (-(7 : ℝ) / 8)
            ≤ (N : ℝ) ^ (-(1 : ℝ) / 8) * 1 :=
              mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hNG (by norm_num))
                hh_le1 (by positivity) (by positivity)
          _ = (N : ℝ) ^ (-(1 : ℝ) / 8) := mul_one _
    exact lt_of_le_of_lt (abs_sum_termGH_sub_tsum_le hd (by positivity) hout_N) hNε
  -- 3. RHS convergence: Factor 1 → 1 and Factor 2 → eulerProductAdic d
  have hfac1_tendsto :
      Tendsto (fun N : ℕ => invZeta3 / ∏ p ∈ primesUpTo N, (1 - 1 / ((p : ℝ) ^ 3)))
        atTop (𝓝 1) := by
    have hzeta := tendsto_prod_one_sub_inv_cube
    have h1 := Filter.Tendsto.div (tendsto_const_nhds (x := invZeta3)) hzeta.1 hzeta.2.1.ne'
    rw [div_self hzeta.2.1.ne'] at h1
    exact h1
  let A_fin : ℕ → ℕ → ℝ := fun N p =>
    ∑ e ∈ Finset.range (N + 1), (((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) * padicShellDensity d p e
  let A_inf : ℕ → ℝ := fun p => (1 - (p : ℝ)⁻¹) * omegaAdic d p
  have hratio_tendsto :
      Tendsto (fun N : ℕ => (∏ p ∈ primesUpTo N, A_fin N p) / (∏ p ∈ primesUpTo N, A_inf p))
        atTop (𝓝 1) := by
    set s2 : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 8)
    have hs2_pos : 0 < s2 := Real.rpow_pos_of_pos zero_lt_two _
    have hs2_lt1 : s2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    set δs : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 8) - 1
    have hδs_pos : 0 < δs := sub_pos.mpr (Real.one_lt_rpow one_lt_two (by norm_num))
    set C_s : ℝ := 1 + δs⁻¹
    have hterm_s : ∀ {p : ℕ}, p.Prime → ∀ e : ℕ,
        (((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) * padicShellDensity d p e ≤ C_s * s2 ^ e := by
      intro p hp_pr e
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_two hp2
      have h1 := padicShellDensity_le_uniform d hp_pr e
      have hbern : (e : ℝ) + 1 ≤ C_s * (1 + δs) ^ e := by
        have hb := bernoulli_one_add_mul_le hδs_pos.le e
        have h1_le : 1 ≤ (1 + δs) ^ e := one_le_pow₀ (by linarith)
        have hmul : ((e : ℝ) + 1) * δs ≤ (1 + δs) * (1 + δs) ^ e := by nlinarith
        have hdiv2 : (e : ℝ) + 1 ≤ ((1 + δs) / δs) * (1 + δs) ^ e := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδs_pos]; linarith
        have hc : (1 + δs) / δs = C_s := by dsimp [C_s]; field_simp [hδs_pos.ne']; ring
        rwa [hc] at hdiv2
      have hpow_le : (((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) / ((p : ℝ) ^ e) ≤ (s2 ^ 2) ^ e := by
        push_cast
        rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos,
          show (e : ℝ) * ((3 : ℝ) / 4) + -(e : ℝ) = (-(1 : ℝ) / 4) * (e : ℝ) by ring]
        have hp_le2 : (p : ℝ) ^ ((-(1 : ℝ) / 4) * (e : ℝ)) ≤
            (2 : ℝ) ^ ((-(1 : ℝ) / 4) * (e : ℝ)) := by
          rw [Real.rpow_mul hp_pos.le, Real.rpow_mul zero_le_two]
          exact Real.rpow_le_rpow (by positivity)
            (Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (by norm_num)) (Nat.cast_nonneg e)
        refine le_trans hp_le2 (le_of_eq ?_)
        dsimp [s2]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast _ e, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      have hs2_inv : (1 + δs) * s2 = 1 := by
        dsimp [δs, s2]; rw [add_sub_cancel, ← Real.rpow_add zero_lt_two]; norm_num
      calc (((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) * padicShellDensity d p e
          ≤ (((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) * (((e : ℝ) + 1) / ((p : ℝ) ^ e)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((e : ℝ) + 1) * ((((p ^ e : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) / ((p : ℝ) ^ e)) := by ring
        _ ≤ (C_s * (1 + δs) ^ e) * ((s2 ^ 2) ^ e) :=
            mul_le_mul hbern hpow_le (by positivity) (by dsimp [C_s]; positivity)
        _ = C_s * (((1 + δs) * s2) ^ e * s2 ^ e) := by ring
        _ = C_s * s2 ^ e := by rw [hs2_inv, one_pow, one_mul]
    set C_tail : ℝ := (8 / 7 : ℝ) * C_s * (1 - s2)⁻¹
    have hsum_err_zero :
        Tendsto (fun N : ℕ => ((N : ℝ) + 1) * (C_tail * s2 ^ (N + 1))) atTop (𝓝 0) := by
      set r_half : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 16)
      have hrh_pos : 0 < r_half := Real.rpow_pos_of_pos zero_lt_two _
      have hrh_lt1 : r_half < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
      set δh : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 16) - 1
      have hδh_pos : 0 < δh := sub_pos.mpr (Real.one_lt_rpow one_lt_two (by norm_num))
      set C_h : ℝ := (1 + δh⁻¹) * C_tail
      have hgeom0 : Tendsto (fun N : ℕ => C_h * r_half ^ (N + 1)) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one hrh_pos.le hrh_lt1).comp
          (tendsto_add_atTop_nat 1)
        simpa [mul_zero] using this.const_mul C_h
      refine squeeze_zero (fun N => by dsimp [C_tail, C_s]; positivity) (fun N => ?_) hgeom0
      have hbern : (N : ℝ) + 1 ≤ (1 + δh⁻¹) * (1 + δh) ^ (N + 1) := by
        have hb := bernoulli_one_add_mul_le hδh_pos.le (N + 1)
        have h1_le : 1 ≤ (1 + δh) ^ (N + 1) := one_le_pow₀ (by linarith)
        have hmul : (((N + 1 : ℕ) : ℝ)) * δh ≤ ((N + 1 : ℕ) : ℝ) * δh := le_rfl
        have hdiv2 : (N : ℝ) + 1 ≤ ((1 + δh) / δh) * (1 + δh) ^ (N + 1) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδh_pos]
          push_cast at hb; nlinarith
        have hc : (1 + δh) / δh = 1 + δh⁻¹ := by field_simp [hδh_pos.ne']; ring
        rwa [hc] at hdiv2
      have hs2_split : s2 = r_half * r_half := by
        dsimp [s2, r_half]; rw [← Real.rpow_add zero_lt_two]; norm_num
      have hrh_inv : (1 + δh) * r_half = 1 := by
        dsimp [δh, r_half]; rw [add_sub_cancel, ← Real.rpow_add zero_lt_two]; norm_num
      have hC_tail_nn : 0 ≤ C_tail := by
        dsimp [C_tail, C_s]
        exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (inv_nonneg.mpr (by linarith))
      calc ((N : ℝ) + 1) * (C_tail * s2 ^ (N + 1))
          ≤ ((1 + δh⁻¹) * (1 + δh) ^ (N + 1)) * (C_tail * (r_half * r_half) ^ (N + 1)) :=
            mul_le_mul hbern (by rw [hs2_split]) (by positivity) (by positivity)
        _ = C_h * (((1 + δh) * r_half) ^ (N + 1) * r_half ^ (N + 1)) := by dsimp [C_h]; ring
        _ = C_h * r_half ^ (N + 1) := by rw [hrh_inv, one_pow, one_mul]
    have hlo_tendsto :
        Tendsto (fun N : ℕ => 1 - ((N : ℝ) + 1) * (C_tail * s2 ^ (N + 1))) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hsum_err_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tendsto tendsto_const_nhds
      (Eventually.of_forall fun N => ?_) (Eventually.of_forall fun N => ?_)
    · rw [← Finset.prod_div_distrib]
      have hr_bounds : ∀ p ∈ primesUpTo N, 0 ≤ A_fin N p / A_inf p ∧ A_fin N p / A_inf p ≤ 1 := by
        intro p hp
        have hp_pr := hP N p hp
        have hA_inf_pos : 0 < A_inf p :=
          lt_of_lt_of_le (by norm_num) (seven_eighths_le_eulerFactor d hp_pr)
        have hA_fin_nn : 0 ≤ A_fin N p :=
          Finset.sum_nonneg fun e _ =>
            mul_nonneg (by positivity) (padicShellDensity_nonneg d p e)
        have hA_le : A_fin N p ≤ A_inf p := by
          dsimp [A_fin, A_inf]
          rw [one_sub_inv_mul_omegaAdic_eq_tsum d hp_pr]
          exact (summable_padicShell_weighted d hp_pr).sum_le_tsum _ fun _ _ =>
            mul_nonneg (by positivity) (padicShellDensity_nonneg d p _)
        exact ⟨div_nonneg hA_fin_nn hA_inf_pos.le, (div_le_one hA_inf_pos).mpr hA_le⟩
      have hweier := (one_sub_sum_le_prod_and_le_one (primesUpTo N)
        (fun p => A_fin N p / A_inf p) hr_bounds).1
      have hdiff_p : ∀ p ∈ primesUpTo N,
          1 - A_fin N p / A_inf p ≤ C_tail * s2 ^ (N + 1) := by
        intro p hp
        have hp_pr := hP N p hp
        have h78 : (7 / 8 : ℝ) ≤ A_inf p := seven_eighths_le_eulerFactor d hp_pr
        have hA_pos : 0 < A_inf p := lt_of_lt_of_le (by norm_num) h78
        have hsub_eq : A_inf p - A_fin N p =
            ∑' j : ℕ, (((p ^ (j + (N + 1)) : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) *
              padicShellDensity d p (j + (N + 1)) := by
          dsimp [A_fin, A_inf]
          rw [one_sub_inv_mul_omegaAdic_eq_tsum d hp_pr]
          have h1 := (summable_padicShell_weighted d hp_pr).sum_add_tsum_nat_add (N + 1)
          linarith
        have hgeom_s2 : Summable fun j : ℕ => (C_s * s2 ^ (N + 1)) * s2 ^ j :=
          (summable_geometric_of_lt_one hs2_pos.le hs2_lt1).mul_left _
        have hshift_w : Summable fun j : ℕ =>
            (((p ^ (j + (N + 1)) : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) *
              padicShellDensity d p (j + (N + 1)) :=
          (summable_padicShell_weighted d hp_pr).comp_injective (add_left_injective (N + 1))
        have htail_p : A_inf p - A_fin N p ≤ C_s * s2 ^ (N + 1) * (1 - s2)⁻¹ := by
          rw [hsub_eq]
          calc (∑' j : ℕ, (((p ^ (j + (N + 1)) : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) *
                  padicShellDensity d p (j + (N + 1)))
              ≤ ∑' j : ℕ, (C_s * s2 ^ (N + 1)) * s2 ^ j :=
                Summable.tsum_le_tsum (fun j => by
                  simpa only [pow_add, mul_comm (s2 ^ j), mul_assoc] using
                    hterm_s hp_pr (j + (N + 1))) hshift_w hgeom_s2
            _ = (C_s * s2 ^ (N + 1)) * (1 - s2)⁻¹ := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one hs2_pos.le hs2_lt1]
            _ = C_s * s2 ^ (N + 1) * (1 - s2)⁻¹ := by ring
        have h1_sub : 1 - A_fin N p / A_inf p = (A_inf p - A_fin N p) / A_inf p := by
          field_simp [hA_pos.ne']
        rw [h1_sub]
        calc (A_inf p - A_fin N p) / A_inf p
            ≤ (C_s * s2 ^ (N + 1) * (1 - s2)⁻¹) / (7 / 8 : ℝ) :=
              div_le_div₀ (by dsimp [C_s]; positivity) htail_p (by norm_num) h78
          _ = C_tail * s2 ^ (N + 1) := by dsimp [C_tail]; ring
      have hcard_PN : (#(primesUpTo N) : ℝ) ≤ (N : ℝ) + 1 := by
        have hc : #(primesUpTo N) ≤ N + 1 :=
          le_trans (Finset.card_le_card (Finset.filter_subset _ _))
            (le_of_eq (Finset.card_range (N + 1)))
        exact_mod_cast hc
      have hCs_nn : 0 ≤ C_s := add_nonneg zero_le_one (inv_nonneg.mpr hδs_pos.le)
      have hCt_nn : 0 ≤ C_tail * s2 ^ (N + 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCs_nn) (inv_nonneg.mpr (by linarith)))
          (pow_nonneg hs2_pos.le _)
      have hsum_le :
          (∑ p ∈ primesUpTo N, (1 - A_fin N p / A_inf p)) ≤
            ((N : ℝ) + 1) * (C_tail * s2 ^ (N + 1)) := by
        calc ∑ p ∈ primesUpTo N, (1 - A_fin N p / A_inf p)
            ≤ ∑ _p ∈ primesUpTo N, (C_tail * s2 ^ (N + 1)) := Finset.sum_le_sum hdiff_p
          _ = (#(primesUpTo N) : ℝ) * (C_tail * s2 ^ (N + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((N : ℝ) + 1) * (C_tail * s2 ^ (N + 1)) :=
              mul_le_mul_of_nonneg_right hcard_PN hCt_nn
      linarith
    · rw [← Finset.prod_div_distrib]
      exact (one_sub_sum_le_prod_and_le_one (primesUpTo N) (fun p => A_fin N p / A_inf p)
        fun p hp => by
          have hp_pr := hP N p hp
          have hA_inf_pos : 0 < A_inf p :=
            lt_of_lt_of_le (by norm_num) (seven_eighths_le_eulerFactor d hp_pr)
          have hA_le : A_fin N p ≤ A_inf p := by
            dsimp [A_fin, A_inf]
            rw [one_sub_inv_mul_omegaAdic_eq_tsum d hp_pr]
            exact (summable_padicShell_weighted d hp_pr).sum_le_tsum _ fun _ _ =>
              mul_nonneg (by positivity) (padicShellDensity_nonneg d p _)
          exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (by positivity) (padicShellDensity_nonneg d p _))
            hA_inf_pos.le, (div_le_one hA_inf_pos).mpr hA_le⟩).2
  have hfac2_tendsto :
      Tendsto (fun N : ℕ => ∏ p ∈ primesUpTo N, A_fin N p) atTop (𝓝 (eulerProductAdic d)) := by
    have heuler := (tendsto_eulerProductAdic_and_pos hd).1
    have hmul : Tendsto (fun N : ℕ => ∏ p ∈ primesUpTo N, A_fin N p)
        atTop (𝓝 (1 * eulerProductAdic d)) :=
      (hratio_tendsto.mul heuler).congr' (Eventually.of_forall fun N => by
        dsimp only
        have hne : (∏ p ∈ primesUpTo N, A_inf p) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun p hp =>
            (lt_of_lt_of_le (by norm_num) (seven_eighths_le_eulerFactor d (hP N p hp))).ne'
        exact div_mul_cancel₀ _ hne)
    simpa only [one_mul] using hmul
  have hrhs_tendsto :
      Tendsto (fun N : ℕ => ∑ p ∈ F N, termGH d p) atTop (𝓝 (eulerProductAdic d)) := by
    have hmul : Tendsto (fun N : ℕ => ∑ p ∈ F N, termGH d p)
        atTop (𝓝 (1 * eulerProductAdic d)) :=
      (hfac1_tendsto.mul hfac2_tendsto).congr' (Eventually.of_forall fun N => (hfin_eq N).symm)
    simpa only [one_mul] using hmul
  exact tendsto_nhds_unique hlhs_tendsto hrhs_tendsto

/-- Explicit `(k, h, G)` series-completion bound showing `truncConeSum d B` equals
`batyrevTschinkelConstant d · B^{3/2}` up to `O_d(B^{3/2 - 1/800})` for all `B ≥ 2^224`. -/
lemma abs_truncConeSum_sub_main_le {d : ℤ} (hd : d ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, (2 : ℝ) ^ (224 : ℕ) ≤ B →
      |truncConeSum d B - batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2)| ≤
        C * B ^ ((3 : ℝ) / 2 - 1 / 800) := by
  set C_w : ℝ := ∑' p : ℕ × ℕ, wGH d p
  have hCw_nn : 0 ≤ C_w := tsum_nonneg (wGH_nonneg d)
  set C_0 : ℝ := 4 + 2 * C_w
  have hC0_pos : 0 < C_0 := by dsimp [C_0]; linarith
  have hcoef_pos : 0 < alphaBT * omegaInfty d :=
    mul_pos (by unfold alphaBT; norm_num) (omegaInfty_pos hd)
  refine ⟨(alphaBT * omegaInfty d) * C_0, mul_pos hcoef_pos hC0_pos, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB
  have hB0 : 0 ≤ B := le_trans zero_le_one hB1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  set TG := cutoffTG B
  set Th := cutoffTh B
  set Tk := cutoffTk B
  have hTk_ge2 : 2 ≤ B ^ ((1 : ℝ) / 28) := by
    calc (2 : ℝ) ≤ (2 : ℝ) ^ (8 : ℝ) := by norm_num
      _ = ((2 : ℝ) ^ (224 : ℕ)) ^ ((1 : ℝ) / 28) := by
          rw [← Real.rpow_natCast (2 : ℝ) 224, ← Real.rpow_mul zero_le_two]
          norm_num
      _ ≤ B ^ ((1 : ℝ) / 28) := Real.rpow_le_rpow (by positivity) hB (by norm_num)
  have hTG_ge2 : 2 ≤ B ^ ((1 : ℝ) / 32) := by
    calc (2 : ℝ) ≤ (2 : ℝ) ^ (7 : ℝ) := by norm_num
      _ = ((2 : ℝ) ^ (224 : ℕ)) ^ ((1 : ℝ) / 32) := by
          rw [← Real.rpow_natCast (2 : ℝ) 224, ← Real.rpow_mul zero_le_two]
          norm_num
      _ ≤ B ^ ((1 : ℝ) / 32) := Real.rpow_le_rpow (by positivity) hB (by norm_num)
  have hTh_ge2 : 2 ≤ B ^ ((1 : ℝ) / 224) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (224 : ℕ)) ^ ((1 : ℝ) / 224) := by
          rw [← Real.rpow_natCast (2 : ℝ) 224, ← Real.rpow_mul zero_le_two]
          norm_num
        _ ≤ B ^ ((1 : ℝ) / 224) := Real.rpow_le_rpow (by positivity) hB (by norm_num)
  have hTk1 : 1 ≤ Tk := Nat.le_floor (by norm_num; linarith)
  have hTk_lb : (1 / 2 : ℝ) * B ^ ((1 : ℝ) / 28) ≤ (Tk : ℝ) := by
    have hlt := Nat.lt_floor_add_one (B ^ ((1 : ℝ) / 28))
    change B ^ ((1 : ℝ) / 28) < (Tk : ℝ) + 1 at hlt
    linarith
  have hTG_lb : (1 / 2 : ℝ) * B ^ ((1 : ℝ) / 32) ≤ (TG : ℝ) := by
    have hlt := Nat.lt_floor_add_one (B ^ ((1 : ℝ) / 32))
    change B ^ ((1 : ℝ) / 32) < (TG : ℝ) + 1 at hlt
    linarith
  have hTh_lb : (1 / 2 : ℝ) * B ^ ((1 : ℝ) / 224) ≤ (Th : ℝ) := by
    have hlt := Nat.lt_floor_add_one (B ^ ((1 : ℝ) / 224))
    change B ^ ((1 : ℝ) / 224) < (Th : ℝ) + 1 at hlt
    linarith
  have hTG_ub : (TG : ℝ) ≤ B ^ ((1 : ℝ) / 32) := Nat.floor_le (by positivity)
  have hTh_ub : (Th : ℝ) ≤ B ^ ((1 : ℝ) / 224) := Nat.floor_le (by positivity)
  -- Step 1: Complete the inner k-sum on 1 ≤ G ≤ TG, 1 ≤ h ≤ Th
  set S_trunc : ℝ :=
    ∑ G ∈ Finset.Icc 1 TG,
      (G : ℝ) ^ ((3 : ℝ) / 4) *
        ∑ h ∈ Finset.Icc 1 Th,
          (μ h : ℝ) *
            ∑ k ∈ Finset.Icc 1 Tk,
              (μ k : ℝ) * localPairDensity d (G * h) k
  set S_compK : ℝ :=
    ∑ p ∈ Finset.Icc 1 TG ×ˢ Finset.Icc 1 Th, termGH d p
  have hstep1 : |S_trunc - S_compK| ≤ 4 * B ^ (-(1 : ℝ) / 800) := by
    have hS_compK_eq :
        S_compK = ∑ G ∈ Finset.Icc 1 TG,
          (G : ℝ) ^ ((3 : ℝ) / 4) *
            ∑ h ∈ Finset.Icc 1 Th, (μ h : ℝ) * completedKDensity d (G * h) := by
      dsimp [S_compK]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by unfold termGH; ring
    have hTk_inv_sq : 1 / ((Tk : ℝ) ^ 2) ≤ 4 * B ^ (-(1 : ℝ) / 14) := by
      have hsq : ((1 / 2 : ℝ) * B ^ ((1 : ℝ) / 28)) ^ 2 ≤ (Tk : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hTk_lb 2
      have h1 : 1 / ((Tk : ℝ) ^ 2) ≤ 1 / (((1 / 2 : ℝ) * B ^ ((1 : ℝ) / 28)) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hsq
      refine le_trans h1 (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast (B ^ _) 2, ← Real.rpow_mul hB0,
        show ((1 : ℝ) / 28) * (2 : ℕ) = (1 : ℝ) / 14 by push_cast; norm_num,
        one_div, mul_inv, ← Real.rpow_neg hB0]
      norm_num
    have hsumG_34 : (∑ G ∈ Finset.Icc 1 TG, (G : ℝ) ^ ((3 : ℝ) / 4)) ≤ B ^ ((7 : ℝ) / 128) := by
      calc ∑ G ∈ Finset.Icc 1 TG, (G : ℝ) ^ ((3 : ℝ) / 4)
          ≤ ∑ _G ∈ Finset.Icc 1 TG, (TG : ℝ) ^ ((3 : ℝ) / 4) :=
            Finset.sum_le_sum fun G hG =>
              Real.rpow_le_rpow (Nat.cast_nonneg _)
                (by exact_mod_cast (Finset.mem_Icc.mp hG).2) (by norm_num)
        _ = (TG : ℝ) ^ (1 : ℝ) * (TG : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Real.rpow_one]
        _ ≤ (B ^ ((1 : ℝ) / 32)) ^ (1 : ℝ) * (B ^ ((1 : ℝ) / 32)) ^ ((3 : ℝ) / 4) :=
            mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hTG_ub zero_le_one)
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hTG_ub (by norm_num))
              (by positivity) (by positivity)
        _ = B ^ ((7 : ℝ) / 128) := by
            rw [Real.rpow_one, ← Real.rpow_mul hB0, ← Real.rpow_add hB_pos]
            congr 1; norm_num
    have hsumh_1 : (∑ _h ∈ Finset.Icc 1 Th, (1 : ℝ)) ≤ B ^ ((1 : ℝ) / 224) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      exact hTh_ub
    dsimp [S_trunc]
    rw [hS_compK_eq, ← Finset.sum_sub_distrib]
    calc |∑ G ∈ Finset.Icc 1 TG,
            ((G : ℝ) ^ ((3 : ℝ) / 4) *
                (∑ h ∈ Finset.Icc 1 Th, (μ h : ℝ) *
                  ∑ k ∈ Finset.Icc 1 Tk, (μ k : ℝ) * localPairDensity d (G * h) k) -
              (G : ℝ) ^ ((3 : ℝ) / 4) *
                (∑ h ∈ Finset.Icc 1 Th, (μ h : ℝ) * completedKDensity d (G * h)))|
        ≤ ∑ G ∈ Finset.Icc 1 TG,
            (G : ℝ) ^ ((3 : ℝ) / 4) *
              ∑ h ∈ Finset.Icc 1 Th,
                |(∑ k ∈ Finset.Icc 1 Tk, (μ k : ℝ) * localPairDensity d (G * h) k) -
                  completedKDensity d (G * h)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun G _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
          refine mul_le_mul_of_nonneg_left
            (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun h _ => ?_))
            (by positivity)
          rw [← mul_sub, abs_mul]
          have hmu : |(μ h : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := h)
          exact mul_le_of_le_one_left (abs_nonneg _) hmu
      _ ≤ ∑ G ∈ Finset.Icc 1 TG,
            (G : ℝ) ^ ((3 : ℝ) / 4) *
              ∑ _h ∈ Finset.Icc 1 Th, (1 / ((Tk : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun G _ =>
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun h _ =>
                abs_sum_moebius_localPairDensity_sub_completed_le d (G * h) hTk1
                  fun k hk1 hk_le _ => Finset.mem_Icc.mpr ⟨hk1, hk_le⟩)
              (by positivity)
      _ = (∑ G ∈ Finset.Icc 1 TG, (G : ℝ) ^ ((3 : ℝ) / 4)) *
            (∑ _h ∈ Finset.Icc 1 Th, (1 : ℝ)) * (1 / ((Tk : ℝ) ^ 2)) := by
          have h1 : ∀ G, (G : ℝ) ^ ((3 : ℝ) / 4) * ∑ _h ∈ Finset.Icc 1 Th, (1 / ((Tk : ℝ) ^ 2)) =
              ((G : ℝ) ^ ((3 : ℝ) / 4) * (∑ _h ∈ Finset.Icc 1 Th, (1 : ℝ))) *
                (1 / ((Tk : ℝ) ^ 2)) := fun G => by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
          simp_rw [h1, ← Finset.sum_mul]
      _ ≤ B ^ ((7 : ℝ) / 128) * B ^ ((1 : ℝ) / 224) * (4 * B ^ (-(1 : ℝ) / 14)) :=
          mul_le_mul
            (mul_le_mul hsumG_34 hsumh_1 (Finset.sum_nonneg fun _ _ => zero_le_one) (by positivity))
            hTk_inv_sq (by positivity) (by positivity)
      _ = 4 * (B ^ ((7 : ℝ) / 128) * B ^ ((1 : ℝ) / 224) * B ^ (-(1 : ℝ) / 14)) := by ring
      _ = 4 * B ^ ((7 : ℝ) / 128 + (1 : ℝ) / 224 + -(1 : ℝ) / 14) := by
          rw [← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]
      _ ≤ 4 * B ^ (-(1 : ℝ) / 800) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)) (by norm_num)
  -- Step 2: Complete (G, h) to ℕ × ℕ = eulerProductAdic d
  have hstep2 : |S_compK - eulerProductAdic d| ≤ (2 * C_w) * B ^ (-(1 : ℝ) / 800) := by
    rw [← tsum_termGH_eq_eulerProductAdic hd]
    have hout_B : ∀ G h : ℕ, 1 ≤ G → 1 ≤ h → Squarefree h →
        (G, h) ∉ Finset.Icc 1 TG ×ˢ Finset.Icc 1 Th →
          (G : ℝ) ^ (-(1 : ℝ) / 8) * (h : ℝ) ^ (-(7 : ℝ) / 8) ≤ 2 * B ^ (-(1 : ℝ) / 800) := by
      intro G h hG1 hh1 _ hnot
      have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG1
      have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
      have hG_le1 : (G : ℝ) ^ (-(1 : ℝ) / 8) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hG_ge1 (by norm_num)
      have hh_le1 : (h : ℝ) ^ (-(7 : ℝ) / 8) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hh_ge1 (by norm_num)
      by_cases hG_in : G ≤ TG
      · have hh_gt : Th < h := by
          by_contra hh_not_lt
          have hh_in : h ≤ Th := not_lt.mp hh_not_lt
          exact hnot (Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hG1, hG_in⟩, Finset.mem_Icc.mpr ⟨hh1, hh_in⟩⟩)
        have hTh_h : (1 / 2 : ℝ) * B ^ ((1 : ℝ) / 224) ≤ (h : ℝ) :=
          le_trans hTh_lb (by exact_mod_cast (le_of_lt hh_gt))
        have hr_h : (h : ℝ) ^ (-(7 : ℝ) / 8) ≤ 2 * B ^ (-(1 : ℝ) / 256) := by
          calc (h : ℝ) ^ (-(7 : ℝ) / 8)
              ≤ ((1 / 2 : ℝ) * B ^ ((1 : ℝ) / 224)) ^ (-(7 : ℝ) / 8) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hTh_h (by norm_num)
            _ = ((1 / 2 : ℝ) ^ (-(7 : ℝ) / 8)) * ((B ^ ((1 : ℝ) / 224)) ^ (-(7 : ℝ) / 8)) :=
                Real.mul_rpow (by norm_num) (by positivity)
            _ = ((2 : ℝ) ^ ((7 : ℝ) / 8)) * B ^ (-(1 : ℝ) / 256) := by
                rw [← Real.rpow_mul hB0]
                have h2 : (1 / 2 : ℝ) ^ (-(7 : ℝ) / 8) = (2 : ℝ) ^ ((7 : ℝ) / 8) := by
                  rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
                  norm_num
                rw [h2]; congr 2; norm_num
            _ ≤ 2 * B ^ (-(1 : ℝ) / 256) := by
                have h2_le : (2 : ℝ) ^ ((7 : ℝ) / 8) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
                rw [Real.rpow_one] at h2_le
                exact mul_le_mul_of_nonneg_right h2_le (by positivity)
        calc (G : ℝ) ^ (-(1 : ℝ) / 8) * (h : ℝ) ^ (-(7 : ℝ) / 8)
            ≤ 1 * (2 * B ^ (-(1 : ℝ) / 256)) :=
              mul_le_mul hG_le1 hr_h (by positivity) zero_le_one
          _ ≤ 2 * B ^ (-(1 : ℝ) / 800) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)) zero_le_two
      · have hTG_G : (1 / 2 : ℝ) * B ^ ((1 : ℝ) / 32) ≤ (G : ℝ) :=
          le_trans hTG_lb (by exact_mod_cast (le_of_not_ge hG_in))
        have hr_G : (G : ℝ) ^ (-(1 : ℝ) / 8) ≤ 2 * B ^ (-(1 : ℝ) / 256) := by
          calc (G : ℝ) ^ (-(1 : ℝ) / 8)
              ≤ ((1 / 2 : ℝ) * B ^ ((1 : ℝ) / 32)) ^ (-(1 : ℝ) / 8) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hTG_G (by norm_num)
            _ = ((1 / 2 : ℝ) ^ (-(1 : ℝ) / 8)) * ((B ^ ((1 : ℝ) / 32)) ^ (-(1 : ℝ) / 8)) :=
                Real.mul_rpow (by norm_num) (by positivity)
            _ = ((2 : ℝ) ^ ((1 : ℝ) / 8)) * B ^ (-(1 : ℝ) / 256) := by
                rw [← Real.rpow_mul hB0]
                have h2 : (1 / 2 : ℝ) ^ (-(1 : ℝ) / 8) = (2 : ℝ) ^ ((1 : ℝ) / 8) := by
                  rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
                  norm_num
                rw [h2]; congr 2; norm_num
            _ ≤ 2 * B ^ (-(1 : ℝ) / 256) := by
                have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
                rw [Real.rpow_one] at h2_le
                exact mul_le_mul_of_nonneg_right h2_le (by positivity)
        calc (G : ℝ) ^ (-(1 : ℝ) / 8) * (h : ℝ) ^ (-(7 : ℝ) / 8)
            ≤ (2 * B ^ (-(1 : ℝ) / 256)) * 1 :=
              mul_le_mul hr_G hh_le1 (by positivity) (by positivity)
          _ ≤ 2 * B ^ (-(1 : ℝ) / 800) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)) zero_le_two
    calc |S_compK - ∑' p : ℕ × ℕ, termGH d p|
        ≤ C_w * (2 * B ^ (-(1 : ℝ) / 800)) :=
          abs_sum_termGH_sub_tsum_le hd (by positivity) hout_B
      _ = (2 * C_w) * B ^ (-(1 : ℝ) / 800) := by ring
  have hS_tot : |S_trunc - eulerProductAdic d| ≤ C_0 * B ^ (-(1 : ℝ) / 800) := by
    have htri := abs_sub_le S_trunc S_compK (eulerProductAdic d)
    have hadd : 4 * B ^ (-(1 : ℝ) / 800) + (2 * C_w) * B ^ (-(1 : ℝ) / 800) =
        C_0 * B ^ (-(1 : ℝ) / 800) := by dsimp [C_0]; ring
    linarith
  have hrew :
      truncConeSum d B - batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2) =
        (alphaBT * omegaInfty d * B ^ ((3 : ℝ) / 2)) * (S_trunc - eulerProductAdic d) := by
    unfold truncConeSum batyrevTschinkelConstant
    dsimp [S_trunc, TG, Th, Tk]
    ring
  rw [hrew, abs_mul, abs_of_pos (mul_pos hcoef_pos (by positivity))]
  calc (alphaBT * omegaInfty d * B ^ ((3 : ℝ) / 2)) * |S_trunc - eulerProductAdic d|
      ≤ (alphaBT * omegaInfty d * B ^ ((3 : ℝ) / 2)) * (C_0 * B ^ (-(1 : ℝ) / 800)) :=
        mul_le_mul_of_nonneg_left hS_tot (by positivity)
    _ = ((alphaBT * omegaInfty d) * C_0) * (B ^ ((3 : ℝ) / 2) * B ^ (-(1 : ℝ) / 800)) := by ring
    _ = ((alphaBT * omegaInfty d) * C_0) * B ^ ((3 : ℝ) / 2 - 1 / 800) := by
        rw [← Real.rpow_add hB_pos]
        congr 2; ring

/-- **Main affine-chart asymptotic theorem (`B ≥ 2^224`)**:
For every non-square integer `d`, `#(chartPoints d B)` equals
`batyrevTschinkelConstant d · B^{3/2}` up to `O_d(B^{3/2 - 1/800})` for all `B ≥ 2^224`. -/
theorem abs_card_chartPoints_sub_main_le {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, (2 : ℝ) ^ (224 : ℕ) ≤ B →
      |(#(chartPoints d B) : ℝ) -
          batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2)| ≤
        C * B ^ ((3 : ℝ) / 2 - 1 / 800) := by
  have hd_ne : d ≠ 0 := ne_zero_of_not_isSquare hd
  obtain ⟨C₁, hC₁, h₁⟩ := abs_card_chartPoints_sub_truncSieveSum_le hd
  obtain ⟨C₂, hC₂, h₂⟩ := abs_truncSieveSum_sub_truncConeSum_le hd_ne
  obtain ⟨C₃, hC₃, h₃⟩ := abs_truncConeSum_sub_main_le hd_ne
  refine ⟨C₁ + C₂ + C₃, by positivity, fun B hB => ?_⟩
  have e₁ := h₁ B hB
  have e₂ := h₂ B hB
  have e₃ := h₃ B hB
  have t₁ := abs_sub_le (#(chartPoints d B) : ℝ) (truncSieveSum d B)
    (batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2))
  have t₂ := abs_sub_le (truncSieveSum d B) (truncConeSum d B)
    (batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2))
  linarith

end TruthMines.Results.DegreeTwoIndexTwoManin
