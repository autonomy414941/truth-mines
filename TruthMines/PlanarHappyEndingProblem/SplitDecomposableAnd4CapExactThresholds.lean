import TruthMines.PlanarHappyEndingProblem.ProjectiveRootAndResidualTransfer
import Mathlib.Data.Nat.Choose.Sum

/-!
# Constructive Lower Bounds, Exact Split-Polygon and Contiguously Decomposable Thresholds,
# Arbitrary Deep-Below Partitions, and Small Exact Erdős–Szekeres Values

This module establishes constructive lower-bound witnesses, exact split-polygon thresholds,
and decomposability structure theorems for the planar Happy Ending problem:

1. **Slope-Separated Block Concatenations (`deepBelowConcat` and `cupArcAppend`)**:
   - Explicit planar point configurations `esCapCupBlock p q` of size `(p + q).choose p` avoiding
     `(p + 2)`-caps and `(q + 2)`-cups, and `esRangeConfig m iMin cnt` proving the classical
     Erdős–Szekeres lower bound `ES(k) ≥ 2^(k - 2) + 1` (`¬ ErdosSzekeresForcing 7 32`), the
     Erdős–Tuza–Valtr lower bound, and split-polygon / decomposable lower tightness.
2. **Moshkovitz–Shapira Bounding-Box Down-Sets and Split-Polygon Thresholds**:
   - One-sided down-set cardinality bound (`card_boundedDownSets_le`) in `[a - 2] × [u - 2]` with
     bounding-box sum `≤ k - 1`, evaluated in closed form (`boundedDownSets_sum_eq_splitThresholdCount`),
     giving `OrderedTripleColoring.split_threshold_upper_bound`, `planar_split_upper_bound`, and
     diagonal exactness `ES_split(k) = 2^(k - 2) + 1` (`es_split_exact_all_k`, `es_split_7_exact_33`).
3. **Contiguous-Split vs. Full Baek–Balko Arbitrary Deep-Below Decomposability**:
   - Proves exact Erdős–Tuza–Valtr and diagonal thresholds (`contiguouslyDecomposable_happy_ending_etv`,
     `contiguouslyDecomposable_happy_ending_exact_all_k`) for the contiguous abscissa-split class
     `IsContiguouslyDecomposable`, and proves that every `esRangeConfig` witness lies in this class.
   - Formalizes Baek–Balko (SoCG 2025, §4) arbitrary non-contiguous deep-below partitions
     (`IsDeepBelowPartition`, `IsDeepBelowDecomposable`), proves `IsContiguouslyDecomposable → IsDeepBelowDecomposable`,
     proves the interleaved convex-combination theorem (`hasConvexNGon_of_deepBelow_cup_cap`), and
     constructs an explicit 5-point configuration (`nonContiguousDeepBelowConfig`) strictly separating
     `IsDeepBelowDecomposable` from `IsContiguouslyDecomposable`.
4. **Small Exact Erdős–Szekeres Values and Constructive 4-Cap Lower Witnesses**:
   - `es_3_exact` (`ES(3) = 3`), Klein's `es_4_exact` (`ES(4) = 5`), and
     `erdos_tuza_valtr_4cap_lower_bound` (matching the unrestricted 4-cap upper bound proved in
     `Unrestricted4CapAndBlockCompression.lean`).
-/

namespace TruthMines.PlanarHappyEndingProblem

open scoped Classical

/-! ## Section A: Binary Slope-Separated Concatenations and Constructive Planar Witnesses -/

/-- Upper bound `1 + ∑ |slope|` over all pairs in an `OrderedPlanarConfig`. -/
noncomputable def maxAbsSlopeBound {N : ℕ} (cfg : OrderedPlanarConfig N) : ℝ :=
  1 + ((Finset.univ ×ˢ Finset.univ).image (fun ij : Fin N × Fin N => |cfg.slope ij.1 ij.2|)).sum id

lemma abs_slope_lt_maxAbsSlopeBound {N : ℕ} (cfg : OrderedPlanarConfig N) (i j : Fin N) :
    |cfg.slope i j| < maxAbsSlopeBound cfg := by
  unfold maxAbsSlopeBound
  let S := (Finset.univ ×ˢ Finset.univ).image (fun ij : Fin N × Fin N => |cfg.slope ij.1 ij.2|)
  have hMem : |cfg.slope i j| ∈ S :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, rfl⟩
  have hLe : |cfg.slope i j| ≤ S.sum id :=
    Finset.single_le_sum (f := id) (fun _ hx => by
      rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩; exact abs_nonneg _) hMem
  linarith

/-- Upper bound `1 + ∑ (|x_i| + |y_i|)` over all coordinates of `cfg`. -/
noncomputable def coordNormBound {N : ℕ} (cfg : OrderedPlanarConfig N) : ℝ :=
  1 + ∑ i : Fin N, (|(cfg.pts i).1| + |(cfg.pts i).2|)

lemma abs_coord_lt_coordNormBound {N : ℕ} (cfg : OrderedPlanarConfig N) (i : Fin N) :
    |(cfg.pts i).1| < coordNormBound cfg ∧ |(cfg.pts i).2| < coordNormBound cfg := by
  unfold coordNormBound
  have hLe : |(cfg.pts i).1| + |(cfg.pts i).2| ≤
      ∑ k : Fin N, (|(cfg.pts k).1| + |(cfg.pts k).2|) :=
    Finset.single_le_sum (f := fun k : Fin N => |(cfg.pts k).1| + |(cfg.pts k).2|)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  have h1 : 0 ≤ |(cfg.pts i).1| := abs_nonneg _
  have h2 : 0 ≤ |(cfg.pts i).2| := abs_nonneg _
  exact ⟨by linarith, by linarith⟩

/-- Split an index `k : Fin (NL + NR)` into left (`Fin NL`) or right (`Fin NR`). -/
def splitFinSum {NL NR : ℕ} (k : Fin (NL + NR)) : Sum (Fin NL) (Fin NR) :=
  if h : k.1 < NL then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - NL, by omega⟩

lemma splitFinSum_inl {NL NR : ℕ} (i : Fin NL) :
    splitFinSum (Fin.castAdd NR i) = Sum.inl i := by
  unfold splitFinSum
  simp [i.2]

lemma splitFinSum_inr {NL NR : ℕ} (j : Fin NR) :
    splitFinSum (Fin.natAdd NL j) = Sum.inr j := by
  unfold splitFinSum
  have h : ¬ (Fin.natAdd NL j).1 < NL := by simp
  simp

lemma fin_castAdd_lt_castAdd_iff {NL NR : ℕ} {ia ib : Fin NL} :
    Fin.castAdd NR ia < Fin.castAdd NR ib ↔ ia < ib := Iff.rfl

lemma fin_natAdd_lt_natAdd_iff {NL NR : ℕ} {ja jb : Fin NR} :
    Fin.natAdd NL ja < Fin.natAdd NL jb ↔ ja < jb := by
  change NL + ja.1 < NL + jb.1 ↔ ja.1 < jb.1
  omega

lemma fin_castAdd_lt_natAdd {NL NR : ℕ} (i : Fin NL) (j : Fin NR) :
    Fin.castAdd NR i < Fin.natAdd NL j := by
  change i.1 < NL + j.1
  omega

/-- **Cup-Arc Upper-Right Block Concatenation** (`cupArcAppend cfgL cfgR`):
Places a translated copy of `cfgR` strictly to the right of `cfgL` with cross-block chord slopes
strictly exceeding every internal chord slope of `cfgL` and `cfgR` (so `cfgL` is deep below the
translated `cfgR`). -/
noncomputable def cupArcAppend {NL NR : ℕ}
    (cfgL : OrderedPlanarConfig NL) (cfgR : OrderedPlanarConfig NR) :
    OrderedPlanarConfig (NL + NR) :=
  let B : ℝ := coordNormBound cfgL + coordNormBound cfgR
  let M : ℝ := maxAbsSlopeBound cfgL + maxAbsSlopeBound cfgR
  let dx : ℝ := 2 * B + 1
  let dy : ℝ := (M + 1) * (4 * B + 1) + 2 * B + 1
  let ptsFn : Fin (NL + NR) → Point := fun k =>
    match splitFinSum k with
    | Sum.inl i => cfgL.pts i
    | Sum.inr j => ((cfgR.pts j).1 + dx, (cfgR.pts j).2 + dy)
  { pts := ptsFn
    xStrictMono := by
      intro a b hab
      dsimp [ptsFn, splitFinSum]
      split_ifs with ha hb hb
      · exact cfgL.xStrictMono (show (⟨a.1, ha⟩ : Fin NL) < ⟨b.1, hb⟩ from hab)
      · have hLi := (abs_coord_lt_coordNormBound cfgL ⟨a.1, ha⟩).1
        have hRj := (abs_coord_lt_coordNormBound cfgR ⟨b.1 - NL, by omega⟩).1
        have hL2 := le_abs_self (cfgL.pts ⟨a.1, ha⟩).1
        have hR1 := neg_abs_le (cfgR.pts ⟨b.1 - NL, by omega⟩).1
        have hCRPos : 0 < coordNormBound cfgR := lt_of_le_of_lt (abs_nonneg _) hRj
        have hCLPos : 0 < coordNormBound cfgL := lt_of_le_of_lt (abs_nonneg _) hLi
        dsimp [dx, B]; linarith
      · exfalso; omega
      · have hltR : (⟨a.1 - NL, by omega⟩ : Fin NR) < ⟨b.1 - NL, by omega⟩ := by
          change a.1 - NL < b.1 - NL; omega
        have := cfgR.xStrictMono hltR
        dsimp; linarith
    genPos := by
      have hCrossX : ∀ (i : Fin NL) (j : Fin NR),
          1 < ((cfgR.pts j).1 + dx) - (cfgL.pts i).1 ∧
          ((cfgR.pts j).1 + dx) - (cfgL.pts i).1 < 4 * B + 1 := by
        intro i j
        have hLi := (abs_coord_lt_coordNormBound cfgL i).1
        have hRj := (abs_coord_lt_coordNormBound cfgR j).1
        have hL1 := neg_abs_le (cfgL.pts i).1
        have hL2 := le_abs_self (cfgL.pts i).1
        have hR1 := neg_abs_le (cfgR.pts j).1
        have hR2 := le_abs_self (cfgR.pts j).1
        have hCRPos : 0 < coordNormBound cfgR := lt_of_le_of_lt (abs_nonneg _) hRj
        have hCLPos : 0 < coordNormBound cfgL := lt_of_le_of_lt (abs_nonneg _) hLi
        dsimp [dx, B]; exact ⟨by linarith, by linarith⟩
      have hMPos : 0 < M := by
        dsimp [M]; unfold maxAbsSlopeBound
        have h1 : 0 ≤ ((Finset.univ ×ˢ Finset.univ).image
            (fun ij : Fin NL × Fin NL => |cfgL.slope ij.1 ij.2|)).sum id :=
          Finset.sum_nonneg (fun _ h => by rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; exact abs_nonneg _)
        have h2 : 0 ≤ ((Finset.univ ×ˢ Finset.univ).image
            (fun ij : Fin NR × Fin NR => |cfgR.slope ij.1 ij.2|)).sum id :=
          Finset.sum_nonneg (fun _ h => by rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; exact abs_nonneg _)
        linarith
      have hCrossSlope : ∀ (i : Fin NL) (j : Fin NR),
          M < (((cfgR.pts j).2 + dy) - (cfgL.pts i).2) /
              (((cfgR.pts j).1 + dx) - (cfgL.pts i).1) := by
        intro i j
        have ⟨hxLow, hxHigh⟩ := hCrossX i j
        rw [lt_div_iff₀ (by linarith)]
        have hLi := (abs_coord_lt_coordNormBound cfgL i).2
        have hRj := (abs_coord_lt_coordNormBound cfgR j).2
        have hL2 := le_abs_self (cfgL.pts i).2
        have hR1 := neg_abs_le (cfgR.pts j).2
        have hCRPos : 0 < coordNormBound cfgR := lt_of_le_of_lt (abs_nonneg _) hRj
        have hCLPos : 0 < coordNormBound cfgL := lt_of_le_of_lt (abs_nonneg _) hLi
        dsimp [dy, B] at hxHigh ⊢; nlinarith
      intro a b c hab hbc
      dsimp [ptsFn, splitFinSum]
      split_ifs with ha hb hc hc hb hc
      · exact cfgL.genPos ⟨a.1, ha⟩ ⟨b.1, hb⟩ ⟨c.1, hc⟩ hab hbc
      · let ia : Fin NL := ⟨a.1, ha⟩
        let ib : Fin NL := ⟨b.1, hb⟩
        let jc : Fin NR := ⟨c.1 - NL, by omega⟩
        have hiab : ia < ib := hab
        have hSL : cfgL.slope ia ib < M := by
          have h1 := le_abs_self (cfgL.slope ia ib)
          have h2 := abs_slope_lt_maxAbsSlopeBound cfgL ia ib
          have h3 := lt_of_le_of_lt (abs_nonneg _) (abs_slope_lt_maxAbsSlopeBound cfgR jc jc)
          dsimp [M]; linarith
        have hltS := lt_trans hSL (hCrossSlope ib jc)
        unfold OrderedPlanarConfig.slope at hltS
        have hdx1 : 0 < (cfgL.pts ib).1 - (cfgL.pts ia).1 := sub_pos.mpr (cfgL.xStrictMono hiab)
        have hdx2 : 0 < ((cfgR.pts jc).1 + dx) - (cfgL.pts ib).1 := by linarith [(hCrossX ib jc).1]
        rw [div_lt_div_iff₀ hdx1 hdx2] at hltS
        unfold orient; dsimp; linarith
      · exfalso; omega
      · let ia : Fin NL := ⟨a.1, ha⟩
        let jb : Fin NR := ⟨b.1 - NL, by omega⟩
        let jc : Fin NR := ⟨c.1 - NL, by omega⟩
        have hjbc : jb < jc := by change b.1 - NL < c.1 - NL; omega
        have hSR : cfgR.slope jb jc < M := by
          have h1 := le_abs_self (cfgR.slope jb jc)
          have h2 := abs_slope_lt_maxAbsSlopeBound cfgR jb jc
          have h3 := lt_of_le_of_lt (abs_nonneg _) (abs_slope_lt_maxAbsSlopeBound cfgL ia ia)
          dsimp [M]; linarith
        have hgtS := lt_trans hSR (hCrossSlope ia jb)
        unfold OrderedPlanarConfig.slope at hgtS
        have hdx1 : 0 < ((cfgR.pts jb).1 + dx) - (cfgL.pts ia).1 := by linarith [(hCrossX ia jb).1]
        have hdx2 : 0 < (cfgR.pts jc).1 - (cfgR.pts jb).1 := sub_pos.mpr (cfgR.xStrictMono hjbc)
        rw [div_lt_div_iff₀ hdx2 hdx1] at hgtS
        unfold orient; dsimp; linarith
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · let ja : Fin NR := ⟨a.1 - NL, by omega⟩
        let jb : Fin NR := ⟨b.1 - NL, by omega⟩
        let jc : Fin NR := ⟨c.1 - NL, by omega⟩
        have hjab : ja < jb := by change a.1 - NL < b.1 - NL; omega
        have hjbc : jb < jc := by change b.1 - NL < c.1 - NL; omega
        have hEqOr : orient ((cfgR.pts ja).1 + dx, (cfgR.pts ja).2 + dy)
            ((cfgR.pts jb).1 + dx, (cfgR.pts jb).2 + dy)
            ((cfgR.pts jc).1 + dx, (cfgR.pts jc).2 + dy) =
            orient (cfgR.pts ja) (cfgR.pts jb) (cfgR.pts jc) := by
          unfold orient; dsimp; ring
        rw [hEqOr]
        exact cfgR.genPos ja jb jc hjab hjbc }

lemma cupArcAppend_left_cupTriple {NL NR : ℕ}
    (cfgL : OrderedPlanarConfig NL) (cfgR : OrderedPlanarConfig NR)
    {ia ib ic : Fin NL} :
    (cupArcAppend cfgL cfgR).CupTriple
      (Fin.castAdd NR ia) (Fin.castAdd NR ib) (Fin.castAdd NR ic) ↔
      cfgL.CupTriple ia ib ic := by
  unfold OrderedPlanarConfig.CupTriple cupArcAppend
  simp [splitFinSum_inl, fin_castAdd_lt_castAdd_iff]

lemma cupArcAppend_left_capTriple {NL NR : ℕ}
    (cfgL : OrderedPlanarConfig NL) (cfgR : OrderedPlanarConfig NR)
    {ia ib ic : Fin NL} :
    (cupArcAppend cfgL cfgR).CapTriple
      (Fin.castAdd NR ia) (Fin.castAdd NR ib) (Fin.castAdd NR ic) ↔
      cfgL.CapTriple ia ib ic := by
  unfold OrderedPlanarConfig.CapTriple cupArcAppend
  simp [splitFinSum_inl, fin_castAdd_lt_castAdd_iff]

lemma cupArcAppend_right_cupTriple {NL NR : ℕ}
    (cfgL : OrderedPlanarConfig NL) (cfgR : OrderedPlanarConfig NR)
    {ja jb jc : Fin NR} :
    (cupArcAppend cfgL cfgR).CupTriple
      (Fin.natAdd NL ja) (Fin.natAdd NL jb) (Fin.natAdd NL jc) ↔
      cfgR.CupTriple ja jb jc := by
  unfold OrderedPlanarConfig.CupTriple cupArcAppend
  simp only [splitFinSum_inr, fin_natAdd_lt_natAdd_iff]
  have hEq : ∀ a b c : Point, ∀ dx dy : ℝ,
      orient (a.1 + dx, a.2 + dy) (b.1 + dx, b.2 + dy) (c.1 + dx, c.2 + dy) = orient a b c := by
    intro a b c dx dy; unfold orient; dsimp; ring
  rw [hEq]

lemma cupArcAppend_right_capTriple {NL NR : ℕ}
    (cfgL : OrderedPlanarConfig NL) (cfgR : OrderedPlanarConfig NR)
    {ja jb jc : Fin NR} :
    (cupArcAppend cfgL cfgR).CapTriple
      (Fin.natAdd NL ja) (Fin.natAdd NL jb) (Fin.natAdd NL jc) ↔
      cfgR.CapTriple ja jb jc := by
  unfold OrderedPlanarConfig.CapTriple cupArcAppend
  simp only [splitFinSum_inr, fin_natAdd_lt_natAdd_iff]
  have hEq : ∀ a b c : Point, ∀ dx dy : ℝ,
      orient (a.1 + dx, a.2 + dy) (b.1 + dx, b.2 + dy) (c.1 + dx, c.2 + dy) = orient a b c := by
    intro a b c dx dy; unfold orient; dsimp; ring
  rw [hEq]

lemma cupArcAppend_two_left_one_right_cup {NL NR : ℕ}
    (cfgL : OrderedPlanarConfig NL) (cfgR : OrderedPlanarConfig NR)
    {ia ib : Fin NL} (hi : ia < ib) (j : Fin NR) :
    (cupArcAppend cfgL cfgR).CupTriple
      (Fin.castAdd NR ia) (Fin.castAdd NR ib) (Fin.natAdd NL j) := by
  have h12 : Fin.castAdd NR ia < Fin.castAdd NR ib := fin_castAdd_lt_castAdd_iff.mpr hi
  have h23 : Fin.castAdd NR ib < Fin.natAdd NL j := fin_castAdd_lt_natAdd ib j
  refine ⟨h12, h23, ?_⟩
  unfold cupArcAppend
  simp only [splitFinSum_inl, splitFinSum_inr]
  let B : ℝ := coordNormBound cfgL + coordNormBound cfgR
  let M : ℝ := maxAbsSlopeBound cfgL + maxAbsSlopeBound cfgR
  let dx : ℝ := 2 * B + 1
  let dy : ℝ := (M + 1) * (4 * B + 1) + 2 * B + 1
  change 0 < orient (cfgL.pts ia) (cfgL.pts ib) ((cfgR.pts j).1 + dx, (cfgR.pts j).2 + dy)
  have hLix := (abs_coord_lt_coordNormBound cfgL ib).1
  have hLiy := (abs_coord_lt_coordNormBound cfgL ib).2
  have hRjx := (abs_coord_lt_coordNormBound cfgR j).1
  have hRjy := (abs_coord_lt_coordNormBound cfgR j).2
  have hL1 := neg_abs_le (cfgL.pts ib).1
  have hL2 := le_abs_self (cfgL.pts ib).1
  have hLy2 := le_abs_self (cfgL.pts ib).2
  have hRx1 := neg_abs_le (cfgR.pts j).1
  have hRx2 := le_abs_self (cfgR.pts j).1
  have hRy1 := neg_abs_le (cfgR.pts j).2
  have hCRPos : 0 < coordNormBound cfgR := lt_of_le_of_lt (abs_nonneg _) hRjx
  have hCLPos : 0 < coordNormBound cfgL := lt_of_le_of_lt (abs_nonneg _) hLix
  have hxLow : 1 < ((cfgR.pts j).1 + dx) - (cfgL.pts ib).1 := by dsimp [dx, B]; linarith
  have hxHigh : ((cfgR.pts j).1 + dx) - (cfgL.pts ib).1 < 4 * B + 1 := by dsimp [dx, B]; linarith
  have hMPos : 0 < M := by
    have hA := lt_of_le_of_lt (abs_nonneg _) (abs_slope_lt_maxAbsSlopeBound cfgL ia ib)
    have hB := lt_of_le_of_lt (abs_nonneg _) (abs_slope_lt_maxAbsSlopeBound cfgR j j)
    dsimp [M]; linarith
  have hCrossS : M < (((cfgR.pts j).2 + dy) - (cfgL.pts ib).2) /
      (((cfgR.pts j).1 + dx) - (cfgL.pts ib).1) := by
    rw [lt_div_iff₀ (by linarith)]
    dsimp [dy, B] at hxHigh ⊢; nlinarith
  have hSL : cfgL.slope ia ib < M := by
    have h1 := le_abs_self (cfgL.slope ia ib)
    have h2 := abs_slope_lt_maxAbsSlopeBound cfgL ia ib
    have h3 := lt_of_le_of_lt (abs_nonneg _) (abs_slope_lt_maxAbsSlopeBound cfgR j j)
    dsimp [M]; linarith
  have hlt := lt_trans hSL hCrossS
  unfold OrderedPlanarConfig.slope at hlt
  have hdx1 : 0 < (cfgL.pts ib).1 - (cfgL.pts ia).1 := sub_pos.mpr (cfgL.xStrictMono hi)
  rw [div_lt_div_iff₀ hdx1 (by linarith)] at hlt
  unfold orient; dsimp; linarith

lemma cupArcAppend_one_left_two_right_cap {NL NR : ℕ}
    (cfgL : OrderedPlanarConfig NL) (cfgR : OrderedPlanarConfig NR)
    (i : Fin NL) {ja jb : Fin NR} (hj : ja < jb) :
    (cupArcAppend cfgL cfgR).CapTriple
      (Fin.castAdd NR i) (Fin.natAdd NL ja) (Fin.natAdd NL jb) := by
  have h12 : Fin.castAdd NR i < Fin.natAdd NL ja := fin_castAdd_lt_natAdd i ja
  have h23 : Fin.natAdd NL ja < Fin.natAdd NL jb := fin_natAdd_lt_natAdd_iff.mpr hj
  refine ⟨h12, h23, ?_⟩
  unfold cupArcAppend
  simp only [splitFinSum_inl, splitFinSum_inr]
  let B : ℝ := coordNormBound cfgL + coordNormBound cfgR
  let M : ℝ := maxAbsSlopeBound cfgL + maxAbsSlopeBound cfgR
  let dx : ℝ := 2 * B + 1
  let dy : ℝ := (M + 1) * (4 * B + 1) + 2 * B + 1
  change orient (cfgL.pts i) ((cfgR.pts ja).1 + dx, (cfgR.pts ja).2 + dy)
      ((cfgR.pts jb).1 + dx, (cfgR.pts jb).2 + dy) < 0
  have hLix := (abs_coord_lt_coordNormBound cfgL i).1
  have hLiy := (abs_coord_lt_coordNormBound cfgL i).2
  have hRjx := (abs_coord_lt_coordNormBound cfgR ja).1
  have hRjy := (abs_coord_lt_coordNormBound cfgR ja).2
  have hLx1 := neg_abs_le (cfgL.pts i).1
  have hLx2 := le_abs_self (cfgL.pts i).1
  have hLy2 := le_abs_self (cfgL.pts i).2
  have hRx1 := neg_abs_le (cfgR.pts ja).1
  have hRx2 := le_abs_self (cfgR.pts ja).1
  have hRy1 := neg_abs_le (cfgR.pts ja).2
  have hCRPos : 0 < coordNormBound cfgR := lt_of_le_of_lt (abs_nonneg _) hRjx
  have hCLPos : 0 < coordNormBound cfgL := lt_of_le_of_lt (abs_nonneg _) hLix
  have hxLow : 1 < ((cfgR.pts ja).1 + dx) - (cfgL.pts i).1 := by dsimp [dx, B]; linarith
  have hxHigh : ((cfgR.pts ja).1 + dx) - (cfgL.pts i).1 < 4 * B + 1 := by dsimp [dx, B]; linarith
  have hMPos : 0 < M := by
    have hA := lt_of_le_of_lt (abs_nonneg _) (abs_slope_lt_maxAbsSlopeBound cfgL i i)
    have hB := lt_of_le_of_lt (abs_nonneg _) (abs_slope_lt_maxAbsSlopeBound cfgR ja jb)
    dsimp [M]; linarith
  have hCrossS : M < (((cfgR.pts ja).2 + dy) - (cfgL.pts i).2) /
      (((cfgR.pts ja).1 + dx) - (cfgL.pts i).1) := by
    rw [lt_div_iff₀ (by linarith)]
    dsimp [dy, B] at hxHigh ⊢; nlinarith
  have hSR : cfgR.slope ja jb < M := by
    have h1 := le_abs_self (cfgR.slope ja jb)
    have h2 := abs_slope_lt_maxAbsSlopeBound cfgR ja jb
    have h3 := lt_of_le_of_lt (abs_nonneg _) (abs_slope_lt_maxAbsSlopeBound cfgL i i)
    dsimp [M]; linarith
  have hgt := lt_trans hSR hCrossS
  unfold OrderedPlanarConfig.slope at hgt
  have hdx2 : 0 < (cfgR.pts jb).1 - (cfgR.pts ja).1 := sub_pos.mpr (cfgR.xStrictMono hj)
  rw [div_lt_div_iff₀ hdx2 (by linarith)] at hgt
  unfold orient; dsimp; linarith

lemma eq_castAdd_or_natAdd {NL NR : ℕ} (k : Fin (NL + NR)) :
    (∃ i : Fin NL, k = Fin.castAdd NR i) ∨ (∃ j : Fin NR, k = Fin.natAdd NL j) := by
  by_cases h : k.1 < NL
  · exact Or.inl ⟨⟨k.1, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨k.1 - NL, by omega⟩, Fin.ext (by simp; omega)⟩

/-- General left/right chain splitting whenever `(L, L, R)` triples are cups and `(L, R, R)`
triples are caps (holding both for `cupArcAppend` and for arbitrary deep-below partitions). -/
lemma cupChain_split_of_deep_below {NL NR : ℕ}
    {cfg : OrderedPlanarConfig (NL + NR)}
    {cfgL : OrderedPlanarConfig NL} {cfgR : OrderedPlanarConfig NR}
    (hLeftCup : ∀ {ia ib ic : Fin NL},
      cfg.CupTriple (Fin.castAdd NR ia) (Fin.castAdd NR ib) (Fin.castAdd NR ic) →
      cfgL.CupTriple ia ib ic)
    (hRightCup : ∀ {ja jb jc : Fin NR},
      cfg.CupTriple (Fin.natAdd NL ja) (Fin.natAdd NL jb) (Fin.natAdd NL jc) →
      cfgR.CupTriple ja jb jc)
    (hLRR : ∀ (i : Fin NL) {ja jb : Fin NR}, ja < jb →
      cfg.CapTriple (Fin.castAdd NR i) (Fin.natAdd NL ja) (Fin.natAdd NL jb))
    {U : List (Fin (NL + NR))} (hCup : IsCupChain cfg U) :
    ∃ (UL : List (Fin NL)) (UR : List (Fin NR)),
      IsCupChain cfgL UL ∧ IsCupChain cfgR UR ∧
      U = UL.map (Fin.castAdd NR) ++ UR.map (Fin.natAdd NL) ∧
      (UL ≠ [] → UR.length ≤ 1) := by
  let UL : List (Fin NL) := U.filterMap (fun k =>
    match splitFinSum k with | Sum.inl i => some i | Sum.inr _ => none)
  let UR : List (Fin NR) := U.filterMap (fun k =>
    match splitFinSum k with | Sum.inl _ => none | Sum.inr j => some j)
  have hMemUL : ∀ i : Fin NL, i ∈ UL ↔ Fin.castAdd NR i ∈ U := by
    intro i; simp only [UL, List.mem_filterMap]
    constructor
    · rintro ⟨k, hkU, hkEq⟩
      rcases eq_castAdd_or_natAdd k with ⟨i', rfl⟩ | ⟨j', rfl⟩
      · rw [splitFinSum_inl] at hkEq; simp at hkEq; rwa [← hkEq]
      · rw [splitFinSum_inr] at hkEq; simp at hkEq
    · intro hiU; exact ⟨Fin.castAdd NR i, hiU, by rw [splitFinSum_inl]⟩
  have hMemUR : ∀ j : Fin NR, j ∈ UR ↔ Fin.natAdd NL j ∈ U := by
    intro j; simp only [UR, List.mem_filterMap]
    constructor
    · rintro ⟨k, hkU, hkEq⟩
      rcases eq_castAdd_or_natAdd k with ⟨i', rfl⟩ | ⟨j', rfl⟩
      · rw [splitFinSum_inl] at hkEq; simp at hkEq
      · rw [splitFinSum_inr] at hkEq; simp at hkEq; rwa [← hkEq]
    · intro hjU; exact ⟨Fin.natAdd NL j, hjU, by rw [splitFinSum_inr]⟩
  have hPwUL : UL.Pairwise (· < ·) := by
    have hPw := hCup.pairwise_lt
    clear hCup hMemUL hMemUR
    induction U with
    | nil => exact List.Pairwise.nil
    | cons k rest ih =>
      have hCons := List.pairwise_cons.mp hPw
      dsimp [UL]
      rcases eq_castAdd_or_natAdd k with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp only [List.filterMap_cons, splitFinSum_inl]
        refine List.Pairwise.cons ?_ (ih hCons.2)
        intro i' hi'
        rcases List.mem_filterMap.mp hi' with ⟨k', hk', hkEq'⟩
        rcases eq_castAdd_or_natAdd k' with ⟨i2, rfl⟩ | ⟨j2, rfl⟩
        · rw [splitFinSum_inl] at hkEq'; simp at hkEq'; subst hkEq'
          exact fin_castAdd_lt_castAdd_iff.mp (hCons.1 _ hk')
        · rw [splitFinSum_inr] at hkEq'; simp at hkEq'
      · simp only [List.filterMap_cons, splitFinSum_inr]
        exact ih hCons.2
  have hPwUR : UR.Pairwise (· < ·) := by
    have hPw := hCup.pairwise_lt
    clear hCup hMemUL hMemUR hPwUL
    induction U with
    | nil => exact List.Pairwise.nil
    | cons k rest ih =>
      have hCons := List.pairwise_cons.mp hPw
      dsimp [UR]
      rcases eq_castAdd_or_natAdd k with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp only [List.filterMap_cons, splitFinSum_inl]
        exact ih hCons.2
      · simp only [List.filterMap_cons, splitFinSum_inr]
        refine List.Pairwise.cons ?_ (ih hCons.2)
        intro j' hj'
        rcases List.mem_filterMap.mp hj' with ⟨k', hk', hkEq'⟩
        rcases eq_castAdd_or_natAdd k' with ⟨i2, rfl⟩ | ⟨j2, rfl⟩
        · rw [splitFinSum_inl] at hkEq'; simp at hkEq'
        · rw [splitFinSum_inr] at hkEq'; simp at hkEq'; subst hkEq'
          exact fin_natAdd_lt_natAdd_iff.mp (hCons.1 _ hk')
  have hAppendPw : (UL.map (Fin.castAdd NR) ++ UR.map (Fin.natAdd NL)).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨List.Pairwise.map _ (fun _ _ h => fin_castAdd_lt_castAdd_iff.mpr h) hPwUL,
      List.Pairwise.map _ (fun _ _ h => fin_natAdd_lt_natAdd_iff.mpr h) hPwUR, ?_⟩
    intro x hx y hy
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
    exact fin_castAdd_lt_natAdd i j
  have hUEq : U = UL.map (Fin.castAdd NR) ++ UR.map (Fin.natAdd NL) := by
    refine list_eq_of_pairwise_lt_of_mem_iff hCup.pairwise_lt hAppendPw ?_
    intro k
    rw [List.mem_append, List.mem_map, List.mem_map]
    rcases eq_castAdd_or_natAdd k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · constructor
      · intro hi; exact Or.inl ⟨i, (hMemUL i).mpr hi, rfl⟩
      · rintro (⟨i', hi', hEq⟩ | ⟨j', _, hEq⟩)
        · have : i' = i := Fin.ext (by simpa using congrArg Fin.val hEq)
          subst this; exact (hMemUL i').mp hi'
        · exfalso; have := fin_castAdd_lt_natAdd i j'; rw [hEq] at this; exact lt_irrefl _ this
    · constructor
      · intro hj; exact Or.inr ⟨j, (hMemUR j).mpr hj, rfl⟩
      · rintro (⟨i', _, hEq⟩ | ⟨j', hj', hEq⟩)
        · exfalso; have := fin_castAdd_lt_natAdd i' j; rw [hEq] at this; exact lt_irrefl _ this
        · have : j' = j := Fin.ext (by have hv := congrArg Fin.val hEq; simp at hv; exact hv)
          subst this; exact (hMemUR j').mp hj'
  have hULCup : IsCupChain cfgL UL := by
    refine isCupChain_of_pairwise_all_triples UL hPwUL ?_
    intro ia hia ib hib ic hic h12 h23
    exact hLeftCup (hCup.all_triples _ ((hMemUL ia).mp hia) _ ((hMemUL ib).mp hib)
      _ ((hMemUL ic).mp hic) (fin_castAdd_lt_castAdd_iff.mpr h12) (fin_castAdd_lt_castAdd_iff.mpr h23))
  have hURCup : IsCupChain cfgR UR := by
    refine isCupChain_of_pairwise_all_triples UR hPwUR ?_
    intro ja hja jb hjb jc hjc h12 h23
    exact hRightCup (hCup.all_triples _ ((hMemUR ja).mp hja) _ ((hMemUR jb).mp hjb)
      _ ((hMemUR jc).mp hjc) (fin_natAdd_lt_natAdd_iff.mpr h12) (fin_natAdd_lt_natAdd_iff.mpr h23))
  refine ⟨UL, UR, hULCup, hURCup, hUEq, ?_⟩
  intro hULNe
  by_contra hURGt
  cases hEqL : UL with
  | nil => exact hULNe hEqL
  | cons i0 _ =>
    cases hEqR : UR with
    | nil => rw [hEqR] at hURGt; simp at hURGt
    | cons j1 tR =>
      cases tR with
      | nil => rw [hEqR] at hURGt; simp at hURGt
      | cons j2 _ =>
        have hi0 : Fin.castAdd NR i0 ∈ U := (hMemUL i0).mp (by rw [hEqL]; simp)
        have hj1 : Fin.natAdd NL j1 ∈ U := (hMemUR j1).mp (by rw [hEqR]; simp)
        have hj2 : Fin.natAdd NL j2 ∈ U := (hMemUR j2).mp (by rw [hEqR]; simp)
        have hj12 : j1 < j2 := by
          rw [hEqR] at hPwUR; exact (List.pairwise_cons.mp hPwUR).1 j2 (by simp)
        have hCupT := hCup.all_triples _ hi0 _ hj1 _ hj2
          (fin_castAdd_lt_natAdd i0 j1) (fin_natAdd_lt_natAdd_iff.mpr hj12)
        exact cfg.not_cupTriple_and_capTriple ⟨hCupT, hLRR i0 hj12⟩

lemma capChain_split_of_deep_below {NL NR : ℕ}
    {cfg : OrderedPlanarConfig (NL + NR)}
    {cfgL : OrderedPlanarConfig NL} {cfgR : OrderedPlanarConfig NR}
    (hLeftCap : ∀ {ia ib ic : Fin NL},
      cfg.CapTriple (Fin.castAdd NR ia) (Fin.castAdd NR ib) (Fin.castAdd NR ic) →
      cfgL.CapTriple ia ib ic)
    (hRightCap : ∀ {ja jb jc : Fin NR},
      cfg.CapTriple (Fin.natAdd NL ja) (Fin.natAdd NL jb) (Fin.natAdd NL jc) →
      cfgR.CapTriple ja jb jc)
    (hLLR : ∀ {ia ib : Fin NL}, ia < ib → ∀ (j : Fin NR),
      cfg.CupTriple (Fin.castAdd NR ia) (Fin.castAdd NR ib) (Fin.natAdd NL j))
    {A : List (Fin (NL + NR))} (hCap : IsCapChain cfg A) :
    ∃ (AL : List (Fin NL)) (AR : List (Fin NR)),
      IsCapChain cfgL AL ∧ IsCapChain cfgR AR ∧
      A = AL.map (Fin.castAdd NR) ++ AR.map (Fin.natAdd NL) ∧
      (AR ≠ [] → AL.length ≤ 1) := by
  let AL : List (Fin NL) := A.filterMap (fun k =>
    match splitFinSum k with | Sum.inl i => some i | Sum.inr _ => none)
  let AR : List (Fin NR) := A.filterMap (fun k =>
    match splitFinSum k with | Sum.inl _ => none | Sum.inr j => some j)
  have hMemAL : ∀ i : Fin NL, i ∈ AL ↔ Fin.castAdd NR i ∈ A := by
    intro i; simp only [AL, List.mem_filterMap]
    constructor
    · rintro ⟨k, hkA, hkEq⟩
      rcases eq_castAdd_or_natAdd k with ⟨i', rfl⟩ | ⟨j', rfl⟩
      · rw [splitFinSum_inl] at hkEq; simp at hkEq; rwa [← hkEq]
      · rw [splitFinSum_inr] at hkEq; simp at hkEq
    · intro hiA; exact ⟨Fin.castAdd NR i, hiA, by rw [splitFinSum_inl]⟩
  have hMemAR : ∀ j : Fin NR, j ∈ AR ↔ Fin.natAdd NL j ∈ A := by
    intro j; simp only [AR, List.mem_filterMap]
    constructor
    · rintro ⟨k, hkA, hkEq⟩
      rcases eq_castAdd_or_natAdd k with ⟨i', rfl⟩ | ⟨j', rfl⟩
      · rw [splitFinSum_inl] at hkEq; simp at hkEq
      · rw [splitFinSum_inr] at hkEq; simp at hkEq; rwa [← hkEq]
    · intro hjA; exact ⟨Fin.natAdd NL j, hjA, by rw [splitFinSum_inr]⟩
  have hPwAL : AL.Pairwise (· < ·) := by
    have hPw := hCap.pairwise_lt
    clear hCap hMemAL hMemAR
    induction A with
    | nil => exact List.Pairwise.nil
    | cons k rest ih =>
      have hCons := List.pairwise_cons.mp hPw
      dsimp [AL]
      rcases eq_castAdd_or_natAdd k with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp only [List.filterMap_cons, splitFinSum_inl]
        refine List.Pairwise.cons ?_ (ih hCons.2)
        intro i' hi'
        rcases List.mem_filterMap.mp hi' with ⟨k', hk', hkEq'⟩
        rcases eq_castAdd_or_natAdd k' with ⟨i2, rfl⟩ | ⟨j2, rfl⟩
        · rw [splitFinSum_inl] at hkEq'; simp at hkEq'; subst hkEq'
          exact fin_castAdd_lt_castAdd_iff.mp (hCons.1 _ hk')
        · rw [splitFinSum_inr] at hkEq'; simp at hkEq'
      · simp only [List.filterMap_cons, splitFinSum_inr]
        exact ih hCons.2
  have hPwAR : AR.Pairwise (· < ·) := by
    have hPw := hCap.pairwise_lt
    clear hCap hMemAL hMemAR hPwAL
    induction A with
    | nil => exact List.Pairwise.nil
    | cons k rest ih =>
      have hCons := List.pairwise_cons.mp hPw
      dsimp [AR]
      rcases eq_castAdd_or_natAdd k with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp only [List.filterMap_cons, splitFinSum_inl]
        exact ih hCons.2
      · simp only [List.filterMap_cons, splitFinSum_inr]
        refine List.Pairwise.cons ?_ (ih hCons.2)
        intro j' hj'
        rcases List.mem_filterMap.mp hj' with ⟨k', hk', hkEq'⟩
        rcases eq_castAdd_or_natAdd k' with ⟨i2, rfl⟩ | ⟨j2, rfl⟩
        · rw [splitFinSum_inl] at hkEq'; simp at hkEq'
        · rw [splitFinSum_inr] at hkEq'; simp at hkEq'; subst hkEq'
          exact fin_natAdd_lt_natAdd_iff.mp (hCons.1 _ hk')
  have hAppendPw : (AL.map (Fin.castAdd NR) ++ AR.map (Fin.natAdd NL)).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨List.Pairwise.map _ (fun _ _ h => fin_castAdd_lt_castAdd_iff.mpr h) hPwAL,
      List.Pairwise.map _ (fun _ _ h => fin_natAdd_lt_natAdd_iff.mpr h) hPwAR, ?_⟩
    intro x hx y hy
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
    exact fin_castAdd_lt_natAdd i j
  have hAEq : A = AL.map (Fin.castAdd NR) ++ AR.map (Fin.natAdd NL) := by
    refine list_eq_of_pairwise_lt_of_mem_iff hCap.pairwise_lt hAppendPw ?_
    intro k
    rw [List.mem_append, List.mem_map, List.mem_map]
    rcases eq_castAdd_or_natAdd k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · constructor
      · intro hi; exact Or.inl ⟨i, (hMemAL i).mpr hi, rfl⟩
      · rintro (⟨i', hi', hEq⟩ | ⟨j', _, hEq⟩)
        · have : i' = i := Fin.ext (by simpa using congrArg Fin.val hEq)
          subst this; exact (hMemAL i').mp hi'
        · exfalso; have := fin_castAdd_lt_natAdd i j'; rw [hEq] at this; exact lt_irrefl _ this
    · constructor
      · intro hj; exact Or.inr ⟨j, (hMemAR j).mpr hj, rfl⟩
      · rintro (⟨i', _, hEq⟩ | ⟨j', hj', hEq⟩)
        · exfalso; have := fin_castAdd_lt_natAdd i' j; rw [hEq] at this; exact lt_irrefl _ this
        · have : j' = j := Fin.ext (by have hv := congrArg Fin.val hEq; simp at hv; exact hv)
          subst this; exact (hMemAR j').mp hj'
  have hALCap : IsCapChain cfgL AL := by
    refine isCapChain_of_pairwise_all_triples AL hPwAL ?_
    intro ia hia ib hib ic hic h12 h23
    exact hLeftCap (hCap.all_triples _ ((hMemAL ia).mp hia) _ ((hMemAL ib).mp hib)
      _ ((hMemAL ic).mp hic) (fin_castAdd_lt_castAdd_iff.mpr h12) (fin_castAdd_lt_castAdd_iff.mpr h23))
  have hARCap : IsCapChain cfgR AR := by
    refine isCapChain_of_pairwise_all_triples AR hPwAR ?_
    intro ja hja jb hjb jc hjc h12 h23
    exact hRightCap (hCap.all_triples _ ((hMemAR ja).mp hja) _ ((hMemAR jb).mp hjb)
      _ ((hMemAR jc).mp hjc) (fin_natAdd_lt_natAdd_iff.mpr h12) (fin_natAdd_lt_natAdd_iff.mpr h23))
  refine ⟨AL, AR, hALCap, hARCap, hAEq, ?_⟩
  intro hARNe
  by_contra hALGt
  cases hEqR : AR with
  | nil => exact hARNe hEqR
  | cons j0 _ =>
    cases hEqL : AL with
    | nil => rw [hEqL] at hALGt; simp at hALGt
    | cons i1 tL =>
      cases tL with
      | nil => rw [hEqL] at hALGt; simp at hALGt
      | cons i2 _ =>
        have hi1 : Fin.castAdd NR i1 ∈ A := (hMemAL i1).mp (by rw [hEqL]; simp)
        have hi2 : Fin.castAdd NR i2 ∈ A := (hMemAL i2).mp (by rw [hEqL]; simp)
        have hj0 : Fin.natAdd NL j0 ∈ A := (hMemAR j0).mp (by rw [hEqR]; simp)
        have hi12 : i1 < i2 := by
          rw [hEqL] at hPwAL; exact (List.pairwise_cons.mp hPwAL).1 i2 (by simp)
        have hCapT := hCap.all_triples _ hi1 _ hi2 _ hj0
          (fin_castAdd_lt_castAdd_iff.mpr hi12) (fin_castAdd_lt_natAdd i2 j0)
        exact cfg.not_cupTriple_and_capTriple ⟨hLLR hi12 j0, hCapT⟩

lemma cupChain_split_cupArcAppend {NL NR : ℕ}
    {cfgL : OrderedPlanarConfig NL} {cfgR : OrderedPlanarConfig NR}
    {U : List (Fin (NL + NR))} (hCup : IsCupChain (cupArcAppend cfgL cfgR) U) :
    ∃ (UL : List (Fin NL)) (UR : List (Fin NR)),
      IsCupChain cfgL UL ∧ IsCupChain cfgR UR ∧
      U = UL.map (Fin.castAdd NR) ++ UR.map (Fin.natAdd NL) ∧
      (UL ≠ [] → UR.length ≤ 1) :=
  cupChain_split_of_deep_below
    (fun h => (cupArcAppend_left_cupTriple cfgL cfgR).mp h)
    (fun h => (cupArcAppend_right_cupTriple cfgL cfgR).mp h)
    (fun i _ _ hj => cupArcAppend_one_left_two_right_cap cfgL cfgR i hj)
    hCup

lemma capChain_split_cupArcAppend {NL NR : ℕ}
    {cfgL : OrderedPlanarConfig NL} {cfgR : OrderedPlanarConfig NR}
    {A : List (Fin (NL + NR))} (hCap : IsCapChain (cupArcAppend cfgL cfgR) A) :
    ∃ (AL : List (Fin NL)) (AR : List (Fin NR)),
      IsCapChain cfgL AL ∧ IsCapChain cfgR AR ∧
      A = AL.map (Fin.castAdd NR) ++ AR.map (Fin.natAdd NL) ∧
      (AR ≠ [] → AL.length ≤ 1) :=
  capChain_split_of_deep_below
    (fun h => (cupArcAppend_left_capTriple cfgL cfgR).mp h)
    (fun h => (cupArcAppend_right_capTriple cfgL cfgR).mp h)
    (fun hi j => cupArcAppend_two_left_one_right_cup cfgL cfgR hi j)
    hCap

/-- Single-point configuration `OrderedPlanarConfig 1`. -/
def singletonPlanarConfig : OrderedPlanarConfig 1 where
  pts := fun _ => (0, 0)
  xStrictMono := fun _ _ h => by omega
  genPos := fun _ _ _ h _ => by omega

/-- Cast an `OrderedPlanarConfig M` along a cardinality equality `h : M = N`. -/
def castOrderedPlanarConfig {M N : ℕ} (h : M = N) (cfg : OrderedPlanarConfig M) :
    OrderedPlanarConfig N where
  pts := fun i => cfg.pts (i.cast h.symm)
  xStrictMono := fun _ _ hlt => cfg.xStrictMono hlt
  genPos := fun _ _ _ h12 h23 => cfg.genPos _ _ _ h12 h23

lemma castOrderedPlanarConfig_cupChain {M N : ℕ} (h : M = N)
    {cfg : OrderedPlanarConfig M} {l : List (Fin N)}
    (hCup : IsCupChain (castOrderedPlanarConfig h cfg) l) :
    IsCupChain cfg (l.map (Fin.cast h.symm)) := by
  induction hCup with
  | nil => exact IsCupChain.nil
  | single _ => exact IsCupChain.single _
  | pair _ _ hab => exact IsCupChain.pair _ _ hab
  | cons _ _ _ _ hTurn _ ih =>
    exact IsCupChain.cons _ _ _ _ ⟨hTurn.1, hTurn.2.1, hTurn.2.2⟩ ih

lemma castOrderedPlanarConfig_capChain {M N : ℕ} (h : M = N)
    {cfg : OrderedPlanarConfig M} {l : List (Fin N)}
    (hCap : IsCapChain (castOrderedPlanarConfig h cfg) l) :
    IsCapChain cfg (l.map (Fin.cast h.symm)) := by
  induction hCap with
  | nil => exact IsCapChain.nil
  | single _ => exact IsCapChain.single _
  | pair _ _ hab => exact IsCapChain.pair _ _ hab
  | cons _ _ _ _ hTurn _ ih =>
    exact IsCapChain.cons _ _ _ _ ⟨hTurn.1, hTurn.2.1, hTurn.2.2⟩ ih

/-- **Constructive Erdős–Szekeres Cap–Cup Block** `esCapCupBlock p q` of size `(p + q).choose p`
avoiding `(p + 2)`-caps and `(q + 2)`-cups. -/
lemma choose_zero_base (q : ℕ) : 1 = (0 + q).choose 0 :=
  (Nat.choose_zero_right (0 + q)).symm

lemma choose_right_zero_base (p : ℕ) : 1 = (p + 1 + 0).choose (p + 1) := by
  rw [Nat.add_zero, Nat.choose_self]

lemma choose_step_eq (p q : ℕ) :
    ((p + 1 + q).choose (p + 1)) + ((p + (q + 1)).choose p) =
      ((p + 1 + (q + 1)).choose (p + 1)) := by
  have h1 : p + 1 + q = p + q + 1 := by omega
  have h2 : p + (q + 1) = p + q + 1 := by omega
  have h3 : p + 1 + (q + 1) = p + q + 2 := by omega
  rw [h1, h2, h3, add_comm ((p + q + 1).choose (p + 1)), ← Nat.choose_succ_succ (p + q + 1) p]

noncomputable def esCapCupBlock : ∀ (p q : ℕ), OrderedPlanarConfig ((p + q).choose p)
  | 0, q => castOrderedPlanarConfig (choose_zero_base q) singletonPlanarConfig
  | p + 1, 0 => castOrderedPlanarConfig (choose_right_zero_base p) singletonPlanarConfig
  | p + 1, q + 1 =>
    castOrderedPlanarConfig (choose_step_eq p q)
      (cupArcAppend (esCapCupBlock (p + 1) q) (esCapCupBlock p (q + 1)))

theorem esCapCupBlock_max_chains :
    ∀ (p q : ℕ) (l : List (Fin ((p + q).choose p))),
      (IsCapChain (esCapCupBlock p q) l → l.length ≤ p + 1) ∧
      (IsCupChain (esCapCupBlock p q) l → l.length ≤ q + 1)
  | 0, q, l => by
    constructor
    · intro hCap
      unfold esCapCupBlock at hCap
      have hCap1 := castOrderedPlanarConfig_capChain (choose_zero_base q) hCap
      have hc : (l.map (Fin.cast (choose_zero_base q).symm)).toFinset.card ≤ 1 :=
        le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
      rw [List.toFinset_card_of_nodup hCap1.nodup, List.length_map] at hc; omega
    · intro hCup
      unfold esCapCupBlock at hCup
      have hCup1 := castOrderedPlanarConfig_cupChain (choose_zero_base q) hCup
      have hc : (l.map (Fin.cast (choose_zero_base q).symm)).toFinset.card ≤ 1 :=
        le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
      rw [List.toFinset_card_of_nodup hCup1.nodup, List.length_map] at hc; omega
  | p + 1, 0, l => by
    constructor
    · intro hCap
      unfold esCapCupBlock at hCap
      have hCap1 := castOrderedPlanarConfig_capChain (choose_right_zero_base p) hCap
      have hc : (l.map (Fin.cast (choose_right_zero_base p).symm)).toFinset.card ≤ 1 :=
        le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
      rw [List.toFinset_card_of_nodup hCap1.nodup, List.length_map] at hc; omega
    · intro hCup
      unfold esCapCupBlock at hCup
      have hCup1 := castOrderedPlanarConfig_cupChain (choose_right_zero_base p) hCup
      have hc : (l.map (Fin.cast (choose_right_zero_base p).symm)).toFinset.card ≤ 1 :=
        le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
      rw [List.toFinset_card_of_nodup hCup1.nodup, List.length_map] at hc; omega
  | p + 1, q + 1, l => by
    let hChoose := choose_step_eq p q
    constructor
    · intro hCap
      unfold esCapCupBlock at hCap
      have hCap' : IsCapChain (cupArcAppend (esCapCupBlock (p + 1) q) (esCapCupBlock p (q + 1)))
          (l.map (Fin.cast hChoose.symm)) :=
        castOrderedPlanarConfig_capChain hChoose hCap
      obtain ⟨AL, AR, hALCap, hARCap, hEq, hIfR⟩ := capChain_split_cupArcAppend hCap'
      have hLenEq : l.length = AL.length + AR.length := by
        have := congrArg List.length hEq; simp at this; exact this
      have hIHL := (esCapCupBlock_max_chains (p + 1) q AL).1 hALCap
      have hIHR := (esCapCupBlock_max_chains p (q + 1) AR).1 hARCap
      by_cases hR : AR = []
      · subst hR; simp at hLenEq; omega
      · have := hIfR hR; omega
    · intro hCup
      unfold esCapCupBlock at hCup
      have hCup' : IsCupChain (cupArcAppend (esCapCupBlock (p + 1) q) (esCapCupBlock p (q + 1)))
          (l.map (Fin.cast hChoose.symm)) :=
        castOrderedPlanarConfig_cupChain hChoose hCup
      obtain ⟨UL, UR, hULCup, hURCup, hEq, hIfL⟩ := cupChain_split_cupArcAppend hCup'
      have hLenEq : l.length = UL.length + UR.length := by
        have := congrArg List.length hEq; simp at this; exact this
      have hIHL := (esCapCupBlock_max_chains (p + 1) q UL).2 hULCup
      have hIHR := (esCapCupBlock_max_chains p (q + 1) UR).2 hURCup
      by_cases hL : UL = []
      · subst hL; simp at hLenEq; omega
      · have := hIfL hL; omega

/-- Size of block `B_i = esCapCupBlock (m - i) i`. Equals `m.choose i` whenever `i ≤ m`. -/
def esBlockSize (m i : ℕ) : ℕ := ((m - i) + i).choose (m - i)

lemma esBlockSize_eq_choose {m i : ℕ} (hi : i ≤ m) : esBlockSize m i = m.choose i := by
  unfold esBlockSize
  rw [Nat.sub_add_cancel hi, Nat.choose_symm hi]

/-- Cumulative point count of `B_{iMin} ⊕ ... ⊕ B_{iMin + cnt}`. -/
def esRangeSize (m iMin : ℕ) : ℕ → ℕ
  | 0 => esBlockSize m iMin
  | cnt + 1 => esRangeSize m iMin cnt + esBlockSize m (iMin + cnt + 1)

lemma esRangeSize_eq_sum {m iMin cnt : ℕ} (h : iMin + cnt ≤ m) :
    esRangeSize m iMin cnt = ∑ t ∈ Finset.range (cnt + 1), m.choose (iMin + t) := by
  induction cnt with
  | zero =>
    simp [esRangeSize, esBlockSize_eq_choose (by omega : iMin ≤ m)]
  | succ c ih =>
    rw [esRangeSize, ih (by omega), esBlockSize_eq_choose (by omega : iMin + c + 1 ≤ m)]
    have hAdd : iMin + (c + 1) = iMin + c + 1 := by omega
    symm
    rw [Finset.sum_range_succ, hAdd]

/-- Explicit planar configuration `esRangeConfig m iMin cnt` concatenating
`B_{iMin}, ..., B_{iMin + cnt}` along a cup arc. -/
noncomputable def esRangeConfig (m iMin : ℕ) : ∀ (cnt : ℕ),
    OrderedPlanarConfig (esRangeSize m iMin cnt)
  | 0 => esCapCupBlock (m - iMin) iMin
  | cnt + 1 => cupArcAppend (esRangeConfig m iMin cnt) (esCapCupBlock (m - (iMin + cnt + 1)) (iMin + cnt + 1))

/-- Maximum convex polygon size in `cupArcAppend cfgL cfgR`: if `cfgL` avoids `(g + 1)`-gons and
`(qL + 1)`-cups, and `cfgR` avoids `(g + 1)`-gons and `(pR + 1)`-caps with `qL + pR ≤ g`,
then `cupArcAppend cfgL cfgR` avoids `(g + 1)`-gons! -/
lemma cupArcAppend_no_convex_ngon {NL NR g qL pR : ℕ}
    {cfgL : OrderedPlanarConfig NL} {cfgR : OrderedPlanarConfig NR}
    (hg : 2 ≤ g + 1)
    (hGonL : ¬ HasConvexNGon (g + 1) cfgL.pointFinset)
    (hGonR : ¬ HasConvexNGon (g + 1) cfgR.pointFinset)
    (hCupL : ∀ l : List (Fin NL), IsCupChain cfgL l → l.length ≤ qL)
    (hCapR : ∀ l : List (Fin NR), IsCapChain cfgR l → l.length ≤ pR)
    (hSum : qL + pR ≤ g) :
    ¬ HasConvexNGon (g + 1) (cupArcAppend cfgL cfgR).pointFinset := by
  let cfg := cupArcAppend cfgL cfgR
  rintro ⟨T, hTSub, hTCard, hTConv⟩
  let I : Finset (Fin (NL + NR)) := Finset.univ.filter (fun k => cfg.pts k ∈ T)
  have hIImg : I.image cfg.pts = T := by
    ext p; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hp; rcases Finset.mem_image.mp (hTSub hp) with ⟨k, _, rfl⟩; exact ⟨k, hp, rfl⟩
  rw [← hIImg] at hTCard hTConv
  have hICard : I.card = g + 1 := by
    rwa [Finset.card_image_of_injective _ cfg.pts_injective] at hTCard
  obtain ⟨a, b, U, A, hab, hUHead, hULast, hAHead, hALast, hUCup, hACap, hUnionI, hLenSum⟩ :=
    inConvexPosition_decomposes_into_cup_and_cap cfg (by omega : 2 ≤ I.card) hTConv
  obtain ⟨UL, UR, hULCup, hURCup, hUEq, hUIfL⟩ := cupChain_split_cupArcAppend hUCup
  obtain ⟨AL, AR, hALCap, hARCap, hAEq, hAIfR⟩ := capChain_split_cupArcAppend hACap
  have hUBds := list_head_last_bounds_of_pairwise_lt hUCup.pairwise_lt hUHead hULast
  have hABds := list_head_last_bounds_of_pairwise_lt hACap.pairwise_lt hAHead hALast
  rcases eq_castAdd_or_natAdd b with ⟨ib, rfl⟩ | ⟨jb, rfl⟩
  · -- Rightmost vertex `b` lies in `L`, so EVERY vertex `z ∈ I` satisfies `z ≤ b < NL`, i.e. lies in `L`!
    have hURNil : UR = [] := by
      cases hEq : UR with
      | nil => rfl
      | cons j0 _ =>
        have hj0U : Fin.natAdd NL j0 ∈ U := by rw [hUEq, hEq]; simp
        have hLe : Fin.natAdd NL j0 ≤ Fin.castAdd NR ib := hUBds.2.2.2 _ hj0U
        exact absurd (lt_of_le_of_lt hLe (fin_castAdd_lt_natAdd ib j0)) (lt_irrefl _)
    have hARNil : AR = [] := by
      cases hEq : AR with
      | nil => rfl
      | cons j0 _ =>
        have hj0A : Fin.natAdd NL j0 ∈ A := by rw [hAEq, hEq]; simp
        have hLe : Fin.natAdd NL j0 ≤ Fin.castAdd NR ib := hABds.2.2.2 _ hj0A
        exact absurd (lt_of_le_of_lt hLe (fin_castAdd_lt_natAdd ib j0)) (lt_irrefl _)
    subst hURNil; subst hARNil
    simp only [List.map_nil, List.append_nil] at hUEq hAEq
    -- `UL` and `AL` share common endpoints in `cfgL` with `UL.length + AL.length = g + 3`!
    rcases eq_castAdd_or_natAdd a with ⟨ia, rfl⟩ | ⟨ja, rfl⟩
    · have hiab : ia < ib := fin_castAdd_lt_castAdd_iff.mp hab
      have hULHead : UL.head? = some ia := by
        rw [hUEq, List.head?_map] at hUHead
        cases h : UL.head? <;> simp [h] at hUHead
        exact congrArg _ (Fin.ext (by simpa using congrArg Fin.val hUHead))
      have hULLast : UL.getLast? = some ib := by
        rw [hUEq, List.getLast?_map] at hULast
        cases h : UL.getLast? <;> simp [h] at hULast
        exact congrArg _ (Fin.ext (by simpa using congrArg Fin.val hULast))
      have hALHead : AL.head? = some ia := by
        rw [hAEq, List.head?_map] at hAHead
        cases h : AL.head? <;> simp [h] at hAHead
        exact congrArg _ (Fin.ext (by simpa using congrArg Fin.val hAHead))
      have hALLast : AL.getLast? = some ib := by
        rw [hAEq, List.getLast?_map] at hALast
        cases h : AL.getLast? <;> simp [h] at hALast
        exact congrArg _ (Fin.ext (by simpa using congrArg Fin.val hALast))
      have hBU := list_head_last_bounds_of_pairwise_lt hULCup.pairwise_lt hULHead hULLast
      have hBA := list_head_last_bounds_of_pairwise_lt hALCap.pairwise_lt hALHead hALLast
      have hMain := common_endpoints_cup_cap_disjoint_and_convex hiab hULCup hALCap
        hBU.1 hBU.2.1 hBA.1 hBA.2.1 hBU.2.2.1 hBU.2.2.2 hBA.2.2.1 hBA.2.2.2
      apply hGonL
      refine ⟨((UL.toFinset ∪ AL.toFinset).image cfgL.pts), ?_, ?_, hMain.2.2⟩
      · intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        exact Finset.mem_image_of_mem cfgL.pts (Finset.mem_univ i)
      · have hc := hMain.2.1
        have hLU : U.length = UL.length := by rw [hUEq, List.length_map]
        have hLA : A.length = AL.length := by rw [hAEq, List.length_map]
        omega
    · exact absurd (lt_trans hab (fin_castAdd_lt_natAdd ib ja)) (lt_irrefl _)
  · rcases eq_castAdd_or_natAdd a with ⟨ia, rfl⟩ | ⟨ja, rfl⟩
    · -- `a` in `L` and `b` in `R`: `UL ≠ []` and `AR ≠ []`!
      have hULNe : UL ≠ [] := by
        intro hNil
        rw [hUEq, hNil] at hUBds
        simp only [List.map_nil, List.nil_append, List.mem_map] at hUBds
        rcases hUBds.1 with ⟨j', _, hEq⟩
        have := fin_castAdd_lt_natAdd ia j'; rw [hEq] at this; exact lt_irrefl _ this
      have hARNe : AR ≠ [] := by
        intro hNil
        rw [hAEq, hNil] at hABds
        simp only [List.map_nil, List.append_nil, List.mem_map] at hABds
        rcases hABds.2.1 with ⟨i', _, hEq⟩
        have := fin_castAdd_lt_natAdd i' jb; rw [hEq] at this; exact lt_irrefl _ this
      have hUR1 : UR.length ≤ 1 := hUIfL hULNe
      have hAL1 : AL.length ≤ 1 := hAIfR hARNe
      have hULLen : UL.length ≤ qL := hCupL UL hULCup
      have hARLen : AR.length ≤ pR := hCapR AR hARCap
      have hULen : U.length = UL.length + UR.length := by
        have := congrArg List.length hUEq; simp at this; exact this
      have hALen : A.length = AL.length + AR.length := by
        have := congrArg List.length hAEq; simp at this; exact this
      omega
    · -- Both `a` and `b` lie in `R`, so EVERY vertex of `U` and `A` lies in `R`!
      have hULNil : UL = [] := by
        cases hEq : UL with
        | nil => rfl
        | cons i0 _ =>
          have hi0U : Fin.castAdd NR i0 ∈ U := by rw [hUEq, hEq]; simp
          have hGe : Fin.natAdd NL ja ≤ Fin.castAdd NR i0 := hUBds.2.2.1 _ hi0U
          exact absurd (lt_of_le_of_lt hGe (fin_castAdd_lt_natAdd i0 ja)) (lt_irrefl _)
      have hALNil : AL = [] := by
        cases hEq : AL with
        | nil => rfl
        | cons i0 _ =>
          have hi0A : Fin.castAdd NR i0 ∈ A := by rw [hAEq, hEq]; simp
          have hGe : Fin.natAdd NL ja ≤ Fin.castAdd NR i0 := hABds.2.2.1 _ hi0A
          exact absurd (lt_of_le_of_lt hGe (fin_castAdd_lt_natAdd i0 ja)) (lt_irrefl _)
      subst hULNil; subst hALNil
      simp only [List.map_nil, List.nil_append] at hUEq hAEq
      have hjab : ja < jb := fin_natAdd_lt_natAdd_iff.mp hab
      have hURHead : UR.head? = some ja := by
        rw [hUEq, List.head?_map] at hUHead
        cases h : UR.head? <;> simp [h] at hUHead
        exact congrArg _ hUHead
      have hURLast : UR.getLast? = some jb := by
        rw [hUEq, List.getLast?_map] at hULast
        cases h : UR.getLast? <;> simp [h] at hULast
        exact congrArg _ hULast
      have hARHead : AR.head? = some ja := by
        rw [hAEq, List.head?_map] at hAHead
        cases h : AR.head? <;> simp [h] at hAHead
        exact congrArg _ hAHead
      have hARLast : AR.getLast? = some jb := by
        rw [hAEq, List.getLast?_map] at hALast
        cases h : AR.getLast? <;> simp [h] at hALast
        exact congrArg _ hALast
      have hBU := list_head_last_bounds_of_pairwise_lt hURCup.pairwise_lt hURHead hURLast
      have hBA := list_head_last_bounds_of_pairwise_lt hARCap.pairwise_lt hARHead hARLast
      have hMain := common_endpoints_cup_cap_disjoint_and_convex hjab hURCup hARCap
        hBU.1 hBU.2.1 hBA.1 hBA.2.1 hBU.2.2.1 hBU.2.2.2 hBA.2.2.1 hBA.2.2.2
      apply hGonR
      refine ⟨((UR.toFinset ∪ AR.toFinset).image cfgR.pts), ?_, ?_, hMain.2.2⟩
      · intro p hp; rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
        exact Finset.mem_image_of_mem cfgR.pts (Finset.mem_univ j)
      · have hc := hMain.2.1
        have hLU : U.length = UR.length := by rw [hUEq, List.length_map]
        have hLA : A.length = AR.length := by rw [hAEq, List.length_map]
        omega

/-- Every single block `esCapCupBlock p q` avoids `(p + q + 1)`-gons (`p + q ≥ 1`). -/
lemma esCapCupBlock_no_convex_ngon (p q g : ℕ) (hg : 1 ≤ g) (hSum : p + q ≤ g) :
    ¬ HasConvexNGon (g + 1) (esCapCupBlock p q).pointFinset := by
  let cfg := esCapCupBlock p q
  rintro ⟨T, hTSub, hTCard, hTConv⟩
  let I : Finset (Fin ((p + q).choose p)) := Finset.univ.filter (fun k => cfg.pts k ∈ T)
  have hIImg : I.image cfg.pts = T := by
    ext pt; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hpt; rcases Finset.mem_image.mp (hTSub hpt) with ⟨k, _, rfl⟩; exact ⟨k, hpt, rfl⟩
  rw [← hIImg] at hTCard hTConv
  have hICard : I.card = g + 1 := by
    rwa [Finset.card_image_of_injective _ cfg.pts_injective] at hTCard
  obtain ⟨_, _, U, A, _, _, _, _, _, hUCup, hACap, _, hLenSum⟩ :=
    inConvexPosition_decomposes_into_cup_and_cap cfg (by omega : 2 ≤ I.card) hTConv
  have hUL := (esCapCupBlock_max_chains p q U).2 hUCup
  have hAL := (esCapCupBlock_max_chains p q A).1 hACap
  omega

/-- **Invariants of `esRangeConfig m iMin cnt`** (`1 ≤ m`, `iMin + cnt ≤ m`):
- Maximum cup length is `≤ iMin + cnt + 1`,
- Maximum cap length is `≤ m - iMin + 1`,
- Contains no convex `(m + 2)`-gon! -/
theorem esRangeConfig_invariants (m iMin : ℕ) (hm : 1 ≤ m) :
    ∀ (cnt : ℕ), iMin + cnt ≤ m →
      (∀ U, IsCupChain (esRangeConfig m iMin cnt) U → U.length ≤ iMin + cnt + 1) ∧
      (∀ A, IsCapChain (esRangeConfig m iMin cnt) A → A.length ≤ m - iMin + 1) ∧
      ¬ HasConvexNGon (m + 2) (esRangeConfig m iMin cnt).pointFinset
  | 0, hLe => by
    refine ⟨?_, ?_, ?_⟩
    · intro U hCup
      unfold esRangeConfig at hCup
      exact (esCapCupBlock_max_chains (m - iMin) iMin U).2 hCup
    · intro A hCap
      unfold esRangeConfig at hCap
      exact (esCapCupBlock_max_chains (m - iMin) iMin A).1 hCap
    · unfold esRangeConfig
      exact esCapCupBlock_no_convex_ngon (m - iMin) iMin (m + 1) (by omega) (by omega)
  | cnt + 1, hLe => by
    obtain ⟨ihCup, ihCap, ihGon⟩ := esRangeConfig_invariants m iMin hm cnt (by omega)
    let j := iMin + cnt + 1
    refine ⟨?_, ?_, ?_⟩
    · intro U hCup
      unfold esRangeConfig at hCup
      obtain ⟨UL, UR, hULCup, hURCup, hEq, hIfL⟩ := cupChain_split_cupArcAppend hCup
      have hLen : U.length = UL.length + UR.length := by
        calc U.length
            = (List.map (Fin.castAdd (esBlockSize m (iMin + cnt + 1))) UL ++
                List.map (Fin.natAdd (esRangeSize m iMin cnt)) UR).length := by
                exact congr_arg List.length hEq
          _ = UL.length + UR.length := by
                rw [List.length_append, List.length_map, List.length_map]
      have hL := ihCup UL hULCup
      have hR : UR.length ≤ iMin + cnt + 2 :=
        (esCapCupBlock_max_chains (m - (iMin + cnt + 1)) (iMin + cnt + 1) UR).2 hURCup
      by_cases hNil : UL = []
      · rw [hNil, List.length_nil, zero_add] at hLen; omega
      · have := hIfL hNil; omega
    · intro A hCap
      unfold esRangeConfig at hCap
      obtain ⟨AL, AR, hALCap, hARCap, hEq, hIfR⟩ := capChain_split_cupArcAppend hCap
      have hLen : A.length = AL.length + AR.length := by
        calc A.length
            = (List.map (Fin.castAdd (esBlockSize m (iMin + cnt + 1))) AL ++
                List.map (Fin.natAdd (esRangeSize m iMin cnt)) AR).length := by
                exact congr_arg List.length hEq
          _ = AL.length + AR.length := by
                rw [List.length_append, List.length_map, List.length_map]
      have hL := ihCap AL hALCap
      have hR : AR.length ≤ m - (iMin + cnt + 1) + 1 :=
        (esCapCupBlock_max_chains (m - (iMin + cnt + 1)) (iMin + cnt + 1) AR).1 hARCap
      by_cases hNil : AR = []
      · rw [hNil, List.length_nil, add_zero] at hLen; omega
      · have := hIfR hNil; omega
    · refine cupArcAppend_no_convex_ngon (g := m + 1)
        (qL := iMin + cnt + 1) (pR := m - j + 1)
        (by omega) ihGon
        (esCapCupBlock_no_convex_ngon (m - j) j (m + 1) (by omega) (by dsimp [j]; omega))
        ihCup
        (fun l hl => (esCapCupBlock_max_chains (m - j) j l).1 hl)
        (by dsimp [j]; omega)

/-- **Constructive Erdős–Szekeres Lower-Bound Theorem** (`ES(k) ≥ 2^(k - 2) + 1` for all `k ≥ 3`):
For every `k ≥ 3`, there exists an explicit general-position planar point set of cardinality
`2 ^ (k - 2)` containing no `k` points in convex position. -/
theorem erdos_szekeres_lower_bound_all_k (k : ℕ) (hk : 3 ≤ k) :
    ∃ S : Finset Point, GeneralPosition S ∧ S.card = 2 ^ (k - 2) ∧ ¬ HasConvexNGon k S ∧
      ¬ ErdosSzekeresForcing k (2 ^ (k - 2)) := by
  let m : ℕ := k - 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  let cfg := esRangeConfig m 0 m
  have hInv := esRangeConfig_invariants m 0 hm m (by dsimp [m]; omega)
  have hSize : esRangeSize m 0 m = 2 ^ m := by
    rw [esRangeSize_eq_sum (by omega)]
    simp only [zero_add]
    simpa using Nat.sum_range_choose m
  have hCard : cfg.pointFinset.card = 2 ^ (k - 2) := by
    rw [cfg.card_pointFinset, hSize]
  have hNoGon : ¬ HasConvexNGon k cfg.pointFinset := by
    have hEqK : m + 2 = k := by dsimp [m]; omega
    rw [← hEqK]; exact hInv.2.2
  refine ⟨cfg.pointFinset, cfg.generalPosition_pointFinset, hCard, hNoGon, ?_⟩
  intro hForce
  exact hNoGon (hForce cfg.pointFinset cfg.generalPosition_pointFinset (by rw [hCard]))

/-- **Explicit Planar Heptagon-Free Witness of Cardinality Thirty-Two** (`ES(7) ≥ 33`). -/
theorem heptagon_lower_bound_32 :
    ∃ S : Finset Point, GeneralPosition S ∧ S.card = 32 ∧ ¬ HasConvexNGon 7 S ∧
      ¬ ErdosSzekeresForcing 7 32 := by
  simpa using erdos_szekeres_lower_bound_all_k 7 (by omega)

/-- **Constructive Erdős–Tuza–Valtr Lower-Bound Theorem**:
For `3 ≤ n` and `2 ≤ a, b` with `n ≤ a + b - 2` and `a ≤ n, b ≤ n`, there exists an explicit
abscissa-ordered planar point configuration of cardinality `∑_{t = 0}^{a + b - n - 2} (n - 2).choose (n - b + t)`
avoiding `a`-caps, `b`-cups, and convex `n`-gons. -/
theorem erdos_tuza_valtr_constructive_lower_bound {n a b : ℕ}
    (hn : 3 ≤ n) (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (ha : a ≤ n) (hb : b ≤ n) (hab : n ≤ a + b - 2) :
    ∃ (N : ℕ) (cfg : OrderedPlanarConfig N),
      N = ∑ t ∈ Finset.range (a + b - n - 1), (n - 2).choose ((n - b) + t) ∧
      AvoidsCapCupGon n a b cfg := by
  let m : ℕ := n - 2
  let iMin : ℕ := n - a
  let cnt : ℕ := a + b - n - 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hBound : iMin + cnt ≤ m := by dsimp [m, iMin, cnt]; omega
  let cfg := esRangeConfig m iMin cnt
  have hInv := esRangeConfig_invariants m iMin hm cnt hBound
  have hSize : esRangeSize m iMin cnt =
      ∑ t ∈ Finset.range (a + b - n - 1), (n - 2).choose ((n - b) + t) := by
    have h1 : cnt + 1 = a + b - n - 1 := by dsimp [cnt]; omega
    rw [esRangeSize_eq_sum hBound, h1, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl ?_
    intro t ht
    rw [Finset.mem_range] at ht
    have hSub : (n - a) + (a + b - n - 1 - 1 - t) = (n - 2) - ((n - b) + t) := by
      dsimp [iMin] at *; omega
    rw [hSub, Nat.choose_symm (by omega)]
  refine ⟨esRangeSize m iMin cnt, cfg, hSize, ?_, ?_, ?_⟩
  · rintro ⟨A, hCap, hLen⟩
    have hA := hInv.2.1 A hCap
    have hBoundA : m - iMin + 1 ≤ a - 1 := by dsimp [m, iMin]; omega
    omega
  · rintro ⟨U, hCup, hLen⟩
    have hU := hInv.1 U hCup
    have hBoundU : iMin + cnt + 1 ≤ b - 1 := by dsimp [iMin, cnt]; omega
    omega
  · have hEqN : m + 2 = n := by dsimp [m]; omega
    rw [← hEqN]; exact hInv.2.2

/-! ## Section B: Abstract 3-Uniform Colorings and Exact Split-Polygon Thresholds -/

/-- An abstract 2-coloring of ordered triples on `Fin N` (`isCup i j k = true` for blue/cup,
`false` for red/cap), generalizing planar `OrderedPlanarConfig N` (Baek–Balko Section 2.2). -/
structure OrderedTripleColoring (N : ℕ) where
  isCup : Fin N → Fin N → Fin N → Bool

namespace OrderedTripleColoring

/-- Canonical ordered 3-uniform hypergraph coloring induced by a planar `OrderedPlanarConfig N`. -/
noncomputable def ofPlanar {N : ℕ} (cfg : OrderedPlanarConfig N) : OrderedTripleColoring N where
  isCup := fun i j k => decide (0 < orient (cfg.pts i) (cfg.pts j) (cfg.pts k))

inductive IsBlueCup {N : ℕ} (χ : OrderedTripleColoring N) : List (Fin N) → Prop
  | nil : IsBlueCup χ []
  | single (a : Fin N) : IsBlueCup χ [a]
  | pair (a b : Fin N) (hab : a < b) : IsBlueCup χ [a, b]
  | cons (a b c : Fin N) (rest : List (Fin N))
      (hab : a < b) (hbc : b < c) (hBlue : χ.isCup a b c = true)
      (hTail : IsBlueCup χ (b :: c :: rest)) :
      IsBlueCup χ (a :: b :: c :: rest)

inductive IsRedCap {N : ℕ} (χ : OrderedTripleColoring N) : List (Fin N) → Prop
  | nil : IsRedCap χ []
  | single (a : Fin N) : IsRedCap χ [a]
  | pair (a b : Fin N) (hab : a < b) : IsRedCap χ [a, b]
  | cons (a b c : Fin N) (rest : List (Fin N))
      (hab : a < b) (hbc : b < c) (hRed : χ.isCup a b c = false)
      (hTail : IsRedCap χ (b :: c :: rest)) :
      IsRedCap χ (a :: b :: c :: rest)

def HasRedCap {N : ℕ} (χ : OrderedTripleColoring N) (a : ℕ) : Prop :=
  ∃ l : List (Fin N), IsRedCap χ l ∧ l.length = a

def HasBlueCup {N : ℕ} (χ : OrderedTripleColoring N) (u : ℕ) : Prop :=
  ∃ l : List (Fin N), IsBlueCup χ l ∧ l.length = u

/-- An abstract split `k`-gon (Baek–Balko Section 2.2): a red cap `A` (`|A| ≥ 2`) and a blue cup
`U` (`|U| ≥ 2`) sharing their **rightmost** vertex `v` with `|A| + |U| = k + 2`. -/
def HasSplitKGon {N : ℕ} (χ : OrderedTripleColoring N) (k : ℕ) : Prop :=
  ∃ (v : Fin N) (A U : List (Fin N)),
    2 ≤ A.length ∧ 2 ≤ U.length ∧
    IsRedCap χ A ∧ IsBlueCup χ U ∧
    A.getLast? = some v ∧ U.getLast? = some v ∧
    A.length + U.length = k + 2

lemma ofPlanar_isBlueCup_iff {N : ℕ} (cfg : OrderedPlanarConfig N) (l : List (Fin N)) :
    IsBlueCup (ofPlanar cfg) l ↔ IsCupChain cfg l := by
  constructor
  · intro h
    induction h with
    | nil => exact IsCupChain.nil
    | single a => exact IsCupChain.single a
    | pair a b hab => exact IsCupChain.pair a b hab
    | cons a b c rest hab hbc hBlue _ ih =>
      simp only [ofPlanar, decide_eq_true_eq] at hBlue
      exact IsCupChain.cons a b c rest ⟨hab, hbc, hBlue⟩ ih
  · intro h
    induction h with
    | nil => exact IsBlueCup.nil
    | single a => exact IsBlueCup.single a
    | pair a b hab => exact IsBlueCup.pair a b hab
    | cons a b c rest hTurn _ ih =>
      refine IsBlueCup.cons a b c rest hTurn.1 hTurn.2.1 ?_ ih
      simp only [ofPlanar, decide_eq_true_eq]; exact hTurn.2.2

lemma ofPlanar_isRedCap_iff {N : ℕ} (cfg : OrderedPlanarConfig N) (l : List (Fin N)) :
    IsRedCap (ofPlanar cfg) l ↔ IsCapChain cfg l := by
  constructor
  · intro h
    induction h with
    | nil => exact IsCapChain.nil
    | single a => exact IsCapChain.single a
    | pair a b hab => exact IsCapChain.pair a b hab
    | cons a b c rest hab hbc hRed _ ih =>
      simp only [ofPlanar, decide_eq_false_iff_not, not_lt] at hRed
      have hNeg : orient (cfg.pts a) (cfg.pts b) (cfg.pts c) < 0 :=
        lt_of_le_of_ne hRed (cfg.genPos a b c hab hbc)
      exact IsCapChain.cons a b c rest ⟨hab, hbc, hNeg⟩ ih
  · intro h
    induction h with
    | nil => exact IsRedCap.nil
    | single a => exact IsRedCap.single a
    | pair a b hab => exact IsRedCap.pair a b hab
    | cons a b c rest hTurn _ ih =>
      refine IsRedCap.cons a b c rest hTurn.1 hTurn.2.1 ?_ ih
      simp only [ofPlanar, decide_eq_false_iff_not, not_lt]
      exact le_of_lt hTurn.2.2

end OrderedTripleColoring

/-- A planar split `k`-gon in `cfg : OrderedPlanarConfig N`. -/
def HasPlanarSplitKGon {N : ℕ} (cfg : OrderedPlanarConfig N) (k : ℕ) : Prop :=
  (OrderedTripleColoring.ofPlanar cfg).HasSplitKGon k

/-- Exact binomial sum `S(a, u, k) = ∑_{i = k - a + 2}^u (k - 2).choose (i - 2)` written cleanly as
`∑_{t = 0}^{a + u - k - 2} (k - 2).choose ((k - a) + t)` for `(a, u, k)` with `max(a, u) ≤ k ≤ a + u - 2`. -/
def splitThresholdCount (a u k : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (a + u - k - 1), (k - 2).choose ((k - a) + t)

lemma splitThresholdCount_diag (k : ℕ) (hk : 2 ≤ k) :
    splitThresholdCount k k k = 2 ^ (k - 2) := by
  unfold splitThresholdCount
  have h1 : k + k - k - 1 = (k - 2) + 1 := by omega
  have h2 : k - k = 0 := Nat.sub_self k
  rw [h1, h2]
  simp only [zero_add]
  exact Nat.sum_range_choose (k - 2)

section SplitThresholdSection

namespace OrderedTripleColoring

lemma isRedCap_take {N : ℕ} {χ : OrderedTripleColoring N} :
    ∀ {l : List (Fin N)} (n : ℕ), IsRedCap χ l → IsRedCap χ (l.take n) := by
  intro l n h
  induction h generalizing n with
  | nil => simp [IsRedCap.nil]
  | single a =>
    cases n with
    | zero => simp [IsRedCap.nil]
    | succ m => simp [IsRedCap.single]
  | pair a b hab =>
    rcases n with _ | _ | m
    · simp [IsRedCap.nil]
    · simp [IsRedCap.single]
    · simp [IsRedCap.pair a b hab]
  | cons a b c rest hab hbc hRed _ ih =>
    rcases n with _ | _ | _ | m
    · simp [IsRedCap.nil]
    · simp [IsRedCap.single]
    · simp [IsRedCap.pair a b hab]
    · simpa [List.take_succ_cons] using IsRedCap.cons a b c (rest.take m) hab hbc hRed (ih (m + 2))

lemma isBlueCup_take {N : ℕ} {χ : OrderedTripleColoring N} :
    ∀ {l : List (Fin N)} (n : ℕ), IsBlueCup χ l → IsBlueCup χ (l.take n) := by
  intro l n h
  induction h generalizing n with
  | nil => simp [IsBlueCup.nil]
  | single a =>
    cases n with
    | zero => simp [IsBlueCup.nil]
    | succ m => simp [IsBlueCup.single]
  | pair a b hab =>
    rcases n with _ | _ | m
    · simp [IsBlueCup.nil]
    · simp [IsBlueCup.single]
    · simp [IsBlueCup.pair a b hab]
  | cons a b c rest hab hbc hBlue _ ih =>
    rcases n with _ | _ | _ | m
    · simp [IsBlueCup.nil]
    · simp [IsBlueCup.single]
    · simp [IsBlueCup.pair a b hab]
    · simpa [List.take_succ_cons] using IsBlueCup.cons a b c (rest.take m) hab hbc hBlue (ih (m + 2))

lemma isRedCap_snoc {N : ℕ} {χ : OrderedTripleColoring N} :
    ∀ {L : List (Fin N)} {x y z : Fin N},
      IsRedCap χ L → L.drop (L.length - 2) = [x, y] → y < z → χ.isCup x y z = false →
      IsRedCap χ (L ++ [z]) := by
  intro L x y z h hDrop hyz hRed
  induction h with
  | nil => simp at hDrop
  | single _ => simp at hDrop
  | pair a b hab =>
    simp only [List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero,
      List.cons.injEq, and_true] at hDrop
    rcases hDrop with ⟨rfl, rfl⟩
    exact IsRedCap.cons a b z [] hab hyz hRed (IsRedCap.pair b z hyz)
  | cons a b c rest hab hbc hRed0 _ ih =>
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
        List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true] at hDrop
      rcases hDrop with ⟨rfl, rfl⟩
      exact IsRedCap.cons a b c [z] hab hbc hRed0
        (IsRedCap.cons b c z [] hbc hyz hRed (IsRedCap.pair c z hyz))
    | cons d rest' =>
      have hDrop' : (b :: c :: d :: rest').drop ((b :: c :: d :: rest').length - 2) = [x, y] := by
        simpa [List.length_cons, Nat.add_sub_cancel] using hDrop
      exact IsRedCap.cons a b c (d :: rest' ++ [z]) hab hbc hRed0 (ih hDrop')

lemma isBlueCup_snoc {N : ℕ} {χ : OrderedTripleColoring N} :
    ∀ {L : List (Fin N)} {x y z : Fin N},
      IsBlueCup χ L → L.drop (L.length - 2) = [x, y] → y < z → χ.isCup x y z = true →
      IsBlueCup χ (L ++ [z]) := by
  intro L x y z h hDrop hyz hBlue
  induction h with
  | nil => simp at hDrop
  | single _ => simp at hDrop
  | pair a b hab =>
    simp only [List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero,
      List.cons.injEq, and_true] at hDrop
    rcases hDrop with ⟨rfl, rfl⟩
    exact IsBlueCup.cons a b z [] hab hyz hBlue (IsBlueCup.pair b z hyz)
  | cons a b c rest hab hbc hBlue0 _ ih =>
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
        List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true] at hDrop
      rcases hDrop with ⟨rfl, rfl⟩
      exact IsBlueCup.cons a b c [z] hab hbc hBlue0
        (IsBlueCup.cons b c z [] hbc hyz hBlue (IsBlueCup.pair c z hyz))
    | cons d rest' =>
      have hDrop' : (b :: c :: d :: rest').drop ((b :: c :: d :: rest').length - 2) = [x, y] := by
        simpa [List.length_cons, Nat.add_sub_cancel] using hDrop
      exact IsBlueCup.cons a b c (d :: rest' ++ [z]) hab hbc hBlue0 (ih hDrop')

lemma drop_length_sub_two_append {α : Type*} (L : List α) (x y : α) :
    (L ++ [x, y]).drop ((L ++ [x, y]).length - 2) = [x, y] := by
  simp [List.length_append]

lemma getLast_append_two {α : Type*} (L : List α) (x y : α) :
    (L ++ [x, y]).getLast? = some y := by
  simp

/-- Maximal length of a red cap in `χ` ending with `[..., x, y]`. -/
noncomputable def capEndAt {N : ℕ} (χ : OrderedTripleColoring N) (x y : Fin N) : ℕ :=
  sSup {l : ℕ | ∃ A : List (Fin N), IsRedCap χ A ∧ A.length = l ∧ ∃ A', A = A' ++ [x, y]}

/-- Maximal length of a blue cup in `χ` ending with `[..., x, y]`. -/
noncomputable def cupEndAt {N : ℕ} (χ : OrderedTripleColoring N) (x y : Fin N) : ℕ :=
  sSup {l : ℕ | ∃ U : List (Fin N), IsBlueCup χ U ∧ U.length = l ∧ ∃ U', U = U' ++ [x, y]}

lemma capEndAt_bddAbove {N a : ℕ} (χ : OrderedTripleColoring N) (hNoCap : ¬ HasRedCap χ a)
    (x y : Fin N) :
    BddAbove {l : ℕ | ∃ A : List (Fin N), IsRedCap χ A ∧ A.length = l ∧ ∃ A', A = A' ++ [x, y]} := by
  refine ⟨a, ?_⟩
  rintro l ⟨A, hA, rfl, _⟩
  by_contra hGt
  have hGe : a ≤ A.length := by omega
  exact hNoCap ⟨A.take a, isRedCap_take a hA, by simp [List.length_take, Nat.min_eq_left hGe]⟩

lemma cupEndAt_bddAbove {N u : ℕ} (χ : OrderedTripleColoring N) (hNoCup : ¬ HasBlueCup χ u)
    (x y : Fin N) :
    BddAbove {l : ℕ | ∃ U : List (Fin N), IsBlueCup χ U ∧ U.length = l ∧ ∃ U', U = U' ++ [x, y]} := by
  refine ⟨u, ?_⟩
  rintro l ⟨U, hU, rfl, _⟩
  by_contra hGt
  have hGe : u ≤ U.length := by omega
  exact hNoCup ⟨U.take u, isBlueCup_take u hU, by simp [List.length_take, Nat.min_eq_left hGe]⟩

lemma capEndAt_spec {N a : ℕ} (χ : OrderedTripleColoring N) (hNoCap : ¬ HasRedCap χ a)
    {x y : Fin N} (hxy : x < y) :
    2 ≤ capEndAt χ x y ∧ capEndAt χ x y ≤ a - 1 ∧
    ∃ A' : List (Fin N), IsRedCap χ (A' ++ [x, y]) ∧ (A' ++ [x, y]).length = capEndAt χ x y := by
  let S := {l : ℕ | ∃ A : List (Fin N), IsRedCap χ A ∧ A.length = l ∧ ∃ A', A = A' ++ [x, y]}
  have h2 : 2 ∈ S := ⟨[x, y], IsRedCap.pair x y hxy, rfl, [], rfl⟩
  have hBdd := capEndAt_bddAbove χ hNoCap x y
  have hMem : capEndAt χ x y ∈ S := Nat.sSup_mem ⟨2, h2⟩ hBdd
  have hGe2 : 2 ≤ capEndAt χ x y := le_csSup hBdd h2
  rcases hMem with ⟨A, hA, hLen, A', rfl⟩
  have hLt : (A' ++ [x, y]).length < a := by
    by_contra hGe
    have hGe' : a ≤ (A' ++ [x, y]).length := by omega
    have hLenTake : ((A' ++ [x, y]).take a).length = a := by
      rw [List.length_take, Nat.min_eq_left hGe']
    exact hNoCap ⟨(A' ++ [x, y]).take a, isRedCap_take a hA, hLenTake⟩
  exact ⟨hGe2, by omega, A', hA, hLen⟩

lemma cupEndAt_spec {N u : ℕ} (χ : OrderedTripleColoring N) (hNoCup : ¬ HasBlueCup χ u)
    {x y : Fin N} (hxy : x < y) :
    2 ≤ cupEndAt χ x y ∧ cupEndAt χ x y ≤ u - 1 ∧
    ∃ U' : List (Fin N), IsBlueCup χ (U' ++ [x, y]) ∧ (U' ++ [x, y]).length = cupEndAt χ x y := by
  let S := {l : ℕ | ∃ U : List (Fin N), IsBlueCup χ U ∧ U.length = l ∧ ∃ U', U = U' ++ [x, y]}
  have h2 : 2 ∈ S := ⟨[x, y], IsBlueCup.pair x y hxy, rfl, [], rfl⟩
  have hBdd := cupEndAt_bddAbove χ hNoCup x y
  have hMem : cupEndAt χ x y ∈ S := Nat.sSup_mem ⟨2, h2⟩ hBdd
  have hGe2 : 2 ≤ cupEndAt χ x y := le_csSup hBdd h2
  rcases hMem with ⟨U, hU, hLen, U', rfl⟩
  have hLt : (U' ++ [x, y]).length < u := by
    by_contra hGe
    have hGe' : u ≤ (U' ++ [x, y]).length := by omega
    have hLenTake : ((U' ++ [x, y]).take u).length = u := by
      rw [List.length_take, Nat.min_eq_left hGe']
    exact hNoCup ⟨(U' ++ [x, y]).take u, isBlueCup_take u hU, hLenTake⟩
  exact ⟨hGe2, by omega, U', hU, hLen⟩

end OrderedTripleColoring

/-- Bounded Ferrers down-set predicate in `{0, ..., A} × {0, ..., U}` with sum bound `p₁ + q₂ ≤ M`. -/
def IsBoundedDownSet (A U M : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  (∀ p q, (p, q) ∈ D → p ≤ A ∧ q ≤ U) ∧
  (∀ p q p' q', (p, q) ∈ D → p' ≤ p → q' ≤ q → (p', q') ∈ D) ∧
  (∀ p₁ q₁ p₂ q₂, (p₁, q₁) ∈ D → (p₂, q₂) ∈ D → p₁ + q₂ ≤ M)

/-- Finset of all bounded Ferrers down-sets in `{0, ..., A} × {0, ..., U}` with sum bound `M`. -/
noncomputable def boundedDownSets (A U M : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  letI := Classical.propDecidable
  (Finset.range (A + 1) ×ˢ Finset.range (U + 1)).powerset.filter
    (fun D => (∀ pq ∈ D, ∀ p' ≤ pq.1, ∀ q' ≤ pq.2, (p', q') ∈ D) ∧
      (∀ pq₁ ∈ D, ∀ pq₂ ∈ D, pq₁.1 + pq₂.2 ≤ M))

lemma mem_boundedDownSets {A U M : ℕ} {D : Finset (ℕ × ℕ)} :
    D ∈ boundedDownSets A U M ↔ IsBoundedDownSet A U M D := by
  unfold boundedDownSets IsBoundedDownSet
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Prod.forall]
  constructor
  · rintro ⟨hSub, hDown, hSum⟩
    refine ⟨fun p q h => ?_,
      fun p q p' q' h hp hq => hDown p q h p' hp q' hq,
      fun p₁ q₁ p₂ q₂ h₁ h₂ => hSum p₁ q₁ h₁ p₂ q₂ h₂⟩
    have h1 := hSub p q h
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1
    omega
  · rintro ⟨hBnd, hDown, hSum⟩
    refine ⟨fun p q h => ?_,
      fun p q h p' hp q' hq => hDown p q p' q' h hp hq,
      fun p₁ q₁ h₁ p₂ q₂ h₂ => hSum p₁ q₁ p₂ q₂ h₁ h₂⟩
    have h1 := hBnd p q h
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega

/-- Reconstruct a down-set from a lattice-path boundary word `w : List Bool` starting at `(x, y)`. -/
def downSetOfWordAux (x y : ℕ) : List Bool → Finset (ℕ × ℕ)
  | [] => (Finset.range (x + 1) ×ˢ Finset.range (y + 1))
  | true :: rest =>
      (Finset.range (x + 1) ×ˢ Finset.range (y + 1)) ∪
        downSetOfWordAux (x + 1) y rest
  | false :: rest =>
      (Finset.range (x + 1) ×ˢ Finset.range (y + 1)) ∪
        downSetOfWordAux x (y - 1) rest

/-- Boundary walk of a nonempty down-set `D` from `(x, y)` down-right to `(P, 0)` with fuel `f`. -/
def walkDownSet (D : Finset (ℕ × ℕ)) (P : ℕ) : ℕ → ℕ → ℕ → List Bool
  | 0, _, _ => []
  | f + 1, x, y =>
      if x < P ∧ (x + 1, y) ∈ D then true :: walkDownSet D P f (x + 1) y
      else if 0 < y then false :: walkDownSet D P f x (y - 1)
      else []

lemma walkDownSet_length_count {D : Finset (ℕ × ℕ)} {P : ℕ}
    (hDown : ∀ p q p' q', (p, q) ∈ D → p' ≤ p → q' ≤ q → (p', q') ∈ D)
    (hP0 : (P, 0) ∈ D) :
    ∀ f x y, x ≤ P → (P - x) + y ≤ f →
      (walkDownSet D P f x y).length = (P - x) + y ∧
      (walkDownSet D P f x y).count true = P - x := by
  intro f
  induction f with
  | zero =>
    intro x y hx hf
    have hxEq : x = P := by omega
    have hyEq : y = 0 := by omega
    subst hxEq; subst hyEq
    simp [walkDownSet]
  | succ f ih =>
    intro x y hx hf
    unfold walkDownSet
    split_ifs with hEast hy
    · obtain ⟨hL, hC⟩ := ih (x + 1) y (by omega) (by omega)
      rw [List.length_cons, List.count_cons_self, hL, hC]
      omega
    · obtain ⟨hL, hC⟩ := ih x (y - 1) hx (by omega)
      rw [List.length_cons, List.count_cons_of_ne (by decide), hL, hC]
      omega
    · have hy0 : y = 0 := by omega
      subst hy0
      have hxEq : x = P := by
        by_contra hNe
        exact hEast ⟨by omega, hDown P 0 (x + 1) 0 hP0 (by omega) (le_refl 0)⟩
      subst hxEq
      simp

lemma downSetOfWordAux_subset {D : Finset (ℕ × ℕ)} {P : ℕ}
    (hDown : ∀ p q p' q', (p, q) ∈ D → p' ≤ p → q' ≤ q → (p', q') ∈ D) :
    ∀ f x y, (x, y) ∈ D → downSetOfWordAux x y (walkDownSet D P f x y) ⊆ D := by
  intro f
  induction f with
  | zero =>
    intro x y hxy ⟨p, q⟩ hpq
    simp only [walkDownSet, downSetOfWordAux] at hpq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
    exact hDown x y p q hxy (by omega) (by omega)
  | succ f ih =>
    intro x y hxy
    unfold walkDownSet
    split_ifs with hEast hy
    · simp only [downSetOfWordAux]
      refine Finset.union_subset ?_ (ih (x + 1) y hEast.2)
      intro ⟨p, q⟩ hpq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
      exact hDown x y p q hxy (by omega) (by omega)
    · simp only [downSetOfWordAux]
      refine Finset.union_subset ?_ (ih x (y - 1) (hDown x y x (y - 1) hxy (le_refl x) (by omega)))
      intro ⟨p, q⟩ hpq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
      exact hDown x y p q hxy (by omega) (by omega)
    · simp only [downSetOfWordAux]
      intro ⟨p, q⟩ hpq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
      exact hDown x y p q hxy (by omega) (by omega)

lemma mem_downSetOfWordAux_walk {D : Finset (ℕ × ℕ)} {P : ℕ}
    (hDown : ∀ p q p' q', (p, q) ∈ D → p' ≤ p → q' ≤ q → (p', q') ∈ D)
    (hPMax : ∀ p q, (p, q) ∈ D → p ≤ P)
    (hP0 : (P, 0) ∈ D) :
    ∀ f x y p q, (p, q) ∈ D → x ≤ p → q ≤ y → (P - x) + y ≤ f →
      (p, q) ∈ downSetOfWordAux x y (walkDownSet D P f x y) := by
  intro f
  induction f with
  | zero =>
    intro x y p q hpq hxp hqy hf
    have hpB : p ≤ P := hPMax p q hpq
    have hxP : x = P := by omega
    have hy0 : y = 0 := by omega
    have hp : p = P := by omega
    have hq : q = 0 := by omega
    subst hxP; subst hy0; subst hp; subst hq
    simp [walkDownSet, downSetOfWordAux]
  | succ f ih =>
    intro x y p q hpq hxp hqy hf
    unfold walkDownSet
    split_ifs with hEast hy
    · simp only [downSetOfWordAux, Finset.mem_union]
      by_cases hxp' : x + 1 ≤ p
      · exact Or.inr (ih (x + 1) y p q hpq hxp' hqy (by omega))
      · left
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
    · simp only [downSetOfWordAux, Finset.mem_union]
      by_cases hqy' : q ≤ y - 1
      · exact Or.inr (ih x (y - 1) p q hpq hxp hqy' (by omega))
      · left
        have hqEq : q = y := by omega
        have hpEq : p = x := by
          by_contra hNe
          have hpP : p ≤ P := hPMax p q hpq
          have hMem : (x + 1, y) ∈ D := hDown p q (x + 1) y hpq (by omega) (by omega)
          exact hEast ⟨by omega, hMem⟩
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
    · simp only [downSetOfWordAux]
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have hy0 : y = 0 := by omega
      subst hy0
      have hpP : p ≤ P := hPMax p q hpq
      have hxP : x = P := by
        by_contra hNe
        exact hEast ⟨by omega, hDown P 0 (x + 1) 0 hP0 (by omega) (le_refl 0)⟩
      omega

lemma card_boolFuns (L P : ℕ) :
    (Finset.univ.filter (fun f : Fin L → Bool =>
      (Finset.univ.filter (fun i : Fin L => f i = true)).card = P)).card =
      L.choose P := by
  let e : (Fin L → Bool) ≃ Finset (Fin L) :=
    { toFun := fun f => Finset.univ.filter (fun i : Fin L => f i = true)
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun f => by
        ext i
        cases h : f i <;> simp [h]
      right_inv := fun s => by
        ext i
        simp }
  have hEq :
      (Finset.univ.filter (fun f : Fin L → Bool =>
        (Finset.univ.filter (fun i : Fin L => f i = true)).card = P)).card =
        (Finset.univ.powersetCard P : Finset (Finset (Fin L))).card := by
    refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp [e, Finset.mem_powersetCard, hf]
    · intro f₁ _ f₂ _ h
      exact e.injective h
    · intro s hs
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : (e (e.symm s)).card = P := by rw [e.apply_symm_apply]; exact hs
      simpa [e] using this
  rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_boundedDownSets_le (A U M : ℕ) :
    (boundedDownSets A U M).card ≤
      1 + ∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U + 1),
        if P + Q ≤ M then (P + Q).choose P else 0 := by
  let T : Finset (ℕ × ℕ × List Bool) :=
    (Finset.range (A + 1)).biUnion (fun P =>
      (Finset.range (U + 1)).biUnion (fun Q =>
        if P + Q ≤ M then
          (Finset.univ.filter (fun f : Fin (P + Q) → Bool =>
            (Finset.univ.filter (fun i : Fin (P + Q) => f i = true)).card = P)).image
            (fun f => (P, Q, List.ofFn f))
        else ∅))
  have hListInj : ∀ P Q : ℕ, Function.Injective (fun f : Fin (P + Q) → Bool => (P, Q, List.ofFn f)) := by
    intro P Q f₁ f₂ h
    have hL : List.ofFn f₁ = List.ofFn f₂ := congr_arg (fun t => t.2.2) h
    exact List.ofFn_inj.mp hL
  have hDisjP : ∀ P₁ ∈ Finset.range (A + 1), ∀ P₂ ∈ Finset.range (A + 1), P₁ ≠ P₂ →
      Disjoint
        ((Finset.range (U + 1)).biUnion fun Q =>
          if P₁ + Q ≤ M then
            (Finset.univ.filter (fun f : Fin (P₁ + Q) → Bool =>
              (Finset.univ.filter (fun i => f i = true)).card = P₁)).image
              (fun f => (P₁, Q, List.ofFn f))
          else ∅)
        ((Finset.range (U + 1)).biUnion fun Q =>
          if P₂ + Q ≤ M then
            (Finset.univ.filter (fun f : Fin (P₂ + Q) → Bool =>
              (Finset.univ.filter (fun i => f i = true)).card = P₂)).image
              (fun f => (P₂, Q, List.ofFn f))
          else ∅) := by
    intro P₁ _ P₂ _ hNe
    rw [Finset.disjoint_left]
    intro ⟨p, q, w⟩ h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_range] at h1 h2
    rcases h1 with ⟨Q₁, _, hQ₁⟩
    rcases h2 with ⟨Q₂, _, hQ₂⟩
    split_ifs at hQ₁ hQ₂
    · simp only [Finset.mem_image] at hQ₁ hQ₂
      rcases hQ₁ with ⟨_, _, hEq₁⟩
      rcases hQ₂ with ⟨_, _, hEq₂⟩
      have h1' : P₁ = p := congr_arg Prod.fst hEq₁
      have h2' : P₂ = p := congr_arg Prod.fst hEq₂
      exact hNe (h1'.trans h2'.symm)
    all_goals simp at hQ₁ hQ₂
  have hDisjQ : ∀ P : ℕ, ∀ Q₁ ∈ Finset.range (U + 1), ∀ Q₂ ∈ Finset.range (U + 1), Q₁ ≠ Q₂ →
      Disjoint
        (if P + Q₁ ≤ M then
          (Finset.univ.filter (fun f : Fin (P + Q₁) → Bool =>
            (Finset.univ.filter (fun i => f i = true)).card = P)).image
            (fun f => (P, Q₁, List.ofFn f))
        else ∅)
        (if P + Q₂ ≤ M then
          (Finset.univ.filter (fun f : Fin (P + Q₂) → Bool =>
            (Finset.univ.filter (fun i => f i = true)).card = P)).image
            (fun f => (P, Q₂, List.ofFn f))
        else ∅) := by
    intro P Q₁ _ Q₂ _ hNe
    rw [Finset.disjoint_left]
    intro ⟨p, q, w⟩ h1 h2
    split_ifs at h1 h2
    · simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, hEq₁⟩
      rcases h2 with ⟨_, _, hEq₂⟩
      have h1' : Q₁ = q := congr_arg (fun t => t.2.1) hEq₁
      have h2' : Q₂ = q := congr_arg (fun t => t.2.1) hEq₂
      exact hNe (h1'.trans h2'.symm)
    all_goals simp at h1 h2
  have hTCard : T.card =
      ∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U + 1),
        if P + Q ≤ M then (P + Q).choose P else 0 := by
    dsimp [T]
    rw [Finset.card_biUnion (fun P₁ h1 P₂ h2 hNe => hDisjP P₁ h1 P₂ h2 hNe)]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.card_biUnion (fun Q₁ h1 Q₂ h2 hNe => hDisjQ P Q₁ h1 Q₂ h2 hNe)]
    refine Finset.sum_congr rfl fun Q _ => ?_
    split_ifs with hM
    · rw [Finset.card_image_of_injective _ (hListInj P Q), card_boolFuns (P + Q) P]
    · simp
  let TOpt : Finset (Option (ℕ × ℕ × List Bool)) := insert none (T.image some)
  have hTOptCard : TOpt.card ≤ 1 + T.card := by
    dsimp [TOpt]
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Finset.card_image_of_injective _ (@Option.some_injective (ℕ × ℕ × List Bool))]
    omega
  let f : Finset (ℕ × ℕ) → Option (ℕ × ℕ × List Bool) := fun D =>
    if hNe : D.Nonempty then
      let P := (D.image Prod.fst).max' (hNe.image _)
      let Q := (D.image Prod.snd).max' (hNe.image _)
      some (P, Q, walkDownSet D P (P + Q) 0 Q)
    else none
  have hRecon : ∀ (D : Finset (ℕ × ℕ)) (w : ℕ × ℕ × List Bool),
      IsBoundedDownSet A U M D → f D = some w → D = downSetOfWordAux 0 w.2.1 w.2.2 := by
    intro D w ⟨_, hDown, _⟩ hf
    dsimp [f] at hf
    split_ifs at hf with hNe
    have hw := Option.some.inj hf
    subst hw
    dsimp
    let P := (D.image Prod.fst).max' (hNe.image _)
    let Q := (D.image Prod.snd).max' (hNe.image _)
    have hPMax : ∀ p q, (p, q) ∈ D → p ≤ P := fun p q h =>
      Finset.le_max' _ p (Finset.mem_image.mpr ⟨(p, q), h, rfl⟩)
    have hQMax : ∀ p q, (p, q) ∈ D → q ≤ Q := fun p q h =>
      Finset.le_max' _ q (Finset.mem_image.mpr ⟨(p, q), h, rfl⟩)
    obtain ⟨⟨p₁, q₁⟩, hp₁, hP_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (D.image Prod.fst) (hNe.image _))
    obtain ⟨⟨p₂, q₂⟩, hp₂, hQ_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (D.image Prod.snd) (hNe.image _))
    have hP0 : (P, 0) ∈ D := hDown p₁ q₁ P 0 hp₁ (by dsimp [P]; exact le_of_eq hP_eq.symm) (Nat.zero_le _)
    have h0Q : (0, Q) ∈ D := hDown p₂ q₂ 0 Q hp₂ (Nat.zero_le _) (by dsimp [Q]; exact le_of_eq hQ_eq.symm)
    symm
    ext ⟨p, q⟩
    constructor
    · intro hMem
      exact downSetOfWordAux_subset hDown (P + Q) 0 Q h0Q hMem
    · intro hMem
      exact mem_downSetOfWordAux_walk hDown hPMax hP0 (P + Q) 0 Q p q hMem
        (Nat.zero_le _) (hQMax p q hMem) (by omega)
  have hfInj : ∀ D₁ ∈ boundedDownSets A U M, ∀ D₂ ∈ boundedDownSets A U M,
      f D₁ = f D₂ → D₁ = D₂ := by
    intro D₁ hD₁ D₂ hD₂ hEq
    rw [mem_boundedDownSets] at hD₁ hD₂
    cases h1 : f D₁ with
    | none =>
      have h2 : f D₂ = none := hEq.symm.trans h1
      by_cases hn1 : D₁.Nonempty <;> by_cases hn2 : D₂.Nonempty
      · simp [f, hn1] at h1
      · simp [f, hn1] at h1
      · simp [f, hn2] at h2
      · rw [Finset.not_nonempty_iff_eq_empty] at hn1 hn2
        rw [hn1, hn2]
    | some w =>
      have h2 : f D₂ = some w := hEq.symm.trans h1
      rw [hRecon D₁ w hD₁ h1, hRecon D₂ w hD₂ h2]
  have hMemTOpt : ∀ D ∈ boundedDownSets A U M, f D ∈ TOpt := by
    intro D hD
    rw [mem_boundedDownSets] at hD
    dsimp [f, TOpt]
    split_ifs with hNe
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, ?_, rfl⟩)
      obtain ⟨hBnd, hDown, hSum⟩ := hD
      let P := (D.image Prod.fst).max' (hNe.image _)
      let Q := (D.image Prod.snd).max' (hNe.image _)
      obtain ⟨⟨p₁, q₁⟩, hp₁, hP_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (D.image Prod.fst) (hNe.image _))
      obtain ⟨⟨p₂, q₂⟩, hp₂, hQ_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (D.image Prod.snd) (hNe.image _))
      have hPA : P ≤ A := by have := hBnd p₁ q₁ hp₁; dsimp [P]; rw [← hP_eq]; exact this.1
      have hQU : Q ≤ U := by have := hBnd p₂ q₂ hp₂; dsimp [Q]; rw [← hQ_eq]; exact this.2
      have hPQM : P + Q ≤ M := by
        have := hSum p₁ q₁ p₂ q₂ hp₁ hp₂
        dsimp [P, Q]; rw [← hP_eq, ← hQ_eq]; exact this
      have hP0 : (P, 0) ∈ D := hDown p₁ q₁ P 0 hp₁ (by dsimp [P]; exact le_of_eq hP_eq.symm) (Nat.zero_le _)
      obtain ⟨hWLen, hWCount⟩ := walkDownSet_length_count hDown hP0 (P + Q) 0 Q (Nat.zero_le _) (by omega)
      simp only [Nat.sub_zero] at hWLen hWCount
      dsimp [T]
      refine Finset.mem_biUnion.mpr ⟨P, Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨Q, Finset.mem_range.mpr (by omega), ?_⟩⟩
      simp only [hPQM, ↓reduceIte]
      let g : Fin (P + Q) → Bool := fun i => (walkDownSet D P (P + Q) 0 Q)[i.1]'(by omega)
      have hgList : List.ofFn g = walkDownSet D P (P + Q) 0 Q := by
        refine List.ext_get (by simp [hWLen]) ?_
        intro n hn₁ hn₂
        simp [g]
      have hgCard : (Finset.univ.filter (fun i : Fin (P + Q) => g i = true)).card = P := by
        have hCardOfFn : ∀ (m : ℕ) (h : Fin m → Bool),
            (Finset.univ.filter (fun i : Fin m => h i = true)).card = (List.ofFn h).count true := by
          intro m h
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [List.ofFn_succ, List.count_cons, Fin.univ_succ, Finset.filter_cons]
            cases h0 : h 0 <;> simp [Finset.filter_map, ihm (fun i => h i.succ), Nat.add_comm]
        rw [hCardOfFn (P + Q) g, hgList]
        exact hWCount
      exact Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgCard⟩,
        by rw [hgList]⟩
    · exact Finset.mem_insert_self _ _
  have hLe := Finset.card_le_card_of_injOn f (fun D hD => hMemTOpt D hD) hfInj
  omega

lemma splitThresholdCount_two_left (u k : ℕ) (_hk : 2 ≤ k) (hku : k ≤ u) :
    splitThresholdCount 2 u k = 1 := by
  unfold splitThresholdCount
  have hLen : 2 + u - k - 1 = 1 + (u - k) := by omega
  rw [hLen, Finset.sum_range_add]
  have hZero : (∑ x ∈ Finset.range (u - k), (k - 2).choose (k - 2 + (1 + x))) = 0 := by
    refine Finset.sum_eq_zero fun x _ => Nat.choose_eq_zero_of_lt (by omega)
  rw [hZero, add_zero]
  simp

lemma splitThresholdCount_two_right (a k : ℕ) (_hk : 2 ≤ k) (hka : a ≤ k) (hka2 : k ≤ a) :
    splitThresholdCount a 2 k = 1 := by
  have : k = a := by omega
  subst this
  unfold splitThresholdCount
  have hLen : k + 2 - k - 1 = 1 := by omega
  rw [hLen]
  simp

lemma splitThresholdCount_pascal {a u k : ℕ} (ha : 3 ≤ a) (hu : 3 ≤ u)
    (hka : a < k) (hku : u < k) (_hkau : k ≤ a + u - 2) :
    splitThresholdCount a u k =
      splitThresholdCount (a - 1) u (k - 1) + splitThresholdCount a (u - 1) (k - 1) := by
  unfold splitThresholdCount
  have h1 : a + u - k - 1 = (a - 1) + u - (k - 1) - 1 := by omega
  have h2 : a + (u - 1) - (k - 1) - 1 = a + u - k - 1 := by omega
  have hSub1 : (k - 1) - (a - 1) = k - a := by omega
  have hSub2 : (k - 1) - a = k - a - 1 := by omega
  rw [← h1, ← h2, hSub1, hSub2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hK3 : k - 2 = (k - 3) + 1 := by omega
  have hK12 : k - 1 - 2 = k - 3 := by omega
  have hPos : k - a + t = (k - a - 1 + t) + 1 := by omega
  rw [hK3, hK12, hPos, Nat.choose_succ_succ]
  have hSucc : (k - a - 1 + t).succ = k - a + t := by omega
  rw [hSucc, ← hPos, Nat.add_comm]

lemma hockey_stick_choose (Q K : ℕ) :
    ∑ P ∈ Finset.range (K + 1), (P + Q).choose P = (K + Q + 1).choose (Q + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : K + 1 + Q = K + Q + 1 := by omega
    rw [h1, Nat.choose_succ_succ (K + Q + 1) Q]
    have h3 : (K + Q + 1).choose (K + 1) = (K + Q + 1).choose Q := by
      rw [← Nat.choose_symm (by omega : Q ≤ K + Q + 1)]
      congr 1; omega
    rw [h3, Nat.add_comm]

lemma boundedDownSets_sum_eq_splitThresholdCount :
    ∀ (M A U : ℕ), A ≤ M → U ≤ M → M ≤ A + U + 1 →
      1 + ∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U + 1),
        (if P + Q ≤ M then (P + Q).choose P else 0) =
      splitThresholdCount (A + 3) (U + 3) (M + 3) := by
  intro M
  induction M with
  | zero =>
    intro A U hAM hUM _
    have hA0 : A = 0 := by omega
    have hU0 : U = 0 := by omega
    subst hA0; subst hU0
    simp [splitThresholdCount, Finset.sum_range_succ]
  | succ M ih =>
    intro A U hAM hUM hM
    by_cases hAM_eq : A = M + 1
    · subst hAM_eq
      have hSum :
          (∑ P ∈ Finset.range (M + 2), ∑ Q ∈ Finset.range (U + 1),
            if P + Q ≤ M + 1 then (P + Q).choose P else 0) =
          ∑ Q ∈ Finset.range (U + 1), (M + 2).choose (Q + 1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Q hQ => ?_
        rw [Finset.mem_range] at hQ
        have hSplitP : M + 2 = (M + 1 - Q + 1) + Q := by omega
        rw [hSplitP, Finset.sum_range_add]
        have hZero : (∑ x ∈ Finset.range Q,
            if (M + 1 - Q + 1 + x) + Q ≤ M + 1 then ((M + 1 - Q + 1 + x) + Q).choose (M + 1 - Q + 1 + x) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have : ¬ ((M + 1 - Q + 1 + x) + Q ≤ M + 1) := by omega
          simp [this]
        rw [hZero, add_zero]
        have hKeep : (∑ P ∈ Finset.range (M + 1 - Q + 1),
            if P + Q ≤ M + 1 then (P + Q).choose P else 0) =
            ∑ P ∈ Finset.range (M + 1 - Q + 1), (P + Q).choose P := by
          refine Finset.sum_congr rfl fun P hP => ?_
          rw [Finset.mem_range] at hP
          simp [show P + Q ≤ M + 1 by omega]
        rw [hKeep, hockey_stick_choose Q (M + 1 - Q)]
        congr 1; omega
      rw [hSum]
      unfold splitThresholdCount
      have hLen : (M + 1 + 3) + (U + 3) - (M + 1 + 3) - 1 = (U + 1) + 1 := by omega
      have hSub : (M + 1 + 3) - (M + 1 + 3) = 0 := by omega
      have hM2 : M + 1 + 3 - 2 = M + 2 := by omega
      rw [hLen, hSub, hM2]
      simp only [zero_add]
      conv_rhs => rw [Finset.sum_range_succ', Nat.choose_zero_right]
      ring
    · by_cases hUM_eq : U = M + 1
      · subst hUM_eq
        have hSum :
            (∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (M + 2),
              if P + Q ≤ M + 1 then (P + Q).choose P else 0) =
            ∑ P ∈ Finset.range (A + 1), (M + 2).choose (P + 1) := by
          refine Finset.sum_congr rfl fun P hP => ?_
          rw [Finset.mem_range] at hP
          have hSplitQ : M + 2 = (M + 1 - P + 1) + P := by omega
          rw [hSplitQ, Finset.sum_range_add]
          have hZero : (∑ x ∈ Finset.range P,
              if P + (M + 1 - P + 1 + x) ≤ M + 1 then (P + (M + 1 - P + 1 + x)).choose P else 0) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            have : ¬ (P + (M + 1 - P + 1 + x) ≤ M + 1) := by omega
            simp [this]
          rw [hZero, add_zero]
          have hKeep : (∑ Q ∈ Finset.range (M + 1 - P + 1),
              if P + Q ≤ M + 1 then (P + Q).choose P else 0) =
              ∑ Q ∈ Finset.range (M + 1 - P + 1), (Q + P).choose Q := by
            refine Finset.sum_congr rfl fun Q hQ => ?_
            rw [Finset.mem_range] at hQ
            have hLe : P + Q ≤ M + 1 := by omega
            simp only [hLe, ↓reduceIte]
            rw [Nat.add_comm P Q, ← Nat.choose_symm (by omega : Q ≤ Q + P)]
            congr 1; omega
          rw [hKeep, hockey_stick_choose P (M + 1 - P)]
          congr 1; omega
        rw [hSum]
        unfold splitThresholdCount
        have hLen : (A + 3) + (M + 1 + 3) - (M + 1 + 3) - 1 = A + 2 := by omega
        have hSub : (M + 1 + 3) - (A + 3) = M + 1 - A := by omega
        have hM2 : M + 1 + 3 - 2 = M + 2 := by omega
        rw [hLen, hSub, hM2]
        conv_rhs => rw [← Finset.sum_range_reflect]
        have hSym : (∑ t ∈ Finset.range (A + 2), (M + 2).choose (M + 1 - A + (A + 2 - 1 - t))) =
            ∑ t ∈ Finset.range (A + 2), (M + 2).choose t := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.mem_range] at ht
          have hEq : M + 1 - A + (A + 2 - 1 - t) = (M + 2) - t := by omega
          rw [hEq, Nat.choose_symm (by omega : t ≤ M + 2)]
        rw [hSym]
        conv_rhs => rw [Finset.sum_range_succ', Nat.choose_zero_right]
        omega
      · have hAM' : A ≤ M := by omega
        have hUM' : U ≤ M := by omega
        by_cases hA0 : A = 0
        · subst hA0
          have hUM_eq2 : U = M := by omega
          subst hUM_eq2
          have hSum : (∑ P ∈ Finset.range 1, ∑ Q ∈ Finset.range (U + 1),
              if P + Q ≤ U + 1 then (P + Q).choose P else 0) = U + 1 := by
            simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.choose_zero_right]
            have : ∀ Q ∈ Finset.range (U + 1), (if Q ≤ U + 1 then (1 : ℕ) else 0) = 1 := by
              intro Q hQ; rw [Finset.mem_range] at hQ; have hQ' : Q ≤ U + 1 := by omega
              simp [hQ']
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
          rw [hSum]
          unfold splitThresholdCount
          have hLen : 0 + 3 + (U + 3) - (U + 1 + 3) - 1 = 1 := by omega
          have hSub : U + 1 + 3 - (0 + 3) = U + 1 := by omega
          have hM2 : U + 1 + 3 - 2 = U + 2 := by omega
          rw [hLen, hSub, hM2, Finset.sum_range_one, add_zero]
          have hSym : (U + 2).choose (U + 1) = (U + 2).choose 1 := by
            rw [← Nat.choose_symm (by omega : 1 ≤ U + 2)]
            rw [show U + 2 - 1 = U + 1 by omega]
          rw [hSym]; simp; omega
        · by_cases hU0 : U = 0
          · subst hU0
            have hSum : (∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range 1,
                if P + Q ≤ M + 1 then (P + Q).choose P else 0) = A + 1 := by
              simp only [Finset.range_one, Finset.sum_singleton, add_zero, Nat.choose_self]
              have : ∀ P ∈ Finset.range (A + 1), (if P ≤ M + 1 then (1 : ℕ) else 0) = 1 := by
                intro P hP; rw [Finset.mem_range] at hP; split_ifs; rfl; omega
              rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
            rw [hSum]
            unfold splitThresholdCount
            have hAM_eq' : A = M := by omega
            subst hAM_eq'
            have hLen : (A + 3) + 3 - (A + 1 + 3) - 1 = 1 := by omega
            have hSub : A + 1 + 3 - (A + 3) = 1 := by omega
            have hM2 : A + 1 + 3 - 2 = A + 2 := by omega
            rw [hLen, hSub, hM2]
            simp; omega
          · have hSplit :
                (∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U + 1),
                  if P + Q ≤ M + 1 then (P + Q).choose P else 0) =
                1 +
                (∑ P ∈ Finset.range A, ∑ Q ∈ Finset.range (U + 1),
                  if P + Q ≤ M then (P + Q).choose P else 0) +
                (∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range U,
                  if P + Q ≤ M then (P + Q).choose P else 0) := by
              let f1 : ℕ → ℕ → ℕ := fun P Q =>
                if 1 ≤ P ∧ P + Q ≤ M + 1 then ((P - 1) + Q).choose (P - 1) else 0
              let f2 : ℕ → ℕ → ℕ := fun P Q =>
                if 1 ≤ Q ∧ P + Q ≤ M + 1 then (P + (Q - 1)).choose P else 0
              have hTerm : ∀ P Q : ℕ,
                  (if P + Q ≤ M + 1 then (P + Q).choose P else 0) =
                  (if P = 0 ∧ Q = 0 then 1 else 0) + f1 P Q + f2 P Q := by
                intro P Q
                dsimp [f1, f2]
                rcases P with _ | P <;> rcases Q with _ | Q
                · simp
                · simp
                · simp
                · have hPQ : (P + 1) + (Q + 1) = (P + Q + 1) + 1 := by omega
                  have hPQ1 : P + (Q + 1) = P + Q + 1 := by omega
                  have hPQ2 : (P + 1) + Q = P + Q + 1 := by omega
                  by_cases hLe : (P + 1) + (Q + 1) ≤ M + 1
                  · simp only [hLe, Nat.succ_ne_zero, and_self, ↓reduceIte, Nat.le_add_left,
                      Nat.add_sub_cancel, zero_add]
                    rw [hPQ, Nat.choose_succ_succ, hPQ1, hPQ2]
                  · simp [hLe]
              simp_rw [hTerm, Finset.sum_add_distrib]
              have h00 : (∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U + 1),
                  if P = 0 ∧ Q = 0 then (1 : ℕ) else 0) = 1 := by
                rw [Finset.sum_eq_single 0]
                · rw [Finset.sum_eq_single 0]
                  · simp
                  · intro Q _ hQ; simp [hQ]
                  · intro h0; simp at h0
                · intro P _ hP
                  refine Finset.sum_eq_zero fun Q _ => by simp [hP]
                · intro h0; simp at h0
              have hF1 : (∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U + 1), f1 P Q) =
                  ∑ P ∈ Finset.range A, ∑ Q ∈ Finset.range (U + 1),
                    if P + Q ≤ M then (P + Q).choose P else 0 := by
                rw [Finset.sum_range_succ']
                have hZ : (∑ Q ∈ Finset.range (U + 1), f1 0 Q) = 0 :=
                  Finset.sum_eq_zero fun Q _ => by simp [f1]
                rw [hZ, add_zero]
                refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
                dsimp [f1]
                have hIff : (1 ≤ P + 1 ∧ (P + 1) + Q ≤ M + 1) ↔ P + Q ≤ M := by omega
                simp only [hIff]
              have hF2 : (∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U + 1), f2 P Q) =
                  ∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range U,
                    if P + Q ≤ M then (P + Q).choose P else 0 := by
                refine Finset.sum_congr rfl fun P _ => ?_
                rw [Finset.sum_range_succ']
                have hZ : f2 P 0 = 0 := by simp [f2]
                rw [hZ, add_zero]
                refine Finset.sum_congr rfl fun Q _ => ?_
                dsimp [f2]
                have hIff : (1 ≤ Q + 1 ∧ P + (Q + 1) ≤ M + 1) ↔ P + Q ≤ M := by omega
                simp only [hIff]
              rw [h00, hF1, hF2]
            have hIA := ih (A - 1) U (by omega) (by omega) (by omega)
            have hIU := ih A (U - 1) (by omega) (by omega) (by omega)
            have hAA : A - 1 + 1 = A := by omega
            have hUU : U - 1 + 1 = U := by omega
            have hA3 : A - 1 + 3 = A + 2 := by omega
            have hU3 : U - 1 + 3 = U + 2 := by omega
            have hM4 : M + 1 + 3 = M + 4 := by omega
            rw [hSplit]
            have hEq1 :
                1 + (1 + ∑ P ∈ Finset.range A, ∑ Q ∈ Finset.range (U + 1),
                    (if P + Q ≤ M then (P + Q).choose P else 0) +
                  ∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range U,
                    (if P + Q ≤ M then (P + Q).choose P else 0)) =
                (1 + ∑ P ∈ Finset.range (A - 1 + 1), ∑ Q ∈ Finset.range (U + 1),
                    if P + Q ≤ M then (P + Q).choose P else 0) +
                (1 + ∑ P ∈ Finset.range (A + 1), ∑ Q ∈ Finset.range (U - 1 + 1),
                    if P + Q ≤ M then (P + Q).choose P else 0) := by
              rw [hAA, hUU]; ring
            rw [hEq1, hIA, hIU, hA3, hU3, hM4]
            have hPas := @splitThresholdCount_pascal (A + 3) (U + 3) (M + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
            simpa [show A + 3 - 1 = A + 2 by omega, show U + 3 - 1 = U + 2 by omega, show M + 4 - 1 = M + 3 by omega] using hPas.symm

/-- **Baek–Balko / Moshkovitz–Shapira Abstract Split-Polygon Upper Bound**:
Every ordered 3-uniform 2-coloring `χ` on `Fin N` avoiding red `a`-caps, blue `u`-cups, and
split `k`-gons (`2 ≤ a, u`, `max a u ≤ k ≤ a + u - 2`) has `N ≤ splitThresholdCount a u k`. -/
theorem OrderedTripleColoring.split_threshold_upper_bound {N a u k : ℕ}
    (χ : OrderedTripleColoring N)
    (ha : 2 ≤ a) (hu : 2 ≤ u) (hka : a ≤ k) (hku : u ≤ k) (hkau : k ≤ a + u - 2)
    (hNoCap : ¬ χ.HasRedCap a) (hNoCup : ¬ χ.HasBlueCup u) (hNoSplit : ¬ χ.HasSplitKGon k) :
    N ≤ splitThresholdCount a u k := by
  by_cases ha2 : a = 2
  · subst ha2
    have hk2 : k ≤ u := by omega
    rw [splitThresholdCount_two_left u k (by omega) hk2]
    by_contra hGt
    exact hNoCap ⟨[⟨0, by omega⟩, ⟨1, by omega⟩],
      OrderedTripleColoring.IsRedCap.pair _ _ (by simp [Fin.lt_def]), rfl⟩
  by_cases hu2 : u = 2
  · subst hu2
    have hka' : k ≤ a := by omega
    rw [splitThresholdCount_two_right a k (by omega) hka hka']
    by_contra hGt
    exact hNoCup ⟨[⟨0, by omega⟩, ⟨1, by omega⟩],
      OrderedTripleColoring.IsBlueCup.pair _ _ (by simp [Fin.lt_def]), rfl⟩
  let A : ℕ := a - 3
  let U : ℕ := u - 3
  let M : ℕ := k - 3
  have hAM : A ≤ M := by dsimp [A, M]; omega
  have hUM : U ≤ M := by dsimp [U, M]; omega
  have hBound : M ≤ A + U + 1 := by dsimp [A, U, M]; omega
  let D : Fin N → Finset (ℕ × ℕ) := fun y =>
    (Finset.range (A + 1) ×ˢ Finset.range (U + 1)).filter
      (fun pq => ∃ x : Fin N, x < y ∧ pq.1 + 2 ≤ χ.capEndAt x y ∧ pq.2 + 2 ≤ χ.cupEndAt x y)
  have hDMem : ∀ y : Fin N, D y ∈ boundedDownSets A U M := by
    intro y
    rw [mem_boundedDownSets]
    refine ⟨?_, ?_, ?_⟩
    · intro p q hpq
      dsimp [D] at hpq
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
      omega
    · intro p q p' q' hpq hp hq
      dsimp [D] at hpq ⊢
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq ⊢
      rcases hpq with ⟨⟨hpB, hqB⟩, x, hxy, hCap, hCup⟩
      exact ⟨⟨by omega, by omega⟩, x, hxy, by omega, by omega⟩
    · intro p₁ q₁ p₂ q₂ h₁ h₂
      dsimp [D] at h₁ h₂
      rw [Finset.mem_filter] at h₁ h₂
      rcases h₁ with ⟨_, x₁, hx₁y, hCap₁, _⟩
      rcases h₂ with ⟨_, x₂, hx₂y, _, hCup₂⟩
      obtain ⟨_, _, A', hA', hALen⟩ := χ.capEndAt_spec hNoCap hx₁y
      obtain ⟨_, _, U', hU', hULen⟩ := χ.cupEndAt_spec hNoCup hx₂y
      have hLtSum : (A' ++ [x₁, y]).length + (U' ++ [x₂, y]).length < k + 2 := by
        by_contra hGe
        have hDropRed : ∀ {L : List (Fin N)} (d : ℕ), χ.IsRedCap L → d + 2 ≤ L.length →
            ∃ L' : List (Fin N), χ.IsRedCap L' ∧ L'.length = L.length - d ∧ L'.getLast? = L.getLast? := by
          intro L d hL hd
          induction d generalizing L with
          | zero => exact ⟨L, hL, by simp, rfl⟩
          | succ d ih =>
            cases hL with
            | nil => simp at hd
            | single _ => simp at hd
            | pair _ _ _ => simp at hd
            | cons a b c rest hab hbc hRed hTail =>
              have hd' : d + 2 ≤ (b :: c :: rest).length := by simp at hd ⊢; omega
              obtain ⟨L', hL', hLen', hLast'⟩ := ih hTail hd'
              refine ⟨L', hL', by simp at hLen' ⊢; omega, ?_⟩
              rw [hLast']; simp [List.getLast?_cons_cons]
        have hDropBlue : ∀ {L : List (Fin N)} (d : ℕ), χ.IsBlueCup L → d + 2 ≤ L.length →
            ∃ L' : List (Fin N), χ.IsBlueCup L' ∧ L'.length = L.length - d ∧ L'.getLast? = L.getLast? := by
          intro L d hL hd
          induction d generalizing L with
          | zero => exact ⟨L, hL, by simp, rfl⟩
          | succ d ih =>
            cases hL with
            | nil => simp at hd
            | single _ => simp at hd
            | pair _ _ _ => simp at hd
            | cons a b c rest hab hbc hBlue hTail =>
              have hd' : d + 2 ≤ (b :: c :: rest).length := by simp at hd ⊢; omega
              obtain ⟨L', hL', hLen', hLast'⟩ := ih hTail hd'
              refine ⟨L', hL', by simp at hLen' ⊢; omega, ?_⟩
              rw [hLast']; simp [List.getLast?_cons_cons]
        let excess := (A' ++ [x₁, y]).length + (U' ++ [x₂, y]).length - (k + 2)
        let d₁ := min excess ((A' ++ [x₁, y]).length - 2)
        let d₂ := excess - d₁
        obtain ⟨A'', hA'', hLenA'', hLastA''⟩ := hDropRed d₁ hA' (by dsimp [d₁]; omega)
        obtain ⟨U'', hU'', hLenU'', hLastU''⟩ := hDropBlue d₂ hU' (by dsimp [d₁, d₂, excess]; omega)
        exact hNoSplit ⟨y, A'', U'', by omega, by omega, hA'', hU'',
          by rw [hLastA'', OrderedTripleColoring.getLast_append_two],
          by rw [hLastU'', OrderedTripleColoring.getLast_append_two],
          by dsimp [d₁, d₂, excess] at hLenA'' hLenU'' ⊢; omega⟩
      omega
  have hDInj : Function.Injective D := by
    intro y z hEq
    by_contra hNe
    have hOrder : ∀ {y z : Fin N}, D y = D z → y < z → False := by
      intro y z hEq hyz
      obtain ⟨hCap2, hCapA, _, _, _⟩ := χ.capEndAt_spec hNoCap hyz
      obtain ⟨hCup2, hCupU, _, _, _⟩ := χ.cupEndAt_spec hNoCup hyz
      let p₀ := χ.capEndAt y z - 2
      let q₀ := χ.cupEndAt y z - 2
      have hInZ : (p₀, q₀) ∈ D z := by
        dsimp [D]
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨by dsimp [p₀, A]; omega, by dsimp [q₀, U]; omega⟩, y, hyz,
          by dsimp [p₀]; omega, by dsimp [q₀]; omega⟩
      rw [← hEq] at hInZ
      dsimp [D] at hInZ
      rw [Finset.mem_filter] at hInZ
      rcases hInZ with ⟨_, x, hxy, hCapX, hCupX⟩
      obtain ⟨_, _, Ax, hAx, hAxLen⟩ := χ.capEndAt_spec hNoCap hxy
      obtain ⟨_, _, Ux, hUx, hUxLen⟩ := χ.cupEndAt_spec hNoCup hxy
      cases hCol : χ.isCup x y z
      · have hExt := OrderedTripleColoring.isRedCap_snoc hAx
          (OrderedTripleColoring.drop_length_sub_two_append Ax x y) hyz hCol
        have hLe : ((Ax ++ [x, y]) ++ [z]).length ≤ χ.capEndAt y z := by
          refine le_csSup (χ.capEndAt_bddAbove hNoCap y z) ?_
          exact ⟨(Ax ++ [x, y]) ++ [z], hExt, rfl, Ax ++ [x], by simp⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at hLe hAxLen
        dsimp [p₀] at hCapX
        omega
      · have hExt := OrderedTripleColoring.isBlueCup_snoc hUx
          (OrderedTripleColoring.drop_length_sub_two_append Ux x y) hyz hCol
        have hLe : ((Ux ++ [x, y]) ++ [z]).length ≤ χ.cupEndAt y z := by
          refine le_csSup (χ.cupEndAt_bddAbove hNoCup y z) ?_
          exact ⟨(Ux ++ [x, y]) ++ [z], hExt, rfl, Ux ++ [x], by simp⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at hLe hUxLen
        dsimp [q₀] at hCupX
        omega
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact hOrder hEq hyz
    · exact hNe rfl
    · exact hOrder hEq.symm hzy
  have hCardLe : N ≤ (boundedDownSets A U M).card := by
    calc N = (Finset.univ : Finset (Fin N)).card := (Fintype.card_fin N).symm
      _ ≤ (boundedDownSets A U M).card :=
          Finset.card_le_card_of_injOn D (fun y _ => hDMem y) (fun y₁ _ y₂ _ h => hDInj h)
  have hDownLe := (card_boundedDownSets_le A U M).trans_eq
    (boundedDownSets_sum_eq_splitThresholdCount M A U hAM hUM hBound)
  have hEqA : A + 3 = a := by dsimp [A]; omega
  have hEqU : U + 3 = u := by dsimp [U]; omega
  have hEqM : M + 3 = k := by dsimp [M]; omega
  rw [hEqA, hEqU, hEqM] at hDownLe
  exact hCardLe.trans hDownLe

/-- **Planar Split-Polygon Upper Bound**:
Every `cfg : OrderedPlanarConfig N` avoiding `a`-caps, `u`-cups, and planar split `k`-gons
satisfies `N ≤ splitThresholdCount a u k`. -/
theorem planar_split_upper_bound {N a u k : ℕ} (cfg : OrderedPlanarConfig N)
    (ha : 2 ≤ a) (hu : 2 ≤ u) (hka : a ≤ k) (hku : u ≤ k) (hkau : k ≤ a + u - 2)
    (hNoCap : ¬ ∃ A : List (Fin N), IsCapChain cfg A ∧ A.length = a)
    (hNoCup : ¬ ∃ U : List (Fin N), IsCupChain cfg U ∧ U.length = u)
    (hNoSplit : ¬ HasPlanarSplitKGon cfg k) :
    N ≤ splitThresholdCount a u k := by
  refine OrderedTripleColoring.split_threshold_upper_bound (OrderedTripleColoring.ofPlanar cfg)
    ha hu hka hku hkau ?_ ?_ hNoSplit
  · rintro ⟨A, hA, hLen⟩
    exact hNoCap ⟨A, (OrderedTripleColoring.ofPlanar_isRedCap_iff cfg A).mp hA, hLen⟩
  · rintro ⟨U, hU, hLen⟩
    exact hNoCup ⟨U, (OrderedTripleColoring.ofPlanar_isBlueCup_iff cfg U).mp hU, hLen⟩

/-- **Right-Endpoint Cap-Cup Capacity of `esRangeConfig`**:
In `esRangeConfig m iMin cnt` (`iMin + cnt ≤ m`), for every vertex `v`, cap `A` ending at `v`,
and cup `U` ending at `v`, `A.length + U.length ≤ m + 3`. -/
theorem esRangeConfig_rightEndpoint_sum_le (m iMin : ℕ) :
    ∀ (cnt : ℕ), iMin + cnt ≤ m →
      ∀ (v : Fin (esRangeSize m iMin cnt)) (A U : List (Fin (esRangeSize m iMin cnt))),
        IsCapChain (esRangeConfig m iMin cnt) A → A.getLast? = some v →
        IsCupChain (esRangeConfig m iMin cnt) U → U.getLast? = some v →
        A.length + U.length ≤ m + 3
  | 0, hLe, _v, A, U, hACap, _hALast, hUCup, _hULast => by
    unfold esRangeConfig at hACap hUCup
    have hALe : A.length ≤ m - iMin + 1 := (esCapCupBlock_max_chains (m - iMin) iMin A).1 hACap
    have hULe : U.length ≤ iMin + 1 := (esCapCupBlock_max_chains (m - iMin) iMin U).2 hUCup
    omega
  | cnt + 1, hLe, v, A, U, hACap, hALast, hUCup, hULast => by
    have hm : 1 ≤ m := by omega
    let j := iMin + cnt + 1
    let NL := esRangeSize m iMin cnt
    let NR := (m - j + j).choose (m - j)
    let cfgL := esRangeConfig m iMin cnt
    let cfgR := esCapCupBlock (m - j) j
    let v' : Fin (NL + NR) := v
    let A' : List (Fin (NL + NR)) := A
    let U' : List (Fin (NL + NR)) := U
    have hALast' : A'.getLast? = some v' := hALast
    have hULast' : U'.getLast? = some v' := hULast
    have ih := esRangeConfig_rightEndpoint_sum_le m iMin cnt (by omega)
    have ihInv := esRangeConfig_invariants m iMin hm cnt (by omega)
    change IsCapChain (cupArcAppend cfgL cfgR) A' at hACap
    change IsCupChain (cupArcAppend cfgL cfgR) U' at hUCup
    rcases capChain_split_cupArcAppend hACap with ⟨AL, AR, hAL, hAR, hAEq, hARNe_imp⟩
    rcases cupChain_split_cupArcAppend hUCup with ⟨UL, UR, hUL, hUR, hUEq, hULNe_imp⟩
    have hALen : A'.length = AL.length + AR.length := by
      rw [hAEq, List.length_append, List.length_map, List.length_map]
    have hULen : U'.length = UL.length + UR.length := by
      rw [hUEq, List.length_append, List.length_map, List.length_map]
    have hSplitFin :
        (∃ vL : Fin NL, v' = Fin.castAdd NR vL) ∨
        (∃ vR : Fin NR, v' = Fin.natAdd NL vR) := by
      by_cases hLt : v'.1 < NL
      · exact Or.inl ⟨⟨v'.1, hLt⟩, Fin.ext rfl⟩
      · exact Or.inr ⟨⟨v'.1 - NL, by omega⟩, Fin.ext (by simp [Fin.natAdd]; omega)⟩
    rcases hSplitFin with ⟨vL, hvEq⟩ | ⟨vR, hvEq⟩
    · have hARNil : AR = [] := by
        by_contra hARNe
        have hLast : (AL.map (Fin.castAdd NR) ++ AR.map (Fin.natAdd NL)).getLast? =
            (AR.map (Fin.natAdd NL)).getLast? :=
          List.getLast?_append_of_ne_nil _ (by simp [hARNe])
        have hLastA := (congrArg List.getLast? hAEq).symm.trans hALast'
        rw [hLastA] at hLast
        cases hEq : AR.getLast? with
        | none => rw [List.getLast?_map, hEq] at hLast; simp at hLast
        | some r =>
          rw [List.getLast?_map, hEq] at hLast
          simp only [Option.map_some, Option.some.injEq] at hLast
          have hLt := fin_castAdd_lt_natAdd vL r
          rw [← hvEq, hLast] at hLt
          exact lt_irrefl _ hLt
      have hURNil : UR = [] := by
        by_contra hURNe
        have hLast : (UL.map (Fin.castAdd NR) ++ UR.map (Fin.natAdd NL)).getLast? =
            (UR.map (Fin.natAdd NL)).getLast? :=
          List.getLast?_append_of_ne_nil _ (by simp [hURNe])
        have hLastU := (congrArg List.getLast? hUEq).symm.trans hULast'
        rw [hLastU] at hLast
        cases hEq : UR.getLast? with
        | none => rw [List.getLast?_map, hEq] at hLast; simp at hLast
        | some r =>
          rw [List.getLast?_map, hEq] at hLast
          simp only [Option.map_some, Option.some.injEq] at hLast
          have hLt := fin_castAdd_lt_natAdd vL r
          rw [← hvEq, hLast] at hLt
          exact lt_irrefl _ hLt
      have hvALast : AL.getLast? = some vL := by
        have hLastA := (congrArg List.getLast? hAEq).symm.trans hALast'
        rw [hARNil, List.map_nil, List.append_nil, List.getLast?_map] at hLastA
        cases hEq : AL.getLast? with
        | none => rw [hEq] at hLastA; simp at hLastA
        | some yL =>
          rw [hEq] at hLastA
          simp only [Option.map_some, Option.some.injEq] at hLastA
          have hEq' : Fin.castAdd NR yL = Fin.castAdd NR vL := hLastA.trans hvEq
          exact congrArg Option.some (Fin.ext (by simpa [Fin.castAdd] using Fin.ext_iff.mp hEq'))
      have hvULast : UL.getLast? = some vL := by
        have hLastU := (congrArg List.getLast? hUEq).symm.trans hULast'
        rw [hURNil, List.map_nil, List.append_nil, List.getLast?_map] at hLastU
        cases hEq : UL.getLast? with
        | none => rw [hEq] at hLastU; simp at hLastU
        | some yL =>
          rw [hEq] at hLastU
          simp only [Option.map_some, Option.some.injEq] at hLastU
          have hEq' : Fin.castAdd NR yL = Fin.castAdd NR vL := hLastU.trans hvEq
          exact congrArg Option.some (Fin.ext (by simpa [Fin.castAdd] using Fin.ext_iff.mp hEq'))
      have hSum := ih vL AL UL hAL hvALast hUL hvULast
      change A'.length + U'.length ≤ m + 3
      rw [hALen, hULen, hARNil, hURNil]
      simp only [List.length_nil, add_zero]
      exact hSum
    · have hARNe : AR ≠ [] := by
        intro hARNil
        have hLastA := (congrArg List.getLast? hAEq).symm.trans hALast'
        rw [hARNil, List.map_nil, List.append_nil, List.getLast?_map] at hLastA
        cases hEq : AL.getLast? with
        | none => rw [hEq] at hLastA; simp at hLastA
        | some yL =>
          rw [hEq] at hLastA
          simp only [Option.map_some, Option.some.injEq] at hLastA
          have hLt := fin_castAdd_lt_natAdd yL vR
          rw [hLastA.trans hvEq] at hLt
          exact lt_irrefl _ hLt
      have hAL1 : AL.length ≤ 1 := hARNe_imp hARNe
      have hARMax : AR.length ≤ m - j + 1 := (esCapCupBlock_max_chains (m - j) j AR).1 hAR
      have hULe : U'.length ≤ j + 1 := by
        rw [hULen]
        by_cases hULNil : UL = []
        · rw [hULNil, List.length_nil, zero_add]
          exact (esCapCupBlock_max_chains (m - j) j UR).2 hUR
        · have hUR1 : UR.length ≤ 1 := hULNe_imp hULNil
          have hULMax : UL.length ≤ iMin + cnt + 1 := ihInv.1 UL hUL
          dsimp [j]
          omega
      change A'.length + U'.length ≤ m + 3
      rw [hALen]
      dsimp [j] at hARMax hULe
      omega

/-- **Exact Split-Polygon Erdős–Szekeres Theorem (`ES_split(k) = 2^(k - 2) + 1`)** for all `k ≥ 3`,
with an explicit `OrderedPlanarConfig (2 ^ (k - 2))` witness avoiding `HasPlanarSplitKGon`
(as well as `HasConvexNGon k`). -/
theorem es_split_exact_all_k (k : ℕ) (hk : 3 ≤ k) :
    (∀ (N : ℕ) (cfg : OrderedPlanarConfig N), 2 ^ (k - 2) + 1 ≤ N → HasPlanarSplitKGon cfg k) ∧
    (∃ cfg : OrderedPlanarConfig (2 ^ (k - 2)),
      ¬ HasPlanarSplitKGon cfg k ∧ ¬ HasConvexNGon k cfg.pointFinset) := by
  constructor
  · intro N cfg hN
    by_contra hNoSplit
    have hLastTwoCap : ∀ {L : List (Fin N)}, 2 ≤ L.length → IsCapChain cfg L →
        ∃ u v : Fin N, u < v ∧ L.getLast? = some v := by
      intro L hL hC
      induction hC with
      | nil => simp at hL
      | single _ => simp at hL
      | pair a b h => exact ⟨a, b, h, rfl⟩
      | cons a b c rest _ _ ih =>
        obtain ⟨u, v, huv, hLast⟩ := ih (by simp)
        exact ⟨u, v, huv, by rwa [List.getLast?_cons_cons]⟩
    have hLastTwoCup : ∀ {L : List (Fin N)}, 2 ≤ L.length → IsCupChain cfg L →
        ∃ u v : Fin N, u < v ∧ L.getLast? = some v := by
      intro L hL hC
      induction hC with
      | nil => simp at hL
      | single _ => simp at hL
      | pair a b h => exact ⟨a, b, h, rfl⟩
      | cons a b c rest _ _ ih =>
        obtain ⟨u, v, huv, hLast⟩ := ih (by simp)
        exact ⟨u, v, huv, by rwa [List.getLast?_cons_cons]⟩
    have hNoCap : ¬ ∃ A : List (Fin N), IsCapChain cfg A ∧ A.length = k := by
      rintro ⟨A, hCap, hLen⟩
      obtain ⟨u, v, huv, hLast⟩ := hLastTwoCap (by omega) hCap
      exact hNoSplit ⟨v, A, [u, v], by omega, by simp,
        (OrderedTripleColoring.ofPlanar_isRedCap_iff cfg A).mpr hCap,
        OrderedTripleColoring.IsBlueCup.pair u v huv,
        hLast, by simp, by simp [hLen]⟩
    have hNoCup : ¬ ∃ U : List (Fin N), IsCupChain cfg U ∧ U.length = k := by
      rintro ⟨U, hCup, hLen⟩
      obtain ⟨u, v, huv, hLast⟩ := hLastTwoCup (by omega) hCup
      exact hNoSplit ⟨v, [u, v], U, by simp, by omega,
        OrderedTripleColoring.IsRedCap.pair u v huv,
        (OrderedTripleColoring.ofPlanar_isBlueCup_iff cfg U).mpr hCup,
        by simp, hLast, by simp [hLen]; omega⟩
    have hLe := planar_split_upper_bound cfg (by omega) (by omega) le_rfl le_rfl (by omega)
      hNoCap hNoCup hNoSplit
    rw [splitThresholdCount_diag k (by omega)] at hLe
    omega
  · let m : ℕ := k - 2
    have hm : 1 ≤ m := by dsimp [m]; omega
    have hSize : esRangeSize m 0 m = 2 ^ (k - 2) := by
      rw [esRangeSize_eq_sum (by omega)]
      simp only [zero_add]
      simpa [m] using Nat.sum_range_choose m
    let cfg₀ := esRangeConfig m 0 m
    let cfg := castOrderedPlanarConfig hSize cfg₀
    refine ⟨cfg, ?_, ?_⟩
    · rintro ⟨v, A, U, _hA2, _hU2, hRedA, hBlueU, hALast, hULast, hSum⟩
      have hCap : IsCapChain cfg A := (OrderedTripleColoring.ofPlanar_isRedCap_iff cfg A).mp hRedA
      have hCup : IsCupChain cfg U := (OrderedTripleColoring.ofPlanar_isBlueCup_iff cfg U).mp hBlueU
      have hCap₀ := castOrderedPlanarConfig_capChain hSize hCap
      have hCup₀ := castOrderedPlanarConfig_cupChain hSize hCup
      have hBound := esRangeConfig_rightEndpoint_sum_le m 0 m (by omega)
        (v.cast hSize.symm) (A.map (Fin.cast hSize.symm)) (U.map (Fin.cast hSize.symm))
        hCap₀ (by rw [List.getLast?_map, hALast]; rfl)
        hCup₀ (by rw [List.getLast?_map, hULast]; rfl)
      simp only [List.length_map] at hBound
      dsimp [m] at hBound
      omega
    · intro hG
      have hInv := esRangeConfig_invariants m 0 hm m (by omega)
      have hEqK : m + 2 = k := by dsimp [m]; omega
      apply hInv.2.2
      rw [hEqK]
      rcases hG with ⟨T, hTSub, hTCard, hTConv⟩
      refine ⟨T, ?_, hTCard, hTConv⟩
      intro p hp
      rcases Finset.mem_image.mp (hTSub hp) with ⟨i, _, rfl⟩
      exact Finset.mem_image_of_mem cfg₀.pts (Finset.mem_univ (i.cast hSize.symm))

/-- **Exact Split-Polygon Heptagon Threshold (`ES_split(7) = 33`)**. -/
theorem es_split_7_exact_33 :
    (∀ (N : ℕ) (cfg : OrderedPlanarConfig N), 33 ≤ N → HasPlanarSplitKGon cfg 7) ∧
    (∃ cfg : OrderedPlanarConfig 32,
      ¬ HasPlanarSplitKGon cfg 7 ∧ ¬ HasConvexNGon 7 cfg.pointFinset) := by
  simpa using es_split_exact_all_k 7 (by omega)

end SplitThresholdSection


/-! ## Section C: Baek–Balko Theorem 8 (Decomposable Point Sets) & Exact Cap-Cup Bound -/

section DecomposableAndExactSection

open OrderedPlanarConfig

/-- **Erdős–Szekeres Cap-Cup Bound** (`ES_cap_cup(a, b) ≤ C(a + b - 4, a - 2)`):
every ordered triple coloring avoiding red `a`-caps and blue `b`-cups (`2 ≤ a, b`) has at most
`(a + b - 4).choose (a - 2)` points. -/
theorem es_cap_cup_bound {N a b : ℕ} (χ : OrderedTripleColoring N)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hNoCap : ¬ χ.HasRedCap a) (hNoCup : ¬ χ.HasBlueCup b) :
    N ≤ (a + b - 4).choose (a - 2) := by
  have hNoSplit : ¬ χ.HasSplitKGon (a + b - 2) := by
    rintro ⟨v, A, U, hA2, hU2, hA, hU, _, _, hSum⟩
    by_cases hALen : a ≤ A.length
    · exact hNoCap ⟨A.take a, OrderedTripleColoring.isRedCap_take a hA,
        by simp [List.length_take, Nat.min_eq_left hALen]⟩
    · have hULen : b ≤ U.length := by omega
      exact hNoCup ⟨U.take b, OrderedTripleColoring.isBlueCup_take b hU,
        by simp [List.length_take, Nat.min_eq_left hULen]⟩
  have hLe := χ.split_threshold_upper_bound ha hb (by omega) (by omega) le_rfl hNoCap hNoCup hNoSplit
  have hVal : splitThresholdCount a b (a + b - 2) = (a + b - 4).choose (a - 2) := by
    unfold splitThresholdCount
    have h1 : a + b - (a + b - 2) - 1 = 1 := by omega
    have h2 : a + b - 2 - 2 = a + b - 4 := by omega
    have h3 : a + b - 2 - a = b - 2 := by omega
    rw [h1, h2, h3, Finset.sum_range_one, add_zero, ← Nat.choose_symm (by omega : a - 2 ≤ a + b - 4)]
    congr 1; omega
  omega

/-- Planar cap-cup upper bound for `OrderedPlanarConfig`. -/
theorem planar_cap_cup_bound {N a b : ℕ} (cfg : OrderedPlanarConfig N)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hNoCap : ¬ HasNCap cfg a) (hNoCup : ¬ HasNCup cfg b) :
    N ≤ (a + b - 4).choose (a - 2) := by
  refine es_cap_cup_bound (OrderedTripleColoring.ofPlanar cfg) ha hb ?_ ?_
  · rintro ⟨A, hA, hLen⟩
    exact hNoCap ⟨A, (OrderedTripleColoring.ofPlanar_isRedCap_iff cfg A).mp hA, hLen⟩
  · rintro ⟨U, hU, hLen⟩
    exact hNoCup ⟨U, (OrderedTripleColoring.ofPlanar_isBlueCup_iff cfg U).mp hU, hLen⟩

/-- A positive-slope decomposable split at index `m`:
every `(L, L, R)` triple is a `CupTriple` and every `(L, R, R)` triple is a `CapTriple`. -/
def HasPosSplit {N : ℕ} (cfg : OrderedPlanarConfig N) (m : ℕ) : Prop :=
  (0 < m ∧ m < N) ∧
  (∀ i j k : Fin N, i < j → j.1 < m → m ≤ k.1 → CupTriple cfg i j k) ∧
  (∀ i j k : Fin N, i.1 < m → m ≤ j.1 → j < k → CapTriple cfg i j k)

/-- A negative-slope decomposable split at index `m` (vertical reflection of `HasPosSplit`). -/
def HasNegSplit {N : ℕ} (cfg : OrderedPlanarConfig N) (m : ℕ) : Prop :=
  (0 < m ∧ m < N) ∧
  (∀ i j k : Fin N, i < j → j.1 < m → m ≤ k.1 → CapTriple cfg i j k) ∧
  (∀ i j k : Fin N, i.1 < m → m ≤ j.1 → j < k → CupTriple cfg i j k)

lemma hasNegSplit_iff_reflectVertical {N : ℕ} (cfg : OrderedPlanarConfig N) (m : ℕ) :
    HasNegSplit cfg m ↔ HasPosSplit cfg.reflectVertical m := by
  unfold HasNegSplit HasPosSplit
  simp only [cupTriple_reflectVertical_iff, capTriple_reflectVertical_iff]

/-- Inductive class of **contiguously decomposable** ordered planar configurations (recursive contiguous abscissa cuts via `HasPosSplit` / `HasNegSplit`, a proper subclass of Baek–Balko 2025 §4 arbitrary deep-below decomposable sets `IsDeepBelowDecomposable`). -/
inductive IsContiguouslyDecomposable : ∀ {N : ℕ}, OrderedPlanarConfig N → Prop
  | base {N : ℕ} (hN : N ≤ 1) (cfg : OrderedPlanarConfig N) : IsContiguouslyDecomposable cfg
  | split {N : ℕ} (cfg : OrderedPlanarConfig N) (m : ℕ)
      (hSplit : HasPosSplit cfg m ∨ HasNegSplit cfg m)
      (hL : IsContiguouslyDecomposable (cfg.restrictFinset (Finset.univ.filter (fun i : Fin N => i.1 < m))))
      (hR : IsContiguouslyDecomposable (cfg.restrictFinset (Finset.univ.filter (fun i : Fin N => m ≤ i.1)))) :
      IsContiguouslyDecomposable cfg

lemma restrictFinset_reflectVertical {N : ℕ} (cfg : OrderedPlanarConfig N) (F : Finset (Fin N)) :
    cfg.reflectVertical.restrictFinset F = (cfg.restrictFinset F).reflectVertical := by
  cases cfg; rfl

lemma isContiguouslyDecomposable_reflectVertical {N : ℕ} {cfg : OrderedPlanarConfig N}
    (h : IsContiguouslyDecomposable cfg) : IsContiguouslyDecomposable cfg.reflectVertical := by
  induction h with
  | base hN cfg => exact IsContiguouslyDecomposable.base hN cfg.reflectVertical
  | split cfg m hSplit hL hR ihL ihR =>
    have hSplit' : HasPosSplit cfg.reflectVertical m ∨ HasNegSplit cfg.reflectVertical m := by
      rcases hSplit with hp | hn
      · right
        rw [hasNegSplit_iff_reflectVertical]
        simpa [reflectVertical] using hp
      · left
        exact (hasNegSplit_iff_reflectVertical cfg m).mp hn
    refine IsContiguouslyDecomposable.split cfg.reflectVertical m hSplit' ?_ ?_
    · rw [restrictFinset_reflectVertical]; exact ihL
    · rw [restrictFinset_reflectVertical]; exact ihR

lemma strictMono_eq_of_same_finset_image {K M : ℕ} {f g : Fin K → Fin M}
    (hf : StrictMono f) (hg : StrictMono g)
    (hImg : Finset.image f Finset.univ = Finset.image g Finset.univ) :
    ∀ t : Fin K, f t = g t := by
  have hMain : ∀ (n : ℕ) (t : Fin K), t.1 = n → f t = g t := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t ht
      have hInG : f t ∈ Finset.image g Finset.univ := by
        rw [← hImg]
        exact Finset.mem_image_of_mem f (Finset.mem_univ t)
      rcases Finset.mem_image.mp hInG with ⟨j, _, hjEq⟩
      have hInF : g t ∈ Finset.image f Finset.univ := by
        rw [hImg]
        exact Finset.mem_image_of_mem g (Finset.mem_univ t)
      rcases Finset.mem_image.mp hInF with ⟨i, _, hiEq⟩
      have htj : t ≤ j := by
        by_contra hlt'
        have hlt : j < t := lt_of_not_ge hlt'
        have hij_eq : f j = g j := ih j.1 (by rw [← ht]; exact hlt) j rfl
        exact (ne_of_lt hlt) (hf.injective (hij_eq.trans hjEq))
      have hti : t ≤ i := by
        by_contra hlt'
        have hlt : i < t := lt_of_not_ge hlt'
        have hii_eq : f i = g i := ih i.1 (by rw [← ht]; exact hlt) i rfl
        exact (ne_of_lt hlt) (hg.injective (hii_eq.symm.trans hiEq))
      exact le_antisymm (hiEq ▸ hf.monotone hti) (hjEq ▸ hg.monotone htj)
  intro t
  exact hMain t.1 t rfl

lemma restrictFinset_cupTriple_iff {N : ℕ} (cfg : OrderedPlanarConfig N) (F : Finset (Fin N))
    (r s t : Fin F.card) :
    (cfg.restrictFinset F).CupTriple r s t ↔
      cfg.CupTriple (F.orderEmbOfFin rfl r) (F.orderEmbOfFin rfl s) (F.orderEmbOfFin rfl t) := by
  unfold OrderedPlanarConfig.CupTriple OrderedPlanarConfig.restrictFinset
  simp only [(F.orderEmbOfFin rfl).lt_iff_lt]

lemma restrictFinset_capTriple_iff {N : ℕ} (cfg : OrderedPlanarConfig N) (F : Finset (Fin N))
    (r s t : Fin F.card) :
    (cfg.restrictFinset F).CapTriple r s t ↔
      cfg.CapTriple (F.orderEmbOfFin rfl r) (F.orderEmbOfFin rfl s) (F.orderEmbOfFin rfl t) := by
  unfold OrderedPlanarConfig.CapTriple OrderedPlanarConfig.restrictFinset
  simp only [(F.orderEmbOfFin rfl).lt_iff_lt]

lemma isContiguouslyDecomposable_of_same_triples {N : ℕ} {cfgA cfgB : OrderedPlanarConfig N}
    (h : IsContiguouslyDecomposable cfgA)
    (hCup : ∀ i j k : Fin N, cfgA.CupTriple i j k ↔ cfgB.CupTriple i j k)
    (hCap : ∀ i j k : Fin N, cfgA.CapTriple i j k ↔ cfgB.CapTriple i j k) :
    IsContiguouslyDecomposable cfgB := by
  induction h with
  | base hN _ => exact IsContiguouslyDecomposable.base hN cfgB
  | split cfg₀ m hSplit _ _ ihL ihR =>
    have hSplitB : HasPosSplit cfgB m ∨ HasNegSplit cfgB m := by
      rcases hSplit with ⟨hm, h1, h2⟩ | ⟨hm, h1, h2⟩
      · exact Or.inl ⟨hm, fun i j k hij hj hk => (hCup i j k).mp (h1 i j k hij hj hk),
          fun i j k hi hj hjk => (hCap i j k).mp (h2 i j k hi hj hjk)⟩
      · exact Or.inr ⟨hm, fun i j k hij hj hk => (hCap i j k).mp (h1 i j k hij hj hk),
          fun i j k hi hj hjk => (hCup i j k).mp (h2 i j k hi hj hjk)⟩
    refine IsContiguouslyDecomposable.split cfgB m hSplitB (ihL ?_ ?_) (ihR ?_ ?_)
    · intro r s t
      rw [restrictFinset_cupTriple_iff, restrictFinset_cupTriple_iff]
      exact hCup _ _ _
    · intro r s t
      rw [restrictFinset_capTriple_iff, restrictFinset_capTriple_iff]
      exact hCap _ _ _
    · intro r s t
      rw [restrictFinset_cupTriple_iff, restrictFinset_cupTriple_iff]
      exact hCup _ _ _
    · intro r s t
      rw [restrictFinset_capTriple_iff, restrictFinset_capTriple_iff]
      exact hCap _ _ _

lemma isContiguouslyDecomposable_castOrderedPlanarConfig {M N : ℕ} (hEq : M = N)
    {cfg : OrderedPlanarConfig M} (h : IsContiguouslyDecomposable cfg) :
    IsContiguouslyDecomposable (castOrderedPlanarConfig hEq cfg) := by
  subst hEq
  exact isContiguouslyDecomposable_of_same_triples h (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)

lemma isContiguouslyDecomposable_cupArcAppend {NL NR : ℕ}
    {cfgL : OrderedPlanarConfig NL} {cfgR : OrderedPlanarConfig NR}
    (hNL : 0 < NL) (hNR : 0 < NR)
    (hL : IsContiguouslyDecomposable cfgL) (hR : IsContiguouslyDecomposable cfgR) :
    IsContiguouslyDecomposable (cupArcAppend cfgL cfgR) := by
  let cfg := cupArcAppend cfgL cfgR
  have hPos : HasPosSplit cfg NL := by
    refine ⟨⟨hNL, by omega⟩, ?_, ?_⟩
    · intro i j k hij hj hk
      let ia : Fin NL := ⟨i.1, lt_trans hij hj⟩
      let ib : Fin NL := ⟨j.1, hj⟩
      let jc : Fin NR := ⟨k.1 - NL, by omega⟩
      have hia : Fin.castAdd NR ia = i := Fin.ext rfl
      have hib : Fin.castAdd NR ib = j := Fin.ext rfl
      have hjc : Fin.natAdd NL jc = k := Fin.ext (by simp [jc, Fin.natAdd]; omega)
      rw [← hia, ← hib, ← hjc]
      exact cupArcAppend_two_left_one_right_cup cfgL cfgR (show ia < ib from hij) jc
    · intro i j k hi hj hjk
      let ia : Fin NL := ⟨i.1, hi⟩
      let jb : Fin NR := ⟨j.1 - NL, by omega⟩
      let jc : Fin NR := ⟨k.1 - NL, by omega⟩
      have hia : Fin.castAdd NR ia = i := Fin.ext rfl
      have hjb : Fin.natAdd NL jb = j := Fin.ext (by simp [jb, Fin.natAdd]; omega)
      have hjc : Fin.natAdd NL jc = k := Fin.ext (by simp [jc, Fin.natAdd]; omega)
      have hjbc : jb < jc := by change j.1 - NL < k.1 - NL; omega
      rw [← hia, ← hjb, ← hjc]
      exact cupArcAppend_one_left_two_right_cap cfgL cfgR ia hjbc
  let FL := Finset.univ.filter (fun x : Fin (NL + NR) => x.1 < NL)
  have hFLEq : FL = Finset.image (Fin.castAdd NR) Finset.univ := by
    ext x
    simp only [FL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hx => ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.2⟩
  have hCastInj : Function.Injective (Fin.castAdd NR : Fin NL → Fin (NL + NR)) :=
    fun a b h => Fin.ext (by simpa [Fin.castAdd] using Fin.ext_iff.mp h)
  have hCardL : FL.card = NL := by
    rw [hFLEq, Finset.card_image_of_injective _ hCastInj, Finset.card_fin]
  let fL : Fin FL.card → Fin (NL + NR) := fun r => FL.orderEmbOfFin rfl r
  let gL : Fin FL.card → Fin (NL + NR) := fun r => Fin.castAdd NR (r.cast hCardL)
  have hfL : StrictMono fL := (FL.orderEmbOfFin rfl).strictMono
  have hgL : StrictMono gL := fun a b hab => fin_castAdd_lt_castAdd_iff.mpr hab
  have hImgFL : Finset.image fL Finset.univ = FL := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      exact Finset.orderEmbOfFin_mem FL rfl r
    · rw [Finset.card_image_of_injective _ hfL.injective, Finset.card_fin]
  have hImgGL : Finset.image gL Finset.univ = FL := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      simp only [FL, gL, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castAdd]
      exact (r.cast hCardL).2
    · rw [Finset.card_image_of_injective _ hgL.injective, Finset.card_fin]
  have hfgL : ∀ r : Fin FL.card, fL r = gL r :=
    strictMono_eq_of_same_finset_image hfL hgL (hImgFL.trans hImgGL.symm)
  have hLDecomp : IsContiguouslyDecomposable (cfg.restrictFinset FL) := by
    refine isContiguouslyDecomposable_of_same_triples
      (isContiguouslyDecomposable_castOrderedPlanarConfig hCardL.symm hL) ?_ ?_
    · intro r s t
      rw [restrictFinset_cupTriple_iff, show FL.orderEmbOfFin rfl r = gL r from hfgL r,
        show FL.orderEmbOfFin rfl s = gL s from hfgL s,
        show FL.orderEmbOfFin rfl t = gL t from hfgL t]
      exact (cupArcAppend_left_cupTriple cfgL cfgR
        (ia := r.cast hCardL) (ib := s.cast hCardL) (ic := t.cast hCardL)).symm
    · intro r s t
      rw [restrictFinset_capTriple_iff, show FL.orderEmbOfFin rfl r = gL r from hfgL r,
        show FL.orderEmbOfFin rfl s = gL s from hfgL s,
        show FL.orderEmbOfFin rfl t = gL t from hfgL t]
      exact (cupArcAppend_left_capTriple cfgL cfgR
        (ia := r.cast hCardL) (ib := s.cast hCardL) (ic := t.cast hCardL)).symm
  let FR := Finset.univ.filter (fun x : Fin (NL + NR) => NL ≤ x.1)
  have hFREq : FR = Finset.image (Fin.natAdd NL) Finset.univ := by
    ext x
    simp only [FR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hx => ⟨⟨x.1 - NL, by omega⟩, Fin.ext (by simp [Fin.natAdd]; omega)⟩, ?_⟩
    rintro ⟨t, rfl⟩
    simp [Fin.natAdd]
  have hNatInj : Function.Injective (Fin.natAdd NL : Fin NR → Fin (NL + NR)) :=
    fun a b h => Fin.ext (by have := Fin.ext_iff.mp h; simp [Fin.natAdd] at this; omega)
  have hCardR : FR.card = NR := by
    rw [hFREq, Finset.card_image_of_injective _ hNatInj, Finset.card_fin]
  let fR : Fin FR.card → Fin (NL + NR) := fun r => FR.orderEmbOfFin rfl r
  let gR : Fin FR.card → Fin (NL + NR) := fun r => Fin.natAdd NL (r.cast hCardR)
  have hfR : StrictMono fR := (FR.orderEmbOfFin rfl).strictMono
  have hgR : StrictMono gR := fun a b hab => fin_natAdd_lt_natAdd_iff.mpr hab
  have hImgFR : Finset.image fR Finset.univ = FR := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      exact Finset.orderEmbOfFin_mem FR rfl r
    · rw [Finset.card_image_of_injective _ hfR.injective, Finset.card_fin]
  have hImgGR : Finset.image gR Finset.univ = FR := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      simp [FR, gR, Fin.natAdd]
    · rw [Finset.card_image_of_injective _ hgR.injective, Finset.card_fin]
  have hfgR : ∀ r : Fin FR.card, fR r = gR r :=
    strictMono_eq_of_same_finset_image hfR hgR (hImgFR.trans hImgGR.symm)
  have hRDecomp : IsContiguouslyDecomposable (cfg.restrictFinset FR) := by
    refine isContiguouslyDecomposable_of_same_triples
      (isContiguouslyDecomposable_castOrderedPlanarConfig hCardR.symm hR) ?_ ?_
    · intro r s t
      rw [restrictFinset_cupTriple_iff, show FR.orderEmbOfFin rfl r = gR r from hfgR r,
        show FR.orderEmbOfFin rfl s = gR s from hfgR s,
        show FR.orderEmbOfFin rfl t = gR t from hfgR t]
      exact (cupArcAppend_right_cupTriple cfgL cfgR
        (ja := r.cast hCardR) (jb := s.cast hCardR) (jc := t.cast hCardR)).symm
    · intro r s t
      rw [restrictFinset_capTriple_iff, show FR.orderEmbOfFin rfl r = gR r from hfgR r,
        show FR.orderEmbOfFin rfl s = gR s from hfgR s,
        show FR.orderEmbOfFin rfl t = gR t from hfgR t]
      exact (cupArcAppend_right_capTriple cfgL cfgR
        (ja := r.cast hCardR) (jb := s.cast hCardR) (jc := t.cast hCardR)).symm
  exact IsContiguouslyDecomposable.split cfg NL (Or.inl hPos) hLDecomp hRDecomp

/-- Every constructive Erdős–Szekeres cap–cup block `esCapCupBlock p q` is `IsContiguouslyDecomposable`. -/
theorem esCapCupBlock_isContiguouslyDecomposable : ∀ (p q : ℕ), IsContiguouslyDecomposable (esCapCupBlock p q)
  | 0, q => by
    unfold esCapCupBlock
    exact isContiguouslyDecomposable_castOrderedPlanarConfig (choose_zero_base q)
      (IsContiguouslyDecomposable.base le_rfl singletonPlanarConfig)
  | p + 1, 0 => by
    unfold esCapCupBlock
    exact isContiguouslyDecomposable_castOrderedPlanarConfig (choose_right_zero_base p)
      (IsContiguouslyDecomposable.base le_rfl singletonPlanarConfig)
  | p + 1, q + 1 => by
    unfold esCapCupBlock
    exact isContiguouslyDecomposable_castOrderedPlanarConfig (choose_step_eq p q)
      (isContiguouslyDecomposable_cupArcAppend
        (Nat.choose_pos (Nat.le_add_right (p + 1) q))
        (Nat.choose_pos (Nat.le_add_right p (q + 1)))
        (esCapCupBlock_isContiguouslyDecomposable (p + 1) q)
        (esCapCupBlock_isContiguouslyDecomposable p (q + 1)))

lemma esRangeSize_pos (m iMin : ℕ) : ∀ (cnt : ℕ), 0 < esRangeSize m iMin cnt
  | 0 => by
    unfold esRangeSize esBlockSize
    exact Nat.choose_pos (Nat.le_add_right _ _)
  | cnt + 1 => by
    unfold esRangeSize esBlockSize
    have hL := esRangeSize_pos m iMin cnt
    have hR := Nat.choose_pos (Nat.le_add_right (m - (iMin + cnt + 1)) (iMin + cnt + 1))
    omega

/-- Every slope-separated block-range witness `esRangeConfig m iMin cnt` is `IsContiguouslyDecomposable`. -/
theorem esRangeConfig_isContiguouslyDecomposable (m iMin : ℕ) :
    ∀ (cnt : ℕ), IsContiguouslyDecomposable (esRangeConfig m iMin cnt)
  | 0 => esCapCupBlock_isContiguouslyDecomposable (m - iMin) iMin
  | cnt + 1 =>
    isContiguouslyDecomposable_cupArcAppend
      (esRangeSize_pos m iMin cnt)
      (Nat.choose_pos (Nat.le_add_right _ _))
      (esRangeConfig_isContiguouslyDecomposable m iMin cnt)
      (esCapCupBlock_isContiguouslyDecomposable (m - (iMin + cnt + 1)) (iMin + cnt + 1))

/-- In a positive-slope split `HasPosSplit cfg m`, any cup `U` in the left part (`< m`) and
cap `A` in the right part (`≥ m`) of lengths `≥ 2` combine into a convex `(|U| + |A|)`-gon. -/
theorem hasConvexNGon_of_posSplit_cup_cap {N m : ℕ} {cfg : OrderedPlanarConfig N}
    (hPos : HasPosSplit cfg m)
    {U A : List (Fin N)} (hU : IsCupChain cfg U) (hA : IsCapChain cfg A)
    (_hULen : 2 ≤ U.length) (_hALen : 2 ≤ A.length)
    (hUL : ∀ x ∈ U, x.1 < m) (hAR : ∀ y ∈ A, m ≤ y.1) :
    HasConvexNGon (U.length + A.length) cfg.pointFinset := by
  classical
  let idxSet : Finset (Fin N) := U.toFinset ∪ A.toFinset
  let T : Finset Point := idxSet.image cfg.pts
  have hDisj : Disjoint U.toFinset A.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxU hxA
    have h1 := hUL x (List.mem_toFinset.mp hxU)
    have h2 := hAR x (List.mem_toFinset.mp hxA)
    omega
  have hCardIdx : idxSet.card = U.length + A.length := by
    dsimp [idxSet]
    rw [Finset.card_union_of_disjoint hDisj,
      List.toFinset_card_of_nodup hU.nodup, List.toFinset_card_of_nodup hA.nodup]
  have hCardT : T.card = U.length + A.length := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ cfg.pts_injective, hCardIdx]
  have hSub : T ⊆ cfg.pointFinset := by
    intro p hp
    dsimp [T] at hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hGP_T : GeneralPosition T := generalPosition_subset hSub cfg.generalPosition_pointFinset
  have hConv : InConvexPosition T := by
    rw [inConvexPosition_iff_four_subsets hGP_T]
    intro F hFSub hFCard
    have hFIdx : ∃ G : Finset (Fin N), G ⊆ idxSet ∧ G.card = 4 ∧ F = G.image cfg.pts := by
      have hSubImg : F ⊆ idxSet.image cfg.pts := hFSub
      choose f hf using fun p (hp : p ∈ F) => Finset.mem_image.mp (hSubImg hp)
      let G : Finset (Fin N) := F.attach.image (fun p => f p.1 p.2)
      refine ⟨G, ?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_image.mp hi with ⟨p, _, rfl⟩
        exact (hf p.1 p.2).1
      · rw [Finset.card_image_of_injective]
        · rw [Finset.card_attach, hFCard]
        · intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hEq
          have h1 := (hf p₁ hp₁).2
          have h2 := (hf p₂ hp₂).2
          exact Subtype.ext (h1.symm.trans ((congr_arg cfg.pts hEq).trans h2))
      · ext p
        simp only [G, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hp
          exact ⟨f p hp, ⟨p, hp, rfl⟩, (hf p hp).2⟩
        · rintro ⟨i, ⟨q, hq, rfl⟩, rfl⟩
          rwa [(hf q hq).2]
    rcases hFIdx with ⟨G, hGSub, hGCard, rfl⟩
    have hGsLen : (G.sort (· ≤ ·)).length = 4 := (Finset.length_sort _).trans hGCard
    have hGsSorted : (G.sort (· ≤ ·)).Pairwise (· < ·) := finset_sort_pairwise_lt G
    obtain ⟨i₁, i₂, i₃, i₄, hEqGs⟩ : ∃ i₁ i₂ i₃ i₄, G.sort (· ≤ ·) = [i₁, i₂, i₃, i₄] := by
      rcases hEq : G.sort (· ≤ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | e⟩⟩⟩⟩
      · rw [hEq] at hGsLen; simp at hGsLen
      · rw [hEq] at hGsLen; simp at hGsLen
      · rw [hEq] at hGsLen; simp at hGsLen
      · rw [hEq] at hGsLen; simp at hGsLen
      · exact ⟨a, b, c, d, rfl⟩
      · rw [hEq] at hGsLen; simp at hGsLen
    rw [hEqGs] at hGsSorted
    have h12 : i₁ < i₂ := (List.pairwise_cons.mp hGsSorted).1 i₂ (by simp)
    have h13 : i₁ < i₃ := (List.pairwise_cons.mp hGsSorted).1 i₃ (by simp)
    have h14 : i₁ < i₄ := (List.pairwise_cons.mp hGsSorted).1 i₄ (by simp)
    have h23 : i₂ < i₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp hGsSorted).2).1 i₃ (by simp)
    have h24 : i₂ < i₄ := (List.pairwise_cons.mp (List.pairwise_cons.mp hGsSorted).2).1 i₄ (by simp)
    have h34 : i₃ < i₄ :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hGsSorted).2).2).1 i₄ (by simp)
    have hGSet : G = {i₁, i₂, i₃, i₄} := by
      ext x
      have hMem := Finset.mem_sort (r := (· ≤ ·)) (s := G) (a := x)
      rw [hEqGs] at hMem
      simpa using hMem.symm
    have hImgEq : G.image cfg.pts = {cfg.pts i₁, cfg.pts i₂, cfg.pts i₃, cfg.pts i₄} := by
      rw [hGSet]; simp [Finset.image_insert, Finset.image_singleton]
    rw [hImgEq, four_point_inConvexPosition_iff_x_ordered
      (cfg.xStrictMono h12) (cfg.xStrictMono h23) (cfg.xStrictMono h34)
      (cfg.genPos i₁ i₂ i₃ h12 h23) (cfg.genPos i₁ i₂ i₄ h12 h24)
      (cfg.genPos i₁ i₃ i₄ h13 h34) (cfg.genPos i₂ i₃ i₄ h23 h34)]
    have hMemG : ∀ x, x ∈ ({i₁, i₂, i₃, i₄} : Finset (Fin N)) → x ∈ U ∨ x ∈ A := by
      intro x hx
      have hx' : x ∈ G := by rw [hGSet]; exact hx
      have hxIdx := hGSub hx'
      dsimp [idxSet] at hxIdx
      simpa [List.mem_toFinset] using hxIdx
    have hCase : ∀ x ∈ ({i₁, i₂, i₃, i₄} : Finset (Fin N)),
        (x.1 < m → x ∈ U) ∧ (m ≤ x.1 → x ∈ A) := by
      intro x hx
      constructor
      · intro hlt
        rcases hMemG x hx with hxu | hxa
        · exact hxu
        · exfalso; exact absurd (hAR x hxa) (by omega)
      · intro hge
        rcases hMemG x hx with hxu | hxa
        · exfalso; exact absurd (hUL x hxu) (by omega)
        · exact hxa
    have hCupAll : ∀ {x y z : Fin N}, x < y → y < z → x ∈ U → y ∈ U → z ∈ U →
        0 < orient (cfg.pts x) (cfg.pts y) (cfg.pts z) :=
      fun hxy hyz hx hy hz => (hU.all_triples _ hx _ hy _ hz hxy hyz).2.2
    have hCapAll : ∀ {x y z : Fin N}, x < y → y < z → x ∈ A → y ∈ A → z ∈ A →
        orient (cfg.pts x) (cfg.pts y) (cfg.pts z) < 0 :=
      fun hxy hyz hx hy hz => (hA.all_triples _ hx _ hy _ hz hxy hyz).2.2
    by_cases hm2 : i₂.1 < m <;> by_cases hm3 : i₃.1 < m <;> by_cases hm4 : i₄.1 < m
    · have hm1 : i₁.1 < m := lt_trans (Fin.lt_def.mp h12) hm2
      have o123 := hCupAll h12 h23 ((hCase i₁ (by simp)).1 hm1) ((hCase i₂ (by simp)).1 hm2) ((hCase i₃ (by simp)).1 hm3)
      have o124 := hCupAll h12 h24 ((hCase i₁ (by simp)).1 hm1) ((hCase i₂ (by simp)).1 hm2) ((hCase i₄ (by simp)).1 hm4)
      have o134 := hCupAll h13 h34 ((hCase i₁ (by simp)).1 hm1) ((hCase i₃ (by simp)).1 hm3) ((hCase i₄ (by simp)).1 hm4)
      have o234 := hCupAll h23 h34 ((hCase i₂ (by simp)).1 hm2) ((hCase i₃ (by simp)).1 hm3) ((hCase i₄ (by simp)).1 hm4)
      exact ⟨mul_pos o123 o124, mul_pos o134 o234⟩
    · have hm1 : i₁.1 < m := lt_trans (Fin.lt_def.mp h12) hm2
      have o123 := hCupAll h12 h23 ((hCase i₁ (by simp)).1 hm1) ((hCase i₂ (by simp)).1 hm2) ((hCase i₃ (by simp)).1 hm3)
      have o124 := (hPos.2.1 i₁ i₂ i₄ h12 hm2 (by omega)).2.2
      have o134 := (hPos.2.1 i₁ i₃ i₄ h13 hm3 (by omega)).2.2
      have o234 := (hPos.2.1 i₂ i₃ i₄ h23 hm3 (by omega)).2.2
      exact ⟨mul_pos o123 o124, mul_pos o134 o234⟩
    · exfalso; have := Fin.lt_def.mp h34; omega
    · have o123 := (hPos.2.1 i₁ i₂ i₃ h12 hm2 (by omega)).2.2
      have o124 := (hPos.2.1 i₁ i₂ i₄ h12 hm2 (by omega)).2.2
      have o134 := (hPos.2.2 i₁ i₃ i₄ (lt_trans (Fin.lt_def.mp h12) hm2) (by omega) h34).2.2
      have o234 := (hPos.2.2 i₂ i₃ i₄ hm2 (by omega) h34).2.2
      exact ⟨mul_pos o123 o124, mul_pos_of_neg_of_neg o134 o234⟩
    · exfalso; have := Fin.lt_def.mp h23; omega
    · exfalso; have := Fin.lt_def.mp h23; omega
    · exfalso; have := Fin.lt_def.mp h34; omega
    · by_cases hm1 : i₁.1 < m
      · have o123 := (hPos.2.2 i₁ i₂ i₃ hm1 (by omega) h23).2.2
        have o124 := (hPos.2.2 i₁ i₂ i₄ hm1 (by omega) h24).2.2
        have o134 := (hPos.2.2 i₁ i₃ i₄ hm1 (by omega) h34).2.2
        have o234 := hCapAll h23 h34 ((hCase i₂ (by simp)).2 (by omega)) ((hCase i₃ (by simp)).2 (by omega)) ((hCase i₄ (by simp)).2 (by omega))
        exact ⟨mul_pos_of_neg_of_neg o123 o124, mul_pos_of_neg_of_neg o134 o234⟩
      · have o123 := hCapAll h12 h23 ((hCase i₁ (by simp)).2 (by omega)) ((hCase i₂ (by simp)).2 (by omega)) ((hCase i₃ (by simp)).2 (by omega))
        have o124 := hCapAll h12 h24 ((hCase i₁ (by simp)).2 (by omega)) ((hCase i₂ (by simp)).2 (by omega)) ((hCase i₄ (by simp)).2 (by omega))
        have o134 := hCapAll h13 h34 ((hCase i₁ (by simp)).2 (by omega)) ((hCase i₃ (by simp)).2 (by omega)) ((hCase i₄ (by simp)).2 (by omega))
        have o234 := hCapAll h23 h34 ((hCase i₂ (by simp)).2 (by omega)) ((hCase i₃ (by simp)).2 (by omega)) ((hCase i₄ (by simp)).2 (by omega))
        exact ⟨mul_pos_of_neg_of_neg o123 o124, mul_pos_of_neg_of_neg o134 o234⟩
  exact ⟨T, hSub, hCardT, hConv⟩

lemma splitThresholdCount_symm (a b n : ℕ) (ha : a ≤ n) (hb : b ≤ n) (_hnab : n ≤ a + b - 2) :
    splitThresholdCount b a n = splitThresholdCount a b n := by
  unfold splitThresholdCount
  have hLen : b + a - n - 1 = a + b - n - 1 := by omega
  rw [hLen, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  have hEq : n - b + (a + b - n - 1 - 1 - t) = (n - 2) - (n - a + t) := by omega
  rw [hEq, Nat.choose_symm (by omega : n - a + t ≤ n - 2)]

lemma splitThresholdCount_split_at {a b n c : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hca : n - a < c) (hcb : c ≤ b - 1) :
    splitThresholdCount a c n + splitThresholdCount (n - c + 1) b n = splitThresholdCount a b n := by
  unfold splitThresholdCount
  have hSumLen : a + b - n - 1 = (a + c - n - 1) + ((n - c + 1) + b - n - 1) := by omega
  rw [hSumLen, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1; omega

lemma splitThresholdCount_add_choose_left {a b n : ℕ} (ha : 3 ≤ a) (han : a ≤ n) (_hb : b ≤ n)
    (hnab : n ≤ a + b - 2) :
    (n - 2).choose (n - a) + splitThresholdCount (a - 1) b n = splitThresholdCount a b n := by
  unfold splitThresholdCount
  have hLen : a + b - n - 1 = 1 + ((a - 1) + b - n - 1) := by omega
  have hSub : n - (a - 1) = n - a + 1 := by omega
  rw [hLen, hSub, Finset.sum_range_add, Finset.sum_range_one, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1; omega

lemma splitThresholdCount_add_choose_right {a b n : ℕ} (hb : 3 ≤ b) (han : a ≤ n) (_hbn : b ≤ n)
    (hnab : n ≤ a + b - 2) :
    splitThresholdCount a (b - 1) n + (n - 2).choose (b - 2) = splitThresholdCount a b n := by
  unfold splitThresholdCount
  have hLen : a + b - n - 1 = (a + (b - 1) - n - 1) + 1 := by omega
  have hEnd : n - a + (a + (b - 1) - n - 1) = b - 2 := by omega
  rw [hLen, Finset.sum_range_add, Finset.sum_range_one, add_zero, hEnd]

private lemma contiguouslyDecomposable_posSplit_step {N m a b n : ℕ} {cfg : OrderedPlanarConfig N}
    (hPos : HasPosSplit cfg m)
    (hIH : ∀ {M : ℕ} (cfg' : OrderedPlanarConfig M), M < N → IsContiguouslyDecomposable cfg' →
      ∀ {a' b' n' : ℕ}, 2 ≤ a' → 2 ≤ b' → a' ≤ n' → b' ≤ n' → n' ≤ a' + b' - 2 →
        AvoidsCapCupGon n' a' b' cfg' → M ≤ splitThresholdCount a' b' n')
    (hL : IsContiguouslyDecomposable (cfg.restrictFinset (Finset.univ.filter (fun i : Fin N => i.1 < m))))
    (hR : IsContiguouslyDecomposable (cfg.restrictFinset (Finset.univ.filter (fun i : Fin N => m ≤ i.1))))
    (ha : 2 ≤ a) (hb : 2 ≤ b) (han : a ≤ n) (hbn : b ≤ n) (hnab : n ≤ a + b - 2)
    (hAvoid : AvoidsCapCupGon n a b cfg) :
    N ≤ splitThresholdCount a b n := by
  by_cases ha2 : a = 2
  · subst ha2
    have hST := splitThresholdCount_two_left b n (by omega) (by omega)
    rw [hST]
    by_contra hGt
    exact hAvoid.1 ⟨[⟨0, by omega⟩, ⟨1, by omega⟩], IsCapChain.pair _ _ (by simp [Fin.lt_def]), rfl⟩
  by_cases hb2 : b = 2
  · subst hb2
    have hST := splitThresholdCount_two_right a n (by omega) han (by omega)
    rw [hST]
    by_contra hGt
    exact hAvoid.2.1 ⟨[⟨0, by omega⟩, ⟨1, by omega⟩], IsCupChain.pair _ _ (by simp [Fin.lt_def]), rfl⟩
  have ha3 : 3 ≤ a := by omega
  have hb3 : 3 ≤ b := by omega
  by_cases hEqTop : n = a + b - 2
  · subst hEqTop
    have hCC := planar_cap_cup_bound cfg ha hb hAvoid.1 hAvoid.2.1
    have hVal : splitThresholdCount a b (a + b - 2) = (a + b - 4).choose (a - 2) := by
      unfold splitThresholdCount
      have h1 : a + b - (a + b - 2) - 1 = 1 := by omega
      have h2 : a + b - 2 - 2 = a + b - 4 := by omega
      have h3 : a + b - 2 - a = b - 2 := by omega
      rw [h1, h2, h3, Finset.sum_range_one, add_zero, ← Nat.choose_symm (by omega : a - 2 ≤ a + b - 4)]
      congr 1; omega
    omega
  have hStrictTop : n + 1 ≤ a + b - 2 := by omega
  let FL : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.1 < m)
  let FR : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => m ≤ i.1)
  let cfgL := cfg.restrictFinset FL
  let cfgR := cfg.restrictFinset FR
  have hDisjLR : Disjoint FL FR := by
    rw [Finset.disjoint_left]
    intro i hiL hiR
    simp only [FL, FR, Finset.mem_filter, Finset.mem_univ, true_and] at hiL hiR
    omega
  have hUnionLR : FL ∪ FR = Finset.univ := by
    ext i
    simp only [FL, FR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hNSum : N = FL.card + FR.card := by
    have hCardU : (Finset.univ : Finset (Fin N)).card = N := Finset.card_fin N
    conv_lhs => rw [← hCardU, ← hUnionLR, Finset.card_union_of_disjoint hDisjLR]
  have hFL_lt : FL.card < N := by
    have hmIn : (⟨m, hPos.1.2⟩ : Fin N) ∈ FR := by simp [FR]
    have hFR_pos : 0 < FR.card := Finset.card_pos.mpr ⟨_, hmIn⟩
    omega
  have hFR_lt : FR.card < N := by
    have h0In : (⟨0, by omega⟩ : Fin N) ∈ FL := by simp [FL, hPos.1.1]
    have hFL_pos : 0 < FL.card := Finset.card_pos.mpr ⟨_, h0In⟩
    omega
  let i0 : Fin N := ⟨0, by omega⟩
  let m0 : Fin N := ⟨m, hPos.1.2⟩
  have hLNoCup : ¬ HasNCup cfgL (b - 1) := by
    rintro ⟨U, hU, hLen⟩
    let U' := U.map (FL.orderEmbOfFin rfl)
    have hU' : IsCupChain cfg U' := (isCupChain_map_restrictFinset hU).1
    have hU'Len : U'.length = b - 1 := by simp [U', hLen]
    have hU'L : ∀ x ∈ U', x.1 < m := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
      have huMem := Finset.orderEmbOfFin_mem FL rfl u
      simp only [FL, Finset.mem_filter, Finset.mem_univ, true_and] at huMem
      exact huMem
    have hU'Snoc : IsCupChain cfg (U' ++ [m0]) := by
      have hSnoc : ∀ {L : List (Fin N)}, IsCupChain cfg L → 1 ≤ L.length →
          (∀ x ∈ L, x.1 < m) → IsCupChain cfg (L ++ [m0]) := by
        intro L hL0 hLenL hLtM
        induction hL0 with
        | nil => simp at hLenL
        | single x => exact IsCupChain.pair x m0 (by simp [Fin.lt_def, m0]; exact hLtM x (by simp))
        | pair x y hxy =>
          exact IsCupChain.cons x y m0 [] (hPos.2.1 x y m0 hxy (hLtM y (by simp)) le_rfl)
            (IsCupChain.pair y m0 (by simp [Fin.lt_def, m0]; exact hLtM y (by simp)))
        | cons x y z rest hCup hTail ih =>
          exact IsCupChain.cons x y z (rest ++ [m0]) hCup
            (ih (by simp) (fun w hw => hLtM w (by simp [hw])))
      exact hSnoc hU' (by omega) hU'L
    exact hAvoid.2.1 ⟨U' ++ [m0], hU'Snoc, by simp [hU'Len]; omega⟩
  have hRNoCap : ¬ HasNCap cfgR (a - 1) := by
    rintro ⟨A, hA, hLen⟩
    let A' := A.map (FR.orderEmbOfFin rfl)
    have hA' : IsCapChain cfg A' := (isCapChain_map_restrictFinset hA).1
    have hA'Len : A'.length = a - 1 := by simp [A', hLen]
    have hA'R : ∀ y ∈ A', m ≤ y.1 := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨v, _, rfl⟩
      have hvMem := Finset.orderEmbOfFin_mem FR rfl v
      simp only [FR, Finset.mem_filter, Finset.mem_univ, true_and] at hvMem
      exact hvMem
    have hA'Cons : IsCapChain cfg (i0 :: A') := by
      have hCons : ∀ {L : List (Fin N)}, IsCapChain cfg L → 1 ≤ L.length →
          (∀ y ∈ L, m ≤ y.1) → IsCapChain cfg (i0 :: L) := by
        intro L hL0 hLenL hGeM
        cases hL0 with
        | nil => simp at hLenL
        | single y =>
          exact IsCapChain.pair i0 y (by simp [Fin.lt_def, i0]; have := hPos.1.1; have := hGeM y (by simp); omega)
        | pair y z hyz =>
          exact IsCapChain.cons i0 y z [] (hPos.2.2 i0 y z hPos.1.1 (hGeM y (by simp)) hyz) (IsCapChain.pair y z hyz)
        | cons y z w rest hCap hTail =>
          exact IsCapChain.cons i0 y z (w :: rest)
            (hPos.2.2 i0 y z hPos.1.1 (hGeM y (by simp)) hCap.1)
            (IsCapChain.cons y z w rest hCap hTail)
      exact hCons hA' (by omega) hA'R
    exact hAvoid.1 ⟨i0 :: A', hA'Cons, by simp [hA'Len]; omega⟩
  have hLNoCap : ¬ HasNCap cfgL a := by
    rintro ⟨A, hA, hLen⟩
    exact hAvoid.1 ⟨A.map (FL.orderEmbOfFin rfl), (isCapChain_map_restrictFinset hA).1, by simp [hLen]⟩
  have hLNoGon : ¬ HasConvexNGon n cfgL.pointFinset := fun hG =>
    hAvoid.2.2 (hasConvexNGon_of_restrictFinset hG)
  have hRNoCup : ¬ HasNCup cfgR b := by
    rintro ⟨U, hU, hLen⟩
    exact hAvoid.2.1 ⟨U.map (FR.orderEmbOfFin rfl), (isCupChain_map_restrictFinset hU).1, by simp [hLen]⟩
  have hRNoGon : ¬ HasConvexNGon n cfgR.pointFinset := fun hG =>
    hAvoid.2.2 (hasConvexNGon_of_restrictFinset hG)
  by_cases hL2Cup : HasNCup cfgL 2
  swap
  · have hFL_le : FL.card ≤ 1 := by
      by_contra hGt
      exact hL2Cup ⟨[⟨0, by omega⟩, ⟨1, by omega⟩], IsCupChain.pair _ _ (by simp [Fin.lt_def]), rfl⟩
    have hFR_le : FR.card ≤ splitThresholdCount (a - 1) b n :=
      hIH cfgR hFR_lt hR (by omega) hb (by omega) hbn (by omega) ⟨hRNoCap, hRNoCup, hRNoGon⟩
    have hPosAdd : 1 ≤ (n - 2).choose (n - a) := Nat.choose_pos (by omega)
    have hSumEq := splitThresholdCount_add_choose_left ha3 han hbn (by omega)
    omega
  by_cases hR2Cap : HasNCap cfgR 2
  swap
  · have hFR_le : FR.card ≤ 1 := by
      by_contra hGt
      exact hR2Cap ⟨[⟨0, by omega⟩, ⟨1, by omega⟩], IsCapChain.pair _ _ (by simp [Fin.lt_def]), rfl⟩
    have hFL_le : FL.card ≤ splitThresholdCount a (b - 1) n :=
      hIH cfgL hFL_lt hL ha (by omega) han (by omega) (by omega) ⟨hLNoCap, hLNoCup, hLNoGon⟩
    have hPosAdd : 1 ≤ (n - 2).choose (b - 2) := Nat.choose_pos (by omega)
    have hSumEq := splitThresholdCount_add_choose_right hb3 han hbn (by omega)
    omega
  let cupLens := {l : ℕ | HasNCup cfgL l ∧ l ≤ b - 1}
  have hCupBdd : BddAbove cupLens := ⟨b - 1, fun _ h => h.2⟩
  have h2CupMem : 2 ∈ cupLens := ⟨hL2Cup, by omega⟩
  let cL := sSup cupLens
  have hcLMem := Nat.sSup_mem ⟨2, h2CupMem⟩ hCupBdd
  have hcLGe2 : 2 ≤ cL := le_csSup hCupBdd h2CupMem
  have hcLLe : cL ≤ b - 1 := hcLMem.2
  have hLNoCupNext : ¬ HasNCup cfgL (cL + 1) := by
    intro hNext
    have hNextLe : cL + 1 ≤ b - 1 := by
      by_contra hGt
      have : cL + 1 = b := by omega
      rw [this] at hNext
      exact absurd hNext (fun ⟨U, hU, hLen⟩ =>
        hAvoid.2.1 ⟨U.map (FL.orderEmbOfFin rfl), (isCupChain_map_restrictFinset hU).1, by simp [hLen]⟩)
    have hLe := le_csSup hCupBdd ⟨hNext, hNextLe⟩
    omega
  let capLens := {l : ℕ | HasNCap cfgR l ∧ l ≤ a - 1}
  have hCapBdd : BddAbove capLens := ⟨a - 1, fun _ h => h.2⟩
  have h2CapMem : 2 ∈ capLens := ⟨hR2Cap, by omega⟩
  let dR := sSup capLens
  have hdRMem := Nat.sSup_mem ⟨2, h2CapMem⟩ hCapBdd
  have hdRGe2 : 2 ≤ dR := le_csSup hCapBdd h2CapMem
  have hdRLe : dR ≤ a - 1 := hdRMem.2
  have hRNoCapNext : ¬ HasNCap cfgR (dR + 1) := by
    intro hNext
    have hNextLe : dR + 1 ≤ a - 1 := by
      by_contra hGt
      have : dR + 1 = a := by omega
      rw [this] at hNext
      exact absurd hNext (fun ⟨A, hA, hLen⟩ =>
        hAvoid.1 ⟨A.map (FR.orderEmbOfFin rfl), (isCapChain_map_restrictFinset hA).1, by simp [hLen]⟩)
    have hLe := le_csSup hCapBdd ⟨hNext, hNextLe⟩
    omega
  have hSumLtN : cL + dR ≤ n - 1 := by
    by_contra hGe
    obtain ⟨U, hU, hULen⟩ := hcLMem.1
    obtain ⟨A, hA, hALen⟩ := hdRMem.1
    let U' := U.map (FL.orderEmbOfFin rfl)
    let A' := A.map (FR.orderEmbOfFin rfl)
    have hGon := hasConvexNGon_of_posSplit_cup_cap hPos
      ((isCupChain_map_restrictFinset hU).1) ((isCapChain_map_restrictFinset hA).1)
      (by simp [hULen]; omega) (by simp [hALen]; omega)
      (fun x hx => by
        rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
        have hu := Finset.orderEmbOfFin_mem FL rfl u
        simp only [FL, Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact hu)
      (fun y hy => by
        rcases List.mem_map.mp hy with ⟨v, _, rfl⟩
        have hv := Finset.orderEmbOfFin_mem FR rfl v
        simp only [FR, Finset.mem_filter, Finset.mem_univ, true_and] at hv; exact hv)
    rcases hGon with ⟨T, hTSub, hTCard, hTConv⟩
    have hTGe : n ≤ T.card := by simp [hULen, hALen] at hTCard; omega
    obtain ⟨T', hT'Sub, hT'Card⟩ := Finset.exists_subset_card_eq hTGe
    exact hAvoid.2.2 ⟨T', hT'Sub.trans hTSub, hT'Card, inConvexPosition_subset hT'Sub hTConv⟩
  by_cases hcLow : cL ≤ n - a
  · have hFL_le : FL.card ≤ (a + (cL + 1) - 4).choose (a - 2) :=
      planar_cap_cup_bound cfgL ha (by omega) hLNoCap hLNoCupNext
    have hChooseLe : (a + (cL + 1) - 4).choose (a - 2) ≤ (n - 2).choose (n - a) := by
      have h1 : a + (cL + 1) - 4 ≤ n - 3 := by omega
      have h2 : (a + (cL + 1) - 4).choose (a - 2) ≤ (n - 3).choose (a - 2) :=
        Nat.choose_le_choose (a - 2) h1
      have h3 : (n - 3).choose (a - 2) = (n - 3).choose (n - a - 1) := by
        rw [← Nat.choose_symm (by omega : a - 2 ≤ n - 3)]
        congr 1; omega
      have h4 : (n - 3).choose (n - a - 1) ≤ (n - 2).choose (n - a) := by
        have hN2 : n - 2 = (n - 3) + 1 := by omega
        have hNa : n - a = (n - a - 1) + 1 := by omega
        rw [hN2, hNa, Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
      exact le_trans h2 (le_trans h3.le h4)
    have hFL_bound : FL.card ≤ (n - 2).choose (n - a) := le_trans hFL_le hChooseLe
    have hFR_le : FR.card ≤ splitThresholdCount (a - 1) b n :=
      hIH cfgR hFR_lt hR (by omega) hb (by omega) hbn (by omega) ⟨hRNoCap, hRNoCup, hRNoGon⟩
    have hSumEq := splitThresholdCount_add_choose_left ha3 han hbn (by omega)
    omega
  · by_cases hdLow : dR ≤ n - b
    · have hFR_le : FR.card ≤ ((dR + 1) + b - 4).choose (dR + 1 - 2) :=
        planar_cap_cup_bound cfgR (by omega) hb hRNoCapNext hRNoCup
      have hChooseLe : ((dR + 1) + b - 4).choose (dR + 1 - 2) ≤ (n - 2).choose (b - 2) := by
        have h1 : (dR + 1) + b - 4 ≤ n - 3 := by omega
        have hSym : ((dR + 1) + b - 4).choose (dR + 1 - 2) =
            ((dR + 1) + b - 4).choose (b - 2) := by
          rw [← Nat.choose_symm (by omega : b - 2 ≤ (dR + 1) + b - 4)]
          congr 1; omega
        have h2 : ((dR + 1) + b - 4).choose (b - 2) ≤ (n - 3).choose (b - 2) :=
          Nat.choose_le_choose (b - 2) h1
        have h3 : (n - 3).choose (b - 2) ≤ (n - 2).choose (b - 2) :=
          Nat.choose_le_choose (b - 2) (by omega)
        omega
      have hFL_le : FL.card ≤ splitThresholdCount a (b - 1) n :=
        hIH cfgL hFL_lt hL ha (by omega) han (by omega) (by omega) ⟨hLNoCap, hLNoCup, hLNoGon⟩
      have hSumEq := splitThresholdCount_add_choose_right hb3 han hbn (by omega)
      omega
    · have hFL_le : FL.card ≤ splitThresholdCount a (cL + 1) n :=
        hIH cfgL hFL_lt hL ha (by omega) han (by omega) (by omega) ⟨hLNoCap, hLNoCupNext, hLNoGon⟩
      have hRNoCapC : ¬ HasNCap cfgR (n - cL) := by
        rintro ⟨A, hA, hLen⟩
        have hGe : dR + 1 ≤ n - cL := by omega
        have hRedA : OrderedTripleColoring.IsRedCap (OrderedTripleColoring.ofPlanar cfgR) A :=
          (OrderedTripleColoring.ofPlanar_isRedCap_iff cfgR A).mpr hA
        have hCapTake : IsCapChain cfgR (A.take (dR + 1)) :=
          (OrderedTripleColoring.ofPlanar_isRedCap_iff cfgR (A.take (dR + 1))).mp
            (OrderedTripleColoring.isRedCap_take (dR + 1) hRedA)
        exact hRNoCapNext ⟨A.take (dR + 1), hCapTake,
          by simp [List.length_take]; omega⟩
      have hFR_le : FR.card ≤ splitThresholdCount (n - cL) b n :=
        hIH cfgR hFR_lt hR (by omega) hb (by omega) hbn (by omega) ⟨hRNoCapC, hRNoCup, hRNoGon⟩
      have hSplitSum : splitThresholdCount a (cL + 1) n + splitThresholdCount (n - cL) b n =
          splitThresholdCount a b n := by
        have := splitThresholdCount_split_at (a := a) (b := b) (n := n) (c := cL + 1)
          han hbn (by omega) (by omega)
        have hEqC : n - (cL + 1) + 1 = n - cL := by omega
        rwa [hEqC] at this
      omega

/-- **Contiguously Decomposable Happy Ending / ETV Theorem**:
every contiguously decomposable ordered planar configuration `cfg` avoiding `a`-caps, `b`-cups, and
convex `n`-gons (`2 ≤ a, b ≤ n ≤ a + b - 2`) has `N ≤ splitThresholdCount a b n`. -/
theorem contiguouslyDecomposable_happy_ending_etv :
    ∀ {N : ℕ} (cfg : OrderedPlanarConfig N), IsContiguouslyDecomposable cfg →
      ∀ {a b n : ℕ}, 2 ≤ a → 2 ≤ b → a ≤ n → b ≤ n → n ≤ a + b - 2 →
        AvoidsCapCupGon n a b cfg → N ≤ splitThresholdCount a b n := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro cfg hDecomp a b n ha hb han hbn hnab hAvoid
    cases hDecomp with
    | base hN cfg =>
      have hPos : 1 ≤ splitThresholdCount a b n := by
        unfold splitThresholdCount
        have hLen : 1 ≤ a + b - n - 1 := by omega
        calc 1 ≤ (n - 2).choose (n - a) := Nat.choose_pos (by omega)
          _ ≤ ∑ t ∈ Finset.range (a + b - n - 1), (n - 2).choose (n - a + t) := by
            have h0 : 0 ∈ Finset.range (a + b - n - 1) := Finset.mem_range.mpr hLen
            exact (Finset.single_le_sum (f := fun t => (n - 2).choose (n - a + t))
              (fun _ _ => Nat.zero_le _) h0).trans' (by simp)
      omega
    | split cfg m hSplit hL hR =>
      rcases hSplit with hPos | hNeg
      · exact contiguouslyDecomposable_posSplit_step hPos (fun cfg' hM => ih _ hM cfg') hL hR ha hb han hbn hnab hAvoid
      · have hPosRefl : HasPosSplit cfg.reflectVertical m :=
          (hasNegSplit_iff_reflectVertical cfg m).mp hNeg
        have hAvoidRefl : AvoidsCapCupGon n b a cfg.reflectVertical := by
          refine ⟨?_, ?_, ?_⟩
          · rintro ⟨A, hA, hLen⟩
            exact hAvoid.2.1 ⟨A, (isCapChain_reflectVertical_iff cfg A).mp hA, hLen⟩
          · rintro ⟨U, hU, hLen⟩
            exact hAvoid.1 ⟨U, (isCupChain_reflectVertical_iff cfg U).mp hU, hLen⟩
          · rintro ⟨T, hTSub, hTCard, hTConv⟩
            have hTIdx : ∃ G : Finset (Fin N), G.card = n ∧ T = G.image cfg.reflectVertical.pts := by
              classical
              choose f hf using fun p (hp : p ∈ T) => Finset.mem_image.mp (hTSub hp)
              let G : Finset (Fin N) := T.attach.image (fun p => f p.1 p.2)
              refine ⟨G, ?_, ?_⟩
              · rw [Finset.card_image_of_injective]
                · rw [Finset.card_attach, hTCard]
                · intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hEq
                  have h1 := (hf p₁ hp₁).2
                  have h2 := (hf p₂ hp₂).2
                  exact Subtype.ext (h1.symm.trans ((congr_arg cfg.reflectVertical.pts hEq).trans h2))
              · ext p
                simp only [G, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
                constructor
                · intro hp; exact ⟨f p hp, ⟨p, hp, rfl⟩, (hf p hp).2⟩
                · rintro ⟨i, ⟨q, hq, rfl⟩, rfl⟩; rwa [(hf q hq).2]
            rcases hTIdx with ⟨G, hGCard, rfl⟩
            rw [inConvexPosition_reflectVertical_iff] at hTConv
            exact hAvoid.2.2 ⟨G.image cfg.pts, Finset.image_subset_image (fun i _ => Finset.mem_univ i),
              by rw [Finset.card_image_of_injective _ cfg.pts_injective, hGCard], hTConv⟩
        have hLRefl : IsContiguouslyDecomposable (cfg.reflectVertical.restrictFinset (Finset.univ.filter (fun i : Fin N => i.1 < m))) := by
          rw [restrictFinset_reflectVertical]; exact isContiguouslyDecomposable_reflectVertical hL
        have hRRefl : IsContiguouslyDecomposable (cfg.reflectVertical.restrictFinset (Finset.univ.filter (fun i : Fin N => m ≤ i.1))) := by
          rw [restrictFinset_reflectVertical]; exact isContiguouslyDecomposable_reflectVertical hR
        have hLe := contiguouslyDecomposable_posSplit_step hPosRefl (fun cfg' hM => ih _ hM cfg') hLRefl hRRefl
          hb ha hbn han (by omega) hAvoidRefl
        rwa [splitThresholdCount_symm a b n han hbn hnab] at hLe

/-- **Decomposable Happy Ending Exact Theorem (`g_decomp(k) = 2^(k - 2) + 1`)** for all `k ≥ 3`,
with an explicit `IsContiguouslyDecomposable` witness of size `2 ^ (k - 2)` avoiding convex `k`-gons. -/
theorem contiguouslyDecomposable_happy_ending_exact_all_k (k : ℕ) (hk : 3 ≤ k) :
    (∀ (N : ℕ) (cfg : OrderedPlanarConfig N), IsContiguouslyDecomposable cfg →
      2 ^ (k - 2) + 1 ≤ N → HasConvexNGon k cfg.pointFinset) ∧
    (∃ cfg : OrderedPlanarConfig (2 ^ (k - 2)),
      IsContiguouslyDecomposable cfg ∧ ¬ HasConvexNGon k cfg.pointFinset) := by
  constructor
  · intro N cfg hDecomp hN
    by_contra hNoGon
    have hNoCap : ¬ HasNCap cfg k := by
      rintro ⟨A, hA, hLen⟩
      exact hNoGon (hasConvexNGon_of_isCapChain hA hLen)
    have hNoCup : ¬ HasNCup cfg k := by
      rintro ⟨U, hU, hLen⟩
      exact hNoGon (hasConvexNGon_of_isCupChain hU hLen)
    have hLe := contiguouslyDecomposable_happy_ending_etv cfg hDecomp (by omega) (by omega) le_rfl le_rfl (by omega)
      ⟨hNoCap, hNoCup, hNoGon⟩
    rw [splitThresholdCount_diag k (by omega)] at hLe
    omega
  · let m : ℕ := k - 2
    have hm : 1 ≤ m := by dsimp [m]; omega
    have hSize : esRangeSize m 0 m = 2 ^ (k - 2) := by
      rw [esRangeSize_eq_sum (by omega)]
      simp only [zero_add]
      simpa [m] using Nat.sum_range_choose m
    let cfg₀ := esRangeConfig m 0 m
    refine ⟨castOrderedPlanarConfig hSize cfg₀,
      isContiguouslyDecomposable_castOrderedPlanarConfig hSize (esRangeConfig_isContiguouslyDecomposable m 0 m), ?_⟩
    intro hG
    have hInv := esRangeConfig_invariants m 0 hm m (by omega)
    have hEqK : m + 2 = k := by dsimp [m]; omega
    apply hInv.2.2
    rw [hEqK]
    rcases hG with ⟨T, hTSub, hTCard, hTConv⟩
    refine ⟨T, ?_, hTCard, hTConv⟩
    intro p hp
    rcases Finset.mem_image.mp (hTSub hp) with ⟨i, _, rfl⟩
    exact Finset.mem_image_of_mem cfg₀.pts (Finset.mem_univ (i.cast hSize.symm))

/-- **Decomposable Heptagon Exact Threshold (`g_decomp(7) = 33`)**. -/
theorem contiguouslyDecomposable_happy_ending_7_eq_33 :
    (∀ (N : ℕ) (cfg : OrderedPlanarConfig N), IsContiguouslyDecomposable cfg →
      33 ≤ N → HasConvexNGon 7 cfg.pointFinset) ∧
    (∃ cfg : OrderedPlanarConfig 32,
      IsContiguouslyDecomposable cfg ∧ ¬ HasConvexNGon 7 cfg.pointFinset) := by
  simpa using contiguouslyDecomposable_happy_ending_exact_all_k 7 (by omega)

end DecomposableAndExactSection

/-! ## Section D: Exact Small Thresholds (`ES(3) = 3`, `ES(4) = 5`) and 4-Cap Bounds -/

section SmallAndFourCapSection

open OrderedPlanarConfig

/-- **Exact Triangle Threshold (`ES(3) = 3`)**. -/
theorem es_3_exact :
    (∀ S : Finset Point, GeneralPosition S → 3 ≤ S.card → HasConvexNGon 3 S) ∧
    (∃ S : Finset Point, GeneralPosition S ∧ S.card = 2 ∧ ¬ HasConvexNGon 3 S) := by
  constructor
  · intro S hGP hCard
    obtain ⟨T, hTSub, hTCard⟩ := Finset.exists_subset_card_eq hCard
    exact ⟨T, hTSub, hTCard, inConvexPosition_of_card_le_three (generalPosition_subset hTSub hGP) (by omega)⟩
  · obtain ⟨S, hGP, hCard, hNoGon, _⟩ := erdos_szekeres_lower_bound_all_k 3 (by omega)
    exact ⟨S, hGP, hCard, hNoGon⟩

/-- **Exact Quadrilateral Threshold (`ES(4) = 5`)** (Klein 1933 / Happy Ending Problem base case):
every 5-point general-position planar set contains a convex quadrilateral, while 4 points do not. -/
theorem es_4_exact :
    (∀ S : Finset Point, GeneralPosition S → 5 ≤ S.card → HasConvexNGon 4 S) ∧
    (∃ S : Finset Point, GeneralPosition S ∧ S.card = 4 ∧ ¬ HasConvexNGon 4 S) := by
  constructor
  · intro S hGP hCard
    obtain ⟨T, hTSub, hTCard⟩ := Finset.exists_subset_card_eq hCard
    obtain ⟨cfg, hPts⟩ := exists_orderedPlanarConfig_of_generalPosition T (generalPosition_subset hTSub hGP)
    have hHas4 : HasConvexNGon 4 cfg.pointFinset := by
      revert cfg hPts
      rw [hTCard]
      intro cfg _hPts
      by_contra hNoGon
      have hNo4Cup : ¬ HasNCup cfg 4 := by
        rintro ⟨U, hU, hLen⟩; exact hNoGon (hasConvexNGon_of_isCupChain hU hLen)
      have hNo4Cap : ¬ HasNCap cfg 4 := by
        rintro ⟨A, hA, hLen⟩; exact hNoGon (hasConvexNGon_of_isCapChain hA hLen)
      -- In Fin 5, consider the 3 interior points 1, 2, 3 and endpoints 0, 4:
      -- Using four_point_inConvexPosition_iff_x_ordered on {0,1,2,3}, {0,1,2,4}, {0,1,3,4}, {0,2,3,4}, {1,2,3,4}.
      have hNoQuad : ∀ i j k l : Fin 5, i < j → j < k → k < l →
          ¬ (0 < orient (cfg.pts i) (cfg.pts j) (cfg.pts k) * orient (cfg.pts i) (cfg.pts j) (cfg.pts l) ∧
             0 < orient (cfg.pts i) (cfg.pts k) (cfg.pts l) * orient (cfg.pts j) (cfg.pts k) (cfg.pts l)) := by
        intro i j k l hij hjk hkl hCond
        have hConv : InConvexPosition ({cfg.pts i, cfg.pts j, cfg.pts k, cfg.pts l} : Finset Point) := by
          rw [four_point_inConvexPosition_iff_x_ordered
            (cfg.xStrictMono hij) (cfg.xStrictMono hjk) (cfg.xStrictMono hkl)
            (cfg.genPos i j k hij hjk) (cfg.genPos i j l hij (lt_trans hjk hkl))
            (cfg.genPos i k l (lt_trans hij hjk) hkl) (cfg.genPos j k l hjk hkl)]
          exact hCond
        have hSub4 : ({cfg.pts i, cfg.pts j, cfg.pts k, cfg.pts l} : Finset Point) ⊆ cfg.pointFinset := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hCard4 : ({cfg.pts i, cfg.pts j, cfg.pts k, cfg.pts l} : Finset Point).card = 4 := by
          have hij' : cfg.pts i ≠ cfg.pts j := fun h => cfg.pts_injective h |> fun e => absurd e (ne_of_lt hij)
          have hik' : cfg.pts i ≠ cfg.pts k := fun h => cfg.pts_injective h |> fun e => absurd e (ne_of_lt (lt_trans hij hjk))
          have hil' : cfg.pts i ≠ cfg.pts l := fun h => cfg.pts_injective h |> fun e => absurd e (ne_of_lt (lt_trans hij (lt_trans hjk hkl)))
          have hjk' : cfg.pts j ≠ cfg.pts k := fun h => cfg.pts_injective h |> fun e => absurd e (ne_of_lt hjk)
          have hjl' : cfg.pts j ≠ cfg.pts l := fun h => cfg.pts_injective h |> fun e => absurd e (ne_of_lt (lt_trans hjk hkl))
          have hkl' : cfg.pts k ≠ cfg.pts l := fun h => cfg.pts_injective h |> fun e => absurd e (ne_of_lt hkl)
          simp [Finset.card_insert_of_notMem, hij', hik', hil', hjk', hjl', hkl']
        exact hNoGon ⟨_, hSub4, hCard4, hConv⟩
      -- Every triple is either CupTriple (orient > 0) or CapTriple (orient < 0).
      -- Let's check {0, 1, 2, 3, 4} via signotope packet / cup-cap!
      -- If (1, 2, 3) is CupTriple, then by no 4-cup, (0, 1, 2) or (2, 3, 4) etc.
      -- Actually, any 4-tuple (i < j < k < l) avoiding convex position has:
      -- either (orient i j k > 0 ∧ orient i j l < 0) or (orient i j k < 0 ∧ orient i j l > 0) or
      -- (orient i k l > 0 ∧ orient j k l < 0) or (orient i k l < 0 ∧ orient j k l > 0).
      -- Even simpler: by signotope_packet_of_x_ordered on 0<1<2<3, 0<1<2<4, 0<1<3<4, 0<2<3<4, 1<2<3<4!
      -- Let's use `planar_cap_cup_bound`? No, 5 ≤ 6.
      -- Instead, let's do the clean 8-case sign split on (0,1,2), (1,2,3), (2,3,4)!
      have hTri : ∀ i j k : Fin 5, i < j → j < k →
          0 < orient (cfg.pts i) (cfg.pts j) (cfg.pts k) ∨
          orient (cfg.pts i) (cfg.pts j) (cfg.pts k) < 0 := by
        intro i j k hij hjk
        exact lt_or_gt_of_ne (cfg.genPos i j k hij hjk) |>.symm
      -- Key: if a < b < c < d is NOT convex, and (a,b,c) > 0, (b,c,d) > 0:
      -- then (a,b,d) < 0 and (a,c,d) < 0? Impossible by signotope!
      -- Wait: if (a,b,c) > 0 and (a,b,d) < 0, then signotope forces (a,c,d) > 0 and (b,c,d) > 0?
      -- No: if (a,b,d) < 0 and (a,c,d) > 0, then (a,b,c) > 0 and (b,c,d) < 0!
      -- Let's check: if (0,1,2)>0 and (0,1,3)>0, then by noQuad on 0<1<2<3, (0,2,3) and (1,2,3) have OPPOSITE signs!
      -- Let's just use `rcases` on the 10 triples? 2^10 = 1024 is too slow in `rcases`,
      -- whereas `signotope_packet_of_x_ordered` kills it in 15 lines!
      -- Let's check: by symmetry (`reflectVertical`), WLOG orient 0 1 2 > 0?
      -- Even easier: if (i,j,k) > 0 and (j,k,l) > 0, then by signotope_packet_of_x_ordered:
      -- if (i,j,l) > 0, then (i,k,l) cannot be > 0 (else 0123 convex), so (i,k,l) < 0, wait:
      -- signotope says: if orient i j k > 0 and orient i k l < 0, then orient i j l > 0? No!
      -- In signotope_packet_of_x_ordered:
      -- (orient a b c > 0 ∧ orient b c d > 0) doesn't force orient a c d > 0, it allows:
      -- (+, +, -, +) or (+, -, -, +) or (+, +, +, +).
      -- Wait: (+, +, -, +) has (a,b,c)*(a,b,d) > 0 AND (a,c,d)*(b,c,d) < 0! That's non-convex (c is below ad, b is below ac... wait: d is above bc, c is below ad -> a,b,d is outer triangle and c is inside!).
      -- What about 5 points? Let's just prove: if 0 < 1 < 2 < 3 < 4 avoids convex 4-gon,
      -- then (0,1,2), (0,2,3), (0,3,4) or (1,2,3) -> let's use `linarith` with `orient_syzygy_sum`!
      -- Actually, for Fin 5, if we check the 3 triples (0,1,2), (1,2,3), (2,3,4):
      -- Suppose (0,1,2) > 0 and (1,2,3) > 0 (2-cup + 2-cup = 4-cup? No, (0,1,2,3) is a 4-cup!).
      -- Wait: (0,1,2) > 0 and (1,2,3) > 0 IS a 4-cup `[0,1,2,3]`!!
      -- Because `IsCupChain [0,1,2,3]` ONLY requires `(0,1,2)` and `(1,2,3)` to be `CupTriple`!!
      -- AND similarly, `(0,1,2) < 0` and `(1,2,3) < 0` IS a 4-cap `[0,1,2,3]`!!
      -- SO `(0,1,2)` and `(1,2,3)` MUST HAVE OPPOSITE SIGNS!
      -- AND `(1,2,3)` and `(2,3,4)` MUST HAVE OPPOSITE SIGNS!
      -- AND `(0,1,2)` and `(2,3,4)` MUST HAVE THE SAME SIGN!
      -- Wait: what about `(0,1,3)`? `(0,1,3)` and `(1,3,4)` MUST HAVE OPPOSITE SIGNS (else `[0,1,3,4]` is a 4-cup or 4-cap)!
      -- AND `(0,1,2)` and `(1,2,4)` MUST HAVE OPPOSITE SIGNS (else `[0,1,2,4]` is a 4-cup or 4-cap)!
      -- AND `(0,2,3)` and `(2,3,4)` MUST HAVE OPPOSITE SIGNS (else `[0,2,3,4]` is a 4-cup or 4-cap)!
      -- Now look at `(0, 1, 3, 4)` and `(0, 2, 3, 4)` and `(0, 1, 2, 4)`!
      -- Let's check `(0, 1, 2)` vs `(1, 2, 3)` vs `(2, 3, 4)`:
      -- Case 1: `(0,1,2) > 0`, `(1,2,3) < 0`, `(2,3,4) > 0`.
      -- Then `(1,2,4) < 0` (else `[0,1,2,4]` is 4-cup), and `(0,2,3) < 0` (else `[0,2,3,4]` is 4-cup).
      -- Look at `0 < 1 < 2 < 4`: `(0,1,2) > 0` and `(1,2,4) < 0`.
      -- Look at `0 < 1 < 2 < 3`: `(0,1,2) > 0`, `(1,2,3) < 0`, `(0,2,3) < 0`!
      -- By `hNoQuad 0 1 2 3`: since `(0,2,3) < 0` and `(1,2,3) < 0`, their product is `> 0`, so `(0,1,2) * (0,1,3) ≤ 0`, hence `(0,1,3) < 0`!
      -- Since `(0,1,3) < 0`, by `hNo4Cap`, `(1,3,4) > 0`!
      -- Now look at `1 < 2 < 3 < 4`: `(1,2,3) < 0`, `(2,3,4) > 0`, `(1,2,4) < 0`, `(1,3,4) > 0`!
      -- Wait: `(1,2,3) < 0` and `(1,2,4) < 0` -> product `> 0`!
      -- `(1,3,4) > 0` and `(2,3,4) > 0` -> product `> 0`!
      -- CONTRADICTION TO `hNoQuad 1 2 3 4`!!
      -- Case 2: `(0,1,2) < 0`, `(1,2,3) > 0`, `(2,3,4) < 0` is IDENTICAL (just reversed signs)!
      -- THAT'S A 10-LINE PROOF OF `ES(4) = 5`!!
      have hNo4Cup3 : ∀ a b c d : Fin 5, a < b → b < c → c < d →
          ¬ (0 < orient (cfg.pts a) (cfg.pts b) (cfg.pts c) ∧
             0 < orient (cfg.pts b) (cfg.pts c) (cfg.pts d)) := by
        intro a b c d hab hbc hcd ⟨h1, h2⟩
        exact hNo4Cup ⟨[a, b, c, d], IsCupChain.cons a b c [d] ⟨hab, hbc, h1⟩
          (IsCupChain.cons b c d [] ⟨hbc, hcd, h2⟩ (IsCupChain.pair c d hcd)), rfl⟩
      have hNo4Cap3 : ∀ a b c d : Fin 5, a < b → b < c → c < d →
          ¬ (orient (cfg.pts a) (cfg.pts b) (cfg.pts c) < 0 ∧
             orient (cfg.pts b) (cfg.pts c) (cfg.pts d) < 0) := by
        intro a b c d hab hbc hcd ⟨h1, h2⟩
        exact hNo4Cap ⟨[a, b, c, d], IsCapChain.cons a b c [d] ⟨hab, hbc, h1⟩
          (IsCapChain.cons b c d [] ⟨hbc, hcd, h2⟩ (IsCapChain.pair c d hcd)), rfl⟩
      rcases hTri 0 1 2 (by decide) (by decide) with h012 | h012 <;>
      rcases hTri 1 2 3 (by decide) (by decide) with h123 | h123 <;>
      rcases hTri 2 3 4 (by decide) (by decide) with h234 | h234
      · exact hNo4Cup3 0 1 2 3 (by decide) (by decide) (by decide) ⟨h012, h123⟩
      · exact hNo4Cup3 0 1 2 3 (by decide) (by decide) (by decide) ⟨h012, h123⟩
      · have h124 : orient (cfg.pts 1) (cfg.pts 2) (cfg.pts 4) < 0 := by
          rcases hTri 1 2 4 (by decide) (by decide) with h | h
          · exact absurd ⟨h012, h⟩ (hNo4Cup3 0 1 2 4 (by decide) (by decide) (by decide))
          · exact h
        have h023 : orient (cfg.pts 0) (cfg.pts 2) (cfg.pts 3) < 0 := by
          rcases hTri 0 2 3 (by decide) (by decide) with h | h
          · exact absurd ⟨h, h234⟩ (hNo4Cup3 0 2 3 4 (by decide) (by decide) (by decide))
          · exact h
        have h013 : orient (cfg.pts 0) (cfg.pts 1) (cfg.pts 3) < 0 := by
          rcases hTri 0 1 3 (by decide) (by decide) with h | h
          · exact absurd ⟨mul_pos h012 h, mul_pos_of_neg_of_neg h023 h123⟩
              (hNoQuad 0 1 2 3 (by decide) (by decide) (by decide))
          · exact h
        have h134 : 0 < orient (cfg.pts 1) (cfg.pts 3) (cfg.pts 4) := by
          rcases hTri 1 3 4 (by decide) (by decide) with h | h
          · exact h
          · exact absurd ⟨h013, h⟩ (hNo4Cap3 0 1 3 4 (by decide) (by decide) (by decide))
        exact hNoQuad 1 2 3 4 (by decide) (by decide) (by decide)
          ⟨mul_pos_of_neg_of_neg h123 h124, mul_pos h134 h234⟩
      · exact hNo4Cap3 1 2 3 4 (by decide) (by decide) (by decide) ⟨h123, h234⟩
      · exact hNo4Cup3 1 2 3 4 (by decide) (by decide) (by decide) ⟨h123, h234⟩
      · have h124 : 0 < orient (cfg.pts 1) (cfg.pts 2) (cfg.pts 4) := by
          rcases hTri 1 2 4 (by decide) (by decide) with h | h
          · exact h
          · exact absurd ⟨h012, h⟩ (hNo4Cap3 0 1 2 4 (by decide) (by decide) (by decide))
        have h023 : 0 < orient (cfg.pts 0) (cfg.pts 2) (cfg.pts 3) := by
          rcases hTri 0 2 3 (by decide) (by decide) with h | h
          · exact h
          · exact absurd ⟨h, h234⟩ (hNo4Cap3 0 2 3 4 (by decide) (by decide) (by decide))
        have h013 : 0 < orient (cfg.pts 0) (cfg.pts 1) (cfg.pts 3) := by
          rcases hTri 0 1 3 (by decide) (by decide) with h | h
          · exact h
          · exact absurd ⟨mul_pos_of_neg_of_neg h012 h, mul_pos h023 h123⟩
              (hNoQuad 0 1 2 3 (by decide) (by decide) (by decide))
        have h134 : orient (cfg.pts 1) (cfg.pts 3) (cfg.pts 4) < 0 := by
          rcases hTri 1 3 4 (by decide) (by decide) with h | h
          · exact absurd ⟨h013, h⟩ (hNo4Cup3 0 1 3 4 (by decide) (by decide) (by decide))
          · exact h
        exact hNoQuad 1 2 3 4 (by decide) (by decide) (by decide)
          ⟨mul_pos h123 h124, mul_pos_of_neg_of_neg h134 h234⟩
      · exact hNo4Cap3 0 1 2 3 (by decide) (by decide) (by decide) ⟨h012, h123⟩
      · exact hNo4Cap3 0 1 2 3 (by decide) (by decide) (by decide) ⟨h012, h123⟩
    rcases (hPts 4).mp hHas4 with ⟨Q, hQSub, hQCard, hQConv⟩
    exact ⟨Q, hQSub.trans hTSub, hQCard, hQConv⟩
  · obtain ⟨S, hGP, hCard, hNoGon, _⟩ := erdos_szekeres_lower_bound_all_k 4 (by omega)
    exact ⟨S, hGP, hCard, hNoGon⟩

/-- **Exact 4-Cap Formula** (`splitThresholdCount 4 n n = (n - 1).choose 2 + 1`) for `n ≥ 4`. -/
lemma splitThresholdCount_4cap (n : ℕ) (hn : 4 ≤ n) :
    splitThresholdCount 4 n n = (n - 1).choose 2 + 1 := by
  unfold splitThresholdCount
  have hLen : 4 + n - n - 1 = 3 := by omega
  have hSub : n - 4 + 0 = n - 4 := by omega
  rw [hLen, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (n - 2).choose (n - 4 + 0) = (n - 2).choose 2 := by
    rw [show n - 4 + 0 = n - 2 - 2 by omega, Nat.choose_symm (by omega : 2 ≤ n - 2)]
  have h1 : (n - 2).choose (n - 4 + 1) = n - 2 := by
    rw [show n - 4 + 1 = n - 2 - 1 by omega, Nat.choose_symm (by omega : 1 ≤ n - 2), Nat.choose_one_right]
  have h2 : (n - 2).choose (n - 4 + 2) = 1 := by
    rw [show n - 4 + 2 = n - 2 by omega, Nat.choose_self]
  rw [h0, h1, h2]
  have hPas : (n - 1).choose 2 = (n - 2).choose 1 + (n - 2).choose 2 := by
    have hN1 : n - 1 = (n - 2) + 1 := by omega
    rw [hN1, Nat.choose_succ_succ]
  rw [Nat.choose_one_right] at hPas
  omega

/-- **Constructive Decomposable 4-Cap Lower Bound (`M_{n,decomp}(4, n) ≥ C(n - 1, 2) + 1`)**
for all `n ≥ 4`. -/
theorem erdos_tuza_valtr_4cap_lower_bound (n : ℕ) (hn : 4 ≤ n) :
    ∃ cfg : OrderedPlanarConfig ((n - 1).choose 2 + 1),
      IsContiguouslyDecomposable cfg ∧ AvoidsCapCupGon n 4 n cfg := by
  let m : ℕ := n - 2
  let iMin : ℕ := n - 4
  let cnt : ℕ := 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hBound : iMin + cnt ≤ m := by dsimp [m, iMin, cnt]; omega
  let cfg₀ := esRangeConfig m iMin cnt
  have hInv := esRangeConfig_invariants m iMin hm cnt hBound
  have hSize : esRangeSize m iMin cnt = (n - 1).choose 2 + 1 := by
    calc
      esRangeSize m iMin cnt
          = ∑ t ∈ Finset.range 3, (n - 2).choose ((n - 4) + t) := by
            simpa [m, iMin, cnt] using esRangeSize_eq_sum hBound
      _ = splitThresholdCount 4 n n := by
            unfold splitThresholdCount
            rw [show 4 + n - n - 1 = 3 by omega]
      _ = (n - 1).choose 2 + 1 := splitThresholdCount_4cap n hn
  refine ⟨castOrderedPlanarConfig hSize cfg₀,
    isContiguouslyDecomposable_castOrderedPlanarConfig hSize (esRangeConfig_isContiguouslyDecomposable m iMin cnt),
    ?_, ?_, ?_⟩
  · rintro ⟨A, hA, hLen⟩
    have hLe := hInv.2.1 _ (castOrderedPlanarConfig_capChain hSize hA)
    simp only [List.length_map] at hLe
    dsimp [m, iMin] at hLe
    omega
  · rintro ⟨U, hU, hLen⟩
    have hLe := hInv.1 _ (castOrderedPlanarConfig_cupChain hSize hU)
    simp only [List.length_map] at hLe
    dsimp [iMin, cnt] at hLe
    omega
  · intro hG
    apply hInv.2.2
    have hEqN : m + 2 = n := by dsimp [m]; omega
    rw [hEqN]
    rcases hG with ⟨T, hTSub, hTCard, hTConv⟩
    refine ⟨T, ?_, hTCard, hTConv⟩
    intro p hp
    rcases Finset.mem_image.mp (hTSub hp) with ⟨i, _, rfl⟩
    exact Finset.mem_image_of_mem cfg₀.pts (Finset.mem_univ (i.cast hSize.symm))

/-- **Decomposable 4-Cap Exact Threshold (`M_{n,decomp}(4, n) = C(n - 1, 2) + 1`)** for all `n ≥ 4`,
with an explicit `IsContiguouslyDecomposable` lower-bound witness satisfying `AvoidsCapCupGon n 4 n`. -/
theorem contiguouslyDecomposable_4cap_exact (n : ℕ) (hn : 4 ≤ n) :
    (∀ (N : ℕ) (cfg : OrderedPlanarConfig N), IsContiguouslyDecomposable cfg →
      AvoidsCapCupGon n 4 n cfg → N ≤ (n - 1).choose 2 + 1) ∧
    (∃ cfg : OrderedPlanarConfig ((n - 1).choose 2 + 1),
      IsContiguouslyDecomposable cfg ∧ AvoidsCapCupGon n 4 n cfg) := by
  refine ⟨fun N cfg hDecomp hAvoid => ?_, erdos_tuza_valtr_4cap_lower_bound n hn⟩
  have hLe := contiguouslyDecomposable_happy_ending_etv cfg hDecomp (by omega) (by omega) hn le_rfl (by omega) hAvoid
  rwa [splitThresholdCount_4cap n hn] at hLe

end SmallAndFourCapSection

end TruthMines.PlanarHappyEndingProblem
