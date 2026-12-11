import TruthMines.HadwigerCoveringFourDim.SymmetricQuarterBoxCover
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Sharp 88-Box Area Lower Bound for 2-Skeleton Axis-Box Covers of `[0, 1]^4`

Any finite family of `N` axis-parallel closed boxes `B_m ⊆ [0, 1]^4` with side-sums
`∑_{k=0}^3 (r_{m,k} - l_{m,k}) ≤ 1` covering the 2-skeleton (all 24 closed unit squares) of
`[0, 1]^4` in which each cube vertex belongs to at most one box of positive 2-skeleton area
(`hvert`) satisfies `88 ≤ N` (`eighty_eight_boxes_area_lower_bound`). Together with
`symmetricQuarterBox_covers_unitTwoSkeleton` and `symmetricQuarterBox_unique_vertex_cover`, this
proves that `88` is the exact minimum number of side-sum-`≤ 1` axis-parallel boxes with distinct
positive-area vertex owners needed to cover the 2-skeleton of the 4-cube.
-/

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open scoped BigOperators
open Set MeasureTheory

/-- Real axis-parallel closed box in `ℝ^4`, represented by `(lo, hi)` per coordinate. -/
abbrev RBox := Fin 4 → ℝ × ℝ

namespace RBox

def Valid (B : RBox) : Prop :=
  ∀ k : Fin 4, 0 ≤ (B k).1 ∧ (B k).1 ≤ (B k).2 ∧ (B k).2 ≤ 1

def width (B : RBox) (k : Fin 4) : ℝ := (B k).2 - (B k).1

def sideSum (B : RBox) : ℝ := ∑ k : Fin 4, B.width k

def Contains (B : RBox) (x : Fin 4 → ℝ) : Prop :=
  ∀ k : Fin 4, (B k).1 ≤ x k ∧ x k ≤ (B k).2

def TouchesEndpoint (B : RBox) (k : Fin 4) (b : Bool) : Prop :=
  let v : ℝ := if b then 1 else 0
  (B k).1 ≤ v ∧ v ≤ (B k).2

noncomputable instance decidableTouchesEndpoint (B : RBox) (k : Fin 4) (b : Bool) :
    Decidable (B.TouchesEndpoint k b) := Classical.propDecidable _

end RBox

/-- Specification of one of the 24 unit-square 2-faces of `[0, 1]^4`: two fixed axes `i < j`
pinned to `{0, 1}` via `(bi, bj)`, and the two complementary free axes `p < q`. -/
structure TwoFaceSpec where
  i : Fin 4
  j : Fin 4
  bi : Bool
  bj : Bool
  p : Fin 4
  q : Fin 4
  deriving DecidableEq, Repr

/-- The 6 ordered pairs `(i < j, p < q)` partitioning `Fin 4`. -/
def sixAxisSplits : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2),
   (1, 2, 0, 3), (1, 3, 0, 2), (2, 3, 0, 1)]

/-- The explicit list of all 24 unit-square 2-faces of `[0, 1]^4`. -/
def allTwoFaces : List TwoFaceSpec :=
  sixAxisSplits.flatMap fun (i, j, p, q) =>
    [⟨i, j, false, false, p, q⟩, ⟨i, j, false, true, p, q⟩,
     ⟨i, j, true, false, p, q⟩,  ⟨i, j, true, true, p, q⟩]

theorem allTwoFaces_length : allTwoFaces.length = 24 := by decide +kernel

theorem allTwoFaces_nodup : allTwoFaces.Nodup := by decide +kernel

/-- Embedding `[0, 1] × [0, 1] → InUnitTwoSkeleton` onto face `F`. -/
def embedTwoFace (F : TwoFaceSpec) (uv : ℝ × ℝ) : Fin 4 → ℝ :=
  fun k =>
    if k = F.i then (if F.bi then 1 else 0)
    else if k = F.j then (if F.bj then 1 else 0)
    else if k = F.p then uv.1
    else uv.2

private lemma twoFace_axes_distinct :
    ∀ F ∈ allTwoFaces,
      F.i ≠ F.j ∧ F.i ≠ F.p ∧ F.i ≠ F.q ∧ F.j ≠ F.p ∧ F.j ≠ F.q ∧ F.p ≠ F.q ∧
        ∀ k : Fin 4, k = F.i ∨ k = F.j ∨ k = F.p ∨ k = F.q := by
  decide +kernel

theorem embedTwoFace_inUnitTwoSkeleton {F : TwoFaceSpec} (hF : F ∈ allTwoFaces)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    InUnitTwoSkeleton (embedTwoFace F (u, v)) := by
  obtain ⟨hij, hip, hiq, hjp, hjq, hpq, hcov⟩ := twoFace_axes_distinct F hF
  refine ⟨fun k => ?_, F.i, F.j, hij, ?_, ?_⟩
  · rcases hcov k with rfl | rfl | rfl | rfl
    · simp only [embedTwoFace, ↓reduceIte]; cases F.bi <;> norm_num
    · simp only [embedTwoFace, hij.symm, ↓reduceIte]; cases F.bj <;> norm_num
    · simp only [embedTwoFace, hip.symm, hjp.symm, ↓reduceIte]; exact ⟨hu0, hu1⟩
    · simp only [embedTwoFace, hiq.symm, hjq.symm, hpq.symm, ↓reduceIte]; exact ⟨hv0, hv1⟩
  · simp only [embedTwoFace, ↓reduceIte]; cases F.bi <;> simp
  · simp only [embedTwoFace, hij.symm, ↓reduceIte]; cases F.bj <;> simp

/-- 2D area contributed by box `B` on 2-face `F`. -/
noncomputable def faceArea (B : RBox) (F : TwoFaceSpec) : ℝ :=
  by
    classical
    exact if B.TouchesEndpoint F.i F.bi ∧ B.TouchesEndpoint F.j F.bj
      then B.width F.p * B.width F.q else 0

/-- Total 2D area covered by box `B` across all 24 unit squares of `[0, 1]^4`. -/
noncomputable def totalTwoSkeletonArea (B : RBox) : ℝ :=
  (allTwoFaces.map (faceArea B)).sum

private lemma faceArea_nonneg {B : RBox} (hB : B.Valid) (F : TwoFaceSpec) :
    0 ≤ faceArea B F := by
  classical
  unfold faceArea
  split_ifs with h
  · exact mul_nonneg (sub_nonneg.mpr (hB F.p).2.1) (sub_nonneg.mpr (hB F.q).2.1)
  · exact le_rfl

/-- Lebesgue area lower bound on a single unit-square 2-face `F`: if `B_0, ..., B_{N-1}` cover
`InUnitTwoSkeleton`, then `1 ≤ ∑ m, faceArea (B m) F`. -/
theorem one_le_sum_faceArea_of_cover {N : ℕ} {B : Fin N → RBox}
    (hvalid : ∀ m, (B m).Valid)
    (hcov : ∀ x, InUnitTwoSkeleton x → ∃ m : Fin N, (B m).Contains x)
    {F : TwoFaceSpec} (hF : F ∈ allTwoFaces) :
    (1 : ℝ) ≤ ∑ m : Fin N, faceArea (B m) F := by
  classical
  obtain ⟨hij, hip, hiq, hjp, hjq, hpq, _⟩ := twoFace_axes_distinct F hF
  let S : Fin N → Set (ℝ × ℝ) := fun m =>
    if (B m).TouchesEndpoint F.i F.bi ∧ (B m).TouchesEndpoint F.j F.bj
    then Icc ((B m F.p).1) ((B m F.p).2) ×ˢ Icc ((B m F.q).1) ((B m F.q).2)
    else ∅
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ ⋃ m : Fin N, S m := by
    rintro ⟨u, v⟩ ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
    obtain ⟨m, hm⟩ := hcov _ (embedTwoFace_inUnitTwoSkeleton hF hu0 hu1 hv0 hv1)
    refine mem_iUnion.mpr ⟨m, ?_⟩
    have hti : (B m).TouchesEndpoint F.i F.bi := by
      have := hm F.i
      simpa [RBox.TouchesEndpoint, embedTwoFace] using this
    have htj : (B m).TouchesEndpoint F.j F.bj := by
      have := hm F.j
      simpa [RBox.TouchesEndpoint, embedTwoFace, hij.symm] using this
    have htp : u ∈ Icc ((B m F.p).1) ((B m F.p).2) := by
      have := hm F.p
      simpa [embedTwoFace, hip.symm, hjp.symm] using this
    have htq : v ∈ Icc ((B m F.q).1) ((B m F.q).2) := by
      have := hm F.q
      simpa [embedTwoFace, hiq.symm, hjq.symm, hpq.symm] using this
    simp only [S, hti, htj, and_self, ↓reduceIte]
    exact ⟨htp, htq⟩
  have hvol_unit : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = ENNReal.ofReal 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hvol_S : ∀ m : Fin N, volume (S m) = ENNReal.ofReal (faceArea (B m) F) := by
    intro m
    dsimp [S]
    unfold faceArea
    split_ifs with h
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (hvalid m F.p).2.1)]
      rfl
    · simp
  have hle : ENNReal.ofReal 1 ≤ ∑ m : Fin N, ENNReal.ofReal (faceArea (B m) F) := by
    calc ENNReal.ofReal 1
      _ = volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := hvol_unit.symm
      _ ≤ volume (⋃ m : Fin N, S m) := measure_mono hsub
      _ ≤ ∑ m : Fin N, volume (S m) := measure_iUnion_fintype_le volume S
      _ = ∑ m : Fin N, ENNReal.ofReal (faceArea (B m) F) := by
            refine Finset.sum_congr rfl fun m _ => hvol_S m
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => faceArea_nonneg (hvalid m) F)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun m _ =>
    faceArea_nonneg (hvalid m) F)).mp hle

/-- If `B` touches BOTH `0` and `1` on some coordinate `k` while `B.sideSum ≤ 1`, then all other
three coordinates have width `0`, so `totalTwoSkeletonArea B = 0`. -/
private lemma totalArea_zero_of_full_width {B : RBox} (hB : B.Valid) (hsum : B.sideSum ≤ 1)
    {k : Fin 4} (h0 : B.TouchesEndpoint k false) (h1 : B.TouchesEndpoint k true) :
    totalTwoSkeletonArea B = 0 := by
  have hwk : 1 ≤ B.width k := by
    dsimp [RBox.TouchesEndpoint] at h0 h1
    dsimp [RBox.width]
    linarith [(hB k).1, (hB k).2.2]
  have hother : ∀ j : Fin 4, j ≠ k → B.width j = 0 := by
    intro j hjk
    have hw_nonneg : ∀ r : Fin 4, 0 ≤ B.width r := fun r => sub_nonneg.mpr (hB r).2.1
    have hs4 : B.width 0 + B.width 1 + B.width 2 + B.width 3 ≤ 1 := by
      simpa [RBox.sideSum, Fin.sum_univ_four] using hsum
    have h0' := hw_nonneg 0; have h1' := hw_nonneg 1
    have h2' := hw_nonneg 2; have h3' := hw_nonneg 3
    fin_cases k <;> fin_cases j <;> (first | exact (hjk rfl).elim | dsimp at hwk ⊢; linarith)
  have hface_zero : ∀ F ∈ allTwoFaces, faceArea B F = 0 := by
    intro F hF
    obtain ⟨_, _, _, _, _, hpq, _⟩ := twoFace_axes_distinct F hF
    unfold faceArea
    split_ifs with h
    · by_cases hpk : F.p = k
      · have hqk : F.q ≠ k := hpk ▸ hpq.symm
        rw [hother F.q hqk, mul_zero]
      · rw [hother F.p hpk, zero_mul]
    · rfl
  unfold totalTwoSkeletonArea
  rw [List.sum_eq_zero]
  intro x hx
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hx
  exact hface_zero F hF

/-- Cube vertex `v : Fin 4 → Bool` mapped to `{0, 1}^4 ⊆ ℝ^4`. -/
def boolVertex (v : Fin 4 → Bool) : Fin 4 → ℝ :=
  fun k => if v k then 1 else 0

/-- Per-box 2-skeleton area bound:
1. Every valid box `B` with `B.sideSum ≤ 1` satisfies `totalTwoSkeletonArea B ≤ 3 / 8`.
2. If `B` contains NO cube vertex `boolVertex v` (`v : Fin 4 → Bool`), then
   `totalTwoSkeletonArea B ≤ 1 / 4`.
3. If `totalTwoSkeletonArea B > 0` and `B` contains cube vertices `v` and `w`, then `v = w`. -/
theorem box_twoSkeletonArea_bounds {B : RBox} (hB : B.Valid) (hsum : B.sideSum ≤ 1) :
    totalTwoSkeletonArea B ≤ 3 / 8 ∧
    ((∀ v : Fin 4 → Bool, ¬ B.Contains (boolVertex v)) → totalTwoSkeletonArea B ≤ 1 / 4) ∧
    (0 < totalTwoSkeletonArea B → ∀ v w : Fin 4 → Bool,
      B.Contains (boolVertex v) → B.Contains (boolVertex w) → v = w) := by
  classical
  -- First handle the degenerate case where some coordinate touches both `0` and `1`!
  by_cases hfull : ∃ k : Fin 4, B.TouchesEndpoint k false ∧ B.TouchesEndpoint k true
  · obtain ⟨k, h0, h1⟩ := hfull
    have hz := totalArea_zero_of_full_width hB hsum h0 h1
    refine ⟨by linarith, fun _ => by linarith, fun hpos => by linarith⟩
  · push Not at hfull
    -- For each axis pair `(i < j)`, at most ONE `(bi, bj) ∈ Bool × Bool` satisfies
    -- `TouchesEndpoint i bi ∧ TouchesEndpoint j bj`!
    have hpair_le : ∀ (i j p q : Fin 4),
        faceArea B ⟨i, j, false, false, p, q⟩ + faceArea B ⟨i, j, false, true, p, q⟩ +
        faceArea B ⟨i, j, true, false, p, q⟩ + faceArea B ⟨i, j, true, true, p, q⟩ ≤
          B.width p * B.width q := by
      intro i j p q
      have hw : 0 ≤ B.width p * B.width q :=
        mul_nonneg (sub_nonneg.mpr (hB p).2.1) (sub_nonneg.mpr (hB q).2.1)
      have hi_excl : ¬ (B.TouchesEndpoint i false ∧ B.TouchesEndpoint i true) :=
        fun ⟨h1, h2⟩ => hfull i h1 (by exact h2)
      have hj_excl : ¬ (B.TouchesEndpoint j false ∧ B.TouchesEndpoint j true) :=
        fun ⟨h1, h2⟩ => hfull j h1 (by exact h2)
      unfold faceArea
      by_cases tif : B.TouchesEndpoint i false <;>
        by_cases tit : B.TouchesEndpoint i true <;>
        by_cases tjf : B.TouchesEndpoint j false <;>
        by_cases tjt : B.TouchesEndpoint j true <;>
        simp_all
    have hsum_expand :
        totalTwoSkeletonArea B ≤
          B.width 2 * B.width 3 + B.width 1 * B.width 3 + B.width 1 * B.width 2 +
          B.width 0 * B.width 3 + B.width 0 * B.width 2 + B.width 0 * B.width 1 := by
      have h01 := hpair_le 0 1 2 3
      have h02 := hpair_le 0 2 1 3
      have h03 := hpair_le 0 3 1 2
      have h12 := hpair_le 1 2 0 3
      have h13 := hpair_le 1 3 0 2
      have h23 := hpair_le 2 3 0 1
      unfold totalTwoSkeletonArea allTwoFaces sixAxisSplits
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      linarith
    have hs4 : B.width 0 + B.width 1 + B.width 2 + B.width 3 ≤ 1 := by
      simpa [RBox.sideSum, Fin.sum_univ_four] using hsum
    have hw0 : 0 ≤ B.width 0 := sub_nonneg.mpr (hB 0).2.1
    have hw1 : 0 ≤ B.width 1 := sub_nonneg.mpr (hB 1).2.1
    have hw2 : 0 ≤ B.width 2 := sub_nonneg.mpr (hB 2).2.1
    have hw3 : 0 ≤ B.width 3 := sub_nonneg.mpr (hB 3).2.1
    -- Identity: `∑_{a<b} w_a w_b = (3/8)(∑ w_k)^2 - (1/8) ∑_{a<b} (w_a - w_b)^2 ≤ 3/8`!
    have h_three_eighths : totalTwoSkeletonArea B ≤ 3 / 8 := by
      have hid :
          B.width 2 * B.width 3 + B.width 1 * B.width 3 + B.width 1 * B.width 2 +
          B.width 0 * B.width 3 + B.width 0 * B.width 2 + B.width 0 * B.width 1 =
          (3 / 8 : ℝ) * (B.width 0 + B.width 1 + B.width 2 + B.width 3) ^ 2 -
          (1 / 8 : ℝ) * ((B.width 0 - B.width 1) ^ 2 + (B.width 0 - B.width 2) ^ 2 +
            (B.width 0 - B.width 3) ^ 2 + (B.width 1 - B.width 2) ^ 2 +
            (B.width 1 - B.width 3) ^ 2 + (B.width 2 - B.width 3) ^ 2) := by ring
      have hsq_le : (B.width 0 + B.width 1 + B.width 2 + B.width 3) ^ 2 ≤ 1 := by
        nlinarith
      nlinarith [sq_nonneg (B.width 0 - B.width 1), sq_nonneg (B.width 0 - B.width 2),
        sq_nonneg (B.width 0 - B.width 3), sq_nonneg (B.width 1 - B.width 2),
        sq_nonneg (B.width 1 - B.width 3), sq_nonneg (B.width 2 - B.width 3)]
    refine ⟨h_three_eighths, ?_, ?_⟩
    · -- Case of NO cube vertex: some coordinate `k*` touches NEITHER `0` NOR `1`!
      intro hno_vert
      have hex_miss : ∃ k : Fin 4, ¬ B.TouchesEndpoint k false ∧ ¬ B.TouchesEndpoint k true := by
        by_contra hall_touch
        push Not at hall_touch
        classical
        let v : Fin 4 → Bool := fun k => decide (B.TouchesEndpoint k true)
        apply hno_vert v
        intro k
        by_cases htk : B.TouchesEndpoint k true
        · have hvk : v k = true := decide_eq_true htk
          dsimp [boolVertex]
          rw [hvk]
          exact htk
        · have hfk : B.TouchesEndpoint k false := by
            by_cases hff : B.TouchesEndpoint k false
            · exact hff
            · exact False.elim (htk (hall_touch k hff))
          have hvk : v k = false := decide_eq_false htk
          dsimp [boolVertex]
          rw [hvk]
          exact hfk
      obtain ⟨k, hkf, hkt⟩ := hex_miss
      have hzero_i : ∀ (j p q : Fin 4) (bi bj : Bool),
          faceArea B ⟨k, j, bi, bj, p, q⟩ = 0 := by
        intro j p q bi bj
        unfold faceArea
        cases bi <;> simp [hkf, hkt]
      have hzero_j : ∀ (i p q : Fin 4) (bi bj : Bool),
          faceArea B ⟨i, k, bi, bj, p, q⟩ = 0 := by
        intro i p q bi bj
        unfold faceArea
        cases bj <;> simp [hkf, hkt]
      fin_cases k
      · dsimp at hzero_i
        have h12 := hpair_le 1 2 0 3; have h13 := hpair_le 1 3 0 2; have h23 := hpair_le 2 3 0 1
        have hle0 : totalTwoSkeletonArea B ≤
            B.width 0 * (B.width 1 + B.width 2 + B.width 3) := by
          unfold totalTwoSkeletonArea allTwoFaces sixAxisSplits
          simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons,
            List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, hzero_i]
          linarith
        nlinarith [sq_nonneg (B.width 0 - (B.width 1 + B.width 2 + B.width 3))]
      · dsimp at hzero_i hzero_j
        have h02 := hpair_le 0 2 1 3; have h03 := hpair_le 0 3 1 2; have h23 := hpair_le 2 3 0 1
        have hle1 : totalTwoSkeletonArea B ≤
            B.width 1 * (B.width 0 + B.width 2 + B.width 3) := by
          unfold totalTwoSkeletonArea allTwoFaces sixAxisSplits
          simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons,
            List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, hzero_i, hzero_j]
          linarith
        nlinarith [sq_nonneg (B.width 1 - (B.width 0 + B.width 2 + B.width 3))]
      · dsimp at hzero_i hzero_j
        have h01 := hpair_le 0 1 2 3; have h03 := hpair_le 0 3 1 2; have h13 := hpair_le 1 3 0 2
        have hle2 : totalTwoSkeletonArea B ≤
            B.width 2 * (B.width 0 + B.width 1 + B.width 3) := by
          unfold totalTwoSkeletonArea allTwoFaces sixAxisSplits
          simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons,
            List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, hzero_i, hzero_j]
          linarith
        nlinarith [sq_nonneg (B.width 2 - (B.width 0 + B.width 1 + B.width 3))]
      · dsimp at hzero_j
        have h01 := hpair_le 0 1 2 3; have h02 := hpair_le 0 2 1 3; have h12 := hpair_le 1 2 0 3
        have hle3 : totalTwoSkeletonArea B ≤
            B.width 3 * (B.width 0 + B.width 1 + B.width 2) := by
          unfold totalTwoSkeletonArea allTwoFaces sixAxisSplits
          simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons,
            List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, hzero_j]
          linarith
        nlinarith [sq_nonneg (B.width 3 - (B.width 0 + B.width 1 + B.width 2))]
    · -- Uniqueness of contained cube vertex when no coordinate has full width!
      intro _ v w hv hw
      ext k
      have hvk : B.TouchesEndpoint k (v k) := by simpa [RBox.TouchesEndpoint, boolVertex] using hv k
      have hwk : B.TouchesEndpoint k (w k) := by simpa [RBox.TouchesEndpoint, boolVertex] using hw k
      cases hvb : v k <;> cases hwb : w k
      · rfl
      · exfalso; rw [hvb] at hvk; rw [hwb] at hwk; exact hfull k hvk hwk
      · exfalso; rw [hvb] at hvk; rw [hwb] at hwk; exact hfull k hwk hvk
      · rfl

/-- **Sharp 88-Box 2-Skeleton Area Obstruction**:
Every finite family of `N` axis-parallel closed boxes `B : Fin N → RBox` in `[0, 1]^4` with
side-sums `≤ 1` covering the 2-skeleton of `[0, 1]^4` such that each of the 16 cube vertices
belongs to at most one positive-area box satisfies `88 ≤ N`. -/
theorem eighty_eight_boxes_area_lower_bound {N : ℕ} (B : Fin N → RBox)
    (hvalid : ∀ m, (B m).Valid) (hsum : ∀ m, (B m).sideSum ≤ 1)
    (hvert : ∀ (m1 m2 : Fin N) (v : Fin 4 → Bool),
      0 < totalTwoSkeletonArea (B m1) → 0 < totalTwoSkeletonArea (B m2) →
      (B m1).Contains (boolVertex v) → (B m2).Contains (boolVertex v) → m1 = m2)
    (hcov : ∀ x, InUnitTwoSkeleton x → ∃ m : Fin N, (B m).Contains x) :
    88 ≤ N := by
  classical
  have h24 : (24 : ℝ) ≤ ∑ m : Fin N, totalTwoSkeletonArea (B m) := by
    have hfaces : (allTwoFaces.map (fun _ => (1 : ℝ))).sum ≤
        (allTwoFaces.map (fun F => ∑ m : Fin N, faceArea (B m) F)).sum := by
      refine List.sum_le_sum ?_
      intro F hF
      exact one_le_sum_faceArea_of_cover hvalid hcov hF
    have hlhs : (allTwoFaces.map (fun _ => (1 : ℝ))).sum = 24 := by
      rw [List.map_const', List.sum_replicate, allTwoFaces_length]
      norm_num
    have hrhs : (allTwoFaces.map (fun F => ∑ m : Fin N, faceArea (B m) F)).sum =
        ∑ m : Fin N, totalTwoSkeletonArea (B m) := by
      unfold totalTwoSkeletonArea allTwoFaces sixAxisSplits
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
        ← Finset.sum_add_distrib]
    linarith
  let hasPosVert (m : Fin N) : Prop :=
    0 < totalTwoSkeletonArea (B m) ∧ ∃ v : Fin 4 → Bool, (B m).Contains (boolVertex v)
  let S_vert : Finset (Fin N) := Finset.univ.filter hasPosVert
  have hcard_vert : S_vert.card ≤ 16 := by
    let pickV : {m : Fin N // m ∈ S_vert} → (Fin 4 → Bool) := fun ⟨m, hm⟩ =>
      ((Finset.mem_filter.mp hm).2.2).choose
    have hinj : Function.Injective pickV := by
      rintro ⟨m1, hm1⟩ ⟨m2, hm2⟩ heq
      have h1 := (Finset.mem_filter.mp hm1).2
      have h2 := (Finset.mem_filter.mp hm2).2
      have hv1 : (B m1).Contains (boolVertex (pickV ⟨m1, hm1⟩)) := h1.2.choose_spec
      have hv2 : (B m2).Contains (boolVertex (pickV ⟨m2, hm2⟩)) := h2.2.choose_spec
      rw [← heq] at hv2
      exact Subtype.ext (hvert m1 m2 _ h1.1 h2.1 hv1 hv2)
    have hle := Fintype.card_le_of_injective pickV hinj
    have h16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
    rw [Fintype.card_coe, h16] at hle
    exact hle
  have hpointwise : ∀ m : Fin N,
      totalTwoSkeletonArea (B m) ≤ (1 / 4 : ℝ) + (if m ∈ S_vert then (1 / 8 : ℝ) else 0) := by
    intro m
    obtain ⟨h38, h14, _⟩ := box_twoSkeletonArea_bounds (hvalid m) (hsum m)
    by_cases hm : m ∈ S_vert
    · simp only [hm, ↓reduceIte]; linarith
    · simp only [hm, ↓reduceIte, add_zero]
      have hnot : ¬ hasPosVert m := fun hp => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hp⟩)
      by_cases hpos : 0 < totalTwoSkeletonArea (B m)
      · have hnov : ∀ v : Fin 4 → Bool, ¬ (B m).Contains (boolVertex v) :=
          fun v hv => hnot ⟨hpos, v, hv⟩
        exact h14 hnov
      · linarith
  have hsum_ub : ∑ m : Fin N, totalTwoSkeletonArea (B m) ≤
      (1 / 4 : ℝ) * (N : ℝ) + (1 / 8 : ℝ) * (S_vert.card : ℝ) := by
    calc ∑ m : Fin N, totalTwoSkeletonArea (B m)
      _ ≤ ∑ m : Fin N, ((1 / 4 : ℝ) + (if m ∈ S_vert then (1 / 8 : ℝ) else 0)) :=
            Finset.sum_le_sum fun m _ => hpointwise m
      _ = (∑ _ : Fin N, (1 / 4 : ℝ)) + ∑ m : Fin N, (if m ∈ S_vert then (1 / 8 : ℝ) else 0) :=
            Finset.sum_add_distrib
      _ = (1 / 4 : ℝ) * (N : ℝ) + (1 / 8 : ℝ) * (S_vert.card : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard_real : (S_vert.card : ℝ) ≤ 16 := by exact_mod_cast hcard_vert
  have hN_real : (88 : ℝ) ≤ (N : ℝ) := by linarith
  exact_mod_cast hN_real

private theorem symmetricQuarterBox_vertex_eq_corner (b0 b1 b2 b3 : Bool) :
    ∀ m : Fin 88,
      (symmetricQuarterBox m 0).1 ≤ (if b0 then (1 : ℚ) else 0) →
      (if b0 then (1 : ℚ) else 0) ≤ (symmetricQuarterBox m 0).2 →
      (symmetricQuarterBox m 1).1 ≤ (if b1 then (1 : ℚ) else 0) →
      (if b1 then (1 : ℚ) else 0) ≤ (symmetricQuarterBox m 1).2 →
      (symmetricQuarterBox m 2).1 ≤ (if b2 then (1 : ℚ) else 0) →
      (if b2 then (1 : ℚ) else 0) ≤ (symmetricQuarterBox m 2).2 →
      (symmetricQuarterBox m 3).1 ≤ (if b3 then (1 : ℚ) else 0) →
      (if b3 then (1 : ℚ) else 0) ≤ (symmetricQuarterBox m 3).2 →
      m = indexToFin88 (.corner b0 b1 b2 b3) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide +kernel

/-- In `symmetricQuarterBox`, each of the 16 cube vertices belongs to a unique box among all 88
boxes (the corresponding `(1/4)^4` corner box), witnessing tightness of the `88` lower bound. -/
theorem symmetricQuarterBox_unique_vertex_cover
    {m1 m2 : Fin 88} {v : Fin 4 → Bool}
    (h1 : (symmetricQuarterBox m1).Contains (boolVertex v))
    (h2 : (symmetricQuarterBox m2).Contains (boolVertex v)) :
    m1 = m2 := by
  have q1 : ∀ k : Fin 4, (symmetricQuarterBox m1 k).1 ≤ (if v k then (1 : ℚ) else 0) ∧
      (if v k then (1 : ℚ) else 0) ≤ (symmetricQuarterBox m1 k).2 := by
    intro k
    have hk := h1 k
    dsimp [boolVertex] at hk
    rcases Bool.eq_false_or_eq_true (v k) with hvk | hvk <;> rw [hvk] at hk ⊢
    · exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
      exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
  have q2 : ∀ k : Fin 4, (symmetricQuarterBox m2 k).1 ≤ (if v k then (1 : ℚ) else 0) ∧
      (if v k then (1 : ℚ) else 0) ≤ (symmetricQuarterBox m2 k).2 := by
    intro k
    have hk := h2 k
    dsimp [boolVertex] at hk
    rcases Bool.eq_false_or_eq_true (v k) with hvk | hvk <;> rw [hvk] at hk ⊢
    · exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
      exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
  have e1 := symmetricQuarterBox_vertex_eq_corner (v 0) (v 1) (v 2) (v 3) m1
    (q1 0).1 (q1 0).2 (q1 1).1 (q1 1).2 (q1 2).1 (q1 2).2 (q1 3).1 (q1 3).2
  have e2 := symmetricQuarterBox_vertex_eq_corner (v 0) (v 1) (v 2) (v 3) m2
    (q2 0).1 (q2 0).2 (q2 1).1 (q2 1).2 (q2 2).1 (q2 2).2 (q2 3).1 (q2 3).2
  exact e1.trans e2.symm

end TruthMines.HadwigerCoveringFourDim
