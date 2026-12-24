module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.BlockedLaw
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.ChessboardPushforward

/-!
# Straight holonomy decimation and closed rectangular chessboards
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset
open scoped BigOperators

noncomputable section

/-- Each coarse chessboard is a fine chessboard of the same block counts
and all four widths multiplied by the straight blocking factor. -/
theorem straightBlockFineDim_rectBlockEquation {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) (b : ℕ) (i : Fin 4) :
    straightBlockFineDim b L i = 2 * (M i * straightBlockFineDim b k i) := by
  simp only [straightBlockFineDim, hL i]
  ring

private theorem wilsonAxisBlockShift_val_cast {l M k : ℕ} [NeZero (2*M)]
    (h : l = 2 * (M * k)) (t : ZMod (2*M)) :
    wilsonAxisBlockShift h t = ((t.val*k : ℕ) : ZMod l) := by
  rw [← (ZMod.natCast_zmod_val t : ((t.val : ℕ) : ZMod (2*M)) = t)]
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt t)] using
    (wilsonBlockShift_natCast (L := fun _ => l) h t.val)

private theorem alignedWilsonCoordinate_blockShift {L M k : Fin 4 → ℕ} [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (b : ℕ) (t : WilsonBlockIndex M) (i : Fin 4) :
    alignedWilsonCoordinate b (L i) (wilsonAxisBlockShift (hL i) (t i)) =
      wilsonAxisBlockShift (straightBlockFineDim_rectBlockEquation hL b i) (t i) := by
  rw [wilsonAxisBlockShift_val_cast, wilsonAxisBlockShift_val_cast, alignedWilsonCoordinate_natCast]
  exact congrArg (fun n : ℕ => (n : ZMod (b*L i))) (by unfold straightBlockFineDim; ring)

/-- At the level of directed slots, an odd longitudinal reflection sends
slot `r` to `b-1-r`. Other axes transform only the coarse anchor. -/
private theorem placedWilsonLink_straightBlock_slot {L M k : Fin 4 → ℕ}
    [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (b : ℕ) (I : Finset (Fin 4))
    (t : WilsonBlockIndex M) (x : Site4D L) (μ : Fin 4) {r : ℕ} (hr : r < b) :
    (placedWilsonLink (straightBlockFineDim_rectBlockEquation hL b) I t
      (shiftSiteN (straightBlockBase b x) μ r, μ)).1 =
      shiftSiteN (straightBlockBase b (placedWilsonLink hL I t (x,μ)).1) μ
        (if μ ∈ I ∧ (t μ).val % 2 ≠ 0 then b-1-r else r) := by
  funext i
  have hmCast : ((b-1-r : ℕ) : ZMod (straightBlockFineDim b L i)) =
      (b : ZMod (straightBlockFineDim b L i)) - 1 - (r : ZMod (straightBlockFineDim b L i)) := by
    rw [Nat.cast_sub (by omega : r ≤ b-1), Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  have hone : alignedWilsonCoordinate b (L i) 1 =
      (b : ZMod (straightBlockFineDim b L i)) := by
    have h := alignedWilsonCoordinate_natCast b (L i) 1
    rw [Nat.cast_one, Nat.mul_one] at h
    exact h
  simp only [placedWilsonLink, shiftSiteN_coord, straightBlockBase_coordinate]
  by_cases hi : i = μ
  · subst i
    by_cases hI : μ ∈ I
    · by_cases he : (t μ).val % 2 = 0 <;>
        simp [hI, he, hmCast, map_add, map_sub, hone,
          alignedWilsonCoordinate_blockShift, alignedWilsonCoordinate_natCast,
          straightBlockFineDim, Nat.cast_mul] <;> ring
    · simp [hI]
  · by_cases hI : i ∈ I
    · by_cases he : (t i).val % 2 = 0 <;>
        simp [hi, Ne.symm hi, hI, he, map_add, map_sub,
          alignedWilsonCoordinate_blockShift, alignedWilsonCoordinate_natCast,
          straightBlockFineDim, Nat.cast_mul]
    · simp [hI, hi]

private theorem straightHolonomy_listProd_range {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) (μ : Fin 4) (b : ℕ) :
    straightHolonomy U μ b x = ((List.range b).map (fun j => U (shiftSiteN x μ j, μ))).prod := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [straightHolonomy_add, ih, List.range_succ, List.map_append,
      List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      straightHolonomy, straightHolonomy]

private theorem listProd_range_reverse_inv {G : Type*} [Group G] (f : ℕ → G) (b : ℕ) :
    ((List.range b).map (fun j => (f (b-1-j))⁻¹)).prod =
      (((List.range b).map f).prod)⁻¹ := by
  induction b with
  | zero => simp
  | succ b ih =>
    conv_lhs => rw [List.range_succ_eq_map]
    conv_rhs => rw [List.range_succ]
    simp only [List.map_cons, List.map_map, List.prod_cons, List.map_append, List.prod_append,
      List.map_nil, List.prod_nil, Function.comp_def, Nat.sub_zero, Nat.succ_sub_one,
      mul_one, mul_inv_rev]
    have hs : (List.range b).map (fun j => (f (b-j.succ))⁻¹) =
        (List.range b).map (fun j => (f (b-1-j))⁻¹) :=
      List.map_congr_left fun j _ => congrArg (fun n => (f n)⁻¹) (by omega)
    rw [hs, ih]

/-- Exact commutation of all aligned reflected placements with straight
four-axis blocking. No Gibbs-law hypothesis is involved. -/
theorem straightBlockConfig_wilsonBlockMoveOn {N : ℕ} {L M k : Fin 4 → ℕ}
    [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (b : ℕ) (I : Finset (Fin 4))
    (t : WilsonBlockIndex M) (U : GaugeConfig N (straightBlockFineDim b L)) :
    straightBlockConfig b 0 (wilsonBlockMoveOn (straightBlockFineDim_rectBlockEquation hL b) I t U) =
      wilsonBlockMoveOn hL I t (straightBlockConfig b 0 U) := by
  funext ⟨x, μ⟩
  let y := (placedWilsonLink hL I t (x,μ)).1
  let F (j : ℕ) := U (shiftSiteN (straightBlockBase b y) μ j, μ)
  have hcell (j : ℕ) (hj : j ∈ List.range b) :
      placedWilsonLink (straightBlockFineDim_rectBlockEquation hL b) I t
        (shiftSiteN (straightBlockBase b x) μ j, μ) =
      (shiftSiteN (straightBlockBase b y) μ
        (if μ ∈ I ∧ (t μ).val % 2 ≠ 0 then b-1-j else j), μ) :=
    Prod.ext (placedWilsonLink_straightBlock_slot hL b I t x μ (List.mem_range.mp hj)) rfl
  have hright : straightBlockConfig b 0 U (placedWilsonLink hL I t (x,μ)) = ((List.range b).map F).prod := by
    simp only [straightBlockConfig, add_zero]
    exact straightHolonomy_listProd_range U (straightBlockBase b y) μ b
  simp only [straightBlockConfig, add_zero] at ⊢
  rw [straightHolonomy_listProd_range]
  change _ = wilsonBlockMoveOn hL I t (straightBlockConfig b 0 U) (x,μ)
  by_cases hf : μ ∈ I ∧ (t μ).val % 2 ≠ 0
  · rw [wilsonBlockMoveOn, ite_eq_left hf, hright]
    convert listProd_range_reverse_inv F b using 2
    apply List.map_congr_left
    intro j hj
    rw [wilsonBlockMoveOn, ite_eq_left hf, hcell j hj, ite_eq_left hf]
  · rw [wilsonBlockMoveOn, ite_eq_right hf, hright]
    apply congrArg List.prod
    apply List.map_congr_left
    intro j hj
    rw [wilsonBlockMoveOn, ite_eq_right hf, hcell j hj, ite_eq_right hf]

/-- No fine link needed for a closed coarse block leaves its fine closed
block. The strict upper bound is only in the direction of the link. -/
theorem straightBlockConfig_closedBlock_supported {N : ℕ} {L k : Fin 4 → ℕ}
    [∀ i, NeZero (L i)] (b : ℕ) [NeZero b] (U V : GaugeConfig N (straightBlockFineDim b L))
    (hUV : ∀ e, IsWilsonClosedBlockLink (straightBlockFineDim b k) e → U e = V e)
    (e : Link4D L) (he : IsWilsonClosedBlockLink k e) :
    straightBlockConfig b 0 U e = straightBlockConfig b 0 V e := by
  rcases e with ⟨x, μ⟩
  simp only [straightBlockConfig, add_zero]
  apply straightHolonomy_congr_slots
  intro r hr
  apply hUV
  intro i
  simp only [straightBlockBase_shiftSiteN_val b x μ hr i]
  by_cases hi : μ = i
  · subst i
    have hxi : (x μ).val < k μ := by simpa using he μ
    simp only
    calc
      _ < b * (x μ).val + b := Nat.add_lt_add_left hr _
      _ = b * ((x μ).val + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ b * k μ := Nat.mul_le_mul_left _ hxi
  · have hxi : (x i).val ≤ k i := by simpa [hi] using he i
    simpa only [hi, Ne.symm hi, ite_false, add_zero] using Nat.mul_le_mul_left b hxi

private theorem straightBlockTowerDim_rectBlockEquation {L M k : Fin 4 → ℕ}
    (hL : ∀ i, L i = 2 * (M i * k i)) (b n : ℕ) (i : Fin 4) :
    straightBlockTowerDim b L n i = 2 * (M i * straightBlockTowerDim b k n i) := by
  induction n with
  | zero => exact hL i
  | succ n ih =>
    change b * straightBlockTowerDim b L n i = 2 * (M i * (b * straightBlockTowerDim b k n i))
    rw [ih]
    ring

private theorem straightBlockTower_closedBlock_supported {N b : ℕ} [NeZero b]
    {L k : Fin 4 → ℕ} [∀ i, NeZero (L i)] (n : ℕ)
    (U V : GaugeConfig N (straightBlockTowerDim b L n))
    (hUV : ∀ e, IsWilsonClosedBlockLink (straightBlockTowerDim b k n) e → U e = V e)
    (e : Link4D L) (he : IsWilsonClosedBlockLink k e) :
    straightBlockTower N b L n U e = straightBlockTower N b L n V e := by
  induction n with
  | zero => exact hUV e he
  | succ n ih =>
    exact ih _ _ (straightBlockConfig_closedBlock_supported b U V hUV)

private theorem straightBlockTower_wilsonBlockMoveOn {N b : ℕ} [NeZero b]
    {L M k : Fin 4 → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (n : ℕ) (I : Finset (Fin 4))
    (t : WilsonBlockIndex M) (U : GaugeConfig N (straightBlockTowerDim b L n)) :
    straightBlockTower N b L n
        (wilsonBlockMoveOn (straightBlockTowerDim_rectBlockEquation hL b n) I t U) =
      wilsonBlockMoveOn hL I t (straightBlockTower N b L n U) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let hn := straightBlockTowerDim_rectBlockEquation hL b n
    change straightBlockTower N b L n
        (straightBlockConfig b 0 (wilsonBlockMoveOn (straightBlockFineDim_rectBlockEquation hn b) I t U)) =
      wilsonBlockMoveOn hL I t (straightBlockTower N b L n (straightBlockConfig b 0 U))
    rw [straightBlockConfig_wilsonBlockMoveOn hn b I t U, ih]

private theorem straightBlockTowerDim_pos (b : ℕ) [NeZero b] {k : Fin 4 → ℕ}
    (hk : ∀ i, 0 < k i) (n : ℕ) (i : Fin 4) :
    0 < straightBlockTowerDim b k n i := by
  induction n with
  | zero => exact hk i
  | succ n ih => exact Nat.mul_pos (NeZero.pos b) ih

/-- The Borel Wilson chessboard inequality survives any number of straight
four-axis blocking steps with the same placement exponents. The law here
is the exact pushforward, not a coarse Wilson re-equilibration. -/
theorem wilson_straightBlockTower_rectBlock_events_chessboard
    {N b : ℕ} [NeZero b] {L M k : Fin 4 → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (hk : ∀ i, 0 < k i) (n : ℕ) (β : ℝ)
    (A : WilsonBlockIndex M → Set (WilsonClosedBlockConfig N L k))
    (hA : ∀ t, MeasurableSet (A t)) :
    let ν := Measure.map (straightBlockTower N b L n) (wilsonMeasure N (straightBlockTowerDim b L n) β)
    (ν.real {V | ∀ t, wilsonRectBlockPlacedConfig hL t V ∈ A t}) ^
      Fintype.card (WilsonBlockIndex M) ≤
      ∏ s : WilsonBlockIndex M, ν.real {V | ∀ t, wilsonRectBlockPlacedConfig hL t V ∈ A s} := by
  let G := straightBlockTower N b L n
  let hf := straightBlockTowerDim_rectBlockEquation hL b n
  have hG : Continuous G := continuous_straightBlockTower N b L n
  obtain ⟨g, hg, hcompat⟩ := exists_closedWilsonBlockPushMap hf hL G hG
    (straightBlockTower_closedBlock_supported n)
    (straightBlockTower_wilsonBlockMoveOn hL n Finset.univ)
  exact pushed_wilson_rectBlock_events_chessboard hf hL (straightBlockTowerDim_pos b hk n)
    β G hG.measurable g hg.measurable hcompat A hA

/-- The same exact pushforward obeys the Borel contour estimate for a
prescribed set of bad blocks, at every depth. No decay assumption on the
fully disseminated fine event is inserted. -/
theorem wilson_straightBlockTower_rectBlock_event_contour_pow_le
    {N b : ℕ} [NeZero b] {L M k : Fin 4 → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * k i)) (hk : ∀ i, 0 < k i) (n : ℕ) (β : ℝ)
    (A : Set (WilsonClosedBlockConfig N L k)) (hA : MeasurableSet A) (S : Finset (WilsonBlockIndex M)) :
    let ν := Measure.map (straightBlockTower N b L n) (wilsonMeasure N (straightBlockTowerDim b L n) β)
    (ν.real {V | ∀ t ∈ S, wilsonRectBlockPlacedConfig hL t V ∈ A}) ^
      Fintype.card (WilsonBlockIndex M) ≤
      (ν.real {V | ∀ t, wilsonRectBlockPlacedConfig hL t V ∈ A}) ^ S.card := by
  let G := straightBlockTower N b L n
  let hf := straightBlockTowerDim_rectBlockEquation hL b n
  have hG : Continuous G := continuous_straightBlockTower N b L n
  obtain ⟨g, hg, hcompat⟩ := exists_closedWilsonBlockPushMap hf hL G hG
    (straightBlockTower_closedBlock_supported n)
    (straightBlockTower_wilsonBlockMoveOn hL n Finset.univ)
  exact pushed_wilson_rectBlock_event_contour_pow_le hf hL (straightBlockTowerDim_pos b hk n)
    β G hG.measurable g hg.measurable hcompat A hA S

end

end TruthMines.Core.MeasureTheory.GaugeTheory

end
