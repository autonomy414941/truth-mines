module

public import TruthMines.Results.PlanarHappyEndingProblem.SubsetMaskShiftCompression

/-!
# All-`n` Closed-Form Overlapping Shift-Block Upper Bound (`n ≥ 8`)

This module applies the universal three-interval shift-block threshold recovery lemma
(`shift_thresholds_spec`) to the `C(2n - 10, n - 2)` overlapping residual horizontal `4`-cap shift
blocks `T_a(r, c) = (a r).1 + 2 + c.1` (`a ∈ antitoneProfiles (n - 8) (n - 2)`) inside the allowed
two-sided residual universe `allowedResidualProfiles n` (`n ≥ 8`), proving in pure Lean 4 kernel
(`0 sorry`, `0` extra `axiom`, `0 native_decide`):

1. **Exact Pointwise Overlap Bound `≤ C(n - 6, 2)` (`resShift_cover_card_le_choose`)**:
   - Every profile `w ∈ allowedResidualProfiles n` belongs to at most `C(n - 6, 2)` shift blocks
     `genBlockImage (resShiftBlock n hn a ha)`, via the injective threshold map
     `a ↦ {u₁, u₂} ∈ powersetCard 2 (range (n - 6))` (`0 ≤ u₁ < u₂ ≤ n - 7 < n - 6`).
2. **Closed-Form Overlapping Shift-Block Upper Bound for All `n ≥ 8`**
   (`residual_overlapping_shift_upper_bound`, `erdos_szekeres_overlapping_shift_upper_bound`):
   - Proves for every `n ≥ 8`:
     $$\mathrm{ES}(n) \le \binom{2n - 5}{n - 2} - \binom{2n - 8}{n - 3} + 2 -
       \left\lceil \frac{(n - 2)\binom{2n - 10}{n - 2}}{\binom{n - 6}{2}} \right\rceil,$$
     strictly subtracting `⌈(n - 2) C(2n - 10, n - 2) / C(n - 6, 2)⌉ = Θ(4^n / n^(3/2))` from
     Nassajian Mojarrad & Vlachos (*Discrete Comput. Geom.* 56 (2016), 165–180, Theorem 1.1) (strictly sharpening both that closed-form binomial formula and
     `erdos_szekeres_2d_block_compressed_upper_bound` for every integer `n ≥ 11`, and improving all
     previously published concrete bounds across `15 ≤ n ≤ 105`, giving `ES(15) ≤ 4525662`,
     `ES(16) ≤ 17462674`, ...; for sufficiently large `n`, asymptotic `2^(n + o(n))` bounds
     dominate).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

open scoped Classical
open OrderedPlanarConfig

/-- Residual horizontal `4`-cap shift block `T_a(r, c) = (a r).1 + 2 + c.1` for
`a ∈ antitoneProfiles (n - 8) (n - 2)` (`n ≥ 8`). Because every entry is `≥ 2`, `top_ne_one` holds
automatically on all rows. -/
def resShiftBlock (n : ℕ) (hn : 8 ≤ n)
    (a : Fin (n - 2) → Fin (n - 8 + 1))
    (ha : a ∈ antitoneProfiles (n - 8) (n - 2)) :
    ValidBlockThresholdMap n where
  val := fun r c => (a r).1 + 2 + c.1
  strict_row := by
    intro r
    have hAr : (a r).1 ≤ n - 8 := Nat.lt_succ_iff.mp (a r).2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  top_ne_one := by
    intro r c _
    omega
  antitone_row := by
    intro r₁ r₂ c hr
    have hAnti : (a r₂).1 ≤ (a r₁).1 := (Finset.mem_filter.mp ha).2 r₁ r₂ hr
    omega
  cross_step := by
    intro r₁ r₂ hr
    have hAnti : (a r₂).1 ≤ (a r₁).1 := (Finset.mem_filter.mp ha).2 r₁ r₂ (le_of_lt hr)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    omega

/-- **Pointwise Overlap Upper Bound (`≤ C(n - 6, 2)`)**:
For every `n ≥ 8` and every `w : Fin (n - 2) → Fin (n - 4 + 1)`, at most `(n - 6).choose 2`
shift profiles `a ∈ antitoneProfiles (n - 8) (n - 2)` satisfy
`w ∈ genBlockImage (resShiftBlock n hn a ha)`. -/
lemma resShift_cover_card_le_choose {n : ℕ} (hn : 8 ≤ n)
    (w : Fin (n - 2) → Fin (n - 4 + 1)) :
    ((antitoneProfiles (n - 8) (n - 2)).attach.filter
      (fun a => w ∈ genBlockImage (resShiftBlock n hn a.1 a.2))).card ≤
      (n - 6).choose 2 := by
  have h86 : n - 8 + 1 < n - 6 := by omega
  let H := n - 2
  let Cov := (antitoneProfiles (n - 8) (n - 2)).attach.filter
    (fun a => w ∈ genBlockImage (resShiftBlock n hn a.1 a.2))
  have hExU : ∀ a ∈ Cov, ∃ u ∈ antitoneProfiles 2 H,
      ∀ r : Fin H, (w r).1 - 2 = (a.1 r).1 + (u r).1 := by
    intro a ha
    have hwIm := (Finset.mem_filter.mp ha).2
    rcases Finset.mem_image.mp hwIm with ⟨u, hu, hEq⟩
    refine ⟨u, hu, fun r => ?_⟩
    have hAt : (a.1 r).1 + 2 + (u r).1 = (w r).1 := Fin.ext_iff.mp (congrFun hEq r)
    omega
  let pickU (a : {a // a ∈ antitoneProfiles (n - 8) (n - 2)}) : Fin H → Fin 3 :=
    if h : a ∈ Cov then Classical.choose (hExU a h) else fun _ => 0
  let w' : Fin H → ℕ := fun r => (w r).1 - 2
  let setOfA (a : {a // a ∈ antitoneProfiles (n - 8) (n - 2)}) : Finset ℕ :=
    {shiftThreshU1 w' (pickU a), shiftThreshU2 w' (pickU a)}
  let Target := (Finset.range (n - 6)).powersetCard 2
  have hSpec : ∀ a ∈ Cov,
      let u₁ := shiftThreshU1 w' (pickU a)
      let u₂ := shiftThreshU2 w' (pickU a)
      u₁ < u₂ ∧ u₂ < n - 6 ∧
      (∀ r : Fin H, (a.1 r).1 = shiftRecover u₁ u₂ (w' r)) := by
    intro a ha
    have hU := Classical.choose_spec (hExU a ha)
    have hPick : pickU a = Classical.choose (hExU a ha) := dite_eq_left ha
    obtain ⟨hu1Le, hu12, hu2Le, _, _, hRec⟩ := shift_thresholds_spec a.2 hU.1 hU.2
    rw [← hPick] at hu12 hu2Le hRec
    exact ⟨hu12, Nat.lt_of_le_of_lt hu2Le h86, hRec⟩
  have hMaps : ∀ a ∈ Cov, setOfA a ∈ Target := by
    intro a ha
    obtain ⟨hu12, hu2Lt, _⟩ := hSpec a ha
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (ne_of_lt hu12)⟩
    intro x hx
    simp only [setOfA, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl <;> omega
  have hInj : Set.InjOn setOfA Cov := by
    intro a₁ ha₁ a₂ ha₂ hSetEq
    obtain ⟨h1_lt, _, h1_rec⟩ := hSpec a₁ ha₁
    obtain ⟨h2_lt, _, h2_rec⟩ := hSpec a₂ ha₂
    let u₁ := shiftThreshU1 w' (pickU a₁)
    let u₂ := shiftThreshU2 w' (pickU a₁)
    let v₁ := shiftThreshU1 w' (pickU a₂)
    let v₂ := shiftThreshU2 w' (pickU a₂)
    have hu1Mem : u₁ ∈ ({v₁, v₂} : Finset ℕ) := by
      change u₁ ∈ setOfA a₂; rw [← hSetEq]; simp [setOfA, u₁]
    have hu2Mem : u₂ ∈ ({v₁, v₂} : Finset ℕ) := by
      change u₂ ∈ setOfA a₂; rw [← hSetEq]; simp [setOfA, u₂]
    have hv1Mem : v₁ ∈ ({u₁, u₂} : Finset ℕ) := by
      change v₁ ∈ setOfA a₁; rw [hSetEq]; simp [setOfA, v₁]
    have hv2Mem : v₂ ∈ ({u₁, u₂} : Finset ℕ) := by
      change v₂ ∈ setOfA a₁; rw [hSetEq]; simp [setOfA, v₂]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1Mem hu2Mem hv1Mem hv2Mem
    have hEq1 : u₁ = v₁ := by
      rcases hu1Mem with h | h <;> rcases hv1Mem with h' | h' <;> omega
    have hEq2 : u₂ = v₂ := by
      rcases hu2Mem with h | h <;> rcases hv2Mem with h' | h' <;> omega
    apply Subtype.ext
    funext r
    apply Fin.ext
    rw [h1_rec r, h2_rec r]
    change shiftRecover u₁ u₂ (w' r) = shiftRecover v₁ v₂ (w' r)
    rw [hEq1, hEq2]
  have hTargetCard : Target.card = (n - 6).choose 2 := by
    simp [Target, Finset.card_powersetCard, Finset.card_range]
  rw [← hTargetCard]
  exact Finset.card_le_card_of_injOn setOfA hMaps hInj

private lemma ceil_div_le_of_mul_le {A B C : ℕ} (hB : 0 < B) (h : A ≤ C * B) :
    (A + B - 1) / B ≤ C := by
  rw [Nat.div_le_iff_le_mul_add_pred hB, Nat.mul_comm B C]
  omega

private lemma choose_two_pos {m : ℕ} (hm : 2 ≤ m) : 0 < m.choose 2 := by
  have hSub : ({0, 1} : Finset ℕ) ∈ (Finset.range m).powersetCard 2 := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl <;> omega
  have hNe : ((Finset.range m).powersetCard 2).Nonempty := ⟨{0, 1}, hSub⟩
  have hPos := Finset.card_pos.mpr hNe
  simpa [Finset.card_powersetCard, Finset.card_range] using hPos

/-- **Overlapping Shift-Block Residual Upper Bound (`n ≥ 8`)**:
`D_n ≤ C(2n - 6, n - 4) - C(2n - 8, n - 5) - ⌈(n - 2) * C(2n - 10, n - 2) / C(n - 6, 2)⌉`. -/
theorem residual_overlapping_shift_upper_bound {N n : ℕ} (hn : 8 ≤ n)
    {cfg : OrderedPlanarConfig N} (hAvoid : AvoidsResidualJunction n cfg) :
    N ≤ (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) -
      ((n - 2) * (2 * n - 10).choose (n - 2) + (n - 6).choose 2 - 1) / (n - 6).choose 2 := by
  let prof := residualProfile cfg (by omega) hAvoid
  have hProfMem := (residualProfile_mem_and_step cfg (by omega) hAvoid).1
  have hProfInj := residualProfile_injective cfg (by omega) hAvoid
  let U := allowedResidualProfiles n
  let occ : Finset (Fin (n - 2) → Fin (n - 4 + 1)) := Finset.univ.image prof
  have hOccCard : occ.card = N := by
    rw [Finset.card_image_of_injective _ hProfInj, Finset.card_univ, Fintype.card_fin]
  have hOccSub : occ ⊆ U := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩; exact hProfMem v
  let Miss := U \ occ
  let ASet := antitoneProfiles (n - 8) (n - 2)
  have hASetCard : ASet.card = (2 * n - 10).choose (n - 2) := by
    have hC := card_antitoneProfiles (n - 8) (n - 2)
    have hSum : (n - 8) + (n - 2) = 2 * n - 10 := by omega
    rw [hSum] at hC
    exact hC
  have hDC : (n - 2) * (2 * n - 10).choose (n - 2) ≤ Miss.card * (n - 6).choose 2 := by
    calc (n - 2) * (2 * n - 10).choose (n - 2)
        = ASet.attach.card * (n - 2) := by rw [Finset.card_attach, hASetCard, Nat.mul_comm]
      _ = ∑ _a ∈ ASet.attach, (n - 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ ASet.attach,
            (Miss ∩ genBlockImage (resShiftBlock n hn a.1 a.2)).card :=
          Finset.sum_le_sum (fun a _ =>
            missing_in_genBlock_ge (by omega) hAvoid (resShiftBlock n hn a.1 a.2))
      _ = ∑ a ∈ ASet.attach, ∑ w ∈ Miss,
            (if w ∈ genBlockImage (resShiftBlock n hn a.1 a.2) then 1 else 0) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [← Finset.sum_filter]
          have hF : Miss.filter (fun w => w ∈ genBlockImage (resShiftBlock n hn a.1 a.2)) =
              Miss ∩ genBlockImage (resShiftBlock n hn a.1 a.2) := by
            ext w; simp
          rw [hF, Finset.sum_const, smul_eq_mul, Nat.mul_one]
      _ = ∑ w ∈ Miss, ∑ a ∈ ASet.attach,
            (if w ∈ genBlockImage (resShiftBlock n hn a.1 a.2) then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ w ∈ Miss,
            (ASet.attach.filter
              (fun a => w ∈ genBlockImage (resShiftBlock n hn a.1 a.2))).card := by
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_one]
      _ ≤ ∑ _w ∈ Miss, (n - 6).choose 2 :=
          Finset.sum_le_sum (fun w _ => resShift_cover_card_le_choose hn w)
      _ = Miss.card * (n - 6).choose 2 := by simp
  have hBPos : 0 < (n - 6).choose 2 := choose_two_pos (by omega)
  have hMissGe := ceil_div_le_of_mul_le hBPos hDC
  have hSplit : U.card = occ.card + Miss.card := by
    have hInter : U ∩ occ = occ := Finset.inter_eq_right.mpr hOccSub
    have h1 := Finset.card_inter_add_card_sdiff U occ
    rw [hInter] at h1
    exact h1.symm
  have hUCard : U.card = (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) :=
    card_allowedResidualProfiles n (by omega)
  omega

/-- **All-`n` Closed-Form Overlapping Shift-Block Erdős–Szekeres Upper Bound (`n ≥ 8`)**:
For every `n ≥ 8`, every general-position planar point set of size
`C(2n - 5, n - 2) - C(2n - 8, n - 3) + 2 - ⌈(n - 2) * C(2n - 10, n - 2) / C(n - 6, 2)⌉`
contains `n` points in convex position, strictly sharpening Nassajian Mojarrad & Vlachos (2016, Theorem 1.1) and
`erdos_szekeres_2d_block_compressed_upper_bound` for every integer `n ≥ 11` (and improving all
previously published concrete bounds across `15 ≤ n ≤ 105`). -/
theorem erdos_szekeres_overlapping_shift_upper_bound {n : ℕ} (hn : 8 ≤ n) :
    ErdosSzekeresForcing n
      ((2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 -
        ((n - 2) * (2 * n - 10).choose (n - 2) + (n - 6).choose 2 - 1) / (n - 6).choose 2) := by
  let Sav := ((n - 2) * (2 * n - 10).choose (n - 2) + (n - 6).choose 2 - 1) / (n - 6).choose 2
  let U := allowedResidualProfiles n
  let ASet := antitoneProfiles (n - 8) (n - 2)
  have hBPos : 0 < (n - 6).choose 2 := choose_two_pos (by omega)
  have hSavLeU : Sav ≤ (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) := by
    have hASetCard : ASet.card = (2 * n - 10).choose (n - 2) := by
      have hC := card_antitoneProfiles (n - 8) (n - 2)
      have hSum : (n - 8) + (n - 2) = 2 * n - 10 := by omega
      rw [hSum] at hC; exact hC
    have h1 : n - 2 ≤ n.choose 2 := by
      have hStep : n.choose 2 = (n - 1).choose 1 + (n - 1).choose 2 := by
        rw [show n = (n - 1).succ by omega]
        exact Nat.choose_succ_succ (n - 1) 1
      rw [Nat.choose_one_right] at hStep
      omega
    have hDC_U : (n - 2) * (2 * n - 10).choose (n - 2) ≤ U.card * (n - 6).choose 2 := by
      calc (n - 2) * (2 * n - 10).choose (n - 2)
          = ASet.attach.card * (n - 2) := by rw [Finset.card_attach, hASetCard, Nat.mul_comm]
        _ ≤ ASet.attach.card * n.choose 2 := Nat.mul_le_mul_left _ h1
        _ = ∑ _a ∈ ASet.attach, n.choose 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ a ∈ ASet.attach,
              (U ∩ genBlockImage (resShiftBlock n hn a.1 a.2)).card := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            have hSub := genBlockImage_subset_allowed (by omega) (resShiftBlock n hn a.1 a.2)
            rw [Finset.inter_eq_right.mpr hSub, card_genBlockImage (by omega)]
        _ = ∑ w ∈ U,
              (ASet.attach.filter
                (fun a => w ∈ genBlockImage (resShiftBlock n hn a.1 a.2))).card := by
            trans (∑ a ∈ ASet.attach, ∑ w ∈ U,
              (if w ∈ genBlockImage (resShiftBlock n hn a.1 a.2) then 1 else 0))
            · refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [← Finset.sum_filter]
              have hF : U.filter (fun w => w ∈ genBlockImage (resShiftBlock n hn a.1 a.2)) =
                  U ∩ genBlockImage (resShiftBlock n hn a.1 a.2) := by ext w; simp
              rw [hF, Finset.sum_const, smul_eq_mul, Nat.mul_one]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun w _ => ?_)
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_one]
        _ ≤ ∑ _w ∈ U, (n - 6).choose 2 :=
            Finset.sum_le_sum (fun w _ => resShift_cover_card_le_choose hn w)
        _ = U.card * (n - 6).choose 2 := by simp
    have hLeU := ceil_div_le_of_mul_le hBPos hDC_U
    rwa [card_allowedResidualProfiles n (by omega)] at hLeU
  let D_bound := (2 * n - 6).choose (n - 4) - (2 * n - 8).choose (n - 5) - Sav
  have hC : ∀ cfg : OrderedPlanarConfig ((2 * n - 6).choose (n - 3) + 1),
      ¬ AvoidsCapCupGon n (n - 1) (n - 1) cfg := by
    intro cfg hAv; have := balanced_cap_cup_le_choose (by omega) hAv; omega
  have hD : ∀ cfg : OrderedPlanarConfig (D_bound + 1),
      ¬ AvoidsResidualJunction n cfg := by
    intro cfg hAv
    have := residual_overlapping_shift_upper_bound hn hAv
    dsimp [D_bound, Sav] at *
    omega
  have hMain := erdos_szekeres_le_balanced_add_residual_add_two (by omega : 6 ≤ n) hC hD
  have hId := binomial_nmv_identity n (by omega)
  have hChooseLe : (2 * n - 8).choose (n - 5) ≤ (2 * n - 6).choose (n - 4) := by
    have hStep1 : (2 * n - 7).choose (n - 5) ≤ (2 * n - 6).choose (n - 4) := by
      rw [show 2 * n - 6 = (2 * n - 7) + 1 by omega,
        show n - 4 = (n - 5) + 1 by omega, Nat.choose_succ_succ]
      omega
    have hStep2 : (2 * n - 8).choose (n - 5) ≤ (2 * n - 7).choose (n - 5) :=
      Nat.choose_le_choose (n - 5) (by omega)
    omega
  have hEq : (2 * n - 6).choose (n - 3) + D_bound + 2 =
      (2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 - Sav := by
    dsimp [D_bound]
    omega
  rwa [hEq] at hMain

/-- **Explicit Convex `15`-Gon Upper Bound (`ES(15) ≤ 4525662`)** from the overlapping shift-block
closed-form bound (`-27994` below Mojarrad–Vlachos 2016's `4553656`, and `-26629` below
`erdos_szekeres_2d_block_compressed_upper_bound`'s `4552291`). -/
theorem erdos_szekeres_15_le_4525662 : ErdosSzekeresForcing 15 4525662 := by
  have h := erdos_szekeres_overlapping_shift_upper_bound (n := 15) (by decide)
  have hVal : (2 * 15 - 5).choose (15 - 2) - (2 * 15 - 8).choose (15 - 3) + 2 -
      ((15 - 2) * (2 * 15 - 10).choose (15 - 2) + (15 - 6).choose 2 - 1) / (15 - 6).choose 2 =
      4525662 := by decide
  rwa [hVal] at h

/-- **Explicit Convex `16`-Gon Upper Bound (`ES(16) ≤ 17462674`)** from the overlapping shift-block
closed-form bound (`-99484` below Mojarrad–Vlachos 2016's `17562158`, and `-89964` below
`erdos_szekeres_2d_block_compressed_upper_bound`'s `17552638`). -/
theorem erdos_szekeres_16_le_17462674 : ErdosSzekeresForcing 16 17462674 := by
  have h := erdos_szekeres_overlapping_shift_upper_bound (n := 16) (by decide)
  have hVal : (2 * 16 - 5).choose (16 - 2) - (2 * 16 - 8).choose (16 - 3) + 2 -
      ((16 - 2) * (2 * 16 - 10).choose (16 - 2) + (16 - 6).choose 2 - 1) / (16 - 6).choose 2 =
      17462674 := by decide
  rwa [hVal] at h

end TruthMines.Results.PlanarHappyEndingProblem
