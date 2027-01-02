module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.BoundaryGraph
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.CornerCircularity
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Filter Matrix Set Topology
open scoped Classical ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-! ## Section 6: Sign Propagation and Complete `RodChainData S` -/

/-- Backward sign-propagation along a finite chain of `n` circularized corner charts:
fixes the outer rod vector to `v_outer` and aligns adjacent charts on the nose by applying
`AxisCornerBochnerChart.negRight` at each step. -/
private theorem align_rod_chain {S : SmoothVacuumBlackHoleExterior} :
    ∀ (n : ℕ) (v_start v_outer : ℤ × ℤ) (_ : PrimitiveLatticeVec v_start) (_ : PrimitiveLatticeVec v_outer)
      (cor : Fin n → S.M) (wL wR : Fin n → ℤ × ℤ)
      (_ : ∀ i : Fin n, AxisCornerBochnerChart S (cor i) (wL i) (wR i))
      (_ : ∀ i : Fin n, ∀ h : i.1 + 1 < n,
        wR i = wL ⟨i.1 + 1, h⟩ ∨ wR i = (-(wL ⟨i.1 + 1, h⟩).1, -(wL ⟨i.1 + 1, h⟩).2))
      (_ : n = 0 → v_start = v_outer ∨ v_start = (-v_outer.1, -v_outer.2))
      (_ : ∀ h : 0 < n, wR ⟨n - 1, by omega⟩ = v_outer ∨ wR ⟨n - 1, by omega⟩ = (-v_outer.1, -v_outer.2))
      (_ : ∀ h : 0 < n, v_start = wL ⟨0, h⟩ ∨ v_start = (-(wL ⟨0, h⟩).1, -(wL ⟨0, h⟩).2)),
    ∃ (rod : Fin (n + 1) → ℤ × ℤ),
      (∀ i, PrimitiveLatticeVec (rod i)) ∧
      rod (Fin.last n) = v_outer ∧
      (rod 0 = v_start ∨ rod 0 = (-v_start.1, -v_start.2)) ∧
      Nonempty (∀ i : Fin n, AxisCornerBochnerChart S (cor i) (rod i.castSucc) (rod i.succ)) := by
  intro n
  induction n with
  | zero =>
    intro v_start v_outer _ hv_outer _ _ _ _ _ h0 _ _
    refine ⟨fun _ => v_outer, fun _ => hv_outer, rfl, ?_, ⟨fun i => Fin.elim0 i⟩⟩
    rcases h0 rfl with h | h
    · exact Or.inl h.symm
    · right; rcases v_start with ⟨a, b⟩; rcases v_outer with ⟨c, d⟩
      simp only [Prod.mk.injEq] at h ⊢; omega
  | succ m ih =>
    intro v_start v_outer hv_start hv_outer cor wL wR ch hstep _ hlast hfirst
    let C_last_raw := ch (Fin.last m)
    have hlast_pm : wR (Fin.last m) = v_outer ∨ wR (Fin.last m) = (-v_outer.1, -v_outer.2) :=
      hlast (Nat.succ_pos m)
    have hC_last : Nonempty (AxisCornerBochnerChart S (cor (Fin.last m)) (wL (Fin.last m)) v_outer) := by
      rcases hlast_pm with h | h
      · exact ⟨h ▸ C_last_raw⟩
      · refine ⟨?_⟩
        have hneg : (-(wR (Fin.last m)).1, -(wR (Fin.last m)).2) = v_outer := by
          rcases v_outer with ⟨a, b⟩; rw [h]; simp
        exact hneg ▸ AxisCornerBochnerChart.negRight C_last_raw
    rcases hC_last with ⟨C_last⟩
    -- Recurse on the first `m` corners with outer target `wL (Fin.last m)`!
    have hm0 : m = 0 → v_start = wL (Fin.last m) ∨ v_start = (-(wL (Fin.last m)).1, -(wL (Fin.last m)).2) := by
      intro hm; subst hm; exact hfirst (Nat.succ_pos 0)
    have hmlast : ∀ h : 0 < m, wR (⟨m - 1, by omega⟩ : Fin m).castSucc = wL (Fin.last m) ∨
        wR (⟨m - 1, by omega⟩ : Fin m).castSucc = (-(wL (Fin.last m)).1, -(wL (Fin.last m)).2) := fun h => by
      have hs := hstep ⟨m - 1, by omega⟩ (by dsimp; omega)
      have heq : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rwa [heq] at hs
    have hmfirst : ∀ h : 0 < m, v_start = wL (⟨0, h⟩ : Fin m).castSucc ∨
        v_start = (-(wL (⟨0, h⟩ : Fin m).castSucc).1, -(wL (⟨0, h⟩ : Fin m).castSucc).2) := fun _ =>
      hfirst (Nat.succ_pos m)
    obtain ⟨rod_prev, hprim_prev, hlast_prev, hfirst_prev, ⟨ch_prev⟩⟩ :=
      ih v_start (wL (Fin.last m)) hv_start C_last.vL_prim
        (fun i => cor i.castSucc) (fun i => wL i.castSucc) (fun i => wR i.castSucc)
        (fun i => ch i.castSucc)
        (fun i hi => hstep i.castSucc (by dsimp [Fin.castSucc]; omega)) hm0 hmlast hmfirst
    let rod : Fin (m + 2) → ℤ × ℤ := Fin.lastCases v_outer rod_prev
    have hrod_cast : ∀ i : Fin (m + 1), rod i.castSucc = rod_prev i := fun i => by simp [rod]
    have hrod_last : rod (Fin.last (m + 1)) = v_outer := by simp [rod]
    have hrod_0 : rod 0 = rod_prev 0 := by
      have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [h0]; exact hrod_cast 0
    refine ⟨rod, fun i => Fin.lastCases (motive := fun i => PrimitiveLatticeVec (rod i))
        (hrod_last ▸ hv_outer) (fun j => hrod_cast j ▸ hprim_prev j) i,
      hrod_last, by rwa [hrod_0], ⟨fun i => ?_⟩⟩
    refine Fin.lastCases (motive := fun i => AxisCornerBochnerChart S (cor i) (rod i.castSucc) (rod i.succ))
      ?_ (fun j => ?_) i
    · have hc1 : rod (Fin.last m).castSucc = wL (Fin.last m) := (hrod_cast (Fin.last m)).trans hlast_prev
      have hc2 : rod (Fin.last m).succ = v_outer := hrod_last
      exact hc1 ▸ hc2 ▸ C_last
    · have hc1 : rod j.castSucc.castSucc = rod_prev j.castSucc := hrod_cast j.castSucc
      have hc2 : rod j.castSucc.succ = rod_prev j.succ := by
        have h : j.castSucc.succ = j.succ.castSucc := rfl
        rw [h]; exact hrod_cast j.succ
      exact hc1 ▸ hc2 ▸ ch_prev j

/-- Complete horizon, rod-chain, axis-corner, and open-axis package feeding `OrbitManifoldData S`. -/
structure RodChainData (S : SmoothVacuumBlackHoleExterior) where
  vL_hor : ℤ × ℤ
  vR_hor : ℤ × ℤ
  vL_hor_prim : PrimitiveLatticeVec vL_hor
  vR_hor_prim : PrimitiveLatticeVec vR_hor
  horizonHomeoRaw : S.H ≃ₜ TorusGluedSpace vL_hor vR_hor
  horizonHomeoRaw_equiv : ∀ (θ₁ θ₂ : ℝ) (q : S.H),
    S.horizonEmb (horizonHomeoRaw.symm
      (torusGluedAct vL_hor vR_hor θ₁ θ₂ (horizonHomeoRaw q))) =
    S.axialFlow θ₁ θ₂ (S.horizonEmb q)
  horizonMeridian : HorizonMeridianData S vL_hor vR_hor
  nLeft : ℕ
  nRight : ℕ
  rodLeft : Fin (nLeft + 1) → ℤ × ℤ
  rodRight : Fin (nRight + 1) → ℤ × ℤ
  rodLeft_zero : rodLeft 0 = vL_hor
  rodRight_zero : rodRight 0 = vR_hor
  rodLeft_outer : rodLeft (Fin.last nLeft) = (0, 1)
  rodRight_outer : rodRight (Fin.last nRight) = (1, 0)
  rodLeft_prim : ∀ i, PrimitiveLatticeVec (rodLeft i)
  rodRight_prim : ∀ j, PrimitiveLatticeVec (rodRight j)
  rodLeft_unimod : ∀ i : Fin nLeft, VacuumLens.index (rodLeft i.castSucc) (rodLeft i.succ) = 1
  rodRight_unimod : ∀ j : Fin nRight, VacuumLens.index (rodRight j.castSucc) (rodRight j.succ) = 1
  cornerLeft : Fin nLeft → S.M
  cornerRight : Fin nRight → S.M
  cornerLeft_mem : ∀ i, cornerLeft i ∈ axisCorners S
  cornerRight_mem : ∀ j, cornerRight j ∈ axisCorners S
  cornerLeft_inj : Function.Injective cornerLeft
  cornerRight_inj : Function.Injective cornerRight
  corners_disjoint : ∀ i j, cornerLeft i ≠ cornerRight j
  corners_cover : ∀ p ∈ axisCorners S,
    (∃ i : Fin nLeft, cornerLeft i = p) ∨ (∃ j : Fin nRight, cornerRight j = p)
  cornerLeftChart : ∀ i : Fin nLeft,
    AxisCornerBochnerChart S (cornerLeft i) (rodLeft i.castSucc) (rodLeft i.succ)
  cornerRightChart : ∀ j : Fin nRight,
    AxisCornerBochnerChart S (cornerRight j) (rodRight j.castSucc) (rodRight j.succ)
  openAxisCharts : ∀ p ∈ S.slice ∩ S.exterior, p ∉ regularExterior S → p ∉ axisCorners S →
    ∃ v : ℤ × ℤ, Nonempty (OpenAxisBochnerChart S p v)

/-- Unconditional existence of `RodChainData S` for every `S : SmoothVacuumBlackHoleExterior`. -/
theorem rodChainData_exists (S : SmoothVacuumBlackHoleExterior) : Nonempty (RodChainData S) := by
  classical
  -- Step 1: Raw horizon meridian & raw corner charts at the finite set `F_cor` of axis corners
  obtain ⟨vL_raw, vR_raw, hvL_raw, hvR_raw, ⟨hm_raw⟩⟩ := exists_horizonMeridianRaw S
  let F_cor : Finset S.M := (axisCorners_finite S).toFinset
  have hF_eq : (F_cor : Set S.M) = axisCorners S := (axisCorners_finite S).coe_toFinset
  have hex_qc : ∀ c : {p : S.M // p ∈ F_cor}, ∃ q : S.SliceInt, S.sliceMarking.map q = c.1 := fun c => by
    have hc : c.1 ∈ axisCorners S := hF_eq ▸ c.2
    have hmem : c.1 ∈ Set.range S.sliceMarking.map := by
      rw [S.sliceMarking_range]; exact axisCorners_subset_exterior S hc
    exact hmem
  choose q_c hq_c using hex_qc
  have hex_Cc : ∀ c : {p : S.M // p ∈ F_cor},
      ∃ vL vR : ℤ × ℤ, Nonempty (RawAxisCornerChart S (q_c c) vL vR) := fun c =>
    rawAxisCornerChart_exists S (by rw [hq_c c]; exact hF_eq ▸ c.2)
  choose vL_c vR_c hCc_ne using hex_Cc
  let C_c : ∀ c, RawAxisCornerChart S (q_c c) (vL_c c) (vR_c c) := fun c => Classical.choice (hCc_ne c)
  -- Step 2: Build `StubSystem` and linearize all stubs via `dihedral_single_chain`
  obtain ⟨st, hdirHL, hdirHR, hdirE01, hdirE10, hdirCL, hdirCR⟩ :=
    exists_stubSystem S F_cor hF_eq hvL_raw hvR_raw hm_raw q_c hq_c vL_c vR_c C_c
  obtain ⟨L, hL1, e, he0, heL, hep, hef⟩ :=
    dihedral_single_chain st.partner stubFlip (.end01 : StubIdx F_cor) (.end10 : StubIdx F_cor)
      (by intro h; cases h) st.partner_invol st.partner_ne stubFlip_invol stubFlip_eq_self_iff
      (fun k hk seq hinj hno hp hf => st.no_alternating_cycle hk seq hinj hno hp hf)
  -- Locate the unique index `k_H < L - 1` where the flip-edge `{e (2L - 1 - k), e (k + 1)}` is `{horLeft, horRight}`!
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL1' : L = 1 := by omega
    have hcard : Fintype.card (StubIdx F_cor) = 2 * L := by
      rw [← Fintype.card_fin (2 * L)]; exact (Fintype.card_congr e).symm
    have hge4 : 4 ≤ Fintype.card (StubIdx F_cor) := by
      let f4 : Fin 4 → StubIdx F_cor := ![.horLeft, .horRight, .end01, .end10]
      have hinj4 : Function.Injective f4 := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [f4] at hij ⊢
      simpa using Fintype.card_le_of_injective f4 hinj4
    omega
  -- Every flip-edge `k : Fin (L - 1)` pairs `e (2L - 1 - k)` (coming from `e 0 = end01`) with `e (k + 1)` (going to `e L = end10`)!
  let idxH := e.symm .horLeft
  have hidxH_ne0 : idxH.1 ≠ 0 := fun h0 => by
    have : e idxH = e ⟨0, by omega⟩ := congrArg e (Fin.ext h0)
    rw [e.apply_symm_apply, he0] at this; cases this
  have hidxH_neL : idxH.1 ≠ L := fun hL' => by
    have : e idxH = e ⟨L, by omega⟩ := congrArg e (Fin.ext hL')
    rw [e.apply_symm_apply, heL] at this; cases this
  -- Normalize `k_H : Fin (L - 1)` and `horReversed : Bool` so that:
  -- `{e (2L - 1 - k_H), e (k_H + 1)} = {horLeft, horRight}`!
  let k_H : ℕ := if idxH.1 < L then idxH.1 - 1 else 2 * L - 1 - idxH.1
  have hkH_lt : k_H < L - 1 := by
    dsimp only [k_H]; split_ifs <;> omega
  let horLeft_on_end01 : Bool := decide (e ⟨2 * L - 1 - k_H, by omega⟩ = .horLeft)
  have hhor_edge :
      (horLeft_on_end01 = true ∧ e ⟨2 * L - 1 - k_H, by omega⟩ = .horLeft ∧ e ⟨k_H + 1, by omega⟩ = .horRight) ∨
      (horLeft_on_end01 = false ∧ e ⟨2 * L - 1 - k_H, by omega⟩ = .horRight ∧ e ⟨k_H + 1, by omega⟩ = .horLeft) := by
    have hfH := hef ⟨k_H, hkH_lt⟩
    by_cases hlt : idxH.1 < L
    · have hk1 : k_H + 1 = idxH.1 := by simp only [k_H, hlt, ↓reduceIte]; omega
      have hR : e ⟨k_H + 1, by omega⟩ = .horLeft := by
        have : (⟨k_H + 1, by omega⟩ : Fin (2 * L)) = idxH := Fin.ext hk1
        rw [this, e.apply_symm_apply]
      have hL_eq : e ⟨2 * L - 1 - k_H, by omega⟩ = .horRight := by
        have h := congrArg stubFlip hfH
        rw [stubFlip_invol, hR] at h; exact h
      right
      refine ⟨by dsimp only [horLeft_on_end01]; rw [hL_eq]; simp, hL_eq, hR⟩
    · have hk2 : 2 * L - 1 - k_H = idxH.1 := by simp only [k_H, hlt, ↓reduceIte]; omega
      have hL_eq : e ⟨2 * L - 1 - k_H, by omega⟩ = .horLeft := by
        have : (⟨2 * L - 1 - k_H, by omega⟩ : Fin (2 * L)) = idxH := Fin.ext hk2
        rw [this, e.apply_symm_apply]
      have hR : e ⟨k_H + 1, by omega⟩ = .horRight := by
        rw [← hfH, hL_eq]; rfl
      left
      refine ⟨by dsimp only [horLeft_on_end01]; rw [hL_eq]; simp, hL_eq, hR⟩
  -- Every index `k : Fin (L - 1)` with `k ≠ k_H` gives a corner `(c, b_in)` where `e (k + 1) = corner c b_in`!
  have hcor_at : ∀ k : ℕ, (hk : k < L - 1) → k ≠ k_H →
      ∃ (c : {p : S.M // p ∈ F_cor}) (b_out : Bool),
        e ⟨2 * L - 1 - k, by omega⟩ = .corner c b_out ∧
        e ⟨k + 1, by omega⟩ = .corner c (!b_out) := by
    intro k hk hne
    have hnot_e01 : e ⟨2 * L - 1 - k, by omega⟩ ≠ .end01 := fun h => by
      have := e.injective (h.trans he0.symm); simp only [Fin.mk.injEq] at this; omega
    have hnot_e10 : e ⟨2 * L - 1 - k, by omega⟩ ≠ .end10 := fun h => by
      have := e.injective (h.trans heL.symm); simp only [Fin.mk.injEq] at this; omega
    have hnot_hL : e ⟨2 * L - 1 - k, by omega⟩ ≠ .horLeft := fun h => by
      rcases hhor_edge with ⟨_, h1, _⟩ | ⟨_, _, h2⟩
      · have := e.injective (h.trans h1.symm); simp only [Fin.mk.injEq] at this; omega
      · have := e.injective (h.trans h2.symm); simp only [Fin.mk.injEq] at this; omega
    have hnot_hR : e ⟨2 * L - 1 - k, by omega⟩ ≠ .horRight := fun h => by
      rcases hhor_edge with ⟨_, _, h2⟩ | ⟨_, h1, _⟩
      · have := e.injective (h.trans h2.symm); simp only [Fin.mk.injEq] at this; omega
      · have := e.injective (h.trans h1.symm); simp only [Fin.mk.injEq] at this; omega
    cases hval : e ⟨2 * L - 1 - k, by omega⟩ with
    | horLeft => exact absurd hval hnot_hL
    | horRight => exact absurd hval hnot_hR
    | end01 => exact absurd hval hnot_e01
    | end10 => exact absurd hval hnot_e10
    | corner c b_out =>
      refine ⟨c, b_out, rfl, ?_⟩
      rw [← hef ⟨k, hk⟩, hval]; rfl
  -- Step 3: Left chain (`nLeft = k_H`, walking from `k_H - 1` down to `0` toward `end01`)
  -- and Right chain (`nRight = L - 2 - k_H`, walking from `k_H + 1` up to `L - 2` toward `end10`)!
  let nLeft : ℕ := k_H
  let nRight : ℕ := L - 2 - k_H
  have hnL_eq : nLeft = k_H := rfl
  have hnR_eq : nRight = L - 2 - k_H := rfl
  -- For `i : Fin nLeft`, let `kL i := nLeft - 1 - i.1` (so `i = 0` is nearest horizon `k_H - 1`, `i = nLeft - 1` is nearest `end01` at `k = 0`!).
  -- Entering from horizon side is `e (kL i + 1)` (`!b_out`); exiting toward `end01` is `e (2L - 1 - kL i)` (`b_out`)!
  have hL_ex : ∀ i : Fin nLeft, ∃ (c : {p : S.M // p ∈ F_cor}) (b_out : Bool),
      e ⟨2 * L - 1 - (nLeft - 1 - i.1), by omega⟩ = .corner c b_out ∧
      e ⟨(nLeft - 1 - i.1) + 1, by omega⟩ = .corner c (!b_out) := fun i =>
    hcor_at (nLeft - 1 - i.1) (by omega) (by omega)
  choose cL bL_out hcL_out hcL_in using hL_ex
  -- For `j : Fin nRight`, let `kR j := k_H + 1 + j.1` (so `j = 0` is nearest horizon `k_H + 1`, `j = nRight - 1` is nearest `end10` at `k = L - 2`!).
  -- Entering from horizon side is `e (2L - 1 - kR j)` (`b_out`); exiting toward `end10` is `e (kR j + 1)` (`!b_out`)!
  have hR_ex : ∀ j : Fin nRight, ∃ (c : {p : S.M // p ∈ F_cor}) (b_in : Bool),
      e ⟨2 * L - 1 - (k_H + 1 + j.1), by omega⟩ = .corner c b_in ∧
      e ⟨(k_H + 1 + j.1) + 1, by omega⟩ = .corner c (!b_in) := fun j =>
    hcor_at (k_H + 1 + j.1) (by omega) (by omega)
  choose cR bR_in hcR_in hcR_out using hR_ex
  -- Orient circularized Bochner charts at each corner so `vL` = horizon-facing stub, `vR` = end-facing stub!
  let orientCornerChart : ∀ (c : {p : S.M // p ∈ F_cor}) (b_hor : Bool),
      AxisCornerBochnerChart S c.1 (st.dir (.corner c b_hor)) (st.dir (.corner c (!b_hor))) := fun c b_hor => by
    have hbase : AxisCornerBochnerChart S c.1 (vL_c c) (vR_c c) :=
      hq_c c ▸ (C_c c).toAxisCornerBochnerChart
    cases b_hor
    · exact hdirCL c ▸ hdirCR c ▸ hbase
    · exact hdirCR c ▸ hdirCL c ▸ AxisCornerBochnerChart.swap hbase
  -- Align left chain (from `vL_start := st.dir (e (2L - 1 - k_H))` to `(0, 1)`)!
  let vL_start : ℤ × ℤ := st.dir (e ⟨2 * L - 1 - k_H, by omega⟩)
  let vR_start : ℤ × ℤ := st.dir (e ⟨k_H + 1, by omega⟩)
  have hpartner_idx : ∀ m : ℕ, (hm : m < L) →
      st.dir (e ⟨m, by omega⟩) = st.dir (e ⟨2 * L - 1 - m, by omega⟩) ∨
      st.dir (e ⟨m, by omega⟩) = (-(st.dir (e ⟨2 * L - 1 - m, by omega⟩)).1, -(st.dir (e ⟨2 * L - 1 - m, by omega⟩)).2) := by
    intro m hm
    have h := st.partner_dir_eq_pm (e ⟨m, by omega⟩)
    rwa [hep ⟨m, by omega⟩] at h
  have hsym_pm : ∀ u v : ℤ × ℤ, (u = v ∨ u = (-v.1, -v.2)) → (v = u ∨ v = (-u.1, -u.2)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ (h | h)
    · exact Or.inl h.symm
    · right; simp only [Prod.mk.injEq] at h ⊢; omega
  obtain ⟨rodLeft, hrodL_prim, hrodL_outer, hrodL_first_pm, ⟨chLeft⟩⟩ :=
    align_rod_chain nLeft vL_start (0, 1) (st.dir_prim _) (by show Int.gcd 0 1 = 1; norm_num)
      (fun i => (cL i).1)
      (fun i => st.dir (.corner (cL i) (!bL_out i)))
      (fun i => st.dir (.corner (cL i) (bL_out i)))
      (fun i => by
        let ch := orientCornerChart (cL i) (!bL_out i)
        rw [Bool.not_not] at ch
        exact ch)
      (fun i hi => by
        rw [← hcL_out i, ← hcL_in ⟨i.1 + 1, hi⟩]
        have hm_eq : (nLeft - 1 - (i.1 + 1)) + 1 = nLeft - 1 - i.1 := by omega
        have hidx : (⟨(nLeft - 1 - (i.1 + 1)) + 1, by omega⟩ : Fin (2 * L)) = ⟨nLeft - 1 - i.1, by omega⟩ :=
          Fin.ext hm_eq
        rw [hidx]
        exact hsym_pm _ _ (hpartner_idx (nLeft - 1 - i.1) (by omega)))
      (fun h0 => by
        dsimp only [vL_start]
        have hidx : (⟨2 * L - 1 - k_H, by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - 0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
        have hp0 := hsym_pm _ _ (hpartner_idx 0 (by omega))
        rw [he0, hdirE01] at hp0
        exact hp0)
      (fun hpos => by
        rw [← hcL_out ⟨nLeft - 1, by omega⟩]
        have hidx : (⟨2 * L - 1 - (nLeft - 1 - (nLeft - 1)), by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - 0, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
        have hp0 := hsym_pm _ _ (hpartner_idx 0 (by omega))
        rw [he0, hdirE01] at hp0
        exact hp0)
      (fun hpos => by
        dsimp only [vL_start]; rw [← hcL_in ⟨0, hpos⟩]
        have hidx : (⟨(nLeft - 1 - 0) + 1, by omega⟩ : Fin (2 * L)) = ⟨k_H, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
        exact hsym_pm _ _ (hpartner_idx k_H (by omega)))
  -- Align right chain (from `vR_start := st.dir (e (k_H + 1))` to `(1, 0)`)!
  obtain ⟨rodRight, hrodR_prim, hrodR_outer, hrodR_first_pm, ⟨chRight⟩⟩ :=
    align_rod_chain nRight vR_start (1, 0) (st.dir_prim _) (by show Int.gcd 1 0 = 1; norm_num)
      (fun j => (cR j).1)
      (fun j => st.dir (.corner (cR j) (bR_in j)))
      (fun j => st.dir (.corner (cR j) (!bR_in j)))
      (fun j => orientCornerChart (cR j) (bR_in j))
      (fun j hj => by
        rw [← hcR_out j, ← hcR_in ⟨j.1 + 1, hj⟩]
        have hidx : (⟨2 * L - 1 - (k_H + 1 + (j.1 + 1)), by omega⟩ : Fin (2 * L)) =
            ⟨2 * L - 1 - ((k_H + 1 + j.1) + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
        exact hpartner_idx ((k_H + 1 + j.1) + 1) (by omega))
      (fun h0 => by
        dsimp only [vR_start]
        have hidx : (⟨k_H + 1, by omega⟩ : Fin (2 * L)) = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hLidx : (⟨L, by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - (L - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]
        have hpL := hpartner_idx (L - 1) (by omega)
        rw [← hLidx, heL, hdirE10] at hpL
        exact hpL)
      (fun hpos => by
        rw [← hcR_out ⟨nRight - 1, by omega⟩]
        have h1 : (k_H + 1 + (nRight - 1)) + 1 = L - 1 := by omega
        have hidx1 : (⟨(k_H + 1 + (nRight - 1)) + 1, by omega⟩ : Fin (2 * L)) = ⟨L - 1, by omega⟩ := Fin.ext h1
        have hLidx : (⟨L, by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - (L - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx1]
        have hpL := hpartner_idx (L - 1) (by omega)
        rw [← hLidx, heL, hdirE10] at hpL
        exact hpL)
      (fun hpos => by
        dsimp only [vR_start]; rw [← hcR_in ⟨0, hpos⟩]
        have hidx : (⟨2 * L - 1 - (k_H + 1 + 0), by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - (k_H + 1), by omega⟩ :=
          Fin.ext (by simp)
        rw [hidx]
        exact hpartner_idx (k_H + 1) (by omega))
  -- Step 4: Orient the horizon meridian so `vL_hor = rodLeft 0` and `vR_hor = rodRight 0`!
  have hhm_aligned : Nonempty (HorizonMeridianData S (rodLeft 0) (rodRight 0)) := by
    have hhm_dir : Nonempty (HorizonMeridianData S vL_start vR_start) := by
      rcases hhor_edge with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
      · have hv1 : vL_start = vL_raw := by dsimp only [vL_start]; rw [h1, hdirHL]
        have hv2 : vR_start = vR_raw := by dsimp only [vR_start]; rw [h2, hdirHR]
        exact ⟨hv1 ▸ hv2 ▸ hm_raw⟩
      · have hv1 : vL_start = vR_raw := by dsimp only [vL_start]; rw [h1, hdirHR]
        have hv2 : vR_start = vL_raw := by dsimp only [vR_start]; rw [h2, hdirHL]
        exact ⟨hv1 ▸ hv2 ▸ HorizonMeridianData.reverse hm_raw⟩
    rcases hhm_dir with ⟨hm1⟩
    have hhm2 : Nonempty (HorizonMeridianData S (rodLeft 0) vR_start) := by
      rcases hrodL_first_pm with h | h
      · exact ⟨h ▸ hm1⟩
      · exact ⟨h ▸ HorizonMeridianData.negLeft hm1⟩
    rcases hhm2 with ⟨hm2⟩
    rcases hrodR_first_pm with h | h
    · exact ⟨h ▸ hm2⟩
    · exact ⟨h ▸ HorizonMeridianData.negRight hm2⟩
  rcases hhm_aligned with ⟨hm_final⟩
  obtain ⟨e_hor, he_hor_eq⟩ := horizonHomeo_of_meridian (hrodL_prim 0) (hrodR_prim 0) hm_final
  -- Step 5: Verify injectivity, disjointness, and coverage of `cornerLeft` & `cornerRight`!
  have hc_unique : ∀ (k₁ k₂ : ℕ) (hk1 : k₁ < L - 1) (hk2 : k₂ < L - 1) (c : {p : S.M // p ∈ F_cor}) (b₁ b₂ : Bool),
      e ⟨2 * L - 1 - k₁, by omega⟩ = .corner c b₁ →
      e ⟨k₁ + 1, by omega⟩ = .corner c (!b₁) →
      e ⟨2 * L - 1 - k₂, by omega⟩ = .corner c b₂ →
      e ⟨k₂ + 1, by omega⟩ = .corner c (!b₂) → k₁ = k₂ := by
    intro k₁ k₂ hk1 hk2 c b₁ b₂ h1a h1b h2a h2b
    by_cases hb : b₁ = b₂
    · subst hb
      have := e.injective (h1a.trans h2a.symm); simp only [Fin.mk.injEq] at this; omega
    · have hnotb : (!b₁) = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
      rw [← hnotb] at h2a
      have := e.injective (h1b.trans h2a.symm); simp only [Fin.mk.injEq] at this; omega
  have hcorL_inj : Function.Injective (fun i : Fin nLeft => (cL i).1) := fun i₁ i₂ h => by
    have hsub : cL i₁ = cL i₂ := Subtype.ext h
    have hk := hc_unique (nLeft - 1 - i₁.1) (nLeft - 1 - i₂.1) (by omega) (by omega) (cL i₁)
      (bL_out i₁) (bL_out i₂) (hcL_out i₁) (hcL_in i₁) (hsub ▸ hcL_out i₂) (hsub ▸ hcL_in i₂)
    exact Fin.ext (by omega)
  have hcorR_inj : Function.Injective (fun j : Fin nRight => (cR j).1) := fun j₁ j₂ h => by
    have hsub : cR j₁ = cR j₂ := Subtype.ext h
    have hk := hc_unique (k_H + 1 + j₁.1) (k_H + 1 + j₂.1) (by omega) (by omega) (cR j₁)
      (bR_in j₁) (bR_in j₂) (hcR_in j₁) (hcR_out j₁) (hsub ▸ hcR_in j₂) (hsub ▸ hcR_out j₂)
    exact Fin.ext (by omega)
  have hcor_disj : ∀ (i : Fin nLeft) (j : Fin nRight), (cL i).1 ≠ (cR j).1 := fun i j h => by
    have hsub : cL i = cR j := Subtype.ext h
    have hk := hc_unique (nLeft - 1 - i.1) (k_H + 1 + j.1) (by omega) (by omega) (cL i)
      (bL_out i) (bR_in j) (hcL_out i) (hcL_in i) (hsub ▸ hcR_in j) (hsub ▸ hcR_out j)
    omega
  have hcor_cover : ∀ p ∈ axisCorners S,
      (∃ i : Fin nLeft, (cL i).1 = p) ∨ (∃ j : Fin nRight, (cR j).1 = p) := by
    intro p hp
    let c : {x : S.M // x ∈ F_cor} := ⟨p, Finset.mem_coe.mp (hF_eq.symm ▸ hp)⟩
    let idx := e.symm (.corner c false)
    have hidx_ne0 : idx.1 ≠ 0 := fun h0 => by
      have : e idx = e ⟨0, by omega⟩ := congrArg e (Fin.ext h0)
      rw [e.apply_symm_apply, he0] at this; cases this
    have hidx_neL : idx.1 ≠ L := fun hL' => by
      have : e idx = e ⟨L, by omega⟩ := congrArg e (Fin.ext hL')
      rw [e.apply_symm_apply, heL] at this; cases this
    let k : ℕ := if idx.1 < L then idx.1 - 1 else 2 * L - 1 - idx.1
    have hk_lt : k < L - 1 := by dsimp only [k]; split_ifs <;> omega
    have hk_edge : (e ⟨2 * L - 1 - k, by omega⟩ = .corner c false ∧ e ⟨k + 1, by omega⟩ = .corner c true) ∨
        (e ⟨2 * L - 1 - k, by omega⟩ = .corner c true ∧ e ⟨k + 1, by omega⟩ = .corner c false) := by
      have hfk := hef ⟨k, hk_lt⟩
      by_cases hlt : idx.1 < L
      · have h1 : k + 1 = idx.1 := by simp only [k, hlt, ↓reduceIte]; omega
        have hR : e ⟨k + 1, by omega⟩ = .corner c false := by
          have : (⟨k + 1, by omega⟩ : Fin (2 * L)) = idx := Fin.ext h1
          rw [this, e.apply_symm_apply]
        have hL' : e ⟨2 * L - 1 - k, by omega⟩ = .corner c true := by
          have h := congrArg stubFlip hfk; rw [stubFlip_invol, hR] at h; exact h
        exact Or.inr ⟨hL', hR⟩
      · have h1 : 2 * L - 1 - k = idx.1 := by simp only [k, hlt, ↓reduceIte]; omega
        have hL' : e ⟨2 * L - 1 - k, by omega⟩ = .corner c false := by
          have : (⟨2 * L - 1 - k, by omega⟩ : Fin (2 * L)) = idx := Fin.ext h1
          rw [this, e.apply_symm_apply]
        have hR : e ⟨k + 1, by omega⟩ = .corner c true := by rw [← hfk, hL']; rfl
        exact Or.inl ⟨hL', hR⟩
    have hk_neH : k ≠ k_H := by
      intro hk_eq
      have hidx_eq : (⟨2 * L - 1 - k, by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - k_H, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx_eq] at hk_edge
      rcases hhor_edge with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> rcases hk_edge with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        (have h3 := h1.symm.trans h2; cases h3)
    rcases lt_or_gt_of_ne hk_neH with hlt | hgt
    · left
      let i : Fin nLeft := ⟨nLeft - 1 - k, by omega⟩
      refine ⟨i, ?_⟩
      have hki : nLeft - 1 - i.1 = k := by dsimp only [i]; omega
      have h1 := hcL_out i
      have hidx_eq : (⟨2 * L - 1 - (nLeft - 1 - i.1), by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - k, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx_eq] at h1
      rcases hk_edge with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        (have h3 := h1.symm.trans h2; injection h3 with hc_eq _; exact congrArg Subtype.val hc_eq)
    · right
      let j : Fin nRight := ⟨k - k_H - 1, by omega⟩
      refine ⟨j, ?_⟩
      have hkj : k_H + 1 + j.1 = k := by dsimp only [j]; omega
      have h1 := hcR_in j
      have hidx_eq : (⟨2 * L - 1 - (k_H + 1 + j.1), by omega⟩ : Fin (2 * L)) = ⟨2 * L - 1 - k, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx_eq] at h1
      rcases hk_edge with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        (have h3 := h1.symm.trans h2; injection h3 with hc_eq _; exact congrArg Subtype.val hc_eq)
  -- Step 6: Open-axis Bochner charts from `openAxisSliceChart_exists`
  have hopenAxisCharts : ∀ p ∈ S.slice ∩ S.exterior, p ∉ regularExterior S → p ∉ axisCorners S →
      ∃ v : ℤ × ℤ, Nonempty (OpenAxisBochnerChart S p v) := by
    intro p hp hnot_reg hnot_cor
    have hmem : p ∈ Set.range S.sliceMarking.map := by rw [S.sliceMarking_range]; exact hp
    rcases hmem with ⟨q₀, hq₀⟩
    obtain ⟨v, ⟨C⟩⟩ := openAxisSliceChart_exists S (q₀ := q₀)
      (fun hreg => hnot_reg (hq₀ ▸ hreg)) (by rwa [hq₀])
    exact ⟨v, ⟨hq₀ ▸ C.toOpenAxisBochnerChart⟩⟩
  exact ⟨{
    vL_hor := rodLeft 0
    vR_hor := rodRight 0
    vL_hor_prim := hrodL_prim 0
    vR_hor_prim := hrodR_prim 0
    horizonHomeoRaw := e_hor
    horizonHomeoRaw_equiv := he_hor_eq
    horizonMeridian := hm_final
    nLeft := nLeft
    nRight := nRight
    rodLeft := rodLeft
    rodRight := rodRight
    rodLeft_zero := rfl
    rodRight_zero := rfl
    rodLeft_outer := hrodL_outer
    rodRight_outer := hrodR_outer
    rodLeft_prim := hrodL_prim
    rodRight_prim := hrodR_prim
    rodLeft_unimod := fun i => (chLeft i).unimodular
    rodRight_unimod := fun j => (chRight j).unimodular
    cornerLeft := fun i => (cL i).1
    cornerRight := fun j => (cR j).1
    cornerLeft_mem := fun i => hF_eq ▸ (cL i).2
    cornerRight_mem := fun j => hF_eq ▸ (cR j).2
    cornerLeft_inj := hcorL_inj
    cornerRight_inj := hcorR_inj
    corners_disjoint := hcor_disj
    corners_cover := hcor_cover
    cornerLeftChart := chLeft
    cornerRightChart := chRight
    openAxisCharts := hopenAxisCharts }⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
