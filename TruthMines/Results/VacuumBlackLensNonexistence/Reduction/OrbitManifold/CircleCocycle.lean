module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Elementary Čech 1-Cocycles, S¹ Winding, Dipoles, and Strip Monopoles

This module provides a self-contained, Mathlib-only topological toolkit for proving:
1. Absence of finite exceptional stabilizers (`m = 1` on `S.SliceInt_reg`) in `OrbitQuotient.lean`,
   via a `ZMod m`-valued Čech 1-cocycle on a nullhomotopy grid.
2. Vanishing of `S¹`-winding along nullhomotopic loops (`s1_winding_zero_of_nullhomotopic`), used in
   `BoundaryAndRods.lean` to rule out compact `S¹` components of `∂BAll`.
3. Elementary planar `S¹`-valued surgery primitives (`gl2_path_to_std`, `dipole_map`,
   `dipole_cancel`, `strip_monopole_map`) with explicit, branch-cut-free formulas.
-/

noncomputable section

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open scoped Topology Real
open Set Filter

/-! ## Section 1: Čech 1-Cocycles on Nullhomotopy Grids -/

section CechCocycle

/-- A Čech 1-cocycle valued in an abelian group `G` on an open cover `{W i}` of `X`. -/
structure CechCocycle (X : Type*) [TopologicalSpace X] (ι : Type*) (G : Type*) [AddCommGroup G] where
  W : ι → Set X
  W_open : ∀ i, IsOpen (W i)
  W_cover : ∀ x : X, ∃ i, x ∈ W i
  g : ι → ι → X → G
  g_locConst : ∀ i j, ∀ x ∈ W i ∩ W j,
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W i ∩ W j ∧ ∀ y ∈ U, g i j y = g i j x
  g_self : ∀ i, ∀ x ∈ W i, g i i x = 0
  g_cocycle : ∀ i j k, ∀ x ∈ W i ∩ W j ∩ W k, g i j x + g j k x = g i k x

/-- A Čech 1-cocycle transition `C.g i j` is constant on any connected subset of `C.W i ∩ C.W j`. -/
theorem CechCocycle.g_const_on_connected {X ι G : Type*} [TopologicalSpace X] [AddCommGroup G]
    (C : CechCocycle X ι G) {i j : ι} {S : Set X} (hconn : IsConnected S)
    (hsub : S ⊆ C.W i ∩ C.W j) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    C.g i j y = C.g i j x := by
  let A : Set X := {z | C.g i j z = C.g i j x}
  let OA : Set X := ⋃ p : {z : X // z ∈ S ∩ A}, (C.g_locConst i j p.1 (hsub p.2.1)).choose
  have hOA_open : IsOpen OA :=
    isOpen_iUnion fun p => (C.g_locConst i j p.1 (hsub p.2.1)).choose_spec.1
  have hOA_sub : ∀ w ∈ OA, C.g i j w = C.g i j x := by
    intro w hw
    obtain ⟨p, hwp⟩ := mem_iUnion.mp hw
    have hspec := (C.g_locConst i j p.1 (hsub p.2.1)).choose_spec
    exact (hspec.2.2.2 w hwp).trans p.2.2
  let OB : Set X := ⋃ p : {z : X // z ∈ S \ A}, (C.g_locConst i j p.1 (hsub p.2.1)).choose
  have hOB_open : IsOpen OB :=
    isOpen_iUnion fun p => (C.g_locConst i j p.1 (hsub p.2.1)).choose_spec.1
  have hOB_sub : ∀ w ∈ OB, C.g i j w ≠ C.g i j x := by
    intro w hw
    obtain ⟨p, hwp⟩ := mem_iUnion.mp hw
    have hspec := (C.g_locConst i j p.1 (hsub p.2.1)).choose_spec
    rw [hspec.2.2.2 w hwp]; exact p.2.2
  have hcov : S ⊆ OA ∪ OB := by
    intro z hz
    by_cases hA : C.g i j z = C.g i j x
    · left
      have hspec := (C.g_locConst i j z (hsub hz)).choose_spec
      exact mem_iUnion.mpr ⟨⟨z, hz, hA⟩, hspec.2.1⟩
    · right
      have hspec := (C.g_locConst i j z (hsub hz)).choose_spec
      exact mem_iUnion.mpr ⟨⟨z, hz, hA⟩, hspec.2.1⟩
  have hdisj : S ∩ (OA ∩ OB) = ∅ := by
    ext w; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ hwA hwB; exact hOB_sub w hwB (hOA_sub w hwA)
  have hA_ne : (S ∩ OA).Nonempty := by
    have hspec := (C.g_locConst i j x (hsub hx)).choose_spec
    exact ⟨x, hx, mem_iUnion.mpr ⟨⟨x, hx, rfl⟩, hspec.2.1⟩⟩
  by_contra hne
  have hB_ne : (S ∩ OB).Nonempty := by
    have hspec := (C.g_locConst i j y (hsub hy)).choose_spec
    exact ⟨y, hy, mem_iUnion.mpr ⟨⟨y, hy, hne⟩, hspec.2.1⟩⟩
  have := hconn.2 OA OB hOA_open hOB_open hcov hA_ne hB_ne
  rw [hdisj] at this; exact this.ne_empty rfl

theorem CechCocycle.g_neg {X ι G : Type*} [TopologicalSpace X] [AddCommGroup G]
    (C : CechCocycle X ι G) {i j : ι} {x : X} (hi : x ∈ C.W i) (hj : x ∈ C.W j) :
    C.g j i x = -C.g i j x := by
  have h := C.g_cocycle i j i x ⟨⟨hi, hj⟩, hi⟩
  rw [C.g_self i x hi] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The `k`-th grid point `k / N` in `unitInterval = [0, 1]`. -/
def gridPt (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) : unitInterval :=
  ⟨(k : ℝ) / (N : ℝ),
    ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast hk)⟩⟩

/-- Cyclic successor on `Fin N` (`(j + 1) mod N`). -/
def finSuccMod {N : ℕ} (hN : 0 < N) (j : Fin N) : Fin N :=
  ⟨(j.1 + 1) % N, Nat.mod_lt _ hN⟩

/-- Cyclic successor is a bijection on `Fin N`. -/
def finSuccModEquiv (N : ℕ) (hN : 0 < N) : Fin N ≃ Fin N where
  toFun := finSuccMod hN
  invFun j := ⟨(j.1 + (N - 1)) % N, Nat.mod_lt _ hN⟩
  left_inv j := by
    ext
    dsimp [finSuccMod]
    rw [Nat.mod_add_mod]
    have h1 : j.1 + 1 + (N - 1) = j.1 + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  right_inv j := by
    ext
    dsimp [finSuccMod]
    rw [Nat.mod_add_mod]
    have h1 : j.1 + (N - 1) + 1 = j.1 + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

/-- Telescoping cyclic difference sum on `Fin N` is always zero. -/
theorem fin_cyclic_diff_sum_zero {G : Type*} [AddCommGroup G] {N : ℕ} (hN : 0 < N)
    (f : Fin N → G) :
    ∑ j : Fin N, (f j - f (finSuccMod hN j)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hshift : ∑ j : Fin N, f (finSuccMod hN j) = ∑ j : Fin N, f j :=
    Equiv.sum_comp (finSuccModEquiv N hN) f
  rw [hshift, sub_self]

/-- The Čech 1-cocycle sum around a closed loop `γ : Path x₀ x₀` partitioned into `N` equal
subintervals with chart assignment `c : Fin N → ι`. -/
def cechLoopSum {X ι G : Type*} [TopologicalSpace X] [AddCommGroup G]
    (C : CechCocycle X ι G) {x₀ : X} (γ : Path x₀ x₀)
    (N : ℕ) (hN : 0 < N) (c : Fin N → ι) : G :=
  ∑ j : Fin N, C.g (c j) (c (finSuccMod hN j)) (γ (gridPt N hN (j.1 + 1) j.2))

/-- A valid chart covering of `γ` on `N` equal subintervals. -/
def IsGridCover {X ι G : Type*} [TopologicalSpace X] [AddCommGroup G]
    (C : CechCocycle X ι G) {x₀ : X} (γ : Path x₀ x₀)
    (N : ℕ) (c : Fin N → ι) : Prop :=
  ∀ k : Fin N, ∀ t : unitInterval,
    (k.1 : ℝ) / N ≤ (t : ℝ) → (t : ℝ) ≤ ((k.1 : ℝ) + 1) / N → γ t ∈ C.W (c k)

theorem IsGridCover.mem_left {X ι G : Type*} [TopologicalSpace X] [AddCommGroup G]
    {C : CechCocycle X ι G} {x₀ : X} {γ : Path x₀ x₀} {N : ℕ} (hN : 0 < N) {c : Fin N → ι}
    (hcov : IsGridCover C γ N c) (k : Fin N) :
    γ (gridPt N hN k.1 k.2.le) ∈ C.W (c k) :=
  hcov k (gridPt N hN k.1 k.2.le) le_rfl (by
    dsimp only [gridPt]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N))

theorem IsGridCover.mem_right {X ι G : Type*} [TopologicalSpace X] [AddCommGroup G]
    {C : CechCocycle X ι G} {x₀ : X} {γ : Path x₀ x₀} {N : ℕ} (hN : 0 < N) {c : Fin N → ι}
    (hcov : IsGridCover C γ N c) (k : Fin N) :
    γ (gridPt N hN (k.1 + 1) k.2) ∈ C.W (c k) :=
  hcov k (gridPt N hN (k.1 + 1) k.2) (by
    dsimp only [gridPt]; push_cast
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)) (by
    dsimp only [gridPt]; push_cast; exact le_rfl)

theorem IsGridCover.mem_next {X ι G : Type*} [TopologicalSpace X] [AddCommGroup G]
    {C : CechCocycle X ι G} {x₀ : X} {γ : Path x₀ x₀} {N : ℕ} (hN : 0 < N) {c : Fin N → ι}
    (hcov : IsGridCover C γ N c) (k : Fin N) :
    γ (gridPt N hN (k.1 + 1) k.2) ∈ C.W (c (finSuccMod hN k)) := by
  by_cases hlast : k.1 + 1 < N
  · have hmod : (finSuccMod hN k).1 = k.1 + 1 := Nat.mod_eq_of_lt hlast
    have hmem := hcov.mem_left hN (finSuccMod hN k)
    have hpt : gridPt N hN (finSuccMod hN k).1 (finSuccMod hN k).2.le = gridPt N hN (k.1 + 1) k.2 := by
      ext; dsimp only [gridPt]; rw [hmod]
    rwa [hpt] at hmem
  · have hkN : k.1 + 1 = N := by omega
    have hmod : finSuccMod hN k = ⟨0, hN⟩ := by ext; dsimp [finSuccMod]; rw [hkN, Nat.mod_self]
    have hpt1 : gridPt N hN (k.1 + 1) k.2 = 1 := by
      ext; dsimp only [gridPt]; rw [hkN, div_self (Nat.cast_ne_zero.mpr hN.ne')]; rfl
    have hpt0 : gridPt N hN 0 hN.le = 0 := by ext; simp [gridPt]
    rw [hmod, hpt1, γ.target, ← γ.source, ← hpt0]
    exact hcov.mem_left hN ⟨0, hN⟩

/-- Invariance of `cechLoopSum` under both subdivision (`M = N * K`) and arbitrary chart
re-assignment `c'`. -/
theorem cechLoopSum_eq_of_refinement {X ι G : Type*} [TopologicalSpace X] [AddCommGroup G]
    (C : CechCocycle X ι G) {x₀ : X} (γ : Path x₀ x₀)
    {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (c : Fin N → ι) (hc : IsGridCover C γ N c)
    (c' : Fin (N * K) → ι) (hc' : IsGridCover C γ (N * K) c') :
    cechLoopSum C γ (N * K) (Nat.mul_pos hN hK) c' = cechLoopSum C γ N hN c := by
  let M := N * K
  have hM : 0 < M := Nat.mul_pos hN hK
  let q : Fin M → Fin N := fun j => ⟨j.1 / K, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact j.2)⟩
  let pt : ∀ j : Fin M, unitInterval := fun j => gridPt M hM (j.1 + 1) j.2
  let ptL : ∀ j : Fin M, unitInterval := fun j => gridPt M hM j.1 j.2.le
  -- On subinterval `[j/M, (j+1)/M]`, `γ` lies in `W (c' j) ∩ W (c (q j))`, so `g (c' j) (c (q j))` is constant!
  have hseg_sub : ∀ j : Fin M, ∀ t : unitInterval,
      (j.1 : ℝ) / M ≤ (t : ℝ) → (t : ℝ) ≤ ((j.1 : ℝ) + 1) / M →
      γ t ∈ C.W (c' j) ∩ C.W (c (q j)) := by
    intro j t hlo hhi
    refine ⟨hc' j t hlo hhi, hc (q j) t ?_ ?_⟩
    · have hmul : (q j).1 * K ≤ j.1 := by
        dsimp only [q]; rw [mul_comm]; exact Nat.mul_div_le j.1 K
      have h1 : ((q j).1 : ℝ) / N ≤ (j.1 : ℝ) / M := by
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
        have hM_eq : (M : ℝ) = (K : ℝ) * (N : ℝ) := by dsimp [M]; push_cast; ring
        rw [hM_eq, ← div_div, div_le_div_iff_of_pos_right hN_pos, le_div_iff₀ hK_pos]
        exact_mod_cast hmul
      exact h1.trans hlo
    · have hmul : j.1 + 1 ≤ ((q j).1 + 1) * K := by
        dsimp only [q]
        have := Nat.lt_mul_div_succ j.1 hK
        rw [mul_comm]; omega
      have h2 : ((j.1 : ℝ) + 1) / M ≤ (((q j).1 : ℝ) + 1) / N := by
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
        have hM_eq : (M : ℝ) = (K : ℝ) * (N : ℝ) := by dsimp [M]; push_cast; ring
        rw [hM_eq, ← div_div, div_le_div_iff_of_pos_right hN_pos, div_le_iff₀ hK_pos]
        exact_mod_cast hmul
      exact hhi.trans h2
  let h : Fin M → G := fun j => C.g (c' j) (c (q j)) (γ (ptL j))
  have hconst_j : ∀ j : Fin M, C.g (c' j) (c (q j)) (γ (pt j)) = h j := by
    intro j
    let Ij : Set unitInterval :=
      {t : unitInterval | (j.1 : ℝ) / M ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((j.1 : ℝ) + 1) / M}
    have hIj_eq : Ij = Set.Icc (ptL j) (pt j) := by
      ext t; simp only [Ij, Set.mem_ofPred_eq, Set.mem_Icc, ptL, pt, gridPt]
      push_cast; rfl
    have hle : ptL j ≤ pt j := by
      change (j.1 : ℝ) / M ≤ ((j.1 + 1 : ℕ) : ℝ) / M
      push_cast; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
    have hconn : IsConnected (γ '' Ij) := by
      rw [hIj_eq]
      exact (isConnected_Icc hle).image γ γ.continuous.continuousOn
    refine C.g_const_on_connected hconn ?_ ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩; exact hseg_sub j t ht.1 ht.2
    · exact ⟨ptL j, by rw [hIj_eq]; exact ⟨le_rfl, hle⟩, rfl⟩
    · exact ⟨pt j, by rw [hIj_eq]; exact ⟨hle, le_rfl⟩, rfl⟩
  have hpt_next : ∀ j : Fin M, γ (pt j) = γ (ptL (finSuccMod hM j)) := by
    intro j
    by_cases hlast : j.1 + 1 < M
    · congr 1; ext; dsimp only [pt, ptL, gridPt, finSuccMod]; rw [Nat.mod_eq_of_lt hlast]
    · have hjM : j.1 + 1 = M := by omega
      have h1 : pt j = 1 := by
        ext; dsimp only [pt, gridPt]; rw [hjM, div_self (Nat.cast_ne_zero.mpr hM.ne')]; rfl
      have h0 : ptL (finSuccMod hM j) = 0 := by
        ext; dsimp only [ptL, gridPt, finSuccMod]; rw [hjM, Nat.mod_self]; simp
      rw [h1, h0, γ.target, γ.source]
  have hterm : ∀ j : Fin M,
      C.g (c' j) (c' (finSuccMod hM j)) (γ (pt j)) =
      (h j - h (finSuccMod hM j)) + C.g (c (q j)) (c (q (finSuccMod hM j))) (γ (pt j)) := by
    intro j
    let j' := finSuccMod hM j
    have hm1 : γ (pt j) ∈ C.W (c' j) := hc'.mem_right hM j
    have hm2 : γ (pt j) ∈ C.W (c (q j)) := (hseg_sub j (pt j) (by
      dsimp only [pt, gridPt]; push_cast
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)) (by
      dsimp only [pt, gridPt]; push_cast; exact le_rfl)).2
    have hm3 : γ (pt j) ∈ C.W (c' j') := hc'.mem_next hM j
    have hm4 : γ (pt j) ∈ C.W (c (q j')) := by
      rw [hpt_next j]
      exact (hseg_sub j' (ptL j') le_rfl (by
        dsimp only [ptL, gridPt]
        exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M))).2
    have hc1 := C.g_cocycle (c' j) (c (q j)) (c' j') (γ (pt j)) ⟨⟨hm1, hm2⟩, hm3⟩
    have hc2 := C.g_cocycle (c (q j)) (c (q j')) (c' j') (γ (pt j)) ⟨⟨hm2, hm4⟩, hm3⟩
    have hneg := C.g_neg hm3 hm4
    have hhj' : C.g (c' j') (c (q j')) (γ (pt j)) = h j' := by
      rw [hpt_next j]
    rw [← hc1, ← hc2, hconst_j j, hneg, hhj']
    abel
  unfold cechLoopSum
  have hsum_eq : ∑ j : Fin M, C.g (c' j) (c' (finSuccMod hM j)) (γ (pt j)) =
      ∑ j : Fin M, C.g (c (q j)) (c (q (finSuccMod hM j))) (γ (pt j)) := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, fin_cyclic_diff_sum_zero hM h, zero_add]
  rw [hsum_eq]
  -- Only the `N` indices `j = k * K + (K - 1)` have `q j ≠ q (finSuccMod hM j)`.
  let jump : Fin N → Fin M := fun k => ⟨k.1 * K + (K - 1), by
    have hk1 : k.1 + 1 ≤ N := k.2
    have h1 : k.1 * K + (K - 1) < (k.1 + 1) * K := by
      rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right K hk1)⟩
  have hjump_inj : Function.Injective jump := by
    intro a b hab
    have h1 : a.1 * K + (K - 1) = b.1 * K + (K - 1) := congrArg Fin.val hab
    have h2 : a.1 * K = b.1 * K := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hK h2)
  have hq_jump : ∀ k : Fin N, q (jump k) = k := by
    intro k; ext; dsimp only [q, jump]
    rw [mul_comm k.1 K, Nat.mul_add_div hK, Nat.div_eq_of_lt (by omega : K - 1 < K), add_zero]
  have hq_jump_next : ∀ k : Fin N, q (finSuccMod hM (jump k)) = finSuccMod hN k := by
    intro k; ext; dsimp only [q, finSuccMod, jump]
    have hval : k.1 * K + (K - 1) + 1 = (k.1 + 1) * K := by rw [add_mul, one_mul]; omega
    rw [hval]
    by_cases hlast : k.1 + 1 < N
    · have hlt : (k.1 + 1) * K < M := Nat.mul_lt_mul_of_pos_right hlast hK
      rw [Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ hK, Nat.mod_eq_of_lt hlast]
    · have hkN : k.1 + 1 = N := by omega
      rw [hkN, show N * K = M from rfl, Nat.mod_self, Nat.zero_div, Nat.mod_self]
  have hpt_jump : ∀ k : Fin N, pt (jump k) = gridPt N hN (k.1 + 1) k.2 := by
    intro k; ext; dsimp only [pt, gridPt, jump]
    have hval : k.1 * K + (K - 1) + 1 = (k.1 + 1) * K := by rw [add_mul, one_mul]; omega
    rw [hval]
    have hM_eq : (M : ℝ) = (N : ℝ) * (K : ℝ) := by dsimp [M]; push_cast; ring
    rw [hM_eq]; push_cast
    exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hK.ne')
  have hzero_other : ∀ j : Fin M, j ∉ Finset.univ.image jump →
      C.g (c (q j)) (c (q (finSuccMod hM j))) (γ (pt j)) = 0 := by
    intro j hj
    have hrem : j.1 % K < K - 1 := by
      have hlt := Nat.mod_lt j.1 hK
      by_contra hge
      have heq : j.1 % K = K - 1 := by omega
      apply hj
      rw [Finset.mem_image]
      refine ⟨q j, Finset.mem_univ _, ?_⟩
      ext; dsimp only [jump, q]
      have hdiv := Nat.div_add_mod j.1 K
      rw [mul_comm, heq] at hdiv; omega
    have hq_same : q (finSuccMod hM j) = q j := by
      ext; dsimp only [q, finSuccMod]
      have hj1_lt : j.1 + 1 < M := by
        have hdiv := Nat.div_add_mod j.1 K
        rw [mul_comm] at hdiv
        have hqk : j.1 / K + 1 ≤ N := (q j).2
        have : j.1 + 1 < (j.1 / K + 1) * K := by rw [add_mul, one_mul]; omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right K hqk)
      rw [Nat.mod_eq_of_lt hj1_lt]
      have hdiv := Nat.div_add_mod j.1 K
      have h1 : j.1 + 1 = K * (j.1 / K) + (j.1 % K + 1) := by omega
      rw [h1, Nat.mul_add_div hK, Nat.div_eq_of_lt (by omega : j.1 % K + 1 < K), add_zero]
    rw [hq_same]
    exact C.g_self (c (q j)) (γ (pt j)) (hseg_sub j (pt j) (by
      dsimp only [pt, gridPt]; push_cast
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)) (by
      dsimp only [pt, gridPt]; push_cast; exact le_rfl)).2
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image jump))
    (fun j _ hj => hzero_other j hj)]
  rw [Finset.sum_image (fun a _ b _ hab => hjump_inj hab)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hq_jump k, hq_jump_next k, hpt_jump k]

/-- Main Čech 1-cocycle theorem: along any nullhomotopic loop `γ : Path x₀ x₀`, the Čech
1-cocycle loop sum equals `0 : G`. -/
theorem cech_cocycle_loop_zero {X ι G : Type*} [TopologicalSpace X] [AddCommGroup G]
    (C : CechCocycle X ι G) {x₀ : X} {γ : Path x₀ x₀}
    (hnull : Path.Homotopic γ (Path.refl x₀))
    (N : ℕ) (hN : 0 < N) (c : Fin N → ι) (hc : IsGridCover C γ N c) :
    cechLoopSum C γ N hN c = 0 := by
  obtain ⟨H⟩ := hnull
  -- Cover `I × I` by open sets `H ⁻¹' (C.W i)` and apply Lebesgue number lemma!
  have hcov_sq : (Set.univ : Set (unitInterval × unitInterval)) ⊆ ⋃ i : ι, H ⁻¹' C.W i := by
    intro p _; obtain ⟨i, hi⟩ := C.W_cover (H p); exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (C.W_open i).preimage H.continuous) hcov_sq
  -- Choose `K : ℕ` with `1 / (N * K) < δ / 2`, so every `(1/M) × (1/M)` closed cell lies in some `W (C_cell r s)`.
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / δ)
  let K : ℕ := K₀ + 1
  have hK : 0 < K := Nat.succ_pos K₀
  let M : ℕ := N * K
  have hM : 0 < M := Nat.mul_pos hN hK
  have hstep_lt : (1 : ℝ) / M < δ / 2 := by
    have hK_gt : 2 / δ < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast Nat.le_succ K₀)
    have hM_ge : (K : ℝ) ≤ (M : ℝ) := by
      dsimp only [M]; rw [Nat.cast_mul]; nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
    have hM_gt : 2 / δ < (M : ℝ) := lt_of_lt_of_le hK_gt hM_ge
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hM) two_pos]
    have h1 := (div_lt_iff₀ hδ_pos).mp hM_gt
    linarith
  have hcell : ∀ r s : Fin M, ∃ i : ι,
      ∀ p : unitInterval × unitInterval,
        (r.1 : ℝ) / M ≤ (p.1 : ℝ) → (p.1 : ℝ) ≤ ((r.1 : ℝ) + 1) / M →
        (s.1 : ℝ) / M ≤ (p.2 : ℝ) → (p.2 : ℝ) ≤ ((s.1 : ℝ) + 1) / M →
        H p ∈ C.W i := by
    intro r s
    let p₀ : unitInterval × unitInterval := (gridPt M hM r.1 r.2.le, gridPt M hM s.1 s.2.le)
    obtain ⟨i, hi⟩ := hleb p₀ (mem_univ p₀)
    refine ⟨i, fun p hr1 hr2 hs1 hs2 => hi ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · change |(p.1 : ℝ) - (r.1 : ℝ) / M| < δ
      have hadd : ((r.1 : ℝ) + 1) / M = (r.1 : ℝ) / M + 1 / M := add_div _ _ _
      rw [abs_lt]; constructor <;> linarith
    · change |(p.2 : ℝ) - (s.1 : ℝ) / M| < δ
      have hadd : ((s.1 : ℝ) + 1) / M = (s.1 : ℝ) / M + 1 / M := add_div _ _ _
      rw [abs_lt]; constructor <;> linarith
  let Ccell : Fin M → Fin M → ι := fun r s => (hcell r s).choose
  have hCcell : ∀ (r s : Fin M) (p : unitInterval × unitInterval),
      (r.1 : ℝ) / M ≤ (p.1 : ℝ) → (p.1 : ℝ) ≤ ((r.1 : ℝ) + 1) / M →
      (s.1 : ℝ) / M ≤ (p.2 : ℝ) → (p.2 : ℝ) ≤ ((s.1 : ℝ) + 1) / M →
      H p ∈ C.W (Ccell r s) := fun r s => (hcell r s).choose_spec
  -- Horizontal closed path at height `r / M` (`0 ≤ r ≤ M`):
  let rowPath : ∀ (r : ℕ) (hr : r ≤ M), Path x₀ x₀ := fun r hr =>
    { toFun := fun t => H (gridPt M hM r hr, t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
      source' := (H.eq_fst (gridPt M hM r hr) (Or.inl rfl)).trans γ.source
      target' := (H.eq_fst (gridPt M hM r hr) (Or.inr rfl)).trans γ.target }
  have hrow_cov_bot : ∀ r : Fin M, IsGridCover C (rowPath r.1 r.2.le) M (Ccell r) := by
    intro r s t hlo hhi
    exact hCcell r s (gridPt M hM r.1 r.2.le, t) le_rfl
      (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)) hlo hhi
  have hrow_cov_top : ∀ r : Fin M, IsGridCover C (rowPath (r.1 + 1) r.2) M (Ccell r) := by
    intro r s t hlo hhi
    exact hCcell r s (gridPt M hM (r.1 + 1) r.2, t)
      (by dsimp only [gridPt]; push_cast; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M))
      (by dsimp only [gridPt]; push_cast; exact le_rfl) hlo hhi
  -- Vertical invariance across row `r`: `cechLoopSum (rowPath r) (Ccell r) = cechLoopSum (rowPath (r+1)) (Ccell r)`!
  have hrow_vert : ∀ r : Fin M,
      cechLoopSum C (rowPath r.1 r.2.le) M hM (Ccell r) =
      cechLoopSum C (rowPath (r.1 + 1) r.2) M hM (Ccell r) := by
    intro r
    unfold cechLoopSum
    refine Finset.sum_congr rfl fun s _ => ?_
    let s' := finSuccMod hM s
    by_cases hlast : s.1 + 1 < M
    · have hs' : s'.1 = s.1 + 1 := Nat.mod_eq_of_lt hlast
      let vseg : unitInterval → X := fun u => H (u, gridPt M hM (s.1 + 1) s.2)
      let Ir : Set unitInterval := Set.Icc (gridPt M hM r.1 r.2.le) (gridPt M hM (r.1 + 1) r.2)
      have hle : gridPt M hM r.1 r.2.le ≤ gridPt M hM (r.1 + 1) r.2 := by
        change (r.1 : ℝ) / M ≤ ((r.1 + 1 : ℕ) : ℝ) / M
        push_cast; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
      have hconn : IsConnected (vseg '' Ir) :=
        (isConnected_Icc hle).image vseg (H.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      have hsub : vseg '' Ir ⊆ C.W (Ccell r s) ∩ C.W (Ccell r s') := by
        rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
        have hu1' : (r.1 : ℝ) / M ≤ (u : ℝ) := hu1
        have hu2' : (u : ℝ) ≤ ((r.1 : ℝ) + 1) / M := by
          have : (u : ℝ) ≤ ((r.1 + 1 : ℕ) : ℝ) / M := hu2
          rwa [Nat.cast_add, Nat.cast_one] at this
        refine ⟨hCcell r s (u, gridPt M hM (s.1 + 1) s.2) hu1' hu2' ?_ ?_,
          hCcell r s' (u, gridPt M hM (s.1 + 1) s.2) hu1' hu2' ?_ ?_⟩
        · dsimp only [gridPt]; push_cast; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
        · dsimp only [gridPt]; push_cast; exact le_rfl
        · dsimp only [gridPt]; rw [hs']
        · dsimp only [gridPt]; rw [hs']; push_cast; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
      exact (C.g_const_on_connected hconn hsub
        ⟨gridPt M hM r.1 r.2.le, ⟨le_rfl, hle⟩, rfl⟩
        ⟨gridPt M hM (r.1 + 1) r.2, ⟨hle, le_rfl⟩, rfl⟩).symm
    · have hsM : s.1 + 1 = M := by omega
      have hpt1 : gridPt M hM (s.1 + 1) s.2 = 1 := by
        ext; dsimp only [gridPt]; rw [hsM, div_self (Nat.cast_ne_zero.mpr hM.ne')]; rfl
      rw [hpt1, (rowPath r.1 r.2.le).target, (rowPath (r.1 + 1) r.2).target]
  -- Chart-change invariance between row `r` top and row `r+1` bottom:
  have hrow_step : ∀ (r : ℕ) (hr : r < M),
      ∀ (c₁ : Fin M → ι), IsGridCover C (rowPath r hr.le) M c₁ →
      cechLoopSum C (rowPath r hr.le) M hM c₁ =
      cechLoopSum C (rowPath (r + 1) hr) M hM (Ccell ⟨r, hr⟩) := by
    intro r hr c₁ hc₁
    have h1 := cechLoopSum_eq_of_refinement C (rowPath r hr.le) hM Nat.one_pos
      (Ccell ⟨r, hr⟩) (hrow_cov_bot ⟨r, hr⟩) (fun j => c₁ ⟨j.1, by simpa using j.2⟩) (by
        intro k t hlo hhi; exact hc₁ ⟨k.1, by simpa using k.2⟩ t (by simpa using hlo) (by simpa using hhi))
    have h2 : cechLoopSum C (rowPath r hr.le) (M * 1) (Nat.mul_pos hM Nat.one_pos)
        (fun j => c₁ ⟨j.1, by simpa using j.2⟩) = cechLoopSum C (rowPath r hr.le) M hM c₁ := by
      unfold cechLoopSum
      refine Finset.sum_equiv (finCongr (Nat.mul_one M)) (fun _ => by simp) fun j _ => ?_
      have hpt : gridPt (M * 1) (Nat.mul_pos hM Nat.one_pos) (j.1 + 1) j.2 =
          gridPt M hM (j.1 + 1) (by simpa using j.2) := by ext; simp [gridPt]
      have hmod : (finSuccMod (Nat.mul_pos hM Nat.one_pos) j).1 =
          (finSuccMod hM ⟨j.1, by simpa using j.2⟩).1 := by simp [finSuccMod]
      have hc_eq : c₁ ⟨(finSuccMod (Nat.mul_pos hM Nat.one_pos) j).1, by simpa using (finSuccMod _ j).2⟩ =
          c₁ (finSuccMod hM ⟨j.1, by simpa using j.2⟩) := congrArg c₁ (Fin.ext hmod)
      have hj_cast : (⟨j.1, by simpa using j.2⟩ : Fin M) = Fin.cast (Nat.mul_one M) j := Fin.ext rfl
      dsimp only [finCongr, Equiv.coe_fn_mk]
      rw [hpt, hc_eq]
      simp only [Fin.val_cast, hj_cast]
    rw [← h2, h1, hrow_vert ⟨r, hr⟩]
  -- Induction from `r = M` down to `r = 0`:
  have hrow_zero : ∀ (r : ℕ) (hr : r ≤ M) (cr : Fin M → ι),
      IsGridCover C (rowPath r hr) M cr → cechLoopSum C (rowPath r hr) M hM cr = 0 := by
    intro r
    induction hd : M - r generalizing r with
    | zero =>
      intro hr cr hcr
      have hrM : r = M := by omega
      subst hrM
      have htop_const : ∀ t : unitInterval, rowPath M le_rfl t = x₀ := by
        intro t
        have h1 : gridPt M hM M le_rfl = 1 := by
          ext; dsimp only [gridPt]; rw [div_self (Nat.cast_ne_zero.mpr hM.ne')]; rfl
        change H (gridPt M hM M le_rfl, t) = x₀
        rw [h1, H.apply_one]; rfl
      obtain ⟨i₀, hi₀⟩ := C.W_cover x₀
      have hconst_cov : IsGridCover C (rowPath M le_rfl) M (fun _ => i₀) := fun _ t _ _ => by
        rw [htop_const t]; exact hi₀
      have h1 := cechLoopSum_eq_of_refinement C (rowPath M le_rfl) hM Nat.one_pos
        (fun _ => i₀) hconst_cov (fun j => cr ⟨j.1, by simpa using j.2⟩) (by
          intro k t hlo hhi; exact hcr ⟨k.1, by simpa using k.2⟩ t (by simpa using hlo) (by simpa using hhi))
      have h2 : cechLoopSum C (rowPath M le_rfl) (M * 1) (Nat.mul_pos hM Nat.one_pos)
          (fun j => cr ⟨j.1, by simpa using j.2⟩) = cechLoopSum C (rowPath M le_rfl) M hM cr := by
        unfold cechLoopSum
        refine Finset.sum_equiv (finCongr (Nat.mul_one M)) (fun _ => by simp) fun j _ => ?_
        have hpt : gridPt (M * 1) (Nat.mul_pos hM Nat.one_pos) (j.1 + 1) j.2 =
            gridPt M hM (j.1 + 1) (by simpa using j.2) := by ext; simp [gridPt]
        have hmod : (finSuccMod (Nat.mul_pos hM Nat.one_pos) j).1 =
            (finSuccMod hM ⟨j.1, by simpa using j.2⟩).1 := by simp [finSuccMod]
        have hc_eq : cr ⟨(finSuccMod (Nat.mul_pos hM Nat.one_pos) j).1, by simpa using (finSuccMod _ j).2⟩ =
            cr (finSuccMod hM ⟨j.1, by simpa using j.2⟩) := congrArg cr (Fin.ext hmod)
        have hj_cast : (⟨j.1, by simpa using j.2⟩ : Fin M) = Fin.cast (Nat.mul_one M) j := Fin.ext rfl
        dsimp only [finCongr, Equiv.coe_fn_mk]
        rw [hpt, hc_eq]
        simp only [Fin.val_cast, hj_cast]
      rw [← h2, h1]
      unfold cechLoopSum
      exact Finset.sum_eq_zero fun j _ => by rw [htop_const]; exact C.g_self i₀ x₀ hi₀
    | succ d ih =>
      intro hr cr hcr
      have hr_lt : r < M := by omega
      rw [hrow_step r hr_lt cr hcr]
      exact ih (r + 1) (by omega) hr_lt (Ccell ⟨r, hr_lt⟩) (hrow_cov_top ⟨r, hr_lt⟩)
  -- Connect `rowPath 0` to `γ` and apply refinement invariance!
  have hrow0_eq : rowPath 0 hM.le = γ := by
    ext t
    have h0 : gridPt M hM 0 hM.le = 0 := by ext; simp [gridPt]
    change H (gridPt M hM 0 hM.le, t) = γ t
    rw [h0, H.apply_zero]; rfl
  have hcov0 : IsGridCover C γ M (Ccell ⟨0, hM⟩) := by
    rw [← hrow0_eq]; exact hrow_cov_bot ⟨0, hM⟩
  have href := cechLoopSum_eq_of_refinement C γ hN hK c hc (Ccell ⟨0, hM⟩) hcov0
  rw [← href, ← hrow0_eq]
  exact hrow_zero 0 hM.le (Ccell ⟨0, hM⟩) (hrow_cov_bot ⟨0, hM⟩)

/-- Corollary for simply connected spaces: every Čech 1-cocycle loop sum is `0`. -/
theorem cech_cocycle_loop_zero_of_simplyConnected
    {X ι G : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [AddCommGroup G]
    (C : CechCocycle X ι G) {x₀ : X} (γ : Path x₀ x₀)
    (N : ℕ) (hN : 0 < N) (c : Fin N → ι) (hc : IsGridCover C γ N c) :
    cechLoopSum C γ N hN c = 0 :=
  cech_cocycle_loop_zero C (SimplyConnectedSpace.paths_homotopic γ (Path.refl x₀)) N hN c hc

/-! ## Section 2: `S¹` Winding Vanishes Along Nullhomotopic Loops -/

/-- If `Φ : X → ℂ` is continuous with `‖Φ x‖ = 1` everywhere, `γ : Path x₀ x₀` is nullhomotopic,
and `θ : unitInterval → ℝ` is a continuous angle lift (`Φ (γ t) = exp (θ t * I)`), then
`θ 1 = θ 0`. -/
theorem s1_winding_zero_of_nullhomotopic {X : Type*} [TopologicalSpace X]
    (Φ : X → ℂ) (hΦ_cont : Continuous Φ) (hΦ_norm : ∀ x, ‖Φ x‖ = 1)
    {x₀ : X} {γ : Path x₀ x₀} (hnull : Path.Homotopic γ (Path.refl x₀))
    (θ : unitInterval → ℝ) (hθ_cont : Continuous θ)
    (hθ_lift : ∀ t : unitInterval, Φ (γ t) = Complex.exp ((θ t : ℂ) * Complex.I)) :
    θ 1 = θ 0 := by
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  let W : Bool → Set X := fun b => if b then {x | Φ x ≠ 1} else {x | Φ x ≠ -1}
  have hW_open : ∀ b, IsOpen (W b) := by
    intro b; cases b
    · exact isClosed_singleton.isOpen_compl.preimage hΦ_cont
    · exact isClosed_singleton.isOpen_compl.preimage hΦ_cont
  have hW_cover : ∀ x : X, ∃ b, x ∈ W b := by
    intro x
    by_cases h : Φ x = -1
    · refine ⟨true, ?_⟩; change Φ x ≠ 1; rw [h]; norm_num
    · exact ⟨false, h⟩
  have hslit_of_unit : ∀ z : ℂ, ‖z‖ = 1 → z ≠ -1 → z ∈ Complex.slitPlane := by
    intro z hz hne
    rw [Complex.mem_slitPlane_iff]
    by_cases him : z.im ≠ 0
    · exact Or.inr him
    · push Not at him
      left
      have hre_sq : z.re ^ 2 = 1 := by
        have h1 := Complex.normSq_eq_norm_sq z
        rw [Complex.normSq_apply, hz, him] at h1
        nlinarith
      rcases sq_eq_one_iff.mp hre_sq with h1 | hm1
      · linarith
      · exfalso; apply hne; exact Complex.ext hm1 (by simpa using him)
  let α : Bool → X → ℝ := fun b x =>
    if b then Complex.arg (-Φ x) + Real.pi else Complex.arg (Φ x)
  have hα_cont : ∀ b, ContinuousOn (α b) (W b) := by
    intro b; cases b
    · intro x hx
      have hsl : Φ x ∈ Complex.slitPlane := hslit_of_unit (Φ x) (hΦ_norm x) hx
      exact ((Complex.continuousAt_arg hsl).comp hΦ_cont.continuousAt).continuousWithinAt
    · intro x hx
      have hne : -Φ x ≠ -1 := fun h => hx (neg_injective h)
      have hsl : -Φ x ∈ Complex.slitPlane := hslit_of_unit (-Φ x) (by rw [norm_neg]; exact hΦ_norm x) hne
      have h1 : ContinuousAt (fun y => Complex.arg (-Φ y)) x :=
        (Complex.continuousAt_arg hsl).comp (g := Complex.arg) (f := fun y => -Φ y) hΦ_cont.neg.continuousAt
      exact (h1.add continuousAt_const).continuousWithinAt
  have hα_exp : ∀ b x, Complex.exp ((α b x : ℂ) * Complex.I) = Φ x := by
    intro b x
    have hΦ_ne : Φ x ≠ 0 := by intro h; have := hΦ_norm x; rw [h, norm_zero] at this; norm_num at this
    cases b
    · dsimp only [α, Bool.false_eq_true, ↓reduceIte]
      have h := Complex.norm_mul_exp_arg_mul_I (Φ x)
      rw [hΦ_norm x, Complex.ofReal_one, one_mul] at h; exact h
    · dsimp only [α]; simp only [↓reduceIte]
      have h := Complex.norm_mul_exp_arg_mul_I (-Φ x)
      rw [norm_neg, hΦ_norm x, Complex.ofReal_one, one_mul] at h
      push_cast
      rw [add_mul, Complex.exp_add, h, Complex.exp_pi_mul_I]; ring
  let g : Bool → Bool → X → ℤ := fun i j x => round ((α j x - α i x) / (2 * Real.pi))
  have hg_eq : ∀ i j x, ((g i j x : ℤ) : ℝ) * (2 * Real.pi) = α j x - α i x := by
    intro i j x
    have hexp1 : Complex.exp (((α j x - α i x : ℝ) : ℂ) * Complex.I) = 1 := by
      have hΦ_ne : Φ x ≠ 0 := by intro h; have := hΦ_norm x; rw [h, norm_zero] at this; norm_num at this
      push_cast
      rw [sub_mul, Complex.exp_sub, hα_exp j x, hα_exp i x, div_self hΦ_ne]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hre : α j x - α i x = (k : ℝ) * (2 * Real.pi) := by
      have h1 := congrArg (fun z : ℂ => z.im) hk
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero,
        Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at h1
      linarith
    have hdiv : (α j x - α i x) / (2 * Real.pi) = (k : ℝ) := by
      rw [hre, mul_div_cancel_right₀ _ h2pi_pos.ne']
    dsimp only [g]; rw [hdiv, round_intCast, hre]
  have hg_locConst : ∀ i j, ∀ x ∈ W i ∩ W j,
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W i ∩ W j ∧ ∀ y ∈ U, g i j y = g i j x := by
    intro i j x hx
    have hdiff_cont : ContinuousAt (fun y => (α j y - α i y) / (2 * Real.pi)) x := by
      have hci : ContinuousAt (α i) x := (hα_cont i).continuousAt ((hW_open i).mem_nhds hx.1)
      have hcj : ContinuousAt (α j) x := (hα_cont j).continuousAt ((hW_open j).mem_nhds hx.2)
      exact (hcj.sub hci).div_const (2 * Real.pi)
    have hU_nhds : {y : X | |(α j y - α i y) / (2 * Real.pi) - (α j x - α i x) / (2 * Real.pi)| < 1 / 2}
        ∈ 𝓝 x :=
      Filter.mem_of_superset (Metric.tendsto_nhds.mp hdiff_cont.tendsto (1 / 2 : ℝ) (by norm_num))
        fun y hy => by simpa only [Real.dist_eq] using hy
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp (Filter.inter_mem hU_nhds
      (((hW_open i).inter (hW_open j)).mem_nhds hx))
    refine ⟨U, hU_open, hxU, fun y hy => (hU_sub hy).2, fun y hy => ?_⟩
    have hlt : |(α j y - α i y) / (2 * Real.pi) - (α j x - α i x) / (2 * Real.pi)| < 1 / 2 := (hU_sub hy).1
    have hdy : (α j y - α i y) / (2 * Real.pi) = (g i j y : ℝ) := by
      rw [← hg_eq i j y, mul_div_cancel_right₀ _ h2pi_pos.ne']
    have hdx : (α j x - α i x) / (2 * Real.pi) = (g i j x : ℝ) := by
      rw [← hg_eq i j x, mul_div_cancel_right₀ _ h2pi_pos.ne']
    rw [hdy, hdx] at hlt
    have habs : |((g i j y - g i j x : ℤ) : ℝ)| < 1 := by
      push_cast; linarith
    have hint : -1 < g i j y - g i j x ∧ g i j y - g i j x < 1 := abs_lt.mp (by exact_mod_cast habs)
    omega
  let C : CechCocycle X Bool ℤ :=
    { W := W
      W_open := hW_open
      W_cover := hW_cover
      g := g
      g_locConst := hg_locConst
      g_self := fun i x _ => by simp [g]
      g_cocycle := fun i j k x _ => by
        have h1 := hg_eq i j x
        have h2 := hg_eq j k x
        have h3 := hg_eq i k x
        have hsum : ((g i j x + g j k x : ℤ) : ℝ) * (2 * Real.pi) = ((g i k x : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; linarith
        exact_mod_cast mul_right_cancel₀ h2pi_pos.ne' hsum }
  -- Partition `unitInterval` finely enough to cover `γ` by `W`.
  have hcov_I : (Set.univ : Set unitInterval) ⊆ ⋃ b : Bool, γ ⁻¹' W b := by
    intro t _; obtain ⟨b, hb⟩ := hW_cover (γ t); exact mem_iUnion.mpr ⟨b, hb⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun b => (hW_open b).preimage γ.continuous) hcov_I
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := N₀ + 1
  have hN : 0 < N := Nat.succ_pos N₀
  have hstep_lt : (1 : ℝ) / N < δ := by
    have hN_gt : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ N₀)
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN)]
    have := (div_lt_iff₀ hδ_pos).mp hN_gt
    linarith
  have hseg : ∀ k : Fin N, ∃ b : Bool, ∀ t : unitInterval,
      (k.1 : ℝ) / N ≤ (t : ℝ) → (t : ℝ) ≤ ((k.1 : ℝ) + 1) / N → γ t ∈ W b := by
    intro k
    obtain ⟨b, hb⟩ := hleb (gridPt N hN k.1 k.2.le) (mem_univ _)
    refine ⟨b, fun t hlo hhi => hb ?_⟩
    rw [Metric.mem_ball]; change |(t : ℝ) - (k.1 : ℝ) / N| < δ
    have hadd : ((k.1 : ℝ) + 1) / N = (k.1 : ℝ) / N + 1 / N := add_div _ _ _
    rw [abs_lt]; constructor <;> linarith
  let c : Fin N → Bool := fun k => (hseg k).choose
  have hc : IsGridCover C γ N c := fun k => (hseg k).choose_spec
  have hzero : cechLoopSum C γ N hN c = 0 := cech_cocycle_loop_zero C hnull N hN c hc
  -- On each subinterval `[k/N, (k+1)/N]`, `θ t - α (c k) (γ t)` is continuous and in `2πℤ`, hence constant!
  have hstep_θ : ∀ k : Fin N,
      θ (gridPt N hN (k.1 + 1) k.2) - θ (gridPt N hN k.1 k.2.le) =
      α (c k) (γ (gridPt N hN (k.1 + 1) k.2)) - α (c k) (γ (gridPt N hN k.1 k.2.le)) := by
    intro k
    let Ik : Set unitInterval := Set.Icc (gridPt N hN k.1 k.2.le) (gridPt N hN (k.1 + 1) k.2)
    have hle : gridPt N hN k.1 k.2.le ≤ gridPt N hN (k.1 + 1) k.2 := by
      change (k.1 : ℝ) / N ≤ ((k.1 + 1 : ℕ) : ℝ) / N
      push_cast; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
    let f : unitInterval → ℝ := fun t => (θ t - α (c k) (γ t)) / (2 * Real.pi)
    have hf_cont : ContinuousOn f Ik := by
      have hsub : γ '' Ik ⊆ W (c k) := by
        rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
        exact hc k t ht1 (by
          have : (t : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / N := ht2
          rwa [Nat.cast_add, Nat.cast_one] at this)
      have hα_on : ContinuousOn (fun t => α (c k) (γ t)) Ik :=
        (hα_cont (c k)).comp γ.continuous.continuousOn (fun t ht => hsub ⟨t, ht, rfl⟩)
      exact (hθ_cont.continuousOn.sub hα_on).div_const (2 * Real.pi)
    have hf_int : ∀ t : unitInterval, ∃ m : ℤ, f t = (m : ℝ) := by
      intro t
      have hΦ_ne : Φ (γ t) ≠ 0 := by
        intro h; have := hΦ_norm (γ t); rw [h, norm_zero] at this; norm_num at this
      have hexp : Complex.exp (((θ t - α (c k) (γ t) : ℝ) : ℂ) * Complex.I) = 1 := by
        push_cast; rw [sub_mul, Complex.exp_sub, ← hθ_lift t, hα_exp (c k) (γ t), div_self hΦ_ne]
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
      have hre : θ t - α (c k) (γ t) = (m : ℝ) * (2 * Real.pi) := by
        have h1 := congrArg (fun z : ℂ => z.im) hm
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero,
          Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at h1
        linarith
      exact ⟨m, by dsimp only [f]; rw [hre, mul_div_cancel_right₀ _ h2pi_pos.ne']⟩
    -- Connected image in `ℤ ⊆ ℝ` must be a singleton!
    have hf_eq : f (gridPt N hN (k.1 + 1) k.2) = f (gridPt N hN k.1 k.2.le) := by
      by_contra hne
      obtain ⟨m₁, hm₁⟩ := hf_int (gridPt N hN k.1 k.2.le)
      obtain ⟨m₂, hm₂⟩ := hf_int (gridPt N hN (k.1 + 1) k.2)
      have hconn : IsConnected (f '' Ik) := (isConnected_Icc hle).image f hf_cont
      have hmid_not_int : ∀ (m z : ℤ), (m : ℝ) + 1 / 2 ≠ (z : ℝ) := by
        intro m z h
        have h2 : ((2 * m + 1 : ℤ) : ℝ) = ((2 * z : ℤ) : ℝ) := by push_cast; linarith
        have : 2 * m + 1 = 2 * z := by exact_mod_cast h2
        omega
      rcases lt_or_gt_of_ne (by rw [hm₁, hm₂] at hne; exact hne : (m₂ : ℝ) ≠ (m₁ : ℝ)) with hlt | hgt
      · have hlt_int : m₂ < m₁ := by exact_mod_cast hlt
        have hle_int : m₂ + 1 ≤ m₁ := by omega
        have hle_real : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hle_int
        have hmem : (m₂ : ℝ) + 1 / 2 ∈ f '' Ik :=
          hconn.Icc_subset ⟨gridPt N hN (k.1 + 1) k.2, ⟨hle, le_rfl⟩, hm₂⟩
            ⟨gridPt N hN k.1 k.2.le, ⟨le_rfl, hle⟩, hm₁⟩ ⟨by linarith, by linarith⟩
        obtain ⟨t, _, ht⟩ := hmem
        obtain ⟨z, hz⟩ := hf_int t
        exact hmid_not_int m₂ z (ht.symm.trans hz)
      · have hgt_int : m₁ < m₂ := by exact_mod_cast hgt
        have hle_int : m₁ + 1 ≤ m₂ := by omega
        have hle_real : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hle_int
        have hmem : (m₁ : ℝ) + 1 / 2 ∈ f '' Ik :=
          hconn.Icc_subset ⟨gridPt N hN k.1 k.2.le, ⟨le_rfl, hle⟩, hm₁⟩
            ⟨gridPt N hN (k.1 + 1) k.2, ⟨hle, le_rfl⟩, hm₂⟩ ⟨by linarith, by linarith⟩
        obtain ⟨t, _, ht⟩ := hmem
        obtain ⟨z, hz⟩ := hf_int t
        exact hmid_not_int m₁ z (ht.symm.trans hz)
    have hmul := congrArg (· * (2 * Real.pi)) hf_eq
    dsimp only [f] at hmul
    rw [div_mul_cancel₀ _ h2pi_pos.ne', div_mul_cancel₀ _ h2pi_pos.ne'] at hmul
    linarith
  -- Sum `hstep_θ` over `k : Fin N`: LHS telescopes to `θ 1 - θ 0`, RHS equals `-(cechLoopSum) * 2π = 0`!
  have htel_lhs : ∑ k : Fin N, (θ (gridPt N hN (k.1 + 1) k.2) - θ (gridPt N hN k.1 k.2.le)) =
      θ 1 - θ 0 := by
    let F : ℕ → ℝ := fun k => if hk : k ≤ N then θ (gridPt N hN k hk) else 0
    have hsum_range : ∑ k : Fin N, (θ (gridPt N hN (k.1 + 1) k.2) - θ (gridPt N hN k.1 k.2.le)) =
        ∑ k ∈ Finset.range N, (F (k + 1) - F k) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk1 : k.1 + 1 ≤ N := k.2
      simp only [F, hk1, k.2.le, ↓reduceDIte]
    rw [hsum_range, Finset.sum_range_sub F N]
    simp only [F, le_rfl, Nat.zero_le, ↓reduceDIte]
    have h1 : gridPt N hN N le_rfl = 1 := by
      ext; dsimp only [gridPt]; rw [div_self (Nat.cast_ne_zero.mpr hN.ne')]; rfl
    have h0 : gridPt N hN 0 hN.le = 0 := by ext; simp [gridPt]
    rw [h1, h0]
  have htel_rhs : ∑ k : Fin N,
      (α (c k) (γ (gridPt N hN (k.1 + 1) k.2)) - α (c k) (γ (gridPt N hN k.1 k.2.le))) =
      -((cechLoopSum C γ N hN c : ℤ) : ℝ) * (2 * Real.pi) := by
    have hpt_next : ∀ k : Fin N, γ (gridPt N hN (k.1 + 1) k.2) =
        γ (gridPt N hN (finSuccMod hN k).1 (finSuccMod hN k).2.le) := by
      intro k
      by_cases hlast : k.1 + 1 < N
      · congr 1; ext; dsimp only [gridPt, finSuccMod]; rw [Nat.mod_eq_of_lt hlast]
      · have hkN : k.1 + 1 = N := by omega
        have h1 : gridPt N hN (k.1 + 1) k.2 = 1 := by
          ext; dsimp only [gridPt]; rw [hkN, div_self (Nat.cast_ne_zero.mpr hN.ne')]; rfl
        have h0 : gridPt N hN (finSuccMod hN k).1 (finSuccMod hN k).2.le = 0 := by
          ext; dsimp only [gridPt, finSuccMod]; rw [hkN, Nat.mod_self]; simp
        rw [h1, h0, γ.target, γ.source]
    have hshift : ∑ k : Fin N, α (c k) (γ (gridPt N hN k.1 k.2.le)) =
        ∑ k : Fin N, α (c (finSuccMod hN k)) (γ (gridPt N hN (k.1 + 1) k.2)) := by
      rw [← Equiv.sum_comp (finSuccModEquiv N hN) (fun k => α (c k) (γ (gridPt N hN k.1 k.2.le)))]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [finSuccModEquiv, Equiv.coe_fn_mk]; rw [← hpt_next k]
    rw [Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib]
    unfold cechLoopSum
    rw [Int.cast_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := hg_eq (c k) (c (finSuccMod hN k)) (γ (gridPt N hN (k.1 + 1) k.2))
    linarith
  have hdiff0 : θ 1 - θ 0 = 0 := by
    rw [← htel_lhs]
    have hsum_eq : ∑ k : Fin N, (θ (gridPt N hN (k.1 + 1) k.2) - θ (gridPt N hN k.1 k.2.le)) =
        ∑ k : Fin N, (α (c k) (γ (gridPt N hN (k.1 + 1) k.2)) - α (c k) (γ (gridPt N hN k.1 k.2.le))) :=
      Finset.sum_congr rfl fun k _ => hstep_θ k
    rw [hsum_eq, htel_rhs, hzero]; simp
  linarith

end CechCocycle

/-! ## Section 3: Planar `GL(2, ℝ)` Path Deformation, `dipole_map`, and `dipole_cancel` -/

section PlanarDipole

/-- Canonical identification `ℝ × ℝ → ℂ`, `(x, y) ↦ x + y I`. -/
def planeToC : (ℝ × ℝ) →L[ℝ] ℂ where
  toFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  map_smul' r p := by apply Complex.ext <;> simp
  cont := by
    have hc : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    convert hc using 1
    funext p; apply Complex.ext <;> simp

theorem planeToC_re (p : ℝ × ℝ) : (planeToC p).re = p.1 := rfl
theorem planeToC_im (p : ℝ × ℝ) : (planeToC p).im = p.2 := rfl

theorem planeToC_norm_sq (p : ℝ × ℝ) : ‖planeToC p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, planeToC_re, planeToC_im]; ring

theorem planeToC_eq_zero_iff (p : ℝ × ℝ) : planeToC p = 0 ↔ p = (0, 0) := by
  constructor
  · intro h; exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
  · rintro rfl; exact Complex.ext rfl rfl

theorem planeToC_norm_pos {p : ℝ × ℝ} (hp : p ≠ (0, 0)) : 0 < ‖planeToC p‖ :=
  norm_pos_iff.mpr (mt (planeToC_eq_zero_iff p).mp hp)

/-- Clamp a real number to `[0, 1]`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clamp01_mem (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp01_of_le_zero {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  unfold clamp01; rw [min_eq_right (ht.trans zero_le_one), max_eq_left ht]

theorem clamp01_of_one_le {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by
  unfold clamp01; rw [min_eq_left ht, max_eq_right zero_le_one]

/-- Determinant of a continuous linear map `L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)`. -/
def detPlane (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : ℝ :=
  (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1

/-- Reflection `(x, y) ↦ (x, -y)` corresponding to complex conjugation. -/
def conjPlane : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem planeToC_conjPlane (z : ℝ × ℝ) : planeToC (conjPlane z) = star (planeToC z) := by
  apply Complex.ext <;> simp [planeToC, conjPlane]

theorem detPlane_ne_zero_of_equiv (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
    detPlane (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ≠ 0 := by
  intro h0
  let v₁ := L (1, 0); let v₂ := L (0, 1)
  have hv1_ne : v₁ ≠ (0, 0) := fun h => by
    have := L.injective (h.trans (map_zero L).symm)
    exact one_ne_zero (congrArg Prod.fst this)
  by_cases h1 : v₁.1 ≠ 0
  · let w : ℝ × ℝ := (-v₂.1, v₁.1)
    have hw_ne : w ≠ (0, 0) := fun h => h1 (congrArg Prod.snd h)
    have hLw : L w = (0, 0) := by
      have hlin : L w = (-v₂.1) • v₁ + v₁.1 • v₂ := by
        have : w = (-v₂.1) • (1, 0) + v₁.1 • (0, 1) := by ext <;> simp [w]
        rw [this, map_add, map_smul, map_smul]
      rw [hlin]; ext
      · simp; ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        have : v₁.1 * v₂.2 - v₁.2 * v₂.1 = 0 := h0
        linarith
    exact hw_ne (L.injective (hLw.trans (map_zero L).symm))
  · push Not at h1
    have h2 : v₁.2 ≠ 0 := fun h => hv1_ne (Prod.ext h1 h)
    let w : ℝ × ℝ := (-v₂.2, v₁.2)
    have hw_ne : w ≠ (0, 0) := fun h => h2 (congrArg Prod.snd h)
    have hLw : L w = (0, 0) := by
      have hlin : L w = (-v₂.2) • v₁ + v₁.2 • v₂ := by
        have : w = (-v₂.2) • (1, 0) + v₁.2 • (0, 1) := by ext <;> simp [w]
        rw [this, map_add, map_smul, map_smul]
      rw [hlin]; ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, h1, mul_zero, zero_add]
        have : v₁.1 * v₂.2 - v₁.2 * v₂.1 = 0 := h0
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at this
        linarith
      · simp; ring
    exact hw_ne (L.injective (hLw.trans (map_zero L).symm))

/-- Continuous path of invertible `ℝ`-linear maps `ℝ × ℝ → ℂ` deforming `planeToC ∘ L` (with
`detPlane L > 0`) to `planeToC` through maps with strictly positive determinant. -/
theorem gl2_pos_path_to_id (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hdet : 0 < detPlane L) :
    ∃ P : ℝ → (ℝ × ℝ) → ℂ,
      Continuous (fun p : ℝ × (ℝ × ℝ) => P p.1 p.2) ∧
      (∀ z, P 0 z = planeToC (L z)) ∧
      (∀ z, P 1 z = planeToC z) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℝ × ℝ, z ≠ (0, 0) → P t z ≠ 0) := by
  let v₁ : ℂ := planeToC (L (1, 0))
  let v₂ : ℂ := planeToC (L (0, 1))
  have hv1_ne : v₁ ≠ 0 := by
    intro h
    have hre : (L (1, 0)).1 = 0 := congrArg Complex.re h
    have him : (L (1, 0)).2 = 0 := congrArg Complex.im h
    have : detPlane L = 0 := by simp [detPlane, hre, him]
    linarith
  have hn1_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv1_ne
  let u₁ : ℂ := v₁ / (‖v₁‖ : ℂ)
  let u₂ : ℂ := Complex.I * u₁
  have hu1_norm : ‖u₁‖ = 1 := by
    dsimp only [u₁]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn1_pos.le, div_self hn1_pos.ne']
  have hu1_sq : u₁.re ^ 2 + u₁.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq u₁
    rw [Complex.normSq_apply, hu1_norm] at h; linarith
  -- Decompose `v₂ = α • u₁ + β • u₂` with `β = det / ‖v₁‖ > 0`!
  let α : ℝ := v₂.re * u₁.re + v₂.im * u₁.im
  let β : ℝ := u₁.re * v₂.im - u₁.im * v₂.re
  have hβ_pos : 0 < β := by
    have h1 : β = detPlane L / ‖v₁‖ := by
      have hu_re : u₁.re = v₁.re / ‖v₁‖ := by simp [u₁, Complex.div_ofReal_re]
      have hu_im : u₁.im = v₁.im / ‖v₁‖ := by simp [u₁, Complex.div_ofReal_im]
      dsimp only [β, detPlane]
      rw [hu_re, hu_im]
      dsimp only [v₁, v₂]
      rw [planeToC_re, planeToC_im, planeToC_re, planeToC_im]
      ring
    rw [h1]; exact div_pos hdet hn1_pos
  have hv2_eq : v₂ = (α : ℂ) * u₁ + (β : ℂ) * u₂ := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, u₂, Complex.I_re, Complex.I_im, one_mul, zero_sub]
      dsimp only [α, β]; linear_combination -v₂.re * hu1_sq
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, u₂, Complex.I_re, Complex.I_im, one_mul, zero_add]
      dsimp only [α, β]; linear_combination -v₂.im * hu1_sq
  have hv1_eq : v₁ = (‖v₁‖ : ℂ) * u₁ := by
    dsimp only [u₁]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn1_pos.ne')]
  let θ : ℝ := Complex.arg u₁
  have hu1_exp : Complex.exp ((θ : ℂ) * Complex.I) = u₁ := by
    have h := Complex.norm_mul_exp_arg_mul_I u₁
    rw [hu1_norm, Complex.ofReal_one, one_mul] at h; exact h
  -- Two continuous stages glued at `t = 1/2`:
  let c₁ : ℝ → ℂ := fun t =>
    if t ≤ 1 / 2 then (((1 - 2 * t) * ‖v₁‖ + 2 * t : ℝ) : ℂ) * u₁
    else Complex.exp ((((2 - 2 * t) * θ : ℝ) : ℂ) * Complex.I)
  let c₂ : ℝ → ℂ := fun t =>
    if t ≤ 1 / 2 then (((1 - 2 * t) * α : ℝ) : ℂ) * u₁ + (((1 - 2 * t) * β + 2 * t : ℝ) : ℂ) * u₂
    else Complex.I * Complex.exp ((((2 - 2 * t) * θ : ℝ) : ℂ) * Complex.I)
  have hc1_cont : Continuous c₁ := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact (Complex.continuous_ofReal.comp
        (((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const).add
          (continuous_const.mul continuous_id))).mul continuous_const
    · exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const)).mul
          continuous_const)
    · intro t ht
      have h2t : 2 * t = 1 := by linarith
      have h21 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [h2t, h21, sub_self, zero_mul, zero_add, one_mul, Complex.ofReal_one, one_mul, hu1_exp]
  have hc2_cont : Continuous c₂ := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact ((Complex.continuous_ofReal.comp
        ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const)).mul
        continuous_const).add
        ((Complex.continuous_ofReal.comp
          (((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const).add
            (continuous_const.mul continuous_id))).mul continuous_const)
    · exact continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const)).mul
          continuous_const))
    · intro t ht
      have h2t : 2 * t = 1 := by linarith
      have h21 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [h2t, h21]; simp [u₂, hu1_exp]
  let P : ℝ → (ℝ × ℝ) → ℂ := fun t z => (z.1 : ℂ) * c₁ t + (z.2 : ℂ) * c₂ t
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · exact ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).mul
      (hc1_cont.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).mul
        (hc2_cont.comp continuous_fst))
  · intro z
    have hL : L z = z.1 • L (1, 0) + z.2 • L (0, 1) := by
      have : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
      conv_lhs => rw [this, map_add, map_smul, map_smul]
    rw [hL, map_add, map_smul, map_smul]
    dsimp only [P, c₁, c₂]
    simp only [show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, mul_zero, sub_zero, one_mul, add_zero]
    rw [← hv1_eq, ← hv2_eq]; simp [Complex.real_smul, v₁, v₂]
  · intro z
    dsimp only [P, c₁, c₂]
    simp only [show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
    have h0 : (2 - 2 * (1 : ℝ)) * θ = 0 := by ring
    rw [h0]; simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    apply Complex.ext <;> simp [planeToC]
  · intro t ht z hz hP0
    have hdet_pos : 0 < (c₁ t).re * (c₂ t).im - (c₁ t).im * (c₂ t).re := by
      by_cases hle : t ≤ 1 / 2
      · dsimp only [c₁, c₂]; simp only [hle, ↓reduceIte]
        set a1 : ℝ := (1 - 2 * t) * ‖v₁‖ + 2 * t
        set a2 : ℝ := (1 - 2 * t) * α
        set b2 : ℝ := (1 - 2 * t) * β + 2 * t
        have ha1 : 0 < a1 := by
          have : 0 ≤ 1 - 2 * t := by linarith
          by_cases ht0 : t = 0
          · dsimp only [a1]; rw [ht0]; linarith
          · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            dsimp only [a1]; nlinarith
        have hb2 : 0 < b2 := by
          have : 0 ≤ 1 - 2 * t := by linarith
          by_cases ht0 : t = 0
          · dsimp only [b2]; rw [ht0]; linarith
          · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            dsimp only [b2]; nlinarith
        have hcalc : ((a1 : ℂ) * u₁).re * ((a2 : ℂ) * u₁ + (b2 : ℂ) * u₂).im -
            ((a1 : ℂ) * u₁).im * ((a2 : ℂ) * u₁ + (b2 : ℂ) * u₂).re = a1 * b2 := by
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
            u₂, Complex.I_re, Complex.I_im, one_mul, zero_sub, zero_add]
          linear_combination a1 * b2 * hu1_sq
        rw [hcalc]; exact mul_pos ha1 hb2
      · dsimp only [c₁, c₂]; simp only [hle, ↓reduceIte]
        set w := Complex.exp ((((2 - 2 * t) * θ : ℝ) : ℂ) * Complex.I)
        have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
          have h := Complex.normSq_eq_norm_sq w
          rw [Complex.normSq_apply, hw_norm] at h; linarith
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          zero_mul, one_mul, zero_sub, zero_add]
        linarith
    have hre : z.1 * (c₁ t).re + z.2 * (c₂ t).re = 0 := by
      have := congrArg Complex.re hP0
      simpa [P] using this
    have him : z.1 * (c₁ t).im + z.2 * (c₂ t).im = 0 := by
      have := congrArg Complex.im hP0
      simpa [P] using this
    have hz1 : z.1 * ((c₁ t).re * (c₂ t).im - (c₁ t).im * (c₂ t).re) = 0 := by
      linear_combination (c₂ t).im * hre - (c₂ t).re * him
    have hz2 : z.2 * ((c₁ t).re * (c₂ t).im - (c₁ t).im * (c₂ t).re) = 0 := by
      linear_combination -(c₁ t).im * hre + (c₁ t).re * him
    exact hz (Prod.ext ((mul_eq_zero.mp hz1).resolve_right hdet_pos.ne')
      ((mul_eq_zero.mp hz2).resolve_right hdet_pos.ne'))

/-- Unit direction of a planar vector with optional orientation reversal (`true` = `+1`, `false` = `-1`). -/
def unitDir (pos : Bool) (z : ℝ × ℝ) : ℂ :=
  if pos then planeToC z / (‖planeToC z‖ : ℂ) else star (planeToC z / (‖planeToC z‖ : ℂ))

theorem norm_unitDir (pos : Bool) {z : ℝ × ℝ} (hz : z ≠ (0, 0)) : ‖unitDir pos z‖ = 1 := by
  have hn : 0 < ‖planeToC z‖ := planeToC_norm_pos hz
  cases pos <;> simp [unitDir, Complex.norm_real, div_self hn.ne']

theorem unitDir_mul_star_self (pos : Bool) {z : ℝ × ℝ} (hz : z ≠ (0, 0)) :
    unitDir pos z * star (unitDir pos z) = 1 := by
  have h1 : ‖unitDir pos z‖ = 1 := norm_unitDir pos hz
  have h2 := Complex.mul_conj (unitDir pos z)
  rw [Complex.normSq_eq_norm_sq, h1] at h2
  simpa using h2

/-- Elementary dipole map on `ℝ × ℝ` supported inside `{z | ‖planeToC z‖ < r}` with punctures at
`(0, 0)` and `b` (`0 < ‖planeToC b‖` and `4 * ‖planeToC b‖ < r`):
- equals `1` outside `{z | ‖planeToC z‖ < r}`;
- equals `planeToC (L z) / ‖planeToC (L z)‖` near `(0, 0)`;
- has a simple puncture of opposite orientation `!(decide (0 < detPlane L))` at `b` with continuous
  unit-norm prefactor! -/
theorem dipole_map {r : ℝ} (_hr : 0 < r) {b : ℝ × ℝ}
    (hb_pos : 0 < ‖planeToC b‖) (hb_lt : 4 * ‖planeToC b‖ < r)
    (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
    ∃ D : (ℝ × ℝ) → ℂ,
      ContinuousOn D ({(0, 0), b}ᶜ) ∧
      (∀ z : ℝ × ℝ, z ≠ (0, 0) → z ≠ b → ‖D z‖ = 1) ∧
      (∀ z : ℝ × ℝ, r ≤ ‖planeToC z‖ → D z = 1) ∧
      (∀ z : ℝ × ℝ, z ≠ (0, 0) → ‖planeToC z‖ ≤ ‖planeToC b‖ / 4 →
        D z = planeToC (L z) / (‖planeToC (L z)‖ : ℂ)) ∧
      (∃ u : (ℝ × ℝ) → ℂ, ContinuousAt u b ∧ ‖u b‖ = 1 ∧
        ∀ z : ℝ × ℝ, z ≠ b → ‖planeToC (z - b)‖ ≤ ‖planeToC b‖ / 4 →
          D z = u z * unitDir (!decide (0 < detPlane (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))) (z - b)) := by
  -- First prove the positive-determinant case, then apply conjugation when `detPlane L < 0`!
  have hpos_case : ∀ (L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)), 0 < detPlane L₀ →
      ∃ D : (ℝ × ℝ) → ℂ,
        ContinuousOn D ({(0, 0), b}ᶜ) ∧
        (∀ z : ℝ × ℝ, z ≠ (0, 0) → z ≠ b → ‖D z‖ = 1) ∧
        (∀ z : ℝ × ℝ, r ≤ ‖planeToC z‖ → D z = 1) ∧
        (∀ z : ℝ × ℝ, z ≠ (0, 0) → ‖planeToC z‖ ≤ ‖planeToC b‖ / 4 →
          D z = planeToC (L₀ z) / (‖planeToC (L₀ z)‖ : ℂ)) ∧
        (∃ u : (ℝ × ℝ) → ℂ, ContinuousAt u b ∧ ‖u b‖ = 1 ∧
          ∀ z : ℝ × ℝ, z ≠ b → ‖planeToC (z - b)‖ ≤ ‖planeToC b‖ / 4 →
            D z = u z * unitDir false (z - b)) := by
    intro L₀ hdet₀
    let d : ℝ := ‖planeToC b‖
    let c₀ : ℂ := star (-planeToC b / (d : ℂ))
    have hc0_norm : ‖c₀‖ = 1 := by
      dsimp only [c₀, d]
      rw [norm_star, norm_div, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hb_pos.le, div_self hb_pos.ne']
    have hc0_sq : c₀.re ^ 2 + c₀.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq c₀
      rw [Complex.normSq_apply, hc0_norm] at h; linarith
    have hc0_mul : star c₀ * c₀ = 1 := by
      have h := Complex.mul_conj c₀
      rw [Complex.normSq_eq_norm_sq, hc0_norm, mul_comm] at h
      simpa [Complex.star_def] using h
    -- Rotate `L₀` by `star c₀` (a rotation in `SO(2)`, preserving `detPlane > 0`)!
    let rotC : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ((c₀.re • ContinuousLinearMap.fst ℝ ℝ ℝ) + (c₀.im • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (((-c₀.im) • ContinuousLinearMap.fst ℝ ℝ ℝ) + (c₀.re • ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hrotC_eq : ∀ z : ℝ × ℝ, planeToC (rotC z) = star c₀ * planeToC z := by
      intro z; apply Complex.ext <;> (simp [planeToC, rotC]; try ring)
    let L₁ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := rotC.comp L₀
    have hdet₁ : 0 < detPlane L₁ := by
      have h1 : detPlane L₁ = (c₀.re ^ 2 + c₀.im ^ 2) * detPlane L₀ := by
        dsimp only [detPlane, L₁, rotC]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul]
        ring
      rw [h1, hc0_sq, one_mul]; exact hdet₀
    obtain ⟨P, hP_cont, hP0, hP1, hP_ne⟩ := gl2_pos_path_to_id L₁ hdet₁
    let s₁ : (ℝ × ℝ) → ℝ := fun z => clamp01 ((‖planeToC z‖ - d / 4) / (d / 4))
    let s₂ : (ℝ × ℝ) → ℝ := fun z => clamp01 ((‖planeToC z‖ - 2 * d) / (r - 2 * d))
    have hs1_cont : Continuous s₁ :=
      continuous_clamp01.comp (((planeToC.continuous.norm).sub continuous_const).div_const _)
    have hs2_cont : Continuous s₂ :=
      continuous_clamp01.comp (((planeToC.continuous.norm).sub continuous_const).div_const _)
    let v : (ℝ × ℝ) → ℂ := fun z => P (s₁ z) z
    let w : (ℝ × ℝ) → ℂ := fun z => -planeToC b + (s₁ z : ℂ) * planeToC z
    have hv_cont : Continuous v := hP_cont.comp (hs1_cont.prodMk continuous_id)
    have hw_cont : Continuous w :=
      continuous_const.add ((Complex.continuous_ofReal.comp hs1_cont).mul planeToC.continuous)
    have hv_ne : ∀ z : ℝ × ℝ, z ≠ (0, 0) → v z ≠ 0 := fun z hz =>
      hP_ne (s₁ z) (clamp01_mem _) z hz
    have hw_ne : ∀ z : ℝ × ℝ, z ≠ b → w z ≠ 0 := by
      intro z hzb
      by_cases hle : ‖planeToC z‖ ≤ d / 2
      · intro h0
        have h1 : (s₁ z : ℂ) * planeToC z = planeToC b := by linear_combination h0
        have hnorm := congrArg (fun x : ℂ => ‖x‖) h1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (clamp01_mem _).1] at hnorm
        have hs1_le : s₁ z ≤ 1 := (clamp01_mem _).2
        have : s₁ z * ‖planeToC z‖ ≤ 1 * (d / 2) :=
          mul_le_mul hs1_le hle (norm_nonneg _) zero_le_one
        change s₁ z * ‖planeToC z‖ = d at hnorm
        linarith
      · push Not at hle
        have hs1_1 : s₁ z = 1 := clamp01_of_one_le (by
          rw [le_div_iff₀ (by positivity : 0 < d / 4)]; linarith)
        have hw_eq : w z = planeToC (z - b) := by
          dsimp only [w]; rw [hs1_1, Complex.ofReal_one, one_mul, map_sub]; ring
        rw [hw_eq]
        exact mt (planeToC_eq_zero_iff (z - b)).mp (sub_ne_zero.mpr hzb)
    let raw : (ℝ × ℝ) → ℂ := fun z => (v z / (‖v z‖ : ℂ)) * star (w z / (‖w z‖ : ℂ))
    have hraw_norm : ∀ z : ℝ × ℝ, z ≠ (0, 0) → z ≠ b → ‖raw z‖ = 1 := by
      intro z hz hzb
      have hvn : 0 < ‖v z‖ := norm_pos_iff.mpr (hv_ne z hz)
      have hwn : 0 < ‖w z‖ := norm_pos_iff.mpr (hw_ne z hzb)
      simp [raw, Complex.norm_real, div_self hvn.ne', div_self hwn.ne']
    let blended : (ℝ × ℝ) → ℂ := fun z => ((1 - s₂ z : ℝ) : ℂ) * raw z + (s₂ z : ℂ) * 1
    have hbl_ne : ∀ z : ℝ × ℝ, z ≠ (0, 0) → z ≠ b → blended z ≠ 0 := by
      intro z hz hzb
      by_cases hle : ‖planeToC z‖ ≤ 2 * d
      · have hs2_0 : s₂ z = 0 := clamp01_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        have hbl_eq : blended z = raw z := by simp [blended, hs2_0]
        rw [hbl_eq]; intro h0; have := hraw_norm z hz hzb; rw [h0, norm_zero] at this; norm_num at this
      · push Not at hle
        have hs1_1 : s₁ z = 1 := clamp01_of_one_le (by
          rw [le_div_iff₀ (by positivity : 0 < d / 4)]; linarith)
        have hv_eq : v z = planeToC z := by dsimp only [v]; rw [hs1_1]; exact hP1 z
        have hw_eq : w z = planeToC (z - b) := by
          dsimp only [w]; rw [hs1_1, Complex.ofReal_one, one_mul, map_sub]; ring
        have hvn : 0 < ‖v z‖ := norm_pos_iff.mpr (hv_ne z hz)
        have hwn : 0 < ‖w z‖ := norm_pos_iff.mpr (hw_ne z hzb)
        have hre_pos : 0 < (raw z).re := by
          have hnum : 0 < (planeToC z * star (planeToC (z - b))).re := by
            have h1 : planeToC z * star (planeToC (z - b)) =
                planeToC z * star (planeToC z) - planeToC z * star (planeToC b) := by
              rw [map_sub, star_sub, mul_sub]
            have h2 : (planeToC z * star (planeToC z)).re = ‖planeToC z‖ ^ 2 := by
              have hc := Complex.mul_conj (planeToC z)
              rw [Complex.normSq_eq_norm_sq] at hc
              have hre := congrArg Complex.re hc
              rw [Complex.ofReal_re] at hre
              simpa [Complex.star_def] using hre
            have h3 : (planeToC z * star (planeToC b)).re ≤ ‖planeToC z‖ * d := by
              calc (planeToC z * star (planeToC b)).re
                  ≤ ‖planeToC z * star (planeToC b)‖ := Complex.re_le_norm _
                _ = ‖planeToC z‖ * d := by rw [norm_mul, norm_star]
            rw [h1, Complex.sub_re, h2]; nlinarith
          have hraw_eq : raw z = (planeToC z * star (planeToC (z - b))) / ((‖v z‖ * ‖w z‖ : ℝ) : ℂ) := by
            dsimp only [raw]
            rw [hv_eq, hw_eq, star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
              ← hv_eq, ← hw_eq]
            push_cast; ring
          rw [hraw_eq, Complex.div_ofReal_re]
          exact div_pos hnum (mul_pos hvn hwn)
        have hbl_re : 0 < (blended z).re := by
          dsimp only [blended]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, mul_one]
          have hs2_mem := clamp01_mem ((‖planeToC z‖ - 2 * d) / (r - 2 * d))
          change 0 ≤ s₂ z ∧ s₂ z ≤ 1 at hs2_mem
          by_cases h1 : s₂ z = 1
          · rw [h1]; norm_num
          · have hlt1 : s₂ z < 1 := lt_of_le_of_ne hs2_mem.2 h1
            nlinarith
        intro h0; rw [h0, Complex.zero_re] at hbl_re; linarith
    let D : (ℝ × ℝ) → ℂ := fun z => blended z / (‖blended z‖ : ℂ)
    refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      have hz0 : z ≠ (0, 0) := fun h => hz (Or.inl h)
      have hzb : z ≠ b := fun h => hz (Or.inr h)
      have hraw_at : ContinuousAt raw z :=
        (hv_cont.continuousAt.div (Complex.continuous_ofReal.comp hv_cont.norm).continuousAt
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hv_ne z hz0)))).mul
        (Complex.continuous_conj.continuousAt.comp
          (hw_cont.continuousAt.div (Complex.continuous_ofReal.comp hw_cont.norm).continuousAt
            (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw_ne z hzb)))))
      have hbl_at : ContinuousAt blended z :=
        ((Complex.continuous_ofReal.comp (continuous_const.sub hs2_cont)).continuousAt.mul hraw_at).add
          ((Complex.continuous_ofReal.comp hs2_cont).continuousAt.mul continuousAt_const)
      exact (hbl_at.div (Complex.continuous_ofReal.continuousAt.comp hbl_at.norm)
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hbl_ne z hz0 hzb)))).continuousWithinAt
    · intro z hz hzb
      have hn : 0 < ‖blended z‖ := norm_pos_iff.mpr (hbl_ne z hz hzb)
      simp [D, Complex.norm_real, div_self hn.ne']
    · intro z hzr
      have hs2_1 : s₂ z = 1 := clamp01_of_one_le (by
        rw [le_div_iff₀ (by linarith : 0 < r - 2 * d)]; linarith)
      simp [D, blended, hs2_1]
    · intro z hz hle
      have hs1_0 : s₁ z = 0 := clamp01_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      have hs2_0 : s₂ z = 0 := clamp01_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have hv_eq : v z = star c₀ * planeToC (L₀ z) := by
        dsimp only [v]; rw [hs1_0, hP0 z]; exact hrotC_eq (L₀ z)
      have hw_eq : w z = -planeToC b := by simp [w, hs1_0]
      have hraw_eq : raw z = planeToC (L₀ z) / (‖planeToC (L₀ z)‖ : ℂ) := by
        dsimp only [raw]; rw [hv_eq, hw_eq]
        have hvn : ‖star c₀ * planeToC (L₀ z)‖ = ‖planeToC (L₀ z)‖ := by
          rw [norm_mul, norm_star, hc0_norm, one_mul]
        have hwn : ‖-planeToC b‖ = d := by rw [norm_neg]
        rw [hvn, hwn]
        change (star c₀ * planeToC (L₀ z) / (‖planeToC (L₀ z)‖ : ℂ)) * c₀ = _
        calc (star c₀ * planeToC (L₀ z) / (‖planeToC (L₀ z)‖ : ℂ)) * c₀
            = (star c₀ * c₀) * (planeToC (L₀ z) / (‖planeToC (L₀ z)‖ : ℂ)) := by ring
          _ = planeToC (L₀ z) / (‖planeToC (L₀ z)‖ : ℂ) := by rw [hc0_mul, one_mul]
      have hL0_ne : L₀ z ≠ (0, 0) := by
        intro h0
        have h0C : planeToC (0, 0) = 0 := map_zero planeToC
        have := hv_ne z hz; rw [hv_eq, h0, h0C, mul_zero] at this; exact this rfl
      have hbl_eq : blended z = raw z := by simp [blended, hs2_0]
      have hraw_n : ‖raw z‖ = 1 := by
        rw [hraw_eq]
        have hn := planeToC_norm_pos hL0_ne
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn.le, div_self hn.ne']
      show blended z / (‖blended z‖ : ℂ) = planeToC (L₀ z) / (‖planeToC (L₀ z)‖ : ℂ)
      rw [hbl_eq, hraw_n, Complex.ofReal_one, div_one, hraw_eq]
    · refine ⟨fun z => planeToC z / (‖planeToC z‖ : ℂ), ?_, ?_, ?_⟩
      · exact planeToC.continuous.continuousAt.div
          (Complex.continuous_ofReal.comp planeToC.continuous.norm).continuousAt
          (Complex.ofReal_ne_zero.mpr hb_pos.ne')
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb_pos.le, div_self hb_pos.ne']
      · intro z hzb hdist
        have hnorm_lo : 3 * d / 4 ≤ ‖planeToC z‖ := by
          have htri : d ≤ ‖planeToC z‖ + ‖planeToC (z - b)‖ := by
            have : planeToC b = planeToC z - planeToC (z - b) := by rw [map_sub]; ring
            calc d = ‖planeToC z - planeToC (z - b)‖ := by rw [← this]
              _ ≤ ‖planeToC z‖ + ‖planeToC (z - b)‖ := norm_sub_le _ _
          linarith
        have hnorm_hi : ‖planeToC z‖ ≤ 5 * d / 4 := by
          have htri : ‖planeToC z‖ ≤ d + ‖planeToC (z - b)‖ := by
            have : planeToC z = planeToC b + planeToC (z - b) := by rw [map_sub]; ring
            calc ‖planeToC z‖ = ‖planeToC b + planeToC (z - b)‖ := by rw [← this]
              _ ≤ d + ‖planeToC (z - b)‖ := norm_add_le _ _
          linarith
        have hs1_1 : s₁ z = 1 := clamp01_of_one_le (by
          rw [le_div_iff₀ (by positivity : 0 < d / 4)]; linarith)
        have hs2_0 : s₂ z = 0 := clamp01_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        have hv_eq : v z = planeToC z := by dsimp only [v]; rw [hs1_1]; exact hP1 z
        have hw_eq : w z = planeToC (z - b) := by
          dsimp only [w]; rw [hs1_1, Complex.ofReal_one, one_mul, map_sub]; ring
        have hz0 : z ≠ (0, 0) := by
          intro h
          have h0C : planeToC (0, 0) = 0 := map_zero planeToC
          rw [h, h0C, norm_zero] at hnorm_lo; linarith
        have hbl_eq : blended z = raw z := by simp [blended, hs2_0]
        have hrn : ‖raw z‖ = 1 := hraw_norm z hz0 hzb
        show blended z / (‖blended z‖ : ℂ) = (planeToC z / (‖planeToC z‖ : ℂ)) * unitDir false (z - b)
        rw [hbl_eq, hrn, Complex.ofReal_one, div_one]
        simp [raw, hv_eq, hw_eq, unitDir]
  -- Dispatch on the sign of `detPlane L`:
  have hdet_ne : detPlane (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ≠ 0 := detPlane_ne_zero_of_equiv L
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · have hdec : decide (0 < detPlane (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) = false :=
      decide_eq_false (not_lt.mpr hneg.le)
    rw [hdec]; simp only [Bool.not_false]
    let L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := conjPlane.comp (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    have hdet₀ : 0 < detPlane L₀ := by
      have h1 : detPlane L₀ = -detPlane (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
        simp [detPlane, L₀, conjPlane]; ring
      linarith
    obtain ⟨D₀, hD0_cont, hD0_norm, hD0_out, hD0_zero, u₀, hu0_cont, hu0_norm, hD0_b⟩ :=
      hpos_case L₀ hdet₀
    refine ⟨fun z => star (D₀ z),
      Complex.continuous_conj.comp_continuousOn hD0_cont,
      fun z hz hzb => by dsimp only; rw [norm_star]; exact hD0_norm z hz hzb,
      fun z hzr => by dsimp only; rw [hD0_out z hzr, star_one],
      fun z hz hle => ?_,
      ⟨fun z => star (u₀ z), Complex.continuous_conj.continuousAt.comp hu0_cont,
        by dsimp only; rw [norm_star]; exact hu0_norm, fun z hzb hdist => ?_⟩⟩
    · dsimp only; rw [hD0_zero z hz hle]
      have hL0z : planeToC (L₀ z) = star (planeToC (L z)) := planeToC_conjPlane (L z)
      rw [hL0z, norm_star, star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
    · dsimp only; rw [hD0_b z hzb hdist, star_mul']
      simp [unitDir]
  · have hdec : decide (0 < detPlane (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) = true := decide_eq_true hpos
    rw [hdec]; simp only [Bool.not_true]
    exact hpos_case (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) hpos

/-- Cancellation lemma: if `T : ℝ × ℝ → ℝ × ℝ` has `T (0, 0) = (0, 0)` and invertible derivative
`L = fderiv T (0, 0)`, then `(planeToC (T z) / ‖planeToC (T z)‖) * star (planeToC (L z) / ‖planeToC (L z)‖) → 1`
as `z → (0, 0)` along punctured neighborhoods! -/
theorem dipole_cancel {T : (ℝ × ℝ) → (ℝ × ℝ)} {L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (hT0 : T (0, 0) = (0, 0))
    (hTd : HasFDerivAt T (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0)) :
    Tendsto
      (fun z : ℝ × ℝ =>
        (planeToC (T z) / (‖planeToC (T z)‖ : ℂ)) * star (planeToC (L z) / (‖planeToC (L z)‖ : ℂ)))
      (𝓝[≠] (0, 0)) (𝓝 1) := by
  have hnorm_equiv : ∀ z : ℝ × ℝ, ‖z‖ ≤ ‖planeToC z‖ ∧ ‖planeToC z‖ ≤ 2 * ‖z‖ := by
    intro z
    have h1 : |z.1| ≤ ‖planeToC z‖ := by
      simpa [planeToC_re] using Complex.abs_re_le_norm (planeToC z)
    have h2 : |z.2| ≤ ‖planeToC z‖ := by
      simpa [planeToC_im] using Complex.abs_im_le_norm (planeToC z)
    have hle1 : ‖z‖ ≤ ‖planeToC z‖ := by
      rw [Prod.norm_def]; exact max_le h1 h2
    have hle2 : ‖planeToC z‖ ≤ 2 * ‖z‖ := by
      have hsq : ‖planeToC z‖ ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
        rw [planeToC_norm_sq]
        have h1' : |z.1| ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
        have h2' : |z.2| ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
        have hs1 : z.1 ^ 2 ≤ ‖z‖ ^ 2 := by
          have := sq_le_sq' (by linarith [abs_nonneg z.1, norm_nonneg z]) h1'; rwa [sq_abs] at this
        have hs2 : z.2 ^ 2 ≤ ‖z‖ ^ 2 := by
          have := sq_le_sq' (by linarith [abs_nonneg z.2, norm_nonneg z]) h2'; rwa [sq_abs] at this
        nlinarith [sq_nonneg ‖z‖]
      nlinarith [norm_nonneg (planeToC z), norm_nonneg z]
    exact ⟨hle1, hle2⟩
  -- Coercivity of `L`: `c_L * ‖z‖ ≤ ‖planeToC (L z)‖` for `c_L = 1 / (‖L.symm‖ + 1) > 0`
  let cL : ℝ := 1 / (‖(L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1)
  have hcL_pos : 0 < cL := by positivity
  have hcoerc : ∀ z : ℝ × ℝ, cL * ‖z‖ ≤ ‖planeToC (L z)‖ := by
    intro z
    have h1 : ‖z‖ ≤ ‖(L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖L z‖ := by
      simpa using (L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm (L z)
    have h2 : ‖L z‖ ≤ ‖planeToC (L z)‖ := (hnorm_equiv (L z)).1
    have h3 : ‖z‖ ≤ (‖(L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1) * ‖planeToC (L z)‖ := by
      calc ‖z‖ ≤ ‖(L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖L z‖ := h1
        _ ≤ ‖(L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖planeToC (L z)‖ :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ ≤ (‖(L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1) * ‖planeToC (L z)‖ := by
            linarith [norm_nonneg (planeToC (L z))]
    rw [show cL * ‖z‖ = ‖z‖ / (‖(L.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1) by dsimp [cL]; ring,
      div_le_iff₀ (by positivity)]
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min (cL / 4) (ε * cL / 8)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hlit := Asymptotics.isLittleO_iff.mp hTd.isLittleO hη_pos
  rw [Filter.eventually_iff_exists_mem] at hlit
  obtain ⟨U, hU_nhds, hU_bound⟩ := hlit
  refine Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds hU_nhds) self_mem_nhdsWithin) ?_
  intro z ⟨hzU, hzne⟩
  have hzb := hU_bound z hzU
  have hsub0 : z - (0, 0) = z := sub_zero z
  have hsubT0 : T z - (0, 0) = T z := sub_zero (T z)
  rw [hT0, hsub0, hsubT0] at hzb
  have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  have hLz_pos : 0 < ‖planeToC (L z)‖ := lt_of_lt_of_le (mul_pos hcL_pos hzn_pos) (hcoerc z)
  have hdiff_C : ‖planeToC (T z) - planeToC (L z)‖ ≤ 2 * η * ‖z‖ := by
    rw [← map_sub]
    calc ‖planeToC (T z - L z)‖ ≤ 2 * ‖T z - L z‖ := (hnorm_equiv _).2
      _ ≤ 2 * (η * ‖z‖) := mul_le_mul_of_nonneg_left hzb (by norm_num)
      _ = 2 * η * ‖z‖ := by ring
  have hdiff_ratio : ‖planeToC (T z) - planeToC (L z)‖ ≤ (1 / 2) * ‖planeToC (L z)‖ := by
    have hη1 : η ≤ cL / 4 := min_le_left _ _
    have h1 : 2 * η * ‖z‖ ≤ (cL / 2) * ‖z‖ := by nlinarith
    have h2 : (cL / 2) * ‖z‖ ≤ (1 / 2) * ‖planeToC (L z)‖ := by linarith [hcoerc z]
    linarith
  have hTz_pos : 0 < ‖planeToC (T z)‖ := by
    have htri : ‖planeToC (L z)‖ ≤ ‖planeToC (T z) - planeToC (L z)‖ + ‖planeToC (T z)‖ := by
      calc ‖planeToC (L z)‖ = ‖(planeToC (L z) - planeToC (T z)) + planeToC (T z)‖ := by ring_nf
        _ ≤ ‖planeToC (L z) - planeToC (T z)‖ + ‖planeToC (T z)‖ := norm_add_le _ _
        _ = ‖planeToC (T z) - planeToC (L z)‖ + ‖planeToC (T z)‖ := by rw [norm_sub_rev]
    linarith
  -- Bound `dist (u₁ * star u₂) 1 = ‖u₁ - u₂‖ ≤ 2 * ‖w₁ - w₂‖ / ‖w₂‖ < ε`!
  set w₁ := planeToC (T z)
  set w₂ := planeToC (L z)
  set u₁ : ℂ := w₁ / (‖w₁‖ : ℂ)
  set u₂ : ℂ := w₂ / (‖w₂‖ : ℂ)
  have hu2_norm : ‖u₂‖ = 1 := by
    dsimp only [u₂]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hLz_pos.le, div_self hLz_pos.ne']
  have hu2_mul : u₂ * star u₂ = 1 := by
    have h := Complex.mul_conj u₂
    rw [Complex.normSq_eq_norm_sq, hu2_norm] at h; simpa using h
  have hdist_eq : dist (u₁ * star u₂) 1 = ‖u₁ - u₂‖ := by
    rw [dist_eq_norm, ← hu2_mul, ← sub_mul, norm_mul, norm_star, hu2_norm, mul_one]
  have hbound : ‖u₁ - u₂‖ ≤ 2 * ‖w₁ - w₂‖ / ‖w₂‖ := by
    have hsplit : u₁ - u₂ = (w₁ - w₂) / (‖w₂‖ : ℂ) +
        w₁ * (((‖w₂‖ - ‖w₁‖ : ℝ) : ℂ) / ((‖w₁‖ * ‖w₂‖ : ℝ) : ℂ)) := by
      dsimp only [u₁, u₂]
      have h1 : (‖w₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTz_pos.ne'
      have h2 : (‖w₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLz_pos.ne'
      push_cast; field_simp [h1, h2]; ring
    calc ‖u₁ - u₂‖
        ≤ ‖(w₁ - w₂) / (‖w₂‖ : ℂ)‖ + ‖w₁ * (((‖w₂‖ - ‖w₁‖ : ℝ) : ℂ) / ((‖w₁‖ * ‖w₂‖ : ℝ) : ℂ))‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = ‖w₁ - w₂‖ / ‖w₂‖ + |‖w₂‖ - ‖w₁‖| / ‖w₂‖ := by
          rw [norm_div, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hLz_pos.le, Real.norm_of_nonneg (mul_pos hTz_pos hLz_pos).le,
            Real.norm_eq_abs]
          congr 1; field_simp [hTz_pos.ne', hLz_pos.ne']
      _ ≤ ‖w₁ - w₂‖ / ‖w₂‖ + ‖w₁ - w₂‖ / ‖w₂‖ := by
          have habs : |‖w₂‖ - ‖w₁‖| ≤ ‖w₁ - w₂‖ := by
            rw [abs_sub_comm]; exact abs_norm_sub_norm_le w₁ w₂
          gcongr
      _ = 2 * ‖w₁ - w₂‖ / ‖w₂‖ := by ring
  show dist (u₁ * star u₂) 1 < ε
  rw [hdist_eq]
  have hη2 : η ≤ ε * cL / 8 := min_le_right _ _
  have hnum_lt : 2 * ‖w₁ - w₂‖ < ε * ‖w₂‖ := by
    have h1 : 2 * ‖w₁ - w₂‖ ≤ 4 * η * ‖z‖ := by linarith
    have h2 : 4 * η * ‖z‖ ≤ (ε * cL / 2) * ‖z‖ := by nlinarith
    have h3 : (ε * cL / 2) * ‖z‖ < ε * (cL * ‖z‖) := by nlinarith [mul_pos hcL_pos hzn_pos]
    have h4 : ε * (cL * ‖z‖) ≤ ε * ‖w₂‖ := mul_le_mul_of_nonneg_left (hcoerc z) hε.le
    linarith
  exact lt_of_le_of_lt hbound ((div_lt_iff₀ hLz_pos).mpr hnum_lt)

end PlanarDipole

/-! ## Section 4: Branch-Cut-Free Strip Monopole Map (`strip_monopole_map`) -/

section StripMonopole

/-- Explicit `S¹`-valued strip monopole map on `ℝ × ℝ \ {(0, 0)}`:
- equals `1` whenever `z.1 ≤ -1 ∨ 1 ≤ |z.2|`;
- equals `-planeToC z / ‖planeToC z‖` on `0 < ‖planeToC z‖ ≤ 1 / 4` (winding `+1` at `0`);
- equals `Complex.exp ((Real.pi * z.2 + Real.pi) * Complex.I)` on `z.1 ≥ 1 / 2 ∧ |z.2| ≤ 1`
  (winding `+1` across the vertical segment `y ∈ [-1, 1]`, independent of `x`). -/
def stripMonopoleMap (z : ℝ × ℝ) : ℂ :=
  let s : ℝ := clamp01 ((max |z.1| |z.2| - 1 / 4) / (1 / 4))
  let br : ℝ := clamp01 ((z.1 + 1 / 4) / (1 / 4))
  if 0 < z.2 then
    let θpos : ℝ := -Real.pi * clamp01 (1 - z.2) * br
    Complex.exp ((((1 - s) * Complex.arg (-planeToC z) + s * θpos : ℝ) : ℂ) * Complex.I)
  else
    let θneg : ℝ := Real.pi * clamp01 (1 + z.2) * br
    Complex.exp ((((1 - s) * Complex.arg (-planeToC z) + s * θneg : ℝ) : ℂ) * Complex.I)

theorem stripMonopoleMap_norm (z : ℝ × ℝ) : ‖stripMonopoleMap z‖ = 1 := by
  unfold stripMonopoleMap
  split_ifs <;> exact Complex.norm_exp_ofReal_mul_I _

theorem stripMonopoleMap_outside {z : ℝ × ℝ} (hz : z.1 ≤ -1 ∨ 1 ≤ |z.2|) :
    stripMonopoleMap z = 1 := by
  unfold stripMonopoleMap
  have hs1 : clamp01 ((max |z.1| |z.2| - 1 / 4) / (1 / 4)) = 1 := by
    apply clamp01_of_one_le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 4)]
    rcases hz with h1 | h2
    · have : 1 ≤ |z.1| := by rw [abs_of_nonpos (by linarith)]; linarith
      linarith [le_max_left |z.1| |z.2|]
    · linarith [le_max_right |z.1| |z.2|]
  dsimp only; rw [hs1, sub_self, zero_mul, zero_add, one_mul]
  split_ifs with hy
  · have hzero : -Real.pi * clamp01 (1 - z.2) * clamp01 ((z.1 + 1 / 4) / (1 / 4)) = 0 := by
      rcases hz with h1 | h2
      · rw [clamp01_of_le_zero (by linarith : (z.1 + 1 / 4) / (1 / 4) ≤ 0), mul_zero]
      · rw [abs_of_pos hy] at h2
        rw [clamp01_of_le_zero (by linarith : 1 - z.2 ≤ 0), mul_zero, zero_mul]
    rw [hzero]; simp
  · have hzero : Real.pi * clamp01 (1 + z.2) * clamp01 ((z.1 + 1 / 4) / (1 / 4)) = 0 := by
      rcases hz with h1 | h2
      · rw [clamp01_of_le_zero (by linarith : (z.1 + 1 / 4) / (1 / 4) ≤ 0), mul_zero]
      · push Not at hy
        rw [abs_of_nonpos hy] at h2
        rw [clamp01_of_le_zero (by linarith : 1 + z.2 ≤ 0), mul_zero, zero_mul]
    rw [hzero]; simp

theorem stripMonopoleMap_near_zero {z : ℝ × ℝ} (hz : z ≠ (0, 0)) (hle : ‖planeToC z‖ ≤ 1 / 4) :
    stripMonopoleMap z = -planeToC z / (‖planeToC z‖ : ℂ) := by
  have hs0 : clamp01 ((max |z.1| |z.2| - 1 / 4) / (1 / 4)) = 0 := by
    apply clamp01_of_le_zero
    have h1 : |z.1| ≤ ‖planeToC z‖ := by simpa [planeToC_re] using Complex.abs_re_le_norm (planeToC z)
    have h2 : |z.2| ≤ ‖planeToC z‖ := by simpa [planeToC_im] using Complex.abs_im_le_norm (planeToC z)
    have hmax : max |z.1| |z.2| ≤ 1 / 4 := max_le (h1.trans hle) (h2.trans hle)
    linarith
  have hunit : Complex.exp ((Complex.arg (-planeToC z) : ℂ) * Complex.I) =
      -planeToC z / (‖planeToC z‖ : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (-planeToC z)
    have hn : ‖-planeToC z‖ ≠ 0 := by rw [norm_neg]; exact (planeToC_norm_pos hz).ne'
    rw [norm_neg] at h hn
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hn) (by rw [mul_comm]; exact h)
  unfold stripMonopoleMap
  dsimp only; rw [hs0]
  split_ifs <;> simpa using hunit

theorem stripMonopoleMap_right {z : ℝ × ℝ} (hx : 1 / 2 ≤ z.1) (hy : |z.2| ≤ 1) :
    stripMonopoleMap z = Complex.exp (((Real.pi * z.2 + Real.pi : ℝ) : ℂ) * Complex.I) := by
  have hs1 : clamp01 ((max |z.1| |z.2| - 1 / 4) / (1 / 4)) = 1 := by
    apply clamp01_of_one_le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 4)]
    have : 1 / 2 ≤ |z.1| := by rw [abs_of_pos (by linarith)]; linarith
    linarith [le_max_left |z.1| |z.2|]
  have hbr1 : clamp01 ((z.1 + 1 / 4) / (1 / 4)) = 1 := by
    apply clamp01_of_one_le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
  unfold stripMonopoleMap
  dsimp only; rw [hs1, hbr1, sub_self, zero_mul, zero_add, one_mul, mul_one]
  split_ifs with hpos
  · have hy1 : z.2 ≤ 1 := (le_abs_self z.2).trans hy
    have hc : clamp01 (1 - z.2) = 1 - z.2 := by
      unfold clamp01
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [hc]
    have hdiff : ((-Real.pi * (1 - z.2) : ℝ) : ℂ) * Complex.I =
        ((Real.pi * z.2 + Real.pi : ℝ) : ℂ) * Complex.I + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · push Not at hpos
    have hy1 : -1 ≤ z.2 := by linarith [(abs_le.mp hy).1]
    have hc : clamp01 (1 + z.2) = 1 + z.2 := by
      unfold clamp01
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [hc]
    congr 1; push_cast; ring

/-- `stripMonopoleMap` is continuous on the entire punctured plane `{(0, 0)}ᶜ`. -/
theorem stripMonopoleMap_continuousOn : ContinuousOn stripMonopoleMap ({(0, 0)}ᶜ) := by
  intro z hz
  have hz_ne : z ≠ (0, 0) := hz
  let s : (ℝ × ℝ) → ℝ := fun p => clamp01 ((max |p.1| |p.2| - 1 / 4) / (1 / 4))
  let br : (ℝ × ℝ) → ℝ := fun p => clamp01 ((p.1 + 1 / 4) / (1 / 4))
  let θpos : (ℝ × ℝ) → ℝ := fun p => -Real.pi * clamp01 (1 - p.2) * br p
  let θneg : (ℝ × ℝ) → ℝ := fun p => Real.pi * clamp01 (1 + p.2) * br p
  have hs_cont : Continuous s :=
    continuous_clamp01.comp (((continuous_fst.abs.max continuous_snd.abs).sub continuous_const).div_const _)
  have hbr_cont : Continuous br :=
    continuous_clamp01.comp ((continuous_fst.add continuous_const).div_const _)
  have hθp_cont : Continuous θpos :=
    (continuous_const.mul (continuous_clamp01.comp (continuous_const.sub continuous_snd))).mul hbr_cont
  have hθn_cont : Continuous θneg :=
    (continuous_const.mul (continuous_clamp01.comp (continuous_const.add continuous_snd))).mul hbr_cont
  have hpos_branch : ∀ p : ℝ × ℝ, 0 < p.2 →
      stripMonopoleMap p =
        Complex.exp ((((1 - s p) * Complex.arg (-planeToC p) + s p * θpos p : ℝ) : ℂ) * Complex.I) := by
    intro p hp; simp [stripMonopoleMap, hp, s, br, θpos]
  have hneg_branch : ∀ p : ℝ × ℝ, p.2 ≤ 0 →
      stripMonopoleMap p =
        Complex.exp ((((1 - s p) * Complex.arg (-planeToC p) + s p * θneg p : ℝ) : ℂ) * Complex.I) := by
    intro p hp; simp [stripMonopoleMap, not_lt.mpr hp, s, br, θneg]
  suffices hca : ContinuousAt stripMonopoleMap z from hca.continuousWithinAt
  rcases lt_trichotomy (0 : ℝ) z.2 with hy_pos | hy_zero | hy_neg
  · -- Open upper half-plane `y > 0`
    have harg_at : ContinuousAt (fun p : ℝ × ℝ => Complex.arg (-planeToC p)) z := by
      have hsl : -planeToC z ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; right; simp [planeToC_im, hy_pos.ne']
      exact (Complex.continuousAt_arg hsl).comp (g := Complex.arg) (f := fun p => -planeToC p)
        planeToC.continuous.neg.continuousAt
    have hcont_f : ContinuousAt
        (fun p : ℝ × ℝ => Complex.exp ((((1 - s p) * Complex.arg (-planeToC p) + s p * θpos p : ℝ) : ℂ) * Complex.I)) z :=
      Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp
          (((continuous_const.sub hs_cont).continuousAt.mul harg_at).add
            (hs_cont.continuousAt.mul hθp_cont.continuousAt))).mul continuousAt_const)
    refine hcont_f.congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hy_pos] with p hp
    exact (hpos_branch p hp).symm
  · -- Horizontal axis `y = 0`: split on `z.1 < 0` vs `z.1 > 0`!
    have hx_ne : z.1 ≠ 0 := fun h => hz_ne (Prod.ext h hy_zero.symm)
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
    · -- `z.1 < 0, z.2 = 0`: `arg(-planeToC p) → 0`, `s p * θpos p → 0`, `s p * θneg p → 0`!
      have hsl : -planeToC z ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; left; simp [planeToC_re]; linarith
      have harg_at : ContinuousAt (fun p : ℝ × ℝ => Complex.arg (-planeToC p)) z :=
        (Complex.continuousAt_arg hsl).comp (g := Complex.arg) (f := fun p => -planeToC p)
          planeToC.continuous.neg.continuousAt
      have harg_z : Complex.arg (-planeToC z) = 0 := by
        have h1 : -planeToC z = ((-z.1 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [planeToC, ← hy_zero]
        rw [h1]; exact Complex.arg_ofReal_of_nonneg (by linarith)
      have hs_br_zero : s z * br z = 0 := by
        by_cases hq : z.1 ≤ -1 / 4
        · have hbr0 : br z = 0 := clamp01_of_le_zero (by linarith : (z.1 + 1 / 4) / (1 / 4) ≤ 0)
          rw [hbr0, mul_zero]
        · push Not at hq
          have hs0 : s z = 0 := clamp01_of_le_zero (by
            have h1 : |z.1| < 1 / 4 := by rw [abs_of_neg hx_neg]; linarith
            have h2 : |z.2| = 0 := by rw [← hy_zero, abs_zero]
            have hmax : max |z.1| |z.2| ≤ 1 / 4 := max_le h1.le (by linarith)
            linarith)
          rw [hs0, zero_mul]
      have hsp_z : s z * θpos z = 0 := by
        dsimp only [θpos]; calc s z * (-Real.pi * clamp01 (1 - z.2) * br z)
            = (-Real.pi * clamp01 (1 - z.2)) * (s z * br z) := by ring
          _ = 0 := by rw [hs_br_zero, mul_zero]
      have hsn_z : s z * θneg z = 0 := by
        dsimp only [θneg]; calc s z * (Real.pi * clamp01 (1 + z.2) * br z)
            = (Real.pi * clamp01 (1 + z.2)) * (s z * br z) := by ring
          _ = 0 := by rw [hs_br_zero, mul_zero]
      have hval_z : stripMonopoleMap z = 1 := by
        rw [hneg_branch z (by linarith), harg_z, hsn_z]; simp
      have ht_pos : Tendsto
          (fun p : ℝ × ℝ => Complex.exp ((((1 - s p) * Complex.arg (-planeToC p) + s p * θpos p : ℝ) : ℂ) * Complex.I))
          (𝓝 z) (𝓝 1) := by
        have hc : ContinuousAt
            (fun p : ℝ × ℝ => Complex.exp ((((1 - s p) * Complex.arg (-planeToC p) + s p * θpos p : ℝ) : ℂ) * Complex.I)) z :=
          Complex.continuous_exp.continuousAt.comp
            ((Complex.continuous_ofReal.continuousAt.comp
              (((continuous_const.sub hs_cont).continuousAt.mul harg_at).add
                (hs_cont.continuousAt.mul hθp_cont.continuousAt))).mul continuousAt_const)
        simpa [harg_z, hsp_z] using hc.tendsto
      have ht_neg : Tendsto
          (fun p : ℝ × ℝ => Complex.exp ((((1 - s p) * Complex.arg (-planeToC p) + s p * θneg p : ℝ) : ℂ) * Complex.I))
          (𝓝 z) (𝓝 1) := by
        have hc : ContinuousAt
            (fun p : ℝ × ℝ => Complex.exp ((((1 - s p) * Complex.arg (-planeToC p) + s p * θneg p : ℝ) : ℂ) * Complex.I)) z :=
          Complex.continuous_exp.continuousAt.comp
            ((Complex.continuous_ofReal.continuousAt.comp
              (((continuous_const.sub hs_cont).continuousAt.mul harg_at).add
                (hs_cont.continuousAt.mul hθn_cont.continuousAt))).mul continuousAt_const)
        simpa [harg_z, hsn_z] using hc.tendsto
      rw [ContinuousAt, hval_z, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp ht_pos ε hε, Metric.tendsto_nhds.mp ht_neg ε hε] with p hp1 hp2
      by_cases hy : 0 < p.2
      · rwa [hpos_branch p hy]
      · rwa [hneg_branch p (not_lt.mp hy)]
    · -- `z.1 > 0, z.2 = 0`: on `{p | 0 < p.1}`, `arg(-planeToC p) = arcsin(p.2 / ‖planeToC p‖) ± π`!
      have hbr_z : br z = 1 := clamp01_of_one_le (by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 4)]; linarith)
      have hθp_z : θpos z = -Real.pi := by
        dsimp only [θpos]; rw [← hy_zero, sub_zero, clamp01_of_one_le le_rfl, hbr_z]; ring
      have hθn_z : θneg z = Real.pi := by
        dsimp only [θneg]; rw [← hy_zero, add_zero, clamp01_of_one_le le_rfl, hbr_z]; ring
      have hratio_cont : ContinuousAt (fun p : ℝ × ℝ => p.2 / ‖planeToC p‖) z :=
        continuous_snd.continuousAt.div planeToC.continuous.norm.continuousAt (planeToC_norm_pos hz_ne).ne'
      have harcsin_t : Tendsto (fun p : ℝ × ℝ => Real.arcsin (p.2 / ‖planeToC p‖)) (𝓝 z) (𝓝 0) := by
        have h1 : Tendsto (fun p : ℝ × ℝ => Real.arcsin (p.2 / ‖planeToC p‖)) (𝓝 z)
            (𝓝 (Real.arcsin (z.2 / ‖planeToC z‖))) :=
          (Real.continuous_arcsin.continuousAt.comp (g := Real.arcsin) hratio_cont).tendsto
        rw [← hy_zero, zero_div, Real.arcsin_zero] at h1
        exact h1
      have hval_z : stripMonopoleMap z = -1 := by
        rw [hneg_branch z (by linarith), hθn_z]
        have harg_z : Complex.arg (-planeToC z) = Real.pi := by
          rw [Complex.arg]
          have hre_neg : ¬ (0 : ℝ) ≤ (-planeToC z).re := by simp [planeToC_re]; linarith
          have him_nn : (0 : ℝ) ≤ (-planeToC z).im := by simp [planeToC_im, ← hy_zero]
          simp only [hre_neg, him_nn, ↓reduceIte, neg_neg, planeToC_im, ← hy_zero, zero_div,
            Real.arcsin_zero, zero_add]
        rw [harg_z]
        have heq : (1 - s z) * Real.pi + s z * Real.pi = Real.pi := by ring
        rw [heq]; exact Complex.exp_pi_mul_I
      have ht_pos : Tendsto
          (fun p : ℝ × ℝ =>
            Complex.exp ((((1 - s p) * (Real.arcsin (p.2 / ‖planeToC p‖) - Real.pi) + s p * θpos p : ℝ) : ℂ) * Complex.I))
          (𝓝 z) (𝓝 (-1)) := by
        have h_ang : Tendsto
            (fun p : ℝ × ℝ => (1 - s p) * (Real.arcsin (p.2 / ‖planeToC p‖) - Real.pi) + s p * θpos p)
            (𝓝 z) (𝓝 (-Real.pi)) := by
          have h1 : Tendsto
              (fun p : ℝ × ℝ => (1 - s p) * (Real.arcsin (p.2 / ‖planeToC p‖) - Real.pi) + s p * θpos p)
              (𝓝 z) (𝓝 ((1 - s z) * (0 - Real.pi) + s z * θpos z)) :=
            ((continuous_const.sub hs_cont).continuousAt.tendsto.mul
              (harcsin_t.sub tendsto_const_nhds)).add
              (hs_cont.continuousAt.tendsto.mul hθp_cont.continuousAt.tendsto)
          rw [hθp_z] at h1
          have heq : (1 - s z) * (0 - Real.pi) + s z * -Real.pi = -Real.pi := by ring
          rwa [heq] at h1
        have h2 := (Complex.continuous_exp.continuousAt.tendsto.comp
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp h_ang).mul
            (tendsto_const_nhds (x := Complex.I))))
        have hexp : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
          rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        rwa [hexp] at h2
      have ht_neg : Tendsto
          (fun p : ℝ × ℝ =>
            Complex.exp ((((1 - s p) * (Real.arcsin (p.2 / ‖planeToC p‖) + Real.pi) + s p * θneg p : ℝ) : ℂ) * Complex.I))
          (𝓝 z) (𝓝 (-1)) := by
        have h_ang : Tendsto
            (fun p : ℝ × ℝ => (1 - s p) * (Real.arcsin (p.2 / ‖planeToC p‖) + Real.pi) + s p * θneg p)
            (𝓝 z) (𝓝 Real.pi) := by
          have h1 : Tendsto
              (fun p : ℝ × ℝ => (1 - s p) * (Real.arcsin (p.2 / ‖planeToC p‖) + Real.pi) + s p * θneg p)
              (𝓝 z) (𝓝 ((1 - s z) * (0 + Real.pi) + s z * θneg z)) :=
            ((continuous_const.sub hs_cont).continuousAt.tendsto.mul
              (harcsin_t.add tendsto_const_nhds)).add
              (hs_cont.continuousAt.tendsto.mul hθn_cont.continuousAt.tendsto)
          rw [hθn_z] at h1
          have heq : (1 - s z) * (0 + Real.pi) + s z * Real.pi = Real.pi := by ring
          rwa [heq] at h1
        have h2 := (Complex.continuous_exp.continuousAt.tendsto.comp
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp h_ang).mul
            (tendsto_const_nhds (x := Complex.I))))
        rwa [Complex.exp_pi_mul_I] at h2
      rw [ContinuousAt, hval_z, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hx_pos,
        Metric.tendsto_nhds.mp ht_pos ε hε, Metric.tendsto_nhds.mp ht_neg ε hε] with p hpx hp1 hp2
      have hre_neg : ¬ (0 : ℝ) ≤ (-planeToC p).re := by simp [planeToC_re]; linarith
      by_cases hy : 0 < p.2
      · rw [hpos_branch p hy]
        have harg : Complex.arg (-planeToC p) = Real.arcsin (p.2 / ‖planeToC p‖) - Real.pi := by
          rw [Complex.arg]
          have him : ¬ (0 : ℝ) ≤ (-planeToC p).im := by simp [planeToC_im]; linarith
          simp only [hre_neg, him, ↓reduceIte, neg_neg, norm_neg, planeToC_im]
        rwa [harg]
      · push Not at hy
        rw [hneg_branch p hy]
        have harg : Complex.arg (-planeToC p) = Real.arcsin (p.2 / ‖planeToC p‖) + Real.pi := by
          rw [Complex.arg]
          have him : (0 : ℝ) ≤ (-planeToC p).im := by simp [planeToC_im]; linarith
          simp only [hre_neg, him, ↓reduceIte, neg_neg, norm_neg, planeToC_im]
        rwa [harg]
  · -- Open lower half-plane `y < 0`
    have harg_at : ContinuousAt (fun p : ℝ × ℝ => Complex.arg (-planeToC p)) z := by
      have hsl : -planeToC z ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; right; simp [planeToC_im, hy_neg.ne]
      exact (Complex.continuousAt_arg hsl).comp (g := Complex.arg) (f := fun p => -planeToC p)
        planeToC.continuous.neg.continuousAt
    have hcont_f : ContinuousAt
        (fun p : ℝ × ℝ => Complex.exp ((((1 - s p) * Complex.arg (-planeToC p) + s p * θneg p : ℝ) : ℂ) * Complex.I)) z :=
      Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp
          (((continuous_const.sub hs_cont).continuousAt.mul harg_at).add
            (hs_cont.continuousAt.mul hθn_cont.continuousAt))).mul continuousAt_const)
    refine hcont_f.congr ?_
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hy_neg] with p hp
    exact (hneg_branch p hp.le).symm

end StripMonopole

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
