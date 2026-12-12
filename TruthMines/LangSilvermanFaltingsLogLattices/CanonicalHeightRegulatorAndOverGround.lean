/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Canonical Height Regulators, Non-Weakening `OverGround` Reduction, and Uniform Torsion Deduction

This module formalizes and analyzes the Néron–Tate canonical-height, regulator, and rational-point
generation structure of Levent Alpöge's December 7, 2026 `LangSilvermanConjecture.lean`
(lines 318–378):

1. **Monotonicity of `module` & `Generates` and Non-Weakening 3-to-2 Reduction of `OverGround`
   (`alpogeModule_mono`, `alpogeGenerates_mono`, `alpogeOverGround_iff_two_clause`)**:
   Alpöge's `OverGround` statement (lines 369–373) asserts a 3-clause conjunction with the same
   constant `B = (2 * [K : ℚ]) ^ ack 32 A.dim`:
   - Clause 1: `∀ P, Generates {P} → Over A (B * canon P)`,
   - Clause 2: `∀ t, Generates {Q | canon Q ≤ t} → Over A (B * t)`, and
   - Clause 3: `∀ (r : ℕ) (P : Fin r → RationalPoint A), LinearIndependent ℤ P → Generates (Set.range P) → Over A ((B * r) ^ r * reg P)`.
   Because `{P} ⊆ {Q | canon Q ≤ canon P}` and `AddSubgroup.closure` is monotone, Clause 2
   unconditionally implies Clause 1 with the **exact same constant `B`**, reducing `OverGround`
   without weakening from 3 clauses to 2 clauses.
2. **Unconditional Vanishing of `canon` on Torsion Points & Exclusion of Cyclic Torsion Generation
   (`alpogeCanon_eq_zero_of_isOfFinAddOrder`, `not_alpogeGenerates_singleton_of_isOfFinAddOrder`)**:
   Without assuming convergence of `n ↦ height (n • P) / n²` on general points, every torsion point
   `P` (`IsOfFinAddOrder P`) has a finite `ℕ`-multiple orbit, so `height (n • P) / n² → 0` as
   `n → ∞` and `alpogeCanon height P = 0` unconditionally. Consequently, because both `Below A H`
   (line 338) and `Over A H` (line 367) enforce `1 ≤ H`, any abelian variety satisfying Clause 1
   cannot admit a torsion point `P` with `Generates {P}`.
3. **Exact Rank-1 Néron–Tate Regulator Identity (`alpogeReg_fin_one_eq_canon_of_tendsto`,
   `linearIndependent_fin_one_int_iff_not_isOfFinAddOrder`)**:
   Whenever `n ↦ height (n • P) / n²` converges to `L`, `alpogeCanon height P = L`,
   `alpogeCanon height ((2 : ℕ) • P) = 4 * alpogeCanon height P`, and the `1 × 1` Néron–Tate
   regulator `alpogeReg height ![P]` equals `alpogeCanon height P`, so Clause 3 at rank `r = 1`
   matches `(B : ℝ) * alpogeCanon height P` on every non-torsion generator `P`.
4. **`HeightGap` Unconditionally Implies the Uniform Torsion Bound `#(A(K)_tors) ≤ B`
   (`torsionSubgroup_rank_int_eq_zero`, `alpogeHeightGap_imp_torsion_encard_le`)**:
   Specializing Alpöge's `HeightGap` lattice-point bound (line 356) at rank `r = 0` and height
   threshold `T = 0` on the torsion subgroup `torsionAddSubgroup M` (which has `ℤ`-rank `0` and
   on which `alpogeCanon height P = 0 ≤ 0` holds unconditionally for every point) proves
   `{P : M | IsOfFinAddOrder P}.encard ≤ (B : ℕ)` — deducing uniform polynomial-in-`[K : ℚ]`
   torsion finiteness directly from `HeightGap`.
-/

set_option autoImplicit false

namespace TruthMines.LangSilvermanFaltingsLogLattices

open scoped BigOperators Classical
open Filter Topology

/-! ## 1. Verbatim `LangSilvermanConjecture.CanonicalHeights` definitions -/

/-- Verbatim endomorphism-closed subgroup `CanonicalHeights.module` (`LangSilvermanConjecture.lean`
line 323), parameterized by an additive group `M` (modeling `RationalPoint A`) and a set
`EndSet : Set (M →+ M)` of group endomorphisms (modeling `IsMonHom f : A.toOver ⟶ A.toOver`). -/
def alpogeModule {M : Type*} [AddCommGroup M] (EndSet : Set (M →+ M)) (S : Set M) :
    AddSubgroup M :=
  AddSubgroup.closure {Q : M | ∃ P ∈ S, ∃ f ∈ EndSet, Q = f P}

/-- Verbatim Zariski-open generation predicate `CanonicalHeights.Generates`
(`LangSilvermanConjecture.lean` line 326), parameterized by a family of nonempty Zariski opens
indexed by `Ω` with membership relation `IsMember : M → Ω → Prop`. -/
def AlpogeGenerates {M Ω : Type*} [AddCommGroup M]
    (EndSet : Set (M →+ M)) (IsMember : M → Ω → Prop) (S : Set M) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ ∀ U : Ω, ∃ Q : M, n • Q ∈ alpogeModule EndSet S ∧ IsMember Q U

/-- Verbatim canonical height `CanonicalHeights.Embedding.canon`
(`LangSilvermanConjecture.lean` line 333). -/
noncomputable def alpogeCanon {M : Type*} [AddCommGroup M] (height : M → ℝ) (P : M) : ℝ :=
  limUnder atTop fun n : ℕ => height (n • P) / (n : ℝ) ^ 2

/-- Verbatim Néron–Tate regulator `CanonicalHeights.Embedding.reg`
(`LangSilvermanConjecture.lean` line 335). -/
noncomputable def alpogeReg {M : Type*} [AddCommGroup M] {r : ℕ}
    (height : M → ℝ) (P : Fin r → M) : ℝ :=
  (Matrix.of fun i j =>
    (alpogeCanon height (P i + P j) - alpogeCanon height (P i) - alpogeCanon height (P j)) / 2).det

/-- Verbatim 3-clause body of `CanonicalHeights.PolynomialBounds.OverGround`
(`LangSilvermanConjecture.lean` lines 369–373) for fixed abelian-variety data `(M, EndSet, IsMember,
height, OverPred, B)`. -/
def AlpogeOverGroundAt {M Ω : Type*} [AddCommGroup M]
    (EndSet : Set (M →+ M)) (IsMember : M → Ω → Prop)
    (height : M → ℝ) (OverPred : ℝ → Prop) (B : ℕ) : Prop :=
  (∀ P : M, AlpogeGenerates EndSet IsMember ({P} : Set M) →
      OverPred ((B : ℝ) * alpogeCanon height P)) ∧
    (∀ t : ℝ, AlpogeGenerates EndSet IsMember {Q : M | alpogeCanon height Q ≤ t} →
      OverPred ((B : ℝ) * t)) ∧
    (∀ (r : ℕ) (P : Fin r → M), LinearIndependent ℤ P →
      AlpogeGenerates EndSet IsMember (Set.range P) →
      OverPred (((B * r : ℕ) : ℝ) ^ r * alpogeReg height P))

/-- Verbatim 2-clause body of `CanonicalHeights.PolynomialBounds.HeightGap`
(`LangSilvermanConjecture.lean` lines 355–357) for fixed data `(M, height, B)`. -/
def AlpogeHeightGapAt {M : Type*} [AddCommGroup M]
    (height : M → ℝ) (B : ℕ) : Prop :=
  (∀ P : M, ¬ IsOfFinAddOrder P → 1 ≤ (B : ℝ) * alpogeCanon height P) ∧
    ∀ (r T : ℕ) (Γ : AddSubgroup M), Module.rank ℤ Γ ≤ (r : Cardinal) →
      {P : M | P ∈ Γ ∧ alpogeCanon height P ≤ (T : ℝ)}.encard ≤
        ((B * (Nat.sqrt (B * T) + 1) ^ r : ℕ) : ℕ∞)

/-! ## 2. Monotonicity and non-weakening 3-to-2 reduction of `OverGround` -/

/-- Monotonicity of `alpogeModule` in the generating subset `S`. -/
theorem alpogeModule_mono {M : Type*} [AddCommGroup M] (EndSet : Set (M →+ M))
    {S₁ S₂ : Set M} (hsub : S₁ ⊆ S₂) :
    alpogeModule EndSet S₁ ≤ alpogeModule EndSet S₂ := by
  unfold alpogeModule
  refine AddSubgroup.closure_mono ?_
  rintro Q ⟨P, hP, f, hf, rfl⟩
  exact ⟨P, hsub hP, f, hf, rfl⟩

/-- Monotonicity of `AlpogeGenerates` in the generating subset `S`. -/
theorem alpogeGenerates_mono {M Ω : Type*} [AddCommGroup M]
    (EndSet : Set (M →+ M)) (IsMember : M → Ω → Prop)
    {S₁ S₂ : Set M} (hsub : S₁ ⊆ S₂)
    (hgen : AlpogeGenerates EndSet IsMember S₁) :
    AlpogeGenerates EndSet IsMember S₂ := by
  rcases hgen with ⟨n, hn, hU⟩
  refine ⟨n, hn, fun U => ?_⟩
  rcases hU U with ⟨Q, hQ_mem, hQ_open⟩
  exact ⟨Q, alpogeModule_mono EndSet hsub hQ_mem, hQ_open⟩

/-- **Non-Weakening 3-to-2 Reduction of `LangSilvermanConjecture.OverGround`**:
Clause 2 (`∀ t, Generates {Q | canon Q ≤ t} → Over A (B * t)`) unconditionally implies Clause 1
(`∀ P, Generates {P} → Over A (B * canon P)`) with the **exact same constant `B`**, so the
3-clause `AlpogeOverGroundAt` conjunction is equivalent without weakening to Clauses 2 and 3. -/
theorem alpogeOverGround_iff_two_clause {M Ω : Type*} [AddCommGroup M]
    (EndSet : Set (M →+ M)) (IsMember : M → Ω → Prop)
    (height : M → ℝ) (OverPred : ℝ → Prop) (B : ℕ) :
    AlpogeOverGroundAt EndSet IsMember height OverPred B ↔
      ((∀ t : ℝ, AlpogeGenerates EndSet IsMember {Q : M | alpogeCanon height Q ≤ t} →
          OverPred ((B : ℝ) * t)) ∧
        (∀ (r : ℕ) (P : Fin r → M), LinearIndependent ℤ P →
          AlpogeGenerates EndSet IsMember (Set.range P) →
          OverPred (((B * r : ℕ) : ℝ) ^ r * alpogeReg height P))) := by
  refine ⟨fun h => ⟨h.2.1, h.2.2⟩, fun ⟨hcl2, hcl3⟩ => ⟨?_, hcl2, hcl3⟩⟩
  intro P hgenP
  have hsub : ({P} : Set M) ⊆ {Q : M | alpogeCanon height Q ≤ alpogeCanon height P} := by
    intro Q hQ
    show alpogeCanon height Q ≤ alpogeCanon height P
    rw [Set.mem_singleton_iff.mp hQ]
  exact hcl2 (alpogeCanon height P) (alpogeGenerates_mono EndSet IsMember hsub hgenP)

/-! ## 3. Unconditional torsion vanishing of `canon` and exclusion of cyclic torsion generation -/

/-- **Unconditional Convergence & Vanishing of `alpogeCanon` on Torsion Points**:
for **every** additive group `M`, **every** function `height : M → ℝ`, and **every** torsion
element `P : M` (`IsOfFinAddOrder P`), `height (n • P) / n² → 0` as `n → ∞` and
`alpogeCanon height P = 0` unconditionally (without assuming Néron–Tate limit existence on general
points). -/
theorem alpogeCanon_eq_zero_of_isOfFinAddOrder {M : Type*} [AddCommGroup M]
    (height : M → ℝ) {P : M} (htors : IsOfFinAddOrder P) :
    Tendsto (fun n : ℕ => height (n • P) / (n : ℝ) ^ 2) atTop (𝓝 0) ∧
      alpogeCanon height P = 0 := by
  obtain ⟨m, hm_pos, hm_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp htors
  let B_max : ℝ := ∑ r ∈ Finset.range m, |height (r • P)|
  have hB_nonneg : 0 ≤ B_max :=
    Finset.sum_nonneg fun r _ => abs_nonneg _
  have hbound : ∀ n : ℕ, |height (n • P)| ≤ B_max := by
    intro n
    have hmod_eq : n • P = (n % m) • P := by
      conv_lhs => rw [← Nat.div_add_mod n m]
      rw [add_nsmul, mul_nsmul P m (n / m), hm_zero, smul_zero, zero_add]
    rw [hmod_eq]
    have hmem : n % m ∈ Finset.range m := Finset.mem_range.mpr (Nat.mod_lt n hm_pos)
    exact Finset.single_le_sum (fun r _ => abs_nonneg (height (r • P))) hmem
  have htend : Tendsto (fun n : ℕ => height (n • P) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (B_max / ε) + 1, fun n hn => ?_⟩
    have hn_pos_nat : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
    have hn_sq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
      nlinarith
    have hceil_lt : B_max / ε < (n : ℝ) := by
      have hle : B_max / ε ≤ (Nat.ceil (B_max / ε) : ℝ) := Nat.le_ceil _
      have hlt_nat : (Nat.ceil (B_max / ε) : ℝ) < (n : ℝ) := by
        exact_mod_cast (show Nat.ceil (B_max / ε) < n by omega)
      linarith
    have hB_lt : B_max < ε * (n : ℝ) := (div_lt_iff₀' hε).mp hceil_lt
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn_sq_pos]
    calc |height (n • P)| / (n : ℝ) ^ 2
        ≤ B_max / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right (hbound n) (le_of_lt hn_sq_pos)
      _ ≤ B_max / (n : ℝ) :=
          div_le_div_of_nonneg_left hB_nonneg hn_pos hn_le_sq
      _ < (ε * (n : ℝ)) / (n : ℝ) :=
          div_lt_div_of_pos_right hB_lt hn_pos
      _ = ε := mul_div_cancel_right₀ ε (ne_of_gt hn_pos)
  exact ⟨htend, htend.limUnder_eq⟩

/-- **Torsion Points Cannot Cyclically Generate Positive-Dimensional Abelian Varieties under
`LangSilverman` or `OverGround`**:
whenever `OverPred` enforces Alpöge's `1 ≤ H` floor (true of both `Below A H` and `Over A H` in
`LangSilvermanConjecture.lean`, lines 338 and 367) and singleton generation implies
`OverPred (B * canon P)`, no torsion point `P` (`IsOfFinAddOrder P`) can satisfy
`AlpogeGenerates EndSet IsMember {P}`. -/
theorem not_alpogeGenerates_singleton_of_isOfFinAddOrder
    {M Ω : Type*} [AddCommGroup M]
    (EndSet : Set (M →+ M)) (IsMember : M → Ω → Prop)
    (height : M → ℝ) (OverPred : ℝ → Prop) (B : ℕ)
    (hfloor : ∀ H : ℝ, OverPred H → 1 ≤ H)
    (hcl1 : ∀ P : M, AlpogeGenerates EndSet IsMember ({P} : Set M) →
      OverPred ((B : ℝ) * alpogeCanon height P))
    {P : M} (htors : IsOfFinAddOrder P) :
    ¬ AlpogeGenerates EndSet IsMember ({P} : Set M) := by
  intro hgen
  have hover := hcl1 P hgen
  rw [(alpogeCanon_eq_zero_of_isOfFinAddOrder height htors).2, mul_zero] at hover
  have h1le0 : (1 : ℝ) ≤ 0 := hfloor 0 hover
  linarith

/-! ## 4. Exact rank-1 Néron–Tate regulator identity -/

/-- A `1`-element tuple `![P] : Fin 1 → M` is `ℤ`-linearly independent if and only if `P` is not a
torsion point (`¬ IsOfFinAddOrder P`). -/
theorem linearIndependent_fin_one_int_iff_not_isOfFinAddOrder
    {M : Type*} [AddCommGroup M] (P : M) :
    LinearIndependent ℤ ![P] ↔ ¬ IsOfFinAddOrder P := by
  rw [Fintype.linearIndependent_iff]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_zero, Finset.sum_singleton,
    Fin.forall_fin_one]
  constructor
  · intro hli htors
    obtain ⟨m, hm_pos, hm_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp htors
    have hz : ((m : ℤ) • P) = 0 := by simpa [natCast_zsmul] using hm_zero
    have hm0 : (m : ℤ) = 0 := hli (fun _ => (m : ℤ)) hz
    omega
  · intro hnot_tors g hg
    by_contra hc_ne
    let c : ℤ := g 0
    have hc0 : c ≠ 0 := hc_ne
    have hnat_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc0
    have hnsmul0 : c.natAbs • P = 0 := by
      rcases Int.natAbs_eq c with hpos | hneg
      · have : (c.natAbs : ℤ) • P = 0 := by dsimp [c]; rwa [← hpos]
        simpa [natCast_zsmul] using this
      · have : (-(c.natAbs : ℤ)) • P = 0 := by dsimp [c]; rwa [← hneg]
        rw [neg_zsmul, neg_eq_zero] at this
        simpa [natCast_zsmul] using this
    exact hnot_tors (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c.natAbs, hnat_pos, hnsmul0⟩)

/-- **Exact Rank-1 Néron–Tate Regulator Collapse under Limit Convergence**:
whenever `Tendsto (fun n : ℕ => height (n • P) / (n : ℝ) ^ 2) atTop (𝓝 L)`,
1. `alpogeCanon height P = L`,
2. `alpogeCanon height ((2 : ℕ) • P) = 4 * L`, and
3. the `1 × 1` regulator `alpogeReg height ![P]` equals `alpogeCanon height P` (and hence
   `((B * 1 : ℕ) : ℝ) ^ 1 * alpogeReg height ![P] = (B : ℝ) * alpogeCanon height P`). -/
theorem alpogeReg_fin_one_eq_canon_of_tendsto {M : Type*} [AddCommGroup M]
    (height : M → ℝ) {P : M} {L : ℝ}
    (htend : Tendsto (fun n : ℕ => height (n • P) / (n : ℝ) ^ 2) atTop (𝓝 L)) :
    alpogeCanon height P = L ∧
      alpogeCanon height ((2 : ℕ) • P) = 4 * L ∧
      alpogeReg height ![P] = alpogeCanon height P := by
  have hcanon1 : alpogeCanon height P = L := htend.limUnder_eq
  have hsubseq :
      Tendsto (fun n : ℕ => height ((2 * n) • P) / ((2 * n : ℕ) : ℝ) ^ 2) atTop (𝓝 L) :=
    htend.comp (tendsto_atTop_atTop_of_monotone (fun a b hab => by omega)
      (fun b => ⟨b, by omega⟩))
  have hscale4 := hsubseq.const_mul (4 : ℝ)
  have htend2 :
      Tendsto (fun n : ℕ => height (n • ((2 : ℕ) • P)) / (n : ℝ) ^ 2) atTop (𝓝 (4 * L)) := by
    refine hscale4.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnsmul : (2 * n) • P = n • ((2 : ℕ) • P) := mul_nsmul P 2 n
    rw [hnsmul]
    push_cast
    field_simp [hn_ne]
    ring
  have hcanon2 : alpogeCanon height ((2 : ℕ) • P) = 4 * L := htend2.limUnder_eq
  refine ⟨hcanon1, hcanon2, ?_⟩
  unfold alpogeReg
  simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.of_apply, Matrix.cons_val_zero]
  have htwo : P + P = (2 : ℕ) • P := (two_nsmul P).symm
  rw [htwo, hcanon2, hcanon1]
  ring

/-! ## 5. `HeightGap` unconditionally implies the uniform torsion bound `#(A(K)_tors) ≤ B` -/

/-- The torsion subgroup `{P : M | IsOfFinAddOrder P}` of a commutative additive group `M`. -/
def torsionAddSubgroup (M : Type*) [AddCommGroup M] : AddSubgroup M where
  carrier := {P : M | IsOfFinAddOrder P}
  zero_mem' := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, one_nsmul 0⟩
  add_mem' := fun {a b} ha hb => by
    obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ha
    obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hb
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * n, Nat.mul_pos hm_pos hn_pos, ?_⟩
    rw [nsmul_add, mul_nsmul a m n, hm0, smul_zero, mul_comm m n, mul_nsmul b n m, hn0,
      smul_zero, add_zero]
  neg_mem' := fun {a} ha => by
    obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ha
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm_pos, ?_⟩
    rw [smul_neg, hm0, neg_zero]

/-- Every torsion additive subgroup has `ℤ`-rank `0` (`Module.rank ℤ (torsionAddSubgroup M) = 0`). -/
theorem torsionSubgroup_rank_int_eq_zero (M : Type*) [AddCommGroup M] :
    Module.rank ℤ (torsionAddSubgroup M) = 0 := by
  rw [← nonpos_iff_eq_zero, Module.rank_def]
  refine ciSup_le' fun ⟨s, hs⟩ => ?_
  have hs_empty : s = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.2
    have hli := hs.linearIndependent
    rw [linearIndependent_iff'] at hli
    have hsum0 : ∑ i ∈ ({⟨x, hx⟩} : Finset s), (m : ℤ) • (i : torsionAddSubgroup M) = 0 := by
      simp only [Finset.sum_singleton]
      ext
      simpa [natCast_zsmul] using hm0
    have hm_int0 : (m : ℤ) = 0 := hli ({⟨x, hx⟩} : Finset s) (fun _ => (m : ℤ)) hsum0 ⟨x, hx⟩
      (Finset.mem_singleton_self _)
    omega
  simp [hs_empty]

/-- **`LangSilvermanConjecture.HeightGap` Unconditionally Implies Uniform Torsion Finiteness**:
for **every** additive group `M`, **every** height function `height : M → ℝ`, and **every**
constant `B : ℕ`, `AlpogeHeightGapAt height B` implies
`{P : M | IsOfFinAddOrder P}.encard ≤ (B : ℕ)`. -/
theorem alpogeHeightGap_imp_torsion_encard_le {M : Type*} [AddCommGroup M]
    (height : M → ℝ) (B : ℕ)
    (hgap : AlpogeHeightGapAt height B) :
    {P : M | IsOfFinAddOrder P}.encard ≤ (B : ℕ∞) := by
  have hrank : Module.rank ℤ (torsionAddSubgroup M) ≤ ((0 : ℕ) : Cardinal) := by
    simp [torsionSubgroup_rank_int_eq_zero]
  have h0 := hgap.2 0 0 (torsionAddSubgroup M) hrank
  have hset_eq :
      {P : M | P ∈ torsionAddSubgroup M ∧ alpogeCanon height P ≤ ((0 : ℕ) : ℝ)} =
        {P : M | IsOfFinAddOrder P} := by
    ext P
    change (P ∈ torsionAddSubgroup M ∧ alpogeCanon height P ≤ ((0 : ℕ) : ℝ)) ↔ IsOfFinAddOrder P
    rw [Nat.cast_zero]
    refine ⟨fun h => h.1, fun htors => ⟨htors, ?_⟩⟩
    rw [(alpogeCanon_eq_zero_of_isOfFinAddOrder height htors).2]
  rw [hset_eq] at h0
  simpa using h0

end TruthMines.LangSilvermanFaltingsLogLattices
