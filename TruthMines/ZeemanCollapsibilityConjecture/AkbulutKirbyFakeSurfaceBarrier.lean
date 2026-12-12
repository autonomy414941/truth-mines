import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Akbulut–Kirby Fake Surfaces and the Embedded-Disk Complexity-Reduction Barrier

By Ivan Dynnikov (*On Zeeman's collapsibility conjecture for non-standard polyhedra*,
`arXiv:2608.23331`, August 2026), Zeeman's Collapsibility Conjecture (`K × I ↘ pt`) and the
topological / stable Andrews–Curtis Conjecture (`3`-deformability of contractible `2`-polyhedra)
reduce unconditionally to **closed fake surfaces** (standard `2`-polyhedra with triple-line edges
and tetrahedral `K_4` vertex links).

In January 2026, L. Fagan, Y. Qiu, and Z. Wang (*Stable Andrews–Curtis conjecture via fake
surfaces and Zeeman conjecture*, `arXiv:2412.12293v2`) proved Zeeman's conjecture and stable
Andrews–Curtis triviality for all contractible closed fake surfaces of true-vertex complexity
`t ≤ 5` (extended computationally to `t ≤ 6`) via two local `3`-deformations — the **trivial
embedded-disk move** (`Δt = k - 4` for `k ≥ 2`) and the **nontrivial embedded-disk move**
(`Δt = k - 3` for `k ≥ 2`) — governed by their `8`-criterion **Complexity Reduction Lemma**
(`arXiv:2412.12293v2`, Section 4.1, Lemma 7) and best-first search (`Algorithm 3`).

In November 2026, L. Fagan and J. McCammond (*Fake surfaces for some potential Andrews–Curtis
counterexamples*, `arXiv:2611.31420v1`, Theorem A & Section 4) constructed for every `n ≥ 3` an
explicit `(2n + 1)`-vertex closed fake surface and special polyhedron `Y_{2n+1}` `3`-deformation
equivalent to the contractible Akbulut–Kirby presentation `2`-complex `X_n` of
`AK_n = ⟨a, b | aba = bab, a^n = b^(n+1)⟩`, establishing `Y_7` (`n = 3`, `7` true vertices) as a
minimal-complexity potential counterexample whose Zeeman and Andrews–Curtis status is open.

This module proves four machine-checked theorems across the entire infinite family `Y_{2n+1}`
(`n ≥ 3`):

1. **Closed Fake Surface, Special Polyhedron, and `ℤ`-Acyclicity Certification (`n ≥ 3`)**
   (`akFace_isClosedEmbeddedPolygon`, `akEdgeIncidenceCount_eq_three`,
    `akVertexCornerCount_eq_one`, `akEulerChar_eq_one`,
    `akBoundary1_comp_akBoundary2_eq_zero`, `akBoundary2_injective`):
   Every `Y_{2n+1}` (`n ≥ 3`) has `2n + 1` vertices with exact `K_4` vertex links, `2(2n + 1)`
   edges of exact triple-line incidence `3`, `2n + 2` embedded polygonal `2`-cells (two `4`-gons,
   `2n - 3` `5`-gons, two `6`-gons, and one `(2n + 1)`-gon), Euler characteristic `1`, and
   vanishing integral `2`-cycles (`H_2(Y_{2n+1}; ℤ) = 0`).
2. **Normal `T`-Bundle Monodromy Holonomy and Minimal `Y_7` Certification**
   (`akFaceTBundleIsTrivial_three`, `akClosedFormTBundleTrivial_of_length_ne_five`):
   Defines the intrinsic `ℤ/2ℤ` normal-fiber holonomy `akFaceTBundleIsTrivial` induced by the
   `K_4` vertex links around every `2`-cell, certifies the closed-form holonomy spectrum on the
   minimal open `7`-vertex surface `Y_7` (`n = 3`: nontrivial Möbius `T`-bundle exclusively on
   pentagons `3` and `4`, trivial `T`-bundle on both `4`-gons, both `6`-gons, the `7`-gon, and
   pentagon `0`), and proves that all non-pentagonal faces satisfy `akClosedFormTBundleTrivial`
   for every `n ≥ 3` (while the obstructions in Sections 5 and 6 hold unconditionally for every
   `T`-bundle assignment `tb : AkFaceIndex n → Bool`, including `akFaceTBundleIsTrivial n`).
3. **Sharp Pairwise Face-Intersection Bounds & Universal Failure of Fagan–Qiu–Wang Lemma 7 (`n ≥ 3`)**
   (`akFourGons_disjoint_edges`, `akFourGons_disjoint_vertices`,
    `akFourGon_fiveGon_sharedEdges_card_le_one`, `akDistinctFaces_sharedEdges_card_le_two`,
    `not_fqwComplexityReductionLemma_akFakeSurface`):
   For every `n ≥ 3`, the two `4`-gons of `Y_{2n+1}` are edge-disjoint (and vertex-disjoint for
   `n ≥ 4`), every `4`-gon and `5`-gon share at most `1` edge (because the unique shift `q - 1`
   with `2`-edge `S`-overlap is occupied by the two `6`-gons `n - 2` and `2n - 1`), any two
   distinct faces share at most `2` edges, and **all `8` criteria of Fagan–Qiu–Wang's Complexity
   Reduction Lemma fail simultaneously on `Y_{2n+1}` for every `n ≥ 3`**.
4. **Universal `1`-Step and `2`-Step Embedded-Disk Move Complexity Floor (`∀ n ≥ 3`)**
   (`akFakeSurface_oneStep_complexity_ge`, `akFakeSurface_twoStep_complexity_ge`):
   Under the exact operational semantics of Fagan–Qiu–Wang's trivial and nontrivial embedded-disk
   moves (`Algorithms 1 & 2`, including `1`-vertex loop moves), **no `1`-step or `2`-step sequence
   of embedded-disk moves starting from `Y_{2n+1}` (`n ≥ 3`) can reduce true-vertex complexity
   below `2n + 1`**.
-/

set_option autoImplicit false

namespace TruthMines.ZeemanCollapsibilityConjecture

open scoped BigOperators

/-! ## Section 1: Cyclic Cayley `1`-Skeleton and Polygonal `2`-Cells of `Y_{2n+1}` -/

/-- Number of true vertices `m = 2n + 1` of the Akbulut–Kirby fake surface `Y_{2n+1}`. -/
abbrev akOrder (n : ℕ) : ℕ := 2 * n + 1

/-- True vertices `ℤ / (2n + 1)ℤ` of `Y_{2n+1}`. -/
abbrev AkVertex (n : ℕ) := Fin (akOrder n)

/-- Directed edges of `Cay(ℤ/(2n+1)ℤ, {1, 2})`:
`(false, r)` is the loop edge `e_r : r → r + 1`; `(true, r)` is the circle edge `s_r : r → r + 2`. -/
abbrev AkEdge (n : ℕ) := Bool × AkVertex n

/-- Index type `Fin (2n + 2)` of the `2n + 2` cellular `2`-cells of `Y_{2n+1}`. -/
abbrev AkFaceIndex (n : ℕ) := Fin (2 * n + 2)

/-- Cyclic shift `(v + k) mod (2n + 1)` on `AkVertex n`. -/
def akShift {n : ℕ} (v : AkVertex n) (k : ℕ) : AkVertex n :=
  ⟨(v.1 + k) % akOrder n, Nat.mod_lt _ (by dsimp [akOrder]; omega)⟩

/-- Forward cyclic distance `(w - v) mod (2n + 1)` in `{0, ..., 2n}`. -/
def akDist {n : ℕ} (v w : AkVertex n) : ℕ :=
  (w.1 + akOrder n - v.1) % akOrder n

lemma akDist_lt {n : ℕ} (v w : AkVertex n) : akDist v w < akOrder n :=
  Nat.mod_lt _ (by dsimp [akOrder]; omega)

@[simp]
lemma akShift_zero {n : ℕ} (v : AkVertex n) : akShift v 0 = v := by
  ext; dsimp [akShift]; exact Nat.mod_eq_of_lt v.2

lemma akShift_add {n : ℕ} (v : AkVertex n) (k₁ k₂ : ℕ) :
    akShift (akShift v k₁) k₂ = akShift v (k₁ + k₂) := by
  ext; dsimp [akShift]; rw [Nat.mod_add_mod, Nat.add_assoc]

lemma akShift_akDist {n : ℕ} (v w : AkVertex n) :
    akShift v (akDist v w) = w := by
  ext
  dsimp [akShift, akDist]
  rw [Nat.add_mod_mod]
  have hv : v.1 < akOrder n := v.2
  have hw : w.1 < akOrder n := w.2
  have hEq : v.1 + (w.1 + akOrder n - v.1) = w.1 + akOrder n := by omega
  rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hw]

lemma akDist_self {n : ℕ} (v : AkVertex n) : akDist v v = 0 := by
  dsimp [akDist]
  have hv : v.1 < akOrder n := v.2
  have hEq : v.1 + akOrder n - v.1 = akOrder n := by omega
  rw [hEq, Nat.mod_self]

lemma akDist_eq_zero_iff {n : ℕ} (v w : AkVertex n) : akDist v w = 0 ↔ v = w := by
  constructor
  · intro h; have := akShift_akDist v w; rwa [h, akShift_zero] at this
  · rintro rfl; exact akDist_self v

lemma akDist_akShift_of_lt {n : ℕ} (v : AkVertex n) {k : ℕ} (hk : k < akOrder n) :
    akDist v (akShift v k) = k := by
  dsimp [akDist, akShift]
  have hv : v.1 < akOrder n := v.2
  by_cases hlt : v.1 + k < akOrder n
  · rw [Nat.mod_eq_of_lt hlt]
    have hEq : v.1 + k + akOrder n - v.1 = k + akOrder n := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hge : akOrder n ≤ v.1 + k := by omega
    have hlt2 : v.1 + k - akOrder n < akOrder n := by omega
    have hmod : (v.1 + k) % akOrder n = v.1 + k - akOrder n := by
      rw [Nat.mod_eq_sub_mod hge]; exact Nat.mod_eq_of_lt hlt2
    rw [hmod]
    have hEq : v.1 + k - akOrder n + akOrder n - v.1 = k := by omega
    rw [hEq, Nat.mod_eq_of_lt hk]

lemma akShift_eq_iff_of_lt {n : ℕ} (v : AkVertex n) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < akOrder n) (hk₂ : k₂ < akOrder n) :
    akShift v k₁ = akShift v k₂ ↔ k₁ = k₂ := by
  constructor
  · intro h
    have := congrArg (akDist v) h
    rwa [akDist_akShift_of_lt v hk₁, akDist_akShift_of_lt v hk₂] at this
  · rintro rfl; rfl

/-- Source vertex of a directed edge `e : AkEdge n`. -/
def akEdgeSrc {n : ℕ} (e : AkEdge n) : AkVertex n := e.2

/-- Target vertex of a directed edge `e : AkEdge n` (`+1` for `false`, `+2` for `true`). -/
def akEdgeDst {n : ℕ} (e : AkEdge n) : AkVertex n :=
  akShift e.2 (if e.1 then 2 else 1)

/-- Start vertex of a signed boundary step `(e, dir)`. -/
def akStepStart {n : ℕ} (st : AkEdge n × Bool) : AkVertex n :=
  if st.2 then akEdgeSrc st.1 else akEdgeDst st.1

/-- End vertex of a signed boundary step `(e, dir)`. -/
def akStepEnd {n : ℕ} (st : AkEdge n × Bool) : AkVertex n :=
  if st.2 then akEdgeDst st.1 else akEdgeSrc st.1

/-- Classification of the `2n + 1` Möbius faces `i < 2n + 1`:
`4`-gons at `n - 1` and `2n`, `6`-gons at `n - 2` and `2n - 1`, and `5`-gons elsewhere. -/
def isAk4Gon (n : ℕ) (i : AkVertex n) : Prop :=
  i.1 = n - 1 ∨ i.1 = 2 * n

def isAk6Gon (n : ℕ) (i : AkVertex n) : Prop :=
  i.1 = n - 2 ∨ i.1 = 2 * n - 1

instance (n : ℕ) (i : AkVertex n) : Decidable (isAk4Gon n i) := by
  unfold isAk4Gon; infer_instance

instance (n : ℕ) (i : AkVertex n) : Decidable (isAk6Gon n i) := by
  unfold isAk6Gon; infer_instance

lemma not_isAk4Gon_and_isAk6Gon {n : ℕ} (hn : 3 ≤ n) (i : AkVertex n) :
    ¬ (isAk4Gon n i ∧ isAk6Gon n i) := by
  unfold isAk4Gon isAk6Gon; omega

/-- Signed boundary walk of Möbius face `i : AkVertex n` (`i < 2n + 1`) in `Y_{2n+1}`. -/
def akMobiusFaceWalk (n : ℕ) (i : AkVertex n) : List (AkEdge n × Bool) :=
  if isAk4Gon n i then
    [ ((false, i), true),
      ((true, akShift i 1), true),
      ((false, akShift i 2), false),
      ((true, i), false) ]
  else if isAk6Gon n i then
    [ ((false, i), true),
      ((true, akShift i 1), true),
      ((true, akShift i 3), true),
      ((false, akShift i 4), false),
      ((true, akShift i 2), false),
      ((true, i), false) ]
  else
    [ ((false, i), true),
      ((true, akShift i 1), true),
      ((false, akShift i 3), true),
      ((true, akShift i 2), false),
      ((true, i), false) ]

/-- Signed boundary walk of face `idx : AkFaceIndex n` in Fagan–McCammond's `Y_{2n+1}`
(`arXiv:2611.31420v1`, Definition 4.6 & Table 1 / Remark 4.7). -/
def akFaceWalk (n : ℕ) (idx : AkFaceIndex n) : List (AkEdge n × Bool) :=
  if h : idx.1 < akOrder n then
    akMobiusFaceWalk n ⟨idx.1, h⟩
  else
    (List.finRange (akOrder n)).map (fun r => ((false, r), true))

/-- Predicate asserting that a signed edge walk `w` is a closed embedded polygon. -/
def IsClosedEmbeddedPolygon {n : ℕ} (w : List (AkEdge n × Bool)) : Prop :=
  3 ≤ w.length ∧
  (w.map Prod.fst).Nodup ∧
  (w.map akStepStart).Nodup ∧
  ∀ (j : ℕ) (hj : j < w.length),
    akStepEnd (w.get ⟨j, hj⟩) =
      akStepStart (w.get ⟨(j + 1) % w.length, Nat.mod_lt _ (by omega)⟩)

lemma akFaceWalk_length {n : ℕ} (idx : AkFaceIndex n) :
    (akFaceWalk n idx).length =
      if h : idx.1 < akOrder n then
        if isAk4Gon n ⟨idx.1, h⟩ then 4
        else if isAk6Gon n ⟨idx.1, h⟩ then 6
        else 5
      else akOrder n := by
  unfold akFaceWalk akMobiusFaceWalk; split_ifs <;> simp

lemma four_le_akFaceWalk_length {n : ℕ} (hn : 3 ≤ n) (idx : AkFaceIndex n) :
    4 ≤ (akFaceWalk n idx).length := by
  rw [akFaceWalk_length]; dsimp [akOrder]; split_ifs <;> omega

private lemma akMobiusFaceWalk_isClosedEmbeddedPolygon {n : ℕ} (hn : 3 ≤ n) (i : AkVertex n) :
    IsClosedEmbeddedPolygon (akMobiusFaceWalk n i) := by
  have hord : 7 ≤ akOrder n := by dsimp [akOrder]; omega
  have hsh : ∀ (a b : ℕ), a ≤ 5 → b ≤ 5 → a ≠ b → akShift i a ≠ akShift i b :=
    fun a b ha hb hne h => hne ((akShift_eq_iff_of_lt i (by omega) (by omega)).mp h)
  have hi_ne : ∀ (k : ℕ), 1 ≤ k → k ≤ 5 → i ≠ akShift i k := by
    intro k hk1 hk5 h
    conv_lhs at h => rw [← akShift_zero i]
    exact hsh 0 k (by omega) hk5 (by omega) h
  have hne_i : ∀ (k : ℕ), 1 ≤ k → k ≤ 5 → akShift i k ≠ i :=
    fun k hk1 hk5 h => hi_ne k hk1 hk5 h.symm
  unfold akMobiusFaceWalk
  split_ifs with h4 h6
  · refine ⟨by simp, ?_, ?_, ?_⟩
    · simp only [List.map, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, reduceCtorEq, Bool.false_eq_true, false_and, true_and,
        List.nodup_nil, and_true, not_or, not_false_eq_true]
      exact ⟨hi_ne 2 (by omega) (by omega), hne_i 1 (by omega) (by omega)⟩
    · simp only [List.map, akStepStart, akEdgeSrc, akEdgeDst, akShift_add,
        Bool.false_eq_true, ↓reduceIte,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_or, not_false_eq_true, and_true]
      exact ⟨⟨hi_ne 1 (by omega) (by omega), hi_ne 3 (by omega) (by omega), hi_ne 2 (by omega) (by omega)⟩,
             ⟨hsh 1 3 (by omega) (by omega) (by omega), hsh 1 2 (by omega) (by omega) (by omega)⟩,
             hsh 3 2 (by omega) (by omega) (by omega)⟩
    · intro j hj
      simp only [List.length_cons, List.length_nil] at hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        simp [akStepEnd, akStepStart, akEdgeSrc, akEdgeDst, akShift_add]
  · refine ⟨by simp, ?_, ?_, ?_⟩
    · simp only [List.map, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, reduceCtorEq, Bool.false_eq_true, false_and, true_and,
        List.nodup_nil, and_true, not_or, not_false_eq_true]
      exact ⟨hi_ne 4 (by omega) (by omega),
             ⟨hsh 1 3 (by omega) (by omega) (by omega), hsh 1 2 (by omega) (by omega) (by omega),
              hne_i 1 (by omega) (by omega)⟩,
             ⟨hsh 3 2 (by omega) (by omega) (by omega), hne_i 3 (by omega) (by omega)⟩,
             hne_i 2 (by omega) (by omega)⟩
    · simp only [List.map, akStepStart, akEdgeSrc, akEdgeDst, akShift_add,
        Bool.false_eq_true, ↓reduceIte,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_or, not_false_eq_true, and_true]
      exact ⟨⟨hi_ne 1 (by omega) (by omega), hi_ne 3 (by omega) (by omega), hi_ne 5 (by omega) (by omega),
              hi_ne 4 (by omega) (by omega), hi_ne 2 (by omega) (by omega)⟩,
             ⟨hsh 1 3 (by omega) (by omega) (by omega), hsh 1 5 (by omega) (by omega) (by omega),
              hsh 1 4 (by omega) (by omega) (by omega), hsh 1 2 (by omega) (by omega) (by omega)⟩,
             ⟨hsh 3 5 (by omega) (by omega) (by omega), hsh 3 4 (by omega) (by omega) (by omega),
              hsh 3 2 (by omega) (by omega) (by omega)⟩,
             ⟨hsh 5 4 (by omega) (by omega) (by omega), hsh 5 2 (by omega) (by omega) (by omega)⟩,
             hsh 4 2 (by omega) (by omega) (by omega)⟩
    · intro j hj
      simp only [List.length_cons, List.length_nil] at hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [akStepEnd, akStepStart, akEdgeSrc, akEdgeDst, akShift_add]
  · refine ⟨by simp, ?_, ?_, ?_⟩
    · simp only [List.map, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, reduceCtorEq, Bool.false_eq_true, false_and, true_and,
        List.nodup_nil, and_true, not_or, not_false_eq_true]
      exact ⟨hi_ne 3 (by omega) (by omega),
             ⟨hsh 1 2 (by omega) (by omega) (by omega), hne_i 1 (by omega) (by omega)⟩,
             hne_i 2 (by omega) (by omega)⟩
    · simp only [List.map, akStepStart, akEdgeSrc, akEdgeDst, akShift_add,
        Bool.false_eq_true, ↓reduceIte,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_or, not_false_eq_true, and_true]
      exact ⟨⟨hi_ne 1 (by omega) (by omega), hi_ne 3 (by omega) (by omega),
              hi_ne 4 (by omega) (by omega), hi_ne 2 (by omega) (by omega)⟩,
             ⟨hsh 1 3 (by omega) (by omega) (by omega), hsh 1 4 (by omega) (by omega) (by omega),
              hsh 1 2 (by omega) (by omega) (by omega)⟩,
             ⟨hsh 3 4 (by omega) (by omega) (by omega), hsh 3 2 (by omega) (by omega) (by omega)⟩,
             hsh 4 2 (by omega) (by omega) (by omega)⟩
    · intro j hj
      simp only [List.length_cons, List.length_nil] at hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
        rfl | rfl | rfl | rfl | rfl <;>
        simp [akStepEnd, akStepStart, akEdgeSrc, akEdgeDst, akShift_add]

/-- **Embedded Polygon Certification (`n ≥ 3`)**: Every cellular `2`-cell of `Y_{2n+1}` is a
closed embedded polygon with distinct boundary edges and distinct boundary vertices. -/
theorem akFace_isClosedEmbeddedPolygon {n : ℕ} (hn : 3 ≤ n) (idx : AkFaceIndex n) :
    IsClosedEmbeddedPolygon (akFaceWalk n idx) := by
  have hord : 7 ≤ akOrder n := by dsimp [akOrder]; omega
  unfold akFaceWalk
  by_cases hlt : idx.1 < akOrder n
  · simp only [hlt, ↓reduceDIte]
    exact akMobiusFaceWalk_isClosedEmbeddedPolygon hn ⟨idx.1, hlt⟩
  · simp only [hlt, ↓reduceDIte]
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · rw [List.map_map]
      exact (List.nodup_finRange (akOrder n)).map (fun _ _ hEq => (Prod.mk.inj hEq).2)
    · rw [List.map_map]
      exact (List.nodup_finRange (akOrder n)).map (fun _ _ hEq => hEq)
    · intro j hj
      simp only [List.length_map, List.length_finRange] at hj
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange,
        akStepEnd, akStepStart, akEdgeSrc, akEdgeDst, akShift]
      ext; simp

/-! ## Section 2: Triple-Line Degree `3`, `K_4` Vertex Links, Euler Characteristic, and `ℤ`-Acyclicity -/

/-- Set of undirected boundary edges of face `idx : AkFaceIndex n`. -/
def akFaceEdgeSet (n : ℕ) (idx : AkFaceIndex n) : Finset (AkEdge n) :=
  ((akFaceWalk n idx).map Prod.fst).toFinset

/-- Set of boundary vertices of face `idx : AkFaceIndex n`. -/
def akFaceVertexSet (n : ℕ) (idx : AkFaceIndex n) : Finset (AkVertex n) :=
  ((akFaceWalk n idx).map akStepStart).toFinset

lemma card_akFaceEdgeSet {n : ℕ} (hn : 3 ≤ n) (idx : AkFaceIndex n) :
    (akFaceEdgeSet n idx).card = (akFaceWalk n idx).length := by
  unfold akFaceEdgeSet
  rw [List.toFinset_card_of_nodup (akFace_isClosedEmbeddedPolygon hn idx).2.1, List.length_map]

lemma card_akFaceVertexSet {n : ℕ} (hn : 3 ≤ n) (idx : AkFaceIndex n) :
    (akFaceVertexSet n idx).card = (akFaceWalk n idx).length := by
  unfold akFaceVertexSet
  rw [List.toFinset_card_of_nodup (akFace_isClosedEmbeddedPolygon hn idx).2.2.1, List.length_map]

/-- The second `γ`-edge index of Möbius face `i < 2n + 1`:
`i + 2` for `4`-gons, `i + 4` for `6`-gons, and `i + 3` for `5`-gons. -/
def akSecondGamma {n : ℕ} (i : AkVertex n) : AkVertex n :=
  if isAk4Gon n i then akShift i 2
  else if isAk6Gon n i then akShift i 4
  else akShift i 3

/-- Explicit inverse bijection of `akSecondGamma` (`n ≥ 3`). -/
def akSecondGammaInv {n : ℕ} (hn : 3 ≤ n) (r : AkVertex n) : AkVertex n :=
  if r.1 = n + 1 then ⟨n - 1, by dsimp [akOrder]; omega⟩
  else if r.1 = 1 then ⟨2 * n, by dsimp [akOrder]; omega⟩
  else if r.1 = n + 2 then ⟨n - 2, by dsimp [akOrder]; omega⟩
  else if r.1 = 2 then ⟨2 * n - 1, by dsimp [akOrder]; omega⟩
  else akShift r (2 * n - 2)

lemma akSecondGamma_ne_self {n : ℕ} (hn : 3 ≤ n) (i : AkVertex n) :
    akSecondGamma i ≠ i := by
  have hord : 7 ≤ akOrder n := by dsimp [akOrder]; omega
  unfold akSecondGamma
  split_ifs <;>
  · intro hEq
    have := (akShift_eq_iff_of_lt i (by omega) (by omega)).mp (hEq.trans (akShift_zero i).symm)
    omega

lemma akSecondGamma_left_inv {n : ℕ} (hn : 3 ≤ n) (i : AkVertex n) :
    akSecondGammaInv hn (akSecondGamma i) = i := by
  have hi : i.1 < 2 * n + 1 := i.2
  unfold akSecondGamma akSecondGammaInv isAk4Gon isAk6Gon akShift akOrder
  by_cases h1 : i.1 = n - 1
  · have h4 : i.1 = n - 1 ∨ i.1 = 2 * n := Or.inl h1
    simp only [h4, ↓reduceIte]
    have hmod : (i.1 + 2) % (2 * n + 1) = n + 1 := by rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hmod, ↓reduceIte]; ext; exact h1.symm
  · by_cases h2 : i.1 = 2 * n
    · have h4 : i.1 = n - 1 ∨ i.1 = 2 * n := Or.inr h2
      simp only [h4, ↓reduceIte]
      have hmod : (i.1 + 2) % (2 * n + 1) = 1 := by
        rw [h2]
        have : 2 * n + 2 = 1 + (2 * n + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hne : (1 : ℕ) ≠ n + 1 := by omega
      simp only [hmod, hne, ↓reduceIte]; ext; exact h2.symm
    · have hnot4 : ¬ (i.1 = n - 1 ∨ i.1 = 2 * n) := by omega
      simp only [hnot4, ↓reduceIte]
      by_cases h3 : i.1 = n - 2
      · have h6 : i.1 = n - 2 ∨ i.1 = 2 * n - 1 := Or.inl h3
        simp only [h6, ↓reduceIte]
        have hmod : (i.1 + 4) % (2 * n + 1) = n + 2 := by rw [h3, Nat.mod_eq_of_lt (by omega)]; omega
        have hne1 : n + 2 ≠ n + 1 := by omega
        have hne2 : n + 2 ≠ 1 := by omega
        simp only [hmod, hne1, hne2, ↓reduceIte]; ext; exact h3.symm
      · by_cases h4' : i.1 = 2 * n - 1
        · have h6 : i.1 = n - 2 ∨ i.1 = 2 * n - 1 := Or.inr h4'
          simp only [h6, ↓reduceIte]
          have hmod : (i.1 + 4) % (2 * n + 1) = 2 := by
            rw [h4']
            have : 2 * n - 1 + 4 = 2 + (2 * n + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hne1 : (2 : ℕ) ≠ n + 1 := by omega
          have hne2 : (2 : ℕ) ≠ 1 := by omega
          have hne3 : (2 : ℕ) ≠ n + 2 := by omega
          simp only [hmod, hne1, hne2, hne3, ↓reduceIte]; ext; exact h4'.symm
        · have hnot6 : ¬ (i.1 = n - 2 ∨ i.1 = 2 * n - 1) := by omega
          simp only [hnot6, ↓reduceIte]
          by_cases hwrap : i.1 + 3 < 2 * n + 1
          · have hmod : (i.1 + 3) % (2 * n + 1) = i.1 + 3 := Nat.mod_eq_of_lt hwrap
            have hne1 : i.1 + 3 ≠ n + 1 := by omega
            have hne2 : i.1 + 3 ≠ 1 := by omega
            have hne3 : i.1 + 3 ≠ n + 2 := by omega
            have hne4 : i.1 + 3 ≠ 2 := by omega
            simp only [hmod, hne1, hne2, hne3, hne4, ↓reduceIte]
            ext; dsimp
            have : i.1 + 3 + (2 * n - 2) = i.1 + (2 * n + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          · have hi_eq : i.1 = 2 * n - 2 := by omega
            have hmod : (i.1 + 3) % (2 * n + 1) = 0 := by
              rw [hi_eq]
              have : 2 * n - 2 + 3 = 2 * n + 1 := by omega
              rw [this, Nat.mod_self]
            have hne1 : (0 : ℕ) ≠ n + 1 := by omega
            have hne2 : (0 : ℕ) ≠ 1 := by omega
            have hne3 : (0 : ℕ) ≠ n + 2 := by omega
            have hne4 : (0 : ℕ) ≠ 2 := by omega
            simp only [hmod, hne1, hne2, hne3, hne4, ↓reduceIte]
            ext; dsimp
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), hi_eq]

lemma akSecondGamma_right_inv {n : ℕ} (hn : 3 ≤ n) (r : AkVertex n) :
    akSecondGamma (akSecondGammaInv hn r) = r := by
  have hinj : Function.Injective (akSecondGamma (n := n)) :=
    Function.LeftInverse.injective (akSecondGamma_left_inv hn)
  have hbij : Function.Bijective (akSecondGamma (n := n)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩
  obtain ⟨i, rfl⟩ := hbij.2 r
  rw [akSecondGamma_left_inv hn i]

lemma mem_akFaceEdgeSet_false_iff {n : ℕ}
    (idx : AkFaceIndex n) (r : AkVertex n) :
    (false, r) ∈ akFaceEdgeSet n idx ↔
      if h : idx.1 < akOrder n then
        r = ⟨idx.1, h⟩ ∨ r = akSecondGamma ⟨idx.1, h⟩
      else True := by
  unfold akFaceEdgeSet akFaceWalk akMobiusFaceWalk akSecondGamma
  by_cases hlt : idx.1 < akOrder n
  · simp only [hlt, ↓reduceDIte]
    split_ifs <;> simp
  · simp [hlt, List.mem_finRange]

lemma mem_akFaceEdgeSet_true_iff {n : ℕ}
    (idx : AkFaceIndex n) (r : AkVertex n) :
    (true, r) ∈ akFaceEdgeSet n idx ↔
      if h : idx.1 < akOrder n then
        if isAk4Gon n ⟨idx.1, h⟩ then r = akShift ⟨idx.1, h⟩ 1 ∨ r = ⟨idx.1, h⟩
        else if isAk6Gon n ⟨idx.1, h⟩ then
          r = akShift ⟨idx.1, h⟩ 1 ∨ r = akShift ⟨idx.1, h⟩ 3 ∨
          r = akShift ⟨idx.1, h⟩ 2 ∨ r = ⟨idx.1, h⟩
        else r = akShift ⟨idx.1, h⟩ 1 ∨ r = akShift ⟨idx.1, h⟩ 2 ∨ r = ⟨idx.1, h⟩
      else False := by
  unfold akFaceEdgeSet akFaceWalk akMobiusFaceWalk
  by_cases hlt : idx.1 < akOrder n
  · simp only [hlt, ↓reduceDIte]
    split_ifs <;> simp
  · simp [hlt]

/-- Number of cellular `2`-cells of `Y_{2n+1}` containing undirected edge `e`. -/
def akEdgeIncidenceCount (n : ℕ) (e : AkEdge n) : ℕ :=
  (Finset.univ.filter (fun idx : AkFaceIndex n => e ∈ akFaceEdgeSet n idx)).card

private def liftAkVert {n : ℕ} (i : AkVertex n) : AkFaceIndex n :=
  ⟨i.1, by have := i.2; dsimp [akOrder] at this; omega⟩

private lemma liftAkVert_inj {n : ℕ} : Function.Injective (liftAkVert (n := n)) := by
  intro a b h; apply Fin.ext; exact congrArg (fun x : AkFaceIndex n => x.1) h

@[simp]
private lemma akFaceWalk_liftAkVert {n : ℕ} (i : AkVertex n) :
    akFaceWalk n (liftAkVert i) = akMobiusFaceWalk n i := by
  unfold akFaceWalk liftAkVert
  simp only [i.2, ↓reduceDIte]

private lemma akShift_cancel_sub {n : ℕ} (hn : 3 ≤ n) (i r : AkVertex n) {k : ℕ} (hk : k ≤ 4) :
    akShift i k = r ↔ i = akShift r (2 * n + 1 - k) := by
  constructor
  · intro h
    rw [← h, akShift_add]
    have hsum : k + (2 * n + 1 - k) = akOrder n := by dsimp [akOrder]; omega
    rw [hsum]; ext; dsimp [akShift]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  · rintro rfl
    rw [akShift_add]
    have hsum : 2 * n + 1 - k + k = akOrder n := by dsimp [akOrder]; omega
    rw [hsum]; ext; dsimp [akShift]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.2]

/-- **Triple-Line Singularity Theorem (`n ≥ 3`)**: Every edge in `Cay(ℤ/(2n+1)ℤ, {1, 2})` lies on
the boundary of **exactly `3`** cellular `2`-cells of `Y_{2n+1}`. -/
theorem akEdgeIncidenceCount_eq_three {n : ℕ} (hn : 3 ≤ n) (e : AkEdge n) :
    akEdgeIncidenceCount n e = 3 := by
  have hord : 7 ≤ akOrder n := by dsimp [akOrder]; omega
  rcases e with ⟨b, r⟩
  cases b
  · let f0 : AkFaceIndex n := liftAkVert r
    let f1 : AkFaceIndex n := liftAkVert (akSecondGammaInv hn r)
    let f2 : AkFaceIndex n := ⟨2 * n + 1, by omega⟩
    have hEq : Finset.univ.filter (fun idx : AkFaceIndex n => (false, r) ∈ akFaceEdgeSet n idx) =
        {f0, f1, f2} := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_akFaceEdgeSet_false_iff,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hlt : idx.1 < akOrder n
      · simp only [hlt, ↓reduceDIte]
        let i : AkVertex n := ⟨idx.1, hlt⟩
        have hne2 : idx ≠ f2 := by
          intro h; have := congrArg Fin.val h; dsimp [f2, akOrder] at hlt this; omega
        simp only [hne2, or_false]
        constructor
        · rintro (rfl | hsec)
          · left; ext; rfl
          · right
            have := congrArg (akSecondGammaInv hn) hsec
            rw [akSecondGamma_left_inv hn i] at this
            apply Fin.ext; exact congrArg (fun x : AkVertex n => x.1) this.symm
        · rintro (rfl | rfl)
          · left; rfl
          · right; exact (akSecondGamma_right_inv hn r).symm
      · simp only [hlt, ↓reduceDIte, true_iff]
        right; right; ext; dsimp [f2, akOrder] at hlt ⊢; have := idx.2; omega
    rw [akEdgeIncidenceCount, hEq]
    have h01 : f0 ≠ f1 := by
      intro h
      have hv := liftAkVert_inj h
      have := congrArg (akSecondGamma (n := n)) hv
      rw [akSecondGamma_right_inv hn r] at this
      exact akSecondGamma_ne_self hn r this
    have h02 : f0 ≠ f2 := by
      intro h; have := congrArg Fin.val h; have := r.2; dsimp [f0, f2, liftAkVert, akOrder] at *; omega
    have h12 : f1 ≠ f2 := by
      intro h; have := congrArg Fin.val h; have := (akSecondGammaInv hn r).2
      dsimp [f1, f2, liftAkVert, akOrder] at *; omega
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  · let prev1 : AkVertex n := akShift r (2 * n)
    let prev2 : AkVertex n := akShift r (2 * n - 1)
    let prev3 : AkVertex n := akShift r (2 * n - 2)
    let g2 : AkVertex n := if r.1 = 1 ∨ r.1 = n + 1 then prev3 else prev2
    have hr : r.1 < 2 * n + 1 := r.2
    have hp2_4 : isAk4Gon n prev2 ↔ (r.1 = 1 ∨ r.1 = n + 1) := by
      unfold isAk4Gon; dsimp [prev2, akShift, akOrder]
      by_cases hr2 : r.1 < 2
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have : r.1 + (2 * n - 1) = (r.1 - 2) + (2 * n + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hp3_6 : isAk6Gon n prev3 ↔ (r.1 = 1 ∨ r.1 = n + 1) := by
      unfold isAk6Gon; dsimp [prev3, akShift, akOrder]
      by_cases hr3 : r.1 < 3
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have : r.1 + (2 * n - 2) = (r.1 - 3) + (2 * n + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hEq : Finset.univ.filter (fun idx : AkFaceIndex n => (true, r) ∈ akFaceEdgeSet n idx) =
        {liftAkVert r, liftAkVert prev1, liftAkVert g2} := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_akFaceEdgeSet_true_iff,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hlt : idx.1 < akOrder n
      · simp only [hlt, ↓reduceDIte]
        set i : AkVertex n := ⟨idx.1, hlt⟩
        have hidx_eq : ∀ w : AkVertex n, idx = liftAkVert w ↔ i = w := by
          intro w; constructor
          · intro h; apply Fin.ext; exact congrArg (fun x : AkFaceIndex n => x.1) h
          · intro h; apply Fin.ext; exact congrArg (fun x : AkVertex n => x.1) h
        simp only [hidx_eq]
        clear_value i
        have hs0 : r = i ↔ i = r := eq_comm
        have hs1 : r = akShift i 1 ↔ i = prev1 := by
          rw [eq_comm, akShift_cancel_sub (k := 1) hn i r (by omega)]; rfl
        have hs2 : r = akShift i 2 ↔ i = prev2 := by
          rw [eq_comm, akShift_cancel_sub (k := 2) hn i r (by omega)]; rfl
        have hs3 : r = akShift i 3 ↔ i = prev3 := by
          rw [eq_comm, akShift_cancel_sub (k := 3) hn i r (by omega)]; rfl
        simp only [hs1, hs2, hs3, hs0]
        have h_distinct :
            r ≠ prev1 ∧ r ≠ prev2 ∧ r ≠ prev3 ∧ prev1 ≠ prev2 ∧ prev1 ≠ prev3 ∧ prev2 ≠ prev3 := by
          have hr0 : r = akShift r 0 := (akShift_zero r).symm
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro h; rw [hr0] at h; have := (akShift_eq_iff_of_lt r (by omega) (by dsimp [akOrder]; omega)).mp h; omega
          · intro h; rw [hr0] at h; have := (akShift_eq_iff_of_lt r (by omega) (by dsimp [akOrder]; omega)).mp h; omega
          · intro h; rw [hr0] at h; have := (akShift_eq_iff_of_lt r (by omega) (by dsimp [akOrder]; omega)).mp h; omega
          · intro h; have := (akShift_eq_iff_of_lt r (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp h; omega
          · intro h; have := (akShift_eq_iff_of_lt r (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp h; omega
          · intro h; have := (akShift_eq_iff_of_lt r (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp h; omega
        rcases h_distinct with ⟨hr1, hr2, hr3, h12, h13, h23⟩
        by_cases hc : r.1 = 1 ∨ r.1 = n + 1
        · have hg2 : g2 = prev3 := by dsimp [g2]; simp only [hc, ↓reduceIte]
          rw [hg2]
          have h4_p2 : isAk4Gon n prev2 := hp2_4.mpr hc
          have h6_p3 : isAk6Gon n prev3 := hp3_6.mpr hc
          have hnot4_p3 : ¬ isAk4Gon n prev3 := fun h => not_isAk4Gon_and_isAk6Gon hn prev3 ⟨h, h6_p3⟩
          constructor
          · intro hmem
            split_ifs at hmem with h4i h6i
            · rcases hmem with rfl | rfl
              · right; left; rfl
              · left; rfl
            · rcases hmem with rfl | rfl | rfl | rfl
              · right; left; rfl
              · right; right; rfl
              · exact (not_isAk4Gon_and_isAk6Gon hn prev2 ⟨h4_p2, h6i⟩).elim
              · left; rfl
            · rcases hmem with rfl | hEq2 | rfl
              · right; left; rfl
              · exact (h4i (hEq2 ▸ h4_p2)).elim
              · left; rfl
          · rintro (rfl | rfl | rfl)
            · split_ifs <;> simp
            · split_ifs <;> simp
            · simp [hnot4_p3, h6_p3]
        · have hg2 : g2 = prev2 := by dsimp [g2]; simp only [hc, ↓reduceIte]
          rw [hg2]
          have hnot4_p2 : ¬ isAk4Gon n prev2 := fun h => hc (hp2_4.mp h)
          have hnot6_p3 : ¬ isAk6Gon n prev3 := fun h => hc (hp3_6.mp h)
          constructor
          · intro hmem
            split_ifs at hmem with h4i h6i
            · rcases hmem with rfl | rfl
              · right; left; rfl
              · left; rfl
            · rcases hmem with rfl | hEq3 | rfl | rfl
              · right; left; rfl
              · exact (hnot6_p3 (hEq3 ▸ h6i)).elim
              · right; right; rfl
              · left; rfl
            · rcases hmem with rfl | rfl | rfl
              · right; left; rfl
              · right; right; rfl
              · left; rfl
          · rintro (rfl | rfl | rfl)
            · split_ifs <;> simp
            · split_ifs <;> simp
            · simp only [hnot4_p2, ↓reduceIte]; split_ifs <;> simp
      · simp only [hlt, ↓reduceDIte, false_iff, not_or]
        refine ⟨?_, ?_, ?_⟩ <;>
        · intro h; subst h; exact hlt (by dsimp [liftAkVert]; exact Fin.is_lt _)
    rw [akEdgeIncidenceCount, hEq]
    have h_ne1 : liftAkVert r ≠ liftAkVert prev1 := by
      intro h; have hv := liftAkVert_inj h
      rw [← akShift_zero r] at hv
      have := (akShift_eq_iff_of_lt r (by omega) (by dsimp [akOrder]; omega)).mp hv; omega
    have h_ne2 : liftAkVert r ≠ liftAkVert g2 := by
      intro h; have hv := liftAkVert_inj h
      rw [← akShift_zero r] at hv
      dsimp [g2] at hv; split_ifs at hv <;>
      · have := (akShift_eq_iff_of_lt r (by omega) (by dsimp [akOrder]; omega)).mp hv; omega
    have h_ne12 : liftAkVert prev1 ≠ liftAkVert g2 := by
      intro h; have hv := liftAkVert_inj h
      dsimp [g2] at hv; split_ifs at hv <;>
      · have := (akShift_eq_iff_of_lt r (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hv; omega
    rw [Finset.card_insert_of_notMem (by simp [h_ne1, h_ne2]),
        Finset.card_insert_of_notMem (by simp [h_ne12]), Finset.card_singleton]

/-- The `4` local half-edge germs at any vertex `v` of `Cay(ℤ/(2n+1)ℤ, {1, 2})`:
`0 = out_e(v)`, `1 = in_e(v - 1)`, `2 = out_s(v)`, `3 = in_s(v - 2)`. -/
abbrev AkHalfEdge := Fin 4

/-- Incoming half-edge germ at `akStepEnd st` when arriving along signed step `st`. -/
def akIncomingHalfEdge {n : ℕ} (st : AkEdge n × Bool) : AkHalfEdge :=
  match st.1.1, st.2 with
  | false, true  => 1
  | false, false => 0
  | true,  true  => 3
  | true,  false => 2

/-- Outgoing half-edge germ at `akStepStart st` when departing along signed step `st`. -/
def akOutgoingHalfEdge {n : ℕ} (st : AkEdge n × Bool) : AkHalfEdge :=
  match st.1.1, st.2 with
  | false, true  => 0
  | false, false => 1
  | true,  true  => 2
  | true,  false => 3

/-- Multiset of `(vertex, unordered half-edge corner)` incidences contributed by a walk `w`. -/
def akWalkCorners {n : ℕ} (w : List (AkEdge n × Bool)) :
    List (AkVertex n × Finset AkHalfEdge) :=
  (List.finRange w.length).map fun j =>
    let stPrev := w.get j
    let stNext := w.get ⟨(j.1 + 1) % w.length,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; rw [h] at j; exact Fin.elim0 j))⟩
    (akStepEnd stPrev, {akIncomingHalfEdge stPrev, akOutgoingHalfEdge stNext})

/-- Total multiplicity of the vertex-link edge `{h₁, h₂}` at vertex `v` across all `2n + 2`
cellular faces of `Y_{2n+1}`. -/
def akVertexCornerCount (n : ℕ) (v : AkVertex n) (h₁ h₂ : AkHalfEdge) : ℕ :=
  ∑ idx : AkFaceIndex n,
    ((akWalkCorners (akFaceWalk n idx)).filter (fun p => p = (v, {h₁, h₂}))).length

lemma akWalkCorners_akMobiusFaceWalk {n : ℕ} (i : AkVertex n) :
    akWalkCorners (akMobiusFaceWalk n i) =
      if isAk4Gon n i then
        [ (akShift i 1, {1, 2}),
          (akShift i 3, {1, 3}),
          (akShift i 2, {0, 3}),
          (i, {0, 2}) ]
      else if isAk6Gon n i then
        [ (akShift i 1, {1, 2}),
          (akShift i 3, {2, 3}),
          (akShift i 5, {1, 3}),
          (akShift i 4, {0, 3}),
          (akShift i 2, {2, 3}),
          (i, {0, 2}) ]
      else
        [ (akShift i 1, {1, 2}),
          (akShift i 3, {0, 3}),
          (akShift i 4, {1, 3}),
          (akShift i 2, {2, 3}),
          (i, {0, 2}) ] := by
  have h20 : ({2, 0} : Finset AkHalfEdge) = {0, 2} := Finset.pair_comm 2 0
  have h30 : ({3, 0} : Finset AkHalfEdge) = {0, 3} := Finset.pair_comm 3 0
  have h31 : ({3, 1} : Finset AkHalfEdge) = {1, 3} := Finset.pair_comm 3 1
  have h32 : ({3, 2} : Finset AkHalfEdge) = {2, 3} := Finset.pair_comm 3 2
  unfold akMobiusFaceWalk
  split_ifs with h4 h6
  · have hfr : List.finRange 4 = [0, 1, 2, 3] := by decide
    unfold akWalkCorners
    change (List.finRange 4).map _ = _
    rw [hfr]
    simp [akStepEnd, akEdgeSrc, akEdgeDst, akIncomingHalfEdge, akOutgoingHalfEdge, akShift_add,
      h20, h31]
  · have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
    unfold akWalkCorners
    change (List.finRange 6).map _ = _
    rw [hfr]
    simp [akStepEnd, akEdgeSrc, akEdgeDst, akIncomingHalfEdge, akOutgoingHalfEdge, akShift_add,
      h20, h31, h32]
  · have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
    unfold akWalkCorners
    change (List.finRange 5).map _ = _
    rw [hfr]
    simp [akStepEnd, akEdgeSrc, akEdgeDst, akIncomingHalfEdge, akOutgoingHalfEdge, akShift_add,
      h20, h30]

lemma akWalkCorners_akFaceWalk_top {n : ℕ} :
    akWalkCorners (akFaceWalk n ⟨2 * n + 1, by omega⟩) =
      (List.finRange (akOrder n)).map (fun r => (akShift r 1, ({0, 1} : Finset AkHalfEdge))) := by
  have htop_not : ¬ ((2 * n + 1 : ℕ) < akOrder n) := by dsimp [akOrder]; omega
  have h10 : ({1, 0} : Finset AkHalfEdge) = {0, 1} := Finset.pair_comm 1 0
  have hw_top : akFaceWalk n ⟨2 * n + 1, by omega⟩ =
      (List.finRange (akOrder n)).map (fun r => ((false, r), true)) := by
    unfold akFaceWalk
    simp only [htop_not, ↓reduceDIte]
  rw [hw_top]
  unfold akWalkCorners
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    simp only [List.length_map, List.length_finRange] at hj1
    simp only [List.getElem_map, List.getElem_finRange, List.get_eq_getElem,
      akStepEnd, akEdgeDst, akIncomingHalfEdge, akOutgoingHalfEdge, h10,
      Bool.false_eq_true, ↓reduceIte]
    ext <;> simp [akShift]

/-- **Tetrahedral `K_4` Vertex-Link Certification (`n ≥ 3`)**: At every true vertex `v` of
`Y_{2n+1}`, each of the `6` unordered pairs `{h₁, h₂}` (`h₁ ≠ h₂`) among its `4` incident
half-edges appears **exactly once** as a polygon corner across the `2n + 2` faces, proving that
every vertex link of `Y_{2n+1}` is isomorphic to the complete graph `K_4`. -/
theorem akVertexCornerCount_eq_one {n : ℕ} (hn : 3 ≤ n)
    (v : AkVertex n) {h₁ h₂ : AkHalfEdge} (hne : h₁ ≠ h₂) :
    akVertexCornerCount n v h₁ h₂ = 1 := by
  have hord : 7 ≤ akOrder n := by dsimp [akOrder]; omega
  suffices hcanon : ∀ (a b : AkHalfEdge), a < b → akVertexCornerCount n v a b = 1 by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcanon h₁ h₂ hlt
    · unfold akVertexCornerCount
      simp_rw [Finset.pair_comm h₁ h₂]
      exact hcanon h₂ h₁ hgt
  intro a b hab
  have hcases : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
      (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hsum_split : ∀ (P : Finset AkHalfEdge),
      (∑ idx : AkFaceIndex n,
        ((akWalkCorners (akFaceWalk n idx)).filter (fun p => p = (v, P))).length) =
      (∑ i : AkVertex n,
        ((akWalkCorners (akMobiusFaceWalk n i)).filter (fun p => p = (v, P))).length) +
      ((akWalkCorners (akFaceWalk n ⟨2 * n + 1, by omega⟩)).filter (fun p => p = (v, P))).length := by
    intro P
    let embL : AkVertex n ↪ AkFaceIndex n := ⟨liftAkVert, liftAkVert_inj⟩
    have huniv : (Finset.univ : Finset (AkFaceIndex n)) =
        insert ⟨2 * n + 1, by omega⟩ (Finset.univ.map embL) := by
      ext idx
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
      by_cases htop : idx.1 = 2 * n + 1
      · left; ext; exact htop
      · right; refine ⟨⟨idx.1, by have := idx.2; dsimp [akOrder]; omega⟩, ?_⟩
        ext; rfl
    rw [huniv, Finset.sum_insert, Finset.sum_map, add_comm]
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      dsimp [embL]
      rw [akFaceWalk_liftAkVert]
    · simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
      intro i hEq
      have := congrArg Fin.val hEq
      have := i.2
      dsimp [embL, liftAkVert, akOrder] at *; omega
  have htop_zero_of_ne : ∀ (P : Finset AkHalfEdge), ({0, 1} : Finset AkHalfEdge) ≠ P →
      ((akWalkCorners (akFaceWalk n ⟨2 * n + 1, by omega⟩)).filter
        (fun p => p = (v, P))).length = 0 := by
    intro P hneP
    rw [akWalkCorners_akFaceWalk_top, List.filter_map, List.length_map,
        List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro r _
    simp [hneP]
  have hpair_neq :
      ({0, 1} : Finset AkHalfEdge) ≠ {0, 2} ∧
      ({0, 1} : Finset AkHalfEdge) ≠ {0, 3} ∧
      ({0, 1} : Finset AkHalfEdge) ≠ {1, 2} ∧
      ({0, 1} : Finset AkHalfEdge) ≠ {1, 3} ∧
      ({0, 1} : Finset AkHalfEdge) ≠ {2, 3} ∧
      ({0, 2} : Finset AkHalfEdge) ≠ {0, 3} ∧
      ({0, 2} : Finset AkHalfEdge) ≠ {1, 2} ∧
      ({0, 2} : Finset AkHalfEdge) ≠ {1, 3} ∧
      ({0, 2} : Finset AkHalfEdge) ≠ {2, 3} ∧
      ({0, 3} : Finset AkHalfEdge) ≠ {1, 2} ∧
      ({0, 3} : Finset AkHalfEdge) ≠ {1, 3} ∧
      ({0, 3} : Finset AkHalfEdge) ≠ {2, 3} ∧
      ({1, 2} : Finset AkHalfEdge) ≠ {1, 3} ∧
      ({1, 2} : Finset AkHalfEdge) ≠ {2, 3} ∧
      ({1, 3} : Finset AkHalfEdge) ≠ {2, 3} := by decide
  rcases hpair_neq with
    ⟨hp01_02, hp01_03, hp01_12, hp01_13, hp01_23,
     hp02_03, hp02_12, hp02_13, hp02_23,
     hp03_12, hp03_13, hp03_23,
     hp12_13, hp12_23, hp13_23⟩
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Case `{0, 1}`: `0` in Möbius faces, `1` in the `(2n+1)`-gon at `r = akShift v (2n)`
    unfold akVertexCornerCount
    rw [hsum_split]
    have h0 : ∑ i : AkVertex n,
        ((akWalkCorners (akMobiusFaceWalk n i)).filter
          (fun p => p = (v, ({0, 1} : Finset AkHalfEdge)))).length = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [akWalkCorners_akMobiusFaceWalk]
      split_ifs <;>
        simp [hp01_02.symm, hp01_03.symm, hp01_12.symm, hp01_13.symm, hp01_23.symm]
    rw [h0, zero_add, akWalkCorners_akFaceWalk_top, List.filter_map, List.length_map]
    let r0 : AkVertex n := akShift v (2 * n)
    have hpred : (fun p : AkVertex n × Finset AkHalfEdge => decide (p = (v, {0, 1}))) ∘
        (fun r : AkVertex n => (akShift r 1, ({0, 1} : Finset AkHalfEdge))) =
        (fun r : AkVertex n => decide (r = r0)) := by
      ext r
      simp only [Function.comp_apply, Prod.mk.injEq, and_true, decide_eq_decide]
      exact akShift_cancel_sub (k := 1) hn r v (by omega)
    rw [hpred]
    have hsub_len : ∀ (l : List (AkVertex n)), l.Nodup →
        (l.filter (fun r => decide (r = r0))).length = if r0 ∈ l then 1 else 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons hd tl ih =>
        rcases List.nodup_cons.mp hl with ⟨hnot, htl⟩
        rw [List.filter_cons]
        by_cases heq : hd = r0
        · subst heq
          simp only [decide_true, List.mem_cons, true_or, ↓reduceIte, List.length_cons, ih htl, hnot]
        · have hne' : r0 ≠ hd := Ne.symm heq
          simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, ih htl,
            List.mem_cons, hne', false_or]
    simp only [hsub_len _ (List.nodup_finRange (akOrder n)), List.mem_finRange, ↓reduceIte]
  · -- Case `{0, 2}`: appears uniquely in face `i = v`
    unfold akVertexCornerCount
    rw [hsum_split, htop_zero_of_ne _ hp01_02, add_zero]
    have hterm : ∀ i : AkVertex n,
        ((akWalkCorners (akMobiusFaceWalk n i)).filter
          (fun p => p = (v, ({0, 2} : Finset AkHalfEdge)))).length =
        if i = v then 1 else 0 := by
      intro i
      rw [akWalkCorners_akMobiusFaceWalk]
      by_cases hi_eq : i = v
      · subst hi_eq
        by_cases h4i : isAk4Gon n i
        · simp [h4i, hp02_03.symm, hp02_12.symm, hp02_13.symm]
        · by_cases h6i : isAk6Gon n i <;>
            simp [h4i, h6i, hp02_03.symm, hp02_12.symm, hp02_13.symm, hp02_23.symm]
      · by_cases h4i : isAk4Gon n i
        · simp [hi_eq, h4i, hp02_03.symm, hp02_12.symm, hp02_13.symm]
        · by_cases h6i : isAk6Gon n i <;>
            simp [hi_eq, h4i, h6i, hp02_03.symm, hp02_12.symm, hp02_13.symm, hp02_23.symm]
    simp_rw [hterm]
    simp
  · -- Case `{0, 3}`: appears uniquely in face `i = akSecondGammaInv hn v`
    unfold akVertexCornerCount
    rw [hsum_split, htop_zero_of_ne _ hp01_03, add_zero]
    have hterm : ∀ i : AkVertex n,
        ((akWalkCorners (akMobiusFaceWalk n i)).filter
          (fun p => p = (v, ({0, 3} : Finset AkHalfEdge)))).length =
        if i = akSecondGammaInv hn v then 1 else 0 := by
      intro i
      have hiff : akSecondGamma i = v ↔ i = akSecondGammaInv hn v := by
        constructor
        · intro h; rw [← h, akSecondGamma_left_inv]
        · rintro rfl; exact akSecondGamma_right_inv hn v
      rw [akWalkCorners_akMobiusFaceWalk]
      by_cases hi_eq : i = akSecondGammaInv hn v
      · have hsec_v : akSecondGamma i = v := hiff.mpr hi_eq
        have hrhs : (if i = akSecondGammaInv hn v then 1 else 0) = 1 := by simp [hi_eq]
        rw [hrhs]
        by_cases h4i : isAk4Gon n i
        · have h2 : akShift i 2 = v := by simpa [akSecondGamma, h4i] using hsec_v
          simp [h4i, h2, hp02_03, hp03_12.symm, hp03_13.symm]
        · by_cases h6i : isAk6Gon n i
          · have h4 : akShift i 4 = v := by simpa [akSecondGamma, h4i, h6i] using hsec_v
            simp [h4i, h6i, h4, hp02_03, hp03_12.symm, hp03_13.symm, hp03_23.symm]
          · have h3 : akShift i 3 = v := by simpa [akSecondGamma, h4i, h6i] using hsec_v
            simp [h4i, h6i, h3, hp02_03, hp03_12.symm, hp03_13.symm, hp03_23.symm]
      · simp only [hi_eq, ↓reduceIte]
        have hsec_ne : akSecondGamma i ≠ v := fun h => hi_eq (hiff.mp h)
        by_cases h4i : isAk4Gon n i
        · have h2 : akShift i 2 ≠ v := by simpa [akSecondGamma, h4i] using hsec_ne
          simp [h4i, h2, hp02_03, hp03_12.symm, hp03_13.symm]
        · by_cases h6i : isAk6Gon n i
          · have h4 : akShift i 4 ≠ v := by simpa [akSecondGamma, h4i, h6i] using hsec_ne
            simp [h4i, h6i, h4, hp02_03, hp03_12.symm, hp03_13.symm, hp03_23.symm]
          · have h3 : akShift i 3 ≠ v := by simpa [akSecondGamma, h4i, h6i] using hsec_ne
            simp [h4i, h6i, h3, hp02_03, hp03_12.symm, hp03_13.symm, hp03_23.symm]
    simp_rw [hterm]
    simp
  · -- Case `{1, 2}`: appears uniquely in face `i = akShift v (2n)`
    unfold akVertexCornerCount
    rw [hsum_split, htop_zero_of_ne _ hp01_12, add_zero]
    have h2n_sub : 2 * n + 1 - 1 = 2 * n := by omega
    have hterm : ∀ i : AkVertex n,
        ((akWalkCorners (akMobiusFaceWalk n i)).filter
          (fun p => p = (v, ({1, 2} : Finset AkHalfEdge)))).length =
        if i = akShift v (2 * n) then 1 else 0 := by
      intro i
      have hiff : akShift i 1 = v ↔ i = akShift v (2 * n) := by
        have h := akShift_cancel_sub (k := 1) hn i v (by omega)
        rwa [h2n_sub] at h
      rw [akWalkCorners_akMobiusFaceWalk]
      by_cases hi_eq : i = akShift v (2 * n)
      · have h1 : akShift i 1 = v := hiff.mpr hi_eq
        have hrhs : (if i = akShift v (2 * n) then 1 else 0) = 1 := by simp [hi_eq]
        rw [hrhs]
        by_cases h4i : isAk4Gon n i
        · simp [h4i, h1, hp02_12, hp03_12, hp12_13.symm]
        · by_cases h6i : isAk6Gon n i <;>
            simp [h4i, h6i, h1, hp02_12, hp03_12, hp12_13.symm, hp12_23.symm]
      · simp only [hi_eq, ↓reduceIte]
        have h1 : akShift i 1 ≠ v := fun h => hi_eq (hiff.mp h)
        by_cases h4i : isAk4Gon n i
        · simp [h4i, h1, hp02_12, hp03_12, hp12_13.symm]
        · by_cases h6i : isAk6Gon n i <;>
            simp [h4i, h6i, h1, hp02_12, hp03_12, hp12_13.symm, hp12_23.symm]
    simp_rw [hterm]
    simp
  · -- Case `{1, 3}`: appears uniquely in face `i = akSecondGammaInv hn (akShift v (2n))`
    unfold akVertexCornerCount
    rw [hsum_split, htop_zero_of_ne _ hp01_13, add_zero]
    have h2n_sub : 2 * n + 1 - 1 = 2 * n := by omega
    let w0 : AkVertex n := akShift v (2 * n)
    have hterm : ∀ i : AkVertex n,
        ((akWalkCorners (akMobiusFaceWalk n i)).filter
          (fun p => p = (v, ({1, 3} : Finset AkHalfEdge)))).length =
        if i = akSecondGammaInv hn w0 then 1 else 0 := by
      intro i
      have hiff : akShift (akSecondGamma i) 1 = v ↔ i = akSecondGammaInv hn w0 := by
        rw [akShift_cancel_sub (k := 1) hn (akSecondGamma i) v (by omega), h2n_sub]
        constructor
        · intro h; change i = akSecondGammaInv hn (akShift v (2 * n)); rw [← h, akSecondGamma_left_inv]
        · rintro rfl; exact akSecondGamma_right_inv hn w0
      rw [akWalkCorners_akMobiusFaceWalk]
      by_cases hi_eq : i = akSecondGammaInv hn w0
      · have hsec_v : akShift (akSecondGamma i) 1 = v := hiff.mpr hi_eq
        have hrhs : (if i = akSecondGammaInv hn w0 then 1 else 0) = 1 := by simp [hi_eq]
        rw [hrhs]
        by_cases h4i : isAk4Gon n i
        · have h3 : akShift i 3 = v := by simpa [akSecondGamma, h4i, akShift_add] using hsec_v
          simp [h4i, h3, hp02_13, hp03_13, hp12_13]
        · by_cases h6i : isAk6Gon n i
          · have h5 : akShift i 5 = v := by simpa [akSecondGamma, h4i, h6i, akShift_add] using hsec_v
            simp [h4i, h6i, h5, hp02_13, hp03_13, hp12_13, hp13_23.symm]
          · have h4 : akShift i 4 = v := by simpa [akSecondGamma, h4i, h6i, akShift_add] using hsec_v
            simp [h4i, h6i, h4, hp02_13, hp03_13, hp12_13, hp13_23.symm]
      · simp only [hi_eq, ↓reduceIte]
        have hsec_ne : akShift (akSecondGamma i) 1 ≠ v := fun h => hi_eq (hiff.mp h)
        by_cases h4i : isAk4Gon n i
        · have h3 : akShift i 3 ≠ v := by simpa [akSecondGamma, h4i, akShift_add] using hsec_ne
          simp [h4i, h3, hp02_13, hp03_13, hp12_13]
        · by_cases h6i : isAk6Gon n i
          · have h5 : akShift i 5 ≠ v := by simpa [akSecondGamma, h4i, h6i, akShift_add] using hsec_ne
            simp [h4i, h6i, h5, hp02_13, hp03_13, hp12_13, hp13_23.symm]
          · have h4 : akShift i 4 ≠ v := by simpa [akSecondGamma, h4i, h6i, akShift_add] using hsec_ne
            simp [h4i, h6i, h4, hp02_13, hp03_13, hp12_13, hp13_23.symm]
    simp_rw [hterm]
    simp
  · -- Case `{2, 3}`: `0` in `4`-gons, `2` in `6`-gons (`i+2, i+3`), `1` in `5`-gons (`i+2`)
    unfold akVertexCornerCount
    rw [hsum_split, htop_zero_of_ne _ hp01_23, add_zero]
    have hv_lt : v.1 < 2 * n + 1 := v.2
    have hsub2 : 2 * n + 1 - 2 = 2 * n - 1 := by omega
    have hsub3 : 2 * n + 1 - 3 = 2 * n - 2 := by omega
    let prev2 : AkVertex n := akShift v (2 * n - 1)
    let prev3 : AkVertex n := akShift v (2 * n - 2)
    let u0 : AkVertex n := if v.1 = 1 ∨ v.1 = n + 1 then prev3 else prev2
    have hp2_4 : isAk4Gon n prev2 ↔ (v.1 = 1 ∨ v.1 = n + 1) := by
      unfold isAk4Gon; dsimp [prev2, akShift, akOrder]
      by_cases hv2 : v.1 < 2
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have : v.1 + (2 * n - 1) = (v.1 - 2) + (2 * n + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hp3_6 : isAk6Gon n prev3 ↔ (v.1 = 1 ∨ v.1 = n + 1) := by
      unfold isAk6Gon; dsimp [prev3, akShift, akOrder]
      by_cases hv3 : v.1 < 3
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have : v.1 + (2 * n - 2) = (v.1 - 3) + (2 * n + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hterm : ∀ i : AkVertex n,
        ((akWalkCorners (akMobiusFaceWalk n i)).filter
          (fun p => p = (v, ({2, 3} : Finset AkHalfEdge)))).length =
        if i = u0 then 1 else 0 := by
      intro i
      have hs2 : akShift i 2 = v ↔ i = prev2 := by
        have h := akShift_cancel_sub (k := 2) hn i v (by omega)
        rwa [hsub2] at h
      have hs3 : akShift i 3 = v ↔ i = prev3 := by
        have h := akShift_cancel_sub (k := 3) hn i v (by omega)
        rwa [hsub3] at h
      have hp23_ne : prev2 ≠ prev3 := by
        intro h
        have := (akShift_eq_iff_of_lt v (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp h
        omega
      rw [akWalkCorners_akMobiusFaceWalk]
      by_cases hc : v.1 = 1 ∨ v.1 = n + 1
      · have hu0 : u0 = prev3 := by dsimp [u0]; simp only [hc, ↓reduceIte]
        rw [hu0]
        have h4_p2 : isAk4Gon n prev2 := hp2_4.mpr hc
        have h6_p3 : isAk6Gon n prev3 := hp3_6.mpr hc
        have hnot4_p3 : ¬ isAk4Gon n prev3 := fun h => not_isAk4Gon_and_isAk6Gon hn prev3 ⟨h, h6_p3⟩
        by_cases hi3 : i = prev3
        · subst hi3
          simp only [↓reduceIte, hnot4_p3, h6_p3]
          have hne2 : akShift prev3 2 ≠ v := fun h => hp23_ne.symm (hs2.mp h)
          have heq3 : akShift prev3 3 = v := hs3.mpr rfl
          simp [hne2, heq3, hp02_23, hp03_23, hp12_23, hp13_23]
        · simp only [hi3, ↓reduceIte]
          have hne3 : akShift i 3 ≠ v := fun h => hi3 (hs3.mp h)
          by_cases hi2 : i = prev2
          · subst hi2
            simp only [h4_p2, ↓reduceIte]
            simp [hp02_23, hp03_23, hp12_23, hp13_23]
          · have hne2 : akShift i 2 ≠ v := fun h => hi2 (hs2.mp h)
            by_cases h4i : isAk4Gon n i
            · simp [h4i, hp02_23, hp03_23, hp12_23, hp13_23]
            · by_cases h6i : isAk6Gon n i
              · simp [h4i, h6i, hne2, hne3, hp02_23, hp03_23, hp12_23, hp13_23]
              · simp [h4i, h6i, hne2, hp02_23, hp03_23, hp12_23, hp13_23]
      · have hu0 : u0 = prev2 := by dsimp [u0]; simp only [hc, ↓reduceIte]
        rw [hu0]
        have hnot4_p2 : ¬ isAk4Gon n prev2 := fun h => hc (hp2_4.mp h)
        have hnot6_p3 : ¬ isAk6Gon n prev3 := fun h => hc (hp3_6.mp h)
        by_cases hi2 : i = prev2
        · subst hi2
          simp only [↓reduceIte, hnot4_p2]
          have heq2 : akShift prev2 2 = v := hs2.mpr rfl
          have hne3 : akShift prev2 3 ≠ v := fun h => hp23_ne (hs3.mp h)
          by_cases h6p : isAk6Gon n prev2
          · simp [h6p, heq2, hne3, hp02_23, hp03_23, hp12_23, hp13_23]
          · simp [h6p, heq2, hp02_23, hp03_23, hp12_23, hp13_23]
        · simp only [hi2, ↓reduceIte]
          have hne2 : akShift i 2 ≠ v := fun h => hi2 (hs2.mp h)
          by_cases h4i : isAk4Gon n i
          · simp [h4i, hp02_23, hp03_23, hp12_23, hp13_23]
          · by_cases h6i : isAk6Gon n i
            · have hi3 : i ≠ prev3 := fun h => hnot6_p3 (h ▸ h6i)
              have hne3 : akShift i 3 ≠ v := fun h => hi3 (hs3.mp h)
              simp [h4i, h6i, hne2, hne3, hp02_23, hp03_23, hp12_23, hp13_23]
            · simp [h4i, h6i, hne2, hp02_23, hp03_23, hp12_23, hp13_23]
    simp_rw [hterm]
    simp

/-- Cellular Euler characteristic `|V| - |E| + |F| = (2n + 1) - 2(2n + 1) + (2n + 2) = 1`. -/
def akEulerChar (n : ℕ) : ℤ :=
  (Fintype.card (AkVertex n) : ℤ) - (Fintype.card (AkEdge n) : ℤ) +
    (Fintype.card (AkFaceIndex n) : ℤ)

theorem akEulerChar_eq_one (n : ℕ) : akEulerChar n = 1 := by
  unfold akEulerChar
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, akOrder]
  push_cast
  ring

/-! ## Section 3: Integral Cellular Chain Complex and `H_2(Y_{2n+1}; ℤ) = 0` -/

/-- Cellular `1`-boundary operator `∂₁ : (AkEdge n → ℤ) → (AkVertex n → ℤ)`. -/
def akBoundary1 {n : ℕ} (z : AkEdge n → ℤ) (v : AkVertex n) : ℤ :=
  (z (false, akShift v (2 * n)) - z (false, v)) +
  (z (true, akShift v (2 * n - 1)) - z (true, v))

/-- Signed incidence coefficient of directed edge `e` in `w`. -/
def akWalkEdgeCoeff {n : ℕ} (w : List (AkEdge n × Bool)) (e : AkEdge n) : ℤ :=
  (w.map fun st => if st.1 = e then (if st.2 then (1 : ℤ) else -1) else 0).sum

/-- Cellular `2`-boundary operator `∂₂ : (AkFaceIndex n → ℤ) → (AkEdge n → ℤ)`. -/
def akBoundary2 {n : ℕ} (c : AkFaceIndex n → ℤ) (e : AkEdge n) : ℤ :=
  ∑ idx : AkFaceIndex n, c idx * akWalkEdgeCoeff (akFaceWalk n idx) e

/-- **Cellular Chain-Complex Identity (`∂₁ ∘ ∂₂ = 0` for All `n ≥ 3`)**:
Every cellular `2`-chain boundary in `Y_{2n+1}` is a cellular `1`-cycle. -/
theorem akBoundary1_comp_akBoundary2_eq_zero {n : ℕ} (hn : 3 ≤ n)
    (c : AkFaceIndex n → ℤ) (v : AkVertex n) :
    akBoundary1 (akBoundary2 c) v = 0 := by
  unfold akBoundary1 akBoundary2
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← mul_sub, ← mul_add]
  apply Finset.sum_eq_zero
  intro idx _
  suffices hface :
      (akWalkEdgeCoeff (akFaceWalk n idx) (false, akShift v (2 * n)) -
       akWalkEdgeCoeff (akFaceWalk n idx) (false, v)) +
      (akWalkEdgeCoeff (akFaceWalk n idx) (true, akShift v (2 * n - 1)) -
       akWalkEdgeCoeff (akFaceWalk n idx) (true, v)) = 0 by
    rw [hface, mul_zero]
  have hcontrib : ∀ st : AkEdge n × Bool,
      ((if st.1 = (false, akShift v (2 * n)) then (if st.2 then (1 : ℤ) else -1) else 0) -
       (if st.1 = (false, v) then (if st.2 then (1 : ℤ) else -1) else 0)) +
      ((if st.1 = (true, akShift v (2 * n - 1)) then (if st.2 then (1 : ℤ) else -1) else 0) -
       (if st.1 = (true, v) then (if st.2 then (1 : ℤ) else -1) else 0)) =
      (if akStepEnd st = v then (1 : ℤ) else 0) - (if akStepStart st = v then (1 : ℤ) else 0) := by
    rintro ⟨⟨b, r⟩, dir⟩
    have hsub1 : 2 * n + 1 - 1 = 2 * n := by omega
    have hsub2 : 2 * n + 1 - 2 = 2 * n - 1 := by omega
    have hs1 : r = akShift v (2 * n) ↔ akShift r 1 = v := by
      have h := (akShift_cancel_sub (k := 1) hn r v (by omega)).symm
      rwa [hsub1] at h
    have hs2 : r = akShift v (2 * n - 1) ↔ akShift r 2 = v := by
      have h := (akShift_cancel_sub (k := 2) hn r v (by omega)).symm
      rwa [hsub2] at h
    cases b <;> cases dir <;>
    · simp only [akStepStart, akStepEnd, akEdgeSrc, akEdgeDst, Prod.mk.injEq,
        reduceCtorEq, Bool.false_eq_true, false_and, true_and, ↓reduceIte, hs1, hs2]
      by_cases h2 : akShift r 1 = v <;> by_cases h3 : akShift r 2 = v <;> by_cases h1 : r = v <;>
        ((try simp only [h2, ↓reduceIte]); (try simp only [h3, ↓reduceIte]);
         (try simp only [h1, ↓reduceIte]); norm_num)
  have hlist_sum : ∀ l : List (AkEdge n × Bool),
      ((l.map fun st => if st.1 = (false, akShift v (2 * n)) then (if st.2 then (1 : ℤ) else -1) else 0).sum -
       (l.map fun st => if st.1 = (false, v) then (if st.2 then (1 : ℤ) else -1) else 0).sum) +
      ((l.map fun st => if st.1 = (true, akShift v (2 * n - 1)) then (if st.2 then (1 : ℤ) else -1) else 0).sum -
       (l.map fun st => if st.1 = (true, v) then (if st.2 then (1 : ℤ) else -1) else 0).sum) =
      (l.map fun st => if akStepEnd st = v then (1 : ℤ) else 0).sum -
      (l.map fun st => if akStepStart st = v then (1 : ℤ) else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons st tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hc_st := hcontrib st
      linarith
  unfold akWalkEdgeCoeff
  rw [hlist_sum]
  have hpoly := akFace_isClosedEmbeddedPolygon hn idx
  let w := akFaceWalk n idx
  have hw_len : 4 ≤ w.length := four_le_akFaceWalk_length hn idx
  have hlen_pos : 0 < w.length := by omega
  have h_as_fin : ∀ (g : AkEdge n × Bool → ℤ),
      (w.map g).sum = ∑ j : Fin w.length, g (w.get j) := by
    intro g
    have hw_get : w = (List.finRange w.length).map w.get :=
      List.ext_getElem (by simp) (by simp)
    conv_lhs => rw [hw_get, List.map_map]
    rw [← Fin.sum_univ_def]
    rfl
  rw [h_as_fin, h_as_fin, sub_eq_zero]
  let cycNext : Fin w.length ≃ Fin w.length :=
    { toFun := fun j => ⟨(j.1 + 1) % w.length, Nat.mod_lt _ hlen_pos⟩
      invFun := fun j => ⟨(j.1 + w.length - 1) % w.length, Nat.mod_lt _ hlen_pos⟩
      left_inv := fun j => by
        have hj_lt : j.1 < w.length := j.2
        apply Fin.ext; dsimp
        by_cases hlast : j.1 + 1 = w.length
        · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have hmod1 : (j.1 + 1) % w.length = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod1]
          have hEq : j.1 + 1 + w.length - 1 = j.1 + w.length := by omega
          rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
      right_inv := fun j => by
        have hj_lt : j.1 < w.length := j.2
        apply Fin.ext; dsimp
        by_cases h0 : j.1 = 0
        · rw [h0, Nat.zero_add]
          have hmod1 : (w.length - 1) % w.length = w.length - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod1, Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have hEq : j.1 + w.length - 1 = (j.1 - 1) + w.length := by omega
          rw [hEq, Nat.add_mod_right]
          have hmod1 : (j.1 - 1) % w.length = j.1 - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj_lt] }
  rw [← Equiv.sum_comp cycNext (fun j : Fin w.length => if akStepStart (w.get j) = v then (1 : ℤ) else 0)]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [cycNext]
  have hstep_eq : akStepEnd (w.get j) =
      akStepStart (w.get ⟨(j.1 + 1) % w.length, Nat.mod_lt _ hlen_pos⟩) :=
    hpoly.2.2.2 j.1 j.2
  simp only [List.get_eq_getElem] at hstep_eq ⊢
  simp only [hstep_eq]

/-- Period-`6` Chebyshev/Lucas sequence `[0, 1, 1, 0, -1, -1]` solving `φ(k + 2) = φ(k + 1) - φ(k)`. -/
def akPhi (k : ℕ) : ℤ :=
  match k % 6 with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => -1
  | _ => -1

lemma akPhi_rec (k : ℕ) : akPhi (k + 2) = akPhi (k + 1) - akPhi k := by
  have h : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases h with hm | hm | hm | hm | hm | hm <;>
  · unfold akPhi
    have ha : (k + 2) % 6 = (k % 6 + 2) % 6 := Nat.add_mod _ _ _
    have hb : (k + 1) % 6 = (k % 6 + 1) % 6 := Nat.add_mod _ _ _
    rw [ha, hb, hm]
    decide

lemma akBoundary2_true_eq {n : ℕ} (hn : 3 ≤ n) (c : AkFaceIndex n → ℤ) (r : AkVertex n) :
    akBoundary2 c (true, r) =
      if r.1 = 0 then
        - c ⟨0, by omega⟩ - c ⟨2 * n - 1, by omega⟩ + c ⟨2 * n, by omega⟩
      else if r.1 = 1 then
        c ⟨0, by omega⟩ - c ⟨1, by omega⟩ + c ⟨2 * n - 1, by omega⟩
      else if r.1 = n + 1 then
        c ⟨n - 2, by omega⟩ + c ⟨n, by omega⟩ - c ⟨n + 1, by omega⟩
      else
        - c ⟨r.1 - 2, by have := r.2; dsimp [akOrder] at this; omega⟩ +
        c ⟨r.1 - 1, by have := r.2; dsimp [akOrder] at this; omega⟩ -
        c ⟨r.1, by have := r.2; dsimp [akOrder] at this; omega⟩ := by
  have hr : r.1 < 2 * n + 1 := r.2
  let embL : AkVertex n ↪ AkFaceIndex n := ⟨liftAkVert, liftAkVert_inj⟩
  have huniv : (Finset.univ : Finset (AkFaceIndex n)) =
      insert ⟨2 * n + 1, by omega⟩ (Finset.univ.map embL) := by
    ext idx
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
    by_cases htop : idx.1 = 2 * n + 1
    · left; ext; exact htop
    · right; exact ⟨⟨idx.1, by have := idx.2; dsimp [akOrder]; omega⟩, by ext; rfl⟩
  unfold akBoundary2
  rw [huniv, Finset.sum_insert (by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro i h; have := congrArg Fin.val h; have := i.2; dsimp [embL, liftAkVert, akOrder] at *; omega),
    Finset.sum_map]
  have htop_zero : akWalkEdgeCoeff (akFaceWalk n ⟨2 * n + 1, by omega⟩) (true, r) = 0 := by
    unfold akFaceWalk akWalkEdgeCoeff
    have hnot : ¬ ((2 * n + 1 : ℕ) < akOrder n) := by dsimp [akOrder]; omega
    simp only [hnot, ↓reduceDIte, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    simp
  rw [htop_zero, mul_zero, zero_add]
  -- Evaluate each Möbius face's coefficient on `(true, r)`
  have hcoeff : ∀ i : AkVertex n,
      akWalkEdgeCoeff (akFaceWalk n (liftAkVert i)) (true, r) =
        (if i = r then -1 else 0) +
        (if akShift i 1 = r then 1 else 0) +
        (if ¬ isAk4Gon n i ∧ akShift i 2 = r then -1 else 0) +
        (if isAk6Gon n i ∧ akShift i 3 = r then 1 else 0) := by
    intro i
    rw [akFaceWalk_liftAkVert]
    unfold akMobiusFaceWalk akWalkEdgeCoeff
    by_cases h4i : isAk4Gon n i
    · have hnot6i : ¬ isAk6Gon n i := fun h6 => not_isAk4Gon_and_isAk6Gon hn i ⟨h4i, h6⟩
      simp only [h4i, hnot6i, Bool.false_eq_true, ↓reduceIte, not_true_eq_false, false_and, List.map,
        List.sum_cons, List.sum_nil, Prod.mk.injEq, true_and]
      ring
    · simp only [h4i, ↓reduceIte, not_false_eq_true, true_and]
      by_cases h6i : isAk6Gon n i <;>
      · simp only [h6i, Bool.false_eq_true, ↓reduceIte, false_and, true_and, List.map, List.sum_cons,
          List.sum_nil, Prod.mk.injEq]
        ring
  dsimp [embL]
  simp_rw [hcoeff, mul_add, Finset.sum_add_distrib]
  let p1 : AkVertex n := akShift r (2 * n)
  let p2 : AkVertex n := akShift r (2 * n - 1)
  let p3 : AkVertex n := akShift r (2 * n - 2)
  have hsub1 : 2 * n + 1 - 1 = 2 * n := by omega
  have hsub2 : 2 * n + 1 - 2 = 2 * n - 1 := by omega
  have hsub3 : 2 * n + 1 - 3 = 2 * n - 2 := by omega
  have hs1 : ∀ i : AkVertex n, (akShift i 1 = r) ↔ (i = p1) := by
    intro i; have h := akShift_cancel_sub (k := 1) hn i r (by omega); rwa [hsub1] at h
  have hs2 : ∀ i : AkVertex n, (akShift i 2 = r) ↔ (i = p2) := by
    intro i; have h := akShift_cancel_sub (k := 2) hn i r (by omega); rwa [hsub2] at h
  have hs3 : ∀ i : AkVertex n, (akShift i 3 = r) ↔ (i = p3) := by
    intro i; have h := akShift_cancel_sub (k := 3) hn i r (by omega); rwa [hsub3] at h
  simp_rw [hs1, hs2, hs3]
  have hsum1 : ∑ x : AkVertex n, c (liftAkVert x) * (if x = r then (-1 : ℤ) else 0) =
      - c (liftAkVert r) := by simp
  have hsum2 : ∑ x : AkVertex n, c (liftAkVert x) * (if x = p1 then (1 : ℤ) else 0) =
      c (liftAkVert p1) := by simp
  have hsum3 : ∑ x : AkVertex n, c (liftAkVert x) * (if ¬ isAk4Gon n x ∧ x = p2 then (-1 : ℤ) else 0) =
      if ¬ isAk4Gon n p2 then - c (liftAkVert p2) else 0 := by
    by_cases hp : ¬ isAk4Gon n p2
    · have : ∀ x : AkVertex n, (¬ isAk4Gon n x ∧ x = p2) ↔ x = p2 := by
        intro x; exact ⟨And.right, fun h => ⟨h.symm ▸ hp, h⟩⟩
      simp_rw [this]; simp [hp]
    · have : ∀ x : AkVertex n, ¬ (¬ isAk4Gon n x ∧ x = p2) := by
        rintro x ⟨h1, rfl⟩; exact hp h1
      have hzero : ∀ x : AkVertex n, (if ¬ isAk4Gon n x ∧ x = p2 then (-1 : ℤ) else 0) = 0 := fun x => by simp [this x]
      simp_rw [hzero]; simp [hp]
  have hsum4 : ∑ x : AkVertex n, c (liftAkVert x) * (if isAk6Gon n x ∧ x = p3 then (1 : ℤ) else 0) =
      if isAk6Gon n p3 then c (liftAkVert p3) else 0 := by
    by_cases hp : isAk6Gon n p3
    · have : ∀ x : AkVertex n, (isAk6Gon n x ∧ x = p3) ↔ x = p3 := by
        intro x; exact ⟨And.right, fun h => ⟨h.symm ▸ hp, h⟩⟩
      simp_rw [this]; simp [hp]
    · have : ∀ x : AkVertex n, ¬ (isAk6Gon n x ∧ x = p3) := by
        rintro x ⟨h1, rfl⟩; exact hp h1
      have hzero : ∀ x : AkVertex n, (if isAk6Gon n x ∧ x = p3 then (1 : ℤ) else 0) = 0 := fun x => by simp [this x]
      simp_rw [hzero]; simp [hp]
  rw [hsum1, hsum2, hsum3, hsum4]
  by_cases hr0 : r.1 = 0
  · have hp1 : liftAkVert p1 = ⟨2 * n, by omega⟩ := by
      ext; dsimp [liftAkVert, p1, akShift, akOrder]; rw [hr0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have hp2_val : p2.1 = 2 * n - 1 := by
      dsimp [p2, akShift, akOrder]; rw [hr0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have hp2 : liftAkVert p2 = ⟨2 * n - 1, by omega⟩ := by ext; exact hp2_val
    have hp2_not4 : ¬ isAk4Gon n p2 := by unfold isAk4Gon; rw [hp2_val]; omega
    have hp3_not6 : ¬ isAk6Gon n p3 := by
      unfold isAk6Gon; dsimp [p3, akShift, akOrder]
      rw [hr0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    have hr_lift : liftAkVert r = ⟨0, by omega⟩ := by ext; exact hr0
    have h0_eq : (⟨0, by omega⟩ : AkFaceIndex n) = 0 := Fin.ext rfl
    rw [hr_lift, hp1, hp2, h0_eq]
    simp only [hr0, ↓reduceIte, hp2_not4, not_false_eq_true, hp3_not6]
    linarith
  · by_cases hr1 : r.1 = 1
    · have hp1 : liftAkVert p1 = ⟨0, by omega⟩ := by
        apply Fin.ext
        dsimp [liftAkVert, p1, akShift, akOrder]
        rw [hr1]
        have h12n : 1 + 2 * n = 2 * n + 1 := by omega
        rw [h12n]
        exact Nat.mod_self _
      have hp2_4 : isAk4Gon n p2 := by
        unfold isAk4Gon; dsimp [p2, akShift, akOrder]
        rw [hr1, Nat.mod_eq_of_lt (by omega)]; right; omega
      have hp3_val : p3.1 = 2 * n - 1 := by
        dsimp [p3, akShift, akOrder]; rw [hr1, Nat.mod_eq_of_lt (by omega)]; omega
      have hp3 : liftAkVert p3 = ⟨2 * n - 1, by omega⟩ := by ext; exact hp3_val
      have hp3_6 : isAk6Gon n p3 := by unfold isAk6Gon; rw [hp3_val]; right; rfl
      have hr_lift : liftAkVert r = ⟨1, by omega⟩ := by ext; exact hr1
      have h0_eq : (⟨0, by omega⟩ : AkFaceIndex n) = 0 := Fin.ext rfl
      have h1_eq : (⟨1, by omega⟩ : AkFaceIndex n) = 1 := Fin.ext rfl
      rw [hr_lift, hp1, hp3, h0_eq, h1_eq]
      simp only [hr1, Nat.one_ne_zero, ↓reduceIte, hp2_4, not_true_eq_false, hp3_6]
      linarith
    · by_cases hrn1 : r.1 = n + 1
      · have hp1 : liftAkVert p1 = ⟨n, by omega⟩ := by
          ext; dsimp [liftAkVert, p1, akShift, akOrder]
          rw [hrn1]; have : n + 1 + 2 * n = n + (2 * n + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hp2_4 : isAk4Gon n p2 := by
          unfold isAk4Gon; dsimp [p2, akShift, akOrder]
          rw [hrn1]; have : n + 1 + (2 * n - 1) = (n - 1) + (2 * n + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; left; rfl
        have hp3_val : p3.1 = n - 2 := by
          dsimp [p3, akShift, akOrder]; rw [hrn1]
          have : n + 1 + (2 * n - 2) = (n - 2) + (2 * n + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hp3 : liftAkVert p3 = ⟨n - 2, by omega⟩ := by ext; exact hp3_val
        have hp3_6 : isAk6Gon n p3 := by unfold isAk6Gon; rw [hp3_val]; left; rfl
        have hr_lift : liftAkVert r = ⟨n + 1, by omega⟩ := by ext; exact hrn1
        have hne0 : n + 1 ≠ 0 := by omega
        have hne1 : n + 1 ≠ 1 := by omega
        rw [hr_lift, hp1, hp3]
        simp only [hrn1, hne0, hne1, ↓reduceIte, hp2_4, not_true_eq_false, hp3_6]
        linarith
      · have hr2 : 2 ≤ r.1 := by omega
        have hp1 : liftAkVert p1 = ⟨r.1 - 1, by omega⟩ := by
          ext; dsimp [liftAkVert, p1, akShift, akOrder]
          have : r.1 + 2 * n = (r.1 - 1) + (2 * n + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hp2_val : p2.1 = r.1 - 2 := by
          dsimp [p2, akShift, akOrder]
          have : r.1 + (2 * n - 1) = (r.1 - 2) + (2 * n + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hp2 : liftAkVert p2 = ⟨r.1 - 2, by omega⟩ := by ext; exact hp2_val
        have hp2_not4 : ¬ isAk4Gon n p2 := by unfold isAk4Gon; rw [hp2_val]; omega
        have hp3_not6 : ¬ isAk6Gon n p3 := by
          unfold isAk6Gon; dsimp [p3, akShift, akOrder]
          by_cases hr3 : r.1 = 2
          · rw [hr3, Nat.mod_eq_of_lt (by omega)]; omega
          · have : r.1 + (2 * n - 2) = (r.1 - 3) + (2 * n + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        have hr_lift : liftAkVert r = ⟨r.1, by omega⟩ := by ext; rfl
        rw [hr_lift, hp1, hp2]
        simp only [hr0, hr1, hrn1, ↓reduceIte, hp2_not4, not_false_eq_true, hp3_not6]
        linarith

/-- **Vanishing Second Integral Cellular Homology (`H_2(Y_{2n+1}; ℤ) = 0` for All `n ≥ 3`)**:
The cellular `2`-boundary operator `∂₂` of `Y_{2n+1}` is injective over `ℤ`. -/
theorem akBoundary2_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (akBoundary2 (n := n)) := by
  suffices hker : ∀ c : AkFaceIndex n → ℤ, (∀ e, akBoundary2 c e = 0) → ∀ idx, c idx = 0 by
    intro c₁ c₂ hEq
    funext idx
    have hdiff : ∀ e, akBoundary2 (fun j => c₁ j - c₂ j) e = 0 := by
      intro e
      have hlin : akBoundary2 (fun j => c₁ j - c₂ j) e = akBoundary2 c₁ e - akBoundary2 c₂ e := by
        unfold akBoundary2
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib]
      rw [hlin, congrFun hEq e, sub_self]
    exact sub_eq_zero.mp (hker _ hdiff idx)
  intro c hc
  let f : ℕ → ℤ := fun k =>
    if hk : k < 2 * n + 2 then c ⟨k, hk⟩ else 0
  have hf_eq : ∀ (k : ℕ) (hk : k < 2 * n + 2), c ⟨k, hk⟩ = f k := by
    intro k hk; dsimp [f]; simp only [hk, ↓reduceDIte]
  -- Extract the `2n + 1` homogeneous circle-edge equations
  have heq0 : - f 0 - f (2 * n - 1) + f (2 * n) = 0 := by
    have h := hc (true, ⟨0, by dsimp [akOrder]; omega⟩)
    rw [akBoundary2_true_eq hn] at h
    simp only [↓reduceIte, hf_eq] at h
    exact h
  have heq1 : f 0 - f 1 + f (2 * n - 1) = 0 := by
    have h := hc (true, ⟨1, by dsimp [akOrder]; omega⟩)
    rw [akBoundary2_true_eq hn] at h
    simp only [Nat.one_ne_zero, ↓reduceIte, hf_eq] at h
    exact h
  have heqn1 : f (n - 2) + f n - f (n + 1) = 0 := by
    have h := hc (true, ⟨n + 1, by dsimp [akOrder]; omega⟩)
    rw [akBoundary2_true_eq hn] at h
    have hne0 : n + 1 ≠ 0 := by omega
    have hne1 : n + 1 ≠ 1 := by omega
    simp only [hne0, hne1, ↓reduceIte, hf_eq] at h
    exact h
  have hrec1 : ∀ k : ℕ, k + 2 ≤ n → f (k + 2) = f (k + 1) - f k := by
    intro k hk
    have h := hc (true, ⟨k + 2, by dsimp [akOrder]; omega⟩)
    rw [akBoundary2_true_eq hn] at h
    have hne0 : k + 2 ≠ 0 := by omega
    have hne1 : k + 2 ≠ 1 := by omega
    have hnen1 : k + 2 ≠ n + 1 := by omega
    simp only [hne0, hne1, hnen1, ↓reduceIte, Nat.add_sub_cancel, hf_eq] at h
    have hk1 : k + 2 - 1 = k + 1 := by omega
    rw [hk1] at h
    linarith
  have hrec2 : ∀ j : ℕ, j + 2 ≤ n → f (n + (j + 2)) = f (n + (j + 1)) - f (n + j) := by
    intro j hj
    have h := hc (true, ⟨n + j + 2, by dsimp [akOrder]; omega⟩)
    rw [akBoundary2_true_eq hn] at h
    have hne0 : n + j + 2 ≠ 0 := by omega
    have hne1 : n + j + 2 ≠ 1 := by omega
    have hnen1 : n + j + 2 ≠ n + 1 := by omega
    simp only [hne0, hne1, hnen1, ↓reduceIte, hf_eq] at h
    have ha : n + j + 2 - 2 = n + j := by omega
    have hb : n + j + 2 - 1 = n + (j + 1) := by omega
    have hc' : n + j + 2 = n + (j + 2) := by omega
    rw [ha, hb, hc'] at h
    linarith
  -- Closed-form Chebyshev/Lucas propagation on `[0, n]` and `[n, 2n]`
  have hphi_seg : ∀ (g : ℕ → ℤ), (∀ k, k + 2 ≤ n → g (k + 2) = g (k + 1) - g k) →
      ∀ k, k + 1 ≤ n → g (k + 1) = - akPhi k * g 0 + akPhi (k + 1) * g 1 := by
    intro g hrec k hk
    suffices hpair : ∀ m ≤ n,
        g m = (if m = 0 then g 0 else - akPhi (m - 1) * g 0 + akPhi m * g 1) by
      have := hpair (k + 1) hk
      simpa using this
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro hm
      rcases m with _ | _ | m
      · simp
      · unfold akPhi; simp
      · have hr' := hrec m (by omega)
        have hm1 := ihm (m + 1) (by omega) (by omega)
        have hm0 := ihm m (by omega) (by omega)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at hm1 ⊢
        rw [hr', hm1, hm0]
        rcases m with _ | m
        · unfold akPhi; simp; ring
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, akPhi_rec]
          ring
  have hf_low : ∀ k : ℕ, 1 ≤ k → k ≤ n → f k = - akPhi (k - 1) * f 0 + akPhi k * f 1 := by
    intro k hk1 hkn
    have := hphi_seg f hrec1 (k - 1) (by omega)
    rwa [Nat.sub_add_cancel hk1] at this
  let g : ℕ → ℤ := fun j => f (n + j)
  have hg_rec : ∀ j, j + 2 ≤ n → g (j + 2) = g (j + 1) - g j := hrec2
  have hf_high : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      f (n + j) = - akPhi (j - 1) * f n + akPhi j * f (n + 1) := by
    intro j hj1 hjn
    have := hphi_seg g hg_rec (j - 1) (by omega)
    rwa [Nat.sub_add_cancel hj1] at this
  have hfn : f n = - akPhi (n - 1) * f 0 + akPhi n * f 1 := hf_low n (by omega) (le_refl n)
  have hfn_2 : f (n - 2) = (if n = 3 then f 1 else - akPhi (n - 3) * f 0 + akPhi (n - 2) * f 1) := by
    by_cases hn3 : n = 3
    · subst hn3; simp
    · simp only [hn3, ↓reduceIte]
      have := hf_low (n - 2) (by omega) (by omega)
      have hsub : n - 2 - 1 = n - 3 := by omega
      rwa [hsub] at this
  have hfn1 : f (n + 1) = f (n - 2) + f n := by linarith
  have hf2n_1 : f (2 * n - 1) = - akPhi (n - 2) * f n + akPhi (n - 1) * f (n + 1) := by
    have hEq_idx : 2 * n - 1 = n + (n - 1) := by omega
    rw [hEq_idx, hf_high (n - 1) (by omega) (by omega)]
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub]
  have hf2n : f (2 * n) = - akPhi (n - 1) * f n + akPhi n * f (n + 1) := by
    have hEq_idx : 2 * n = n + n := by omega
    rw [hEq_idx, hf_high n (by omega) (le_refl n)]
  -- Evaluate `heq0` and `heq1` across the `6` residue classes of `n % 6` (with `n = 3` vs `n ≥ 4`)
  have hf01 : f 0 = 0 ∧ f 1 = 0 := by
    by_cases hn3 : n = 3
    · subst hn3
      have hfn_2' : f (3 - 2) = f 1 := rfl
      rw [hf2n_1, hf2n, hfn1, hfn_2', hfn] at heq0
      rw [hf2n_1, hfn1, hfn_2', hfn] at heq1
      unfold akPhi at heq0 heq1
      norm_num at heq0 heq1
      exact ⟨by linarith, by linarith⟩
    · simp only [hn3, ↓reduceIte] at hfn_2
      let m : ℕ := n - 3
      have hm0 : akPhi (n - 3) = akPhi m := rfl
      have hm1 : akPhi (n - 2) = akPhi (m + 1) := congrArg akPhi (by omega)
      have hm2 : akPhi (n - 1) = akPhi (m + 2) := congrArg akPhi (by omega)
      have hm3 : akPhi n = akPhi (m + 3) := congrArg akPhi (by omega)
      rw [hf2n_1, hf2n, hfn1, hfn_2, hfn] at heq0
      rw [hf2n_1, hfn1, hfn_2, hfn] at heq1
      rw [hm0, hm1, hm2, hm3] at heq0 heq1
      have hmod6 : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨
          m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hmod6 with hm | hm | hm | hm | hm | hm <;>
      · unfold akPhi at heq0 heq1
        have ha : (m + 1) % 6 = (m % 6 + 1) % 6 := Nat.add_mod _ _ _
        have hb : (m + 2) % 6 = (m % 6 + 2) % 6 := Nat.add_mod _ _ _
        have hc_m : (m + 3) % 6 = (m % 6 + 3) % 6 := Nat.add_mod _ _ _
        rw [ha, hb, hc_m, hm] at heq0 heq1
        norm_num at heq0 heq1
        exact ⟨by linarith, by linarith⟩
  have hf_all_mobius : ∀ k ≤ 2 * n, f k = 0 := by
    intro k hk
    by_cases hkn : k ≤ n
    · by_cases hk0 : k = 0
      · subst hk0; exact hf01.1
      · rw [hf_low k (by omega) hkn, hf01.1, hf01.2]; ring
    · have hfn0 : f n = 0 := by rw [hfn, hf01.1, hf01.2]; ring
      have hfn2_0 : f (n - 2) = 0 := by
        rw [hfn_2]; split_ifs <;> (rw [hf01.2]; try rw [hf01.1]; ring)
      have hfn1_0 : f (n + 1) = 0 := by rw [hfn1, hfn2_0, hfn0]; ring
      have hEq : k = n + (k - n) := by omega
      rw [hEq, hf_high (k - n) (by omega) (by omega), hfn0, hfn1_0]; ring
  -- Finally, `(false, 0)` only meets Möbius faces and `(2n + 1)`, forcing `c (2n + 1) = 0`!
  have hf_top : c ⟨2 * n + 1, by omega⟩ = 0 := by
    have h := hc (false, ⟨0, by dsimp [akOrder]; omega⟩)
    let embL : AkVertex n ↪ AkFaceIndex n := ⟨liftAkVert, liftAkVert_inj⟩
    have huniv : (Finset.univ : Finset (AkFaceIndex n)) =
        insert ⟨2 * n + 1, by omega⟩ (Finset.univ.map embL) := by
      ext idx
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
      by_cases htop : idx.1 = 2 * n + 1
      · left; ext; exact htop
      · right; exact ⟨⟨idx.1, by have := idx.2; dsimp [akOrder]; omega⟩, by ext; rfl⟩
    unfold akBoundary2 at h
    rw [huniv, Finset.sum_insert (by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
      intro i hi; have := congrArg Fin.val hi; have := i.2; dsimp [embL, liftAkVert, akOrder] at *; omega),
      Finset.sum_map] at h
    have hmob0 : ∑ x : AkVertex n,
        c (embL x) * akWalkEdgeCoeff (akFaceWalk n (embL x)) (false, ⟨0, by dsimp [akOrder]; omega⟩) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hx_le : x.1 ≤ 2 * n := by have := x.2; dsimp [akOrder] at this; omega
      have hcx : c (embL x) = f x.1 := hf_eq x.1 (by omega)
      rw [hcx, hf_all_mobius x.1 hx_le, zero_mul]
    rw [hmob0, add_zero] at h
    have htop1 : akWalkEdgeCoeff (akFaceWalk n ⟨2 * n + 1, by omega⟩)
        (false, ⟨0, by dsimp [akOrder]; omega⟩) = 1 := by
      unfold akFaceWalk akWalkEdgeCoeff
      have hnot : ¬ ((2 * n + 1 : ℕ) < akOrder n) := by dsimp [akOrder]; omega
      simp only [hnot, ↓reduceDIte, List.map_map]
      let z0 : AkVertex n := ⟨0, by dsimp [akOrder]; omega⟩
      change ((List.finRange (akOrder n)).map
        (fun r : AkVertex n => if (false, r) = (false, z0) then (1 : ℤ) else 0)).sum = 1
      rw [← Fin.sum_univ_def]
      simp
    rw [htop1, mul_one] at h
    exact h
  intro idx
  by_cases htop : idx.1 = 2 * n + 1
  · have : idx = ⟨2 * n + 1, by omega⟩ := Fin.ext htop
    rw [this]; exact hf_top
  · rw [hf_eq idx.1 idx.2]
    exact hf_all_mobius idx.1 (by have := idx.2; omega)

/-! ## Section 4: Intrinsic Normal `T`-Bundle Monodromy Classification (`n ≥ 3`) -/

/-- Given the two half-edges `{h_in, h_out}` of face `D` at vertex `v`, returns the canonical
`0`-th normal half-edge (the minimum of `{0, 1, 2, 3} \ {h_in, h_out}`). -/
def akNormalZero (h1 h2 : AkHalfEdge) : AkHalfEdge :=
  if (0 : AkHalfEdge) ≠ h1 ∧ (0 : AkHalfEdge) ≠ h2 then 0
  else if (1 : AkHalfEdge) ≠ h1 ∧ (1 : AkHalfEdge) ≠ h2 then 1
  else 2

/-- Given `{h_in, h_out}` at `v`, returns the canonical `1`-st normal half-edge (the maximum of
`{0, 1, 2, 3} \ {h_in, h_out}`). -/
def akNormalOne (h1 h2 : AkHalfEdge) : AkHalfEdge :=
  if (3 : AkHalfEdge) ≠ h1 ∧ (3 : AkHalfEdge) ≠ h2 then 3
  else if (2 : AkHalfEdge) ≠ h1 ∧ (2 : AkHalfEdge) ≠ h2 then 2
  else 1

/-- Checks whether another face `gIdx ≠ fIdx` traverses undirected edge `st.1` so as to connect
normal half-edge `hu` at `akStepStart st` to normal half-edge `hw` at `akStepEnd st`. -/
def akWingConnects {n : ℕ} (fIdx : AkFaceIndex n) (st : AkEdge n × Bool)
    (hu hw : AkHalfEdge) : Bool :=
  (List.finRange (2 * n + 2)).any fun gIdx =>
    (gIdx != fIdx) &&
    let w := akFaceWalk n gIdx
    (List.finRange w.length).any fun l =>
      let cur := w.get l
      if cur.1 == st.1 then
        let prev := w.get ⟨(l.1 + w.length - 1) % w.length,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; rw [h] at l; exact Fin.elim0 l))⟩
        let nxt := w.get ⟨(l.1 + 1) % w.length,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; rw [h] at l; exact Fin.elim0 l))⟩
        if cur.2 == st.2 then
          (akIncomingHalfEdge prev == hu) && (akOutgoingHalfEdge nxt == hw)
        else
          (akOutgoingHalfEdge nxt == hu) && (akIncomingHalfEdge prev == hw)
      else false

/-- Intrinsic `ℤ/2ℤ` normal-fiber flip parity along step `j` of `D = akFaceWalk n fIdx`:
`true` iff the normal wing starting at `akNormalZero` at the start of step `j` arrives at
`akNormalOne` at the end of step `j`. -/
def akStepNormalFlip {n : ℕ} (fIdx : AkFaceIndex n) (j : ℕ) : Bool :=
  let w := akFaceWalk n fIdx
  if hj : j < w.length then
    let stPrev := w.get ⟨(j + w.length - 1) % w.length, Nat.mod_lt _ (by omega)⟩
    let stCur := w.get ⟨j, hj⟩
    let stNext := w.get ⟨(j + 1) % w.length, Nat.mod_lt _ (by omega)⟩
    let hu0 := akNormalZero (akIncomingHalfEdge stPrev) (akOutgoingHalfEdge stCur)
    let hw1 := akNormalOne (akIncomingHalfEdge stCur) (akOutgoingHalfEdge stNext)
    akWingConnects fIdx stCur hu0 hw1
  else false

/-- Intrinsic normal `T`-bundle triviality of cellular `2`-cell `fIdx` in `Y_{2n+1}`:
`true` iff the `ℤ/2ℤ` sum (XOR) of `akStepNormalFlip` around `∂D` vanishes (`false`). -/
def akFaceTBundleIsTrivial (n : ℕ) (fIdx : AkFaceIndex n) : Bool :=
  !(((List.range (akFaceWalk n fIdx).length).map (akStepNormalFlip fIdx)).foldl Bool.xor false)

/-- Closed-form `T`-bundle triviality predicate for `Y_{2n+1}` (`n ≥ 3`):
for `n = 3` (`Y_7`), all faces except pentagons `3` and `4` have trivial `T`-bundle;
for `n ≥ 4`, all faces except the four pentagons `{0, n - 3, n, 2n - 2}` have trivial `T`-bundle. -/
def akClosedFormTBundleTrivial (n : ℕ) (fIdx : AkFaceIndex n) : Bool :=
  if n = 3 then
    decide (fIdx.1 ≠ 3 ∧ fIdx.1 ≠ 4)
  else
    decide (fIdx.1 ≠ 0 ∧ fIdx.1 ≠ n - 3 ∧ fIdx.1 ≠ n ∧ fIdx.1 ≠ 2 * n - 2)

lemma akClosedFormTBundleTrivial_of_length_ne_five {n : ℕ} (hn : 3 ≤ n)
    (idx : AkFaceIndex n) (hlen : (akFaceWalk n idx).length ≠ 5) :
    akClosedFormTBundleTrivial n idx = true := by
  rw [akFaceWalk_length] at hlen
  unfold akClosedFormTBundleTrivial
  by_cases hn3 : n = 3
  · subst hn3
    simp only [↓reduceIte, decide_eq_true_eq]
    by_cases hlt : idx.1 < akOrder 3
    · simp only [hlt, ↓reduceDIte] at hlen
      unfold isAk4Gon isAk6Gon at hlen
      dsimp [akOrder] at hlt hlen ⊢
      split_ifs at hlen <;> omega
    · dsimp [akOrder] at hlt; omega
  · simp only [hn3, ↓reduceIte, decide_eq_true_eq]
    by_cases hlt : idx.1 < akOrder n
    · simp only [hlt, ↓reduceDIte] at hlen
      unfold isAk4Gon isAk6Gon at hlen
      dsimp [akOrder] at hlt hlen ⊢
      split_ifs at hlen <;> omega
    · dsimp [akOrder] at hlt; omega

/-- At minimal open complexity `n = 3` (`Y_7`, `7` true vertices), the intrinsic `K_4`-link
normal holonomy `akFaceTBundleIsTrivial 3` agrees identically with `akClosedFormTBundleTrivial 3`
(`6` trivial-bundle faces including both `4`-gons, both `6`-gons, the `7`-gon, and pentagon `0`,
plus `2` nontrivial-bundle pentagons `3` and `4`). -/
theorem akFaceTBundleIsTrivial_three (idx : AkFaceIndex 3) :
    akFaceTBundleIsTrivial 3 idx = akClosedFormTBundleTrivial 3 idx := by
  fin_cases idx <;> decide

/-! ## Section 5: Pairwise Edge/Vertex Intersections and Universal Failure of Fagan–Qiu–Wang Lemma 7 -/

/-- **Edge-Disjointness of the Two `4`-Gons (`n ≥ 3`)**: For every `n ≥ 3`, the two `4`-gons
`n - 1` and `2n` of `Y_{2n+1}` share **zero** undirected boundary edges. -/
theorem akFourGons_disjoint_edges {n : ℕ} (hn : 3 ≤ n)
    {q₁ q₂ : AkFaceIndex n}
    (hlen₁ : (akFaceWalk n q₁).length = 4)
    (hlen₂ : (akFaceWalk n q₂).length = 4)
    (hne : q₁ ≠ q₂) :
    Disjoint (akFaceEdgeSet n q₁) (akFaceEdgeSet n q₂) := by
  have h4_char : ∀ q : AkFaceIndex n, (akFaceWalk n q).length = 4 →
      q.1 = n - 1 ∨ q.1 = 2 * n := by
    intro q hq
    rw [akFaceWalk_length] at hq
    by_cases hlt : q.1 < akOrder n
    · simp only [hlt, ↓reduceDIte] at hq
      by_cases h4 : isAk4Gon n ⟨q.1, hlt⟩
      · exact h4
      · simp only [h4, ↓reduceIte] at hq; split_ifs at hq <;> omega
    · simp only [hlt, ↓reduceDIte, akOrder] at hq; omega
  have hq₁ := h4_char q₁ hlen₁
  have hq₂ := h4_char q₂ hlen₂
  -- Symmetry reduces to `q₁.1 = n - 1` and `q₂.1 = 2n`
  suffices hpair : ∀ (a b : AkFaceIndex n), a.1 = n - 1 → b.1 = 2 * n →
      Disjoint (akFaceEdgeSet n a) (akFaceEdgeSet n b) by
    rcases hq₁ with ha1 | ha2 <;> rcases hq₂ with hb1 | hb2
    · exact (hne (Fin.ext (ha1.trans hb1.symm))).elim
    · exact hpair q₁ q₂ ha1 hb2
    · exact (hpair q₂ q₁ hb1 ha2).symm
    · exact (hne (Fin.ext (ha2.trans hb2.symm))).elim
  intro a b ha hb
  rw [Finset.disjoint_left]
  rintro ⟨kind, r⟩ hma hmb
  have halt : a.1 < akOrder n := by dsimp [akOrder]; omega
  have hblt : b.1 < akOrder n := by dsimp [akOrder]; omega
  have ha4 : isAk4Gon n ⟨a.1, halt⟩ := Or.inl ha
  have hb4 : isAk4Gon n ⟨b.1, hblt⟩ := Or.inr hb
  cases kind
  · rw [mem_akFaceEdgeSet_false_iff] at hma hmb
    simp only [halt, hblt, ↓reduceDIte, akSecondGamma, ha4, hb4, ↓reduceIte] at hma hmb
    have hra : r.1 = n - 1 ∨ r.1 = n + 1 := by
      rcases hma with h | h
      · left; exact (congrArg Fin.val h).trans ha
      · right; have := congrArg Fin.val h; dsimp [akShift, akOrder] at this
        rw [ha, Nat.mod_eq_of_lt (by omega)] at this; omega
    have hrb : r.1 = 2 * n ∨ r.1 = 1 := by
      rcases hmb with h | h
      · left; exact (congrArg Fin.val h).trans hb
      · right; have := congrArg Fin.val h; dsimp [akShift, akOrder] at this
        rw [hb] at this
        have h2n2 : 2 * n + 2 = 1 + (2 * n + 1) := by omega
        rw [h2n2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this; exact this
    omega
  · rw [mem_akFaceEdgeSet_true_iff] at hma hmb
    simp only [halt, hblt, ↓reduceDIte, ha4, hb4, ↓reduceIte] at hma hmb
    have hra : r.1 = n ∨ r.1 = n - 1 := by
      rcases hma with h | h
      · left; have := congrArg Fin.val h; dsimp [akShift, akOrder] at this
        rw [ha, Nat.mod_eq_of_lt (by omega)] at this; omega
      · right; exact (congrArg Fin.val h).trans ha
    have hrb : r.1 = 0 ∨ r.1 = 2 * n := by
      rcases hmb with h | h
      · left; have := congrArg Fin.val h; dsimp [akShift, akOrder] at this
        rw [hb] at this
        rw [Nat.mod_self] at this; exact this
      · right; exact (congrArg Fin.val h).trans hb
    omega

/-- **Vertex-Disjointness of the Two `4`-Gons for `n ≥ 4`**: While in `Y_7` (`n = 3`) the two
`4`-gons `{2, 3, 4, 5}` and `{6, 0, 1, 2}` meet at the single vertex `2`, for every `n ≥ 4` the
two `4`-gons of `Y_{2n+1}` have completely disjoint vertex sets. -/
theorem akFourGons_disjoint_vertices {n : ℕ} (hn : 4 ≤ n)
    {q₁ q₂ : AkFaceIndex n}
    (hlen₁ : (akFaceWalk n q₁).length = 4)
    (hlen₂ : (akFaceWalk n q₂).length = 4)
    (hne : q₁ ≠ q₂) :
    Disjoint (akFaceVertexSet n q₁) (akFaceVertexSet n q₂) := by
  have h4_char : ∀ q : AkFaceIndex n, (akFaceWalk n q).length = 4 →
      q.1 = n - 1 ∨ q.1 = 2 * n := by
    intro q hq
    rw [akFaceWalk_length] at hq
    by_cases hlt : q.1 < akOrder n
    · simp only [hlt, ↓reduceDIte] at hq
      by_cases h4 : isAk4Gon n ⟨q.1, hlt⟩
      · exact h4
      · simp only [h4, ↓reduceIte] at hq; split_ifs at hq <;> omega
    · simp only [hlt, ↓reduceDIte, akOrder] at hq; omega
  suffices hpair : ∀ (a b : AkFaceIndex n), a.1 = n - 1 → b.1 = 2 * n →
      Disjoint (akFaceVertexSet n a) (akFaceVertexSet n b) by
    rcases h4_char q₁ hlen₁ with ha1 | ha2 <;> rcases h4_char q₂ hlen₂ with hb1 | hb2
    · exact (hne (Fin.ext (ha1.trans hb1.symm))).elim
    · exact hpair q₁ q₂ ha1 hb2
    · exact (hpair q₂ q₁ hb1 ha2).symm
    · exact (hne (Fin.ext (ha2.trans hb2.symm))).elim
  intro a b ha hb
  rw [Finset.disjoint_left]
  intro v hva hvb
  have halt : a.1 < akOrder n := by dsimp [akOrder]; omega
  have hblt : b.1 < akOrder n := by dsimp [akOrder]; omega
  have ha4 : isAk4Gon n ⟨a.1, halt⟩ := Or.inl ha
  have hb4 : isAk4Gon n ⟨b.1, hblt⟩ := Or.inr hb
  unfold akFaceVertexSet akFaceWalk akMobiusFaceWalk at hva hvb
  simp only [halt, hblt, ↓reduceDIte, ha4, hb4, ↓reduceIte, List.map, akStepStart,
    akEdgeSrc, akEdgeDst, akShift_add, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false] at hva hvb
  have hva_val : v.1 ∈ ({n - 1, n, n + 2, n + 1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hva with rfl | rfl | rfl | rfl
    · left; exact ha
    · right; left; dsimp [akShift, akOrder]; rw [ha, Nat.mod_eq_of_lt (by omega)]; omega
    · right; right; left; dsimp [akShift, akOrder]; rw [ha, Nat.mod_eq_of_lt (by omega)]; omega
    · right; right; right; dsimp [akShift, akOrder]; rw [ha, Nat.mod_eq_of_lt (by omega)]; omega
  have hvb_val : v.1 ∈ ({2 * n, 0, 2, 1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hvb with rfl | rfl | rfl | rfl
    · left; exact hb
    · right; left; dsimp [akShift, akOrder]; rw [hb]
      exact Nat.mod_self _
    · right; right; left; dsimp [akShift, akOrder]; rw [hb]
      have : 2 * n + 3 = 2 + (2 * n + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · right; right; right; dsimp [akShift, akOrder]; rw [hb]
      have : 2 * n + 2 = 1 + (2 * n + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hva_val hvb_val
  omega

/-- Exact count of `4`-gons in `Y_{2n+1}` (`n ≥ 3`): **only `2`** (`n - 1` and `2n`). -/
theorem akFourGon_count_eq_two {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter (fun idx : AkFaceIndex n => (akFaceWalk n idx).length = 4)).card = 2 := by
  let q1 : AkFaceIndex n := ⟨n - 1, by omega⟩
  let q2 : AkFaceIndex n := ⟨2 * n, by omega⟩
  have hEq : Finset.univ.filter (fun idx : AkFaceIndex n => (akFaceWalk n idx).length = 4) =
      {q1, q2} := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, akFaceWalk_length,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases hlt : idx.1 < akOrder n
    · simp only [hlt, ↓reduceDIte, isAk4Gon]
      constructor
      · intro h
        split_ifs at h with h4 h6
        · rcases h4 with h1 | h2
          · left; ext; exact h1
          · right; ext; exact h2
        · omega
        · omega
      · rintro (rfl | rfl)
        · have : (q1.1 = n - 1 ∨ q1.1 = 2 * n) := Or.inl rfl
          simp [this]
        · have : (q2.1 = n - 1 ∨ q2.1 = 2 * n) := Or.inr rfl
          simp [this]
    · simp only [hlt, ↓reduceDIte, akOrder]
      constructor
      · intro; omega
      · rintro (rfl | rfl) <;> (dsimp [q1, q2, akOrder] at hlt; omega)
  rw [hEq, Finset.card_pair]
  intro h; have := congrArg Fin.val h; dsimp [q1, q2] at this; omega

/-- **`(4-Gon, 5-Gon)` Single-Edge Intersection Ceiling (`n ≥ 3`)**: For every `n ≥ 3`, every
`4`-gon `q` and every `5`-gon `p` of `Y_{2n+1}` share **at most `1`** boundary edge!
Geometrically, the unique cyclic predecessor `q - 1` whose `S`-edge window `{q - 1, q, q + 1}`
would overlap `q`'s `S`-edges `{q, q + 1}` in `2` edges is occupied by the two `6`-gons
`n - 2` and `2n - 1`. -/
theorem akFourGon_fiveGon_sharedEdges_card_le_one {n : ℕ} (hn : 3 ≤ n)
    {q p : AkFaceIndex n}
    (hq : (akFaceWalk n q).length = 4)
    (hp : (akFaceWalk n p).length = 5) :
    (akFaceEdgeSet n q ∩ akFaceEdgeSet n p).card ≤ 1 := by
  have hord : 7 ≤ akOrder n := by dsimp [akOrder]; omega
  rw [akFaceWalk_length] at hq hp
  have hq_lt : q.1 < akOrder n := by
    by_contra h; simp only [h, ↓reduceDIte, akOrder] at hq; omega
  have hp_lt : p.1 < akOrder n := by
    by_contra h; simp only [h, ↓reduceDIte, akOrder] at hp; omega
  simp only [hq_lt, ↓reduceDIte] at hq
  simp only [hp_lt, ↓reduceDIte] at hp
  set iq : AkVertex n := ⟨q.1, hq_lt⟩
  set ip : AkVertex n := ⟨p.1, hp_lt⟩
  have hq4 : isAk4Gon n iq := by
    split_ifs at hq with h4 <;> [exact h4; omega; omega]
  have hp_not4 : ¬ isAk4Gon n ip := by
    intro h4; simp only [h4, ↓reduceIte] at hp; omega
  have hp_not6 : ¬ isAk6Gon n ip := by
    intro h6; simp only [hp_not4, h6, ↓reduceIte] at hp; omega
  set d : ℕ := akDist iq ip
  have hd_lt : d < 2 * n + 1 := akDist_lt iq ip
  have hip_eq : ip = akShift iq d := (akShift_akDist iq ip).symm
  have hd_ne0 : d ≠ 0 := by
    intro h0; rw [h0, akShift_zero] at hip_eq; exact hp_not4 (hip_eq ▸ hq4)
  -- Crucial geometric fact: `d ≠ 2n` because `iq + 2n = iq - 1 ∈ {n - 2, 2n - 1}` is a `6`-gon!
  have hd_ne2n : d ≠ 2 * n := by
    intro h2n
    apply hp_not6
    rw [hip_eq, h2n]
    unfold isAk4Gon at hq4
    unfold isAk6Gon
    dsimp [akShift, akOrder]
    rcases hq4 with hq_a | hq_b
    · left
      rw [hq_a]
      have : n - 1 + 2 * n = (n - 2) + (2 * n + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · right
      rw [hq_b]
      have : 2 * n + 2 * n = (2 * n - 1) + (2 * n + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  -- Show any two edges `e₁, e₂ ∈ akFaceEdgeSet n q ∩ akFaceEdgeSet n p` must be equal (`card ≤ 1`)
  rw [Finset.card_le_one_iff]
  rintro ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ h₁ h₂
  rcases Finset.mem_inter.mp h₁ with ⟨h1q, h1p⟩
  rcases Finset.mem_inter.mp h₂ with ⟨h2q, h2p⟩
  -- Express any shared edge `(b, r)` via its offset `k = akDist iq r < 2n + 1`
  have h_shared_offset : ∀ (b : Bool) (r : AkVertex n),
      (b, r) ∈ akFaceEdgeSet n q → (b, r) ∈ akFaceEdgeSet n p →
      let k := akDist iq r
      (b = false ∧ (k = 0 ∨ k = 2) ∧ (k = d ∨ k = (d + 3) % (2 * n + 1))) ∨
      (b = true ∧ (k = 0 ∨ k = 1) ∧ (k = d ∨ k = (d + 1) % (2 * n + 1) ∨ k = (d + 2) % (2 * n + 1))) := by
    intro b r hmq hmp
    cases b
    · left
      rw [mem_akFaceEdgeSet_false_iff] at hmq hmp
      simp only [hq_lt, hp_lt, ↓reduceDIte] at hmq hmp
      change (r = iq ∨ r = akSecondGamma iq) at hmq
      change (r = ip ∨ r = akSecondGamma ip) at hmp
      simp only [akSecondGamma, hq4, hp_not4, hp_not6, ↓reduceIte] at hmq hmp
      refine ⟨rfl, ?_, ?_⟩
      · rcases hmq with h | h
        · left; rw [akDist_eq_zero_iff]; exact h.symm
        · right; rw [h]; exact akDist_akShift_of_lt iq (by dsimp [akOrder]; omega)
      · rcases hmp with h | h
        · left; rw [h, hip_eq]; exact akDist_akShift_of_lt iq hd_lt
        · right
          rw [h, hip_eq, akShift_add]
          have hmod_eq : akShift iq (d + 3) = akShift iq ((d + 3) % (2 * n + 1)) := by
            ext; dsimp [akShift, akOrder]; rw [Nat.add_mod_mod]
          rw [hmod_eq]
          exact akDist_akShift_of_lt iq (Nat.mod_lt _ (by omega))
    · right
      rw [mem_akFaceEdgeSet_true_iff] at hmq hmp
      simp only [hq_lt, hp_lt, ↓reduceDIte] at hmq hmp
      change (if isAk4Gon n iq then r = akShift iq 1 ∨ r = iq
              else if isAk6Gon n iq then r = akShift iq 1 ∨ r = akShift iq 3 ∨ r = akShift iq 2 ∨ r = iq
              else r = akShift iq 1 ∨ r = akShift iq 2 ∨ r = iq) at hmq
      change (if isAk4Gon n ip then r = akShift ip 1 ∨ r = ip
              else if isAk6Gon n ip then r = akShift ip 1 ∨ r = akShift ip 3 ∨ r = akShift ip 2 ∨ r = ip
              else r = akShift ip 1 ∨ r = akShift ip 2 ∨ r = ip) at hmp
      simp only [hq4, hp_not4, hp_not6, ↓reduceIte] at hmq hmp
      refine ⟨rfl, ?_, ?_⟩
      · rcases hmq with h | h
        · right; rw [h]; exact akDist_akShift_of_lt iq (by dsimp [akOrder]; omega)
        · left; rw [akDist_eq_zero_iff]; exact h.symm
      · rcases hmp with h | h | h
        · right; left; rw [h, hip_eq, akShift_add]
          have hmod_eq : akShift iq (d + 1) = akShift iq ((d + 1) % (2 * n + 1)) := by
            ext; dsimp [akShift, akOrder]; rw [Nat.add_mod_mod]
          rw [hmod_eq]; exact akDist_akShift_of_lt iq (Nat.mod_lt _ (by omega))
        · right; right; rw [h, hip_eq, akShift_add]
          have hmod_eq : akShift iq (d + 2) = akShift iq ((d + 2) % (2 * n + 1)) := by
            ext; dsimp [akShift, akOrder]; rw [Nat.add_mod_mod]
          rw [hmod_eq]; exact akDist_akShift_of_lt iq (Nat.mod_lt _ (by omega))
        · left; rw [h, hip_eq]; exact akDist_akShift_of_lt iq hd_lt
  have ho1 := h_shared_offset b₁ r₁ h1q h1p
  have ho2 := h_shared_offset b₂ r₂ h2q h2p
  have hk_eq : b₁ = b₂ ∧ akDist iq r₁ = akDist iq r₂ := by
    have hm1 : (d + 1) % (2 * n + 1) = if d + 1 < 2 * n + 1 then d + 1 else d + 1 - (2 * n + 1) := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    have hm2 : (d + 2) % (2 * n + 1) = if d + 2 < 2 * n + 1 then d + 2 else d + 2 - (2 * n + 1) := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    have hm3 : (d + 3) % (2 * n + 1) = if d + 3 < 2 * n + 1 then d + 3 else d + 3 - (2 * n + 1) := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    dsimp only at ho1 ho2
    rw [hm1, hm2, hm3] at ho1 ho2
    rcases ho1 with ⟨hb1, ha1, hc1⟩ | ⟨hb1, ha1, hc1⟩ <;>
      rcases ho2 with ⟨hb2, ha2, hc2⟩ | ⟨hb2, ha2, hc2⟩ <;>
      subst hb1 hb2 <;>
      (split_ifs at hc1 hc2 <;> refine ⟨by first | rfl | (exfalso; omega), by omega⟩)
  rcases hk_eq with ⟨rfl, hdist_eq⟩
  have hr_eq : r₁ = r₂ := by
    rw [← akShift_akDist iq r₁, ← akShift_akDist iq r₂, hdist_eq]
  rw [hr_eq]

/-- **Universal Two-Edge Pairwise Intersection Ceiling (`n ≥ 3`)**: Any two distinct cellular
`2`-cells `f₁ ≠ f₂` of `Y_{2n+1}` share **at most `2`** undirected boundary edges. -/
theorem akDistinctFaces_sharedEdges_card_le_two {n : ℕ} (hn : 3 ≤ n)
    {f₁ f₂ : AkFaceIndex n} (hne : f₁ ≠ f₂) :
    (akFaceEdgeSet n f₁ ∩ akFaceEdgeSet n f₂).card ≤ 2 := by
  have hord : 7 ≤ akOrder n := by dsimp [akOrder]; omega
  -- Case 1: one of the two faces is the `(2n + 1)`-gon `2n + 1`
  have h_with_top : ∀ a b : AkFaceIndex n, a ≠ b → ¬ (b.1 < akOrder n) →
      (akFaceEdgeSet n a ∩ akFaceEdgeSet n b).card ≤ 2 := by
    intro a b hab hb_top
    have ha_lt : a.1 < akOrder n := by
      by_contra ha_top
      apply hab; ext; dsimp [akOrder] at ha_top hb_top; have := a.2; have := b.2; omega
    let ia : AkVertex n := ⟨a.1, ha_lt⟩
    have hsub : akFaceEdgeSet n a ∩ akFaceEdgeSet n b ⊆
        {(false, ia), (false, akSecondGamma ia)} := by
      rintro ⟨kind, r⟩ hmem
      rcases Finset.mem_inter.mp hmem with ⟨hma, hmb⟩
      cases kind
      · rw [mem_akFaceEdgeSet_false_iff] at hma
        simp only [ha_lt, ↓reduceDIte] at hma
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
        exact hma
      · rw [mem_akFaceEdgeSet_true_iff] at hmb
        simp only [hb_top, ↓reduceDIte] at hmb
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  by_cases h2_top : ¬ (f₂.1 < akOrder n)
  · exact h_with_top f₁ f₂ hne h2_top
  by_cases h1_top : ¬ (f₁.1 < akOrder n)
  · rw [Finset.inter_comm]; exact h_with_top f₂ f₁ hne.symm h1_top
  rw [not_not] at h1_top h2_top
  set i₁ : AkVertex n := ⟨f₁.1, h1_top⟩
  set i₂ : AkVertex n := ⟨f₂.1, h2_top⟩
  -- Symmetrize so `1 ≤ akDist i₁ i₂ ≤ n`
  suffices hhalf : ∀ (a b : AkFaceIndex n) (ha : a.1 < akOrder n) (hb : b.1 < akOrder n),
      1 ≤ akDist ⟨a.1, ha⟩ ⟨b.1, hb⟩ → akDist ⟨a.1, ha⟩ ⟨b.1, hb⟩ ≤ n →
      (akFaceEdgeSet n a ∩ akFaceEdgeSet n b).card ≤ 2 by
    set d0 : ℕ := akDist i₁ i₂
    have hd_ne0 : d0 ≠ 0 := by
      intro h0; apply hne; apply Fin.ext
      exact congrArg (fun x : AkVertex n => x.1) ((akDist_eq_zero_iff i₁ i₂).mp h0)
    by_cases hle : d0 ≤ n
    · exact hhalf f₁ f₂ h1_top h2_top (Nat.pos_of_ne_zero hd_ne0) hle
    · rw [Finset.inter_comm]
      have hd2_lt : d0 < 2 * n + 1 := akDist_lt i₁ i₂
      have hsum : akDist i₂ i₁ = 2 * n + 1 - d0 := by
        have h12 : akShift i₁ d0 = i₂ := akShift_akDist i₁ i₂
        have hi1_eq : i₁ = akShift i₂ (2 * n + 1 - d0) := by
          rw [← h12, akShift_add]
          have hs : d0 + (2 * n + 1 - d0) = akOrder n := by dsimp [akOrder]; omega
          rw [hs]; ext; dsimp [akShift]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i₁.2]
        conv_lhs => rw [hi1_eq]
        exact akDist_akShift_of_lt i₂ (by dsimp [akOrder]; omega)
      have h1_le : 1 ≤ akDist i₂ i₁ := by rw [hsum]; omega
      have hn_le : akDist i₂ i₁ ≤ n := by rw [hsum]; omega
      exact hhalf f₂ f₁ h2_top h1_top h1_le hn_le
  intro a b ha hb hd1 hdn
  set ia : AkVertex n := ⟨a.1, ha⟩
  set ib : AkVertex n := ⟨b.1, hb⟩
  set d : ℕ := akDist ia ib
  change 1 ≤ d at hd1
  change d ≤ n at hdn
  have hib_eq : ib = akShift ia d := (akShift_akDist ia ib).symm
  -- Clean characterization of `(true, r)` membership in `a` and `b` via explicit `ia`, `ib` offsets
  have h_true_a : ∀ r, (true, r) ∈ akFaceEdgeSet n a →
      if isAk4Gon n ia then r = akShift ia 0 ∨ r = akShift ia 1
      else if isAk6Gon n ia then r = akShift ia 0 ∨ r = akShift ia 1 ∨ r = akShift ia 2 ∨ r = akShift ia 3
      else r = akShift ia 0 ∨ r = akShift ia 1 ∨ r = akShift ia 2 := by
    intro r hm
    rw [mem_akFaceEdgeSet_true_iff] at hm
    simp only [ha, ↓reduceDIte] at hm
    change (if isAk4Gon n ia then r = akShift ia 1 ∨ r = ia
            else if isAk6Gon n ia then r = akShift ia 1 ∨ r = akShift ia 3 ∨ r = akShift ia 2 ∨ r = ia
            else r = akShift ia 1 ∨ r = akShift ia 2 ∨ r = ia) at hm
    by_cases h4 : isAk4Gon n ia
    · simp only [h4, ↓reduceIte] at hm ⊢
      rcases hm with rfl | rfl
      · right; rfl
      · left; exact (akShift_zero ia).symm
    · simp only [h4, ↓reduceIte] at hm ⊢
      by_cases h6 : isAk6Gon n ia
      · simp only [h6, ↓reduceIte] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · right; left; rfl
        · right; right; right; rfl
        · right; right; left; rfl
        · left; exact (akShift_zero ia).symm
      · simp only [h6, ↓reduceIte] at hm ⊢
        rcases hm with rfl | rfl | rfl
        · right; left; rfl
        · right; right; rfl
        · left; exact (akShift_zero ia).symm
  have h_true_b : ∀ r, (true, r) ∈ akFaceEdgeSet n b →
      if isAk4Gon n ib then r = akShift ia d ∨ r = akShift ia (d + 1)
      else if isAk6Gon n ib then
        r = akShift ia d ∨ r = akShift ia (d + 1) ∨ r = akShift ia (d + 2) ∨ r = akShift ia (d + 3)
      else r = akShift ia d ∨ r = akShift ia (d + 1) ∨ r = akShift ia (d + 2) := by
    intro r hm
    rw [mem_akFaceEdgeSet_true_iff] at hm
    simp only [hb, ↓reduceDIte] at hm
    change (if isAk4Gon n ib then r = akShift ib 1 ∨ r = ib
            else if isAk6Gon n ib then r = akShift ib 1 ∨ r = akShift ib 3 ∨ r = akShift ib 2 ∨ r = ib
            else r = akShift ib 1 ∨ r = akShift ib 2 ∨ r = ib) at hm
    by_cases h4 : isAk4Gon n ib
    · simp only [h4, ↓reduceIte] at hm ⊢
      rcases hm with rfl | rfl
      · right; rw [hib_eq, akShift_add]
      · left; exact hib_eq
    · simp only [h4, ↓reduceIte] at hm ⊢
      by_cases h6 : isAk6Gon n ib
      · simp only [h6, ↓reduceIte] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · right; left; rw [hib_eq, akShift_add]
        · right; right; right; rw [hib_eq, akShift_add]
        · right; right; left; rw [hib_eq, akShift_add]
        · left; exact hib_eq
      · simp only [h6, ↓reduceIte] at hm ⊢
        rcases hm with rfl | rfl | rfl
        · right; left; rw [hib_eq, akShift_add]
        · right; right; rw [hib_eq, akShift_add]
        · left; exact hib_eq
  have h_true_b_bound : ∀ r, (true, r) ∈ akFaceEdgeSet n b → ∃ c : ℕ, c ≤ 3 ∧ r = akShift ia (d + c) := by
    intro r hm
    have hb' := h_true_b r hm
    by_cases h4 : isAk4Gon n ib
    · simp only [h4, ↓reduceIte] at hb'
      rcases hb' with h | h
      · exact ⟨0, by omega, by simpa using h⟩
      · exact ⟨1, by omega, h⟩
    · simp only [h4, ↓reduceIte] at hb'
      by_cases h6 : isAk6Gon n ib
      · simp only [h6, ↓reduceIte] at hb'
        rcases hb' with h | h | h | h
        · exact ⟨0, by omega, by simpa using h⟩
        · exact ⟨1, by omega, h⟩
        · exact ⟨2, by omega, h⟩
        · exact ⟨3, by omega, h⟩
      · simp only [h6, ↓reduceIte] at hb'
        rcases hb' with h | h | h
        · exact ⟨0, by omega, by simpa using h⟩
        · exact ⟨1, by omega, h⟩
        · exact ⟨2, by omega, h⟩
  have h_true_a_bound : ∀ r, (true, r) ∈ akFaceEdgeSet n a → ∃ c : ℕ, c ≤ 3 ∧ r = akShift ia c := by
    intro r hm
    have ha' := h_true_a r hm
    by_cases h4 : isAk4Gon n ia
    · simp only [h4, ↓reduceIte] at ha'
      rcases ha' with h | h
      · exact ⟨0, by omega, h⟩
      · exact ⟨1, by omega, h⟩
    · simp only [h4, ↓reduceIte] at ha'
      by_cases h6 : isAk6Gon n ia
      · simp only [h6, ↓reduceIte] at ha'
        rcases ha' with h | h | h | h
        · exact ⟨0, by omega, h⟩
        · exact ⟨1, by omega, h⟩
        · exact ⟨2, by omega, h⟩
        · exact ⟨3, by omega, h⟩
      · simp only [h6, ↓reduceIte] at ha'
        rcases ha' with h | h | h
        · exact ⟨0, by omega, h⟩
        · exact ⟨1, by omega, h⟩
        · exact ⟨2, by omega, h⟩
  by_cases hd4 : 4 ≤ d
  · -- For `4 ≤ d ≤ n`, `{0, 1, 2, 3}` and `{d, d+1, d+2, d+3}` are disjoint in `ℤ/(2n+1)ℤ`!
    have hsub : akFaceEdgeSet n a ∩ akFaceEdgeSet n b ⊆
        {(false, ia), (false, akSecondGamma ia)} := by
      rintro ⟨kind, r⟩ hmem
      rcases Finset.mem_inter.mp hmem with ⟨hma, hmb⟩
      cases kind
      · rw [mem_akFaceEdgeSet_false_iff] at hma
        simp only [ha, ↓reduceDIte] at hma
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
        exact hma
      · exfalso
        obtain ⟨ca, hca, hra⟩ := h_true_a_bound r hma
        obtain ⟨cb, hcb, hrb⟩ := h_true_b_bound r hmb
        rw [hra] at hrb
        have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hrb
        omega
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  · -- Remaining shifts `d ∈ {1, 2, 3}`:
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    have h_gamma_a : ∀ r, (false, r) ∈ akFaceEdgeSet n a →
        r = akShift ia 0 ∨ r = akShift ia (if isAk4Gon n ia then 2 else if isAk6Gon n ia then 4 else 3) := by
      intro r hm
      rw [mem_akFaceEdgeSet_false_iff] at hm
      simp only [ha, ↓reduceDIte] at hm
      change (r = ia ∨ r = akSecondGamma ia) at hm
      simp only [akSecondGamma] at hm
      rcases hm with rfl | h
      · left; exact (akShift_zero ia).symm
      · right; split_ifs at h ⊢ <;> exact h
    have h_gamma_b : ∀ r, (false, r) ∈ akFaceEdgeSet n b →
        r = akShift ia d ∨ r = akShift ia (d + (if isAk4Gon n ib then 2 else if isAk6Gon n ib then 4 else 3)) := by
      intro r hm
      rw [mem_akFaceEdgeSet_false_iff] at hm
      simp only [hb, ↓reduceDIte] at hm
      change (r = ib ∨ r = akSecondGamma ib) at hm
      simp only [akSecondGamma] at hm
      rcases hm with rfl | h
      · left; exact hib_eq
      · right; split_ifs at h ⊢ <;> (rw [h, hib_eq, akShift_add])
    rcases hd_cases with hd_eq | hd_eq | hd_eq
    · -- `d = 1`: `γ`-overlap is ALWAYS empty, and `S`-overlap `⊆ {(true, akShift ia 1), (true, akShift ia 2)}`!
      have hia6_iff_ib4 : isAk6Gon n ia ↔ isAk4Gon n ib := by
        have hib1 : ib.1 = (ia.1 + 1) % (2 * n + 1) := by
          have := congrArg Fin.val hib_eq; rwa [hd_eq] at this
        unfold isAk6Gon isAk4Gon
        have hia_lt : ia.1 < 2 * n + 1 := ia.2
        by_cases hlast : ia.1 = 2 * n
        · rw [hlast] at hib1 ⊢
          have : (2 * n + 1) % (2 * n + 1) = 0 := Nat.mod_self _
          rw [this] at hib1; rw [hib1]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hib1; rw [hib1]; omega
      have hsub : akFaceEdgeSet n a ∩ akFaceEdgeSet n b ⊆
          {(true, akShift ia 1), (true, akShift ia 2)} := by
        rintro ⟨kind, r⟩ hmem
        rcases Finset.mem_inter.mp hmem with ⟨hma, hmb⟩
        cases kind
        · exfalso
          have hga := h_gamma_a r hma
          have hgb := h_gamma_b r hmb
          rw [hd_eq] at hgb
          by_cases h4a : isAk4Gon n ia
          · have hnot6a : ¬ isAk6Gon n ia := fun h => not_isAk4Gon_and_isAk6Gon hn ia ⟨h4a, h⟩
            have hnot4b : ¬ isAk4Gon n ib := fun h => hnot6a (hia6_iff_ib4.mpr h)
            simp only [h4a, hnot4b, ↓reduceIte] at hga hgb
            split_ifs at hgb <;>
              (rcases hga with rfl | rfl <;> rcases hgb with hEq | hEq <;>
                (have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hEq; omega))
          · by_cases h6a : isAk6Gon n ia
            · have h4b : isAk4Gon n ib := hia6_iff_ib4.mp h6a
              simp only [h4a, h6a, h4b, ↓reduceIte] at hga hgb
              rcases hga with rfl | rfl <;> rcases hgb with hEq | hEq <;>
                (have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hEq; omega)
            · have hnot4b : ¬ isAk4Gon n ib := fun h => h6a (hia6_iff_ib4.mpr h)
              simp only [h4a, h6a, hnot4b, ↓reduceIte] at hga hgb
              split_ifs at hgb <;>
                (rcases hga with rfl | rfl <;> rcases hgb with hEq | hEq <;>
                  (have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hEq; omega))
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
          by_cases h6a : isAk6Gon n ia
          · have h4b : isAk4Gon n ib := hia6_iff_ib4.mp h6a
            have hb' := h_true_b r hmb
            simp only [h4b, ↓reduceIte, hd_eq] at hb'
            exact hb'
          · have ha' := h_true_a r hma
            obtain ⟨cb, hcb, hrb⟩ := h_true_b_bound r hmb
            rw [hd_eq] at hrb
            have h_no3 : r = akShift ia 0 ∨ r = akShift ia 1 ∨ r = akShift ia 2 := by
              by_cases h4a : isAk4Gon n ia
              · simp only [h4a, ↓reduceIte] at ha'
                rcases ha' with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
              · simp only [h4a, h6a, ↓reduceIte] at ha'
                exact ha'
            rcases h_no3 with hra | hra | hra
            · exfalso
              rw [hra] at hrb
              have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hrb
              omega
            · left; exact hra
            · right; exact hra
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    · -- `d = 2`
      have hia6_ib_not4 : isAk6Gon n ia → ¬ isAk4Gon n ib := by
        intro h6a h4b
        have hib2 : ib.1 = (ia.1 + 2) % (2 * n + 1) := by
          have := congrArg Fin.val hib_eq; rwa [hd_eq] at this
        unfold isAk6Gon at h6a; unfold isAk4Gon at h4b
        rcases h6a with h1 | h2
        · rw [h1, Nat.mod_eq_of_lt (by omega)] at hib2; omega
        · rw [h2] at hib2
          have : 2 * n - 1 + 2 = 0 + (2 * n + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hib2; omega
      by_cases h6a : isAk6Gon n ia
      · have hnot4a : ¬ isAk4Gon n ia := fun h => not_isAk4Gon_and_isAk6Gon hn ia ⟨h, h6a⟩
        have hnot4b : ¬ isAk4Gon n ib := hia6_ib_not4 h6a
        have hsub : akFaceEdgeSet n a ∩ akFaceEdgeSet n b ⊆
            {(true, akShift ia 2), (true, akShift ia 3)} := by
          rintro ⟨kind, r⟩ hmem
          rcases Finset.mem_inter.mp hmem with ⟨hma, hmb⟩
          cases kind
          · exfalso
            have hga := h_gamma_a r hma
            have hgb := h_gamma_b r hmb
            rw [hd_eq] at hgb
            simp only [hnot4a, h6a, hnot4b, ↓reduceIte] at hga hgb
            split_ifs at hgb <;>
              (rcases hga with rfl | rfl <;> rcases hgb with hEq | hEq <;>
                (have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hEq; omega))
          · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
            have ha' := h_true_a r hma
            simp only [hnot4a, h6a, ↓reduceIte] at ha'
            obtain ⟨cb, hcb, hrb⟩ := h_true_b_bound r hmb
            rw [hd_eq] at hrb
            rcases ha' with hra | hra | hra | hra
            · exfalso; rw [hra] at hrb
              have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hrb; omega
            · exfalso; rw [hra] at hrb
              have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hrb; omega
            · left; exact hra
            · right; exact hra
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      · have hsub : akFaceEdgeSet n a ∩ akFaceEdgeSet n b ⊆
            {(false, akShift ia 2), (true, akShift ia 2)} := by
          rintro ⟨kind, r⟩ hmem
          rcases Finset.mem_inter.mp hmem with ⟨hma, hmb⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          cases kind
          · left
            refine Prod.ext rfl ?_
            have hga := h_gamma_a r hma
            have hgb := h_gamma_b r hmb
            rw [hd_eq] at hgb
            simp only [h6a, ↓reduceIte] at hga
            by_cases h4a : isAk4Gon n ia
            · simp only [h4a, ↓reduceIte] at hga
              rcases hga with hra | hra
              · exfalso
                rw [hra] at hgb
                split_ifs at hgb <;>
                  (rcases hgb with hEq | hEq <;>
                    (have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hEq; omega))
              · exact hra
            · simp only [h4a, ↓reduceIte] at hga
              exfalso
              split_ifs at hgb <;>
                (rcases hga with rfl | rfl <;> rcases hgb with hEq | hEq <;>
                  (have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hEq; omega))
          · right
            refine Prod.ext rfl ?_
            have ha' := h_true_a r hma
            obtain ⟨cb, hcb, hrb⟩ := h_true_b_bound r hmb
            rw [hd_eq] at hrb
            have h_in012 : r = akShift ia 0 ∨ r = akShift ia 1 ∨ r = akShift ia 2 := by
              by_cases h4a : isAk4Gon n ia
              · simp only [h4a, ↓reduceIte] at ha'
                rcases ha' with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
              · simp only [h4a, h6a, ↓reduceIte] at ha'
                exact ha'
            rcases h_in012 with hra | hra | hra
            · exfalso; rw [hra] at hrb
              have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hrb; omega
            · exfalso; rw [hra] at hrb
              have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hrb; omega
            · exact hra
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    · -- `d = 3`
      by_cases h6a : isAk6Gon n ia
      · have hnot4a : ¬ isAk4Gon n ia := fun h => not_isAk4Gon_and_isAk6Gon hn ia ⟨h, h6a⟩
        have hsub : akFaceEdgeSet n a ∩ akFaceEdgeSet n b ⊆
            {(false, ia), (true, akShift ia 3)} := by
          rintro ⟨kind, r⟩ hmem
          rcases Finset.mem_inter.mp hmem with ⟨hma, hmb⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          cases kind
          · left
            refine Prod.ext rfl ?_
            have hga := h_gamma_a r hma
            have hgb := h_gamma_b r hmb
            rw [hd_eq] at hgb
            simp only [hnot4a, h6a, ↓reduceIte] at hga
            rcases hga with hra | hra
            · rw [hra]; exact akShift_zero ia
            · exfalso
              rw [hra] at hgb
              split_ifs at hgb with h4b h6b
              · rcases hgb with hEq | hEq <;>
                  (have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hEq; omega)
              · rcases hgb with hEq | hEq
                · have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hEq; omega
                · by_cases hn3 : n = 3
                  · subst hn3
                    have h7 : akShift ia (3 + 4) = akShift ia 0 := by
                      ext; dsimp [akShift, akOrder]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt ia.2]
                    rw [h7] at hEq
                    have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hEq; omega
                  · have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hEq; omega
              · rcases hgb with hEq | hEq <;>
                  (have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hEq; omega)
          · right
            refine Prod.ext rfl ?_
            have ha' := h_true_a r hma
            simp only [hnot4a, h6a, ↓reduceIte] at ha'
            obtain ⟨cb, hcb, hrb⟩ := h_true_b_bound r hmb
            rw [hd_eq] at hrb
            rcases ha' with hra | hra | hra | hra
            · exfalso; rw [hra] at hrb
              have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hrb; omega
            · exfalso; rw [hra] at hrb
              have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hrb; omega
            · exfalso; rw [hra] at hrb
              have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hrb; omega
            · exact hra
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      · have hsub : akFaceEdgeSet n a ∩ akFaceEdgeSet n b ⊆
            {(false, ia), (false, akSecondGamma ia)} := by
          rintro ⟨kind, r⟩ hmem
          rcases Finset.mem_inter.mp hmem with ⟨hma, hmb⟩
          cases kind
          · rw [mem_akFaceEdgeSet_false_iff] at hma
            simp only [ha, ↓reduceDIte] at hma
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
            exact hma
          · exfalso
            have ha' := h_true_a r hma
            obtain ⟨cb, hcb, hrb⟩ := h_true_b_bound r hmb
            rw [hd_eq] at hrb
            have h_in012 : r = akShift ia 0 ∨ r = akShift ia 1 ∨ r = akShift ia 2 := by
              by_cases h4a : isAk4Gon n ia
              · simp only [h4a, ↓reduceIte] at ha'
                rcases ha' with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
              · simp only [h4a, h6a, ↓reduceIte] at ha'
                exact ha'
            rcases h_in012 with hra | hra | hra <;>
            · rw [hra] at hrb
              have := (akShift_eq_iff_of_lt ia (by dsimp [akOrder]; omega) (by dsimp [akOrder]; omega)).mp hrb
              omega
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two

/-- **Fagan–Qiu–Wang Complexity Reduction Lemma Predicate (`arXiv:2412.12293v2`, Section 4.1,
Lemma 7, All `8` Criteria)** evaluated on `Y_{2n+1}` with arbitrary `T`-bundle assignment `tb`
(specializing to the intrinsic `K_4`-link holonomy `tb = akFaceTBundleIsTrivial n`):
1. Embedded disk of size `≤ 3` with trivial `T`-bundle;
2. Embedded disk of size `≤ 2` with nontrivial `T`-bundle;
3. Two distinct `3`-vertex disks sharing `1` vertex;
4. A `3`-vertex disk and a `3`- or `4`-vertex disk sharing `1` edge;
5. Two distinct `4`-vertex disks (at least one with trivial `T`-bundle) sharing `≥ 1` edge twice
   or `≥ 2` distinct edges;
6. Two distinct `4`-vertex disks sharing `2` edges plus a `4`- or `5`-vertex disk;
7. A `5`-vertex trivial-bundle disk and a `4`-vertex trivial-bundle disk sharing `2` edges;
8. A `5`-vertex trivial-bundle disk and **three** distinct `4`-vertex disks. -/
def FQWComplexityReductionCriteria (n : ℕ) (tb : AkFaceIndex n → Bool) : Prop :=
  -- Criterion 1
  (∃ d : AkFaceIndex n, (akFaceWalk n d).length ≤ 3 ∧ tb d = true) ∨
  -- Criterion 2
  (∃ d : AkFaceIndex n, (akFaceWalk n d).length ≤ 2 ∧ tb d = false) ∨
  -- Criterion 3
  (∃ d₁ d₂ : AkFaceIndex n, d₁ ≠ d₂ ∧ (akFaceWalk n d₁).length = 3 ∧
    (akFaceWalk n d₂).length = 3 ∧ (akFaceVertexSet n d₁ ∩ akFaceVertexSet n d₂).card = 1) ∨
  -- Criterion 4
  (∃ d₁ d₂ : AkFaceIndex n, d₁ ≠ d₂ ∧ (akFaceWalk n d₁).length = 3 ∧
    ((akFaceWalk n d₂).length = 3 ∨ (akFaceWalk n d₂).length = 4) ∧
    (akFaceEdgeSet n d₁ ∩ akFaceEdgeSet n d₂).card = 1) ∨
  -- Criterion 5 (note every face of `Y_{2n+1}` is edge-simple, so "one edge twice" cannot occur;
  -- we even rule out ANY non-empty edge overlap `≥ 1` between distinct `4`-gons!)
  (∃ d₁ d₂ : AkFaceIndex n, d₁ ≠ d₂ ∧ (akFaceWalk n d₁).length = 4 ∧ tb d₁ = true ∧
    (akFaceWalk n d₂).length = 4 ∧ 1 ≤ (akFaceEdgeSet n d₁ ∩ akFaceEdgeSet n d₂).card) ∨
  -- Criterion 6
  (∃ d₁ d₂ d₃ : AkFaceIndex n, d₁ ≠ d₂ ∧ (akFaceWalk n d₁).length = 4 ∧ tb d₁ = true ∧
    (akFaceWalk n d₂).length = 4 ∧ 2 ≤ (akFaceEdgeSet n d₁ ∩ akFaceEdgeSet n d₂).card ∧
    ((akFaceWalk n d₃).length = 4 ∨ (akFaceWalk n d₃).length = 5)) ∨
  -- Criterion 7
  (∃ d₅ d₄ : AkFaceIndex n, (akFaceWalk n d₅).length = 5 ∧ tb d₅ = true ∧
    (akFaceWalk n d₄).length = 4 ∧ tb d₄ = true ∧
    2 ≤ (akFaceEdgeSet n d₅ ∩ akFaceEdgeSet n d₄).card) ∨
  -- Criterion 8
  (∃ d₀ d₁ d₂ d₃ : AkFaceIndex n, (akFaceWalk n d₀).length = 5 ∧ tb d₀ = true ∧
    d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₂ ≠ d₃ ∧
    (akFaceWalk n d₁).length = 4 ∧ (akFaceWalk n d₂).length = 4 ∧
    (akFaceWalk n d₃).length = 4)

/-- **Universal Failure of Fagan–Qiu–Wang's Complexity Reduction Lemma Across the Entire
Akbulut–Kirby Fake-Surface Family `Y_{2n+1}` (`∀ n ≥ 3`)**:
Even though all `2n + 2` cellular `2`-cells of `Y_{2n+1}` are embedded polygons, **none** of the
`8` criteria of Fagan–Qiu–Wang (`arXiv:2412.12293v2`, Lemma 7) holds on `Y_{2n+1}` for any
`n ≥ 3` (neither for the intrinsic `K_4`-link holonomy `akFaceTBundleIsTrivial n` nor for any
other `T`-bundle assignment `tb`). -/
theorem not_fqwComplexityReductionLemma_akFakeSurface {n : ℕ} (hn : 3 ≤ n)
    (tb : AkFaceIndex n → Bool := akFaceTBundleIsTrivial n) :
    ¬ FQWComplexityReductionCriteria n tb := by
  rintro (⟨d, hd, _⟩ | ⟨d, hd, _⟩ | ⟨d₁, _, _, hd₁, _⟩ | ⟨d₁, _, _, hd₁, _⟩ |
          ⟨d₁, d₂, hne, h4₁, _, h4₂, hsh⟩ | ⟨d₁, d₂, _, hne, h4₁, _, h4₂, hsh, _⟩ |
          ⟨d₅, d₄, h5, _, h4, _, hsh⟩ | ⟨_, d₁, d₂, d₃, _, _, h12, h13, h23, h4₁, h4₂, h4₃⟩)
  · have := four_le_akFaceWalk_length hn d; omega
  · have := four_le_akFaceWalk_length hn d; omega
  · have := four_le_akFaceWalk_length hn d₁; omega
  · have := four_le_akFaceWalk_length hn d₁; omega
  · have hdisj := akFourGons_disjoint_edges hn h4₁ h4₂ hne
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hsh
    omega
  · have hdisj := akFourGons_disjoint_edges hn h4₁ h4₂ hne
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hsh
    omega
  · rw [Finset.inter_comm] at hsh
    have hle1 := akFourGon_fiveGon_sharedEdges_card_le_one hn h4 h5
    omega
  · have hsub : ({d₁, d₂, d₃} : Finset (AkFaceIndex n)) ⊆
        Finset.univ.filter (fun idx : AkFaceIndex n => (akFaceWalk n idx).length = 4) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({d₁, d₂, d₃} : Finset (AkFaceIndex n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [hcard3, akFourGon_count_eq_two hn] at hle
    omega

/-! ## Section 6: Universal `1`-Step and `2`-Step Embedded-Disk Move Complexity Floor (`∀ n ≥ 3`) -/

/-- Cellular disk-profile summary of a closed fake surface over an edge alphabet `E`:
tracks true-vertex complexity `vertexCount` and the finite list of cellular `2`-cell boundary
profiles `(edgeSet, boundaryLen, isEmbedded, trivialBundle)`. -/
structure FakeSurfaceDiskProfile (E : Type*) where
  edgeSet : Finset E
  boundaryLen : ℕ
  one_le_len : 1 ≤ boundaryLen
  card_le_len : edgeSet.card ≤ boundaryLen
  isEmbedded : Bool
  embedded_len_eq : isEmbedded = true → boundaryLen = edgeSet.card
  trivialBundle : Bool

/-- State of a cellular closed fake surface during Fagan–Qiu–Wang's `Algorithm 3` embedded-disk
move search (`arXiv:2412.12293v2`, Sections 3 & 5). -/
structure FakeSurfaceSearchState (E : Type*) where
  vertexCount : ℕ
  disks : List (FakeSurfaceDiskProfile E)

/-- Initial search state of Fagan–McCammond's `(2n + 1)`-vertex Akbulut–Kirby fake surface
`Y_{2n+1}` (`n ≥ 3`). -/
def akInitialSearchState {n : ℕ} (hn : 3 ≤ n)
    (tb : AkFaceIndex n → Bool := akFaceTBundleIsTrivial n) :
    FakeSurfaceSearchState (AkEdge n) where
  vertexCount := 2 * n + 1
  disks := (List.finRange (2 * n + 2)).map fun idx =>
    { edgeSet := akFaceEdgeSet n idx
      boundaryLen := (akFaceWalk n idx).length
      one_le_len := le_trans (by decide : 1 ≤ 4) (four_le_akFaceWalk_length hn idx)
      card_le_len := le_of_eq (card_akFaceEdgeSet hn idx)
      isEmbedded := true
      embedded_len_eq := fun _ => (card_akFaceEdgeSet hn idx).symm
      trivialBundle := tb idx }

/-- Exact transition relation `FQWEmbeddedDiskMove S S'` formalizing **all four branches** of
Fagan–Qiu–Wang's embedded-disk moves (`arXiv:2412.12293v2`, Sections 3.1 & 3.2, Algorithms 1 & 2):
* `trivialGeTwo`: trivial-bundle embedded `k`-gon (`k ≥ 2`), updating complexity by `k - 4`
  (`S'.vertexCount + 4 = S.vertexCount + k`) and collapsing at most `2` boundary edges
  `{e₁, e₂} ⊆ D.edgeSet` from every surviving disk `G ≠ D` while creating `(k - 3)` vertical
  connector `4`-gons (`boundaryLen = 4`);
* `trivialOneLoop`: trivial-bundle embedded `1`-gon (`k = 1`, free `1`-face collapse,
  unconstrained `S'.vertexCount`);
* `nontrivialGeTwo`: nontrivial-bundle embedded `k`-gon (`k ≥ 2`), updating complexity by `k - 3`
  (`S'.vertexCount + 3 = S.vertexCount + k`) and collapsing `1` boundary edge `e₁ ∈ D.edgeSet`
  from every surviving disk `G ≠ D` while creating `(k - 2)` connector polygons of length `≥ 3`;
* `nontrivialOneLoop`: nontrivial-bundle embedded `1`-gon (`k = 1`, `S'.vertexCount + 1 = S.vertexCount`). -/
inductive FQWEmbeddedDiskMove {E : Type*} [DecidableEq E] :
    FakeSurfaceSearchState E → FakeSurfaceSearchState E → Prop
  | trivialGeTwo {S S' : FakeSurfaceSearchState E}
      (idx : Fin S.disks.length) (e₁ e₂ : E) :
      (S.disks.get idx).isEmbedded = true →
      (S.disks.get idx).trivialBundle = true →
      2 ≤ (S.disks.get idx).boundaryLen →
      e₁ ∈ (S.disks.get idx).edgeSet →
      e₂ ∈ (S.disks.get idx).edgeSet →
      S'.vertexCount + 4 = S.vertexCount + (S.disks.get idx).boundaryLen →
      (∀ G' ∈ S'.disks,
        G'.boundaryLen = 4 ∨
        ∃ j : Fin S.disks.length, j ≠ idx ∧
          (S.disks.get j).edgeSet.card - ((S.disks.get j).edgeSet ∩ ({e₁, e₂} : Finset E)).card ≤
            G'.boundaryLen) →
      FQWEmbeddedDiskMove S S'
  | trivialOneLoop {S S' : FakeSurfaceSearchState E}
      (idx : Fin S.disks.length) :
      (S.disks.get idx).isEmbedded = true →
      (S.disks.get idx).trivialBundle = true →
      (S.disks.get idx).boundaryLen = 1 →
      FQWEmbeddedDiskMove S S'
  | nontrivialGeTwo {S S' : FakeSurfaceSearchState E}
      (idx : Fin S.disks.length) (e₁ : E) :
      (S.disks.get idx).isEmbedded = true →
      (S.disks.get idx).trivialBundle = false →
      2 ≤ (S.disks.get idx).boundaryLen →
      e₁ ∈ (S.disks.get idx).edgeSet →
      S'.vertexCount + 3 = S.vertexCount + (S.disks.get idx).boundaryLen →
      (∀ G' ∈ S'.disks,
        3 ≤ G'.boundaryLen ∨
        ∃ j : Fin S.disks.length, j ≠ idx ∧
          (S.disks.get j).edgeSet.card - ((S.disks.get j).edgeSet ∩ ({e₁} : Finset E)).card ≤
            G'.boundaryLen) →
      FQWEmbeddedDiskMove S S'
  | nontrivialOneLoop {S S' : FakeSurfaceSearchState E}
      (idx : Fin S.disks.length) :
      (S.disks.get idx).isEmbedded = true →
      (S.disks.get idx).trivialBundle = false →
      (S.disks.get idx).boundaryLen = 1 →
      S'.vertexCount + 1 = S.vertexCount →
      FQWEmbeddedDiskMove S S'

lemma anyMove_delta_ge_of_all_disks_ge_two {E : Type*} [DecidableEq E]
    {S₁ S₂ : FakeSurfaceSearchState E}
    (hge2 : ∀ G ∈ S₁.disks, 2 ≤ G.boundaryLen)
    (hstep : FQWEmbeddedDiskMove S₁ S₂) :
    S₁.vertexCount ≤ S₂.vertexCount + 2 := by
  cases hstep with
  | trivialGeTwo idx _ _ _ _ hlen _ _ hv _ =>
    omega
  | trivialOneLoop idx _ _ hlen1 =>
    have := hge2 _ (List.get_mem S₁.disks idx)
    omega
  | nontrivialGeTwo idx _ _ _ hlen _ hv _ =>
    omega
  | nontrivialOneLoop idx _ _ hlen1 _ =>
    have := hge2 _ (List.get_mem S₁.disks idx)
    omega

lemma anyMove_delta_ge_of_all_disks_ge_three {E : Type*} [DecidableEq E]
    {S₁ S₂ : FakeSurfaceSearchState E}
    (hge3 : ∀ G ∈ S₁.disks, 3 ≤ G.boundaryLen)
    (hstep : FQWEmbeddedDiskMove S₁ S₂) :
    S₁.vertexCount ≤ S₂.vertexCount + 1 := by
  cases hstep with
  | trivialGeTwo idx _ _ _ _ _ _ _ hv _ =>
    have := hge3 _ (List.get_mem S₁.disks idx)
    omega
  | trivialOneLoop idx _ _ hlen1 =>
    have := hge3 _ (List.get_mem S₁.disks idx)
    omega
  | nontrivialGeTwo idx _ _ _ _ _ hv _ =>
    have := hge3 _ (List.get_mem S₁.disks idx)
    omega
  | nontrivialOneLoop idx _ _ hlen1 _ =>
    have := hge3 _ (List.get_mem S₁.disks idx)
    omega

lemma anyMove_delta_ge_of_all_disks_ge_four {E : Type*} [DecidableEq E]
    {S₁ S₂ : FakeSurfaceSearchState E}
    (hge4 : ∀ G ∈ S₁.disks, 4 ≤ G.boundaryLen)
    (hstep : FQWEmbeddedDiskMove S₁ S₂) :
    S₁.vertexCount ≤ S₂.vertexCount := by
  cases hstep with
  | trivialGeTwo idx _ _ _ _ _ _ _ hv _ =>
    have := hge4 _ (List.get_mem S₁.disks idx)
    omega
  | trivialOneLoop idx _ _ hlen1 =>
    have := hge4 _ (List.get_mem S₁.disks idx)
    omega
  | nontrivialGeTwo idx _ _ _ _ _ hv _ =>
    have := hge4 _ (List.get_mem S₁.disks idx)
    omega
  | nontrivialOneLoop idx _ _ hlen1 _ =>
    have := hge4 _ (List.get_mem S₁.disks idx)
    omega

private lemma akInitialDisk_edgeSet_eq {n : ℕ} (hn : 3 ≤ n) (tb : AkFaceIndex n → Bool)
    (k : Fin (akInitialSearchState hn tb).disks.length) :
    ((akInitialSearchState hn tb).disks.get k).edgeSet =
      akFaceEdgeSet n ⟨k.1, by have hk := k.2; simp [akInitialSearchState] at hk; exact hk⟩ := by
  rw [List.get_eq_getElem]
  simp only [akInitialSearchState, List.getElem_map, List.getElem_finRange]
  rfl

private lemma akInitialDisk_boundaryLen_eq {n : ℕ} (hn : 3 ≤ n) (tb : AkFaceIndex n → Bool)
    (k : Fin (akInitialSearchState hn tb).disks.length) :
    ((akInitialSearchState hn tb).disks.get k).boundaryLen =
      (akFaceWalk n ⟨k.1, by have hk := k.2; simp [akInitialSearchState] at hk; exact hk⟩).length := by
  rw [List.get_eq_getElem]
  simp only [akInitialSearchState, List.getElem_map, List.getElem_finRange]
  rfl

private lemma akInitialDisk_card_eq_len {n : ℕ} (hn : 3 ≤ n) (tb : AkFaceIndex n → Bool)
    (k : Fin (akInitialSearchState hn tb).disks.length) :
    ((akInitialSearchState hn tb).disks.get k).edgeSet.card =
      ((akInitialSearchState hn tb).disks.get k).boundaryLen := by
  rw [akInitialDisk_edgeSet_eq hn tb k, akInitialDisk_boundaryLen_eq hn tb k]
  exact card_akFaceEdgeSet hn _

/-- **Universal `1`-Step Embedded-Disk Move Complexity Floor (`∀ n ≥ 3`)**:
Every single Fagan–Qiu–Wang trivial or nontrivial embedded-disk move starting from `Y_{2n+1}`
produces a fake surface `S₁` of true-vertex complexity `≥ 2n + 1`. Furthermore, whenever a move
preserves complexity (`S₁.vertexCount = 2n + 1`, which occurs solely for a trivial move on one of
the two `4`-gons), **every disk in `S₁` still has boundary length `≥ 4`**. -/
theorem akFakeSurface_oneStep_complexity_ge {n : ℕ} (hn : 3 ≤ n)
    (tb : AkFaceIndex n → Bool := akFaceTBundleIsTrivial n)
    {S₁ : FakeSurfaceSearchState (AkEdge n)}
    (hstep : FQWEmbeddedDiskMove (akInitialSearchState hn tb) S₁) :
    2 * n + 1 ≤ S₁.vertexCount ∧
    (S₁.vertexCount = 2 * n + 1 → ∀ G' ∈ S₁.disks, 4 ≤ G'.boundaryLen) := by
  have hall4 : ∀ G ∈ (akInitialSearchState hn tb).disks, 4 ≤ G.boundaryLen := by
    intro G hG
    simp only [akInitialSearchState, List.mem_map, List.mem_finRange, true_and] at hG
    rcases hG with ⟨idx, rfl⟩
    exact four_le_akFaceWalk_length hn idx
  have hv0 : (akInitialSearchState hn tb).vertexCount = 2 * n + 1 := rfl
  refine ⟨anyMove_delta_ge_of_all_disks_ge_four hall4 hstep, ?_⟩
  intro hEq G' hG'
  cases hstep with
  | trivialGeTwo idx e₁ e₂ _ _ _ he₁ he₂ hv hdisks =>
    rw [hv0] at hv
    have hD_len : ((akInitialSearchState hn tb).disks.get idx).boundaryLen = 4 := by omega
    rcases hdisks G' hG' with h4 | ⟨j, hj_ne, hbound⟩
    · omega
    · rw [akInitialDisk_edgeSet_eq hn tb j] at hbound
      set fIdx : AkFaceIndex n := ⟨idx.1, by have hk := idx.2; simp [akInitialSearchState] at hk; exact hk⟩
      set gIdx : AkFaceIndex n := ⟨j.1, by have hk := j.2; simp [akInitialSearchState] at hk; exact hk⟩
      have hfg_ne : fIdx ≠ gIdx := fun h => hj_ne (Fin.ext (congrArg (fun x : AkFaceIndex n => x.1) h.symm))
      have hf4 : (akFaceWalk n fIdx).length = 4 :=
        (akInitialDisk_boundaryLen_eq hn tb idx).symm.trans hD_len
      have he₁_f : e₁ ∈ akFaceEdgeSet n fIdx := by rwa [← akInitialDisk_edgeSet_eq hn tb idx]
      have he₂_f : e₂ ∈ akFaceEdgeSet n fIdx := by rwa [← akInitialDisk_edgeSet_eq hn tb idx]
      have hpair_sub : ({e₁, e₂} : Finset (AkEdge n)) ⊆ akFaceEdgeSet n fIdx :=
        Finset.insert_subset he₁_f (Finset.singleton_subset_iff.mpr he₂_f)
      have hinter_sub : akFaceEdgeSet n gIdx ∩ {e₁, e₂} ⊆
          akFaceEdgeSet n gIdx ∩ akFaceEdgeSet n fIdx :=
        Finset.inter_subset_inter_left hpair_sub
      rw [card_akFaceEdgeSet hn gIdx] at hbound
      have hg_ge4 := four_le_akFaceWalk_length hn gIdx
      by_cases hg4 : (akFaceWalk n gIdx).length = 4
      · have hdisj := akFourGons_disjoint_edges hn hg4 hf4 hfg_ne.symm
        have h0 : (akFaceEdgeSet n gIdx ∩ {e₁, e₂}).card = 0 := by
          rw [Finset.card_eq_zero, ← Finset.subset_empty]
          exact hinter_sub.trans (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj])
        omega
      · by_cases hg5 : (akFaceWalk n gIdx).length = 5
        · have hle1 : (akFaceEdgeSet n gIdx ∩ {e₁, e₂}).card ≤ 1 := by
            refine le_trans (Finset.card_le_card hinter_sub) ?_
            rw [Finset.inter_comm]
            exact akFourGon_fiveGon_sharedEdges_card_le_one hn hf4 hg5
          omega
        · have hle2 : (akFaceEdgeSet n gIdx ∩ {e₁, e₂}).card ≤ 2 :=
            le_trans (Finset.card_le_card Finset.inter_subset_right) Finset.card_le_two
          omega
  | trivialOneLoop idx _ _ hlen1 =>
    have := hall4 _ (List.get_mem _ idx); omega
  | nontrivialGeTwo idx _ _ _ _ _ hv _ =>
    have := hall4 _ (List.get_mem _ idx)
    rw [hv0] at hv; omega
  | nontrivialOneLoop idx _ _ hlen1 _ =>
    have := hall4 _ (List.get_mem _ idx); omega

/-- **Universal `2`-Step Embedded-Disk Move Complexity Floor (`∀ n ≥ 3`)**:
No `2`-step sequence of Fagan–Qiu–Wang trivial or nontrivial embedded-disk moves
`Y_{2n+1} → S₁ → S₂` (`arXiv:2412.12293v2`, Algorithms 1–3, including `1`-vertex loop moves and
complexity-increasing `+1` / `+2` lookahead steps) can strictly reduce true-vertex complexity below
`2n + 1` for any `n ≥ 3`. -/
theorem akFakeSurface_twoStep_complexity_ge {n : ℕ} (hn : 3 ≤ n)
    (tb : AkFaceIndex n → Bool := akFaceTBundleIsTrivial n)
    {S₁ S₂ : FakeSurfaceSearchState (AkEdge n)}
    (hstep₁ : FQWEmbeddedDiskMove (akInitialSearchState hn tb) S₁)
    (hstep₂ : FQWEmbeddedDiskMove S₁ S₂) :
    2 * n + 1 ≤ S₂.vertexCount := by
  obtain ⟨h1_ge, h1_eq_imp⟩ := akFakeSurface_oneStep_complexity_ge hn tb hstep₁
  have hv0 : (akInitialSearchState hn tb).vertexCount = 2 * n + 1 := rfl
  have hall4_init : ∀ G ∈ (akInitialSearchState hn tb).disks, 4 ≤ G.boundaryLen := by
    intro G hG
    simp only [akInitialSearchState, List.mem_map, List.mem_finRange, true_and] at hG
    rcases hG with ⟨idx, rfl⟩
    exact four_le_akFaceWalk_length hn idx
  by_cases hEq1 : S₁.vertexCount = 2 * n + 1
  · have hall4_S₁ := h1_eq_imp hEq1
    have h2_ge := anyMove_delta_ge_of_all_disks_ge_four hall4_S₁ hstep₂
    omega
  · by_cases hPlus1 : S₁.vertexCount = 2 * n + 2
    · have hall3_S₁ : ∀ G' ∈ S₁.disks, 3 ≤ G'.boundaryLen := by
        intro G' hG'
        cases hstep₁ with
        | trivialGeTwo idx e₁ e₂ _ _ _ he₁ he₂ hv hdisks =>
          rw [hv0] at hv
          have hD_len : ((akInitialSearchState hn tb).disks.get idx).boundaryLen = 5 := by omega
          rcases hdisks G' hG' with h4 | ⟨j, _, hbound⟩
          · omega
          · rw [akInitialDisk_edgeSet_eq hn tb j] at hbound
            set fIdx : AkFaceIndex n := ⟨idx.1, by have hk := idx.2; simp [akInitialSearchState] at hk; exact hk⟩
            set gIdx : AkFaceIndex n := ⟨j.1, by have hk := j.2; simp [akInitialSearchState] at hk; exact hk⟩
            have hf5 : (akFaceWalk n fIdx).length = 5 :=
              (akInitialDisk_boundaryLen_eq hn tb idx).symm.trans hD_len
            have he₁_f : e₁ ∈ akFaceEdgeSet n fIdx := by rwa [← akInitialDisk_edgeSet_eq hn tb idx]
            have he₂_f : e₂ ∈ akFaceEdgeSet n fIdx := by rwa [← akInitialDisk_edgeSet_eq hn tb idx]
            have hinter_sub : akFaceEdgeSet n gIdx ∩ {e₁, e₂} ⊆
                akFaceEdgeSet n gIdx ∩ akFaceEdgeSet n fIdx :=
              Finset.inter_subset_inter_left
                (Finset.insert_subset he₁_f (Finset.singleton_subset_iff.mpr he₂_f))
            rw [card_akFaceEdgeSet hn gIdx] at hbound
            have hg_ge4 := four_le_akFaceWalk_length hn gIdx
            by_cases hg4 : (akFaceWalk n gIdx).length = 4
            · have hle1 : (akFaceEdgeSet n gIdx ∩ {e₁, e₂}).card ≤ 1 :=
                le_trans (Finset.card_le_card hinter_sub)
                  (akFourGon_fiveGon_sharedEdges_card_le_one hn hg4 hf5)
              omega
            · have hle2 : (akFaceEdgeSet n gIdx ∩ {e₁, e₂}).card ≤ 2 :=
                le_trans (Finset.card_le_card Finset.inter_subset_right) Finset.card_le_two
              omega
        | trivialOneLoop idx _ _ hlen1 =>
          have := hall4_init _ (List.get_mem _ idx); omega
        | nontrivialGeTwo idx e₁ _ _ _ _ _ hdisks =>
          rcases hdisks G' hG' with h3 | ⟨j, _, hbound⟩
          · exact h3
          · have hg4 := hall4_init _ (List.get_mem _ j)
            have hcard_eq := akInitialDisk_card_eq_len hn tb j
            have hle1 : (((akInitialSearchState hn tb).disks.get j).edgeSet ∩ {e₁}).card ≤ 1 :=
              le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq (Finset.card_singleton e₁))
            omega
        | nontrivialOneLoop idx _ _ hlen1 _ =>
          have := hall4_init _ (List.get_mem _ idx); omega
      have h2_ge := anyMove_delta_ge_of_all_disks_ge_three hall3_S₁ hstep₂
      omega
    · have hge_plus2 : 2 * n + 3 ≤ S₁.vertexCount := by omega
      have hall2_S₁ : ∀ G' ∈ S₁.disks, 2 ≤ G'.boundaryLen := by
        intro G' hG'
        cases hstep₁ with
        | trivialGeTwo idx e₁ e₂ _ _ _ _ _ _ hdisks =>
          rcases hdisks G' hG' with h4 | ⟨j, _, hbound⟩
          · omega
          · have hg4 := hall4_init _ (List.get_mem _ j)
            have hcard_eq := akInitialDisk_card_eq_len hn tb j
            have hle2 : (((akInitialSearchState hn tb).disks.get j).edgeSet ∩ {e₁, e₂}).card ≤ 2 :=
              le_trans (Finset.card_le_card Finset.inter_subset_right) Finset.card_le_two
            omega
        | trivialOneLoop idx _ _ hlen1 =>
          have := hall4_init _ (List.get_mem _ idx); omega
        | nontrivialGeTwo idx e₁ _ _ _ _ _ hdisks =>
          rcases hdisks G' hG' with h3 | ⟨j, _, hbound⟩
          · omega
          · have hg4 := hall4_init _ (List.get_mem _ j)
            have hcard_eq := akInitialDisk_card_eq_len hn tb j
            have hle1 : (((akInitialSearchState hn tb).disks.get j).edgeSet ∩ {e₁}).card ≤ 1 :=
              le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq (Finset.card_singleton e₁))
            omega
        | nontrivialOneLoop idx _ _ hlen1 _ =>
          have := hall4_init _ (List.get_mem _ idx); omega
      have h2_ge := anyMove_delta_ge_of_all_disks_ge_two hall2_S₁ hstep₂
      omega

end TruthMines.ZeemanCollapsibilityConjecture
