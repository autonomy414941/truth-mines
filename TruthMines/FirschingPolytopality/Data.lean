import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit Data and 4D Determinant Primitives for Firsching's Sphere `F374225`

This module defines:
* the 12 explicit integer vertices `f374225IntPoint : Fin 12 → Fin 4 → ℤ` (all coordinates bounded
  in absolute value by `70794`) from `experiments/firsching-polytope-realizability/certificates/f374225-realization.json`,
  and their real embedding `f374225Point : Fin 12 → (Fin 4 → ℝ)`;
* the 54 tetrahedral facets `f374225Facets : Finset (Finset (Fin 12))` (via the lexicographically
  sorted list `f374225FacetTuples`) from `experiments/firsching-polytope-realizability/sources/f374225-facets.txt`;
* exact 4D algebraic primitives `dot4`, `det4`, `cross4`, `orient5`, `facetNormalInt`, and
  `sideValInt`, together with their universal polynomial identities and `Finset` extraction lemmas.
-/

namespace TruthMines.FirschingPolytopality

/-! ### Explicit 12-vertex integer realization in `ℤ^4 ⊂ ℝ^4` -/

/-- The 12 explicit integer 4-tuples from `certificates/f374225-realization.json`. -/
def f374225IntTuple : Fin 12 → ℤ × ℤ × ℤ × ℤ
  | ⟨0, _⟩  => (3096, 29190, -4945, -13571)
  | ⟨1, _⟩  => (12253, 16601, -4991, -4482)
  | ⟨2, _⟩  => (3065, 29705, -4037, -2690)
  | ⟨3, _⟩  => (3306, 23521, -5137, 1094)
  | ⟨4, _⟩  => (4141, 43275, -3553, -12014)
  | ⟨5, _⟩  => (-247, 34255, 5084, -10925)
  | ⟨6, _⟩  => (-14355, -70794, 13822, 28190)
  | ⟨7, _⟩  => (-12300, -60082, 10178, 5346)
  | ⟨8, _⟩  => (221, 24251, 10240, -11086)
  | ⟨9, _⟩  => (-10190, -49079, 6451, -18030)
  | ⟨10, _⟩ => (4278, -70729, -13539, 52994)
  | ⟨11, _⟩ => (3406, 21110, -5574, 2564)

/-- Integer coordinates `Fin 12 → Fin 4 → ℤ` of the realization of `F374225`. -/
def f374225IntPoint (i : Fin 12) : Fin 4 → ℤ
  | ⟨0, _⟩ => (f374225IntTuple i).1
  | ⟨1, _⟩ => (f374225IntTuple i).2.1
  | ⟨2, _⟩ => (f374225IntTuple i).2.2.1
  | ⟨3, _⟩ => (f374225IntTuple i).2.2.2

/-- Real coordinates `Fin 12 → (Fin 4 → ℝ)` of the realization of `F374225`. -/
def f374225Point (i : Fin 12) : Fin 4 → ℝ :=
  fun k ↦ (f374225IntPoint i k : ℝ)

/-- Every coordinate of the integer realization has absolute value at most `70794`. -/
theorem f374225IntPoint_abs_le : ∀ (i : Fin 12) (k : Fin 4), |f374225IntPoint i k| ≤ 70794 := by
  decide

/-! ### Explicit 54 tetrahedral facets of Firsching's sphere `F374225` -/

/-- The 54 sorted 4-tuples of vertices from `sources/f374225-facets.txt`. -/
def f374225FacetTuples : List (Fin 12 × Fin 12 × Fin 12 × Fin 12) :=
  [ (0, 1, 4, 8), (0, 1, 4, 10), (0, 1, 8, 9), (0, 1, 9, 10), (0, 2, 3, 6),
    (0, 2, 3, 11), (0, 2, 4, 9), (0, 2, 4, 11), (0, 2, 6, 7), (0, 2, 7, 9),
    (0, 3, 6, 7), (0, 3, 7, 9), (0, 3, 9, 11), (0, 4, 5, 8), (0, 4, 5, 9),
    (0, 4, 10, 11), (0, 5, 8, 9), (0, 9, 10, 11), (1, 2, 3, 4), (1, 2, 3, 8),
    (1, 2, 4, 5), (1, 2, 5, 8), (1, 3, 4, 11), (1, 3, 8, 11), (1, 4, 5, 8),
    (1, 4, 10, 11), (1, 6, 7, 9), (1, 6, 7, 10), (1, 6, 8, 9), (1, 6, 8, 10),
    (1, 7, 9, 10), (1, 8, 10, 11), (2, 3, 4, 11), (2, 3, 5, 6), (2, 3, 5, 10),
    (2, 3, 8, 10), (2, 4, 5, 6), (2, 4, 6, 7), (2, 4, 7, 9), (2, 5, 8, 10),
    (3, 5, 6, 11), (3, 5, 10, 11), (3, 6, 7, 11), (3, 7, 9, 11), (3, 8, 10, 11),
    (4, 5, 6, 7), (4, 5, 7, 9), (5, 6, 7, 8), (5, 6, 8, 10), (5, 6, 10, 11),
    (5, 7, 8, 9), (6, 7, 8, 9), (6, 7, 10, 11), (7, 9, 10, 11) ]

/-- Convert a 4-tuple of vertices to a 4-element `Finset (Fin 12)`. -/
def quadFinset (t : Fin 12 × Fin 12 × Fin 12 × Fin 12) : Finset (Fin 12) :=
  {t.1, t.2.1, t.2.2.1, t.2.2.2}

/-- The set of 54 tetrahedral facets of Firsching's 12-vertex neighborly 3-sphere `F374225`. -/
def f374225Facets : Finset (Finset (Fin 12)) :=
  (f374225FacetTuples.map quadFinset).toFinset

lemma f374225FacetTuples_length : f374225FacetTuples.length = 54 := by
  decide

lemma f374225FacetTuples_nodup : f374225FacetTuples.Nodup := by
  decide

lemma f374225FacetTuples_strict :
    ∀ t ∈ f374225FacetTuples, t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 := by
  decide

/-! ### Exact 4D algebraic primitives (`dot4`, `det4`, `cross4`) -/

/-- Standard 4D dot product. -/
def dot4 {R : Type*} [CommRing R] (u v : Fin 4 → R) : R :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

/-- Exact `4 × 4` determinant via 2×2 Laplace expansion on rows `(0, 1)` and `(2, 3)`. -/
def det4 {R : Type*} [CommRing R] (u v w z : Fin 4 → R) : R :=
  (u 0 * v 1 - u 1 * v 0) * (w 2 * z 3 - w 3 * z 2) -
  (u 0 * v 2 - u 2 * v 0) * (w 1 * z 3 - w 3 * z 1) +
  (u 0 * v 3 - u 3 * v 0) * (w 1 * z 2 - w 2 * z 1) +
  (u 1 * v 2 - u 2 * v 1) * (w 0 * z 3 - w 3 * z 0) -
  (u 1 * v 3 - u 3 * v 1) * (w 0 * z 2 - w 2 * z 0) +
  (u 2 * v 3 - u 3 * v 2) * (w 0 * z 1 - w 1 * z 0)

/-- Signed 4D ternary cross product satisfying `dot4 (cross4 u v w) z = det4 u v w z`. -/
def cross4 {R : Type*} [CommRing R] (u v w : Fin 4 → R) : Fin 4 → R
  | ⟨0, _⟩ => -(u 1 * (v 2 * w 3 - v 3 * w 2) - u 2 * (v 1 * w 3 - v 3 * w 1) + u 3 * (v 1 * w 2 - v 2 * w 1))
  | ⟨1, _⟩ =>   u 0 * (v 2 * w 3 - v 3 * w 2) - u 2 * (v 0 * w 3 - v 3 * w 0) + u 3 * (v 0 * w 2 - v 2 * w 0)
  | ⟨2, _⟩ => -(u 0 * (v 1 * w 3 - v 3 * w 1) - u 1 * (v 0 * w 3 - v 3 * w 0) + u 3 * (v 0 * w 1 - v 1 * w 0))
  | ⟨3, _⟩ =>   u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Affine orientation determinant `det[p(b) - p(a), p(c) - p(a), p(d) - p(a), p(e) - p(a)]`. -/
def orient5 {R : Type*} [CommRing R] (p : Fin 12 → Fin 4 → R) (a b c d e : Fin 12) : R :=
  det4 (p b - p a) (p c - p a) (p d - p a) (p e - p a)

/-- Exact integer normal vector of the affine hyperplane through `p(a), p(b), p(c), p(d)`. -/
def facetNormalInt (a b c d : Fin 12) : Fin 4 → ℤ :=
  cross4
    (f374225IntPoint b - f374225IntPoint a)
    (f374225IntPoint c - f374225IntPoint a)
    (f374225IntPoint d - f374225IntPoint a)

/-- Exact signed side evaluation `⟨n_{a,b,c,d}, p(v) - p(a)⟩ ∈ ℤ`. -/
def sideValInt (a b c d v : Fin 12) : ℤ :=
  dot4 (facetNormalInt a b c d) (f374225IntPoint v - f374225IntPoint a)

lemma dot4_cross4 {R : Type*} [CommRing R] (u v w z : Fin 4 → R) :
    dot4 (cross4 u v w) z = det4 u v w z := by
  unfold dot4 cross4 det4
  ring

lemma dot4_cross4_left {R : Type*} [CommRing R] (u v w : Fin 4 → R) :
    dot4 (cross4 u v w) u = 0 := by
  unfold dot4 cross4
  ring

lemma dot4_cross4_mid {R : Type*} [CommRing R] (u v w : Fin 4 → R) :
    dot4 (cross4 u v w) v = 0 := by
  unfold dot4 cross4
  ring

lemma dot4_cross4_right {R : Type*} [CommRing R] (u v w : Fin 4 → R) :
    dot4 (cross4 u v w) w = 0 := by
  unfold dot4 cross4
  ring

lemma dot4_intCast (u v : Fin 4 → ℤ) :
    dot4 (fun k ↦ (u k : ℝ)) (fun k ↦ (v k : ℝ)) = ((dot4 u v : ℤ) : ℝ) := by
  unfold dot4
  push_cast
  ring

lemma det4_intCast (u v w z : Fin 4 → ℤ) :
    det4 (fun k ↦ (u k : ℝ)) (fun k ↦ (v k : ℝ)) (fun k ↦ (w k : ℝ)) (fun k ↦ (z k : ℝ)) =
      ((det4 u v w z : ℤ) : ℝ) := by
  unfold det4
  push_cast
  ring

lemma cross4_intCast (u v w : Fin 4 → ℤ) (k : Fin 4) :
    cross4 (fun j ↦ (u j : ℝ)) (fun j ↦ (v j : ℝ)) (fun j ↦ (w j : ℝ)) k =
      ((cross4 u v w k : ℤ) : ℝ) := by
  fin_cases k <;> unfold cross4 <;> push_cast <;> ring

lemma orient5_f374225Point_eq_intCast (a b c d e : Fin 12) :
    orient5 f374225Point a b c d e = ((orient5 f374225IntPoint a b c d e : ℤ) : ℝ) := by
  unfold orient5
  have hsub : ∀ i j : Fin 12,
      f374225Point i - f374225Point j = fun k ↦ ((f374225IntPoint i - f374225IntPoint j) k : ℝ) := by
    intro i j; ext k; simp [f374225Point]
  rw [hsub, hsub, hsub, hsub, det4_intCast]

lemma sideValInt_eq_orient5 (a b c d v : Fin 12) :
    sideValInt a b c d v = orient5 f374225IntPoint a b c d v := by
  unfold sideValInt facetNormalInt orient5
  exact dot4_cross4 _ _ _ _

/-! ### Strictly-sorted `Finset` extraction and tuple-membership bridge -/

/-- Peel the minimum element from any nonempty finite subset of a linear order. -/
lemma exists_min_erase {α : Type*} [LinearOrder α] {S : Finset α} {k : ℕ}
    (hS : S.card = k + 1) :
    ∃ a : α, ∃ T : Finset α, a ∉ T ∧ (∀ x ∈ T, a < x) ∧ T.card = k ∧ S = insert a T := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨S.min' hne, S.erase (S.min' hne), fun h ↦ (Finset.mem_erase.mp h).1 rfl, ?_, ?_, ?_⟩
  · intro x hx
    exact lt_of_le_of_ne (Finset.min'_le S x (Finset.mem_of_mem_erase hx))
      (Ne.symm (Finset.ne_of_mem_erase hx))
  · rw [Finset.card_erase_of_mem (Finset.min'_mem S hne), hS]; omega
  · exact (Finset.insert_erase (Finset.min'_mem S hne)).symm

/-- Every 3-element subset of a linear order is `{a, b, c}` with `a < b < c`. -/
lemma exists_strict_triple_of_card_three {α : Type*} [LinearOrder α] {S : Finset α}
    (hS : S.card = 3) :
    ∃ a b c : α, a < b ∧ b < c ∧ S = {a, b, c} := by
  obtain ⟨a, T1, _, ha, hT1, rfl⟩ := exists_min_erase hS
  obtain ⟨b, T2, _, hb, hT2, rfl⟩ := exists_min_erase hT1
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hT2
  subst hc
  refine ⟨a, b, c, ha b (Finset.mem_insert_self b {c}), hb c (Finset.mem_singleton_self c), rfl⟩

/-- Every 4-element subset of a linear order is `{a, b, c, d}` with `a < b < c < d`. -/
lemma exists_strict_quad_of_card_four {α : Type*} [LinearOrder α] {S : Finset α}
    (hS : S.card = 4) :
    ∃ a b c d : α, a < b ∧ b < c ∧ c < d ∧ S = {a, b, c, d} := by
  obtain ⟨a, T1, _, ha, hT1, rfl⟩ := exists_min_erase hS
  obtain ⟨b, c, d, hbc, hcd, rfl⟩ := exists_strict_triple_of_card_three hT1
  refine ⟨a, b, c, d, ha b (by simp), hbc, hcd, rfl⟩

/-- Every 5-element subset of a linear order is `{a, b, c, d, e}` with `a < b < c < d < e`. -/
lemma exists_strict_quint_of_card_five {α : Type*} [LinearOrder α] {S : Finset α}
    (hS : S.card = 5) :
    ∃ a b c d e : α, a < b ∧ b < c ∧ c < d ∧ d < e ∧ S = {a, b, c, d, e} := by
  obtain ⟨a, T1, _, ha, hT1, rfl⟩ := exists_min_erase hS
  obtain ⟨b, c, d, e, hbc, hcd, hde, rfl⟩ := exists_strict_quad_of_card_four hT1
  refine ⟨a, b, c, d, e, ha b (by simp), hbc, hcd, hde, rfl⟩

/-- Two strictly increasing 4-tuples with equal 4-element `Finset`s are equal. -/
lemma eq_of_quadFinset_eq {a b c d a' b' c' d' : Fin 12}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hab' : a' < b') (hbc' : b' < c') (hcd' : c' < d')
    (heq : quadFinset (a, b, c, d) = quadFinset (a', b', c', d')) :
    (a, b, c, d) = (a', b', c', d') := by
  have hmem : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) ↔ (x = a' ∨ x = b' ∨ x = c' ∨ x = d') := by
    intro x
    have := Finset.ext_iff.mp heq x
    simpa [quadFinset] using this
  have ha_le : a ≤ a' := by
    rcases (hmem a').mpr (Or.inl rfl) with h | h | h | h
    · exact le_of_eq h.symm
    · exact le_of_lt (h ▸ hab)
    · exact le_of_lt (h ▸ lt_trans hab hbc)
    · exact le_of_lt (h ▸ lt_trans (lt_trans hab hbc) hcd)
  have ha'_le : a' ≤ a := by
    rcases (hmem a).mp (Or.inl rfl) with h | h | h | h
    · exact le_of_eq h.symm
    · exact le_of_lt (h ▸ hab')
    · exact le_of_lt (h ▸ lt_trans hab' hbc')
    · exact le_of_lt (h ▸ lt_trans (lt_trans hab' hbc') hcd')
  have ha : a = a' := le_antisymm ha_le ha'_le
  subst ha
  have hmem3 : ∀ x, (x = b ∨ x = c ∨ x = d) ↔ (x = b' ∨ x = c' ∨ x = d') := by
    intro x
    constructor
    · intro hx
      have hne : x ≠ a := by
        rcases hx with rfl | rfl | rfl
        · exact ne_of_gt hab
        · exact ne_of_gt (lt_trans hab hbc)
        · exact ne_of_gt (lt_trans (lt_trans hab hbc) hcd)
      rcases (hmem x).mp (Or.inr hx) with h | h
      · exact (hne h).elim
      · exact h
    · intro hx
      have hne : x ≠ a := by
        rcases hx with rfl | rfl | rfl
        · exact ne_of_gt hab'
        · exact ne_of_gt (lt_trans hab' hbc')
        · exact ne_of_gt (lt_trans (lt_trans hab' hbc') hcd')
      rcases (hmem x).mpr (Or.inr hx) with h | h
      · exact (hne h).elim
      · exact h
  have hb_le : b ≤ b' := by
    rcases (hmem3 b').mpr (Or.inl rfl) with h | h | h
    · exact le_of_eq h.symm
    · exact le_of_lt (h ▸ hbc)
    · exact le_of_lt (h ▸ lt_trans hbc hcd)
  have hb'_le : b' ≤ b := by
    rcases (hmem3 b).mp (Or.inl rfl) with h | h | h
    · exact le_of_eq h.symm
    · exact le_of_lt (h ▸ hbc')
    · exact le_of_lt (h ▸ lt_trans hbc' hcd')
  have hb : b = b' := le_antisymm hb_le hb'_le
  subst hb
  have hmem2 : ∀ x, (x = c ∨ x = d) ↔ (x = c' ∨ x = d') := by
    intro x
    constructor
    · intro hx
      have hne : x ≠ b := by
        rcases hx with rfl | rfl
        · exact ne_of_gt hbc
        · exact ne_of_gt (lt_trans hbc hcd)
      rcases (hmem3 x).mp (Or.inr hx) with h | h
      · exact (hne h).elim
      · exact h
    · intro hx
      have hne : x ≠ b := by
        rcases hx with rfl | rfl
        · exact ne_of_gt hbc'
        · exact ne_of_gt (lt_trans hbc' hcd')
      rcases (hmem3 x).mpr (Or.inr hx) with h | h
      · exact (hne h).elim
      · exact h
  have hc_le : c ≤ c' := by
    rcases (hmem2 c').mpr (Or.inl rfl) with h | h
    · exact le_of_eq h.symm
    · exact le_of_lt (h ▸ hcd)
  have hc'_le : c' ≤ c := by
    rcases (hmem2 c).mp (Or.inl rfl) with h | h
    · exact le_of_eq h.symm
    · exact le_of_lt (h ▸ hcd')
  have hc : c = c' := le_antisymm hc_le hc'_le
  subst hc
  have hd : d = d' := by
    rcases (hmem2 d).mp (Or.inr rfl) with h | h
    · exact (ne_of_gt hcd h).elim
    · exact h
  subst hd
  rfl

/-- Membership of a strictly sorted 4-element `Finset` in `f374225Facets` reduces to tuple
membership in `f374225FacetTuples`. -/
lemma quadFinset_mem_f374225Facets_iff {a b c d : Fin 12}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    quadFinset (a, b, c, d) ∈ f374225Facets ↔ (a, b, c, d) ∈ f374225FacetTuples := by
  unfold f374225Facets
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨t, ht_mem, ht_eq⟩
    obtain ⟨h1, h2, h3⟩ := f374225FacetTuples_strict t ht_mem
    have heq := eq_of_quadFinset_eq h1 h2 h3 hab hbc hcd ht_eq
    rcases t with ⟨a', b', c', d'⟩
    have : (a', b', c', d') = (a, b, c, d) := heq
    rw [← this]
    exact ht_mem
  · intro h
    exact ⟨(a, b, c, d), h, rfl⟩

end TruthMines.FirschingPolytopality
