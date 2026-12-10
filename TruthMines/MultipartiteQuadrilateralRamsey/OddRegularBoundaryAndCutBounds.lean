import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.MultipartiteQuadrilateralRamsey.QuadrilateralTuranLadder

/-!
# Odd-Regular Parity-Codegree Boundary Elimination and Part-Cut Zarankiewicz Bounds

This module proves three new families of extremal and Ramsey bounds for quadrilaterals (`C_4`):

1. **Odd-Regular Parity-Codegree Boundary Elimination**:
   For every `r ≥ 1` such that `¬ (12 ∣ r) ∨ ¬ IsSquare (2 * r + 1)` (covering all `1 ≤ r ≤ 11`,
   all `13 ≤ r ≤ 59`, and every power of two `r = 2^(m - 1)`), every `C_4`-free graph on
   `4r^2 + 2r + 2` vertices has strictly fewer than `(2r + 1)(2r^2 + r + 1)` edges:
   `ex(4r^2 + 2r + 2, C_4) ≤ (2r + 1)(2r^2 + r + 1) - 1`.
   The proof combines:
   * exact equality rigidity in the parity-codegree inequality, which forces any `C_4`-free graph
     on `N = 4r^2 + 2r + 2` vertices with at least `(2r + 1)(2r^2 + r + 1)` edges to be
     `(2r + 1)`-regular with a unique triangle-free incident edge `(u, π(u))` at every vertex `u`;
   * cyclic period-`3` triangle counting (`3 ∣ r`); and
   * spectral trace elimination on the centered adjacency operator
     `A_⊥ = A - ((2r + 1) / N) • J`, whose involution relation `A^2 = J + 2r • 1 - P` yields
     `A_⊥ (A_⊥^2 - (2r - 1) • 1) (A_⊥^2 - (2r + 1) • 1) = 0`, forcing `4 ∣ r` and
     `IsSquare (2 * r + 1)`.

2. **Set-Multipartite Threshold Sharpening and New Infinite Exact Families**:
   * For every `r ≥ 1` with `¬ (12 ∣ r) ∨ ¬ IsSquare (2 * r + 1)` and every `p ≥ 2r^2 + r + 1`,
     `r_p(C_4, 2r) ≤ 2` (`M_2(C_4; 2r) ≤ 2r^2 + r + 1`), strictly improving Theorem 15 of
     Monte Carmelo and Sanches (*Discrete Mathematics* 339, 2775–2784, 2016).
   * For every `m ≥ 2` (`q = 2^m`), `r_p(C_4, 2^m) = 2` throughout the extended interval
     `(4^m + 2^m) / 2 + 1 ≤ p ≤ 4^m + 1` (yielding `r_{11}(C_4, 4) = 2`, `r_{37}(C_4, 8) = 2`,
     `r_{137}(C_4, 16) = 2`, and infinitely many new exact values).
   * Pairing with prime-power polarity lower bounds via color monotonicity yields new exact
     composite-color blocks `r_p(C_4, 6) = 2` for `22 ≤ p ≤ 26` and `r_p(C_4, 10) = 2` for
     `56 ≤ p ≤ 82`, together with the even-color collapse `R_{2r}(C_4) ≤ 4r^2 + 2r`
     (`r_p(C_4, 2r) = 1` for `p ≥ 4r^2 + 2r`).

3. **Part-Cut Zarankiewicz Upper-Bound Engine**:
   Bounding each part cut `E(V \ V_q, V_q)` individually before summing across parts sharpens
   Dybizbański–Rowshan Theorem 2.2, yielding `r_4(C_4, 6) ≤ 17`, `r_4(C_4, 13) ≤ 68`,
   `r_5(C_4, 13) ≤ 54`, and the closed-form family `r_4(C_4, 3q) ≤ 3q^2 + 3q - 1` (`q ≥ 2`).
-/

set_option autoImplicit false

namespace TruthMines.MultipartiteQuadrilateralRamsey

open scoped BigOperators

/-! ## Section 1: Parity-Codegree Equality Rigidity -/

/-- Finset of common neighbors of `x` and `y` in `G`. -/
def commonNeighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  neighborFinsetOf G x ∩ neighborFinsetOf G y

/-- Neighbors `v` of `u` that share no common neighbor with `u` (i.e., `(u, v)` lies in no
triangle of `G`). -/
def isolatedNeighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  (neighborFinsetOf G u).filter (fun v => ¬ ∃ z ∈ neighborFinsetOf G u, G.Adj v z)

theorem mem_commonNeighborFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y w : V) :
    w ∈ commonNeighborFinset G x y ↔ G.Adj x w ∧ G.Adj y w := by
  simp [commonNeighborFinset, neighborFinsetOf]

theorem mem_isolatedNeighborFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    v ∈ isolatedNeighborFinset G u ↔ G.Adj u v ∧ commonNeighborFinset G u v = ∅ := by
  simp only [isolatedNeighborFinset, Finset.mem_filter, neighborFinsetOf, Finset.mem_univ,
    true_and, Finset.eq_empty_iff_forall_notMem, mem_commonNeighborFinset_iff]
  constructor
  · rintro ⟨huv, hno⟩
    exact ⟨huv, fun z ⟨huz, hvz⟩ => hno ⟨z, huz, hvz⟩⟩
  · rintro ⟨huv, hno⟩
    exact ⟨huv, fun ⟨z, huz, hvz⟩ => hno z ⟨huz, hvz⟩⟩

theorem isolatedNeighborFinset_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} :
    v ∈ isolatedNeighborFinset G u ↔ u ∈ isolatedNeighborFinset G v := by
  rw [mem_isolatedNeighborFinset_iff, mem_isolatedNeighborFinset_iff]
  have hcomm : commonNeighborFinset G u v = commonNeighborFinset G v u :=
    Finset.inter_comm _ _
  rw [hcomm]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩

/-- In a `C_4`-free graph, distinct vertices have at most one common neighbor. -/
theorem card_commonNeighborFinset_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hq : ¬ HasQuadrilateral G)
    {x y : V} (hxy : x ≠ y) :
    (commonNeighborFinset G x y).card ≤ 1 := by
  by_contra hgt
  have h1 : 1 < (commonNeighborFinset G x y).card := by omega
  rcases Finset.one_lt_card.mp h1 with ⟨w₁, hw₁, w₂, hw₂, hwne⟩
  rw [mem_commonNeighborFinset_iff] at hw₁ hw₂
  exact hq ((hasQuadrilateral_iff G).mpr
    ⟨w₁, x, w₂, y, hwne, hxy, hw₁.1.symm, hw₂.1, hw₂.2.symm, hw₁.2⟩)
private theorem card_filter_add_card_filter_not_local {α : Type*} [DecidableEq α]
    (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter (fun x => ¬ P x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun hx => if hP : P x then Or.inl ⟨hx, hP⟩ else Or.inr ⟨hx, hP⟩⟩
  · rw [Finset.disjoint_left]
    intro x h₁ h₂
    exact (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2

/-- Every vertex `u` in a `C_4`-free graph has at least `d(u) % 2` isolated neighbors. -/
theorem degreeOf_mod_two_le_card_isolatedNeighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hq : ¬ HasQuadrilateral G) (u : V) :
    degreeOf G u % 2 ≤ (isolatedNeighborFinset G u).card := by
  classical
  let matched : Finset V :=
    (neighborFinsetOf G u).filter (fun v => ∃ z ∈ neighborFinsetOf G u, G.Adj v z)
  have hpart : matched.card + (isolatedNeighborFinset G u).card = degreeOf G u :=
    card_filter_add_card_filter_not_local (neighborFinsetOf G u)
      (fun v => ∃ z ∈ neighborFinsetOf G u, G.Adj v z)
  let partner (v : V) : V :=
    if h : ∃ z ∈ neighborFinsetOf G u, G.Adj v z then Classical.choose h else v
  have heven : 2 ∣ matched.card := by
    refine even_card_of_fixedPointFreeInvolution matched partner ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvN, hex⟩
      have hw := Classical.choose_spec hex
      have hdef : partner v = Classical.choose hex := by simp [partner, hex]
      rw [hdef]
      exact Finset.mem_filter.mpr ⟨hw.1, ⟨v, hvN, hw.2.symm⟩⟩
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvN, hex⟩
      have hw := Classical.choose_spec hex
      let w := Classical.choose hex
      have hdef₁ : partner v = w := by simp [partner, hex, w]
      have hexw : ∃ z ∈ neighborFinsetOf G u, G.Adj w z := ⟨v, hvN, hw.2.symm⟩
      have hw' := Classical.choose_spec hexw
      let w' := Classical.choose hexw
      have hdef₂ : partner w = w' := by simp [partner, hexw, w']
      rw [hdef₁, hdef₂]
      by_contra hne
      have huN : G.Adj u v := (Finset.mem_filter.mp hvN).2
      have huw : G.Adj u w := (Finset.mem_filter.mp hw.1).2
      have huw' : G.Adj u w' := (Finset.mem_filter.mp hw'.1).2
      exact hq ((hasQuadrilateral_iff G).mpr
        ⟨u, v, w, w', G.ne_of_adj huw, Ne.symm hne, huN, hw.2, hw'.2, huw'.symm⟩)
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hex⟩
      have hw := Classical.choose_spec hex
      have hdef : partner v = Classical.choose hex := by simp [partner, hex]
      rw [hdef]
      exact (G.ne_of_adj hw.2).symm
  rcases heven with ⟨c, hc⟩
  omega

/-- **Parity-codegree equality rigidity**: if a `C_4`-free graph `G` achieves equality
`∑ u, parityCodegreeTerm (d(u)) = |V| * (|V| - 1)`, then every vertex `u` has exactly
`d(u) % 2` isolated neighbors, and every ordered pair `(x, y)` of distinct vertices either is an
isolated-neighbor edge or shares a unique common neighbor. -/
theorem parityCodegree_equality_rigidity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hq : ¬ HasQuadrilateral G)
    (heq : ∑ u : V, parityCodegreeTerm (degreeOf G u) = sqSub (Fintype.card V)) :
    (∀ u : V, (isolatedNeighborFinset G u).card = degreeOf G u % 2) ∧
      (∀ x y : V, x ≠ y →
        y ∈ isolatedNeighborFinset G x ∨ (commonNeighborFinset G x y).card = 1) := by
  classical
  let unmatchedFrom (u : V) : Finset (V × V) :=
    (isolatedNeighborFinset G u).image (fun v => (u, v))
  have hcard_img : ∀ u : V, (unmatchedFrom u).card = (isolatedNeighborFinset G u).card :=
    fun _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  let A : Finset (V × V) := Finset.univ.biUnion (fun w : V => (neighborFinsetOf G w).offDiag)
  let B : Finset (V × V) := Finset.univ.biUnion unmatchedFrom
  have hA_card : A.card = ∑ w : V, sqSub (degreeOf G w) := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun w _ => card_offDiag_eq_sqSub (neighborFinsetOf G w))
    · intro w₁ _ w₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro ⟨x, y⟩ h₁ h₂
      rcases Finset.mem_offDiag.mp h₁ with ⟨hx₁, hy₁, hxy⟩
      rcases Finset.mem_offDiag.mp h₂ with ⟨hx₂, hy₂, _⟩
      have hwx₁ : G.Adj w₁ x := (Finset.mem_filter.mp hx₁).2
      have hwy₁ : G.Adj w₁ y := (Finset.mem_filter.mp hy₁).2
      have hwx₂ : G.Adj w₂ x := (Finset.mem_filter.mp hx₂).2
      have hwy₂ : G.Adj w₂ y := (Finset.mem_filter.mp hy₂).2
      exact hq ((hasQuadrilateral_iff G).mpr
        ⟨w₁, x, w₂, y, hne, hxy, hwx₁, hwx₂.symm, hwy₂, hwy₁.symm⟩)
  have hB_card : B.card = ∑ u : V, (isolatedNeighborFinset G u).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun u _ => hcard_img u)
    · intro u₁ _ u₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_image.mp he₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨_, _, hpair⟩
      exact hne (Prod.mk.inj hpair).1.symm
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ hA hB
    rcases Finset.mem_biUnion.mp hA with ⟨w, _, hw⟩
    rcases Finset.mem_offDiag.mp hw with ⟨hwx, hwy, _⟩
    rcases Finset.mem_biUnion.mp hB with ⟨u, _, hu⟩
    rcases Finset.mem_image.mp hu with ⟨v, hv, huv⟩
    rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
    rcases Finset.mem_filter.mp hv with ⟨_, hno⟩
    exact hno ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hwx).2.symm⟩,
      (Finset.mem_filter.mp hwy).2.symm⟩
  have hAB_sub : A ∪ B ⊆ (Finset.univ : Finset V).offDiag := by
    intro ⟨x, y⟩ hmem
    rcases Finset.mem_union.mp hmem with hA | hB
    · rcases Finset.mem_biUnion.mp hA with ⟨w, _, hw⟩
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y,
        (Finset.mem_offDiag.mp hw).2.2⟩
    · rcases Finset.mem_biUnion.mp hB with ⟨u, _, hu⟩
      rcases Finset.mem_image.mp hu with ⟨v, hv, huv⟩
      rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
      have huv_adj : G.Adj u v := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, G.ne_of_adj huv_adj⟩
  have hoff_card : (Finset.univ : Finset V).offDiag.card = sqSub (Fintype.card V) := by
    rw [card_offDiag_eq_sqSub, Finset.card_univ]
  have hunion_le : A.card + B.card ≤ sqSub (Fintype.card V) := by
    rw [← Finset.card_union_of_disjoint hAB_disj, ← hoff_card]
    exact Finset.card_le_card hAB_sub
  have hsum_split : ∑ u : V, parityCodegreeTerm (degreeOf G u) =
      (∑ u : V, sqSub (degreeOf G u)) + ∑ u : V, degreeOf G u % 2 := by
    rw [← Finset.sum_add_distrib]
    rfl
  have hmod_le_each : ∀ u ∈ (Finset.univ : Finset V),
      degreeOf G u % 2 ≤ (isolatedNeighborFinset G u).card :=
    fun u _ => degreeOf_mod_two_le_card_isolatedNeighborFinset G hq u
  have hmod_le : ∑ u : V, degreeOf G u % 2 ≤ B.card := by
    rw [hB_card]
    exact Finset.sum_le_sum hmod_le_each
  have hB_eq : ∑ u : V, degreeOf G u % 2 = ∑ u : V, (isolatedNeighborFinset G u).card := by
    omega
  have hiso_eq : ∀ u : V, (isolatedNeighborFinset G u).card = degreeOf G u % 2 := by
    have hall := (Finset.sum_eq_sum_iff_of_le hmod_le_each).mp hB_eq
    exact fun u => (hall u (Finset.mem_univ u)).symm
  have hAB_card_eq : (Finset.univ : Finset V).offDiag.card ≤ (A ∪ B).card := by
    rw [hoff_card, Finset.card_union_of_disjoint hAB_disj]
    omega
  have hAB_eq : A ∪ B = (Finset.univ : Finset V).offDiag :=
    Finset.eq_of_subset_of_card_le hAB_sub hAB_card_eq
  refine ⟨hiso_eq, fun x y hxy => ?_⟩
  have hmem : (x, y) ∈ A ∪ B := by
    rw [hAB_eq]
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩
  rcases Finset.mem_union.mp hmem with hA | hB
  · right
    rcases Finset.mem_biUnion.mp hA with ⟨w, _, hw⟩
    rcases Finset.mem_offDiag.mp hw with ⟨hwx, hwy, _⟩
    have hw_mem : w ∈ commonNeighborFinset G x y := by
      rw [mem_commonNeighborFinset_iff]
      exact ⟨(Finset.mem_filter.mp hwx).2.symm, (Finset.mem_filter.mp hwy).2.symm⟩
    have hpos : 1 ≤ (commonNeighborFinset G x y).card :=
      Finset.card_pos.mpr ⟨w, hw_mem⟩
    have hle := card_commonNeighborFinset_le_one G hq hxy
    omega
  · left
    rcases Finset.mem_biUnion.mp hB with ⟨u, _, hu⟩
    rcases Finset.mem_image.mp hu with ⟨v, hv, huv⟩
    rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
    exact hv
/-! ## Section 2: Odd-Degree Supporting Line and Elimination of Non-Regular Degrees -/

/-- Exact supporting-line inequality for `parityCodegreeTerm` centered at `{2r, 2r + 1, 2r + 2}`,
with strict slack outside `{2r, 2r + 1, 2r + 2}`. -/
theorem parityCodegreeTerm_supporting_odd (r d : ℕ) :
    ((4 * r + 1) * d + (4 * r ^ 2 + 2 * r + 1) ≤
      parityCodegreeTerm d + (4 * r + 1) * (2 * r + 1)) ∧
    ((d < 2 * r ∨ 2 * r + 2 < d) →
      (4 * r + 1) * d + (4 * r ^ 2 + 2 * r + 1) + 1 ≤
        parityCodegreeTerm d + (4 * r + 1) * (2 * r + 1)) := by
  rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
  · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
    cases k with
    | zero =>
      have hp0 : parityCodegreeTerm (2 * 0) = 0 := rfl
      rw [hp0]
      have hid : (4 * r + 1) * (2 * r + 1) =
          ((4 * r + 1) * (2 * 0) + (4 * r ^ 2 + 2 * r + 1)) + (4 * r ^ 2 + 4 * r) := by ring
      constructor
      · omega
      · intro hlt
        have hr1 : 1 ≤ r := by omega
        have hpos : 1 ≤ 4 * r ^ 2 + 4 * r := by nlinarith
        omega
    | succ m =>
      have hp : parityCodegreeTerm (2 * (m + 1)) = (2 * m + 2) * (2 * m + 1) := by
        have hmod : (2 * (m + 1)) % 2 = 0 := by omega
        have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        dsimp [parityCodegreeTerm]
        rw [hmod, hsub]
        ring
      rw [hp]
      rcases lt_or_ge (m + 1) (r + 1) with hlt_r | hge_r
      · have hle : m + 1 ≤ r := by omega
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
        have hid : (2 * m + 2) * (2 * m + 1) + (4 * (m + 1 + t) + 1) * (2 * (m + 1 + t) + 1) =
            ((4 * (m + 1 + t) + 1) * (2 * (m + 1)) +
              (4 * (m + 1 + t) ^ 2 + 2 * (m + 1 + t) + 1)) + 4 * t * (t + 1) := by ring
        constructor
        · omega
        · intro hlt
          have ht1 : 1 ≤ t := by omega
          have hpos : 1 ≤ 4 * t * (t + 1) := by nlinarith
          omega
      · have hrm : r ≤ m := by omega
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrm
        have hid : (2 * (r + t) + 2) * (2 * (r + t) + 1) + (4 * r + 1) * (2 * r + 1) =
            ((4 * r + 1) * (2 * (r + t + 1)) + (4 * r ^ 2 + 2 * r + 1)) + 4 * t * (t + 1) := by
          ring
        constructor
        · omega
        · intro hlt
          have ht1 : 1 ≤ t := by omega
          have hpos : 1 ≤ 4 * t * (t + 1) := by nlinarith
          omega
  · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
    have hp : parityCodegreeTerm (2 * k + 1) = (2 * k + 1) * (2 * k) + 1 := by
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      dsimp [parityCodegreeTerm]
      rw [hmod]
    rw [hp]
    rcases Nat.le_or_ge k r with hle | hge
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
      have hid : ((2 * k + 1) * (2 * k) + 1) + (4 * (k + t) + 1) * (2 * (k + t) + 1) =
          ((4 * (k + t) + 1) * (2 * k + 1) + (4 * (k + t) ^ 2 + 2 * (k + t) + 1)) + 4 * t ^ 2 := by
        ring
      constructor
      · omega
      · intro hlt
        have ht1 : 1 ≤ t := by omega
        have hpos : 1 ≤ 4 * t ^ 2 := by nlinarith
        omega
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hge
      have hid : ((2 * (r + t) + 1) * (2 * (r + t)) + 1) + (4 * r + 1) * (2 * r + 1) =
          ((4 * r + 1) * (2 * (r + t) + 1) + (4 * r ^ 2 + 2 * r + 1)) + 4 * t ^ 2 := by ring
      constructor
      · omega
      · intro hlt
        have ht1 : 1 ≤ t := by omega
        have hpos : 1 ≤ 4 * t ^ 2 := by nlinarith
        omega

/-- On `N = 4r^2 + 2r + 2` vertices (`r ≥ 1`), any `C_4`-free graph `G` whose degree sum is at
least `N * (2r + 1)` achieves exact parity-codegree equality and is strictly `(2r + 1)`-regular. -/
theorem oddRegular_and_equality_of_degreeSum_ge {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (_hr : 1 ≤ r) (hV : Fintype.card V = 4 * r ^ 2 + 2 * r + 2)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hq : ¬ HasQuadrilateral G)
    (hdeg : (4 * r ^ 2 + 2 * r + 2) * (2 * r + 1) ≤ ∑ u : V, degreeOf G u) :
    (∑ u : V, parityCodegreeTerm (degreeOf G u) = sqSub (Fintype.card V)) ∧
      (∀ u : V, degreeOf G u = 2 * r + 1) := by
  let N := 4 * r ^ 2 + 2 * r + 2
  have hV_N : Fintype.card V = N := hV
  have hsqN : sqSub N = N * (4 * r ^ 2 + 2 * r + 1) := rfl
  have hterm_le : ∀ u ∈ (Finset.univ : Finset V),
      (4 * r + 1) * degreeOf G u + (4 * r ^ 2 + 2 * r + 1) ≤
        parityCodegreeTerm (degreeOf G u) + (4 * r + 1) * (2 * r + 1) :=
    fun u _ => (parityCodegreeTerm_supporting_odd r (degreeOf G u)).1
  have hsum_supp := Finset.sum_le_sum hterm_le
  have hsum_lhs :
      ∑ u ∈ (Finset.univ : Finset V), ((4 * r + 1) * degreeOf G u + (4 * r ^ 2 + 2 * r + 1)) =
        (4 * r + 1) * (∑ u : V, degreeOf G u) + N * (4 * r ^ 2 + 2 * r + 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hV_N,
      smul_eq_mul]
  have hsum_rhs :
      ∑ u ∈ (Finset.univ : Finset V),
          (parityCodegreeTerm (degreeOf G u) + (4 * r + 1) * (2 * r + 1)) =
        (∑ u : V, parityCodegreeTerm (degreeOf G u)) + N * ((4 * r + 1) * (2 * r + 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hV_N, smul_eq_mul]
  rw [hsum_lhs, hsum_rhs] at hsum_supp
  have hpar_le : ∑ u : V, parityCodegreeTerm (degreeOf G u) ≤ N * (4 * r ^ 2 + 2 * r + 1) := by
    have h1 := sum_parityCodegreeTerm_le_of_noQuadrilateral G hq
    rwa [hV_N, hsqN] at h1
  have hmul_deg : (4 * r + 1) * (N * (2 * r + 1)) ≤ (4 * r + 1) * ∑ u : V, degreeOf G u :=
    Nat.mul_le_mul_left (4 * r + 1) hdeg
  have hmul_comm : N * ((4 * r + 1) * (2 * r + 1)) = (4 * r + 1) * (N * (2 * r + 1)) := by ring
  have hpar_eq_N : ∑ u : V, parityCodegreeTerm (degreeOf G u) = N * (4 * r ^ 2 + 2 * r + 1) := by
    omega
  have hpar_eq : ∑ u : V, parityCodegreeTerm (degreeOf G u) = sqSub (Fintype.card V) := by
    rw [hV_N, hsqN, hpar_eq_N]
  have hdeg_eq : ∑ u : V, degreeOf G u = N * (2 * r + 1) := by
    have hprod_eq : (4 * r + 1) * ∑ u : V, degreeOf G u = (4 * r + 1) * (N * (2 * r + 1)) := by
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4 * r + 1) hprod_eq
  have hsum_supp_eq :
      ∑ u ∈ (Finset.univ : Finset V),
        ((4 * r + 1) * degreeOf G u + (4 * r ^ 2 + 2 * r + 1)) =
      ∑ u ∈ (Finset.univ : Finset V),
        (parityCodegreeTerm (degreeOf G u) + (4 * r + 1) * (2 * r + 1)) := by
    rw [hsum_lhs, hsum_rhs, hdeg_eq, hpar_eq_N, hmul_comm]
    ring
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_supp_eq
  have hdeg_range : ∀ u : V, 2 * r ≤ degreeOf G u ∧ degreeOf G u ≤ 2 * r + 2 := by
    intro u
    have hu_eq := hterm_eq u (Finset.mem_univ u)
    have hstrict := (parityCodegreeTerm_supporting_odd r (degreeOf G u)).2
    by_contra hnot
    have hout : degreeOf G u < 2 * r ∨ 2 * r + 2 < degreeOf G u := by omega
    have h1 := hstrict hout
    omega
  rcases parityCodegree_equality_rigidity G hq hpar_eq with ⟨hiso_card, hpair_cov⟩
  have hno_two_r : ∀ z : V, degreeOf G z ≠ 2 * r := by
    intro z hz
    have hiso_z_card : (isolatedNeighborFinset G z).card = 0 := by
      rw [hiso_card z, hz]
      omega
    have hiso_z_empty : isolatedNeighborFinset G z = ∅ :=
      Finset.card_eq_zero.mp hiso_z_card
    have hcov_sub : (Finset.univ : Finset V).erase z ⊆
        (neighborFinsetOf G z).biUnion (fun w => (neighborFinsetOf G w).erase z) := by
      intro y hy
      have hyz : z ≠ y := (Finset.mem_erase.mp hy).1.symm
      rcases hpair_cov z y hyz with hiso_y | hcomm_y
      · rw [hiso_z_empty] at hiso_y
        exact absurd hiso_y (Finset.notMem_empty y)
      · rcases Finset.card_pos.mp (by omega : 0 < (commonNeighborFinset G z y).card) with ⟨w, hw⟩
        rw [mem_commonNeighborFinset_iff] at hw
        refine Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw.1⟩
        · exact Finset.mem_erase.mpr ⟨hyz.symm,
            Finset.mem_filter.mpr ⟨Finset.mem_univ y, hw.2.symm⟩⟩
    have herase_univ : ((Finset.univ : Finset V).erase z).card = 4 * r ^ 2 + 2 * r + 1 := by
      have hc := Finset.card_erase_add_one (Finset.mem_univ z)
      rw [Finset.card_univ, hV] at hc
      omega
    have hbi_le : ((neighborFinsetOf G z).biUnion
        (fun w => (neighborFinsetOf G w).erase z)).card ≤
        ∑ w ∈ neighborFinsetOf G z, ((neighborFinsetOf G w).erase z).card :=
      Finset.card_biUnion_le
    have hsum_w_le : ∑ w ∈ neighborFinsetOf G z, ((neighborFinsetOf G w).erase z).card ≤
        ∑ _w ∈ neighborFinsetOf G z, (2 * r + 1) := by
      refine Finset.sum_le_sum (fun w hw => ?_)
      have hzw : z ∈ neighborFinsetOf G w :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hw).2.symm⟩
      have hc := Finset.card_erase_add_one hzw
      have hw_hi : degreeOf G w ≤ 2 * r + 2 := (hdeg_range w).2
      unfold degreeOf at hw_hi
      omega
    have hconst_w : (∑ _w ∈ neighborFinsetOf G z, (2 * r + 1)) = 4 * r ^ 2 + 2 * r := by
      rw [Finset.sum_const, smul_eq_mul]
      change degreeOf G z * (2 * r + 1) = 4 * r ^ 2 + 2 * r
      rw [hz]
      ring
    have hcard_le := Finset.card_le_card hcov_sub
    omega
  have hge_odd : ∀ u ∈ (Finset.univ : Finset V), 2 * r + 1 ≤ degreeOf G u := by
    intro u _
    have hlo := (hdeg_range u).1
    have hne := hno_two_r u
    omega
  have hsum_const : ∑ _u ∈ (Finset.univ : Finset V), (2 * r + 1) = ∑ u : V, degreeOf G u := by
    rw [Finset.sum_const, Finset.card_univ, hV_N, smul_eq_mul, hdeg_eq]
  have hall_odd := (Finset.sum_eq_sum_iff_of_le hge_odd).mp hsum_const
  exact ⟨hpar_eq, fun u => (hall_odd u (Finset.mem_univ u)).symm⟩

/-! ## Section 3: Cyclic Triangle-Divisibility Obstruction (`3 ∣ r`) -/

/-- Any `(2r + 1)`-regular `C_4`-free graph on `4r^2 + 2r + 2` vertices achieving parity-codegree
equality has `2r * (4r^2 + 2r + 2)` ordered triangles, forcing `3 ∣ r`. -/
theorem three_dvd_of_oddRegular_boundary {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hV : Fintype.card V = 4 * r ^ 2 + 2 * r + 2)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hq : ¬ HasQuadrilateral G)
    (heq : ∑ u : V, parityCodegreeTerm (degreeOf G u) = sqSub (Fintype.card V))
    (hreg : ∀ u : V, degreeOf G u = 2 * r + 1) :
    3 ∣ r := by
  classical
  rcases parityCodegree_equality_rigidity G hq heq with ⟨hiso_card, hpair_cov⟩
  let T : Finset (V × V × V) :=
    Finset.univ.filter (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1)
  have hdvdT : 3 ∣ T.card := by
    refine three_dvd_card_of_threeCycle T (fun t => (t.2.1, t.2.2, t.1)) ?_ ?_ ?_
    · intro ⟨u, v, w⟩ ht
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.2.1, ht.2.2, ht.1⟩
    · intro ⟨u, v, w⟩ _
      rfl
    · intro ⟨u, v, w⟩ ht hfix
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact G.ne_of_adj ht.1 (Prod.mk.inj hfix).1.symm
  have hT_eq : T = Finset.univ.biUnion (fun u : V =>
      ((neighborFinsetOf G u) \ (isolatedNeighborFinset G u)).biUnion (fun v =>
        (commonNeighborFinset G u v).image (fun w => (u, v, w)))) := by
    ext ⟨u, v, w⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_sdiff, Finset.mem_image, mem_commonNeighborFinset_iff, neighborFinsetOf,
      mem_isolatedNeighborFinset_iff]
    constructor
    · rintro ⟨huv, hvw, hwu⟩
      refine ⟨u, v, ⟨huv, fun ⟨_, hemp⟩ => ?_⟩, w, ⟨hwu.symm, hvw⟩, rfl⟩
      have hw_in : w ∈ commonNeighborFinset G u v := by
        rw [mem_commonNeighborFinset_iff]
        exact ⟨hwu.symm, hvw⟩
      rw [hemp] at hw_in
      exact Finset.notMem_empty w hw_in
    · rintro ⟨u', v', ⟨huv', _⟩, w', ⟨huw', hvw'⟩, htrip⟩
      rcases Prod.mk.inj htrip with ⟨rfl, hvw_eq⟩
      rcases Prod.mk.inj hvw_eq with ⟨rfl, rfl⟩
      exact ⟨huv', hvw', huw'.symm⟩
  have hT_card : T.card = (4 * r ^ 2 + 2 * r + 2) * (2 * r) := by
    rw [hT_eq, Finset.card_biUnion]
    · have hinner : ∀ u : V,
          (((neighborFinsetOf G u) \ (isolatedNeighborFinset G u)).biUnion (fun v =>
            (commonNeighborFinset G u v).image (fun w => (u, v, w)))).card = 2 * r := by
        intro u
        rw [Finset.card_biUnion]
        · have hcomm_one : ∀ v ∈ (neighborFinsetOf G u) \ (isolatedNeighborFinset G u),
              ((commonNeighborFinset G u v).image (fun w => (u, v, w))).card = 1 := by
            intro v hv
            rw [Finset.card_image_of_injective _
              (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)]
            rcases Finset.mem_sdiff.mp hv with ⟨hvN, hv_not_iso⟩
            have huv : u ≠ v := G.ne_of_adj (Finset.mem_filter.mp hvN).2
            rcases hpair_cov u v huv with hiso | hcard1
            · exact absurd hiso hv_not_iso
            · exact hcard1
          rw [Finset.sum_congr rfl hcomm_one, Finset.sum_const, smul_eq_mul, mul_one]
          have hsub_iso : isolatedNeighborFinset G u ⊆ neighborFinsetOf G u :=
            Finset.filter_subset _ _
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_iso]
          change degreeOf G u - (isolatedNeighborFinset G u).card = 2 * r
          rw [hiso_card u, hreg u]
          omega
        · intro v₁ _ v₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro t ht₁ ht₂
          rcases Finset.mem_image.mp ht₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp ht₂ with ⟨_, _, heq_t⟩
          exact hne (Prod.mk.inj (Prod.mk.inj heq_t).2).1.symm
      rw [Finset.sum_congr rfl (fun u _ => hinner u), Finset.sum_const, Finset.card_univ, hV,
        smul_eq_mul]
    · intro u₁ _ u₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂
      rcases Finset.mem_biUnion.mp ht₁ with ⟨_, _, hw₁⟩
      rcases Finset.mem_image.mp hw₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp ht₂ with ⟨_, _, hw₂⟩
      rcases Finset.mem_image.mp hw₂ with ⟨_, _, heq_t⟩
      exact hne (Prod.mk.inj heq_t).1.symm
  rw [hT_card] at hdvdT
  rcases hdvdT with ⟨c, hc⟩
  have hdiv : 3 * (r / 3) + r % 3 = r := Nat.div_add_mod r 3
  have hlt : r % 3 < 3 := Nat.mod_lt r (by decide)
  obtain ⟨q, hq_eq⟩ : ∃ q, r = 3 * q + r % 3 := ⟨r / 3, hdiv.symm⟩
  have hrem_cases : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hrem_cases with h0 | h1 | h2
  · exact ⟨q, by omega⟩
  · exfalso
    have hr_eq : r = 3 * q + 1 := by omega
    rw [hr_eq] at hc
    have hmod_lhs : ((4 * (3 * q + 1) ^ 2 + 2 * (3 * q + 1) + 2) * (2 * (3 * q + 1))) =
        3 * (72 * q ^ 3 + 84 * q ^ 2 + 36 * q + 5) + 1 := by ring
    omega
  · exfalso
    have hr_eq : r = 3 * q + 2 := by omega
    rw [hr_eq] at hc
    have hmod_lhs : ((4 * (3 * q + 2) ^ 2 + 2 * (3 * q + 2) + 2) * (2 * (3 * q + 2))) =
        3 * (72 * q ^ 3 + 156 * q ^ 2 + 116 * q + 29) + 1 := by ring
    omega

/-- Pure-combinatorial odd-regular boundary Turán bound when `¬ (3 ∣ r)`:
`ex(4r^2 + 2r + 2, C_4) ≤ (2r + 1)(2r^2 + r + 1) - 1`. -/
theorem turanQuadrilateralBound_oddRegularBoundary_of_not_three_dvd {r : ℕ}
    (hr : 1 ≤ r) (hnot3 : ¬ (3 ∣ r)) :
    TuranQuadrilateralBound (4 * r ^ 2 + 2 * r + 2) ((2 * r + 1) * (2 * r ^ 2 + r + 1) - 1) := by
  intro V _ _ hV G _ hq
  by_contra hgt
  have hpos_prod : 1 ≤ (2 * r + 1) * (2 * r ^ 2 + r + 1) := by nlinarith
  have htwo_B : 2 * ((2 * r + 1) * (2 * r ^ 2 + r + 1) - 1) + 2 =
      (4 * r ^ 2 + 2 * r + 2) * (2 * r + 1) := by
    have h1 : 2 * ((2 * r + 1) * (2 * r ^ 2 + r + 1) - 1) + 2 =
        2 * ((2 * r + 1) * (2 * r ^ 2 + r + 1)) := by omega
    rw [h1]
    ring
  have heven := even_sum_degreeOf G
  rcases heven with ⟨e, he⟩
  have hdeg_ge : (4 * r ^ 2 + 2 * r + 2) * (2 * r + 1) ≤ ∑ u : V, degreeOf G u := by omega
  rcases oddRegular_and_equality_of_degreeSum_ge hr hV G hq hdeg_ge with ⟨heq, hreg⟩
  exact hnot3 (three_dvd_of_oddRegular_boundary hV G hq heq hreg)
/-! ## Section 4: Spectral Involution Trace Obstruction (`4 ∣ r ∧ IsSquare (2 * r + 1)`) -/

/-- If `n * a^2 = b^2` in `ℕ` with `a ≠ 0`, then `n` is a perfect square. -/
theorem isSquare_of_mul_sq_eq_sq {n a b : ℕ} (ha : a ≠ 0) (heq : n * (a * a) = b * b) :
    IsSquare n := by
  let g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
  let a' := a / g
  let b' := b / g
  have ha_eq : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb_eq : g * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hscaled : (n * (a' * a')) * (g * g) = (b' * b') * (g * g) := by
    calc (n * (a' * a')) * (g * g)
        = n * ((g * a') * (g * a')) := by ring
      _ = n * (a * a) := by rw [ha_eq]
      _ = b * b := heq
      _ = (g * b') * (g * b') := by rw [hb_eq]
      _ = (b' * b') * (g * g) := by ring
  have hred : n * (a' * a') = b' * b' :=
    Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hg_pos hg_pos) hscaled
  have hdvd : a' * a' ∣ b' * b' := ⟨n, by rw [← hred, mul_comm]⟩
  have hcop_sq : Nat.Coprime (a' * a') (b' * b') :=
    (hcop.mul_left hcop).mul_right (hcop.mul_left hcop)
  have ha'_sq_one : a' * a' = 1 := (Nat.gcd_eq_left hdvd).symm.trans hcop_sq
  rw [ha'_sq_one, mul_one] at hred
  exact ⟨b', hred⟩

/-- Two consecutive positive odd integers `2r - 1` and `2r + 1` (`r ≥ 1`) cannot both be squares. -/
theorem not_isSquare_both_consecutive_odd {r : ℕ} (hr : 1 ≤ r)
    (h1 : IsSquare (2 * r - 1)) (h2 : IsSquare (2 * r + 1)) : False := by
  rcases h1 with ⟨t, ht⟩
  rcases h2 with ⟨s, hs⟩
  rcases Nat.le_or_ge s t with hle | hge
  · have hmul : s * s ≤ t * t := Nat.mul_le_mul hle hle
    omega
  · by_cases hst : s = t
    · subst hst
      omega
    · have hts1 : t + 1 ≤ s := by omega
      cases t with
      | zero =>
        simp only [Nat.mul_zero] at ht
        omega
      | succ t' =>
        have hdiff : s * s = (t' + 1) * (t' + 1) + 2 := by omega
        have hmul : (t' + 1 + 1) * (t' + 1 + 1) ≤ s * s := Nat.mul_le_mul hts1 hts1
        nlinarith

private theorem real_conj_diagonal_trace {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.unitaryGroup V ℝ) (f : V → ℝ) :
    (Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U (Matrix.diagonal f)).trace = ∑ i : V, f i := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, Matrix.trace_diagonal]

private theorem centered_adjacency_trace_and_roots {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hV : Fintype.card V = 4 * r ^ 2 + 2 * r + 2)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hq : ¬ HasQuadrilateral G)
    (heq : ∑ u : V, parityCodegreeTerm (degreeOf G u) = sqSub (Fintype.card V))
    (hreg : ∀ u : V, degreeOf G u = 2 * r + 1) :
    ∃ μ : V → ℝ,
      (∀ i : V, μ i * ((μ i * μ i - (2 * (r : ℝ) - 1)) * (μ i * μ i - (2 * (r : ℝ) + 1))) = 0) ∧
      (∑ i : V, μ i = -(2 * (r : ℝ) + 1)) := by
  classical
  rcases parityCodegree_equality_rigidity G hq heq with ⟨hiso_card, hpair_cov⟩
  have hiso_one : ∀ u : V, (isolatedNeighborFinset G u).card = 1 := by
    intro u
    rw [hiso_card u, hreg u]
    omega
  let π (u : V) : V := Classical.choose (Finset.card_eq_one.mp (hiso_one u))
  have hπ_set : ∀ u : V, isolatedNeighborFinset G u = {π u} :=
    fun u => Classical.choose_spec (Finset.card_eq_one.mp (hiso_one u))
  have hπ_mem_iff : ∀ u v : V, v ∈ isolatedNeighborFinset G u ↔ v = π u := by
    intro u v
    rw [hπ_set u, Finset.mem_singleton]
  have hπ_adj : ∀ u : V, G.Adj u (π u) := by
    intro u
    have hmem : π u ∈ isolatedNeighborFinset G u := (hπ_mem_iff u (π u)).mpr rfl
    exact ((mem_isolatedNeighborFinset_iff G u (π u)).mp hmem).1
  have hπ_ne : ∀ u : V, π u ≠ u := fun u => (G.ne_of_adj (hπ_adj u)).symm
  have hπ_empty : ∀ u : V, commonNeighborFinset G u (π u) = ∅ := by
    intro u
    have hmem : π u ∈ isolatedNeighborFinset G u := (hπ_mem_iff u (π u)).mpr rfl
    exact ((mem_isolatedNeighborFinset_iff G u (π u)).mp hmem).2
  have hπ_inv : ∀ u : V, π (π u) = u := by
    intro u
    have hmem : π u ∈ isolatedNeighborFinset G u := (hπ_mem_iff u (π u)).mpr rfl
    have hsym := (isolatedNeighborFinset_symm G).mp hmem
    exact ((hπ_mem_iff (π u) u).mp hsym).symm
  let N : ℕ := 4 * r ^ 2 + 2 * r + 2
  have hV_N : Fintype.card V = N := hV
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [N]; omega)
  let A : Matrix V V ℝ := Matrix.of (fun x y => if G.Adj x y then 1 else 0)
  let J : Matrix V V ℝ := Matrix.of (fun _ _ => 1)
  let P : Matrix V V ℝ := Matrix.of (fun x y => if y = π x then 1 else 0)
  let E₀ : Matrix V V ℝ := (N : ℝ)⁻¹ • J
  let A_perp : Matrix V V ℝ := A - (2 * (r : ℝ) + 1) • E₀
  have hAA : A * A = J + (2 * (r : ℝ)) • (1 : Matrix V V ℝ) - P := by
    ext x y
    simp only [Matrix.mul_apply, A, J, P, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    have hterm : ∀ w : V,
        (if G.Adj x w then (1 : ℝ) else 0) * (if G.Adj w y then (1 : ℝ) else 0) =
          if w ∈ commonNeighborFinset G x y then (1 : ℝ) else 0 := by
      intro w
      have hmem_iff := mem_commonNeighborFinset_iff G x y w
      by_cases hxw : G.Adj x w
      · by_cases hwy : G.Adj w y
        · have hw_in : w ∈ commonNeighborFinset G x y := hmem_iff.mpr ⟨hxw, hwy.symm⟩
          simp [hxw, hwy, hw_in]
        · have hw_out : w ∉ commonNeighborFinset G x y := fun h => hwy (hmem_iff.mp h).2.symm
          simp [hxw, hwy, hw_out]
      · have hw_out : w ∉ commonNeighborFinset G x y := fun h => hxw (hmem_iff.mp h).1
        simp [hxw, hw_out]
    simp_rw [hterm]
    have hsum_card : (∑ w : V, if w ∈ commonNeighborFinset G x y then (1 : ℝ) else 0) =
        ((commonNeighborFinset G x y).card : ℝ) := by
      rw [← Finset.sum_filter]
      have hfil : Finset.univ.filter (fun w => w ∈ commonNeighborFinset G x y) =
          commonNeighborFinset G x y := by
        ext w; simp
      rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_card]
    by_cases hxy : x = y
    · subst hxy
      have hself : commonNeighborFinset G x x = neighborFinsetOf G x := Finset.inter_self _
      have hnotπ : ¬ (x = π x) := (hπ_ne x).symm
      rw [hself]
      change (degreeOf G x : ℝ) = _
      rw [hreg x]
      simp [hnotπ]
      ring
    · by_cases hyπ : y = π x
      · subst hyπ
        rw [hπ_empty x]
        simp [hxy]
      · rcases hpair_cov x y hxy with hiso | hcard1
        · exact absurd ((hπ_mem_iff x y).mp hiso) hyπ
        · rw [hcard1]
          simp [hxy, hyπ]
  have hPP : P * P = 1 := by
    ext x y
    simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ w : V,
        (if w = π x then (1 : ℝ) else 0) * (if y = π w then (1 : ℝ) else 0) =
          if w = π x then (if y = x then (1 : ℝ) else 0) else 0 := by
      intro w
      by_cases hw : w = π x
      · subst hw
        rw [hπ_inv x]
        simp
      · simp [hw]
    simp_rw [hterm]
    simp [eq_comm]
  have hJJ : J * J = (N : ℝ) • J := by
    ext x y
    simp [Matrix.mul_apply, J, hV_N]
  have hAJ : A * J = (2 * (r : ℝ) + 1) • J := by
    ext x y
    simp only [Matrix.mul_apply, A, J, Matrix.smul_apply, Matrix.of_apply, mul_one, smul_eq_mul]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    change (degreeOf G x : ℝ) = _
    rw [hreg x]
    push_cast
    ring
  have hJA : J * A = (2 * (r : ℝ) + 1) • J := by
    ext x y
    simp only [Matrix.mul_apply, A, J, Matrix.smul_apply, Matrix.of_apply, one_mul, smul_eq_mul]
    have hterm : ∀ w : V, (if G.Adj w y then (1 : ℝ) else 0) =
        if G.Adj y w then (1 : ℝ) else 0 := by
      intro w
      by_cases hwy : G.Adj w y
      · have hyw : G.Adj y w := hwy.symm
        simp [hwy, hyw]
      · have hyw : ¬ G.Adj y w := fun h => hwy h.symm
        simp [hwy, hyw]
    simp_rw [hterm, ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    change (degreeOf G y : ℝ) = _
    rw [hreg y]
    push_cast
    ring
  have hPJ : P * J = J := by
    ext x y
    simp [Matrix.mul_apply, P, J]
  have hJP : J * P = J := by
    ext x y
    simp only [Matrix.mul_apply, P, J, Matrix.of_apply, one_mul]
    have hiff : ∀ w : V, (y = π w) ↔ (w = π y) := by
      intro w
      exact ⟨fun h => by rw [h, hπ_inv w], fun h => by rw [h, hπ_inv y]⟩
    simp_rw [hiff]
    simp
  have hE₀E₀ : E₀ * E₀ = E₀ := by
    dsimp [E₀]
    rw [Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul, smul_smul]
    congr 1
    field_simp [hN_ne]
  have hAE₀ : A * E₀ = (2 * (r : ℝ) + 1) • E₀ := by
    dsimp [E₀]
    rw [Matrix.mul_smul, hAJ, smul_comm]
  have hE₀A : E₀ * A = (2 * (r : ℝ) + 1) • E₀ := by
    dsimp [E₀]
    rw [Matrix.smul_mul, hJA, smul_comm]
  have hPE₀ : P * E₀ = E₀ := by
    dsimp [E₀]
    rw [Matrix.mul_smul, hPJ]
  have hE₀P : E₀ * P = E₀ := by
    dsimp [E₀]
    rw [Matrix.smul_mul, hJP]
  have hAperpE₀ : A_perp * E₀ = 0 := by
    change (A - (2 * (r : ℝ) + 1) • E₀) * E₀ = 0
    rw [Matrix.sub_mul, Matrix.smul_mul, hAE₀, hE₀E₀, sub_self]
  have hE₀Aperp : E₀ * A_perp = 0 := by
    change E₀ * (A - (2 * (r : ℝ) + 1) • E₀) = 0
    rw [Matrix.mul_sub, Matrix.mul_smul, hE₀A, hE₀E₀, sub_self]
  have hAperp_sq_raw : A_perp * A_perp = A * A - ((2 * (r : ℝ) + 1) ^ 2) • E₀ := by
    change (A - (2 * (r : ℝ) + 1) • E₀) * (A - (2 * (r : ℝ) + 1) • E₀) = _
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      hAE₀, hE₀A, hE₀E₀, smul_smul]
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hJ_eq_E₀ : J = (N : ℝ) • E₀ := by
    dsimp [E₀]
    rw [smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
  have hN_cast : (N : ℝ) = 4 * (r : ℝ) ^ 2 + 2 * (r : ℝ) + 2 := by
    dsimp [N]
    push_cast
    ring
  have hP_sub_E₀ : P - E₀ = (2 * (r : ℝ)) • (1 - E₀) - A_perp * A_perp := by
    rw [hAperp_sq_raw, hAA, hJ_eq_E₀, hN_cast]
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hP_sub_sq : (P - E₀) * (P - E₀) = 1 - E₀ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, hPP, hPE₀, hE₀P, hE₀E₀]
    ext x y
    simp only [Matrix.sub_apply]
    ring
  let X : Matrix V V ℝ := A_perp * A_perp
  have hE₀X : E₀ * X = 0 := by
    dsimp [X]
    rw [← Matrix.mul_assoc, hE₀Aperp, Matrix.zero_mul]
  have hXE₀ : X * E₀ = 0 := by
    dsimp [X]
    rw [Matrix.mul_assoc, hAperpE₀, Matrix.mul_zero]
  have hProj_sq : (1 - E₀) * (1 - E₀) = 1 - E₀ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hE₀E₀]
    ext x y
    simp only [Matrix.sub_apply]
    ring
  have hProj_X : (1 - E₀) * X = X := by
    rw [Matrix.sub_mul, Matrix.one_mul, hE₀X, sub_zero]
  have hX_Proj : X * (1 - E₀) = X := by
    rw [Matrix.mul_sub, Matrix.mul_one, hXE₀, sub_zero]
  have hquartic_proj :
      (X - (2 * (r : ℝ) - 1) • (1 : Matrix V V ℝ)) *
        (X - (2 * (r : ℝ) + 1) • (1 : Matrix V V ℝ)) =
      (4 * (r : ℝ) ^ 2 - 1) • E₀ := by
    have hsq_eq : ((2 * (r : ℝ)) • (1 - E₀) - X) * ((2 * (r : ℝ)) • (1 - E₀) - X) = 1 - E₀ := by
      rw [← hP_sub_E₀]
      exact hP_sub_sq
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hE₀E₀, hE₀X, hXE₀, sub_self, sub_zero, smul_zero] at hsq_eq ⊢
    ext x y
    have hxy := congrFun (congrFun hsq_eq x) y
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy ⊢
    have hXX : (X * X) x y =
        (1 : Matrix V V ℝ) x y - E₀ x y + 4 * (r : ℝ) * X x y -
          4 * (r : ℝ) ^ 2 * ((1 : Matrix V V ℝ) x y - E₀ x y) := by
      linarith
    rw [hXX]
    ring
  have hquintic_zero :
      A_perp * ((X - (2 * (r : ℝ) - 1) • (1 : Matrix V V ℝ)) *
        (X - (2 * (r : ℝ) + 1) • (1 : Matrix V V ℝ))) = 0 := by
    rw [hquartic_proj, Matrix.mul_smul, hAperpE₀, smul_zero]
  have hHerm : A_perp.IsHermitian := by
    ext x y
    simp only [A_perp, E₀, A, J, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.of_apply, star_trivial]
    by_cases hxy : G.Adj y x
    · have hxy' : G.Adj x y := hxy.symm
      simp [hxy, hxy']
    · have hxy' : ¬ G.Adj x y := fun h => hxy h.symm
      simp [hxy, hxy']
  let μ : V → ℝ := hHerm.eigenvalues
  let U := hHerm.eigenvectorUnitary
  let Φ := Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U
  let D : Matrix V V ℝ := Matrix.diagonal μ
  have hspec : A_perp = Φ D := by
    have hst := hHerm.spectral_theorem
    have hdiag_eq : Matrix.diagonal (RCLike.ofReal ∘ μ) = D := by
      ext i j
      by_cases hij : i = j <;> simp [D, hij]
    simpa [Φ, U, hdiag_eq] using hst
  have hdiag_mul : ∀ f g : V → ℝ,
      Matrix.diagonal f * Matrix.diagonal g = Matrix.diagonal (fun i => f i * g i) := by
    intro f g
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro w _ hwi
        simp [hwi.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · have h0 : (if i = j then f i * g i else (0 : ℝ)) = 0 := by simp [hij]
      rw [h0]
      refine Finset.sum_eq_zero (fun w _ => ?_)
      by_cases hiw : i = w
      · subst hiw
        simp [hij]
      · simp [hiw]
  have hdiag_sub : ∀ (f : V → ℝ) (c : ℝ),
      Matrix.diagonal f - c • (1 : Matrix V V ℝ) = Matrix.diagonal (fun i => f i - c) := by
    intro f c
    ext i j
    by_cases hij : i = j <;> simp [hij]
  let a : ℝ := 2 * (r : ℝ) - 1
  let b : ℝ := 2 * (r : ℝ) + 1
  have hX_Φ : X = Φ (Matrix.diagonal (fun i => μ i * μ i)) := by
    dsimp [X]
    rw [hspec, ← map_mul, hdiag_mul]
  have hQuart_Φ :
      (X - a • (1 : Matrix V V ℝ)) * (X - b • (1 : Matrix V V ℝ)) =
        Φ (Matrix.diagonal (fun i => (μ i * μ i - a) * (μ i * μ i - b))) := by
    rw [hX_Φ, ← map_one Φ, ← map_smul, ← map_smul, ← map_sub, ← map_sub, ← map_mul,
      hdiag_sub, hdiag_sub, hdiag_mul]
  have hQuint_Φ :
      A_perp * ((X - a • (1 : Matrix V V ℝ)) * (X - b • (1 : Matrix V V ℝ))) =
        Φ (Matrix.diagonal (fun i => μ i * ((μ i * μ i - a) * (μ i * μ i - b)))) := by
    rw [hQuart_Φ, hspec, ← map_mul, hdiag_mul]
  have hμ_root : ∀ i : V, μ i * ((μ i * μ i - a) * (μ i * μ i - b)) = 0 := by
    have hzero_Φ : Φ (Matrix.diagonal (fun i => μ i * ((μ i * μ i - a) * (μ i * μ i - b)))) =
        Φ 0 := by
      rw [← hQuint_Φ, map_zero]
      exact hquintic_zero
    have hdiag_zero := Φ.injective hzero_Φ
    intro i
    have hii := congrFun (congrFun hdiag_zero i) i
    simpa [Matrix.diagonal_apply] using hii
  have hJ_tr : J.trace = (N : ℝ) := by
    simp [Matrix.trace, J, hV_N]
  have hE₀_tr : E₀.trace = 1 := by
    dsimp [E₀]
    rw [Matrix.trace_smul, hJ_tr, smul_eq_mul, inv_mul_cancel₀ hN_ne]
  have hA_tr : A.trace = 0 := by
    simp [Matrix.trace, A]
  have htr_one : ∑ i : V, μ i = -b := by
    have h1 : A_perp.trace = ∑ i : V, μ i := by
      rw [hspec]
      exact real_conj_diagonal_trace U μ
    have h2 : A_perp.trace = -b := by
      change (A - b • E₀).trace = -b
      rw [Matrix.trace_sub, Matrix.trace_smul, hA_tr, hE₀_tr, smul_eq_mul]
      ring
    linarith
  exact ⟨μ, hμ_root, htr_one⟩

private theorem exists_int_trace_combination_of_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 1 ≤ r) (μ : V → ℝ)
    (hμ_root : ∀ i : V,
      μ i * ((μ i * μ i - (2 * (r : ℝ) - 1)) * (μ i * μ i - (2 * (r : ℝ) + 1))) = 0)
    (htr_one : ∑ i : V, μ i = -(2 * (r : ℝ) + 1)) :
    ∃ c₁ c₂ : ℤ,
      (c₁ : ℝ) * Real.sqrt (2 * (r : ℝ) - 1) + (c₂ : ℝ) * Real.sqrt (2 * (r : ℝ) + 1) =
        -(2 * (r : ℝ) + 1) := by
  classical
  let a : ℝ := 2 * (r : ℝ) - 1
  let b : ℝ := 2 * (r : ℝ) + 1
  have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have ha_nonneg : 0 ≤ a := by dsimp [a]; linarith
  have hb_nonneg : 0 ≤ b := by dsimp [b]; linarith
  let sa : ℝ := Real.sqrt a
  let sb : ℝ := Real.sqrt b
  have hsa_sq : sa * sa = a := Real.mul_self_sqrt ha_nonneg
  have hsb_sq : sb * sb = b := Real.mul_self_sqrt hb_nonneg
  have hsum_split_pred : ∀ (S : Finset V) (P_pred : V → Prop) [DecidablePred P_pred] (f : V → ℝ),
      (∑ i ∈ S.filter P_pred, f i) + (∑ i ∈ S.filter (fun i => ¬ P_pred i), f i) =
        ∑ i ∈ S, f i := by
    intro S P_pred _ f
    rw [← Finset.sum_union]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left,
        fun hi => if hP : P_pred i then Or.inl ⟨hi, hP⟩ else Or.inr ⟨hi, hP⟩⟩
    · rw [Finset.disjoint_left]
      intro i h₁ h₂
      exact (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
  let S0 : Finset V := Finset.univ.filter (fun i => μ i = 0)
  let Snz : Finset V := Finset.univ.filter (fun i => ¬ μ i = 0)
  let Sa : Finset V := Snz.filter (fun i => μ i * μ i = a)
  let Sb : Finset V := Snz.filter (fun i => ¬ μ i * μ i = a)
  have hSb_val : ∀ i ∈ Sb, μ i * μ i = b := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_nz, hnot_a⟩
    have hnz : μ i ≠ 0 := (Finset.mem_filter.mp hi_nz).2
    have hprod : (μ i * μ i - a) * (μ i * μ i - b) = 0 :=
      (mul_eq_zero.mp (hμ_root i)).resolve_left hnz
    rcases mul_eq_zero.mp hprod with ha0 | hb0
    · exact absurd (sub_eq_zero.mp ha0) hnot_a
    · exact sub_eq_zero.mp hb0
  let Sa_pos : Finset V := Sa.filter (fun i => μ i = sa)
  let Sa_neg : Finset V := Sa.filter (fun i => ¬ μ i = sa)
  let Sb_pos : Finset V := Sb.filter (fun i => μ i = sb)
  let Sb_neg : Finset V := Sb.filter (fun i => ¬ μ i = sb)
  have hSa_neg_val : ∀ i ∈ Sa_neg, μ i = -sa := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_a, hnot_sa⟩
    have hsq_i : μ i * μ i = sa * sa := by rw [(Finset.mem_filter.mp hi_a).2, hsa_sq]
    have hfac : (μ i - sa) * (μ i + sa) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hnot_sa
    · linarith
  have hSb_neg_val : ∀ i ∈ Sb_neg, μ i = -sb := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_b, hnot_sb⟩
    have hsq_i : μ i * μ i = sb * sb := by rw [hSb_val i hi_b, hsb_sq]
    have hfac : (μ i - sb) * (μ i + sb) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hnot_sb
    · linarith
  refine ⟨(Sa_pos.card : ℤ) - (Sa_neg.card : ℤ), (Sb_pos.card : ℤ) - (Sb_neg.card : ℤ), ?_⟩
  have hsp0 := hsum_split_pred Finset.univ (fun i => μ i = 0) μ
  change (∑ i ∈ S0, μ i) + (∑ i ∈ Snz, μ i) = _ at hsp0
  have h0_sum : ∑ i ∈ S0, μ i = 0 :=
    Finset.sum_eq_zero (fun i hi => (Finset.mem_filter.mp hi).2)
  have hsp1 := hsum_split_pred Snz (fun i => μ i * μ i = a) μ
  change (∑ i ∈ Sa, μ i) + (∑ i ∈ Sb, μ i) = _ at hsp1
  have hsp_a := hsum_split_pred Sa (fun i => μ i = sa) μ
  change (∑ i ∈ Sa_pos, μ i) + (∑ i ∈ Sa_neg, μ i) = _ at hsp_a
  have hsp_b := hsum_split_pred Sb (fun i => μ i = sb) μ
  change (∑ i ∈ Sb_pos, μ i) + (∑ i ∈ Sb_neg, μ i) = _ at hsp_b
  have h1 : ∑ i ∈ Sa_pos, μ i = (Sa_pos.card : ℝ) * sa := by
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const,
      nsmul_eq_mul]
  have h2 : ∑ i ∈ Sa_neg, μ i = (Sa_neg.card : ℝ) * (-sa) := by
    rw [Finset.sum_congr rfl hSa_neg_val, Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ i ∈ Sb_pos, μ i = (Sb_pos.card : ℝ) * sb := by
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const,
      nsmul_eq_mul]
  have h4 : ∑ i ∈ Sb_neg, μ i = (Sb_neg.card : ℝ) * (-sb) := by
    rw [Finset.sum_congr rfl hSb_neg_val, Finset.sum_const, nsmul_eq_mul]
  push_cast
  change ((Sa_pos.card : ℝ) - (Sa_neg.card : ℝ)) * sa +
      ((Sb_pos.card : ℝ) - (Sb_neg.card : ℝ)) * sb = -b
  have htr_b : ∑ i : V, μ i = -b := htr_one
  linarith

private theorem four_dvd_and_isSquare_of_int_trace_combination {r : ℕ}
    (hr : 1 ≤ r) (hr3 : 3 ∣ r) (c₁ c₂ : ℤ)
    (htrace_lin :
      (c₁ : ℝ) * Real.sqrt (2 * (r : ℝ) - 1) + (c₂ : ℝ) * Real.sqrt (2 * (r : ℝ) + 1) =
        -(2 * (r : ℝ) + 1)) :
    4 ∣ r ∧ IsSquare (2 * r + 1) := by
  let a : ℝ := 2 * (r : ℝ) - 1
  let b : ℝ := 2 * (r : ℝ) + 1
  let sa : ℝ := Real.sqrt a
  let sb : ℝ := Real.sqrt b
  have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have ha_nonneg : 0 ≤ a := by dsimp [a]; linarith
  have hb_nonneg : 0 ≤ b := by dsimp [b]; linarith
  have hsa_sq : sa * sa = a := Real.mul_self_sqrt ha_nonneg
  have hsb_sq : sb * sb = b := Real.mul_self_sqrt hb_nonneg
  have htr_eq : (c₁ : ℝ) * sa + (c₂ : ℝ) * sb = -b := htrace_lin
  have hisSq_of_lin : ∀ (m : ℕ) (sm : ℝ) (u v : ℤ),
      sm * sm = (m : ℝ) → u ≠ 0 → (u : ℝ) * sm = (v : ℝ) → IsSquare m := by
    intro m sm u v hsm hu huv
    have hsq_real : (m : ℝ) * ((u : ℝ) * (u : ℝ)) = (v : ℝ) * (v : ℝ) := by
      calc (m : ℝ) * ((u : ℝ) * (u : ℝ))
          = ((u : ℝ) * sm) * ((u : ℝ) * sm) := by rw [← hsm]; ring
        _ = (v : ℝ) * (v : ℝ) := by rw [huv]
    have hsq_int : (m : ℤ) * (u * u) = v * v := by exact_mod_cast hsq_real
    have hsq_nat : m * (u.natAbs * u.natAbs) = v.natAbs * v.natAbs := by
      apply (Nat.cast_injective (R := ℤ))
      rw [Nat.cast_mul, Int.natAbs_mul_self, Int.natAbs_mul_self]
      exact hsq_int
    exact isSquare_of_mul_sq_eq_sq (Int.natAbs_ne_zero.mpr hu) hsq_nat
  have ha_nat_cast : ((2 * r - 1 : ℕ) : ℝ) = a := by
    dsimp [a]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    push_cast
    rfl
  have hb_nat_cast : ((2 * r + 1 : ℕ) : ℝ) = b := by
    dsimp [b]
    push_cast
    rfl
  have hc₁_zero : c₁ = 0 := by
    by_contra hc₁_ne
    have hisSq_a : IsSquare (2 * r - 1) := by
      let p₁ : ℤ := 2 * (2 * (r : ℤ) + 1) * c₁
      let q₁ : ℤ := c₂ * c₂ * (2 * (r : ℤ) + 1) - (2 * (r : ℤ) + 1) * (2 * (r : ℤ) + 1) -
        c₁ * c₁ * (2 * (r : ℤ) - 1)
      have hp₁_ne : p₁ ≠ 0 :=
        mul_ne_zero (by omega : (2 * (2 * (r : ℤ) + 1) : ℤ) ≠ 0) hc₁_ne
      have hiso_sb : ((c₂ : ℝ) * sb) * ((c₂ : ℝ) * sb) =
          (-b - (c₁ : ℝ) * sa) * (-b - (c₁ : ℝ) * sa) := by
        have hsub : (c₂ : ℝ) * sb = -b - (c₁ : ℝ) * sa := by linarith
        rw [hsub]
      have hlin_p₁ : (p₁ : ℝ) * sa = (q₁ : ℝ) := by
        have h1 : (c₂ : ℝ) * (c₂ : ℝ) * (sb * sb) =
            b * b + (c₁ : ℝ) * (c₁ : ℝ) * (sa * sa) + 2 * b * (c₁ : ℝ) * sa := by
          linarith
        rw [hsa_sq, hsb_sq] at h1
        dsimp [p₁, q₁, a, b] at h1 ⊢
        push_cast
        linarith
      exact hisSq_of_lin (2 * r - 1) sa p₁ q₁ (by rw [hsa_sq, ha_nat_cast]) hp₁_ne hlin_p₁
    by_cases hc₂_z : c₂ = 0
    · have h0 : (c₁ : ℝ) * sa = -b := by
        have htr0 := htr_eq
        simp only [hc₂_z, Int.cast_zero, zero_mul, add_zero] at htr0
        exact htr0
      have hsq_real : a * ((c₁ : ℝ) * (c₁ : ℝ)) = b * b := by
        calc a * ((c₁ : ℝ) * (c₁ : ℝ))
            = ((c₁ : ℝ) * sa) * ((c₁ : ℝ) * sa) := by rw [← hsa_sq]; ring
          _ = (-b) * (-b) := by rw [h0]
          _ = b * b := by ring
      have hsq_nat : (2 * r - 1) * (c₁.natAbs * c₁.natAbs) = (2 * r + 1) * (2 * r + 1) := by
        rw [← ha_nat_cast, ← hb_nat_cast] at hsq_real
        have hsq_int : ((2 * r - 1 : ℕ) : ℤ) * (c₁ * c₁) =
            ((2 * r + 1 : ℕ) : ℤ) * ((2 * r + 1 : ℕ) : ℤ) := by exact_mod_cast hsq_real
        apply (Nat.cast_injective (R := ℤ))
        rw [Nat.cast_mul, Int.natAbs_mul_self, Nat.cast_mul]
        exact hsq_int
      rcases hr3 with ⟨q, rfl⟩
      have hq1 : 1 ≤ q := by omega
      have hmod4 : (2 * (3 * q) + 1) * (2 * (3 * q) + 1) =
          (2 * (3 * q) - 1) * (6 * q + 3) + 4 := by
        obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
        have hsub : 2 * (3 * (m + 1)) - 1 = 6 * m + 5 := by omega
        rw [hsub]
        ring
      have hdvd4 : (2 * (3 * q) - 1) ∣ 4 := by
        refine ⟨c₁.natAbs * c₁.natAbs - (6 * q + 3), ?_⟩
        have hge : 6 * q + 3 ≤ c₁.natAbs * c₁.natAbs := by
          by_contra hlt
          have hle_c : c₁.natAbs * c₁.natAbs ≤ 6 * q + 2 := by omega
          have hmul_le := Nat.mul_le_mul_left (2 * (3 * q) - 1) hle_c
          have hstep_mul : (2 * (3 * q) - 1) * (6 * q + 3) =
              (2 * (3 * q) - 1) * (6 * q + 2) + (2 * (3 * q) - 1) := by ring
          omega
        rw [Nat.mul_sub_left_distrib]
        omega
      have hle4 : 2 * (3 * q) - 1 ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
      omega
    · have hisSq_b : IsSquare (2 * r + 1) := by
        let p₂ : ℤ := 2 * (2 * (r : ℤ) + 1) * c₂
        let q₂ : ℤ := c₁ * c₁ * (2 * (r : ℤ) - 1) - (2 * (r : ℤ) + 1) * (2 * (r : ℤ) + 1) -
          c₂ * c₂ * (2 * (r : ℤ) + 1)
        have hp₂_ne : p₂ ≠ 0 :=
          mul_ne_zero (by omega : (2 * (2 * (r : ℤ) + 1) : ℤ) ≠ 0) hc₂_z
        have hiso_sa : ((c₁ : ℝ) * sa) * ((c₁ : ℝ) * sa) =
            (-b - (c₂ : ℝ) * sb) * (-b - (c₂ : ℝ) * sb) := by
          have hsub : (c₁ : ℝ) * sa = -b - (c₂ : ℝ) * sb := by linarith
          rw [hsub]
        have hlin_p₂ : (p₂ : ℝ) * sb = (q₂ : ℝ) := by
          have h1 : (c₁ : ℝ) * (c₁ : ℝ) * (sa * sa) =
              b * b + (c₂ : ℝ) * (c₂ : ℝ) * (sb * sb) + 2 * b * (c₂ : ℝ) * sb := by
            linarith
          rw [hsa_sq, hsb_sq] at h1
          dsimp [p₂, q₂, a, b] at h1 ⊢
          push_cast
          linarith
        exact hisSq_of_lin (2 * r + 1) sb p₂ q₂ (by rw [hsb_sq, hb_nat_cast]) hp₂_ne hlin_p₂
      exact not_isSquare_both_consecutive_odd hr hisSq_a hisSq_b
  have hisSq_2r1 : IsSquare (2 * r + 1) := by
    have htr0 := htr_eq
    simp only [hc₁_zero, Int.cast_zero, zero_mul, zero_add] at htr0
    have hb_pos : (0 : ℝ) < b := by dsimp [b]; linarith
    have hsq_c₂ : (c₂ : ℝ) * (c₂ : ℝ) * b = b * b := by
      calc (c₂ : ℝ) * (c₂ : ℝ) * b
          = ((c₂ : ℝ) * sb) * ((c₂ : ℝ) * sb) := by rw [← hsb_sq]; ring
        _ = (-b) * (-b) := by rw [htr0]
        _ = b * b := by ring
    have hc₂_eq_b : (c₂ : ℝ) * (c₂ : ℝ) = b :=
      mul_right_cancel₀ (ne_of_gt hb_pos) hsq_c₂
    rw [← hb_nat_cast] at hc₂_eq_b
    have hc₂_int : c₂ * c₂ = ((2 * r + 1 : ℕ) : ℤ) := by exact_mod_cast hc₂_eq_b
    have hc₂_nat : c₂.natAbs * c₂.natAbs = 2 * r + 1 := by
      apply (Nat.cast_injective (R := ℤ))
      rw [Int.natAbs_mul_self]
      exact hc₂_int
    exact ⟨c₂.natAbs, hc₂_nat.symm⟩
  have hr4 : 4 ∣ r := by
    rcases hisSq_2r1 with ⟨s, hs⟩
    have hs_odd : s % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one s with hs0 | hs1
      · obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k := ⟨s / 2, by omega⟩
        have h4k : (2 * k) * (2 * k) = 2 * (2 * k * k) := by ring
        rw [h4k] at hs
        omega
      · exact hs1
    obtain ⟨m, rfl⟩ : ∃ m, s = 2 * m + 1 := ⟨s / 2, by omega⟩
    have hr_eq : r = 2 * (m * (m + 1)) := by
      have hexp : (2 * m + 1) * (2 * m + 1) = 4 * (m * (m + 1)) + 1 := by ring
      rw [hexp] at hs
      omega
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      exact ⟨k * (2 * k + 1), by rw [hr_eq]; ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
      exact ⟨(2 * k + 1) * (k + 1), by rw [hr_eq]; ring⟩
  exact ⟨hr4, hisSq_2r1⟩

/-- **Spectral Involution Trace Obstruction**: in any `(2r + 1)`-regular `C_4`-free graph on
`N = 4r^2 + 2r + 2` vertices (`r ≥ 1`) achieving parity-codegree equality, the centered adjacency
matrix `A_⊥ = A - ((2r + 1) / N) • J` satisfies
`A_⊥ (A_⊥^2 - (2r - 1) • 1) (A_⊥^2 - (2r + 1) • 1) = 0`, forcing `4 ∣ r` and
`IsSquare (2 * r + 1)`. -/
theorem four_dvd_and_isSquare_of_oddRegular_boundary {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 1 ≤ r) (hV : Fintype.card V = 4 * r ^ 2 + 2 * r + 2)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hq : ¬ HasQuadrilateral G)
    (heq : ∑ u : V, parityCodegreeTerm (degreeOf G u) = sqSub (Fintype.card V))
    (hreg : ∀ u : V, degreeOf G u = 2 * r + 1) :
    4 ∣ r ∧ IsSquare (2 * r + 1) := by
  have hr3 : 3 ∣ r := three_dvd_of_oddRegular_boundary hV G hq heq hreg
  rcases centered_adjacency_trace_and_roots hV G hq heq hreg with ⟨μ, hμ_root, htr_one⟩
  rcases exists_int_trace_combination_of_eigenvalues hr μ hμ_root htr_one with ⟨c₁, c₂, htr_lin⟩
  exact four_dvd_and_isSquare_of_int_trace_combination hr hr3 c₁ c₂ htr_lin

/-- Combined combinatorial and spectral obstruction: any `C_4`-free graph on `4r^2 + 2r + 2`
vertices (`r ≥ 1`) with degree sum at least `(4r^2 + 2r + 2)(2r + 1)` forces both `12 ∣ r` and
`IsSquare (2 * r + 1)`. -/
theorem twelve_dvd_and_isSquare_of_oddRegular_boundary {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 1 ≤ r) (hV : Fintype.card V = 4 * r ^ 2 + 2 * r + 2)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hq : ¬ HasQuadrilateral G)
    (hdeg : (4 * r ^ 2 + 2 * r + 2) * (2 * r + 1) ≤ ∑ u : V, degreeOf G u) :
    12 ∣ r ∧ IsSquare (2 * r + 1) := by
  rcases oddRegular_and_equality_of_degreeSum_ge hr hV G hq hdeg with ⟨heq, hreg⟩
  have h3 := three_dvd_of_oddRegular_boundary hV G hq heq hreg
  rcases four_dvd_and_isSquare_of_oddRegular_boundary hr hV G hq heq hreg with ⟨h4, hsq⟩
  refine ⟨?_, hsq⟩
  rcases h3 with ⟨a, rfl⟩
  rcases h4 with ⟨b, hb⟩
  exact ⟨a - b, by omega⟩

/-- **Odd-Regular Boundary Turán Elimination Theorem**:
For every `r ≥ 1` such that `¬ (12 ∣ r) ∨ ¬ IsSquare (2 * r + 1)`,
`ex(4r^2 + 2r + 2, C_4) ≤ (2r + 1)(2r^2 + r + 1) - 1`. -/
theorem turanQuadrilateralBound_oddRegularBoundary {r : ℕ} (hr : 1 ≤ r)
    (hobst : ¬ (12 ∣ r) ∨ ¬ IsSquare (2 * r + 1)) :
    TuranQuadrilateralBound (4 * r ^ 2 + 2 * r + 2) ((2 * r + 1) * (2 * r ^ 2 + r + 1) - 1) := by
  intro V _ _ hV G _ hq
  by_contra hgt
  have hpos_prod : 1 ≤ (2 * r + 1) * (2 * r ^ 2 + r + 1) := by nlinarith
  have htwo_B : 2 * ((2 * r + 1) * (2 * r ^ 2 + r + 1) - 1) + 2 =
      (4 * r ^ 2 + 2 * r + 2) * (2 * r + 1) := by
    have h1 : 2 * ((2 * r + 1) * (2 * r ^ 2 + r + 1) - 1) + 2 =
        2 * ((2 * r + 1) * (2 * r ^ 2 + r + 1)) := by omega
    rw [h1]
    ring
  rcases even_sum_degreeOf G with ⟨e, he⟩
  have hdeg_ge : (4 * r ^ 2 + 2 * r + 2) * (2 * r + 1) ≤ ∑ u : V, degreeOf G u := by omega
  rcases twelve_dvd_and_isSquare_of_oddRegular_boundary hr hV G hq hdeg_ge with ⟨h12, hsq⟩
  rcases hobst with hn12 | hnsq
  · exact hn12 h12
  · exact hnsq hsq

/-! ## Section 5: Set-Multipartite Threshold Improvements and New Exact Families -/

/-- **Set-Multipartite Threshold Improvement (`M_2(C_4; 2r) ≤ 2r^2 + r + 1`)**:
For every `r ≥ 1` with `¬ (12 ∣ r) ∨ ¬ IsSquare (2 * r + 1)` and every `p ≥ 2r^2 + r + 1`,
`r_p(C_4, 2r) ≤ 2`, strictly improving Theorem 15 of Monte Carmelo and Sanches (2016). -/
theorem upper_two_oddRegularBoundary {p r : ℕ} (hr : 1 ≤ r)
    (hobst : ¬ (12 ∣ r) ∨ ¬ IsSquare (2 * r + 1))
    (hp : 2 * r ^ 2 + r + 1 ≤ p) :
    MultipartiteQuadrilateralRamseyUpper p (2 * r) 2 := by
  refine MultipartiteQuadrilateralRamseyUpper.mono_partCount hp ?_
  have hpn : (2 * r ^ 2 + r + 1) * 2 = 4 * r ^ 2 + 2 * r + 2 := by ring
  have htur : TuranQuadrilateralBound ((2 * r ^ 2 + r + 1) * 2)
      ((2 * r + 1) * (2 * r ^ 2 + r + 1) - 1) := by
    rw [hpn]
    exact turanQuadrilateralBound_oddRegularBoundary hr hobst
  refine multipartite_upper_of_turanBound (by decide : 0 < 2) htur ?_
  have hpos_prod : 1 ≤ (2 * r + 1) * (2 * r ^ 2 + r + 1) := by nlinarith
  have hsub_p : 2 * r ^ 2 + r + 1 - 1 = 2 * r ^ 2 + r := by omega
  rw [hsub_p]
  have hid : 2 * (2 * r) * ((2 * r + 1) * (2 * r ^ 2 + r + 1) - 1) + 4 * r =
      (2 * r ^ 2 + r + 1) * (2 * r ^ 2 + r) * 2 * 2 := by
    obtain ⟨t, ht⟩ : ∃ t, (2 * r + 1) * (2 * r ^ 2 + r + 1) = t + 1 :=
      ⟨(2 * r + 1) * (2 * r ^ 2 + r + 1) - 1, by omega⟩
    have hsub1 : (2 * r + 1) * (2 * r ^ 2 + r + 1) - 1 = t := by omega
    rw [hsub1]
    have hlin : 2 * (2 * r) * t + 4 * r = 4 * r * (t + 1) := by ring
    rw [hlin, ← ht]
    ring
  omega

private theorem not_three_dvd_two_pow : ∀ n : ℕ, ¬ (3 ∣ 2 ^ n)
  | 0 => by decide
  | n + 1 => by
    intro hdvd
    have hcop : Nat.Coprime 3 2 := by decide
    exact not_three_dvd_two_pow n (hcop.dvd_of_dvd_mul_left (by simpa [pow_succ'] using hdvd))

/-- **Extended Infinite Even-Prime-Power Exact Family**:
For every `m ≥ 2` (`q = 2^m`) and every `(4^m + 2^m) / 2 + 1 ≤ p ≤ 4^m + 1`,
`r_p(C_4, 2^m) = 2` (extending `(q^2 + q)/2 + 2 ≤ p ≤ q^2 + 1` down to `(q^2 + q)/2 + 1`). -/
theorem exact_two_evenPrimePower_extended {m p : ℕ} (hm : 2 ≤ m)
    (hp_low : ((2 ^ m) * (2 ^ m) + 2 ^ m) / 2 + 1 ≤ p)
    (hp_high : p ≤ (2 ^ m) * (2 ^ m) + 1) :
    MultipartiteQuadrilateralRamseyExact p (2 ^ m) 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 2 := ⟨m - 2, by omega⟩
  let r : ℕ := 2 ^ (s + 1)
  have hr_pos : 1 ≤ r := Nat.one_le_pow _ _ (by decide)
  have h2m : 2 ^ (s + 2) = 2 * r := by
    dsimp [r]
    rw [pow_succ']
  have hnot12 : ¬ (12 ∣ r) := by
    intro h12
    rcases h12 with ⟨c, hc⟩
    exact not_three_dvd_two_pow (s + 1) ⟨4 * c, by dsimp [r] at hc; omega⟩
  have hhalf : ((2 ^ (s + 2)) * (2 ^ (s + 2)) + 2 ^ (s + 2)) / 2 + 1 =
      2 * r ^ 2 + r + 1 := by
    rw [h2m]
    have hmul : (2 * r) * (2 * r) + 2 * r = 2 * (2 * r ^ 2 + r) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hup : MultipartiteQuadrilateralRamseyUpper p (2 ^ (s + 2)) 2 := by
    rw [h2m]
    rw [hhalf] at hp_low
    exact upper_two_oddRegularBoundary hr_pos (Or.inl hnot12) hp_low
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlow : ¬ MultipartiteQuadrilateralRamseyUpper p (2 ^ (s + 2)) 1 := by
    intro h1
    have hcl := ((multipartiteQuadrilateralRamseyUpper_one_iff (by omega)).mp h1).mono_order hp_high
    exact not_classicalQuadrilateralRamseyUpper_primePower 2 (s + 2) (by omega) hcl
  exact multipartiteQuadrilateralRamseyExact_succ hup hlow

/-- Prime-power color-monotonicity exactness bridge at part size `2`: whenever `q = ell^s ≤ k`
and `1 ≤ p ≤ q^2 + 1`, any upper bound `r_p(C_4, k) ≤ 2` is automatically exact (`r_p(C_4, k) = 2`). -/
theorem exact_two_above_primePower (ell s : ℕ) [Fact (Nat.Prime ell)] (hs : s ≠ 0)
    {p k : ℕ} (hk : ell ^ s ≤ k) (hp_pos : 1 ≤ p)
    (hp_high : p ≤ (ell ^ s) * (ell ^ s) + 1)
    (hup : MultipartiteQuadrilateralRamseyUpper p k 2) :
    MultipartiteQuadrilateralRamseyExact p k 2 := by
  refine multipartiteQuadrilateralRamseyExact_succ hup ?_
  intro h1
  have h1_q : MultipartiteQuadrilateralRamseyUpper p (ell ^ s) 1 := h1.mono_colors hk
  have hcl := ((multipartiteQuadrilateralRamseyUpper_one_iff hp_pos).mp h1_q).mono_order hp_high
  exact not_classicalQuadrilateralRamseyUpper_primePower ell s hs hcl

/-- Six-color two-per-part threshold bound `r_p(C_4, 6) ≤ 2` for all `p ≥ 22` (via the `r = 3`,
`N = 44` spectral involution trace elimination theorem, since `2 * 3 + 1 = 7` is not a square). -/
theorem upper_six_two_from_twentyTwo {p : ℕ} (hp : 22 ≤ p) :
    MultipartiteQuadrilateralRamseyUpper p 6 2 := by
  have hnot_sq7 : ¬ IsSquare (2 * 3 + 1) := by
    rintro ⟨s, hs⟩
    have hle : s ≤ 3 := by nlinarith
    interval_cases s <;> omega
  simpa using upper_two_oddRegularBoundary (r := 3) (by decide) (Or.inr hnot_sq7) (by omega)

/-- **New Exact Six-Color Block**: `r_p(C_4, 6) = 2` for `22 ≤ p ≤ 26` (combining the `r = 3`
spectral boundary theorem `r_{22}(C_4, 6) ≤ 2` with `GF(5)` polarity color monotonicity). -/
theorem exact_six_two_range {p : ℕ} (hp_low : 22 ≤ p) (hp_high : p ≤ 26) :
    MultipartiteQuadrilateralRamseyExact p 6 2 := by
  have : Fact (Nat.Prime 5) := ⟨(by decide : Nat.Prime 5)⟩
  exact exact_two_above_primePower 5 1 (by decide) (by decide : 5 ^ 1 ≤ 6)
    (by omega) (by omega) (upper_six_two_from_twentyTwo hp_low)

/-- Ten-color two-per-part threshold bound `r_p(C_4, 10) ≤ 2` for all `p ≥ 56` (`r = 5, N = 112`). -/
theorem upper_ten_two_from_fiftySix {p : ℕ} (hp : 56 ≤ p) :
    MultipartiteQuadrilateralRamseyUpper p 10 2 := by
  simpa using upper_two_oddRegularBoundary (r := 5) (by decide) (Or.inl (by decide)) (by omega)

/-- **New Exact Ten-Color Block**: `r_p(C_4, 10) = 2` for `56 ≤ p ≤ 82` (combining `r = 5`
boundary elimination with `GF(3^2)` polarity color monotonicity `R_{10}(C_4) ≥ R_9(C_4) ≥ 82`). -/
theorem exact_ten_two_range {p : ℕ} (hp_low : 56 ≤ p) (hp_high : p ≤ 82) :
    MultipartiteQuadrilateralRamseyExact p 10 2 := by
  have : Fact (Nat.Prime 3) := ⟨(by decide : Nat.Prime 3)⟩
  exact exact_two_above_primePower 3 2 (by decide) (by decide : 3 ^ 2 ≤ 10)
    (by omega) (by omega) (upper_ten_two_from_fiftySix hp_low)

/-- Chung–Graham even-color classical upper bound `R_{2r}(C_4) ≤ 4r^2 + 2r` for all `r ≥ 1`. -/
theorem classical_upper_evenColors_quadratic {r : ℕ} (hr : 1 ≤ r) :
    ClassicalQuadrilateralRamseyUpper (2 * r) (4 * r ^ 2 + 2 * r) := by
  let N : ℕ := 4 * r ^ 2 + 2 * r
  have hN_pos : 0 < N := by dsimp [N]; nlinarith
  rw [← multipartiteQuadrilateralRamseyUpper_one_iff hN_pos]
  refine upper_of_singleColorParityCodegree hN_pos (by omega) (by decide : 0 < 1) ?_
  have hsub : N - 1 = 4 * r ^ 2 + 2 * r - 1 := rfl
  have hE : N * (N - 1) * 1 * 1 / 2 = r * (2 * r + 1) * (4 * r ^ 2 + 2 * r - 1) := by
    dsimp [N]
    have hmul : (4 * r ^ 2 + 2 * r) * (4 * r ^ 2 + 2 * r - 1) * 1 * 1 =
        2 * (r * (2 * r + 1) * (4 * r ^ 2 + 2 * r - 1)) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [hE]
  have hceil : (r * (2 * r + 1) * (4 * r ^ 2 + 2 * r - 1) + 2 * r - 1) / (2 * r) =
      4 * r ^ 2 * (r + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have hsub1 : 4 * (m + 1) ^ 2 + 2 * (m + 1) - 1 = 4 * m ^ 2 + 10 * m + 5 := by
      have : 4 * (m + 1) ^ 2 + 2 * (m + 1) = 4 * m ^ 2 + 10 * m + 6 := by ring
      omega
    have hadd1 : (m + 1) * (2 * (m + 1) + 1) * (4 * m ^ 2 + 10 * m + 5) + 2 * (m + 1) - 1 =
        (2 * (m + 1)) * (4 * (m + 1) ^ 2 * (m + 2)) + (m + 1 - 1) := by
      have h1 : (m + 1) * (2 * (m + 1) + 1) * (4 * m ^ 2 + 10 * m + 5) + 2 * (m + 1) =
          (2 * (m + 1)) * (4 * (m + 1) ^ 2 * (m + 2)) + (m + 1) := by ring
      omega
    rw [hsub1, hadd1, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega : m + 1 - 1 < 2 * (m + 1)), Nat.add_zero]
  rw [hceil]
  have hN1 : N * 1 = N := Nat.mul_one N
  rw [hN1]
  have htot : 2 * (4 * r ^ 2 * (r + 1)) = N * (2 * r) + 4 * r ^ 2 := by
    dsimp [N]; ring
  rw [htot]
  have h4r_lt : 4 * r ^ 2 < N := by dsimp [N]; omega
  have hdiv : (N * (2 * r) + 4 * r ^ 2) / N = 2 * r := by
    rw [Nat.mul_add_div hN_pos, Nat.div_eq_of_lt h4r_lt, Nat.add_zero]
  have hmod : (N * (2 * r) + 4 * r ^ 2) % N = 4 * r ^ 2 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h4r_lt]
  dsimp [balancedSum]
  rw [hdiv, hmod]
  have hN_sub : N - 4 * r ^ 2 = 2 * r := by dsimp [N]; omega
  rw [hN_sub]
  have hp_odd : parityCodegreeTerm (2 * r + 1) = 4 * r ^ 2 + 2 * r + 1 := by
    have hm : (2 * r + 1) % 2 = 1 := by omega
    dsimp [parityCodegreeTerm]
    rw [hm]
    ring
  have hp_even : parityCodegreeTerm (2 * r) = 2 * r * (2 * r - 1) := by
    have hm : (2 * r) % 2 = 0 := by omega
    dsimp [parityCodegreeTerm]
    rw [hm, Nat.add_zero]
  rw [hp_odd, hp_even]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  dsimp [sqSub, N]
  have hsubN : 4 * (m + 1) ^ 2 + 2 * (m + 1) - 1 = 4 * m ^ 2 + 10 * m + 5 := by
    have : 4 * (m + 1) ^ 2 + 2 * (m + 1) = 4 * m ^ 2 + 10 * m + 6 := by ring
    omega
  have hsub2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [hsubN, hsub2]
  have hid : 4 * (m + 1) ^ 2 * (4 * (m + 1) ^ 2 + 2 * (m + 1) + 1) +
      2 * (m + 1) * (2 * (m + 1) * (2 * m + 1)) =
      (4 * (m + 1) ^ 2 + 2 * (m + 1)) * (4 * m ^ 2 + 10 * m + 5) + 2 * (m + 1) := by ring
  omega

/-- Exact collapse `r_p(C_4, 2r) = 1` for all `r ≥ 1` and all `p ≥ 4r^2 + 2r`. -/
theorem multipartiteExact_one_evenColors {p r : ℕ} (hr : 1 ≤ r) (hp : 4 * r ^ 2 + 2 * r ≤ p) :
    MultipartiteQuadrilateralRamseyExact p (2 * r) 1 := by
  refine multipartiteQuadrilateralRamseyExact_of_upper_one ?_
  have hp_pos : 0 < p := by nlinarith
  rw [multipartiteQuadrilateralRamseyUpper_one_iff hp_pos]
  exact (classical_upper_evenColors_quadratic hr).mono_order hp

/-! ## Section 6: Part-Cut Zarankiewicz Upper-Bound Engine -/

/-- **Engine V — Part-Cut Zarankiewicz Upper Bound**:
If `sqSub n < balancedSum sqSub (M + 1) ((p - 1) * n)`, then in every `C_4`-free `p`-partite
subgraph `H` of `K_n^p`, each part `q : Fin p` is incident to at most `M` edges of `H`, so `H` has
degree sum at most `p * M` and therefore at most `(p * M) / 2` undirected edges. Whenever
`2 * (k * ((p * M) / 2)) < p * (p - 1) * n * n`, every `k`-coloring of `K_n^p` contains a
monochromatic quadrilateral. -/
theorem upper_of_partCutZarankiewicz {p k n M : ℕ}
    (hp : 2 ≤ p) (_hk : 0 < k) (hn : 0 < n)
    (hcut : sqSub n < balancedSum sqSub (M + 1) ((p - 1) * n))
    (htot : 2 * (k * ((p * M) / 2)) < p * (p - 1) * n * n) :
    MultipartiteQuadrilateralRamseyUpper p k n := by
  refine ⟨hn, fun c => ?_⟩
  by_contra hnone
  simp only [not_exists] at hnone
  let H (i : Fin k) := colorGraph (completeMultipartiteGraph p n) c i
  have hcard_U : ∀ q : Fin p,
      (Finset.univ.filter (fun v : Fin p × Fin n => v.1 ≠ q)).card = (p - 1) * n := by
    intro q
    have hsame : (Finset.univ.filter (fun v : Fin p × Fin n => ¬ v.1 ≠ q)).card = n := by
      have heq : Finset.univ.filter (fun v : Fin p × Fin n => ¬ v.1 ≠ q) =
          (Finset.univ : Finset (Fin n)).image (fun j => (q, j)) := by
        ext ⟨q', j⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_univ, Fintype.card_fin]
    have htot_c := card_filter_add_card_filter_not_local
      (Finset.univ : Finset (Fin p × Fin n)) (fun v => v.1 ≠ q)
    rw [hsame, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at htot_c
    obtain ⟨pm, rfl⟩ : ∃ pm, p = pm + 2 := ⟨p - 2, by omega⟩
    have : (pm + 2 - 1) * n + n = (pm + 2) * n := by
      change (pm + 1) * n + n = (pm + 2) * n
      ring
    omega
  have hpart_le_M : ∀ (i : Fin k) (q : Fin p),
      ∑ u ∈ Finset.univ.filter (fun u : Fin p × Fin n => u.1 ≠ q),
        partDegreeOf (H i) u q ≤ M := by
    intro i q
    by_contra hgt
    have hge : M + 1 ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin p × Fin n => u.1 ≠ q),
        partDegreeOf (H i) u q := by omega
    have hU_pos : 0 < (Finset.univ.filter (fun u : Fin p × Fin n => u.1 ≠ q)).card := by
      rw [hcard_U q]
      exact Nat.mul_pos (by omega) hn
    have hbal := sqSub_balancedSum_le_sum
      (Finset.univ.filter (fun u : Fin p × Fin n => u.1 ≠ q)) hU_pos
      (fun u => partDegreeOf (H i) u q) hge
    rw [hcard_U q] at hbal
    have hclaw := sum_partSqSub_le_of_noQuadrilateral (H i) (hnone i) q
    omega
  have hdeg_sum_color : ∀ i : Fin k,
      ∑ u : Fin p × Fin n, degreeOf (H i) u ≤ 2 * ((p * M) / 2) := by
    intro i
    have hsum_parts_eq : ∑ q : Fin p,
        ∑ u ∈ Finset.univ.filter (fun u : Fin p × Fin n => u.1 ≠ q),
          partDegreeOf (H i) u q =
        ∑ u : Fin p × Fin n, degreeOf (H i) u := by
      have h1 : ∀ q : Fin p,
          ∑ u ∈ Finset.univ.filter (fun u : Fin p × Fin n => u.1 ≠ q),
            partDegreeOf (H i) u q =
          ∑ u : Fin p × Fin n, (if u.1 ≠ q then partDegreeOf (H i) u q else 0) := by
        intro q
        rw [Finset.sum_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_filter]
      have hunion : neighborFinsetOf (H i) u =
          (Finset.univ.filter (fun q : Fin p => u.1 ≠ q)).biUnion
            (fun q => (partNeighborFinset (H i) u q).image (fun j => (q, j))) := by
        ext ⟨q, j⟩
        simp only [neighborFinsetOf, partNeighborFinset, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨fun hadj => ⟨q, hadj.1, j, hadj, rfl⟩,
          fun ⟨_, _, _, hadj, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hadj⟩
      unfold degreeOf
      rw [hunion, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun q _ => ?_)
        exact (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
      · intro q₁ _ q₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro v hv₁ hv₂
        rcases Finset.mem_image.mp hv₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hv₂ with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hle_pM : ∑ u : Fin p × Fin n, degreeOf (H i) u ≤ p * M := by
      rw [← hsum_parts_eq]
      calc ∑ q : Fin p, ∑ u ∈ Finset.univ.filter (fun u : Fin p × Fin n => u.1 ≠ q),
            partDegreeOf (H i) u q
          ≤ ∑ _q : Fin p, M := Finset.sum_le_sum (fun q _ => hpart_le_M i q)
        _ = p * M := by simp [Finset.sum_const, smul_eq_mul]
    rcases even_sum_degreeOf (H i) with ⟨e, he⟩
    omega
  have htot_all : ∑ i : Fin k, ∑ u : Fin p × Fin n, degreeOf (H i) u =
      p * (p - 1) * n * n := by
    rw [Finset.sum_comm]
    have hper_u : ∀ u : Fin p × Fin n, ∑ i : Fin k, degreeOf (H i) u = (p - 1) * n := by
      intro u
      have hunion : Finset.univ.filter (fun v : Fin p × Fin n => v.1 ≠ u.1) =
          Finset.univ.biUnion (fun i : Fin k => neighborFinsetOf (H i) u) := by
        ext v
        simp only [H, neighborFinsetOf, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion]
        exact ⟨fun h => ⟨c s(u, v), h.symm, rfl⟩, fun ⟨_, h⟩ => h.1.symm⟩
      have hc := hcard_U u.1
      rw [← hc, hunion, Finset.card_biUnion]
      · rfl
      · intro i₁ _ i₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro v hv₁ hv₂
        exact hne ((Finset.mem_filter.mp hv₁).2.2.symm.trans (Finset.mem_filter.mp hv₂).2.2)
    calc ∑ u : Fin p × Fin n, ∑ i : Fin k, degreeOf (H i) u
        = ∑ _u : Fin p × Fin n, (p - 1) * n := Finset.sum_congr rfl (fun u _ => hper_u u)
      _ = (p * n) * ((p - 1) * n) := by simp [Finset.sum_const, smul_eq_mul]
      _ = p * (p - 1) * n * n := by ring
  have hsum_le : p * (p - 1) * n * n ≤ 2 * (k * ((p * M) / 2)) := by
    rw [← htot_all]
    calc ∑ i : Fin k, ∑ u : Fin p × Fin n, degreeOf (H i) u
        ≤ ∑ _i : Fin k, 2 * ((p * M) / 2) := Finset.sum_le_sum (fun i _ => hdeg_sum_color i)
      _ = k * (2 * ((p * M) / 2)) := by simp [Finset.sum_const, smul_eq_mul]
      _ = 2 * (k * ((p * M) / 2)) := by ring
  omega

/-- Strict four-partite six-color improvement `r_4(C_4, 6) ≤ 17` (beating `18` from Engines I–IV). -/
theorem upper_four_six_seventeen : MultipartiteQuadrilateralRamseyUpper 4 6 17 :=
  upper_of_partCutZarankiewicz (M := 144) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Strict four-partite thirteen-color improvement `r_4(C_4, 13) ≤ 68` (beating `69`). -/
theorem upper_four_thirteen_sixtyEight : MultipartiteQuadrilateralRamseyUpper 4 13 68 :=
  upper_of_partCutZarankiewicz (M := 1067) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Strict five-partite thirteen-color improvement `r_5(C_4, 13) ≤ 54` (beating `55`). -/
theorem upper_five_thirteen_fiftyFour : MultipartiteQuadrilateralRamseyUpper 5 13 54 :=
  upper_of_partCutZarankiewicz (M := 897) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Infinite four-partite family `r_4(C_4, 3q) ≤ 3q^2 + 3q - 1` for all `q ≥ 2` via
`upper_of_partCutZarankiewicz` with per-part cut cap `M = 9q^3 + 18q^2 + 3q - 6`. -/
theorem upper_four_threeMul_quadratic {q : ℕ} (hq : 2 ≤ q) :
    MultipartiteQuadrilateralRamseyUpper 4 (3 * q) (3 * q ^ 2 + 3 * q - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 2 := ⟨q - 2, by omega⟩
  let n : ℕ := 3 * (t + 2) ^ 2 + 3 * (t + 2) - 1
  let M : ℕ := 9 * (t + 2) ^ 3 + 18 * (t + 2) ^ 2 + 3 * (t + 2) - 6
  have hn_eq : n = 3 * t ^ 2 + 15 * t + 17 := by
    dsimp [n]
    have : 3 * (t + 2) ^ 2 + 3 * (t + 2) = 3 * t ^ 2 + 15 * t + 18 := by ring
    omega
  have hM_eq : M = 9 * t ^ 3 + 72 * t ^ 2 + 183 * t + 144 := by
    dsimp [M]
    have : 9 * (t + 2) ^ 3 + 18 * (t + 2) ^ 2 + 3 * (t + 2) =
        9 * t ^ 3 + 72 * t ^ 2 + 183 * t + 150 := by ring
    omega
  refine upper_of_partCutZarankiewicz (M := M) (by decide) (by omega) (by omega) ?_ ?_
  · change sqSub n < balancedSum sqSub (M + 1) ((4 - 1) * n)
    have h3n : (4 - 1) * n = 3 * n := rfl
    rw [h3n]
    have hM1 : M + 1 = (3 * n) * (t + 2) + (9 * t ^ 2 + 42 * t + 43) := by
      rw [hM_eq, hn_eq]
      ring
    have hr_lt : 9 * t ^ 2 + 42 * t + 43 < 3 * n := by
      rw [hn_eq]
      omega
    have h3n_pos : 0 < 3 * n := by omega
    rw [hM1]
    have hdiv : ((3 * n) * (t + 2) + (9 * t ^ 2 + 42 * t + 43)) / (3 * n) = t + 2 := by
      rw [Nat.mul_add_div h3n_pos, Nat.div_eq_of_lt hr_lt, Nat.add_zero]
    have hmod : ((3 * n) * (t + 2) + (9 * t ^ 2 + 42 * t + 43)) % (3 * n) =
        9 * t ^ 2 + 42 * t + 43 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    dsimp [balancedSum]
    rw [hdiv, hmod]
    have hsub_cnt : 3 * n - (9 * t ^ 2 + 42 * t + 43) = 3 * t + 8 := by
      rw [hn_eq]; omega
    rw [hsub_cnt, hn_eq]
    dsimp [sqSub]
    have hid : (9 * t ^ 2 + 42 * t + 43) * ((t + 2 + 1) * (t + 2)) +
        (3 * t + 8) * ((t + 2) * (t + 1)) =
        (3 * t ^ 2 + 15 * t + 17) * (3 * t ^ 2 + 15 * t + 16) + (2 * t + 2) := by ring
    omega
  · change 2 * (3 * (t + 2) * ((4 * M) / 2)) < 4 * (4 - 1) * n * n
    have h4M : (4 * M) / 2 = 2 * M := by
      have : 4 * M = 2 * (2 * M) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [h4M, hM_eq, hn_eq]
    have hid : 2 * (3 * (t + 2) * (2 * (9 * t ^ 3 + 72 * t ^ 2 + 183 * t + 144))) + 12 =
        4 * (4 - 1) * (3 * t ^ 2 + 15 * t + 17) * (3 * t ^ 2 + 15 * t + 17) := by
      change 2 * (3 * (t + 2) * (2 * (9 * t ^ 3 + 72 * t ^ 2 + 183 * t + 144))) + 12 =
        12 * (3 * t ^ 2 + 15 * t + 17) * (3 * t ^ 2 + 15 * t + 17)
      ring
    omega

end TruthMines.MultipartiteQuadrilateralRamsey
