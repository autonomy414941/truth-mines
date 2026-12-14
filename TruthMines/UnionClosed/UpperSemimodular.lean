import Mathlib.Data.Finset.Max
import Mathlib.Order.Atoms
import TruthMines.UnionClosed.BoundaryCover

/-!
# Upper Semimodular Predecessor-Obstruction and Exact `1/2` Theorems

Whether every finite upper semimodular lattice `L` with `2 ≤ |L|` satisfies the lattice-theoretic
formulation of Frankl's union-closed sets conjecture (`∃ j ∈ J(L), 2 * |↑j| ≤ |L|`) is a
long-standing open problem (Reinhold 2000; Czédli–Schmidt 2008; Bruhn–Schaudt 2015;
Joshi–Waphare 2019, who established the case `|J(L) \ A(L)| ≤ 3`).

This module establishes the **Upper Semimodular Predecessor-Obstruction Theorem**:
in any finite upper semimodular lattice `L` (`∀ a b, a ⊓ b ⋖ a → b ⋖ a ⊔ b`), for every
join-irreducible `j ∈ J(L)` with unique lower cover `j_* = lowerPred j ⋖ j` and every `x ≥ j`,
either `x` covers an element `y ⋖ x` avoiding `j` (`¬ j ≤ y`), or a maximal `j`-avoiding element
`y ∈ [j_*, x]` satisfies `y ⋖ y ⊔ j < x` and forces the existence of a **non-atom** join-irreducible
obstruction `q ∈ J(L) \ A(L)` with `q ≤ x`, `¬ q ≤ y ⊔ j`, and `¬ q_* ≤ y` (in particular
`¬ q_* ≤ j_*`).

As immediate unconditional consequences:
1. Every predecessor-dominated join-irreducible `j ∈ J(L)` (`∀ q ∈ J(L) \ A(L), q ≤ j ∨ q_* ≤ j_*`)
   belongs to the Abe–Nakano–Reinhold set `D(L)` and satisfies `2 * |↑j| ≤ |L|`.
2. Every finite geometric (atomistic upper semimodular) lattice satisfies `2 * |↑j| ≤ |L|` for
   *every* join-irreducible `j ∈ J(L)` (Poonen 1992; Reinhold 2000).
3. Every finite upper semimodular lattice `L` (`2 ≤ |L|`) whose non-atom join-irreducibles
   `J(L) \ A(L)` form a chain (of arbitrary finite length, unboundedly beyond Joshi–Waphare's
   `|J(L) \ A(L)| ≤ 3` threshold) satisfies Frankl's exact `1/2` conjecture.
-/

set_option autoImplicit false

namespace TruthMines.UnionClosed

open scoped Classical

/-- Standard upper semimodular covering law on a lattice (Birkhoff; Stanley EC1 §3.3; Grätzer):
whenever `a` covers `a ⊓ b`, `a ⊔ b` covers `b`. -/
def IsUpperSemimodular (L : Type*) [Lattice L] : Prop :=
  ∀ ⦃a b : L⦄, a ⊓ b ⋖ a → b ⋖ a ⊔ b

/-- Non-vacuity and standard hierarchy: every distributive lattice is upper semimodular. -/
theorem DistribLattice.isUpperSemimodular (L : Type*) [DistribLattice L] :
    IsUpperSemimodular L := by
  intro a b hcov
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_ne le_sup_right ?_
    intro hbeq
    have hab : a ≤ b := by
      calc
        a ≤ a ⊔ b := le_sup_left
        _ = b := hbeq.symm
    exact hcov.ne (inf_eq_left.mpr hab)
  · intro c hbc hcab
    rcases hcov.eq_or_eq (inf_le_inf_left a hbc.le) inf_le_left with h1 | h2
    · have hceq : c = b := by
        calc
          c = c ⊓ (a ⊔ b) := (inf_eq_left.mpr hcab.le).symm
          _ = (c ⊓ a) ⊔ (c ⊓ b) := inf_sup_left c a b
          _ = (a ⊓ b) ⊔ b := by rw [inf_comm c a, h1, inf_eq_right.mpr hbc.le]
          _ = b := sup_eq_right.mpr inf_le_right
      exact hbc.ne hceq.symm
    · have habc : a ⊔ b ≤ c := sup_le (inf_eq_left.mp h2) hbc.le
      exact not_le_of_gt hcab habc

section UniqueLowerCover

variable {L : Type*} [Lattice L] [OrderBot L] [Fintype L]

/-- The unique lower cover `j_* = ⋁ {z ∈ L : z < j}` of a join-irreducible element `j`. -/
noncomputable def lowerPred (j : L) : L :=
  (Finset.univ.filter (fun z : L => z < j)).sup id

omit [Fintype L] in
lemma bot_lt_of_supIrred {j : L} (hj : SupIrred j) : (⊥ : L) < j := by
  refine lt_of_le_of_ne bot_le ?_
  intro heq
  apply hj.1
  rw [← heq]
  exact isMin_bot

omit [Fintype L] in
lemma sup_lt_of_supIrred {j : L} (hj : SupIrred j) (s : Finset L)
    (hs : ∀ z ∈ s, z < j) : s.sup id < j := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using bot_lt_of_supIrred hj
  | @insert a s _ ih =>
    rw [Finset.sup_insert]
    have ha : a < j := hs a (Finset.mem_insert_self a s)
    have hrest : s.sup id < j := ih (fun z hz => hs z (Finset.mem_insert_of_mem hz))
    refine lt_of_le_of_ne (sup_le ha.le hrest.le) ?_
    intro heq
    rcases hj.2 heq with h | h
    · exact ha.ne h
    · exact hrest.ne h

lemma lowerPred_lt {j : L} (hj : SupIrred j) : lowerPred j < j := by
  unfold lowerPred
  apply sup_lt_of_supIrred hj
  intro z hz
  exact (Finset.mem_filter.mp hz).2

lemma le_lowerPred_iff_lt {j : L} (hj : SupIrred j) {z : L} :
    z ≤ lowerPred j ↔ z < j := by
  constructor
  · intro hz
    exact lt_of_le_of_lt hz (lowerPred_lt hj)
  · intro hz
    unfold lowerPred
    apply Finset.le_sup (f := id)
    simp [hz]

lemma lowerPred_covBy {j : L} (hj : SupIrred j) : lowerPred j ⋖ j := by
  refine ⟨lowerPred_lt hj, ?_⟩
  intro c hgt hlt
  exact not_le_of_gt hgt ((le_lowerPred_iff_lt hj).mpr hlt)

lemma covBy_iff_eq_lowerPred {j : L} (hj : SupIrred j) {z : L} :
    z ⋖ j ↔ z = lowerPred j := by
  constructor
  · intro hcov
    have hzle : z ≤ lowerPred j := (le_lowerPred_iff_lt hj).mpr hcov.lt
    rcases hcov.eq_or_eq hzle (lowerPred_lt hj).le with h | h
    · exact h.symm
    · exact False.elim ((lowerPred_lt hj).ne h)
  · rintro rfl
    exact lowerPred_covBy hj

lemma lowerPred_eq_bot_iff_isAtom {j : L} (hj : SupIrred j) :
    lowerPred j = ⊥ ↔ IsAtom j := by
  constructor
  · intro hbot
    refine ⟨(bot_lt_of_supIrred hj).ne', ?_⟩
    intro b hbj
    have hle : b ≤ lowerPred j := (le_lowerPred_iff_lt hj).mpr hbj
    rw [hbot] at hle
    exact le_bot_iff.mp hle
  · intro hatom
    exact hatom.2 (lowerPred j) (lowerPred_lt hj)

end UniqueLowerCover

section PredecessorObstruction

variable {L : Type*} [Lattice L] [OrderBot L] [Fintype L]

/-- **Upper Semimodular Predecessor-Obstruction Theorem**:
In a finite upper semimodular lattice `L`, for any `j ∈ J(L)` and `x ≥ j`, either `x` has a lower
cover `y ⋖ x` with `¬ j ≤ y`, or a maximal `j`-avoiding element `y ∈ [lowerPred j, x]` satisfies
`y ⋖ y ⊔ j < x` and admits a non-atom obstruction `q ∈ J(L) \ A(L)` with `q ≤ x`, `¬ q ≤ y ⊔ j`,
and `¬ lowerPred q ≤ y`. -/
theorem exists_covBy_not_le_or_exists_obstruction
    (husm : IsUpperSemimodular L) {j x : L} (hj : SupIrred j) (hjx : j ≤ x) :
    (∃ y : L, y ⋖ x ∧ ¬ j ≤ y) ∨
      ∃ y q : L,
        lowerPred j ≤ y ∧ y ⋖ y ⊔ j ∧ y ⊔ j < x ∧ ¬ j ≤ y ∧
          SupIrred q ∧ ¬ IsAtom q ∧ q ≤ x ∧ ¬ q ≤ y ⊔ j ∧ ¬ lowerPred q ≤ y := by
  by_cases hcov : ∃ y : L, y ⋖ x ∧ ¬ j ≤ y
  · exact Or.inl hcov
  · right
    push Not at hcov
    let S : Finset L :=
      Finset.univ.filter (fun y : L => lowerPred j ≤ y ∧ y ≤ x ∧ ¬ j ≤ y)
    have hmem₀ : lowerPred j ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_rfl, le_trans (lowerPred_lt hj).le hjx, not_le_of_gt (lowerPred_lt hj)⟩
    let downCard : L → ℕ := fun z => (Finset.univ.filter (fun u : L => u ≤ z)).card
    rcases Finset.exists_max_image S downCard ⟨lowerPred j, hmem₀⟩ with ⟨y, hyS, hymax⟩
    have hy_props : lowerPred j ≤ y ∧ y ≤ x ∧ ¬ j ≤ y := (Finset.mem_filter.mp hyS).2
    have hy_maximal : ∀ z ∈ S, y ≤ z → z = y := by
      intro z hz hyz
      by_contra hne
      have hlt : y < z := lt_of_le_of_ne hyz (Ne.symm hne)
      have hcard_lt : downCard y < downCard z := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun u hu => ?_, ?_⟩
        · rw [Finset.mem_filter] at hu ⊢
          exact ⟨hu.1, le_trans hu.2 hlt.le⟩
        · intro heq
          have hzm : z ∈ Finset.univ.filter (fun u : L => u ≤ z) := by simp
          rw [← heq, Finset.mem_filter] at hzm
          exact not_le_of_gt hlt hzm.2
      exact not_lt_of_ge (hymax z hz) hcard_lt
    have hj_inf_y : j ⊓ y = lowerPred j := by
      apply le_antisymm
      · apply (le_lowerPred_iff_lt hj).mpr
        refine lt_of_le_of_ne inf_le_left ?_
        intro heq
        apply hy_props.2.2
        rw [← heq]
        exact inf_le_right
      · exact le_inf (lowerPred_lt hj).le hy_props.1
    have hy_cov_sup : y ⋖ y ⊔ j := by
      rw [sup_comm]
      apply husm
      rw [hj_inf_y]
      exact lowerPred_covBy hj
    have hyj_le_x : y ⊔ j ≤ x := sup_le hy_props.2.1 hjx
    have hyj_lt_x : y ⊔ j < x := by
      refine lt_of_le_of_ne hyj_le_x ?_
      intro heq
      rw [heq] at hy_cov_sup
      exact hy_props.2.2 (hcov y hy_cov_sup)
    have hex_q : ∃ q ∈ supIrredFinset L, q ≤ x ∧ ¬ q ≤ y ⊔ j := by
      by_contra hall
      push Not at hall
      have hx_le : x ≤ y ⊔ j := by
        rw [← sup_supIrred_le_eq x]
        apply Finset.sup_le
        intro q hq
        rw [Finset.mem_filter] at hq
        exact hall q hq.1 hq.2
      exact not_le_of_gt hyj_lt_x hx_le
    rcases hex_q with ⟨q, hq_mem, hqx, hq_not_le⟩
    have hq_irred : SupIrred q := mem_supIrredFinset.mp hq_mem
    have hnot_qpred_le_y : ¬ lowerPred q ≤ y := by
      intro hqpred_y
      have hq_not_y : ¬ q ≤ y := fun hqy => hq_not_le (le_trans hqy le_sup_left)
      have hq_inf_y : q ⊓ y = lowerPred q := by
        apply le_antisymm
        · apply (le_lowerPred_iff_lt hq_irred).mpr
          refine lt_of_le_of_ne inf_le_left ?_
          intro heq
          apply hq_not_y
          rw [← heq]
          exact inf_le_right
        · exact le_inf (lowerPred_lt hq_irred).le hqpred_y
      have hy_cov_yq : y ⋖ y ⊔ q := by
        rw [sup_comm]
        apply husm
        rw [hq_inf_y]
        exact lowerPred_covBy hq_irred
      have hyq_not_S : y ⊔ q ∉ S := by
        intro hyqS
        have heq := hy_maximal (y ⊔ q) hyqS le_sup_left
        exact hy_cov_yq.ne heq.symm
      have hj_le_yq : j ≤ y ⊔ q := by
        by_contra hj_not
        apply hyq_not_S
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨le_trans hy_props.1 le_sup_left, sup_le hy_props.2.1 hqx, hj_not⟩
      have hy_lt_yj : y < y ⊔ j := hy_cov_sup.lt
      have hyj_le_yq : y ⊔ j ≤ y ⊔ q := sup_le le_sup_left hj_le_yq
      rcases hy_cov_yq.eq_or_eq hy_lt_yj.le hyj_le_yq with heq | heq
      · exact hy_lt_yj.ne heq.symm
      · apply hq_not_le
        rw [heq]
        exact le_sup_right
    have hq_not_atom : ¬ IsAtom q := by
      intro hatom
      apply hnot_qpred_le_y
      rw [(lowerPred_eq_bot_iff_isAtom hq_irred).mpr hatom]
      exact bot_le
    exact ⟨y, q, hy_props.1, hy_cov_sup, hyj_lt_x, hy_props.2.2,
      hq_irred, hq_not_atom, hqx, hq_not_le, hnot_qpred_le_y⟩

/-- Any join-irreducible `j ∈ J(L)` whose lower cover dominates the lower covers of incomparable
non-atom join-irreducibles belongs to `D(L)` and satisfies `2 * |↑j| ≤ |L|`. -/
theorem two_mul_card_upperFilter_le_of_predecessor_dominated
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j)
    (hdom : ∀ q : L, SupIrred q → ¬ IsAtom q → q ≤ j ∨ lowerPred q ≤ lowerPred j) :
    2 * (upperFilter j).card ≤ Fintype.card L := by
  apply two_mul_card_upperFilter_le_of_forall_exists_covBy
  intro x hjx
  rcases exists_covBy_not_le_or_exists_obstruction husm hj hjx with hcov | hobs
  · exact hcov
  · exfalso
    rcases hobs with ⟨y, q, hjpred_y, _, _, _, hq_irred, hq_not_atom, _, hq_not_yj, hqpred_not_y⟩
    rcases hdom q hq_irred hq_not_atom with hqj | hpred
    · exact hq_not_yj (le_trans hqj le_sup_right)
    · exact hqpred_not_y (le_trans hpred hjpred_y)

/-- In any finite geometric (atomistic upper semimodular) lattice, every join-irreducible element
is an atom. -/
lemma isAtom_of_supIrred_of_isAtomistic [IsAtomistic L] {j : L} (hj : SupIrred j) :
    IsAtom j := by
  by_contra hnot
  have hbot_lt : (⊥ : L) < lowerPred j := by
    refine lt_of_le_of_ne bot_le ?_
    intro heq
    exact hnot ((lowerPred_eq_bot_iff_isAtom hj).mp heq.symm)
  rcases IsAtomistic.isLUB_atoms j with ⟨s, hLUB, hs_atoms⟩
  have hall_le_pred : ∀ a ∈ s, a ≤ lowerPred j := by
    intro a ha
    have hatom : IsAtom a := hs_atoms a ha
    have haj : a ≤ j := hLUB.1 ha
    rcases eq_or_lt_of_le haj with rfl | halt
    · exact False.elim (hnot hatom)
    · exact (le_lowerPred_iff_lt hj).mpr halt
  have hj_le_pred : j ≤ lowerPred j := hLUB.2 hall_le_pred
  exact not_le_of_gt (lowerPred_lt hj) hj_le_pred

/-- **Poonen–Reinhold Geometric Lattice Theorem**: in any finite atomistic upper semimodular
lattice, *every* join-irreducible element `j ∈ J(L)` satisfies `2 * |↑j| ≤ |L|`. -/
theorem two_mul_card_upperFilter_le_of_isAtomistic [IsAtomistic L]
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j) :
    2 * (upperFilter j).card ≤ Fintype.card L := by
  apply two_mul_card_upperFilter_le_of_predecessor_dominated husm hj
  intro q hq hq_not_atom
  exact False.elim (hq_not_atom (isAtom_of_supIrred_of_isAtomistic hq))

lemma exists_supIrred_of_two_le_card (hcard : 2 ≤ Fintype.card L) :
    ∃ j : L, SupIrred j := by
  have hex_ne_bot : ∃ x : L, x ≠ ⊥ := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset L) ⊆ ({⊥} : Finset L) := by
      intro a _
      simp [hall a]
    have huniq : Fintype.card L ≤ 1 := by
      rw [← Finset.card_univ]
      exact le_trans (Finset.card_le_card hsub) (by simp)
    omega
  rcases hex_ne_bot with ⟨x, hx⟩
  by_contra hno
  push Not at hno
  have hempty : (supIrredFinset L).filter (fun j => j ≤ x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j hj _
    exact False.elim (hno j (mem_supIrredFinset.mp hj))
  have hx_eq := (sup_supIrred_le_eq x).symm
  rw [hempty] at hx_eq
  simp at hx_eq
  exact hx hx_eq

/-- **Exact `1/2` Resolution for Upper Semimodular Lattices with Chain Non-Atom Join-Irreducibles**:
Let `L` be any finite upper semimodular lattice with `2 ≤ |L|` whose non-atom join-irreducibles
`{q ∈ J(L) | ¬ IsAtom q}` form a chain (of arbitrary finite cardinality, unboundedly beyond
Joshi–Waphare's `|J(L) \ A(L)| ≤ 3` theorem). Then `L` admits a join-irreducible `j ∈ J(L)` with
`2 * |↑j| ≤ |L|` (equivalently, `j` lies in at least half of `dualOrderIdealFamily L`). -/
theorem exists_supIrred_two_mul_card_upperFilter_le_of_nonAtom_isChain
    (husm : IsUpperSemimodular L) (hcard : 2 ≤ Fintype.card L)
    (hchain : IsChain (· ≤ ·) {q : L | SupIrred q ∧ ¬ IsAtom q}) :
    ∃ j : L,
      SupIrred j ∧
        2 * (upperFilter j).card ≤ Fintype.card L ∧
        (dualOrderIdealFamily L).card ≤
          2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card := by
  let nonAtoms : Finset L := (supIrredFinset L).filter (fun q => ¬ IsAtom q)
  by_cases hne : nonAtoms.Nonempty
  · let downCard : L → ℕ := fun z => (Finset.univ.filter (fun u : L => u ≤ z)).card
    rcases Finset.exists_max_image nonAtoms downCard hne with ⟨j, hj_mem, hj_max⟩
    have hj_props : SupIrred j ∧ ¬ IsAtom j := by
      simpa [nonAtoms] using hj_mem
    have hhalf : 2 * (upperFilter j).card ≤ Fintype.card L := by
      apply two_mul_card_upperFilter_le_of_predecessor_dominated husm hj_props.1
      intro q hq hq_not_atom
      left
      by_cases hqj_eq : q = j
      · exact hqj_eq.le
      · have hq_in : q ∈ {z : L | SupIrred z ∧ ¬ IsAtom z} := ⟨hq, hq_not_atom⟩
        have hj_in : j ∈ {z : L | SupIrred z ∧ ¬ IsAtom z} := hj_props
        rcases hchain hq_in hj_in hqj_eq with hqj | hjq
        · exact hqj
        · exfalso
          have hlt : j < q := lt_of_le_of_ne hjq (Ne.symm hqj_eq)
          have hcard_lt : downCard j < downCard q := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun u hu => ?_, ?_⟩
            · rw [Finset.mem_filter] at hu ⊢
              exact ⟨hu.1, le_trans hu.2 hlt.le⟩
            · intro heq
              have hqm : q ∈ Finset.univ.filter (fun u : L => u ≤ q) := by simp
              rw [← heq, Finset.mem_filter] at hqm
              exact not_le_of_gt hlt hqm.2
          have hq_mem : q ∈ nonAtoms := by simp [nonAtoms, hq, hq_not_atom]
          exact not_lt_of_ge (hj_max q hq_mem) hcard_lt
    exact ⟨j, hj_props.1, hhalf, (frankl_dualOrderIdealFamily_iff hj_props.1).mpr hhalf⟩
  · rcases exists_supIrred_of_two_le_card hcard with ⟨j, hj⟩
    have hhalf : 2 * (upperFilter j).card ≤ Fintype.card L := by
      apply two_mul_card_upperFilter_le_of_predecessor_dominated husm hj
      intro q hq hq_not_atom
      exfalso
      apply hne
      exact ⟨q, by simp [nonAtoms, hq, hq_not_atom]⟩
    exact ⟨j, hj, hhalf, (frankl_dualOrderIdealFamily_iff hj).mpr hhalf⟩

end PredecessorObstruction

end TruthMines.UnionClosed
