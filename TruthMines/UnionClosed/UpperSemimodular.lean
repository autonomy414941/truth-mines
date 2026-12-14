import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Order.Atoms
import TruthMines.UnionClosed.BoundaryCover

/-!
# Universal Maximal-Avoider Obstruction and Exact `1/2` Theorems on Upper Semimodular Lattices

Whether every finite upper semimodular lattice `L` with `2 ≤ |L|` satisfies the lattice-theoretic
formulation of Frankl's union-closed sets conjecture (`∃ j ∈ J(L), 2 * |↑j| ≤ |L|`) is a
long-standing open problem (Poonen 1992; Reinhold 2000; Czédli–Schmidt 2008; Bruhn–Schaudt 2015;
Joshi–Waphare 2019).

Classical arguments based on the Abe–Nakano–Reinhold pointwise cover-complement set `D(L)` or
Joshi–Waphare's predecessor-join criteria (Joshi–Waphare 2019, Theorem 1.3 and Lemma 2.2) fail
completely when `J(L) ∩ D(L) = ∅` and `1' = ⋁_{q ∈ J(L)} q_* = ⊤` (as in the 109-element
`ℤ₃`-symmetric antimatroid `Z3-109`; see `certificates/frankl-union-closed`).

This module establishes:
1. **Universal Maximal-Avoider Obstruction Theorem (`obstruction_of_maximal_avoider` /
   `obstruction_of_maximal_avoider_of_sup_lt`)**:
   In any finite upper semimodular lattice `L`, for *any* `j ≤ x` and *any* maximal element `y` of
   `{z ≤ x : ¬ j ≤ z}`, one has `y ⋖ y ⊔ j ≤ x`; whenever `y ⊔ j < x` (in particular whenever `x`
   has no `j`-avoiding lower cover), there exists a **non-atom** join-irreducible obstruction
   `q ∈ J(L) \ A(L)` satisfying `q ≤ x`, `¬ q ≤ y ⊔ j`, `lowerPred q ≤ y ⊔ j`,
   `¬ lowerPred q ≤ y`, and `y ⊔ lowerPred q = y ⊔ j`.
2. **Universal Surplus-Before-Deficit & Beyond-`D(L)` Exact `1/2` Theorems
   (`exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter`,
   `two_mul_card_upperFilter_le_of_maximal_supIrred_of_card_deficit_le_one`,
   `two_mul_card_upperFilter_le_of_min_upperFilter_of_card_deficit_le_one`)**:
   For *every* maximal join-irreducible `j ∈ max(J(L))` (including every minimum-filter
   join-irreducible `j* ∈ argmin_{q ∈ J(L)} |↑q|`) and *every* deficit element
   `x ∈ deficitUpperFilter j` (where `D(L)` fails at `x`), strong-induction descent produces a
   strictly smaller element `s ∈ [j, x)` with **at least two** distinct `j`-avoiding lower covers
   (`s ∈ surplusUpperFilter j`). Consequently, every maximal (or minimum-filter) join-irreducible
   with at most one deficit element satisfies `|↑j| ≤ |∂(↑j)|` and `2 * |↑j| ≤ |L|` unconditionally—
   certifying lattices such as `Z3-109` where `J(L) ∩ D(L) = ∅` and `1' = ⊤`.
3. **Self-Excluding Predecessor-Join Criterion (`exists_covBy_not_le_or_le_sup_lowerPred`) &
   Universal `D(L)` Membership for `|max(J(L) \ A(L))| ≤ 2`
   (`mem_dl_and_two_mul_card_upperFilter_le_of_card_maxNonAtoms_le_two`)**:
   Refines Joshi–Waphare's `x`-localized Lemma 2.2 by additionally excluding all `q ≤ j` (including
   `j` itself), proving that when `|max(J(L) \ A(L))| ≤ 2`, *every* maximal non-atom belongs to
   `D(L)` and satisfies `2 * |↑m| ≤ |L|` (strengthening the existential bound obtainable from
   Joshi–Waphare Theorem 1.3(A) + Lemma 2.2 to a universal `D(L)` bound across `max(J(L) \ A(L))`,
   sharp at `|max(J(L) \ A(L))| = 3` for both `D(L)` membership and `2 * |↑m| ≤ |L|` via
   `ChainBlowup-28`).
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

private noncomputable def downCard (z : L) : ℕ :=
  (Finset.univ.filter (fun u : L => u ≤ z)).card

omit [OrderBot L] in
private lemma downCard_lt_of_lt {y z : L} (hlt : y < z) :
    downCard y < downCard z := by
  unfold downCard
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, le_trans hu.2 hlt.le⟩
  · intro heq
    have hzm : z ∈ Finset.univ.filter (fun u : L => u ≤ z) := by simp
    rw [← heq, Finset.mem_filter] at hzm
    exact not_le_of_gt hlt hzm.2

/-- **Maximal-Avoider Covering Lemma**:
In a finite upper semimodular lattice `L`, if `j ≤ x` and `y` is *any* maximal element of
`{z ≤ x : ¬ j ≤ z}`, then `y ⋖ y ⊔ j`. -/
theorem covBy_sup_of_maximal_avoider
    (husm : IsUpperSemimodular L) {j x y : L}
    (hjx : j ≤ x) (hyx : y ≤ x) (hjy : ¬ j ≤ y)
    (hymax : ∀ z : L, y < z → z ≤ x → j ≤ z) :
    y ⋖ y ⊔ j := by
  let U : Finset L := (supIrredFinset L).filter (fun u => u ≤ j ∧ ¬ u ≤ y)
  have hU_ne : U.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hjy
    rw [← sup_supIrred_le_eq j]
    apply Finset.sup_le
    intro u hu
    rw [Finset.mem_filter] at hu
    by_contra huy
    have huU : u ∈ U := Finset.mem_filter.mpr ⟨hu.1, hu.2, huy⟩
    rw [hemp] at huU
    simp at huU
  rcases Finset.exists_min_image U downCard hU_ne with ⟨u, huU, humin⟩
  have hu_props : SupIrred u ∧ u ≤ j ∧ ¬ u ≤ y := by
    rcases Finset.mem_filter.mp huU with ⟨hu1, hu2, hu3⟩
    exact ⟨mem_supIrredFinset.mp hu1, hu2, hu3⟩
  have hupred_le_y : lowerPred u ≤ y := by
    rw [← sup_supIrred_le_eq (lowerPred u)]
    apply Finset.sup_le
    intro w hw
    rw [Finset.mem_filter] at hw
    have hw_lt_u : w < u := lt_of_le_of_lt hw.2 (lowerPred_lt hu_props.1)
    by_contra hwy
    have hwU : w ∈ U :=
      Finset.mem_filter.mpr ⟨hw.1, le_trans hw_lt_u.le hu_props.2.1, hwy⟩
    exact not_lt_of_ge (humin w hwU) (downCard_lt_of_lt hw_lt_u)
  have hu_inf_y : u ⊓ y = lowerPred u := by
    apply le_antisymm
    · apply (le_lowerPred_iff_lt hu_props.1).mpr
      refine lt_of_le_of_ne inf_le_left ?_
      intro heq
      apply hu_props.2.2
      rw [← heq]
      exact inf_le_right
    · exact le_inf (lowerPred_lt hu_props.1).le hupred_le_y
  have hy_cov_yu : y ⋖ y ⊔ u := by
    rw [sup_comm]
    apply husm
    rw [hu_inf_y]
    exact lowerPred_covBy hu_props.1
  have hyu_le_x : y ⊔ u ≤ x := sup_le hyx (le_trans hu_props.2.1 hjx)
  have hj_le_yu : j ≤ y ⊔ u := hymax (y ⊔ u) hy_cov_yu.lt hyu_le_x
  have hyu_eq_yj : y ⊔ u = y ⊔ j :=
    le_antisymm (sup_le le_sup_left (le_trans hu_props.2.1 le_sup_right))
      (sup_le le_sup_left hj_le_yu)
  exact hyu_eq_yj ▸ hy_cov_yu

/-- **Maximal-Avoider Strict-Gap Obstruction Lemma**:
In a finite upper semimodular lattice `L`, if `j ≤ x`, `y` is maximal in `{z ≤ x : ¬ j ≤ z}`,
and `y ⊔ j < x`, then `y ⋖ y ⊔ j` and there exists a non-atom join-irreducible obstruction
`q ∈ J(L) \ A(L)` satisfying `q ≤ x`, `¬ q ≤ y ⊔ j`, `lowerPred q ≤ y ⊔ j`,
`¬ lowerPred q ≤ y`, and `y ⊔ lowerPred q = y ⊔ j`. -/
theorem obstruction_of_maximal_avoider_of_sup_lt
    (husm : IsUpperSemimodular L) {j x y : L}
    (hjx : j ≤ x) (hyx : y ≤ x) (hjy : ¬ j ≤ y)
    (hymax : ∀ z : L, y < z → z ≤ x → j ≤ z)
    (hyj_lt_x : y ⊔ j < x) :
    y ⋖ y ⊔ j ∧
      ∃ q : L,
        SupIrred q ∧ ¬ IsAtom q ∧ q ≤ x ∧ ¬ q ≤ y ⊔ j ∧
          lowerPred q ≤ y ⊔ j ∧ ¬ lowerPred q ≤ y ∧ y ⊔ lowerPred q = y ⊔ j := by
  have hy_cov_yj : y ⋖ y ⊔ j := covBy_sup_of_maximal_avoider husm hjx hyx hjy hymax
  let Q : Finset L := (supIrredFinset L).filter (fun q => q ≤ x ∧ ¬ q ≤ y ⊔ j)
  have hQ_ne : Q.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hx_le : x ≤ y ⊔ j := by
      rw [← sup_supIrred_le_eq x]
      apply Finset.sup_le
      intro q hq
      rw [Finset.mem_filter] at hq
      by_contra hq_not
      have hqQ : q ∈ Q := Finset.mem_filter.mpr ⟨hq.1, hq.2, hq_not⟩
      rw [hemp] at hqQ
      simp at hqQ
    exact not_le_of_gt hyj_lt_x hx_le
  rcases Finset.exists_min_image Q downCard hQ_ne with ⟨q, hqQ, hqmin⟩
  have hq_props : SupIrred q ∧ q ≤ x ∧ ¬ q ≤ y ⊔ j := by
    rcases Finset.mem_filter.mp hqQ with ⟨hq1, hq2, hq3⟩
    exact ⟨mem_supIrredFinset.mp hq1, hq2, hq3⟩
  have hqpred_le_yj : lowerPred q ≤ y ⊔ j := by
    rw [← sup_supIrred_le_eq (lowerPred q)]
    apply Finset.sup_le
    intro w hw
    rw [Finset.mem_filter] at hw
    have hw_lt_q : w < q := lt_of_le_of_lt hw.2 (lowerPred_lt hq_props.1)
    by_contra hw_not
    have hwQ : w ∈ Q :=
      Finset.mem_filter.mpr ⟨hw.1, le_trans hw_lt_q.le hq_props.2.1, hw_not⟩
    exact not_lt_of_ge (hqmin w hwQ) (downCard_lt_of_lt hw_lt_q)
  have hnot_qpred_le_y : ¬ lowerPred q ≤ y := by
    intro hqpred_y
    have hq_not_y : ¬ q ≤ y := fun hqy => hq_props.2.2 (le_trans hqy le_sup_left)
    have hq_inf_y : q ⊓ y = lowerPred q := by
      apply le_antisymm
      · apply (le_lowerPred_iff_lt hq_props.1).mpr
        refine lt_of_le_of_ne inf_le_left ?_
        intro heq
        apply hq_not_y
        rw [← heq]
        exact inf_le_right
      · exact le_inf (lowerPred_lt hq_props.1).le hqpred_y
    have hy_cov_yq : y ⋖ y ⊔ q := by
      rw [sup_comm]
      apply husm
      rw [hq_inf_y]
      exact lowerPred_covBy hq_props.1
    have hj_le_yq : j ≤ y ⊔ q := hymax (y ⊔ q) hy_cov_yq.lt (sup_le hyx hq_props.2.1)
    have hyj_le_yq : y ⊔ j ≤ y ⊔ q := sup_le le_sup_left hj_le_yq
    rcases hy_cov_yq.eq_or_eq hy_cov_yj.lt.le hyj_le_yq with heq | heq
    · exact hy_cov_yj.ne heq.symm
    · exact hq_props.2.2 (heq.symm ▸ le_sup_right)
  have hq_not_atom : ¬ IsAtom q := by
    intro hatom
    apply hnot_qpred_le_y
    rw [(lowerPred_eq_bot_iff_isAtom hq_props.1).mpr hatom]
    exact bot_le
  have hy_sup_qpred : y ⊔ lowerPred q = y ⊔ j := by
    have hle : y ⊔ lowerPred q ≤ y ⊔ j := sup_le le_sup_left hqpred_le_yj
    rcases hy_cov_yj.eq_or_eq le_sup_left hle with heq | heq
    · exfalso
      apply hnot_qpred_le_y
      calc
        lowerPred q ≤ y ⊔ lowerPred q := le_sup_right
        _ = y := heq
    · exact heq
  exact ⟨hy_cov_yj,
    ⟨q, hq_props.1, hq_not_atom, hq_props.2.1, hq_props.2.2,
      hqpred_le_yj, hnot_qpred_le_y, hy_sup_qpred⟩⟩

/-- **Universal Maximal-Avoider Obstruction Theorem**:
In a finite upper semimodular lattice `L`, let `j ≤ x` be elements such that `x` has no
`j`-avoiding lower cover (`∀ w ⋖ x, j ≤ w`), and let `y` be *any* maximal element of
`{z ≤ x : ¬ j ≤ z}`. Then `y ⋖ y ⊔ j < x`, and there exists a non-atom join-irreducible
obstruction `q ∈ J(L) \ A(L)` satisfying `q ≤ x`, `¬ q ≤ y ⊔ j`, `lowerPred q ≤ y ⊔ j`,
`¬ lowerPred q ≤ y`, and `y ⊔ lowerPred q = y ⊔ j`. -/
theorem obstruction_of_maximal_avoider
    (husm : IsUpperSemimodular L) {j x y : L}
    (hjx : j ≤ x) (hno_cov : ∀ w : L, w ⋖ x → j ≤ w)
    (hyx : y ≤ x) (hjy : ¬ j ≤ y)
    (hymax : ∀ z : L, y < z → z ≤ x → j ≤ z) :
    y ⋖ y ⊔ j ∧ y ⊔ j < x ∧
      ∃ q : L,
        SupIrred q ∧ ¬ IsAtom q ∧ q ≤ x ∧ ¬ q ≤ y ⊔ j ∧
          lowerPred q ≤ y ⊔ j ∧ ¬ lowerPred q ≤ y ∧ y ⊔ lowerPred q = y ⊔ j := by
  have hy_cov_yj : y ⋖ y ⊔ j := covBy_sup_of_maximal_avoider husm hjx hyx hjy hymax
  have hyj_lt_x : y ⊔ j < x := by
    refine lt_of_le_of_ne (sup_le hyx hjx) ?_
    intro heq
    exact hjy (hno_cov y (heq ▸ hy_cov_yj))
  rcases obstruction_of_maximal_avoider_of_sup_lt husm hjx hyx hjy hymax hyj_lt_x with ⟨hcov, hobs⟩
  exact ⟨hcov, hyj_lt_x, hobs⟩

/-- **Self-Excluding Predecessor-Join Criterion**:
In any finite upper semimodular lattice `L`, for any `j, x : L` with `j ≤ x`, either `x` has a
lower cover `y ⋖ x` avoiding `j`, or `j` lies below the join of `lowerPred q` over non-atom
join-irreducibles `q ∈ J(L) \ A(L)` satisfying `q ≤ x` and `¬ q ≤ j` (refining Joshi–Waphare's
`x`-localized Lemma 2.2 by excluding all `q ≤ j`, including `j` itself). -/
theorem exists_covBy_not_le_or_le_sup_lowerPred
    (husm : IsUpperSemimodular L) {j x : L} (hjx : j ≤ x) :
    (∃ y : L, y ⋖ x ∧ ¬ j ≤ y) ∨
      j ≤ ((supIrredFinset L).filter
        (fun q => ¬ IsAtom q ∧ q ≤ x ∧ ¬ q ≤ j)).sup lowerPred := by
  by_cases hcov : ∃ y : L, y ⋖ x ∧ ¬ j ≤ y
  · exact Or.inl hcov
  · right
    push Not at hcov
    let F : Finset L :=
      (supIrredFinset L).filter (fun q => ¬ IsAtom q ∧ q ≤ x ∧ ¬ q ≤ j)
    let z₀ : L := F.sup lowerPred
    have hz₀_le_x : z₀ ≤ x := by
      apply Finset.sup_le
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_mem, _, hqx, _⟩
      exact le_trans (lowerPred_lt (mem_supIrredFinset.mp hq_mem)).le hqx
    by_contra hj_not_z₀
    let S : Finset L :=
      Finset.univ.filter (fun z : L => z₀ ≤ z ∧ z ≤ x ∧ ¬ j ≤ z)
    have hz₀S : z₀ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, le_rfl, hz₀_le_x, hj_not_z₀⟩
    rcases Finset.exists_max_image S downCard ⟨z₀, hz₀S⟩ with ⟨y, hyS, hymaxS⟩
    rcases (Finset.mem_filter.mp hyS).2 with ⟨hz₀y, hyx, hjy⟩
    have hymax : ∀ z : L, y < z → z ≤ x → j ≤ z := by
      intro z hyz hzx
      by_contra hjz
      have hzS : z ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans hz₀y hyz.le, hzx, hjz⟩
      exact not_lt_of_ge (hymaxS z hzS) (downCard_lt_of_lt hyz)
    rcases (obstruction_of_maximal_avoider husm hjx hcov hyx hjy hymax).2.2 with
      ⟨q, hq_irr, hq_natom, hqx, hq_not_yj, _, hqpred_not_y, _⟩
    have hq_not_j : ¬ q ≤ j := fun hqj => hq_not_yj (le_trans hqj le_sup_right)
    have hqF : q ∈ F :=
      Finset.mem_filter.mpr ⟨mem_supIrredFinset.mpr hq_irr, hq_natom, hqx, hq_not_j⟩
    have hqpred_le_z₀ : lowerPred q ≤ z₀ := Finset.le_sup (f := lowerPred) hqF
    exact hqpred_not_y (le_trans hqpred_le_z₀ hz₀y)

/-- Any join-irreducible `j ∈ J(L)` whose lower cover dominates `lowerPred q` for every non-atom
join-irreducible `q ∈ J(L) \ A(L)` not less than or equal to `j` belongs to `D(L)` and satisfies
`2 * |↑j| ≤ |L|`. -/
theorem two_mul_card_upperFilter_le_of_predecessor_dominated
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j)
    (hdom : ∀ q : L, SupIrred q → ¬ IsAtom q → q ≤ j ∨ lowerPred q ≤ lowerPred j) :
    2 * (upperFilter j).card ≤ Fintype.card L := by
  apply two_mul_card_upperFilter_le_of_forall_exists_covBy
  intro x hjx
  rcases exists_covBy_not_le_or_le_sup_lowerPred husm hjx with hcov | hle
  · exact hcov
  · exfalso
    have hsup_le :
        ((supIrredFinset L).filter
          (fun q => ¬ IsAtom q ∧ q ≤ x ∧ ¬ q ≤ j)).sup lowerPred ≤ lowerPred j := by
      apply Finset.sup_le
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_mem, hq_natom, _, hq_not_j⟩
      rcases hdom q (mem_supIrredFinset.mp hq_mem) hq_natom with hqj | hpred
      · exact False.elim (hq_not_j hqj)
      · exact hpred
    exact not_le_of_gt (lowerPred_lt hj) (le_trans hle hsup_le)

/-- In any finite geometric (atomistic upper semimodular) lattice, every join-irreducible element
is an atom. -/
lemma isAtom_of_supIrred_of_isAtomistic [IsAtomistic L] {j : L} (hj : SupIrred j) :
    IsAtom j := by
  by_contra hnot
  rcases IsAtomistic.isLUB_atoms j with ⟨s, hLUB, hs_atoms⟩
  have hall_le_pred : ∀ a ∈ s, a ≤ lowerPred j := by
    intro a ha
    have hatom : IsAtom a := hs_atoms a ha
    have haj : a ≤ j := hLUB.1 ha
    rcases eq_or_lt_of_le haj with rfl | halt
    · exact False.elim (hnot hatom)
    · exact (le_lowerPred_iff_lt hj).mpr halt
  exact not_le_of_gt (lowerPred_lt hj) (hLUB.2 hall_le_pred)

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

end PredecessorObstruction

/-! ### Exact `1/2` Resolution for `|max(J(L) \ A(L))| ≤ 2` and Width-`≤ 2` Non-Atom Posets -/

section MaximalNonAtoms

variable {L : Type*} [Lattice L] [OrderBot L] [Fintype L]

/-- The `Finset` `J(L) \ A(L)` of non-atom join-irreducible elements of `L`. -/
noncomputable def nonAtomSupIrredFinset (L : Type*) [Lattice L] [OrderBot L] [Fintype L] :
    Finset L :=
  (supIrredFinset L).filter (fun q => ¬ IsAtom q)

/-- The `Finset` `max(J(L) \ A(L))` of maximal non-atom join-irreducible elements of `L`. -/
noncomputable def maxNonAtoms (L : Type*) [Lattice L] [OrderBot L] [Fintype L] :
    Finset L :=
  (nonAtomSupIrredFinset L).filter
    (fun m => ∀ q ∈ nonAtomSupIrredFinset L, m ≤ q → q = m)

@[simp]
lemma mem_nonAtomSupIrredFinset {q : L} :
    q ∈ nonAtomSupIrredFinset L ↔ SupIrred q ∧ ¬ IsAtom q := by
  simp [nonAtomSupIrredFinset]

@[simp]
lemma mem_maxNonAtoms {m : L} :
    m ∈ maxNonAtoms L ↔
      m ∈ nonAtomSupIrredFinset L ∧ ∀ q ∈ nonAtomSupIrredFinset L, m ≤ q → q = m := by
  simp [maxNonAtoms]

/-- Every non-atom join-irreducible lies below some maximal non-atom join-irreducible. -/
lemma exists_mem_maxNonAtoms_ge {q : L} (hq : q ∈ nonAtomSupIrredFinset L) :
    ∃ m ∈ maxNonAtoms L, q ≤ m := by
  let above : Finset L := (nonAtomSupIrredFinset L).filter (fun r => q ≤ r)
  have hne : above.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, le_rfl⟩⟩
  rcases Finset.exists_max_image above downCard hne with ⟨m, hm_ab, hm_max⟩
  rcases Finset.mem_filter.mp hm_ab with ⟨hm_na, hqm⟩
  refine ⟨m, mem_maxNonAtoms.mpr ⟨hm_na, ?_⟩, hqm⟩
  intro r hr hmr
  by_contra hne_rm
  have hlt : m < r := lt_of_le_of_ne hmr (Ne.symm hne_rm)
  have hr_ab : r ∈ above := Finset.mem_filter.mpr ⟨hr, le_trans hqm hmr⟩
  exact not_lt_of_ge (hm_max r hr_ab) (downCard_lt_of_lt hlt)

/-- **Pointwise `D(L)` Membership and Exact `1/2` Bound for `|max(J(L) \ A(L))| ≤ 2`**:
In any finite upper semimodular lattice `L` with at most two maximal non-atom join-irreducibles,
*every* maximal non-atom join-irreducible `m ∈ max(J(L) \ A(L))` belongs to `D(L)` and satisfies
`2 * |↑m| ≤ |L|`. -/
theorem mem_dl_and_two_mul_card_upperFilter_le_of_card_maxNonAtoms_le_two
    (husm : IsUpperSemimodular L) (hcard_max : (maxNonAtoms L).card ≤ 2)
    {m : L} (hm : m ∈ maxNonAtoms L) :
    (∀ x : L, m ≤ x → ∃ y : L, y ⋖ x ∧ ¬ m ≤ y) ∧
      2 * (upperFilter m).card ≤ Fintype.card L := by
  have hm_props := mem_maxNonAtoms.mp hm
  have hm_irr : SupIrred m := (mem_nonAtomSupIrredFinset.mp hm_props.1).1
  have hdl : ∀ x : L, m ≤ x → ∃ y : L, y ⋖ x ∧ ¬ m ≤ y := by
    intro x hmx
    rcases exists_covBy_not_le_or_le_sup_lowerPred husm hmx with hcov | hle
    · exact hcov
    · exfalso
      let rest : Finset L := (maxNonAtoms L).erase m
      have hrest_card : rest.card ≤ 1 := by
        dsimp [rest]
        have hpos := Finset.card_erase_lt_of_mem hm
        omega
      by_cases hrest_ne : rest.Nonempty
      · rcases hrest_ne with ⟨m₂, hm₂_rest⟩
        have hrest_sub : ∀ r ∈ rest, r = m₂ := by
          intro r hr
          by_contra hne
          have hpair : ({r, m₂} : Finset L) ⊆ rest := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz2
            · exact hr
            · rw [Finset.mem_singleton.mp hz2]
              exact hm₂_rest
          have h2 : 2 ≤ rest.card := by
            calc
              2 = ({r, m₂} : Finset L).card := (Finset.card_pair hne).symm
              _ ≤ rest.card := Finset.card_le_card hpair
          omega
        rcases Finset.mem_erase.mp hm₂_rest with ⟨hm₂_ne, hm₂_max⟩
        have hm₂_irr : SupIrred m₂ :=
          (mem_nonAtomSupIrredFinset.mp (mem_maxNonAtoms.mp hm₂_max).1).1
        have hsup_le :
            ((supIrredFinset L).filter
              (fun q => ¬ IsAtom q ∧ q ≤ x ∧ ¬ q ≤ m)).sup lowerPred ≤ lowerPred m₂ := by
          apply Finset.sup_le
          intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hq_mem, hq_natom, _, hq_not_m⟩
          have hq_na : q ∈ nonAtomSupIrredFinset L :=
            mem_nonAtomSupIrredFinset.mpr ⟨mem_supIrredFinset.mp hq_mem, hq_natom⟩
          rcases exists_mem_maxNonAtoms_ge hq_na with ⟨m', hm'_max, hqm'⟩
          have hm'_ne_m : m' ≠ m := fun heq => hq_not_m (heq ▸ hqm')
          have hm'_eq_m₂ : m' = m₂ :=
            hrest_sub m' (Finset.mem_erase.mpr ⟨hm'_ne_m, hm'_max⟩)
          have hq_le_m₂ : q ≤ m₂ := hm'_eq_m₂ ▸ hqm'
          have hq_irr : SupIrred q := mem_supIrredFinset.mp hq_mem
          exact (le_lowerPred_iff_lt hm₂_irr).mpr (lt_of_lt_of_le (lowerPred_lt hq_irr) hq_le_m₂)
        have hm_lt_m₂ : m < m₂ := lt_of_le_of_lt (le_trans hle hsup_le) (lowerPred_lt hm₂_irr)
        have heq := hm_props.2 m₂ (mem_maxNonAtoms.mp hm₂_max).1 hm_lt_m₂.le
        exact hm₂_ne heq
      · rw [Finset.not_nonempty_iff_eq_empty] at hrest_ne
        have hemp_filter :
            (supIrredFinset L).filter (fun q => ¬ IsAtom q ∧ q ≤ x ∧ ¬ q ≤ m) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro q hq hcond
          have hq_na : q ∈ nonAtomSupIrredFinset L :=
            mem_nonAtomSupIrredFinset.mpr ⟨mem_supIrredFinset.mp hq, hcond.1⟩
          rcases exists_mem_maxNonAtoms_ge hq_na with ⟨m', hm'_max, hqm'⟩
          have hm'_ne_m : m' ≠ m := fun heq => hcond.2.2 (heq ▸ hqm')
          have hm'_in_rest : m' ∈ rest := Finset.mem_erase.mpr ⟨hm'_ne_m, hm'_max⟩
          rw [hrest_ne] at hm'_in_rest
          simp at hm'_in_rest
        rw [hemp_filter] at hle
        simp at hle
        exact (bot_lt_of_supIrred hm_irr).ne' hle
  exact ⟨hdl, two_mul_card_upperFilter_le_of_forall_exists_covBy hdl⟩

/-- **Unconditional Exact `1/2` Resolution for Upper Semimodular Lattices with
`|max(J(L) \ A(L))| ≤ 2`**:
Every finite upper semimodular lattice `L` with `2 ≤ |L|` and at most two maximal non-atom
join-irreducibles satisfies Frankl's exact `1/2` bound (both on `L` and on its canonical
union-closed set family `dualOrderIdealFamily L`). -/
theorem exists_supIrred_two_mul_card_upperFilter_le_of_card_maxNonAtoms_le_two
    (husm : IsUpperSemimodular L) (hcard : 2 ≤ Fintype.card L)
    (hcard_max : (maxNonAtoms L).card ≤ 2) :
    ∃ j : L,
      SupIrred j ∧
        2 * (upperFilter j).card ≤ Fintype.card L ∧
        (dualOrderIdealFamily L).card ≤
          2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card := by
  by_cases hne : (nonAtomSupIrredFinset L).Nonempty
  · rcases hne with ⟨q, hq⟩
    rcases exists_mem_maxNonAtoms_ge hq with ⟨m, hm, _⟩
    have hm_irr : SupIrred m :=
      (mem_nonAtomSupIrredFinset.mp (mem_maxNonAtoms.mp hm).1).1
    have hhalf :=
      (mem_dl_and_two_mul_card_upperFilter_le_of_card_maxNonAtoms_le_two husm hcard_max hm).2
    exact ⟨m, hm_irr, hhalf, (frankl_dualOrderIdealFamily_iff hm_irr).mpr hhalf⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rcases exists_supIrred_of_two_le_card hcard with ⟨j, hj⟩
    have hhalf : 2 * (upperFilter j).card ≤ Fintype.card L := by
      apply two_mul_card_upperFilter_le_of_predecessor_dominated husm hj
      intro q hq hq_natom
      exfalso
      have hq_mem : q ∈ nonAtomSupIrredFinset L :=
        mem_nonAtomSupIrredFinset.mpr ⟨hq, hq_natom⟩
      rw [hne] at hq_mem
      simp at hq_mem
    exact ⟨j, hj, hhalf, (frankl_dualOrderIdealFamily_iff hj).mpr hhalf⟩

/-- If `J(L) \ A(L)` contains no 3-element antichain (Dilworth width `≤ 2`), then
`|max(J(L) \ A(L))| ≤ 2`. -/
lemma card_maxNonAtoms_le_two_of_no_three_antichain
    (hwidth2 : ∀ a ∈ nonAtomSupIrredFinset L, ∀ b ∈ nonAtomSupIrredFinset L,
      ∀ c ∈ nonAtomSupIrredFinset L,
        a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b) :
    (maxNonAtoms L).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ (maxNonAtoms L).card := by omega
  have hne1 : (maxNonAtoms L).Nonempty := Finset.card_pos.mp (by omega)
  rcases hne1 with ⟨a, ha⟩
  have hcard2 : 2 ≤ ((maxNonAtoms L).erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hne2 : ((maxNonAtoms L).erase a).Nonempty := Finset.card_pos.mp (by omega)
  rcases hne2 with ⟨b, hb_er⟩
  have hcard1 : 1 ≤ (((maxNonAtoms L).erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb_er]
    omega
  have hne3 : (((maxNonAtoms L).erase a).erase b).Nonempty := Finset.card_pos.mp hcard1
  rcases hne3 with ⟨c, hc_er2⟩
  rcases Finset.mem_erase.mp hb_er with ⟨hba, hb⟩
  rcases Finset.mem_erase.mp hc_er2 with ⟨hcb, hc_er1⟩
  rcases Finset.mem_erase.mp hc_er1 with ⟨hca, hc⟩
  have ha_p := mem_maxNonAtoms.mp ha
  have hb_p := mem_maxNonAtoms.mp hb
  have hc_p := mem_maxNonAtoms.mp hc
  rcases hwidth2 a ha_p.1 b hb_p.1 c hc_p.1 with hab | hba' | hac | hca' | hbc | hcb'
  · exact hba (ha_p.2 b hb_p.1 hab)
  · exact hba.symm (hb_p.2 a ha_p.1 hba')
  · exact hca (ha_p.2 c hc_p.1 hac)
  · exact hca.symm (hc_p.2 a ha_p.1 hca')
  · exact hcb (hb_p.2 c hc_p.1 hbc)
  · exact hcb.symm (hc_p.2 b hb_p.1 hcb')

/-- **Exact `1/2` Resolution for Upper Semimodular Lattices with Width-`≤ 2` Non-Atom
Join-Irreducibles** (no 3-element antichain in `J(L) \ A(L)`). -/
theorem exists_supIrred_two_mul_card_upperFilter_le_of_nonAtom_width_le_two
    (husm : IsUpperSemimodular L) (hcard : 2 ≤ Fintype.card L)
    (hwidth2 : ∀ a ∈ nonAtomSupIrredFinset L, ∀ b ∈ nonAtomSupIrredFinset L,
      ∀ c ∈ nonAtomSupIrredFinset L,
        a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b) :
    ∃ j : L,
      SupIrred j ∧
        2 * (upperFilter j).card ≤ Fintype.card L ∧
        (dualOrderIdealFamily L).card ≤
          2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card :=
  exists_supIrred_two_mul_card_upperFilter_le_of_card_maxNonAtoms_le_two husm hcard
    (card_maxNonAtoms_le_two_of_no_three_antichain hwidth2)

/-- **Exact `1/2` Resolution for Upper Semimodular Lattices Whose Non-Atom Join-Irreducibles
Are Covered by Two Chains** (`J(L) \ A(L) ⊆ C₁ ∪ C₂`). -/
theorem exists_supIrred_two_mul_card_upperFilter_le_of_nonAtom_two_chains
    (husm : IsUpperSemimodular L) (hcard : 2 ≤ Fintype.card L)
    {C₁ C₂ : Set L} (hC₁ : IsChain (· ≤ ·) C₁) (hC₂ : IsChain (· ≤ ·) C₂)
    (hcov : {q : L | SupIrred q ∧ ¬ IsAtom q} ⊆ C₁ ∪ C₂) :
    ∃ j : L,
      SupIrred j ∧
        2 * (upperFilter j).card ≤ Fintype.card L ∧
        (dualOrderIdealFamily L).card ≤
          2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card := by
  apply exists_supIrred_two_mul_card_upperFilter_le_of_nonAtom_width_le_two husm hcard
  intro a ha b hb c hc
  have ha' : a ∈ C₁ ∪ C₂ := hcov (mem_nonAtomSupIrredFinset.mp ha)
  have hb' : b ∈ C₁ ∪ C₂ := hcov (mem_nonAtomSupIrredFinset.mp hb)
  have hc' : c ∈ C₁ ∪ C₂ := hcov (mem_nonAtomSupIrredFinset.mp hc)
  by_cases hab : a = b
  · exact Or.inl hab.le
  · by_cases hac : a = c
    · exact Or.inr (Or.inr (Or.inl hac.le))
    · by_cases hbc : b = c
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbc.le))))
      · rcases ha' with ha1 | ha2 <;> rcases hb' with hb1 | hb2 <;> rcases hc' with hc1 | hc2
        · rcases hC₁ ha1 hb1 hab with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases hC₁ ha1 hb1 hab with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases hC₁ ha1 hc1 hac with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · rcases hC₂ hb2 hc2 hbc with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · rcases hC₁ hb1 hc1 hbc with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · rcases hC₂ ha2 hc2 hac with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · rcases hC₂ ha2 hb2 hab with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases hC₂ ha2 hb2 hab with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)

end MaximalNonAtoms

/-! ### Universal Surplus-Before-Deficit and Exact `1/2` Theorems Beyond `D(L)` -/

section SurplusBeforeDeficit

variable {L : Type*} [Lattice L] [OrderBot L] [Fintype L]

omit [OrderBot L] in
/-- Every join-irreducible `j ∈ J(L)` minimizing `|↑j|` over `J(L)` is automatically maximal in
`(J(L), ≤)`. -/
theorem maximal_supIrred_of_min_upperFilter {j : L}
    (hmin : ∀ q ∈ supIrredFinset L, (upperFilter j).card ≤ (upperFilter q).card) :
    ∀ q : L, SupIrred q → j ≤ q → q = j := by
  intro q hq hjq
  have hsub : upperFilter q ⊆ upperFilter j := by
    intro x hx
    exact mem_upperFilter.mpr (le_trans hjq (mem_upperFilter.mp hx))
  have hcard_le : (upperFilter j).card ≤ (upperFilter q).card :=
    hmin q (mem_supIrredFinset.mpr hq)
  have heq : upperFilter q = upperFilter j :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  have hjm : j ∈ upperFilter j := mem_upperFilter.mpr le_rfl
  rw [← heq, mem_upperFilter] at hjm
  exact le_antisymm hjm hjq

/-- Strong-induction descent: if `s ≥ j` has a `j`-avoiding lower cover `w ⋖ s` together with a
`j`-avoiding element `a ≤ s` not below `w`, and no join-irreducible strictly exceeds `j`, then some
`s' ≤ s` in `↑j` admits at least two distinct `j`-avoiding lower covers (`s' ∈ surplusUpperFilter j`). -/
theorem exists_mem_surplusUpperFilter_le_of_witness
    (husm : IsUpperSemimodular L) {j : L}
    (hj_max : ∀ q : L, SupIrred q → j ≤ q → q = j)
    {s w a : L} (hjs : j ≤ s) (hw_cov : w ⋖ s) (hjw : ¬ j ≤ w)
    (has : a ≤ s) (hja : ¬ j ≤ a) (haw : ¬ a ≤ w) :
    ∃ s' ∈ surplusUpperFilter j, s' ≤ s := by
  suffices ∀ n : ℕ, ∀ s₀ w₀ a₀ : L, downCard s₀ = n →
      j ≤ s₀ → w₀ ⋖ s₀ → ¬ j ≤ w₀ → a₀ ≤ s₀ → ¬ j ≤ a₀ → ¬ a₀ ≤ w₀ →
      ∃ s' ∈ surplusUpperFilter j, s' ≤ s₀ by
    exact this (downCard s) s w a rfl hjs hw_cov hjw has hja haw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s₀ w₀ a₀ hsn hjs₀ hw₀_cov hjw₀ ha₀s₀ hja₀ ha₀w₀
    let S : Finset L :=
      Finset.univ.filter (fun z : L => a₀ ≤ z ∧ z ≤ s₀ ∧ ¬ j ≤ z)
    have ha₀S : a₀ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, le_rfl, ha₀s₀, hja₀⟩
    rcases Finset.exists_max_image S downCard ⟨a₀, ha₀S⟩ with ⟨w', hw'S, hw'maxS⟩
    rcases (Finset.mem_filter.mp hw'S).2 with ⟨ha₀w', hw's₀, hjw'⟩
    have hw'max : ∀ z : L, w' < z → z ≤ s₀ → j ≤ z := by
      intro z hw'z hzs₀
      by_contra hjz
      have hzS : z ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans ha₀w' hw'z.le, hzs₀, hjz⟩
      exact not_lt_of_ge (hw'maxS z hzS) (downCard_lt_of_lt hw'z)
    have hw'_cov : w' ⋖ w' ⊔ j :=
      covBy_sup_of_maximal_avoider husm hjs₀ hw's₀ hjw' hw'max
    rcases eq_or_lt_of_le (sup_le hw's₀ hjs₀) with heq | hlt
    · refine ⟨s₀, ?_, le_rfl⟩
      rw [mem_surplusUpperFilter_iff]
      refine ⟨hjs₀, w₀, w', ?_, hw₀_cov, heq ▸ hw'_cov, hjw₀, hjw'⟩
      intro hww'
      exact ha₀w₀ (hww' ▸ ha₀w')
    · rcases (obstruction_of_maximal_avoider_of_sup_lt husm hjs₀ hw's₀ hjw' hw'max hlt).2 with
        ⟨q, hq_irr, _, _, _, hqpred_le, hqpred_not_w', _⟩
      have hj_not_qpred : ¬ j ≤ lowerPred q := by
        intro hj_le_qpred
        have hj_lt_q : j < q := lt_of_le_of_lt hj_le_qpred (lowerPred_lt hq_irr)
        have hqj := hj_max q hq_irr hj_lt_q.le
        exact hj_lt_q.ne hqj.symm
      have hcard_lt : downCard (w' ⊔ j) < n := hsn ▸ downCard_lt_of_lt hlt
      rcases ih (downCard (w' ⊔ j)) hcard_lt (w' ⊔ j) w' (lowerPred q) rfl
          le_sup_right hw'_cov hjw' hqpred_le hj_not_qpred hqpred_not_w' with
        ⟨s', hs'_surp, hs'_le⟩
      exact ⟨s', hs'_surp, le_trans hs'_le hlt.le⟩

/-- **Universal Surplus-Before-Deficit Theorem**:
In any finite upper semimodular lattice `L`, for every maximal join-irreducible `j ∈ max(J(L))`
and every deficit element `x ∈ deficitUpperFilter j` (where `D(L)` fails at `x`), there exists a
strictly smaller element `s ∈ surplusUpperFilter j` (`j ≤ s < x`) with at least two distinct
`j`-avoiding lower covers. -/
theorem exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter
    (husm : IsUpperSemimodular L) {j x : L} (hj : SupIrred j)
    (hj_max : ∀ q : L, SupIrred q → j ≤ q → q = j)
    (hx : x ∈ deficitUpperFilter j) :
    ∃ s ∈ surplusUpperFilter j, s < x := by
  rcases mem_deficitUpperFilter_iff.mp hx with ⟨hjx, hno_cov⟩
  let S : Finset L :=
    Finset.univ.filter (fun z : L => lowerPred j ≤ z ∧ z ≤ x ∧ ¬ j ≤ z)
  have hpredS : lowerPred j ∈ S :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_rfl, le_trans (lowerPred_lt hj).le hjx,
        not_le_of_gt (lowerPred_lt hj)⟩
  rcases Finset.exists_max_image S downCard ⟨lowerPred j, hpredS⟩ with ⟨y₁, hy₁S, hy₁maxS⟩
  rcases (Finset.mem_filter.mp hy₁S).2 with ⟨hjpred_y₁, hy₁x, hjy₁⟩
  have hy₁max : ∀ z : L, y₁ < z → z ≤ x → j ≤ z := by
    intro z hy₁z hzx
    by_contra hjz
    have hzS : z ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans hjpred_y₁ hy₁z.le, hzx, hjz⟩
    exact not_lt_of_ge (hy₁maxS z hzS) (downCard_lt_of_lt hy₁z)
  rcases obstruction_of_maximal_avoider husm hjx hno_cov hy₁x hjy₁ hy₁max with
    ⟨hy₁_cov, hy₁j_lt_x, ⟨q, hq_irr, _, _, _, hqpred_le, hqpred_not_y₁, _⟩⟩
  have hj_not_qpred : ¬ j ≤ lowerPred q := by
    intro hj_le_qpred
    have hj_lt_q : j < q := lt_of_le_of_lt hj_le_qpred (lowerPred_lt hq_irr)
    exact hj_lt_q.ne (hj_max q hq_irr hj_lt_q.le).symm
  rcases exists_mem_surplusUpperFilter_le_of_witness husm hj_max le_sup_right hy₁_cov hjy₁
      hqpred_le hj_not_qpred hqpred_not_y₁ with ⟨s, hs_surp, hs_le⟩
  exact ⟨s, hs_surp, lt_of_le_of_lt hs_le hy₁j_lt_x⟩

/-- **Unconditional Exact `1/2` Bound Beyond `D(L)` for Maximal Join-Irreducibles with At Most One
Deficit Element**:
In any finite upper semimodular lattice `L`, every maximal join-irreducible `j ∈ max(J(L))` with
`|deficitUpperFilter j| ≤ 1` satisfies `|↑j| ≤ |∂(↑j)|` and `2 * |↑j| ≤ |L|` (even when
`J(L) ∩ D(L) = ∅` and Joshi–Waphare's `1' = ⊤`, as in `Z3-109`). -/
theorem two_mul_card_upperFilter_le_of_maximal_supIrred_of_card_deficit_le_one
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j)
    (hj_max : ∀ q : L, SupIrred q → j ≤ q → q = j)
    (hdef : (deficitUpperFilter j).card ≤ 1) :
    (upperFilter j).card ≤ (boundaryCovers j).card ∧
      2 * (upperFilter j).card ≤ Fintype.card L ∧
      (dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card := by
  have hdef_le_surp : (deficitUpperFilter j).card ≤ (surplusUpperFilter j).card := by
    by_cases hne : (deficitUpperFilter j).Nonempty
    · rcases hne with ⟨x, hx⟩
      rcases exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter husm hj hj_max hx with
        ⟨s, hs, _⟩
      have hpos : 1 ≤ (surplusUpperFilter j).card := Finset.card_pos.mpr ⟨s, hs⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      simp
  have hbd : (upperFilter j).card ≤ (boundaryCovers j).card := by
    have hacc := card_upperFilter_add_surplus_le_boundaryCovers_add_deficit j
    omega
  have hhalf : 2 * (upperFilter j).card ≤ Fintype.card L :=
    two_mul_card_upperFilter_le_of_le_boundaryCovers hbd
  exact ⟨hbd, hhalf, (frankl_dualOrderIdealFamily_iff hj).mpr hhalf⟩

/-- **Minimum-Filter Exact `1/2` Corollary Beyond `D(L)`**:
Any minimum-filter join-irreducible `j* ∈ argmin_{q ∈ J(L)} |↑q|` with `|deficitUpperFilter j*| ≤ 1`
(such as all three minimum-filter elements of `Z3-109` and the unique minimum-filter element of
`Locker-251`) unconditionally satisfies `|↑j*| ≤ |∂(↑j*)|` and `2 * |↑j*| ≤ |L|`. -/
theorem two_mul_card_upperFilter_le_of_min_upperFilter_of_card_deficit_le_one
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j)
    (hmin : ∀ q ∈ supIrredFinset L, (upperFilter j).card ≤ (upperFilter q).card)
    (hdef : (deficitUpperFilter j).card ≤ 1) :
    (upperFilter j).card ≤ (boundaryCovers j).card ∧
      2 * (upperFilter j).card ≤ Fintype.card L ∧
      (dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card :=
  two_mul_card_upperFilter_le_of_maximal_supIrred_of_card_deficit_le_one husm hj
    (maximal_supIrred_of_min_upperFilter hmin) hdef

/-- A join-irreducible element `j` has a unique lower cover (`lowerPred j`), so `j` itself never
belongs to `surplusUpperFilter j`. -/
lemma not_mem_surplusUpperFilter_self {j : L} (hj : SupIrred j) :
    j ∉ surplusUpperFilter j := by
  intro hmem
  rcases (mem_surplusUpperFilter_iff.mp hmem).2 with ⟨y₁, y₂, hne, hc₁, hc₂, _, _⟩
  have hy₁ : y₁ = lowerPred j := (covBy_iff_eq_lowerPred hj).mp hc₁
  have hy₂ : y₂ = lowerPred j := (covBy_iff_eq_lowerPred hj).mp hc₂
  exact hne (hy₁.trans hy₂.symm)

/-- **Surplus-Multiplicity Capacity Theorem**:
Let `σ : L → L` assign each deficit `x ∈ deficitUpperFilter j` to a surplus witness
`σ x ∈ surplusUpperFilter j` (such as a descent witness `σ x < x` guaranteed by
`exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter` for `j ∈ max(J(L))`). Whenever each
surplus element `s ∈ surplusUpperFilter j` receives at most `|boundaryLowerCovers j s| - 1`
deficits, `|↑j| ≤ |∂(↑j)|` and `2 * |↑j| ≤ |L|` hold for arbitrarily many deficits. -/
theorem two_mul_card_upperFilter_le_of_surplus_multiplicity_le_excess
    {j : L} (hj : SupIrred j) (σ : L → L)
    (hσ_mem : ∀ x ∈ deficitUpperFilter j, σ x ∈ surplusUpperFilter j)
    (hσ_cap : ∀ s ∈ surplusUpperFilter j,
      ((deficitUpperFilter j).filter (fun x => σ x = s)).card ≤
        (boundaryLowerCovers j s).card - 1) :
    (upperFilter j).card ≤ (boundaryCovers j).card ∧
      2 * (upperFilter j).card ≤ Fintype.card L ∧
      (dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card := by
  have hfiber :
      (deficitUpperFilter j).card =
        ∑ s ∈ surplusUpperFilter j,
          ((deficitUpperFilter j).filter (fun x => σ x = s)).card :=
    Finset.card_eq_sum_card_fiberwise hσ_mem
  have hle :
      (deficitUpperFilter j).card ≤
        ∑ s ∈ surplusUpperFilter j, ((boundaryLowerCovers j s).card - 1) := by
    rw [hfiber]
    exact Finset.sum_le_sum hσ_cap
  rcases two_mul_card_upperFilter_le_of_card_deficit_le_sum_surplusExcess hle with ⟨hbd, hhalf⟩
  exact ⟨hbd, hhalf, (frankl_dualOrderIdealFamily_iff hj).mpr hhalf⟩

/-- **Unconditional Multi-Deficit Exact `1/2` Bound Under Meet-Separated Deficits**:
In any finite upper semimodular lattice `L`, let `j ∈ max(J(L))` be a maximal join-irreducible
with arbitrarily many deficits (`|deficitUpperFilter j|` unrestricted). If no surplus element lies
below the meet `x₁ ⊓ x₂` of two distinct deficits `x₁ ≠ x₂`, then `exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter`
injects `deficitUpperFilter j` into `surplusUpperFilter j`, yielding `|deficit(j)| ≤ |surplus(j)|`,
`|↑j| ≤ |∂(↑j)|`, and `2 * |↑j| ≤ |L|` unconditionally. -/
theorem two_mul_card_upperFilter_le_of_maximal_supIrred_of_pairwise_inf_not_ge_surplus
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j)
    (hj_max : ∀ q : L, SupIrred q → j ≤ q → q = j)
    (hsep : ∀ x₁ ∈ deficitUpperFilter j, ∀ x₂ ∈ deficitUpperFilter j, x₁ ≠ x₂ →
      ∀ s ∈ surplusUpperFilter j, ¬ s ≤ x₁ ⊓ x₂) :
    (deficitUpperFilter j).card ≤ (surplusUpperFilter j).card ∧
      (upperFilter j).card ≤ (boundaryCovers j).card ∧
      2 * (upperFilter j).card ≤ Fintype.card L ∧
      (dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card := by
  classical
  let σ : L → L := fun x =>
    if hx : x ∈ deficitUpperFilter j then
      Classical.choose
        (exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter husm hj hj_max hx)
    else j
  have hσ_spec : ∀ x (hx : x ∈ deficitUpperFilter j),
      σ x ∈ surplusUpperFilter j ∧ σ x < x := by
    intro x hx
    simp only [σ, hx, ↓reduceDIte]
    exact Classical.choose_spec
      (exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter husm hj hj_max hx)
  have hσ_maps : Set.MapsTo σ (deficitUpperFilter j : Set L) (surplusUpperFilter j : Set L) := by
    intro x hx
    exact (hσ_spec x hx).1
  have hσ_inj : Set.InjOn σ (deficitUpperFilter j : Set L) := by
    intro x₁ hx₁ x₂ hx₂ heq
    by_contra hne
    have hs_mem : σ x₁ ∈ surplusUpperFilter j := (hσ_spec x₁ hx₁).1
    have hs_le₁ : σ x₁ ≤ x₁ := (hσ_spec x₁ hx₁).2.le
    have hs_le₂ : σ x₁ ≤ x₂ := heq ▸ (hσ_spec x₂ hx₂).2.le
    exact hsep x₁ hx₁ x₂ hx₂ hne (σ x₁) hs_mem (le_inf hs_le₁ hs_le₂)
  have hcard : (deficitUpperFilter j).card ≤ (surplusUpperFilter j).card :=
    Finset.card_le_card_of_injOn σ hσ_maps hσ_inj
  have hbd : (upperFilter j).card ≤ (boundaryCovers j).card := by
    have hacc := card_upperFilter_add_surplus_le_boundaryCovers_add_deficit j
    omega
  have hhalf : 2 * (upperFilter j).card ≤ Fintype.card L :=
    two_mul_card_upperFilter_le_of_le_boundaryCovers hbd
  exact ⟨hcard, hbd, hhalf, (frankl_dualOrderIdealFamily_iff hj).mpr hhalf⟩

/-- **Minimum-Filter Multi-Deficit Exact `1/2` Corollary Under Meet-Separated Deficits**:
Any minimum-filter join-irreducible `j* ∈ argmin_{q ∈ J(L)} |↑q|` whose distinct deficits share no
common surplus lower bound (such as all six two-deficit minimum-filter elements of `MeetSepZ3-1841`,
and vacuously all single-deficit cases) unconditionally satisfies `|↑j*| ≤ |∂(↑j*)|` and
`2 * |↑j*| ≤ |L|`. -/
theorem two_mul_card_upperFilter_le_of_min_upperFilter_of_pairwise_inf_not_ge_surplus
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j)
    (hmin : ∀ q ∈ supIrredFinset L, (upperFilter j).card ≤ (upperFilter q).card)
    (hsep : ∀ x₁ ∈ deficitUpperFilter j, ∀ x₂ ∈ deficitUpperFilter j, x₁ ≠ x₂ →
      ∀ s ∈ surplusUpperFilter j, ¬ s ≤ x₁ ⊓ x₂) :
    (deficitUpperFilter j).card ≤ (surplusUpperFilter j).card ∧
      (upperFilter j).card ≤ (boundaryCovers j).card ∧
      2 * (upperFilter j).card ≤ Fintype.card L ∧
      (dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card :=
  two_mul_card_upperFilter_le_of_maximal_supIrred_of_pairwise_inf_not_ge_surplus husm hj
    (maximal_supIrred_of_min_upperFilter hmin) hsep

/-- **Unconditional Multi-Deficit Exact `1/2` Bound When Distinct Deficits Meet at `j`**:
Since `j ∉ surplusUpperFilter j` (`not_mem_surplusUpperFilter_self`), whenever every pair of
distinct deficits `x₁ ≠ x₂` of `j ∈ max(J(L))` satisfies `x₁ ⊓ x₂ = j`, one has
`|deficit(j)| ≤ |surplus(j)|`, `|↑j| ≤ |∂(↑j)|`, and `2 * |↑j| ≤ |L|` unconditionally. -/
theorem two_mul_card_upperFilter_le_of_maximal_supIrred_of_pairwise_inf_deficit_eq
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j)
    (hj_max : ∀ q : L, SupIrred q → j ≤ q → q = j)
    (hinf : ∀ x₁ ∈ deficitUpperFilter j, ∀ x₂ ∈ deficitUpperFilter j, x₁ ≠ x₂ → x₁ ⊓ x₂ = j) :
    (deficitUpperFilter j).card ≤ (surplusUpperFilter j).card ∧
      (upperFilter j).card ≤ (boundaryCovers j).card ∧
      2 * (upperFilter j).card ≤ Fintype.card L ∧
      (dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card := by
  apply two_mul_card_upperFilter_le_of_maximal_supIrred_of_pairwise_inf_not_ge_surplus
    husm hj hj_max
  intro x₁ hx₁ x₂ hx₂ hne s hs hs_le
  rw [hinf x₁ hx₁ x₂ hx₂ hne] at hs_le
  have hjs : j ≤ s := (mem_surplusUpperFilter_iff.mp hs).1
  have hsj : s = j := le_antisymm hs_le hjs
  exact not_mem_surplusUpperFilter_self hj (hsj ▸ hs)

/-- Every element `y < lowerPred j` of a join-irreducible `j` avoids `j` and satisfies
`y ⊔ j = j` without covering `j`, hence lies in `nonBoundaryCompl j` (outside the image of `∂(↑j)`). -/
lemma mem_nonBoundaryCompl_of_lt_lowerPred {j y : L} (hj : SupIrred j)
    (hy : y < lowerPred j) : y ∈ nonBoundaryCompl j := by
  have hyj : y < j := lt_trans hy (lowerPred_lt hj)
  rw [mem_nonBoundaryCompl]
  refine ⟨not_le_of_gt hyj, ?_⟩
  rw [sup_eq_right.mpr hyj.le]
  intro hcov
  have heq : y = lowerPred j := (covBy_iff_eq_lowerPred hj).mp hcov
  exact hy.ne heq

/-- For any non-atom join-irreducible `j ∈ J(L) \ A(L)`, `⊥ < lowerPred j < j`, so `⊥` always lies
in `nonBoundaryCompl j` and provides at least `+1` unused complement slack (`1 ≤ |nonBoundaryCompl j|`). -/
lemma bot_mem_nonBoundaryCompl_of_not_isAtom {j : L} (hj : SupIrred j)
    (hna : ¬ IsAtom j) : ⊥ ∈ nonBoundaryCompl j ∧ 1 ≤ (nonBoundaryCompl j).card := by
  have hne : lowerPred j ≠ ⊥ := fun h => hna ((lowerPred_eq_bot_iff_isAtom hj).mp h)
  have hlt : ⊥ < lowerPred j := bot_lt_iff_ne_bot.mpr hne
  have hmem : ⊥ ∈ nonBoundaryCompl j := mem_nonBoundaryCompl_of_lt_lowerPred hj hlt
  exact ⟨hmem, Finset.card_pos.mpr ⟨⊥, hmem⟩⟩

/-- **Unconditional Two-Deficit Exact `1/2` Theorem for Non-Atom Maximal Join-Irreducibles**:
In any finite upper semimodular lattice `L`, every non-atom maximal join-irreducible
`j ∈ max(J(L)) \ A(L)` with `|deficitUpperFilter j| ≤ 2` unconditionally satisfies `2 * |↑j| ≤ |L|`
(even when two deficits share a single surplus witness and violate `|↑j| ≤ |∂(↑j)|`, as in
`TwinLock-15`, because `⊥ ∈ nonBoundaryCompl j` contributes the second unit of slack). -/
theorem two_mul_card_upperFilter_le_of_maximal_nonAtom_of_card_deficit_le_two
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j) (hna : ¬ IsAtom j)
    (hj_max : ∀ q : L, SupIrred q → j ≤ q → q = j)
    (hdef : (deficitUpperFilter j).card ≤ 2) :
    2 * (upperFilter j).card ≤ Fintype.card L ∧
      (dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card := by
  have hbot : 1 ≤ (nonBoundaryCompl j).card := (bot_mem_nonBoundaryCompl_of_not_isAtom hj hna).2
  have hhalf : 2 * (upperFilter j).card ≤ Fintype.card L := by
    rw [two_mul_card_upperFilter_le_iff_deficit_le_surplusExcess_add_nonBoundaryCompl]
    by_cases hne : (deficitUpperFilter j).Nonempty
    · rcases hne with ⟨x, hx⟩
      rcases exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter husm hj hj_max hx with
        ⟨s, hs, _⟩
      have hs_deg : 2 ≤ (boundaryLowerCovers j s).card :=
        (Finset.mem_filter.mp hs).2
      have hs_le :
          (boundaryLowerCovers j s).card - 1 ≤
            ∑ s' ∈ surplusUpperFilter j, ((boundaryLowerCovers j s').card - 1) :=
        Finset.single_le_sum (f := fun s' => (boundaryLowerCovers j s').card - 1)
          (fun _ _ => Nat.zero_le _) hs
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      simp
  exact ⟨hhalf, (frankl_dualOrderIdealFamily_iff hj).mpr hhalf⟩

/-- Deficits `x ∈ deficitUpperFilter j` strictly above `s` with no intermediate surplus element
`s' ∈ surplusUpperFilter j` satisfying `s < s' < x`. -/
noncomputable def directDeficits (j s : L) : Finset L :=
  (deficitUpperFilter j).filter
    (fun x => s < x ∧ ∀ s' ∈ surplusUpperFilter j, s < s' → ¬ s' < x)

/-- **Canonical Immediate-Surplus Descent Theorem**:
Every deficit `x ∈ deficitUpperFilter j` of a maximal join-irreducible `j ∈ max(J(L))` descends to
an immediate surplus element `s ∈ surplusUpperFilter j` (`s < x` with no intermediate surplus
`s < s' < x`, so `x ∈ directDeficits j s`). -/
theorem exists_mem_surplusUpperFilter_mem_directDeficits_of_mem_deficitUpperFilter
    (husm : IsUpperSemimodular L) {j x : L} (hj : SupIrred j)
    (hj_max : ∀ q : L, SupIrred q → j ≤ q → q = j)
    (hx : x ∈ deficitUpperFilter j) :
    ∃ s ∈ surplusUpperFilter j, x ∈ directDeficits j s := by
  let S : Finset L := (surplusUpperFilter j).filter (fun s => s < x)
  have hSne : S.Nonempty := by
    rcases exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter husm hj hj_max hx with
      ⟨s₀, hs₀, hlt₀⟩
    exact ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, hlt₀⟩⟩
  rcases Finset.exists_max_image S downCard hSne with ⟨s, hsS, hsmax⟩
  rcases Finset.mem_filter.mp hsS with ⟨hs_surp, hs_lt_x⟩
  refine ⟨s, hs_surp, Finset.mem_filter.mpr ⟨hx, hs_lt_x, ?_⟩⟩
  intro s' hs'_surp hss' hs'x
  have hs'S : s' ∈ S := Finset.mem_filter.mpr ⟨hs'_surp, hs'x⟩
  exact not_lt_of_ge (hsmax s' hs'S) (downCard_lt_of_lt hss')

/-- Every deficit of `j ∈ max(J(L))` is accounted for in `directDeficits j s` for at least one
`s ∈ surplusUpperFilter j`: `|deficit(j)| ≤ ∑_{s ∈ surplus(j)} |directDeficits j s|`. -/
theorem card_deficitUpperFilter_le_sum_directDeficits
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j)
    (hj_max : ∀ q : L, SupIrred q → j ≤ q → q = j) :
    (deficitUpperFilter j).card ≤
      ∑ s ∈ surplusUpperFilter j, (directDeficits j s).card := by
  classical
  let σ : L → L := fun x =>
    if hx : x ∈ deficitUpperFilter j then
      Classical.choose
        (exists_mem_surplusUpperFilter_mem_directDeficits_of_mem_deficitUpperFilter
          husm hj hj_max hx)
    else j
  have hσ_spec : ∀ x (hx : x ∈ deficitUpperFilter j),
      σ x ∈ surplusUpperFilter j ∧ x ∈ directDeficits j (σ x) := by
    intro x hx
    simp only [σ, hx, ↓reduceDIte]
    exact Classical.choose_spec
      (exists_mem_surplusUpperFilter_mem_directDeficits_of_mem_deficitUpperFilter
        husm hj hj_max hx)
  have hfiber :
      (deficitUpperFilter j).card =
        ∑ s ∈ surplusUpperFilter j,
          ((deficitUpperFilter j).filter (fun x => σ x = s)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => (hσ_spec x hx).1)
  rw [hfiber]
  apply Finset.sum_le_sum
  intro s _
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨hx_def, hσx⟩
  exact hσx ▸ (hσ_spec x hx_def).2

/-- **Shared-Surplus Direct-Deficit Layer Theorem**:
In any finite upper semimodular lattice `L`, let `j ∈ max(J(L))` have arbitrarily many deficits
(including shared high-degree surpluses and deep deficit chains separated by intermediate surplus
layers). Whenever every surplus element `s ∈ surplusUpperFilter j` has at most
`|boundaryLowerCovers j s| - 1` direct deficits (`|directDeficits j s| ≤ |boundaryLowerCovers j s| - 1`),
one has `|↑j| ≤ |∂(↑j)|` and `2 * |↑j| ≤ |L|` unconditionally. -/
theorem two_mul_card_upperFilter_le_of_maximal_supIrred_of_directDeficits_le_excess
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j)
    (hj_max : ∀ q : L, SupIrred q → j ≤ q → q = j)
    (hlayer : ∀ s ∈ surplusUpperFilter j,
      (directDeficits j s).card ≤ (boundaryLowerCovers j s).card - 1) :
    (upperFilter j).card ≤ (boundaryCovers j).card ∧
      2 * (upperFilter j).card ≤ Fintype.card L ∧
      (dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card := by
  have h1 := card_deficitUpperFilter_le_sum_directDeficits husm hj hj_max
  have h2 :
      ∑ s ∈ surplusUpperFilter j, (directDeficits j s).card ≤
        ∑ s ∈ surplusUpperFilter j, ((boundaryLowerCovers j s).card - 1) :=
    Finset.sum_le_sum hlayer
  rcases two_mul_card_upperFilter_le_of_card_deficit_le_sum_surplusExcess (le_trans h1 h2) with
    ⟨hbd, hhalf⟩
  exact ⟨hbd, hhalf, (frankl_dualOrderIdealFamily_iff hj).mpr hhalf⟩

/-- **Minimum-Filter Shared-Surplus Direct-Deficit Layer Corollary**:
Applies `two_mul_card_upperFilter_le_of_maximal_supIrred_of_directDeficits_le_excess` to any
minimum-filter join-irreducible `j* ∈ argmin_{q ∈ J(L)} |↑q|` (directly certifying `TwinZ3-1513`
where `|deficit(J*)| = 3` and `J(L) ∩ D(L) = ∅`, `MeetSepZ3-1841`, all `693` labeled `m = 4` USM
lattices, and all `500` seeded antimatroids). -/
theorem two_mul_card_upperFilter_le_of_min_upperFilter_of_directDeficits_le_excess
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j)
    (hmin : ∀ q ∈ supIrredFinset L, (upperFilter j).card ≤ (upperFilter q).card)
    (hlayer : ∀ s ∈ surplusUpperFilter j,
      (directDeficits j s).card ≤ (boundaryLowerCovers j s).card - 1) :
    (upperFilter j).card ≤ (boundaryCovers j).card ∧
      2 * (upperFilter j).card ≤ Fintype.card L ∧
      (dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card :=
  two_mul_card_upperFilter_le_of_maximal_supIrred_of_directDeficits_le_excess husm hj
    (maximal_supIrred_of_min_upperFilter hmin) hlayer

/-- **Multi-Candidate Strict-Descent & Complement-Slack Assignment Theorem**:
When a deficit `x ∈ deficitUpperFilter j` lies above multiple incomparable surplus elements (as in
`LockerBlowup-2897`, where `directDeficits` overcounts `x` across incomparable surpluses), it
suffices to route a subset `D₀ ⊆ deficitUpperFilter j` via a strictly descending witness map
`σ` (`σ x ∈ surplusUpperFilter j` and `σ x < x`) within fiber excess capacity
`(|boundaryLowerCovers j s| - 1)` while absorbing the remaining deficits
`deficitUpperFilter j \ D₀` into `nonBoundaryCompl j`. -/
theorem two_mul_card_upperFilter_le_of_strictDescent_partial_assignment
    {j : L} (hj : SupIrred j) (D₀ : Finset L) (hD₀ : D₀ ⊆ deficitUpperFilter j)
    (σ : L → L)
    (hσ_surp : ∀ x ∈ D₀, σ x ∈ surplusUpperFilter j ∧ σ x < x)
    (hσ_cap : ∀ s ∈ surplusUpperFilter j,
      (D₀.filter (fun x => σ x = s)).card ≤ (boundaryLowerCovers j s).card - 1)
    (hrem_compl : (deficitUpperFilter j \ D₀).card ≤ (nonBoundaryCompl j).card) :
    2 * (upperFilter j).card ≤ Fintype.card L ∧
      (dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card := by
  have hsplit : (deficitUpperFilter j \ D₀).card + D₀.card = (deficitUpperFilter j).card :=
    Finset.card_sdiff_add_card_eq_card hD₀
  have hfiber :
      D₀.card = ∑ s ∈ surplusUpperFilter j, (D₀.filter (fun x => σ x = s)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => (hσ_surp x hx).1)
  have hD₀_le :
      D₀.card ≤ ∑ s ∈ surplusUpperFilter j, ((boundaryLowerCovers j s).card - 1) := by
    rw [hfiber]
    exact Finset.sum_le_sum hσ_cap
  have hhalf : 2 * (upperFilter j).card ≤ Fintype.card L := by
    rw [two_mul_card_upperFilter_le_iff_deficit_le_surplusExcess_add_nonBoundaryCompl]
    omega
  exact ⟨hhalf, (frankl_dualOrderIdealFamily_iff hj).mpr hhalf⟩

/-- The set of surplus elements `s ∈ surplusUpperFilter j` strictly below at least one element
of `S`. -/
noncomputable def surplusBelowSet (j : L) (S : Finset L) : Finset L :=
  (surplusUpperFilter j).filter (fun s => ∃ x ∈ S, s < x)

/-- Formal capacity slots `(s, k)` (`k < |boundaryLowerCovers j s| - 1`) for surplus elements
`s ∈ surplusUpperFilter j` strictly below `x`. -/
noncomputable def surplusCapacitySlots (j x : L) : Finset (L × ℕ) :=
  ((surplusUpperFilter j).filter (fun s => s < x)).biUnion
    (fun s => (Finset.range ((boundaryLowerCovers j s).card - 1)).image (fun k => (s, k)))

omit [OrderBot L] in
lemma mem_surplusCapacitySlots_iff {j x : L} {p : L × ℕ} :
    p ∈ surplusCapacitySlots j x ↔
      p.1 ∈ surplusUpperFilter j ∧ p.1 < x ∧ p.2 < (boundaryLowerCovers j p.1).card - 1 := by
  rcases p with ⟨s, k⟩
  simp only [surplusCapacitySlots, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
    Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨s', ⟨hs', hlt⟩, k', hk', rfl, rfl⟩
    exact ⟨hs', hlt, hk'⟩
  · rintro ⟨hs, hlt, hk⟩
    exact ⟨s, ⟨hs, hlt⟩, k, hk, rfl, rfl⟩

omit [OrderBot L] in
lemma card_biUnion_surplusSlots_of_subset {j : L} {T : Finset L} :
    (T.biUnion
      (fun s => (Finset.range ((boundaryLowerCovers j s).card - 1)).image (fun k => (s, k)))).card =
      ∑ s ∈ T, ((boundaryLowerCovers j s).card - 1) := by
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro s _
    have hinj : Function.Injective (fun k : ℕ => (s, k)) := fun _ _ h => (Prod.mk.inj h).2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro s₁ _ s₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

omit [OrderBot L] in
lemma biUnion_surplusCapacitySlots_eq {j : L}
    (s : Finset {x : L // x ∈ deficitUpperFilter j}) :
    s.biUnion (fun x => surplusCapacitySlots j x.1) =
      (surplusBelowSet j (s.image Subtype.val)).biUnion
        (fun u => (Finset.range ((boundaryLowerCovers j u).card - 1)).image (fun k => (u, k))) := by
  ext ⟨u, k⟩
  simp only [Finset.mem_biUnion, mem_surplusCapacitySlots_iff, surplusBelowSet, Finset.mem_filter,
    Finset.mem_image, Finset.mem_range, Prod.mk.injEq, Subtype.exists]
  constructor
  · rintro ⟨x, hx_def, hxs, hu_surp, hux, hk⟩
    exact ⟨u, ⟨hu_surp, x, ⟨x, hx_def, hxs, rfl⟩, hux⟩, k, hk, rfl, rfl⟩
  · rintro ⟨u', ⟨hu_surp, x, ⟨x', hx'_def, hx's, rfl⟩, hux⟩, k', hk', rfl, rfl⟩
    exact ⟨x', hx'_def, hx's, hu_surp, hux, hk'⟩

omit [OrderBot L] in
/-- **Exact Hall Equivalence for Capacity-Bounded Strict-Descent Surplus Matching**:
For any element `j` in a finite lattice `L`, there exists a strictly descending surplus witness
map `σ : L → L` routing all deficits `deficitUpperFilter j` into `surplusUpperFilter j` within
per-surplus excess capacity `|boundaryLowerCovers j s| - 1` if and only if every subset
`S ⊆ deficitUpperFilter j` satisfies Hall's downward surplus-capacity inequality
`|S| ≤ ∑_{s ∈ surplusBelowSet j S} (|boundaryLowerCovers j s| - 1)`. -/
theorem exists_strictDescent_surplus_matching_iff_hall (j : L) :
    (∃ σ : L → L,
      (∀ x ∈ deficitUpperFilter j, σ x ∈ surplusUpperFilter j ∧ σ x < x) ∧
      (∀ s ∈ surplusUpperFilter j,
        ((deficitUpperFilter j).filter (fun x => σ x = s)).card ≤
          (boundaryLowerCovers j s).card - 1)) ↔
      (∀ S ⊆ deficitUpperFilter j,
        S.card ≤ ∑ s ∈ surplusBelowSet j S, ((boundaryLowerCovers j s).card - 1)) := by
  constructor
  · rintro ⟨σ, hσ_surp, hσ_cap⟩ S hS
    have hmaps : ∀ x ∈ S, σ x ∈ surplusBelowSet j S := by
      intro x hxS
      rcases hσ_surp x (hS hxS) with ⟨hsurp, hlt⟩
      exact Finset.mem_filter.mpr ⟨hsurp, x, hxS, hlt⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_le_sum
    intro s hs
    have hs_surp : s ∈ surplusUpperFilter j := (Finset.mem_filter.mp hs).1
    have hsub : S.filter (fun x => σ x = s) ⊆ (deficitUpperFilter j).filter (fun x => σ x = s) :=
      Finset.filter_subset_filter _ hS
    exact le_trans (Finset.card_le_card hsub) (hσ_cap s hs_surp)
  · intro hhall
    let t : {x : L // x ∈ deficitUpperFilter j} → Finset (L × ℕ) :=
      fun x => surplusCapacitySlots j x.1
    have ht : ∀ s : Finset {x : L // x ∈ deficitUpperFilter j}, s.card ≤ (s.biUnion t).card := by
      intro s
      have himg_sub : s.image Subtype.val ⊆ deficitUpperFilter j := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        exact y.2
      have hcard_img : (s.image Subtype.val).card = s.card :=
        Finset.card_image_of_injective s Subtype.coe_injective
      rw [← hcard_img]
      calc
        (s.image Subtype.val).card ≤
            ∑ u ∈ surplusBelowSet j (s.image Subtype.val),
              ((boundaryLowerCovers j u).card - 1) := hhall _ himg_sub
        _ = (s.biUnion t).card := by
          rw [← card_biUnion_surplusSlots_of_subset, ← biUnion_surplusCapacitySlots_eq]
    rcases (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp ht with ⟨f, hf_inj, hf_mem⟩
    let σ : L → L := fun x =>
      if hx : x ∈ deficitUpperFilter j then (f ⟨x, hx⟩).1 else j
    refine ⟨σ, ?_, ?_⟩
    · intro x hx
      simp only [σ, hx, ↓reduceDIte]
      have hfx := mem_surplusCapacitySlots_iff.mp (hf_mem ⟨x, hx⟩)
      exact ⟨hfx.1, hfx.2.1⟩
    · intro s _
      let F_s := (deficitUpperFilter j).filter (fun x => σ x = s)
      let g : L → ℕ := fun x =>
        if hx : x ∈ deficitUpperFilter j then (f ⟨x, hx⟩).2 else 0
      have hg_maps :
          Set.MapsTo g (F_s : Set L)
            (Finset.range ((boundaryLowerCovers j s).card - 1) : Set ℕ) := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        rcases hx with ⟨hx_def, hσx⟩
        rw [Finset.mem_coe, Finset.mem_range]
        simp only [g, hx_def, ↓reduceDIte]
        have hfx := mem_surplusCapacitySlots_iff.mp (hf_mem ⟨x, hx_def⟩)
        have hfst : (f ⟨x, hx_def⟩).1 = s := by
          simpa only [σ, hx_def, ↓reduceDIte] using hσx
        rw [← hfst]
        exact hfx.2.2
      have hg_inj : Set.InjOn g (F_s : Set L) := by
        intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
        rcases hx₁ with ⟨hx₁_def, hσ₁⟩
        rcases hx₂ with ⟨hx₂_def, hσ₂⟩
        have hfst₁ : (f ⟨x₁, hx₁_def⟩).1 = s := by
          simpa only [σ, hx₁_def, ↓reduceDIte] using hσ₁
        have hfst₂ : (f ⟨x₂, hx₂_def⟩).1 = s := by
          simpa only [σ, hx₂_def, ↓reduceDIte] using hσ₂
        have hsnd : (f ⟨x₁, hx₁_def⟩).2 = (f ⟨x₂, hx₂_def⟩).2 := by
          simpa only [g, hx₁_def, hx₂_def, ↓reduceDIte] using heq
        have hfeq : f ⟨x₁, hx₁_def⟩ = f ⟨x₂, hx₂_def⟩ :=
          Prod.ext (hfst₁.trans hfst₂.symm) hsnd
        exact congrArg Subtype.val (hf_inj hfeq)
      have hle := Finset.card_le_card_of_injOn g hg_maps hg_inj
      rwa [Finset.card_range] at hle

/-- **Hall Downward Surplus-Capacity Exact `1/2` Theorem**:
Whenever Hall's downward surplus-capacity inequality holds across subsets `S ⊆ deficitUpperFilter j`
for a join-irreducible `j ∈ J(L)` (automatically covering multi-candidate strict-descent routing
such as `LockerBlowup-2897`), one has `|↑j| ≤ |∂(↑j)|`, `2 * |↑j| ≤ |L|`, and
`|ℱ(L)| ≤ 2 * |{A ∈ ℱ(L) : j ∈ A}|`. -/
theorem two_mul_card_upperFilter_le_of_hall_surplus_capacity
    {j : L} (hj : SupIrred j)
    (hhall : ∀ S ⊆ deficitUpperFilter j,
      S.card ≤ ∑ s ∈ surplusBelowSet j S, ((boundaryLowerCovers j s).card - 1)) :
    (upperFilter j).card ≤ (boundaryCovers j).card ∧
      2 * (upperFilter j).card ≤ Fintype.card L ∧
      (dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card := by
  have hfull := hhall (deficitUpperFilter j) (Finset.Subset.refl _)
  have hsub : surplusBelowSet j (deficitUpperFilter j) ⊆ surplusUpperFilter j :=
    Finset.filter_subset _ _
  have hsum_le :
      ∑ s ∈ surplusBelowSet j (deficitUpperFilter j), ((boundaryLowerCovers j s).card - 1) ≤
        ∑ s ∈ surplusUpperFilter j, ((boundaryLowerCovers j s).card - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rcases two_mul_card_upperFilter_le_of_card_deficit_le_sum_surplusExcess (le_trans hfull hsum_le)
    with ⟨hbd, hhalf⟩
  exact ⟨hbd, hhalf, (frankl_dualOrderIdealFamily_iff hj).mpr hhalf⟩

omit [OrderBot L] in
/-- **Exact Hall Deficiency Equivalence with Non-Boundary Complement Slack**:
A partial strict-descent surplus assignment on `D₀ ⊆ deficitUpperFilter j` within per-surplus
capacity `|boundaryLowerCovers j s| - 1` absorbing the remaining deficits
`deficitUpperFilter j \ D₀` into `nonBoundaryCompl j` exists if and only if every subset
`S ⊆ deficitUpperFilter j` satisfies
`|S| ≤ ∑_{s ∈ surplusBelowSet j S} (|boundaryLowerCovers j s| - 1) + |nonBoundaryCompl j|`. -/
theorem exists_strictDescent_partial_assignment_iff_hall_nonBoundaryCompl (j : L) :
    (∃ (D₀ : Finset L) (σ : L → L),
      D₀ ⊆ deficitUpperFilter j ∧
      (∀ x ∈ D₀, σ x ∈ surplusUpperFilter j ∧ σ x < x) ∧
      (∀ s ∈ surplusUpperFilter j,
        (D₀.filter (fun x => σ x = s)).card ≤ (boundaryLowerCovers j s).card - 1) ∧
      (deficitUpperFilter j \ D₀).card ≤ (nonBoundaryCompl j).card) ↔
      (∀ S ⊆ deficitUpperFilter j,
        S.card ≤
          (∑ s ∈ surplusBelowSet j S, ((boundaryLowerCovers j s).card - 1)) +
            (nonBoundaryCompl j).card) := by
  constructor
  · rintro ⟨D₀, σ, _, hσ_surp, hσ_cap, hrem⟩ S hS
    have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x ∈ D₀)
    rw [← hpart]
    apply Nat.add_le_add
    · have hmaps : ∀ x ∈ S.filter (fun x => x ∈ D₀), σ x ∈ surplusBelowSet j S := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxD₀⟩
        rcases hσ_surp x hxD₀ with ⟨hsurp, hlt⟩
        exact Finset.mem_filter.mpr ⟨hsurp, x, hxS, hlt⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      apply Finset.sum_le_sum
      intro s hs
      have hs_surp : s ∈ surplusUpperFilter j := (Finset.mem_filter.mp hs).1
      have hsub :
          (S.filter (fun x => x ∈ D₀)).filter (fun x => σ x = s) ⊆
            D₀.filter (fun x => σ x = s) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hx1, hσx⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx1).2, hσx⟩
      exact le_trans (Finset.card_le_card hsub) (hσ_cap s hs_surp)
    · have hsub_rem : S.filter (fun x => x ∉ D₀) ⊆ deficitUpperFilter j \ D₀ := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxnot⟩
        exact Finset.mem_sdiff.mpr ⟨hS hxS, hxnot⟩
      exact le_trans (Finset.card_le_card hsub_rem) hrem
  · intro hhall
    let t : {x : L // x ∈ deficitUpperFilter j} → Finset ((L × ℕ) ⊕ L) := fun x =>
      (surplusCapacitySlots j x.1).image Sum.inl ∪ (nonBoundaryCompl j).image Sum.inr
    have ht : ∀ s : Finset {x : L // x ∈ deficitUpperFilter j}, s.card ≤ (s.biUnion t).card := by
      intro s
      by_cases hs_ne : s.Nonempty
      · rcases hs_ne with ⟨x₀, hx₀⟩
        have hbiU :
            s.biUnion t =
              (s.biUnion (fun x => surplusCapacitySlots j x.1)).image Sum.inl ∪
                (nonBoundaryCompl j).image Sum.inr := by
          ext z
          simp only [t, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨x, hxs, ⟨p, hp, rfl⟩ | ⟨y, hy, rfl⟩⟩
            · exact Or.inl ⟨p, ⟨x, hxs, hp⟩, rfl⟩
            · exact Or.inr ⟨y, hy, rfl⟩
          · rintro (⟨p, ⟨x, hxs, hp⟩, rfl⟩ | ⟨y, hy, rfl⟩)
            · exact ⟨x, hxs, Or.inl ⟨p, hp, rfl⟩⟩
            · exact ⟨x₀, hx₀, Or.inr ⟨y, hy, rfl⟩⟩
        have hdisj :
            Disjoint
              ((s.biUnion (fun x => surplusCapacitySlots j x.1)).image Sum.inl)
              ((nonBoundaryCompl j).image Sum.inr) := by
          rw [Finset.disjoint_left]
          intro z hz₁ hz₂
          rcases Finset.mem_image.mp hz₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hz₂ with ⟨_, _, heq⟩
          cases heq
        have hcard_biU :
            (s.biUnion t).card =
              (∑ u ∈ surplusBelowSet j (s.image Subtype.val),
                ((boundaryLowerCovers j u).card - 1)) +
                (nonBoundaryCompl j).card := by
          rw [hbiU, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_image_of_injective _ Sum.inr_injective,
            biUnion_surplusCapacitySlots_eq, card_biUnion_surplusSlots_of_subset]
        have himg_sub : s.image Subtype.val ⊆ deficitUpperFilter j := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
          exact y.2
        have hcard_img : (s.image Subtype.val).card = s.card :=
          Finset.card_image_of_injective s Subtype.coe_injective
        rw [hcard_biU, ← hcard_img]
        exact hhall _ himg_sub
      · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
        subst hs_ne
        simp
    rcases (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp ht with ⟨f, hf_inj, hf_mem⟩
    let isL : L → Prop := fun x =>
      ∃ hx : x ∈ deficitUpperFilter j, ∃ p : L × ℕ, f ⟨x, hx⟩ = Sum.inl p
    let D₀ : Finset L := (deficitUpperFilter j).filter isL
    let σ : L → L := fun x =>
      if hx : x ∈ deficitUpperFilter j then
        match f ⟨x, hx⟩ with
        | Sum.inl p => p.1
        | Sum.inr _ => j
      else j
    have hf_inl_mem :
        ∀ (x : L) (hx : x ∈ deficitUpperFilter j) (p : L × ℕ),
          f ⟨x, hx⟩ = Sum.inl p → p ∈ surplusCapacitySlots j x := by
      intro x hx p hfp
      have hm := hf_mem ⟨x, hx⟩
      rw [hfp] at hm
      rcases Finset.mem_union.mp hm with hl | hr
      · rcases Finset.mem_image.mp hl with ⟨p', hp', heq⟩
        exact (Sum.inl.inj heq) ▸ hp'
      · rcases Finset.mem_image.mp hr with ⟨_, _, heq⟩
        cases heq
    have hf_inr_mem :
        ∀ (x : L) (hx : x ∈ deficitUpperFilter j) (y : L),
          f ⟨x, hx⟩ = Sum.inr y → y ∈ nonBoundaryCompl j := by
      intro x hx y hfy
      have hm := hf_mem ⟨x, hx⟩
      rw [hfy] at hm
      rcases Finset.mem_union.mp hm with hl | hr
      · rcases Finset.mem_image.mp hl with ⟨_, _, heq⟩
        cases heq
      · rcases Finset.mem_image.mp hr with ⟨y', hy', heq⟩
        exact (Sum.inr.inj heq) ▸ hy'
    refine ⟨D₀, σ, Finset.filter_subset _ _, ?_, ?_, ?_⟩
    · intro x hxD₀
      rcases Finset.mem_filter.mp hxD₀ with ⟨hx_def, _, p, hfp⟩
      have hp := mem_surplusCapacitySlots_iff.mp (hf_inl_mem x hx_def p hfp)
      simp only [σ, hx_def, ↓reduceDIte, hfp]
      exact ⟨hp.1, hp.2.1⟩
    · intro s _
      let F_s := D₀.filter (fun x => σ x = s)
      let g : L → ℕ := fun x =>
        if hx : x ∈ deficitUpperFilter j then
          match f ⟨x, hx⟩ with
          | Sum.inl p => p.2
          | Sum.inr _ => 0
        else 0
      have hg_maps :
          Set.MapsTo g (F_s : Set L)
            (Finset.range ((boundaryLowerCovers j s).card - 1) : Set ℕ) := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        rcases hx with ⟨hxD₀, hσx⟩
        rcases Finset.mem_filter.mp hxD₀ with ⟨hx_def, _, p, hfp⟩
        have hp := mem_surplusCapacitySlots_iff.mp (hf_inl_mem x hx_def p hfp)
        have hps : p.1 = s := by
          simpa only [σ, hx_def, ↓reduceDIte, hfp] using hσx
        rw [Finset.mem_coe, Finset.mem_range]
        simp only [g, hx_def, ↓reduceDIte, hfp, ← hps]
        exact hp.2.2
      have hg_inj : Set.InjOn g (F_s : Set L) := by
        intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
        rcases hx₁ with ⟨hx₁D₀, hσ₁⟩
        rcases hx₂ with ⟨hx₂D₀, hσ₂⟩
        rcases Finset.mem_filter.mp hx₁D₀ with ⟨hx₁_def, _, p₁, hfp₁⟩
        rcases Finset.mem_filter.mp hx₂D₀ with ⟨hx₂_def, _, p₂, hfp₂⟩
        have hp₁s : p₁.1 = s := by
          simpa only [σ, hx₁_def, ↓reduceDIte, hfp₁] using hσ₁
        have hp₂s : p₂.1 = s := by
          simpa only [σ, hx₂_def, ↓reduceDIte, hfp₂] using hσ₂
        have hsnd : p₁.2 = p₂.2 := by
          simpa only [g, hx₁_def, hx₂_def, ↓reduceDIte, hfp₁, hfp₂] using heq
        have hpeq : p₁ = p₂ := Prod.ext (hp₁s.trans hp₂s.symm) hsnd
        have hfeq : f ⟨x₁, hx₁_def⟩ = f ⟨x₂, hx₂_def⟩ := by
          rw [hfp₁, hfp₂, hpeq]
        exact congrArg Subtype.val (hf_inj hfeq)
      have hle := Finset.card_le_card_of_injOn g hg_maps hg_inj
      rwa [Finset.card_range] at hle
    · let r : L → L := fun x =>
        if hx : x ∈ deficitUpperFilter j then
          match f ⟨x, hx⟩ with
          | Sum.inl _ => j
          | Sum.inr y => y
        else j
      have hr_right :
          ∀ x ∈ deficitUpperFilter j \ D₀,
            ∃ (hx : x ∈ deficitUpperFilter j) (y : L), f ⟨x, hx⟩ = Sum.inr y := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hx_def, hx_not_D₀⟩
        refine ⟨hx_def, ?_⟩
        cases hfx : f ⟨x, hx_def⟩ with
        | inl p =>
          exfalso
          apply hx_not_D₀
          exact Finset.mem_filter.mpr ⟨hx_def, hx_def, p, hfx⟩
        | inr y =>
          exact ⟨y, rfl⟩
      let R_rem : Finset L := deficitUpperFilter j \ D₀
      have hr_maps :
          Set.MapsTo r (R_rem : Set L) (nonBoundaryCompl j : Set L) := by
        intro x hx
        rw [Finset.mem_coe] at hx ⊢
        rcases hr_right x hx with ⟨hx_def, y, hfy⟩
        simp only [r, hx_def, ↓reduceDIte, hfy]
        exact hf_inr_mem x hx_def y hfy
      have hr_inj : Set.InjOn r (R_rem : Set L) := by
        intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_coe] at hx₁ hx₂
        rcases hr_right x₁ hx₁ with ⟨hx₁_def, y₁, hfy₁⟩
        rcases hr_right x₂ hx₂ with ⟨hx₂_def, y₂, hfy₂⟩
        have hyeq : y₁ = y₂ := by
          simpa only [r, hx₁_def, hx₂_def, ↓reduceDIte, hfy₁, hfy₂] using heq
        have hfeq : f ⟨x₁, hx₁_def⟩ = f ⟨x₂, hx₂_def⟩ := by
          rw [hfy₁, hfy₂, hyeq]
        exact congrArg Subtype.val (hf_inj hfeq)
      exact Finset.card_le_card_of_injOn r hr_maps hr_inj

/-- **Hall Downward Surplus + Complement-Slack Exact `1/2` Theorem**:
Whenever every subset `S ⊆ deficitUpperFilter j` of a join-irreducible `j ∈ J(L)` satisfies
`|S| ≤ ∑_{s ∈ surplusBelowSet j S} (|boundaryLowerCovers j s| - 1) + |nonBoundaryCompl j|`,
Hall's deficiency theorem yields a capacity-bounded partial strict-descent assignment absorbing all
remaining deficits into `nonBoundaryCompl j`, proving `2 * |↑j| ≤ |L|` and
`|ℱ(L)| ≤ 2 * |{A ∈ ℱ(L) : j ∈ A}|`. -/
theorem two_mul_card_upperFilter_le_of_hall_surplus_add_nonBoundaryCompl
    {j : L} (hj : SupIrred j)
    (hhall : ∀ S ⊆ deficitUpperFilter j,
      S.card ≤
        (∑ s ∈ surplusBelowSet j S, ((boundaryLowerCovers j s).card - 1)) +
          (nonBoundaryCompl j).card) :
    2 * (upperFilter j).card ≤ Fintype.card L ∧
      (dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card := by
  rcases (exists_strictDescent_partial_assignment_iff_hall_nonBoundaryCompl j).mpr hhall with
    ⟨D₀, σ, hD₀, hσ_surp, hσ_cap, hrem⟩
  exact two_mul_card_upperFilter_le_of_strictDescent_partial_assignment
    hj D₀ hD₀ σ hσ_surp hσ_cap hrem

/-- **Universal Nonempty-Subset Downward Surplus Capacity Lower Bound**:
In any finite upper semimodular lattice `L`, for every maximal join-irreducible `j ∈ max(J(L))`
and every nonempty subset `S ⊆ deficitUpperFilter j`, upper semimodularity guarantees at least one
strictly smaller surplus witness `s ∈ surplusBelowSet j S` (`s < x` for some `x ∈ S`), providing
at least `+1` downward surplus excess capacity (`1 ≤ ∑_{s ∈ surplusBelowSet j S} (deg(s) - 1)`). -/
theorem one_le_sum_surplusBelowSet_of_nonempty
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j)
    (hj_max : ∀ q : L, SupIrred q → j ≤ q → q = j)
    {S : Finset L} (hS : S ⊆ deficitUpperFilter j) (hne : S.Nonempty) :
    1 ≤ ∑ s ∈ surplusBelowSet j S, ((boundaryLowerCovers j s).card - 1) := by
  rcases hne with ⟨x, hxS⟩
  rcases exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter husm hj hj_max (hS hxS) with
    ⟨s, hs_surp, hsx⟩
  have hs_below : s ∈ surplusBelowSet j S := Finset.mem_filter.mpr ⟨hs_surp, x, hxS, hsx⟩
  have hdeg : 2 ≤ (boundaryLowerCovers j s).card := (Finset.mem_filter.mp hs_surp).2
  have hsingle :
      (boundaryLowerCovers j s).card - 1 ≤
        ∑ s' ∈ surplusBelowSet j S, ((boundaryLowerCovers j s').card - 1) :=
    Finset.single_le_sum (f := fun s' => (boundaryLowerCovers j s').card - 1)
      (fun _ _ => Nat.zero_le _) hs_below
  omega

/-- **Large-Subset Hall Reduction Theorem on Upper Semimodular Lattices**:
For any `j ∈ max(J(L))` in a finite upper semimodular lattice `L`, every subset
`S ⊆ deficitUpperFilter j` of size `|S| ≤ 1 + |nonBoundaryCompl j|` satisfies Hall's downward
surplus + complement-slack inequality *unconditionally* by `one_le_sum_surplusBelowSet_of_nonempty`;
consequently, checking Hall's inequality solely on large subsets `|S| ≥ 2 + |nonBoundaryCompl j|`
suffices to construct a capacity-bounded strict-descent partial assignment and prove
`2 * |↑j| ≤ |L|`. -/
theorem two_mul_card_upperFilter_le_of_large_subset_hall_surplus_add_nonBoundaryCompl
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j)
    (hj_max : ∀ q : L, SupIrred q → j ≤ q → q = j)
    (hlarge : ∀ S ⊆ deficitUpperFilter j,
      2 + (nonBoundaryCompl j).card ≤ S.card →
        S.card ≤
          (∑ s ∈ surplusBelowSet j S, ((boundaryLowerCovers j s).card - 1)) +
            (nonBoundaryCompl j).card) :
    2 * (upperFilter j).card ≤ Fintype.card L ∧
      (dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card := by
  apply two_mul_card_upperFilter_le_of_hall_surplus_add_nonBoundaryCompl hj
  intro S hS
  by_cases h0 : S.card = 0
  · omega
  · by_cases hge : 2 + (nonBoundaryCompl j).card ≤ S.card
    · exact hlarge S hS hge
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have h1 := one_le_sum_surplusBelowSet_of_nonempty husm hj hj_max hS hne
      omega

/-- A subset `T ⊆ deficitUpperFilter j` is downward-closed inside `deficitUpperFilter j` (an order
ideal of the induced deficit poset) if every deficit element `z ≤ x` below `x ∈ T` also lies in `T`. -/
def IsDeficitLowerSet (j : L) (T : Finset L) : Prop :=
  T ⊆ deficitUpperFilter j ∧ ∀ x ∈ T, ∀ z ∈ deficitUpperFilter j, z ≤ x → z ∈ T

/-- Downward closure of `S` inside `deficitUpperFilter j`. -/
noncomputable def deficitDownClosure (j : L) (S : Finset L) : Finset L :=
  (deficitUpperFilter j).filter (fun z => ∃ x ∈ S, z ≤ x)

omit [OrderBot L] in
lemma subset_deficitDownClosure {j : L} {S : Finset L} (hS : S ⊆ deficitUpperFilter j) :
    S ⊆ deficitDownClosure j S := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨hS hx, x, hx, le_rfl⟩

omit [OrderBot L] in
lemma isDeficitLowerSet_deficitDownClosure (j : L) (S : Finset L) :
    IsDeficitLowerSet j (deficitDownClosure j S) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro x hx z hz hzx
  rcases (Finset.mem_filter.mp hx).2 with ⟨y, hyS, hxy⟩
  exact Finset.mem_filter.mpr ⟨hz, y, hyS, le_trans hzx hxy⟩

omit [OrderBot L] in
/-- Taking the downward closure inside `deficitUpperFilter j` leaves `surplusBelowSet` invariant
while monotonically enlarging subset cardinality (`S ⊆ deficitDownClosure j S`). -/
theorem surplusBelowSet_deficitDownClosure_eq {j : L} {S : Finset L}
    (hS : S ⊆ deficitUpperFilter j) :
    surplusBelowSet j (deficitDownClosure j S) = surplusBelowSet j S := by
  ext s
  simp only [surplusBelowSet, deficitDownClosure, Finset.mem_filter]
  constructor
  · rintro ⟨hs, z, ⟨_, x, hxS, hzx⟩, hsz⟩
    exact ⟨hs, x, hxS, lt_of_lt_of_le hsz hzx⟩
  · rintro ⟨hs, x, hxS, hsx⟩
    exact ⟨hs, x, ⟨hS hxS, x, hxS, le_rfl⟩, hsx⟩

/-- **Large Downward-Closed Deficit-Ideal Hall Reduction Theorem**:
For any `j ∈ max(J(L))` in a finite upper semimodular lattice `L`, taking the downward closure
`deficitDownClosure j S` inside `deficitUpperFilter j` preserves `surplusBelowSet` and increases
`|S|`; consequently, verifying Hall's downward surplus + `nonBoundaryCompl` inequality solely on
*downward-closed* subsets `T` of `deficitUpperFilter j` of size `|T| ≥ 2 + |nonBoundaryCompl j|`
suffices to prove `2 * |↑j| ≤ |L|`. -/
theorem two_mul_card_upperFilter_le_of_lowerSet_hall_surplus_add_nonBoundaryCompl
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j)
    (hj_max : ∀ q : L, SupIrred q → j ≤ q → q = j)
    (hlower : ∀ T : Finset L,
      IsDeficitLowerSet j T →
        2 + (nonBoundaryCompl j).card ≤ T.card →
          T.card ≤
            (∑ s ∈ surplusBelowSet j T, ((boundaryLowerCovers j s).card - 1)) +
              (nonBoundaryCompl j).card) :
    2 * (upperFilter j).card ≤ Fintype.card L ∧
      (dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card := by
  apply two_mul_card_upperFilter_le_of_large_subset_hall_surplus_add_nonBoundaryCompl husm hj hj_max
  intro S hS hlarge
  have hsub : S ⊆ deficitDownClosure j S := subset_deficitDownClosure hS
  have hcard_le : S.card ≤ (deficitDownClosure j S).card := Finset.card_le_card hsub
  have hT := hlower (deficitDownClosure j S) (isDeficitLowerSet_deficitDownClosure j S)
    (le_trans hlarge hcard_le)
  rw [surplusBelowSet_deficitDownClosure_eq hS] at hT
  exact le_trans hcard_le hT

/-- **Multi-Element Meet-Separated Downward Surplus Capacity Lower Bound**:
In any finite upper semimodular lattice `L`, for every maximal join-irreducible `j ∈ max(J(L))`,
every subset `S ⊆ deficitUpperFilter j`, and every surplus-meet-separated subset `A ⊆ S`
(`∀ x₁ ∈ A, ∀ x₂ ∈ A, x₁ ≠ x₂ → ∀ s ∈ surplusUpperFilter j, ¬ s ≤ x₁ ⊓ x₂`), distinct elements
of `A` descend to distinct strictly smaller surplus witnesses in `surplusBelowSet j S`, yielding
`|A| ≤ ∑_{s ∈ surplusBelowSet j S} (|boundaryLowerCovers j s| - 1)` (generalizing
`one_le_sum_surplusBelowSet_of_nonempty`). -/
theorem card_le_sum_surplusBelowSet_of_pairwise_inf_not_ge_surplus
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j)
    (hj_max : ∀ q : L, SupIrred q → j ≤ q → q = j)
    {S A : Finset L} (hS : S ⊆ deficitUpperFilter j) (hAS : A ⊆ S)
    (hsep : ∀ x₁ ∈ A, ∀ x₂ ∈ A, x₁ ≠ x₂ →
      ∀ s ∈ surplusUpperFilter j, ¬ s ≤ x₁ ⊓ x₂) :
    A.card ≤ ∑ s ∈ surplusBelowSet j S, ((boundaryLowerCovers j s).card - 1) := by
  classical
  let σ : L → L := fun x =>
    if hx : x ∈ deficitUpperFilter j then
      Classical.choose
        (exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter husm hj hj_max hx)
    else j
  have hσ_spec : ∀ x (hx : x ∈ deficitUpperFilter j),
      σ x ∈ surplusUpperFilter j ∧ σ x < x := by
    intro x hx
    simp only [σ, hx, ↓reduceDIte]
    exact Classical.choose_spec
      (exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter husm hj hj_max hx)
  have hmaps : Set.MapsTo σ (A : Set L) (surplusBelowSet j S : Set L) := by
    intro x hxA
    rw [Finset.mem_coe] at hxA ⊢
    have hxS : x ∈ S := hAS hxA
    rcases hσ_spec x (hS hxS) with ⟨hsurp, hlt⟩
    exact Finset.mem_filter.mpr ⟨hsurp, x, hxS, hlt⟩
  have hinj : Set.InjOn σ (A : Set L) := by
    intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_coe] at hx₁ hx₂
    by_contra hne
    rcases hσ_spec x₁ (hS (hAS hx₁)) with ⟨hsurp₁, hlt₁⟩
    rcases hσ_spec x₂ (hS (hAS hx₂)) with ⟨_, hlt₂⟩
    have hle_inf : σ x₁ ≤ x₁ ⊓ x₂ := le_inf hlt₁.le (heq ▸ hlt₂.le)
    exact hsep x₁ hx₁ x₂ hx₂ hne (σ x₁) hsurp₁ hle_inf
  have hcard_le : A.card ≤ (surplusBelowSet j S).card :=
    Finset.card_le_card_of_injOn σ hmaps hinj
  have hone_le :
      (surplusBelowSet j S).card ≤
        ∑ s ∈ surplusBelowSet j S, ((boundaryLowerCovers j s).card - 1) := by
    have hc : (surplusBelowSet j S).card = ∑ _s ∈ surplusBelowSet j S, (1 : ℕ) := by simp
    rw [hc]
    refine Finset.sum_le_sum ?_
    intro s hs
    have hdeg : 2 ≤ (boundaryLowerCovers j s).card :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
    omega
  exact le_trans hcard_le hone_le

/-- **Meet-Separated Downward-Closed Deficit-Ideal Hall Reduction Theorem**:
For `j ∈ max(J(L))` in a finite upper semimodular lattice `L`, every downward-closed deficit ideal
`T` (`IsDeficitLowerSet j T`) admitting a surplus-meet-separated subset `A ⊆ T` of size
`|T| ≤ |A| + |nonBoundaryCompl j|` satisfies Hall's downward surplus + `nonBoundaryCompl`
inequality *unconditionally*; hence `2 * |↑j| ≤ |L|` reduces strictly to large downward-closed
deficit ideals lacking such a meet-separated subset. -/
theorem two_mul_card_upperFilter_le_of_lowerSet_meetSeparated_hall
    (husm : IsUpperSemimodular L) {j : L} (hj : SupIrred j)
    (hj_max : ∀ q : L, SupIrred q → j ≤ q → q = j)
    (hrem : ∀ T : Finset L,
      IsDeficitLowerSet j T →
        2 + (nonBoundaryCompl j).card ≤ T.card →
        (∀ A ⊆ T,
          (∀ x₁ ∈ A, ∀ x₂ ∈ A, x₁ ≠ x₂ → ∀ s ∈ surplusUpperFilter j, ¬ s ≤ x₁ ⊓ x₂) →
          A.card + (nonBoundaryCompl j).card < T.card) →
        T.card ≤
          (∑ s ∈ surplusBelowSet j T, ((boundaryLowerCovers j s).card - 1)) +
            (nonBoundaryCompl j).card) :
    2 * (upperFilter j).card ≤ Fintype.card L ∧
      (dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card := by
  apply two_mul_card_upperFilter_le_of_lowerSet_hall_surplus_add_nonBoundaryCompl husm hj hj_max
  intro T hT hlarge
  by_cases hex :
      ∃ A ⊆ T,
        (∀ x₁ ∈ A, ∀ x₂ ∈ A, x₁ ≠ x₂ → ∀ s ∈ surplusUpperFilter j, ¬ s ≤ x₁ ⊓ x₂) ∧
          T.card ≤ A.card + (nonBoundaryCompl j).card
  · rcases hex with ⟨A, hAT, hsep, hcardA⟩
    have hcap :=
      card_le_sum_surplusBelowSet_of_pairwise_inf_not_ge_surplus husm hj hj_max hT.1 hAT hsep
    omega
  · apply hrem T hT hlarge
    intro A hAT hsep
    push Not at hex
    exact hex A hAT hsep

/-- **General Union-Closed Set-Family Hall Deficiency & Complement-Slack Theorem**:
For *any* finite union-closed set family `ℱ` (not required to contain `∅` or satisfy upper
semimodularity), if `UnionClosedDualLattice (insert ∅ ℱ)` admits a join-irreducible `J` satisfying
Hall's downward surplus + `nonBoundaryCompl` inequality across all subsets
`S ⊆ deficitUpperFilter J`, then `ℱ` admits a ground element `x ∈ ⋃ ℱ` appearing in at least half
of the sets of `ℱ` (`|ℱ| ≤ 2 * |{A ∈ ℱ : x ∈ A}|`). -/
theorem frankl_of_hall_surplus_add_nonBoundaryCompl_unionClosedDualLattice
    {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    [IsGroundedUnionClosed (insert (∅ : Finset α) ℱ)]
    {J : UnionClosedDualLattice (insert (∅ : Finset α) ℱ)} (hJ : SupIrred J)
    (hhall : ∀ S ⊆ deficitUpperFilter J,
      S.card ≤
        (∑ s ∈ surplusBelowSet J S, ((boundaryLowerCovers J s).card - 1)) +
          (nonBoundaryCompl J).card) :
    ∃ x ∈ ℱ.biUnion id, ℱ.card ≤ 2 * (ℱ.filter (fun A => x ∈ A)).card :=
  frankl_of_exists_supIrred_unionClosedDualLattice
    ⟨J, hJ, (two_mul_card_upperFilter_le_of_hall_surplus_add_nonBoundaryCompl hJ hhall).1⟩

end SurplusBeforeDeficit

end TruthMines.UnionClosed
