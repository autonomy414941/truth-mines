/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Logic.Relation
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import TruthMines.Core.GameTheory.SocialChoice.BasicAndMay
import Mathlib.Order.Filter.Ultrafilter.Basic

set_option autoImplicit false

/-!
# Arrow's Impossibility Theorem, Kirman–Sondermann Ultrafilters, and Sen's Paretian Liberal

This module proves two landmark impossibility theorems of social choice theory:

1. **Kirman–Sondermann Ultrafilter Characterization (1972) and Arrow's Impossibility Theorem
   (1951/1963)**:
   - Over an arbitrary electorate `V` (finite or infinite) and an alternative set `A` with at
     least three distinct alternatives, the family of decisive coalitions of any Weak Pareto,
     strictly IIA `WeakSWF V A` forms a Mathlib `Ultrafilter V` (`WeakSWF.decisiveUltrafilter`,
     `kirman_sondermann_ultrafilter`).
   - When `V` is finite (`[Finite V]`), Mathlib's `Ultrafilter.eq_pure_of_finite` extracts a
     unique dictator (`arrow_impossibility_weakSWF`, `arrow_impossibility`,
     `arrow_impossibility_of_card`).
   - Extending via bottom-demotion (`WeakRanking.pushBottom`) yields Arrow's original 1951/1963
     theorem on the full weak-preference domain allowing indifference for both voters and society
     (`arrow_impossibility_fullWeak`, `arrow_impossibility_fullWeak_of_card`).
2. **Sen's Impossibility of a Paretian Liberal (1970)**:
   - No acyclic social preference relation (`SocialRelation.Acyclic`) satisfies both Weak Pareto
     and Minimal Liberalism (`sen_impossibility_paretian_liberal`), ruling out both weak and
     strict Social Welfare Functions (`sen_impossibility_weakSWF`, `sen_impossibility_swf`) and
     rationalizable choice rules (`exists_maximal_of_acyclic`).

## References

* K. J. Arrow, *Social Choice and Individual Values*, Cowles Commission Monograph 12, Wiley
  (1951); 2nd ed., Yale University Press (1963).
* A. P. Kirman and D. Sondermann, *Arrow's theorem, many agents, and invisible dictators*,
  J. Econom. Theory 5(2) (1972), 267–277.
* A. K. Sen, *The impossibility of a Paretian liberal*, J. Political Economy 78(1) (1970),
  152–157.
* A. Mas-Colell, M. D. Whinston, and J. R. Green, *Microeconomic Theory*, Oxford University Press
  (1995), Chapter 21.
* N. Nisan, T. Roughgarden, É. Tardos, and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press (2007), Chapter 9.
-/

@[expose] public section

namespace TruthMines.Core.GameTheory.SocialChoice

/-! ## Helper Ranking Constructors for Two, Three, and Four Alternatives -/

section RankHelpers

variable {A : Type*}

/-- Ranking placing `a < b` at the very top of `base`. -/
private def rank2 (base : StrictRanking A) (a b : A) : StrictRanking A :=
  (base.pushTop a).pushTop b

private theorem rank2_lt (base : StrictRanking A) {a b : A} (hab : a ≠ b) :
    (rank2 base a b).lt a b :=
  StrictRanking.pushTop_lt_self b _ hab

/-- Ranking placing `a < b < c` at the very top of `base`. -/
private def rank3 (base : StrictRanking A) (a b c : A) : StrictRanking A :=
  ((base.pushTop a).pushTop b).pushTop c

private theorem rank3_lt_ab (base : StrictRanking A) {a b c : A}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (rank3 base a b c).lt a b := by
  rw [rank3, StrictRanking.pushTop_lt_of_ne c _ hac hbc]
  exact StrictRanking.pushTop_lt_self b _ hab

private theorem rank3_lt_bc (base : StrictRanking A) {a b c : A} (hbc : b ≠ c) :
    (rank3 base a b c).lt b c :=
  StrictRanking.pushTop_lt_self c _ hbc

private theorem rank3_lt_ac (base : StrictRanking A) {a b c : A} (hac : a ≠ c) :
    (rank3 base a b c).lt a c :=
  StrictRanking.pushTop_lt_self c _ hac

/-- Ranking placing `a < b < c < d` at the very top of `base`. -/
private def rank4 (base : StrictRanking A) (a b c d : A) : StrictRanking A :=
  (((base.pushTop a).pushTop b).pushTop c).pushTop d

private theorem rank4_lt_ab (base : StrictRanking A) {a b c d : A}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (rank4 base a b c d).lt a b := by
  rw [rank4, StrictRanking.pushTop_lt_of_ne d _ had hbd]
  exact rank3_lt_ab base hab hac hbc

private theorem rank4_lt_bc (base : StrictRanking A) {a b c d : A}
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (rank4 base a b c d).lt b c := by
  rw [rank4, StrictRanking.pushTop_lt_of_ne d _ hbd hcd]
  exact rank3_lt_bc base hbc

private theorem rank4_lt_cd (base : StrictRanking A) {a b c d : A} (hcd : c ≠ d) :
    (rank4 base a b c d).lt c d :=
  StrictRanking.pushTop_lt_self d _ hcd

/-- Given at least three distinct elements in `A`, any pair `x, y : A` admits a third element
distinct from both. -/
private theorem exists_third_ne {a b c : A} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (x y : A) : ∃ z : A, z ≠ x ∧ z ≠ y := by
  by_cases ha : a ≠ x ∧ a ≠ y
  · exact ⟨a, ha⟩
  · by_cases hb : b ≠ x ∧ b ≠ y
    · exact ⟨b, hb⟩
    · refine ⟨c, ?_, ?_⟩
      · intro hcx
        subst hcx
        push Not at ha hb
        by_cases hax : a = c
        · exact hac hax
        · have hay := ha hax
          by_cases hbx : b = c
          · exact hbc hbx
          · exact hab (hay.trans (hb hbx).symm)
      · intro hcy
        subst hcy
        push Not at ha hb
        by_cases hax : a = x
        · by_cases hbx : b = x
          · exact hab (hax.trans hbx.symm)
          · exact hbc (hb hbx)
        · exact hac (ha hax)

end RankHelpers

/-! ## Arrow's Impossibility Theorem (1951/1963) via Mathlib Ultrafilters -/

section Arrow

variable {V A : Type*}

namespace WeakSWF

/-- Coalition `G ⊆ V` is *decisive* for `(a, b)` under `F` if whenever every voter in `G`
strictly prefers `b` to `a`, society strictly prefers `b` to `a`. -/
def Decisive (F : WeakSWF V A) (G : Set V) (a b : A) : Prop :=
  ∀ P : Profile V A, (∀ i ∈ G, (P i).lt a b) → (F P).lt a b

/-- Coalition `G ⊆ V` is *almost decisive* for `(a, b)` under `F` if whenever every voter in `G`
strictly prefers `b` to `a` and every voter outside `G` strictly prefers `a` to `b`, society
strictly prefers `b` to `a`. -/
def AlmostDecisive (F : WeakSWF V A) (G : Set V) (a b : A) : Prop :=
  ∀ P : Profile V A, (∀ i ∈ G, (P i).lt a b) → (∀ i ∉ G, (P i).lt b a) → (F P).lt a b

theorem Decisive.almostDecisive {F : WeakSWF V A} {G : Set V} {a b : A}
    (h : Decisive F G a b) : AlmostDecisive F G a b :=
  fun P hG _ => h P hG

/-- Under strict IIA, a coalition is almost decisive for `(a, b)` (`a ≠ b`) as soon as it prevails
at a single witness profile where `G` and `Gᶜ` strictly disagree on `(a, b)`. -/
theorem almostDecisive_of_witness {F : WeakSWF V A} (hIIA : StrictIIA F)
    {G : Set V} {a b : A} (hab : a ≠ b) {P : Profile V A}
    (hG : ∀ i ∈ G, (P i).lt a b) (hGc : ∀ i ∉ G, (P i).lt b a) (hFP : (F P).lt a b) :
    AlmostDecisive F G a b := by
  intro Q hQG hQGc
  refine (hIIA P Q a b hab ?_).mp hFP
  intro i
  by_cases hi : i ∈ G
  · exact iff_of_true (hG i hi) (hQG i hi)
  · exact iff_of_false ((P i).asymm (hGc i hi)) ((Q i).asymm (hQGc i hi))

/-- Right field-expansion step: if `G` is almost decisive for `(a, b)` and `c ∉ {a, b}`, then `G`
is decisive for `(a, c)`. -/
theorem decisive_of_almostDecisive_right {F : WeakSWF V A}
    (hWP : WeakPareto F) (hIIA : StrictIIA F) {G : Set V} {a b c : A}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hAD : AlmostDecisive F G a b) :
    Decisive F G a c := by
  classical
  intro P hPG
  let base := Classical.choice (StrictRanking.nonempty A)
  let Q : Profile V A := fun i =>
    if i ∈ G then rank3 base a b c
    else if (P i).lt a c then rank3 base b a c
    else rank3 base b c a
  have hQ_ab_G : ∀ i ∈ G, (Q i).lt a b := by
    intro i hi
    simp only [Q, hi, ↓reduceIte]
    exact rank3_lt_ab base hab hac hbc
  have hQ_ab_Gc : ∀ i ∉ G, (Q i).lt b a := by
    intro i hi
    simp only [Q, hi, ↓reduceIte]
    split_ifs
    · exact rank3_lt_ab base hab.symm hbc hac
    · exact rank3_lt_ac base hab.symm
  have hQ_bc : ∀ i, (Q i).lt b c := by
    intro i
    simp only [Q]
    split_ifs
    · exact rank3_lt_bc base hbc
    · exact rank3_lt_ac base hbc
    · exact rank3_lt_ab base hbc hab.symm hac.symm
  have hFQ_ab : (F Q).lt a b := hAD Q hQ_ab_G hQ_ab_Gc
  have hFQ_bc : (F Q).lt b c := hWP Q b c hQ_bc
  have hFQ_ac : (F Q).lt a c := (F Q).lt_trans hFQ_ab hFQ_bc
  refine (hIIA Q P a c hac ?_).mp hFQ_ac
  intro i
  by_cases hi : i ∈ G
  · simp only [Q, hi, ↓reduceIte]
    exact iff_of_true (rank3_lt_ac base hac) (hPG i hi)
  · simp only [Q, hi, ↓reduceIte]
    by_cases hP : (P i).lt a c
    · simp only [hP, ↓reduceIte, iff_true]
      exact rank3_lt_bc base hac
    · simp only [hP, ↓reduceIte, iff_false]
      exact (rank3 base b c a).asymm (rank3_lt_bc base hac.symm)

/-- Left field-expansion step: if `G` is almost decisive for `(a, b)` and `c ∉ {a, b}`, then `G`
is decisive for `(c, b)`. -/
theorem decisive_of_almostDecisive_left {F : WeakSWF V A}
    (hWP : WeakPareto F) (hIIA : StrictIIA F) {G : Set V} {a b c : A}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hAD : AlmostDecisive F G a b) :
    Decisive F G c b := by
  classical
  intro P hPG
  let base := Classical.choice (StrictRanking.nonempty A)
  let Q : Profile V A := fun i =>
    if i ∈ G then rank3 base c a b
    else if (P i).lt c b then rank3 base c b a
    else rank3 base b c a
  have hQ_ca : ∀ i, (Q i).lt c a := by
    intro i
    simp only [Q]
    split_ifs
    · exact rank3_lt_ab base hac.symm hbc.symm hab
    · exact rank3_lt_ac base hac.symm
    · exact rank3_lt_bc base hac.symm
  have hQ_ab_G : ∀ i ∈ G, (Q i).lt a b := by
    intro i hi
    simp only [Q, hi, ↓reduceIte]
    exact rank3_lt_bc base hab
  have hQ_ab_Gc : ∀ i ∉ G, (Q i).lt b a := by
    intro i hi
    simp only [Q, hi, ↓reduceIte]
    split_ifs
    · exact rank3_lt_bc base hab.symm
    · exact rank3_lt_ac base hab.symm
  have hFQ_ca : (F Q).lt c a := hWP Q c a hQ_ca
  have hFQ_ab : (F Q).lt a b := hAD Q hQ_ab_G hQ_ab_Gc
  have hFQ_cb : (F Q).lt c b := (F Q).lt_trans hFQ_ca hFQ_ab
  refine (hIIA Q P c b hbc.symm ?_).mp hFQ_cb
  intro i
  by_cases hi : i ∈ G
  · simp only [Q, hi, ↓reduceIte]
    exact iff_of_true (rank3_lt_ac base hbc.symm) (hPG i hi)
  · simp only [Q, hi, ↓reduceIte]
    by_cases hP : (P i).lt c b
    · simp only [hP, ↓reduceIte, iff_true]
      exact rank3_lt_ab base hbc.symm hac.symm hab.symm
    · simp only [hP, ↓reduceIte, iff_false]
      exact (rank3 base b c a).asymm (rank3_lt_ab base hbc hab.symm hac.symm)

/-- **Field Expansion / Neutrality Lemma**: when `A` has at least three distinct alternatives,
any coalition almost decisive for a single distinct pair `(a, b)` is globally decisive for every
distinct pair `(x, y)`. -/
theorem decisive_all_of_almostDecisive {F : WeakSWF V A}
    (hA : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hWP : WeakPareto F) (hIIA : StrictIIA F)
    {G : Set V} {a b : A} (hab : a ≠ b) (hAD : AlmostDecisive F G a b) :
    ∀ x y : A, x ≠ y → Decisive F G x y := by
  obtain ⟨a₀, b₀, c₀, hab₀, hbc₀, hac₀⟩ := hA
  obtain ⟨c, hca, hcb⟩ := exists_third_ne hab₀ hbc₀ hac₀ a b
  have hD_ac : Decisive F G a c :=
    decisive_of_almostDecisive_right hWP hIIA hab hcb.symm hca.symm hAD
  have hD_cb : Decisive F G c b :=
    decisive_of_almostDecisive_left hWP hIIA hab hcb.symm hca.symm hAD
  have hD_ab : Decisive F G a b :=
    decisive_of_almostDecisive_right hWP hIIA hca.symm hcb hab hD_ac.almostDecisive
  have hD_bc : Decisive F G b c :=
    decisive_of_almostDecisive_left hWP hIIA hca.symm hcb hab hD_ac.almostDecisive
  have hD_ca : Decisive F G c a :=
    decisive_of_almostDecisive_right hWP hIIA hcb hab.symm hca hD_cb.almostDecisive
  have hD_ba : Decisive F G b a :=
    decisive_of_almostDecisive_right hWP hIIA hcb.symm hca hab.symm hD_bc.almostDecisive
  have hD_ay : ∀ y : A, a ≠ y → Decisive F G a y := by
    intro y hay
    by_cases hyb : y = b
    · exact hyb ▸ hD_ab
    · exact decisive_of_almostDecisive_right hWP hIIA hab (Ne.symm hyb) hay hAD
  intro x y hxy
  by_cases hxa : x = a
  · subst hxa
    exact hD_ay y hxy
  · by_cases hya : y = a
    · subst hya
      by_cases hxb : x = b
      · exact hxb ▸ hD_ba
      · exact decisive_of_almostDecisive_left hWP hIIA hab.symm (Ne.symm hxa) (Ne.symm hxb)
          hD_ba.almostDecisive
    · have hDay : Decisive F G a y := hD_ay y (Ne.symm hya)
      exact decisive_of_almostDecisive_left hWP hIIA (Ne.symm hya) (Ne.symm hxy) (Ne.symm hxa)
        hDay.almostDecisive

theorem decisive_inter {F : WeakSWF V A}
    (hA : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hWP : WeakPareto F) (hIIA : StrictIIA F)
    {G H : Set V}
    (hG : ∀ x y : A, x ≠ y → Decisive F G x y)
    (hH : ∀ x y : A, x ≠ y → Decisive F H x y) :
    ∀ x y : A, x ≠ y → Decisive F (G ∩ H) x y := by
  classical
  rcases hA with ⟨a, b, c, hab, hbc, hac⟩
  let base := Classical.choice (StrictRanking.nonempty A)
  let P : Profile V A := fun i =>
    if i ∈ G then
      if i ∈ H then rank3 base a b c else rank3 base c a b
    else
      if i ∈ H then rank3 base b c a else rank3 base c b a
  have hP_ab : ∀ i ∈ G, (P i).lt a b := by
    intro i hi
    simp only [P, hi, ↓reduceIte]
    split_ifs
    · exact rank3_lt_ab base hab hac hbc
    · exact rank3_lt_bc base hab
  have hP_bc : ∀ i ∈ H, (P i).lt b c := by
    intro i hi
    simp only [P, hi, ↓reduceIte]
    split_ifs
    · exact rank3_lt_bc base hbc
    · exact rank3_lt_ab base hbc hab.symm hac.symm
  have hFP_ac : (F P).lt a c :=
    (F P).lt_trans (hG a b hab P hP_ab) (hH b c hbc P hP_bc)
  have hAD : AlmostDecisive F (G ∩ H) a c := by
    refine almostDecisive_of_witness hIIA hac (P := P) ?_ ?_ hFP_ac
    · intro i ⟨hiG, hiH⟩
      simp only [P, hiG, hiH, ↓reduceIte]
      exact rank3_lt_ac base hac
    · intro i hi
      by_cases hiG : i ∈ G
      · have hiH : i ∉ H := fun h => hi ⟨hiG, h⟩
        simp only [P, hiG, hiH, ↓reduceIte]
        exact rank3_lt_ab base hac.symm hbc.symm hab
      · by_cases hiH : i ∈ H
        · simp only [P, hiG, hiH, ↓reduceIte]
          exact rank3_lt_bc base hac.symm
        · simp only [P, hiG, hiH, ↓reduceIte]
          exact rank3_lt_ac base hac.symm
  exact decisive_all_of_almostDecisive ⟨a, b, c, hab, hbc, hac⟩ hWP hIIA hac hAD

theorem decisive_compl_notMem_iff {F : WeakSWF V A}
    (hA : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hWP : WeakPareto F) (hIIA : StrictIIA F) (G : Set V) :
    ¬ (∀ x y : A, x ≠ y → Decisive F Gᶜ x y) ↔
      (∀ x y : A, x ≠ y → Decisive F G x y) := by
  classical
  rcases hA with ⟨a, b, c, hab, hbc, hac⟩
  let base := Classical.choice (StrictRanking.nonempty A)
  constructor
  · intro hGc
    let P : Profile V A := fun i =>
      if i ∈ G then rank3 base b c a else rank3 base c a b
    have hP_ca : ∀ i, (P i).lt c a := by
      intro i
      simp only [P]
      split_ifs
      · exact rank3_lt_bc base hac.symm
      · exact rank3_lt_ab base hac.symm hbc.symm hab
    have hFP_ca : (F P).lt c a := hWP P c a hP_ca
    rcases (F P).lt_neg_trans b hFP_ca with hFP_cb | hFP_ba
    · exfalso
      apply hGc
      have hAD : AlmostDecisive F Gᶜ c b := by
        refine almostDecisive_of_witness hIIA hbc.symm (P := P) ?_ ?_ hFP_cb
        · intro i hi
          have hni : i ∉ G := hi
          simp only [P, hni, ↓reduceIte]
          exact rank3_lt_ac base hbc.symm
        · intro i hi
          have hgi : i ∈ G := by
            by_contra h
            exact hi h
          simp only [P, hgi, ↓reduceIte]
          exact rank3_lt_ab base hbc hab.symm hac.symm
      exact decisive_all_of_almostDecisive ⟨a, b, c, hab, hbc, hac⟩ hWP hIIA hbc.symm hAD
    · have hAD : AlmostDecisive F G b a := by
        refine almostDecisive_of_witness hIIA hab.symm (P := P) ?_ ?_ hFP_ba
        · intro i hi
          simp only [P, hi, ↓reduceIte]
          exact rank3_lt_ac base hab.symm
        · intro i hi
          simp only [P, hi, ↓reduceIte]
          exact rank3_lt_bc base hab
      exact decisive_all_of_almostDecisive ⟨a, b, c, hab, hbc, hac⟩ hWP hIIA hab.symm hAD
  · intro hG hGc
    let P : Profile V A := fun i =>
      if i ∈ G then rank2 base a b else rank2 base b a
    have hFP_ab : (F P).lt a b := hG a b hab P (fun i hi => by
      simp only [P, hi, ↓reduceIte]; exact rank2_lt base hab)
    have hFP_ba : (F P).lt b a := hGc b a hab.symm P (fun i hi => by
      have hni : i ∉ G := hi
      simp only [P, hni, ↓reduceIte]; exact rank2_lt base hab.symm)
    exact (F P).lt_asymm hFP_ab hFP_ba

/-- Globally decisive coalitions of a Weak Pareto, strictly IIA `WeakSWF V A` (with `|A| ≥ 3`)
form a Mathlib `Ultrafilter V`. -/
noncomputable def decisiveUltrafilter (F : WeakSWF V A)
    (hA : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hWP : WeakPareto F) (hIIA : StrictIIA F) : Ultrafilter V :=
  Ultrafilter.ofComplNotMemIff
    { sets := {G | ∀ x y : A, x ≠ y → Decisive F G x y}
      univ_sets := fun x y _ P hP => hWP P x y (fun i => hP i trivial)
      sets_of_superset := fun hG hGH x y hxy P hP => hG x y hxy P (fun i hi => hP i (hGH hi))
      inter_sets := fun hG hH => decisive_inter hA hWP hIIA hG hH }
    (decisive_compl_notMem_iff hA hWP hIIA)

theorem mem_decisiveUltrafilter_iff {F : WeakSWF V A}
    (hA : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hWP : WeakPareto F) (hIIA : StrictIIA F) (G : Set V) :
    G ∈ decisiveUltrafilter F hA hWP hIIA ↔ ∀ x y : A, x ≠ y → Decisive F G x y :=
  Iff.rfl

end WeakSWF

/-- **Kirman–Sondermann Ultrafilter Theorem (1972)**: over any electorate `V` (finite or
infinite) and any alternative set `A` with at least three elements, every Weak Pareto, strictly
IIA social welfare function `F : WeakSWF V A` is uniquely determined by an `Ultrafilter V`:
society strictly prefers `b` to `a` (`a ≠ b`) iff the coalition of voters preferring `b` to `a`
belongs to the ultrafilter. -/
theorem kirman_sondermann_ultrafilter {V A : Type*} (F : WeakSWF V A)
    (hA : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hWP : F.WeakPareto) (hIIA : F.StrictIIA) :
    ∃! U : Ultrafilter V,
      ∀ (P : Profile V A) (a b : A), a ≠ b → ((F P).lt a b ↔ {i | (P i).lt a b} ∈ U) := by
  let U := F.decisiveUltrafilter hA hWP hIIA
  refine ⟨U, ?_, ?_⟩
  · intro P a b hab
    constructor
    · intro hFP
      by_contra hnot
      have hcompl : {i | (P i).lt a b}ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnot
      have hrev : {i | (P i).lt b a} = {i | (P i).lt a b}ᶜ := by
        ext i; simp [(P i).lt_iff_not_lt hab.symm]
      rw [← hrev] at hcompl
      have hdec := (WeakSWF.mem_decisiveUltrafilter_iff hA hWP hIIA _).mp hcompl b a hab.symm
      exact (F P).lt_asymm hFP (hdec P (fun _ hi => hi))
    · intro hmem
      have hdec := (WeakSWF.mem_decisiveUltrafilter_iff hA hWP hIIA _).mp hmem a b hab
      exact hdec P (fun _ hi => hi)
  · intro U' hU'
    classical
    have ⟨a, b, _, hab, _, _⟩ := hA
    let base := Classical.choice (StrictRanking.nonempty A)
    ext G
    let P : Profile V A := fun i =>
      if i ∈ G then rank2 base a b else rank2 base b a
    have hset : {i | (P i).lt a b} = G := by
      ext i
      by_cases hi : i ∈ G
      · simp [P, hi, rank2_lt base hab]
      · simp [P, hi, (rank2 base b a).asymm (rank2_lt base hab.symm)]
    have h1 := hU' P a b hab
    have h2 : (F P).lt a b ↔ {i | (P i).lt a b} ∈ U := by
      constructor
      · intro hFP
        by_contra hnot
        have hcompl : {i | (P i).lt a b}ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnot
        have hrev : {i | (P i).lt b a} = {i | (P i).lt a b}ᶜ := by
          ext i; simp [(P i).lt_iff_not_lt hab.symm]
        rw [← hrev] at hcompl
        have hdec := (WeakSWF.mem_decisiveUltrafilter_iff hA hWP hIIA _).mp hcompl b a hab.symm
        exact (F P).lt_asymm hFP (hdec P (fun _ hi => hi))
      · intro hmem
        have hdec := (WeakSWF.mem_decisiveUltrafilter_iff hA hWP hIIA _).mp hmem a b hab
        exact hdec P (fun _ hi => hi)
    rw [hset] at h1 h2
    exact h1.symm.trans h2

/-- **Arrow's Impossibility Theorem (1951/1963)** for weak social rankings on strict profiles:
when `V` is finite and `A` has at least three alternatives, every Weak Pareto, strictly IIA
`WeakSWF V A` has a unique dictator `d : V` (and in particular admits no social ties). -/
theorem arrow_impossibility_weakSWF {V A : Type*} [Finite V] (F : WeakSWF V A)
    (hA : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hWP : F.WeakPareto) (hIIA : F.StrictIIA) :
    ∃! d : V, ∀ (P : Profile V A) (a b : A), (F P).lt a b ↔ (P d).lt a b := by
  obtain ⟨U, hU, hU_uniq⟩ := kirman_sondermann_ultrafilter F hA hWP hIIA
  obtain ⟨d, rfl⟩ := Ultrafilter.eq_pure_of_finite U
  refine ⟨d, ?_, ?_⟩
  · intro P a b
    by_cases hab : a = b
    · subst hab
      exact iff_of_false ((F P).lt_irrefl a) ((P d).irrefl a)
    · rw [hU P a b hab, Ultrafilter.mem_pure]
      rfl
  · intro d' hd'
    have hpure : (pure d' : Ultrafilter V) = pure d := by
      refine hU_uniq (pure d') (fun P a b _ => ?_)
      rw [hd' P a b, Ultrafilter.mem_pure]
      rfl
    exact Ultrafilter.pure_injective hpure

/-- Corollary of Arrow's Impossibility Theorem for `WeakSWF V A` under Weak Pareto and standard
(weak) IIA. -/
theorem arrow_impossibility_weakSWF_dictatorial {V A : Type*} [Finite V] (F : WeakSWF V A)
    (hA : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hWP : F.WeakPareto) (hIIA : F.IIA) :
    F.Dictatorial := by
  obtain ⟨d, hd, _⟩ := arrow_impossibility_weakSWF F hA hWP hIIA.strictIIA
  exact ⟨d, fun P a b h => (hd P a b).mpr h⟩

/-- **Arrow's Impossibility Theorem (1951/1963)** for strict Social Welfare Functions `SWF V A`:
when `V` is finite and `A` has at least three distinct alternatives, every Weak Pareto and IIA
strict SWF has a unique dictator `d : V` with `∀ P, F P = P d`. -/
theorem arrow_impossibility {V A : Type*} [Finite V] (F : SWF V A)
    (hA : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hWP : F.WeakPareto) (hIIA : F.IIA) :
    ∃! d : V, F.IsDictator d := by
  obtain ⟨d, hd, huniq⟩ := arrow_impossibility_weakSWF F.toWeakSWF hA
    (SWF.toWeakSWF_weakPareto hWP) (SWF.toWeakSWF_strictIIA hIIA)
  refine ⟨d, ?_, ?_⟩
  · intro P
    ext a b
    simpa [SWF.toWeakSWF] using hd P a b
  · intro d' hd'
    refine huniq d' (fun P a b => ?_)
    simp [SWF.toWeakSWF, hd' P]

/-- Cardinality-hypothesis form of Arrow's Impossibility Theorem (`3 ≤ Fintype.card A`). -/
theorem arrow_impossibility_of_card {V A : Type*} [Finite V] [Fintype A] (F : SWF V A)
    (hA : 3 ≤ Fintype.card A) (hWP : F.WeakPareto) (hIIA : F.IIA) :
    ∃! d : V, F.IsDictator d := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card A)
  exact arrow_impossibility F ⟨a, b, c, hab, hbc, hac⟩ hWP hIIA

/-- **Arrow's Impossibility Theorem (1951/1963)** on the original full weak-preference domain
`FullWeakSWF V A` (allowing individual and social indifference): when `V` is finite and `A` has
at least three distinct alternatives, every Weak Pareto and IIA `FullWeakSWF V A` has a unique
dictator `d : V`. -/
theorem arrow_impossibility_fullWeak {V A : Type*} [Finite V] (F : FullWeakSWF V A)
    (hA : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hWP : F.WeakPareto) (hIIA : F.IIA) :
    ∃! d : V, F.IsDictator d := by
  classical
  let F_strict : WeakSWF V A := fun P => F (fun i => (P i).toWeakRanking)
  have hWP_s : F_strict.WeakPareto := by
    intro P a b hall
    exact hWP (fun i => (P i).toWeakRanking) a b (fun i => by simpa using hall i)
  have hIIA_s : F_strict.StrictIIA := by
    intro P Q a b hab hPQ
    simp only [F_strict, WeakRanking.lt_iff_not_le]
    apply not_congr
    refine hIIA (fun i => (P i).toWeakRanking) (fun i => (Q i).toWeakRanking) b a (fun i => ?_)
    have hPQ' : (P i).lt b a ↔ (Q i).lt b a := by
      rw [(P i).lt_iff_not_lt hab.symm, (Q i).lt_iff_not_lt hab.symm, hPQ i]
    constructor
    · simp [StrictRanking.le, hab.symm, hPQ']
    · simp [StrictRanking.le, hab, hPQ i]
  obtain ⟨d, hd, huniq⟩ := arrow_impossibility_weakSWF F_strict hA hWP_s hIIA_s
  let base := Classical.choice (StrictRanking.nonempty A)
  refine ⟨d, ?_, ?_⟩
  · intro P a b hPd
    have hab : a ≠ b := fun h => (P d).lt_irrefl a (h ▸ hPd)
    obtain ⟨a₀, b₀, c₀, hab₀, hbc₀, hac₀⟩ := hA
    obtain ⟨c, hca, hcb⟩ := exists_third_ne hab₀ hbc₀ hac₀ a b
    let Q : WeakProfile V A := fun i =>
      if i = d then (rank3 base a c b).toWeakRanking else (P i).pushBottom c
    -- Step 1: `(F Q).lt a c` via IIA against a strict profile where only `d` ranks `a < c`.
    let S : Profile V A := fun i =>
      if i = d then rank2 base a c else rank2 base c a
    have hFS_ac : (F_strict S).lt a c := by
      rw [hd S a c]
      simp [S, rank2_lt base hca.symm]
    have hFQ_ac : (F Q).lt a c := by
      rw [WeakRanking.lt_iff_not_le]
      rw [WeakRanking.lt_iff_not_le] at hFS_ac
      intro hQca
      apply hFS_ac
      refine (hIIA Q (fun i => (S i).toWeakRanking) c a ?_).mp hQca
      intro i
      by_cases hid : i = d
      · subst hid
        have h1 : (rank3 base a c b).lt a c := rank3_lt_ab base hca.symm hab hcb
        have h2 : (rank2 base a c).lt a c := rank2_lt base hca.symm
        simp only [Q, S, ↓reduceIte, StrictRanking.toWeakRanking_le, StrictRanking.le, hca,
          hca.symm, or_false]
        exact ⟨iff_of_false ((rank3 base a c b).asymm h1) ((rank2 base a c).asymm h2),
          iff_of_true h1 h2⟩
      · have h1 : ((P i).pushBottom c).lt c a := WeakRanking.pushBottom_lt_of_ne c (P i) hca.symm
        have h2 : (rank2 base c a).lt c a := rank2_lt base hca
        simp only [Q, S, hid, ↓reduceIte, StrictRanking.toWeakRanking_le, StrictRanking.le, hca,
          hca.symm, or_false]
        exact ⟨iff_of_true h1.1 h2, iff_of_false h1.2 ((rank2 base c a).asymm h2)⟩
    -- Step 2: `(F Q).lt c b` by Weak Pareto.
    have hFQ_cb : (F Q).lt c b := by
      refine hWP Q c b (fun i => ?_)
      by_cases hid : i = d
      · subst hid
        simp only [Q, ↓reduceIte, StrictRanking.toWeakRanking_lt]
        exact rank3_lt_bc base hcb
      · simp only [Q, hid, ↓reduceIte]
        exact WeakRanking.pushBottom_lt_of_ne c (P i) hcb.symm
    -- Step 3: `(F Q).lt a b` by transitivity, then transfer to `P` by IIA.
    have hFQ_ab : (F Q).lt a b := (F Q).lt_trans hFQ_ac hFQ_cb
    rw [WeakRanking.lt_iff_not_le] at hFQ_ab ⊢
    intro hPba
    apply hFQ_ab
    refine (hIIA P Q b a ?_).mp hPba
    intro i
    by_cases hid : i = d
    · subst hid
      have h1 : (rank3 base a c b).lt a b := rank3_lt_ac base hab
      simp only [Q, ↓reduceIte, StrictRanking.toWeakRanking_le, StrictRanking.le, hab, hab.symm,
        or_false]
      exact ⟨iff_of_false hPd.2 ((rank3 base a c b).asymm h1), iff_of_true hPd.1 h1⟩
    · simp only [Q, hid, ↓reduceIte]
      exact ⟨(WeakRanking.pushBottom_le_iff_of_ne c (P i) hcb.symm hca.symm).symm,
        (WeakRanking.pushBottom_le_iff_of_ne c (P i) hca.symm hcb.symm).symm⟩
  · intro d' hd'
    refine huniq d' (fun P a b => ?_)
    constructor
    · intro hFP
      by_cases hab : a = b
      · exact absurd (hab ▸ hFP) ((F_strict P).lt_irrefl a)
      · by_contra hnot
        have hba : (P d').lt b a := (P d').lt_of_ne_of_not_lt (Ne.symm hab) hnot
        have hFba : (F_strict P).lt b a :=
          hd' (fun i => (P i).toWeakRanking) b a (by simpa using hba)
        exact (F_strict P).lt_asymm hFP hFba
    · intro hlt
      exact hd' (fun i => (P i).toWeakRanking) a b (by simpa using hlt)

/-- Cardinality-hypothesis form of Arrow's Theorem on the full weak-preference domain
(`3 ≤ Fintype.card A`). -/
theorem arrow_impossibility_fullWeak_of_card {V A : Type*} [Finite V] [Fintype A]
    (F : FullWeakSWF V A) (hA : 3 ≤ Fintype.card A)
    (hWP : F.WeakPareto) (hIIA : F.IIA) :
    ∃! d : V, F.IsDictator d := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card A)
  exact arrow_impossibility_fullWeak F ⟨a, b, c, hab, hbc, hac⟩ hWP hIIA

end Arrow

/-! ## Sen's Impossibility of a Paretian Liberal (1970) -/

section Sen

variable {V A : Type*}

/-- A general strict social preference relation assigned to each strict preference profile.
`R P a b` means society strictly prefers `b` to `a` under profile `P`. -/
abbrev SocialRelation (V A : Type*) := Profile V A → A → A → Prop

namespace SocialRelation

/-- Acyclicity: for every profile `P`, the strict social preference relation `R P` has no
directed cycle (equivalently, its transitive closure is irreflexive). -/
def Acyclic (R : SocialRelation V A) : Prop :=
  ∀ (P : Profile V A) (x : A), ¬ Relation.TransGen (R P) x x

/-- Weak Pareto for a social preference relation. -/
def WeakPareto (R : SocialRelation V A) : Prop :=
  ∀ (P : Profile V A) (a b : A), (∀ i, (P i).lt a b) → R P a b

/-- Individual `i` is decisive over the unordered pair `{a, b}` in both directions. -/
def IsDecisivePair (R : SocialRelation V A) (i : V) (a b : A) : Prop :=
  ∀ P : Profile V A, ((P i).lt a b → R P a b) ∧ ((P i).lt b a → R P b a)

/-- **Minimal Liberalism** (Sen 1970, Condition L*): there exist at least two distinct
individuals each decisive over at least one pair of distinct alternatives. -/
def MinimalLiberalism (R : SocialRelation V A) : Prop :=
  ∃ (i j : V), i ≠ j ∧ ∃ (a b c d : A), a ≠ b ∧ c ≠ d ∧
    IsDecisivePair R i a b ∧ IsDecisivePair R j c d

/-- Explicit distinct-pairs form of Minimal Liberalism (`{a, b} ≠ {c, d}` as unordered pairs). -/
def MinimalLiberalismDistinctPairs (R : SocialRelation V A) : Prop :=
  ∃ (i j : V), i ≠ j ∧ ∃ (a b c d : A), a ≠ b ∧ c ≠ d ∧ ({a, b} : Set A) ≠ {c, d} ∧
    IsDecisivePair R i a b ∧ IsDecisivePair R j c d

theorem MinimalLiberalismDistinctPairs.toMinimalLiberalism {R : SocialRelation V A}
    (h : MinimalLiberalismDistinctPairs R) : MinimalLiberalism R := by
  obtain ⟨i, j, hij, a, b, c, d, hab, hcd, _, hi, hj⟩ := h
  exact ⟨i, j, hij, a, b, c, d, hab, hcd, hi, hj⟩

theorem IsDecisivePair.symm {R : SocialRelation V A} {i : V} {a b : A}
    (h : IsDecisivePair R i a b) : IsDecisivePair R i b a :=
  fun P => ⟨(h P).2, (h P).1⟩

end SocialRelation

/-- Stronger transitive-closure maximality helper for acyclic relations on finite sets. -/
private theorem exists_transGen_maximal_of_acyclic {r : A → A → Prop}
    (hacyc : ∀ x, ¬ Relation.TransGen r x x) {s : Finset A} (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, ¬ Relation.TransGen r x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t _ ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨m, hmt, hmax⟩ := ih ht
      by_cases hma : Relation.TransGen r m a
      · refine ⟨a, Finset.mem_insert_self a t, ?_⟩
        intro y hy hay
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact hacyc y hay
        · exact hmax y hyt (Relation.TransGen.trans hma hay)
      · refine ⟨m, Finset.mem_insert_of_mem hmt, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact hma
        · exact hmax y hyt
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      refine ⟨a, Finset.mem_insert_self a ∅, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy0
      · exact hacyc y
      · exact absurd hy0 (Finset.notMem_empty y)

/-- **Sen (1970), Lemma 1 (acyclicity and rationalizable choice)**: any acyclic strict relation
`r` on a finite nonempty set `s : Finset A` admits a maximal (undominated) alternative in `s`. -/
theorem exists_maximal_of_acyclic {r : A → A → Prop} (hacyc : ∀ x, ¬ Relation.TransGen r x x)
    {s : Finset A} (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, ¬ r x y := by
  obtain ⟨x, hxs, hmax⟩ := exists_transGen_maximal_of_acyclic hacyc hs
  exact ⟨x, hxs, fun y hy hxy => hmax y hy (Relation.TransGen.single hxy)⟩

/-- Helper for the overlapping-pair 3-cycle case in Sen's theorem: `i ≠ j` decisive over
`{a, b}` and `{b, d}` with `a, b, d` pairwise distinct. -/
private theorem sen_three_cycle {R : SocialRelation V A}
    (hacyc : R.Acyclic) (hWP : R.WeakPareto)
    {i j : V} (hij : i ≠ j) {a b d : A} (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (hi : R.IsDecisivePair i a b) (hj : R.IsDecisivePair j b d) : False := by
  classical
  let base := Classical.choice (StrictRanking.nonempty A)
  let P : Profile V A := fun k =>
    if k = j then rank3 base b d a else rank3 base d a b
  have h1 : R P a b := by
    refine (hi P).1 ?_
    simp only [P, hij, ↓reduceIte]
    exact rank3_lt_bc base hab
  have h2 : R P b d := by
    refine (hj P).1 ?_
    simp only [P, ↓reduceIte]
    exact rank3_lt_ab base hbd hab.symm had.symm
  have h3 : R P d a := by
    refine hWP P d a (fun k => ?_)
    by_cases hkj : k = j
    · subst hkj
      simp only [P, ↓reduceIte]
      exact rank3_lt_bc base had.symm
    · simp only [P, hkj, ↓reduceIte]
      exact rank3_lt_ab base had.symm hbd.symm hab
  have hcycle : Relation.TransGen (R P) a a :=
    Relation.TransGen.trans (Relation.TransGen.single h1)
      (Relation.TransGen.trans (Relation.TransGen.single h2) (Relation.TransGen.single h3))
  exact hacyc P a hcycle

/-- **Sen's Impossibility of a Paretian Liberal (1970, Theorem I)**: no acyclic social preference
relation can simultaneously satisfy Weak Pareto and Minimal Liberalism. -/
theorem sen_impossibility_paretian_liberal (R : SocialRelation V A) :
    ¬ (R.Acyclic ∧ R.WeakPareto ∧ R.MinimalLiberalism) := by
  classical
  rintro ⟨hacyc, hWP, i, j, hij, a, b, c, d, hab, hcd, hi, hj⟩
  -- Case split on overlaps between `{a, b}` and `{c, d}`
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd
      -- Same pair `{a, b}`: 2-cycle `a → b → a`
      let base := Classical.choice (StrictRanking.nonempty A)
      let P : Profile V A := fun k =>
        if k = i then rank2 base a b else rank2 base b a
      have h1 : R P a b := (hi P).1 (by simp only [P, ↓reduceIte]; exact rank2_lt base hab)
      have h2 : R P b a := (hj P).2 (by simp only [P, hij.symm, ↓reduceIte]; exact rank2_lt base hab.symm)
      exact hacyc P a (Relation.TransGen.trans (Relation.TransGen.single h1) (Relation.TransGen.single h2))
    · -- Overlap at `a`: `{b, a}` and `{a, d}`
      exact sen_three_cycle hacyc hWP hij hab.symm hcd hbd hi.symm hj
  · by_cases had : a = d
    · subst had
      by_cases hbc : b = c
      · subst hbc
        -- Same pair `{a, b}` in reverse order
        let base := Classical.choice (StrictRanking.nonempty A)
        let P : Profile V A := fun k =>
          if k = i then rank2 base a b else rank2 base b a
        have h1 : R P a b := (hi P).1 (by simp only [P, ↓reduceIte]; exact rank2_lt base hab)
        have h2 : R P b a := (hj P).1 (by simp only [P, hij.symm, ↓reduceIte]; exact rank2_lt base hab.symm)
        exact hacyc P a (Relation.TransGen.trans (Relation.TransGen.single h1) (Relation.TransGen.single h2))
      · -- Overlap at `a`: `{b, a}` and `{a, c}`
        exact sen_three_cycle hacyc hWP hij hab.symm hcd.symm hbc hi.symm hj.symm
    · by_cases hbc : b = c
      · subst hbc
        -- Overlap at `b`: `{a, b}` and `{b, d}`
        exact sen_three_cycle hacyc hWP hij hab hcd had hi hj
      · by_cases hbd : b = d
        · subst hbd
          -- Overlap at `b`: `{a, b}` and `{b, c}`
          exact sen_three_cycle hacyc hWP hij hab hcd.symm hac hi hj.symm
        · -- Disjoint pairs `{a, b}` and `{c, d}`: 4-cycle `a → b → c → d → a`
          let base := Classical.choice (StrictRanking.nonempty A)
          let P : Profile V A := fun k =>
            if k = i then rank4 base d a b c else rank4 base b c d a
          have h1 : R P a b := by
            refine (hi P).1 ?_
            simp only [P, ↓reduceIte]
            exact rank4_lt_bc base hab hac hbc
          have h2 : R P b c := by
            refine hWP P b c (fun k => ?_)
            by_cases hki : k = i
            · subst hki
              simp only [P, ↓reduceIte]
              exact rank4_lt_cd base hbc
            · simp only [P, hki, ↓reduceIte]
              exact rank4_lt_ab base hbc hbd (Ne.symm hab) hcd (Ne.symm hac)
          have h3 : R P c d := by
            refine (hj P).1 ?_
            simp only [P, Ne.symm hij, ↓reduceIte]
            exact rank4_lt_bc base hcd (Ne.symm hac) (Ne.symm had)
          have h4 : R P d a := by
            refine hWP P d a (fun k => ?_)
            by_cases hki : k = i
            · subst hki
              simp only [P, ↓reduceIte]
              exact rank4_lt_ab base (Ne.symm had) (Ne.symm hbd) (Ne.symm hcd) hab hac
            · simp only [P, hki, ↓reduceIte]
              exact rank4_lt_cd base (Ne.symm had)
          have hcycle : Relation.TransGen (R P) a a :=
            Relation.TransGen.trans (Relation.TransGen.single h1)
              (Relation.TransGen.trans (Relation.TransGen.single h2)
                (Relation.TransGen.trans (Relation.TransGen.single h3) (Relation.TransGen.single h4)))
          exact hacyc P a hcycle

/-- Transitive closure of a `WeakRanking`'s strict part equals its strict part. -/
theorem WeakRanking.lt_of_transGen (r : WeakRanking A) {x y : A}
    (h : Relation.TransGen r.lt x y) : r.lt x y := by
  induction h with
  | single hxy => exact hxy
  | tail _ hbc ih => exact r.lt_trans ih hbc

/-- The strict part of any `WeakRanking` is acyclic. -/
theorem WeakRanking.acyclic (r : WeakRanking A) (x : A) : ¬ Relation.TransGen r.lt x x :=
  fun h => r.lt_irrefl x (r.lt_of_transGen h)

/-- **Sen's Impossibility of a Paretian Liberal** for `WeakSWF V A`: no weak social welfare
function satisfies both Weak Pareto and Minimal Liberalism. -/
theorem sen_impossibility_weakSWF (F : WeakSWF V A) :
    ¬ (F.WeakPareto ∧ SocialRelation.MinimalLiberalism (fun P a b => (F P).lt a b)) := by
  rintro ⟨hWP, hML⟩
  exact sen_impossibility_paretian_liberal (fun P a b => (F P).lt a b)
    ⟨fun P x => (F P).acyclic x, hWP, hML⟩

/-- **Sen's Impossibility of a Paretian Liberal** for strict `SWF V A`: no strict social welfare
function satisfies both Weak Pareto and Minimal Liberalism. -/
theorem sen_impossibility_swf (F : SWF V A) :
    ¬ (F.WeakPareto ∧ SocialRelation.MinimalLiberalism (fun P a b => (F P).lt a b)) := by
  rintro ⟨hWP, hML⟩
  exact sen_impossibility_weakSWF F.toWeakSWF
    ⟨SWF.toWeakSWF_weakPareto hWP, by simpa [SWF.toWeakSWF] using hML⟩

end Sen

end TruthMines.Core.GameTheory.SocialChoice
