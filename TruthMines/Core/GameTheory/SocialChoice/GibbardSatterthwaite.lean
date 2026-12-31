/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.GameTheory.SocialChoice.ArrowAndSen
public import TruthMines.Core.GameTheory.SocialChoice.BasicAndMay
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false

/-!
# The Muller–Satterthwaite and Gibbard–Satterthwaite Theorems

This module establishes the equivalence between strategy-proofness and strong (Maskin)
monotonicity on full strict-preference domains and proves the **Muller–Satterthwaite Theorem
(1977)** and the **Gibbard–Satterthwaite Theorem (1973/1975)** by reduction to Arrow's
Impossibility Theorem (`arrow_impossibility`).

## Main results

1. **Equivalence of strategy-proofness and strong monotonicity** (Muller–Satterthwaite 1977,
   Proposition 1):
   - `SCF.StrategyProof.strongMonotone`, `SCF.StrongMonotone.strategyProof`, and
     `strategyProof_iff_strongMonotone`: on a finite electorate `V`, an SCF `f : SCF V A` is
     strategy-proof if and only if it is strongly (Maskin) monotone.
2. **Muller–Satterthwaite Theorem (1977)**:
   - `muller_satterthwaite_range`: for a finite electorate `V`, every strongly monotone SCF whose
     range contains at least three distinct alternatives has a unique range-dictator.
   - `muller_satterthwaite` and `muller_satterthwaite_of_card`: for surjective SCFs onto an
     alternative set with at least three elements (`3 ≤ Fintype.card A`), strong monotonicity
     implies a unique dictator.
3. **Gibbard–Satterthwaite Theorem (1973/1975)**:
   - `gibbard_satterthwaite_range`, `gibbard_satterthwaite`, `gibbard_satterthwaite_of_card`:
     every strategy-proof SCF whose range contains at least three distinct alternatives has a
     unique (range-)dictator.
   - `SCF.IsRangeDictator.strategyProof`, `strategyProof_iff_rangeDictatorial`, and
     `strategyProof_iff_dictatorial`: full characterization of strategy-proof SCFs when the
     range has size at least three.

## References

* A. Gibbard, *Manipulation of voting schemes: a general result*, Econometrica 41(4) (1973),
  587–601.
* M. A. Satterthwaite, *Strategy-proofness and Arrow's conditions: existence and correspondence
  theorems for voting procedures and social welfare functions*, J. Econom. Theory 10(2) (1975),
  187–217.
* E. Muller and M. A. Satterthwaite, *The equivalence of strong positive association and
  strategy-proofness*, J. Econom. Theory 14(2) (1977), 412–418.
* A. Mas-Colell, M. D. Whinston, and J. R. Green, *Microeconomic Theory*, Oxford University Press
  (1995), Chapter 21 (Section 21.D).
* N. Nisan, T. Roughgarden, É. Tardos, and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press (2007), Chapter 9 (Section 9.3.3).
-/

@[expose] public section

namespace TruthMines.Core.GameTheory.SocialChoice

variable {V A : Type*}

/-! ## Equivalence of Strategy-Proofness and Strong (Maskin) Monotonicity -/

section MonotonicityEquivalence

/-- Single-voter step: under strategy-proofness, if voter `i` changes their ranking without
dropping `f P` below any alternative that was below `f P`, the chosen outcome is unchanged. -/
theorem SCF.StrategyProof.strongMonotone_update [DecidableEq V] {f : SCF V A}
    (hsp : f.StrategyProof) (P : Profile V A) (i : V) (r' : StrictRanking A)
    (hmon : ∀ x, (P i).lt x (f P) → r'.lt x (f P)) :
    f (Function.update P i r') = f P := by
  by_contra hne
  let Q := Function.update P i r'
  have h1 : ¬ (P i).lt (f P) (f Q) := hsp P i r'
  have hPlt : (P i).lt (f Q) (f P) := (P i).lt_of_ne_of_not_lt hne h1
  have hrlt : r'.lt (f Q) (f P) := hmon (f Q) hPlt
  have h2 : ¬ (Q i).lt (f Q) (f (Function.update Q i (P i))) := hsp Q i (P i)
  have hupd : Function.update Q i (P i) = P := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Q, hji]
  rw [hupd] at h2
  have hQi : Q i = r' := Function.update_self i r' P
  rw [hQi] at h2
  exact h2 hrlt

/-- Strategy-proofness implies strong (Maskin) monotonicity for any finite electorate `V`. -/
theorem SCF.StrategyProof.strongMonotone [Finite V] [DecidableEq V] {f : SCF V A}
    (hsp : f.StrategyProof) : f.StrongMonotone := by
  have : Fintype V := Fintype.ofFinite V
  intro P Q hmon
  suffices ∀ (s : Finset V) (R : Profile V A),
      (∀ i ∉ s, R i = P i) →
      (∀ i ∈ s, R i = Q i) →
      f R = f P by
    exact this Finset.univ Q (fun _ hi => absurd (Finset.mem_univ _) hi) (fun _ _ => rfl)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro R hR _
    have hRP : R = P := funext fun i => hR i (Finset.notMem_empty i)
    rw [hRP]
  | @insert i t hit ih =>
    intro R hRout hRin
    let R' : Profile V A := Function.update R i (P i)
    have hR'out : ∀ j ∉ t, R' j = P j := by
      intro j hjt
      by_cases hji : j = i
      · subst hji; simp [R']
      · simp only [R', Function.update_of_ne hji]
        exact hRout j (by simp [hji, hjt])
    have hR'in : ∀ j ∈ t, R' j = Q j := by
      intro j hjt
      have hji : j ≠ i := fun h => hit (h ▸ hjt)
      simp only [R', Function.update_of_ne hji]
      exact hRin j (Finset.mem_insert_of_mem hjt)
    have hfR' : f R' = f P := ih R' hR'out hR'in
    have hR_eq : R = Function.update R' i (Q i) := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp [hRin j (Finset.mem_insert_self j t)]
      · simp [R', hji]
    rw [hR_eq]
    have hstep := hsp.strongMonotone_update R' i (Q i) (fun x hx => by
      rw [hfR'] at hx ⊢
      have hR'i : R' i = P i := Function.update_self i (P i) R
      rw [hR'i] at hx
      exact hmon i x hx)
    rw [hstep, hfR']

/-- Strong (Maskin) monotonicity implies strategy-proofness (for arbitrary electorate `V`). -/
theorem SCF.StrongMonotone.strategyProof [DecidableEq V] {f : SCF V A}
    (hsm : f.StrongMonotone) : f.StrategyProof := by
  intro P i r' hlt
  let Q := Function.update P i r'
  let a := f P
  let b := f Q
  have hab : a ≠ b := (P i).ne_of_lt hlt
  let base := Classical.choice (StrictRanking.nonempty A)
  -- Place `b` at rank #1 and `a` at rank #2 for voter `i`
  let rStar : StrictRanking A := (base.pushTop a).pushTop b
  let R := Function.update P i rStar
  have hfa : f R = a := by
    refine hsm P R (fun j x hx => ?_)
    by_cases hji : j = i
    · subst hji
      have hxa : x ≠ a := (P j).ne_of_lt hx
      have hxb : x ≠ b := (P j).ne_of_lt ((P j).trans hx hlt)
      simp only [R, Function.update_self]
      rw [StrictRanking.pushTop_lt_of_ne b _ hxb hab]
      exact StrictRanking.pushTop_lt_self a _ hxa
    · simp only [R, Function.update_of_ne hji]
      exact hx
  have hfb : f R = b := by
    have hRQ : R = Function.update Q i rStar := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [R, Q]
      · simp [R, Q, hji]
    refine hsm Q R (fun j x hx => ?_)
    by_cases hji : j = i
    · subst hji
      have hxb : x ≠ b := (Q j).ne_of_lt hx
      rw [hRQ, Function.update_self]
      exact StrictRanking.pushTop_lt_self b _ hxb
    · rw [hRQ, Function.update_of_ne hji]
      exact hx
  exact hab (hfa.symm.trans hfb)

/-- **Muller–Satterthwaite (1977), Proposition 1**: on the full strict-preference domain over a
finite electorate `V`, an SCF is strategy-proof if and only if it is strongly (Maskin) monotone. -/
theorem strategyProof_iff_strongMonotone [Finite V] [DecidableEq V] (f : SCF V A) :
    f.StrategyProof ↔ f.StrongMonotone :=
  ⟨SCF.StrategyProof.strongMonotone, SCF.StrongMonotone.strategyProof⟩

end MonotonicityEquivalence

/-! ## Range Pareto Efficiency, Top-Subset Lifting, and Muller–Satterthwaite (1977) -/

section MullerSatterthwaite

/-- **Pareto efficiency on the range**: under a strongly monotone SCF `f`, if `a ∈ Set.range f`
and every voter strictly prefers `a` to `b` (`a ≠ b`), then `f P ≠ b`. -/
theorem SCF.StrongMonotone.weakPareto_range {f : SCF V A} (hsm : f.StrongMonotone)
    {P : Profile V A} {a b : A} (ha : a ∈ Set.range f) (hab : a ≠ b)
    (hall : ∀ i, (P i).lt b a) : f P ≠ b := by
  intro hfb
  obtain ⟨P₀, hP₀⟩ := ha
  let base := Classical.choice (StrictRanking.nonempty A)
  -- Put `a` at #1 and `b` at #2 for every voter
  let Q : Profile V A := fun _ => (base.pushTop b).pushTop a
  have hQa : f Q = a := by
    rw [← hP₀]
    refine hsm P₀ Q (fun i x hx => ?_)
    rw [hP₀] at hx ⊢
    exact StrictRanking.pushTop_lt_self a _ ((P₀ i).ne_of_lt hx)
  have hQb : f Q = b := by
    rw [← hfb]
    refine hsm P Q (fun i x hx => ?_)
    rw [hfb] at hx ⊢
    have hxb : x ≠ b := (P i).ne_of_lt hx
    have hxa : x ≠ a := (P i).ne_of_lt ((P i).trans hx (hall i))
    rw [StrictRanking.pushTop_lt_of_ne a _ hxa hab.symm]
    exact StrictRanking.pushTop_lt_self b _ hxb
  exact hab (hQa.symm.trans hQb)

/-- **Top-subset choice lemma**: if `S ⊆ Set.range f` is nonempty and every voter ranks every
alternative in `S` strictly above every alternative outside `S`, then `f P ∈ S`. -/
theorem SCF.StrongMonotone.mem_of_topSubset {f : SCF V A} (hsm : f.StrongMonotone)
    {S : Set A} (hS : S ⊆ Set.range f) (hne : S.Nonempty) {P : Profile V A}
    (htop : ∀ i, ∀ x ∈ S, ∀ y ∉ S, (P i).lt y x) : f P ∈ S := by
  by_contra hnot
  obtain ⟨a, haS⟩ := hne
  have hab : a ≠ f P := fun h => hnot (h ▸ haS)
  exact hsm.weakPareto_range (hS haS) hab (fun i => htop i a haS (f P) hnot) rfl

/-- Restrict a ranking on `Set.range f` to a subset `T ⊆ Set.range f`. -/
private def restrictToSub {f : SCF V A} {T : Set A} (hT : T ⊆ Set.range f)
    (r : StrictRanking (Set.range f)) : StrictRanking T :=
  r.comap ⟨fun x => ⟨x.1, hT x.2⟩, fun _ _ h => Subtype.ext (congrArg (Subtype.val : Set.range f → A) h)⟩

/-- Lift a profile on `Set.range f` to a profile on `A` by placing `T ⊆ Set.range f` strictly
above `Tᶜ`, ordered by `P` inside `T` and by `base` outside `T`. -/
private def liftTopSet {f : SCF V A} (base : StrictRanking A) {T : Set A} (hT : T ⊆ Set.range f)
    (P : Profile V (Set.range f)) : Profile V A :=
  fun i => StrictRanking.liftSubset base T (restrictToSub hT (P i))

private theorem liftTopSet_mem {f : SCF V A} (hsm : f.StrongMonotone) (base : StrictRanking A)
    {T : Set A} (hT : T ⊆ Set.range f) (hne : T.Nonempty) (P : Profile V (Set.range f)) :
    f (liftTopSet base hT P) ∈ T := by
  refine hsm.mem_of_topSubset hT hne ?_
  intro i x hx y hy
  exact StrictRanking.liftSubset_lt_of_notMem_mem base _ hy hx

private theorem pair_subset_range {f : SCF V A} (a b : Set.range f) :
    ({a.1, b.1} : Set A) ⊆ Set.range f := by
  intro x hx
  rcases hx with rfl | rfl
  · exact a.2
  · exact b.2

private theorem triple_subset_range {f : SCF V A} (a b c : Set.range f) :
    ({a.1, b.1, c.1} : Set A) ⊆ Set.range f := by
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact a.2
  · exact b.2
  · exact c.2

private theorem liftTopSet_congr_set {f : SCF V A} (base : StrictRanking A)
    {T₁ T₂ : Set A} (hT₁ : T₁ ⊆ Set.range f) (hT₂ : T₂ ⊆ Set.range f) (hEq : T₁ = T₂)
    (P : Profile V (Set.range f)) :
    liftTopSet base hT₁ P = liftTopSet base hT₂ P := by
  subst hEq
  rfl

/-- Helper: strong-monotonicity transfer from a triple `{a, b, c}` lifted to the top down to a
pair `{a, b}` lifted to the top whenever the winner belongs to `{a, b}`. -/
private theorem f_pair_eq_of_f_triple {f : SCF V A} (hsm : f.StrongMonotone)
    (base : StrictRanking A) (a b c : Set.range f) (P : Profile V (Set.range f))
    {w : Set.range f} (hw : w = a ∨ w = b)
    (hf3 : f (liftTopSet base (triple_subset_range a b c) P) = w.1) :
    f (liftTopSet base (pair_subset_range a b) P) = w.1 := by
  have hw2 : w.1 ∈ ({a.1, b.1} : Set A) := by
    rcases hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hw3 : w.1 ∈ ({a.1, b.1, c.1} : Set A) := by
    rcases hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  rw [← hf3]
  refine hsm (liftTopSet base (triple_subset_range a b c) P)
    (liftTopSet base (pair_subset_range a b) P) (fun i x hx => ?_)
  rw [hf3] at hx ⊢
  by_cases hx2 : x ∈ ({a.1, b.1} : Set A)
  · have hx3 : x ∈ ({a.1, b.1, c.1} : Set A) := by
      rcases hx2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    rw [liftTopSet, StrictRanking.liftSubset_lt_iff_of_mem base _ hx3 hw3] at hx
    rw [liftTopSet, StrictRanking.liftSubset_lt_iff_of_mem base _ hx2 hw2]
    exact hx
  · exact StrictRanking.liftSubset_lt_of_notMem_mem base _ hx2 hw2

/-- The strict Social Welfare Function on `Set.range f` induced by a strongly monotone SCF `f`,
comparing any two distinct `a, b : Set.range f` by lifting `{a, b}` to the top of all rankings.
-/
private noncomputable def inducedSWF {f : SCF V A} (hsm : f.StrongMonotone)
    (base : StrictRanking A) : SWF V (Set.range f) :=
  fun P =>
    { lt := fun a b => a ≠ b ∧ f (liftTopSet base (pair_subset_range a b) P) = b.1
      irrefl := fun _ h => h.1 rfl
      trans := by
        rintro a b c ⟨hab, hfab⟩ ⟨hbc, hfbc⟩
        have hac : a ≠ c := by
          intro rfl
          rw [liftTopSet_congr_set base _ (pair_subset_range b a) (Set.pair_comm a.1 b.1) P] at hfab
          exact hab (Subtype.ext (hfbc.symm.trans hfab))
        refine ⟨hac, ?_⟩
        have hmem3 : f (liftTopSet base (triple_subset_range a b c) P) ∈ ({a.1, b.1, c.1} : Set A) :=
          liftTopSet_mem hsm base (triple_subset_range a b c) ⟨a.1, Or.inl rfl⟩ P
        rcases hmem3 with hfa | hfb | hfc
        · have := f_pair_eq_of_f_triple hsm base a b c P (Or.inl rfl) hfa
          exact absurd (Subtype.ext (this.symm.trans hfab)) hab
        · have hS : ({a.1, b.1, c.1} : Set A) = {b.1, c.1, a.1} := by
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [liftTopSet_congr_set base _ (triple_subset_range b c a) hS P] at hfb
          have := f_pair_eq_of_f_triple hsm base b c a P (Or.inl rfl) hfb
          exact absurd (Subtype.ext (this.symm.trans hfbc)) hbc
        · have hS : ({a.1, b.1, c.1} : Set A) = {a.1, c.1, b.1} := by
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [liftTopSet_congr_set base _ (triple_subset_range a c b) hS P] at hfc
          exact f_pair_eq_of_f_triple hsm base a c b P (Or.inr rfl) hfc
      trichotomous := by
        intro a b
        by_cases hab : a = b
        · exact Or.inr (Or.inl hab)
        · have hmem := liftTopSet_mem hsm base (pair_subset_range a b) ⟨a.1, Or.inl rfl⟩ P
          rcases hmem with hfa | hfb
          · right; right
            refine ⟨Ne.symm hab, ?_⟩
            rwa [liftTopSet_congr_set base (pair_subset_range b a) (pair_subset_range a b)
              (Set.pair_comm b.1 a.1) P]
          · exact Or.inl ⟨hab, hfb⟩ }

private theorem inducedSWF_weakPareto {f : SCF V A} (hsm : f.StrongMonotone)
    (base : StrictRanking A) (hne : Nonempty V) : (inducedSWF hsm base).WeakPareto := by
  intro P a b hall
  obtain ⟨i₀⟩ := hne
  have hab : a ≠ b := (P i₀).ne_of_lt (hall i₀)
  refine ⟨hab, ?_⟩
  have hmem := liftTopSet_mem hsm base (pair_subset_range a b) ⟨a.1, Or.inl rfl⟩ P
  rcases hmem with hfa | hfb
  · exfalso
    refine hsm.weakPareto_range b.2 (fun h => hab (Subtype.ext h.symm)) (fun i => ?_) hfa
    rw [liftTopSet, StrictRanking.liftSubset_lt_iff_of_mem base _ (Or.inl rfl) (Or.inr rfl)]
    exact hall i
  · exact hfb

private theorem inducedSWF_iia {f : SCF V A} (hsm : f.StrongMonotone)
    (base : StrictRanking A) : (inducedSWF hsm base).IIA := by
  intro P Q a b hPQ
  by_cases hab : a = b
  · subst hab
    exact iff_of_false ((inducedSWF hsm base P).irrefl a) ((inducedSWF hsm base Q).irrefl a)
  · have hlift : liftTopSet base (pair_subset_range a b) P =
        liftTopSet base (pair_subset_range a b) Q := by
      funext i
      ext x y
      by_cases hx : x ∈ ({a.1, b.1} : Set A) <;> by_cases hy : y ∈ ({a.1, b.1} : Set A)
      · rw [liftTopSet, StrictRanking.liftSubset_lt_iff_of_mem base _ hx hy,
            liftTopSet, StrictRanking.liftSubset_lt_iff_of_mem base _ hx hy]
        simp only [restrictToSub, StrictRanking.comap_lt]
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact iff_of_false ((P i).irrefl a) ((Q i).irrefl a)
        · exact hPQ i
        · show (P i).lt b a ↔ (Q i).lt b a
          rw [(P i).lt_iff_not_lt (Ne.symm hab), (Q i).lt_iff_not_lt (Ne.symm hab), hPQ i]
        · exact iff_of_false ((P i).irrefl b) ((Q i).irrefl b)
      · exact iff_of_false
          (StrictRanking.not_liftSubset_lt_of_mem_notMem base _ hx hy)
          (StrictRanking.not_liftSubset_lt_of_mem_notMem base _ hx hy)
      · exact iff_of_true
          (StrictRanking.liftSubset_lt_of_notMem_mem base _ hx hy)
          (StrictRanking.liftSubset_lt_of_notMem_mem base _ hx hy)
      · simp only [liftTopSet, StrictRanking.liftSubset_lt_iff_of_notMem base _ hx hy]
    change (a ≠ b ∧ f (liftTopSet base (pair_subset_range a b) P) = b.1) ↔
      (a ≠ b ∧ f (liftTopSet base (pair_subset_range a b) Q) = b.1)
    rw [hlift]

private theorem rangeDictator_unique {f : SCF V A}
    (h2 : ∃ a b : A, a ∈ Set.range f ∧ b ∈ Set.range f ∧ a ≠ b)
    {d₁ d₂ : V} (h₁ : f.IsRangeDictator d₁) (h₂ : f.IsRangeDictator d₂) : d₁ = d₂ := by
  classical
  by_contra hne
  obtain ⟨a, b, ha, hb, hab⟩ := h2
  let base := Classical.choice (StrictRanking.nonempty A)
  let P : Profile V A := fun i =>
    if i = d₁ then base.pushTop a else base.pushTop b
  by_cases hfa : f P = a
  · have hlt : (P d₂).lt b (f P) := h₂ P b hb (by rw [hfa]; exact hab.symm)
    rw [hfa] at hlt
    simp only [P, Ne.symm hne, ↓reduceIte] at hlt
    exact StrictRanking.not_pushTop_lt_of_eq b base a hlt
  · have hlt : (P d₁).lt a (f P) := h₁ P a ha (Ne.symm hfa)
    simp only [P, ↓reduceIte] at hlt
    exact StrictRanking.not_pushTop_lt_of_eq a base (f P) hlt

/-- **Muller–Satterthwaite Theorem (1977)** (range-size `≥ 3` form): for a finite electorate `V`,
every strongly (Maskin) monotone social choice function whose range contains at least three
distinct alternatives has a unique range-dictator. -/
theorem muller_satterthwaite_range [Finite V] (f : SCF V A)
    (hR : ∃ a b c : A, a ∈ Set.range f ∧ b ∈ Set.range f ∧ c ∈ Set.range f ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hsm : f.StrongMonotone) :
    ∃! d : V, f.IsRangeDictator d := by
  obtain ⟨a₀, b₀, c₀, ha₀, hb₀, hc₀, hab₀, hbc₀, hac₀⟩ := hR
  have hne : Nonempty V := by
    obtain ⟨P₁, hP₁⟩ := ha₀
    obtain ⟨P₂, hP₂⟩ := hb₀
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hP : P₁ = P₂ := funext fun i => (IsEmpty.false i).elim
    exact hab₀ (hP₁.symm.trans (hP ▸ hP₂))
  let base := Classical.choice (StrictRanking.nonempty A)
  have hR3 : ∃ a b c : Set.range f, a ≠ b ∧ b ≠ c ∧ a ≠ c :=
    ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, ⟨c₀, hc₀⟩,
      fun h => hab₀ (congrArg Subtype.val h),
      fun h => hbc₀ (congrArg Subtype.val h),
      fun h => hac₀ (congrArg Subtype.val h)⟩
  obtain ⟨d, hd, _⟩ := arrow_impossibility (inducedSWF hsm base) hR3
    (inducedSWF_weakPareto hsm base hne) (inducedSWF_iia hsm base)
  have hd_range : f.IsRangeDictator d := by
    intro P x hx hne_x
    let a : Set.range f := ⟨x, hx⟩
    let b : Set.range f := ⟨f P, ⟨P, rfl⟩⟩
    have hab : a ≠ b := fun h => hne_x (congrArg Subtype.val h)
    let P_R : Profile V (Set.range f) := fun i => (P i).restrict (Set.range f)
    let Q := liftTopSet base (pair_subset_range a b) P_R
    have hQ : f Q = b.1 := by
      refine hsm P Q (fun i y hy => ?_)
      have hyb : y ≠ b.1 := (P i).ne_of_lt hy
      by_cases hya : y = a.1
      · subst hya
        dsimp only [Q, liftTopSet]
        rw [StrictRanking.liftSubset_lt_iff_of_mem base _ (Or.inl rfl) (Or.inr rfl)]
        exact hy
      · have hynot : y ∉ ({a.1, b.1} : Set A) := by
          rintro (rfl | rfl)
          · exact hya rfl
          · exact hyb rfl
        exact StrictRanking.liftSubset_lt_of_notMem_mem base _ hynot (Or.inr rfl)
    have hFlt : (inducedSWF hsm base P_R).lt a b := ⟨hab, hQ⟩
    rw [hd P_R] at hFlt
    exact hFlt
  exact ⟨d, hd_range, fun d' hd' => rangeDictator_unique ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ hd' hd_range⟩

/-- **Muller–Satterthwaite Theorem (1977)** (surjective form): for a finite electorate `V` and an
alternative set `A` with at least three elements, every surjective, strongly monotone SCF has a
unique dictator. -/
theorem muller_satterthwaite [Finite V] (f : SCF V A)
    (hA : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hsurj : f.Surjective) (hsm : f.StrongMonotone) :
    ∃! d : V, f.IsDictator d := by
  obtain ⟨a, b, c, hab, hbc, hac⟩ := hA
  obtain ⟨d, hd, huniq⟩ := muller_satterthwaite_range f
    ⟨a, b, c, hsurj a, hsurj b, hsurj c, hab, hbc, hac⟩ hsm
  refine ⟨d, (SCF.isRangeDictator_iff_isDictator hsurj d).mp hd, fun d' hd' =>
    huniq d' ((SCF.isRangeDictator_iff_isDictator hsurj d').mpr hd')⟩

/-- Cardinality-hypothesis form of the Muller–Satterthwaite Theorem (`3 ≤ Fintype.card A`). -/
theorem muller_satterthwaite_of_card [Finite V] [Fintype A] (f : SCF V A)
    (hA : 3 ≤ Fintype.card A) (hsurj : f.Surjective) (hsm : f.StrongMonotone) :
    ∃! d : V, f.IsDictator d := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card A)
  exact muller_satterthwaite f ⟨a, b, c, hab, hbc, hac⟩ hsurj hsm

end MullerSatterthwaite

/-! ## Gibbard–Satterthwaite Theorem (1973/1975) and Dictatorial Characterization -/

section GibbardSatterthwaite

/-- **Gibbard–Satterthwaite Theorem (1973/1975)** (range-size `≥ 3` form): for a finite
electorate `V`, every strategy-proof social choice function whose range contains at least three
distinct alternatives has a unique range-dictator. -/
theorem gibbard_satterthwaite_range [Finite V] [DecidableEq V] (f : SCF V A)
    (hR : ∃ a b c : A, a ∈ Set.range f ∧ b ∈ Set.range f ∧ c ∈ Set.range f ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hsp : f.StrategyProof) :
    ∃! d : V, f.IsRangeDictator d :=
  muller_satterthwaite_range f hR hsp.strongMonotone

/-- **Gibbard–Satterthwaite Theorem (1973/1975)** (surjective form): for a finite electorate `V`
and an alternative set `A` with at least three elements, every surjective, strategy-proof SCF has
a unique dictator. -/
theorem gibbard_satterthwaite [Finite V] [DecidableEq V] (f : SCF V A)
    (hA : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (hsurj : f.Surjective) (hsp : f.StrategyProof) :
    ∃! d : V, f.IsDictator d :=
  muller_satterthwaite f hA hsurj hsp.strongMonotone

/-- Cardinality-hypothesis form of the Gibbard–Satterthwaite Theorem (`3 ≤ Fintype.card A`). -/
theorem gibbard_satterthwaite_of_card [Finite V] [DecidableEq V] [Fintype A] (f : SCF V A)
    (hA : 3 ≤ Fintype.card A) (hsurj : f.Surjective) (hsp : f.StrategyProof) :
    ∃! d : V, f.IsDictator d :=
  muller_satterthwaite_of_card f hA hsurj hsp.strongMonotone

/-- Converse: any range-dictatorial SCF is strategy-proof. -/
theorem SCF.IsRangeDictator.strategyProof [DecidableEq V] {f : SCF V A} {d : V}
    (hd : f.IsRangeDictator d) : f.StrategyProof := by
  intro P i r' hlt
  let Q := Function.update P i r'
  by_cases hid : i = d
  · subst hid
    have hne : f Q ≠ f P := ((P i).ne_of_lt hlt).symm
    have hgt : (P i).lt (f Q) (f P) := hd P (f Q) ⟨Q, rfl⟩ hne
    exact (P i).asymm hlt hgt
  · have hQd : Q d = P d := Function.update_of_ne (Ne.symm hid) r' P
    have heq : f Q = f P := by
      by_contra hne
      have h1 : (P d).lt (f Q) (f P) := hd P (f Q) ⟨Q, rfl⟩ hne
      have h2 : (Q d).lt (f P) (f Q) := hd Q (f P) ⟨P, rfl⟩ (Ne.symm hne)
      rw [hQd] at h2
      exact (P d).asymm h1 h2
    rw [heq] at hlt
    exact (P i).irrefl (f P) hlt

/-- Converse: any dictatorial SCF is strategy-proof. -/
theorem SCF.IsDictator.strategyProof [DecidableEq V] {f : SCF V A} {d : V}
    (hd : f.IsDictator d) : f.StrategyProof :=
  SCF.IsRangeDictator.strategyProof (fun P x _ hx => hd P x hx)

/-- Converse: any range-dictatorial SCF is strongly monotone. -/
theorem SCF.IsRangeDictator.strongMonotone {f : SCF V A} {d : V}
    (hd : f.IsRangeDictator d) : f.StrongMonotone := by
  intro P Q hmon
  by_contra hne
  have h1 : (P d).lt (f Q) (f P) := hd P (f Q) ⟨Q, rfl⟩ hne
  have h2 : (Q d).lt (f Q) (f P) := hmon d (f Q) h1
  have h3 : (Q d).lt (f P) (f Q) := hd Q (f P) ⟨P, rfl⟩ (Ne.symm hne)
  exact (Q d).asymm h2 h3

/-- Full characterization (Gibbard–Satterthwaite): on a finite electorate `V`, an SCF whose range
contains at least three alternatives is strategy-proof if and only if it is range-dictatorial. -/
theorem strategyProof_iff_rangeDictatorial [Finite V] [DecidableEq V] (f : SCF V A)
    (hR : ∃ a b c : A, a ∈ Set.range f ∧ b ∈ Set.range f ∧ c ∈ Set.range f ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    f.StrategyProof ↔ f.RangeDictatorial := by
  constructor
  · intro hsp
    obtain ⟨d, hd, _⟩ := gibbard_satterthwaite_range f hR hsp
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    exact hd.strategyProof

/-- Full characterization (Gibbard–Satterthwaite, surjective form): on a finite electorate `V`
with `|A| ≥ 3`, a surjective SCF is strategy-proof if and only if it is dictatorial. -/
theorem strategyProof_iff_dictatorial [Finite V] [DecidableEq V] (f : SCF V A)
    (hA : ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c) (hsurj : f.Surjective) :
    f.StrategyProof ↔ f.Dictatorial := by
  constructor
  · intro hsp
    obtain ⟨d, hd, _⟩ := gibbard_satterthwaite f hA hsurj hsp
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    exact hd.strategyProof

end GibbardSatterthwaite

end TruthMines.Core.GameTheory.SocialChoice
