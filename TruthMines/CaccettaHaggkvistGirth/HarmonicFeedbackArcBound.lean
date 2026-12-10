import TruthMines.CaccettaHaggkvistGirth.HarmonicArcKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Harmonic Feedback Arc Bound `β(D) ≤ (2063 / 2500) γ(D)` for `3`-Free Digraphs

Complete, self-contained proof that every finite `3`-free digraph `D` (no digons and no directed
triangles) admits a feedback arc set `X` of size at most `(2063 / 2500) γ(D) = 0.8252 γ(D)` (with
strict inequality whenever `γ(D) > 0`), advancing toward the Chudnovsky–Seymour–Sullivan
conjecture `β(D) ≤ (1 / 2) γ(D)` and improving the `0.8616 γ(D)` bound of Chen, Karson, Liu, and
Shen (*Electronic Journal of Linear Algebra* 28/29 (2015), 117–123) as well as the recent
`(1037 / 1250) γ(D) = 0.8296 γ(D)` threshold-partition bound (`doi:10.5281/zenodo.24853002`):

* `exists_acyclic_deleteEdges_fiveThousand_mul_card_le_twoThousandSixtyThree_mul_orderedNonedges`:
  every finite `3`-free digraph `D` admits an arc set `X` making `D \ X` acyclic with
  `5000 |X| ≤ 2063 · orderedNonedges(D)`, and `5000 |X| < 2063 · orderedNonedges(D)` whenever
  `orderedNonedges(D) > 0`.
* `exists_acyclic_deleteEdges_twoThousandFiveHundred_mul_card_le_twoThousandSixtyThree_mul_nonedgeCount`
  and `exists_acyclic_deleteEdges_twoThousandFiveHundred_mul_card_lt_twoThousandSixtyThree_mul_nonedgeCount`:
  `2500 |X| ≤ 2063 γ(D)` for all finite `3`-free `D`, and `2500 |X| < 2063 γ(D)` whenever `γ(D) > 0`.
* `twoThousandFiveHundred_mul_minOutDegree_mul_succ_le_twoThousandSixtyThree_mul_orderedNonedges`:
  every nonempty finite `3`-free digraph `D` of minimum out-degree at least `δ` satisfies
  `2500 δ (δ + 1) ≤ 2063 · orderedNonedges(D)`.
* `twoThousandSixtyThree_mul_sum_orderedForksAt_ge`: in any finite `d`-out-regular `3`-free
  digraph `D` on `N` vertices with `N ≤ 3 d + 1`,
  `2500 N (3 d - N + 1)² ≤ 2063 ∑ u, orderedForksAt D u`.
-/

set_option autoImplicit false

namespace TruthMines.CaccettaHaggkvistGirth

namespace Digraph

section HarmonicAlgebra

private theorem sq_sum_mul_le_sum_sq_mul_sum_sq {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ u ∈ s, f u * g u) ^ 2 ≤ (∑ u ∈ s, f u ^ 2) * (∑ u ∈ s, g u ^ 2) := by
  have hnn : 0 ≤ ∑ u ∈ s, ∑ w ∈ s, (f u * g w - f w * g u) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : (∑ u ∈ s, ∑ w ∈ s, (f u * g w - f w * g u) ^ 2) =
      2 * (∑ u ∈ s, f u ^ 2) * (∑ w ∈ s, g w ^ 2) - 2 * (∑ u ∈ s, f u * g u) ^ 2 := by
    have hinner : ∀ u : α, (∑ w ∈ s, (f u * g w - f w * g u) ^ 2) =
        f u ^ 2 * (∑ w ∈ s, g w ^ 2) - 2 * (f u * g u) * (∑ w ∈ s, f w * g w) +
        g u ^ 2 * (∑ w ∈ s, f w ^ 2) := by
      intro u
      calc (∑ w ∈ s, (f u * g w - f w * g u) ^ 2)
          = ∑ w ∈ s, ((f u ^ 2 * g w ^ 2 - 2 * (f u * g u) * (f w * g w)) + g u ^ 2 * f w ^ 2) :=
              Finset.sum_congr rfl fun w _ => by ring
        _ = (∑ w ∈ s, (f u ^ 2 * g w ^ 2 - 2 * (f u * g u) * (f w * g w))) +
              ∑ w ∈ s, g u ^ 2 * f w ^ 2 := Finset.sum_add_distrib
        _ = f u ^ 2 * (∑ w ∈ s, g w ^ 2) - 2 * (f u * g u) * (∑ w ∈ s, f w * g w) +
              g u ^ 2 * (∑ w ∈ s, f w ^ 2) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun u _ => hinner u, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ u ∈ s, f u ^ 2 * (∑ w ∈ s, g w ^ 2)) = (∑ u ∈ s, f u ^ 2) * (∑ w ∈ s, g w ^ 2) :=
      (Finset.sum_mul _ _ _).symm
    have h2 : (∑ u ∈ s, g u ^ 2 * (∑ w ∈ s, f w ^ 2)) = (∑ u ∈ s, g u ^ 2) * (∑ w ∈ s, f w ^ 2) :=
      (Finset.sum_mul _ _ _).symm
    have h3 : (∑ u ∈ s, 2 * (f u * g u) * (∑ w ∈ s, f w * g w)) =
        2 * (∑ u ∈ s, f u * g u) ^ 2 := by
      calc (∑ u ∈ s, 2 * (f u * g u) * (∑ w ∈ s, f w * g w))
          = ∑ u ∈ s, (f u * g u) * (2 * ∑ w ∈ s, f w * g w) :=
              Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ u ∈ s, f u * g u) * (2 * ∑ w ∈ s, f w * g w) := (Finset.sum_mul _ _ _).symm
        _ = 2 * (∑ u ∈ s, f u * g u) ^ 2 := by ring
    rw [h1, h2, h3]
    ring
  linarith


end HarmonicAlgebra

section ProductMeasure

variable {V : Type*} [DecidableEq V]

private def subsetWeight (C : Finset V) (p : V → ℝ) (Y : Finset V) : ℝ :=
  (∏ u ∈ Y, p u) * (∏ u ∈ C \ Y, (1 - p u))

private theorem subsetWeight_nonneg {C : Finset V} {p : V → ℝ}
    (hp : ∀ u ∈ C, 0 ≤ p u ∧ p u ≤ 1) {Y : Finset V} (hY : Y ∈ C.powerset) :
    0 ≤ subsetWeight C p Y := by
  have hsub : Y ⊆ C := Finset.mem_powerset.mp hY
  apply mul_nonneg
  · exact Finset.prod_nonneg fun u hu => (hp u (hsub hu)).1
  · exact Finset.prod_nonneg fun u hu => sub_nonneg.mpr (hp u (Finset.mem_sdiff.mp hu).1).2

private theorem sum_powerset_insert_subsetWeight {S : Finset V} {a : V} (ha : a ∉ S)
    (p : V → ℝ) (f : Finset V → ℝ) :
    (∑ Y ∈ (insert a S).powerset, subsetWeight (insert a S) p Y * f Y) =
      (1 - p a) * (∑ Y ∈ S.powerset, subsetWeight S p Y * f Y) +
      p a * (∑ Y ∈ S.powerset, subsetWeight S p Y * f (insert a Y)) := by
  rw [Finset.powerset_insert]
  have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
    refine Finset.disjoint_left.mpr fun Y hY1 hY2 => ?_
    obtain ⟨Z, _, rfl⟩ := Finset.mem_image.mp hY2
    exact ha (Finset.mem_powerset.mp hY1 (Finset.mem_insert_self a Z))
  rw [Finset.sum_union hdisj]
  have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset V)) := by
    intro Y₁ hY₁ Y₂ hY₂ heq
    have hna₁ : a ∉ Y₁ := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hY₁) h)
    have hna₂ : a ∉ Y₂ := fun h => ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hY₂) h)
    have h1 : (insert a Y₁).erase a = Y₁ := Finset.erase_insert hna₁
    have h2 : (insert a Y₂).erase a = Y₂ := Finset.erase_insert hna₂
    rw [← h1, ← h2, heq]
  rw [Finset.sum_image hinj, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have hsub : Y ⊆ S := Finset.mem_powerset.mp hY
    have hnaY : a ∉ Y := fun h => ha (hsub h)
    have hsdiff : insert a S \ Y = insert a (S \ Y) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxS, hnxY⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxS, hnxY⟩
      · rintro (rfl | ⟨hxS, hnxY⟩)
        · exact ⟨Or.inl rfl, hnaY⟩
        · exact ⟨Or.inr hxS, hnxY⟩
    have hnaS : a ∉ S \ Y := fun h => ha (Finset.mem_sdiff.mp h).1
    simp only [subsetWeight, hsdiff, Finset.prod_insert hnaS]
    ring
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have hsub : Y ⊆ S := Finset.mem_powerset.mp hY
    have hnaY : a ∉ Y := fun h => ha (hsub h)
    have hsdiff : insert a S \ insert a Y = S \ Y := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨rfl | hxS, hne, hnxY⟩
        · exact False.elim (hne rfl)
        · exact ⟨hxS, hnxY⟩
      · rintro ⟨hxS, hnxY⟩
        exact ⟨Or.inr hxS, fun h => ha (h ▸ hxS), hnxY⟩
    simp only [subsetWeight, hsdiff, Finset.prod_insert hnaY]
    ring

private theorem sum_subsetWeight (C : Finset V) (p : V → ℝ) :
    (∑ Y ∈ C.powerset, subsetWeight C p Y) = 1 := by
  induction C using Finset.induction_on with
  | empty => simp [subsetWeight]
  | @insert a S ha ih =>
    have h := sum_powerset_insert_subsetWeight ha p (fun _ => 1)
    simp only [mul_one] at h
    rw [h, ih]
    ring

private theorem sum_subsetWeight_mem {C : Finset V} (p : V → ℝ) {u : V} (hu : u ∈ C) :
    (∑ Y ∈ C.powerset, subsetWeight C p Y * (if u ∈ Y then (1 : ℝ) else 0)) = p u := by
  have hC : insert u (C.erase u) = C := Finset.insert_erase hu
  have hnu : u ∉ C.erase u := by simp
  rw [← hC, sum_powerset_insert_subsetWeight hnu p]
  have h0 : (∑ Y ∈ (C.erase u).powerset,
      subsetWeight (C.erase u) p Y * (if u ∈ Y then (1 : ℝ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun Y hY => ?_
    have : u ∉ Y := fun h => hnu (Finset.mem_powerset.mp hY h)
    simp [this]
  have h1 : (∑ Y ∈ (C.erase u).powerset,
      subsetWeight (C.erase u) p Y * (if u ∈ insert u Y then (1 : ℝ) else 0)) = 1 := by
    simp only [Finset.mem_insert_self, ↓reduceIte, mul_one]
    exact sum_subsetWeight (C.erase u) p
  rw [h0, h1]
  ring

private theorem sum_subsetWeight_not_mem {C : Finset V} (p : V → ℝ) {u : V} (hu : u ∈ C) :
    (∑ Y ∈ C.powerset, subsetWeight C p Y * (if u ∉ Y then (1 : ℝ) else 0)) = 1 - p u := by
  have htot := sum_subsetWeight C p
  have hmem := sum_subsetWeight_mem p hu
  have hsplit : (∑ Y ∈ C.powerset, subsetWeight C p Y) =
      (∑ Y ∈ C.powerset, subsetWeight C p Y * (if u ∈ Y then (1 : ℝ) else 0)) +
      (∑ Y ∈ C.powerset, subsetWeight C p Y * (if u ∉ Y then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases h : u ∈ Y <;> simp [h]
  linarith

private theorem sum_subsetWeight_not_mem_and_mem {C : Finset V} (p : V → ℝ) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    (∑ Y ∈ C.powerset, subsetWeight C p Y * (if x ∉ Y ∧ y ∈ Y then (1 : ℝ) else 0)) =
      (1 - p x) * p y := by
  have hC : insert x (C.erase x) = C := Finset.insert_erase hx
  have hnx : x ∉ C.erase x := by simp
  have hy' : y ∈ C.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  rw [← hC, sum_powerset_insert_subsetWeight hnx p]
  have h_in : (∑ Y ∈ (C.erase x).powerset,
      subsetWeight (C.erase x) p Y * (if x ∉ insert x Y ∧ y ∈ insert x Y then (1 : ℝ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun Y _ => by simp
  have h_out : (∑ Y ∈ (C.erase x).powerset,
      subsetWeight (C.erase x) p Y * (if x ∉ Y ∧ y ∈ Y then (1 : ℝ) else 0)) = p y := by
    have hcongr : (∑ Y ∈ (C.erase x).powerset,
        subsetWeight (C.erase x) p Y * (if x ∉ Y ∧ y ∈ Y then (1 : ℝ) else 0)) =
        ∑ Y ∈ (C.erase x).powerset,
          subsetWeight (C.erase x) p Y * (if y ∈ Y then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun Y hY => ?_
      have hxY : x ∉ Y := fun h => hnx (Finset.mem_powerset.mp hY h)
      simp [hxY]
    rw [hcongr]
    exact sum_subsetWeight_mem p hy'
  rw [h_in, h_out]
  ring

private theorem exists_mem_powerset_of_pos_weighted_sum {C : Finset V} {p : V → ℝ}
    (hp : ∀ u ∈ C, 0 ≤ p u ∧ p u ≤ 1) {f : Finset V → ℝ}
    (hpos : 0 < ∑ Y ∈ C.powerset, subsetWeight C p Y * f Y) :
    ∃ Y ∈ C.powerset, 0 < f Y := by
  by_contra hno
  have hle : (∑ Y ∈ C.powerset, subsetWeight C p Y * f Y) ≤ 0 := by
    refine Finset.sum_nonpos fun Y hY => ?_
    have hfY : f Y ≤ 0 := not_lt.mp fun hlt => hno ⟨Y, hY, hlt⟩
    exact mul_nonpos_of_nonneg_of_nonpos (subsetWeight_nonneg hp hY) hfY
  linarith

end ProductMeasure


section PartitionExpectation

private theorem isWalk_stay_closed {W : Type*} {H : Digraph W} {P : W → Prop}
    (hclosed : ∀ a b, P a → H.Adj a b → P b) :
    ∀ {u v : W} {l : List W}, P u → H.IsWalk u v l → (∀ x ∈ l, P x) ∧ P v := by
  intro u v l
  induction l generalizing u with
  | nil =>
    intro hpu hw
    simp only [IsWalk] at hw
    subst hw
    exact ⟨fun _ hx => absurd hx List.not_mem_nil, hpu⟩
  | cons w t ih =>
    intro hpu ⟨huw, hwt⟩
    have hpw : P w := hclosed u w hpu huw
    obtain ⟨ht, hpv⟩ := ih hpw hwt
    refine ⟨?_, hpv⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hpw
    · exact ht x hxt

private theorem lift_walk_induce {W : Type*} {H : Digraph W} {P : W → Prop} :
    ∀ {l : List W} {u v : W} (hu : P u) (hv : P v) (hl : ∀ x ∈ l, P x),
      H.IsWalk u v l →
      (H.induce P).IsWalk ⟨u, hu⟩ ⟨v, hv⟩ (l.attach.map fun x => ⟨x.1, hl x.1 x.2⟩)
  | [], u, v, hu, hv, _, hw => by
    simp only [IsWalk] at hw
    subst hw
    rfl
  | w :: t, u, v, hu, hv, hl, ⟨huw, hwt⟩ => by
    have hpw : P w := hl w List.mem_cons_self
    have hlt : ∀ x ∈ t, P x := fun x hx => hl x (List.mem_cons_of_mem w hx)
    have hcons :
        ((w :: t).attach.map fun x => (⟨x.1, hl x.1 x.2⟩ : {z // P z})) =
          ⟨w, hpw⟩ :: (t.attach.map fun x => ⟨x.1, hlt x.1 x.2⟩) := by
      simp [List.attach_cons]
    rw [hcons]
    exact ⟨huw, lift_walk_induce hpw hv hlt hwt⟩

private theorem exists_cycle_induce {W : Type*} {H : Digraph W} {P : W → Prop}
    {c : List W} (hc : H.IsCycle c) (hsub : ∀ x ∈ c, P x) :
    ∃ c', (H.induce P).IsCycle c' := by
  cases c with
  | nil => exact False.elim hc
  | cons u t =>
    have hpu : P u := hsub u List.mem_cons_self
    have hlt : ∀ x ∈ t ++ [u], P x := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hxt | hxu
      · exact hsub x (List.mem_cons_of_mem u hxt)
      · simp only [List.mem_singleton] at hxu
        subst hxu
        exact hpu
    have hw := lift_walk_induce hpu hpu hlt hc.2
    have hne : (t ++ [u]).attach.map (fun x => (⟨x.1, hlt x.1 x.2⟩ : {w // P w})) ≠ [] := by
      simp
    obtain ⟨c', hc', _⟩ := exists_isCycle_le_of_closedWalk rfl hne hw
    exact ⟨c', hc'⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem two_mul_nonedgeCount_eq_orderedNonedges (D : Digraph V) [DecidableRel D.Adj] :
    2 * D.nonedgeCount = D.orderedNonedges := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let NE : Finset (V × V) :=
    Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2 ∧ ¬ D.Adj p.2 p.1
  let NE₁ : Finset (V × V) := NE.filter fun p => e p.1 < e p.2
  let NE₂ : Finset (V × V) := NE.filter fun p => e p.2 < e p.1
  have hdisj : Disjoint NE₁ NE₂ := Finset.disjoint_left.mpr fun p h1 h2 =>
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : NE₁ ∪ NE₂ = NE := by
    ext p
    simp only [NE₁, NE₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hne : e p.1 ≠ e p.2 := fun h => (Finset.mem_filter.mp hp).2.1 (e.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have hswap : NE₂.card = NE₁.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpNE, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hne, hn1, hn2⟩ := Finset.mem_filter.mp hpNE
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, hn2, hn1⟩, hlt⟩
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro q hq
      obtain ⟨hqNE, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, hne, hn1, hn2⟩ := Finset.mem_filter.mp hqNE
      refine ⟨(q.2, q.1), ?_, by simp⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, hn2, hn1⟩, hlt⟩
  have heven : NE.card = 2 * NE₁.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hswap]
    ring
  unfold nonedgeCount orderedNonedges
  change 2 * (NE.card / 2) = NE.card
  omega

private def partIn (D : Digraph V) (v : V) (Y : Finset V) (w : V) : Prop :=
  D.Adj w v ∨ w ∈ Y

private def partOut (D : Digraph V) [DecidableRel D.Adj] (v : V) (Y : Finset V) (w : V) : Prop :=
  D.Adj v w ∨ (w ∈ D.nonNeighbors v ∧ w ∉ Y)

private instance instDecidablePredPartIn (D : Digraph V) [DecidableRel D.Adj] (v : V)
    (Y : Finset V) : DecidablePred (partIn D v Y) :=
  fun _ => instDecidableOr

private instance instDecidablePredPartOut (D : Digraph V) [DecidableRel D.Adj] (v : V)
    (Y : Finset V) : DecidablePred (partOut D v Y) :=
  fun _ => instDecidableOr

private def crossArcs (D : Digraph V) [DecidableRel D.Adj] (v : V) (Y : Finset V) :
    Finset (V × V) :=
  Finset.univ.filter fun p : V × V => partOut D v Y p.1 ∧ partIn D v Y p.2 ∧ D.Adj p.1 p.2

private def inFromOut (D : Digraph V) [DecidableRel D.Adj] (v u : V) : ℕ :=
  ((D.outNeighbors v).filter fun a => D.Adj a u).card

private def outToIn (D : Digraph V) [DecidableRel D.Adj] (v u : V) : ℕ :=
  ((D.inNeighbors v).filter fun b => D.Adj u b).card

private def midNonedges (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  ((D.outNeighbors v ×ˢ D.inNeighbors v).filter fun p => ¬ D.Adj p.1 p.2 ∧ ¬ D.Adj p.2 p.1).card

private def nonNeighborsArcs (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  ((D.nonNeighbors v ×ˢ D.nonNeighbors v).filter fun p => D.Adj p.1 p.2).card

private def nonAdjOut (D : Digraph V) [DecidableRel D.Adj] (v u : V) : ℕ :=
  ((D.outNeighbors v).filter fun a => ¬ D.Adj a u ∧ ¬ D.Adj u a).card

private def nonAdjIn (D : Digraph V) [DecidableRel D.Adj] (v u : V) : ℕ :=
  ((D.inNeighbors v).filter fun b => ¬ D.Adj b u ∧ ¬ D.Adj u b).card

private def crossNonedgePairs (D : Digraph V) [DecidableRel D.Adj] (v : V) (Y : Finset V) : ℕ :=
  (D.nonNeighbors v).card + midNonedges D v +
    (∑ y ∈ Y, nonAdjOut D v y) +
    (∑ x ∈ D.nonNeighbors v \ Y, nonAdjIn D v x) +
    (((D.nonNeighbors v \ Y) ×ˢ Y).filter fun p => ¬ D.Adj p.1 p.2 ∧ ¬ D.Adj p.2 p.1).card

private theorem part_props {D : Digraph V} [DecidableRel D.Adj] (h3f : D.IsThreeFree)
    {v : V} {Y : Finset V} (hY : Y ⊆ D.nonNeighbors v) :
    ¬ partIn D v Y v ∧ ¬ partOut D v Y v ∧
    (∀ w, partIn D v Y w → ¬ partOut D v Y w) ∧
    (∀ w, w = v ∨ partIn D v Y w ∨ partOut D v Y w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (hvv | hvY)
    · exact D.loopless v hvv
    · exact (D.mem_nonNeighbors.mp (hY hvY)).1 rfl
  · rintro (hvv | ⟨hvC, _⟩)
    · exact D.loopless v hvv
    · exact (D.mem_nonNeighbors.mp hvC).1 rfl
  · intro w hIn hOut
    rcases hIn with hwv | hwY
    · rcases hOut with hvw | ⟨hwC, _⟩
      · exact h3f.not_adj_symm hvw hwv
      · exact (D.mem_nonNeighbors.mp hwC).2.2 hwv
    · have hwC := hY hwY
      rcases hOut with hvw | ⟨_, hnwY⟩
      · exact (D.mem_nonNeighbors.mp hwC).2.1 hvw
      · exact hnwY hwY
  · intro w
    by_cases hwv_eq : w = v
    · exact Or.inl hwv_eq
    · by_cases hvw : D.Adj v w
      · exact Or.inr (Or.inr (Or.inl hvw))
      · by_cases hwv : D.Adj w v
        · exact Or.inr (Or.inl (Or.inl hwv))
        · have hwC : w ∈ D.nonNeighbors v := D.mem_nonNeighbors.mpr ⟨hwv_eq, hvw, hwv⟩
          by_cases hwY : w ∈ Y
          · exact Or.inr (Or.inl (Or.inr hwY))
          · exact Or.inr (Or.inr (Or.inr ⟨hwC, hwY⟩))

private theorem isAcyclic_partition_glue {D : Digraph V} [DecidableRel D.Adj] (h3f : D.IsThreeFree)
    {v : V} {Y : Finset V} (hY : Y ⊆ D.nonNeighbors v)
    (X₁ : Finset ({u // partIn D v Y u} × {u // partIn D v Y u}))
    (X₂ : Finset ({u // partOut D v Y u} × {u // partOut D v Y u}))
    (hacyc₁ : ((D.induce (partIn D v Y)).deleteEdges (X₁ : Set _)).IsAcyclic)
    (hacyc₂ : ((D.induce (partOut D v Y)).deleteEdges (X₂ : Set _)).IsAcyclic) :
    let map₁ : {u // partIn D v Y u} × {u // partIn D v Y u} ↪ V × V :=
      ⟨fun p => (p.1.1, p.2.1), fun p q h => by
        ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]⟩
    let map₂ : {u // partOut D v Y u} × {u // partOut D v Y u} ↪ V × V :=
      ⟨fun p => (p.1.1, p.2.1), fun p q h => by
        ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]⟩
    (D.deleteEdges ((X₁.map map₁ ∪ X₂.map map₂ ∪ crossArcs D v Y : Finset (V × V)) :
      Set (V × V))).IsAcyclic := by
  intro map₁ map₂
  obtain ⟨hnIn_v, hnOut_v, hdisj, htri⟩ := part_props h3f hY
  let X : Finset (V × V) := X₁.map map₁ ∪ X₂.map map₂ ∪ crossArcs D v Y
  let D' := D.deleteEdges (X : Set (V × V))
  have hclosed_Out : ∀ a b : V, partOut D v Y a → D'.Adj a b → partOut D v Y b := by
    intro a b ha ⟨hab, hnotX⟩
    rcases htri b with rfl | hbIn | hbOut
    · rcases ha with hva | ⟨haC, _⟩
      · exact False.elim (h3f.not_adj_symm hva hab)
      · exact False.elim ((D.mem_nonNeighbors.mp haC).2.2 hab)
    · exfalso
      apply hnotX
      have hmem : (a, b) ∈ crossArcs D v Y :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hbIn, hab⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ hmem)
    · exact hbOut
  intro c hc
  cases c with
  | nil => exact hc
  | cons u t =>
    by_cases hpOut : partOut D v Y u
    · obtain ⟨ht_in, _⟩ := isWalk_stay_closed hclosed_Out hpOut hc.2
      have hall_Out : ∀ x ∈ u :: t, partOut D v Y x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hpOut
        · exact ht_in x (List.mem_append_left _ hxt)
      obtain ⟨c₂, hc₂⟩ := exists_cycle_induce hc hall_Out
      have hsub₂ : ∀ p q : {w // partOut D v Y w},
          (D'.induce (partOut D v Y)).Adj p q →
            ((D.induce (partOut D v Y)).deleteEdges (X₂ : Set _)).Adj p q := by
        intro p q ⟨hpq, hnotX⟩
        refine ⟨hpq, fun hmem₂ => hnotX ?_⟩
        have : (p.1, q.1) ∈ X₂.map map₂ := Finset.mem_map.mpr ⟨(p, q), hmem₂, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ this))
      have hc₂' := hc₂.map_injective id Function.injective_id hsub₂
      rw [List.map_id] at hc₂'
      exact hacyc₂ c₂ hc₂'
    · have hnone_Out : ∀ x ∈ u :: t, ¬ partOut D v Y x := by
        intro x hx hpx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hpOut hpx
        · obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hxt
          have hdecomp : (t₁ ++ x :: t₂) ++ [u] = (t₁ ++ [x]) ++ (t₂ ++ [u]) := by
            simp [List.append_assoc]
          have hw := hc.2
          rw [hdecomp] at hw
          obtain ⟨z, hw₁, hw₂⟩ := hw.split
          have hne₁ : t₁ ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil x [])
          have hzx : z = x := by
            have := hw₁.getLast_eq hne₁
            simpa using this.symm
          rw [hzx] at hw₂
          obtain ⟨_, hp_end⟩ := isWalk_stay_closed hclosed_Out hpx hw₂
          exact hpOut hp_end
      have hnone_v : ∀ x ∈ u :: t, x ≠ v := by
        intro x hx hxv
        subst hxv
        rcases List.mem_cons.mp hx with rfl | hxt
        · cases t with
          | nil => exact D'.loopless x hc.2.1
          | cons w t' =>
            have hpw : partOut D x Y w := Or.inl hc.2.1.1
            exact hnone_Out w (List.mem_cons_of_mem x List.mem_cons_self) hpw
        · obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hxt
          cases t₂ with
          | nil =>
            obtain ⟨z, hw₁, hw₂⟩ := hc.2.split
            have hne₁ : t₁ ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil x [])
            have hzx : z = x := by
              have := hw₁.getLast_eq hne₁
              simpa using this.symm
            rw [hzx] at hw₂
            exact hpOut (Or.inl hw₂.1.1)
          | cons w t₂' =>
            have hdecomp : (t₁ ++ x :: w :: t₂') ++ [u] = (t₁ ++ [x]) ++ (w :: (t₂' ++ [u])) := by
              simp [List.append_assoc]
            have hw := hc.2
            rw [hdecomp] at hw
            obtain ⟨z, hw₁, hw₂⟩ := hw.split
            have hne₁ : t₁ ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil x [])
            have hzx : z = x := by
              have := hw₁.getLast_eq hne₁
              simpa using this.symm
            rw [hzx] at hw₂
            have hmem_w : w ∈ u :: (t₁ ++ x :: w :: t₂') := by simp
            exact hnone_Out w hmem_w (Or.inl hw₂.1.1)
      have hall_In : ∀ x ∈ u :: t, partIn D v Y x := by
        intro x hx
        rcases htri x with hxv | hxIn | hxOut
        · exact False.elim (hnone_v x hx hxv)
        · exact hxIn
        · exact False.elim (hnone_Out x hx hxOut)
      obtain ⟨c₁, hc₁⟩ := exists_cycle_induce hc hall_In
      have hsub₁ : ∀ p q : {w // partIn D v Y w},
          (D'.induce (partIn D v Y)).Adj p q →
            ((D.induce (partIn D v Y)).deleteEdges (X₁ : Set _)).Adj p q := by
        intro p q ⟨hpq, hnotX⟩
        refine ⟨hpq, fun hmem₁ => hnotX ?_⟩
        have : (p.1, q.1) ∈ X₁.map map₁ := Finset.mem_map.mpr ⟨(p, q), hmem₁, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ this))
      have hc₁' := hc₁.map_injective id Function.injective_id hsub₁
      rw [List.map_id] at hc₁'
      exact hacyc₁ c₁ hc₁'


private theorem four_quadrant_filter_card {D : Digraph V} [DecidableRel D.Adj] {v : V} {Y : Finset V} (hY : Y ⊆ D.nonNeighbors v)
    (Q : V × V → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun p : V × V => partOut D v Y p.1 ∧ partIn D v Y p.2 ∧ Q p).card =
      ((D.outNeighbors v ×ˢ D.inNeighbors v).filter Q).card +
      ((D.outNeighbors v ×ˢ Y).filter Q).card +
      (((D.nonNeighbors v \ Y) ×ˢ D.inNeighbors v).filter Q).card +
      (((D.nonNeighbors v \ Y) ×ˢ Y).filter Q).card := by
  let A := D.outNeighbors v
  let B := D.inNeighbors v
  let XC := D.nonNeighbors v \ Y
  have hdAX : Disjoint A XC := by
    refine Finset.disjoint_left.mpr fun x hxA hxXC => ?_
    exact (D.mem_nonNeighbors.mp (Finset.mem_sdiff.mp hxXC).1).2.1 (D.mem_outNeighbors.mp hxA)
  have hdBY : Disjoint B Y := by
    refine Finset.disjoint_left.mpr fun y hyB hyY => ?_
    exact (D.mem_nonNeighbors.mp (hY hyY)).2.2 (D.mem_inNeighbors.mp hyB)
  have hlhs_eq :
      (Finset.univ.filter fun p : V × V => partOut D v Y p.1 ∧ partIn D v Y p.2 ∧ Q p) =
        ((A ∪ XC) ×ˢ (B ∪ Y)).filter Q := by
    ext ⟨x, y⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, A, B, XC, partOut, partIn,
      Finset.mem_product, Finset.mem_union, Finset.mem_sdiff, mem_outNeighbors, mem_inNeighbors]
    tauto
  rw [hlhs_eq]
  have hprod : (A ∪ XC) ×ˢ (B ∪ Y) =
      ((A ×ˢ B) ∪ (A ×ˢ Y)) ∪ ((XC ×ˢ B) ∪ (XC ×ˢ Y)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_product, Finset.mem_union]
    tauto
  have hd1 : Disjoint (A ×ˢ B) (A ×ˢ Y) := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    exact Finset.disjoint_left.mp hdBY (Finset.mem_product.mp hp1).2 (Finset.mem_product.mp hp2).2
  have hd2 : Disjoint (XC ×ˢ B) (XC ×ˢ Y) := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    exact Finset.disjoint_left.mp hdBY (Finset.mem_product.mp hp1).2 (Finset.mem_product.mp hp2).2
  have hd3 : Disjoint ((A ×ˢ B) ∪ (A ×ˢ Y)) ((XC ×ˢ B) ∪ (XC ×ˢ Y)) := by
    refine Finset.disjoint_left.mpr fun p hpL hpR => ?_
    have hxA : p.1 ∈ A := by
      rcases Finset.mem_union.mp hpL with h | h <;> exact (Finset.mem_product.mp h).1
    have hxXC : p.1 ∈ XC := by
      rcases Finset.mem_union.mp hpR with h | h <;> exact (Finset.mem_product.mp h).1
    exact Finset.disjoint_left.mp hdAX hxA hxXC
  rw [hprod, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd3),
    Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1),
    Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2)]
  dsimp only [A, B, XC]
  omega

private theorem crossArcs_card_eq {D : Digraph V} [DecidableRel D.Adj]
    (h3f : D.IsThreeFree) {v : V} {Y : Finset V} (hY : Y ⊆ D.nonNeighbors v) :
    (crossArcs D v Y).card =
      (∑ y ∈ Y, inFromOut D v y) +
      (∑ x ∈ D.nonNeighbors v \ Y, outToIn D v x) +
      (((D.nonNeighbors v \ Y) ×ˢ Y).filter fun p => D.Adj p.1 p.2).card := by
  have h4 := four_quadrant_filter_card hY (fun p => D.Adj p.1 p.2)
  unfold crossArcs
  rw [h4]
  have hAB : ((D.outNeighbors v ×ˢ D.inNeighbors v).filter fun p => D.Adj p.1 p.2).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hadj
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    exact h3f.not_triangle (D.mem_outNeighbors.mp ha) hadj (D.mem_inNeighbors.mp hb)
  have hAY : ((D.outNeighbors v ×ˢ Y).filter fun p => D.Adj p.1 p.2).card =
      ∑ y ∈ Y, inFromOut D v y := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Y)
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
    refine Finset.sum_congr rfl fun y hy => ?_
    unfold inFromOut
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, rfl⟩ := Finset.mem_filter.mp hp
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hp1
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).1, hadj⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      ext <;> [exact heq; rw [h1, h2]]
    · intro a ha
      obtain ⟨haA, hadj⟩ := Finset.mem_filter.mp ha
      refine ⟨(a, y), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, hy⟩, hadj⟩, rfl⟩
  have hXB : (((D.nonNeighbors v \ Y) ×ˢ D.inNeighbors v).filter fun p => D.Adj p.1 p.2).card =
      ∑ x ∈ D.nonNeighbors v \ Y, outToIn D v x := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := D.nonNeighbors v \ Y)
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold outToIn
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hp1
      rw [hp2] at hadj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).2, hadj⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      ext <;> [rw [h1, h2]; exact heq]
    · intro b hb
      obtain ⟨hbB, hadj⟩ := Finset.mem_filter.mp hb
      refine ⟨(x, b), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hbB⟩, hadj⟩, rfl⟩
  rw [hAB, hAY, hXB]
  omega

private theorem orderedNonedges_partition_eq {D : Digraph V} [DecidableRel D.Adj]
    (h3f : D.IsThreeFree) {v : V} {Y : Finset V} (hY : Y ⊆ D.nonNeighbors v) :
    (D.induce (partIn D v Y)).orderedNonedges +
    (D.induce (partOut D v Y)).orderedNonedges +
    2 * crossNonedgePairs D v Y = D.orderedNonedges := by
  obtain ⟨hnIn_v, hnOut_v, hdisj, htri⟩ := part_props h3f hY
  let NE : Finset (V × V) :=
    Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ D.Adj p.1 p.2 ∧ ¬ D.Adj p.2 p.1
  let NE₁ : Finset (V × V) := NE.filter fun p => partIn D v Y p.1 ∧ partIn D v Y p.2
  let NE₂ : Finset (V × V) := NE.filter fun p => partOut D v Y p.1 ∧ partOut D v Y p.2
  let NEh : Finset (V × V) := NE.filter fun p =>
    (p.1 = v ∧ p.2 ∈ D.nonNeighbors v) ∨ (partOut D v Y p.1 ∧ partIn D v Y p.2)
  let NEs : Finset (V × V) := NE.filter fun p =>
    (p.2 = v ∧ p.1 ∈ D.nonNeighbors v) ∨ (partIn D v Y p.1 ∧ partOut D v Y p.2)
  have hd12 : Disjoint NE₁ NE₂ := Finset.disjoint_left.mpr fun p h1 h2 =>
    hdisj p.1 (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hd12_h : Disjoint (NE₁ ∪ NE₂) NEh := by
    refine Finset.disjoint_left.mpr fun p h12 hh => ?_
    rcases (Finset.mem_filter.mp hh).2 with ⟨hp1v, _⟩ | ⟨hOut1, hIn2⟩
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hnIn_v (hp1v ▸ (Finset.mem_filter.mp h1).2.1)
      · exact hnOut_v (hp1v ▸ (Finset.mem_filter.mp h2).2.1)
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hdisj p.1 (Finset.mem_filter.mp h1).2.1 hOut1
      · exact hdisj p.2 hIn2 (Finset.mem_filter.mp h2).2.2
  have hd12h_s : Disjoint (NE₁ ∪ NE₂ ∪ NEh) NEs := by
    refine Finset.disjoint_left.mpr fun p h12h hs => ?_
    rcases (Finset.mem_filter.mp hs).2 with ⟨hp2v, _⟩ | ⟨hIn1, hOut2⟩
    · rcases Finset.mem_union.mp h12h with h12 | hh
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hnIn_v (hp2v ▸ (Finset.mem_filter.mp h1).2.2)
        · exact hnOut_v (hp2v ▸ (Finset.mem_filter.mp h2).2.2)
      · rcases (Finset.mem_filter.mp hh).2 with ⟨hp1v, _⟩ | ⟨_, hIn2⟩
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2.1 (hp1v.trans hp2v.symm)
        · exact hnIn_v (hp2v ▸ hIn2)
    · rcases Finset.mem_union.mp h12h with h12 | hh
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hdisj p.2 (Finset.mem_filter.mp h1).2.2 hOut2
        · exact hdisj p.1 hIn1 (Finset.mem_filter.mp h2).2.1
      · rcases (Finset.mem_filter.mp hh).2 with ⟨hp1v, _⟩ | ⟨hOut1, _⟩
        · exact hnIn_v (hp1v ▸ hIn1)
        · exact hdisj p.1 hIn1 hOut1
  have hunion : NE₁ ∪ NE₂ ∪ NEh ∪ NEs = NE := by
    ext p
    simp only [NE₁, NE₂, NEh, NEs, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    · intro hp
      obtain ⟨_, hne, hn1, hn2⟩ := Finset.mem_filter.mp hp
      rcases htri p.1 with h1v | h1In | h1Out
      · have hp2C : p.2 ∈ D.nonNeighbors v :=
          D.mem_nonNeighbors.mpr ⟨fun h => hne (h1v.trans h.symm), h1v ▸ hn1, h1v ▸ hn2⟩
        exact Or.inl (Or.inr ⟨hp, Or.inl ⟨h1v, hp2C⟩⟩)
      · rcases htri p.2 with h2v | h2In | h2Out
        · have hp1C : p.1 ∈ D.nonNeighbors v :=
            D.mem_nonNeighbors.mpr ⟨fun h => hne (h.trans h2v.symm), h2v ▸ hn2, h2v ▸ hn1⟩
          exact Or.inr ⟨hp, Or.inl ⟨h2v, hp1C⟩⟩
        · exact Or.inl (Or.inl (Or.inl ⟨hp, h1In, h2In⟩))
        · exact Or.inr ⟨hp, Or.inr ⟨h1In, h2Out⟩⟩
      · rcases htri p.2 with h2v | h2In | h2Out
        · have hp1C : p.1 ∈ D.nonNeighbors v :=
            D.mem_nonNeighbors.mpr ⟨fun h => hne (h.trans h2v.symm), h2v ▸ hn2, h2v ▸ hn1⟩
          exact Or.inr ⟨hp, Or.inl ⟨h2v, hp1C⟩⟩
        · exact Or.inl (Or.inr ⟨hp, Or.inr ⟨h1Out, h2In⟩⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hp, h1Out, h2Out⟩))
  have hNE₁_card : NE₁.card = (D.induce (partIn D v Y)).orderedNonedges := by
    unfold orderedNonedges
    refine Finset.card_bij (fun p hp =>
      (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩, ⟨p.2, (Finset.mem_filter.mp hp).2.2⟩)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpNE, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hne, hn1, hn2⟩ := Finset.mem_filter.mp hpNE
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h => hne (congrArg Subtype.val h), hn1, hn2⟩
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
      ext <;> [exact heq.1; exact heq.2]
    · intro q hq
      obtain ⟨_, hne, hn1, hn2⟩ := Finset.mem_filter.mp hq
      refine ⟨(q.1.1, q.2.1), ?_, by simp⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (Subtype.ext h), hn1, hn2⟩,
          q.1.2, q.2.2⟩
  have hNE₂_card : NE₂.card = (D.induce (partOut D v Y)).orderedNonedges := by
    unfold orderedNonedges
    refine Finset.card_bij (fun p hp =>
      (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩, ⟨p.2, (Finset.mem_filter.mp hp).2.2⟩)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpNE, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hne, hn1, hn2⟩ := Finset.mem_filter.mp hpNE
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h => hne (congrArg Subtype.val h), hn1, hn2⟩
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
      ext <;> [exact heq.1; exact heq.2]
    · intro q hq
      obtain ⟨_, hne, hn1, hn2⟩ := Finset.mem_filter.mp hq
      refine ⟨(q.1.1, q.2.1), ?_, by simp⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (Subtype.ext h), hn1, hn2⟩,
          q.1.2, q.2.2⟩
  have hswap : NEs.card = NEh.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpNE, hcond⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hne, hn1, hn2⟩ := Finset.mem_filter.mp hpNE
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, hn2, hn1⟩, ?_⟩
      rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro q hq
      obtain ⟨hqNE, hcond⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, hne, hn1, hn2⟩ := Finset.mem_filter.mp hqNE
      refine ⟨(q.2, q.1), ?_, by simp⟩
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, hn2, hn1⟩, ?_⟩
      rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
  have hNEh_card : NEh.card = crossNonedgePairs D v Y := by
    let NEh_v : Finset (V × V) := ({v} : Finset V) ×ˢ D.nonNeighbors v
    let NEh_q : Finset (V × V) := Finset.univ.filter fun p : V × V =>
      partOut D v Y p.1 ∧ partIn D v Y p.2 ∧ ¬ D.Adj p.1 p.2 ∧ ¬ D.Adj p.2 p.1
    have hdisj_vq : Disjoint NEh_v NEh_q := by
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      have hpv : p.1 = v := Finset.mem_singleton.mp (Finset.mem_product.mp hp1).1
      exact hnOut_v (hpv ▸ (Finset.mem_filter.mp hp2).2.1)
    have heq_vq : NEh = NEh_v ∪ NEh_q := by
      ext p
      simp only [NEh, NE, NEh_v, NEh_q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_product, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hn1, hn2⟩, ⟨h1v, hp2C⟩ | ⟨hOut, hIn⟩⟩
        · exact Or.inl ⟨h1v, hp2C⟩
        · exact Or.inr ⟨hOut, hIn, hn1, hn2⟩
      · rintro (⟨h1v, hp2C⟩ | ⟨hOut, hIn, hn1, hn2⟩)
        · obtain ⟨hne2, hn21, hn22⟩ := D.mem_nonNeighbors.mp hp2C
          exact ⟨⟨fun h => hne2 (h.symm.trans h1v), h1v ▸ hn21, h1v ▸ hn22⟩, Or.inl ⟨h1v, hp2C⟩⟩
        · exact ⟨⟨fun h => hdisj p.2 hIn (h ▸ hOut), hn1, hn2⟩, Or.inr ⟨hOut, hIn⟩⟩
    rw [heq_vq, Finset.card_union_of_disjoint hdisj_vq]
    have hcv : NEh_v.card = (D.nonNeighbors v).card := by simp [NEh_v]
    have h4 := four_quadrant_filter_card hY (fun p => ¬ D.Adj p.1 p.2 ∧ ¬ D.Adj p.2 p.1)
    change NEh_v.card + NEh_q.card = crossNonedgePairs D v Y
    rw [hcv, h4]
    have hAY : ((D.outNeighbors v ×ˢ Y).filter
        (fun p => ¬ D.Adj p.1 p.2 ∧ ¬ D.Adj p.2 p.1)).card = ∑ y ∈ Y, nonAdjOut D v y := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Y)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
      refine Finset.sum_congr rfl fun y hy => ?_
      unfold nonAdjOut
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp1, rfl⟩ := Finset.mem_filter.mp hp
        obtain ⟨hprod, hnon⟩ := Finset.mem_filter.mp hp1
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).1, hnon⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        ext <;> [exact heq; rw [h1, h2]]
      · intro a ha
        obtain ⟨haA, hnon⟩ := Finset.mem_filter.mp ha
        refine ⟨(a, y), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, hy⟩, hnon⟩, rfl⟩
    have hXB : (((D.nonNeighbors v \ Y) ×ˢ D.inNeighbors v).filter
        (fun p => ¬ D.Adj p.1 p.2 ∧ ¬ D.Adj p.2 p.1)).card =
        ∑ x ∈ D.nonNeighbors v \ Y, nonAdjIn D v x := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := D.nonNeighbors v \ Y)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
      refine Finset.sum_congr rfl fun x hx => ?_
      unfold nonAdjIn
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨hprod, hnon⟩ := Finset.mem_filter.mp hp1
        rw [hp2] at hnon
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).2, hnon.2, hnon.1⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        ext <;> [rw [h1, h2]; exact heq]
      · intro b hb
        obtain ⟨hbB, hnon⟩ := Finset.mem_filter.mp hb
        refine ⟨(x, b), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hbB⟩, hnon.2, hnon.1⟩, rfl⟩
    unfold crossNonedgePairs midNonedges
    rw [hAY, hXB]
    omega
  have htot : NE.card = NE₁.card + NE₂.card + NEh.card + NEs.card := by
    rw [← hunion, Finset.card_union_of_disjoint hd12h_s,
      Finset.card_union_of_disjoint hd12_h,
      Finset.card_union_of_disjoint hd12]
  have hD : D.orderedNonedges = NE.card := rfl
  rw [hD, htot, hNE₁_card, hNE₂_card, hswap, hNEh_card]
  omega


omit [Fintype V] in
private theorem sum_weighted_sub_mem {C : Finset V} (p : V → ℝ) (f : V → ℝ) :
    (∑ Y ∈ C.powerset, subsetWeight C p Y * (∑ u ∈ Y, f u)) = ∑ u ∈ C, p u * f u := by
  have hrew : ∀ Y ∈ C.powerset,
      (∑ u ∈ Y, f u) = ∑ u ∈ C, f u * (if u ∈ Y then (1 : ℝ) else 0) := by
    intro Y hY
    have hsub : Y ⊆ C := Finset.mem_powerset.mp hY
    have hfilt : C.filter (fun u => u ∈ Y) = Y := by
      ext u
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    calc (∑ u ∈ Y, f u)
        = ∑ u ∈ C.filter (fun u => u ∈ Y), f u := by rw [hfilt]
      _ = ∑ u ∈ C, (if u ∈ Y then f u else 0) := Finset.sum_filter _ _
      _ = ∑ u ∈ C, f u * (if u ∈ Y then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun u _ => by by_cases h : u ∈ Y <;> simp [h]
  calc (∑ Y ∈ C.powerset, subsetWeight C p Y * (∑ u ∈ Y, f u))
      = ∑ Y ∈ C.powerset, ∑ u ∈ C,
          f u * (subsetWeight C p Y * (if u ∈ Y then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun Y hY => ?_
          rw [hrew Y hY, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
    _ = ∑ u ∈ C, f u * (∑ Y ∈ C.powerset,
          subsetWeight C p Y * (if u ∈ Y then (1 : ℝ) else 0)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ u ∈ C, p u * f u := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [sum_subsetWeight_mem p hu]
          ring

omit [Fintype V] in
private theorem sum_weighted_sdiff_mem {C : Finset V} (p : V → ℝ) (f : V → ℝ) :
    (∑ Y ∈ C.powerset, subsetWeight C p Y * (∑ u ∈ C \ Y, f u)) = ∑ u ∈ C, (1 - p u) * f u := by
  have hrew : ∀ Y ∈ C.powerset,
      (∑ u ∈ C \ Y, f u) = ∑ u ∈ C, f u * (if u ∉ Y then (1 : ℝ) else 0) := by
    intro Y _
    have hfilt : C.filter (fun u => u ∉ Y) = C \ Y := by
      ext u; simp [Finset.mem_sdiff]
    calc (∑ u ∈ C \ Y, f u)
        = ∑ u ∈ C.filter (fun u => u ∉ Y), f u := by rw [hfilt]
      _ = ∑ u ∈ C, (if u ∉ Y then f u else 0) := Finset.sum_filter _ _
      _ = ∑ u ∈ C, f u * (if u ∉ Y then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun u _ => by by_cases h : u ∈ Y <;> simp [h]
  calc (∑ Y ∈ C.powerset, subsetWeight C p Y * (∑ u ∈ C \ Y, f u))
      = ∑ Y ∈ C.powerset, ∑ u ∈ C,
          f u * (subsetWeight C p Y * (if u ∉ Y then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun Y hY => ?_
          rw [hrew Y hY, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
    _ = ∑ u ∈ C, f u * (∑ Y ∈ C.powerset,
          subsetWeight C p Y * (if u ∉ Y then (1 : ℝ) else 0)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ u ∈ C, (1 - p u) * f u := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [sum_subsetWeight_not_mem p hu]
          ring

omit [Fintype V] in
private theorem sum_weighted_pair_cut {C : Finset V} (p : V → ℝ)
    (Q : V × V → Prop) [DecidablePred Q] (hirrefl : ∀ u ∈ C, ¬ Q (u, u)) :
    (∑ Y ∈ C.powerset, subsetWeight C p Y *
      ((((C \ Y) ×ˢ Y).filter Q).card : ℝ)) =
      ∑ q ∈ (C ×ˢ C).filter Q, (1 - p q.1) * p q.2 := by
  let S : Finset (V × V) := (C ×ˢ C).filter Q
  have hrew : ∀ Y ∈ C.powerset,
      ((((C \ Y) ×ˢ Y).filter Q).card : ℝ) =
        ∑ q ∈ S, (if q.1 ∉ Y ∧ q.2 ∈ Y then (1 : ℝ) else 0) := by
    intro Y hY
    have hsub : Y ⊆ C := Finset.mem_powerset.mp hY
    have hfilt : S.filter (fun q => q.1 ∉ Y ∧ q.2 ∈ Y) = ((C \ Y) ×ˢ Y).filter Q := by
      ext ⟨x, y⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨⟨hxC, _⟩, hQ⟩, hnxY, hyY⟩
        exact ⟨⟨⟨hxC, hnxY⟩, hyY⟩, hQ⟩
      · rintro ⟨⟨⟨hxC, hnxY⟩, hyY⟩, hQ⟩
        exact ⟨⟨⟨hxC, hsub hyY⟩, hQ⟩, hnxY, hyY⟩
    rw [← hfilt, Finset.sum_boole]
  calc (∑ Y ∈ C.powerset, subsetWeight C p Y * ((((C \ Y) ×ˢ Y).filter Q).card : ℝ))
      = ∑ Y ∈ C.powerset, ∑ q ∈ S,
          subsetWeight C p Y * (if q.1 ∉ Y ∧ q.2 ∈ Y then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun Y hY => ?_
          rw [hrew Y hY, Finset.mul_sum]
    _ = ∑ q ∈ S, ∑ Y ∈ C.powerset,
          subsetWeight C p Y * (if q.1 ∉ Y ∧ q.2 ∈ Y then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ q ∈ S, (1 - p q.1) * p q.2 := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rcases q with ⟨q₁, q₂⟩
          obtain ⟨hprod, hQ⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hprod
          have hne : q₁ ≠ q₂ := fun h => hirrefl q₁ hq1 (h ▸ hQ)
          exact sum_subsetWeight_not_mem_and_mem p hq1 hq2 hne

private theorem expected_2063_rho_sub_2500_tau {D : Digraph V} [DecidableRel D.Adj]
    (h3f : D.IsThreeFree) (v : V) (p : V → ℝ) :
    let C := D.nonNeighbors v
    (∑ Y ∈ C.powerset, subsetWeight C p Y *
      (2063 * (crossNonedgePairs D v Y : ℝ) - 2500 * ((crossArcs D v Y).card : ℝ))) =
      2063 * (C.card : ℝ) + 2063 * (midNonedges D v : ℝ) +
      2063 * (∑ u ∈ C, (p u * (nonAdjOut D v u : ℝ) + (1 - p u) * (nonAdjIn D v u : ℝ))) +
      2063 * (∑ q ∈ (C ×ˢ C).filter (fun q => q.1 ≠ q.2 ∧ ¬ D.Adj q.1 q.2 ∧ ¬ D.Adj q.2 q.1),
        (1 - p q.1) * p q.2) -
      2500 * (∑ u ∈ C, (p u * (inFromOut D v u : ℝ) + (1 - p u) * (outToIn D v u : ℝ))) -
      2500 * (∑ q ∈ (C ×ˢ C).filter (fun q => D.Adj q.1 q.2), (1 - p q.1) * p q.2) := by
  intro C
  have hrho_pt : ∀ Y ∈ C.powerset,
      (crossNonedgePairs D v Y : ℝ) =
        (C.card + midNonedges D v : ℝ) +
        (∑ y ∈ Y, (nonAdjOut D v y : ℝ)) +
        (∑ x ∈ C \ Y, (nonAdjIn D v x : ℝ)) +
        ((((C \ Y) ×ˢ Y).filter
          (fun q => q.1 ≠ q.2 ∧ ¬ D.Adj q.1 q.2 ∧ ¬ D.Adj q.2 q.1)).card : ℝ) := by
    intro Y _
    have hfilt_eq :
        (((C \ Y) ×ˢ Y).filter (fun q => ¬ D.Adj q.1 q.2 ∧ ¬ D.Adj q.2 q.1)) =
        (((C \ Y) ×ˢ Y).filter (fun q => q.1 ≠ q.2 ∧ ¬ D.Adj q.1 q.2 ∧ ¬ D.Adj q.2 q.1)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨⟨hxC, hnxY⟩, hyY⟩, h1, h2⟩
        exact ⟨⟨⟨hxC, hnxY⟩, hyY⟩, ⟨fun h => hnxY (h ▸ hyY), h1, h2⟩⟩
      · rintro ⟨hprod, ⟨_, h1, h2⟩⟩
        exact ⟨hprod, ⟨h1, h2⟩⟩
    unfold crossNonedgePairs
    change ((C.card + midNonedges D v + (∑ y ∈ Y, nonAdjOut D v y) +
      (∑ x ∈ C \ Y, nonAdjIn D v x) +
      (((C \ Y) ×ˢ Y).filter (fun q => ¬ D.Adj q.1 q.2 ∧ ¬ D.Adj q.2 q.1)).card : ℕ) : ℝ) = _
    rw [hfilt_eq]
    push_cast
    ring
  have htau_pt : ∀ Y ∈ C.powerset,
      ((crossArcs D v Y).card : ℝ) =
        (∑ y ∈ Y, (inFromOut D v y : ℝ)) +
        (∑ x ∈ C \ Y, (outToIn D v x : ℝ)) +
        ((((C \ Y) ×ˢ Y).filter (fun q => D.Adj q.1 q.2)).card : ℝ) := by
    intro Y hY
    rw [crossArcs_card_eq h3f (Finset.mem_powerset.mp hY)]
    change (((∑ y ∈ Y, inFromOut D v y) + (∑ x ∈ C \ Y, outToIn D v x) +
      (((C \ Y) ×ˢ Y).filter (fun q => D.Adj q.1 q.2)).card : ℕ) : ℝ) = _
    push_cast
    ring
  have htot := sum_subsetWeight C p
  have hr1 := sum_weighted_sub_mem (C := C) p (fun u => (nonAdjOut D v u : ℝ))
  have hr2 := sum_weighted_sdiff_mem (C := C) p (fun u => (nonAdjIn D v u : ℝ))
  have hr3 := sum_weighted_pair_cut (C := C) p
    (fun q => q.1 ≠ q.2 ∧ ¬ D.Adj q.1 q.2 ∧ ¬ D.Adj q.2 q.1)
    (fun _ _ h => h.1 rfl)
  have ht1 := sum_weighted_sub_mem (C := C) p (fun u => (inFromOut D v u : ℝ))
  have ht2 := sum_weighted_sdiff_mem (C := C) p (fun u => (outToIn D v u : ℝ))
  have ht3 := sum_weighted_pair_cut (C := C) p
    (fun q => D.Adj q.1 q.2)
    (fun u _ h => D.loopless u h)
  have hsplit :
      (∑ Y ∈ C.powerset, subsetWeight C p Y *
        (2063 * (crossNonedgePairs D v Y : ℝ) - 2500 * ((crossArcs D v Y).card : ℝ))) =
      2063 * ((C.card + midNonedges D v : ℝ) * (∑ Y ∈ C.powerset, subsetWeight C p Y)) +
      2063 * (∑ Y ∈ C.powerset, subsetWeight C p Y * (∑ y ∈ Y, (nonAdjOut D v y : ℝ))) +
      2063 * (∑ Y ∈ C.powerset, subsetWeight C p Y * (∑ x ∈ C \ Y, (nonAdjIn D v x : ℝ))) +
      2063 * (∑ Y ∈ C.powerset, subsetWeight C p Y *
        ((((C \ Y) ×ˢ Y).filter
          (fun q => q.1 ≠ q.2 ∧ ¬ D.Adj q.1 q.2 ∧ ¬ D.Adj q.2 q.1)).card : ℝ)) -
      2500 * (∑ Y ∈ C.powerset, subsetWeight C p Y * (∑ y ∈ Y, (inFromOut D v y : ℝ))) -
      2500 * (∑ Y ∈ C.powerset, subsetWeight C p Y * (∑ x ∈ C \ Y, (outToIn D v x : ℝ))) -
      2500 * (∑ Y ∈ C.powerset, subsetWeight C p Y *
        ((((C \ Y) ×ˢ Y).filter (fun q => D.Adj q.1 q.2)).card : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Y hY => ?_
    rw [hrho_pt Y hY, htau_pt Y hY]
    ring
  rw [hsplit, htot, hr1, hr2, hr3, ht1, ht2, ht3]
  simp only [Finset.sum_add_distrib]
  ring

private theorem card_nonedges_in_nonNeighbors {D : Digraph V} [DecidableRel D.Adj]
    (h3f : D.IsThreeFree) (v : V) :
    let C := D.nonNeighbors v
    (((C ×ˢ C).filter (fun q => q.1 ≠ q.2 ∧ ¬ D.Adj q.1 q.2 ∧ ¬ D.Adj q.2 q.1)).card : ℝ) =
      (C.card : ℝ) * ((C.card : ℝ) - 1) - 2 * (nonNeighborsArcs D v : ℝ) := by
  intro C
  let P_eq : Finset (V × V) := (C ×ˢ C).filter fun q => q.1 = q.2
  let P_f : Finset (V × V) := (C ×ˢ C).filter fun q => D.Adj q.1 q.2
  let P_b : Finset (V × V) := (C ×ˢ C).filter fun q => D.Adj q.2 q.1
  let P_n : Finset (V × V) :=
    (C ×ˢ C).filter fun q => q.1 ≠ q.2 ∧ ¬ D.Adj q.1 q.2 ∧ ¬ D.Adj q.2 q.1
  have hd1 : Disjoint P_eq P_f := Finset.disjoint_left.mpr fun q h1 h2 =>
    D.loopless q.1 ((Finset.mem_filter.mp h1).2 ▸ (Finset.mem_filter.mp h2).2)
  have hd2 : Disjoint (P_eq ∪ P_f) P_b := Finset.disjoint_left.mpr fun q h12 h3 => by
    have hadj21 := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact D.loopless q.2 ((Finset.mem_filter.mp h1).2 ▸ hadj21)
    · exact h3f.not_adj_symm (Finset.mem_filter.mp h2).2 hadj21
  have hd3 : Disjoint (P_eq ∪ P_f ∪ P_b) P_n := Finset.disjoint_left.mpr fun q h123 hn => by
    obtain ⟨hne, hn1, hn2⟩ := (Finset.mem_filter.mp hn).2
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hne (Finset.mem_filter.mp h1).2
      · exact hn1 (Finset.mem_filter.mp h2).2
    · exact hn2 (Finset.mem_filter.mp h3).2
  have hunion : P_eq ∪ P_f ∪ P_b ∪ P_n = C ×ˢ C := by
    ext q
    simp only [P_eq, P_f, P_b, P_n, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
    · intro hq
      by_cases heq : q.1 = q.2
      · exact Or.inl (Or.inl (Or.inl ⟨hq, heq⟩))
      · by_cases h12 : D.Adj q.1 q.2
        · exact Or.inl (Or.inl (Or.inr ⟨hq, h12⟩))
        · by_cases h21 : D.Adj q.2 q.1
          · exact Or.inl (Or.inr ⟨hq, h21⟩)
          · exact Or.inr ⟨hq, heq, h12, h21⟩
  have hceq : P_eq.card = C.card := by
    refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
    · intro q hq; exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
    · intro q₁ hq₁ q₂ hq₂ heq
      have h1 := (Finset.mem_filter.mp hq₁).2
      have h2 := (Finset.mem_filter.mp hq₂).2
      exact Prod.ext heq (by rw [← h1, ← h2]; exact heq)
    · intro u hu
      exact ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩
  have hcswap : P_b.card = P_f.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hadj⟩
    · intro q₁ _ q₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro r hr
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hr
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
      exact ⟨(r.2, r.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hadj⟩, by simp⟩
  have htot : P_eq.card + P_f.card + P_b.card + P_n.card = C.card * C.card := by
    rw [← Finset.card_product, ← hunion,
      Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1]
  have hPf : P_f.card = nonNeighborsArcs D v := rfl
  rw [hceq, hcswap, hPf] at htot
  have hcast : (C.card : ℝ) + (nonNeighborsArcs D v : ℝ) + (nonNeighborsArcs D v : ℝ) +
      (P_n.card : ℝ) = (C.card : ℝ) * (C.card : ℝ) := by exact_mod_cast htot
  change (P_n.card : ℝ) = _
  linarith

private theorem global_sum_inFromOut_outToIn {D : Digraph V} [DecidableRel D.Adj]
    (h3f : D.IsThreeFree) :
    (∑ v : V, ∑ u ∈ D.nonNeighbors v, (inFromOut D v u + outToIn D v u)) =
      2 * (∑ v : V, midNonedges D v) := by
  let T : Finset (V × V × V) := Finset.univ.filter fun t =>
    D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.2 ∧ ¬ D.Adj t.1 t.2.2 ∧ ¬ D.Adj t.2.2 t.1
  have hmid : (∑ v : V, midNonedges D v) = T.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : V × V × V => t.2.1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold midNonedges
    refine Finset.card_bij (fun p _ => (p.2, v, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hprod, hn1, hn2⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
      have hva := D.mem_outNeighbors.mp ha
      have hbv := D.mem_inNeighbors.mp hb
      have hba_ne : p.2 ≠ p.1 := fun h => h3f.not_adj_symm hva (h ▸ hbv)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv, hva, hba_ne, hn2, hn1⟩, rfl⟩
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      ext <;> [exact heq.2.2; exact heq.1]
    · intro t ht
      obtain ⟨htT, rfl⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, h1, h2, _, hn1, hn2⟩ := Finset.mem_filter.mp htT
      refine ⟨(t.2.2, t.1), ?_, by simp⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨D.mem_outNeighbors.mpr h2, D.mem_inNeighbors.mpr h1⟩,
          hn2, hn1⟩
  have hin : (∑ v : V, ∑ u ∈ D.nonNeighbors v, inFromOut D v u) = T.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : V × V × V => t.1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : V × V × V => t.2.2)
      (t := D.nonNeighbors v)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      unfold inFromOut
      refine Finset.card_bij (fun a _ => (v, a, u)) ?_ ?_ ?_
      · intro a ha
        obtain ⟨haA, hau⟩ := Finset.mem_filter.mp ha
        obtain ⟨huv, hvu1, hvu2⟩ := D.mem_nonNeighbors.mp hu
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.mem_outNeighbors.mp haA, hau,
              huv.symm, hvu1, hvu2⟩, rfl⟩, rfl⟩
      · intro a₁ _ a₂ _ heq
        exact (Prod.mk.injEq _ _ _ _).mp ((Prod.mk.injEq _ _ _ _).mp heq).2 |>.1
      · intro t ht
        obtain ⟨ht1, rfl⟩ := Finset.mem_filter.mp ht
        obtain ⟨htT, rfl⟩ := Finset.mem_filter.mp ht1
        obtain ⟨_, h1, h2, _⟩ := Finset.mem_filter.mp htT
        exact ⟨t.2.1, Finset.mem_filter.mpr ⟨D.mem_outNeighbors.mpr h1, h2⟩, by simp⟩
    · intro t ht
      obtain ⟨htT, rfl⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, _, _, hne, hn1, hn2⟩ := Finset.mem_filter.mp htT
      exact D.mem_nonNeighbors.mpr ⟨hne.symm, hn1, hn2⟩
  have hout : (∑ v : V, ∑ u ∈ D.nonNeighbors v, outToIn D v u) = T.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : V × V × V => t.2.2)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : V × V × V => t.1)
      (t := D.nonNeighbors v)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      unfold outToIn
      refine Finset.card_bij (fun b _ => (u, b, v)) ?_ ?_ ?_
      · intro b hb
        obtain ⟨hbB, hub⟩ := Finset.mem_filter.mp hb
        obtain ⟨huv, hvu1, hvu2⟩ := D.mem_nonNeighbors.mp hu
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hub, D.mem_inNeighbors.mp hbB,
              huv, hvu2, hvu1⟩, rfl⟩, rfl⟩
      · intro b₁ _ b₂ _ heq
        exact (Prod.mk.injEq _ _ _ _).mp ((Prod.mk.injEq _ _ _ _).mp heq).2 |>.1
      · intro t ht
        obtain ⟨ht1, rfl⟩ := Finset.mem_filter.mp ht
        obtain ⟨htT, rfl⟩ := Finset.mem_filter.mp ht1
        obtain ⟨_, h1, h2, _⟩ := Finset.mem_filter.mp htT
        exact ⟨t.2.1, Finset.mem_filter.mpr ⟨D.mem_inNeighbors.mpr h2, h1⟩, by simp⟩
    · intro t ht
      obtain ⟨htT, rfl⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, _, _, hne, hn1, hn2⟩ := Finset.mem_filter.mp htT
      exact D.mem_nonNeighbors.mpr ⟨hne, hn2, hn1⟩
  have hsplit : (∑ v : V, ∑ u ∈ D.nonNeighbors v, (inFromOut D v u + outToIn D v u)) =
      (∑ v : V, ∑ u ∈ D.nonNeighbors v, inFromOut D v u) +
      (∑ v : V, ∑ u ∈ D.nonNeighbors v, outToIn D v u) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_add_distrib
  rw [hsplit, hin, hout, hmid]
  omega

private theorem global_sum_nonAdjOut_nonAdjIn (D : Digraph V) [DecidableRel D.Adj] :
    (∑ v : V, ∑ u ∈ D.nonNeighbors v, (nonAdjOut D v u + nonAdjIn D v u)) =
      2 * (∑ v : V, nonNeighborsArcs D v) := by
  let T : Finset (V × V × V) := Finset.univ.filter fun t =>
    D.Adj t.1 t.2.1 ∧ t.2.2 ∈ D.nonNeighbors t.1 ∧ t.2.2 ∈ D.nonNeighbors t.2.1
  have harcs : (∑ v : V, nonNeighborsArcs D v) = T.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : V × V × V => t.2.2)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold nonNeighborsArcs
    refine Finset.card_bij (fun p _ => (p.1, p.2, v)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
      obtain ⟨hne1, hn1a, hn1b⟩ := D.mem_nonNeighbors.mp h1
      obtain ⟨hne2, hn2a, hn2b⟩ := D.mem_nonNeighbors.mp h2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj,
          D.mem_nonNeighbors.mpr ⟨hne1.symm, hn1b, hn1a⟩,
          D.mem_nonNeighbors.mpr ⟨hne2.symm, hn2b, hn2a⟩⟩, rfl⟩
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      ext <;> [exact heq.1; exact heq.2.1]
    · intro t ht
      obtain ⟨htT, rfl⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, hadj, hc1, hc2⟩ := Finset.mem_filter.mp htT
      obtain ⟨hne1, hn1a, hn1b⟩ := D.mem_nonNeighbors.mp hc1
      obtain ⟨hne2, hn2a, hn2b⟩ := D.mem_nonNeighbors.mp hc2
      refine ⟨(t.1, t.2.1), ?_, by simp⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨D.mem_nonNeighbors.mpr ⟨hne1.symm, hn1b, hn1a⟩,
           D.mem_nonNeighbors.mpr ⟨hne2.symm, hn2b, hn2a⟩⟩, hadj⟩
  have hout : (∑ v : V, ∑ u ∈ D.nonNeighbors v, nonAdjOut D v u) = T.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : V × V × V => t.1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : V × V × V => t.2.2)
      (t := D.nonNeighbors v)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      unfold nonAdjOut
      refine Finset.card_bij (fun a _ => (v, a, u)) ?_ ?_ ?_
      · intro a ha
        obtain ⟨haA, hn1, hn2⟩ := Finset.mem_filter.mp ha
        have hva := D.mem_outNeighbors.mp haA
        have hua_ne : u ≠ a := fun h => (D.mem_nonNeighbors.mp hu).2.1 (h ▸ hva)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva, hu,
              D.mem_nonNeighbors.mpr ⟨hua_ne, hn1, hn2⟩⟩, rfl⟩, rfl⟩
      · intro a₁ _ a₂ _ heq
        exact (Prod.mk.injEq _ _ _ _).mp ((Prod.mk.injEq _ _ _ _).mp heq).2 |>.1
      · intro t ht
        obtain ⟨ht1, rfl⟩ := Finset.mem_filter.mp ht
        obtain ⟨htT, rfl⟩ := Finset.mem_filter.mp ht1
        obtain ⟨_, hadj, _, hc2⟩ := Finset.mem_filter.mp htT
        obtain ⟨_, hn1, hn2⟩ := D.mem_nonNeighbors.mp hc2
        exact ⟨t.2.1, Finset.mem_filter.mpr ⟨D.mem_outNeighbors.mpr hadj, hn1, hn2⟩, by simp⟩
    · intro t ht
      obtain ⟨htT, rfl⟩ := Finset.mem_filter.mp ht
      exact (Finset.mem_filter.mp htT).2.2.1
  have hin : (∑ v : V, ∑ u ∈ D.nonNeighbors v, nonAdjIn D v u) = T.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : V × V × V => t.2.1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : V × V × V => t.2.2)
      (t := D.nonNeighbors v)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      unfold nonAdjIn
      refine Finset.card_bij (fun b _ => (b, v, u)) ?_ ?_ ?_
      · intro b hb
        obtain ⟨hbB, hn1, hn2⟩ := Finset.mem_filter.mp hb
        have hbv := D.mem_inNeighbors.mp hbB
        have hub_ne : u ≠ b := fun h => (D.mem_nonNeighbors.mp hu).2.2 (h ▸ hbv)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv,
              D.mem_nonNeighbors.mpr ⟨hub_ne, hn1, hn2⟩, hu⟩, rfl⟩, rfl⟩
      · intro b₁ _ b₂ _ heq
        exact (Prod.mk.injEq _ _ _ _).mp heq |>.1
      · intro t ht
        obtain ⟨ht1, rfl⟩ := Finset.mem_filter.mp ht
        obtain ⟨htT, rfl⟩ := Finset.mem_filter.mp ht1
        obtain ⟨_, hadj, hc1, _⟩ := Finset.mem_filter.mp htT
        obtain ⟨_, hn1, hn2⟩ := D.mem_nonNeighbors.mp hc1
        exact ⟨t.1, Finset.mem_filter.mpr ⟨D.mem_inNeighbors.mpr hadj, hn1, hn2⟩, by simp⟩
    · intro t ht
      obtain ⟨htT, rfl⟩ := Finset.mem_filter.mp ht
      exact (Finset.mem_filter.mp htT).2.2.2
  have hsplit : (∑ v : V, ∑ u ∈ D.nonNeighbors v, (nonAdjOut D v u + nonAdjIn D v u)) =
      (∑ v : V, ∑ u ∈ D.nonNeighbors v, nonAdjOut D v u) +
      (∑ v : V, ∑ u ∈ D.nonNeighbors v, nonAdjIn D v u) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_add_distrib
  rw [hsplit, hout, hin, harcs]
  omega


private theorem c3_exclusion_inFromOut_le {D : Digraph V} [DecidableRel D.Adj]
    (h3f : D.IsThreeFree) {v w₁ w₂ : V} (hadj : D.Adj w₁ w₂) :
    inFromOut D v w₁ ≤ inFromOut D v w₂ + nonAdjOut D v w₂ := by
  unfold inFromOut nonAdjOut
  have hdisj : Disjoint
      ((D.outNeighbors v).filter (fun a => D.Adj a w₂))
      ((D.outNeighbors v).filter (fun a => ¬ D.Adj a w₂ ∧ ¬ D.Adj w₂ a)) :=
    Finset.disjoint_left.mpr fun a h1 h2 =>
      (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_le_card fun a ha => ?_
  obtain ⟨haA, haw₁⟩ := Finset.mem_filter.mp ha
  by_cases haw₂ : D.Adj a w₂
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haA, haw₂⟩)
  · apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨haA, haw₂, ?_⟩
    intro hw₂a
    exact h3f.not_triangle haw₁ hadj hw₂a

private theorem c3_exclusion_outToIn_le {D : Digraph V} [DecidableRel D.Adj]
    (h3f : D.IsThreeFree) {v w₁ w₂ : V} (hadj : D.Adj w₁ w₂) :
    outToIn D v w₂ ≤ outToIn D v w₁ + nonAdjIn D v w₁ := by
  unfold outToIn nonAdjIn
  have hdisj : Disjoint
      ((D.inNeighbors v).filter (fun b => D.Adj w₁ b))
      ((D.inNeighbors v).filter (fun b => ¬ D.Adj b w₁ ∧ ¬ D.Adj w₁ b)) :=
    Finset.disjoint_left.mpr fun b h1 h2 =>
      (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_le_card fun b hb => ?_
  obtain ⟨hbB, hw₂b⟩ := Finset.mem_filter.mp hb
  by_cases hw₁b : D.Adj w₁ b
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbB, hw₁b⟩)
  · apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨hbB, ?_, hw₁b⟩
    intro hbw₁
    exact h3f.not_triangle hadj hw₂b hbw₁

private theorem exists_good_cut_or_large_midNonedges_2063 {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {D : Digraph V} [DecidableRel D.Adj] (h3f : D.IsThreeFree) :
    (∃ v : V, ∃ Y ⊆ D.nonNeighbors v,
      2500 * (crossArcs D v Y).card < 2063 * crossNonedgePairs D v Y) ∨
    (∃ v : V,
      (1404094 : ℝ) / 1447781 * ((D.nonNeighbors v).card : ℝ) * (((D.nonNeighbors v).card : ℝ) - 1) +
      (2063 : ℝ) / 437 * ((D.nonNeighbors v).card : ℝ) +
      (3313 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ) ≤ (midNonedges D v : ℝ)) := by
  by_cases hex_cut : ∃ v : V, ∃ Y ⊆ D.nonNeighbors v,
      2500 * (crossArcs D v Y).card < 2063 * crossNonedgePairs D v Y
  · exact Or.inl hex_cut
  · right
    have hall_le : ∀ v : V, ∀ Y ⊆ D.nonNeighbors v,
        2063 * (crossNonedgePairs D v Y : ℝ) - 2500 * ((crossArcs D v Y).card : ℝ) ≤ 0 := by
      intro v Y hY
      have hnot : ¬ (2500 * (crossArcs D v Y).card < 2063 * crossNonedgePairs D v Y) :=
        fun hlt => hex_cut ⟨v, Y, hY, hlt⟩
      have hge : 2063 * crossNonedgePairs D v Y ≤ 2500 * (crossArcs D v Y).card := Nat.le_of_not_lt hnot
      have hcast : ((2063 * crossNonedgePairs D v Y : ℕ) : ℝ) ≤
          ((2500 * (crossArcs D v Y).card : ℕ) : ℝ) := Nat.cast_le.mpr hge
      push_cast at hcast
      linarith
    let p_half : V → ℝ := fun _ => (1 : ℝ) / 2
    have hp_half : ∀ v : V, ∀ u ∈ D.nonNeighbors v, 0 ≤ p_half u ∧ p_half u ≤ 1 := by
      intro _ _ _; dsimp [p_half]; constructor <;> norm_num
    have hE_half_le : ∀ v : V,
        (∑ Y ∈ (D.nonNeighbors v).powerset, subsetWeight (D.nonNeighbors v) p_half Y *
          (2063 * (crossNonedgePairs D v Y : ℝ) - 2500 * ((crossArcs D v Y).card : ℝ))) ≤ 0 := by
      intro v
      refine Finset.sum_nonpos fun Y hY => ?_
      exact mul_nonpos_of_nonneg_of_nonpos
        (subsetWeight_nonneg (hp_half v) hY) (hall_le v Y (Finset.mem_powerset.mp hY))
    have hE_half_eq : ∀ v : V,
        (∑ Y ∈ (D.nonNeighbors v).powerset, subsetWeight (D.nonNeighbors v) p_half Y *
          (2063 * (crossNonedgePairs D v Y : ℝ) - 2500 * ((crossArcs D v Y).card : ℝ))) =
        2063 * ((D.nonNeighbors v).card : ℝ) + 2063 * (midNonedges D v : ℝ) +
        (2063 : ℝ) / 2 * (∑ u ∈ D.nonNeighbors v,
          ((nonAdjOut D v u : ℝ) + (nonAdjIn D v u : ℝ))) +
        (2063 : ℝ) / 4 * (((D.nonNeighbors v).card : ℝ) * (((D.nonNeighbors v).card : ℝ) - 1) -
          2 * (nonNeighborsArcs D v : ℝ)) -
        1250 * (∑ u ∈ D.nonNeighbors v,
          ((inFromOut D v u : ℝ) + (outToIn D v u : ℝ))) -
        (625 : ℝ) * (nonNeighborsArcs D v : ℝ) := by
      intro v
      rw [expected_2063_rho_sub_2500_tau h3f v p_half]
      have hne_c := card_nonedges_in_nonNeighbors h3f v
      have hc1 : (∑ q ∈ (D.nonNeighbors v ×ˢ D.nonNeighbors v).filter
          (fun q => q.1 ≠ q.2 ∧ ¬ D.Adj q.1 q.2 ∧ ¬ D.Adj q.2 q.1),
          (1 - p_half q.1) * p_half q.2) =
          ((1 : ℝ) / 4) * (((D.nonNeighbors v).card : ℝ) * (((D.nonNeighbors v).card : ℝ) - 1) -
            2 * (nonNeighborsArcs D v : ℝ)) := by
        have hconst : ∀ q ∈ (D.nonNeighbors v ×ˢ D.nonNeighbors v).filter
            (fun q => q.1 ≠ q.2 ∧ ¬ D.Adj q.1 q.2 ∧ ¬ D.Adj q.2 q.1),
            (1 - p_half q.1) * p_half q.2 = (1 : ℝ) / 4 := fun _ _ => by dsimp [p_half]; norm_num
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hne_c]
        ring
      have hc2 : (∑ q ∈ (D.nonNeighbors v ×ˢ D.nonNeighbors v).filter (fun q => D.Adj q.1 q.2),
          (1 - p_half q.1) * p_half q.2) = ((1 : ℝ) / 4) * (nonNeighborsArcs D v : ℝ) := by
        have hconst : ∀ q ∈ (D.nonNeighbors v ×ˢ D.nonNeighbors v).filter (fun q => D.Adj q.1 q.2),
            (1 - p_half q.1) * p_half q.2 = (1 : ℝ) / 4 := fun _ _ => by dsimp [p_half]; norm_num
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        change (((D.nonNeighbors v ×ˢ D.nonNeighbors v).filter (fun q => D.Adj q.1 q.2)).card : ℝ) *
          ((1 : ℝ) / 4) = _
        have : ((D.nonNeighbors v ×ˢ D.nonNeighbors v).filter (fun q => D.Adj q.1 q.2)).card =
          nonNeighborsArcs D v := rfl
        rw [this]; ring
      have hu1 : (∑ u ∈ D.nonNeighbors v,
          (p_half u * (nonAdjOut D v u : ℝ) + (1 - p_half u) * (nonAdjIn D v u : ℝ))) =
          ((1 : ℝ) / 2) * ∑ u ∈ D.nonNeighbors v,
            ((nonAdjOut D v u : ℝ) + (nonAdjIn D v u : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by dsimp [p_half]; ring
      have hu2 : (∑ u ∈ D.nonNeighbors v,
          (p_half u * (inFromOut D v u : ℝ) + (1 - p_half u) * (outToIn D v u : ℝ))) =
          ((1 : ℝ) / 2) * ∑ u ∈ D.nonNeighbors v,
            ((inFromOut D v u : ℝ) + (outToIn D v u : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by dsimp [p_half]; ring
      rw [hc1, hc2, hu1, hu2]
      ring
    have hE_emp_le : ∀ v : V,
        2063 * (((D.nonNeighbors v).card : ℝ) + (midNonedges D v : ℝ) +
          ∑ u ∈ D.nonNeighbors v, (nonAdjIn D v u : ℝ)) -
        2500 * (∑ u ∈ D.nonNeighbors v, (outToIn D v u : ℝ)) ≤ 0 := by
      intro v
      have h0 := hall_le v ∅ (Finset.empty_subset _)
      have hrho0 : (crossNonedgePairs D v ∅ : ℝ) =
          ((D.nonNeighbors v).card : ℝ) + (midNonedges D v : ℝ) +
          ∑ u ∈ D.nonNeighbors v, (nonAdjIn D v u : ℝ) := by
        unfold crossNonedgePairs
        simp
      have htau0 : ((crossArcs D v ∅).card : ℝ) =
          ∑ u ∈ D.nonNeighbors v, (outToIn D v u : ℝ) := by
        rw [crossArcs_card_eq h3f (Finset.empty_subset _)]
        simp
      rw [hrho0, htau0] at h0
      exact h0
    have hE_full_le : ∀ v : V,
        2063 * (((D.nonNeighbors v).card : ℝ) + (midNonedges D v : ℝ) +
          ∑ u ∈ D.nonNeighbors v, (nonAdjOut D v u : ℝ)) -
        2500 * (∑ u ∈ D.nonNeighbors v, (inFromOut D v u : ℝ)) ≤ 0 := by
      intro v
      have hC := hall_le v (D.nonNeighbors v) (Finset.Subset.refl _)
      have hrhoC : (crossNonedgePairs D v (D.nonNeighbors v) : ℝ) =
          ((D.nonNeighbors v).card : ℝ) + (midNonedges D v : ℝ) +
          ∑ u ∈ D.nonNeighbors v, (nonAdjOut D v u : ℝ) := by
        unfold crossNonedgePairs
        simp
      have htauC : ((crossArcs D v (D.nonNeighbors v)).card : ℝ) =
          ∑ u ∈ D.nonNeighbors v, (inFromOut D v u : ℝ) := by
        rw [crossArcs_card_eq h3f (Finset.Subset.refl _)]
        simp
      rw [hrhoC, htauC] at hC
      exact hC
    have hmix_pt : ∀ v : V,
        (1404094 : ℝ) / 3313 * ((D.nonNeighbors v).card : ℝ) ^ 2 +
        (5430625 : ℝ) / 3313 * ((D.nonNeighbors v).card : ℝ) +
        2063 * (midNonedges D v : ℝ) -
        (2808188 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ) +
        (2063 : ℝ) / 2 * (∑ u ∈ D.nonNeighbors v,
          ((nonAdjOut D v u : ℝ) + (nonAdjIn D v u : ℝ))) -
        1250 * (∑ u ∈ D.nonNeighbors v,
          ((inFromOut D v u : ℝ) + (outToIn D v u : ℝ))) ≤ 0 := by
      intro v
      have h1 := hE_half_le v
      rw [hE_half_eq v] at h1
      have h2 := hE_emp_le v
      have h3 := hE_full_le v
      have hsum_nonAdj :
          (∑ u ∈ D.nonNeighbors v, (nonAdjOut D v u : ℝ)) +
          (∑ u ∈ D.nonNeighbors v, (nonAdjIn D v u : ℝ)) =
          ∑ u ∈ D.nonNeighbors v, ((nonAdjOut D v u : ℝ) + (nonAdjIn D v u : ℝ)) :=
        Finset.sum_add_distrib.symm
      have hsum_deg :
          (∑ u ∈ D.nonNeighbors v, (inFromOut D v u : ℝ)) +
          (∑ u ∈ D.nonNeighbors v, (outToIn D v u : ℝ)) =
          ∑ u ∈ D.nonNeighbors v, ((inFromOut D v u : ℝ) + (outToIn D v u : ℝ)) :=
        Finset.sum_add_distrib.symm
      linarith
    have hg1 : (∑ v : V, ∑ u ∈ D.nonNeighbors v,
        ((inFromOut D v u : ℝ) + (outToIn D v u : ℝ))) =
        2 * (∑ v : V, (midNonedges D v : ℝ)) := by
      have h := global_sum_inFromOut_outToIn h3f
      have hcast : ((∑ v : V, ∑ u ∈ D.nonNeighbors v, (inFromOut D v u + outToIn D v u) : ℕ) : ℝ) =
          ((2 * (∑ v : V, midNonedges D v) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hcast
      exact hcast
    have hg2 : (∑ v : V, ∑ u ∈ D.nonNeighbors v,
        ((nonAdjOut D v u : ℝ) + (nonAdjIn D v u : ℝ))) =
        2 * (∑ v : V, (nonNeighborsArcs D v : ℝ)) := by
      have h := global_sum_nonAdjOut_nonAdjIn D
      have hcast : ((∑ v : V, ∑ u ∈ D.nonNeighbors v, (nonAdjOut D v u + nonAdjIn D v u) : ℕ) : ℝ) =
          ((2 * (∑ v : V, nonNeighborsArcs D v) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hcast
      exact hcast
    have hsum_le : (∑ v : V,
        (437 * ((1404094 : ℝ) / 1447781 * ((D.nonNeighbors v).card : ℝ) *
                  (((D.nonNeighbors v).card : ℝ) - 1) +
                (2063 : ℝ) / 437 * ((D.nonNeighbors v).card : ℝ) +
                (3313 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ) -
                (midNonedges D v : ℝ)))) ≤ 0 := by
      have h0 : (∑ v : V,
          ((1404094 : ℝ) / 3313 * ((D.nonNeighbors v).card : ℝ) ^ 2 +
           (5430625 : ℝ) / 3313 * ((D.nonNeighbors v).card : ℝ) +
           2063 * (midNonedges D v : ℝ) -
           (2808188 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ) +
           (2063 : ℝ) / 2 * (∑ u ∈ D.nonNeighbors v,
             ((nonAdjOut D v u : ℝ) + (nonAdjIn D v u : ℝ))) -
           1250 * (∑ u ∈ D.nonNeighbors v,
             ((inFromOut D v u : ℝ) + (outToIn D v u : ℝ))))) ≤ 0 :=
        Finset.sum_nonpos fun v _ => hmix_pt v
      have hrew : (∑ v : V,
          ((1404094 : ℝ) / 3313 * ((D.nonNeighbors v).card : ℝ) ^ 2 +
           (5430625 : ℝ) / 3313 * ((D.nonNeighbors v).card : ℝ) +
           2063 * (midNonedges D v : ℝ) -
           (2808188 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ) +
           (2063 : ℝ) / 2 * (∑ u ∈ D.nonNeighbors v,
             ((nonAdjOut D v u : ℝ) + (nonAdjIn D v u : ℝ))) -
           1250 * (∑ u ∈ D.nonNeighbors v,
             ((inFromOut D v u : ℝ) + (outToIn D v u : ℝ))))) =
          ∑ v : V,
            (437 * ((1404094 : ℝ) / 1447781 * ((D.nonNeighbors v).card : ℝ) *
                      (((D.nonNeighbors v).card : ℝ) - 1) +
                    (2063 : ℝ) / 437 * ((D.nonNeighbors v).card : ℝ) +
                    (3313 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ) -
                    (midNonedges D v : ℝ))) := by
        have hL :
            (∑ v : V,
              ((1404094 : ℝ) / 3313 * ((D.nonNeighbors v).card : ℝ) ^ 2 +
               (5430625 : ℝ) / 3313 * ((D.nonNeighbors v).card : ℝ) +
               2063 * (midNonedges D v : ℝ) -
               (2808188 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ) +
               (2063 : ℝ) / 2 * (∑ u ∈ D.nonNeighbors v,
                 ((nonAdjOut D v u : ℝ) + (nonAdjIn D v u : ℝ))) -
               1250 * (∑ u ∈ D.nonNeighbors v,
                 ((inFromOut D v u : ℝ) + (outToIn D v u : ℝ))))) =
            (1404094 : ℝ) / 3313 * (∑ v : V, ((D.nonNeighbors v).card : ℝ) ^ 2) +
            (5430625 : ℝ) / 3313 * (∑ v : V, ((D.nonNeighbors v).card : ℝ)) +
            2063 * (∑ v : V, (midNonedges D v : ℝ)) -
            (2808188 : ℝ) / 2063 * (∑ v : V, (nonNeighborsArcs D v : ℝ)) +
            (2063 : ℝ) / 2 * (∑ v : V, ∑ u ∈ D.nonNeighbors v,
              ((nonAdjOut D v u : ℝ) + (nonAdjIn D v u : ℝ))) -
            1250 * (∑ v : V, ∑ u ∈ D.nonNeighbors v,
              ((inFromOut D v u : ℝ) + (outToIn D v u : ℝ))) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        have hR :
            (∑ v : V,
              (437 * ((1404094 : ℝ) / 1447781 * ((D.nonNeighbors v).card : ℝ) *
                        (((D.nonNeighbors v).card : ℝ) - 1) +
                      (2063 : ℝ) / 437 * ((D.nonNeighbors v).card : ℝ) +
                      (3313 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ) -
                      (midNonedges D v : ℝ)))) =
            (1404094 : ℝ) / 3313 * (∑ v : V, ((D.nonNeighbors v).card : ℝ) ^ 2) +
            (5430625 : ℝ) / 3313 * (∑ v : V, ((D.nonNeighbors v).card : ℝ)) -
            437 * (∑ v : V, (midNonedges D v : ℝ)) +
            (1447781 : ℝ) / 2063 * (∑ v : V, (nonNeighborsArcs D v : ℝ)) := by
          have hpt_r : ∀ v : V,
              437 * ((1404094 : ℝ) / 1447781 * ((D.nonNeighbors v).card : ℝ) *
                       (((D.nonNeighbors v).card : ℝ) - 1) +
                     (2063 : ℝ) / 437 * ((D.nonNeighbors v).card : ℝ) +
                     (3313 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ) -
                     (midNonedges D v : ℝ)) =
              (1404094 : ℝ) / 3313 * ((D.nonNeighbors v).card : ℝ) ^ 2 +
              (5430625 : ℝ) / 3313 * ((D.nonNeighbors v).card : ℝ) -
              437 * (midNonedges D v : ℝ) +
              (1447781 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ) := fun _ => by ring
          rw [Finset.sum_congr rfl fun v _ => hpt_r v,
            Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hL, hR, hg1, hg2]
        ring
      linarith
    by_contra hnone
    have hpos_all : ∀ v ∈ (Finset.univ : Finset V),
        0 < 437 * ((1404094 : ℝ) / 1447781 * ((D.nonNeighbors v).card : ℝ) *
                    (((D.nonNeighbors v).card : ℝ) - 1) +
                  (2063 : ℝ) / 437 * ((D.nonNeighbors v).card : ℝ) +
                  (3313 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ) -
                  (midNonedges D v : ℝ)) := by
      intro v _
      have hlt : (midNonedges D v : ℝ) <
          (1404094 : ℝ) / 1447781 * ((D.nonNeighbors v).card : ℝ) *
            (((D.nonNeighbors v).card : ℝ) - 1) +
          (2063 : ℝ) / 437 * ((D.nonNeighbors v).card : ℝ) +
          (3313 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ) :=
        lt_of_not_ge fun hge => hnone ⟨v, hge⟩
      linarith
    have hsum_pos := Finset.sum_pos hpos_all Finset.univ_nonempty
    linarith

omit [Fintype V] in
private theorem sum_offDiag_pair_symm (C : Finset V) (F : V → ℝ) :
    (∑ q ∈ (C ×ˢ C).filter (fun q => q.1 ≠ q.2), ((1 : ℝ) / 2 * (F q.1 + F q.2))) =
      ((C.card : ℝ) - 1) * (∑ u ∈ C, F u) := by
  by_cases hC0 : C.card = 0
  · have hemp : C = ∅ := Finset.card_eq_zero.mp hC0
    simp [hemp]
  · have hc_ge1 : 1 ≤ C.card := Nat.pos_of_ne_zero hC0
    have hfst : (∑ q ∈ (C ×ˢ C).filter (fun q => q.1 ≠ q.2), F q.1) =
        ((C.card : ℝ) - 1) * (∑ u ∈ C, F u) := by
      rw [Finset.sum_filter, Finset.sum_product]
      have hinner : ∀ u ∈ C,
          (∑ w ∈ C, if u ≠ w then F u else 0) = ((C.card : ℝ) - 1) * F u := by
        intro u hu
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfeq : C.filter (fun w => u ≠ w) = C.erase u := by
          ext w
          simp [Finset.mem_erase, ne_comm, and_comm]
        rw [hfeq, Finset.card_erase_of_mem hu, Nat.cast_sub hc_ge1]
        simp
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hsnd : (∑ q ∈ (C ×ˢ C).filter (fun q => q.1 ≠ q.2), F q.2) =
        ((C.card : ℝ) - 1) * (∑ u ∈ C, F u) := by
      rw [Finset.sum_filter, Finset.sum_product_right]
      have hinner : ∀ w ∈ C,
          (∑ u ∈ C, if u ≠ w then F w else 0) = ((C.card : ℝ) - 1) * F w := by
        intro w hw
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfeq : C.filter (fun u => u ≠ w) = C.erase w := by
          ext u
          simp [Finset.mem_erase, and_comm]
        rw [hfeq, Finset.card_erase_of_mem hw, Nat.cast_sub hc_ge1]
        simp
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hsplit :
        (∑ q ∈ (C ×ˢ C).filter (fun q => q.1 ≠ q.2), ((1 : ℝ) / 2 * (F q.1 + F q.2))) =
        (1 : ℝ) / 2 * ((∑ q ∈ (C ×ˢ C).filter (fun q => q.1 ≠ q.2), F q.1) +
          (∑ q ∈ (C ×ˢ C).filter (fun q => q.1 ≠ q.2), F q.2)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsplit, hfst, hsnd]
    ring

private theorem exists_good_cut_of_large_midNonedges_2063 {D : Digraph V} [DecidableRel D.Adj]
    (h3f : D.IsThreeFree) {v : V} (hc_pos : 1 ≤ (D.nonNeighbors v).card)
    (hg : (1404094 : ℝ) / 1447781 * ((D.nonNeighbors v).card : ℝ) *
            (((D.nonNeighbors v).card : ℝ) - 1) +
          (2063 : ℝ) / 437 * ((D.nonNeighbors v).card : ℝ) +
          (3313 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ) ≤ (midNonedges D v : ℝ)) :
    ∃ Y ⊆ D.nonNeighbors v,
      2500 * (crossArcs D v Y).card < 2063 * crossNonedgePairs D v Y := by
  let C := D.nonNeighbors v
  let c_nat := C.card
  have hc_real_pos : (0 : ℝ) < (c_nat : ℝ) := by
    have : 0 < c_nat := Nat.lt_of_lt_of_le Nat.zero_lt_one hc_pos
    exact_mod_cast this
  let M : ℝ := (2500 : ℝ) / 2063 * (c_nat : ℝ)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  let x : V → ℝ := fun u => (inFromOut D v u : ℝ) / M
  let y : V → ℝ := fun u => (outToIn D v u : ℝ) / M
  have hx_nn : ∀ u : V, 0 ≤ x u := fun u => div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)
  have hy_nn : ∀ u : V, 0 ≤ y u := fun u => div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)
  let p : V → ℝ := fun u => harmonicProb (x u) (y u)
  have hp_bounds : ∀ u : V, 0 ≤ p u ∧ p u ≤ 1 := fun u => harmonicProb_bounds (hx_nn u) (hy_nn u)
  have hkl_le : ∀ u ∈ C, inFromOut D v u * outToIn D v u ≤ midNonedges D v := by
    intro u _
    unfold midNonedges inFromOut outToIn
    rw [← Finset.card_product]
    refine Finset.card_le_card fun q hq => ?_
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hq
    obtain ⟨haA, hau⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbB, hub⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, hbB⟩, ?_, ?_⟩
    · intro hab
      exact h3f.not_triangle (D.mem_outNeighbors.mp haA) hab (D.mem_inNeighbors.mp hbB)
    · intro hba
      exact h3f.not_triangle hau hub hba
  suffices hE_pos :
      0 < ∑ Y ∈ C.powerset, subsetWeight C p Y *
        (2063 * (crossNonedgePairs D v Y : ℝ) - 2500 * ((crossArcs D v Y).card : ℝ)) by
    obtain ⟨Y, hYpow, hposY⟩ :=
      exists_mem_powerset_of_pos_weighted_sum (fun u _ => hp_bounds u) hE_pos
    refine ⟨Y, Finset.mem_powerset.mp hYpow, ?_⟩
    have hnat : ((2500 * (crossArcs D v Y).card : ℕ) : ℝ) <
        ((2063 * crossNonedgePairs D v Y : ℕ) : ℝ) := by
      push_cast; linarith
    exact Nat.cast_lt.mp hnat
  rw [expected_2063_rho_sub_2500_tau h3f v p]
  by_cases hc1 : c_nat = 1
  · obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hc1
    have hC_eq : C = {w₀} := hw₀
    have hg_c1 : (2063 : ℝ) / 437 ≤ (midNonedges D v : ℝ) := by
      have ht_nn : (0 : ℝ) ≤ (nonNeighborsArcs D v : ℝ) := Nat.cast_nonneg _
      have hc1_r : ((D.nonNeighbors v).card : ℝ) = 1 := by exact_mod_cast hc1
      rw [hc1_r] at hg
      linarith
    have hPn_emp :
        ((C ×ˢ C).filter (fun q => q.1 ≠ q.2 ∧ ¬ D.Adj q.1 q.2 ∧ ¬ D.Adj q.2 q.1)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq hcond
      rw [hC_eq, Finset.singleton_product_singleton, Finset.mem_singleton] at hq
      subst hq
      exact hcond.1 rfl
    have hPf_emp : ((C ×ˢ C).filter (fun q => D.Adj q.1 q.2)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq hadj
      rw [hC_eq, Finset.singleton_product_singleton, Finset.mem_singleton] at hq
      subst hq
      exact D.loopless w₀ hadj
    have hw₀_mem : w₀ ∈ C := by rw [hC_eq]; exact Finset.mem_singleton_self w₀
    let H₀ : ℝ := p w₀ * (inFromOut D v w₀ : ℝ) + (1 - p w₀) * (outToIn D v w₀ : ℝ)
    have hH₀_sq : H₀ ^ 2 ≤ (midNonedges D v : ℝ) := by
      have hbal_xy := harmonicProb_balance (hx_nn w₀) (hy_nn w₀)
      have hk_eq : (inFromOut D v w₀ : ℝ) = M * x w₀ := by dsimp [x]; field_simp
      have hl_eq : (outToIn D v w₀ : ℝ) = M * y w₀ := by dsimp [y]; field_simp
      have hbal_kl : p w₀ * (inFromOut D v w₀ : ℝ) = (1 - p w₀) * (outToIn D v w₀ : ℝ) := by
        dsimp [p]; rw [hk_eq, hl_eq]
        calc harmonicProb (x w₀) (y w₀) * (M * x w₀)
            = M * (harmonicProb (x w₀) (y w₀) * x w₀) := by ring
          _ = M * ((1 - harmonicProb (x w₀) (y w₀)) * y w₀) := by rw [hbal_xy]
          _ = (1 - harmonicProb (x w₀) (y w₀)) * (M * y w₀) := by ring
      obtain ⟨hp0, hp1⟩ := hp_bounds w₀
      have hq0 : 0 ≤ 1 - p w₀ := by linarith
      have hid : (inFromOut D v w₀ : ℝ) * (outToIn D v w₀ : ℝ) - H₀ ^ 2 =
          p w₀ * (1 - p w₀) * ((inFromOut D v w₀ : ℝ) - (outToIn D v w₀ : ℝ)) ^ 2 -
          ((inFromOut D v w₀ : ℝ) - (outToIn D v w₀ : ℝ)) *
            (p w₀ * (inFromOut D v w₀ : ℝ) - (1 - p w₀) * (outToIn D v w₀ : ℝ)) := by
        dsimp [H₀]; ring
      have hzero : p w₀ * (inFromOut D v w₀ : ℝ) - (1 - p w₀) * (outToIn D v w₀ : ℝ) = 0 := by
        linarith
      rw [hzero] at hid
      have hsq_nn : 0 ≤ p w₀ * (1 - p w₀) *
          ((inFromOut D v w₀ : ℝ) - (outToIn D v w₀ : ℝ)) ^ 2 := by positivity
      have hkl_r : (inFromOut D v w₀ : ℝ) * (outToIn D v w₀ : ℝ) ≤ (midNonedges D v : ℝ) := by
        exact_mod_cast hkl_le w₀ hw₀_mem
      linarith
    have hstrict := harmonic_c_one_strict hg_c1 hH₀_sq
    obtain ⟨hp0, hp1⟩ := hp_bounds w₀
    have hq0 : 0 ≤ 1 - p w₀ := by linarith
    have hnonAdj_nn : 0 ≤ p w₀ * (nonAdjOut D v w₀ : ℝ) + (1 - p w₀) * (nonAdjIn D v w₀ : ℝ) := by
      positivity
    change ((D.nonNeighbors v ×ˢ D.nonNeighbors v).filter
      (fun q => q.1 ≠ q.2 ∧ ¬ D.Adj q.1 q.2 ∧ ¬ D.Adj q.2 q.1)) = ∅ at hPn_emp
    change ((D.nonNeighbors v ×ˢ D.nonNeighbors v).filter (fun q => D.Adj q.1 q.2)) = ∅ at hPf_emp
    change D.nonNeighbors v = {w₀} at hC_eq
    rw [hPn_emp, hPf_emp, hC_eq]
    simp only [Finset.sum_empty, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one]
    dsimp [H₀] at hstrict
    linarith
  · have hc2 : 2 ≤ c_nat := by
      have hge1 : 1 ≤ c_nat := hc_pos
      omega
    have hc1_pos : (0 : ℝ) < (c_nat : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (c_nat : ℝ) := by exact_mod_cast hc2
      linarith
    let P_neq : Finset (V × V) := (C ×ˢ C).filter fun q => q.1 ≠ q.2
    let P_f : Finset (V × V) := (C ×ˢ C).filter fun q => D.Adj q.1 q.2
    let P_b : Finset (V × V) := (C ×ˢ C).filter fun q => D.Adj q.2 q.1
    let P_n : Finset (V × V) :=
      (C ×ˢ C).filter fun q => q.1 ≠ q.2 ∧ ¬ D.Adj q.1 q.2 ∧ ¬ D.Adj q.2 q.1
    let F : V → ℝ := fun u => harmonicVertexSurplus (x u) (y u)
    have hF_nn : ∀ u : V, 0 ≤ F u := fun u => harmonicVertexSurplus_nonneg (hx_nn u) (hy_nn u)
    -- 1. C₃-exclusion sum over forward arcs P_f
    have hc3_sum :
        2500 * (∑ q ∈ P_f, ((1 - p q.1) * max 0 (y q.2 - y q.1) + p q.2 * max 0 (x q.1 - x q.2))) ≤
        2063 * (∑ u ∈ C, (p u * (nonAdjOut D v u : ℝ) + (1 - p u) * (nonAdjIn D v u : ℝ))) := by
      have hpt1 : ∀ q ∈ P_f,
          (1 - p q.1) * max 0 (y q.2 - y q.1) ≤ (1 - p q.1) * ((nonAdjIn D v q.1 : ℝ) / M) := by
        intro q hq
        obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1, _⟩ := Finset.mem_product.mp hprod
        obtain ⟨_, hp1⟩ := hp_bounds q.1
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply max_le (div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos))
        have hnat := c3_exclusion_outToIn_le (v := v) h3f hadj
        have hreal : (outToIn D v q.2 : ℝ) - (outToIn D v q.1 : ℝ) ≤ (nonAdjIn D v q.1 : ℝ) := by
          have hc : (outToIn D v q.2 : ℝ) ≤ (outToIn D v q.1 : ℝ) + (nonAdjIn D v q.1 : ℝ) := by
            exact_mod_cast hnat
          linarith
        dsimp [y]
        rw [← sub_div]
        exact div_le_div_of_nonneg_right hreal (le_of_lt hM_pos)
      have hpt2 : ∀ q ∈ P_f,
          p q.2 * max 0 (x q.1 - x q.2) ≤ p q.2 * ((nonAdjOut D v q.2 : ℝ) / M) := by
        intro q hq
        obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hq
        obtain ⟨_, hq2⟩ := Finset.mem_product.mp hprod
        obtain ⟨hp0, _⟩ := hp_bounds q.2
        apply mul_le_mul_of_nonneg_left _ hp0
        apply max_le (div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos))
        have hnat := c3_exclusion_inFromOut_le (v := v) h3f hadj
        have hreal : (inFromOut D v q.1 : ℝ) - (inFromOut D v q.2 : ℝ) ≤ (nonAdjOut D v q.2 : ℝ) := by
          have hc : (inFromOut D v q.1 : ℝ) ≤ (inFromOut D v q.2 : ℝ) + (nonAdjOut D v q.2 : ℝ) := by
            exact_mod_cast hnat
          linarith
        dsimp [x]
        rw [← sub_div]
        exact div_le_div_of_nonneg_right hreal (le_of_lt hM_pos)
      have hdeg_out : ∀ u ∈ C, ((C.filter (fun w => D.Adj u w)).card : ℝ) ≤ (c_nat : ℝ) - 1 := by
        intro u hu
        have hsub : C.filter (fun w => D.Adj u w) ⊆ C.erase u := by
          intro w hw
          obtain ⟨hwC, hadj⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_erase.mpr ⟨fun heq => D.loopless u (heq ▸ hadj), hwC⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hu] at hle
        have hcast : ((C.filter (fun w => D.Adj u w)).card : ℝ) ≤ ((C.card - 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hle
        rw [Nat.cast_sub hc_pos, Nat.cast_one] at hcast
        exact hcast
      have hdeg_in : ∀ w ∈ C, ((C.filter (fun u => D.Adj u w)).card : ℝ) ≤ (c_nat : ℝ) - 1 := by
        intro w hw
        have hsub : C.filter (fun u => D.Adj u w) ⊆ C.erase w := by
          intro u hu
          obtain ⟨huC, hadj⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_erase.mpr ⟨fun heq => D.loopless w (heq ▸ hadj), huC⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hw] at hle
        have hcast : ((C.filter (fun u => D.Adj u w)).card : ℝ) ≤ ((C.card - 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hle
        rw [Nat.cast_sub hc_pos, Nat.cast_one] at hcast
        exact hcast
      have hsum1 :
          (∑ q ∈ P_f, (1 - p q.1) * ((nonAdjIn D v q.1 : ℝ) / M)) ≤
            (((c_nat : ℝ) - 1) / M) * (∑ u ∈ C, (1 - p u) * (nonAdjIn D v u : ℝ)) := by
        dsimp [P_f]
        rw [Finset.sum_filter, Finset.sum_product]
        have hstep : ∀ u ∈ C,
            (∑ w ∈ C, if D.Adj u w then (1 - p u) * ((nonAdjIn D v u : ℝ) / M) else 0) ≤
              (((c_nat : ℝ) - 1) / M) * ((1 - p u) * (nonAdjIn D v u : ℝ)) := by
          intro u hu
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          obtain ⟨_, hp1⟩ := hp_bounds u
          have hterm_nn : 0 ≤ (1 - p u) * ((nonAdjIn D v u : ℝ) / M) :=
            mul_nonneg (by linarith) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos))
          calc ((C.filter (fun w => D.Adj u w)).card : ℝ) * ((1 - p u) * ((nonAdjIn D v u : ℝ) / M))
              ≤ ((c_nat : ℝ) - 1) * ((1 - p u) * ((nonAdjIn D v u : ℝ) / M)) :=
                mul_le_mul_of_nonneg_right (hdeg_out u hu) hterm_nn
            _ = (((c_nat : ℝ) - 1) / M) * ((1 - p u) * (nonAdjIn D v u : ℝ)) := by ring
        calc (∑ u ∈ C, ∑ w ∈ C, if D.Adj u w then (1 - p u) * ((nonAdjIn D v u : ℝ) / M) else 0)
            ≤ ∑ u ∈ C, (((c_nat : ℝ) - 1) / M) * ((1 - p u) * (nonAdjIn D v u : ℝ)) :=
              Finset.sum_le_sum hstep
          _ = (((c_nat : ℝ) - 1) / M) * (∑ u ∈ C, (1 - p u) * (nonAdjIn D v u : ℝ)) := by
              rw [← Finset.mul_sum]
      have hsum2 :
          (∑ q ∈ P_f, p q.2 * ((nonAdjOut D v q.2 : ℝ) / M)) ≤
            (((c_nat : ℝ) - 1) / M) * (∑ w ∈ C, p w * (nonAdjOut D v w : ℝ)) := by
        dsimp [P_f]
        rw [Finset.sum_filter, Finset.sum_product_right]
        have hstep : ∀ w ∈ C,
            (∑ u ∈ C, if D.Adj u w then p w * ((nonAdjOut D v w : ℝ) / M) else 0) ≤
              (((c_nat : ℝ) - 1) / M) * (p w * (nonAdjOut D v w : ℝ)) := by
          intro w hw
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          obtain ⟨hp0, _⟩ := hp_bounds w
          have hterm_nn : 0 ≤ p w * ((nonAdjOut D v w : ℝ) / M) :=
            mul_nonneg hp0 (div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos))
          calc ((C.filter (fun u => D.Adj u w)).card : ℝ) * (p w * ((nonAdjOut D v w : ℝ) / M))
              ≤ ((c_nat : ℝ) - 1) * (p w * ((nonAdjOut D v w : ℝ) / M)) :=
                mul_le_mul_of_nonneg_right (hdeg_in w hw) hterm_nn
            _ = (((c_nat : ℝ) - 1) / M) * (p w * (nonAdjOut D v w : ℝ)) := by ring
        calc (∑ w ∈ C, ∑ u ∈ C, if D.Adj u w then p w * ((nonAdjOut D v w : ℝ) / M) else 0)
            ≤ ∑ w ∈ C, (((c_nat : ℝ) - 1) / M) * (p w * (nonAdjOut D v w : ℝ)) :=
              Finset.sum_le_sum hstep
          _ = (((c_nat : ℝ) - 1) / M) * (∑ w ∈ C, p w * (nonAdjOut D v w : ℝ)) := by
              rw [← Finset.mul_sum]
      have hcomb_pt :
          (∑ q ∈ P_f, ((1 - p q.1) * max 0 (y q.2 - y q.1) + p q.2 * max 0 (x q.1 - x q.2))) ≤
          (((c_nat : ℝ) - 1) / M) *
            (∑ u ∈ C, (p u * (nonAdjOut D v u : ℝ) + (1 - p u) * (nonAdjIn D v u : ℝ))) := by
        calc (∑ q ∈ P_f, ((1 - p q.1) * max 0 (y q.2 - y q.1) + p q.2 * max 0 (x q.1 - x q.2)))
            = (∑ q ∈ P_f, (1 - p q.1) * max 0 (y q.2 - y q.1)) +
              (∑ q ∈ P_f, p q.2 * max 0 (x q.1 - x q.2)) := Finset.sum_add_distrib
          _ ≤ (∑ q ∈ P_f, (1 - p q.1) * ((nonAdjIn D v q.1 : ℝ) / M)) +
              (∑ q ∈ P_f, p q.2 * ((nonAdjOut D v q.2 : ℝ) / M)) :=
                add_le_add (Finset.sum_le_sum hpt1) (Finset.sum_le_sum hpt2)
          _ ≤ (((c_nat : ℝ) - 1) / M) * (∑ u ∈ C, (1 - p u) * (nonAdjIn D v u : ℝ)) +
              (((c_nat : ℝ) - 1) / M) * (∑ u ∈ C, p u * (nonAdjOut D v u : ℝ)) :=
                add_le_add hsum1 hsum2
          _ = (((c_nat : ℝ) - 1) / M) *
              (∑ u ∈ C, (p u * (nonAdjOut D v u : ℝ) + (1 - p u) * (nonAdjIn D v u : ℝ))) := by
                rw [← mul_add, ← Finset.sum_add_distrib]
                exact congrArg (((c_nat : ℝ) - 1) / M * ·) (Finset.sum_congr rfl fun _ _ => by ring)
      have hS_nn : 0 ≤ ∑ u ∈ C,
          (p u * (nonAdjOut D v u : ℝ) + (1 - p u) * (nonAdjIn D v u : ℝ)) := by
        refine Finset.sum_nonneg fun u _ => ?_
        obtain ⟨hp0, hp1⟩ := hp_bounds u
        have hq0 : 0 ≤ 1 - p u := by linarith
        positivity
      have hratio : 2500 * (((c_nat : ℝ) - 1) / M) ≤ 2063 := by
        dsimp [M]
        have hcnz : (c_nat : ℝ) ≠ 0 := ne_of_gt hc_real_pos
        have h1 : 2500 * (((c_nat : ℝ) - 1) / ((2500 : ℝ) / 2063 * (c_nat : ℝ))) =
            2063 * (((c_nat : ℝ) - 1) / (c_nat : ℝ)) := by field_simp
        rw [h1]
        have hdiv_le : ((c_nat : ℝ) - 1) / (c_nat : ℝ) ≤ 1 := by
          rw [div_le_one hc_real_pos]; linarith
        linarith
      calc 2500 * (∑ q ∈ P_f, ((1 - p q.1) * max 0 (y q.2 - y q.1) + p q.2 * max 0 (x q.1 - x q.2)))
          ≤ 2500 * ((((c_nat : ℝ) - 1) / M) *
              (∑ u ∈ C, (p u * (nonAdjOut D v u : ℝ) + (1 - p u) * (nonAdjIn D v u : ℝ)))) :=
            mul_le_mul_of_nonneg_left hcomb_pt (by norm_num)
        _ = (2500 * (((c_nat : ℝ) - 1) / M)) *
              (∑ u ∈ C, (p u * (nonAdjOut D v u : ℝ) + (1 - p u) * (nonAdjIn D v u : ℝ))) := by ring
        _ ≤ 2063 *
              (∑ u ∈ C, (p u * (nonAdjOut D v u : ℝ) + (1 - p u) * (nonAdjIn D v u : ℝ))) :=
            mul_le_mul_of_nonneg_right hratio hS_nn
    -- 2. Partition of P_neq = P_n ⊔ P_f ⊔ P_b and Prod.swap identities
    have hd_fb : Disjoint P_f P_b := Finset.disjoint_left.mpr fun q hf hb =>
      h3f.not_adj_symm (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hb).2
    have hd_n_fb : Disjoint P_n (P_f ∪ P_b) := Finset.disjoint_left.mpr fun q hn hfb => by
      obtain ⟨_, hn1, hn2⟩ := (Finset.mem_filter.mp hn).2
      rcases Finset.mem_union.mp hfb with hf | hb
      · exact hn1 (Finset.mem_filter.mp hf).2
      · exact hn2 (Finset.mem_filter.mp hb).2
    have hunion_neq : P_n ∪ (P_f ∪ P_b) = P_neq := by
      ext q
      simp only [P_n, P_f, P_b, P_neq, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hq, hne, _, _⟩ | (⟨hq, hadj⟩ | ⟨hq, hadj⟩))
        · exact ⟨hq, hne⟩
        · exact ⟨hq, fun heq => D.loopless q.1 (heq ▸ hadj)⟩
        · exact ⟨hq, fun heq => D.loopless q.2 (heq ▸ hadj)⟩
      · rintro ⟨hq, hne⟩
        by_cases h12 : D.Adj q.1 q.2
        · exact Or.inr (Or.inl ⟨hq, h12⟩)
        · by_cases h21 : D.Adj q.2 q.1
          · exact Or.inr (Or.inr ⟨hq, h21⟩)
          · exact Or.inl ⟨hq, hne, h12, h21⟩
    have hswap_fb :
        (∑ q ∈ P_b, ((1 : ℝ) / 2 * (F q.1 + F q.2))) =
        (∑ q ∈ P_f, ((1 : ℝ) / 2 * (F q.1 + F q.2))) := by
      refine Finset.sum_bij (fun q _ => q.swap) ?_ ?_ ?_ ?_
      · intro q hq
        obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hprod
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, hadj⟩
      · intro q₁ _ q₂ _ heq
        rcases q₁ with ⟨a₁, b₁⟩; rcases q₂ with ⟨a₂, b₂⟩
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
        exact Prod.ext heq.2 heq.1
      · intro q hq
        obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hprod
        exact ⟨q.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, hadj⟩,
          Prod.swap_swap q⟩
      · intro q _; dsimp [Prod.swap]; ring
    have hF_split :
        (∑ q ∈ P_n, ((1 : ℝ) / 2 * (F q.1 + F q.2))) + (∑ q ∈ P_f, (F q.1 + F q.2)) =
        ((c_nat : ℝ) - 1) * (∑ u ∈ C, F u) := by
      have htot := sum_offDiag_pair_symm C F
      change (∑ q ∈ P_neq, ((1 : ℝ) / 2 * (F q.1 + F q.2))) =
        ((c_nat : ℝ) - 1) * (∑ u ∈ C, F u) at htot
      rw [← hunion_neq, Finset.sum_union hd_n_fb, Finset.sum_union hd_fb, hswap_fb] at htot
      have hdouble :
          (∑ q ∈ P_f, ((1 : ℝ) / 2 * (F q.1 + F q.2))) +
          (∑ q ∈ P_f, ((1 : ℝ) / 2 * (F q.1 + F q.2))) =
          ∑ q ∈ P_f, (F q.1 + F q.2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have hswap_Pn :
        (∑ q ∈ P_n, (1 - p q.1) * p q.2) =
        (∑ q ∈ P_n, ((1 : ℝ) / 2 * ((1 - p q.1) * p q.2 + p q.1 * (1 - p q.2)))) := by
      have hrev : (∑ q ∈ P_n, (1 - p q.1) * p q.2) = (∑ q ∈ P_n, p q.1 * (1 - p q.2)) := by
        refine Finset.sum_bij (fun q _ => q.swap) ?_ ?_ ?_ ?_
        · intro q hq
          obtain ⟨hprod, hne, h12, h21⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hprod
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, Ne.symm hne, h21, h12⟩
        · intro q₁ _ q₂ _ heq
          rcases q₁ with ⟨a₁, b₁⟩; rcases q₂ with ⟨a₂, b₂⟩
          simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
          exact Prod.ext heq.2 heq.1
        · intro q hq
          obtain ⟨hprod, hne, h12, h21⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hprod
          exact ⟨q.swap,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, Ne.symm hne, h21, h12⟩,
            Prod.swap_swap q⟩
        · intro q _; dsimp [Prod.swap]; ring
      have h2 :
          (∑ q ∈ P_n, ((1 : ℝ) / 2 * ((1 - p q.1) * p q.2 + p q.1 * (1 - p q.2)))) =
          (1 : ℝ) / 2 * ((∑ q ∈ P_n, (1 - p q.1) * p q.2) + (∑ q ∈ P_n, p q.1 * (1 - p q.2))) := by
        rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
      linarith
    -- 3. Vertex surplus lower bound from (2063 / 2) * g_v - 2500 * ∑ (p k + q l)
    have hvertex_lb :
        (2500 : ℝ) * ((∑ q ∈ P_n, ((1 : ℝ) / 2 * (F q.1 + F q.2))) + (∑ q ∈ P_f, (F q.1 + F q.2))) -
        ((6250000 : ℝ) / 4126) * ((c_nat : ℝ) ^ 2) ≤
        ((2063 : ℝ) / 2) * (midNonedges D v : ℝ) -
        2500 * (∑ u ∈ C, (p u * (inFromOut D v u : ℝ) + (1 - p u) * (outToIn D v u : ℝ))) := by
      have hsum_xy : (∑ u ∈ C, x u * y u) ≤ ((c_nat : ℝ) * (midNonedges D v : ℝ)) / (M ^ 2) := by
        have hsum_kl : (∑ u ∈ C, ((inFromOut D v u : ℝ) * (outToIn D v u : ℝ))) ≤
            (c_nat : ℝ) * (midNonedges D v : ℝ) := by
          calc (∑ u ∈ C, ((inFromOut D v u : ℝ) * (outToIn D v u : ℝ)))
              ≤ ∑ _u ∈ C, (midNonedges D v : ℝ) :=
                Finset.sum_le_sum fun u hu => by exact_mod_cast hkl_le u hu
            _ = (c_nat : ℝ) * (midNonedges D v : ℝ) := by simp [c_nat]
        have hmul_xy : M ^ 2 * (∑ u ∈ C, x u * y u) =
            ∑ u ∈ C, ((inFromOut D v u : ℝ) * (outToIn D v u : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by dsimp [x, y]; field_simp
        rw [le_div_iff₀ (sq_pos_of_pos hM_pos)]
        linarith
      have hlin_xy :
          (∑ u ∈ C, (p u * (inFromOut D v u : ℝ) + (1 - p u) * (outToIn D v u : ℝ))) =
          M * (∑ u ∈ C, (p u * x u + (1 - p u) * y u)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by
          have hk_eq : (inFromOut D v u : ℝ) = M * x u := by dsimp [x]; field_simp
          have hl_eq : (outToIn D v u : ℝ) = M * y u := by dsimp [y]; field_simp
          rw [hk_eq, hl_eq]; ring
      have hF_sum_eq :
          (∑ u ∈ C, F u) =
          (1 : ℝ) / 2 * (∑ u ∈ C, x u * y u) -
          (∑ u ∈ C, (p u * x u + (1 - p u) * y u)) +
          (1 : ℝ) / 2 * (c_nat : ℝ) := by
        have h1 : (∑ u ∈ C, F u) =
            ∑ u ∈ C, ((1 : ℝ) / 2 * (x u * y u) - (p u * x u + (1 - p u) * y u) + (1 : ℝ) / 2) :=
          Finset.sum_congr rfl fun u _ => by dsimp [F, harmonicVertexSurplus, p]; ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [c_nat]; ring
      have hF_sum_nn : 0 ≤ ∑ u ∈ C, F u := Finset.sum_nonneg fun u _ => hF_nn u
      have hF_scale :
          (2500 : ℝ) * (((c_nat : ℝ) - 1) * (∑ u ∈ C, F u)) ≤
          ((6250000 : ℝ) / 2063 * (c_nat : ℝ)) * (∑ u ∈ C, F u) := by
        have hcoef : (2500 : ℝ) * ((c_nat : ℝ) - 1) ≤ (6250000 : ℝ) / 2063 * (c_nat : ℝ) := by
          linarith
        calc (2500 : ℝ) * (((c_nat : ℝ) - 1) * (∑ u ∈ C, F u))
            = ((2500 : ℝ) * ((c_nat : ℝ) - 1)) * (∑ u ∈ C, F u) := by ring
          _ ≤ ((6250000 : ℝ) / 2063 * (c_nat : ℝ)) * (∑ u ∈ C, F u) :=
              mul_le_mul_of_nonneg_right hcoef hF_sum_nn
      have hxy_g :
          ((6250000 : ℝ) / 4126 * (c_nat : ℝ)) * (∑ u ∈ C, x u * y u) ≤
          ((2063 : ℝ) / 2) * (midNonedges D v : ℝ) := by
        have hpos_c : 0 ≤ (6250000 : ℝ) / 4126 * (c_nat : ℝ) := by positivity
        calc ((6250000 : ℝ) / 4126 * (c_nat : ℝ)) * (∑ u ∈ C, x u * y u)
            ≤ ((6250000 : ℝ) / 4126 * (c_nat : ℝ)) *
                (((c_nat : ℝ) * (midNonedges D v : ℝ)) / (M ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum_xy hpos_c
          _ = ((2063 : ℝ) / 2) * (midNonedges D v : ℝ) := by
              dsimp [M]
              have hcnz : (c_nat : ℝ) ≠ 0 := ne_of_gt hc_real_pos
              field_simp; ring
      rw [hF_split, hlin_xy]
      have hexp_rhs :
          ((6250000 : ℝ) / 2063 * (c_nat : ℝ)) *
            ((1 : ℝ) / 2 * (∑ u ∈ C, x u * y u) -
             (∑ u ∈ C, (p u * x u + (1 - p u) * y u)) +
             (1 : ℝ) / 2 * (c_nat : ℝ)) =
          ((6250000 : ℝ) / 4126 * (c_nat : ℝ)) * (∑ u ∈ C, x u * y u) -
          2500 * (M * (∑ u ∈ C, (p u * x u + (1 - p u) * y u))) +
          ((6250000 : ℝ) / 4126) * ((c_nat : ℝ) ^ 2) := by
        dsimp [M]; ring
      rw [hF_sum_eq]
      rw [hF_sum_eq, hexp_rhs] at hF_scale
      linarith
    -- 4. Sum nonedge kernel over P_n and arc kernel over P_f
    have hPn_card := card_nonedges_in_nonNeighbors h3f v
    change (P_n.card : ℝ) = (c_nat : ℝ) * ((c_nat : ℝ) - 1) - 2 * (nonNeighborsArcs D v : ℝ) at hPn_card
    have hPn_card_nn : 0 ≤ (c_nat : ℝ) * ((c_nat : ℝ) - 1) - 2 * (nonNeighborsArcs D v : ℝ) := by
      rw [← hPn_card]; exact Nat.cast_nonneg _
    have hPf_card : (P_f.card : ℝ) = (nonNeighborsArcs D v : ℝ) := rfl
    have hPn_sum :
        0 ≤ (2500 : ℝ) * (∑ q ∈ P_n, ((1 : ℝ) / 2 * (F q.1 + F q.2))) +
            2063 * (∑ q ∈ P_n, (1 - p q.1) * p q.2) -
            (2063 : ℝ) / 4 * ((c_nat : ℝ) * ((c_nat : ℝ) - 1) - 2 * (nonNeighborsArcs D v : ℝ)) := by
      have h0 : 0 ≤ ∑ q ∈ P_n,
          ((2500 : ℝ) / 2 * (F q.1 + F q.2) +
           (2063 : ℝ) / 2 * ((1 - p q.1) * p q.2 + p q.1 * (1 - p q.2) - (1 : ℝ) / 2)) :=
        Finset.sum_nonneg fun q _ =>
          harmonic_nonedge_kernel_nonneg (hx_nn q.1) (hy_nn q.1) (hx_nn q.2) (hy_nn q.2)
      have hrew :
          (∑ q ∈ P_n,
            ((2500 : ℝ) / 2 * (F q.1 + F q.2) +
             (2063 : ℝ) / 2 * ((1 - p q.1) * p q.2 + p q.1 * (1 - p q.2) - (1 : ℝ) / 2))) =
          (2500 : ℝ) * (∑ q ∈ P_n, ((1 : ℝ) / 2 * (F q.1 + F q.2))) +
          2063 * (∑ q ∈ P_n, ((1 : ℝ) / 2 * ((1 - p q.1) * p q.2 + p q.1 * (1 - p q.2)))) -
          (2063 : ℝ) / 4 * (P_n.card : ℝ) := by
        have hstep :
            (∑ q ∈ P_n,
              ((2500 : ℝ) / 2 * (F q.1 + F q.2) +
               (2063 : ℝ) / 2 * ((1 - p q.1) * p q.2 + p q.1 * (1 - p q.2) - (1 : ℝ) / 2))) =
            (∑ q ∈ P_n, 2500 * ((1 : ℝ) / 2 * (F q.1 + F q.2))) +
            (∑ q ∈ P_n, 2063 * ((1 : ℝ) / 2 * ((1 - p q.1) * p q.2 + p q.1 * (1 - p q.2)))) -
            (∑ _q ∈ P_n, ((2063 : ℝ) / 4)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring
        have hm1 : (∑ q ∈ P_n, 2500 * ((1 : ℝ) / 2 * (F q.1 + F q.2))) =
            (2500 : ℝ) * (∑ q ∈ P_n, ((1 : ℝ) / 2 * (F q.1 + F q.2))) := (Finset.mul_sum _ _ _).symm
        have hm2 : (∑ q ∈ P_n, 2063 * ((1 : ℝ) / 2 * ((1 - p q.1) * p q.2 + p q.1 * (1 - p q.2)))) =
            2063 * (∑ q ∈ P_n, ((1 : ℝ) / 2 * ((1 - p q.1) * p q.2 + p q.1 * (1 - p q.2)))) :=
          (Finset.mul_sum _ _ _).symm
        rw [hstep, hm1, hm2, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hrew, ← hswap_Pn, hPn_card] at h0
      exact h0
    have hPf_sum :
        0 ≤ 2500 * (∑ q ∈ P_f, (F q.1 + F q.2)) +
            (1255 : ℝ) / 2 * (nonNeighborsArcs D v : ℝ) -
            2500 * (∑ q ∈ P_f, (1 - p q.1) * p q.2) +
            2500 * (∑ q ∈ P_f, ((1 - p q.1) * max 0 (y q.2 - y q.1) + p q.2 * max 0 (x q.1 - x q.2))) := by
      have h0 : 0 ≤ ∑ q ∈ P_f,
          (2500 * (F q.1 + F q.2 + (251 : ℝ) / 1000 - (1 - p q.1) * p q.2 +
            ((1 - p q.1) * max 0 (y q.2 - y q.1) + p q.2 * max 0 (x q.1 - x q.2)))) :=
        Finset.sum_nonneg fun q _ => by
          have hk := harmonic_arc_kernel_nonneg (hx_nn q.1) (hy_nn q.1) (hx_nn q.2) (hy_nn q.2)
          dsimp [F, p]
          linarith
      have hrew :
          (∑ q ∈ P_f,
            (2500 * (F q.1 + F q.2 + (251 : ℝ) / 1000 - (1 - p q.1) * p q.2 +
              ((1 - p q.1) * max 0 (y q.2 - y q.1) + p q.2 * max 0 (x q.1 - x q.2))))) =
          2500 * (∑ q ∈ P_f, (F q.1 + F q.2)) +
          (1255 : ℝ) / 2 * (P_f.card : ℝ) -
          2500 * (∑ q ∈ P_f, (1 - p q.1) * p q.2) +
          2500 * (∑ q ∈ P_f, ((1 - p q.1) * max 0 (y q.2 - y q.1) + p q.2 * max 0 (x q.1 - x q.2))) := by
        have hstep :
            (∑ q ∈ P_f,
              (2500 * (F q.1 + F q.2 + (251 : ℝ) / 1000 - (1 - p q.1) * p q.2 +
                ((1 - p q.1) * max 0 (y q.2 - y q.1) + p q.2 * max 0 (x q.1 - x q.2))))) =
            ((∑ q ∈ P_f, 2500 * (F q.1 + F q.2)) + (∑ _q ∈ P_f, ((1255 : ℝ) / 2)) -
             (∑ q ∈ P_f, 2500 * ((1 - p q.1) * p q.2))) +
            (∑ q ∈ P_f, 2500 * ((1 - p q.1) * max 0 (y q.2 - y q.1) + p q.2 * max 0 (x q.1 - x q.2))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring
        have hm1 : (∑ q ∈ P_f, 2500 * (F q.1 + F q.2)) = 2500 * (∑ q ∈ P_f, (F q.1 + F q.2)) :=
          (Finset.mul_sum _ _ _).symm
        have hm2 : (∑ q ∈ P_f, 2500 * ((1 - p q.1) * p q.2)) =
            2500 * (∑ q ∈ P_f, (1 - p q.1) * p q.2) := (Finset.mul_sum _ _ _).symm
        have hm3 : (∑ q ∈ P_f, 2500 * ((1 - p q.1) * max 0 (y q.2 - y q.1) + p q.2 * max 0 (x q.1 - x q.2))) =
            2500 * (∑ q ∈ P_f, ((1 - p q.1) * max 0 (y q.2 - y q.1) + p q.2 * max 0 (x q.1 - x q.2))) :=
          (Finset.mul_sum _ _ _).symm
        rw [hstep, hm1, hm2, hm3, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hrew, hPf_card] at h0
      exact h0
    -- 5. Combine with first half of Step-1 lower bound (2063 / 2) * g_v
    have hg_half :
        (2063 : ℝ) / 2 *
          ((1404094 : ℝ) / 1447781 * (c_nat : ℝ) * ((c_nat : ℝ) - 1) +
           (2063 : ℝ) / 437 * (c_nat : ℝ) +
           (3313 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ)) ≤
        ((2063 : ℝ) / 2) * (midNonedges D v : ℝ) := by
      change (1404094 : ℝ) / 1447781 * (c_nat : ℝ) * ((c_nat : ℝ) - 1) +
          (2063 : ℝ) / 437 * (c_nat : ℝ) +
          (3313 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ) ≤ (midNonedges D v : ℝ) at hg
      linarith
    have hcc1_pos : 0 < (c_nat : ℝ) * ((c_nat : ℝ) - 1) := mul_pos hc_real_pos hc1_pos
    have hconst_pos :
        0 < 2063 * (c_nat : ℝ) +
            (2063 : ℝ) / 2 *
              ((1404094 : ℝ) / 1447781 * (c_nat : ℝ) * ((c_nat : ℝ) - 1) +
               (2063 : ℝ) / 437 * (c_nat : ℝ) +
               (3313 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ)) -
            ((6250000 : ℝ) / 4126) * ((c_nat : ℝ) ^ 2) +
            (2063 : ℝ) / 4 * ((c_nat : ℝ) * ((c_nat : ℝ) - 1) - 2 * (nonNeighborsArcs D v : ℝ)) -
            (1255 : ℝ) / 2 * (nonNeighborsArcs D v : ℝ) := by
      have hid :
          2063 * (c_nat : ℝ) +
            (2063 : ℝ) / 2 *
              ((1404094 : ℝ) / 1447781 * (c_nat : ℝ) * ((c_nat : ℝ) - 1) +
               (2063 : ℝ) / 437 * (c_nat : ℝ) +
               (3313 : ℝ) / 2063 * (nonNeighborsArcs D v : ℝ)) -
            ((6250000 : ℝ) / 4126) * ((c_nat : ℝ) ^ 2) +
            (2063 : ℝ) / 4 * ((c_nat : ℝ) * ((c_nat : ℝ) - 1) - 2 * (nonNeighborsArcs D v : ℝ)) -
            (1255 : ℝ) / 2 * (nonNeighborsArcs D v : ℝ) =
          (9768530953 : ℝ) / 1803062 * (c_nat : ℝ) +
          (537883973 : ℝ) / 5973544406 * ((c_nat : ℝ) * ((c_nat : ℝ) - 1)) +
          (5 : ℝ) / 4 * ((c_nat : ℝ) * ((c_nat : ℝ) - 1) - 2 * (nonNeighborsArcs D v : ℝ)) := by
        ring
      rw [hid]
      positivity
    change 0 < 2063 * (c_nat : ℝ) + 2063 * (midNonedges D v : ℝ) +
      2063 * (∑ u ∈ C, (p u * (nonAdjOut D v u : ℝ) + (1 - p u) * (nonAdjIn D v u : ℝ))) +
      2063 * (∑ q ∈ P_n, (1 - p q.1) * p q.2) -
      2500 * (∑ u ∈ C, (p u * (inFromOut D v u : ℝ) + (1 - p u) * (outToIn D v u : ℝ))) -
      2500 * (∑ q ∈ P_f, (1 - p q.1) * p q.2)
    linarith

/-- **Harmonic Feedback Arc Theorem in Ordered-Nonedge Form** (`5000 |X| ≤ 2063 · orderedNonedges(D)`):
every finite `3`-free digraph `D` admits an arc set `X` making `D \ X` acyclic with
`5000 |X| ≤ 2063 · orderedNonedges(D)`, and `5000 |X| < 2063 · orderedNonedges(D)` whenever
`orderedNonedges(D) > 0`. -/
theorem exists_acyclic_deleteEdges_fiveThousand_mul_card_le_twoThousandSixtyThree_mul_orderedNonedges :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
      Fintype.card V = n → D.IsThreeFree →
      ∃ X : Finset (V × V),
        (D.deleteEdges (X : Set (V × V))).IsAcyclic ∧
        5000 * X.card ≤ 2063 * D.orderedNonedges ∧
        (0 < D.orderedNonedges → 5000 * X.card < 2063 * D.orderedNonedges) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro V _ _ D _ hcard h3f
  rcases isEmpty_or_nonempty V with hemp | hneV
  · refine ⟨∅, ?_, by simp, ?_⟩
    · intro c hc
      cases c with
      | nil => exact hc
      | cons u _ => exact IsEmpty.false u
    · intro hpos
      have h0 : D.orderedNonedges = 0 := by
        unfold orderedNonedges
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ _; exact IsEmpty.false p.1
      omega
  · by_cases hex_zero : ∃ v₀ : V, (D.nonNeighbors v₀).card = 0
    · obtain ⟨v₀, hv₀⟩ := hex_zero
      have hY : (∅ : Finset V) ⊆ D.nonNeighbors v₀ := Finset.empty_subset _
      obtain ⟨hnIn, hnOut, _, _⟩ := part_props h3f hY
      have hc1 : Fintype.card {u : V // partIn D v₀ ∅ u} < n := by
        rw [← hcard]; exact Fintype.card_subtype_lt hnIn
      have hc2 : Fintype.card {u : V // partOut D v₀ ∅ u} < n := by
        rw [← hcard]; exact Fintype.card_subtype_lt hnOut
      obtain ⟨X₁, hacyc₁, hle₁, hlt₁⟩ :=
        ih _ hc1 (D.induce (partIn D v₀ ∅)) rfl (h3f.induce _)
      obtain ⟨X₂, hacyc₂, hle₂, hlt₂⟩ :=
        ih _ hc2 (D.induce (partOut D v₀ ∅)) rfl (h3f.induce _)
      let map₁ : {u // partIn D v₀ ∅ u} × {u // partIn D v₀ ∅ u} ↪ V × V :=
        ⟨fun p => (p.1.1, p.2.1), fun p q h => by
          ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]⟩
      let map₂ : {u // partOut D v₀ ∅ u} × {u // partOut D v₀ ∅ u} ↪ V × V :=
        ⟨fun p => (p.1.1, p.2.1), fun p q h => by
          ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]⟩
      let X : Finset (V × V) := X₁.map map₁ ∪ X₂.map map₂ ∪ crossArcs D v₀ ∅
      have hacyc : (D.deleteEdges (X : Set (V × V))).IsAcyclic :=
        isAcyclic_partition_glue h3f hY X₁ X₂ hacyc₁ hacyc₂
      have hC_emp : D.nonNeighbors v₀ = ∅ := Finset.card_eq_zero.mp hv₀
      have htau0 : (crossArcs D v₀ ∅).card = 0 := by
        rw [crossArcs_card_eq h3f hY, hC_emp]
        simp
      have hpart_ne := orderedNonedges_partition_eq h3f hY
      have hX_ub : X.card ≤ X₁.card + X₂.card := by
        calc X.card ≤ (X₁.map map₁ ∪ X₂.map map₂).card + (crossArcs D v₀ ∅).card :=
              Finset.card_union_le _ _
          _ ≤ (X₁.map map₁).card + (X₂.map map₂).card + (crossArcs D v₀ ∅).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ = X₁.card + X₂.card := by simp [htau0]
      refine ⟨X, hacyc, by omega, fun hpos => ?_⟩
      by_cases hrho : 0 < crossNonedgePairs D v₀ ∅
      · omega
      · by_cases hne1 : 0 < (D.induce (partIn D v₀ ∅)).orderedNonedges
        · have := hlt₁ hne1; omega
        · have hne2 : 0 < (D.induce (partOut D v₀ ∅)).orderedNonedges := by omega
          have := hlt₂ hne2; omega
    · have hall_pos : ∀ v : V, 1 ≤ (D.nonNeighbors v).card := by
        intro v
        have hnz : (D.nonNeighbors v).card ≠ 0 := fun h0 => hex_zero ⟨v, h0⟩
        omega
      have hex_cut : ∃ v₀ : V, ∃ Y ⊆ D.nonNeighbors v₀,
          2500 * (crossArcs D v₀ Y).card < 2063 * crossNonedgePairs D v₀ Y := by
        rcases exists_good_cut_or_large_midNonedges_2063 h3f with hgood | ⟨v₀, hg⟩
        · exact hgood
        · obtain ⟨Y, hY, hlt⟩ := exists_good_cut_of_large_midNonedges_2063 h3f (hall_pos v₀) hg
          exact ⟨v₀, Y, hY, hlt⟩
      obtain ⟨v₀, Y, hY, hcut⟩ := hex_cut
      obtain ⟨hnIn, hnOut, _, _⟩ := part_props h3f hY
      have hc1 : Fintype.card {u : V // partIn D v₀ Y u} < n := by
        rw [← hcard]; exact Fintype.card_subtype_lt hnIn
      have hc2 : Fintype.card {u : V // partOut D v₀ Y u} < n := by
        rw [← hcard]; exact Fintype.card_subtype_lt hnOut
      obtain ⟨X₁, hacyc₁, hle₁, _⟩ :=
        ih _ hc1 (D.induce (partIn D v₀ Y)) rfl (h3f.induce _)
      obtain ⟨X₂, hacyc₂, hle₂, _⟩ :=
        ih _ hc2 (D.induce (partOut D v₀ Y)) rfl (h3f.induce _)
      let map₁ : {u // partIn D v₀ Y u} × {u // partIn D v₀ Y u} ↪ V × V :=
        ⟨fun p => (p.1.1, p.2.1), fun p q h => by
          ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]⟩
      let map₂ : {u // partOut D v₀ Y u} × {u // partOut D v₀ Y u} ↪ V × V :=
        ⟨fun p => (p.1.1, p.2.1), fun p q h => by
          ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]⟩
      let X : Finset (V × V) := X₁.map map₁ ∪ X₂.map map₂ ∪ crossArcs D v₀ Y
      have hacyc : (D.deleteEdges (X : Set (V × V))).IsAcyclic :=
        isAcyclic_partition_glue h3f hY X₁ X₂ hacyc₁ hacyc₂
      have hpart_ne := orderedNonedges_partition_eq h3f hY
      have hX_ub : X.card ≤ X₁.card + X₂.card + (crossArcs D v₀ Y).card := by
        calc X.card ≤ (X₁.map map₁ ∪ X₂.map map₂).card + (crossArcs D v₀ Y).card :=
              Finset.card_union_le _ _
          _ ≤ (X₁.map map₁).card + (X₂.map map₂).card + (crossArcs D v₀ Y).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ = X₁.card + X₂.card + (crossArcs D v₀ Y).card := by simp
      refine ⟨X, hacyc, by omega, fun _ => by omega⟩

/-- **Harmonic Feedback Arc Theorem** (`β(D) ≤ (2063 / 2500) γ(D) = 0.8252 γ(D)`): every finite
`3`-free digraph `D` admits a finite arc set `X` with `2500 |X| ≤ 2063 γ(D)` whose deletion makes
`D` acyclic. -/
theorem exists_acyclic_deleteEdges_twoThousandFiveHundred_mul_card_le_twoThousandSixtyThree_mul_nonedgeCount
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (h3f : D.IsThreeFree) :
    ∃ X : Finset (V × V),
      (D.deleteEdges (X : Set (V × V))).IsAcyclic ∧
      2500 * X.card ≤ 2063 * D.nonedgeCount := by
  obtain ⟨X, hacyc, hle, _⟩ :=
    exists_acyclic_deleteEdges_fiveThousand_mul_card_le_twoThousandSixtyThree_mul_orderedNonedges
      (Fintype.card V) D rfl h3f
  have heven := two_mul_nonedgeCount_eq_orderedNonedges D
  exact ⟨X, hacyc, by omega⟩

/-- **Strict Harmonic Feedback Arc Theorem** (`β(D) < (2063 / 2500) γ(D)` whenever `γ(D) > 0`):
every finite `3`-free digraph `D` with at least one missing edge admits a finite arc set `X` with
`2500 |X| < 2063 γ(D)` whose deletion makes `D` acyclic. -/
theorem exists_acyclic_deleteEdges_twoThousandFiveHundred_mul_card_lt_twoThousandSixtyThree_mul_nonedgeCount
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (h3f : D.IsThreeFree) (hpos : 0 < D.nonedgeCount) :
    ∃ X : Finset (V × V),
      (D.deleteEdges (X : Set (V × V))).IsAcyclic ∧
      2500 * X.card < 2063 * D.nonedgeCount := by
  obtain ⟨X, hacyc, _, hlt⟩ :=
    exists_acyclic_deleteEdges_fiveThousand_mul_card_le_twoThousandSixtyThree_mul_orderedNonedges
      (Fintype.card V) D rfl h3f
  have heven := two_mul_nonedgeCount_eq_orderedNonedges D
  have hlt' := hlt (by omega)
  exact ⟨X, hacyc, by omega⟩

/-- **Minimum Out-Degree Nonedge Theorem** (`2500 δ (δ + 1) ≤ 2063 · orderedNonedges(D)`): every
nonempty finite `3`-free digraph `D` with minimum out-degree at least `δ` satisfies
`2500 δ (δ + 1) ≤ 2063 · orderedNonedges(D)` (equivalently `1250 δ (δ + 1) ≤ 2063 γ(D)`). -/
theorem twoThousandFiveHundred_mul_minOutDegree_mul_succ_le_twoThousandSixtyThree_mul_orderedNonedges
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] (h3f : D.IsThreeFree) {δ : ℕ}
    (hmin : D.HasMinOutDegree δ) :
    2500 * (δ * (δ + 1)) ≤ 2063 * D.orderedNonedges := by
  obtain ⟨X, hacyc, hle, _⟩ :=
    exists_acyclic_deleteEdges_fiveThousand_mul_card_le_twoThousandSixtyThree_mul_orderedNonedges
      (Fintype.card V) D rfl h3f
  have hpeel := minOutDegree_mul_succ_le_two_mul_card δ D X hacyc hmin
  omega

/-- Corollary (`5 / 6` ordered-nonedge form): `12 |X| ≤ 5 · orderedNonedges(D)`. -/
theorem exists_acyclic_deleteEdges_twelve_mul_card_le_five_mul_orderedNonedges :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
      Fintype.card V = n → D.IsThreeFree →
      ∃ X : Finset (V × V),
        (D.deleteEdges (X : Set (V × V))).IsAcyclic ∧
        12 * X.card ≤ 5 * D.orderedNonedges ∧
        (0 < D.orderedNonedges → 12 * X.card < 5 * D.orderedNonedges) := by
  intro n V _ _ D _ hcard h3f
  obtain ⟨X, hacyc, hle, hlt⟩ :=
    exists_acyclic_deleteEdges_fiveThousand_mul_card_le_twoThousandSixtyThree_mul_orderedNonedges
      n D hcard h3f
  refine ⟨X, hacyc, by omega, fun hpos => ?_⟩
  have := hlt hpos
  omega

/-- Corollary (`5 / 6` nonedge form): `6 |X| ≤ 5 γ(D)`. -/
theorem exists_acyclic_deleteEdges_six_mul_card_le_five_mul_nonedgeCount
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (h3f : D.IsThreeFree) :
    ∃ X : Finset (V × V),
      (D.deleteEdges (X : Set (V × V))).IsAcyclic ∧ 6 * X.card ≤ 5 * D.nonedgeCount := by
  obtain ⟨X, hacyc, hle⟩ :=
    exists_acyclic_deleteEdges_twoThousandFiveHundred_mul_card_le_twoThousandSixtyThree_mul_nonedgeCount
      D h3f
  exact ⟨X, hacyc, by omega⟩

/-- Corollary (strict `5 / 6` nonedge form): `6 |X| < 5 γ(D)` whenever `γ(D) > 0`. -/
theorem exists_acyclic_deleteEdges_six_mul_card_lt_five_mul_nonedgeCount
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (h3f : D.IsThreeFree) (hpos : 0 < D.nonedgeCount) :
    ∃ X : Finset (V × V),
      (D.deleteEdges (X : Set (V × V))).IsAcyclic ∧ 6 * X.card < 5 * D.nonedgeCount := by
  obtain ⟨X, hacyc, hlt⟩ :=
    exists_acyclic_deleteEdges_twoThousandFiveHundred_mul_card_lt_twoThousandSixtyThree_mul_nonedgeCount
      D h3f hpos
  exact ⟨X, hacyc, by omega⟩

/-- Corollary (`5 / 6` minimum-out-degree form): `6 δ (δ + 1) ≤ 5 · orderedNonedges(D)`. -/
theorem six_mul_minOutDegree_mul_succ_le_five_mul_orderedNonedges
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] (h3f : D.IsThreeFree) {δ : ℕ}
    (hmin : D.HasMinOutDegree δ) :
    6 * (δ * (δ + 1)) ≤ 5 * D.orderedNonedges := by
  have h :=
    twoThousandFiveHundred_mul_minOutDegree_mul_succ_le_twoThousandSixtyThree_mul_orderedNonedges
      D h3f hmin
  omega

/-- **Out-Regular Ordered-Fork Density Theorem**
(`2500 N (3 d - N + 1)² ≤ 2063 ∑ u, orderedForksAt D u`): in any finite `d`-out-regular
`3`-free digraph `D` on `N` vertices with `N ≤ 3 d + 1`,
`2500 N (3 d - N + 1)² ≤ 2063 ∑ u, orderedForksAt D u`. -/
theorem twoThousandSixtyThree_mul_sum_orderedForksAt_ge
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (h3f : D.IsThreeFree) {d : ℕ} (hreg : D.IsOutRegular d)
    (hdense : Fintype.card V ≤ 3 * d + 1) :
    2500 * (Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1) ^ 2 ≤
      2063 * ∑ u : V, (D.orderedForksAt u : ℝ) := by
  rcases isEmpty_or_nonempty V with hemp | hneV
  · simp [Fintype.card_eq_zero]
  · have hpart : ∀ u : V, 1 + D.outDegree u + D.inDegree u + (D.nonNeighbors u).card =
        Fintype.card V := by
      intro u
      have huniv : (Finset.univ : Finset V) =
          ({u} ∪ D.outNeighbors u) ∪ (D.inNeighbors u ∪ D.nonNeighbors u) := by
        ext w
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
          mem_outNeighbors, mem_inNeighbors, mem_nonNeighbors, true_iff]
        by_cases hwu : w = u
        · left; left; exact hwu
        · by_cases huw : D.Adj u w
          · left; right; exact huw
          · by_cases hwu' : D.Adj w u
            · right; left; exact hwu'
            · right; right; exact ⟨hwu, huw, hwu'⟩
      have hd1 : Disjoint ({u} : Finset V) (D.outNeighbors u) :=
        Finset.disjoint_singleton_left.mpr (D.not_mem_outNeighbors_self u)
      have hd2 : Disjoint (D.inNeighbors u) (D.nonNeighbors u) :=
        Finset.disjoint_left.mpr fun w hw1 hw2 =>
          (D.mem_nonNeighbors.mp hw2).2.2 (D.mem_inNeighbors.mp hw1)
      have hd3 : Disjoint ({u} ∪ D.outNeighbors u) (D.inNeighbors u ∪ D.nonNeighbors u) := by
        refine Finset.disjoint_left.mpr fun w hwL hwR => ?_
        rcases Finset.mem_union.mp hwL with hwu | huw
        · rw [Finset.mem_singleton.mp hwu] at hwR
          rcases Finset.mem_union.mp hwR with hin | hnon
          · exact D.loopless u (D.mem_inNeighbors.mp hin)
          · exact (D.mem_nonNeighbors.mp hnon).1 rfl
        · have hadj : D.Adj u w := D.mem_outNeighbors.mp huw
          rcases Finset.mem_union.mp hwR with hin | hnon
          · exact h3f.not_adj_symm hadj (D.mem_inNeighbors.mp hin)
          · exact (D.mem_nonNeighbors.mp hnon).2.1 hadj
      have hcard_u : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
      rw [huniv, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hd2, Finset.card_singleton] at hcard_u
      unfold outDegree inDegree
      omega
    have hpoint : ∀ u : V,
        (d : ℝ) - ((D.nonNeighbors u).card : ℝ) ≤
          Real.sqrt ((2063 : ℝ) / 2500 * (D.orderedForksAt u : ℝ)) := by
      intro u
      by_cases hle : d ≤ (D.nonNeighbors u).card
      · have hneg : (d : ℝ) - ((D.nonNeighbors u).card : ℝ) ≤ 0 := by
          have : (d : ℝ) ≤ ((D.nonNeighbors u).card : ℝ) := Nat.cast_le.mpr hle
          linarith
        exact le_trans hneg (Real.sqrt_nonneg _)
      · have hgt : (D.nonNeighbors u).card < d := Nat.lt_of_not_ge hle
        have hd_pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
        let PA : V → Prop := fun x => D.Adj u x
        have hexA : ∃ x : V, PA x := by
          have hcardA : (D.outNeighbors u).card = d := hreg u
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (hcardA ▸ hd_pos)
          exact ⟨x, D.mem_outNeighbors.mp hx⟩
        obtain ⟨x₀, hx₀⟩ := hexA
        have : Nonempty {x : V // PA x} := ⟨⟨x₀, hx₀⟩⟩
        let DA := D.induce PA
        obtain ⟨w, _, hw_min⟩ :=
          Finset.exists_min_image (Finset.univ : Finset {x : V // PA x})
            (fun y => DA.outDegree y) Finset.univ_nonempty
        let δ := DA.outDegree w
        have hminDA : DA.HasMinOutDegree δ := fun y => hw_min y (Finset.mem_univ y)
        have hδ_sq : 2500 * (δ * (δ + 1)) ≤ 2063 * DA.orderedNonedges :=
          twoThousandFiveHundred_mul_minOutDegree_mul_succ_le_twoThousandSixtyThree_mul_orderedNonedges DA (h3f.induce PA) hminDA
        have hfork_eq : DA.orderedNonedges = D.orderedForksAt u := by
          unfold orderedNonedges orderedForksAt
          refine Finset.card_bij (fun (p : {x // PA x} × {x // PA x}) _ => (p.1.1, p.2.1)) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨p.1.2, p.2.2, fun heq => hp.1 (Subtype.ext heq), hp.2.1, hp.2.2⟩
          · intro p₁ _ p₂ _ heq
            simp only [Prod.mk.injEq] at heq
            ext <;> [exact heq.1; exact heq.2]
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            refine ⟨(⟨q.1, hq.1⟩, ⟨q.2, hq.2.1⟩), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun heq => hq.2.2.1 (congrArg Subtype.val heq), hq.2.2.2.1, hq.2.2.2.2⟩
        have hw_deg : d ≤ δ + (D.nonNeighbors u).card := by
          have hsub_w : D.outNeighbors w.1 ⊆
              (DA.outNeighbors w).map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D.nonNeighbors u := by
            intro z hz
            have hwz : D.Adj w.1 z := D.mem_outNeighbors.mp hz
            by_cases huz : D.Adj u z
            · exact Finset.mem_union_left _
                (Finset.mem_map.mpr ⟨⟨z, huz⟩, DA.mem_outNeighbors.mpr hwz, rfl⟩)
            · apply Finset.mem_union_right
              rw [D.mem_nonNeighbors]
              refine ⟨?_, huz, ?_⟩
              · intro hzu_eq
                subst hzu_eq
                exact h3f.not_adj_symm w.2 hwz
              · intro hzu
                exact h3f.not_triangle w.2 hwz hzu
          calc d = D.outDegree w.1 := (hreg w.1).symm
            _ ≤ ((DA.outNeighbors w).map ⟨Subtype.val, Subtype.val_injective⟩ ∪ D.nonNeighbors u).card :=
                Finset.card_le_card hsub_w
            _ ≤ ((DA.outNeighbors w).map ⟨Subtype.val, Subtype.val_injective⟩).card +
                (D.nonNeighbors u).card := Finset.card_union_le _ _
            _ = δ + (D.nonNeighbors u).card := by simp [δ]; rfl
        have hdiff_le_δ : (d : ℝ) - ((D.nonNeighbors u).card : ℝ) ≤ (δ : ℝ) := by
          have : (d : ℝ) ≤ (δ : ℝ) + ((D.nonNeighbors u).card : ℝ) := by exact_mod_cast hw_deg
          linarith
        have hδ_le_sqrt : (δ : ℝ) ≤ Real.sqrt ((2063 : ℝ) / 2500 * (D.orderedForksAt u : ℝ)) := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg δ)]
          apply Real.sqrt_le_sqrt
          have h1 : 2500 * (δ * δ) ≤ 2063 * D.orderedForksAt u := by
            rw [← hfork_eq]
            have : δ * δ ≤ δ * (δ + 1) := Nat.mul_le_mul_left δ (Nat.le_succ δ)
            omega
          have h2 : (2500 : ℝ) * ((δ : ℝ) ^ 2) ≤ 2063 * (D.orderedForksAt u : ℝ) := by
            have hcast : ((2500 * (δ * δ) : ℕ) : ℝ) ≤ ((2063 * D.orderedForksAt u : ℕ) : ℝ) :=
              Nat.cast_le.mpr h1
            push_cast at hcast
            linarith
          linarith
        exact le_trans hdiff_le_δ hδ_le_sqrt
    have hsum_lhs :
        (∑ u : V, ((d : ℝ) - ((D.nonNeighbors u).card : ℝ))) =
          (Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1) := by
      have hpoint_eq : ∀ u : V,
          (d : ℝ) - ((D.nonNeighbors u).card : ℝ) =
            2 * (d : ℝ) + (D.inDegree u : ℝ) - (Fintype.card V : ℝ) + 1 := by
        intro u
        have hp : (1 : ℝ) + (D.outDegree u : ℝ) + (D.inDegree u : ℝ) +
            ((D.nonNeighbors u).card : ℝ) = (Fintype.card V : ℝ) := by
          exact_mod_cast hpart u
        have hr : (D.outDegree u : ℝ) = (d : ℝ) := by exact_mod_cast hreg u
        linarith
      have hsum_in : (∑ u : V, (D.inDegree u : ℝ)) = (Fintype.card V : ℝ) * (d : ℝ) := by
        have h1 : (∑ u : V, D.inDegree u) = Fintype.card V * d := by
          rw [D.sum_inDegree_eq_sum_outDegree]
          calc (∑ u : V, D.outDegree u) = ∑ _u : V, d := Finset.sum_congr rfl fun u _ => hreg u
            _ = Fintype.card V * d := by simp
        exact_mod_cast h1
      calc (∑ u : V, ((d : ℝ) - ((D.nonNeighbors u).card : ℝ)))
          = ∑ u : V, (2 * (d : ℝ) + (D.inDegree u : ℝ) - (Fintype.card V : ℝ) + 1) :=
              Finset.sum_congr rfl fun u _ => hpoint_eq u
        _ = (∑ _u : V, (2 * (d : ℝ) - (Fintype.card V : ℝ) + 1)) + ∑ u : V, (D.inDegree u : ℝ) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => by ring
        _ = (Fintype.card V : ℝ) * (2 * (d : ℝ) - (Fintype.card V : ℝ) + 1) +
            (Fintype.card V : ℝ) * (d : ℝ) := by
              rw [hsum_in, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1) := by ring
    have hsum_le :
        (Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1) ≤
          ∑ u : V, Real.sqrt ((2063 : ℝ) / 2500 * (D.orderedForksAt u : ℝ)) := by
      rw [← hsum_lhs]
      exact Finset.sum_le_sum fun u _ => hpoint u
    have hnonneg_lhs : 0 ≤ (Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1) := by
      apply mul_nonneg (Nat.cast_nonneg _)
      have : (Fintype.card V : ℝ) ≤ 3 * (d : ℝ) + 1 := by exact_mod_cast hdense
      linarith
    have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq (Finset.univ : Finset V) (fun _ => (1 : ℝ))
      (fun u => Real.sqrt ((2063 : ℝ) / 2500 * (D.orderedForksAt u : ℝ)))
    simp only [one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
    have hsq_le :
        ((Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1)) ^ 2 ≤
          (Fintype.card V : ℝ) * ((2063 : ℝ) / 2500 * ∑ u : V, (D.orderedForksAt u : ℝ)) := by
      calc ((Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1)) ^ 2
          ≤ (∑ u : V, Real.sqrt ((2063 : ℝ) / 2500 * (D.orderedForksAt u : ℝ))) ^ 2 :=
              pow_le_pow_left₀ hnonneg_lhs hsum_le 2
        _ ≤ (Fintype.card V : ℝ) *
              ∑ u : V, (Real.sqrt ((2063 : ℝ) / 2500 * (D.orderedForksAt u : ℝ))) ^ 2 := hcs
        _ = (Fintype.card V : ℝ) * ∑ u : V, ((2063 : ℝ) / 2500 * (D.orderedForksAt u : ℝ)) := by
              congr 1
              refine Finset.sum_congr rfl fun u _ =>
                Real.sq_sqrt (by positivity)
        _ = (Fintype.card V : ℝ) * ((2063 : ℝ) / 2500 * ∑ u : V, (D.orderedForksAt u : ℝ)) := by
              rw [← Finset.mul_sum]
    have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h6 : (Fintype.card V : ℝ) *
        (2500 * (Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1) ^ 2) ≤
        (Fintype.card V : ℝ) * (2063 * ∑ u : V, (D.orderedForksAt u : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_left h6 hN_pos


/-- Corollary (`5 / 6` out-fork density form):
`6 N (3 d - N + 1)² ≤ 5 ∑ u, orderedForksAt D u`. -/
theorem five_mul_sum_orderedForksAt_ge
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (h3f : D.IsThreeFree) {d : ℕ} (hreg : D.IsOutRegular d)
    (hdense : Fintype.card V ≤ 3 * d + 1) :
    6 * (Fintype.card V : ℝ) * (3 * (d : ℝ) - (Fintype.card V : ℝ) + 1) ^ 2 ≤
      5 * ∑ u : V, (D.orderedForksAt u : ℝ) := by
  have h := twoThousandSixtyThree_mul_sum_orderedForksAt_ge D h3f hreg hdense
  have hsum_nn : 0 ≤ ∑ u : V, (D.orderedForksAt u : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith

end PartitionExpectation

end Digraph

end TruthMines.CaccettaHaggkvistGirth
