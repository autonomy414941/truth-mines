module

public import TruthMines.Results.CyclicTripleBasis.Planes
public import TruthMines.Results.CyclicTripleBasis.Stages

/-! # The finite array of ordinary columns -/

@[expose] public section

open Finset

namespace TruthMines.Results.CyclicTripleBasis

variable {T : Type} {L K C : ℕ}

/-- The two columns used to separate special inputs at a starter, in the
first and high rows. -/
def startX : Col := ⟨1, 1, 0⟩
def startY : Col := ⟨1, 2, 0⟩

structure Layout (w : T) (L K : ℕ) where
  d : Stage L K → T → Col
  quiet_main : ∀ l, d (.inl l) w = quiet
  start : ∀ i j, ∃ k, (d (.inr k) i).b = 0 ∧ (d (.inr k) j).b = 0
  visible : ∀ t i, (d t i).a ≠ 0
  two : ∀ t i j, i ≠ j → (pairMat (d t i) (d t j)).det ≠ 0
  three : ∀ t, Independent (d t)
  main : ∀ l, Regular (d (.inl l))

lemma layout_exists [Fintype T] (w : T) (L : ℕ) :
    Nonempty (Layout w L (Fintype.card (T × T))) := by
  obtain ⟨m, hm, hw⟩ := main_directions T w
  let K := Fintype.card (T × T)
  let index := Fintype.equivFin (T × T)
  let pair : Fin (K + 1) → T × T := Fin.cases (w, w) index.symm
  let d : Stage L K → T → Col := Sum.elim (fun _ => m)
    (fun k i => startCol (label (pair k).1) (label (pair k).2) (label i))
  refine ⟨d, fun _ => hw, ?_, ?_, ?_, ?_, fun _ => hm⟩
  · intro i j
    refine ⟨(index (i, j)).succ, ?_⟩
    simp [d, pair, startCol]
  · rintro (_ | _) i
    · exact hm.aux i
    · exact label_ne i
  · rintro (_ | k) i j hij
    · exact (hm.two _ _ hij).1
    · exact start_pair _ _ _ _ (label_inj.ne hij)
  · rintro (_ | k) i j r hij hir hjr
    · exact (hm.three _ _ _ hij hir hjr).1
    · exact start_tri _ _ _ _ _ (label_inj.ne hij) (label_inj.ne hir) (label_inj.ne hjr)

variable {w : T}

structure Layout.Bounded (a : Layout w L K) (C : ℕ) : Prop where
  two_le : 2 ≤ C
  start : complexity (pairMat startX startY) ≤ C
  aux : ∀ t i, (a.d t i).a.natAbs ≤ C
  pair : ∀ t i j, complexity (pairMat (a.d t i) (a.d t j)) ≤ C
  tri : ∀ t i j k, complexity (triMat (a.d t i) (a.d t j) (a.d t k)) ≤ C

theorem Layout.bounded [Fintype T] (a : Layout w L K) : ∃ C : ℕ, a.Bounded C := by
  let c (x : Stage L K × T) := (a.d x.1 x.2).a.natAbs
  let b (x : Stage L K × T × T) := complexity (pairMat (a.d x.1 x.2.1) (a.d x.1 x.2.2))
  let t (x : Stage L K × T × T × T) :=
    complexity (triMat (a.d x.1 x.2.1) (a.d x.1 x.2.2.1) (a.d x.1 x.2.2.2))
  refine ⟨2 + complexity (pairMat startX startY) + univ.sup c + univ.sup b + univ.sup t,
    by omega, by omega, ?_, ?_, ?_⟩
  · intro j i
    exact (le_sup (s := univ) (f := c) (mem_univ (j, i))).trans (by omega)
  · intro j i k
    exact (le_sup (s := univ) (f := b) (mem_univ (j, i, k))).trans (by omega)
  · intro j i k l
    exact (le_sup (s := univ) (f := t) (mem_univ (j, i, k, l))).trans (by omega)

end TruthMines.Results.CyclicTripleBasis
