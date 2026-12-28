module

public import TruthMines.Results.FiveBody.EnergyWindow

/-!
# Splitting additive quantities across a whole Jacobi tree

The same argument applies to mass-weighted positions and velocities,
kinetic energy, angular momentum, inertia and the mixed moment. Both
groupings allow all six choices of exterior order.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange

def weights (m : Masses) : Grouping → Fin 3 → ℝ
  | .triple => ![m.triple.total,m.outer.a,m.outer.b]
  | .two => ![m.pair.total,m.third,m.outer.total]

lemma weights_pos (m : Masses) (h : Grouping) (i : Fin 3) : 0 < weights m h i := by
  cases h <;> fin_cases i
  · exact m.triple.total_pos
  · exact m.outer.ha
  · exact m.outer.hb
  · exact m.pair.total_pos
  · exact m.positive
  · exact m.outer.total_pos

def nextPair (m : Masses) : Grouping → PairMass
  | .triple => m.triple
  | .two => m.outer

def firstOuter (m : Masses) (h : Grouping) (e : Arrangement) : PairMass :=
  ⟨weights m h (e 0),weights m h (e 1),weights_pos _ _ _,weights_pos _ _ _⟩

def lastOuter (m : Masses) (h : Grouping) (e : Arrangement) : PairMass :=
  ⟨(firstOuter m h e).total,weights m h (e 2),(firstOuter m h e).total_pos,weights_pos _ _ _⟩

lemma last_total (m : Masses) (h : Grouping) (e : Arrangement) :
    (lastOuter m h e).total = m.total := by
  have he := Equiv.sum_comp e (weights m h)
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at he
  change weights m h (e 0) + weights m h (e 1) + weights m h (e 2) = _
  rw [add_assoc]
  refine he.trans ?_
  cases h <;> simp [weights,Masses.triple,Masses.total,PairMass.total]
  ring

variable {A : Type*} [AddCommMonoid A]
    {f : ℝ → PairPhase → A} {g : PairMass → PairPhase → A}

def SplitRule (f : ℝ → PairPhase → A) (g : PairMass → PairPhase → A) :=
  ∀ (m : PairMass) (x y : PairPhase),
    f m.a x + f m.b y = f m.total (m.combine x y) + g m (m.relative x y)

lemma inner_split (hs : SplitRule f g) (m : Masses) (h : Grouping) (z : Bundle) :
    fiveTerms f m z = (∑ i, f (weights m h i) ((hierarchy m h z).1 i)) +
      (g m.pair (hierarchy m h z).2.2 + g (nextPair m h) (hierarchy m h z).2.1) := by
  obtain ⟨⟨a,b⟩,c,d,e⟩ := z
  cases h with
  | triple =>
    simp [fiveTerms,hierarchy,oneTriple_apply,weights,nextPair,Fin.sum_univ_succ]
    rw [hs m.pair a b]
    have he := hs m.triple (m.pair.combine a b) c
    change f m.pair.total (m.pair.combine a b) + f m.third c = _ at he
    rw [← add_assoc,add_right_comm _ (g _ _),he]
    ac_rfl
  | two =>
    simp [fiveTerms,hierarchy,twoBinaries_apply,weights,nextPair,Fin.sum_univ_succ]
    rw [hs m.pair a b,add_assoc _ (f m.outer.a d),hs m.outer d e]
    ac_rfl

def outerTerms (g : PairMass → PairPhase → A) (m : Masses) (h : Grouping)
    (e : Arrangement) (o : Exterior) :=
  g (firstOuter m h e) o.2.1 + g (lastOuter m h e) (o.1,o.2.2)

lemma outer_split (hs : SplitRule f g) (m : Masses) (h : Grouping) (e : Arrangement)
    (z : Centers) :
    let a := firstOuter m h e
    let b := lastOuter m h e
    (∑ i, f (weights m h i) (z i)) =
      f m.total (exterior a b e z).1 + outerTerms g m h e (exterior a b e z).2 := by
  let a := firstOuter m h e
  let b := lastOuter m h e
  rw [← Equiv.sum_comp e]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change f a.a (z (e 0)) + (f a.b (z (e 1)) + f b.b (z (e 2))) =
    f m.total (b.combine (a.combine (z (e 0)) (z (e 1))) (z (e 2))) +
      (g a (a.relative (z (e 0)) (z (e 1))) +
       g b (b.relative (a.combine (z (e 0)) (z (e 1))) (z (e 2))))
  rw [← add_assoc,hs a,add_right_comm _ (g a _),← last_total m h e]
  have he := hs b (a.combine (z (e 0)) (z (e 1))) (z (e 2))
  change f a.total _ + f b.b _ = _ at he
  rw [he]
  ac_rfl

end PhaseChange
end TruthMines.FiveBody
