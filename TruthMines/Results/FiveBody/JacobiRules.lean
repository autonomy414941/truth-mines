module

public import TruthMines.Results.FiveBody.JacobiTotals

/-!
# Conservation laws expressed in reduced coordinates
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange

def orbital (_ : PairMass) (z : PairPhase) := spin z.1 z.2
def relativeMixed (_ : PairMass) (z : PairPhase) := ⟪z.1,z.2⟫
def massPosition (a : ℝ) (z : PairPhase) := a • z.1
def massVelocity (a : ℝ) (z : PairPhase) := a • z.2
def zeroTerm (_ : PairMass) (_ : PairPhase) : Space := 0

lemma spin_rule : SplitRule spinTerm orbital :=
  fun m x y => m.jacobi_spin x.1 y.1 x.2 y.2

lemma mixed_rule : SplitRule mixedTerm relativeMixed :=
  fun m x y => m.jacobi_inner x.1 y.1 x.2 y.2

lemma position_rule : SplitRule massPosition zeroTerm := by
  intro m x y
  rw [zeroTerm,add_zero]
  exact (m.momentum x.1 y.1).symm

lemma velocity_rule : SplitRule massVelocity zeroTerm := by
  intro m x y
  rw [zeroTerm,add_zero]
  exact (m.momentum x.2 y.2).symm

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (h : Grouping) (e : Arrangement)

def jacobi : FullPhase ι ≃ₗ[ℝ] PairPhase × Phase :=
  let m := labelMasses M hm p
  coordinates p (hierarchy m h) (firstOuter m h e) (lastOuter m h e) e

def reducedSum {A : Type*} [AddCommMonoid A] (g : PairMass → PairPhase → A)
    (m : Masses) (h : Grouping) (e : Arrangement) (z : Phase) :=
  outerTerms g m h e z.1 + (g m.pair z.2.2 + g (nextPair m h) z.2.1)

theorem split_sum {A : Type*} [AddCommMonoid A]
    {f : ℝ → PairPhase → A} {g : PairMass → PairPhase → A} (rule : SplitRule f g)
    (z : FullPhase ι) :
    let m := labelMasses M hm p
    let r := jacobi hm p h e z
    (∑ i, f (M i) (z.1 i,z.2 i)) = f m.total r.1 + reducedSum g m h e r.2 := by
  let m := labelMasses M hm p
  rw [← terms_eq hm p,inner_split rule m h,outer_split rule m h e,add_assoc]
  rfl

theorem angular_coordinates (z : FullPhase ι) :
    let m := labelMasses M hm p
    let r := jacobi hm p h e z
    totalSpin M z.1 z.2 = spinTerm m.total r.1 + (outerSpin r.2.1 +
      (spin r.2.2.2.1 r.2.2.2.2 + spin r.2.2.1.1 r.2.2.1.2)) :=
  split_sum hm p h e spin_rule z

theorem center_coordinates (z : FullPhase ι) :
    let m := labelMasses M hm p
    let r := jacobi hm p h e z
    moment M z.1 = m.total • r.1.1 ∧ moment M z.2 = m.total • r.1.2 := by
  constructor
  · simpa only [reducedSum,outerTerms,zeroTerm,zero_add,add_zero,massPosition,moment] using
      split_sum hm p h e position_rule z
  · simpa only [reducedSum,outerTerms,zeroTerm,zero_add,add_zero,massVelocity,moment] using
      split_sum hm p h e velocity_rule z

end PhaseChange
end TruthMines.FiveBody
