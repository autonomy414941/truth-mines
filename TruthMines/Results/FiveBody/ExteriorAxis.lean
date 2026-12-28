module

public import TruthMines.Results.FiveBody.SlabRadii
public import TruthMines.Results.FiveBody.Pointwise

/-!
# Tube axis and edge selection in arbitrary exterior coordinates

Subtracting a constant position and velocity from all three centers
preserves both differences in the aiming test.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

lemma diagonal_exterior (a b : PairMass) (e : Arrangement) (w : PairPhase) :
    exterior a b e (fun _ => w) = (w,0) := by
  simp only [exterior_apply,PairMass.combine,PairMass.relative,PairMass.center,
    sub_self,smul_zero,add_zero]
  rfl

lemma axis_exterior (m : Masses) (e : Arrangement) (z : Centers) (i : Fin 3) :
    axis m e i (exterior (firstOuter m .triple e) (lastOuter m .triple e) e z).2 =
      z i - z 0 := by
  let a := firstOuter m .triple e
  let b := lastOuter m .triple e
  let l := exterior a b e
  have he : l.symm (0,(l z).2) = z - fun _ => (l z).1 := by
    apply l.injective
    rw [l.apply_symm_apply,map_sub,show l (fun _ => (l z).1) = ((l z).1,0) from
      diagonal_exterior _ _ _ _]
    exact Prod.ext (sub_self _).symm (sub_zero _).symm
  change (l.symm (0,(l z).2)) i - (l.symm (0,(l z).2)) 0 = _
  rw [he,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_right]

def singlesFirst : Arrangement := (Equiv.swap 0 2).trans (Equiv.swap 1 2)

def edgeOrder : Fin 3 → Arrangement :=
  ![singlesFirst,Equiv.refl _,Equiv.swap 1 2]

def tripleCenters (X : System) (m : Masses) (t : ℝ) : Centers :=
  ![((X.cluster m).q t,(X.cluster m).u t),(X.left.q t,X.left.u t),(X.right.q t,X.right.u t)]

def outerData (m : Masses) (h : Grouping) (e : Arrangement) (z : Centers) :=
  (exterior (firstOuter m h e) (lastOuter m h e) e z).2

lemma outer_edge (X : System) (m : Masses) (t : ℝ) (i : Fin 3) :
    (outerData m .triple (edgeOrder i) (tripleCenters X m t)).2.1.1 =
      (X.edge m i).q t := by
  fin_cases i <;> rfl

lemma singles_spin (X : System) (m : Masses) (t : ℝ) :
    let o := outerData m .triple singlesFirst (tripleCenters X m t)
    ‖spin o.2.1.1 o.2.1.2‖ = m.outer.μ * ‖X.out.orbitSpin t‖ := by
  change ‖spin (X.out.q t) (m.outer.μ • X.out.u t)‖ = _
  rw [spin_smul_right,norm_smul,Real.norm_of_nonneg m.outer.μ_pos.le]
  rfl

lemma near_edge (X : System) (m : Masses) (t : ℝ) :
    ∃ e : Arrangement, ‖(outerData m .triple e (tripleCenters X m t)).2.1.1‖ = X.clearance₃ m t := by
  obtain ⟨i,hi⟩ := X.edge_at m t
  exact ⟨edgeOrder i,by rw [outer_edge]; exact hi⟩

end PhaseChange
end TruthMines.FiveBody
