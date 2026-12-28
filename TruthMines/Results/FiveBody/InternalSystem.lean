module

public import TruthMines.Results.FiveBody.TripleGeometry
public import TruthMines.Results.FiveBody.ClusterTorque

/-!
# Internal variables and equations of a labeled five-body system
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

def Masses.outside (m : Masses) : Fin 2 → ℝ := ![m.outer.a,m.outer.b]

lemma Masses.outside_pos (m : Masses) (i : Fin 2) : 0 < m.outside i := by
  fin_cases i
  · exact m.outer.ha
  · exact m.outer.hb

lemma Masses.outside_sum (m : Masses) : ∑ i, m.outside i = m.outer.total := by
  simp [Masses.outside,Fin.sum_univ_succ,PairMass.total]

namespace System
variable (X : System) (m : Masses)

def externalPair (t : ℝ) : Fin 2 → Space := ![X.left.q t,X.right.q t]
def internalVelocity (t : ℝ) : Fin 3 → Space := ![X.first.u t,X.second.u t,X.third.u t]
def innerMomentum (t : ℝ) := m.pair.μ • X.x.u t
def rotation (t : ℝ) :=
  tripleSpin (X.x.q t) (X.innerMomentum m t) ((X.y m).q t) (X.momentum m t)
def sizeSq (t : ℝ) := m.pair.μ*‖X.x.q t‖^2 + m.triple.μ*‖(X.y m).q t‖^2
def size (t : ℝ) := Real.sqrt (X.sizeSq m t)
def contraction (t : ℝ) :=
  ⟪X.x.q t,X.innerMomentum m t⟫ + ⟪(X.y m).q t,X.momentum m t⟫
def rate (t : ℝ) := X.contraction m t / X.size m t
def clearance₃ (t : ℝ) :=
  min ‖X.out.q t‖ (min ‖X.left.q t-(X.cluster m).q t‖ ‖X.right.q t-(X.cluster m).q t‖)

lemma size_identity (t : ℝ) : X.sizeSq m t =
    inertia m.internal (fun i => X.internal t i - (X.cluster m).q t) :=
  (m.internal_inertia (X.internal t)).symm

lemma rotation_identity (t : ℝ) : X.rotation m t =
    clusterSpin m.internal (X.internal t) (X.internalVelocity t) ((X.cluster m).q t) :=
  (m.internal_spin (X.internal t) (X.internalVelocity t)).symm

variable {X m} {t : ℝ}
namespace Newton

lemma cluster (h : X.Newton m t) : (X.cluster m).Moves t :=
  h.binary.bary m.triple h.q₃

lemma velocities (h : X.Newton m t) (i : Fin 3) :
    HasDerivAt (fun s => X.internal s i) (X.internalVelocity t i) t := by
  fin_cases i
  · exact h.q₁
  · exact h.q₂
  · exact h.q₃

lemma accelerations (h : X.Newton m t) (i : Fin 3) :
    HasDerivAt (fun s => X.internalVelocity s i)
      (force m.internal (X.internal t) i+field m.outside (X.externalPair t) (X.internal t i)) t := by
  fin_cases i
  · apply HasDerivAt.congr_deriv h.u₁
    simp [force,field,Masses.internal,internal,Masses.outside,externalPair,Masses.external,
      external,Fin.sum_univ_succ,grav_zero,add_assoc]
  · apply HasDerivAt.congr_deriv h.u₂
    simp [force,field,Masses.internal,internal,Masses.outside,externalPair,Masses.external,
      external,Fin.sum_univ_succ,grav_zero,add_assoc]
  · apply HasDerivAt.congr_deriv h.u₃
    simp [force,field,Masses.internal,internal,Masses.outside,externalPair,thirdForce,
      Fin.sum_univ_succ,grav_zero,add_assoc]

lemma cluster_accel (h : X.Newton m t) : (X.cluster m).Accel t
    (m.triple.center (m.pair.center (field m.external (X.external t) (X.first.q t))
      (field m.external (X.external t) (X.second.q t))) (X.thirdForce m t)) :=
  h.binary_accel.bary m.triple h.u₃

end Newton
end System
end TruthMines.FiveBody
