module

public import TruthMines.Results.FiveBody.ClusterSpin
public import TruthMines.Results.FiveBody.FastVisit

/-!
# Geometry of a triple

The internal angular momentum and squared size admit formulas with
no preferred inner pair. The Jacobi expressions below can therefore
be used in any order, including at a change of closest pair.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

lemma PairMass.shift (p : PairMass) (x y c : Space) :
    p.center (x-c) (y-c) = p.center x y - c := by
  rw [← p.center_sub,show p.center c c = c by simp [center]]

lemma PairMass.shift_norm (p : PairMass) (x y c : Space) :
    p.a*‖x-c‖^2 + p.b*‖y-c‖^2 =
      p.total*‖p.center x y-c‖^2 + p.μ*‖y-x‖^2 := by
  rw [p.jacobi_norm,p.shift,sub_sub_sub_cancel_right]

namespace Masses

variable (m : Masses)

def core (x : Config (Fin 3)) := m.pair.center (x 0) (x 1)
def barycenter (x : Config (Fin 3)) := m.triple.center (m.core x) (x 2)

lemma internal_total : ∑ i, m.internal i = m.triple.total := by
  simp [internal,Fin.sum_univ_succ,triple,PairMass.total,add_assoc]

lemma internal_moment (x : Config (Fin 3)) :
    moment m.internal x = m.triple.total • m.barycenter x := by
  rw [barycenter,m.triple.momentum]
  change _ = m.pair.total • m.pair.center (x 0) (x 1) + m.third • x 2
  rw [m.pair.momentum]
  simp [moment,internal,Fin.sum_univ_succ,add_assoc]

lemma internal_inertia (x : Config (Fin 3)) :
    inertia m.internal (fun i => x i - m.barycenter x) =
      m.pair.μ*‖x 1-x 0‖^2 + m.triple.μ*‖x 2-m.core x‖^2 := by
  let c := m.barycenter x
  have he : m.pair.total*‖m.core x-c‖^2 + m.third*‖x 2-c‖^2 =
      m.triple.μ*‖x 2-m.core x‖^2 := by
    have hh := m.triple.shift_norm (m.core x) (x 2) c
    rw [show m.triple.center (m.core x) (x 2) = c from rfl,sub_self,norm_zero,zero_pow
      (by decide : 2 ≠ 0),mul_zero,zero_add] at hh
    exact hh
  simp [inertia,internal,Fin.sum_univ_succ,← add_assoc]
  rw [m.pair.shift_norm,add_right_comm,show m.pair.center (x 0) (x 1) = m.core x from rfl,he,
    add_comm]

lemma internal_spin (x u : Config (Fin 3)) :
    clusterSpin m.internal x u (m.barycenter x) =
      tripleSpin (x 1-x 0) (m.pair.μ • (u 1-u 0))
        (x 2-m.core x) (m.triple.μ • (u 2-m.core u)) := by
  have h₁ : m.pair.total • spin (m.core x) (m.core u) + m.third • spin (x 2) (u 2) =
      m.triple.total • spin (m.barycenter x) (m.barycenter u) +
        spin (x 2-m.core x) (m.triple.μ • (u 2-m.core u)) :=
    m.triple.jacobi_spin (m.core x) (x 2) (m.core u) (u 2)
  rw [clusterSpin,m.internal_moment,spin_smul_right]
  simp [totalSpin,internal,Fin.sum_univ_succ,← add_assoc]
  rw [m.pair.jacobi_spin,add_right_comm,
    show m.pair.center (x 0) (x 1) = m.core x from rfl,
    show m.pair.center (u 0) (u 1) = m.core u from rfl,h₁,tripleSpin]
  abel

end Masses
end TruthMines.FiveBody
