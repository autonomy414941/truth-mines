module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalBase

/-!
# The connection contraction in the angular constraint
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


namespace Base

variable {A : Base} {U : Set Vec4} {z : Vec4}

def quadratic (A : Base) (z : Vec4) (i : Fin 4) :=
  ∑ s : Fin 4, ∑ r : Fin 4,
    (christoffel4 A.metric z s s r * christoffel4 A.metric z r i 1 -
     christoffel4 A.metric z s i r * christoffel4 A.metric z r s 1)

/-- Only the angular divergence, volume terms and the mixed contraction
survive in the quadratic part of the constraint. -/
lemma Chart.quad_x (h : A.Chart U) (hz : z ∈ U) :
    A.quadratic z 2 =
      A.tr 1 z * A.logD 2 z + A.tr 2 z * A.xx 1 z + A.tr 3 z * A.yx 1 z -
      A.contract 2 z := by
  obtain ⟨hl,hm,hn,hq⟩ := h.flat hz
  simp only [quadratic,Fin.sum_univ_four,christoffel4,h.inv hz]
  simp [metric_eq,contract,tr,logD,xx,xy,yx,yy,pderiv4_const,hl,hm,hn,hq,div_eq_mul_inv]
  ring

lemma Chart.quad_y (h : A.Chart U) (hz : z ∈ U) :
    A.quadratic z 3 =
      A.tr 1 z * A.logD 3 z + A.tr 2 z * A.xy 1 z + A.tr 3 z * A.yy 1 z -
      A.contract 3 z := by
  obtain ⟨hl,hm,hn,hq⟩ := h.flat hz
  simp only [quadratic,Fin.sum_univ_four,christoffel4,h.inv hz]
  simp [metric_eq,contract,tr,logD,xx,xy,yx,yy,pderiv4_const,hl,hm,hn,hq,div_eq_mul_inv]
  ring

lemma Chart.ray (h : A.Chart U) (hz : z ∈ U) :
    christoffel4 A.metric z 0 0 1 = 0 ∧
    christoffel4 A.metric z 1 1 1 = 2 * A.logD 1 z ∧
    christoffel4 A.metric z 2 2 1 = A.xx 1 z ∧
    christoffel4 A.metric z 3 3 1 = A.yy 1 z := by
  simp only [christoffel4,Fin.sum_univ_four,h.inv hz]
  simp [metric_eq,xx,yy,pderiv4_const,logD,div_eq_mul_inv]
  refine ⟨by ring,by ring,by ring⟩

lemma Chart.angular_x (h : A.Chart U) (hz : z ∈ U) :
    christoffel4 A.metric z 0 2 1 = 0 ∧
    christoffel4 A.metric z 1 2 1 = A.logD 2 z ∧
    christoffel4 A.metric z 2 2 1 = A.xx 1 z ∧
    christoffel4 A.metric z 3 2 1 = A.yx 1 z := by
  simp only [christoffel4,Fin.sum_univ_four,h.inv hz]
  simp [metric_eq,xx,yx,pderiv4_const,logD,div_eq_mul_inv]
  refine ⟨by ring,by ring,by ring⟩

lemma Chart.angular_y (h : A.Chart U) (hz : z ∈ U) :
    christoffel4 A.metric z 0 3 1 = 0 ∧
    christoffel4 A.metric z 1 3 1 = A.logD 3 z ∧
    christoffel4 A.metric z 2 3 1 = A.xy 1 z ∧
    christoffel4 A.metric z 3 3 1 = A.yy 1 z := by
  simp only [christoffel4,Fin.sum_univ_four,h.inv hz]
  simp [metric_eq,xy,yy,pderiv4_const,logD,div_eq_mul_inv]
  refine ⟨by ring,by ring,by ring⟩

end Base

end TruthMines.SubextremalKerrHorizonGluing.Optics
