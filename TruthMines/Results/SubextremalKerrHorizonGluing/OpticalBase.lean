module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NullJetData

/-!
# Area and connection variables for the first transport equation
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


/-- Intrinsic metric and lapse on one null chart. -/
structure Base where
  Ω : Vec4 → ℝ
  l : Vec4 → ℝ
  m : Vec4 → ℝ
  n : Vec4 → ℝ

namespace Base

def q (A : Base) (z : Vec4) := -2 * A.Ω z ^ 2

def det (A : Base) (z : Vec4) := A.l z * A.n z - A.m z ^ 2

def metric (A : Base) : Sym2Field4 :=
  doubleNullMetric4 A.Ω (fun _ => 0) (fun _ => 0) A.l A.m A.n

def jet (A : Base) := stage0JetData4 A.Ω A.l A.m A.n

def x (A : Base) (z : Vec4) := A.n z / A.det z
def y (A : Base) (z : Vec4) := -A.m z / A.det z
def w (A : Base) (z : Vec4) := A.l z / A.det z

/-- The logarithmic derivative of the lapse. -/
def logD (A : Base) (i : Fin 4) (z : Vec4) := pderiv4 i A.q z / (2*A.q z)

/-- Components of half the logarithmic derivative of the angular block. -/
def xx (A : Base) (i : Fin 4) (z : Vec4) :=
  (A.x z * pderiv4 i A.l z + A.y z * pderiv4 i A.m z) / 2
def xy (A : Base) (i : Fin 4) (z : Vec4) :=
  (A.x z * pderiv4 i A.m z + A.y z * pderiv4 i A.n z) / 2
def yx (A : Base) (i : Fin 4) (z : Vec4) :=
  (A.y z * pderiv4 i A.l z + A.w z * pderiv4 i A.m z) / 2
def yy (A : Base) (i : Fin 4) (z : Vec4) :=
  (A.y z * pderiv4 i A.m z + A.w z * pderiv4 i A.n z) / 2

def tr (A : Base) (i : Fin 4) (z : Vec4) := A.xx i z + A.yy i z

def contract (A : Base) (i : Fin 4) (z : Vec4) :=
  A.xx i z * A.xx 1 z + A.xy i z * A.yx 1 z +
  A.yx i z * A.xy 1 z + A.yy i z * A.yy 1 z

structure Chart (A : Base) (U : Set Vec4) : Prop where
  op : IsOpen U
  cd : ContDiffOn ℝ 2 A.Ω U
  cl : ContDiffOn ℝ 2 A.l U
  cm : ContDiffOn ℝ 2 A.m U
  cn : ContDiffOn ℝ 2 A.n U
  pos : ∀ z ∈ U, 0 < A.Ω z
  area : ∀ z ∈ U, 0 < A.det z
  fix : ∀ z ∈ U, A.Ω (projH4 z) = A.Ω z ∧ A.l (projH4 z) = A.l z ∧
    A.m (projH4 z) = A.m z ∧ A.n (projH4 z) = A.n z

variable {A : Base} {U : Set Vec4} {z : Vec4}

lemma Chart.inv (h : A.Chart U) (hz : z ∈ U) :
    (A.metric z)⁻¹ =
      !![0,(A.q z)⁻¹,0,0; (A.q z)⁻¹,0,0,0; 0,0,A.x z,A.y z; 0,0,A.y z,A.w z] := by
  have he : (A.q z)⁻¹ = -(1 / (2 * A.Ω z^2)) := by
    simp only [q,neg_mul,inv_neg,one_div]
  rw [metric,inv_doubleNullMetric4 (h.pos z hz).ne' (h.area z hz).ne',he]
  simp only [doubleNullInvMat4,mul_zero,x,y,w,det]

lemma Chart.flat (h : A.Chart U) (hz : z ∈ U) :
    pderiv4 0 A.l z = 0 ∧ pderiv4 0 A.m z = 0 ∧ pderiv4 0 A.n z = 0 ∧
    pderiv4 0 A.q z = 0 := by
  have aux {f : Vec4 → ℝ} (hf : ∀ u ∈ U, f (projH4 u) = f u) : pderiv4 0 f z = 0 :=
    (pderiv4_eq_of_eventuallyEq (by filter_upwards [h.op.mem_nhds hz] with u hu
                                    using (hf u hu).symm) 0).trans (pderiv4_comp_projH4_zero f z)
  exact ⟨aux (fun u hu => (h.fix u hu).2.1),aux (fun u hu => (h.fix u hu).2.2.1),
    aux (fun u hu => (h.fix u hu).2.2.2),aux (fun u hu => by rw [q,q,(h.fix u hu).1])⟩

lemma Chart.jet_eq (h : A.Chart U) (hz : z ∈ U) :
    jetDoubleNullMetric4 A.jet z = A.metric z := by
  obtain ⟨ho,hl,hm,hn⟩ := h.fix z hz
  simp [jet,metric,jetDoubleNullMetric4,stage0JetData4,jetOmega4,jetBeta2,jetBeta3,
    jetGamma22,jetGamma23,jetGamma33,doubleNullMetric4,ho,hl,hm,hn]

lemma metric_eq (A : Base) (z : Vec4) : A.metric z =
    !![0,A.q z,0,0; A.q z,0,0,0; 0,0,A.l z,A.m z; 0,0,A.m z,A.n z] := by
  simp [metric,doubleNullMetric4,q]

lemma Chart.cq (h : A.Chart U) : ContDiffOn ℝ 2 A.q U :=
  contDiffOn_const.mul (h.cd.pow 2)

lemma Chart.nz (h : A.Chart U) (hz : z ∈ U) : A.q z ≠ 0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero _ (h.pos z hz).ne')

lemma Chart.logD_eq (h : A.Chart U) (hz : z ∈ U) (i : Fin 4) :
    A.logD i z = pderiv4 i A.Ω z / A.Ω z := by
  have hd := (h.cd.contDiffAt (h.op.mem_nhds hz)).differentiableAt (by decide)
  have he : A.q = fun u => -2*(A.Ω u * A.Ω u) := by funext u; rw [q,sq]
  rw [logD,he,pderiv4_const_mul (hd.fun_mul hd),pderiv4_mul hd hd]
  field_simp [(h.pos z hz).ne']
  ring

end Base

end TruthMines.SubextremalKerrHorizonGluing.Optics
