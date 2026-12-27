module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NullJetData
public import TruthMines.Results.SubextremalKerrHorizonGluing.ShiftTransport

/-!
# A covariant primitive for torsion
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open TruthMines.BlackHoleUniqueness

/-! ## Area and connection variables for the first transport equation -/

section OpticalBase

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

end OpticalBase

/-! ## The connection contraction in the angular constraint -/

section OpticalContraction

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

end OpticalContraction

/-! ## The angular constraint as a covariant divergence on each section -/

section OpticalRicci

namespace Base

variable {A : Base} {U : Set Vec4} {z : Vec4}

lemma Chart.comm (h : A.Chart U) (hz : z ∈ U) (i : Fin 4) :
    pderiv4 1 (A.logD i) z = pderiv4 i (A.logD 1) z := by
  have hc := h.cd.contDiffAt (h.op.mem_nhds hz)
  have hd := hc.differentiableAt (by decide)
  have hp (j : Fin 4) := (contDiffAt_pderiv4 (n := 1) j hc
    (by decide)).differentiableAt one_ne_zero
  have he (j : Fin 4) : A.logD j =ᶠ[𝓝 z] fun u => pderiv4 j A.Ω u / A.Ω u := by
    filter_upwards [h.op.mem_nhds hz] with u hu using h.logD_eq hu j
  rw [pderiv4_eq_of_eventuallyEq (he i),pderiv4_eq_of_eventuallyEq (he 1),
    pderiv4_div_of_ne (hp i) hd (h.pos z hz).ne',pderiv4_div_of_ne (hp 1) hd (h.pos z hz).ne',
    pderiv4_comm 1 i hc,mul_comm (pderiv4 i A.Ω z)]

lemma Chart.diff (h : A.Chart U) (hz : z ∈ U) (i : Fin 4) :
    DifferentiableAt ℝ (A.logD i) z ∧ DifferentiableAt ℝ (A.xx i) z ∧
    DifferentiableAt ℝ (A.xy i) z ∧ DifferentiableAt ℝ (A.yx i) z ∧
    DifferentiableAt ℝ (A.yy i) z := by
  have hu := h.op.mem_nhds hz
  have hp {f : Vec4 → ℝ} (hf : ContDiffOn ℝ 2 f U) :=
    (contDiffAt_pderiv4 (n := 1) i (hf.contDiffAt hu) (by decide)).differentiableAt one_ne_zero
  have hd {f : Vec4 → ℝ} (hf : ContDiffOn ℝ 2 f U) :=
    (hf.contDiffAt hu).differentiableAt (by decide)
  have hd' : DifferentiableAt ℝ A.det z :=
    ((hd h.cl).mul (hd h.cn)).sub ((hd h.cm).pow 2)
  have hx : DifferentiableAt ℝ A.x z := diffAt_div4 (hd h.cn) hd' (h.area _ hz).ne'
  have hy : DifferentiableAt ℝ A.y z := diffAt_div4 (hd h.cm).neg hd' (h.area _ hz).ne'
  have hw : DifferentiableAt ℝ A.w z := diffAt_div4 (hd h.cl) hd' (h.area _ hz).ne'
  exact ⟨diffAt_div4 (hp h.cq) ((hd h.cq).const_mul 2) (mul_ne_zero (by norm_num) (h.nz hz)),
    diffAt_div4 ((hx.mul (hp h.cl)).add (hy.mul (hp h.cm))) (differentiableAt_const 2) (by norm_num : (2:ℝ) ≠ 0),
    diffAt_div4 ((hx.mul (hp h.cm)).add (hy.mul (hp h.cn))) (differentiableAt_const 2) (by norm_num : (2:ℝ) ≠ 0),
    diffAt_div4 ((hy.mul (hp h.cl)).add (hw.mul (hp h.cm))) (differentiableAt_const 2) (by norm_num : (2:ℝ) ≠ 0),
    diffAt_div4 ((hy.mul (hp h.cm)).add (hw.mul (hp h.cn))) (differentiableAt_const 2) (by norm_num : (2:ℝ) ≠ 0)⟩

def div (A : Base) (i : Fin 4) (u v : Vec4 → ℝ) (z : Vec4) :=
  pderiv4 2 u z + pderiv4 3 v z + A.tr 2 z * u z + A.tr 3 z * v z - A.contract i z

lemma Chart.ricci (h : A.Chart U) (hz : z ∈ U) (i : Fin 4)
    (u v : Vec4 → ℝ)
    (hc : ∀ y ∈ U, christoffel4 A.metric y 0 i 1 = 0 ∧
      christoffel4 A.metric y 1 i 1 = A.logD i y ∧
      christoffel4 A.metric y 2 i 1 = u y ∧ christoffel4 A.metric y 3 i 1 = v y)
    (hq : A.quadratic z i =
      A.tr 1 z * A.logD i z + A.tr 2 z * u z + A.tr 3 z * v z - A.contract i z) :
    ricci4 (jetDoubleNullMetric4 A.jet) z 1 i =
      A.div i u v z - pderiv4 i (A.tr 1) z +
      A.tr 1 z * A.logD i z - pderiv4 1 (A.logD i) z := by
  have hp (d e j : Fin 4) (f : Vec4 → ℝ) (hf : ∀ y ∈ U, christoffel4 A.metric y d e 1 = f y) :
      pderiv4 j (fun y => christoffel4 A.metric y d e 1) z = pderiv4 j f z :=
    pderiv4_eq_of_eventuallyEq (by filter_upwards [h.op.mem_nhds hz] with y hy using hf y hy) _
  obtain ⟨hl,ha,_,_,hb⟩ := h.diff hz 1
  rw [ricci4_congr_open h.op (fun _ hy => h.jet_eq hy) hz,ricci4]
  simp only [riemann4,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  unfold quadratic at hq
  simp only [Finset.sum_sub_distrib] at hq
  rw [hq,Fin.sum_univ_four,Fin.sum_univ_four,div,
    hp 0 i 0 (fun _ => 0) (fun y hy => (hc y hy).1),
    hp 1 i 1 _ (fun y hy => (hc y hy).2.1),
    hp 2 i 2 _ (fun y hy => (hc y hy).2.2.1),
    hp 3 i 3 _ (fun y hy => (hc y hy).2.2.2),
    hp 0 0 i (fun _ => 0) (fun _ hy => (h.ray hy).1),
    hp 1 1 i (fun y => 2 * A.logD 1 y) (fun _ hy => (h.ray hy).2.1),
    hp 2 2 i _ (fun _ hy => (h.ray hy).2.2.1),
    hp 3 3 i _ (fun _ hy => (h.ray hy).2.2.2),
    pderiv4_const,pderiv4_const,pderiv4_const_mul hl,← h.comm hz]
  unfold tr
  rw [pderiv4_add ha hb]
  ring

lemma Chart.ricci_x (h : A.Chart U) (hz : z ∈ U) :
    ricci4 (jetDoubleNullMetric4 A.jet) z 1 2 =
      A.div 2 (A.xx 1) (A.yx 1) z - pderiv4 2 (A.tr 1) z +
      A.tr 1 z * A.logD 2 z - pderiv4 1 (A.logD 2) z :=
  h.ricci hz 2 _ _ (fun _ hy => h.angular_x hy) (h.quad_x hz)

lemma Chart.ricci_y (h : A.Chart U) (hz : z ∈ U) :
    ricci4 (jetDoubleNullMetric4 A.jet) z 1 3 =
      A.div 3 (A.xy 1) (A.yy 1) z - pderiv4 3 (A.tr 1) z +
      A.tr 1 z * A.logD 3 z - pderiv4 1 (A.logD 3) z :=
  h.ricci hz 3 _ _ (fun _ hy => h.angular_y hy) (h.quad_y hz)

end Base

end OpticalRicci

/-! ## A primitive for the torsion constraint with arbitrary positive area -/

namespace Base

variable {A : Base} {U : Set Vec4} {z : Vec4}

/-- Density times the lapse-corrected shift. The factor r may be divided by
any reference area independent of the generator parameter. -/
def torsion (A : Base) (r : Vec4 → ℝ) (i : Fin 4) (P : Vec4 → ℝ) (z : Vec4) :=
  r z * (P z / (4 * A.Ω z ^ 2) + A.logD i z)

def gradient (A : Base) (r : Vec4 → ℝ) (i : Fin 4) (u v : Vec4 → ℝ) (z : Vec4) :=
  r z * (2 * pderiv4 i (A.logD 1) z + pderiv4 i (A.tr 1) z - A.div i u v z)

def drift (A : Base) (z : Vec4) :=
  2 * pderiv4 1 A.Ω z / A.Ω z -
    (A.n z * pderiv4 1 A.l z + A.l z * pderiv4 1 A.n z - 2 * A.m z * pderiv4 1 A.m z) /
      (2 * A.det z)

lemma drift_eq (A : Base) (z : Vec4) : A.drift z =
    2 * pderiv4 1 A.Ω z / A.Ω z - A.tr 1 z := by
  simp only [drift,tr,xx,yy,x,y,w,div_eq_mul_inv,mul_inv_rev]
  ring

variable {P r : Vec4 → ℝ}

lemma Chart.transport (h : A.Chart U) (hz : z ∈ U)
    (i : Fin 4) (u v : Vec4 → ℝ)
    (he : ricci4 (jetDoubleNullMetric4 A.jet) z 1 i =
      A.div i u v z - pderiv4 i (A.tr 1) z +
      A.tr 1 z * A.logD i z - pderiv4 1 (A.logD i) z)
    (hp : DifferentiableAt ℝ P z) (hr : DifferentiableAt ℝ r z)
    (hv : pderiv4 1 r z = r z * A.tr 1 z)
    (hy : pderiv4 1 P z = A.drift z * P z -
      4 * A.Ω z^2 * ricci4 (jetDoubleNullMetric4 A.jet) z 1 i) :
    pderiv4 1 (A.torsion r i P) z = A.gradient r i u v z := by
  have hd := (h.cd.contDiffAt (h.op.mem_nhds hz)).differentiableAt (by decide)
  have hn := (h.pos _ hz).ne'
  have hf : DifferentiableAt ℝ (fun u => P u / (4 * A.Ω u^2)) z := diffAt_div4 hp ((hd.pow 2).const_mul 4)
    (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (pow_ne_zero _ hn))
  have hl := (h.diff hz i).1
  unfold torsion gradient
  rw [pderiv4_mul hr (hf.fun_add hl),pderiv4_add hf hl,
    pderiv4_div_four_sq hp hd hn,hv,hy,he,drift_eq,h.comm hz]
  field_simp [hn]
  ring

end Base

end TruthMines.SubextremalKerrHorizonGluing.Optics
