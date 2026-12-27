module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalContraction
public import TruthMines.Results.SubextremalKerrHorizonGluing.ShiftTransport

/-!
# The angular constraint as a covariant divergence on each section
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

end TruthMines.SubextremalKerrHorizonGluing.Optics
