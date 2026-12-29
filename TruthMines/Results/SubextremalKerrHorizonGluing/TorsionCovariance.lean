module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalTorsion

/-!
# Covariance of the exact torsion forcing

On a generator-preserving angular change of coordinates, the
density-normalized shift forcing is a true angular covector.
This follows directly from the actual four-dimensional Ricci
pullback and the scalar chain rule for the lapse, without a
coordinate-dependent divergence ansatz.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix Finset
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Base

open TruthMines.BlackHoleUniqueness

def intrinsicForce (A : Base) (r : Vec4→ℝ) (i : Fin 4) (z : Vec4) :=
  r z*(pderiv4 i (A.logD 1) z+A.tr 1 z*A.logD i z-ricci4 A.metric z 1 i)

variable {A B : Base} {U V : Set Vec4} {Φ : Vec4→Vec4} {z : Vec4}

theorem Chart.gradient_eq_force (h : A.Chart U) (hz : z∈U) (r : Vec4→ℝ) :
    A.gradient (fun w=>r w) 2 (A.xx 1) (A.yx 1) z=intrinsicForce A r 2 z ∧
    A.gradient (fun w=>r w) 3 (A.xy 1) (A.yy 1) z=intrinsicForce A r 3 z := by
  have hx := h.ricci_x hz
  have hy := h.ricci_y hz
  rw [ricci4_congr_open h.op (fun _ hq=>h.jet_eq hq) hz 1 2,h.comm hz 2] at hx
  rw [ricci4_congr_open h.op (fun _ hq=>h.jet_eq hq) hz 1 3,h.comm hz 3] at hy
  unfold gradient intrinsicForce
  constructor
  · linear_combination r z*hx
  · linear_combination r z*hy

lemma Chart.logD_pullback (ha : A.Chart U) (hb : B.Chart V)
    (hm : MapsTo Φ U V) (hΦ : ContDiffOn ℝ 3 Φ U)
    (he : EqOn A.Ω (fun w=>B.Ω (Φ w)) U) (hz : z∈U) (i : Fin 4) :
    A.logD i z=∑ j : Fin 4,B.logD j (Φ z)*jacobianMat4 Φ z j i := by
  have hD := (hΦ.contDiffAt (ha.op.mem_nhds hz)).differentiableAt (by norm_num)
  have hd := (hb.cd.contDiffAt (hb.op.mem_nhds (hm hz))).differentiableAt (by norm_num)
  have he' : A.Ω =ᶠ[𝓝 z] fun w=>B.Ω (Φ w) := by
    filter_upwards [ha.op.mem_nhds hz] with w hw using he hw
  rw [ha.logD_eq hz i,pderiv4_eq_of_eventuallyEq he',pderiv4_comp_vec4 hd hD,he hz,Finset.sum_div]
  simp_rw [hb.logD_eq (hm hz)]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma Chart.logD_time_pullback (ha : A.Chart U) (hb : B.Chart V)
    (hm : MapsTo Φ U V) (hΦ : ContDiffOn ℝ 3 Φ U)
    (he : EqOn A.Ω (fun w=>B.Ω (Φ w)) U)
    (hcol : ∀ w∈U,∀ j : Fin 4,jacobianMat4 Φ w j 1=if j=1 then 1 else 0) :
    EqOn (A.logD 1) (fun w=>B.logD 1 (Φ w)) U := by
  intro w hw
  rw [ha.logD_pullback hb hm hΦ he hw 1]
  simp [hcol w hw]

theorem Chart.force_pullback (ha : A.Chart U) (hb : B.Chart V)
    (hm : MapsTo Φ U V) (hΦ : ContDiffOn ℝ 3 Φ U)
    (hΩ : EqOn A.Ω (fun w=>B.Ω (Φ w)) U)
    (hmetric : EqOn A.metric (pullbackSym2_4 Φ B.metric) U)
    (hcol : ∀ w∈U,∀ j : Fin 4,jacobianMat4 Φ w j 1=if j=1 then 1 else 0)
    (htr : A.tr 1 z=B.tr 1 (Φ z))
    (hJ : IsUnit (jacobianMat4 Φ z).det)
    (hG : IsUnit (B.metric (Φ z)).det)
    (hz : z∈U) {r s : Vec4→ℝ} (hr : r z=s (Φ z)) (i : Fin 4) :
    intrinsicForce A r i z=∑ j : Fin 4,intrinsicForce B s j (Φ z)*jacobianMat4 Φ z j i := by
  have hD := (hΦ.contDiffAt (ha.op.mem_nhds hz)).differentiableAt (by norm_num)
  have hEq : A.logD 1 =ᶠ[𝓝 z] fun w=>B.logD 1 (Φ w) := by
    filter_upwards [ha.op.mem_nhds hz] with w hw using ha.logD_time_pullback hb hm hΦ hΩ hcol hw
  have hlog := (hb.diff (hm hz) 1).1
  have hF : pderiv4 i (A.logD 1) z=
      ∑ j : Fin 4,pderiv4 j (B.logD 1) (Φ z)*jacobianMat4 Φ z j i := by
    rw [pderiv4_eq_of_eventuallyEq hEq,pderiv4_comp_vec4 hlog hD]
  have hcd : ∀ a b : Fin 4,ContDiffOn ℝ 2 (fun w=>B.metric w a b) V :=
    contDiffOn_doubleNullMetric4 hb.cd contDiffOn_const contDiffOn_const hb.cl hb.cm hb.cn
  have hs : ∀ w∈V,(B.metric w).IsSymm := fun w _=>
    isSymm_doubleNullMetric4 B.Ω (fun _=>0) (fun _=>0) B.l B.m B.n w
  have hRic : ricci4 A.metric z 1 i=
      ∑ j : Fin 4,ricci4 B.metric (Φ z) 1 j*jacobianMat4 Φ z j i := by
    rw [ricci4_congr_open ha.op hmetric hz 1 i,
      ricci4_pullback_on ha.op hb.op hm hΦ hcd hs hz hJ hG]
    simp [hcol z hz]
  rw [intrinsicForce,hr,htr,hF,ha.logD_pullback hb hm hΦ hΩ hz i,hRic]
  simp_rw [intrinsicForce,mul_assoc,← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end TruthMines.SubextremalKerrHorizonGluing.Optics.Base
