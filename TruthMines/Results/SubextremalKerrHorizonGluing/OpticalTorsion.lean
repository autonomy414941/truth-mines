module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalRicci

/-!
# A primitive for the torsion constraint with arbitrary positive area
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

lemma torsion_inj (h : A.Chart U) (hz : z ∈ U)
    (i : Fin 4) (hr : 0 < r z) {Q : Vec4 → ℝ}
    (he : A.torsion r i P z = A.torsion r i Q z) : P z = Q z :=
  (div_left_inj' (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0)
    (pow_ne_zero 2 (h.pos z hz).ne'))).mp
      (add_right_cancel (mul_left_cancel₀ hr.ne' he))

end Base

end TruthMines.SubextremalKerrHorizonGluing.Optics
