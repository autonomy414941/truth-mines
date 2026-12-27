module

public import TruthMines.Results.SubextremalKerrHorizonGluing.FixedTailGeometry

/-! Express the actual Kerr tail with the common round determinant density. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Correction Pulse TruthMines.BlackHoleUniqueness

def roundShapeScale (b : ℝ) := (1+b^2)/4
def roundRadiusScale (b : ℝ) := Real.sqrt (4/(1+b^2))

lemma roundShapeScale_pos (b : ℝ) : 0<roundShapeScale b := by unfold roundShapeScale; positivity
lemma roundRadiusScale_pos (b : ℝ) : 0<roundRadiusScale b := Real.sqrt_pos.mpr (by positivity)

lemma roundScale_reconstruct (b : ℝ) : (roundRadiusScale b)^2*roundShapeScale b=1 := by
  rw [roundRadiusScale,Real.sq_sqrt (by positivity),roundShapeScale]
  field_simp [show (1+b^2:ℝ)≠0 by positivity]

lemma roundScale_det (b : ℝ) (p : Pt2) :
    (roundShapeScale b)^2*unitKerrHorDet b p=(roundAreaWeight2 p)^2 := by
  unfold roundShapeScale unitKerrHorDet roundAreaWeight2
  field_simp [show (1+b^2:ℝ)≠0 by positivity,one_add_normSq2_ne_zero p]
  ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : ℕ} (pack : WindowPack ℝ s 2) (b κ ε : ℝ) (R S : Bool→Data X)

def roundTailRadius (c : Bool) (x : X) (z : Vec4) :=
  roundRadiusScale b*fixedTail pack b κ c (R c) (S c) ε x z 0

def roundTailSpeed (c : Bool) (x : X) (z : Vec4) :=
  roundRadiusScale b*fixedTail pack b κ c (R c) (S c) ε x z 1

def roundTailShape (c : Bool) (i : Fin 3) (z : Vec4) :=
  roundShapeScale b*sacAngular pack b c ε i z

theorem roundTail_reconstruct (c : Bool) (x : X) (i : Fin 3) (z : Vec4) :
    (roundTailRadius pack b κ ε R S c x z)^2*roundTailShape pack b ε c i z=
      tailMetric pack b κ ε R S c x i z := by
  unfold roundTailRadius roundTailShape tailMetric
  rw [mul_pow]
  calc _=(roundRadiusScale b)^2*roundShapeScale b*
        ((fixedTail pack b κ c (R c) (S c) ε x z 0)^2*sacAngular pack b c ε i z) := by ring
    _=_ := by rw [roundScale_reconstruct,one_mul]

variable {pack b κ ε R S}
    (h : FixedTail pack b κ ε R S)

include h in
lemma roundTailRadius_rep (c : Bool) :
    Rep (sacPatch c) s (roundTailRadius pack b κ ε R S c) :=
  (h.rep c 0).scale (roundRadiusScale b)

include h in
lemma roundTailSpeed_rep (c : Bool) :
    Rep (sacPatch c) s (roundTailSpeed pack b κ ε R S c) :=
  (h.rep c 1).scale (roundRadiusScale b)

include h in
lemma roundTailShape_rep (c : Bool) (i : Fin 3) :
    Rep (X:=X) (sacPatch c) s (fun _=>roundTailShape pack b ε c i) := by
  fin_cases i
  · exact (h.coeff c).xx.scale _
  · exact (h.coeff c).xy.scale _
  · exact (h.coeff c).yy.scale _

include h in
lemma roundTailRadius_lower (c : Bool) :
    Lower (sacPatch c) (roundTailRadius pack b κ ε R S c) :=
  (h.lower c).scale (roundRadiusScale_pos b)

include h in
lemma roundTailSpeed_lower (c : Bool) :
    CutLower c (onCut (fun _=>35/2) (roundTailSpeed pack b κ ε R S c)) := by
  obtain ⟨d,hd,he⟩ := h.speed c
  exact ⟨roundRadiusScale b*d,mul_pos (roundRadiusScale_pos b) hd,
    he.mono fun x hx p hp=>mul_le_mul_of_nonneg_left (hx p hp) (roundRadiusScale_pos b).le⟩

include h in
lemma roundTailShape_det (c : Bool) {z : Vec4} (hz : z∈cylH4 17 21) :
    roundTailShape pack b ε c 0 z*roundTailShape pack b ε c 2 z-
      (roundTailShape pack b ε c 1 z)^2=(roundAreaWeight2 (angle z))^2 := by
  have he : sacAngular pack b c ε 0 z*sacAngular pack b c ε 2 z-
      (sacAngular pack b c ε 1 z)^2=referenceDet b z :=
    normalizeAngular_det (unitKerrHorDet_pos b _) (h.rawpos c z hz)
  unfold roundTailShape
  calc _=(roundShapeScale b)^2*(sacAngular pack b c ε 0 z*sacAngular pack b c ε 2 z-
      (sacAngular pack b c ε 1 z)^2) := by ring
    _=_ := by rw [he]; exact roundScale_det b (angle z)

include h in
lemma roundTailRadius_first (c : Bool) :
    ∀ᶠ x in 𝓝 0,∀ z∈cylH4 17 21,
      pderiv4 1 (roundTailRadius pack b κ ε R S c x) z=roundTailSpeed pack b κ ε R S c x z := by
  filter_upwards [h.solution] with x hx z hz
  have hd := ((contDiffOn_pi.mp (hx c).regular 0).contDiffAt
    ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by norm_cast)
  unfold roundTailRadius roundTailSpeed
  rw [pderiv4_const_mul hd,(hx c).first z hz]

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

