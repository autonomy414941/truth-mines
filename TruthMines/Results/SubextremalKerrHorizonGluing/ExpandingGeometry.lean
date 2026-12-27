module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LapseMatching
public import TruthMines.Results.SubextremalKerrHorizonGluing.ShapeJunctionGeometry

/-!
# Geometry of a strictly expanding optical collar

This packages only already existing optical fields and their exact
constraints. The junction below will be obtained by the constructive
positive-speed and positive-metric interpolation, not by assuming an
extension of the collar.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure ExpandingGeometry (P : Patch) (s : ℕ) (Ω φ L M N : Field X) : Prop where
  lapse : Rep P s Ω
  radius : Rep P s φ
  xx : Rep P s L
  xy : Rep P s M
  yy : Rep P s N
  lapseFixed : Fixed Ω
  radiusFixed : Fixed φ
  xxFixed : Fixed L
  xyFixed : Fixed M
  yyFixed : Fixed N
  lapsePos : Lower P Ω
  radiusPos : Lower P φ
  speedPos : Lower P (partialField 1 φ)
  xxPos : Lower P L
  detPos : Lower P (area L M N)
  detEq : ∀ᶠ x in 𝓝 (0:X),∀ z∈P.face,area L M N x z=(roundWeight4 z)^2
  ray : ∀ᶠ x in 𝓝 (0:X),∀ z∈P.face,ricci4 (jetDoubleNullMetric4
    (stage0JetData4 (Ω x) (fun w=>φ x w^2*L x w) (fun w=>φ x w^2*M x w)
      (fun w=>φ x w^2*N x w))) z 1 1=0

namespace ExpandingGeometry

variable {P Q : Patch} {s : ℕ} {Ω φ L M N : Field X}

lemma speed (h : ExpandingGeometry P s Ω φ L M N) : Rep P s (partialField 1 φ) :=
  h.radius.time (h.radius.diffFixed h.radiusFixed)

lemma speedFixed (h : ExpandingGeometry P s Ω φ L M N) :
    ∀ᶠ x in 𝓝 (0:X),∀ z∈cylH4 P.lo P.hi,
    partialField 1 φ x (projH4 z)=partialField 1 φ x z := by
  filter_upwards [h.radius.smoothFixed (k:=1) (by omega) h.radiusFixed] with x hcd z hz
  have hp := (Patch.project (P:=P) hz).1
  have hd := (hcd.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hp)).differentiableAt one_ne_zero
  have he := pderiv4_comp_projH4_ne_zero hd (by decide : (1:Fin 4)≠0)
  rw [show (fun z=>φ x (projH4 z))=φ x from funext (h.radiusFixed x)] at he
  exact he.symm

def speedField (φ : Field X) : Field X :=
  fun x z=>partialField 1 φ x (projH4 z)

lemma speedField_fixed : Fixed (speedField φ) := by
  intro x z; simp [speedField,projH4_idem]

lemma speedField_rep (h : ExpandingGeometry P s Ω φ L M N) : Rep P s (speedField φ) := by
  apply h.speed.congr
  filter_upwards [near_face (P:=P) (X:=X)] with q hq
  simp [speedField,projH4_eq_self hq.2]

lemma speedField_lower (h : ExpandingGeometry P s Ω φ L M N) : Lower P (speedField φ) := by
  apply h.speedPos.congr
  filter_upwards [near_face (P:=P) (X:=X)] with q hq
  simp [speedField,projH4_eq_self hq.2]

lemma restrict (h : ExpandingGeometry P s Ω φ L M N)
    (hc : P.chart=Q.chart) (hsub : Q.face⊆P.face) :
    ExpandingGeometry Q s Ω φ L M N :=
  ⟨h.lapse.restrictPatch hc hsub,h.radius.restrictPatch hc hsub,
    h.xx.restrictPatch hc hsub,h.xy.restrictPatch hc hsub,h.yy.restrictPatch hc hsub,
    h.lapseFixed,h.radiusFixed,h.xxFixed,h.xyFixed,h.yyFixed,h.lapsePos.restrictPatch hsub,
    h.radiusPos.restrictPatch hsub,h.speedPos.restrictPatch hsub,h.xxPos.restrictPatch hsub,
    h.detPos.restrictPatch hsub,h.detEq.mono (fun x hx z hz=>hx z (hsub hz)),
    h.ray.mono (fun x hx z hz=>hx z (hsub hz))⟩

lemma opticalPiece (h : ExpandingGeometry P s Ω φ L M N) :
    OpticalPiece P s Ω (fun x z=>φ x z^2*L x z) (fun x z=>φ x z^2*M x z) (fun x z=>φ x z^2*N x z) := by
  have hR := h.radius.squared
  have hDet : Lower P (area (fun x z=>φ x z^2*L x z)
      (fun x z=>φ x z^2*M x z) (fun x z=>φ x z^2*N x z)) := by
    apply (h.radiusPos.sq.sq.mul h.detPos).congr
    filter_upwards with q
    unfold area; ring
  refine ⟨⟨Order.of_rep h.lapse le_rfl (by omega),Order.of_rep (hR.mul h.xx) le_rfl (by omega),
    Order.of_rep (hR.mul h.xy) le_rfl (by omega),Order.of_rep (hR.mul h.yy) le_rfl (by omega),
    h.lapsePos,h.radiusPos.sq.mul h.xxPos,hDet⟩,h.lapseFixed,?_,?_,?_,h.ray⟩
  all_goals intro x z <;> simp [h.radiusFixed x z,h.xxFixed x z,h.xyFixed x z,h.yyFixed x z]

end ExpandingGeometry
end TruthMines.SubextremalKerrHorizonGluing.Collar

