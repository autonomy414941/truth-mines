module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralControlAssembly

/-! A constant positive incoming-normal boost leaves the expanding vacuum optical constraint invariant. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch} {s : ℕ}
    {Ω φ L M N : Field X}

theorem ExpandingGeometry.boost (h : ExpandingGeometry P s Ω φ L M N) {ν : ℝ} (hν : 0<ν) :
    ExpandingGeometry P s (fun x z=>ν*Ω x z) φ L M N := by
  refine ⟨h.lapse.scale ν,h.radius,h.xx,h.xy,h.yy,(fun x z=>by rw [h.lapseFixed x z]),h.radiusFixed,
    h.xxFixed,h.xyFixed,h.yyFixed,h.lapsePos.scale hν,h.radiusPos,h.speedPos,h.xxPos,h.detPos,h.detEq,?_⟩
  have hD : Fixed (area L M N) := fun x z=>by simp [area,h.xxFixed x z,h.xyFixed x z,h.yyFixed x z]
  filter_upwards [h.lapse.smoothFixed (k:=2) (by omega) h.lapseFixed,
    h.radius.smoothFixed (k:=2) (by omega) h.radiusFixed,h.xx.smoothFixed (k:=2) (by omega) h.xxFixed,
    h.xy.smoothFixed (k:=2) (by omega) h.xyFixed,h.yy.smoothFixed (k:=2) (by omega) h.yyFixed,
    fixed_pos_on_cyl h.lapseFixed h.lapsePos,fixed_pos_on_cyl h.radiusFixed h.radiusPos,
    fixed_pos_on_cyl h.xxFixed h.xxPos,fixed_pos_on_cyl hD h.detPos,
    roundDet_time h.xx h.xy h.yy h.xxFixed h.xyFixed h.yyFixed h.detEq,h.ray] with x hΩ hφ hL hM hN hΩp hφp hLp hDp hDt hR z hz
  have hD' (w : Vec4) (hw : w∈cylH4 P.lo P.hi) (hw0 : w 0=0) :=
    hDt w ⟨hw,hw0⟩
  have hR' := hR z hz
  rw [ricci4_stage0_one_one hΩ hφ hL hM hN hΩp hφp hLp hDp hD' hz.1 hz.2] at hR'
  rw [ricci4_stage0_one_one (contDiffOn_const.mul hΩ) hφ hL hM hN
    (fun z hz=>mul_pos hν (hΩp z hz)) hφp hLp hDp hD' hz.1 hz.2,
    pderiv4_const_mul ((hΩ.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt (by norm_num))]
  have he : 2*(ν*pderiv4 1 (Ω x) z)/(ν*Ω x z)=2*pderiv4 1 (Ω x) z/Ω x z := by
    field_simp [hν.ne',(hΩp z hz.1).ne']
  rwa [he]

namespace RayFields

def boost (F : RayFields X) (ν : ℝ) : RayFields X :=
  ⟨fun x z=>ν*F.Ω x z,F.φ,F.S⟩

theorem Pair.boost {F : Bool→RayFields X} {l u : ℝ} {s : ℕ}
    (h : Pair F l u s) {ν : ℝ} (hν : 0<ν) :
    Pair (fun c=>(F c).boost ν) l u s := by
  refine ⟨fun c=>ExpandingGeometry.boost (h.geo c) hν,?_,?_⟩
  · filter_upwards [h.stereo] with x hx c p hp h0 h1
    let h' := hx c p hp h0 h1
    exact ⟨fun t ht=>congrArg (ν*·) (h'.lapse t ht),h'.radius,h'.shape⟩
  · filter_upwards [h.turn] with x hx c p hp
    let h' := hx c p hp
    exact ⟨fun t ht=>congrArg (ν*·) (h'.lapse t ht),h'.radius,h'.shape⟩

end RayFields
end TruthMines.SubextremalKerrHorizonGluing.Collar
