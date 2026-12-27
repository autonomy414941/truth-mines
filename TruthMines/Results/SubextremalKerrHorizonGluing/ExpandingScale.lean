module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpandingGeometry
public import TruthMines.Results.SubextremalKerrHorizonGluing.PhysicalMetricScale

/-! Homothetic rescaling of the expanding optical data. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch} {s : ℕ}
    {Ω φ L M N : Field X}

theorem ExpandingGeometry.scale (h : ExpandingGeometry P s Ω φ L M N) {σ : ℝ} (hσ : 0<σ) :
    ExpandingGeometry P s (fun x z=>σ*Ω x z) (fun x z=>σ*φ x z) L M N := by
  have hspeed : Lower P (partialField 1 (fun x z=>σ*φ x z)) := by
    apply (h.speedPos.scale hσ).congr
    filter_upwards [h.radius.diffFixed h.radiusFixed] with q hq
    change σ*pderiv4 1 (φ q.1) q.2=pderiv4 1 (fun z=>σ*φ q.1 z) q.2
    exact (pderiv4_const_mul hq σ 1).symm
  refine ⟨h.lapse.scale σ,h.radius.scale σ,h.xx,h.xy,h.yy,
    (fun x z=>by simp [h.lapseFixed x z]),(fun x z=>by simp [h.radiusFixed x z]),
    h.xxFixed,h.xyFixed,h.yyFixed,h.lapsePos.scale hσ,h.radiusPos.scale hσ,hspeed,
    h.xxPos,h.detPos,h.detEq,?_⟩
  have hO := h.opticalPiece
  have hF (F : Field X) (hF : Fixed F) : Fixed (fun x z=>φ x z^2*F x z) :=
    fun x z=>by simp [h.radiusFixed x z,hF x z]
  let l : Field X:=fun x z=>φ x z^2*L x z
  let m : Field X:=fun x z=>φ x z^2*M x z
  let n : Field X:=fun x z=>φ x z^2*N x z
  have hdf : Fixed (area l m n) := fun x z=>by simp [area,l,m,n,h.radiusFixed x z,h.xxFixed x z,h.xyFixed x z,h.yyFixed x z]
  filter_upwards [h.lapse.smoothFixed (k:=1) (by omega) h.lapseFixed,
    (h.radius.squared.mul h.xx).smoothFixed (k:=1) (by omega) (hF L h.xxFixed),
    (h.radius.squared.mul h.xy).smoothFixed (k:=1) (by omega) (hF M h.xyFixed),
    (h.radius.squared.mul h.yy).smoothFixed (k:=1) (by omega) (hF N h.yyFixed),
    fixed_pos_on_cyl h.lapseFixed h.lapsePos,fixed_pos_on_cyl (hF L h.xxFixed) hO.seed.elliptic,
    fixed_pos_on_cyl hdf hO.seed.det,h.ray] with x hΩ hL hM hN hΩp hLp hdp hR z hz
  let J:=stage0JetData4 (Ω x) (l x) (m x) (n x)
  have hJ : JetDataContDiffOn4 1 P.lo P.hi J :=
    ⟨hΩ,hL,hM,hN,contDiffOn_const,contDiffOn_const,contDiffOn_const,contDiffOn_const,contDiffOn_const,
     contDiffOn_const,contDiffOn_const,contDiffOn_const,contDiffOn_const,contDiffOn_const,contDiffOn_const,
     contDiffOn_const,contDiffOn_const,contDiffOn_const,contDiffOn_const⟩
  have he : stage0JetData4 (fun z=>σ*Ω x z) (fun z=>(σ*φ x z)^2*L x z)
      (fun z=>(σ*φ x z)^2*M x z) (fun z=>(σ*φ x z)^2*N x z)=lengthScaleJet σ J := by
    apply doubleNullJetData4_ext_fields <;> funext z <;>
      simp [lengthScaleJet,J,l,m,n,stage0JetData4,mul_pow] <;> ring
  change ricci4 (jetDoubleNullMetric4 (stage0JetData4 (fun z=>σ*Ω x z)
    (fun z=>(σ*φ x z)^2*L x z) (fun z=>(σ*φ x z)^2*M x z) (fun z=>(σ*φ x z)^2*N x z))) z 1 1=0
  rw [he,lengthScaleJet_metric]
  have hz' := mem_jetDoubleNullDomain4_of_zero (J:=J) hz.1 hz.2 (hLp z hz.1) (hdp z hz.1)
  rw [ricci4_metricScale (pow_ne_zero 2 hσ.ne') (isOpen_jetDoubleNullDomain4 hJ)
    (fun i j=>(contDiffOn_jetDoubleNullMetric4 hJ i j).mono fun _ hw=>hw.1)
    (fun w hw=>isUnit_iff_ne_zero.mpr (det_jetDoubleNullMetric4_ne_zero hΩp hw)) hz']
  exact hR z hz

end TruthMines.SubextremalKerrHorizonGluing.Collar

