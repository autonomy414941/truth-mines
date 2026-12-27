module

public import TruthMines.Results.SubextremalKerrHorizonGluing.FixedSacrificialTail

/-!
# The intrinsic vacuum optical seed of the fixed expanding tail
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {s : ℕ} {pack : WindowPack ℝ s 2} {b κ ε : ℝ} {R S : Bool→Data X}
  (h : FixedTail pack b κ ε R S)

include h in
lemma FixedTail.regular (c : Bool) {k : ℕ} (hk : k≤s+2) :
    ContDiffOn ℝ (k:WithTop ℕ∞) (sacLapse κ) (cylH4 17 21) ∧
    ∀ i,ContDiffOn ℝ (k:WithTop ℕ∞) (sacAngular pack b c ε i) (cylH4 17 21) := by
  have hc := h.coeff c
  refine ⟨(hc.lapse.smoothFixed hk (fun _=>sacLapse_proj κ)).self_of_nhds,fun i=>?_⟩
  fin_cases i
  · exact (hc.xx.smoothFixed hk (fun _=>sacAngular_proj pack b c ε 0)).self_of_nhds
  · exact (hc.xy.smoothFixed hk (fun _=>sacAngular_proj pack b c ε 1)).self_of_nhds
  · exact (hc.yy.smoothFixed hk (fun _=>sacAngular_proj pack b c ε 2)).self_of_nhds

include h in
lemma FixedTail.shapePositive (c : Bool) :
    (∀ z∈cylH4 17 21,0<sacAngular pack b c ε 0 z) ∧
      ∀ z∈cylH4 17 21,0<sacAngular pack b c ε 0 z*sacAngular pack b c ε 2 z-
        (sacAngular pack b c ε 1 z)^2 := by
  have hL := (near_iff.mp (h.coeff c).elliptic.pos).self_of_nhds
  have hD := (near_iff.mp (h.coeff c).det.pos).self_of_nhds
  exact ⟨fun z hz=>by simpa [sacAngular_proj] using hL _ (Patch.project (P:=sacPatch c) hz),
    fun z hz=>by simpa [area,sacAngular_proj] using hD _ (Patch.project (P:=sacPatch c) hz)⟩

def tailMetric (pack : WindowPack ℝ s 2) (b κ ε : ℝ) (R S : Bool→Data X)
    (c : Bool) (x : X) (i : Fin 3) (z : Vec4) :=
  (fixedTail pack b κ c (R c) (S c) ε x z 0)^2*sacAngular pack b c ε i z

include h

lemma FixedTail.metric_rep (c : Bool) (i : Fin 3) :
    Rep (sacPatch c) s (fun x=>tailMetric pack b κ ε R S c x i) := by
  have hY := (h.rep c 0).squared
  fin_cases i
  · exact hY.mul (h.coeff c).xx
  · exact hY.mul (h.coeff c).xy
  · exact hY.mul (h.coeff c).yy

theorem FixedTail.metric_seed (c : Bool) :
    Seed (sacPatch c) s (fun (_:X)=>sacLapse κ) (fun x=>tailMetric pack b κ ε R S c x 0)
      (fun x=>tailMetric pack b κ ε R S c x 1) (fun x=>tailMetric pack b κ ε R S c x 2) := by
  have hY := h.lower c
  have hC := h.coeff c
  refine ⟨Order.of_rep hC.lapse le_rfl (by omega),
    Order.of_rep (h.metric_rep c 0) le_rfl (by omega),
    Order.of_rep (h.metric_rep c 1) le_rfl (by omega),
    Order.of_rep (h.metric_rep c 2) le_rfl (by omega),
    hC.pos,hY.sq.mul hC.elliptic,?_⟩
  apply ((hY.sq.sq).mul hC.det).congr
  exact Eventually.of_forall fun q=>by simp only [area,tailMetric]; ring

theorem FixedTail.metric_ray (c : Bool) (hs : 1≤s) :
    ∀ᶠ x in 𝓝 0,∀ z∈cylH4 17 21,z 0=0→
      ricci4 (jetDoubleNullMetric4 (stage0JetData4 (sacLapse κ)
        (tailMetric pack b κ ε R S c x 0) (tailMetric pack b κ ε R S c x 1)
        (tailMetric pack b κ ε R S c x 2))) z 1 1=0 := by
  have hp := h.shapePositive c
  have hr := h.regular c (k:=2) (by omega)
  filter_upwards [h.solution,near_iff.mp (h.lower c).pos] with x hY hR
  have hRp (z : Vec4) (hz : z∈cylH4 17 21) : 0<fixedTail pack b κ c (R c) (S c) ε x z 0 := by
    rw [← (hY c).projected z]
    exact hR _ (Patch.project (P:=sacPatch c) hz)
  intro z hz hz0
  exact (hY c).ray (by omega) hr.1 (hr.2 0) (hr.2 1) (hr.2 2)
    (fun _ _=>Real.exp_pos _) hRp hp.1 hp.2 (fun w hw _=>h.detderiv c w hw) hz hz0

lemma FixedTail.metric_proj (c : Bool) :
    ∀ᶠ x in 𝓝 0,∀ i z,tailMetric pack b κ ε R S c x i (projH4 z)=tailMetric pack b κ ε R S c x i z := by
  filter_upwards [h.solution] with x hx i z
  rw [tailMetric,tailMetric,(hx c).projected,sacAngular_proj]

theorem FixedTail.stereo
    (hI : ∀ᶠ x in 𝓝 0,∀ c p,1/4<normSq2 p→normSq2 p<4→
      R c x p=R (!c) x (stereoTransition2 p) ∧ S c x p=S (!c) x (stereoTransition2 p)) :
    ∀ᶠ x in 𝓝 0,∀ c z,z∈annulusCylH4 17 21 (1/4)→
      fixedTail pack b κ c (R c) (S c) ε x z=
        fixedTail pack b κ (!c) (R (!c)) (S (!c)) ε x (stereoTransition4 z) := by
  filter_upwards [h.solution,hI] with x hY hI c z hz
  have hN := h.regular c (k:=1) (by omega)
  have hS := h.regular (!c) (k:=1) (by omega)
  apply (hY c).stereo (by omega) (hY (!c)) (by norm_num) hN.1 hS.1 hN.2 hS.2
    (fun _ _=>Real.exp_pos _) (h.shapePositive c).2 (h.shapePositive (!c)).2
    (fun w _=>by simp [sacLapse,stereoTransition4]) ?_ ?_ hz
  · intro w hw
    exact sacAngular_stereo pack b c ε (by have := hw.2; change 1/4<normSq2 (angle w) at this; linarith)
      (h.rawpos (!c) _ (stereoTransition4_mem_cylH4_of_annulus hw).1).ne'
  · intro w hw hw0 hw1
    have hp : 1/4<normSq2 (angle w) := hw.2
    have hq : normSq2 (angle w)<4 := hw.1.2
    obtain ⟨hR,hS⟩ := hI c (angle w) hp hq
    simp only [sacTerminal,angle,mkVec4_two,mkVec4_three]
    change ![R c x (angle w),S c x (angle w)]=
      ![R (!c) x (angle (stereoTransition4 w)),S (!c) x (angle (stereoTransition4 w))]
    rw [angle_stereo,hR,hS]

theorem FixedTail.turn (hev : ∀ i,(pack.W i).EvenAmplitudes)
    (hI : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→
      R c x (halfTurn2 p)=R c x p ∧ S c x (halfTurn2 p)=S c x p) :
    ∀ᶠ x in 𝓝 0,∀ c z,z∈cylH4 17 21→
      fixedTail pack b κ c (R c) (S c) ε x (halfTurnPolar4 z)=
        fixedTail pack b κ c (R c) (S c) ε x z := by
  filter_upwards [h.solution,hI] with x hY hI c z hz
  have hr := h.regular c (k:=1) (by omega)
  apply (hY c).turn (by omega) (by norm_num) hr.1 hr.2 (fun _ _=>Real.exp_pos _)
    (h.shapePositive c).2 (fun w _=>by simp [sacLapse,halfTurnPolar4])
    (fun w _ i=>sacAngular_turn pack b hev c ε i w) ?_ hz
  intro w hw hw0 hw1
  obtain ⟨hR,hS⟩ := hI c (angle w) hw.2
  simp only [sacTerminal,angle,mkVec4_two,mkVec4_three]
  change ![R c x (angle w),S c x (angle w)]=
    ![R c x (angle (halfTurnPolar4 w)),S c x (angle (halfTurnPolar4 w))]
  rw [angle_turn,hR,hS]

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
