module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpandingGeometry

/-! Decompose a positive, genuinely expanding vacuum optical piece. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch} {s : ℕ}
    {Ω l m n : Field X}

theorem OpticalPiece.expanding (h : OpticalPiece P s Ω l m n) (hP : P.lo<P.hi)
    (hv : Lower P (partialField 1 (metricRadius l m n))) :
    ExpandingGeometry P s Ω (metricRadius l m n) (metricShape l m n l) (metricShape l m n m)
      (metricShape l m n n) := by
  have ho := h.seed.lapse.rep s (by omega)
  have hl := h.seed.xx.rep s (by omega)
  have hm := h.seed.xy.rep s (by omega)
  have hn := h.seed.yy.rep s (by omega)
  have hD := h.seed.det
  have hf := metricRadius_rep hP hl hm hn hD
  have hs (f : Field X) (hF : Rep P s f) := metricShape_rep hP hl hm hn hD hF
  have hfixed (f : Field X) (hF : Fixed f) := metricShape_fixed h.xxFixed h.xyFixed h.yyFixed hF
  have hdet : ∀ᶠ x in 𝓝 0,∀ z∈P.face,area (metricShape l m n l) (metricShape l m n m)
      (metricShape l m n n) x z=(roundWeight4 z)^2 :=
    (near_iff.mp hD.pos).mono fun x hx z hz=>metricShape_det x z (hx z hz)
  refine ⟨ho,hf.1,hs l hl,hs m hm,hs n hn,h.lapseFixed,
    metricRadius_fixed h.xxFixed h.xyFixed h.yyFixed,hfixed l h.xxFixed,hfixed m h.xyFixed,
    hfixed n h.yyFixed,h.seed.pos,hf.2,hv,metricShape_lower hP hl hm hn hD h.seed.elliptic,
    metricShape_det_lower hD,hdet,?_⟩
  have hDf : Fixed (area l m n) := fun x z=>by simp [area,h.xxFixed x z,h.xyFixed x z,h.yyFixed x z]
  filter_upwards [fixed_pos_on_cyl hDf hD,h.ray] with x hdx hx z hz
  let J := stage0JetData4 (Ω x) (fun z=>metricRadius l m n x z^2*metricShape l m n l x z)
      (fun z=>metricRadius l m n x z^2*metricShape l m n m x z)
      (fun z=>metricRadius l m n x z^2*metricShape l m n n x z)
  let K := stage0JetData4 (Ω x) (l x) (m x) (n x)
  have he : JetDataEqOn4 (cylH4 P.lo P.hi) J K := by
    intro w hw
    exact ⟨rfl,metricShape_reconstruct x w (hdx w hw),metricShape_reconstruct x w (hdx w hw),
      metricShape_reconstruct x w (hdx w hw),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hg := jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (fun _ hw=>projH4_mem_cylH4.mpr hw) he
  change ricci4 (jetDoubleNullMetric4 J) z 1 1=0
  rw [(ricci4_and_pderiv4_eq_on_open (isOpen_cylH4 _ _) hg).1 z hz.1]
  exact hx z hz

end TruthMines.SubextremalKerrHorizonGluing.Collar

