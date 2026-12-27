module

public import TruthMines.Results.SubextremalKerrHorizonGluing.TensorCut

/-!
# Differentiating the tensor assembled on a cut
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}
    {F : Samples X} {U : X → Sym2KillingH s}

structure Traces (hs : 2 ≤ s) (F : Samples X) (U : X → Sym2KillingH s) : Prop where
  smooth : ContDiff ℝ ∞ U
  read : ∀ᶠ x in 𝓝 0, DiskTensor hs (U x)
    (fun c => F 0 c x) (fun c => F 1 c x) (fun c => F 2 c x)

def Vanishes (F : Samples X) (x : X) : Prop :=
  ∀ i c p, normSq2 p < 4 → F i c x p = 0

def Slope (F : Samples X) (w : X) (Y : Bool → Pt2 → Fin 3 → ℝ) : Prop :=
  ∀ i c p, 0 < normSq2 p → normSq2 p < 4 →
    HasDerivAt (fun t : ℝ => F i c (t • w) p) (Y c p i) 0

lemma OnCut.traces (h : OnCut s F) : ∃ V : X → Sym2KillingH (s+5), Traces (by omega) F V := by
  obtain ⟨V,hv,he⟩ := h.assemble
  exact ⟨V,hv,he⟩

variable {hs : 2 ≤ s}

lemma Traces.zero (h : Traces hs F U) (h₀ : Vanishes F 0) : U 0 = 0 := by
  funext a d
  apply sub_eq_zero.mp
  apply eq_zero_of_evalChartH_eq_zero hs
  intro c p hp
  have hi : normSq2 p < 4 := by linarith
  have he := h.read.self_of_nhds.chart c p hi a d
  rw [← eval_apply,map_sub,Pi.zero_apply,Pi.zero_apply,map_zero,sub_zero]
  simpa only [readMat,killingChartOfPlanar,h₀ _ _ _ hi,mul_zero,add_zero] using he

lemma line_derivative (w : X) : HasDerivAt (fun t : ℝ => t • w) w 0 := by
  simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const w

lemma line_tendsto (w : X) : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
  simpa only [zero_smul] using (line_derivative w).continuousAt.tendsto

lemma Traces.slope (h : Traces hs F U) {w : X} {Y : Bool → Pt2 → Fin 3 → ℝ}
    (hy : Slope F w Y) (c : Bool) (a d : Fin 3) (p : Pt2)
    (hp : 0 < normSq2 p) (hi : normSq2 p < 4) :
    eval hs c p (fderiv ℝ U 0 w a d) =
      killingChartOfPlanar c (fun _ => Y c p 0) (fun _ => Y c p 1) (fun _ => Y c p 2) a d p := by
  have hu : HasDerivAt (fun t : ℝ => U (t • w)) (fderiv ℝ U 0 w) 0 := by
    have hx := (h.smooth.differentiable (by simp) ((0:ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0
      (line_derivative w)
    simpa only [zero_smul,Function.comp_def] using! hx
  have hm := (eval hs c p).hasFDerivAt.comp_hasDerivAt 0
    ((projKillingMatCLM s a d).hasFDerivAt.comp_hasDerivAt 0 hu)
  have he : (fun t : ℝ => eval hs c p (U (t • w) a d)) =ᶠ[𝓝 0]
      fun t => observe F a d c (t • w) p := by
    filter_upwards [(line_tendsto w).eventually h.read] with t ht
    exact ht.chart c p hi a d
  have ho := (((hy 0 c p hp hi).const_mul (killVecX c a p * killVecX c d p)).add
      ((hy 1 c p hp hi).const_mul
        (killVecX c a p * killVecY c d p + killVecY c a p * killVecX c d p))).add
      ((hy 2 c p hp hi).const_mul (killVecY c a p * killVecY c d p))
  exact hm.unique (ho.congr_of_eventuallyEq he)

end TruthMines.SubextremalKerrHorizonGluing.Correction
