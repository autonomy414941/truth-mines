module

public import TruthMines.Results.SubextremalKerrHorizonGluing.BackwardAffine
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPulseVariation
public import TruthMines.Results.SubextremalKerrHorizonGluing.PulsePointwiseCalculus

/-! Vanishing first area-radius variation on the entire affine interval, including V=0. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch} {f : Field X}

lemma Rep.parametricOn (hf : Rep P 2 f)
    (hp : ∀ᶠ x in 𝓝 0,∀ z∈cylH4 P.lo P.hi,f x (projH4 z)=f x z)
    {z : Vec4} (hz : z∈cylH4 P.lo P.hi) :
    ContDiffAt ℝ 4 (Function.uncurry f) (0,z) := by
  apply (hf.joint (k:=4) (by decide) hz).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually hp,
    continuousAt_snd.eventually ((isOpen_cylH4 _ _).mem_nhds hz)] with p ha hb
  exact (ha p.2 hb).symm

lemma Rep.smoothAlong (hf : Rep P 2 f)
    (hp : ∀ᶠ x in 𝓝 0,∀ z∈cylH4 P.lo P.hi,f x (projH4 z)=f x z)
    (w : X) (z : Vec4) (hz : z∈cylH4 P.lo P.hi) :
    AtSmooth 4 (fun t=>f (t•w)) z := by
  have hl : ContDiff ℝ 4 (fun p : ℝ×Vec4=>(p.1•w,p.2)) := by fun_prop
  have hc : ContDiffAt ℝ 4 (Function.uncurry f) ((0:ℝ)•w,z) := by
    rw [zero_smul]
    exact hf.parametricOn hp hz
  exact hc.comp (0,z) hl.contDiffAt

end TruthMines.SubextremalKerrHorizonGluing.Collar

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition Collar Pulse Optics TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (c : Bool)
variable (R : X→L[ℝ] Potentials (s+8))

theorem affineRadius_variation_zero (hs : 1≤s) (w : State X s)
    {z : Vec4} (hz : z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi) (i : Fin 2) :
    variation (fun t q=>affineRadius b hb s c R (t•w) q i) z=0 := by
  let Ω:=affineLapse b hb s c (X:=X)
  let L:=fun x:State X s=>affineAngular b hb s c R x 0
  let M:=fun x:State X s=>affineAngular b hb s c R x 1
  let N:=fun x:State X s=>affineAngular b hb s c R x 2
  let Y:=affineRadius b hb s c R (X:=X)
  let P:=affinePatch b c
  have hc:=affinePulseCoeff (X:=X) b hb s c R
  have hy:=affineRadius_solution (X:=X) b hb s c R
  have hy0 (q : Vec4) (hq : q∈cylH4 P.lo P.hi) : Y 0 q 1=0 := by
    rw [show Y 0 q=affineRadius b hb s c R (0:State X s) q from rfl,affineRadius_zero b hb s c R hq]
    rfl
  have hp := (affinePositive (X:=X) b hb s c R).self_of_nhds
  have hΩp (q : Vec4) (hq : q∈cylH4 P.lo P.hi) : 0<Ω 0 q := hp.1 q hq
  have hdet (q : Vec4) (hq : q∈cylH4 P.lo P.hi) : 0<L 0 q*N 0 q-M 0 q^2 := hp.2.2 q hq
  have hΩj := ((hc.lapse.lower (r:=2) (by omega)).smoothAlong
    (Eventually.of_forall fun x q _=>affineLapse_proj b hb s c x q) w)
  have hLj := ((hc.xx.lower (r:=2) (by omega)).smoothAlong
    (Eventually.of_forall fun x q _=>affineAngular_proj b hb s c R x 0 q) w)
  have hMj := ((hc.xy.lower (r:=2) (by omega)).smoothAlong
    (Eventually.of_forall fun x q _=>affineAngular_proj b hb s c R x 1 q) w)
  have hNj := ((hc.yy.lower (r:=2) (by omega)).smoothAlong
    (Eventually.of_forall fun x q _=>affineAngular_proj b hb s c R x 2 q) w)
  have hYj (j : Fin 2) :=
    (((affineRadius_rep (X:=X) b hb s c R) j).lower (r:=2) (by omega)).smoothAlong
      (hy.mono fun _ h q _=>congrFun (h.projected q) j) w
  have hA : ContinuousOn (radiusMatrix (Ω 0) (L 0) (M 0) (N 0)) (cylH4 P.lo P.hi) := by
    have hR := (affineRegular (X:=X) b hb s c R (k:=1) (by omega)).self_of_nhds
    exact (radiusMatrix_reg (r:=0) hR.1 (hR.2 0) (hR.2 1) (hR.2 2) hΩp hdet).continuousOn
  have hz' : radiusVariation (fun t=>Y (t•w)) z=0 :=
    radiusVariation_zero (a:=P.lo) (b:=P.hi) (t:=affineTerminal b) (r:=s+2)
      (Ω:=fun t=>Ω (t•w)) (l:=fun t=>L (t•w)) (m:=fun t=>M (t•w)) (n:=fun t=>N (t•w))
      (Y:=fun t=>Y (t•w)) (affineTerminal_mem b hb c) ((Collar.along w).eventually hy)
      (fun q hq=>(hΩj q hq).of_le (by norm_num)) (fun q hq=>(hLj q hq).of_le (by norm_num))
      (fun q hq=>(hMj q hq).of_le (by norm_num)) (fun q hq=>(hNj q hq).of_le (by norm_num))
      (fun q hq j=>(hYj j q hq).of_le (by norm_num))
      (by simpa only [zero_smul] using hΩp) (by simpa only [zero_smul] using hdet)
      (fun q _=>by simpa only [zero_smul,L] using affineAngular_base_deriv (X:=X) b hb s c R 0 q)
      (fun q _=>by simpa only [zero_smul,M] using affineAngular_base_deriv (X:=X) b hb s c R 1 q)
      (fun q _=>by simpa only [zero_smul,N] using affineAngular_base_deriv (X:=X) b hb s c R 2 q)
      (by simpa only [zero_smul] using hy0) (by simpa only [zero_smul] using hA) z hz
  exact congrFun hz' i

end TruthMines.SubextremalKerrHorizonGluing.Correction
