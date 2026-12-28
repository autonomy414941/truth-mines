module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PlanarControl

/-!
# Two-chart tensoriality of the actual Sobolev directions

The stereographic identity holds for arbitrary Sobolev tensors:
the existing pointwise geometric identity depends only on the
values of the coefficients at the two descriptions of one point.
Evenness of the specific control operators follows by density
from their smooth counterparts.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar

lemma plane_stereo {s : ℕ} (hs : 2≤s) (T : Sym2KillingH s) {p : Pt2}
    (hp₁ : (1/4:ℝ)≤normSq2 p) (hp₂ : normSq2 p≤4) :
    let q := stereoTransition2 p
    let j := stereoJac2D11 p
    let k := stereoJac2D12 p
    j^2*plane hs T false 0 q+2*j*k*plane hs T false 1 q+k^2*plane hs T false 2 q=plane hs T true 0 p ∧
    j*k*plane hs T false 0 q+(k^2-j^2)*plane hs T false 1 q-j*k*plane hs T false 2 q=plane hs T true 1 p ∧
    k^2*plane hs T false 0 q-2*j*k*plane hs T false 1 q+j^2*plane hs T false 2 q=plane hs T true 2 p := by
  dsimp only
  let U : Sym2KillingL := fun a d=>SmoothSphereFn.const (eval hs true p (T a d))
  have ht (a d : Fin 3) :
      eval hs false (stereoTransition2 p) (T a d)=eval hs true p (T a d) :=
    by simpa only [eval_apply] using evalChartH_transition s hs (T a d) hp₁ hp₂
  have h := planarOfKilling_stereoTransition2 U (show normSq2 p≠0 by linarith)
  dsimp only at h
  unfold U at h
  simpa [plane,planar22OfKilling,planar23OfKilling,planar33OfKilling,ht] using h

private lemma controlEven_of_smooth {s : ℕ} (u : SphereEvenH s)
    {f : SmoothSphereFn} (hf : u.1=smoothToSphereH s f) :
    SmoothSphereFn.halfTurnLinear f=f := by
  apply smoothToSphereH_injective s
  have h := (mem_sphereEvenSubmodule_iff s u.1).mp u.2
  rw [hf,halfTurnCLM_smooth] at h
  exact h

private lemma smoothShear_halfTurn (b : ℝ) (hb : |b| < 1) (s : ℕ) (c : Bool)
    (p : Pt2) (u : Potentials (s+8)) (hu : RegularPair u) (i : Fin 3) :
    plane (by omega) (shear b hb s u) c i (halfTurn2 p)=plane (by omega) (shear b hb s u) c i p := by
  obtain ⟨⟨f,hf⟩,g,hg⟩ := hu
  have heq : shear b hb s u=smoothToSym2KillingH (s+6)
      (unifPullSym2Smooth b (roundSpin2SynthSmooth f g)) := by
    change unifPullSym2CLM b hb (s+6)
      (roundSpin2SynthH (s+6) (u.1.1.1,u.2.1.1))=_
    rw [hf,hg,roundSpin2SynthH_smooth (s+6),unifPullSym2CLM_smooth]
  rw [heq,plane_smooth]
  obtain ⟨a,d,e⟩ := (planar_unifPullSym2Smooth_tracefree_and_inj b hb f g
    (controlEven_of_smooth u.1.1 hf) (controlEven_of_smooth u.2.1 hg)).1 c p
  fin_cases i
  · exact a
  · exact d
  · exact e

lemma shear_halfTurn (b : ℝ) (hb : |b| < 1) (s : ℕ) (c : Bool)
    {p : Pt2} (hp : normSq2 p < 4) (u : Potentials (s+8)) (i : Fin 3) :
    plane (by omega) (shear b hb s u) c i (halfTurn2 p)=plane (by omega) (shear b hb s u) c i p := by
  have hp' : normSq2 (halfTurn2 p)<4 := by simpa [normSq2,halfTurn2] using hp
  obtain ⟨v,hv,hr⟩ := approx_pair u
  have h₁ : Continuous (fun q : Potentials (s+8)=>plane (by omega) (shear b hb s q) c i (halfTurn2 p)) :=
    (plane_cont (by omega) c i hp').comp (shear b hb s).continuous
  have h₂ : Continuous (fun q : Potentials (s+8)=>plane (by omega) (shear b hb s q) c i p) :=
    (plane_cont (by omega) c i hp).comp (shear b hb s).continuous
  refine tendsto_nhds_unique_of_eventuallyEq ((h₁.tendsto u).comp hv) ((h₂.tendsto u).comp hv) ?_
  apply Eventually.of_forall
  intro n
  exact smoothShear_halfTurn b hb s c p (v n) (hr n) i

lemma speed_halfTurn (b : ℝ) (hb : |b|<1) (s : ℕ) (c : Bool)
    {p : Pt2} (hp : normSq2 p<4) (u : SphereEvenH (s+6)) :
    eval (by omega) c (halfTurn2 p) (speed b hb s u)=eval (by omega) c p (speed b hb s u) := by
  obtain ⟨v,hv,hr⟩ := approx_even u
  have h₁ := (eval (by omega) c (halfTurn2 p) : SphereH (s+6)→L[ℝ] ℝ).continuous.comp
    (speed b hb s).continuous
  have h₂ := (eval (by omega) c p : SphereH (s+6)→L[ℝ] ℝ).continuous.comp (speed b hb s).continuous
  refine tendsto_nhds_unique_of_eventuallyEq ((h₁.tendsto u).comp hv) ((h₂.tendsto u).comp hv) ?_
  apply Eventually.of_forall
  intro n
  obtain ⟨f,hf⟩ := hr n
  have he : speed b hb s (v n)=smoothToSphereH (s+6) ((2:ℝ)•unifPullScalarSmooth b f) := by
    change (2:ℝ)•unifPullScalarCLM b hb (s+6) (v n).1=_
    rw [hf,unifPullScalarCLM_smooth,← smoothToSphereH_smul]
  change eval (by omega) c (halfTurn2 p) (speed b hb s (v n))=
    eval (by omega) c p (speed b hb s (v n))
  rw [he,eval_smooth,eval_smooth]
  have h := halfTurnLinear_unifPullScalarSmooth b f (controlEven_of_smooth (v n) hf)
  have hh := congrArg (fun (g : SmoothSphereFn)=>g.chart c p) h
  simpa [SmoothSphereFn.smul_chart,SmoothSphereFn.halfTurnLinear] using congrArg ((2:ℝ)*·) hh

end TruthMines.SubextremalKerrHorizonGluing.Correction
