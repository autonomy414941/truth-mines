module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AngularSignals
public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarCut

/-!
# Chart representatives of the actual nonlinear control directions

The incident fields are the same Sobolev controls used by the terminal
implicit-function argument. The planar extraction is a continuous
linear map at the full angular regularity, and its actual Kerr trace
vanishes for all controls, not only polynomial or smooth test fields.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar

def planeWeight (c : Bool) (i a d : Fin 3) (p : Pt2) :=
  (16/(1+normSq2 p)^4)*
    (if i=0 then killVecX c a p*killVecX c d p
     else if i=1 then (1/2:ℝ)*(killVecX c a p*killVecY c d p+killVecY c a p*killVecX c d p)
     else killVecY c a p*killVecY c d p)

lemma planeWeight_smooth (c : Bool) (i a d : Fin 3) :
    ContDiff ℝ smoothOrder (planeWeight c i a d) := by
  have h := (contDiff_const (c:=(16:ℝ))).div
    ((contDiff_const.add Disk.norm_smooth).pow 4)
    (fun p=>pow_ne_zero 4 (one_add_normSq2_ne_zero p))
  have hX := contDiff_killVecX c
  have hY := contDiff_killVecY c
  fin_cases i
  · exact h.mul ((hX a).mul (hX d))
  · exact h.mul (contDiff_const.mul (((hX a).mul (hY d)).add ((hY a).mul (hX d))))
  · exact h.mul ((hY a).mul (hY d))

def planeCLM (s : ℕ) (c : Bool) (i : Fin 3) :
    Sym2KillingH s →L[ℝ] SphereH s :=
  ∑ a : Fin 3,∑ d : Fin 3,
    (mulSmoothCLM (Disk.extend c (planeWeight_smooth c i a d)) s).comp
      (projKillingMatCLM s a d)

lemma eval_planeCLM {s : ℕ} (hs : 2≤s) (c : Bool) (i : Fin 3)
    (T : Sym2KillingH s) {p : Pt2} (hp : normSq2 p<4) :
    eval hs c p (planeCLM s c i T)=plane hs T c i p := by
  simp only [planeCLM,_root_.sum_apply,ContinuousLinearMap.comp_apply,
    projKillingMatCLM_apply,map_sum,eval_apply,evalChartH_mulSmoothCLM,
    Disk.extend_same c _ hp]
  fin_cases i <;> simp [plane,planeWeight,planar22OfKilling,planar23OfKilling,
    planar33OfKilling,eval_apply,Finset.mul_sum,mul_assoc]

lemma plane_cont {s : ℕ} (hs : 2≤s) (c : Bool) (i : Fin 3)
    {p : Pt2} (hp : normSq2 p<4) :
    Continuous (fun T : Sym2KillingH s=>plane hs T c i p) := by
  rw [show (fun T : Sym2KillingH s=>plane hs T c i p)=
    (fun T=>eval hs c p (planeCLM s c i T)) from funext fun T=>(eval_planeCLM hs c i T hp).symm]
  exact (eval hs c p).continuous.comp (planeCLM s c i).continuous

lemma plane_cutRep {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : ℕ} (c : Bool) (i : Fin 3) {T : X→Sym2KillingH (s+5)}
    (hT : ContDiff ℝ ∞ T) :
    CutRep c s (fun x p=>plane (by omega) (T x) c i p) := by
  refine ⟨fun x=>planeCLM (s+5) c i (T x),(planeCLM (s+5) c i).contDiff.comp hT,?_⟩
  exact Eventually.of_forall fun x p hp=>eval_planeCLM _ c i _ hp

private lemma smoothEven_of_regular {s : ℕ} (u : SphereEvenL2H s)
    {f : SmoothSphereFn} (hf : u.1.1=smoothToSphereH s f) :
    SmoothSphereFn.halfTurnLinear f=f := by
  apply smoothToSphereH_injective s
  have h:= (mem_sphereEvenSubmodule_iff s u.1.1).mp u.1.2
  rw [hf,halfTurnCLM_smooth] at h
  exact h

def shearTrace (b : ℝ) (hb : |b|<1) (s : ℕ) (c : Bool) (p : Pt2)
    (u : Potentials (s+8)) :=
  unitKerrHorInv22 b p*plane (by omega) (shear b hb s u) c 0 p+
  2*unitKerrHorInv23 b p*plane (by omega) (shear b hb s u) c 1 p+
  unitKerrHorInv33 b p*plane (by omega) (shear b hb s u) c 2 p

theorem shearTrace_zero (b : ℝ) (hb : |b|<1) (s : ℕ) (c : Bool)
    {p : Pt2} (hp : normSq2 p<4) (u : Potentials (s+8)) :
    shearTrace b hb s c p u=0 := by
  obtain ⟨v,hv,hr⟩ := approx_pair u
  have hcont (i : Fin 3) :
      Continuous (fun q : Potentials (s+8)=>plane (by omega) (shear b hb s q) c i p) :=
    (plane_cont (by omega) c i hp).comp (shear b hb s).continuous
  have hc : Continuous (shearTrace b hb s c p) :=
    ((continuous_const.mul (hcont 0)).add (continuous_const.mul (hcont 1))).add
      (continuous_const.mul (hcont 2))
  refine tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto u).comp hv) tendsto_const_nhds ?_
  apply Eventually.of_forall
  intro n
  obtain ⟨⟨f,hf⟩,g,hg⟩ := hr n
  have hfe := smoothEven_of_regular (v n).1 hf
  have hge := smoothEven_of_regular (v n).2 hg
  have heq : shear b hb s (v n) = smoothToSym2KillingH (s+6)
      (unifPullSym2Smooth b (roundSpin2SynthSmooth f g)) := by
    change unifPullSym2CLM b hb (s+6)
      (roundSpin2SynthH (s+6) ((v n).1.1.1,(v n).2.1.1))=_
    rw [hf,hg,roundSpin2SynthH_smooth (s+6),unifPullSym2CLM_smooth]
  change shearTrace b hb s c p (v n)=0
  rw [shearTrace,heq]
  simp only [plane_smooth]
  exact (planar_unifPullSym2Smooth_tracefree_and_inj b hb f g hfe hge).2.1 c p

end TruthMines.SubextremalKerrHorizonGluing.Correction
