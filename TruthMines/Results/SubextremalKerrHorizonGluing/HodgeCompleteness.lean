module

public import TruthMines.Results.SubextremalKerrHorizonGluing.MomentMaps
public import TruthMines.Results.SubextremalKerrHorizonGluing.SpinProjection
public import TruthMines.Results.SubextremalKerrHorizonGluing.DiskEvaluation

/-!
# Hodge reconstruction from two scalar measurements
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition

/-! ## Canonical inverse potentials for the round spin-two operator -/

section HodgePotential

variable {s r : ℕ}

def potential (s : ℕ) : SphereH s →L[ℝ] SphereEvenL2H (s+4) :=
  (biharmonicSpin2L2Equiv s).symm.toContinuousLinearMap.comp (compress s)

lemma potential_spec (s : ℕ) (u : SphereH s) :
    biharmonicSpin2L2Equiv s (potential s u) = compress s u :=
  (biharmonicSpin2L2Equiv s).apply_symm_apply _

lemma potential_incl (hr : r ≤ s) (u : SphereH s) :
    sphereEvenL2Incl (s+4) (r+4) (by omega) (potential s u) =
      potential r (sphereIncl s r hr u) := by
  apply (biharmonicSpin2L2Equiv r).injective
  rw [potential_spec]
  have h : biharmonicSpin2L2Equiv r (sphereEvenL2Incl (s+4) (r+4) (by omega)
      (potential s u)) = sphereEvenL2Incl s r hr (biharmonicSpin2L2Equiv s (potential s u)) :=
    Subtype.ext (Subtype.ext (DFunLike.congr_fun (biharmonicSpin2H_comp_incl s r hr)
      (potential s u).1.1))
  rw [h,potential_spec]
  exact (DFunLike.congr_fun (retractEvenL2_evenRetract_comp_sphereIncl s r hr) u).symm

lemma potential_smooth (g : SmoothSphereFn) :
    ∃ f : SmoothSphereFn, SmoothSphereFn.halfTurnLinear f = f ∧
      ∀ s, (potential s (smoothToSphereH s g)).1.1 = smoothToSphereH (s+4) f := by
  let u (k : ℕ) := potential k (smoothToSphereH k g)
  let v (k : ℕ) := sphereIncl (k+4) (k+2) (by omega) (u k).1.1
  have hi (s r : ℕ) (hr : r ≤ s) :
      sphereIncl (s+4) (r+4) (by omega) (u s).1.1 = (u r).1.1 := by
    have he := potential_incl hr (smoothToSphereH s g)
    rw [sphereIncl_smooth] at he
    exact congrArg (fun z => z.1.1) he
  have hc (s r t : ℕ) (hr : r ≤ s) (ht : t ≤ r) :
      (sphereIncl r t ht).comp (sphereIncl s r hr) = sphereIncl s t (ht.trans hr) := by
    apply clm_eq_of_smoothToSphereH_eq
    intro f
    simp
  have hcompat (k : ℕ) : sphereIncl (k+3) (k+2) (by omega) (v (k+1)) = v k := by
    unfold v
    rw [← hi (k+1) k (by omega)]
    simp only [← ContinuousLinearMap.comp_apply, hc]
  obtain ⟨f,hf⟩ := exists_smoothSphereFn_of_sphereHTower v hcompat
  have he (s : ℕ) : (u s).1.1 = smoothToSphereH (s+4) f :=
    (hi (s+2) s (by omega)).symm.trans (hf (s+2))
  exact ⟨f,smoothSphereFn_even_of_evenSubmodule ((he 0) ▸ (u 0).1.2),he⟩

end HodgePotential

/-! ## Round tensor reconstruction from smooth Hodge measurements -/

structure Spin (T : Sym2KillingL) : Prop where
  symm : ∀ a d : Fin 3, T a d = T d a
  tan : ∀ a : Fin 3, ∑ d : Fin 3, SmoothSphereFn.sphereOmega d * T a d = 0
  tr : ∑ a : Fin 3, T a a = 0
  turn : ∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (T a d) =
    (killHalfTurnSign a * killHalfTurnSign d) • T a d

lemma Spin.sub {T U : Sym2KillingL} (hT : Spin T) (hU : Spin U) : Spin (T - U) where
  symm a d := congrArg₂ (· - ·) (hT.symm a d) (hU.symm a d)
  tan a := by simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,hT.tan,hU.tan,sub_zero]
  tr := by simp only [Pi.sub_apply,Finset.sum_sub_distrib,hT.tr,hU.tr,sub_zero]
  turn a d := by simp only [Pi.sub_apply,map_sub,hT.turn,hU.turn,smul_sub]

def back (s : ℕ) : SphereEvenL2H s →L[ℝ] SphereH (s+4) :=
  (toScalar (s+4)).comp (biharmonicSpin2L2Equiv s).symm.toContinuousLinearMap

def recover (s : ℕ) : Potentials s →L[ℝ] Sym2KillingH (s+2) :=
  (roundSpin2SynthH (s+2)).comp (((back s).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((back s).comp (ContinuousLinearMap.snd ℝ _ _)))

lemma back_compress (s : ℕ) (u : SphereH s) :
    back s (compress s u) = (potential s u).1.1 := rfl

lemma recover_apply (s : ℕ) (y : Potentials s) :
    recover s y = roundSpin2SynthH (s+2) (back s y.1,back s y.2) := by
  simp only [recover,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']

lemma hodge_apply (s : ℕ) (T : Sym2KillingH (s+2)) :
    hodge s T = (compress s (divDivKillingH s T),compress s (curlDivKillingH s T)) := by
  simp only [hodge,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply]

lemma compress_back (s : ℕ) (v : SphereEvenL2H s) :
    compress s (biharmonicSpin2H s (back s v)) = v := by
  have he : biharmonicSpin2H s (back s v) = v.1.1 :=
    congrArg (fun z => z.1.1) ((biharmonicSpin2L2Equiv s).apply_symm_apply v)
  simp [he,compress]

lemma hodge_recover (s : ℕ) (y : Potentials s) : hodge s (recover s y) = y := by
  rw [hodge_apply,recover_apply,divDivKillingH_roundSpin2SynthH,curlDivKillingH_roundSpin2SynthH,
    compress_back,compress_back]

lemma recover_smooth (T : Sym2KillingL) :
    ∃ U : Sym2KillingL, Spin U ∧
      recover 0 (hodge 0 (smoothToSym2KillingH 2 T)) = smoothToSym2KillingH 2 U := by
  obtain ⟨f,hf,h₁⟩ := potential_smooth (divDivKillingL T)
  obtain ⟨g,hg,h₂⟩ := potential_smooth (curlDivKillingL T)
  obtain ⟨a,b,c,d,_⟩ := roundSpin2SynthSmooth_props f g hf hg
  refine ⟨roundSpin2SynthSmooth f g,⟨a,b,c,d⟩,?_⟩
  rw [recover_apply,hodge_apply]
  dsimp only
  have hd : divDivKillingH 0 (smoothToSym2KillingH 2 T) =
      smoothToSphereH 0 (divDivKillingL T) := divDivKillingH_smooth 0 T
  have hc : curlDivKillingH 0 (smoothToSym2KillingH 2 T) =
      smoothToSphereH 0 (curlDivKillingL T) := curlDivKillingH_smooth 0 T
  rw [back_compress,back_compress,hd,hc,h₁,h₂]
  exact roundSpin2SynthH_smooth 2 f g

lemma Spin.reconstruct {T : Sym2KillingL} (h : Spin T) :
    recover 0 (hodge 0 (smoothToSym2KillingH 2 T)) = smoothToSym2KillingH 2 T := by
  obtain ⟨U,hu,he⟩ := recover_smooth T
  have hm : hodge 0 (smoothToSym2KillingH 2 (U-T)) = 0 := by
    have hd : smoothToSym2KillingH 2 (U-T) = smoothToSym2KillingH 2 U - smoothToSym2KillingH 2 T :=
      funext fun a => funext fun d => smoothToSphereH_sub _ _ _
    rw [hd,← he,map_sub,hodge_recover,sub_self]
  have hs := hu.sub h
  have hz := eq_zero_of_retractEvenL2_divDiv_curlDiv_eq_zero _ hs.symm hs.tan hs.tr hs.turn
    (congrArg Prod.fst hm) (congrArg Prod.snd hm)
  rw [he, show U = T from funext fun a => funext fun d => sub_eq_zero.mp (hz a d)]

/-! ## Completeness of the two scalar measurements at finite Sobolev order -/

lemma signed_smooth (T : Sym2KillingL) :
    ∃ U : Sym2KillingL, signPart 2 (smoothToSym2KillingH 2 T) = smoothToSym2KillingH 2 U := by
  refine ⟨fun a d => (1/2 : ℝ) • (T a d + parity a d • SmoothSphereFn.halfTurnLinear (T a d)),?_⟩
  funext a d
  simp only [signPart,mkSym2KillingCLM_apply,_root_.smul_apply,_root_.add_apply,
    ContinuousLinearMap.comp_apply,projKillingMatCLM_apply,smoothToSym2KillingH,
    halfTurnCLM_smooth,smoothToSphereH_smul,smoothToSphereH_add]

lemma round_smooth (T : Sym2KillingL) :
    ∃ U : Sym2KillingL, roundTanTracefreeCLM 2 (smoothToSym2KillingH 2 T) =
      smoothToSym2KillingH 2 U := by
  refine ⟨fun a d => ∑ j : Fin 3, ∑ k : Fin 3, roundTanTracefreeWeight a d j k * T j k,?_⟩
  funext a d
  simp only [roundTanTracefreeCLM,mkSym2KillingCLM_apply,_root_.add_apply,
    ContinuousLinearMap.comp_apply,projKillingMatCLM_apply,smoothToSym2KillingH,
    mulSmoothCLM_smooth,Fin.sum_univ_three,smoothToSphereH_add]

lemma project_smooth (T : Sym2KillingL) :
    ∃ U : Sym2KillingL, Spin U ∧
      project 2 (smoothToSym2KillingH 2 T) = smoothToSym2KillingH 2 U := by
  obtain ⟨V,hv⟩ := round_smooth T
  obtain ⟨U,hu⟩ := signed_smooth V
  have he : project 2 (smoothToSym2KillingH 2 T) = smoothToSym2KillingH 2 U := by
    rw [project,ContinuousLinearMap.comp_apply,hv,hu]
  have hp (c : Bool) (p : Pt2) : Pure c p (fun a d => (U a d).chart c p) := by
    have h := project_pure (s := 2) le_rfl (smoothToSym2KillingH 2 T) c p
    rw [he] at h
    have er : readMat le_rfl (smoothToSym2KillingH 2 U) c p =
        fun a d => (U a d).chart c p := by
      funext a d
      exact eval_smooth le_rfl c p (U a d)
    rwa [er] at h
  refine ⟨U,⟨?_,?_,?_,?_⟩,he⟩
  · intro a d
    ext c p
    exact (hp c p).symm a d
  · intro a
    ext c p
    simp only [SmoothSphereFn.sum_chart,SmoothSphereFn.mul_chart,SmoothSphereFn.zero_chart]
    exact (hp c p).tan a
  · ext c p
    simp only [SmoothSphereFn.sum_chart,SmoothSphereFn.zero_chart]
    exact (hp c p).tr
  · intro a d
    ext c p
    have h := project_turn (s := 2) le_rfl (smoothToSym2KillingH 2 T) c p a d
    simp only [he,readMat,smoothToSym2KillingH,eval_smooth] at h
    exact h

theorem reconstruct_project (T : Sym2KillingH 2) :
    recover 0 (hodge 0 (project 2 T)) = project 2 T := by
  have hd : DenseRange (smoothToSym2KillingH 2) :=
    DenseRange.piMap (f := fun _ : Fin 3 => fun x : Fin 3 → SmoothSphereFn =>
      fun d => smoothToSphereH 2 (x d)) (fun _ =>
        DenseRange.piMap (f := fun _ : Fin 3 => smoothToSphereH 2)
          (fun _ => denseRange_smoothToSphereH 2))
  have h : (recover 0) ∘ (hodge 0) ∘ (project 2) = ⇑(project 2) := by
    refine hd.equalizer ((recover 0).continuous.comp
      ((hodge 0).continuous.comp (project 2).continuous)) (project 2).continuous ?_
    funext S
    obtain ⟨U,hu,he⟩ := project_smooth S
    simp only [Function.comp_apply,he,hu.reconstruct]
  exact congrFun h T

lemma hodge_incl (s : ℕ) (T : Sym2KillingH (s+2)) :
    hodge 0 (sym2KillingIncl (s+2) 2 (by omega) T) =
      (sphereEvenL2Incl s 0 (by omega) (hodge s T).1,
       sphereEvenL2Incl s 0 (by omega) (hodge s T).2) := by
  have h₁ := DFunLike.congr_fun (divDivKillingH_comp_sym2KillingIncl s 0 (by omega)) T
  have h₂ := DFunLike.congr_fun (curlDivKillingH_comp_sym2KillingIncl s 0 (by omega)) T
  have he (u : SphereH s) : compress 0 (sphereIncl s 0 (by omega) u) =
      sphereEvenL2Incl s 0 (by omega) (compress s u) :=
    DFunLike.congr_fun (retractEvenL2_evenRetract_comp_sphereIncl s 0 (by omega)) u
  simp only [ContinuousLinearMap.comp_apply] at h₁ h₂
  simp only [hodge_apply,h₁,h₂,he]


lemma vanish_of_project {s : ℕ} {T : Sym2KillingH (s+2)}
    (h : project 2 (sym2KillingIncl (s+2) 2 (by omega) T) =
        sym2KillingIncl (s+2) 2 (by omega) T)
    (hz : hodge s T = 0) : T = 0 := by
  let U := sym2KillingIncl (s+2) 2 (by omega) T
  have hh : hodge 0 U = 0 := by
    simp [U,hodge_incl,hz]
  have hr := reconstruct_project U
  have hU : project 2 U = U := h
  rw [hU,hh,map_zero] at hr
  funext a d
  apply sphereIncl_injective (s+2) 2 (by omega)
  simp only [Pi.zero_apply,map_zero]
  exact congrFun (congrFun hr.symm a) d

end TruthMines.SubextremalKerrHorizonGluing.Correction
