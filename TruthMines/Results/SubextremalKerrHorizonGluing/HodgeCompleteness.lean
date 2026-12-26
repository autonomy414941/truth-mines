module

public import TruthMines.Results.SubextremalKerrHorizonGluing.HodgeSynthesis
public import TruthMines.Results.SubextremalKerrHorizonGluing.SpinProjection
public import TruthMines.Results.SubextremalKerrHorizonGluing.DiskEvaluation

/-!
# Completeness of the two scalar measurements at finite Sobolev order
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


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
