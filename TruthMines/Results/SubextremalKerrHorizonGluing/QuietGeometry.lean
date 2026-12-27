module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpandingScale

/-! Quiet round exponential-area collars at the two central cuts. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch} {s : ℕ}

def quietRadius (σ : ℝ) : Field X := fun _ z=>σ*expRadius z

def quietShape (i : Fin 3) : Field X := fun _ z=>![roundWeight4 z,0,roundWeight4 z] i

lemma quietRadius_rep (σ : ℝ) : Rep (X:=X) P s (quietRadius σ) := by
  exact Rep.scalar (a:=fun q:X×ℝ=>σ*Real.exp (q.2/2))
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_snd.div_const _)))

lemma quietRadius_fixed (σ : ℝ) : Fixed (quietRadius (X:=X) σ) := by
  intro x z; simp [quietRadius,expRadius]

lemma quietRadius_lower {σ : ℝ} (hσ : 0<σ) : Lower P (quietRadius (X:=X) σ) := by
  refine ⟨σ*Real.exp (P.lo/2),mul_pos hσ (Real.exp_pos _),near_iff.mpr (Eventually.of_forall ?_)⟩
  intro x z hz
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hz.1.1.1])) hσ.le

lemma quietRadius_pd (σ : ℝ) (x : X) (z : Vec4) :
    pderiv4 1 (quietRadius σ x) z=quietRadius σ x z/2 := by
  exact (((expRadius_PD z).scale σ).value (by unfold quietRadius; ring)).eq

lemma quietRadius_speed_lower {σ : ℝ} (hσ : 0<σ) : Lower P (partialField 1 (quietRadius (X:=X) σ)) := by
  apply ((quietRadius_lower (P:=P) (X:=X) hσ).scale (c:=1/2) (by norm_num)).congr
  exact Eventually.of_forall fun q=>by
    change _=pderiv4 1 (quietRadius σ q.1) q.2
    rw [quietRadius_pd]; ring

lemma quietShape_rep (i : Fin 3) : Rep P s (quietShape (X:=X) i) := by
  fin_cases i
  · exact roundWeight_rep P
  · exact Rep.scalar (a:=fun _ : X×ℝ=>0) contDiff_const
  · exact roundWeight_rep P

lemma quietShape_fixed (i : Fin 3) : Fixed (quietShape (X:=X) i) := by
  intro x z; simp [quietShape,roundWeight4_projH4]

lemma quietShape_det (x : X) (z : Vec4) :
    area (quietShape 0) (quietShape 1) (quietShape 2) x z=(roundWeight4 z)^2 := by
  simp [area,quietShape,pow_two]

theorem quietGeometry {σ a : ℝ} (hσ : 0<σ) (hs : 1≤s) (ha : a∈Ioo P.lo P.hi)
    {C : Data X} (hC : CutRep P.chart s C) (hCp : CutLower P.chart C) :
    ExpandingGeometry P s (algebraicLapse (fun _=>a) C (quietRadius σ) (quietShape 0) (quietShape 1) (quietShape 2))
      (quietRadius σ) (quietShape 0) (quietShape 1) (quietShape 2) := by
  have hφ := quietRadius_rep (P:=P) (s:=s) (X:=X) σ
  have hS := quietShape_rep (P:=P) (s:=s) (X:=X)
  have hF := quietShape_fixed (X:=X)
  have hφf := quietRadius_fixed (X:=X) σ
  have hφp := quietRadius_lower (P:=P) (X:=X) hσ
  have hv := quietRadius_speed_lower (P:=P) (X:=X) hσ
  have hp : Lower P (quietShape (X:=X) 0) := roundWeight_lower P
  have hd : Lower P (area (quietShape (X:=X) 0) (quietShape 1) (quietShape 2)) :=
    (roundWeight_lower (X:=X) P).sq.congr (Eventually.of_forall fun q=>(quietShape_det q.1 q.2).symm)
  have he : ∀ᶠ x in 𝓝 (0:X),∀ z∈P.face,area (quietShape 0) (quietShape 1) (quietShape 2) x z=(roundWeight4 z)^2 :=
    Eventually.of_forall fun x z _=>quietShape_det x z
  have hdt := roundDet_time (hS 0) (hS 1) (hS 2) (hF 0) (hF 1) (hF 2) he
  exact ⟨algebraic_lapse_rep contDiff_const ha hC hφ (hS 0) (hS 1) (hS 2) hφf (hF 0) (hF 1) (hF 2) hv hd,
    hφ,hS 0,hS 1,hS 2,algebraicLapse_fixed _ _ _ _ _ _,hφf,hF 0,hF 1,hF 2,
    algebraic_lapse_lower contDiff_const ha hCp hφ (hS 0) (hS 1) (hS 2) hφf (hF 0) (hF 1) (hF 2) hv hd,
    hφp,hv,hp,hd,he,
    expanding_ray_equation hs contDiff_const ha hC hCp hφ (hS 0) (hS 1) (hS 2) hφf (hF 0) (hF 1) (hF 2) hφp hv hp hd hdt⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar

