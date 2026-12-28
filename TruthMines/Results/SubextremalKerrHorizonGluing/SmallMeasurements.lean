module

public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalDerivative
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrCorrection

/-!
# Local nonlinear matching from the two pulse measurements
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℝ} {hb : |b| < 1} {s : ℕ}

theorem zero_measurements {U : State X s → Sym2KillingH (s+4)}
    {V : State X s → Sym2KillingH (s+2)}
    (hu : ContDiffAt ℝ 1 U 0) (hv : ContDiffAt ℝ 1 V 0) (hu₀ : U 0 = 0) (hv₀ : V 0 = 0)
    (h : Response b hb s (fderiv ℝ U 0) (fderiv ℝ V 0))
    {S : Set (State X s)} (hS : S ∈ 𝓝 0) :
    ∀ᶠ x in 𝓝 (0 : X), ∃ q : Control s, (x,q) ∈ S ∧
      measureK b hb s (U (x,q)) = 0 ∧ measureH b hb s (V (x,q)) = 0 := by
  let _ : NormedAddCommGroup (State X s) := inferInstance
  let _ : NormedAddCommGroup (FirstError s) := inferInstance
  let _ : NormedAddCommGroup (SecondError s) := inferInstance
  let K := measureK b hb s
  let H := measureH b hb s
  let R : State X s → Error s := fun y => (K (U y),H (V y))
  have hr : ContDiffAt ℝ 1 R 0 :=
    (K.contDiff.contDiffAt.comp 0 hu).prodMk (H.contDiff.contDiffAt.comp 0 hv)
  have dr : fderiv ℝ R 0 = (K.comp (fderiv ℝ U 0)).prod (H.comp (fderiv ℝ V 0)) :=
    ((K.hasFDerivAt.comp 0 (hu.differentiableAt (by simp)).hasFDerivAt).prodMk
      (H.hasFDerivAt.comp 0 (hv.differentiableAt (by simp)).hasFDerivAt)).fderiv
  have hz : R 0 = 0 := by simp [R,hu₀,hv₀]
  have he := small b hb s hr hz (fun u => by
      simp only [dr,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply]
      exact h.top u)
    (fun v => by
      simp only [dr,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply]
      exact h.bottom v) hS
  filter_upwards [he] with x hx
  obtain ⟨q,hq,heq⟩ := hx
  exact ⟨q,hq,congrArg Prod.fst heq,congrArg Prod.snd heq⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction
