module

public import TruthMines.Results.SubextremalKerrHorizonGluing.MomentThird

/-!
# The fourth-order source after recentering successive transverse fields
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open TruthMines.BlackHoleUniqueness
namespace Kerr

def reducedP (i : Fin 3) := (background.fifth fourth heavy invDet i).atOrder 0

lemma reducedP_value {e : Data} {m : ℤ} {R S : DoubleNullJetData4}
    {H : ModeJet.Wave (unitKerrKappa e.b) (-2*unitKerrKappa e.b) m R S}
    (hm : e.m = m) (a : WaveMatch e pInput H) (i : Fin 3) (z : inside) :
    ev z ((reducedP i).val e) = (ModeJet.responseP e.b e.sub H i).val 0 z := by
  have h := stationary e
  have s := ModeJet.kerrRegular e.b
  have r := heavy_match hm
  have u := unit e
  have h₁ : WaveMatch e first _ :=
    (h.stageOne a r u s (val_longStep e)).setFirst shiftY_eq shiftPhi_eq
  have h₂ : WaveMatch e second _ :=
    (h.stageTwo h₁ r u s (val_shortStep e)).setCurvature firstK_eq mixedK_eq lastK_eq
  have h₃ : WaveMatch e third _ :=
    (h.stageThree h₂ r u s (val_shortStep e)).setRedshift redshift_eq
  have h₄ : WaveMatch e fourth _ :=
    (h.stageFour h₃ r u s).setSecond secondY_eq secondPhi_eq
  exact h.fifth h₄ r u s i 0 z

theorem reducedKernel (h : SecondIdentities reducedP) (b : ℝ) (hb : |b| < 1) :
    ModeJet.PUnique b hb := by
  intro k f g eq
  have hv : ∀ z : inside,
      ev z ((diff reducedP).val (inputData b hb k f g f)) = (ModeJet.P b hb k f g z).1 ∧
      ev z ((reducedP yPhi).val (inputData b hb k f g f)) = (ModeJet.P b hb k f g z).2 :=
    fun z => projected (F := reducedP) (e := inputData b hb k f g f)
      (v := fun i => (ModeJet.responseP b hb (f.p g k b) i).val 0 z)
      (fun i => reducedP_value (frequency b hb k f g f) (pInput_match b hb k f g f) i z)
  have d := vanishes (F := diff reducedP) (e := inputData b hb k f g f)
    (p := fun z => (ModeJet.P b hb k f g z).1) (fun z => (hv z).1)
    (fun _ hz => congrArg Prod.fst (eq hz))
  have a := vanishes (F := reducedP yPhi) (e := inputData b hb k f g f)
    (p := fun z => (ModeJet.P b hb k f g z).2) (fun z => (hv z).2)
    (fun _ hz => congrArg Prod.snd (eq hz))
  exact second_moment_kernel hb k f.smooth g.smooth (h.equation _ d a)

end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
