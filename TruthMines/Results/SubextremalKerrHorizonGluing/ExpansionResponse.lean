module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionLate
public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionIncident
public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeReduction

/-!
# The two moments as linear expressions in three incident amplitudes
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open TruthMines.BlackHoleUniqueness
namespace Kerr

def qResponse (l : Incident) (i : Fin 3) : Linear :=
  (background.firstResponse l light invDet shortStep i).atOrder 0

def qTotal (i : Fin 3) := qResponse qInput i + qResponse lapseInput i

lemma responseQ {e : Data} {m : ℤ} {R S : DoubleNullJetData4}
    {H : ModeJet.Wave (unitKerrKappa e.b) (-unitKerrKappa e.b) m R S}
    {l : Incident} (hm : e.m = m) (a : WaveMatch e l H) (i : Fin 3) (z : inside) :
    ev z ((qResponse l i).val e) = (ModeJet.responseQ e.b e.sub H i).val 0 z := by
  have h := stationary e
  have s := ModeJet.kerrRegular e.b
  have r := light_match hm
  have u := unit e
  have first := h.stageOne a r u s (val_shortStep e)
  exact h.second first r u s i 0 z

variable (b : ℝ) (hb : |b| < 1) (k : ℤ) (f g w : ModeJet.Datum)

lemma frequency : (inputData b hb k f g w).m = ((2*k:ℤ):ℝ) := by
  simp [inputData]

lemma valueQ (i : Fin 3) (z : inside) :
    ev z ((qTotal i).val (inputData b hb k f g w)) = ModeJet.Q b hb k f g w z i := by
  have hm := frequency b hb k f g w
  rw [qTotal, Linear.val_add, map_add, responseQ hm (qInput_match b hb k f g w),
    responseQ hm (lapseInput_match b hb k f g w)]
  rfl

end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
