module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RoundSmooth
public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereSubstitution

/-!
# The input and output maps for the two moments
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


abbrev Potentials (s : ℕ) := SphereEvenL2H s × SphereEvenL2H s

abbrev FirstControl (s : ℕ) := Potentials (s+2+6) × SphereEvenH (s+2+4)
abbrev SecondControl (s : ℕ) := Potentials (s+8)
abbrev FirstError (s : ℕ) := Potentials (s+2) × SphereEvenH (s+2+2)
abbrev SecondError (s : ℕ) := Potentials s

abbrev Control (s : ℕ) := FirstControl s × SecondControl s
abbrev Error (s : ℕ) := FirstError s × SecondError s

scoped instance (s : ℕ) : NormedSpace ℝ (Potentials s) :=
  inferInstanceAs (NormedSpace ℝ (SphereEvenL2H s × SphereEvenL2H s))

variable (b : ℝ) (hb : |b| < 1) (s : ℕ)

def toScalar (s : ℕ) : SphereEvenL2H s →L[ℝ] SphereH s :=
  (SphereEvenSubmodule s).subtypeL.comp (SphereEvenL2Submodule s).subtypeL

def compress (s : ℕ) : SphereH s →L[ℝ] SphereEvenL2H s :=
  (retractEvenL2CLM s).comp (evenRetractCLM s)

def shear : Potentials (s+8) →L[ℝ] Sym2KillingH (s+6) :=
  (unifPullSym2CLM b hb (s+6)).comp ((roundSpin2SynthH (s+6)).comp
    (((toScalar (s+8)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((toScalar (s+8)).comp (ContinuousLinearMap.snd ℝ _ _))))

def speed : SphereEvenH (s+6) →L[ℝ] SphereH (s+6) :=
  (2 : ℝ) • ((unifPullScalarCLM b hb (s+6)).comp (SphereEvenSubmodule (s+6)).subtypeL)

def hodge (s : ℕ) : Sym2KillingH (s+2) →L[ℝ] Potentials s :=
  ((compress s).comp (divDivKillingH s)).prod ((compress s).comp (curlDivKillingH s))

def measureK : Sym2KillingH (s+4) →L[ℝ] FirstError s :=
  ((-1/2 : ℝ) • ((hodge (s+2)).comp (unifPushWeightedTracefreeCLM 2 b hb (s+4)))).prod
    ((-1/2 : ℝ) • ((evenRetractCLM (s+4)).comp (unifPushTraceCLM b hb (s+4))))

def measureH : Sym2KillingH (s+2) →L[ℝ] SecondError s :=
  let T := unifPushWeightedTracefreeCLM 3 b hb (s+2)
  ((1/2 : ℝ) • ((compress s).comp ((divDivKillingH s).comp T))).prod
    ((-1/2 : ℝ) • ((compress s).comp ((curlDivKillingH s).comp T)))

theorem first_factor (u : FirstControl s) :
    measureK b hb s
      (kerrF2Sym2CLM b hb (s+4) (shear b hb s u.1) +
       kerrF2OmegaCLM b hb (s+4) (speed b hb s u.2)) =
    subextremalQShearCLM b hb (s+2) u := by
  simp only [measureK, hodge, compress, shear, speed, toScalar,
    subextremalQShearCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', _root_.smul_apply,
    _root_.add_apply, Prod.smul_mk]

theorem second_factor (u : SecondControl s) :
    measureH b hb s (kerrF5CLM b hb (s+2) (shear b hb s u)) =
    subextremalPSubCLM b hb s u := by
  simp only [measureH, compress, shear, toScalar,
    subextremalPSubCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', _root_.smul_apply]

end TruthMines.SubextremalKerrHorizonGluing.Correction
