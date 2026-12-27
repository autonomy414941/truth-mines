module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LocalWindowAssembly

/-!
# Smooth Sobolev data for the partitioned target covector

The local inverse acts on the actual chart components multiplied
by the stereographic partition of unity. The extra localizing
cutoff is identically one on the support of that partition.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℕ} {b : Bool} {U V : Data X}

theorem partitioned_input (hU : CutRep b r U) (hV : CutRep b r V)
    (he : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→U x (halfTurn2 p)= -U x p ∧
      V x (halfTurn2 p)= -V x p) :
    ∃ W : X→Disk.Pair (r+5),ContDiff ℝ ∞ W ∧
      (∀ᶠ x in 𝓝 0,OddInput (by omega) b (W x)) ∧
      ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→
        localCut p*eval (by omega) b p (W x).1=psiStereo2 p*U x p ∧
        localCut p*eval (by omega) b p (W x).2=psiStereo2 p*V x p := by
  obtain ⟨F,hF,hf⟩ := hU.coeff contDiff_psiStereo2
  obtain ⟨G,hG,hg⟩ := hV.coeff contDiff_psiStereo2
  refine ⟨fun x=>(F x,G x),hF.prodMk hG,?_,?_⟩
  · filter_upwards [hf,hg,he] with x hf' hg' he' p hp
    have ht : normSq2 (halfTurn2 p)<4 := by simpa [Disk.norm_turn] using hp
    change eval _ b (halfTurn2 p) (F x)= -eval _ b p (F x) ∧
      eval _ b (halfTurn2 p) (G x)= -eval _ b p (G x)
    rw [hf' _ ht,hf' _ hp,hg' _ ht,hg' _ hp,psiStereo2_halfTurn2,(he' p hp).1,(he' p hp).2]
    constructor <;> ring
  · filter_upwards [hf,hg] with x hf' hg' p hp
    change localCut p*eval _ b p (F x)=_ ∧ localCut p*eval _ b p (G x)=_
    rw [hf' p hp,hg' p hp]
    by_cases h : normSq2 p≤2
    · simp [localCut_one h]
    · simp [psiStereo2_eq_zero_of_ge (le_of_lt (lt_of_not_ge h))]

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
