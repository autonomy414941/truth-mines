module

public import TruthMines.Results.SubextremalKerrHorizonGluing.JointFields
public import TruthMines.Results.SubextremalKerrHorizonGluing.SecondTransverse
public import TruthMines.Results.SubextremalKerrHorizonGluing.NullRunAgreement
public import TruthMines.Results.SubextremalKerrHorizonGluing.JetUniqueness

/-!
# Classical initial data for the controlled vacuum flow
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Patch} {s r : ℕ} {I : X → VacuumJetInitialData4} {J K : X → DoubleNullJetData4}
    {a : X → ℝ}

def restrictInitial (I : VacuumJetInitialData4) : VacuumJetInitialData4 where
  Ω₀ z := I.Ω₀ (projH4 z)
  g22 z := I.g22 (projH4 z)
  g23 z := I.g23 (projH4 z)
  g33 z := I.g33 (projH4 z)
  b12_init z := I.b12_init (projH4 z)
  b13_init z := I.b13_init (projH4 z)
  k22_init z := I.k22_init (projH4 z)
  k23_init z := I.k23_init (projH4 z)
  k33_init z := I.k33_init (projH4 z)
  w1_init z := I.w1_init (projH4 z)
  h22_init z := I.h22_init (projH4 z)
  h23_init z := I.h23_init (projH4 z)
  w2_init z := I.w2_init (projH4 z)

def flow (P : Patch) (a : ℝ) (I : VacuumJetInitialData4) :=
  run P a (restrictInitial I)

theorem Initial.project (hi : Initial P s I) : Initial P s (fun x => restrictInitial (I x)) where
  seed := hi.seed.projected.seed
  b12 := hi.b12.proj
  b13 := hi.b13.proj
  k22 := hi.k22.proj
  k23 := hi.k23.proj
  k33 := hi.k33.proj
  w1 := hi.w1.proj
  h22 := hi.h22.proj
  h23 := hi.h23.proj
  w2 := hi.w2.proj

theorem Initial.flow (hi : Initial P s I) (hs : 9 ≤ s)
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 ∈ Ioo P.lo P.hi) :
    History P s (fun x => Collar.flow P (a x) (I x)) :=
  hi.project.run hs ha ha₀

lemma Initial.regular (hi : Initial P s I) (hr : r+4 ≤ s) :
    ∀ᶠ x in 𝓝 (0:X), VacuumJetInitialContDiffOn4 r P.lo P.hi (restrictInitial (I x)) := by
  filter_upwards [
    (hi.seed.lapse.rep (s-4) (by omega)).smooth (k := r) (by omega),
    (hi.seed.xx.rep (s-4) (by omega)).smooth (k := r) (by omega),
    (hi.seed.xy.rep (s-4) (by omega)).smooth (k := r) (by omega),
    (hi.seed.yy.rep (s-4) (by omega)).smooth (k := r) (by omega),
    (hi.b12.rep (s-4) (by omega)).smooth (k := r) (by omega),
    (hi.b13.rep (s-4) (by omega)).smooth (k := r) (by omega),
    (hi.k22.rep (s-4) (by omega)).smooth (k := r) (by omega),
    (hi.k23.rep (s-4) (by omega)).smooth (k := r) (by omega),
    (hi.k33.rep (s-4) (by omega)).smooth (k := r) (by omega),
    (hi.w1.rep (s-4) (by omega)).smooth (k := r) (by omega),
    (hi.h22.rep (s-4) (by omega)).smooth (k := r) (by omega),
    (hi.h23.rep (s-4) (by omega)).smooth (k := r) (by omega),
    (hi.w2.rep (s-4) (by omega)).smooth (k := r) (by omega)] with
      x a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  exact ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩

def Positive (P : Patch) (I : VacuumJetInitialData4) : Prop :=
  (∀ z ∈ cylH4 P.lo P.hi, 0 < I.Ω₀ z) ∧
  (∀ z ∈ cylH4 P.lo P.hi, 0 < I.g22 z) ∧
  (∀ z ∈ cylH4 P.lo P.hi, 0 < I.g22 z * I.g33 z - (I.g23 z)^2)

lemma Initial.positive (hi : Initial P s I) :
    ∀ᶠ x in 𝓝 (0:X), Positive P (restrictInitial (I x)) := by
  filter_upwards [near_iff.mp hi.seed.pos.pos,near_iff.mp hi.seed.elliptic.pos,
    near_iff.mp hi.seed.det.pos] with x hp hg hd
  exact ⟨fun _ hz => hp _ (Patch.project hz),fun _ hz => hg _ (Patch.project hz),
    fun _ hz => hd _ (Patch.project hz)⟩

lemma stage_zero_restrict (A : VacuumJetInitialData4) :
    solveVacuumStage0 (restrictInitial A) = solveVacuumStage0 A := by
  simp only [solveVacuumStage0,stage0JetData4,restrictInitial,projH4_idem]

end TruthMines.SubextremalKerrHorizonGluing.Collar
