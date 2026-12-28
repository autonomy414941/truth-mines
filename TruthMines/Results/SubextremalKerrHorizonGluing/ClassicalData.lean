module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarRead
public import TruthMines.Results.SubextremalKerrHorizonGluing.NullRun
public import TruthMines.Results.SubextremalKerrHorizonGluing.SecondTransverse
public import TruthMines.Results.SubextremalKerrHorizonGluing.JetUniqueness

/-!
# Classical initial data for the transport system
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

/-! ## Joint regularity of a Sobolev field in the controls and spacetime -/

section JointFields

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r : ℕ} {f g : Field X}

lemma read_joint {k : ℕ} (hk : k ≤ s+2) {U : X × ℝ → H s} (hU : ContDiff ℝ ∞ U)
    (P : Patch) (x : X) {z : Vec4} (hz : z ∈ cylH4 P.lo P.hi) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (Function.uncurry (read P U)) (x,z) := by
  have he := (Disk.smooth_eval k (s := s+5) (by omega) P.chart).contDiffAt
    ((Disk.isOpen 4).mem_nhds (show angle z ∈ stereoDisk2 4 from hz.2))
  have ha : ContDiff ℝ (k : WithTop ℕ∞) (fun p : X × Vec4 => angle p.2) :=
    (angle_smooth.of_le (by simp)).comp contDiff_snd
  have hV : ContDiff ℝ (k : WithTop ℕ∞) (fun p : X × Vec4 => U (p.1,p.2 1)) :=
    (hU.of_le (by simp)).comp (contDiff_fst.prodMk ((coordCLM4 1).contDiff.comp contDiff_snd))
  exact (he.comp (x,z) ha.contDiffAt).clm_apply hV.contDiffAt

lemma Rep.joint {k : ℕ} (h : Rep P s f) (hk : k ≤ s+2) {z : Vec4} (hz : z ∈ cylH4 P.lo P.hi) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (fun p : X × Vec4 => f p.1 (projH4 p.2)) (0,z) := by
  obtain ⟨U,hU,hu⟩ := h
  apply (read_joint hk hU P (0:X) hz).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (near_iff.mp hu),
    continuousAt_snd.eventually ((isOpen_cylH4 P.lo P.hi).mem_nhds hz)] with p hp hp'
  exact (hp _ (Patch.project hp')).trans (read_proj P U p.1 p.2)

end JointFields

/-! ## Agreement with the classical double-null vacuum hierarchy -/

section NullRunAgreement

variable {P : Patch} {a : ℝ}

section

variable (ha : a ∈ Ioo P.lo P.hi) (I : VacuumJetInitialData4)
    (J K : DoubleNullJetData4)
    (hJ : JetDataContDiffOn4 2 P.lo P.hi J)
    (hK : JetDataContDiffOn4 3 P.lo P.hi K)
    (hl : ∀ z ∈ cylH4 P.lo P.hi, 0 < J.Ω₀ z)
    (hg : ∀ z ∈ cylH4 P.lo P.hi, 0 < J.g22 z)
    (hd : ∀ z ∈ cylH4 P.lo P.hi, 0 < J.g22 z * J.g33 z - (J.g23 z)^2)
    (hl' : ∀ z ∈ cylH4 P.lo P.hi, 0 < K.Ω₀ z)
    (hg' : ∀ z ∈ cylH4 P.lo P.hi, 0 < K.g22 z)
    (hd' : ∀ z ∈ cylH4 P.lo P.hi, 0 < K.g22 z * K.g33 z - (K.g23 z)^2)

lemma step1_eq :
    step1 P a I J = solveVacuumStage1 ha I J hJ hl hg hd := by
  have he : evolve P a (stage1ODE_A4 J.Ω₀ J.g22 J.g23 J.g33) (stage1ODE_F4 J) (stage1ODE_y0 I J) =
      stage1SolP ha I J hJ hl hg hd := by
    unfold stage1SolP
    apply evolve_eq
  unfold step1
  rw [he]
  rfl

lemma step2_eq :
    step2 P a I J = solveVacuumStage2 ha I J hJ hl hg hd := by
  have he : evolve P a (stage2ODE_A4 J.g22 J.g23 J.g33) (stage2ODE_F4 J) (stage2ODE_y0 I) =
      stage2SolK ha I J hJ hl hg hd := by
    unfold stage2SolK
    apply evolve_eq
  unfold step2
  rw [he]
  rfl

lemma step3_eq :
    step3 P a I J = solveVacuumStage3 ha I J hJ hl hg hd := by
  have he : evolve P a (zeroFin1ODE_A4) (stage3ODE_F4 J) (stage3ODE_y0 I) =
      stage3SolW1 ha I J hJ hl hg hd := by
    unfold stage3SolW1
    apply evolve_eq
  unfold step3
  rw [he]
  rfl

lemma step5_eq :
    step5 P a I J K = solveVacuumStage5 ha I J K hJ hK hl hg hd hl' hg' hd' := by
  have he : evolve P a (stage5ODE_A4 K.g22 K.g23 K.g33) (stage5ODE_F4 J K) (stage5ODE_y0 I) =
      stage5SolH ha I J K hJ hK hl hg hd hl' hg' hd' := by
    unfold stage5SolH
    apply evolve_eq
  unfold step5
  rw [he]
  rfl

lemma step6_eq :
    step6 P a I K = solveVacuumStage6 ha I K hK hl' hg' hd' := by
  have he : evolve P a (zeroFin1ODE_A4) (stage6ODE_F4 K) (stage6ODE_y0 I) =
      stage6SolW2 ha I K hK hl' hg' hd' := by
    unfold stage6SolW2
    apply evolve_eq
  unfold step6
  rw [he]
  rfl

end

theorem run_eq {r : ℕ} (ha : a ∈ Ioo P.lo P.hi) (I : VacuumJetInitialData4)
    (hI : VacuumJetInitialContDiffOn4 (r + 17) P.lo P.hi I)
    (hl : ∀ z ∈ cylH4 P.lo P.hi, 0 < I.Ω₀ z)
    (hg : ∀ z ∈ cylH4 P.lo P.hi, 0 < I.g22 z)
    (hd : ∀ z ∈ cylH4 P.lo P.hi, 0 < I.g22 z * I.g33 z - (I.g23 z)^2) :
    run P a I = solveDoubleNullVacuumJet ha I hI hl hg hd := by
  unfold solveDoubleNullVacuumJet
  dsimp only
  erw [← step6_eq ha, ← step5_eq ha, ← step3_eq ha, ← step2_eq ha, ← step1_eq ha]
  rfl

end NullRunAgreement

/-! ## Classical initial data for the controlled vacuum flow -/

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
