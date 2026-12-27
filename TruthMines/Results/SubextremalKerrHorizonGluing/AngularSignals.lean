module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseOutput
public import TruthMines.Results.SubextremalKerrHorizonGluing.SmoothDirections
public import TruthMines.Results.SubextremalKerrHorizonGluing.AxisEvaluation

/-!
# Identification of the three angular signals
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction


open Superposition

set_option backward.isDefEq.respectTransparency false


open Pulse TruthMines.BlackHoleUniqueness

abbrev Signal := Bool → ℝ → DoubleNullJetData4

def plane {s : ℕ} (hs : 2 ≤ s) (T : Sym2KillingH s) (c : Bool) : Fin 3 → Pt2 → ℝ :=
  let A := fun a d p => eval hs c p (T a d)
  ![planar22OfKilling c A,planar23OfKilling c A,planar33OfKilling c A]

def plot (c : Bool) (t : Fin 3 → ℝ) (a d : Fin 3) (p : Pt2) : ℝ :=
  killingChartOfPlanar c (fun _ => t 0) (fun _ => t 1) (fun _ => t 2) a d p

def Records {s : ℕ} (hs : 2 ≤ s) (Y : Sym2KillingH s) (F : Signal)
    (M : DoubleNullJetData4 → Fin 3 → Vec4 → ℝ) : Prop :=
  ∀ c a d p, 0 < normSq2 p → normSq2 p < 4 →
    eval hs c p (Y a d) = plot c (output (F c) p M) a d p

variable {b : ℝ} {hb : |b| < 1} {s : ℕ} {F : Signal}

def FirstShear (b : ℝ) (hb : |b| < 1) (s : ℕ) (F : Signal) (u : Potentials (s+8)) : Prop :=
  ∀ c, let A := plane (by omega) (shear b hb s u) c
       ShearPulse b hb c (F c) (Waveform.first (unitKerrKappa b)) (A 0) (A 1) (A 2)

def FirstSpeed (b : ℝ) (hb : |b| < 1) (s : ℕ) (F : Signal) (u : SphereEvenH (s+6)) : Prop :=
  ∀ c, LapsePulse b hb c (F c) (fun p => eval (by omega) c p (speed b hb s u))

def LastShear (b : ℝ) (hb : |b| < 1) (s : ℕ) (F : Signal) (u : Potentials (s+8)) : Prop :=
  ∀ c, let A := plane (by omega) (shear b hb s u) c
       SecondChannel b hb c (F c) (A 0) (A 1) (A 2)

lemma Records.unique {Y : Sym2KillingH s} {M} {hs : 2 ≤ s} (hy : Records hs Y F M)
    {Z : Sym2KillingL} (U : Bool → Fin 3 → Pt2 → ℝ)
    (hz : ∀ c a d p, p ∈ stereoDisk2 4 → (Z a d).chart c p =
      killingChartOfPlanar c (U c 0) (U c 1) (U c 2) a d p)
    (hu : ∀ c p, 0 < normSq2 p → normSq2 p < 4 → ∀ i, output (F c) p M i = U c i p) :
    Y = smoothToSym2KillingH s Z := by
  funext a d
  refine eval_ext_off_axis hs (fun c p hp hi => ?_)
  rw [hy c a d p hp hi]
  change _ = eval hs c p (smoothToSphereH s (Z a d))
  rw [eval_smooth,hz c a d p hi,plot]
  simp only [hu c p hp hi]
  rfl

def planar (T : Sym2KillingL) (c : Bool) : Fin 3 → Pt2 → ℝ :=
  ![planar22OfKilling c (fun a d => (T a d).chart c),
    planar23OfKilling c (fun a d => (T a d).chart c),
    planar33OfKilling c (fun a d => (T a d).chart c)]

lemma plane_smooth (hs : 2 ≤ s) (T : Sym2KillingL) (c : Bool) :
    plane hs (smoothToSym2KillingH s T) c = planar T c := by
  simp only [plane,smoothToSym2KillingH,eval_smooth,planar]

lemma FirstShear.identify {Y : Sym2KillingH (s+4)} {u : Potentials (s+8)}
    (h : FirstShear b hb s F u) (hy : Records (by omega) Y F K) (hu : RegularPair u) :
    Y = kerrF2Sym2CLM b hb (s+4) (shear b hb s u) := by
  obtain ⟨T,ht⟩ := shear_smooth b hb s hu
  obtain ⟨Z,hz,hch⟩ := ((kerrLiftedCLMs_smooth_eval b hb).1 (s+4) T).1
  rw [ht,hz]
  apply hy.unique (fun c => kerrF2Sym2Pointwise b hb c
    (planar T c 0) (planar T c 1) (planar T c 2)) hch
  intro c p hp hi
  have hc := h c
  simp only [ht,plane_smooth] at hc
  exact hc.output_k hp hi

lemma FirstSpeed.identify {Y : Sym2KillingH (s+4)} {u : SphereEvenH (s+6)}
    (h : FirstSpeed b hb s F u) (hy : Records (by omega) Y F K)
    (hu : ∃ f, u.1 = smoothToSphereH (s+6) f) :
    Y = kerrF2OmegaCLM b hb (s+4) (speed b hb s u) := by
  obtain ⟨T,ht⟩ := speed_smooth b hb s hu
  obtain ⟨Z,hz,hch⟩ := ((kerrLiftedCLMs_smooth_eval b hb).2.1 (s+4) T).1
  rw [ht,hz]
  apply hy.unique (fun c => kerrF2OmegaPointwise b hb c (T.chart c)) hch
  intro c p hp hi
  have hc := h c
  simp only [ht,eval_smooth] at hc
  exact hc.output_k hp hi

lemma LastShear.identify {Y : Sym2KillingH (s+2)} {u : Potentials (s+8)}
    (h : LastShear b hb s F u) (hy : Records (by omega) Y F Pulse.H) (hu : RegularPair u) :
    Y = kerrF5CLM b hb (s+2) (shear b hb s u) := by
  obtain ⟨T,ht⟩ := shear_smooth b hb s hu
  obtain ⟨Z,hz,hch⟩ := (kerrLiftedCLMs_smooth_eval b hb).2.2 (s+2) T
  rw [ht,hz]
  apply hy.unique (fun c => kerrF5Pointwise b hb c
    (planar T c 0) (planar T c 1) (planar T c 2)) hch
  intro c p hp hi
  have hc := h c
  simp only [ht,plane_smooth] at hc
  exact hc.output_h hp hi

lemma LastShear.quiet {Y : Sym2KillingH (s+4)} {u : Potentials (s+8)}
    (h : LastShear b hb s F u) (hy : Records (by omega) Y F K) : Y = 0 := by
  funext a d
  refine eval_ext_off_axis (by omega) (fun c p hp hi => ?_)
  rw [hy c a d p hp hi]
  simp only [plot,killingChartOfPlanar,(h c).output_k hp hi,Pi.zero_apply,map_zero,mul_zero,add_zero]

end TruthMines.SubextremalKerrHorizonGluing.Correction
