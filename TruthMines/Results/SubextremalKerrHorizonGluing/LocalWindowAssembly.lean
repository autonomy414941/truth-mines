module

public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowConstructors

/-!
# The five windows obtained from an arbitrary local covector family

The two divergence-inverse amplitudes and the three annular
correction amplitudes are assembled into actual globally compact
sphere windows. The source covector may vary smoothly with external
parameters. The output retains the full one-derivative gain.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

section Pointwise

variable {s : ℕ} (hs : 2≤s) (b : Bool) (u : Disk.Pair s)

def OddInput : Prop :=
  ∀ p,normSq2 p<4→eval hs b (halfTurn2 p) u.1= -eval hs b p u.1 ∧
    eval hs b (halfTurn2 p) u.2= -eval hs b p u.2

lemma densityPair_even (hodd : OddInput hs b u) {p : Pt2} (hp : normSq2 p<4) (i : Bool) :
    densityPair hs b u i (halfTurn2 p)=densityPair hs b u i p := by
  have h := Disk.inverse_spec hs b u hodd p hp
  cases i
  · exact h.1
  · exact h.2.1

lemma primary_even (hodd : OddInput hs b u) {p : Pt2} (hp : normSq2 p<4) (i : Bool) (o : ℝ) :
    primaryAmplitude hs b u i o (halfTurn2 p)=primaryAmplitude hs b u i o p := by
  unfold primaryAmplitude localizedAmplitude
  rw [densityPair_even hs b u hodd hp i]
  have he : halfTurn2 p= -p := rfl
  rw [he,localCut_even,density_even]

lemma errors_odd (hodd : OddInput hs b u) (p : Pt2) :
    errorX hs b u (-p)= -errorX hs b u p ∧
    errorY hs b u (-p)= -errorY hs b u p := by
  by_cases hp : normSq2 p<4
  · have h₀ := densityPair_even hs b u hodd hp false
    have h₁ := densityPair_even hs b u hodd hp true
    change densityPair hs b u false (-p)=_ at h₀
    change densityPair hs b u true (-p)=_ at h₁
    have h := even_fderiv (localCut_smooth.differentiable (by simp [smoothOrder])) localCut_even p
    simp [errorX,errorY,h₀,h₁,pderivX,pderivY,h,density_even]
    constructor <;> ring
  · have hpos : 3<normSq2 p := by linarith
    have hneg : 3<normSq2 (-p) := by simpa [normSq2] using hpos
    obtain ⟨h₀,h₁⟩ := error_quiet hs b u (Or.inr hpos)
    obtain ⟨h₂,h₃⟩ := error_quiet hs b u (Or.inr hneg)
    simp [h₀,h₁,h₂,h₃]

lemma quadrature_even (hodd : OddInput hs b u) (p : Pt2) (i j : Fin 2) (o : ℝ) :
    quadratureAmplitude hs b u i j o (halfTurn2 p)=quadratureAmplitude hs b u i j o p := by
  have he : halfTurn2 p= -p := rfl
  unfold quadratureAmplitude annularCorrection
  rw [he,annularCoeff_even (fun q=>(errors_odd hs b u hodd q).1) (fun q=>(errors_odd hs b u hodd q).2)]

lemma primary_quiet (i : Bool) (o : ℝ) {p : Pt2} (hp : 7/2≤normSq2 p) :
    primaryAmplitude hs b u i o p=0 := by
  unfold primaryAmplitude
  rw [localizedAmplitude_supported hs b u i (by linarith)]
  simp

lemma quadrature_quiet (i j : Fin 2) (o : ℝ) {p : Pt2} (hp : 7/2≤normSq2 p) :
    quadratureAmplitude hs b u i j o p=0 := by
  unfold quadratureAmplitude
  rw [annularCorrection_supported hs b u i j (by linarith)]
  simp

lemma baseline_quiet (i : Fin 3) {p : Pt2} (hp : 7/2≤normSq2 p) :
    baseline i p=0 := by
  unfold baseline
  rw [poleCut_zero (by norm_num : (13/4:ℝ)<7/2) hp,zero_mul]

end Pointwise

section Parametric

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℕ} (b : Bool) {U : X→Disk.Pair (r+5)}

def localA (b : Bool) (U : X→Disk.Pair (r+5)) (o : Fin 5→ℝ) (i : Fin 5) : Data X :=
  (![fun x=>primaryAmplitude (by omega) b (U x) false (o 0),
      fun x=>primaryAmplitude (by omega) b (U x) true (o 1),
      fun _=>baseline 0,fun _=>baseline 1,fun _=>baseline 2]:Fin 5→Data X) i

def localB (b : Bool) (U : X→Disk.Pair (r+5)) (o : Fin 5→ℝ) (i : Fin 5) : Data X :=
  (![fun _ _=>0,fun _ _=>0,
      fun x=>quadratureAmplitude (by omega) b (U x) 0 0 (o 2),
      fun x=>quadratureAmplitude (by omega) b (U x) 0 1 (o 3),
      fun x=>quadratureAmplitude (by omega) b (U x) 1 1 (o 4)]:Fin 5→Data X) i

def localPol (i : Fin 5) := if i=1 then cross else plus
def localWave (i : Fin 5) := if i.val<2 then Waveform.seed else Waveform.loop
def localQuadWave (i : Fin 5) := if i.val<2 then Waveform.seed else Waveform.loop.diff

lemma primary_rep (hU : ContDiff ℝ ∞ U) (i : Bool) (o : ℝ) :
    CutRep b (r+1) (fun x=>primaryAmplitude (by omega) b (U x) i o) := by
  apply ((localizedAmplitude_rep b hU i).scale (gain Waveform.seed o)⁻¹).congr
  intro x p
  unfold primaryAmplitude
  ring

lemma quadrature_rep (hU : ContDiff ℝ ∞ U) (i j : Fin 2) (o : ℝ) :
    CutRep b (r+1) (fun x=>quadratureAmplitude (by omega) b (U x) i j o) := by
  apply ((annularCorrection_rep b hU i j).scale (quadGain o)⁻¹).congr
  intro x p
  unfold quadratureAmplitude annularCorrection
  ring

lemma localA_rep (hU : ContDiff ℝ ∞ U) (o : Fin 5→ℝ) (i : Fin 5) :
    CutRep b (r+1) (localA b U o i) := by
  have hBase (j : Fin 3) : CutRep b (r+1) (fun _ : X=>baseline j) := by
    simpa only [mul_one] using ((CutRep.const (X:=X) (s:=r+1) (b:=b) 1).coeff (baseline_smooth j))
  fin_cases i <;> simp [localA]
  · exact primary_rep b hU false (o 0)
  · exact primary_rep b hU true (o 1)
  · exact hBase 0
  · exact hBase 1
  · exact hBase 2

lemma localB_rep (hU : ContDiff ℝ ∞ U) (o : Fin 5→ℝ) (i : Fin 5) :
    CutRep b (r+1) (localB b U o i) := by
  fin_cases i <;> simp [localB]
  · exact CutRep.const 0
  · exact CutRep.const 0
  · exact quadrature_rep b hU 0 0 (o 2)
  · exact quadrature_rep b hU 0 1 (o 3)
  · exact quadrature_rep b hU 1 1 (o 4)

lemma localA_quiet (o : Fin 5→ℝ) (i : Fin 5) (x : X) (p : Pt2) (hp : 7/2≤normSq2 p) :
    localA b U o i x p=0 := by
  fin_cases i <;> simp [localA]
  · exact primary_quiet (by omega) b (U x) false (o 0) hp
  · exact primary_quiet (by omega) b (U x) true (o 1) hp
  · exact baseline_quiet (i:=0) hp
  · exact baseline_quiet (i:=1) hp
  · exact baseline_quiet (i:=2) hp

lemma localB_quiet (o : Fin 5→ℝ) (i : Fin 5) (x : X) (p : Pt2) (hp : 7/2≤normSq2 p) :
    localB b U o i x p=0 := by
  fin_cases i <;> simp [localB]
  · exact quadrature_quiet (by omega) b (U x) 0 0 (o 2) hp
  · exact quadrature_quiet (by omega) b (U x) 0 1 (o 3) hp
  · exact quadrature_quiet (by omega) b (U x) 1 1 (o 4) hp

lemma localA_even (hodd : ∀ᶠ x in 𝓝 0,OddInput (by omega) b (U x))
    (o : Fin 5→ℝ) (i : Fin 5) :
    ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→localA b U o i x (halfTurn2 p)=localA b U o i x p := by
  filter_upwards [hodd] with x hx p hp
  have he : halfTurn2 p= -p := rfl
  fin_cases i <;> simp [localA]
  · exact primary_even (by omega) b (U x) hx hp false (o 0)
  · exact primary_even (by omega) b (U x) hx hp true (o 1)
  · rw [he,baseline_even]
  · rw [he,baseline_even]
  · rw [he,baseline_even]

lemma localB_even (hodd : ∀ᶠ x in 𝓝 0,OddInput (by omega) b (U x))
    (o : Fin 5→ℝ) (i : Fin 5) :
    ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→localB b U o i x (halfTurn2 p)=localB b U o i x p := by
  filter_upwards [hodd] with x hx p hp
  fin_cases i <;> simp [localB]
  · exact quadrature_even (by omega) b (U x) hx p 0 0 (o 2)
  · exact quadrature_even (by omega) b (U x) hx p 0 1 (o 3)
  · exact quadrature_even (by omega) b (U x) hx p 1 1 (o 4)

theorem local_windows (hU : ContDiff ℝ ∞ U)
    (hodd : ∀ᶠ x in 𝓝 0,OddInput (by omega) b (U x)) (o : Fin 5→ℝ) :
    ∃ W : Fin 5→SphereWindow X (r+1),
      (∀ i,(W i).source=b ∧ (W i).pol=localPol i ∧ (W i).center=o i ∧
        (W i).f=localWave i ∧ (W i).g=localQuadWave i ∧ (W i).EvenAmplitudes) ∧
      ∀ᶠ x in 𝓝 0,∀ i p,normSq2 p<4→
        (W i).amplitude b x p=localA b U o i x p ∧ (W i).quadrature b x p=localB b U o i x p := by
  have h (i : Fin 5) := SphereWindow.ofData (localPol i) (o i) (localWave i) (localQuadWave i)
    (localA_rep b hU o i) (localB_rep b hU o i) (localA_quiet b o i) (localB_quiet b o i)
    (localA_even b hodd o i) (localB_even b hodd o i)
  choose W h₁ h₂ h₃ h₄ h₅ h₆ he using h
  exact ⟨W,fun i=>⟨h₁ i,h₂ i,h₃ i,h₄ i,h₅ i,h₆ i⟩,eventually_all.mpr he⟩

end Parametric

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
