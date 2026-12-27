module

public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalCorrection
public import TruthMines.Results.SubextremalKerrHorizonGluing.NormalJetTrace

/-!
# The terminal second angular jet from the actual normal Ricci equation

The two trace-free terminal conditions obtained by the implicit function
theorem, together with the first angular jet, determine the entire second
angular jet modulo the choice of the transverse lapse derivative.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Optics TruthMines.BlackHoleUniqueness

lemma tracePair_gauge {l m n a d e f g h k₁ k₂ k₃ w : ℝ} :
    tracePair l m n (a-f-2*w*k₁) (d-g-2*w*k₂) (e-h-2*w*k₃) =
      tracePair l m n a d e - tracePair l m n f g h -
        2*w*tracePair l m n k₁ k₂ k₃ := by
  unfold tracePair
  ring

lemma tracePair_metric {l m n t : ℝ} (hd : l*n-m^2≠0) :
    tracePair l m n (t*l) (t*m) (t*n)=2*t := by
  unfold tracePair
  have h : n*l-m^2≠0 := by rwa [mul_comm n l]
  field_simp [hd,h]
  ring

theorem normal_trace_difference {a b : ℝ} {J R : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 a b J) (hR : JetDataContDiffOn4 2 a b R)
    (hΩJ : ∀ z∈cylH4 a b,0<J.Ω₀ z)
    (hlJ : ∀ z∈cylH4 a b,0<J.g22 z)
    (hdJ : ∀ z∈cylH4 a b,0<J.g22 z*J.g33 z-(J.g23 z)^2)
    (hΩR : ∀ z∈cylH4 a b,0<R.Ω₀ z)
    (hlR : ∀ z∈cylH4 a b,0<R.g22 z)
    (hdR : ∀ z∈cylH4 a b,0<R.g22 z*R.g33 z-(R.g23 z)^2)
    {z : Vec4} (hz : z∈cylH4 a b) (hz0 : z 0=0)
    (hJvac : ricci4 (jetDoubleNullMetric4 J) z 0 0=0)
    (hRvac : ricci4 (jetDoubleNullMetric4 R) z 0 0=0)
    (h22 : J.g22 z=R.g22 z) (h23 : J.g23 z=R.g23 z) (h33 : J.g33 z=R.g33 z)
    (hk22 : J.k22 z=R.k22 z) (hk23 : J.k23 z=R.k23 z) (hk33 : J.k33 z=R.k33 z) :
    tracePair (R.g22 z) (R.g23 z) (R.g33 z)
      (J.h22 z-R.h22 z-2*(J.w1 z-R.w1 z)*R.k22 z)
      (J.h23 z-R.h23 z-2*(J.w1 z-R.w1 z)*R.k23 z)
      (J.h33 z-R.h33 z-2*(J.w1 z-R.w1 z)*R.k33 z)=0 := by
  rw [normalJetTrace hJ hΩJ hlJ hdJ hz hz0,h22,h23,h33,hk22,hk23,hk33] at hJvac
  rw [normalJetTrace hR hΩR hlR hdR hz hz0] at hRvac
  rw [tracePair_gauge]
  linarith

theorem normal_trace_correction {l m n x y w : ℝ} (hd : l*n-m^2≠0)
    (h : tracePair l m n x y w=0)
    (hp : ∃ t : ℝ,x=t*l ∧ y=t*m ∧ w=t*n) :
    x=0 ∧ y=0 ∧ w=0 := by
  obtain ⟨t,rfl,rfl,rfl⟩ := hp
  rw [tracePair_metric hd] at h
  have ht : t=0 := by linarith
  simp [ht]

end TruthMines.SubextremalKerrHorizonGluing.Correction
