module

public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalNormalTrace
public import TruthMines.Results.SubextremalKerrHorizonGluing.MatchCuts
public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalTensor

/-!
# Completion of the implicit-function terminal angular conditions

The reference Kerr cut metric and the transported final cut metric
agree. The genuine normal vacuum equation then eliminates the
remaining trace after the two implicit-function conditions.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Optics Collar Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℕ} {b : ℝ} {J : X→Jets} {x : X}

theorem terminal_full_angular (hr : 2≤r)
    (hJ : ∀ c,Einstein (Collar.center c) r (J x c))
    (hR : ∀ c,Einstein (Collar.center c) r (J 0 c))
    (href : ∀ c p,normSq2 p<4→
      (J 0 c).g22 (terminal p)=unitKerrHorG22 b p ∧
      (J 0 c).g23 (terminal p)=unitKerrHorG23 b p ∧
      (J 0 c).g33 (terminal p)=unitKerrHorG33 b p)
    (hmetric : ∀ c p,normSq2 p<4→
      (J x c).g22 (terminal p)=(J 0 c).g22 (terminal p) ∧
      (J x c).g23 (terminal p)=(J 0 c).g23 (terminal p) ∧
      (J x c).g33 (terminal p)=(J 0 c).g33 (terminal p))
    (hK : Vanishes (diffK J) x) (hH : PureTrace b (diffH J) x) :
    Vanishes (diffH J) x := by
  intro i c p hp
  let z := terminal p
  have hz : z∈cylH4 (Collar.center c).lo (Collar.center c).hi := by
    exact ⟨by norm_num [Collar.center,z,terminal],by simpa [z,terminal,normSq2] using hp⟩
  have hz0 : z 0=0 := by simp [z,terminal]
  obtain ⟨a₂₂,a₂₃,a₃₃⟩ := hmetric c p hp
  obtain ⟨r₂₂,r₂₃,r₃₃⟩ := href c p hp
  have hk₀ := sub_eq_zero.mp (hK 0 c p hp)
  have hk₁ := sub_eq_zero.mp (hK 1 c p hp)
  have hk₂ := sub_eq_zero.mp (hK 2 c p hp)
  have k₂₂ : (J x c).k22 z=(J 0 c).k22 z := by simpa [diffK,K,triple,z] using hk₀
  have k₂₃ : (J x c).k23 z=(J 0 c).k23 z := by simpa [diffK,K,triple,z] using hk₁
  have k₃₃ : (J x c).k33 z=(J 0 c).k33 z := by simpa [diffK,K,triple,z] using hk₂
  have ht := normal_trace_difference ((hJ c).cd.of_le hr) ((hR c).cd.of_le hr)
    (hJ c).lapse (hJ c).xx (hJ c).det (hR c).lapse (hR c).xx (hR c).det hz hz0
    ((hJ c).ricci z hz hz0 0 0) ((hR c).ricci z hz hz0 0 0)
    a₂₂ a₂₃ a₃₃ k₂₂ k₂₃ k₃₃
  have ht' : tracePair ((J 0 c).g22 z) ((J 0 c).g23 z) ((J 0 c).g33 z)
      (diffH J 0 c x p) (diffH J 1 c x p) (diffH J 2 c x p)=0 := by
    simpa [diffH,Pulse.H,K,triple,z] using ht
  have hpure : ∃ t : ℝ,diffH J 0 c x p=t*(J 0 c).g22 z ∧
      diffH J 1 c x p=t*(J 0 c).g23 z ∧
      diffH J 2 c x p=t*(J 0 c).g33 z := by
    simpa [z,r₂₂,r₂₃,r₃₃] using hH c p hp
  obtain ⟨h₀,h₁,h₂⟩ := normal_trace_correction ((hR c).det z hz).ne' ht' hpure
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

end TruthMines.SubextremalKerrHorizonGluing.Correction
