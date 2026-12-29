module

public import TruthMines.Results.VacuumPastContinuation.Guard
public import TruthMines.Results.VacuumShrinkingEndContinuation.CollarReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time and space margins on regular strips -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Travel

variable {O : Optics} {S : Stage O} {G : Guard S} {x y v : Space} {s t r u : ℝ}

/-- Conditions for moving the optical boundary from time `u` to time
`u - ρ` and using the derivative reserve `p` against changes in velocity. -/
structure Safe (G : Guard S) (u ρ p : ℝ) : Prop where
  height : 128*S.K^2*ρ ≤ S.gain*u
  size : 128*S.K^2*ρ ≤ S.gain
  slope : 8*S.K^2*ρ ≤ p
  thick : ∀ x, S.D (u+ρ) x → ∀ s, |s-u| ≤ ρ → G.good s x
  optical : ∀ x : Space, ‖x‖ ≤ 1 → ∀ v : Space, ‖v‖ ≤ S.K → O.F (u-ρ) x v ≤ 1 →
    ∀ s, |s-u| ≤ ρ → ∀ y, ‖y-x‖ ≤ ρ → O.F s y v ≤ 1+p/2

theorem safe_strip (G : Guard S) {a : ℝ} (ha : 0 < a) (ha' : a ≤ S.T/2) :
    ∃ c L : ℝ, 0 < c ∧ 1 ≤ L ∧
    ∀ u ∈ Icc a (S.T/2), ∀ ρ p, 0 < ρ → ρ < c → L*ρ < p → Safe G u ρ p := by
  have hk := S.kpos
  obtain ⟨δ,hδ,hd⟩ := G.reach a ha (by linarith)
  obtain ⟨M,hM,h⟩ := O.lipschitz (b := S.T) (half_pos ha) 2 S.K
  let B := 128*S.K^2
  have hp : 0 < B := by unfold B; positivity
  have hg := S.gain_pos
  let c := min (min (a/2) (δ/2)) (min (S.gain*a/B) (S.gain/B))
  have hc : 0 < c := by unfold c; positivity
  let L := 4*M + 8*S.K^2
  have hl : 1 ≤ L := by unfold L; nlinarith
  refine ⟨c,L,hc,hl,?_⟩
  intro u hu ρ p hr hrc hrp
  unfold c at hrc
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hrc
  obtain ⟨hra,hrδ⟩ := lt_min_iff.mp h₁
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  have hb : B*ρ ≤ S.gain := ((lt_div_iff₀' hp).mp h₄).le
  have hr1 : ρ ≤ 1 := by
    have hbk : 1 ≤ B := by unfold B; nlinarith [S.large]
    have := mul_le_mul_of_nonneg_right hbk hr.le
    linarith [S.gain_le]
  rcases hu with ⟨hu,hu'⟩
  refine ⟨((lt_div_iff₀' hp).mp h₃).le.trans
    (mul_le_mul_of_nonneg_left hu hg.le),hb,?_,?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (show 8*S.K^2 ≤ L by unfold L; linarith) hr.le)
      hrp.le
  · intro x hx s hs
    refine hd _ ⟨by linarith,by linarith⟩ x hx s ?_
    obtain ⟨hm,hp'⟩ := abs_le.mp hs
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro x hx v hv hf s hs y hy
  obtain ⟨hm,hp'⟩ := abs_le.mp hs
  have hy' : ‖y‖ ≤ 2 := by linarith [norm_sub_norm_le y x]
  have hh := (le_abs_self _).trans (h s ⟨by linarith,by linarith⟩
    (u-ρ) ⟨by linarith,by linarith⟩ y hy' x (by linarith) v hv)
  have hh₁ : max |s-(u-ρ)| ‖y-x‖ ≤ 2*ρ :=
    max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith)
  have hh₂ := hh.trans (mul_le_mul_of_nonneg_left hh₁ (by linarith))
  have hL : 4*M ≤ L := by unfold L; nlinarith
  linarith [mul_le_mul_of_nonneg_right hL hr.le]

end Travel

end TruthMines.Results.VacuumPastContinuation
