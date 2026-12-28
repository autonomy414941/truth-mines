module

public import TruthMines.Results.FewDistances.ThreeDistance64.HexNormalize
public import TruthMines.Results.FewDistances.ThreeDistance64.HexLiftPhase

/-! # An open half-turn lifts a forward list of rays monotonically -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- All rays on the positive side of an anchor have lift within
one open half-turn. Positive consecutive determinants make these
lift parameters strictly increasing. -/
theorem exists_half_turn_phase_walk {w : ℝ × ℝ} (hw : w≠0)
    (p : ℕ → ℝ × ℝ) (n : ℕ)
    (hGauge : ∀ i≤n,planarHexGauge (p i)=1)
    (hPos : ∀ i≤n,0<projectedArea w (p i))
    (hAdj : ∀ i<n,0<projectedArea (p i) (p (i+1))) :
    ∃ φ : ℕ → ℝ,(∀ i≤n,0≤φ i) ∧ φ n-φ 0<3 ∧
      (∀ i<n,φ i<φ (i+1) ∧ φ (i+1)-φ i<3) ∧
      ∀ i≤n,liftedHexPhase (φ i)=p i := by
  let A := planarHexGauge w
  have hA : 0<A := planarHexGauge_pos_of_ne_zero hw
  let w' := A⁻¹ • w
  have hw' : planarHexGauge w'=1 := by
    rw [show w'=A⁻¹ • w from rfl,planarHexGauge_smul_nonneg (inv_nonneg.mpr hA.le)]
    exact inv_mul_cancel₀ hA.ne'
  obtain ⟨j,t,ht,ht',hj⟩ := exists_hex_phase_of_gauge_one w' hw'
  let a := (j.val:ℝ)+t
  have ha : 0≤a := add_nonneg (by positivity) ht
  have hLift (i : ℕ) (hi : i≤n) :
      ∃ x : ℝ,a<x ∧ x<a+3 ∧ liftedHexPhase x=p i := by
    obtain ⟨l,s,hs,hs',hl⟩ := exists_hex_phase_of_gauge_one _ (hGauge i hi)
    have h := mul_pos (inv_pos.mpr hA) (hPos i hi)
    have h0 := projectedArea_smul_both w (p i) A⁻¹ 1
    rw [one_smul,mul_one] at h0
    have h1 : 0<projectedArea (hexSide j t) (hexSide l s) := by
      rw [← hj,← hl,show w'=A⁻¹ • w from rfl,h0]
      exact h
    obtain ⟨x,hx,hx',he⟩ := exists_positive_half_turn_lift j l ht ht' hs hs' h1
    exact ⟨x,hx,hx',he.trans hl.symm⟩
  classical
  let φ (i : ℕ) := if hi : i≤n then Classical.choose (hLift i hi) else 0
  have hφ (i : ℕ) (hi : i≤n) : a<φ i ∧ φ i<a+3 ∧ liftedHexPhase (φ i)=p i := by
    simpa only [φ,dite_eq_left hi] using Classical.choose_spec (hLift i hi)
  have hφ0 (i : ℕ) (hi : i≤n) : 0≤φ i := ha.trans (hφ i hi).1.le
  refine ⟨φ,hφ0,?_,?_,fun i hi => (hφ i hi).2.2⟩
  · linarith only [(hφ 0 (Nat.zero_le _)).1,(hφ n le_rfl).2.1]
  · intro i hi
    have hL := hφ i hi.le
    have hR := hφ (i+1) hi
    refine ⟨?_,by linarith only [hL.1,hR.2.1]⟩
    by_contra! hh
    have hF := hAdj i hi
    rcases eq_or_lt_of_le hh with he|he
    · rw [← hL.2.2,← hR.2.2,he] at hF
      unfold projectedArea at hF
      linarith only [hF,mul_comm (liftedHexPhase (φ i)).1 (liftedHexPhase (φ i)).2]
    · have H := liftedHexPhase_area_pos_of_dist_lt_three (hφ0 (i+1) hi) he
          (by linarith only [hR.1,hL.2.1])
      rw [hL.2.2,hR.2.2,projectedArea_rev] at H
      linarith only [H,hF]

end TruthMines.FewDistances.ThreeDistance64
