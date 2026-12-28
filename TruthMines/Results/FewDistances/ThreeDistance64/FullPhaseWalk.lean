module

public import TruthMines.Results.FewDistances.ThreeDistance64.HalfPhaseWalk

/-! # Two open half-turns give the exact single-turn lift of a convex cycle -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

private theorem pos_lift_at_arbitrary_anchor {a : ℝ} (ha : 0 ≤ a) {p : ℝ × ℝ}
    (hGauge : planarHexGauge p=1) (hPos : 0 < projectedArea (liftedHexPhase a) p) :
    ∃ b : ℝ,a < b ∧ b < a+3 ∧ liftedHexPhase b=p := by
  let i := ⌊a⌋₊
  let s := a-(i:ℝ)
  have hs : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le ha)
  have hs' : s < 1 := by unfold s i; linarith only [Nat.lt_floor_add_one a]
  obtain ⟨j,t,ht,ht',hj⟩ := exists_hex_phase_of_gauge_one p hGauge
  have h : 0 < projectedArea (hexSide (Fin.ofNat 6 i) s) (hexSide j t) := by rw [← hj]; exact hPos
  have H := (hex_side_turn_pos_iff (Fin.ofNat 6 i) j hs hs' ht ht').mp h
  let k := (j-Fin.ofNat 6 i).val
  have hIndex : Fin.ofNat 6 (i+k)=j := by
    apply Fin.ext
    change (i+(j-Fin.ofNat 6 i).val)%6=j.val
    rw [Fin.val_sub]
    have hj := j.isLt
    change (i+((6-i%6)+j.val)%6)%6=j.val
    omega
  refine ⟨((i+k:ℕ):ℝ)+t,?_,?_,?_⟩
  · change 0 < (k:ℝ)+t-s ∧ (k:ℝ)+t-s < 3 at H
    push_cast
    dsimp [s] at H
    linarith only [H.1]
  · change 0 < (k:ℝ)+t-s ∧ (k:ℝ)+t-s < 3 at H
    push_cast
    dsimp [s] at H
    linarith only [H.2]
  · rw [liftedHexPhase_on_closed_side _ _ ht ht'.le,hIndex]
    exact hj.symm

private theorem positive_consecutive_order_in_half {a x y : ℝ}
    (ha : 0 ≤ a) (hx : a < x) (hx' : x < a+3) (hy : a < y) (hy' : y < a+3)
    (h : 0 < projectedArea (liftedHexPhase x) (liftedHexPhase y)) :
    x < y := by
  by_contra! hxy
  rcases eq_or_lt_of_le hxy with he|he
  · rw [he] at h
    unfold projectedArea at h
    linarith only [h,mul_comm (liftedHexPhase x).1 (liftedHexPhase x).2]
  · have H := liftedHexPhase_area_pos_of_dist_lt_three (ha.trans hy.le) he
      (by linarith only [hy,hx'])
    rw [projectedArea_rev] at H
    linarith only [H,h]

/-- A cyclic sequence of rays consists of one positive and then one
negative half-turn about a chosen anchor. It lifts through exactly
one turn, with all adjacent advances strictly below three. -/
theorem exists_full_turn_phase_walk {w : ℝ × ℝ} (hw : w≠0)
    (p : ℕ → ℝ × ℝ) (n cut : ℕ) (hcut : 0 < cut) (hcut' : cut < n)
    (hGauge : ∀ i < n,planarHexGauge (p i)=1)
    (hPos : ∀ i < cut,0 < projectedArea w (p i))
    (hNeg : ∀ i,n > i → cut ≤ i → projectedArea w (p i) < 0)
    (hAdj : ∀ i,n > i+1 → 0 < projectedArea (p i) (p (i+1)))
    (hClose : 0 < projectedArea (p (n-1)) (p 0)) :
    ∃ φ : ℕ → ℝ,(∀ i ≤ n,0 ≤ φ i) ∧ φ n=φ 0+6 ∧
      (∀ i < n,φ i<φ (i+1) ∧ φ (i+1)-φ i < 3) ∧
      (∀ i < n,liftedHexPhase (φ i)=p i) ∧ liftedHexPhase (φ n)=p 0 := by
  let A := planarHexGauge w
  have hA : 0<A := planarHexGauge_pos_of_ne_zero hw
  let w' := A⁻¹ • w
  have hw' : planarHexGauge w'=1 := by
    rw [show w'=A⁻¹ • w from rfl,planarHexGauge_smul_nonneg (inv_nonneg.mpr hA.le)]
    exact inv_mul_cancel₀ hA.ne'
  obtain ⟨j,t,ht,ht',hj⟩ := exists_hex_phase_of_gauge_one w' hw'
  let a := (j.val:ℝ)+t
  have ha : 0 ≤ a := add_nonneg (by positivity) ht
  have haa : liftedHexPhase a=w' := by
    unfold a
    rw [liftedHexPhase_on_closed_side j.val t ht ht'.le]
    have he : Fin.ofNat 6 j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [he]
    exact hj.symm
  have ha₃ : liftedHexPhase (a+3)= -w' := by rw [liftedHexPhase_add_three ha,haa]
  have hLT (i : ℕ) (hi : i < n) :
      ∃ x : ℝ, (if i < cut then a else a+3) < x ∧
        x < (if i < cut then a+3 else a+6) ∧ liftedHexPhase x=p i := by
    by_cases h : i < cut
    · simp only [h,if_true]
      apply pos_lift_at_arbitrary_anchor ha (hGauge i hi)
      rw [haa,show w'=A⁻¹ • w from rfl,show p i=(1:ℝ) • p i by simp,projectedArea_smul_both,mul_one]
      exact mul_pos (inv_pos.mpr hA) (hPos i h)
    · simp only [h,if_false]
      have H : 0 < projectedArea (liftedHexPhase (a+3)) (p i) := by
        rw [ha₃,show w'=A⁻¹ • w from rfl,← neg_smul,show p i=(1:ℝ) • p i by simp,
          projectedArea_smul_both,mul_one]
        exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr hA)) (hNeg i hi (le_of_not_gt h))
      obtain ⟨x,hx,hx',he⟩ := pos_lift_at_arbitrary_anchor (a := a+3) (by linarith only [ha])
        (hGauge i hi) H
      exact ⟨x,hx,by linarith only [hx'],he⟩
  classical
  let z (i : ℕ) := if hi : i < n then Classical.choose (hLT i hi) else 0
  let φ (i : ℕ) := if i=n then z 0+6 else z i
  have hφ (i : ℕ) (hi : i < n) :
      (if i < cut then a else a+3)<φ i ∧ φ i < (if i < cut then a+3 else a+6) ∧ liftedHexPhase (φ i)=p i := by
    simpa only [φ,z,hi.ne,if_false,dite_eq_left hi] using Classical.choose_spec (hLT i hi)
  have hz0 : z 0=φ 0 := by simp [φ, (hcut.trans hcut').ne]
  have hφn : φ n=φ 0+6 := by rw [show φ n=z 0+6 by simp [φ],hz0]
  have hFirst := hφ 0 (hcut.trans hcut')
  simp only [hcut,if_true] at hFirst
  have hLast := hφ (n-1) (by omega)
  simp only [show ¬n-1 < cut by omega,if_false] at hLast
  have hCloseRay : liftedHexPhase (φ n)=p 0 := by
    rw [hφn,liftedHexPhase_add_six (ha.trans hFirst.1.le),hFirst.2.2]
  have hN (i : ℕ) (hi : i ≤ n) : 0 ≤ φ i := by
    rcases lt_or_eq_of_le hi with hi|rfl
    · have H := (hφ i hi).1
      split_ifs at H <;> linarith only [H,ha]
    · rw [hφn]
      linarith only [ha,hFirst.1]
  refine ⟨φ,hN,hφn,?_,(fun i hi => (hφ i hi).2.2),hCloseRay⟩
  intro i hi
  by_cases hlast : i+1=n
  · have hi' : i=n-1 := by omega
    have H : φ i<φ (i+1) := by rw [hlast,hi',hφn]; linarith only [hLast.2.1,hFirst.1]
    have hDiff : φ (i+1)-φ i < 6 := by rw [hlast,hi',hφn]; linarith only [hLast.1,hFirst.2.1]
    refine ⟨H,?_⟩
    by_contra! ht
    have H' := liftedHexPhase_area_nonpos_of_dist_ge_three (hN i hi.le) ht hDiff
    rw [hlast,hCloseRay,hi',hLast.2.2] at H'
    exact (not_lt_of_ge H') hClose
  · have hj : i+1 < n := by omega
    have hA := hφ i hi
    have hB := hφ (i+1) hj
    have H : 0 < projectedArea (liftedHexPhase (φ i)) (liftedHexPhase (φ (i+1))) := by
      rw [hA.2.2,hB.2.2]
      exact hAdj i hj
    by_cases h₁ : i < cut <;> by_cases h₂ : i+1 < cut <;> simp only [h₁,h₂,if_true,if_false] at hA hB
    · exact ⟨positive_consecutive_order_in_half ha hA.1 hA.2.1 hB.1 hB.2.1 H,
        by linarith only [hA.1,hB.2.1]⟩
    · refine ⟨by linarith only [hA.2.1,hB.1],?_⟩
      by_contra! ht
      exact (not_lt_of_ge (liftedHexPhase_area_nonpos_of_dist_ge_three (hN i hi.le)
        ht (by linarith only [hA.1,hB.2.1]))) H
    · omega
    · exact ⟨positive_consecutive_order_in_half (by linarith only [ha]) hA.1
        (by linarith only [hA.2.1]) hB.1 (by linarith only [hB.2.1]) H,
        by linarith only [hA.1,hB.2.1]⟩

end TruthMines.FewDistances.ThreeDistance64
