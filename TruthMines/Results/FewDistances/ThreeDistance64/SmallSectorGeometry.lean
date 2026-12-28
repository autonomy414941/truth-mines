module

public import TruthMines.Results.FewDistances.ThreeDistance64.SmallSectorCount

/-! # Exact coordinate signs and slope bounds on the six small-epsilon sectors -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

private theorem hex_at_side_zero {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    liftedHexPhase x=hexSide 0 x := by simpa using liftedHexPhase_on_closed_side 0 x hx hx'

private theorem hex_at_side_one {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2) :
    liftedHexPhase x=hexSide 1 (x-1) := by
  have h := liftedHexPhase_on_closed_side 1 (x-1) (by linarith only [hx]) (by linarith only [hx'])
  have hc : ((1:ℕ):ℝ)+(x-1)=x := by push_cast; ring
  rw [hc] at h
  have hj : Fin.ofNat 6 1 = (1:Fin 6) := by decide
  rw [hj] at h
  exact h

private theorem hex_at_side_two {x : ℝ} (hx : 2 ≤ x) (hx' : x ≤ 3) :
    liftedHexPhase x=hexSide 2 (x-2) := by
  have h := liftedHexPhase_on_closed_side 2 (x-2) (by linarith only [hx]) (by linarith only [hx'])
  change liftedHexPhase (2+(x-2))=hexSide 2 (x-2) at h
  rwa [show 2+(x-2)=x by ring] at h

private theorem first_tail_shape {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 6/35) :
    0 < (liftedHexPhase x).1 ∧ |(liftedHexPhase x).2| ≤ (3/32)*|(liftedHexPhase x).1| := by
  rw [hex_at_side_zero hx (by linarith only [hx'])]
  change 0 < (1-x)*2+x*1 ∧ |(1-x)*0+x*1| ≤ (3/32)*|(1-x)*2+x*1|
  have h1 : 0 < (1-x)*2+x*1 := by linarith only [hx']
  have h2 : 0 ≤ (1-x)*0+x*1 := by linarith only [hx]
  rw [abs_of_nonneg h2,abs_of_pos h1]
  exact ⟨h1,by linarith only [hx']⟩

private theorem last_tail_shape {x : ℝ} (hx : 3-6/35 ≤ x) (hx' : x ≤ 3) :
    (liftedHexPhase x).1 < 0 ∧ |(liftedHexPhase x).2| ≤ (3/32)*|(liftedHexPhase x).1| := by
  rw [hex_at_side_two (by linarith only [hx]) hx']
  change (1-(x-2))*(-1)+(x-2)*(-2) < 0 ∧
    |(1-(x-2))*1+(x-2)*0| ≤ (3/32)*|(1-(x-2))*(-1)+(x-2)*(-2)|
  have h1 : (1-(x-2))*(-1)+(x-2)*(-2) < 0 := by linarith only [hx]
  have h2 : 0 ≤ (1-(x-2))*1+(x-2)*0 := by linarith only [hx']
  rw [abs_of_nonneg h2,abs_of_neg h1]
  exact ⟨h1,by linarith only [hx]⟩

private theorem first_central_shape {x : ℝ} (hx : 6/35 ≤ x) (hx' : x ≤ 3/2) :
    0 < (liftedHexPhase x).2 ∧ 0 ≤ (liftedHexPhase x).1 ∧
      |(liftedHexPhase x).1| ≤ (32/3)*|(liftedHexPhase x).2| := by
  by_cases h : x ≤ 1
  · rw [hex_at_side_zero (by linarith only [hx]) h]
    change 0 < (1-x)*0+x*1 ∧ 0 ≤ (1-x)*2+x*1 ∧ |(1-x)*2+x*1| ≤ (32/3)*|(1-x)*0+x*1|
    have h1 : 0 < (1-x)*0+x*1 := by linarith only [hx]
    have h2 : 0 ≤ (1-x)*2+x*1 := by linarith only [h]
    rw [abs_of_nonneg h2,abs_of_pos h1]
    exact ⟨h1,h2,by linarith only [hx]⟩
  · have hh : 1 ≤ x := le_of_not_ge h
    rw [hex_at_side_one hh (by linarith only [hx'])]
    change 0 < (1-(x-1))*1+(x-1)*1 ∧ 0 ≤ (1-(x-1))*1+(x-1)*(-1) ∧
      |(1-(x-1))*1+(x-1)*(-1)| ≤ (32/3)*|(1-(x-1))*1+(x-1)*1|
    have h1 : 0 < (1-(x-1))*1+(x-1)*1 := by linarith
    have h2 : 0 ≤ (1-(x-1))*1+(x-1)*(-1) := by linarith only [hx']
    rw [abs_of_nonneg h2,abs_of_pos h1]
    exact ⟨h1,h2,by linarith only [hh]⟩

private theorem last_central_shape {x : ℝ} (hx : 3/2 ≤ x) (hx' : x ≤ 3-6/35) :
    0 < (liftedHexPhase x).2 ∧ (liftedHexPhase x).1 ≤ 0 ∧
      |(liftedHexPhase x).1| ≤ (32/3)*|(liftedHexPhase x).2| := by
  by_cases h : x ≤ 2
  · rw [hex_at_side_one (by linarith only [hx]) h]
    change 0 < (1-(x-1))*1+(x-1)*1 ∧ (1-(x-1))*1+(x-1)*(-1) ≤ 0 ∧
      |(1-(x-1))*1+(x-1)*(-1)| ≤ (32/3)*|(1-(x-1))*1+(x-1)*1|
    have h1 : 0 < (1-(x-1))*1+(x-1)*1 := by linarith
    have h2 : (1-(x-1))*1+(x-1)*(-1) ≤ 0 := by linarith only [hx]
    rw [abs_of_nonpos h2,abs_of_pos h1]
    exact ⟨h1,h2,by linarith only [h]⟩
  · have hh : 2 ≤ x := le_of_not_ge h
    rw [hex_at_side_two hh (by linarith only [hx'])]
    change 0 < (1-(x-2))*1+(x-2)*0 ∧ (1-(x-2))*(-1)+(x-2)*(-2) ≤ 0 ∧
      |(1-(x-2))*(-1)+(x-2)*(-2)| ≤ (32/3)*|(1-(x-2))*1+(x-2)*0|
    have h1 : 0 < (1-(x-2))*1+(x-2)*0 := by linarith only [hx']
    have h2 : (1-(x-2))*(-1)+(x-2)*(-2) ≤ 0 := by linarith only [hh]
    rw [abs_of_nonpos h2,abs_of_pos h1]
    exact ⟨h1,h2,by linarith only [hx']⟩

theorem alternating_sign_eq (k : ℕ) : (-1:ℝ)^k=1 ∨ (-1:ℝ)^k= -1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h|h <;> rw [h] <;> norm_num

theorem liftedHexPhase_shift_halfturns {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    liftedHexPhase (x+3*k)=((-1:ℝ)^k) • liftedHexPhase x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x+3*((k+1:ℕ):ℝ)=(x+3*k)+3 by push_cast; ring,
      liftedHexPhase_add_three (by positivity),ih,pow_succ,
      show (-1:ℝ)^k*(-1)= -((-1:ℝ)^k) by ring,neg_smul]

/-- The index also determines the signs of the two coordinates:
tail sectors have a fixed signed edge component, and each central
sector has a fixed signed median component and a fixed edge sign. -/
theorem small_sector_coordinate_shape {x : ℝ} (hx : 0 ≤ x) :
    let j := smallSectorIndex x
    let η := (-1:ℝ)^(j/3)
    let p := liftedHexPhase x
    if j%3=0 then
      0 < η*p.1 ∧ |p.2| ≤ (3/32)*|p.1|
    else
      0 < η*p.2 ∧ |p.1| ≤ (32/3)*|p.2| ∧
        (if j%3=1 then 0 ≤ η*p.1 else η*p.1 ≤ 0) := by
  let k := ⌊(x+6/35)/3⌋₊
  let a := x-3*(k:ℝ)
  have hk₀ : (k:ℝ) ≤ (x+6/35)/3 := Nat.floor_le (by positivity)
  have hk₁ : (x+6/35)/3 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have ha₀ : -(6/35:ℝ) ≤ a := by unfold a; linarith only [hk₀]
  have ha₁ : a < 3-6/35 := by unfold a; linarith only [hk₁]
  have hDef : x=a+3*(k:ℝ) := by unfold a; ring
  have hIndex : smallSectorIndex x=3*k+(if a < 6/35 then 0 else if a < 3/2 then 1 else 2) := by
    unfold smallSectorIndex
    change 3*k+(if x+6/35-3*(k:ℝ)<12/35 then 0 else if x+6/35-3*(k:ℝ)<3/2+6/35 then 1 else 2)=_
    have h : x+6/35-3*(k:ℝ)=a+6/35 := by unfold a; ring
    rw [h]
    have h₀ : (a+6/35 < 12/35) ↔ (a < 6/35) := by constructor <;> intro <;> linarith
    have h₁ : (a+6/35 < 3/2+6/35) ↔ (a < 3/2) := by constructor <;> intro <;> linarith
    simp only [h₀,h₁]
  dsimp only
  rw [hIndex]
  let η := (-1:ℝ)^k
  have hη : |η|=1 := by simp [η,abs_pow]
  have hηη : η*η=1 := by rcases alternating_sign_eq k with h|h <;> simp [η,h]
  by_cases hT : a < 6/35
  · rw [if_pos hT,add_zero,show (3*k)%3=0 by omega,if_pos rfl,show (3*k)/3=k by omega]
    change 0<η*(liftedHexPhase x).1 ∧ |(liftedHexPhase x).2| ≤(3/32)*|(liftedHexPhase x).1|
    by_cases ha : 0 ≤ a
    · have H := first_tail_shape ha hT.le
      have he : liftedHexPhase x=η • liftedHexPhase a := by rw [hDef,liftedHexPhase_shift_halfturns ha]
      rw [he]
      change 0<η*(η*(liftedHexPhase a).1) ∧ |η*(liftedHexPhase a).2| ≤(3/32)*|η*(liftedHexPhase a).1|
      rw [← mul_assoc,hηη,one_mul,abs_mul,abs_mul,hη,one_mul,one_mul]
      exact H
    · have hK : 0<k := by
        by_contra! h
        have he : k=0 := by omega
        unfold a at ha
        rw [he,Nat.cast_zero,mul_zero,sub_zero] at ha
        exact ha hx
      let b := a+3
      have hb : 0≤b := by unfold b; linarith only [ha₀]
      have H := last_tail_shape (x := b) (by unfold b; linarith only [ha₀])
        (by unfold b; linarith only [le_of_not_ge ha])
      have hD : x=b+3*((k-1:ℕ):ℝ) := by rw [Nat.cast_sub hK, Nat.cast_one]; unfold b; linarith only [hDef]
      have he : liftedHexPhase x= -η • liftedHexPhase b := by
        rw [hD,liftedHexPhase_shift_halfturns hb]
        have hk : (-1:ℝ)^(k-1)= -η := by
          calc
            _ = -((-1:ℝ)^((k-1)+1)) := by rw [pow_succ]; ring
            _ = _ := by rw [show (k-1)+1=k by omega]
        rw [hk]
      rw [he]
      change 0<η*((-η)*(liftedHexPhase b).1) ∧ |(-η)*(liftedHexPhase b).2| ≤(3/32)*|(-η)*(liftedHexPhase b).1|
      rw [← mul_assoc,mul_neg,hηη,neg_one_mul,abs_mul,abs_mul,abs_neg,hη,one_mul,one_mul]
      exact ⟨neg_pos.mpr H.1,H.2⟩
  · have ha : 0≤a := by linarith only [le_of_not_gt hT]
    have he : liftedHexPhase x=η • liftedHexPhase a := by rw [hDef,liftedHexPhase_shift_halfturns ha]
    by_cases hC : a < 3/2
    · rw [if_neg hT,if_pos hC,show (3*k+1)%3=1 by omega,if_neg (by decide : (1:ℕ)≠0),if_pos rfl,
        show (3*k+1)/3=k by omega,he]
      change 0<η*(η*(liftedHexPhase a).2) ∧ |η*(liftedHexPhase a).1| ≤(32/3)*|η*(liftedHexPhase a).2| ∧
        0≤η*(η*(liftedHexPhase a).1)
      have H := first_central_shape (le_of_not_gt hT) hC.le
      rw [← mul_assoc,hηη,one_mul,← mul_assoc,hηη,one_mul,abs_mul,abs_mul,hη,one_mul,one_mul]
      exact ⟨H.1,H.2.2,H.2.1⟩
    · rw [if_neg hT,if_neg hC,show (3*k+2)%3=2 by omega,if_neg (by decide : (2:ℕ)≠0),
        if_neg (by decide : (2:ℕ)≠1),show (3*k+2)/3=k by omega,he]
      change 0<η*(η*(liftedHexPhase a).2) ∧ |η*(liftedHexPhase a).1| ≤(32/3)*|η*(liftedHexPhase a).2| ∧
        η*(η*(liftedHexPhase a).1)≤0
      have H := last_central_shape (le_of_not_gt hC) ha₁.le
      rw [← mul_assoc,hηη,one_mul,← mul_assoc,hηη,one_mul,abs_mul,abs_mul,hη,one_mul,one_mul]
      exact ⟨H.1,H.2.2,H.2.1⟩

end TruthMines.FewDistances.ThreeDistance64
