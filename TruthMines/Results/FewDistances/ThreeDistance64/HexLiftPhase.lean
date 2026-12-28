module

public import TruthMines.Results.FewDistances.ThreeDistance64.HexPhase
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Lifting the cyclic hex phases to ordinary intervals -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

noncomputable def liftedHexPhase (x : ℝ) : ℝ × ℝ :=
  hexSide (Fin.ofNat 6 ⌊x⌋₊) (x-⌊x⌋₊)

private theorem fin6_cast_add_three (n : ℕ) :
    Fin.ofNat 6 (n+3)=(Fin.ofNat 6 n)+3 := by
  apply Fin.ext
  change (n+3)%6=(n%6+3)%6
  omega

private theorem fin6_cast_add_one (n : ℕ) :
    Fin.ofNat 6 (n+1)=(Fin.ofNat 6 n)+1 := by
  apply Fin.ext
  change (n+1)%6=(n%6+1)%6
  omega

theorem hexSide_half_turn (i : Fin 6) (t : ℝ) : hexSide (i+3) t= -hexSide i t := by
  fin_cases i <;> ext <;> simp [hexSide,hexCorner] <;> ring

theorem liftedHexPhase_add_three {x : ℝ} (hx : 0≤x) :
    liftedHexPhase (x+3)= -liftedHexPhase x := by
  have hf : ⌊x+3⌋₊=⌊x⌋₊+3 := Nat.floor_add_natCast hx 3
  unfold liftedHexPhase
  rw [hf,fin6_cast_add_three,hexSide_half_turn]
  congr 1
  congr 1
  push_cast
  ring

theorem liftedHexPhase_add_six {x : ℝ} (hx : 0≤x) :
    liftedHexPhase (x+6)=liftedHexPhase x := by
  rw [show x+6=(x+3)+3 by ring, liftedHexPhase_add_three (by linarith only [hx]),
    liftedHexPhase_add_three hx,neg_neg]

/-- The lifted representative agrees with the side parametrization,
including integer side boundaries. -/
theorem liftedHexPhase_on_closed_side (n : ℕ) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    liftedHexPhase ((n:ℝ)+t)=hexSide (Fin.ofNat 6 n) t := by
  rcases lt_or_eq_of_le ht' with h|rfl
  · have hn : ⌊(n:ℝ)+t⌋₊=n :=
      (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith only [ht],by linarith only [h]⟩
    simp only [liftedHexPhase,hn,add_sub_cancel_left]
  · have hf : ⌊(n:ℝ)+1⌋₊=n+1 := by rw [← Nat.cast_one,← Nat.cast_add,Nat.floor_natCast]
    rw [liftedHexPhase,hf,fin6_cast_add_one,Nat.cast_add,Nat.cast_one,sub_self]
    simp [hexSide]

private theorem fin6_cast_sub_small {a b : ℕ} (h : a≤b) (hb : b-a<6) :
    ((Fin.ofNat 6 b)-(Fin.ofNat 6 a)).val=b-a := by
  rw [Fin.val_sub]
  change ((6-a%6)+b%6)%6=b-a
  omega

/-- In the lift, the determinant of two rays a strict positive
distance less than a half-turn apart is positive. -/
theorem liftedHexPhase_area_pos_of_dist_lt_three {x y : ℝ}
    (hx : 0≤x) (hxy : x<y) (hD : y-x<3) :
    0<projectedArea (liftedHexPhase x) (liftedHexPhase y) := by
  let i := ⌊x⌋₊
  let j := ⌊y⌋₊
  let s := x-i
  let t := y-j
  have hs : 0≤s := sub_nonneg.mpr (Nat.floor_le hx)
  have hs' : s<1 := by unfold s i; linarith only [Nat.lt_floor_add_one x]
  have ht : 0≤t := sub_nonneg.mpr (Nat.floor_le (hx.trans hxy.le))
  have ht' : t<1 := by unfold t j; linarith only [Nat.lt_floor_add_one y]
  have hij : i≤j := Nat.floor_mono hxy.le
  have hgap : j-i<6 := by
    have hh : (j:ℝ)-(i:ℝ)<6 := by dsimp [s,t] at hs hs' ht ht'; linarith only [hD,hs',ht]
    exact_mod_cast (by rw [Nat.cast_sub hij]; exact hh : ((j-i:ℕ):ℝ)<6)
  change 0<projectedArea (hexSide (Fin.ofNat 6 i) s) (hexSide (Fin.ofNat 6 j) t)
  apply (hex_side_turn_pos_iff _ _ hs hs' ht ht').mpr
  rw [fin6_cast_sub_small hij hgap,Nat.cast_sub hij]
  dsimp [s,t]
  exact ⟨by linarith only [hxy],by linarith only [hD]⟩

/-- There is no positive orientation after a half-turn has already
elapsed in a forward phase interval shorter than a full turn. -/
theorem liftedHexPhase_area_nonpos_of_dist_ge_three {x y : ℝ}
    (hx : 0≤x) (hl : 3≤y-x) (hu : y-x<6) :
    projectedArea (liftedHexPhase x) (liftedHexPhase y)≤0 := by
  rcases eq_or_lt_of_le hl with he|he
  · rw [show y=x+3 by linarith only [he],liftedHexPhase_add_three hx,projectedArea_neg_right]
    unfold projectedArea
    linarith only [mul_comm (liftedHexPhase x).1 (liftedHexPhase x).2]
  · have h := liftedHexPhase_area_pos_of_dist_lt_three (x := x+3) (y := y)
      (by linarith only [hx]) (by linarith only [he]) (by linarith only [hu])
    have hn : projectedArea (-liftedHexPhase x) (liftedHexPhase y)=
        -projectedArea (liftedHexPhase x) (liftedHexPhase y) := by
      simp only [projectedArea,Prod.fst_neg,Prod.snd_neg]
      ring
    rw [liftedHexPhase_add_three hx,hn] at h
    linarith only [h]

private theorem fin6_nat_lift (i j : Fin 6) :
    Fin.ofNat 6 (i.val+(j-i).val)=j := by
  apply Fin.ext
  change (i.val+(j-i).val)%6=j.val
  rw [Fin.val_sub]
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- Choosing an anchor ray lifts every ray on its positive side
to a forward half-turn interval. -/
theorem exists_positive_half_turn_lift (i j : Fin 6) {s t : ℝ}
    (hs : 0≤s) (hs' : s<1) (ht : 0≤t) (ht' : t<1)
    (H : 0<projectedArea (hexSide i s) (hexSide j t)) :
    ∃ x : ℝ, (i.val:ℝ)+s<x ∧ x<(i.val:ℝ)+s+3 ∧ liftedHexPhase x=hexSide j t := by
  have h := (hex_side_turn_pos_iff i j hs hs' ht ht').mp H
  let n := i.val+(j-i).val
  refine ⟨(n:ℝ)+t,?_,?_,?_⟩
  · dsimp [n]
    push_cast
    linarith only [h.1]
  · dsimp [n]
    push_cast
    linarith only [h.2]
  · rw [liftedHexPhase_on_closed_side _ _ ht ht'.le]
    rw [fin6_nat_lift]

end TruthMines.FewDistances.ThreeDistance64
