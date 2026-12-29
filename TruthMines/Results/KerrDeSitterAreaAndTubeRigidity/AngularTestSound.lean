module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.PolarEnclosure
import Mathlib.Tactic

/-! # Polar certificate soundness in the actual type-D chart -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure
open Radial

def chartGoal (x h u z R : ℝ) : Prop :=
  1/16 < en R h u z ∧ FourCurrent.Margin (1/128) (en R h u z) (axialLog R h u z)
      (primitive x h u z-axialLog R h u z) (connection x h u z)

theorem angularTest_sound {p a h x t R z : ℝ} (c : Chart p a h x t R)
    (hz0 : 0≤z) (hz1 : z<1) (ic : angular h (a*p) z ≤ 4)
    {zi ri api zzi sigi hi xi : I} (hz : zi.Holds z) (hr : ri.Holds R)
    (hap : api.Holds (a*p)) (hzz : zzi.Holds (z^2)) (hsig : sigi.Holds (sigma (a*p) z))
    (hh : hi.Holds h) (hx : xi.Holds x) (hspos : 0<sigi.lo)
    (ok : angularTest zi ri api zzi sigi hi xi = true) : chartGoal x h (a*p) z R := by
  let o := I.int 1
  let l := hi.mul api.sq
  let y := ((o.sub zzi).mul (o.add (l.mul zzi))).root
  let j := zi.mul (o.add (l.mul ((I.smul 2 zzi).sub o)))
  let raw : I := ⟨max 0 (j.lo*scale/(2*y.hi)),4*scale⟩
  let it := if 0<y.lo then raw.meet (j.quot (I.smul 2 y)) else raw
  let L : CI := ⟨ri,it⟩
  let B : CI := ⟨(api.mul y).quot sigi,((api.mul (zi.mul xi)).quot sigi).neg⟩
  let G : CI := ⟨xi.quot sigi,((api.sq.mul (zi.mul y)).quot sigi).neg⟩
  let nn := L.norm2.add (hi.mul sigi)
  have ho : o.Holds 1 := by simpa [o] using I.holds_int 1
  have hl : l.Holds (h*(a*p)^2) := I.holds_mul hh (I.holds_sq hap)
  obtain ⟨ua,ub,_,yp,_,jp⟩ := chart_bounds c hz0 hz1
  have zp : 0≤1-z^2 := by
    have := pow_le_pow_left₀ hz0 hz1.le 2
    linarith
  have yp' : 0≤(1-z^2)*(1+h*(a*p)^2*z^2) :=
    mul_nonneg zp (by have := c.h_pos; positivity)
  have hy : y.Holds (polar h (a*p) z) :=
    I.holds_root (I.holds_mul (I.holds_sub ho hzz) (I.holds_add ho (I.holds_mul hl hzz))) yp'
  have hj : j.Holds (angularNum h (a*p) z) := by
    simpa only [j,angularNum,Int.cast_ofNat] using I.holds_mul hz
      (I.holds_add ho (I.holds_mul hl (I.holds_sub (I.holds_smul hzz 2) ho)))
  obtain ⟨hc,hi'⟩ := polar_interval hj hy jp yp ic
  have hei := not_empty hi'
  change (if 8*y.hi<j.lo then true else if it.empty then true else fieldTest L G B nn) = true at ok
  rw [if_neg hc,if_neg hei] at ok
  have hL : L.Holds (axialLog R h (a*p) z) := ⟨hr,hi'⟩
  have hG : G.Holds (primitive x h (a*p) z) := ⟨I.holds_quot hx hsig hspos,
    I.holds_neg (I.holds_quot (I.holds_mul (I.holds_sq hap) (I.holds_mul hz hy)) hsig hspos)⟩
  have hB : B.Holds (connection x h (a*p) z) := ⟨I.holds_quot (I.holds_mul hap hy) hsig hspos,
    I.holds_neg (I.holds_quot (I.holds_mul hap (I.holds_mul hz hx)) hsig hspos)⟩
  have hn : nn.Holds (en R h (a*p) z) := I.holds_add (CI.holds_norm2 hL) (I.holds_mul hh hsig)
  obtain ⟨gBound,bBound,lBound,nPos⟩ := field_bounds c hz0 hz1
  have eh : ¬ nn.lo ≤ scale/16 := by
    intro bad
    simp [fieldTest,bad] at ok
  have small : ((scale/16:ℤ):ℝ) < nn.lo := by exact_mod_cast lt_of_not_ge eh
  norm_num [scale] at small
  constructor
  · linarith only [small,hn.1]
  · have e := Real.sq_sqrt nPos.le
    have hs : nn.Holds ((Real.sqrt (en R h (a*p) z))^2) := e.symm ▸ hn
    simpa only [e] using field_sound hL hG hB hs (Real.sqrt_pos.mpr nPos) lBound gBound bBound ok

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure
