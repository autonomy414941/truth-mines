module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.AngularTestSound
import Mathlib.Tactic

/-! # Directed four-parameter certificate: no acceptance path discards a physical point -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure
open Radial

def Box.Holds (b : Box) (p a z R : ℝ) : Prop :=
  b.p.Holds p ∧ b.a.Holds a ∧ b.z.Holds z ∧ b.r.Holds R

theorem test_sound {p a h x t R z : ℝ} (c : Chart p a h x t R)
    (hz0 : 0≤z) (hz1 : z<1) (rc : R≤4) (ic : angular h (a*p) z≤4)
    {box : Box} {plus : Bool} (dom : box.Holds p a z R)
    (rootEq : t=selected plus (2*(denom p a*R))
      ((2*(denom p a*R))^2-lead p a*tail p a)/lead p a)
    (ok : test plus box = true) : chartGoal x h (a*p) z R := by
  obtain ⟨hp,ha,hz,hr⟩ := dom
  let o := I.int 1
  let m := o.sub box.p
  let aa := box.a.sq
  let pp := box.p.sq
  let ap := box.a.mul box.p
  let zz := box.z.sq
  let n := (o.add box.p).add ((o.add aa).mul pp)
  let sig := o.add (ap.sq.mul zz)
  let f := ((I.int 4).sub (pp.mul box.p)).add ((aa.mul pp).mul ((I.int 2).sub box.p))
  let g := ((I.int (-2)).sub box.p).add ((aa.mul box.p).mul
    (((I.int 3).add (I.smul 2 box.p)).add (pp.mul (o.add aa))))
  let b := I.smul 2 (n.mul box.r)
  let d := b.sq.sub (f.mul g)
  let ti := rootRange plus f g b d
  let h' := I.meet ⟨0,scale⟩ (((o.sub (aa.mul box.p)).sub (m.mul ti.sq)).quot n)
  let ev := ((o.add (I.smul 2 box.p)).sub (aa.mul
    ((o.add (I.smul 2 box.p)).add (pp.mul ((I.int 3).add aa))))).add (ti.sq.mul (pp.mul ((I.int 3).add aa)))
  let xi := (m.mul ti).meet ⟨0,scale⟩
  change (if f.lo≤0 || n.lo≤0 || sig.lo≤0 then false else if d.hi<0 then true else
    if ti.empty then true else if h'.empty then true else if ev.hi<0 then true else
    angularTest box.z box.r ap zz sig h' xi) = true at ok
  have good : ¬ ((f.lo≤0 || n.lo≤0 || sig.lo≤0) = true) := by intro bad; simp only [bad,if_true] at ok; contradiction
  rw [if_neg good] at ok
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,not_le] at good
  have ho : o.Holds 1 := by simpa [o] using I.holds_int 1
  have h2 : (I.int 2).Holds 2 := by simpa using I.holds_int 2
  have h3 : (I.int 3).Holds 3 := by simpa using I.holds_int 3
  have h4 : (I.int 4).Holds 4 := by simpa using I.holds_int 4
  have hneg : (I.int (-2)).Holds (-2) := by simpa using I.holds_int (-2)
  have hpp := I.holds_sq hp
  have haa := I.holds_sq ha
  have hzz := I.holds_sq hz
  have hap := I.holds_mul ha hp
  have hm := I.holds_sub ho hp
  have h2p : (I.smul 2 box.p).Holds (2*p) := by simpa using I.holds_smul hp 2
  have hn : n.Holds (denom p a) := I.holds_add (I.holds_add ho hp) (I.holds_mul (I.holds_add ho haa) hpp)
  have hsig : sig.Holds (sigma (a*p) z) := I.holds_add ho (I.holds_mul (I.holds_sq hap) hzz)
  have hf : f.Holds (lead p a) := by
    simpa only [f,lead,pow_succ p 2] using I.holds_add (I.holds_sub h4 (I.holds_mul hpp hp))
      (I.holds_mul (I.holds_mul haa hpp) (I.holds_sub h2 hp))
  have hg : g.Holds (tail p a) := I.holds_add (I.holds_sub hneg hp) (I.holds_mul (I.holds_mul haa hp)
    (I.holds_add (I.holds_add h3 h2p) (I.holds_mul hpp (I.holds_add ho haa))))
  have hb : b.Holds (2*(denom p a*R)) := by simpa [b] using I.holds_smul (I.holds_mul hn hr) 2
  have hd := I.holds_sub (I.holds_sq hb) (I.holds_mul hf hg)
  obtain ⟨fl,tr⟩ := bounded_root c rc
  have eq : lead p a*t^2-2*(2*(denom p a*R))*t+tail p a=0 := by linear_combination c.radial
  have dv := (root_cases fl eq).1
  have ht := rootRange_sound hf hg hb hd dv good.1.1 c.t_pos.le tr rootEq
  have hs := I.holds_quot (I.holds_sub (I.holds_sub ho (I.holds_mul haa hp))
    (I.holds_mul hm (I.holds_sq ht))) hn good.1.2
  have npos := show 0<denom p a by unfold denom; have := c.p_pos; positivity
  have hid := (eq_div_iff npos.ne').2 c.lapse
  have hh : h'.Holds h := I.holds_meet (holds_unit c.h_pos.le c.h_lt.le) (by rw [hid]; exact hs)
  have hev : ev.Holds (horizonTest p a t) := by
    simpa only [horizonTest,mul_assoc] using I.holds_add (I.holds_sub (I.holds_add ho h2p)
      (I.holds_mul haa (I.holds_add (I.holds_add ho h2p) (I.holds_mul hpp (I.holds_add h3 haa)))))
      (I.holds_mul (I.holds_sq ht) (I.holds_mul hpp (I.holds_add h3 haa)))
  have hx : xi.Holds x := I.holds_meet (by rw [c.x_eq]; exact I.holds_mul hm ht) (holds_unit c.x_pos.le c.x_le)
  rw [if_neg (not_negative_hi hd dv),if_neg (not_empty ht),if_neg (not_empty hh),
    if_neg (not_negative_hi hev c.surfaceGravity)] at ok
  exact angularTest_sound c hz0 hz1 ic hz hr hap hzz hsig hh hx good.2 ok

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure
