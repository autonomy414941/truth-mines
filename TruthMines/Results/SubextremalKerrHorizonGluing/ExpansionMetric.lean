module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionFrame

/-!
# Metric and inverse in the algebra of jets
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open TruthMines.BlackHoleUniqueness

def symmetricBlock {R : Type} [Zero R] (d u v w a b c : R) (i j : I4) : R :=
  ![![0,d,0,0], ![d,u,v,w], ![0,v,a,b], ![0,w,b,c]] i j

namespace Six

def down (f : Six) : I4 → I4 → SJ :=
  let d := Jet.cut (-2 : Scalar) * (f.lapse * f.lapse)
  let e := -(f.yy*f.b + f.cross*f.c)
  let k := -(f.cross*f.b + f.φφ*f.c)
  let g := f.yy * (f.b*f.b) + Jet.cut (2:Scalar)*f.cross*f.b*f.c + f.φφ * (f.c*f.c)
  symmetricBlock d g e k f.yy f.cross f.φφ

def det (f : Six) := f.yy*f.φφ - f.cross*f.cross

def up (f : Six) (inv : Scalar) (i j : I4) : SJ :=
  let d := -(Jet.cut (1:Scalar) * (Jet.cut (2:Scalar)*(f.lapse*f.lapse)).inverse Scalar.half)
  let e := d*f.b
  let k := d*f.c
  let p := f.φφ * f.det.inverse inv
  let q := -f.cross * f.det.inverse inv
  let t := f.yy * f.det.inverse inv
  ![![0,d,e,k], ![d,0,0,0], ![e,0,p,q], ![k,0,q,t]] i j

end Six

lemma model_two (e : Data) :
    Models e (Jet.cut (2 : Scalar)) (ModeJet.base fun _ => ((2:ℝ) : ℂ)) :=
  model_constant e 2 2 (by simp [map_ofNat])

lemma model_negTwo (e : Data) :
    Models e (Jet.cut (-2 : Scalar)) (ModeJet.base fun _ => ((-2:ℝ) : ℂ)) :=
  model_constant e (-2) (-2) (by simp [map_ofNat])

namespace FrameMatch
variable {κ : ℝ} {o b c x y z : ModeJet.Scalar} {e : Data}
    {f : Six} {F : ModeJet.Frame κ o b c x y z} (h : FrameMatch e f F)
include h

lemma down (i j : I4) : Models e (f.down i j) (F.down i j).val := by
  have d := (model_negTwo e).mul (h.lapse.mul h.lapse)
  have p := ((h.yy.mul h.b).add (h.cross.mul h.c)).neg
  have q := ((h.cross.mul h.b).add (h.φφ.mul h.c)).neg
  have g := ((h.yy.mul (h.b.mul h.b)).add
    ((((model_two e).mul h.cross).mul h.b).mul h.c)).add (h.φφ.mul (h.c.mul h.c))
  cases i using ModeJet.four <;> cases j using ModeJet.four
  · exact Models.zero e
  · exact d
  · exact Models.zero e
  · exact Models.zero e
  · exact d
  · exact g
  · exact p
  · exact q
  · exact Models.zero e
  · exact p
  · exact h.yy
  · exact h.cross
  · exact Models.zero e
  · exact q
  · exact h.cross
  · exact h.φφ

lemma det : Models e f.det F.det.val := (h.yy.mul h.φφ).sub (h.cross.mul h.cross)

lemma up {inv : Scalar} (ho : ∀ t : inside, F.lapse.val 0 t = 1)
    (hd : ∀ t : inside, ev t (inv.val e) = (F.det.val 0 t)⁻¹)
    (hn : ∀ t, ModeJet.band t → o t ≠ 0) (hh : ∀ t, ModeJet.band t → x t*z t - y t^2 ≠ 0)
    (i j : I4) : Models e (f.up inv i j) (F.up hn hh i j).val := by
  have a := (model_two e).mul (h.lapse.mul h.lapse)
  have b := a.inverse (s := Scalar.half) (by
    intro t
    simp [ModeJet.base, ho, fixed_half])
  have d := ((model_constant e 1 1 (by simp)).mul b).neg
  have p := h.φφ.mul (h.det.inverse hd)
  have q := h.cross.neg.mul (h.det.inverse hd)
  have r := h.yy.mul (h.det.inverse hd)
  cases i using ModeJet.four <;> cases j using ModeJet.four
  · exact Models.zero e
  · exact d
  · exact d.mul h.b
  · exact d.mul h.c
  · exact d
  · exact Models.zero e
  · exact Models.zero e
  · exact Models.zero e
  · exact d.mul h.b
  · exact Models.zero e
  · exact p
  · exact q
  · exact d.mul h.c
  · exact Models.zero e
  · exact q
  · exact r

end FrameMatch

namespace UnitCut
variable {κ : ℝ} {J : DoubleNullJetData4} {e : Data} {G : ModeJet.Stationary κ J}
    {inv : Scalar} (h : UnitCut e G inv)
include h

lemma omega (z : inside) : G.frame.lapse.val 0 z = 1 := by
  change ModeJet.convolution (ModeJet.base (G.lapse.val 0)) (ModeJet.exponential _) 0 z = 1
  rw [conv_zero, ModeJet.exponential]
  simp [ModeJet.base, h.lapse, ModeJet.Symbol.normalCoord, ModeJet.Symbol.realAdd,
    ModeJet.Symbol.realMul, ModeJet.Symbol.sq, ModeJet.Symbol.scale]

lemma determinant (z : inside) : ev z (inv.val e) = (G.frame.det.val 0 z)⁻¹ := by
  rw [h.det]
  simp [ModeJet.Stationary.det, ModeJet.Frame.det, ModeJet.Stationary.frame,
    ModeJet.Stationary.gamma, ModeJet.Symbol.normalCoord, ModeJet.Symbol.realAdd,
    ModeJet.Symbol.realMul, ModeJet.Symbol.sq, ModeJet.Symbol.cube, ModeJet.Symbol.scale,
    ModeJet.Symbol.project, ModeJet.Symbol.times, ModeJet.Symbol.castRate,
    ModeJet.Symbol.realSub, ModeJet.base]

end UnitCut

end TruthMines.SubextremalKerrHorizonGluing.Expansion
