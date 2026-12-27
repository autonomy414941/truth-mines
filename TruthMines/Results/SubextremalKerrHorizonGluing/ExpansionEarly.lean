module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionFrame

/-!
# The first two stages of the linearized transport
-/

@[expose] public section
noncomputable section

namespace TruthMines.SubextremalKerrHorizonGluing.Expansion

open Substitution Latitude
open TruthMines.BlackHoleUniqueness

/-! ## Metric and inverse in the algebra of jets -/

section ExpansionMetric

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

end ExpansionMetric

/-! ## The first variation in the algebra of jets -/

section ExpansionVariation

lemma model_four (e : Data) :
    Models e (Jet.cut (4 : Scalar)) (ModeJet.base fun _ => ((4:ℝ) : ℂ)) :=
  model_constant e 4 4 (by simp [map_ofNat])

lemma model_negFour (e : Data) :
    Models e (Jet.cut (-4 : Scalar)) (ModeJet.base fun _ => ((-4:ℝ) : ℂ)) :=
  model_constant e (-4) (-4) (by simp [map_ofNat])

namespace Fields
variable (g : Base) (l : Incident)

def deltaGamma (a : SJ) (p k h : LJ) :=
  p.project + Jet.normal*k.project + (Jet.cut Scalar.half * u2)*h.project +
    (Jet.cut (Scalar.half*Scalar.half*Scalar.third) * u3) *
      (l.tau3.project * a.project + g.tau3.project * p.project)

def wave : I4 → I4 → LJ :=
  let f := g.frame
  let r := l.lapse.project * g.factor +
    f.lapse * (Jet.normal*l.w1.project + (Jet.cut Scalar.half * u2)*l.w2.project)
  let d := (Jet.cut (-4:Scalar) * f.lapse) * r
  let db := beta l.b12 l.b22 l.b32
  let dc := beta l.b13 l.b23 l.b33
  let x := g.deltaGamma l g.g22 l.g22 l.k22 l.h22
  let y := g.deltaGamma l g.g23 l.g23 l.k23 l.h23
  let z := g.deltaGamma l g.g33 l.g33 l.k33 l.h33
  let p := -(x*f.b + f.yy*db + y*f.c + f.cross*dc)
  let q := -(y*f.b + f.cross*db + z*f.c + f.φφ*dc)
  let t := x*(f.b*f.b) + Jet.cut (2:Scalar)*f.yy*f.b*db
  let u := t + Jet.cut (2:Scalar)*y*f.b*f.c + Jet.cut (2:Scalar)*f.cross*db*f.c
  let v := u + Jet.cut (2:Scalar)*f.cross*f.b*dc + z*(f.c*f.c)
  symmetricBlock d (v + Jet.cut (2:Scalar)*f.φφ*f.c*dc) p q x y z

def tensor (t : Rates) (inv : Scalar) : Tensor :=
  ⟨t, g.frame.down, g.frame.up inv, g.wave l⟩

end Fields

namespace StationaryMatch
variable {κ α : ℝ} {m : ℤ} {J R S : DoubleNullJetData4}
    {e : Data} {g : Base} {l : Incident} {G : ModeJet.Stationary κ J}
    {H : ModeJet.Wave κ α m R S} (h : StationaryMatch e g G) (a : WaveMatch e l H)
include h a

lemma deltaGamma {f : SJ} {p k w : LJ} {x y u v y' u' v' : ModeJet.Scalar}
    {F : ModeJet.Background κ 0 x} {P : ModeJet.Symbol κ α m y y'}
    {K : ModeJet.Symbol κ (α + κ) m u u'} {W : ModeJet.Symbol κ (α + 2*κ) m v v'}
    (hf : Models e f F.val) (hp : Models e p P.val) (hk : Models e k K.val)
    (hw : Models e w W.val) :
    Models e (g.deltaGamma l f p k w) (ModeJet.Wave.gamma G H F P K W).val :=
  ((hp.project.add ((Models.normal e).mul hk.project)).add
    (((model_half e).mul ((Models.normal e).mul (Models.normal e))).mul hw.project)).add
      (((model_twelfth e).mul (((Models.normal e).mul (Models.normal e)).mul
        (Models.normal e))).mul ((a.tau3.project.mul hf.project).add
          (h.tau3.project.mul hp.project)))

lemma wave (i j : I4) :
    Models e (g.wave l i j) (ModeJet.Wave.variation G H i j).val := by
  have f := h.frame
  have r := (a.lapse.project.mul h.factor).add (f.lapse.mul
    (((Models.normal e).mul a.w1.project).add
      (((model_half e).mul ((Models.normal e).mul (Models.normal e))).mul a.w2.project)))
  have d := ((model_negFour e).mul f.lapse).mul r
  have db := model_beta a.b12 a.b22 a.b32
  have dc := model_beta a.b13 a.b23 a.b33
  have x := h.deltaGamma a h.g22 a.g22 a.k22 a.h22
  have y := h.deltaGamma a h.g23 a.g23 a.k23 a.h23
  have z := h.deltaGamma a h.g33 a.g33 a.k33 a.h33
  have p := ((((x.mul f.b).add (f.yy.mul db)).add (y.mul f.c)).add (f.cross.mul dc)).neg
  have q := ((((y.mul f.b).add (f.cross.mul db)).add (z.mul f.c)).add (f.φφ.mul dc)).neg
  have two := model_two e
  have t := (x.mul (f.b.mul f.b)).add (((two.mul f.yy).mul f.b).mul db)
  have u := (t.add (((two.mul y).mul f.b).mul f.c)).add (((two.mul f.cross).mul db).mul f.c)
  have v := (u.add (((two.mul f.cross).mul f.b).mul dc)).add (z.mul (f.c.mul f.c))
  have w := v.add (((two.mul f.φφ).mul f.c).mul dc)
  cases i using ModeJet.four <;> cases j using ModeJet.four
  · exact Models.zero e
  · exact d
  · exact Models.zero e
  · exact Models.zero e
  · exact d
  · exact w
  · exact p
  · exact q
  · exact Models.zero e
  · exact p
  · exact x
  · exact y
  · exact Models.zero e
  · exact q
  · exact y
  · exact z

lemma tensor {t : Rates} {inv : Scalar}
    (r : t.Match e κ α m) (u : UnitCut e G inv) (s : ModeJet.Regular J) :
    (g.tensor l t inv).Match e (G.metric s.lapse s.det) (ModeJet.Wave.variation G H) :=
  ⟨r, h.frame.down, fun i j => h.frame.up u.omega u.determinant
    (fun x hx => by simpa [jetOmega4, hx.1, projH4_eq_self hx.1] using s.lapse x hx)
    (fun x hx => by
      simpa [jetGamma22, jetGamma23, jetGamma33, hx.1, projH4_eq_self hx.1] using s.det x hx)
    i j, h.wave a⟩

end StationaryMatch

end ExpansionVariation

/-! ## The transport matrix, drift and angular inversion -/

section ExpansionTransport

namespace Fields
variable (g : Base) (l : Incident) (t : Rates) (inv : Scalar)

def transport (i j : Fin 3) : LJ :=
  let a := l.g22.diff t.κ t.α t.ω 1
  let b := l.g23.diff t.κ t.α t.ω 1
  let c := l.g33.diff t.κ t.α t.ω 1
  let two := Jet.cut (2:Scalar)
  let x := g.g22
  let y := two*g.g23
  let z := g.g33
  let mat := ![![x*c+y*b-two*z*a, Jet.cut (-4:Scalar)*x*b+y*a, x*a],
    ![y*c-z*b, -x*c-z*a, -x*b+y*a],
    ![z*c, y*c-Jet.cut (4:Scalar)*z*b, Jet.cut (-2:Scalar)*x*c+y*b+z*a]]
  let d := (Jet.cut (4:Scalar) * g.det).inverse (Scalar.half*Scalar.half*inv)
  (-(mat i j)*d).project

def shiftY (p q : LJ) :=
  -(g.g33.project*p - g.g23.project*q) * g.det.project.inverse inv

def shiftPhi (p q : LJ) :=
  -(-g.g23.project*p + g.g22.project*q) * g.det.project.inverse inv

def drift : LJ :=
  let a := (l.g22.diff t.κ t.α t.ω 1).project
  let b := (l.g23.diff t.κ t.α t.ω 1).project
  let c := (l.g33.diff t.κ t.α t.ω 1).project
  let two := Jet.cut (2:Scalar)
  let tr := g.g33.project*a + g.g22.project*c - two*g.g23.project*b
  let w := two*l.lapse*g.lapse.inverse 1
  (w.diff t.κ t.α t.ω 1).project - tr*(two*g.det.project).inverse (Scalar.half*inv)

def k (i : Fin 3) := ![g.k22, g.k23, g.k33] i
def secondJet (i : Fin 3) := ![g.h22, g.h23, g.h33] i

end Fields

namespace StationaryMatch
variable {κ α : ℝ} {m : ℤ} {J R S : DoubleNullJetData4}
    {e : Data} {g : Base} {l : Incident} {G : ModeJet.Stationary κ J}
    {H : ModeJet.Wave κ α m R S} {t : Rates} {inv : Scalar}
    (h : StationaryMatch e g G) (a : WaveMatch e l H)
    (r : t.Match e κ α m) (u : UnitCut e G inv) (s : ModeJet.Regular J)

include h

lemma k (i : Fin 3) : Models e (g.k i) (G.k i).val := by
  cases i using ModeJet.three
  · exact h.k22
  · exact h.k23
  · exact h.k33

lemma secondJet (i : Fin 3) : Models e (g.secondJet i) (G.h i).val := by
  cases i using ModeJet.three
  · exact h.h22
  · exact h.h23
  · exact h.h33

include u s

include a r

lemma drift : Models e (g.drift l t inv) (G.drift s H).val := by
  have x := (a.g22.diff r.k r.a r.w 1).project
  have y := (a.g23.diff r.k r.a r.w 1).project
  have z := (a.g33.diff r.k r.a r.w 1).project
  have tr := ((h.g33.project.mul x).add (h.g22.project.mul z)).sub
    (((model_two e).mul h.g23.project).mul y)
  have w := ((model_two e).mul a.lapse).mul (h.lapse.inverse (s := 1)
    (by intro z; simp [u.lapse]))
  have d := ((model_two e).mul h.det.project).inverse (s := Scalar.half*inv) (by
    intro z
    simp [ModeJet.base, u.det, fixed_half, mul_comm])
  exact (w.diff r.k r.a r.w 1).project.sub (tr.mul d)

lemma transport (i j : Fin 3) : Models e (g.transport l t inv i j) (G.transport s H i j).val := by
  have x := a.g22.diff r.k r.a r.w 1
  have y := a.g23.diff r.k r.a r.w 1
  have z := a.g33.diff r.k r.a r.w 1
  have two := model_two e
  have v := two.mul h.g23
  have d := ((model_four e).mul h.det).inverse (s := Scalar.half*Scalar.half*inv) (by
    intro z
    simp [ModeJet.base, u.det, fixed_half]
    ring)
  cases i using ModeJet.three <;> cases j using ModeJet.three
  · exact ((((h.g22.mul z).add (v.mul y)).sub ((two.mul h.g33).mul x)).neg.mul d).project
  · exact ((((model_negFour e).mul h.g22).mul y).add (v.mul x)).neg.mul d |>.project
  · exact ((h.g22.mul x).neg.mul d).project
  · exact (((v.mul z).sub (h.g33.mul y)).neg.mul d).project
  · exact (((h.g22.neg.mul z).sub (h.g33.mul x)).neg.mul d).project
  · exact (((h.g22.neg.mul y).add (v.mul x)).neg.mul d).project
  · exact ((h.g33.mul z).neg.mul d).project
  · exact (((v.mul z).sub (((model_four e).mul h.g33).mul y)).neg.mul d).project
  · exact (((((model_negTwo e).mul h.g22).mul z).add (v.mul y)).add
      (h.g33.mul x)).neg.mul d |>.project

end StationaryMatch

end ExpansionTransport

/-! ## The first two transport stages on the cut -/

/-
Keep a single term for each finite index. Distinct proofs of the bound in
`Fin.ofNat` can otherwise force reduction of a full component of the
curvature tensor during dependent type checking.
-/
def transverse : I4 := 0
def generator : I4 := 1
def meridian : I4 := 2
def azimuth : I4 := 3
def yy : Fin 3 := 0
def yPhi : Fin 3 := 1
def phiPhi : Fin 3 := 2

namespace Fields
variable (g : Base) (l : Incident) (t : Rates) (inv : Scalar)

def firstDelta (c : Scalar) (p : SJ) (i : I4) : LJ :=
  let f := g.stage0.tensor l t inv
  (g.drift l t inv * p.project -
    Jet.cut (4:Scalar) * (g.lapse.project*g.lapse.project) * (f.linRicci generator i).project -
    Jet.cut (8:Scalar) * g.lapse.project * l.lapse.project * (f.ricci generator i).project) * Jet.cut c

def stageOne (c : Scalar) : Incident :=
  let p2 := -(g.g22*g.b12 + g.g23*g.b13)
  let p3 := -(g.g23*g.b12 + g.g33*g.b13)
  let d := g.firstDelta l t inv c
  let q2 := d p2 meridian + l.g22.project*g.b12.project + l.g23.project*g.b13.project
  let q3 := d p3 azimuth + l.g23.project*g.b12.project + l.g33.project*g.b13.project
  ⟨l.lapse, l.g22, l.g23, l.g33, g.shiftY inv q2 q3, g.shiftPhi inv q2 q3, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0⟩

def second (i : Fin 3) : LJ :=
  let f := g.stage1.tensor l t inv
  let q := Jet.sum3 fun j => (g.transport l t inv i j).project * (g.k j).project
  let a := tanPairA i
  let b := tanPairB i
  q - Jet.cut (2:Scalar) * (g.lapse.project*g.lapse.project) * (f.linRicci a b).project -
    Jet.cut (4:Scalar) * g.lapse.project * l.lapse.project * (f.ricci a b).project

def stageTwo (c : Scalar) : Incident :=
  let k (i : Fin 3) := g.second l t inv i * Jet.cut c
  ⟨l.lapse, l.g22, l.g23, l.g33, l.b12, l.b13, k yy, k yPhi, k phiPhi, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

end Fields

namespace StationaryMatch
variable {κ α : ℝ} {m : ℤ} {J R S : DoubleNullJetData4}
    {e : Data} {g : Base} {l : Incident} {G : ModeJet.Stationary κ J}
    {H : ModeJet.Wave κ α m R S} {t : Rates} {inv : Scalar}
    (h : StationaryMatch e g G) (a : WaveMatch e l H)
    (r : t.Match e κ α m) (u : UnitCut e G inv) (s : ModeJet.Regular J)
include h a r u s

lemma firstDelta {μ : ℝ} {c : Scalar} (hc : c.val e = C (μ⁻¹:ℝ))
    {p : SJ} {P : ModeJet.Profile} (hp : Models e p P) (i : I4) :
    let F := G.stage0.metric s.lapse s.det
    let L := ModeJet.Wave.variation G.stage0 H
    let o := ModeJet.base (G.lapse.val 0)
    let w := ModeJet.base (H.lapse.val 0)
    let conv := ModeJet.convolution
    let four := conv (ModeJet.base fun _ => ((4:ℝ):ℂ)) (conv o o)
    let eight := conv (conv (ModeJet.base fun _ => ((8:ℝ):ℂ)) o) w
    let q := conv (G.drift s H).val (ModeJet.base (P 0))
    let a := conv four (ModeJet.base ((F.linRicci L generator i).val 0))
    let b := conv eight (ModeJet.base ((F.ricci generator i).val 0))
    Models e (g.firstDelta l t inv c p i) (conv (q - a - b) (ModeJet.base fun _ => ((μ⁻¹:ℝ):ℂ))) := by
  have f := h.stage0.tensor a r u.stage0 ⟨s.lapse,s.det⟩
  have drift := h.drift a r u s
  have o := h.lapse.project
  have four := (model_four e).mul (o.mul o)
  have eight := ((model_constant e 8 8 (by simp [map_ofNat])).mul o).mul a.lapse.project
  exact (((drift.mul hp.project).sub (four.mul (f.linRicci generator i).project)).sub
    (eight.mul (f.ricci generator i).project)).mul (model_constant e _ _ hc)

lemma stageOne {μ : ℝ} {c : Scalar} (hc : c.val e = C (μ⁻¹:ℝ)) :
    WaveMatch e (g.stageOne l t inv c) (G.stageOne s H μ) := by
  have p2 := ((h.g22.mul h.b12).add (h.g23.mul h.b13)).neg
  have p3 := ((h.g23.mul h.b12).add (h.g33.mul h.b13)).neg
  have delta2 := h.firstDelta a r u s hc p2 meridian
  have delta3 := h.firstDelta a r u s hc p3 azimuth
  have q2 := (delta2.add (a.g22.project.mul h.b12.project)).add (a.g23.project.mul h.b13.project)
  have q3 := (delta3.add (a.g23.project.mul h.b12.project)).add (a.g33.project.mul h.b13.project)
  have d := h.det.project.inverse (s := inv) u.det
  have y := ((h.g33.project.mul q2).sub (h.g23.project.mul q3)).neg.mul d
  have z := ((h.g23.project.neg.mul q2).add (h.g22.project.mul q3)).neg.mul d
  exact ⟨a.lapse, a.g22, a.g23, a.g33, y, z, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e, Models.zero e⟩

lemma second (i : Fin 3) :
    Models e (g.second l t inv i) (G.second s H i).val := by
  have f := h.stage1.tensor a r u.stage1 ⟨s.lapse,s.det⟩
  have q := Models.sum3 fun j => (h.transport a r u s i j).project.mul (h.k j).project
  have o := h.lapse.project
  have two := (model_two e).mul (o.mul o)
  have four := ((model_four e).mul o).mul a.lapse.project
  exact (q.sub (two.mul (f.linRicci (tanPairA i) (tanPairB i)).project)).sub
    (four.mul (f.ricci (tanPairA i) (tanPairB i)).project)

lemma order2 {μ : ℝ} {c : Scalar} (hc : c.val e = C (μ⁻¹:ℝ)) (i : Fin 3) :
    Models e (g.second l t inv i * Jet.cut c) ((G.second s H i).divConst μ).val :=
  (h.second a r u s i).mul (model_constant e _ _ hc)

lemma stageTwo {μ : ℝ} {c : Scalar} (hc : c.val e = C (μ⁻¹:ℝ)) :
    WaveMatch e (g.stageTwo l t inv c) (G.stageTwo s H μ) := by
  have k := h.order2 a r u s hc
  exact ⟨a.lapse, a.g22, a.g23, a.g33, a.b12, a.b13, k yy, k yPhi, k phiPhi, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e, Models.zero e, Models.zero e,
    Models.zero e, Models.zero e, Models.zero e⟩
end StationaryMatch

end TruthMines.SubextremalKerrHorizonGluing.Expansion
