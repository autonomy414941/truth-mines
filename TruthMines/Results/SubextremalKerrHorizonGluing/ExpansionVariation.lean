module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionMetric

/-!
# The first variation in the algebra of jets
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open TruthMines.BlackHoleUniqueness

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

end TruthMines.SubextremalKerrHorizonGluing.Expansion
