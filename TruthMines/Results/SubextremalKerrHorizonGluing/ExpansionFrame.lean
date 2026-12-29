module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionFields

/-!
# From the normal Taylor data to the six fields of the metric
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open TruthMines.BlackHoleUniqueness

@[simp] lemma conv_zero (p q : ModeJet.Profile) (z : ℝ) :
    ModeJet.convolution p q 0 z = p 0 z * q 0 z := by simp [ModeJet.convolution]

lemma model_constant (e : Data) (r : ℝ) (s : Scalar) (h : s.val e = C r) :
    Models e (Jet.cut s) (ModeJet.base fun _ => (r:ℂ)) := Models.constant h

lemma model_sixth (e : Data) :
    Models e (Jet.cut (Scalar.half*Scalar.third)) (ModeJet.base fun _ => ((1/6:ℝ):ℂ)) := by
  apply Models.constant
  rw [Scalar.val_mul, fixed_half]
  change C _ * C (3:ℂ)⁻¹ = _
  rw [← map_mul]
  congr 1
  norm_num

lemma model_twelfth (e : Data) :
    Models e (Jet.cut (Scalar.half*Scalar.half*Scalar.third))
      (ModeJet.base fun _ => ((1/12:ℝ):ℂ)) := by
  apply Models.constant
  rw [Scalar.val_mul, Scalar.val_mul, fixed_half]
  change C _ * C _ * C (3:ℂ)⁻¹ = _
  rw [← map_mul, ← map_mul]
  congr 1
  norm_num

def u2 := Jet.normal * Jet.normal
def u3 := u2 * Jet.normal

def beta {R : Type} [Values R] [HMul Scalar R R] (p q t : Jet R) :=
  Jet.normal*p.project + (Jet.cut Scalar.half*u2)*q.project +
    (Jet.cut (Scalar.half*Scalar.third)*u3)*t.project

structure Six where
  lapse : SJ
  b : SJ
  c : SJ
  yy : SJ
  cross : SJ
  φφ : SJ

namespace Fields
variable (g : Base)

def exponent := Jet.normal * g.w1.project + (Jet.cut Scalar.half * u2)*g.w2.project
def factor := g.exponent.exponential
def gamma (a p q : SJ) :=
  a.project + Jet.normal*p.project + (Jet.cut Scalar.half * u2)*q.project +
    (Jet.cut (Scalar.half*Scalar.half*Scalar.third) * u3 * g.tau3.project) * a.project

def frame : Six :=
  ⟨g.lapse.project * g.factor, beta g.b12 g.b22 g.b32, beta g.b13 g.b23 g.b33,
    g.gamma g.g22 g.k22 g.h22, g.gamma g.g23 g.k23 g.h23, g.gamma g.g33 g.k33 g.h33⟩

end Fields

structure FrameMatch {κ : ℝ} {o b c x y z : ModeJet.Scalar} (e : Data)
    (f : Six) (F : ModeJet.Frame κ o b c x y z) : Prop where
  lapse : Models e f.lapse F.lapse.val
  b : Models e f.b F.shiftY.val
  c : Models e f.c F.shiftPhi.val
  yy : Models e f.yy F.yy.val
  cross : Models e f.cross F.yPhi.val
  φφ : Models e f.φφ F.phiPhi.val

def betaProfile (x y z : ModeJet.Profile) : ModeJet.Profile :=
  let u : ModeJet.Profile := fun n _ => if n = 1 then 1 else 0
  let sq := ModeJet.convolution u u
  let cube := ModeJet.convolution sq u
  let term := fun (c : ℝ) v w => ModeJet.convolution
    (ModeJet.convolution (ModeJet.base fun _ => c) v) (ModeJet.base w)
  ModeJet.convolution u (ModeJet.base (x 0)) + term (1/2) sq (y 0) + term (1/6) cube (z 0)

lemma model_beta {R : Type} [Values R] [HMul Scalar R R] [Compatible Scalar R R]
    {e : Data} {a b c : Jet R} {x y z : ModeJet.Profile}
    (ha : Models e a x) (hb : Models e b y) (hc : Models e c z) :
    Models e (beta a b c) (betaProfile x y z) :=
  (((Models.normal e).mul ha.project).add
    (((model_half e).mul ((Models.normal e).mul (Models.normal e))).mul hb.project)).add
      (((model_sixth e).mul (((Models.normal e).mul (Models.normal e)).mul
        (Models.normal e))).mul hc.project)

namespace StationaryMatch
variable {κ : ℝ} {J : DoubleNullJetData4} {e : Data} {g : Base}
    {G : ModeJet.Stationary κ J} (h : StationaryMatch e g G)
include h

lemma factor : Models e g.factor G.expFactor.val := by
  have he := ((Models.normal e).mul h.w1.project).add
    (((model_half e).mul ((Models.normal e).mul (Models.normal e))).mul h.w2.project)
  exact he.exponential (by intro z; simp)

lemma gamma {a b c : SJ} {x y z : ModeJet.Scalar} {X : ModeJet.Background κ 0 x}
    {Y : ModeJet.Background κ κ y} {Z : ModeJet.Background κ (2*κ) z}
    (ha : Models e a X.val) (hb : Models e b Y.val) (hc : Models e c Z.val) :
    Models e (g.gamma a b c) (G.gamma X Y Z).val :=
  ((ha.project.add ((Models.normal e).mul hb.project)).add
    (((model_half e).mul ((Models.normal e).mul (Models.normal e))).mul hc.project)).add
      ((((model_twelfth e).mul (((Models.normal e).mul (Models.normal e)).mul
        (Models.normal e))).mul h.tau3.project).mul ha.project)

lemma frame : FrameMatch e g.frame G.frame :=
  ⟨h.lapse.project.mul h.factor, model_beta h.b12 h.b22 h.b32, model_beta h.b13 h.b23 h.b33,
    h.gamma h.g22 h.k22 h.h22, h.gamma h.g23 h.k23 h.h23, h.gamma h.g33 h.k33 h.h33⟩

end StationaryMatch

end TruthMines.SubextremalKerrHorizonGluing.Expansion
