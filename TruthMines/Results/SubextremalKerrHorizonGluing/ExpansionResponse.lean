module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionKerr
public import TruthMines.Results.SubextremalKerrHorizonGluing.ModePoles
public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeKernel
public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionLate
public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeReduction

/-!
# From incident profiles to two moments
-/

@[expose] public section
noncomputable section

namespace TruthMines.SubextremalKerrHorizonGluing.Expansion

open Substitution Latitude

/-! ## Two gravitational helicities and the lapse channel -/

section ExpansionIncident

namespace Kerr
open Scalar

def inputData (b : ℝ) (hb : |b| < 1) (k : ℤ) (f g w : ModeJet.Datum) : Data where
  b := b
  m := 2*k
  sub := hb
  input := ![amplitude k f.q f.smooth, amplitude (-k) g.q g.smooth, lapseAmplitude k w.q w.smooth]

def sdet := 4*invH
def shear22 := g22 * (Linear.input 0 + Linear.input 1)
def shear23 := (imaginary*sdet) * (Linear.input 0 - Linear.input 1)
def shear33 := -g33 * (Linear.input 0 + Linear.input 1)

def pInput : Incident where
  g22 := Jet.cut (gravity*shear22)
  g23 := Jet.cut (gravity*shear23)
  g33 := Jet.cut (gravity*shear33)

def qInput : Incident where
  g22 := Jet.cut shear22
  g23 := Jet.cut shear23
  g33 := Jet.cut shear33

def lapseInput : Incident where
  lapse := Jet.cut (half*Linear.input 2)

lemma convolution_base (f g : ℝ → ℂ) :
    ModeJet.convolution (ModeJet.base f) (ModeJet.base g) =
      ModeJet.base (fun z => f z * g z) := by
  funext n z
  cases n with
  | zero => exact conv_zero _ _ _
  | succ n =>
    apply Finset.sum_eq_zero
    rintro (_|i) _
    · simp [ModeJet.base]
    · simp [ModeJet.base]

variable (b : ℝ) (hb : |b| < 1) (k : ℤ) (f g w : ModeJet.Datum)

lemma ev_pos (z : inside) :
    ev z ((inputData b hb k f g w).input 0) = f.spin (k+1) (k-1) z := by
  change ev z (amplitude k f.q f.smooth) = _
  simp [amplitude, weight, ModeJet.Datum.spin]

lemma ev_neg (z : inside) :
    ev z ((inputData b hb k f g w).input 1) = g.spin (k-1) (k+1) z := by
  change ev z (amplitude (-k) g.q g.smooth) = _
  rw [amplitude, weight, show -k+1 = -(k-1) by omega, show -k-1 = -(k+1) by omega,
    Int.natAbs_neg, Int.natAbs_neg]
  simp [ModeJet.Datum.spin, mul_comm]

lemma ev_lapse (z : inside) :
    ev z ((inputData b hb k f g w).input 2) = w.scalar k z := by
  change ev z (lapseAmplitude k w.q w.smooth) = _
  simp [lapseAmplitude, radial, ModeJet.Datum.scalar, pow_two]

lemma ev_sdet (e : Data) (z : inside) :
    ev z (sdet.val e) = cylKerrSdet e.b := by
  simp [sdet, cylKerrSdet, map_ofNat, div_eq_mul_inv]

lemma ev_shear22 (z : inside) :
    ev z (shear22.val (inputData b hb k f g w)) = f.c22 g k b z := by
  rw [shear22, Linear.val_left, Linear.val_add, Linear.val_input, Linear.val_input,
    map_mul, map_add, ev_g22, ev_pos, ev_neg]
  rfl

lemma ev_shear23 (z : inside) :
    ev z (shear23.val (inputData b hb k f g w)) = f.c23 g k b z := by
  rw [shear23, Linear.val_left, Linear.val_sub, Linear.val_input, Linear.val_input,
    val_mul, map_mul, map_sub, map_mul, val_i, ev_C, ev_sdet, ev_pos, ev_neg]
  rfl

lemma ev_shear33 (z : inside) :
    ev z (shear33.val (inputData b hb k f g w)) = f.c33 g k b z := by
  rw [shear33, Linear.val_left, Linear.val_add, Linear.val_input, Linear.val_input,
    val_neg, map_mul, map_add, map_neg, ev_g33, ev_pos, ev_neg]
  rfl

def boostProfile (a : ℝ) (f : ℝ → ℂ) : ModeJet.Profile :=
  let c (r : ℝ) := ModeJet.base fun _ => (r:ℂ)
  ModeJet.convolution (ModeJet.convolution (c a) (c 1)) (ModeJet.base f)

lemma boost {e : Data} {x : Linear} {f : ℝ → ℂ} {a : ℝ} {c : Scalar}
    (hc : c.val e = C a) (hx : ∀ z : inside, ev z (x.val e) = f z) :
    Models e (Jet.cut (c*x)) (boostProfile a f) := by
  simp only [boostProfile, convolution_base, Complex.ofReal_one, mul_one]
  exact Models.cut fun z => by rw [get_linear, Linear.val_left, map_mul, hc, ev_C, hx]

lemma unscaled {e : Data} {x : Linear} {f : ℝ → ℂ}
    (hx : ∀ z : inside, ev z (x.val e) = f z) :
    Models e (Jet.cut x)
      (ModeJet.convolution (ModeJet.base fun _ => ((1:ℝ):ℂ)) (ModeJet.base f)) := by
  rw [convolution_base]
  exact Models.cut fun z => by rw [get_linear, hx, Complex.ofReal_one, one_mul]

lemma pInput_match :
    WaveMatch (inputData b hb k f g w) pInput (f.p g k b) := by
  have c := val_gravity (inputData b hb k f g w)
  exact ⟨Models.zero _, boost c (ev_shear22 b hb k f g w),
    boost c (ev_shear23 b hb k f g w), boost c (ev_shear33 b hb k f g w), Models.zero _, Models.zero _, Models.zero _, Models.zero _,
    Models.zero _, Models.zero _, Models.zero _, Models.zero _, Models.zero _,
    Models.zero _, Models.zero _, Models.zero _, Models.zero _, Models.zero _,
    Models.zero _⟩

lemma qInput_match :
    WaveMatch (inputData b hb k f g w) qInput (f.qSym g k b) := by
  exact ⟨Models.zero _, unscaled (ev_shear22 b hb k f g w),
    unscaled (ev_shear23 b hb k f g w), unscaled (ev_shear33 b hb k f g w), Models.zero _, Models.zero _, Models.zero _, Models.zero _,
    Models.zero _, Models.zero _, Models.zero _, Models.zero _, Models.zero _,
    Models.zero _, Models.zero _, Models.zero _, Models.zero _, Models.zero _,
    Models.zero _⟩

lemma lapseInput_match :
    WaveMatch (inputData b hb k f g w) lapseInput (w.qScalar k b) := by
  exact ⟨boost (fixed_half _) (x := Linear.input 2) (ev_lapse b hb k f g w),
    Models.zero _, Models.zero _, Models.zero _, Models.zero _, Models.zero _,
    Models.zero _, Models.zero _, Models.zero _, Models.zero _, Models.zero _,
    Models.zero _, Models.zero _, Models.zero _, Models.zero _, Models.zero _,
    Models.zero _, Models.zero _, Models.zero _⟩

end Kerr

end ExpansionIncident

/-! ## The two moments as linear expressions in three incident amplitudes -/

open TruthMines.BlackHoleUniqueness

namespace Kerr

def qResponse (l : Incident) (i : Fin 3) : Linear :=
  (background.firstResponse l light invDet shortStep i).atOrder 0

def qTotal (i : Fin 3) := qResponse qInput i + qResponse lapseInput i

lemma responseQ {e : Data} {m : ℤ} {R S : DoubleNullJetData4}
    {H : ModeJet.Wave (unitKerrKappa e.b) (-unitKerrKappa e.b) m R S}
    {l : Incident} (hm : e.m = m) (a : WaveMatch e l H) (i : Fin 3) (z : inside) :
    ev z ((qResponse l i).val e) = (ModeJet.responseQ e.b e.sub H i).val 0 z := by
  have h := stationary e
  have s := ModeJet.kerrRegular e.b
  have r := light_match hm
  have u := unit e
  have first := h.stageOne a r u s (val_shortStep e)
  exact h.second first r u s i 0 z

variable (b : ℝ) (hb : |b| < 1) (k : ℤ) (f g w : ModeJet.Datum)

lemma frequency : (inputData b hb k f g w).m = ((2*k:ℤ):ℝ) := by
  simp [inputData]

lemma valueQ (i : Fin 3) (z : inside) :
    ev z ((qTotal i).val (inputData b hb k f g w)) = ModeJet.Q b hb k f g w z i := by
  have hm := frequency b hb k f g w
  rw [qTotal, Linear.val_add, map_add, responseQ hm (qInput_match b hb k f g w),
    responseQ hm (lapseInput_match b hb k f g w)]
  rfl

end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
