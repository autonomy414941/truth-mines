module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionProfiles
public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionFrame
public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeKerr

/-!
# Stationary jet and two resonant weights for subextremal Kerr
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open TruthMines.BlackHoleUniqueness
namespace Kerr
open Scalar

def background : Base where
  lapse := Jet.cut 1
  g22 := Jet.cut g22
  g33 := Jet.cut g33
  b12 := Jet.cut b12
  b13 := Jet.cut b13
  k22 := Jet.cut k22
  k23 := Jet.cut k23
  k33 := Jet.cut k33
  w1 := Jet.cut w1
  b22 := Jet.cut b22
  b23 := Jet.cut b23
  h22 := Jet.cut h22
  h23 := Jet.cut h23
  h33 := Jet.cut h33

lemma stationary (e : Data) :
    StationaryMatch e background (ModeJet.kerr e.b e.sub) :=
  ⟨model_constant e 1 1 (by simp),
    Models.cut (fun z => ev_g22 e z),
    Models.zero e,
    Models.cut (fun z => ev_g33 e z),
    Models.cut (fun z => ev_b12 e z),
    Models.cut (fun z => ev_b13 e z),
    Models.cut (fun z => ev_k22 e z),
    Models.cut (fun z => ev_k23 e z),
    Models.cut (fun z => ev_k33 e z),
    Models.cut (fun z => ev_w1 e z),
    Models.cut (fun z => ev_b22 e z),
    Models.cut (fun z => ev_b23 e z),
    Models.cut (fun z => ev_h22 e z),
    Models.cut (fun z => ev_h23 e z),
    Models.cut (fun z => ev_h33 e z),
    Models.zero e, Models.zero e, Models.zero e, Models.zero e⟩

lemma detInverse (e : Data) : invDet.val e * (g22.val e * g33.val e) = 1 := by
  have h := Scalar.test (invDet * (g22*g33) - 1) (by decide +kernel) e
  simpa only [val_sub, val_mul, val_one, sub_eq_zero] using h

lemma unit (e : Data) : UnitCut e (ModeJet.kerr e.b e.sub) invDet := by
  refine ⟨fun _ => by change ((1:ℝ):ℂ) = 1; simp, ?_⟩
  intro z
  rw [← (stationary e).det 0 z, get_scalar]
  change ev z (invDet.val e) = (ev z (((0+g22*g33) - (0+0*0) : Scalar).val e))⁻¹
  simp only [val_sub, val_add, val_mul, val_zero, mul_zero, sub_zero, zero_add]
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, detInverse, map_one]

def light : Rates := ⟨gravity, -gravity, imaginary*modeVar⟩
def heavy : Rates := ⟨gravity, -2*gravity, imaginary*modeVar⟩
def shortStep := -invGravity
def longStep := -half * invGravity

lemma val_gravity (e : Data) : gravity.val e = C (unitKerrKappa e.b) := by
  simp only [gravity, val_mul, val_sub, val_one, val_pow, val_spin, fixed_half]
  rw [← map_one C, ← map_pow, ← map_sub, ← map_pow, ← map_mul]
  congr 1
  simp [unitKerrKappa]
  ring

lemma val_invGravity (e : Data) : invGravity.val e = C ((unitKerrKappa e.b)⁻¹ : ℝ) := by
  change (4:A) * C ((1-e.b^2:ℝ):ℂ)⁻¹ = _
  simp [unitKerrKappa, div_eq_mul_inv, map_ofNat]

lemma val_shortStep (e : Data) : shortStep.val e = C ((-unitKerrKappa e.b)⁻¹:ℝ) := by
  simp [shortStep, val_invGravity]

lemma val_longStep (e : Data) : longStep.val e = C ((-2*unitKerrKappa e.b)⁻¹:ℝ) := by
  rw [longStep, val_mul, val_neg, val_invGravity, fixed_half, ← map_neg, ← map_mul]
  congr 1
  simp [mul_comm]

lemma light_match {e : Data} {m : ℤ} (hm : e.m = m) :
    light.Match e (unitKerrKappa e.b) (-unitKerrKappa e.b) m :=
  ⟨val_gravity e, by simp [light, val_gravity], by simp [light, hm]⟩

lemma heavy_match {e : Data} {m : ℤ} (hm : e.m = m) :
    heavy.Match e (unitKerrKappa e.b) (-2*unitKerrKappa e.b) m :=
  ⟨val_gravity e, by simp [heavy, val_gravity, map_ofNat]; ring, by simp [heavy, hm]⟩

end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
