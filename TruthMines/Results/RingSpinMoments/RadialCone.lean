module

public import TruthMines.Results.RingSpinMoments.ConeScale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The mixed radial entry gives the derivative equation. The radial entry then removes the radial component from the projection. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


variable {r : RingData} {H : SymmetricField} {B : MatFn} {x d : FieldFn} {n : Vec}

lemma Null.directional_one (hn : Null n) (f : FieldFn) :
    jet n (directional radialOne f) = -2*jet n w*jet n (euler f) := by
  rw [direction_one,map_sub,map_mul,hn.jet_t,zero_mul,map_mul,map_mul,map_ofNat]
  ring

lemma Null.shear (hn : Null n) (f : FieldFn) :
    jet n (Kelvin.shear f) = -2*jet n w*(jet n f + jet n (euler f)) := by
  rw [Kelvin.shear,map_sub,hn.directional_one,map_mul,map_mul,map_ofNat]
  ring

lemma difference_G (r : RingData) (hn : Null n) (x d : FieldFn) :
    ∃ g : FieldFn, aeval x r.G - aeval (x-t*d) r.G = t*d*g ∧
      jet n g = aeval (jet n x) (derivative r.G) := by
  obtain ⟨g,hg,hd⟩ := divided (jet n) (hn.other x d) r.G
  rw [sub_sub_cancel] at hg
  exact ⟨g,hg,hd⟩

lemma RingEnd.slope (h : RingEnd r H B x d) (ε : Bool) :
    let J := jet (direction ε)
    J d * aeval (J x) r.G = 2 * aeval (J x) r.P * J (euler x) := by
  let n := direction ε
  let J := jet n
  have hn : Null n := direction_null ε
  obtain ⟨g,hg,hg'⟩ := difference_G r hn x d
  have hm := (h.mixed_reduced hg).jet_eq n
  simp only [map_pow,map_mul,map_add,map_sub,map_ofNat,hn.jet_t,zero_mul,
    sub_zero,add_zero,← aeval_algHom_apply,r.map_base,r.base_diag,hg',
    hn.directional_one,hn.shear,width] at hm
  have hd := h.axis_derivative ε
  have he : J d * aeval (J x) (derivative r.G) * J (euler x) =
      2 * aeval (J x) r.G * (J d + J (euler d)) := hd
  apply mul_left_cancel₀ (mul_ne_zero (jet_w_ne ε)
    (mul_ne_zero (jet_ne_of_start h.scale (direction ε)) (h.G_ne ε)))
  dsimp only [J,n] at hm he ⊢
  linear_combination hm - 2 * jet (direction ε) w * aeval (jet (direction ε) x) r.P *
    jet (direction ε) (euler x) * he

lemma RingEnd.no_radial (h : RingEnd r H B x d) (ε : Bool) :
    jet (direction ε) (evaluate H.coeffs coord coord) = 0 := by
  let n := direction ε
  have hn : Null n := direction_null ε
  obtain ⟨g,hg,hg'⟩ := difference_G r hn x d
  have hr := (h.radial_reduced hg).jet_eq n
  simp only [map_pow,map_mul,map_add,map_sub,map_one,map_neg,map_ofNat,hn.jet_t,zero_mul,
    sub_zero,← aeval_algHom_apply,r.map_base,r.base_diag,hg',width] at hr
  have he := h.axis_derivative ε
  have hm := h.slope ε
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (jet_ne_of_start h.scale n))
    (pow_ne_zero 2 (h.G_ne ε)))
  dsimp only [n] at hr he hm ⊢
  linear_combination hr - aeval (jet (direction ε) x) r.P * jet (direction ε) (euler x) * he -
    jet (direction ε) d * aeval (jet (direction ε) x) r.G * hm

end Kelvin

end TruthMines.Results.RingSpinMoments
