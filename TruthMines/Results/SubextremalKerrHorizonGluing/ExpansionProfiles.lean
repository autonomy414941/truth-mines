module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionInverse
public import TruthMines.Results.SubextremalKerrHorizonGluing.CylindricalBackground

/-!
# The Kerr factors and their values on the open cylinder
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


namespace Kerr
open Scalar

def r := 1-latitude^2
def width := 1+spinVar^2
def w := 1+spinVar^2*latitude^2
def invW := plusInv * minusInv
def gravity := (1-spinVar^2)*half^2
def invGravity := 4*invGap
def invDet := width^2 * half^4

@[simp] lemma ev_half (e : Data) (z : inside) :
    ev z (half.val e) = (2:ℂ)⁻¹ := rfl

@[simp] lemma ev_invH (e : Data) (z : inside) :
    ev z (invH.val e) = (1+(e.b:ℂ)^2)⁻¹ := by
  change (h e.b)⁻¹ = _
  simp [h_eq]

@[simp] lemma ev_radialInv (e : Data) (z : inside) :
    ev z (radialInv.val e) = (1-(z.val:ℂ)^2)⁻¹ := by
  change ev z invR = _
  simp [invR, radial, pow_two]

@[simp] lemma ev_invW (e : Data) (z : inside) :
    ev z (invW.val e) = (1+(e.b:ℂ)^2*z.val^2)⁻¹ := by
  change ev z (invT e.b * invT (-e.b)) = _
  rw [map_mul, invT, invT, ev_reciprocal, ev_reciprocal, ← mul_inv]
  congr 1
  simp [T,spin]
  ring_nf
  simp [Complex.I_sq]

@[simp] lemma ev_invGravity (e : Data) (z : inside) :
    ev z (invGravity.val e) = ((unitKerrKappa e.b : ℝ):ℂ)⁻¹ := by
  change ev z ((4:A) * C ((1-e.b^2:ℝ):ℂ)⁻¹) = _
  rw [unitKerrKappa, Complex.ofReal_div, inv_div]
  simp [div_eq_mul_inv, map_ofNat]

def g22 : Scalar :=
  4*w * (invH^2 * radialInv)

lemma ev_g22 (e : Data) (z : inside) :
    ev z (g22.val e) = cylKerrG22_1D e.b z := by
  norm_num [g22, cylKerrG22_1D, w, div_eq_mul_inv, -mul_inv_rev, mul_inv, inv_pow, map_ofNat]

def g33 : Scalar :=
  4*r * (invW)

lemma ev_g33 (e : Data) (z : inside) :
    ev z (g33.val e) = cylKerrG33_1D e.b z := by
  norm_num [g33, cylKerrG33_1D, r, div_eq_mul_inv, -mul_inv_rev, mul_inv, inv_pow, map_ofNat]

def b12 : Scalar :=
  let b := spinVar
  let z := latitude
  (-b^2*width^2*z*r * (invW^2))

lemma ev_b12 (e : Data) (z : inside) :
    ev z (b12.val e) = cylKerrB12_1D e.b z := by
  norm_num [b12, cylKerrB12_1D, width, r, div_eq_mul_inv, -mul_inv_rev, mul_inv, inv_pow, map_ofNat]

def b13 : Scalar :=
  let b := spinVar
  let z := latitude
  (-b*((b^4 - b^2)*z^2 - b^2 - 3) * (half * invW))

lemma ev_b13 (e : Data) (z : inside) :
    ev z (b13.val e) = cylKerrB13_1D e.b z := by
  norm_num [b13, cylKerrB13_1D, div_eq_mul_inv, -mul_inv_rev, mul_inv, inv_pow, map_ofNat]

def k22 : Scalar :=
  (-8 * (radialInv * invW))

lemma ev_k22 (e : Data) (z : inside) :
    ev z (k22.val e) = cylKerrK22_1D e.b z := by
  norm_num [k22, cylKerrK22_1D, div_eq_mul_inv, -mul_inv_rev, mul_inv, inv_pow, map_ofNat]

def k23 : Scalar :=
  let b := spinVar
  let z := latitude
  (-8*b^3*z*r * (invW^2))

lemma ev_k23 (e : Data) (z : inside) :
    ev z (k23.val e) = cylKerrK23_1D e.b z := by
  norm_num [k23, cylKerrK23_1D, r, div_eq_mul_inv, -mul_inv_rev, mul_inv, inv_pow, map_ofNat]

def k33 : Scalar :=
  let b := spinVar
  let z := latitude
  4*r *
    ((b^6 - b^4)*z^4 + (-b^6 - 2*b^4 - 5*b^2)*z^2 + (b^4 + b^2 - 2)) * (invW^3)

lemma ev_k33 (e : Data) (z : inside) :
    ev z (k33.val e) = cylKerrK33_1D e.b z := by
  norm_num [k33, cylKerrK33_1D, r, div_eq_mul_inv, -mul_inv_rev, mul_inv, inv_pow, map_ofNat]

def w1 : Scalar :=
  let b := spinVar
  let z := latitude
  (3*b^10*z^6 - 3*b^10*z^4 - 6*b^8*z^6 + 12*b^8*z^4 -
    18*b^8*z^2 + 3*b^6*z^6 + 9*b^6*z^4 - 45*b^6*z^2 + b^6 +
    30*b^4*z^4 - 48*b^4*z^2 - 6*b^4 + 15*b^2*z^2 - 15*b^2 + 4) * (half^4 * invGravity * invW^3)

lemma ev_w1 (e : Data) (z : inside) :
    ev z (w1.val e) = cylKerrW1_1D e.b z := by
  norm_num [w1, cylKerrW1_1D, div_eq_mul_inv, -mul_inv_rev, mul_inv, inv_pow, map_ofNat]

def b22 : Scalar :=
  let b := spinVar
  let z := latitude
  b^2*z*width^2*(z^2 - 1) *
    (3*b^10*z^6 - 3*b^10*z^4 - 6*b^8*z^6 + 12*b^8*z^4 -
      30*b^8*z^2 + 3*b^6*z^6 + 9*b^6*z^4 - 81*b^6*z^2 +
      5*b^6 + 30*b^4*z^4 - 84*b^4*z^2 + 6*b^4 +
      3*b^2*z^2 - 3*b^2 + 8) * (half^2 * invGravity * invW^5)

lemma ev_b22 (e : Data) (z : inside) :
    ev z (b22.val e) = cylKerrB22_1D e.b z := by
  norm_num [b22, cylKerrB22_1D, width, div_eq_mul_inv, -mul_inv_rev, mul_inv, inv_pow, map_ofNat]

def b23 : Scalar :=
  let b := spinVar
  let z := latitude
  (-b) *
    (3*b^14*z^8 - 3*b^14*z^6 - 9*b^12*z^8 + 12*b^12*z^6 -
      21*b^12*z^4 + 9*b^10*z^8 - 6*b^10*z^6 - 30*b^10*z^4 -
      b^10*z^2 - 3*b^8*z^8 + 36*b^8*z^6 - 12*b^8*z^4 +
      28*b^8*z^2 + b^8 - 39*b^6*z^6 + 54*b^6*z^4 +
      102*b^6*z^2 + 3*b^6 - 87*b^4*z^4 + 116*b^4*z^2 +
      21*b^4 - 53*b^2*z^2 + 25*b^2 - 18) * (half^3 * invGravity * invW^4)

lemma ev_b23 (e : Data) (z : inside) :
    ev z (b23.val e) = cylKerrB23_1D e.b z := by
  norm_num [b23, cylKerrB23_1D, div_eq_mul_inv, -mul_inv_rev, mul_inv, inv_pow, map_ofNat]

def h22 : Scalar :=
  let b := spinVar
  let z := latitude
  2 *
    (b^10*z^8 - 5*b^10*z^6 + 4*b^10*z^4 - b^8*z^8 - 4*b^8*z^2 +
      5*b^6*z^6 + 2*b^6*z^4 - 21*b^6*z^2 + 18*b^4*z^4 -
      28*b^4*z^2 - 2*b^4 + 5*b^2*z^2 - 7*b^2 + 1) * (invGravity * (-radialInv) * invW^4)

lemma ev_h22 (e : Data) (z : inside) :
    ev z (h22.val e) = cylKerrH22_1D e.b z := by
  have he : (z.val:ℂ)^2 - 1 = -(1 - (z.val:ℂ)^2) := by ring
  norm_num [h22, cylKerrH22_1D, div_eq_mul_inv, -mul_inv_rev, mul_inv, inv_pow, map_ofNat, -neg_sub, he, inv_neg]

def h23 : Scalar :=
  let b := spinVar
  let z := latitude
  b^3*z*(z^2 - 1) *
    (2*b^10*z^6 + b^10*z^4 - 4*b^8*z^6 + 15*b^8*z^4 -
      22*b^8*z^2 + 2*b^6*z^6 + 11*b^6*z^4 - 48*b^6*z^2 -
      7*b^6 + 21*b^4*z^4 - 38*b^4*z^2 - 13*b^4 +
      12*b^2*z^2 - 5*b^2 + 9) * (invGravity * invW^5)

lemma ev_h23 (e : Data) (z : inside) :
    ev z (h23.val e) = cylKerrH23_1D e.b z := by
  norm_num [h23, cylKerrH23_1D, div_eq_mul_inv, -mul_inv_rev, mul_inv, inv_pow, map_ofNat]

def h33 : Scalar :=
  let b := spinVar
  let z := latitude
  (-(z^2 - 1)) *
    (b^16*z^10 - 2*b^16*z^8 + b^16*z^6 - 3*b^14*z^10 +
      5*b^14*z^8 - 17*b^14*z^6 + 15*b^14*z^4 + 3*b^12*z^10 -
      3*b^12*z^8 - 44*b^12*z^6 + 59*b^12*z^4 - 5*b^12*z^2 -
      b^10*z^10 + 15*b^10*z^8 - 64*b^10*z^6 + 116*b^10*z^4 -
      15*b^10*z^2 - 3*b^10 - 15*b^8*z^8 - 13*b^8*z^6 +
      132*b^8*z^4 - 5*b^8*z^2 - 9*b^8 - 55*b^6*z^6 +
      101*b^6*z^4 + 43*b^6*z^2 - 9*b^6 - 39*b^4*z^4 +
      62*b^4*z^2 + 7*b^4 - 16*b^2*z^2 + 16*b^2 - 2) * (invGravity * invW^6)

lemma ev_h33 (e : Data) (z : inside) :
    ev z (h33.val e) = cylKerrH33_1D e.b z := by
  norm_num [h33, cylKerrH33_1D, div_eq_mul_inv, -mul_inv_rev, mul_inv, inv_pow, map_ofNat]

end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
