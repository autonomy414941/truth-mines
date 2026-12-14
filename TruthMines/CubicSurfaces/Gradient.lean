import TruthMines.CubicSurfaces.Model
import TruthMines.Core.NumberTheory.Vojta.Geometry.LogDifferential.Basic

/-! # Implicit differentiation in the projected coordinates -/

open Finset Filter MvPolynomial TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {L : Type} [Field L] [CharZero L] {m : ℕ} {F : Form}
  {z : Slot m → L} {c : Fin m → L}

lemma differentiate (δ : Derivation ℚ L L) (u : Vec L) (F : Form) :
    δ (value F u) = ∑ j, δ (u j) * value (pderiv j F) u := by
  unfold value
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    simp only [map_add,hp,hr,mul_add,sum_add_distrib]
  | mul_X p k hp =>
    rw [map_mul,map_mul,Derivation.leibniz,hp,map_X,eval_X]
    simp only [pderiv_mul,map_add,map_mul,mul_add,sum_add_distrib,map_X,eval_X,smul_eq_mul,
      mul_sum]
    conv_lhs => rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact sum_congr rfl fun j _ => by ring
    · rw [sum_eq_single k]
      · simp [mul_comm]
      · intro j _ hj
        simp [pderiv_X,Ne.symm hj]
      · simp

omit [CharZero L] in
lemma euler_value (h : F.IsHomogeneous 3) (u : Vec L) (hu : value F u = 0) :
    ∑ j, u j * value (pderiv j F) u = 0 := by
  simpa only [map_sum,map_mul,map_X,eval_X,value,show eval u
    (MvPolynomial.map (Int.castRingHom L) F) = 0 from hu,map_nsmul,smul_zero] using
    congrArg (fun p => value p u) h.sum_X_mul_pderiv

def deriv (b : Basis (Slot m) L Ω[L⁄ℚ]) (k : Slot m) : Derivation ℚ L L :=
  (b.coord k).compDer (D ℚ L)

lemma deriv_apply (h : IsTranscendenceBasis ℚ z) (k j : Slot m) :
    deriv (kaehlerBasis h) k (z j) = if j = k then 1 else 0 := by
  change (kaehlerBasis h).repr (D ℚ L (z j)) k = _
  rw [← kaehlerBasis_apply h,Basis.repr_self_apply]

lemma Model.implicit (s : Model F z c) (δ : Derivation ℚ L L) (i : Fin m) :
    δ (c i) = -(δ (z (some (i,0))) * grad F z c i 0 +
      δ (z (some (i,1))) * grad F z c i 1) / grad F z c i 2 := by
  have he := differentiate δ (lift z c i) F
  rw [s.equation,map_zero,Fin.sum_univ_four] at he
  change 0 = δ (z (some (i,0))) * grad F z c i 0 +
    δ (z (some (i,1))) * grad F z c i 1 + δ (c i) * grad F z c i 2 +
    δ 1 * grad F z c i 3 at he
  rw [δ.map_one_eq_zero,zero_mul,add_zero] at he
  rw [eq_div_iff (s.regular i)]
  linear_combination -he

end CubicSurfaces
