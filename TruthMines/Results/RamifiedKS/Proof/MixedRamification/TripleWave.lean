module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.TripleForm

/-!
# Completing the square along the graph of addition
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Theta

open TruthMines.Core.Geometry.Hodge
open Finset Filter Complex
open scoped Topology ComplexConjugate Real

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {L : Submodule ℤ V}
variable (H : HermitianPolarization L)

def onto (a b c : V) : V × V :=
  (a+((1:ℝ)/3) • (c-(a+b)),b+((1:ℝ)/3) • (c-(a+b)))

theorem onto_sub (a b c x y : V) :
    onto (a-x) (b-y) (c-(x+y)) = onto a b c - (x,y) := by
  unfold onto
  rw [show c-(x+y)-(a-x+(b-y)) = c-(a+b) by abel]
  apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> abel

theorem onto_herm (a b c x y : V) :
    herm (triple H) (onto a b c) (x,y) =
      herm H a x + herm H b y + herm H c (x+y) := by
  simp only [triple_herm,onto,herm_add_left,herm_add_right,herm_real_left,herm_sub_left,
    ofReal_div,ofReal_one,ofReal_ofNat]
  ring

theorem onto_size (a b c : V) :
    (size H a:ℂ) + size H b + size H c =
      (size (triple H) (onto a b c):ℂ) + size H (c-(a+b)) / 3 := by
  simp only [← herm_self,triple_herm,onto,herm_add_left,herm_add_right,
    herm_real_left,herm_real_right,herm_sub_left,herm_sub_right,ofReal_div,ofReal_one,
    ofReal_ofNat]
  ring

theorem onto_factor (n : ℕ) (a b c x y : V) :
    factor (triple H) n (onto a b c) (x,y) =
      factor H n a x * factor H n b y * factor H n c (x+y) := by
  have h := congrArg (conj : ℂ → ℂ) (onto_herm H a b c x y)
  simp only [map_add,herm_symm] at h
  unfold factor phase
  rw [onto_herm,h,← exp_add,← exp_add]
  congr 1
  ring

theorem triple_size (x y : V) :
    (size (triple H) (x,y):ℂ) = (size H x:ℂ) + size H y + size H (x+y) := by
  simp only [← herm_self,triple_herm]

theorem onto_wave (n : ℕ) (a b c x y : V) :
    (wave H n a x * wave H n b y) * wave H n c (x+y) =
      Complex.exp (-((n:ℂ)/3)*size H (c-(a+b))) *
      wave (triple H) n (onto a b c) (x,y) := by
  unfold wave
  rw [← exp_add,← exp_add,← exp_add,onto_herm,triple_size H x y]
  congr 1
  rw [show (size (triple H) (onto a b c):ℂ) =
    (size H a:ℂ) + size H b + size H c - size H (c-(a+b)) / 3 by
      rw [onto_size,add_sub_cancel_right]]
  ring

def weight (n : ℕ) (a b c : V) (v : L) :=
  factor H n c v * Complex.exp (-((n:ℂ)/3)*size H (c-v.val-(a+b)))

theorem triple_piece (n : ℕ) (a b c x y : V) (v r s : L) :
    (piece H n a x r * piece H n b y s) * piece H n c (x+y) (v+(r+s)) =
      weight H n a b c v * piece (triple H) n (onto a b (c-v.val)) (x,y)
        ((splitPeriods L).symm (r,s)) := by
  have h : ((splitPeriods L).symm (r,s)).val = (r.val,s.val) := rfl
  have e : factor H n (c-v.val) (r.val+s.val) = factor H n c (r.val+s.val) := by
    rw [factor_sub,show r.val+s.val = (r+s : L).val from rfl,factor_lattice,div_one]
  rw [piece,piece,piece,piece,weight,h,onto_factor,e,
    Submodule.coe_add,Submodule.coe_add,factor_add H n c,← sub_sub,
    mul_mul_mul_comm (factor H n a r),mul_mul_mul_comm (_ * factor H n b s),onto_wave,onto_sub,
    show c-v.val-(r.val+s.val)-(a-r.val+(b-s.val)) = c-v.val-(a+b) by abel]
  ring

end Theta

end

end TruthMines.MixedRamification
