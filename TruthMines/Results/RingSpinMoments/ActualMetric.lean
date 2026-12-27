module

public import TruthMines.Results.RingSpinMoments.PlanePairs
public import TruthMines.Results.RingSpinMoments.ProfilesToFields
import Mathlib.Tactic.LinearCombination

/-! Real smooth Cartesian fields and their radial contractions,
expressed using the polynomial numerators of the balanced ring. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
open TruthMines.Results.RingSpinMoments.Kelvin
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable {r : RingData} (q : Profiles r)

def coeff (v : Pol) : FieldFn := (quotient v (den q) (den_ne q)).choose
def bcoeff (v : Pol) : FieldFn := (quotient v (denB q) (denB_ne q)).choose

lemma coeff_real (v : Pol) : RealValue (coeff q v) :=
  (quotient v (den q) (den_ne q)).choose_spec.1

lemma coeff_pack (v : Pol) : place (den q) * pack (coeff q v) = place v :=
  (quotient v (den q) (den_ne q)).choose_spec.2

lemma bcoeff_pack (v : Pol) : place (denB q) * pack (bcoeff q v) = place v :=
  (quotient v (denB q) (denB_ne q)).choose_spec.2

def shiftField : MatFn :=
  squareBlock (bcoeff q (mu (r := r) * m₁ q^2)) (bcoeff q (mu (r := r) * m₂ q^2))
    (bcoeff q (mu (r := r) * m₁ q * m₂ q))

variable {q} {u : Radial q} (v : Components q u)

def metric : SymmetricField where
  coeffs := block (coeff q v.l) (coeff q v.h) (coeff q v.j) (coeff q v.k)
    (coeff q v.m) (coeff q (L₃ q))
  real := real_block _ _ _ _ _ _ (coeff_real _ _) (coeff_real _ _) (coeff_real _ _)
    (coeff_real _ _) (coeff_real _ _) (coeff_real _ _)
  symm := symmetric_block _ _ _ _ _ _

lemma packed_first :
    place (den q) * pack (evaluate (full (metric v)) coord radialOne) =
      place (w*rad q u.m - w*z*rad q u.cross) := by
  have h1 := congrArg place v.circ₁
  have hr := congrArg place v.rad₁
  have hm := congrArg place v.mixed
  rw [eval_mixed]
  unfold metric
  dsimp only
  rw [plane_first]
  simp only [map_mul,map_sub,map_add,map_ofNat,pack_t,pack_w] at h1 hr hm ⊢
  have hz := pack_z
  rw [map_sub,pack_t,pack_w] at hz
  rw [hz]
  linear_combination -place w * h1 - place w * hr + place w * place z * hm +
    2*place X*place w * coeff_pack q v.l +
    2*place X*place w^2 * coeff_pack q v.j -
    2*place X*place w*place z * coeff_pack q v.m

lemma packed_both :
    place (den q) * pack (evaluate (full (metric v)) coord coord) =
      place (w*rad q u.m - z*rad q u.n - 2*w*z*rad q u.cross) := by
  have h1 := congrArg place v.circ₁
  have h2 := congrArg place v.circ₂
  have hr := congrArg place v.rad₁
  have hs := congrArg place v.rad₂
  have hm := congrArg place v.mixed
  rw [eval_coord]
  unfold metric
  dsimp only
  rw [plane_both]
  simp only [map_mul,map_sub,map_add,map_one,map_ofNat,pack_t,pack_w] at h1 h2 hr hs hm ⊢
  have hz := pack_z
  rw [map_sub,pack_t,pack_w] at hz
  rw [hz]
  linear_combination -place w * h1 - place w * hr + place z * h2 + place z * hs +
    2 * place w * place z * hm + place (den q) * hz +
    2*place X*place w * coeff_pack q v.l - 2*place X*place z * coeff_pack q v.h +
    2*place X*place w^2 * coeff_pack q v.j - 2*place X*place z^2 * coeff_pack q v.k -
    4*place X*place w*place z * coeff_pack q v.m

end Chart

end TruthMines.Results.RingSpinMoments
