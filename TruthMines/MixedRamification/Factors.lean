module

public import TruthMines.MixedRamification.Operators
public import Mathlib.Tactic.FieldSimp

/-!
# Comparison multipliers of norms eleven and eleven over five

The normalized factors are m(4−√5)/11 and m(15−√5)/22 in the two
ramified systems. Their inverses are verified on the whole six-space.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open Matrix
open scoped Matrix

def factor (a b : ℤ) : Sq 6 := a • (1 : Sq 6) + b • radical

/-- Two integral multipliers taking the Gram matrices to one another.
The positive coefficients k and l specify their rational scales. -/
structure Factors (A : Sq 6) (s k l : ℤ) : Prop where
  large : 3 ≤ s
  pos : 0 < k
  pos' : 0 < l
  rm : radicalᵀ * A * radical = (5 : ℤ) • A
  left : (factor s (-1))ᵀ * partner = k • A
  right : partner * factor s (-1) = k • A
  left' : (factor s 1)ᵀ * A = l • partner
  right' : A * factor s 1 = l • partner
  prod : factor s 1 * factor s (-1) = (k * l) • (1 : Sq 6)
  prod' : factor s (-1) * factor s 1 = (k * l) • (1 : Sq 6)

theorem factors_source : Factors source 4 11 1 := by
  constructor
  · decide
  · decide
  · decide
  all_goals
    apply Entries.ext
    simp only [Entries.product_eval]
    decide +kernel

theorem factors_twist : Factors twist 15 22 10 := by
  constructor
  · decide
  · decide
  · decide
  all_goals
    apply Entries.ext
    simp only [Entries.product_eval]
    decide +kernel

theorem partner_rm : KS.RM (form ℚ partner) sqrtFive 5 := by
  have h : radicalᵀ * partner * radical = (5 : ℤ) • partner := by
    apply Entries.ext
    rw [Entries.product_eval, Entries.product_eval]
    decide +kernel
  simpa only [one_smul] using multiplication h 1

def direct (m s k : ℤ) : Module.End ℚ Six :=
  ((m : ℚ) / k) • action (factor s (-1))

def reverseFactor (m s l : ℤ) : Module.End ℚ Six :=
  ((m : ℚ) * l)⁻¹ • action (factor s 1)

theorem direct_expansion (m s k : ℤ) (x : Six) :
    direct m s k x = ((m : ℚ) / k * s) • x + (-((m : ℚ) / k)) • sqrtFive x := by
  rw [direct, LinearMap.smul_apply, factor, action_expansion, smul_add, smul_smul,
    smul_smul, Int.cast_neg, Int.cast_one, mul_neg_one]
  rfl

theorem reverse_expansion (m s l : ℤ) (x : Six) :
    reverseFactor m s l x =
      (((m : ℚ) * l)⁻¹ * s) • x + ((m : ℚ) * l)⁻¹ • sqrtFive x := by
  rw [reverseFactor, LinearMap.smul_apply, factor, action_expansion, smul_add, smul_smul,
    Int.cast_one, one_smul]
  rfl

namespace Factors

variable {A : Sq 6} {m s k l : ℤ} (h : Factors A s k l) (hm : 0 < m)

include h

theorem forward (m : ℤ) : KS.Change (form ℚ (m • A)) (form ℚ partner)
    sqrtFive (direct m s k) 5 := by
  refine ⟨multiplication h.rm _, partner_rm, ⟨_, _, direct_expansion m s k⟩, fun x => ?_⟩
  have hk : (k : ℚ) ≠ 0 := by exact_mod_cast h.pos.ne'
  rw [direct, LinearMap.smul_apply, ← QuadraticMap.polarBilin_apply_apply, map_smul,
    LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply, matrix_polar h.left h.right,
    smul_eq_mul, form_scale]
  field_simp

include hm

theorem backward : KS.Change (form ℚ partner) (form ℚ (m • A))
    sqrtFive (reverseFactor m s l) 5 := by
  refine ⟨partner_rm, multiplication h.rm _, ⟨_, _, reverse_expansion m s l⟩, fun x => ?_⟩
  have hl : (l : ℚ) ≠ 0 := by exact_mod_cast h.pos'.ne'
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have e (y : Six) :
      QuadraticMap.polar (form ℚ (m • A)) y x = (m : ℚ) * QuadraticMap.polar (form ℚ A) y x := by
    simp only [QuadraticMap.polar, form_scale, mul_sub]
  rw [e, reverseFactor, LinearMap.smul_apply, ← QuadraticMap.polarBilin_apply_apply, map_smul,
    LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply, matrix_polar h.left' h.right',
    smul_eq_mul]
  field_simp

theorem inverse (x : Six) :
    reverseFactor m s l (direct m s k x) = x ∧ direct m s k (reverseFactor m s l x) = x := by
  have hk : (k : ℚ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hl : (l : ℚ) ≠ 0 := by exact_mod_cast h.pos'.ne'
  have hu : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have e : action ((k*l) • (1 : Sq 6)) x = ((k : ℚ) * l) • x := by
    rw [action, mulVecLin_apply, scalar_z, scalar, map_one, smul_mulVec, one_mulVec, Int.cast_mul]
  constructor
  · rw [reverseFactor, direct, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← action_mul,
      h.prod, e, smul_smul, smul_smul, show ((m : ℚ)*l)⁻¹ * (m/k) * (k*l) = 1 by field_simp, one_smul]
  · rw [reverseFactor, direct, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← action_mul,
      h.prod', e, smul_smul, smul_smul, show (m/k : ℚ) * ((m : ℚ)*l)⁻¹ * (k*l) = 1 by field_simp, one_smul]

end Factors

end

end TruthMines.MixedRamification
