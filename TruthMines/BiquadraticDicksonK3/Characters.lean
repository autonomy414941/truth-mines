module

public import TruthMines.BiquadraticDicksonK3.Orbit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The four primitive character components

The indices are the signs of the order-eight character and the two
exponents 7 and 3 for the order-ten character. Every term is nonzero.
The second factor always carries the inverse of the first character.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K : Type*} [Field K]

/-- The exponent in the numerator on the first curve is 7 or 3.
It becomes 3 or 7 in the denominator of a holomorphic differential. -/
def exponent (k : Bool) : ℕ := if k then 7 else 3

def phase (j k : Bool) (g : Deck K) : K :=
  (if j then g.ξ else g.ξ⁻¹) * g.η ^ exponent k

@[simp] theorem phase_one (j k : Bool) : phase j k (1 : Deck K) = 1 := by
  simp [phase]

theorem phase_ne (j k : Bool) (g : Deck K) : phase j k g ≠ 0 := by
  cases j <;> simp [phase, g.ξ_ne, g.η_ne]

theorem phase_mul (j k : Bool) (g h : Deck K) :
    phase j k (g * h) = phase j k g * phase j k h := by
  have e : (g * h).ξ = g.ξ * h.ξ := rfl
  have f : (g * h).η = g.η * h.η := rfl
  cases j <;> simp [phase, e, f, mul_pow] <;> ring

theorem phase_inv (j k : Bool) (g : Deck K) : phase j k g⁻¹ = (phase j k g)⁻¹ := by
  cases j <;> simp [phase, mul_comm]

namespace Parameters

variable [CharZero K] (p : Parameters K)

def amplitude : p.Product :=
  16 * (p.const p.t - 1) / 5 / p.generic.v₁ ^ 10

theorem amplitude_ne : p.amplitude ≠ 0 := by
  have ht : p.const p.t ≠ 1 := by
    simpa using p.const.injective.ne (sub_ne_zero.mp p.one_t).symm
  exact div_ne_zero (div_ne_zero (mul_ne_zero (by norm_num)
    (sub_ne_zero.mpr ht)) (by norm_num)) (pow_ne_zero _ p.generic.v₁_ne)

theorem rotation_amplitude (g h : Deck K) : p.rotation g h p.amplitude = p.amplitude := by
  rw [amplitude, map_div₀, p.rotation_vpow, map_div₀, map_mul, map_sub, rotation_const,
    map_one, map_ofNat, map_ofNat]

def term (j k : Bool) : p.Product :=
  p.amplitude * (if j then p.generic.z else -p.generic.z⁻¹) *
    (if k then p.generic.s ^ 7 else -p.generic.s ^ 3)

def component (j k : Bool) : TwoForm p.const := p.term j k • p.logs

theorem term_ne (j k : Bool) : p.term j k ≠ 0 := by
  cases j <;> cases k <;> simp [term, p.amplitude_ne, p.generic.z_ne, p.generic.s_ne]

theorem component_ne (j k : Bool) : p.component j k ≠ 0 :=
  smul_ne_zero (p.term_ne j k) p.logs_ne

theorem coefficient_sum : p.generic.coefficient = ∑ j, ∑ k, p.term j k := by
  have ht : (p.map p.const).t = p.const p.t := rfl
  simp only [Fintype.sum_bool, term, amplitude, Source.coefficient, ht, ↓reduceIte, Bool.false_eq_true]
  ring

theorem component_sum : p.pulled = ∑ j, ∑ k, p.component j k := by
  rw [pulled_formula, coefficient_sum]
  simp only [Finset.sum_smul, component]

theorem rotation_term (g h : Deck K) (j k : Bool) :
    p.rotation g h (p.term j k) = p.const (phase j k g / phase j k h) * p.term j k := by
  cases j <;> cases k <;>
    simp only [term, phase, exponent, ↓reduceIte, Bool.false_eq_true, map_mul, map_pow,
      map_neg, map_inv₀, rotation_z, rotation_s, rotation_amplitude,
      div_eq_mul_inv, mul_inv_rev, inv_inv, mul_pow, inv_pow] <;> ring

/-- Full orbit formula for all eighty rotations on each factor. -/
theorem orbit_sum (g h : Deck K) :
    p.orbit g h = ∑ j, ∑ k, p.const (phase j k g / phase j k h) • p.component j k := by
  rw [orbit_formula, coefficient_sum]
  simp only [map_sum, Finset.sum_smul, rotation_term, mul_smul, component]

theorem eigen_of_phase (g : Deck K) (a : K)
    (ha : ∀ j k, phase j k g + phase j k g⁻¹ = a) :
    p.orbit g 1 + p.orbit g⁻¹ 1 = p.const a • p.pulled := by
  rw [orbit_sum, orbit_sum, component_sum]
  simp only [phase_one, div_one, ← Finset.sum_add_distrib, ← add_smul, ← map_add, ha,
    Finset.smul_sum]

end Parameters


end TruthMines.BiquadraticDicksonK3
