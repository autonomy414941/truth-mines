module

public import TruthMines.UnitLengths.LocalLabels
import Mathlib.Tactic.FieldSimp

/-!
# The local quadratic form on global units

Take the trace pairing after projecting the logarithm in each
completion to the scalar field. A local degree d gives the term
d times the square of the average of d scalar logarithms.
-/

@[expose] public noncomputable section

namespace TruthMines.UnitLengths
open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField
open scoped Classical

variable {F : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]

/-- The sum of the squared local norm logarithms divided at each
prime by its local degree. The sum is over all prime ideals over p. -/
def localLengthSq (u : (𝓞 F)ˣ) : ℚ_[p] :=
  ∑ᶠ v : PrimeAbove F p, (localNormLog (unitVal u) v)^2 / (FinPlace.deg v.val : ℚ_[p])

lemma localLength_eq (u : (𝓞 F)ˣ) :
    localLengthSq p u = ∑ v : PPlace F p,
      (normLog p (unitVal u) v)^2 / (v.val.deg : ℚ_[p]) := by
  let : Fintype (PrimeAbove F p) := Fintype.ofEquiv _ (primeAboveEquiv F p)
  rw [localLengthSq,finsum_eq_sum_of_fintype,← Equiv.sum_comp (primeAboveEquiv F p)]
  exact Finset.sum_congr rfl fun v _ => by rw [localNormLog_eq]; rfl

namespace Envelope

variable {p} {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [Normal ℚ E]
    (hF : normalClosure ℚ F ℂ_[p] ≤ E)

lemma localVector_eq (u : (𝓞 F)ˣ) (v : PPlace F p) (σ : NormLog.Fiber v) :
    localVector hF u σ.val = Fintype.card (decomp E) *
      (algebraMap ℚ_[p] ℂ_[p] (normLog p (unitVal u) v) / (v.val.deg : ℂ_[p])) := by
  have he := fiber_average hF (scalar p u) σ.val
  rw [σ.property] at he
  rw [NormLog.sum_fiber]
  exact he

lemma localVector_squares (u : (𝓞 F)ˣ) :
    ∑ σ, (localVector hF u σ)^2 = (Fintype.card (decomp E) : ℂ_[p])^2 *
      algebraMap ℚ_[p] ℂ_[p] (localLengthSq p u) := by
  rw [localLength_eq,map_sum,Finset.mul_sum,← Fintype.sum_fiberwise (PPlace.ofHom p)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hd : (v.val.deg : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr v.val.deg_pos.ne'
  have hc : Fintype.card (NormLog.Fiber v) = v.val.deg := by
    rw [← Nat.card_eq_fintype_card,v.card_fiber ℂ_[p]]
  change ∑ σ : NormLog.Fiber v, (localVector hF u σ.val)^2 = _
  simp only [localVector_eq hF u v, Finset.sum_const,Finset.card_univ,hc,
    nsmul_eq_mul,map_div₀,map_pow,map_natCast]
  field_simp

end Envelope
end TruthMines.UnitLengths
