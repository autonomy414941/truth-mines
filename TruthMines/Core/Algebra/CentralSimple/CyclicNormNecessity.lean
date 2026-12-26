/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CyclicAlgebraPowers
public import TruthMines.Core.Algebra.CentralSimple.CyclicImplementerNorm

/-!
# Necessity of the field-norm relation for cyclic algebras

An isomorphism identifying the actual embedded Galois field carries
the cyclic generator to the corresponding homogeneous line. Its
coefficient is a nonzero field element. The actual norm power
formula then identifies the two cyclic parameters modulo norms.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
local instance cyclicNormNecessityLocal1 : Fintype Gal(L/K) := Fintype.ofFinite _
local instance cyclicNormNecessityLocal2 : DecidableEq Gal(L/K) := Classical.decEq _
variable (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers σ)
variable (a b : Kˣ)
local notation "za" => cyclicFactorSet σ hσ a
local notation "zb" => cyclicFactorSet σ hσ b

omit [IsGalois K L] in
/-- A field-preserving isomorphism carries the actual cyclic
generator to a nonzero field multiple of its counterpart. -/
theorem cyclicGenerator_image (e : algebra za ≃ₐ[K] algebra zb)
    (he : ∀ x : L, e (fieldEmbedding za x) = fieldEmbedding zb x) :
    ∃ l : Lˣ, e (cyclicGenerator σ hσ a) =
      fieldEmbedding zb (l:L) * cyclicGenerator σ hσ b := by
  obtain ⟨c,hc⟩ := exists_mono_of_twisted zb σ (e (cyclicGenerator σ hσ a)) (fun x => by
    have hh := congrArg e (cyclicGenerator_twists σ hσ a x)
    simpa only [map_mul,he] using hh)
  have hne : c ≠ 0 := by
    intro hz
    have hzero : e (cyclicGenerator σ hσ a) = 0 := by
      rw [hc,hz]; simp [mono,Pi.single_zero]
    have hh : cyclicGenerator σ hσ a ≠ 0 := by
      rw [← cyclicGeneratorUnit_val]
      exact Units.ne_zero _
    exact hh (e.injective (hzero.trans (map_zero e).symm))
  let d := (algebraMap K L (b:K))^(1/orderOf σ)
  have hd : d ≠ 0 := pow_ne_zero _ ((map_ne_zero (algebraMap K L)).2 (Units.ne_zero b))
  refine ⟨Units.mk0 (c/d) (div_ne_zero hne hd),?_⟩
  change e (cyclicGenerator σ hσ a) = fieldEmbedding zb (c/d) * mono zb (σ^1) d
  rw [pow_one,fieldEmbedding_mul_mono,div_mul_cancel₀ _ hd,hc]

/-- The parameter of the source cyclic algebra differs from the
target parameter by the genuine field norm. -/
theorem cyclicNorm_of_markedAlgEquiv (e : algebra za ≃ₐ[K] algebra zb)
    (he : ∀ x : L, e (fieldEmbedding za x) = fieldEmbedding zb x) :
    ∃ l : Lˣ, a = normUnitHom K L l * b := by
  obtain ⟨l,hl⟩ := cyclicGenerator_image σ hσ a b e he
  have hp := congrArg e (cyclicGenerator_pow_order σ hσ a)
  rw [map_pow,hl,he,implementing_mul_pow_order (fieldEmbedding zb) σ (cyclicGenerator σ hσ b)
    (cyclicGenerator_twists σ hσ b) hσ,cyclicGenerator_pow_order,← map_mul,← map_mul] at hp
  refine ⟨l,?_⟩
  apply Units.ext
  exact (algebraMap K L).injective ((fieldEmbedding zb).injective hp).symm

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
