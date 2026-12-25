/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CyclicParameter
public import TruthMines.Core.Algebra.CentralSimple.CyclicNormNecessity

/-!
# Classification of the actual cyclic-algebra presentations

A specified implementing unit whose degree power is a ground-field
parameter gives the carry factor set, using its powers in all
homogeneous degrees. The existing exact marked crossed-product
classification gives the actual field-preserving algebra equivalence.
Every crossed product for a cyclic extension therefore has the
classical single-generator presentation; changing the parameter by
a genuine field norm gives another such presentation.
-/

@[expose] public noncomputable section

open scoped BigOperators
open TruthMines.Core.Algebra.CentralSimple

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
local instance cyclicPresentationFintype : Fintype Gal(L/K) := Fintype.ofFinite _
local instance cyclicPresentationDecidableEq : DecidableEq Gal(L/K) := Classical.decEq _
variable (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers σ)

omit [IsGalois K L] in
/-- A specified single cyclic implementing unit realizes the carry
factor set in the existing crossed product. The isomorphism
preserves the embedded field. -/
theorem exists_cyclicPresentation_of_generator (t : FactorSet K L) (v : (algebra t)ˣ)
    (a : Kˣ) (ht : ∀ x : L, (v:algebra t)*fieldEmbedding t x =
        fieldEmbedding t (σ x)*(v:algebra t))
    (hp : (v:algebra t)^(orderOf σ) = fieldEmbedding t (algebraMap K L (a:K))) :
    ∃ e : algebra (cyclicFactorSet σ hσ a) ≃ₐ[K] algebra t,
      ∀ x : L, e (fieldEmbedding (cyclicFactorSet σ hσ a) x) = fieldEmbedding t x := by
  let w := cyclicImplementingFamily σ hσ v
  have hx (g : Gal(L/K)) : ∃ c : L, c ≠ 0 ∧ (w g : algebra t) = mono t g c := by
    obtain ⟨c,hc⟩ := exists_mono_of_twisted t g (w g : algebra t)
      (cyclicImplementingFamily_twists (fieldEmbedding t) σ hσ v ht g)
    refine ⟨c,?_,hc⟩
    intro hz
    have hh := Units.ne_zero (w g)
    exact hh (by rw [hc,hz]; simp [mono,Pi.single_zero])
  choose c hc he using hx
  let b : Gal(L/K) → Lˣ := fun g => Units.mk0 (c g) (hc g)
  have hb (g h : Gal(L/K)) :
      factor (cyclicFactorSet σ hσ a) g h * b (g*h) =
        (b g : L) * g (b h : L) * factor t g h := by
    have hh : (w g:algebra t)*(w h:algebra t) =
        fieldEmbedding t (factor (cyclicFactorSet σ hσ a) g h)*(w (g*h):algebra t) :=
      cyclicImplementingFamily_mul (fieldEmbedding t) σ hσ v a hp g h
    rw [he,he,he,mono_mul,fieldEmbedding_mul_mono] at hh
    have hh' := congrFun ((coordinates t).injective hh) (g*h)
    simpa [b] using hh'.symm
  exact ⟨basisChange (cyclicFactorSet σ hσ a) t b hb,
    basisChange_field (cyclicFactorSet σ hσ a) t b hb⟩

/-- Every actual crossed product over a cyclic extension has the
classical cyclic single-parameter presentation. No normalization of
the original factor set has been assumed. -/
theorem exists_cyclicPresentation (t : FactorSet K L) :
    ∃ (a : Kˣ) (e : algebra (cyclicFactorSet σ hσ a) ≃ₐ[K] algebra t),
      ∀ x : L, e (fieldEmbedding (cyclicFactorSet σ hσ a) x) = fieldEmbedding t x := by
  obtain ⟨a,ha⟩ := exists_cyclicParameter σ hσ t
  obtain ⟨e,he⟩ := exists_cyclicPresentation_of_generator σ hσ t (basisUnit t σ) a
    (fun x => by rw [basisUnit_val,mono_mul_fieldEmbedding,fieldEmbedding_mul_mono,one_mul,mul_one]) ha
  exact ⟨a,e,he⟩

/-- Conversely, a genuine norm relation between parameters gives a
cyclic algebra isomorphism preserving the actual embedded Galois
field, by changing the cyclic generator. -/
theorem cyclicAlgEquiv_of_norm (a b : Kˣ) (l : Lˣ)
    (hab : a = normUnitHom K L l * b) :
    ∃ e : algebra (cyclicFactorSet σ hσ a) ≃ₐ[K] algebra (cyclicFactorSet σ hσ b),
      ∀ x : L, e (fieldEmbedding (cyclicFactorSet σ hσ a) x) =
        fieldEmbedding (cyclicFactorSet σ hσ b) x := by
  let t := cyclicFactorSet σ hσ b
  let j := fieldEmbedding t
  let U := cyclicGenerator σ hσ b
  let v := Units.map j.toMonoidHom l * cyclicGeneratorUnit σ hσ b
  have hval : (v:algebra t) = j (l:L)*U := by
    change j (l:L)*(cyclicGeneratorUnit σ hσ b : algebra t) = _
    rw [cyclicGeneratorUnit_val]
  have ht (x : L) : (v:algebra t)*j x = j (σ x)*(v:algebra t) := by
    rw [hval,mul_assoc,cyclicGenerator_twists,← mul_assoc,← map_mul,mul_comm (l:L) (σ x),map_mul,mul_assoc]
  have hp : (v:algebra t)^(orderOf σ) = j (algebraMap K L (a:K)) := by
    rw [hval,implementing_mul_pow_order j σ U (cyclicGenerator_twists σ hσ b) hσ,
      cyclicGenerator_pow_order,← map_mul,← map_mul,hab]
    rfl
  exact exists_cyclicPresentation_of_generator σ hσ t v a ht hp

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
