/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CyclicImplementerNorm
public import TruthMines.Core.Algebra.CentralSimple.CrossedProductCohomology

/-!
# Extracting the actual cyclic parameter from a crossed product

In a crossed product for a cyclic Galois extension, the degree power
of its implementing basis unit commutes with the embedded field,
so belongs to the identity homogeneous line. It also commutes with
the generator unit. Thus its field coefficient is fixed by the
entire Galois group and is a genuine nonzero ground-field parameter.
-/

@[expose] public noncomputable section

open TruthMines.Core.Algebra.CentralSimple

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
local instance cyclicParameterLocal1 : Fintype Gal(L/K) := Fintype.ofFinite _
local instance cyclicParameterLocal2 : DecidableEq Gal(L/K) := Classical.decEq _
variable (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers σ)
variable (z : FactorSet K L)

include hσ in
/-- The actual implementing unit of a generator in any crossed
product has its degree power in the nonzero ground-field scalars. -/
theorem exists_cyclicParameter :
    ∃ a : Kˣ, (basisUnit z σ : algebra z)^(orderOf σ) =
      fieldEmbedding z (algebraMap K L (a:K)) := by
  let j := fieldEmbedding z
  let v := basisUnit z σ
  let d := orderOf σ
  have ht (b : L) : (v : algebra z)*j b = j (σ b)*(v : algebra z) := by
    dsimp only [v,j]
    rw [basisUnit_val,mono_mul_fieldEmbedding,fieldEmbedding_mul_mono,one_mul,mul_one]
  have he (b : L) : (v : algebra z)^d*j b = j b*(v : algebra z)^d := by
    rw [implementing_pow_twists j σ (v:algebra z) ht]
    dsimp only [d]
    rw [pow_orderOf_eq_one,AlgEquiv.one_apply]
  obtain ⟨c,hc⟩ := exists_mono_of_twisted z 1 ((v:algebra z)^d) (by
    intro b
    change (v:algebra z)^d*j b = j b*(v:algebra z)^d
    exact he b)
  let q := c * factor z 1 1
  have hq : (v:algebra z)^d = j q := by
    rw [hc]
    change mono z 1 c = fieldEmbedding z q
    rw [fieldEmbedding_eq_mono]
    dsimp only [q]
    rw [mul_div_cancel_right₀ _ (factor_ne_zero z 1 1)]
  have hne : q ≠ 0 := by
    intro hz
    have hh : (v:algebra z)^d ≠ 0 := by simpa using Units.ne_zero (v^d)
    exact hh (by rw [hq,hz,map_zero])
  have hσq : σ q = q := by
    apply j.injective
    have hh : (v:algebra z)*j q = j q*(v:algebra z) := by
      rw [← hq,← pow_succ',← pow_succ]
    have hh' := congrArg (fun x : algebra z => x*(v⁻¹ : (algebra z)ˣ).val) ((ht q).symm.trans hh)
    simpa [mul_assoc] using hh'
  have hfixed (g : Gal(L/K)) : g q = q := by
    rw [← cyclicExponent_pow σ hσ g]
    have hh (n : ℕ) : (σ^n) q = q := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ' σ,AlgEquiv.mul_apply,ih,hσq]
    exact hh _
  obtain ⟨k,hk⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed q).2 hfixed)
  have hkne : k ≠ 0 := fun hz => hne (by rw [← hk,hz,map_zero])
  refine ⟨Units.mk0 k hkne,?_⟩
  change (v:algebra z)^d = j (algebraMap K L k)
  rw [hk]
  exact hq

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
