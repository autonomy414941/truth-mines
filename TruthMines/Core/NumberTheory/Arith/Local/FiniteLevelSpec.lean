-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to use the shared number-field arithmetic API.
module

public import TruthMines.Core.NumberTheory.Arith.RingOfIntegers

public import TruthMines.Core.NumberTheory.Arith.Local.Pointed
public import TruthMines.Core.NumberTheory.Arith.Relative
public import Mathlib.RingTheory.Frobenius

/-!
# Finite Galois extensions: places and Frobenius — statement

See also `Local/Coverage` treating absolute groups.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory

open TruthMines.Core.NumberTheory.Transcendence

namespace Arith
open Local NumberField
open scoped Pointwise

structure FiniteLevelAt {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (h : K ≤ L) [(GKrel K L).Normal]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) : Prop where
  decomp :
    letI := incAlg h
    (decompAt K ι).map (restrictRel h) =
      MulAction.stabilizer Gal(L/K) (finPlace L ι).asIdeal
  inertia :
    letI := incAlg h
    (inertiaAt K ι).map (restrictRel h) = (finPlace L ι).asIdeal.inertia Gal(L/K)
  frobenius :
    letI := incAlg h
    letI : IsGalois K L := galoisRel h
    ∀ g : Gal(L/K), (∃ σ, IsGeoFrobK K ι σ⁻¹ ∧ restrictRel h σ = g) ↔
      IsArithFrobAt (𝓞 K) g (finPlace L ι).asIdeal

structure FiniteLevel : Prop where
  relative {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] (h : K ≤ L) :
    letI := incAlg h
    ((GKrel K L).Normal ↔ IsGalois K L) ∧
    (∀ [(GKrel K L).Normal], Function.Surjective (restrictRel h) ∧
      (∀ σ : GK K, ∀ x : L, inclAlg L (restrictRel h σ x) = (σ : GQ) (inclAlg L x)) ∧
      ∀ {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p), FiniteLevelAt h ι)
  /-- In particular, this is the decomposition group used in relative rank
  over ℚ. Cf. `PadicLogarithms.Reg.galMap`. -/
  rational (E : IntermediateField ℚ ℂ) [NumberField E] [IsGalois ℚ E]
      {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    (decompAt ⊥ ι).map ((restrictK E).comp (GK ⊥).subtype) =
      MulAction.stabilizer Gal(E/ℚ) (finPlace E ι).asIdeal

end Arith

end TruthMines.Core.NumberTheory
