-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to use the shared number-field arithmetic API.
module

public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas

/-! # Transport finite places along isomorphisms -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

open TruthMines.Core.NumberTheory.Arith

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

/-- Identify finite places along an isomorphism (contravariantly). -/
def finPlaceEquiv (e : K ≃+* L) : FinPlace L ≃ FinPlace K where
  toFun := FinPlace.comap e.toRingHom
  invFun := FinPlace.comap e.symm.toRingHom
  left_inv v := Place.fin.inj (Place.comap_symm_eq e (w := .fin v) rfl)
  right_inv v := Place.fin.inj (Place.comap_symm_eq e.symm (w := .fin v) rfl)

theorem finPlaceEquiv_apply (e : K ≃+* L) (v : FinPlace L) :
    finPlaceEquiv e v = v.comap e.toRingHom := rfl

@[simp]
theorem finPlaceEquiv_symm (e : K ≃+* L) :
    (finPlaceEquiv e).symm = finPlaceEquiv e.symm := rfl

@[simp]
theorem absNorm_finPlaceEquiv (e : K ≃+* L) (v : FinPlace L) :
    (finPlaceEquiv e v).asIdeal.absNorm = v.asIdeal.absNorm := by
  conv_rhs => rw [FinPlace.absNorm_relF (show v.comap e.toRingHom = finPlaceEquiv e v from rfl)]
  rw [FinPlace.relF_equiv, pow_one]

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
