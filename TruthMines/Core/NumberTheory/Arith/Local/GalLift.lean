-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to use the shared number-field arithmetic API.
module

public import TruthMines.Core.NumberTheory.Arith.GalLift
public import TruthMines.Core.NumberTheory.Arith.Local.Place

/-!
# Local data under lifts
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.GalLift

open TruthMines.Core.NumberTheory.Transcendence

open Arith Local


variable {K L : IntermediateField ℚ ℂ} {σ : GQ} {i : K →+* L} {p : ℕ} [Fact p.Prime]
  (ι : qbar →+* Qpbar p)

section Algebraic

variable [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L]

lemma localGal_le (h : GalLift σ i) :
    localGal L ι ≤ localGal K (ι.comp σ.toRingHom) := by
  intro g hg
  rw [mem_localGal, resQ_pre]
  exact h.pull_mem ⟨_,hg⟩

lemma pull_resK (h : GalLift σ i) (g : localGal L ι) :
    h.pull (resK L ι g) =
      resK K (ι.comp σ.toRingHom) (Subgroup.inclusion (h.localGal_le ι) g) := by
  ext : 1
  simp only [coe_pull, coe_resK, resQ_pre, Subgroup.coe_inclusion]

end Algebraic

variable [NumberField K] [NumberField L]

lemma comap_finPlace (h : GalLift σ i) :
    (finPlace L ι).comap i = finPlace K (ι.comp σ.toRingHom) := by
  apply FinPlace.abv_injective
  apply AbsoluteValue.ext
  intro x
  rw [FinPlace.abv_comap, abv_finPlace, abv_finPlace]
  change ‖ι (inclAlg L (i x))‖ = _
  rw [h]
  rfl

end TruthMines.Core.NumberTheory.GalLift
