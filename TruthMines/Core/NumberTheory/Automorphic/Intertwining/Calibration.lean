/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.GindikinKarpelevich

/-! # The split rank-two root-direction calibration -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open MeasureTheory
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

/-- In rank two, the standard Weyl integral at identity has argument
`α₀/α₁`, with the existing upper-Borel convention. -/
theorem gindikinKarpelevich_rankTwo_at_one (α : Fin 2 → ℂˣ)
    (hα : ‖(α 0 : ℂ) / (α 1 : ℂ)‖ < 1) :
    let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    (∫ u, sphericalIntertwiningKernel v s α 1 u ∂inversionUnipotentHaar v s) =
      (1 - (v.asIdeal.absNorm : ℂ)⁻¹ * ((α 0 : ℂ) / (α 1 : ℂ))) /
        (1 - (α 0 : ℂ) / (α 1 : ℂ)) := by
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let p : WeylInversion s := ⟨(0,1), by
    change (0 : Fin 2) < 1 ∧ s.symm 1 < s.symm 0
    simp only [s,Equiv.symm_swap,Equiv.swap_apply_left,Equiv.swap_apply_right]
    decide⟩
  have hp (z : WeylInversion s) : z = p := by
    rcases z with ⟨⟨a,b⟩,hab,hba⟩
    apply Subtype.ext
    apply Prod.ext
    · change a = (0 : Fin 2)
      apply Fin.ext
      change a.val = 0
      change a.val < b.val at hab
      omega
    · change b = (1 : Fin 2)
      apply Fin.ext
      change b.val = 1
      change a.val < b.val at hab
      omega
  have hch : SphericalIntertwiningChamber s α := by
    intro z
    rw [hp z]
    simpa [p,s,inversionRootRatio,Equiv.symm_swap] using hα
  have hg := (gindikinKarpelevich v s α hch 1).2
  have hv : (normalizedSphericalVector v (weylTwist s α)).valueAt v (weylTwist s α) 1 = 1 := by
    simpa using normalizedSphericalVector_apply v (weylTwist s α)
      (1 : upperBorel (F := Place.Completion (Place.fin v)) 2) (1 : finitePlaceIntegralSubgroup 2 v)
  rw [hv, mul_one] at hg
  have hprod : (∏ z : WeylInversion s, gindikinKarpelevichFactor v (inversionRootRatio s α z)) =
      gindikinKarpelevichFactor v (inversionRootRatio s α p) := by
    apply Finset.prod_eq_single p
    · intro z _ hz
      exact (hz (hp z)).elim
    · simp
  rw [hprod] at hg
  simpa [gindikinKarpelevichFactor,inversionRootRatio,p,s,Equiv.symm_swap] using hg

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining
