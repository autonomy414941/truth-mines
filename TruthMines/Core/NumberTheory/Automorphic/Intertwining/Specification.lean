/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.InversionGroup
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.SimpleIntegral

/-!
# The genuine spherical Gindikin–Karpelevich formula

The theorem uses the absolutely convergent standard integral on the normalized
spherical line of the original local principal series. The classical source
is Casselman (1980), Theorem 3.1 and the split formula in Remark 3.3.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open MeasureTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) (w : Equiv.Perm (Fin n)) (α : Fin n → ℂˣ)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v

/-- The inducing-character value on the coroot of the positive source root.
The corresponding target root is negative under the inverse Weyl permutation. -/
def inversionRootRatio (p : WeylInversion w) : ℂ :=
  (α (w.symm p.val.2) : ℂ) / (α (w.symm p.val.1) : ℂ)

/-- The convergence chamber for this Weyl integral (not a parameter-wide regularity assumption). -/
def SphericalIntertwiningChamber : Prop :=
  ∀ p : WeylInversion w, ‖inversionRootRatio w α p‖ < 1

/-- The genuine standard intertwining integrand, restricted to the normalized spherical line. -/
def sphericalIntertwiningKernel (g : Gv) (u : inversionUnipotent Fv w) : ℂ :=
  (normalizedSphericalVector v α).valueAt v α ((Gn.perm Fv w)⁻¹ * u.val * g)

/-- The split convergence-domain form of Casselman's classical formula, for all
finite places, ranks and Weyl permutations on the actual hyperspecial fixed line. -/
def GindikinKarpelevichStatement : Prop :=
  SphericalIntertwiningChamber w α → ∀ g : Gv,
    Integrable (sphericalIntertwiningKernel v w α g) (inversionUnipotentHaar v w) ∧
    (∫ u, sphericalIntertwiningKernel v w α g u ∂inversionUnipotentHaar v w) =
      (∏ p : WeylInversion w, gindikinKarpelevichFactor v (inversionRootRatio w α p)) *
        (normalizedSphericalVector v (weylTwist w α)).valueAt v (weylTwist w α) g

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining
