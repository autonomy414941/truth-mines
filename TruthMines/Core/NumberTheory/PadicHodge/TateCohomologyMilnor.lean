module

public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousCohomologyMilnor
public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousCohomologyRestrictScalars
public import TruthMines.Core.NumberTheory.PadicHodge.TateIntegralScalars

/-!
# Milnor exact sequence for the genuine integral Tate module

Apply the native all-degree theorem to the actual compatible tower
of roots of unity. The continuous cohomology of the integral Tate
module with its actual adic scalars is the middle term, with scalars
restricted to the integers for the short exact sequence of modules.
No finiteness assumption on the cohomology of an arbitrary field
is made.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory TopRep ContRepresentation
open scoped Padic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (K L : Type) [Field K] [Field L] [Algebra K L] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The identity on the actual root inverse limit, with integral
and adic scalars on source and target respectively. -/
abbrev integralTateAdicIdentity :
    (integralTateModule K L ℓ : Type) →+ integralTateAdicRep K L ℓ :=
  AddMonoidHom.id _

theorem integralTateAdicIdentity_smul (a : ℤ) (x : integralTateModule K L ℓ) :
    integralTateAdicIdentity K L ℓ (a • x) =
      (algebraMap ℤ ℤ_[ℓ] a) • integralTateAdicIdentity K L ℓ x := by
  change a • x = (a : ℤ_[ℓ]) • (x : integralTateAdicRep K L ℓ)
  rw [Int.cast_smul_eq_zsmul]

/-- The scalar restriction comparison on the genuine Tate module
is an isomorphism in every degree. -/
def integralTateCohomologyRestrictEquiv (n : ℕ) :
    (continuousCohomology n (integralTateModule K L ℓ) : Type) ≃ₗ[ℤ]
      ((ModuleCat.restrictScalars (algebraMap ℤ ℤ_[ℓ])).obj
        (continuousCohomology n (integralTateAdicRep K L ℓ)).toModuleCat : Type) :=
  continuousCohomologyRestrictEquiv (integralTateAdicIdentity K L ℓ) continuous_id
    Topology.IsEmbedding.id Function.surjective_id (fun _ _ => rfl)
    (integralTateAdicIdentity_smul K L ℓ) n

variable [IsGalois K L] [IsSepClosed L] (hℓ : (ℓ : L) ≠ 0)

local notation "S" => tateStages K L ℓ
local notation "q" => tateTransition K L ℓ
local notation "hS" => tateStage_orbit_locallyConstant K L ℓ
local notation "hq" => tateTransition_surjective K L ℓ hℓ

/-- The Milnor sequence of the actual root tower, with native adic
continuous cohomology as the middle term. Its modules are viewed
over the integers. -/
def adicTateMilnorShortComplex (n : ℕ) : ShortComplex (ModuleCat ℤ) :=
  let T := nativeContinuousMilnorShortComplex S q hS hq n
  let e := (integralTateCohomologyRestrictEquiv K L ℓ (n+1)).toModuleIso
  ShortComplex.mk (T.f ≫ e.hom) (e.inv ≫ T.g) (by simp [Category.assoc, T.zero])

/-- The general Milnor theorem for the actual Tate lattice over
the adic integers, expressed as the short exact sequence of
underlying modules over the integers. -/
theorem adicTateMilnorShortExact (n : ℕ) :
    (adicTateMilnorShortComplex K L ℓ hℓ n).ShortExact := by
  let T := nativeContinuousMilnorShortComplex S q hS hq n
  let e := (integralTateCohomologyRestrictEquiv K L ℓ (n+1)).toModuleIso
  let eS : T ≅ adicTateMilnorShortComplex K L ℓ hℓ n :=
    ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by
      change _ = T.f ≫ e.hom
      simp [adicTateMilnorShortComplex] <;> rfl) (by
      change e.hom ≫ (e.inv ≫ T.g) = _
      simp)
  exact (ShortComplex.shortExact_iff_of_iso eS).1
    (nativeContinuousMilnorShortExact S q hS hq n)

/-- The middle term is the genuine native absolute Galois
cohomology of the actual adic Tate representation over any field
with coefficient prime invertible. -/
def absoluteAdicTateMilnorShortComplex (k : Type) [Field k] (l : ℕ) [Fact l.Prime]
    (hl : (l : k) ≠ 0) (n : ℕ) : ShortComplex (ModuleCat ℤ) :=
  adicTateMilnorShortComplex k (SeparableClosure k) l
    (fun h => hl <| (algebraMap k (SeparableClosure k)).injective (by simpa using h)) n

/-- Explicitly identify the middle term of the absolute sequence with
native continuous cohomology of the actual adic coefficient, with
scalars restricted to the integers. -/
theorem absoluteAdicTateMilnor_middle (k : Type) [Field k] (l : ℕ) [Fact l.Prime]
    (hl : (l : k) ≠ 0) (n : ℕ) :
    (absoluteAdicTateMilnorShortComplex k l hl n).X₂ =
      (ModuleCat.restrictScalars (algebraMap ℤ ℤ_[l])).obj
        (continuousCohomology (n+1) (integralTateAdicRep k (SeparableClosure k) l)).toModuleCat :=
  rfl

theorem absoluteAdicTateMilnorShortExact (k : Type) [Field k] (l : ℕ) [Fact l.Prime]
    (hl : (l : k) ≠ 0) (n : ℕ) :
    (absoluteAdicTateMilnorShortComplex k l hl n).ShortExact :=
  adicTateMilnorShortExact k (SeparableClosure k) l _ n

end TruthMines.Core.NumberTheory.PadicHodge
