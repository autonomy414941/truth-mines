/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.TorusNormSection
public import TruthMines.Core.MeasureTheory.NonarchimedeanHaar.SmallQuotientChart

/-!
# Coordinates adapted to the actual regular norm torus

The first factor is the rational torus algebra, embedded by actual scalar
extension. The second is a complement to the twisted fixed Lie algebra.
The fixed subgroup is exactly the vanishing-complement coordinate locus.
-/

@[expose] public section
noncomputable section

open Matrix Module Set Metric
open scoped Matrix.Norms.Operator
open TruthMines.Core.NumberTheory.Automorphic.Shintani

open TruthMines.Core.MeasureTheory.NonarchimedeanHaar

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {F E : Type*} [NontriviallyNormedField F] [NontriviallyNormedField E]
variable [NormedAlgebra F E] [CompleteSpace F] [CompleteSpace E]
variable [FiniteDimensional F E] [IsGalois F E]
variable {n : ℕ}
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "ME" => Matrix (Fin n) (Fin n) E
local notation "φ" => GeneralLinearGroup.map (algebraMap F E)

def torusLieEquiv (u : B) : torusAlgebra u ≃ₗ[F] lieTorus u where
  toFun X := ⟨X.val,(mem_lieTorus_iff _ _).mpr ((mem_torusAlgebra_iff _ _).mp X.prop)⟩
  invFun X := ⟨X.val,(mem_torusAlgebra_iff _ _).mpr ((mem_lieTorus_iff _ _).mp X.prop)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinates of the rational torus algebra, with no choice of norms
on the matrix algebra other than its existing operator norm. -/
def torusCoords (u : B) :
    (Fin (finrank F (torusAlgebra u)) → F) ≃L[F] torusAlgebra u := by
  let : IsTopologicalAddGroup (torusAlgebra u) := inferInstanceAs (IsTopologicalAddGroup (torusAlgebra u).toSubmodule)
  exact (Module.finBasis F (torusAlgebra u)).equivFun.symm.toContinuousLinearEquiv

/-- A complement to the actual twisted fixed subspace. -/
def twistedComplement (σ : Gal(E/F)) (δ : G) : Submodule F ME :=
  (Submodule.exists_isCompl (twistedLieTorus σ δ)).choose

omit [CompleteSpace F] [CompleteSpace E] [FiniteDimensional F E] [IsGalois F E] in
theorem twistedComplement_isCompl (σ : Gal(E/F)) (δ : G) :
    IsCompl (twistedLieTorus σ δ) (twistedComplement σ δ) :=
  (Submodule.exists_isCompl (twistedLieTorus σ δ)).choose_spec

def complementCoords (σ : Gal(E/F)) (δ : G) :
    (Fin (finrank F (twistedComplement σ δ)) → F) ≃L[F] twistedComplement σ δ :=
  (Module.finBasis F (twistedComplement σ δ)).equivFun.symm.toContinuousLinearEquiv

/-- A single adapted coordinate equivalence on the full matrix algebra. -/
def adaptedTorusCoords (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ=⊤)
    (δ : G) (u : B) (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ=φ u) :
    ((Fin (finrank F (torusAlgebra u)) → F) ×
      (Fin (finrank F (twistedComplement σ δ)) → F)) ≃L[F] ME :=
  (((((torusCoords u).toLinearEquiv.trans (torusLieEquiv u)).trans
      (exactNormLieEquiv σ hσ δ u hu hN)).prodCongr (complementCoords σ δ).toLinearEquiv).trans
    (Submodule.prodEquivOfIsCompl _ _ (twistedComplement_isCompl σ δ))).toContinuousLinearEquiv

omit [CompleteSpace E] in
theorem adaptedTorusCoords_apply (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ=⊤)
    (δ : G) (u : B) (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ=φ u)
    (p : (Fin (finrank F (torusAlgebra u)) → F) ×
      (Fin (finrank F (twistedComplement σ δ)) → F)) :
    adaptedTorusCoords σ hσ δ u hu hN p =
      matrixScalarExtension (torusCoords u p.1).val + (complementCoords σ δ p.2).val := rfl

omit [CompleteSpace F] [CompleteSpace E] [FiniteDimensional F E] [IsGalois F E] in
/-- The genuine twisted subgroup is the units with fixed matrix
coordinates. Subtraction of the identity preserves that fixed space. -/
theorem mem_twistedCentralizer_iff_fixed_sub_one (σ : Gal(E/F)) (δ g : G) :
    g∈twistedCentralizer σ n δ ↔ g.val-1∈twistedLieTorus σ δ := by
  rw [Module.End.mem_eigenspace_iff,one_smul,map_sub]
  have hOne : twistedAdjoint σ δ (1:ME)=1 := by
    rw [twistedAdjoint_apply,Matrix.map_one,mul_one,Units.mul_inv] <;> simp
  rw [hOne]
  constructor
  · intro hg
    have hc := congrArg Units.val (mem_twistedCentralizer_iff.mp hg)
    have he : twistedAdjoint σ δ g.val = g.val := by
      rw [twistedAdjoint_apply]
      change δ.val * g.val.map σ.toRingHom = g.val*δ.val at hc
      rw [hc,Matrix.mul_assoc,Units.mul_inv,mul_one]
    rw [he]
  · intro hg
    have he : twistedAdjoint σ δ g.val = g.val :=
      add_right_cancel (by simpa only [sub_eq_add_neg] using hg)
    apply mem_twistedCentralizer_iff.mpr
    apply Units.ext
    have he' := congrArg (· * δ.val) he
    rw [twistedAdjoint_apply,Matrix.mul_assoc (δ.val * g.val.map σ.toRingHom),
      Units.inv_mul,mul_one] at he'
    exact he'

omit [CompleteSpace E] in
/-- The complement coordinate vanishes exactly on the actual twisted
centralizer subgroup, without a smallness assumption. -/
theorem mem_twistedCentralizer_iff_coordinate_snd (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ=⊤)
    (δ : G) (u : B) (hu : u.val.charpoly.Separable) (hN : cyclicNorm σ n δ=φ u) (g : G) :
    g∈twistedCentralizer σ n δ ↔ (unitCoord (adaptedTorusCoords σ hσ δ u hu hN) g).2=0 := by
  let e := adaptedTorusCoords σ hσ δ u hu hN
  let W := twistedComplement σ δ
  let H := twistedLieTorus σ δ
  let p := unitCoord e g
  have hp : g.val-1=e p := (e.apply_symm_apply _).symm
  have h₁ : matrixScalarExtension (torusCoords u p.1).val∈H :=
    scalarExtension_mem_twistedLieTorus σ δ u hu hN _
      ((mem_lieTorus_iff _ _).mpr ((mem_torusAlgebra_iff _ _).mp (torusCoords u p.1).prop))
  have h₂ : (complementCoords σ δ p.2).val∈W := (complementCoords σ δ p.2).prop
  rw [mem_twistedCentralizer_iff_fixed_sub_one,hp,adaptedTorusCoords_apply,
    Submodule.add_mem_iff_right _ h₁]
  constructor
  · intro hx
    have hh : (complementCoords σ δ p.2).val∈H⊓W := ⟨hx,h₂⟩
    rw [(twistedComplement_isCompl σ δ).inf_eq_bot,Submodule.mem_bot] at hh
    exact (complementCoords σ δ).injective (by
      rw [map_zero]; exact Subtype.ext hh)
  · intro hx
    change p.2=0 at hx
    rw [hx,map_zero]
    exact H.zero_mem

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
