/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldEtaleContinuousCohomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteFieldCohomology

/-!
# The small étale cohomology of a finite field

The actual abelian sheaf on the small étale site is transported by the
native geometric stalk comparison to its discrete absolute-Galois module.
Arithmetic Frobenius then computes degrees zero and one; every higher
degree vanishes for torsion coefficients.
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry TopRep _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

variable (K Ω : Type) [Field K] [Fintype K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "X₀" => Spec (CommRingCat.of K)
local notation "E" => fieldEtaleAbelianGaloisEquivalence K Ω
local notation "G" => (Ω ≃ₐ[K] Ω)

/-- For any abelian étale sheaf on a finite field, H0 is the Frobenius
fixed submodule of its actual discrete geometric Galois stalk. -/
def finiteFieldEtaleH0Equiv (F : Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{0}) :
    etaleH X₀ F 0 ≃+
      LinearMap.ker (finiteFieldFrobeniusDifference (K := K) (Ω := Ω) (k := ℤ)
        ((E).functor.obj F).obj) := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  exact (fieldEtaleContinuousCohomologyEquiv K Ω F 0).trans
    (finiteFieldContinuousH0Equiv (K := K) (Ω := Ω) (k := ℤ)
      ((E).functor.obj F).obj ((E).functor.obj F).property).toAddEquiv

/-- For a torsion abelian étale sheaf, H1 is the quotient of its geometric
Galois stalk by Frobenius minus identity. -/
def finiteFieldEtaleH1Equiv (F : Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{0}) (ht : ∀ a : ((E).functor.obj F).obj,
    ∃ e : ℕ, 0 < e ∧ e • a = 0) :
    etaleH X₀ F 1 ≃+
      (((E).functor.obj F).obj ⧸ LinearMap.range
        (finiteFieldFrobeniusDifference (K := K) (Ω := Ω) (k := ℤ)
          ((E).functor.obj F).obj)) := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  exact (fieldEtaleContinuousCohomologyEquiv K Ω F 1).trans
    (finiteFieldContinuousH1Equiv (K := K) (Ω := Ω) (k := ℤ)
      ((E).functor.obj F).obj ((E).functor.obj F).property ht).toAddEquiv

/-- The actual étale cohomology of a finite field vanishes in all degrees
greater than one for every sheaf with torsion geometric Galois stalk. -/
theorem finiteFieldEtaleH_succ_succ_subsingleton
    (F : Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{0})
    (ht : ∀ a : ((E).functor.obj F).obj, ∃ e : ℕ, 0 < e ∧ e • a = 0) (n : ℕ) :
    Subsingleton (etaleH X₀ F (n+2)) := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  let M := (E).functor.obj F
  letI := finiteFieldContinuousH_succ_succ_subsingleton (K := K) (Ω := Ω) (k := ℤ)
    M.obj M.property ht n
  exact (fieldEtaleContinuousCohomologyEquiv K Ω F (n+2)).injective.subsingleton

set_option backward.isDefEq.respectTransparency false in
/-- There is an actual torsion abelian sheaf on the finite-field étale site
with nonzero H1, obtained from the trivial two-element Galois module
under the native sheaf equivalence. -/
theorem finiteFieldEtaleH1_torsion_nontrivial :
    ∃ F : Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{0},
      (∀ a : ((E).functor.obj F).obj, ∃ e : ℕ, 0 < e ∧ e • a = 0) ∧
      Nontrivial (etaleH X₀ F 1) := by
  let M : DiscreteGaloisModule K Ω := ⟨Rep.trivial ℤ G (ZMod 2),
    fun a => IsLocallyConstant.const a⟩
  let F := (E).inverse.obj M
  let N := (E).functor.obj F
  let i : N ≅ M := (E).counitIso.app M
  let j : N.obj ≅ M.obj := (ObjectProperty.ι _).mapIso i
  let e : N.obj ≃ₗ[ℤ] M.obj := ((forget₂ (Rep ℤ G) (ModuleCat ℤ)).mapIso j).toLinearEquiv
  have ht (a : N.obj) : ∃ e : ℕ, 0 < e ∧ e • a = 0 := by
    refine ⟨2,by decide,e.injective ?_⟩
    rw [map_nsmul,map_zero]
    change (2 : ℕ) • (e a : ZMod 2) = 0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have hD : finiteFieldFrobeniusDifference (K := K) (Ω := Ω) (k := ℤ) N.obj = 0 := by
    apply LinearMap.ext
    intro a
    change N.obj.ρ (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω) a - a = 0
    apply sub_eq_zero.mpr
    apply e.injective
    change j.hom.hom (N.obj.ρ (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω) a) = j.hom.hom a
    rw [Rep.hom_comm_apply]
    rfl
  have hR : LinearMap.range (finiteFieldFrobeniusDifference (K := K) (Ω := Ω) (k := ℤ) N.obj) = ⊥ := by
    rw [hD,LinearMap.range_zero]
  let eH := ((finiteFieldEtaleH1Equiv K Ω F ht).trans
    ((LinearMap.range (finiteFieldFrobeniusDifference (K := K) (Ω := Ω) (k := ℤ) N.obj)).quotEquivOfEqBot
      hR).toAddEquiv).trans e.toAddEquiv
  exact ⟨F,ht,⟨⟨eH.symm (0 : M.obj),eH.symm (1 : ZMod 2),
    fun h => zero_ne_one (eH.symm.injective h : (0 : ZMod 2) = 1)⟩⟩⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
