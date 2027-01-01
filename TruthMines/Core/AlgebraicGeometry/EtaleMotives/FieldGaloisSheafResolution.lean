module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGaloisNativeResolution
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGaloisCoindSkyscraper
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PointSkyscraperCohomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# The acyclic homogeneous resolution on the actual field étale site

The native continuous Galois resolution is transported through the
abelian sheaf equivalence. Exactness is checked at the actual
geometric point by evaluation at the identity in the native
coinduced module. Each term is the genuine point skyscraper.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite _root_.AlgebraicGeometry TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u
variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "G" => Ω ≃ₐ[K] Ω
local notation "D" => DiscreteGaloisModule K Ω
local notation "X₀" => Spec (CommRingCat.of K)
local notation "E" => fieldEtaleAbelianGaloisEquivalence K Ω
local notation "Ψ" => fieldEtalePoint K Ω

local instance fieldGaloisPointFaithful : ((Ψ).sheafFiber (A := AddCommGrpCat.{u})).Faithful :=
  Functor.Faithful.of_iso (fieldGaloisStalkForgetIso K Ω)

/-- The geometric fibre of a reconstructed Galois sheaf is the original abelian group. -/
def fieldGaloisInverseStalkIso :
    (E).inverse ⋙ (Ψ).sheafFiber ≅ fieldGaloisForgetAb K Ω :=
  Functor.isoWhiskerLeft (E).inverse (fieldGaloisStalkForgetIso K Ω).symm ≪≫
    (Functor.associator (E).inverse (E).functor (fieldGaloisForgetAb K Ω)).symm ≪≫
    Functor.isoWhiskerRight (E).counitIso (fieldGaloisForgetAb K Ω) ≪≫
    Functor.leftUnitor (fieldGaloisForgetAb K Ω)

/-- The unaugmented sheaf resolution, using the exact native shifted complex. -/
def fieldGaloisSheafResolution (M : D) : CochainComplex (Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{u}) ℕ :=
  CochainComplex.of (fun n ↦ (E).inverse.obj (fieldGaloisResolutionTerm K Ω M (n+1)))
    (fun n ↦ (E).inverse.map (fieldGaloisResolutionD K Ω M (n+1)))
    (fun n ↦ by rw [← Functor.map_comp, fieldGaloisResolutionD_comp, Functor.map_zero])

@[simp]
theorem fieldGaloisSheafResolution_d (M : D) (n : ℕ) :
    (fieldGaloisSheafResolution K Ω M).d n (n+1) =
      (E).inverse.map (fieldGaloisResolutionD K Ω M (n+1)) := by
  unfold fieldGaloisSheafResolution
  exact CochainComplex.of_d
    (fun j ↦ (E).inverse.obj (fieldGaloisResolutionTerm K Ω M (j+1)))
    (fun j ↦ (E).inverse.map (fieldGaloisResolutionD K Ω M (j+1))) n

/-- The degreewise native map is a sheaf cochain map. -/
def fieldGaloisSheafResolutionMap {M N : D} (f : M ⟶ N) :
    fieldGaloisSheafResolution K Ω M ⟶ fieldGaloisSheafResolution K Ω N where
  f n := (E).inverse.map (fieldGaloisResolutionMap K Ω f (n+1))
  comm' i j h := by
    obtain rfl : j = i+1 := by simpa using h.symm
    dsimp only [fieldGaloisSheafResolution]
    rw [CochainComplex.of_d, CochainComplex.of_d, ← Functor.map_comp,
      ← Functor.map_comp, fieldGaloisResolutionMap_comm]

set_option backward.isDefEq.respectTransparency false in
/-- Exactness of every positive-degree sheaf cycle is detected at the actual geometric point. -/
theorem fieldGaloisSheafResolution_exact (M : D) (n : ℕ) :
    (fieldGaloisSheafResolution K Ω M).ExactAt (n+1) := by
  let R := fieldGaloisSheafResolution K Ω M
  let T := R.sc' n (n+1) (n+2)
  let P := (Ψ).sheafFiber (A := AddCommGrpCat.{u})
  let F := fieldGaloisForgetAb K Ω
  let U := ShortComplex.mk (F.map (fieldGaloisResolutionD K Ω M (n+1)))
    (F.map (fieldGaloisResolutionD K Ω M (n+2))) (by
      rw [← Functor.map_comp, fieldGaloisResolutionD_comp, Functor.map_zero])
  let e := fieldGaloisInverseStalkIso K Ω
  have hU : U.Exact := U.ab_exact_iff.2 (by
    intro a ha
    exact (native_resolution_exact (fieldGaloisTopRep K Ω M) (n+1) a).1 ha)
  let i : T.map P ≅ U := ShortComplex.isoMk
    (e.app (fieldGaloisResolutionTerm K Ω M (n+1)))
    (e.app (fieldGaloisResolutionTerm K Ω M (n+2)))
    (e.app (fieldGaloisResolutionTerm K Ω M (n+3)))
    (by
      change (e.app (fieldGaloisResolutionTerm K Ω M (n+1))).hom ≫
        F.map (fieldGaloisResolutionD K Ω M (n+1)) =
        P.map ((fieldGaloisSheafResolution K Ω M).d n (n+1)) ≫
          (e.app (fieldGaloisResolutionTerm K Ω M (n+2))).hom
      rw [fieldGaloisSheafResolution_d]
      exact (e.hom.naturality (fieldGaloisResolutionD K Ω M (n+1))).symm)
    (by
      change (e.app (fieldGaloisResolutionTerm K Ω M (n+2))).hom ≫
        F.map (fieldGaloisResolutionD K Ω M (n+2)) =
        P.map ((fieldGaloisSheafResolution K Ω M).d (n+1) ((n+1)+1)) ≫
          (e.app (fieldGaloisResolutionTerm K Ω M (n+3))).hom
      rw [fieldGaloisSheafResolution_d]
      exact (e.hom.naturality (fieldGaloisResolutionD K Ω M (n+2))).symm)
  exact (R.exactAt_iff' (i := n) (j := n+1) (k := n+2) (by simp)
    (by simp [CochainComplex.next])).2
      ((T.exact_map_iff_of_faithful P).1 ((ShortComplex.exact_iff_of_iso i).2 hU))

/-- The true sheaf resolution consists of acyclic skyscraper terms. -/
theorem fieldGaloisSheafResolution_acyclic (M : D) (n q : ℕ) :
    Subsingleton (Sheaf.H ((fieldGaloisSheafResolution K Ω M).X n) (q+1)) := by
  let A := fieldGaloisTopRep K Ω M
  let := resolution_discrete A n
  let e : (fieldGaloisSheafResolution K Ω M).X n ≅
      (Ψ).skyscraperSheaf (AddCommGrpCat.of (resolutionX A n)) :=
    coindFieldSkyscraperIso K Ω (resolutionX A n)
      (resolutionJointAction_continuous A (fieldGaloisTopRep_action_continuous K Ω M) n)
  let h := skyscraper_acyclic (Ψ) (AddCommGrpCat.of (resolutionX A n)) q
  constructor
  intro a b
  apply (ConcreteCategory.bijective_of_isIso
    ((Sheaf.functorH (X₀).smallEtaleTopology (q+1)).mapIso e).hom).1
  exact h.elim _ _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
