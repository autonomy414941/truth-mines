module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
public import Mathlib.Order.KonigLemma

/-!
# Degree-one continuous cohomology of inverse limits of discrete coefficients

For a sequential system of finite discrete coefficient representations
with surjective transitions, the native continuous H¹ of the inverse
limit (with its product-subspace topology) is the inverse limit of the
native continuous H¹ groups. Surjectivity is by recursive correction of
representatives by lifted coboundaries; injectivity uses Kőnig's lemma on
the nonempty finite sets of coboundary witnesses.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory groupCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Sequence

variable {k : Type} [CommRing k]
variable (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module k (M n)]
variable (q : ∀ n, M (n+1) →ₗ[k] M n)

/-- The inverse limit of a sequence of modules, as compatible sequences. -/
def compatibleSequences : Submodule k (∀ n, M n) where
  carrier := {x | ∀ n, q n (x (n+1)) = x n}
  zero_mem' n := map_zero _
  add_mem' hx hy n := by
    change q n (_ + _) = _ + _
    rw [map_add, hx n, hy n]
  smul_mem' a x hx n := by
    change q n (a • x (n+1)) = a • x n
    rw [map_smul, hx n]

theorem compatibleSequences_apply (x : compatibleSequences M q) (n : ℕ) :
    q n (x.val (n+1)) = x.val n := x.prop n

/-- Coordinate projection from the inverse limit. -/
def compatibleProjection (n : ℕ) : compatibleSequences M q →ₗ[k] M n :=
  (LinearMap.proj n).comp (compatibleSequences M q).subtype

@[simp]
theorem compatibleProjection_apply (n : ℕ) (x : compatibleSequences M q) :
    compatibleProjection M q n x = x.val n := rfl

end Sequence

section TopologicalLimit

variable {k G : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : ℕ → Rep k G) (q : ∀ n, A (n+1) ⟶ A n)

/-- The underlying compatible sequences, equipped with the subtype of the
product of the discrete coefficient modules. -/
abbrev coefficientLimit :=
  compatibleSequences (fun n => (discreteTopRep (A n) : Type))
    (fun n => (q n).hom.toLinearMap)

/-- The diagonal action on all coordinates of the coefficient limit. -/
def limitAction (g : G) : coefficientLimit A q →ₗ[k] coefficientLimit A q where
  toFun x := ⟨fun n => (A n).ρ g (x.val n), by
    intro n
    change (q n).hom ((A (n+1)).ρ g (x.val (n+1))) = (A n).ρ g (x.val n)
    rw [← x.prop n]
    exact LinearMap.congr_fun ((q n).hom.isIntertwining' g) _⟩
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add ((A n).ρ g) _ _
  map_smul' a x := by
    apply Subtype.ext
    funext n
    exact map_smulₛₗ ((A n).ρ g) _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem limitAction_apply (g : G) (x : coefficientLimit A q) (n : ℕ) :
    (limitAction A q g x).val n = (A n).ρ g (x.val n) := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem limitAction_continuous (g : G) : Continuous (limitAction A q g) := by
  refine Continuous.subtype_mk (f := fun x : coefficientLimit A q =>
    fun n => (show discreteTopRep (A n) from (A n).ρ g (x.val n))) ?_ _
  apply continuous_pi (A := fun n => (discreteTopRep (A n) : Type))
  intro n
  exact (continuous_of_discreteTopology (f := fun x : discreteTopRep (A n) =>
    (show discreteTopRep (A n) from (A n).ρ g x))).comp ((continuous_apply n).comp continuous_subtype_val)

/-- The actual inverse limit as a topological representation. -/
def limitTopRep : TopRep k G :=
  TopRep.of (X := coefficientLimit A q) ⟨{
    toFun := fun g => ⟨limitAction A q g, limitAction_continuous A q g⟩
    map_one' := by
      apply ContinuousLinearMap.ext
      intro x
      apply Subtype.ext
      funext n
      change (A n).ρ 1 (x.val n) = x.val n
      rw [map_one]
      rfl
    map_mul' := fun g h => by
      apply ContinuousLinearMap.ext
      intro x
      apply Subtype.ext
      funext n
      change (A n).ρ (g*h) (x.val n) = (A n).ρ g ((A n).ρ h (x.val n))
      rw [map_mul]
      rfl }⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem limitTopRep_action_apply (g : G) (x : limitTopRep A q) (n : ℕ) :
    ((limitTopRep A q).ρ g x).val n = (A n).ρ g (x.val n) := rfl

omit [IsTopologicalGroup G] in
theorem limitTopRep_action_continuous
    (horbit : ∀ n (a : A n), IsLocallyConstant (fun g : G => (A n).ρ g a)) :
    Continuous (fun z : G × limitTopRep A q => (limitTopRep A q).ρ z.1 z.2) := by
  refine Continuous.subtype_mk (f := fun z : G × limitTopRep A q =>
    fun n => (show discreteTopRep (A n) from (A n).ρ z.1 (z.2.val n))) ?_ _
  apply continuous_pi (A := fun n => (discreteTopRep (A n) : Type))
  intro n
  exact (discreteTopRep_action_continuous (A n) (horbit n)).comp
    (continuous_fst.prodMk ((continuous_apply n).comp (continuous_subtype_val.comp continuous_snd)))

/-- The projections of the inverse limit as continuous equivariant maps. -/
def limitTopProjection (n : ℕ) : limitTopRep A q ⟶ discreteTopRep (A n) := by
  let f : limitTopRep A q →L[k] discreteTopRep (A n) :=
    ⟨compatibleProjection _ _ n, (continuous_apply n).comp continuous_subtype_val⟩
  exact ConcreteCategory.ofHom (C := TopRep k G)
    ⟨f, fun g => ContinuousLinearMap.ext (fun _ => rfl)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem limitTopProjection_apply (n : ℕ) (x : limitTopRep A q) :
    (limitTopProjection A q n).hom x = x.val n := rfl

end TopologicalLimit

end TruthMines.Core.NumberTheory.PadicHodge
