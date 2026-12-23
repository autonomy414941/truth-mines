module

public import TruthMines.HodgeChernLifting.Dimension
import Mathlib.Tactic.Abel

/-!
# Prescribing further coordinates

A projection can be prescribed freely if it is surjective on the
closed-fibre cycles and kills the marked tangent vectors there. Append
the projection to the equations. Its extra target contributes nothing
to the central obstruction space, and the trace identities still come
from the original ambient algebra.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing Module

variable {A R U W ι K M : Type*} [CommRing A] [IsLocalRing A]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  [AddCommGroup M] [Module A M]

namespace Frame

variable (C : Frame A U W ι) (p : U →ₗ[A] M) (t : M)

/-- The only condition on the extra coordinates is linear and is
checked modulo the maximal ideal. -/
def freeCoordinates : Prop :=
  (∀ i, p (C.v i) ∈ thick M (maximalIdeal A)) ∧
  ∀ r : M, ∃ u, C.d u ∈ thick W (maximalIdeal A) ∧ r - p u ∈ thick M (maximalIdeal A)

/-- Append the equations p(x) = t and p(wᵢ) = 0. -/
def prescribed : Frame A U (W × M) ι where
  prod := C.prod.compr₂ (LinearMap.inl A W M)
  d := C.d.prod p
  f := (C.f,-t)
  v := C.v

omit [IsLocalRing A] in
theorem thick_prod {I : Ideal A} {w : W} {r : M}
    (hw : w ∈ thick W I) (hr : r ∈ thick M I) : (w,r) ∈ thick (W × M) I := by
  simpa using Submodule.add_mem _ (thick_map (LinearMap.inl A W M) hw)
    (thick_map (LinearMap.inr A W M) hr)

omit [IsLocalRing A] in
theorem hausdorff_prod (I : Ideal A) [IsHausdorff I W] [IsHausdorff I M] :
    IsHausdorff I (W × M) where
  haus' x h := by
    apply Prod.ext
    · exact (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n =>
        SModEq.sub_mem.mpr (thick_map (LinearMap.fst A W M) (SModEq.sub_mem.mp (h n)))
    · exact (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n =>
        SModEq.sub_mem.mpr (thick_map (LinearMap.snd A W M) (SModEq.sub_mem.mp (h n)))

theorem prescribed_boundary (hp : C.freeCoordinates p) {z : W × M} (hz : z.1 ∈ C.boundaries) :
    z ∈ (C.prescribed p t).boundaries := by
  obtain ⟨u,hu⟩ := (C.mem_boundaries _).mp hz
  obtain ⟨w,hw,he⟩ := hp.2 (z.2 - p u)
  refine ((C.prescribed p t).mem_boundaries _).mpr ⟨u+w,?_⟩
  change (z.1 - C.d (u+w), z.2 - p (u+w)) ∈ _
  rw [map_add, map_add, ← sub_sub, ← sub_sub]
  exact thick_prod (Submodule.sub_mem _ hu hw) he

private def forgetEquation :
    ((W × M) ⧸ (C.prescribed p t).boundaries) →ₗ[A] (W ⧸ C.boundaries) :=
  (C.prescribed p t).boundaries.liftQ
    (C.boundaries.mkQ.comp (LinearMap.fst A W M)) (by
      intro z hz
      obtain ⟨x,hx⟩ := ((C.prescribed p t).mem_boundaries z).mp hz
      exact (Submodule.Quotient.mk_eq_zero C.boundaries).mpr
        ((C.mem_boundaries z.1).mpr ⟨x,thick_map (LinearMap.fst A W M) hx⟩))

private theorem forgetEquation_injective (hp : C.freeCoordinates p) :
    Function.Injective (C.forgetEquation p t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact C.prescribed_boundary p t hp ((Submodule.Quotient.mk_eq_zero _).mp hx)

end Frame

variable [Ring R] [Algebra A R] {C : Frame A U W ι} (P : Ambient C R)
  (p : U →ₗ[A] M) (t : M)

namespace Ambient

/-- Forget the auxiliary equations when computing the curvature in R. -/
def prescribed : Ambient (C.prescribed p t) R where
  s := P.s
  D := P.D
  one := P.one
  two := P.two.comp (LinearMap.fst A W M)
  odd := P.odd
  differential := P.differential
  multiply := P.multiply
  curved := P.curved

theorem prescribed_residual {z : W × M} (h : (P.prescribed p t).residual z) :
    P.residual z.1 := by
  refine ⟨h.1,h.2.1,?_⟩
  intro τ b L j hj
  exact h.2.2 τ b ⟨L.e,L.c,L.curved,L.trace,L.closed⟩ j hj

variable [Field K] [Algebra K A] [Module K W] [IsScalarTower K A W]
  [Module K M] [IsScalarTower K A M]

/-- The extra equations preserve the bound on the residual dimension. -/
theorem prescribed_bound [Fintype ι] (hp : C.freeCoordinates p)
    (hd : FiniteDimensional K P.obstructionSpace ∧
      finrank K P.obstructionSpace ≤ (Fintype.card ι + 1).choose 2) :
    FiniteDimensional K (P.prescribed p t).obstructionSpace ∧
      finrank K (P.prescribed p t).obstructionSpace ≤ (Fintype.card ι + 1).choose 2 := by
  have := hd.1
  let Q := P.prescribed p t
  have h : Q.obstructionSpace ≤ P.obstructionSpace.comap (C.forgetEquation p t) := by
    refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
    intro z hz
    exact P.obstruction_mem (P.prescribed_residual p t hz)
  let g : Q.obstructionSpace →ₗ[A] P.obstructionSpace :=
    ((C.forgetEquation p t).comp Q.obstructionSpace.subtype).codRestrict _ fun z => h z.property
  have hi : Function.Injective (g.restrictScalars K) :=
    fun _ _ e => Subtype.ext (C.forgetEquation_injective p t hp (congrArg Subtype.val e))
  exact ⟨FiniteDimensional.of_injective _ hi,
    (LinearMap.finrank_le_finrank_of_injective hi).trans hd.2⟩

end Ambient
end TruthMines.HodgeChernLifting
