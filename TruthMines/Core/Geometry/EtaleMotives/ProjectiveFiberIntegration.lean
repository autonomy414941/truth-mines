/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.GradedProjectiveSquares

/-! # Geometric integration and its invariance under isomorphisms of bundles -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
namespace Graded
universe u
variable {k : Type u} [Field k] {Y X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian X]
  (π : Y ⟶ X) [IsProper π] [Flat π] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated s]
  (t : Y ⟶ Spec (.of k)) [LocallyOfFiniteType t] [IsSeparated t] (e : π ≫ s = t)
  {r : ℕ} (hr : FibersOfPureDimension π r) {M : Y.Modules} (hM : IsRankOneSchemeModule M)

/-- Integration against the jth power of a line class along a proper flat
map between the indicated finite-type schemes. -/
def integrate (j : ℕ) (a : Family s) : Family s :=
  push π s t e ((cap t hM)^[j] (pull π s t e hr a))

omit [IsSeparated s] in
/-- The moment of every order is unchanged under an isomorphism of
polarized spaces over the base; the new line is an actual isomorphic sheaf. -/
theorem integrate_iso {V : Scheme.{u}} [AlgebraicGeometry.IsNoetherian V]
    (f : V ⟶ Y) [IsIso f] (σ : V ⟶ X) [IsProper σ] [Flat σ] (hf : f ≫ π = σ)
    (v : V ⟶ Spec (.of k)) [LocallyOfFiniteType v] [IsSeparated v] (ev : σ ≫ s = v)
    (hσ : FibersOfPureDimension σ r) {N : V.Modules} (hN : IsRankOneSchemeModule N)
    (E : (Scheme.Modules.pullback f).obj M ≅ N) (j : ℕ) (a : Family s) :
    integrate σ s v ev hσ hN j a = integrate π s t e hr hM j a := by
  subst σ
  have ec : f ≫ t = v := by rw [← e,← Category.assoc,ev]
  let G := pull f t v ec (pureDimension_openOverField f t)
  have H : Function.Semiconj G (cap t hM) (cap v hN) := by
    intro x
    rw [← cap_iso v E (isRankOneSchemeModule_pullback f hM) hN]
    exact (pull_cap f t v ec (pureDimension_openOverField f t) hM x).symm
  have hp := pull_comp f π s t e v ec hr (pureDimension_openOverField f t) a
  have hF : pull (f ≫ π) s v ev hσ a = G (pull π s t e hr a) := hp.symm
  rw [integrate,integrate,hF,← (H.iterate_right j) _]
  rw [← push_comp f π s t e v ec,push_pull_iso]

end Graded

namespace StandardFlag
universe u
variable (k : Type u) [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [AlgebraicGeometry.IsNoetherian X]
local instance noethIntegrationFlag (n : ℕ) :
    AlgebraicGeometry.IsNoetherian (over (Index n) k s) := noetherianOverField (baseStructure (Index n) k s)

omit [LocallyOfFiniteType s] [AlgebraicGeometry.IsNoetherian X] in
theorem pure (n : ℕ) : FibersOfPureDimension (overProjection (Index n) k s) n := by
  simpa only [card_index,Nat.add_sub_cancel] using overPureDimension (Index n) k s

theorem graded_pull_standard (n : ℕ) :
    Graded.pull (overProjection (Index n) k s) s (baseStructure (Index n) k s) rfl (pure k s n) = flat k s n := by
  ext a p
  change fieldFlatChowPull _ _ _ rfl (pure k s n) (p-n) p (by omega) (a (p-n)) =
    flatAt k s n (p-n) p (by omega) (a (p-n))
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk'_surjective _ (a (p-n))
  rw [← hb]
  rfl

theorem standard_integrate [IsSeparated s] (n j : ℕ) (hj : j≤n) (a : Graded.Family s) :
    Graded.integrate (overProjection (Index n) k s) s (baseStructure (Index n) k s) rfl
      (pure k s n) (relativeTwist_rankOne (Index n) k s) j a = if j=n then a else 0 := by
  unfold Graded.integrate
  rw [graded_pull_standard]
  exact Flag.push_iterate_flat (flat k s) (closed k s) (cap k s) (push k s)
    (push_flat_zero k s) (push_flat_succ k s) (cap_flat k s) (push_closed k s) (cap_closed k s) n j hj a

end StandardFlag
end TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
