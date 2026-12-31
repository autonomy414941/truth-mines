/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveColumnDescent

/-! # The intrinsic Chern-power expansion and its base change -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
namespace Graded
universe u
variable {k : Type u} [Field k] {P T Y X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian P]
  [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian X]

/-- The columns use only intrinsic flat pullback and the given positive line;
they require no choices of chart or of basis. -/
def expansion (π : T ⟶ X) [IsProper π] [Flat π] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType t] [IsSeparated t] (e : π ≫ s = t)
    {r : ℕ} (hr : FibersOfPureDimension π r) {M : T.Modules} (hM : IsRankOneSchemeModule M) :
    (Fin (r+1) → Family s) →+ Family t :=
  Columns.sum r (pull π s t e hr) (cap t hM)

variable {l : P ⟶ T} {q : P ⟶ Y} {π : T ⟶ X} {i : Y ⟶ X} (sq : IsPullback l q π i)
  [IsProper π] [IsProper q] [Flat π] [Flat q] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
  (y : Y ⟶ Spec (.of k)) [LocallyOfFiniteType y] (ey : i ≫ s = y)
  (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType t] [IsSeparated t] (et : π ≫ s = t)
  (v : P ⟶ Spec (.of k)) [LocallyOfFiniteType v] [IsSeparated v] (el : l ≫ t = v) (eq : q ≫ y = v)
  {r : ℕ} (hπ : FibersOfPureDimension π r) (hq : FibersOfPureDimension q r) {M : T.Modules}
  (hM : IsRankOneSchemeModule M)

include sq el in
theorem expansion_push [IsProper i] [IsProper l] (a : Fin (r+1) → Family y) :
    expansion π s t et hπ hM (fun b ↦ push i s y ey (a b)) =
      push l t v el (expansion q y v eq hq (isRankOneSchemeModule_pullback l hM) a) := by
  have H : Semiconj (push l t v el) (cap v (isRankOneSchemeModule_pullback l hM)) (cap t hM) :=
    fun x ↦ push_cap l t v el hM x
  change ∑ b : Fin (r+1), _ = push l t v el (∑ b : Fin (r+1), _)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← proper_flat_square sq s t et y ey v el eq hπ hq]
  exact ((H.iterate_right (r-b.val)) _).symm

include sq in
theorem expansion_restrict [IsOpenImmersion i] [IsOpenImmersion l] (a : Fin (r+1) → Family s) :
    restrict l t v el (expansion π s t et hπ hM a) =
      expansion q y v eq hq (isRankOneSchemeModule_pullback l hM) (fun b ↦ restrict i s y ey (a b)) := by
  let hi := pureDimension_openOverField i s
  let hl := pureDimension_openOverField l t
  have H : Semiconj (pull l t v el hl) (cap t hM) (cap v (isRankOneSchemeModule_pullback l hM)) :=
    fun x ↦ (pull_cap l t v el hl hM x).symm
  change pull l t v el hl (∑ b : Fin (r+1), _) = ∑ b : Fin (r+1), _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [(H.iterate_right (r-b.val)) _]
  apply congrArg _
  change pull l t v el hl (pull π s t et hπ (a b)) = pull q y v eq hq (pull i s y ey hi (a b))
  rw [pull_comp,pull_comp]
  exact DFunLike.congr_fun (pull_congr (l ≫ π) (q ≫ i) sq.w s v _ _ (by omega) _ _) (a b)

end Graded

namespace StandardFlag
universe u
variable (k : Type u) [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [_root_.AlgebraicGeometry.IsNoetherian X] [IsSeparated s]
local instance noethExpansionFlag (n : ℕ) :
    _root_.AlgebraicGeometry.IsNoetherian (over (Index n) k s) := noetherianOverField (baseStructure (Index n) k s)

theorem intrinsicExpansion_surjective (n : ℕ) :
    Function.Surjective (Graded.expansion (overProjection (Index n) k s) s (baseStructure (Index n) k s) rfl
      (pure k s n) (relativeTwist_rankOne (Index n) k s)) := by
  change Function.Surjective (Columns.sum n (flat k s n) (cap k s n))
  have H : (Columns.sum n (flat k s n) (cap k s n) : _ → _) = Flag.expansion (flat k s) (closed k s) n := by
    funext a; exact (Flag.expansion_eq_sum_powers (flat k s) (closed k s) (cap k s) (cap_flat k s) (cap_closed k s) n a).symm
  exact H.symm ▸ familyExpansion_surjective k s n

end StandardFlag
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
