/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveChartIntegration

/-! # Pushforward and restriction of fibre-integrated powers of a Chern class -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.Graded
universe u
variable {k : Type u} [Field k] {P T Y X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian P]
  [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian X]

private theorem push_congr (f g : P ⟶ X) [IsProper f] [IsProper g] (e : f = g)
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (t : P ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    (ef : f ≫ s = t) (eg : g ≫ s = t) : push f s t ef = push g s t eg := by subst g; rfl

theorem pull_congr (f g : P ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
    [LocallyOfFiniteType g] [QuasiCompact g] [Flat g] (e : f=g)
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (t : P ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    (ef : f ≫ s=t) (eg : g ≫ s=t) {r v : ℕ} (er : r=v) (hf : FibersOfPureDimension f r)
    (hg : FibersOfPureDimension g v) : pull f s t ef hf = pull g s t eg hg := by
  subst g; subst v; rfl

variable {l : P ⟶ T} {q : P ⟶ Y} {π : T ⟶ X} {i : Y ⟶ X} (sq : IsPullback l q π i)
  [IsProper π] [IsProper q] [Flat π] [Flat q] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated s]
  (y : Y ⟶ Spec (.of k)) [LocallyOfFiniteType y] [IsSeparated y] (ey : i ≫ s = y)
  (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType t] [IsSeparated t] (et : π ≫ s = t)
  (v : P ⟶ Spec (.of k)) [LocallyOfFiniteType v] [IsSeparated v] (el : l ≫ t = v) (eq : q ≫ y = v)
  {r : ℕ} (hπ : FibersOfPureDimension π r) (hq : FibersOfPureDimension q r) {M : T.Modules}
  (hM : IsRankOneSchemeModule M)

include sq el

omit [IsSeparated s] [IsSeparated y] in
/-- The fibre moment commutes with proper pushforward on the base
when both vertical maps are proper, even for nonflat changes of base. -/
theorem integrate_push [IsProper i] [IsProper l] (j : ℕ) (a : Family y) :
    integrate π s t et hπ hM j (push i s y ey a) =
      push i s y ey (integrate q y v eq hq (isRankOneSchemeModule_pullback l hM) j a) := by
  let b := pull q y v eq hq a
  have H : Function.Semiconj (push l t v el) (cap v (isRankOneSchemeModule_pullback l hM)) (cap t hM) :=
    fun x ↦ push_cap l t v el hM x
  unfold integrate
  rw [← proper_flat_square sq s t et y ey v el eq hπ hq]
  rw [← (H.iterate_right j) _,push_comp,push_comp]
  exact DFunLike.congr_fun (push_congr (l ≫ π) (q ≫ i) sq.w s v _ _) _

omit [IsSeparated s] [IsSeparated y] in
/-- Restriction to an open chart commutes with fibre integration of
all powers; the Cartesian-square identities are proved on Chow groups. -/
theorem integrate_restrict [IsOpenImmersion i] [IsOpenImmersion l] (j : ℕ) (a : Family s) :
    restrict i s y ey (integrate π s t et hπ hM j a) =
      integrate q y v eq hq (isRankOneSchemeModule_pullback l hM) j (restrict i s y ey a) := by
  let hi := pureDimension_openOverField i s
  let hl := pureDimension_openOverField l t
  have H : Function.Semiconj (pull l t v el hl) (cap t hM) (cap v (isRankOneSchemeModule_pullback l hM)) :=
    fun x ↦ (pull_cap l t v el hl hM x).symm
  have G : pull l t v el hl (pull π s t et hπ a) = pull q y v eq hq (pull i s y ey hi a) := by
    rw [pull_comp,pull_comp]
    exact DFunLike.congr_fun (pull_congr (l ≫ π) (q ≫ i) sq.w s v _ _ (by omega) _ _) a
  unfold integrate restrict
  change pull i s y ey hi (push π s t et ((cap t hM)^[j] (pull π s t et hπ a))) = _
  rw [← proper_flat_square sq.flip s y ey t et v eq el hi hl]
  rw [(H.iterate_right j) _,G]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.Graded
