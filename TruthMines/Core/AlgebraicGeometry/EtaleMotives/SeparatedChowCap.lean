/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowBirationalModel
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BirationalPrincipalCap
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatCapProjection

/-! # Integral first Chern operations on every separated variety over a field

Stacks Project, Lemma 42.28.2 (Tag 02TI), in the separated finite-type
field case. For each integral support of a principal relation, use its own
proper birational graph model; no global (AF), regularity, projective
embedding, resolution of singularities, or characteristic hypothesis is
required. The ambient scheme can be reducible or nonreduced. The proper
and flat compatibilities use the integral cycle-level formulas of §42.26.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]

theorem separated_principal_relation (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    [IsSeparated s] (k : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M)
    (W : IntegralSubscheme X) (hd : (CycleDimensionFunction.ofField s).dim (W.inclusion (genericPoint W.carrier)) = (k+1)+1)
    (z : W.carrier.functionField) (hz : z ≠ 0) :
    lineBundleCapCycles (.ofField s) k hM (W.divisorInDegree (.ofField s) (k+1) hd z) = 0 := by
  let δ := CycleDimensionFunction.ofField s
  let w := W.inclusion ≫ s
  let hN := isRankOneSchemeModule_pullback W.inclusion hM
  obtain ⟨G,hG,hNeth,p,hp,hdom,hb,hAF⟩ := ChowPush.exists_proper_birational_AF_model w
  have he := ofField_onClosed W.inclusion s
  have hd' : (CycleDimensionFunction.ofField w).dim (genericPoint W.carrier) = k+2 := by
    rw [← he]
    exact hd.trans (by omega)
  have hh := ChowPush.principalCap_zero_of_birational_AF p hb hAF w k hd' hN z hz
  have hh' : ∃ a : degreeCycles (δ.onClosed W.inclusion) (k+1), a.val = principalCycle z ∧
      lineBundleCapCycles (δ.onClosed W.inclusion) k hN a = 0 := by
    change ∃ a : degreeCycles ((CycleDimensionFunction.ofField s).onClosed W.inclusion) (k+1), _
    rw [he]
    exact hh
  obtain ⟨a,ha,hzero⟩ := hh'
  have hrep : closedGradedPush W.inclusion δ (k+1) a = W.divisorInDegree δ (k+1) hd z :=
    Subtype.ext (congrArg (cycleExtend ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩) ha)
  rw [← hrep,lineBundleCapCycles_closedGradedPush W.inclusion δ k hM a,hzero,map_zero]

/-- The genuine first Chern action in every dimension of every separated
scheme of finite type over a field. A first Chern action on the target is
not a hypothesis; every defining rational relation is proved to vanish. -/
def separatedChowCap (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [IsSeparated s]
    (k : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    ChowGroup (.ofField s) (k+1) →+ ChowGroup (.ofField s) k :=
  ChowGroup.lift (.ofField s) (k+1) (lineBundleCapCycles (.ofField s) k hM)
    (separated_principal_relation s k hM)

@[simp] theorem separatedChowCap_mk (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [IsSeparated s]
    (k : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M) (a : degreeCycles (.ofField s) (k+1)) :
    separatedChowCap s k hM (QuotientAddGroup.mk' _ a) = lineBundleCapCycles (.ofField s) k hM a := rfl

/-- On its former domain this is the identical operator, not a parallel
construction. In particular the projective and quasi-projective realizations
are recovered without changing representatives. -/
theorem separatedChowCap_eq_affineNeighborhood (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    [IsSeparated s] (hX : HasFiniteAffineNeighborhoods X) (k : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    separatedChowCap s k hM = affineNeighborhoodChowCap hX s k hM :=
  ChowGroup.hom_ext (fun _ ↦ rfl)

theorem separatedChowCap_iso (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [IsSeparated s]
    (k : ℤ) {M N : X.Modules} (e : M ≅ N) (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) :
    separatedChowCap s k hM = separatedChowCap s k hN :=
  ChowGroup.hom_ext (fun a ↦ DFunLike.congr_fun (ChowPush.lineBundleCapCycles_iso (.ofField s) k e hM hN) a)

namespace ChowPush

theorem proper_separatedChowCap (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [IsSeparated s] (k : ℤ) {M : Y.Modules} (hM : IsRankOneSchemeModule M) :
    (properChowPush f s k).comp (separatedChowCap (f ≫ s) k (isRankOneSchemeModule_pullback f hM)) =
      (separatedChowCap s k hM).comp (properChowPush f s (k+1)) :=
  ChowGroup.hom_ext (fun a ↦ DFunLike.congr_fun (proper_lineBundleCapCycles f s k hM) a)

theorem flat_separatedChowCap (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [_root_.AlgebraicGeometry.Flat f]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] [IsSeparated s] [IsSeparated (f ≫ s)]
    {r : ℕ} (hr : FibersOfPureDimension f r) (k : ℤ) {M : Y.Modules} (hM : IsRankOneSchemeModule M) :
    (separatedChowCap (f ≫ s) (k+r) (isRankOneSchemeModule_pullback f hM)).comp
      (fieldFlatChowPull f s (f ≫ s) rfl hr (k+1) ((k+r)+1) (by omega)) =
      (fieldFlatChowPull f s (f ≫ s) rfl hr k (k+r) rfl).comp (separatedChowCap s k hM) :=
  ChowGroup.hom_ext (fun a ↦ DFunLike.congr_fun (flat_lineBundleCapCycles f s hr k hM) a)

end ChowPush
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
