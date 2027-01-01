/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PointCycleExpansion
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldChowLocalization

/-! # Degree-forgetting realization of rational equivalences -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Set
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {K : Type u} [Field K]

/-- The subgroup of underlying cycles represented by rational equivalences
in degree `k`. This changes no relation, only forgets the degree witness. -/
def relationCycles {T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian T] (δ : CycleDimensionFunction T)
    (k : ℤ) : AddSubgroup (AlgebraicCycle T ℤ) := (rationalEquivalences δ k).map (degreeCycles δ k).subtype

theorem mem_relationCycles_iff {T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian T] (δ : CycleDimensionFunction T)
    (k : ℤ) (c : degreeCycles δ k) : c.val ∈ relationCycles δ k ↔ c ∈ rationalEquivalences δ k := by
  constructor
  · rintro ⟨d,hd,he⟩
    exact (Subtype.ext he : d = c) ▸ hd
  · exact fun h ↦ ⟨c,h,rfl⟩

/-- Closed pushforward carries the underlying genuine relations, whenever
the two supplied dimension functions agree along the immersion. -/
theorem relationCycles_closed {U T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian U] [_root_.AlgebraicGeometry.IsNoetherian T]
    (i : U ⟶ T) [IsClosedImmersion i] (δU : CycleDimensionFunction U) (δT : CycleDimensionFunction T)
    (k : ℤ) (hi : δT.onClosed i = δU) (a : AlgebraicCycle U ℤ) (ha : a ∈ relationCycles δU k) :
    cycleExtend (X := U) (Y := T) ⟨i,i.isClosedEmbedding.injective⟩ a ∈ relationCycles δT k := by
  subst δU
  obtain ⟨d,hd,rfl⟩ := ha
  exact ⟨closedGradedPush i δT k d,closedGradedPush_preserves i δT k hd,rfl⟩

theorem ofField_congr {T : Scheme.{u}} {a b : T ⟶ Spec (.of K)} [LocallyOfFiniteType a]
    [LocallyOfFiniteType b] (e : a = b) : CycleDimensionFunction.ofField a = CycleDimensionFunction.ofField b := by
  subst b
  rfl

def IntegralSubscheme.whole (T : Scheme.{u}) [IsIntegral T] : IntegralSubscheme T where
  carrier := T
  inclusion := 𝟙 _


end TruthMines.Core.AlgebraicGeometry.EtaleMotives
