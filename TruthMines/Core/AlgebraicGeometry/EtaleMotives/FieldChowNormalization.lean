/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldChowLocalization
public import Mathlib.Algebra.Group.Finsupp

/-! # Chow groups of a point
The degree-zero group on the spectrum of a field identifies with its integer
multiplicity. All other degrees vanish.
-/

@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open Algebra Cardinal

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable (K : Type u) [Field K]

set_option backward.isDefEq.respectTransparency.types false in
/-- The intrinsic dimension of the sole point of a field spectrum is zero. -/
theorem point_dim (x : Spec (.of K)) :
    (CycleDimensionFunction.ofField (𝟙 (Spec (.of K)))).dim x = 0 := by
  change ((pointTranscendenceDegree _ x).toNat : ℤ) = 0
  have h := pointTranscendenceDegree_affine (.of K) (𝟙 (CommRingCat.of K)) x
  rw [Spec.map_id] at h
  rw [h]
  have : trdeg K x.asIdeal.ResidueField = 0 := by
    rw [← (Ideal.algEquivResidueFieldOfField x.asIdeal).trdeg_eq]
    exact trdeg_eq_zero
  simp [this]

theorem point_degreeCycles_top :
    degreeCycles (CycleDimensionFunction.ofField (𝟙 (Spec (.of K)))) 0 = ⊤ := by
  apply top_unique
  intro c _
  exact fun x _ => point_dim K x

theorem point_relations_bot :
    rationalEquivalences (CycleDimensionFunction.ofField (𝟙 (Spec (.of K)))) 0 = ⊥ := by
  apply bot_unique
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨W,d,f,hf,e⟩
  rw [point_dim] at d
  omega

/-- The degree-zero Chow group of the base point is ℤ, canonically via the
multiplicity of its sole point. -/
def chowPointEquivInt :
    ChowGroup (CycleDimensionFunction.ofField (𝟙 (Spec (.of K)))) 0 ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq (point_relations_bot K)).trans <|
    QuotientAddGroup.quotientBot.trans <|
    (AddEquiv.addSubgroupCongr (point_degreeCycles_top K)).trans <|
    AddSubgroup.topEquiv.trans <|
    (cycleFiniteEquiv (Spec (.of K))).trans <| Finsupp.uniqueAddEquiv default

/-- Off degree zero the field point has no cycles, hence no Chow classes. -/
theorem chowPoint_subsingleton {k : ℤ} (hk : k ≠ 0) :
    Subsingleton (ChowGroup (CycleDimensionFunction.ofField (𝟙 (Spec (.of K)))) k) := by
  have hs : Subsingleton (degreeCycles (CycleDimensionFunction.ofField (𝟙 (Spec (.of K)))) k) :=
    ⟨fun c d => by
      suffices hv : ∀ a : degreeCycles (CycleDimensionFunction.ofField (𝟙 (Spec (.of K)))) k,
          a = 0 by rw [hv c, hv d]
      intro a
      apply Subtype.ext
      ext x
      by_contra hn
      exact hk (((mem_degreeCycles _ _ _).1 a.property x hn).symm.trans (point_dim K x))⟩
  constructor
  intro a b
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ b
  exact congrArg (QuotientAddGroup.mk' _) (hs.elim a b)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
