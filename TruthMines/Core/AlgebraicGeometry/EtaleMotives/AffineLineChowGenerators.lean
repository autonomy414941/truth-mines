/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPullImage
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineVerticalCycle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineHorizontalDivisor

/-! # Horizontal Chow generators on the relative affine line
A rational function on the true polynomial generic fibre removes one
horizontal prime with multiplicity one. Its vertical residual cycle comes
from the base, including over nonnormal integral bases.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {k : Type u} [Field k] (n : Type u) [Unique n] {X : Scheme.{u}} [IsIntegral X]
variable (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [_root_.AlgebraicGeometry.IsNoetherian X]

theorem affineLine_pureOne (S : Scheme.{u}) : FibersOfPureDimension (𝔸(n; S) ↘ S) 1 := by
  simpa only [Nat.card_unique] using affineBundle_pureDimension n S

/-- Every horizontal point over an integral base represents a genuine flat
inverse image in its Chow group, not merely a relation on its generic fibre. -/
theorem affineLine_horizontal_represented
    [_root_.AlgebraicGeometry.IsNoetherian 𝔸(n; X)] (p : ℤ) (t : 𝔸(n; X))
    (ht : (𝔸(n; X) ↘ X) t = genericPoint X)
    (hd : (CycleDimensionFunction.ofField ((𝔸(n; X) ↘ X) ≫ f)).dim t = p+1) :
    pointBasisOne 𝔸(n; X) t ∈ pullImageCycles (𝔸(n; X) ↘ X) f p (p+1) := by
  classical
  let A := 𝔸(n; X)
  let j := 𝔸(n; X) ↘ X
  let δ := CycleDimensionFunction.ofField f
  let Δ := CycleDimensionFunction.ofField (j ≫ f)
  let H := pullImageCycles j f p (p+1)
  have hη (T : Scheme.{u}) [IsIntegral T] : genericPoint T ∈ genericPoints T := by
    simp [genericPoints_eq_singleton]
  have hp := affineLine_pureOne n X
  by_cases hg : t = genericPoint A
  · subst t
    have hD := pureFieldDimension_flat_integral j f hp ⟨genericPoint A,hη A⟩
    change Δ.dim (genericPoint A) = (genericFieldDimension f + 1 : ℕ) at hD
    change Δ.dim (genericPoint A) = p+1 at hd
    have hgX : δ.dim (genericPoint X) = p := by
      have hnon : 0 ≤ δ.dim (genericPoint X) := Int.natCast_nonneg _
      have hh : (genericFieldDimension f : ℤ) = δ.dim (genericPoint X) := Int.toNat_of_nonneg hnon
      push_cast at hD
      omega
    have hf := fiberPullCycle_fundamental j
    rw [fundamentalCycle_eq_pointBasisOne,fundamentalCycle_eq_pointBasisOne] at hf
    rw [← hf]
    exact fiberPull_mem_image j f p (p+1) ⟨_,pointBasisOne_mem_degree δ p _ hgX⟩
  · obtain ⟨q,hq,hqhor⟩ := affineLine_horizontal_divisor (n := n) (X := X) t ht hg
    have hqt : principalCycle q t = 1 := by simpa using hqhor t ht
    have ho : A.ord q t ≠ 0 := by change principalCycle q t ≠ 0; omega
    have hgen : Δ.dim (genericPoint A) = (p+1)+1 := (dimension_order_support Δ q ho).trans (congrArg (· + 1) hd)
    let B := pointBasisOne A t - principalCycle q
    have hB : B ∈ H := by
      apply cycle_mem_of_pointBasisOne
      intro z hz
      have hzv : j z ≠ genericPoint X := by
        intro hh
        apply hz
        change pointBasisOne A t z - principalCycle q z = 0
        rw [pointBasisOne_apply,hqhor z hh]
        by_cases he : t = z <;> simp [he,eq_comm]
      have hzt : t ≠ z := by rintro rfl; exact hzv ht
      have hqz : A.ord q z ≠ 0 := by
        intro hh
        apply hz
        change pointBasisOne A t z - principalCycle q z = 0
        rw [pointBasisOne_apply,if_neg hzt]
        change 0 - A.ord q z = 0
        simp [hh]
      have hcod : coheight z = 1 := by
        by_contra hne
        exact hqz (A.ord_eq_zero_of_coheight_neq_one hne q)
      have hs := affineLine_vertical_full_fiber n f z hzv hcod
      let y := j z
      have hm := fieldDimension_at_fiber_component j f hp y ⟨genericPoint (j.fiber y),hη _⟩
      have hm' : Δ.dim z = δ.dim y + 1 := (congrArg Δ.dim hs).trans hm
      have hdz := dimension_order_support Δ q hqz
      change Δ.dim (genericPoint A) = Δ.dim z + 1 at hdz
      have hy : δ.dim y = p := by omega
      have hb := fiberPullCycle_point_of_integral j y
      have he : fiberPullCycle j (pointBasisOne X y) = pointBasisOne A z :=
        hb.trans (congrArg (pointBasisOne A) hs.symm)
      rw [← he]
      exact fiberPull_mem_image j f p _ ⟨_,pointBasisOne_mem_degree δ p _ hy⟩
    have hR : principalCycle q ∈ H := relation_mem_pullImage j f p _ (principalCycle_mem_relation Δ _ hgen q hq)
    simpa [B] using H.add_mem hB hR

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
