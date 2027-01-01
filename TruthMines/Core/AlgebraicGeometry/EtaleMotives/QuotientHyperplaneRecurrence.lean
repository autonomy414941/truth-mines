/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.QuotientProjectivePointCap
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSheafChowChern

/-! # The projective quotient hyperplane recurrence on integral Chow groups

For a line kernel, push after pull through the quotient projectivization is
the positive hyperplane operator minus the first Chern operator of the kernel
line applied on the base. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
open Relative ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
  (S : ShortComplex X.Modules) (hs : S.ShortExact)
  (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (n : ℕ) (he : HasLocalFrames S.X₂ (n+1+1)) (hf : HasLocalFrames S.X₃ (n+1))
local notation "π" => projection S.X₂ (n+1+1) he
local notation "ρ" => projection S.X₃ (n+1) hf
local notation "H" => isPolarizedBundle S.X₂ (n+1) he s
local notation "G" => isPolarizedBundle S.X₃ n hf s
local notation "hπ" => polarized_pureDimension (n+1) K π s _ H
local notation "hρ" => polarized_pureDimension n K ρ s _ G
variable [X.IsSeparated] [_root_.AlgebraicGeometry.IsNoetherian X]
  [IsProper (projection S.X₂ (n+1+1) he)] [Flat (projection S.X₂ (n+1+1) he)]
  [IsProper (projection S.X₃ (n+1) hf)] [Flat (projection S.X₃ (n+1) hf)]
  [_root_.AlgebraicGeometry.IsNoetherian (projectivization S.X₂ (n+1+1) he)]
  [_root_.AlgebraicGeometry.IsNoetherian (projectivization S.X₃ (n+1) hf)] [Epi S.g]
local notation "jQ" => map he hf S.g
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hs in
private theorem quotient_cap_chow (hL : IsRankOneSchemeModule S.X₁) (q p : ℤ) (e : p=q+n)
    (a : ChowGroup (.ofField s) q) :
    let E := fieldFlatChowPull π s (π ≫ s) rfl hπ q (p+1) (by push_cast; omega)
    let F := fieldFlatChowPull ρ s (ρ ≫ s) rfl hρ q p e
    separatedChowCap (π ≫ s) p (twist_isLine S.X₂ (n+1+1) he 1) (E a) -
      separatedChowCap (π ≫ s) p (isRankOneSchemeModule_pullback π hL) (E a) =
      ChowPush.properChowPushOver jQ (π ≫ s) (ρ ≫ s) (map_over_assoc he hf S.g s) p (F a) := by
  let δ := CycleDimensionFunction.ofField (π ≫ s)
  let ε := CycleDimensionFunction.ofField (ρ ≫ s)
  let u := twist_isLine S.X₂ (n+1+1) he 1
  let v := isRankOneSchemeModule_pullback π hL
  let A := fiberPullGradedCompatible π s (π ≫ s) rfl hπ q (p+1) (by push_cast; omega)
  let B := fiberPullGradedCompatible ρ s (ρ ≫ s) rfl hρ q p e
  let D := ChowPush.gradedPush jQ ε δ p
  have eq : ((lineBundleCapCycles δ p u - lineBundleCapCycles δ p v).comp A) =
      ((QuotientAddGroup.mk' _).comp D).comp B := by
    apply degreeHom_ext_on_points
    intro x hx
    let c : degreeCycles (.ofField s) q := ⟨pointBasisOne X x,pointBasisOne_mem_degree _ _ _ hx⟩
    apply quotient_cap_point S hs s (n+1) n he hf hL x p (A c) rfl (D (B c))
    have ed : ε.dim = δ.dim ∘ jQ := by
      change (CycleDimensionFunction.ofField (ρ ≫ s)).dim = _
      rw [← ofField_congr (map_over_assoc he hf S.g s), ← ofField_onClosed jQ (π ≫ s)]
      rfl
    change AlgebraicCycle.map jQ ε.dim δ.dim (B c).val = _
    rw [ed]
    exact closedCyclePush_eq_extend jQ δ.dim _
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  exact DFunLike.congr_fun eq c

include hs in
/-- For an arbitrary integral Chow class of any degree, cutting the
projective pullback by a kernel hyperplane is closed push after quotient
pull. The motion of a nontrivial kernel contributes its first Chow class. -/
theorem quotient_hyperplane_recurrence (hL : IsRankOneSchemeModule S.X₁) (a : Graded.Family s) :
    Graded.cap (π ≫ s) (twist_isLine S.X₂ (n+1+1) he 1) (Graded.pull π s (π ≫ s) rfl hπ a) -
      Graded.pull π s (π ≫ s) rfl hπ (Graded.cap s hL a) =
      Graded.push jQ (π ≫ s) (ρ ≫ s) (map_over_assoc he hf S.g s) (Graded.pull ρ s (ρ ≫ s) rfl hρ a) := by
  rw [← Graded.pull_cap π s (π ≫ s) rfl hπ hL a]
  funext p
  let q := p-(n : ℤ)
  change separatedChowCap (π ≫ s) p _ (Graded.pull π s (π ≫ s) rfl hπ a (p+1)) -
      separatedChowCap (π ≫ s) p _ (Graded.pull π s (π ≫ s) rfl hπ a (p+1)) =
    ChowPush.properChowPushOver jQ (π ≫ s) (ρ ≫ s) (map_over_assoc he hf S.g s) p (Graded.pull ρ s (ρ ≫ s) rfl hρ a p)
  have e : p=q+n := by dsimp [q]; omega
  rw [Graded.pull_apply π s (π ≫ s) rfl hπ (p+1) q (by push_cast; omega),
    Graded.pull_apply ρ s (ρ ≫ s) rfl hρ p q e]
  exact quotient_cap_chow S hs s n he hf hL q p e (a q)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
