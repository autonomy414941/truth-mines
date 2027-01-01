/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ExpectedZeroClosedPush
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ResidualSectionRegularity

/-! # The quotient-line induction in the expected-zero formula

The two geometric cuts are joined in the correct homogeneous degree using
the true proper-push projection formula. The argument uses equality only
in the expected dimensions, rather than incorrectly claiming that all
components of a mixed-dimensional fundamental cycle satisfy the same cut. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open Projectivization Relative ProjectiveSpace VectorSection
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem chowChernFamily_at_congr (E : X.Modules) (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] {r : ℕ} (h : HasLocalFrames E r)
    (j : ℕ) (k : ℤ) {a b : fieldChowFamily s} (eq : a (k+j)=b (k+j)) :
    chowChernFamily E s r h j a k=chowChernFamily E s r h j b k := by
  let p : ℤ := k+j
  have he : p-(j:ℤ)=k := by dsimp [p]; omega
  have hm := congrArg (chowChern E s r h j p) eq
  rw [chowChern_evaluate,chowChern_evaluate,he] at hm
  exact hm

theorem topChern_quotient_induction (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] (S : ShortComplex X.Modules)
    (hs : LocallySplit S) {n : ℕ} (hK : HasLocalFrames S.X₁ n)
    (he : HasLocalFrames S.X₂ (1+n)) (hL : HasLocalFrames S.X₃ 1) (v : Γ(S.X₂,⊤)) (k : ℤ)
    (hcut : letI := noetherianOverField s
      chowChernFamily S.X₃ s 1 hL 1 (fieldFundamentalFamily s) (k+n) =
        fieldClosedFundamentalFamily s (zeroIdeal hL (S.g.app ⊤ v)) (k+n))
    (hres : letI := noetherianOverField s
      let i := quotientZeroι S hL v
      letI := noetherianOverField (i ≫ s)
      chowChernFamily ((Scheme.Modules.pullback i).obj S.X₁) (i ≫ s) n (hK.pullback i) n
        (fieldFundamentalFamily (i ≫ s)) k =
        fieldClosedFundamentalFamily (i ≫ s) (zeroIdeal (hK.pullback i) (residualSection S hs hL v)) k) :
    letI := noetherianOverField s
    chowChernFamily S.X₂ s (1+n) he (1+n) (fieldFundamentalFamily s) k =
      fieldClosedFundamentalFamily s (zeroIdeal he v) k := by
  let := noetherianOverField s
  let i := quotientZeroι S hL v
  let := noetherianOverField (i ≫ s)
  let I := zeroIdeal (hK.pullback i) (residualSection S hs hL v)
  have hc : chowChernFamily S.X₃ s 1 hL 1 (fieldFundamentalFamily s) (k+n) =
      Graded.push i s (i ≫ s) rfl (fieldFundamentalFamily (i ≫ s)) (k+n) := by
    rw [closedPush_fundamentalFamily]
    simpa only [i,quotientZeroι,Scheme.IdealSheafData.ker_subschemeι] using hcut
  have hp := chowChernFamily_proper i S.X₁ (i ≫ s) s rfl n hK n (fieldFundamentalFamily (i ≫ s))
  have hv := congrArg (ChowPush.properChowPush i s k) hres
  rw [topChern_shortExact s S hs.shortExact hK he hL]
  change chowChernFamily S.X₁ s n hK n _ k = _
  rw [chowChernFamily_at_congr S.X₁ s hK n k hc,←hp]
  refine hv.trans ?_
  change Graded.push i s (i ≫ s) rfl (fieldClosedFundamentalFamily (i ≫ s) I) k = _
  rw [closedPush_closedFundamentalFamily]
  exact congrArg (fun J : X.IdealSheafData ↦ fieldClosedFundamentalFamily s J k)
    (residual_composite_zeroIdeal S hs hK he hL v)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
