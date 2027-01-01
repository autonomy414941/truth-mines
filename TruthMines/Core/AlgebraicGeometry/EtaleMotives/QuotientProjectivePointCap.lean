/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.QuotientProjectiveCycleCap
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeProjectiveBundleChow

/-! # The quotient hyperplane action on arbitrary integral cycle supports -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
open Relative ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem extend_square {A B C D : Scheme.{u}} [CompactSpace A] [CompactSpace B] [CompactSpace C] [CompactSpace D]
    (j : A ⟶ B) (l : B ⟶ D) (i : A ⟶ C) (m : C ⟶ D)
    [IsClosedImmersion j] [IsClosedImmersion l] [IsClosedImmersion i] [IsClosedImmersion m]
    (w : j ≫ l = i ≫ m) (c : AlgebraicCycle A ℤ) :
    cycleExtend ⟨l,l.isClosedEmbedding.injective⟩ (cycleExtend ⟨j,j.isClosedEmbedding.injective⟩ c) =
      cycleExtend ⟨m,m.isClosedEmbedding.injective⟩ (cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ c) := by
  rw [cycleExtend_comp,cycleExtend_comp]
  apply congrArg (fun z : A ↪ D ↦ cycleExtend z c)
  ext x
  exact congrArg (fun z : A ⟶ D ↦ z x) w

variable (S : ShortComplex X.Modules) (hs : S.ShortExact)
  (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (n m : ℕ) (he : HasLocalFrames S.X₂ (n+1)) (hf : HasLocalFrames S.X₃ (m+1))
local notation "π" => projection S.X₂ (n+1) he
local notation "ρ" => projection S.X₃ (m+1) hf
/-- On the flat pullback of any point cycle, intersection with the quotient
hyperplane is the difference of the two genuine Cartier actions. -/
theorem quotient_cap_point (hL : IsRankOneSchemeModule S.X₁) (x : X) (p : ℤ) :
    letI : IsProper π := ((isPolarizedBundle S.X₂ n he s).proper_flat n K π s _).1
    letI : IsProper ρ := ((isPolarizedBundle S.X₃ m hf s).proper_flat m K ρ s _).1
    letI := noetherianOverField s
    letI := noetherianOverField (π ≫ s)
    letI := noetherianOverField (ρ ≫ s)
    letI : X.IsSeparated := ⟨by rw [← terminal.comp_from s]; infer_instance⟩
    letI := hs.epi_g
    ∀ (a : degreeCycles (.ofField (π ≫ s)) (p+1)), a.val = fiberPullCycle π (pointBasisOne X x) →
    ∀ (b : degreeCycles (.ofField (π ≫ s)) p), b.val = cycleExtend ⟨map he hf S.g,(map he hf S.g).isClosedEmbedding.injective⟩
      (fiberPullCycle ρ (pointBasisOne X x)) →
    lineBundleCapCycles (.ofField (π ≫ s)) p (twist_isLine S.X₂ (n+1) he 1) a -
      lineBundleCapCycles (.ofField (π ≫ s)) p (isRankOneSchemeModule_pullback π hL) a = QuotientAddGroup.mk' _ b := by
  have : IsProper π := ((isPolarizedBundle S.X₂ n he s).proper_flat n K π s _).1
  have : IsProper ρ := ((isPolarizedBundle S.X₃ m hf s).proper_flat m K ρ s _).1
  have := noetherianOverField s
  have := noetherianOverField (π ≫ s)
  have := noetherianOverField (ρ ≫ s)
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from s]; infer_instance⟩
  have := hs.epi_g
  intro a ha b hb
  let W := pointClosure X x
  let i := W.inclusion
  let σ := i ≫ s
  let T := S.map (Scheme.Modules.pullback i)
  have ht : T.ShortExact := (LocallySplit.pullback i (locallySplit_of_shortExact hs he hf)).shortExact
  have := ht.epi_g
  let gE := HasLocalFrames.pullback i he
  let gF := HasLocalFrames.pullback i hf
  let μ := projection T.X₂ (n+1) gE
  let ν := projection T.X₃ (m+1) gF
  let l := ChangeBase.map i S.X₂ (n+1) he
  let l' := ChangeBase.map i S.X₃ (m+1) hf
  let j := map gE gF T.g
  let sq := ChangeBase.cartesian i S.X₂ (n+1) he
  let sq' := ChangeBase.cartesian i S.X₃ (m+1) hf
  have : IsClosedImmersion l := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip inferInstance
  have : IsClosedImmersion l' := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq'.flip inferInstance
  have := noetherian_of_immersion i
  have := noetherian_of_immersion l
  have := noetherian_of_immersion l'
  have : W.carrier.IsSeparated := ⟨by rw [← terminal.comp_from i]; infer_instance⟩
  have : IsProper μ := ((isPolarizedBundle T.X₂ n gE σ).proper_flat n K μ σ _).1
  have : Flat μ := ((isPolarizedBundle T.X₂ n gE σ).proper_flat n K μ σ _).2
  have : IsProper ν := ((isPolarizedBundle T.X₃ m gF σ).proper_flat m K ν σ _).1
  have : Flat ν := ((isPolarizedBundle T.X₃ m gF σ).proper_flat m K ν σ _).2
  have : _root_.AlgebraicGeometry.IsNoetherian (projectivization T.X₂ (n+1) gE) := noetherianOverField (μ ≫ σ)
  have : _root_.AlgebraicGeometry.IsNoetherian (projectivization T.X₃ (m+1) gF) := noetherianOverField (ν ≫ σ)
  have : IsProper (projection ((Scheme.Modules.pullback i).obj S.X₂) (n+1) (HasLocalFrames.pullback i he)) := inferInstanceAs (IsProper μ)
  have : IsProper (projection ((Scheme.Modules.pullback i).obj S.X₃) (m+1) (HasLocalFrames.pullback i hf)) := inferInstanceAs (IsProper ν)
  have : Flat (projection ((Scheme.Modules.pullback i).obj S.X₂) (n+1) (HasLocalFrames.pullback i he)) := inferInstanceAs (Flat μ)
  have : Flat (projection ((Scheme.Modules.pullback i).obj S.X₃) (m+1) (HasLocalFrames.pullback i hf)) := inferInstanceAs (Flat ν)
  let L := isRankOneSchemeModule_pullback i hL
  let δ := CycleDimensionFunction.ofField (π ≫ s)
  have ed : δ.onClosed l = .ofField (μ ≫ σ) := by
    rw [ofField_onClosed]; apply ofField_congr; exact sq.w_assoc s
  have hpt : cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ (fundamentalCycle W.carrier) = pointBasisOne X x := by
    rw [fundamentalCycle_eq_pointBasisOne,cycleExtend_pointBasisOne]
    exact congrArg (pointBasisOne X) (pointClosure_generic x)
  refine lift_closed_cap_difference l δ p _ _ (twist_isLine T.X₂ (n+1) gE 1)
    (isRankOneSchemeModule_pullback μ L) (ChangeBase.positiveTwistIso i S.X₂ (n+1) he)
    ((ChartPath.pathIso l π μ i sq.w).app S.X₁) (fundamentalCycle _)
    (cycleExtend ⟨j,j.isClosedEmbedding.injective⟩ (fundamentalCycle _)) ?_ a b ?_ ?_
  · rw [ed]
    exact quotient_cap_fundamental T ht gE gF L (μ ≫ σ) p
  · rw [ha,← hpt,fiberPullCycle_closed_square sq,fiberPullCycle_fundamental]
  · rw [hb,← hpt,fiberPullCycle_closed_square sq',fiberPullCycle_fundamental]
    exact (extend_square j l l' (map he hf S.g) (changeBase_comm i he hf S.g) _).symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
