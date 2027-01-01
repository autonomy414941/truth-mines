/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSubbundleChart
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSegreMoments
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorZeroSelfIntersection
/-! # Direct image by an arbitrary linear subbundle on integral Chow groups

Stacks 0FAA, over a field. Our quotient convention V(E)=Spec Sym(E)
parametrizes the dual of E, so the kernel K contributes c_top(K∨). -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
@[expose] public noncomputable section
open Projectivization Relative ProjectiveSpace
universe u
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def augmentSequence (S : ShortComplex X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk (S.f ≫ (biprod.inl : S.X₂ ⟶ augmented S.X₂)) (biprod.map S.g (𝟙 _) : augmented S.X₂ ⟶ augmented S.X₃)
    (by rw [Category.assoc,biprod.inl_map,←Category.assoc,S.zero,zero_comp])

private theorem augmentSequence_exact (S : ShortComplex X.Modules) (hs : S.ShortExact) : (augmentSequence S).ShortExact := by
  have := hs.mono_f
  have := hs.epi_g
  have hf : Mono (augmentSequence S).f := by
    dsimp [augmentSequence]; infer_instance
  have hg : Epi (augmentSequence S).g := by
    dsimp [augmentSequence]; infer_instance
  refine { mono_f := hf, epi_g := hg, exact := ?_ }
  apply ShortComplex.exact_of_f_is_kernel
  apply KernelFork.IsLimit.ofι'
  intro A a ha
  have hz := congrArg (fun z ↦ z ≫ (biprod.fst : augmented S.X₃ ⟶ S.X₃)) ha
  have hw := congrArg (fun z ↦ z ≫ (biprod.snd : augmented S.X₃ ⟶ _)) ha
  change (a ≫ biprod.map S.g (𝟙 _)) ≫ biprod.fst = 0 ≫ _ at hz
  change (a ≫ biprod.map S.g (𝟙 _)) ≫ biprod.snd = 0 ≫ _ at hw
  rw [Category.assoc,biprod.map_fst,←Category.assoc,zero_comp] at hz
  rw [Category.assoc,biprod.map_snd,Category.comp_id,zero_comp] at hw
  refine ⟨hs.exact.lift (a ≫ biprod.fst) hz,?_⟩
  change _ ≫ S.f ≫ biprod.inl = a
  rw [←Category.assoc,hs.exact.lift_f]
  apply biprod.hom_ext
  · rw [Category.assoc,biprod.inl_fst,Category.comp_id]
  · rw [Category.assoc,biprod.inl_snd,comp_zero,hw]
variable {K : Type u} [Field K]

/-- Stacks 42.44.2, in the quotient convention. For an arbitrary short exact
sequence of constant-rank bundles, embedding the affine total space of the
quotient has, on all flat cylinders, the signed top Chern class of the kernel.
No splitting, regularity, smoothness, dimension-purity, or reducedness
hypothesis on the base is needed. -/
theorem affineQuotient_push (S : ShortComplex X.Modules) (hs : S.ShortExact)
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (b k : ℕ) (hk : HasLocalFrames S.X₁ k) (he : HasLocalFrames S.X₂ (b+k)) (hf : HasLocalFrames S.X₃ b)
    (a : fieldChowFamily s) :
    letI := hs.epi_g
    letI := noetherianOverField s
    letI := noetherianOverField (projection S.X₂ (b+k) he ≫ s)
    letI := noetherianOverField (projection S.X₃ b hf ≫ s)
    Graded.push (affineQuotient he hf S.g) (projection S.X₂ (b+k) he ≫ s) (projection S.X₃ b hf ≫ s)
        (affineQuotient_over_assoc he hf S.g s) (Graded.pull (projection S.X₃ b hf) s _ rfl (pureFibers S.X₃ b hf) a) =
      ((-1:ℤ)^k) • Graded.pull (projection S.X₂ (b+k) he) s _ rfl (pureFibers S.X₂ (b+k) he)
        (chowChernFamily S.X₁ s k hk k a) := by
  have := hs.epi_g
  have : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
  let := noetherianOverField s
  let E := S.X₂
  let F := S.X₃
  let T := augmentSequence S
  have hT := augmentSequence_exact S hs
  have := hT.epi_g
  let hE := augmented_hasLocalFrames E (b+k) he
  let hF := augmented_hasLocalFrames F b hf
  let π := completionProjection E (b+k) he
  let ρ := completionProjection F b hf
  let u := projection E (b+k) he
  let v := projection F b hf
  let o := affineEmbedding E (b+k) he
  let t := affineEmbedding F b hf
  let j := Projectivization.Quotient.map hE hF (augmentedMap S.g)
  let i := affineQuotient he hf S.g
  let HE := isPolarizedBundle (augmented E) (b+k) hE s
  let HF := isPolarizedBundle (augmented F) b hF s
  have : IsProper π := (HE.proper_flat _ _ _ _ _).1
  have : Flat π := (HE.proper_flat _ _ _ _ _).2
  have : IsProper ρ := (HF.proper_flat _ _ _ _ _).1
  have : Flat ρ := (HF.proper_flat _ _ _ _ _).2
  let := noetherianOverField (π ≫ s)
  let := noetherianOverField (ρ ≫ s)
  let := noetherianOverField (u ≫ s)
  let := noetherianOverField (v ≫ s)
  let hL := HE.rankOne (b+k) K π s _
  let rE := polarized_pureDimension (b+k) K π s _ HE
  let rF := polarized_pureDimension b K ρ s _ HF
  let eo : o ≫ π ≫ s=u ≫ s := (Category.assoc ..).symm.trans (affineEmbedding_over E (b+k) he =≫ s)
  let et : t ≫ ρ ≫ s=v ≫ s := (Category.assoc ..).symm.trans (affineEmbedding_over F b hf =≫ s)
  let ej : j ≫ π ≫ s=ρ ≫ s := Projectivization.Quotient.map_over_assoc hE hF (augmentedMap S.g) s
  let ei : i ≫ u ≫ s=v ≫ s := affineQuotient_over_assoc he hf S.g s
  let CE := Graded.cap (π ≫ s) hL
  let FE := Graded.pull π s (π ≫ s) rfl rE
  let FF := Graded.pull ρ s (ρ ≫ s) rfl rF
  let RE := Graded.restrict o (π ≫ s) (u ≫ s) eo
  let RF := Graded.restrict t (ρ ≫ s) (v ≫ s) et
  let L := Graded.push j (π ≫ s) (ρ ≫ s) ej
  let l := Graded.push i (u ≫ s) (v ≫ s) ei
  let c (n : ℕ) := chowChernFamily S.X₁ s k hk n a
  have pr : L (FF a) = ChernPolynomial.evaluate CE FE k c :=
    projectiveQuotientPush_of_exact s T hT b k hk hE hF a
  have sq : l (RF (FF a)) = RE (L (FF a)) :=
    Graded.proper_flat_square (affineQuotient_cartesian he hf S.g) (π ≫ s) (u ≫ s) eo (ρ ≫ s) ej (v ≫ s) ei et
      (pureDimension_openOverField o (π ≫ s)) (pureDimension_openOverField t (ρ ≫ s)) (FF a)
  let D := Graded.cap (u ≫ s) (isRankOneSchemeModule_pullback o hL)
  have compat : Semiconj RE CE D := fun z ↦
    (Graded.pull_cap o (π ≫ s) (u ≫ s) eo (pureDimension_openOverField o (π ≫ s)) hL z).symm
  have killed : 0<k → ∀ z, RE (CE (FE z)) = 0 := by
    intro hp
    cases k with
    | zero => omega
    | succ n => exact affineEmbedding_restrict_hyperplane_column E s (b+n) he
  change l (Graded.pull v s (v ≫ s) rfl (pureFibers F b hf) a) = _
  calc
    _ = l (RF (FF a)) := congrArg l (restrict_chow_bundle_pull t ρ v (affineEmbedding_over F b hf) s rF (pureFibers F b hf) a).symm
    _ = RE (L (FF a)) := sq
    _ = RE (ChernPolynomial.evaluate CE FE k c) := congrArg RE pr
    _ = ((-1:ℤ)^k) • RE (FE (c k)) := restrict_chern_polynomial CE FE RE D compat k c killed
    _ = _ := congrArg (((-1:ℤ)^k) • ·) (restrict_chow_bundle_pull o π u (affineEmbedding_over E (b+k) he) s rE (pureFibers E (b+k) he) (c k))

/-- The subbundle formula in CH_(p+b)(V(E)), on an arbitrary individual
class in CH_p(X). The pullback on the right is taken from degree p-k. -/
theorem affineQuotient_push_chow (S : ShortComplex X.Modules) (hs : S.ShortExact)
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
    (b k : ℕ) (hk : HasLocalFrames S.X₁ k) (he : HasLocalFrames S.X₂ (b+k)) (hf : HasLocalFrames S.X₃ b)
    (p : ℤ) (a : fieldChow s p) :
    letI := hs.epi_g
    letI := noetherianOverField s
    letI := noetherianOverField (projection S.X₂ (b+k) he ≫ s)
    letI := noetherianOverField (projection S.X₃ b hf ≫ s)
    ChowPush.properChowPushOver (affineQuotient he hf S.g) (projection S.X₂ (b+k) he ≫ s) (projection S.X₃ b hf ≫ s)
      (affineQuotient_over_assoc he hf S.g s) (p+b)
      (fieldFlatChowPull (projection S.X₃ b hf) s _ rfl (pureFibers S.X₃ b hf) p (p+b) rfl a) =
      ((-1:ℤ)^k) • fieldFlatChowPull (projection S.X₂ (b+k) he) s _ rfl (pureFibers S.X₂ (b+k) he)
        (p-k) (p+b) (by push_cast; omega) (chowChern S.X₁ s k hk k p a) := by
  let := hs.epi_g
  let := noetherianOverField s
  let := noetherianOverField (projection S.X₂ (b+k) he ≫ s)
  let := noetherianOverField (projection S.X₃ b hf ≫ s)
  have h := congrFun (affineQuotient_push S hs s b k hk he hf (Graded.single s p a)) (p+b)
  change ChowPush.properChowPushOver (affineQuotient he hf S.g) (projection S.X₂ (b+k) he ≫ s) (projection S.X₃ b hf ≫ s)
    (affineQuotient_over_assoc he hf S.g s) (p+b)
    (Graded.pull _ s _ rfl (pureFibers S.X₃ b hf) (Graded.single s p a) (p+b)) =
      ((-1:ℤ)^k) • (Graded.pull _ s _ rfl (pureFibers S.X₂ (b+k) he)
        (chowChernFamily S.X₁ s k hk k (Graded.single s p a))) (p+b) at h
  rw [Graded.pull_apply _ _ _ _ _ (p+b) p rfl,Graded.pull_apply _ _ _ _ _ (p+b) (p-k) (by push_cast; omega)] at h
  have single : Graded.single s p a p = a := Pi.single_eq_same p a
  rw [single] at h
  exact h

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
