/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorBundleOpenChart
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorBundleComplementMoments
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpaceCharts
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeProjectiveBundleChow

/-! # Homotopy invariance of Chow groups under arbitrary vector bundles

Stacks Project, Lemma 42.36.3 (Tag 02TY), over a separated finite-type
scheme over a field. For the *actual* abelian cone V(E) of a rank r locally
free module the flat pullback on integral Chow groups is an isomorphism.
There is no smoothness, reducedness, characteristic, or global-frame
hypothesis; the rank includes zero and the cycle dimension is any integer. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (E : X.Modules) (n : ℕ)
  (he : HasLocalFrames E (n+1)) (s : X ⟶ Spec (.of k)) [IsSeparated s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Relative

theorem infinity_polarized :
    let M := twist (augmented E) ((n+1)+1) (augmented_hasLocalFrames E (n+1) he) 1
    IsPolarizedBundle n k (infinity E (n+1) he ≫ completionProjection E (n+1) he) s
      ((Scheme.Modules.pullback (infinity E (n+1) he)).obj M) := by
  have : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
  dsimp only
  rw [infinity_over]
  let M := twist (augmented E) ((n+1)+1) (augmented_hasLocalFrames E (n+1) he) 1
  apply isPolarizedBundle_of_chartTwist
  intro U
  let i := infinity E (n+1) he
  let b := chartIn E (n+1) he U
  let b' := completionChart E (n+1) he U
  let c := cutOn E (n+1) U
  let f := linearGraded (cutLinear E U.val.val)
  let hf := ProjectiveSpace.quotient_irrelevant f (linearGraded_surjective _ (cutLinear_surjective E U.val.val))
  have := isIso_mapPullback_fromSymmetric Γ(X,U.val.val) Γ(augmented E,U.val.val) f hf 1
  exact (Scheme.Modules.pullbackComp b i).app M ≪≫
    (Scheme.Modules.pullbackCongr (chart_infinity E (n+1) he U)).app M ≪≫
    ((Scheme.Modules.pullbackComp c b').app M).symm ≪≫
    (Scheme.Modules.pullback c).mapIso
      (twistOnChart (augmented E) ((n+1)+1) (augmented_hasLocalFrames E (n+1) he) 1 (augmentOpen E (n+1) U)) ≪≫
    asIso (ProjTwist.mapPullback f hf 1)

private theorem family_injective_of_complement
    {D V T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian D]
    [_root_.AlgebraicGeometry.IsNoetherian V] [_root_.AlgebraicGeometry.IsNoetherian T]
    (i : D ⟶ T) [IsClosedImmersion i] (j : V ⟶ T) [IsOpenImmersion j]
    (hc : Set.range i = (Set.range j)ᶜ) (π : T ⟶ X) [IsProper π] [Flat π] [Flat (i ≫ π)]
    [LocallyOfFiniteType s] {M : T.Modules} (hM : IsRankOneSchemeModule M)
    (hT : IsPolarizedBundle (n+1) k π s M)
    (hD : IsPolarizedBundle n k (i ≫ π) s ((Scheme.Modules.pullback i).obj M))
    (rT : FibersOfPureDimension π (n+1)) (rD : FibersOfPureDimension (i ≫ π) n)
    (q : V ⟶ X) [Flat q] [QuasiCompact q] [LocallyOfFiniteType q] (e : j ≫ π = q)
    (rq : FibersOfPureDimension q (n+1)) : Function.Injective (Graded.pull q s (q ≫ s) rfl rq) := by
  subst q
  intro a b hab
  let t := (j ≫ π) ≫ s
  let et := (Category.assoc j π s).symm
  apply complement_pull_injective n i j hc π s hM hT hD rT rD t et
  change Graded.pull j (π ≫ s) t et _ (Graded.pull π s (π ≫ s) rfl rT a) =
    Graded.pull j (π ≫ s) t et _ (Graded.pull π s (π ≫ s) rfl rT b)
  rw [Graded.pull_comp,Graded.pull_comp]
  exact hab

omit [IsSeparated s] in
private theorem pointwise_injective_of_family {V : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
    [_root_.AlgebraicGeometry.IsNoetherian V] (f : V ⟶ X) [Flat f] [QuasiCompact f] [LocallyOfFiniteType f]
    [LocallyOfFiniteType s] {d : ℕ} (r : FibersOfPureDimension f d)
    (H : Function.Injective (Graded.pull f s (f ≫ s) rfl r)) (p : ℤ) :
    Function.Injective (chowFlatPull f s r p) := by
  intro a b hab
  let A := Graded.single s p a
  let B := Graded.single s p b
  have eq : A = B := by
    apply H
    funext t
    by_cases ht : t = p+d
    · subst t
      rw [Graded.pull_apply _ _ _ _ r _ p rfl,Graded.pull_apply _ _ _ _ r _ p rfl]
      have hg : fieldFlatChowPull f s (f ≫ s) rfl r p (p+d) rfl = chowFlatPull f s r p := by
        apply AddMonoidHom.ext
        intro v
        obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ v
        rfl
      simpa only [A,B,Graded.single,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.single_eq_same,hg] using hab
    · have hq : t-(d:ℤ) ≠ p := by omega
      change fieldFlatChowPull f s (f ≫ s) rfl r (t-d) t _ (Pi.single p a (t-d)) =
        fieldFlatChowPull f s (f ≫ s) rfl r (t-d) t _ (Pi.single p b (t-d))
      simp only [Pi.single_eq_of_ne hq,map_zero]
  simpa only [A,B,Graded.single,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.single_eq_same] using congrFun eq p

variable (d : ℕ) (h : HasLocalFrames E d) [LocallyOfFiniteType s] [QuasiCompact s]

/-- Stacks 02TY: the native flat pullback for V(E) really is invertible
in every integer dimension, over arbitrary fields and for every rank. -/
theorem flatPull_bijective (p : ℤ) :
    letI := noetherianOverField s
    letI := noetherianOverField (projection E d h ≫ s)
    Function.Bijective (chowFlatPull (projection E d h) s (pureFibers E d h) p) := by
  let := noetherianOverField s
  let := noetherianOverField (projection E d h ≫ s)
  refine ⟨pointwise_injective_of_family s _ _ ?_ p,flatPull_surjective E d h s p⟩
  cases d with
  | zero => exact (Graded.pull_iso_bijective (projection E 0 h) s _ rfl).1
  | succ n =>
    let i := infinity E (n+1) h
    let j := affineEmbedding E (n+1) h
    let π := completionProjection E (n+1) h
    let v := augmented_hasLocalFrames E (n+1) h
    let M := twist (augmented E) ((n+1)+1) v 1
    have hT : IsPolarizedBundle (n+1) k π s M := isPolarizedBundle (augmented E) (n+1) v s
    have hD := infinity_polarized E n h s
    have : IsProper π := (hT.proper_flat _ _ _ _ _).1
    have : Flat π := (hT.proper_flat _ _ _ _ _).2
    have : Flat (i ≫ π) := (hD.proper_flat _ _ _ _ _).2
    let := noetherianOverField (π ≫ s)
    let := noetherianOverField ((i ≫ π) ≫ s)
    exact family_injective_of_complement n s i j (infinity_complement E (n+1) h) π
      (hT.rankOne _ _ _ _ _) hT hD (polarized_pureDimension _ _ π s M hT)
      (polarized_pureDimension _ _ _ s _ hD) (projection E _ h) (affineEmbedding_over E _ h) (pureFibers E _ h)

/-- The integral Chow homotopy equivalence; the forward map is exactly
the existing scheme-theoretic cycle pullback, not an abstract isomorphism. -/
def chowHomotopy (p : ℤ) :
    letI := noetherianOverField s
    letI := noetherianOverField (projection E d h ≫ s)
    ChowGroup (.ofField s) p ≃+ ChowGroup (.ofField (projection E d h ≫ s)) (p+d) :=
  letI := noetherianOverField s
  letI := noetherianOverField (projection E d h ≫ s)
  AddEquiv.ofBijective _ (flatPull_bijective E s d h p)

variable (p : ℤ)

/-- The forward equivalence on representatives is the canonical flat pullback. -/
@[simp] theorem chowHomotopy_apply :
    letI := noetherianOverField s
    letI := noetherianOverField (projection E d h ≫ s)
    ∀ a : ChowGroup (.ofField s) p,
      chowHomotopy E s d h p a = chowFlatPull (projection E d h) s (pureFibers E d h) p a := by
  intro a; rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
