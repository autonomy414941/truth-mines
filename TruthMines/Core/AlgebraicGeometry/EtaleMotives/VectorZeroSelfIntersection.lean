/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorAffineZeroSection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorBundleHomotopy
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.QuotientHyperplaneRecurrence
/-! # Self-intersection of the zero section on integral Chow groups

For the quotient-convention vector bundle V(E) = Spec(Sym E), applying the inverse
of flat bundle homotopy to the direct image by the zero section gives the signed
top Chern operator of E. The sign records that this total space represents the
dual bundle. The base may be any separated scheme of finite type over a field;
no smoothness, equidimensionality, or regularity of the base is required.

The argument first calculates the zero class in the projective completion and
then restricts to the affine bundle, killing the infinity hyperplane columns.
It does not presume a Gysin intersection product. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
open Projectivization Projectivization.Relative ProjectiveSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

theorem restrict_chern_polynomial {A B V : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup V]
    (C : B →+ B) (F : A →+ B) (R : B →+ V) (D : V →+ V) (h : Semiconj R C D)
    (r : ℕ) (b : ℕ → A) (hz : 0<r → ∀ a, R (C (F a)) = 0) :
    R (ChernPolynomial.evaluate C F r b) = ((-1:ℤ)^r) • R (F (b r)) := by
  classical
  rw [ChernPolynomial.evaluate,map_sum,Finset.sum_eq_single (Fin.last r)]
  · simp [Columns.rep_apply]
  · intro i _ hi
    have hv : i.val < r := by
      have ne : i.val ≠ r := fun h ↦ hi (Fin.ext h)
      omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show r-i.val ≠ 0 by omega)
    rw [map_zsmul,Columns.rep_apply,hj,Function.iterate_succ_apply,h.iterate_right j, hz (by omega),Function.iterate_fixed (map_zero D),smul_zero]
  · simp

variable {K : Type u} [Field K] {X V T : Scheme.{u}}

private theorem restrict_section {v : X ⟶ V} [IsProper v] {o : V ⟶ T} [IsOpenImmersion o] {t : X ⟶ T} [IsProper t]
    (h : v ≫ o = t) [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian V] [_root_.AlgebraicGeometry.IsNoetherian T]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (sV : V ⟶ Spec (.of K)) [LocallyOfFiniteType sV]
    (sT : T ⟶ Spec (.of K)) [LocallyOfFiniteType sT] (ev : v ≫ sV = s) (eo : o ≫ sT = sV) (et : t ≫ sT = s)
    (a : Graded.Family s) :
    Graded.restrict o sT sV eo (Graded.push t sT s et a) = Graded.push v sV s ev a := by
  have sq : IsPullback v (𝟙 X) o t := IsPullback.of_vert_isIso_mono ⟨h.trans (Category.id_comp t).symm⟩
  have H := Graded.proper_flat_square sq sT sV eo s et s ev (Category.id_comp s)
    (pureDimension_openOverField o sT) (pureDimension_openOverField (𝟙 X) s) a
  have hi : Graded.pull (𝟙 X) s s (Category.id_comp s) (pureDimension_openOverField (𝟙 X) s) a = a := by
    funext p; rw [Graded.pull_apply _ _ _ _ _ p p (by simp),fieldFlatChowPull_id]; rfl
  exact H.symm.trans (congrArg _ hi)

theorem restrict_chow_bundle_pull (o : V ⟶ T) [IsOpenImmersion o] (t : T ⟶ X) [LocallyOfFiniteType t]
    [QuasiCompact t] [Flat t] (v : V ⟶ X) [LocallyOfFiniteType v] [QuasiCompact v] [Flat v] (e : o ≫ t = v)
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian V] [_root_.AlgebraicGeometry.IsNoetherian T]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] {r : ℕ} (hs : FibersOfPureDimension t r)
    (hv : FibersOfPureDimension v r) (a : Graded.Family s) :
    Graded.restrict o (t ≫ s) (v ≫ s) (by rw [←Category.assoc,e]) (Graded.pull t s (t ≫ s) rfl hs a) =
      Graded.pull v s (v ≫ s) rfl hv a := by
  subst v
  change Graded.pull o (t ≫ s) _ _ _ (Graded.pull t s (t ≫ s) rfl hs a) = _
  rw [Graded.pull_comp]

variable (E : X.Modules) (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
section Positive
variable (n : ℕ) (he : HasLocalFrames E (n+1))
local notation "A" => augmented E
local notation "hA" => augmented_hasLocalFrames E (n+1) he
local notation "π" => completionProjection E (n+1) he
local notation "ρ" => Relative.projection E (n+1) he
local notation "v" => projection E (n+1) he
local notation "o" => affineEmbedding E (n+1) he
local notation "H" => isPolarizedBundle A (n+1) hA s
local notation "hr" => polarized_pureDimension (n+1) K π s _ H
local notation "C" => Graded.cap (π ≫ s) (IsPolarizedBundle.rankOne (n+1) K π s _ H)
local notation "F" => Graded.pull π s (π ≫ s) rfl hr
theorem affineEmbedding_restrict_hyperplane_column :
    letI : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
    letI := noetherianOverField s
    letI : IsProper π := (IsPolarizedBundle.proper_flat (n+1) K π s _ H).1
    letI : Flat π := (IsPolarizedBundle.proper_flat (n+1) K π s _ H).2
    letI := noetherianOverField (π ≫ s)
    letI := noetherianOverField (v ≫ s)
    ∀ a, Graded.restrict o (π ≫ s) (v ≫ s) ((Category.assoc ..).symm.trans (affineEmbedding_over E (n+1) he =≫ s)) (C (F a)) = 0 := by
  have : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
  let := noetherianOverField s
  have : IsProper π := (IsPolarizedBundle.proper_flat (n+1) K π s _ H).1
  have : Flat π := (IsPolarizedBundle.proper_flat (n+1) K π s _ H).2
  let := noetherianOverField (π ≫ s)
  let := noetherianOverField (v ≫ s)
  intro a
  let O := SheafOfModules.unit X.ringCatSheaf
  let S : ShortComplex X.Modules := ShortComplex.mk (biprod.inr : O ⟶ A) biprod.fst (by simp)
  have split : S.Splitting := { r := biprod.snd, s := biprod.inl, id := by dsimp [S]; rw [add_comm,biprod.total] }
  let hL := isRankOneSchemeModule_of_globalFrame (Iso.refl O)
  let G := isPolarizedBundle E n he s
  have : IsProper ρ := (G.proper_flat _ _ _ _ _).1
  have : Flat ρ := (G.proper_flat _ _ _ _ _).2
  let := noetherianOverField (ρ ≫ s)
  let i := Projectivization.Quotient.map hA he (biprod.fst : A ⟶ E)
  have hc : Set.range i = (Set.range o)ᶜ := by
    change Set.range (Projectivization.Quotient.map hA he _) = _
    rw [←infinity_eq_quotient]; exact infinity_complement E (n+1) he
  have hq := Projectivization.Quotient.quotient_hyperplane_recurrence S split.shortExact s n hA he hL a
  have hz := Graded.cap_of_globalFrame s hL (Iso.refl O)
  rw [hz,AddMonoidHom.zero_apply,map_zero,sub_zero] at hq
  apply ((Graded.localization (π ≫ s) i o hc (ρ ≫ s) (Projectivization.Quotient.map_over_assoc hA he _ s)
    (v ≫ s) ((Category.assoc ..).symm.trans (affineEmbedding_over E (n+1) he =≫ s))).1 _).mpr
  exact ⟨_,hq.symm⟩

end Positive

/-- The pushforward of the zero section of Spec Sym(E) is the pullback
of the signed top Chern operation of E (Stacks 0FAA, zero subbundle,
with quotient the dual of E; Stacks 0FA5 for its Chern class). The sign records the quotient
convention: this is the ordinary total space of the dual of E. -/
theorem affineZero_push (r : ℕ) (h : HasLocalFrames E r) (a : fieldChowFamily s) :
    letI := noetherianOverField s
    letI := noetherianOverField (projection E r h ≫ s)
    Graded.push (affineZero E r h) (projection E r h ≫ s) s
      ((affineZero_over_assoc E r h s).trans (Category.id_comp s)) a =
      ((-1:ℤ)^r) • Graded.pull (projection E r h) s (projection E r h ≫ s) rfl (pureFibers E r h)
        (chowChernFamily E s r h r a) := by
  have : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
  let := noetherianOverField s
  let q := projection E r h
  let j := affineEmbedding E r h
  let p := completionProjection E r h
  let hA := augmented_hasLocalFrames E r h
  let M := twist (augmented E) (r+1) hA 1
  let H := isPolarizedBundle (augmented E) r hA s
  have : IsProper p := (H.proper_flat _ _ _ _ _).1
  have : Flat p := (H.proper_flat _ _ _ _ _).2
  let := noetherianOverField (p ≫ s)
  let := noetherianOverField (q ≫ s)
  let hr := polarized_pureDimension r K p s M H
  let hM := H.rankOne r K p s M
  let C := Graded.cap (p ≫ s) hM
  let F := Graded.pull p s (p ≫ s) rfl hr
  let eo : j ≫ p ≫ s = q ≫ s := (Category.assoc ..).symm.trans (affineEmbedding_over E r h =≫ s)
  let R := Graded.restrict j (p ≫ s) (q ≫ s) eo
  let z := completionZero E r h
  let ez := (completionZero_over_assoc E r h s).trans (Category.id_comp s)
  let az := affineZero E r h
  let ea := (affineZero_over_assoc E r h s).trans (Category.id_comp s)
  let D := Graded.cap (q ≫ s) (isRankOneSchemeModule_pullback j hM)
  let b (i : ℕ) := chowChernFamily E s r h i a
  have compat : Semiconj R C D := fun y ↦
    (Graded.pull_cap j (p ≫ s) (q ≫ s) eo (pureDimension_openOverField j (p ≫ s)) hM y).symm
  have killed : 0<r → ∀ y, R (C (F y)) = 0 := by
    rintro hrpos y
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
    exact affineEmbedding_restrict_hyperplane_column E s n h y
  change Graded.push az (q ≫ s) s ea a = _
  calc
    _ = R (Graded.push z (p ≫ s) s ez a) := (restrict_section (affineZero_comp E r h) s (q ≫ s) (p ≫ s) ea eo ez a).symm
    _ = R (ChernPolynomial.evaluate C F r b) := congrArg R (completionZero_class E r h s a)
    _ = ((-1:ℤ)^r) • R (F (b r)) := restrict_chern_polynomial C F R D compat r b killed
    _ = _ := congrArg (((-1:ℤ)^r) • ·) (restrict_chow_bundle_pull j p q (affineEmbedding_over E r h) s hr (pureFibers E r h) (b r))

/-- The self-intersection formula degree by degree, with the canonical pullback target
in the original integer degree (no dimension cast on the input class). -/
theorem affineZero_push_chow (r : ℕ) (h : HasLocalFrames E r) (p : ℤ) (a : fieldChow s p) :
    letI := noetherianOverField s
    letI := noetherianOverField (projection E r h ≫ s)
    ChowPush.properChowPushOver (affineZero E r h) (projection E r h ≫ s) s
      ((affineZero_over_assoc E r h s).trans (Category.id_comp s)) p a =
    ((-1:ℤ)^r) • fieldFlatChowPull (projection E r h) s (projection E r h ≫ s) rfl (pureFibers E r h)
      (p-r) p (by omega) (chowChern E s r h r p a) := by
  let := noetherianOverField s
  let := noetherianOverField (projection E r h ≫ s)
  have H := congrFun (affineZero_push E s r h (Graded.single s p a)) p
  change ChowPush.properChowPushOver (affineZero E r h) (projection E r h ≫ s) s ((affineZero_over_assoc E r h s).trans (Category.id_comp s)) p (Pi.single p a p) =
    ((-1:ℤ)^r) • (Graded.pull _ s _ rfl (pureFibers E r h)
      (chowChernFamily E s r h r (Graded.single s p a))) p at H
  rw [Pi.single_eq_same,Graded.pull_apply _ _ _ _ _ p (p-r) (by omega)] at H
  exact H

/-- The inverse bundle homotopy applied to its zero section's push is the signed
top Chern operator. This is ordinary integral Chow homology over any field. -/
theorem zeroSection_selfIntersection (r : ℕ) (h : HasLocalFrames E r) (p : ℤ) (a : fieldChow s (p+r)) :
    letI := noetherianOverField s
    letI := noetherianOverField (projection E r h ≫ s)
    (chowHomotopy E s r h p).symm
      (ChowPush.properChowPushOver (affineZero E r h) (projection E r h ≫ s) s
        ((affineZero_over_assoc E r h s).trans (Category.id_comp s)) (p+r) a) =
      ((-1:ℤ)^r) • cast (congrArg (fieldChow s) (show (p+(r:ℤ))-r = p by omega)) (chowChern E s r h r (p+r) a) := by
  let := noetherianOverField s
  let := noetherianOverField (projection E r h ≫ s)
  apply (chowHomotopy E s r h p).injective
  rw [AddEquiv.apply_symm_apply,map_zsmul,affineZero_push_chow E s r h]
  apply congrArg (((-1:ℤ)^r) • ·)
  have move (j : ℤ) (e : j=p) (b : fieldChow s j) :
      fieldFlatChowPull (projection E r h) s (projection E r h ≫ s) rfl (pureFibers E r h) j (p+r)
        (by omega) b =
      chowHomotopy E s r h p (cast (congrArg (fieldChow s) e) b) := by
    subst j
    rfl
  exact move _ (by omega) _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
