/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RegularProjectiveCompletion
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.GeometricSegreClass
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSegreMoments
/-! # Transfer of the genuine geometric moments
The ordinary fundamental family of a mixed-dimensional scheme, with its
generic lengths, pulls back under a flat bundle projection. Thus transfer
under the *polarized* comparison uses the whole scheme, not a top-dimensional
or reduced replacement. The signed quotient convention is explicit. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
open TruthMines.Core.Geometry.EtaleMotives TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open Projectivization Relative ProjectiveSpace
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type u} [Field k] {X : Scheme.{u}} (I : X.IdealSheafData)
  (c : ℕ) (h : LocallyRegularSequence I c) (s : X ⟶ Spec (.of k))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "E" => conormalModule I
local notation "A" => VectorTotalSpace.augmented E
local notation "t" => I.subschemeι ≫ s
local notation "ha" => VectorTotalSpace.augmented_hasLocalFrames E c (he I c h)
local notation "p" => Relative.projection A (c+1) ha
local notation "q" => exceptionalToOldCenter I
local notation "e" => (regularCompletedBundleIso I c h)
local notation "H" => isPolarizedBundle A c ha t

private theorem pureDimension_congr {T Z : Scheme.{u}} {f g : T ⟶ Z}
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] (eq : f = g) (r : ℕ)
    (hf : FibersOfPureDimension f r) : FibersOfPureDimension g r := by
  subst g
  exact hf

private theorem regularMoment_transfer
    (L : (Scheme.Modules.pullback (e).hom).obj (Relative.twist A (c+1) ha 1) ≅ completionHyperplane I)
    (j : ℕ) :
    letI := noetherianOverField t
    letI : IsProper p := ((H).proper_flat _ _ _ _ _).1
    letI : Flat p := ((H).proper_flat _ _ _ _ _).2
    letI := noetherianOverField (p ≫ t)
    geometricSegreMoment I s j =
      Graded.integrate p t (p ≫ t) rfl (polarized_pureDimension c k p t _ H) ((H).rankOne c k p t _) j
        (fieldFundamentalFamily t) := by
  let := noetherianOverField s
  let := noetherianOverField t
  let : IsProper p := ((H).proper_flat _ _ _ _ _).1
  let : Flat p := ((H).proper_flat _ _ _ _ _).2
  let := noetherianOverField (p ≫ t)
  let : IsProper q := completionProper I
  let : Flat q := (regularCompletedBundleIso_over I c h) ▸ inferInstanceAs (Flat ((e).hom ≫ p))
  let := noetherianOverField (q ≫ t)
  have hr := polarized_pureDimension c k p t _ H
  have hq : FibersOfPureDimension q c := by
    apply pureDimension_congr (regularCompletedBundleIso_over I c h)
    simpa only [Nat.add_zero] using FibersOfPureDimension.comp (e).hom p hr (pureDimension_openOverField (e).hom (p ≫ t))
  have u := Graded.integrate_iso p t (p ≫ t) rfl hr ((H).rankOne c k p t _)
    (e).hom q (regularCompletedBundleIso_over I c h) (q ≫ t) rfl hq
    (completionHyperplane_isLine I) L j (fieldFundamentalFamily t)
  have w : Graded.integrate q t (q ≫ t) rfl hq (completionHyperplane_isLine I) j (fieldFundamentalFamily t) =
      geometricSegreMoment I s j := by
    unfold Graded.integrate geometricSegreMoment
    rw [flatPull_fundamentalFamily]
  exact w.symm.trans u

/-- Comparison on the rank boundary, including the case of a rank-zero
regular immersion. Only the geometric polarization comparison is shared
with the formula for the higher coefficients. -/
theorem regularMoment_le_of_polarization
    (L : (Scheme.Modules.pullback (e).hom).obj (Relative.twist A (c+1) ha 1) ≅ completionHyperplane I)
    (j : ℕ) (hj : j ≤ c) :
    geometricSegreMoment I s j = if j=c then fieldFundamentalFamily t else 0 := by
  let := noetherianOverField t
  let : IsProper p := ((H).proper_flat _ _ _ _ _).1
  let : Flat p := ((H).proper_flat _ _ _ _ _).2
  let := noetherianOverField (p ≫ t)
  rw [regularMoment_transfer I c h s L j]
  exact projective_moment_normalization c k p t ((H).rankOne c k p t _)
    (polarized_pureDimension c k p t _ H) H j hj _

theorem regularMoment_above_of_polarization
    (L : (Scheme.Modules.pullback (e).hom).obj (Relative.twist A (c+1) ha 1) ≅ completionHyperplane I)
    (j : ℕ) :
    PowerSeries.coeff j (totalSegre t E c (he I c h)) (fieldFundamentalFamily t) =
      ((-1:ℤ)^j) • geometricSegreMoment I s (c+j) := by
  let := noetherianOverField t
  let : IsProper p := ((H).proper_flat _ _ _ _ _).1
  let : Flat p := ((H).proper_flat _ _ _ _ _).2
  let := noetherianOverField (p ≫ t)
  rw [regularMoment_transfer I c h s L (c+j)]
  exact totalSegre_coeff_completion t E c (he I c h) j _
/-- The assembled regular formula: in each dimension, indices below the
codimension do not contribute; the others give the signed coefficients of
the inverse total Chern class of the conormal. The finite cutoff can be
enlarged without changing the class. -/
theorem regularSegreAssembled_of_polarization
    (L : (Scheme.Modules.pullback (e).hom).obj (Relative.twist A (c+1) ha 1) ≅ completionHyperplane I)
    (z : ℤ) (F : Finset ℕ)
    (hF : letI := noetherianOverField s
          letI := completionProper I
          relevantPowers (q ≫ t) z ⊆ F) :
    segreClass I s z =
      ∑ i ∈ F, if i<c then 0 else
        ((-1:ℤ)^(i-c)) •
          ((PowerSeries.coeff (i-c) (totalSegre t E c (he I c h))) (fieldFundamentalFamily t) z) := by
  rw [segreClass_component,geometricSegreClass_eq_sum I s z F hF]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i<c
  · rw [ite_eq_left hi]
    have m := regularMoment_le_of_polarization I c h s L i hi.le
    rw [ite_eq_right hi.ne] at m
    exact congrFun m z
  · rw [ite_eq_right hi]
    have hd : c+(i-c) = i := by omega
    have m := congrFun (regularMoment_above_of_polarization I c h s L (i-c)) z
    rw [hd] at m
    change _ = ((-1:ℤ)^(i-c)) • geometricSegreMoment I s i z at m
    rw [m,←mul_smul,←mul_pow]
    norm_num

theorem regularSegre_rankZero_of_polarization
    (h₀ : LocallyRegularSequence I 0)
    (L : (Scheme.Modules.pullback (regularCompletedBundleIso I 0 h₀).hom).obj
      (Relative.twist (VectorTotalSpace.augmented E) (0+1)
        (VectorTotalSpace.augmented_hasLocalFrames E 0 (he I 0 h₀)) 1) ≅ completionHyperplane I) (z : ℤ) :
    segreClass I s z = fieldFundamentalFamily t z := by
  classical
  let := noetherianOverField s
  let := completionProper I
  let F := insert 0 (relevantPowers (q ≫ t) z)
  have A₀ := totalChern_mul_totalSegre t E 0 (he I 0 h₀)
  rw [totalChern_rankZero t (he I 0 h₀)] at A₀
  have hz : totalSegre t E 0 (he I 0 h₀) = 1 :=
    (one_mul (totalSegre t E 0 (he I 0 h₀))).symm.trans A₀
  rw [regularSegreAssembled_of_polarization I 0 h₀ s L z F (Finset.subset_insert ..)]
  simp only [Nat.not_lt_zero,ite_false,Nat.sub_zero,hz]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    rw [PowerSeries.coeff_one,ite_eq_right hb]
    simp
  · intro hn
    exact (hn (Finset.mem_insert_self _ _)).elim
end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
