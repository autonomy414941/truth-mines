/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveBundleLineSection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveBundleSectionMoments
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorBundleOpenChart
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowWhitneySum
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ConstantLineChowCap
/-! # The signed Chern polynomial of the projective zero section

In the actual completion of a vector bundle, the closed zero section has
pushforward equal to the signed Chern polynomial applied to the flat
pullback, on all integral Chow groups. Fiber moments characterize this
class, so no global basis or decomposition of the input sheaf is used. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open Projectivization Projectivization.Relative ProjectiveSpace

universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

private theorem unitFrames (X : Scheme.{u}) : HasLocalFrames (SheafOfModules.unit X.ringCatSheaf) 1 :=
  (hasLocalFrames_one _).mpr (isRankOneSchemeModule_of_globalFrame (.refl _))

variable (E : X.Modules) (r : ℕ) (he : HasLocalFrames E r)

def VectorTotalSpace.completionZero :
    X ⟶ VectorTotalSpace.completion E r he :=
  sectionOfQuotient (VectorTotalSpace.augmented_hasLocalFrames E r he) ((hasLocalFrames_one _).mpr (isRankOneSchemeModule_of_globalFrame (Iso.refl _))) biprod.snd

instance : IsClosedImmersion (VectorTotalSpace.completionZero E r he) := by
  unfold VectorTotalSpace.completionZero; infer_instance

@[reassoc (attr := simp)] theorem VectorTotalSpace.completionZero_over :
    VectorTotalSpace.completionZero E r he ≫ VectorTotalSpace.completionProjection E r he = 𝟙 X :=
  sectionOfQuotient_over _ _ _

variable (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]

/-- The ordinary first Chern operator of a globally trivial line is zero in all degrees. -/
theorem ProjectiveSpace.Graded.cap_of_globalFrame {M : X.Modules} (hM : IsRankOneSchemeModule M)
    (e : SheafOfModules.unit X.ringCatSheaf ≅ (M : SheafOfModules _)) :
    letI := noetherianOverField s
    Graded.cap s hM = 0 := by
  have := noetherianOverField s
  apply AddMonoidHom.ext
  intro a
  funext p
  have h : separatedChowCap s p hM = 0 := by
    apply ChowGroup.hom_ext
    intro v
    exact DFunLike.congr_fun (lineBundleCapCycles_of_globalFrame (.ofField s) p e) v
  exact DFunLike.congr_fun h (a (p+1))

theorem VectorTotalSpace.augmented_totalChern :
    totalChern s (VectorTotalSpace.augmented E) (r+1) (VectorTotalSpace.augmented_hasLocalFrames E r he) =
      totalChern s E r he := by
  have := noetherianOverField s
  let O := SheafOfModules.unit X.ringCatSheaf
  let S : ShortComplex X.Modules := ShortComplex.mk (biprod.inr : O ⟶ VectorTotalSpace.augmented E) biprod.fst (by simp)
  have split : S.Splitting := { r := biprod.snd, s := biprod.inl, id := by dsimp [S]; rw [add_comm,biprod.total] }
  let hO := unitFrames X
  have hz := Graded.cap_of_globalFrame s ((hasLocalFrames_one O).mp hO) (Iso.refl O)
  have ho : totalChern s O 1 hO = 1 := by
    rw [totalChern_line s hO,hz]
    change (1 : PowerSeries (AddMonoid.End (fieldChowFamily s))) + PowerSeries.X * PowerSeries.C 0 = 1
    rw [map_zero]; exact (congrArg (fun w : PowerSeries (AddMonoid.End (fieldChowFamily s)) ↦ 1+w)
      (mul_zero (PowerSeries.X : PowerSeries (AddMonoid.End (fieldChowFamily s))))).trans (add_zero (1 : PowerSeries (AddMonoid.End (fieldChowFamily s))))
  have w := totalChern_shortExact s S split.shortExact 1 r hO (VectorTotalSpace.augmented_hasLocalFrames E r he) he
  change totalChern s (VectorTotalSpace.augmented E) (r+1) _ = totalChern s O 1 hO * totalChern s E r he at w
  rw [ho] at w
  exact w.trans (one_mul (totalChern s E r he))

omit [QuasiCompact s] [IsSeparated s] in
private theorem section_push_retraction {T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
    [_root_.AlgebraicGeometry.IsNoetherian T] (j : X ⟶ T) [IsProper j] (p : T ⟶ X) [IsProper p]
    (ej : j ≫ p = 𝟙 X) (a : Graded.Family s) :
    Graded.push p s (p ≫ s) rfl (Graded.push j (p ≫ s) s (by rw [←Category.assoc,ej,Category.id_comp]) a) = a := by
  rw [Graded.push_comp]
  have aux (v : X ⟶ X) [IsProper v] (eq : v = 𝟙 X) (ev : v ≫ s = s) : Graded.push v s s ev a = a := by
    subst v; funext m
    exact DFunLike.congr_fun (ChowPush.properChowPush_id s m) (a m)
  exact aux _ ej _

private theorem leadingStep {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (C : B →+ B) (F : A →+ B) (r : ℕ) (b : ℕ → A) (hz : b (r+1) = 0) :
    ChernPolynomial.evaluate C F (r+1) b = C (ChernPolynomial.evaluate C F r b) := by
  have z : ChernPolynomial.lineStep (0 : A →+ A) b = b := by
    funext i; cases i <;> simp [ChernPolynomial.lineStep]
  simpa [z,ChernPolynomial.evaluate] using ChernPolynomial.evaluate_lineStep C F (0 : A →+ A) r b hz

section ExplicitInstances
variable [X.IsSeparated] [_root_.AlgebraicGeometry.IsNoetherian X]
local notation "π" => VectorTotalSpace.completionProjection E r he
local notation "z" => VectorTotalSpace.completionZero E r he
local notation "A" => VectorTotalSpace.augmented E
local notation "hA" => VectorTotalSpace.augmented_hasLocalFrames E r he
local notation "H" => isPolarizedBundle A r hA s
local notation "L" => twist A (r+1) hA 1
variable [IsProper (VectorTotalSpace.completionProjection E r he)] [Flat (VectorTotalSpace.completionProjection E r he)]
  [_root_.AlgebraicGeometry.IsNoetherian (VectorTotalSpace.completion E r he)]
local notation "C" => Graded.cap (π ≫ s) (IsPolarizedBundle.rankOne r K π s _ H)
local notation "F" => Graded.pull π s (π ≫ s) rfl (polarized_pureDimension r K π s _ H)
local notation "jZ" => Graded.push z (π ≫ s) s (Eq.trans (VectorTotalSpace.completionZero_over_assoc E r he s) (Category.id_comp s))

private theorem completionZero_class_aux (a : Graded.Family s) :
    jZ a = ChernPolynomial.evaluate C F r (fun i ↦ chowChernFamily E s r he i a) := by
  let b (i : ℕ) := chowChernFamily E s r he i a
  have hi (i : ℕ) : chowChernFamily A s (r+1) hA i a = b i := by
    have hh := congrArg (PowerSeries.coeff i) (VectorTotalSpace.augmented_totalChern E r he s)
    simpa only [totalChern_coeff] using DFunLike.congr_fun hh a
  have hz : b (r+1) = 0 := by simp [b,chowChernFamily_above_rank E s r he (Nat.lt_succ_self r)]
  apply zeroSectionMoment_unique r π s (IsPolarizedBundle.rankOne r K π s _ H) (polarized_pureDimension r K π s _ H) H
  · rw [section_push_retraction s z π (VectorTotalSpace.completionZero_over E r he),push_evaluate r π s _ _ H]
    simp
  · rw [← Graded.push_cap]
    let e := sectionOfQuotient_twist hA (unitFrames X) (biprod.snd : A ⟶ _)
    have hc := Graded.cap_of_globalFrame s (isRankOneSchemeModule_pullback z (IsPolarizedBundle.rankOne r K π s _ H)) e.symm
    rw [hc,AddMonoidHom.zero_apply,map_zero]
  · change C (ChernPolynomial.evaluate C F r b) = 0
    rw [←leadingStep C F r b hz]
    have g := chowChern_monic A s r hA a
    change ChernPolynomial.evaluate C F (r+1) _ = 0 at g
    simpa only [hi] using g

end ExplicitInstances

/-- The class of the zero section in the projective completion is the signed
Chern polynomial. Properness, flatness and the needed Noetherian instances
follow from the hypotheses on the base scheme over the given field. -/
theorem VectorTotalSpace.completionZero_class (a : fieldChowFamily s) :
    letI : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
    letI := noetherianOverField s
    let p := VectorTotalSpace.completionProjection E r he
    let A := VectorTotalSpace.augmented E
    let hA := VectorTotalSpace.augmented_hasLocalFrames E r he
    let H := isPolarizedBundle A r hA s
    letI : IsProper p := (H.proper_flat _ _ _ _ _).1
    letI : Flat p := (H.proper_flat _ _ _ _ _).2
    letI := noetherianOverField (p ≫ s)
    let z := VectorTotalSpace.completionZero E r he
    Graded.push z (p ≫ s) s ((VectorTotalSpace.completionZero_over_assoc E r he s).trans (Category.id_comp s)) a =
      ChernPolynomial.evaluate (Graded.cap (p ≫ s) (H.rankOne r K p s (twist A (r+1) hA 1)))
        (Graded.pull p s (p ≫ s) rfl (polarized_pureDimension r K p s _ H)) r
        (fun i ↦ chowChernFamily E s r he i a) := by
  let : X.IsSeparated := ⟨by rw [←terminal.comp_from s]; infer_instance⟩
  let := noetherianOverField s
  let p := VectorTotalSpace.completionProjection E r he
  let H := isPolarizedBundle _ r (VectorTotalSpace.augmented_hasLocalFrames E r he) s
  let : IsProper p := (H.proper_flat _ _ _ _ _).1
  let : Flat p := (H.proper_flat _ _ _ _ _).2
  let := noetherianOverField (p ≫ s)
  exact completionZero_class_aux E r he s a

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
