module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FactorialPicardChow
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.KummerSheaf

/-! # The codimension-one cycle class in finite étale cohomology
The actual divisor-class isomorphism turns the Kummer sequence into
a cycle class with kernel precisely the multiples of the coefficient
integer. No numerical or homological equivalence is imposed on cycles. -/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
variable (δ : CycleDimensionFunction X)
variable (hUF : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
variable (n : ℕ) (hu : IsUnit (n : Γ(X,⊤)))

/-- The actual Kummer boundary of the divisor class. -/
def chowKummerChern : TopMinusOneChow δ →+ (muSheaf X n).H 2 :=
  (Sheaf.H.δ (kummerShortComplex_shortExact X n hu) 1 2 rfl).comp
    (chowAddEquivEtaleH1 δ hUF).toAddMonoidHom

theorem chowKummerChern_lineBundle (M : SiteLineBundle X.sheaf) :
    chowKummerChern δ hUF n hu
      (lineBundleChowClass δ ((locallyInhabited_frame_iff_scheme M.1).1 M.2)) =
    Sheaf.H.δ (kummerShortComplex_shortExact X n hu) 1 2 rfl
      (PicardDescent.lineBundleEtaleClass M) := by
  change Sheaf.H.δ (kummerShortComplex_shortExact X n hu) 1 2 rfl
    (chowAddEquivEtaleH1 δ hUF (lineBundleChowClass δ _)) = _
  rw [chowAddEquivEtaleH1_lineBundle]

/-- The kernel is exactly the subgroup of n-fold multiples of divisor classes. -/
theorem chowKummerChern_eq_zero_iff (c : TopMinusOneChow δ) :
    chowKummerChern δ hUF n hu c = 0 ↔
      ∃ b : TopMinusOneChow δ, n • b = c := by
  let E := chowAddEquivEtaleH1 δ hUF
  let h := kummerShortComplex_shortExact X n hu
  change Sheaf.H.δ h 1 2 rfl (E c) = 0 ↔ _
  constructor
  · intro hc
    obtain ⟨a,ha⟩ := Sheaf.H.longSequence_exact₃ h (E c) rfl hc
    change Sheaf.H.map (gmPowHom X n) 1 a = E c at ha
    rw [etaleH_map_gmPowHom] at ha
    exact ⟨E.symm a, E.injective (by rw [map_nsmul,E.apply_symm_apply,ha])⟩
  · rintro ⟨b,rfl⟩
    rw [map_nsmul,← etaleH_map_gmPowHom X n 1 (E b)]
    exact congrArg (fun f ↦ f.hom (E b))
      ((Sheaf.H.longSequence_exact h 1 2 rfl).zero 1)

/-- Kummer's injective cycle class CH¹(X)/n ↪ H²(X, μₙ). -/
def chowKummerMod :
    TopMinusOneChow δ ⧸ (nsmulAddMonoidHom n).range →+ (muSheaf X n).H 2 :=
  QuotientAddGroup.lift _ (chowKummerChern δ hUF n hu) (by
    intro c hc
    exact (chowKummerChern_eq_zero_iff δ hUF n hu c).2 hc)

theorem chowKummerMod_injective : Function.Injective (chowKummerMod δ hUF n hu) := by
  apply (injective_iff_map_eq_zero _).2
  intro c hc
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ c
  apply (QuotientAddGroup.eq_zero_iff _).2
  exact (chowKummerChern_eq_zero_iff δ hUF n hu a).1 hc

/-- Exactness in degree two, i.e. the image is the kernel of the
map from root-of-unity cohomology to multiplicative cohomology. -/
theorem chowKummerMod_exact (a : (muSheaf X n).H 2) :
    Sheaf.H.map (muToGm X n) 2 a = 0 ↔
      ∃ c, chowKummerMod δ hUF n hu c = a := by
  let E := chowAddEquivEtaleH1 δ hUF
  let h := kummerShortComplex_shortExact X n hu
  constructor
  · intro ha
    obtain ⟨b,hb⟩ := Sheaf.H.longSequence_exact₁ h a ha rfl
    refine ⟨(QuotientAddGroup.mk' _) (E.symm b),?_⟩
    change Sheaf.H.δ h 1 2 rfl (E (E.symm b)) = a
    rw [E.apply_symm_apply]
    exact hb
  · rintro ⟨c,rfl⟩
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ c
    change Sheaf.H.map (muToGm X n) 2 (Sheaf.H.δ h 1 2 rfl (E b)) = 0
    exact congrArg (fun f ↦ f.hom (E b))
      ((Sheaf.H.longSequence_exact h 1 2 rfl).zero 2)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
