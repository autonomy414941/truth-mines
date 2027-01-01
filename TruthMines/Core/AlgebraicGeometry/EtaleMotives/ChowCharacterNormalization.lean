/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowCharacterFunctoriality

/-! # Low-order normalizations of the Chow Chern character

The first numerator is c₁; the second is c₁²−2c₂ integrally. In particular
the normalization distinguishes the signed integrality convention even in
the presence of integral Chow torsion. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace ChowNewton
variable {R : Type*} [CommRing R]

private theorem logarithmic_constant (f : PowerSeries R) :
    PowerSeries.constantCoeff (logarithmic f) = PowerSeries.coeff 1 f := by
  rw [logarithmic,map_mul,PowerSeries.constantCoeff_invOfUnit,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_derivative]
  simp

theorem positive_zero (f : PowerSeries R) : positive f 0 = PowerSeries.coeff 1 f := by
  rw [positive,pow_zero,one_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply,logarithmic_constant]

theorem signed_newton_recurrence (f : PowerSeries R) (h : PowerSeries.constantCoeff f=1) (n : ℕ) :
    ∑ b ∈ Finset.antidiagonal n, ((-1)^b.1 * positive f b.1) * PowerSeries.coeff b.2 f =
      PowerSeries.coeff (n+1) f * ((n:R)+1) := by
  have hp (i : ℕ) : (-1)^i * positive f i = PowerSeries.coeff i (logarithmic f) := by
    rw [positive,← mul_assoc,← mul_pow]
    simp
  calc
    _ = PowerSeries.coeff n (logarithmic f*f) := by simp only [PowerSeries.coeff_mul,hp]
    _ = _ := by rw [logarithmic,mul_assoc,f.invOfUnit_mul 1 h,mul_one,PowerSeries.coeff_derivative]

theorem positive_one (f : PowerSeries R) (h : PowerSeries.constantCoeff f=1) :
    positive f 1 = (PowerSeries.coeff 1 f)^2 - 2 • PowerSeries.coeff 2 f := by
  have H : logarithmic f*f = PowerSeries.derivative f := by
    rw [logarithmic,mul_assoc,f.invOfUnit_mul 1 h,mul_one]
  have h₁ := congrArg (PowerSeries.coeff 1) H
  rw [PowerSeries.coeff_one_mul,h,mul_one,logarithmic_constant,PowerSeries.coeff_derivative] at h₁
  rw [positive,pow_one,neg_one_mul,two_nsmul]
  linear_combination -h₁

end ChowNewton
namespace Projectivization.Relative
open ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (.of K))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem chowNewton_one (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) :
    chowNewton s E r h 1 = chowChernFamily E s r h 1 := by
  change (ChowNewton.positive (chernInSubring s E r h) 0).val = _
  simp only [ChowNewton.positive_zero,chernInSubring,PowerSeries.coeff_toSubring,totalChern_coeff]

theorem chowNewton_two (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) :
    let c : ℕ → AddMonoid.End (fieldChowFamily s) := fun j ↦ chowChernFamily E s r h j
    chowNewton s E r h 2 = (c 1)^2 - 2 • c 2 := by
  let V : chernOperatorSubring s →+* AddMonoid.End (fieldChowFamily s) := (chernOperatorSubring s).subtype
  change V (ChowNewton.positive _ 1) = _
  rw [ChowNewton.positive_one _ (chernInSubring_constant s E r h),map_sub,map_pow,map_nsmul]
  dsimp only [V,Subring.subtype_apply]
  simp only [chernInSubring,PowerSeries.coeff_toSubring,totalChern_coeff]

theorem chowCharacterAt_one (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) (p : ℤ) :
    chowCharacterAt s E r h 1 p = (chowChern E s r h 1 p).toIntLinearMap.baseChange ℚ := by
  have := noetherianOverField s
  have H : chowNewtonAt s E r h 1 p = chowChern E s r h 1 p := by
    apply AddMonoidHom.ext
    intro a
    let z := Graded.single s p a
    have hz : z p=a := Pi.single_eq_same p a
    rw [← hz,chowNewtonAt_evaluate,chowNewton_one,chowChern_evaluate]
  simp [chowCharacterAt,H]

theorem chowCharacterComponent_two (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) :
    let c : ℕ → AddMonoid.End (fieldChowFamily s) := fun j ↦ chowChernFamily E s r h j
    chowCharacterComponent s E r h 2 = (2:ℚ)⁻¹ • ChowPush.ratMap ((c 1)^2 - 2 • c 2) := by
  simp only [chowCharacterComponent,chowNewton_two]
  norm_num [Nat.factorial]

theorem chowNewtonAt_shortExact (S : ShortComplex X.Modules) (hs : S.ShortExact) (k b : ℕ)
    (hk : HasLocalFrames S.X₁ k) (he : HasLocalFrames S.X₂ (b+k)) (hf : HasLocalFrames S.X₃ b)
    (i : ℕ) (p : ℤ) :
    chowNewtonAt s S.X₂ (b+k) he i p = chowNewtonAt s S.X₁ k hk i p + chowNewtonAt s S.X₃ b hf i p := by
  have := noetherianOverField s
  simp only [chowNewtonAt,chowNewton_shortExact s S hs k b hk he hf]
  rfl

theorem chowCharacterAt_iso {E F : X.Modules} {r : ℕ} (he : HasLocalFrames E r) (hf : HasLocalFrames F r)
    (q : E ≅ F) (i : ℕ) (p : ℤ) :
    chowCharacterAt s E r he i p = chowCharacterAt s F r hf i p := by
  simp only [chowCharacterAt,chowNewtonAt,chowNewton_iso s he hf q]

theorem chowCharacterAt_rankZero (E : X.Modules) (h : HasLocalFrames E 0) (i : ℕ) (p : ℤ) :
    chowCharacterAt s E 0 h i p = 0 := by
  have := noetherianOverField s
  have H : chowNewtonAt s E 0 h i p=0 := by
    simp only [chowNewtonAt,chowNewton_rankZero]; rfl
  simp only [chowCharacterAt,H]
  rw [show (0 : fieldChow s p →+ fieldChow s (p-i)).toIntLinearMap=0 from rfl,
    LinearMap.baseChange_zero,smul_zero]

/-- Before extending scalars, the homogeneous binomial formula holds on the
integral groups themselves, including any torsion in the target. -/
theorem chowNewtonAt_tensor (E F : X.Modules) {r n : ℕ} (he : HasLocalFrames E r) (hf : HasLocalFrames F n)
    (i : ℕ) (p : ℤ) (a : fieldChow s p) :
    chowNewtonAt s (sheafTensor X.sheaf E F) (r*n) (he.tensor hf) i p a =
      ∑ b ∈ (Finset.antidiagonal i).attach, i.choose b.val.1 •
        cast (congrArg (fieldChow s)
          (show (p-(b.val.2:ℤ))-(b.val.1:ℤ)=p-(i:ℤ) by
            have := Finset.mem_antidiagonal.mp b.property; omega))
          (chowNewtonAt s E r he b.val.1 (p-(b.val.2:ℤ))
            (chowNewtonAt s F n hf b.val.2 p a)) := by
  have := noetherianOverField s
  let v := Graded.single s p a
  have hv : v p = a := Pi.single_eq_same p a
  let op (b : ℕ×ℕ) : AddMonoid.End (fieldChowFamily s) :=
    i.choose b.1 • (chowNewton s E r he b.1 * chowNewton s F n hf b.2)
  let D := Finset.antidiagonal i
  have hx := chowNewton_tensor s E F he hf i
  change chowNewton s (sheafTensor X.sheaf E F) (r*n) (he.tensor hf) i = ∑ b ∈ D, op b at hx
  rw [← hv,chowNewtonAt_evaluate,hx,AddMonoidHom.finsetSum_apply,Finset.sum_apply]
  rw [← Finset.sum_attach D (fun j ↦ op j v (p-i))]
  apply Finset.sum_congr rfl
  intro b _
  rw [chowNewtonAt_evaluate,chowNewtonAt_evaluate]
  have transIndex {a b : ℤ} (w : a=b) (q : fieldChowFamily s) :
      cast (congrArg (fieldChow s) w) (q a) = q b := by subst b; rfl
  rw [transIndex]
  · rfl
  · have hb := Finset.mem_antidiagonal.mp b.property
    omega

end Projectivization.Relative
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
