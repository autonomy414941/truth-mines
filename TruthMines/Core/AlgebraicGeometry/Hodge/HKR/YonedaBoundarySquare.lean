module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahConnectingCocycle

/-! # Anticommutativity of the two Yoneda boundaries in an exact square

An exact natural sequence of functors can be applied to another extension.
The two routes round the resulting exact three-by-three diagram differ by
a minus sign. The proof lifts through the middle object of that very
diagram; it requires no splitting of any of its extensions. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open Atiyah
universe u v
variable {C : Type u} [Category.{v} C] [CategoryTheory.Abelian C] [HasExt C]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- First boundary with its negative-cochain convention. -/
theorem extClassFromProjectiveLift {S : ShortComplex C} (hs : S.ShortExact)
    (P : ProjectiveResolution S.X₃) (b : P.complex.X 0 ⟶ S.X₂) (a : P.complex.X 1 ⟶ S.X₁)
    (hb : b ≫ S.g = P.π.f 0) (ha : a ≫ S.f = P.complex.d 1 0 ≫ b)
    (hc : P.complex.d 2 1 ≫ a = 0) :
    hs.extClass = P.extMk (-a) 2 rfl (by simp [hc]) := by
  have id₀ : P.extMk (P.π.f 0) 1 rfl P.complex_d_comp_π_f_zero = Ext.mk₀ (𝟙 S.X₃) :=
    extMk_augmentation P _ _ _ (Category.comp_id _)
  have h := extMk_postcomp_shortExact (n := 0) P hs (P.π.f 0) P.complex_d_comp_π_f_zero
    (-a) (by simp [hc]) b hb (by simp [Int.negOnePow_one, Units.neg_smul, ha])
  rwa [id₀, Ext.mk₀_id_comp] at h

/-- Second boundary at cohomological degree one has positive connecting
factor. The negative sign shown comes solely from the first boundary. -/
theorem postcompClassFromProjectiveLift {S : ShortComplex C} (hs : S.ShortExact)
    {I : C} (P : ProjectiveResolution I)
    (v : P.complex.X 1 ⟶ S.X₃) (hv : P.complex.d 2 1 ≫ v = 0)
    (b : P.complex.X 1 ⟶ S.X₂) (a : P.complex.X 2 ⟶ S.X₁)
    (hb : b ≫ S.g = v) (ha : a ≫ S.f = P.complex.d 2 1 ≫ b)
    (hc : P.complex.d 3 2 ≫ a = 0) :
    (P.extMk (-v) 2 rfl (by simp [hv])).comp hs.extClass rfl =
      P.extMk (-a) 3 rfl (by simp [hc]) := by
  exact extMk_postcomp_shortExact (n := 1) P hs (-v) (by simp [hv]) (-a) (by simp [hc])
    (-b) (by simp [hb]) (by
      change ((2 : ℤ).negOnePow : ℤˣ) • (P.complex.d 2 1 ≫ (-b)) = (-a) ≫ S.f
      simp [Int.negOnePow_even 2 ⟨1, by decide⟩, ha])

/-- In an exact three-by-three diagram, first crossing the bottom row
and then the left column gives minus the composition crossing the
right column and then the top row. -/
theorem yonedaBoundarySquare (D : ShortComplex (ShortComplex C))
    (top : D.X₁.ShortExact) (mid : D.X₂.ShortExact) (bot : D.X₃.ShortExact)
    (left : (D.map ShortComplex.π₁).ShortExact) (right : (D.map ShortComplex.π₃).ShortExact)
    (P : ProjectiveResolution D.X₃.X₃) :
    bot.extClass.comp left.extClass rfl = -(right.extClass.comp top.extClass rfl) := by
  let L := D.map ShortComplex.π₁
  let R := D.map ShortComplex.π₃
  have : Epi D.X₁.g := top.epi_g
  have : Epi D.X₂.g := mid.epi_g
  have : Epi D.g.τ₃ := right.epi_g
  have : Mono D.X₂.f := mid.mono_f
  have : Mono D.X₁.f := top.mono_f
  have : Mono D.X₃.f := bot.mono_f
  have : Mono R.f := right.mono_f
  let d := P.complex.d 1 0
  let d' := P.complex.d 2 1
  let d'' := P.complex.d 3 2
  let b := Projective.factorThru (P.π.f 0) (D.X₂.g ≫ D.g.τ₃)
  have hb : b ≫ D.X₂.g ≫ D.g.τ₃ = P.π.f 0 := Projective.factorThru_comp _ _
  have hb' : (b ≫ D.g.τ₂) ≫ D.X₃.g = P.π.f 0 := by
    rw [Category.assoc, D.g.comm₂₃, hb]
  have hzero : (d ≫ b ≫ D.X₂.g) ≫ R.g = 0 := by
    change (d ≫ b ≫ D.X₂.g) ≫ D.g.τ₃ = 0
    rw [Category.assoc, Category.assoc, hb]
    exact P.complex_d_comp_π_f_zero
  obtain ⟨w, hw⟩ := right.exact.lift' (d ≫ b ≫ D.X₂.g) hzero
  change w ≫ D.f.τ₃ = d ≫ b ≫ D.X₂.g at hw
  let k := Projective.factorThru w D.X₁.g
  have hk : k ≫ D.X₁.g = w := Projective.factorThru_comp _ _
  have hy : (d ≫ b - k ≫ D.f.τ₂) ≫ D.X₂.g = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, D.f.comm₂₃,
      ← Category.assoc k, hk, hw, sub_self]
  obtain ⟨l, hl⟩ := mid.exact.lift' (d ≫ b - k ≫ D.f.τ₂) hy
  let v := l ≫ D.g.τ₁
  have hz₂ : D.f.τ₂ ≫ D.g.τ₂ = 0 := congrArg ShortComplex.Hom.τ₂ D.zero
  have hv : v ≫ D.X₃.f = d ≫ b ≫ D.g.τ₂ := by
    change (l ≫ D.g.τ₁) ≫ D.X₃.f = _
    rw [Category.assoc, D.g.comm₁₂, ← Category.assoc, hl, Preadditive.sub_comp,
      Category.assoc, Category.assoc, hz₂, comp_zero, sub_zero]
  have hd : d' ≫ d = 0 := P.complex.d_comp_d ..
  have hd' : d'' ≫ d' = 0 := P.complex.d_comp_d ..
  have hwc : d' ≫ w = 0 := by
    apply (cancel_mono R.f).mp
    change (d' ≫ w) ≫ D.f.τ₃ = 0 ≫ _
    rw [Category.assoc, hw, ← Category.assoc d' d, hd, zero_comp, zero_comp]
  have hvc : d' ≫ v = 0 := by
    apply (cancel_mono D.X₃.f).mp
    rw [Category.assoc, hv, ← Category.assoc d' d, hd, zero_comp, zero_comp]
  have hkc : (d' ≫ k) ≫ D.X₁.g = 0 := by rw [Category.assoc, hk, hwc]
  obtain ⟨z, hz⟩ := top.exact.lift' (d' ≫ k) hkc
  have hzc : d'' ≫ z = 0 := by
    apply (cancel_mono D.X₁.f).mp
    rw [Category.assoc, hz, ← Category.assoc, hd', zero_comp, zero_comp]
  have hzl : (-z) ≫ L.f = d' ≫ l := by
    apply (cancel_mono D.X₂.f).mp
    change ((-z) ≫ D.f.τ₁) ≫ D.X₂.f = (d' ≫ l) ≫ D.X₂.f
    rw [Category.assoc, D.f.comm₁₂, ← Category.assoc, Preadditive.neg_comp,
      hz, Category.assoc, hl, Preadditive.comp_sub, ← Category.assoc d' d,
      hd, zero_comp, zero_sub, Preadditive.neg_comp, Category.assoc]
  have h₁ := extClassFromProjectiveLift bot P (b ≫ D.g.τ₂) v hb' hv hvc
  have h₂ := extClassFromProjectiveLift right P (b ≫ D.X₂.g) w (by simpa [R, Category.assoc] using hb)
    hw hwc
  have h₃ := postcompClassFromProjectiveLift left P v hvc l (-z) rfl hzl (by change d'' ≫ (-z) = 0; rw [Preadditive.comp_neg, hzc, neg_zero])
  have h₄ := postcompClassFromProjectiveLift top P w hwc k z hk hz hzc
  rw [h₁, h₂, h₃, h₄]
  exact (P.neg_extMk (-z) 3 rfl (by change d'' ≫ (-z) = 0; rw [Preadditive.comp_neg, hzc, neg_zero])).symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
