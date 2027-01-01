/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TensorLineChowCharacter

/-! # Integral tensor formula on geometric line filtrations

Both filtrations consist of actual locally split short exact sequences of
sheaves; the sheaves are not assumed isomorphic to sums of their lines. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
open TensorChangeBase ProjectiveSpace
universe u
variable {X : Scheme.{u}}
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem HasLineFiltration.frames {M : X.Modules} {n : ℕ} (h : HasLineFiltration n M) : HasLocalFrames M n := by
  induction h with
  | empty z =>
    intro x
    let U : X.Opens := ⊤
    let G := SheafOfModules.overFunctor X.ringCatSheaf U
    let := schemeOverAdditive X U
    let b := fun _ : Fin 0 ↦ SheafOfModules.unit (X.ringCatSheaf.over U)
    have hz : IsZero (⨁ b) := by
      rw [IsZero.iff_id_eq_zero]
      apply biproduct.hom_ext
      intro i
      exact Fin.elim0 i
    exact ⟨U,trivial,⟨hz.iso (G.map_isZero z)⟩⟩
  | line h => exact (hasLocalFrames_one _).mpr h
  | extend i p w prev hl split ih => exact split.frames_middle ih ((hasLocalFrames_one _).mpr hl)

namespace Relative
variable {K : Type u} [Field K] (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]

theorem chowNewton_rank_congr {E : X.Modules} {a b : ℕ} (e : a=b)
    (ha : HasLocalFrames E a) (hb : HasLocalFrames E b) : chowNewton s E a ha = chowNewton s E b hb := by
  subst b; rfl

private theorem extensionAdd (S : ShortComplex X.Modules) (hs : S.ShortExact) {a b c : ℕ}
    (h₁ : HasLocalFrames S.X₁ a) (h₂ : HasLocalFrames S.X₂ b) (h₃ : HasLocalFrames S.X₃ c)
    (eq : b=c+a) : chowNewton s S.X₂ b h₂ = chowNewton s S.X₁ a h₁ + chowNewton s S.X₃ c h₃ := by
  subst b
  funext i
  exact chowNewton_shortExact s S hs _ _ h₁ h₂ h₃ i

def NewtonTensorLaw {a b : ℕ} {A B : X.Modules} (ha : HasLocalFrames A a) (hb : HasLocalFrames B b) : Prop :=
  ∀ i, chowNewton s (sheafTensor X.sheaf A B) (a*b) (ha.tensor hb) i =
    newtonProduct (chowNewton s A a ha) (chowNewton s B b hb) i

private theorem law_zero_left {E F : X.Modules} (he : HasLocalFrames E 0) {n : ℕ} (hf : HasLocalFrames F n) :
    NewtonTensorLaw s he hf := by
  have h0 : HasLocalFrames (sheafTensor X.sheaf E F) 0 := by simpa using he.tensor hf
  unfold NewtonTensorLaw
  rw [chowNewton_rank_congr s (Nat.zero_mul n) (he.tensor hf) h0]
  intro i
  simp only [chowNewton_rankZero,newtonProduct,zero_mul,nsmul_zero,Finset.sum_const_zero]

private theorem law_zero_right {E F : X.Modules} {n : ℕ} (he : HasLocalFrames E n) (hf : HasLocalFrames F 0) :
    NewtonTensorLaw s he hf := by
  have h0 : HasLocalFrames (sheafTensor X.sheaf E F) 0 := by simpa using he.tensor hf
  unfold NewtonTensorLaw
  rw [chowNewton_rank_congr s (Nat.mul_zero n) (he.tensor hf) h0]
  intro i
  simp only [chowNewton_rankZero,newtonProduct,mul_zero,nsmul_zero,Finset.sum_const_zero]

private theorem law_extension_left (S : ShortComplex X.Modules) (hs : LocallySplit S)
    {a b c n : ℕ} (hf : HasLocalFrames S.X₁ a) (hg : HasLocalFrames S.X₂ b) (hl : HasLocalFrames S.X₃ c)
    (eq : b=c+a) (M : X.Modules) (hm : HasLocalFrames M n)
    (hf' : NewtonTensorLaw s hf hm) (hl' : NewtonTensorLaw s hl hm) : NewtonTensorLaw s hg hm := by
  let T := S.map (rightTensor M)
  have H := right_sequence S hs hf hg hl M hm
  have hT := extensionAdd s T H.shortExact (hf.tensor hm) (hg.tensor hm) (hl.tensor hm)
    (show b*n=c*n+a*n by rw [eq,Nat.add_mul])
  intro i
  change chowNewton s T.X₂ _ _ i = _
  rw [hT,Pi.add_apply]
  refine (congrArg₂ (·+·) (hf' i) (hl' i)).trans ?_
  rw [extensionAdd s S hs.shortExact hf hg hl eq,newtonProduct_add_left]

private theorem law_extension_right (S : ShortComplex X.Modules) (hs : LocallySplit S)
    {a b c n : ℕ} (hf : HasLocalFrames S.X₁ a) (hg : HasLocalFrames S.X₂ b) (hl : HasLocalFrames S.X₃ c)
    (eq : b=c+a) (M : X.Modules) (hm : HasLocalFrames M n)
    (hf' : NewtonTensorLaw s hm hf) (hl' : NewtonTensorLaw s hm hl) : NewtonTensorLaw s hm hg := by
  let T := S.map (leftTensor M)
  have H := left_sequence S hs hf hg hl M hm
  have hT := extensionAdd s T H.shortExact (hm.tensor hf) (hm.tensor hg) (hm.tensor hl)
    (show n*b=n*c+n*a by rw [eq,Nat.mul_add])
  intro i
  change chowNewton s T.X₂ _ _ i = _
  rw [hT,Pi.add_apply]
  refine (congrArg₂ (·+·) (hf' i) (hl' i)).trans ?_
  rw [extensionAdd s S hs.shortExact hf hg hl eq,newtonProduct_add_right]

private theorem law_line_flag {E F : X.Modules} (he : HasLocalFrames E 1) {b : ℕ} (flag : HasLineFiltration b F) :
    NewtonTensorLaw s he flag.frames := by
  induction flag with
  | empty _ => exact law_zero_right s he _
  | line l => exact chowNewton_line_tensor s E _ he _
  | @extend n A B L i p w prev l seq ih =>
    exact law_extension_right s (ShortComplex.mk i p w) seq prev.frames _
      ((hasLocalFrames_one _).mpr l) (by omega) E he ih (chowNewton_line_tensor s E L he _)

theorem law_flags {E F : X.Modules} {a b : ℕ} (x : HasLineFiltration a E) (y : HasLineFiltration b F) :
    NewtonTensorLaw s x.frames y.frames := by
  induction x with
  | empty _ => exact law_zero_left s _ _
  | line l => exact law_line_flag s _ y
  | @extend n A B L i p w prev l seq ih =>
    exact law_extension_left s (ShortComplex.mk i p w) seq prev.frames _
      ((hasLocalFrames_one _).mpr l) (by omega) F y.frames ih (law_line_flag s _ y)

end Relative
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
