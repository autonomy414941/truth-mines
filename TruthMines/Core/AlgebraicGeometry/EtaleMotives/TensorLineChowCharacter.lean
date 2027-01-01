/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TensorBundleExtensions
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowCharacterDegree
public import Mathlib.Data.Nat.Choose.Sum

/-! # The rational Chow character of a product of line bundles

The first Chern action of the tensor line is the sum on every dimension,
by restriction to integral supports and its actual divisor class. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
open ProjectiveSpace
open TensorChangeBase
universe u
variable {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem cast_add_chow {Z : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Z]
    (δ : CycleDimensionFunction Z) {a b : ℤ} (e : a=b) (x y : ChowGroup δ a) :
    (e ▸ (x+y) : ChowGroup δ b) = (e ▸ x) + (e ▸ y) := by cases e; rfl

theorem capCycles_tensor [_root_.AlgebraicGeometry.IsNoetherian X] (δ : CycleDimensionFunction X) (k : ℤ)
    {E F : X.Modules} (h : IsRankOneSchemeModule E) (g : IsRankOneSchemeModule F) :
    lineBundleCapCycles δ k (isRankOneSchemeModule_tensor h g) = lineBundleCapCycles δ k h + lineBundleCapCycles δ k g := by
  apply degreeHom_ext_on_points
  intro x hx
  simp only [AddMonoidHom.add_apply,lineBundleCapCycles_point δ k x hx]
  let W := pointClosure X x
  let δ' := δ.onClosed W.inclusion
  have hd : δ'.dim (genericPoint W.carrier)-1 = k := by
    change δ.dim ((pointClosure X x).inclusion (genericPoint _))-1=k
    rw [pointClosure_generic]
    omega
  let t := comparisonIso W.inclusion E F ((hasLocalFrames_one E).mpr h) ((hasLocalFrames_one F).mpr g)
  have c := (lineBundleChowClass_iso δ' t (isRankOneSchemeModule_pullback W.inclusion
    (isRankOneSchemeModule_tensor h g))).symm.trans (lineBundleChowClass_tensor δ'
      (isRankOneSchemeModule_pullback W.inclusion h) (isRankOneSchemeModule_pullback W.inclusion g))
  change closedChowPush W.inclusion δ k (hd ▸ lineBundleChowClass δ' _) =
    closedChowPush W.inclusion δ k (hd ▸ lineBundleChowClass δ' _) +
    closedChowPush W.inclusion δ k (hd ▸ lineBundleChowClass δ' _)
  rw [c,cast_add_chow,map_add]

variable {K : Type u} [Field K] (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]

theorem capFamily_tensor {E F : X.Modules} (h : IsRankOneSchemeModule E) (g : IsRankOneSchemeModule F) :
    letI := noetherianOverField s
    Graded.cap s (isRankOneSchemeModule_tensor h g) = Graded.cap s h + Graded.cap s g := by
  have := noetherianOverField s
  ext a p
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk'_surjective _ (a (p+1))
  change separatedChowCap s p _ _ = separatedChowCap s p _ _ + separatedChowCap s p _ _
  rw [← hz,separatedChowCap_mk,separatedChowCap_mk,separatedChowCap_mk,capCycles_tensor]
  rfl

namespace Relative

def newtonProduct {R : Type*} [Ring R] (u v : ℕ → R) (i : ℕ) : R :=
  ∑ b ∈ Finset.antidiagonal i, i.choose b.1 • (u b.1 * v b.2)

theorem newtonProduct_add_left {R : Type*} [Ring R] (u v w : ℕ → R) (i : ℕ) :
    newtonProduct (u+v) w i = newtonProduct u w i + newtonProduct v w i := by
  simp only [newtonProduct,Pi.add_apply,add_mul,nsmul_add,Finset.sum_add_distrib]

theorem newtonProduct_add_right {R : Type*} [Ring R] (u v w : ℕ → R) (i : ℕ) :
    newtonProduct u (v+w) i = newtonProduct u v i + newtonProduct u w i := by
  simp only [newtonProduct,Pi.add_apply,mul_add,nsmul_add,Finset.sum_add_distrib]

theorem chowNewton_line_all {L : X.Modules} (h : HasLocalFrames L 1) (i : ℕ) :
    letI := noetherianOverField s
    let c : AddMonoid.End (fieldChowFamily s) := Graded.cap s ((hasLocalFrames_one L).mp h)
    chowNewton s L 1 h i = c^i := by
  have := noetherianOverField s
  cases i with
  | zero => change (1:ℕ) • (1 : AddMonoid.End (fieldChowFamily s)) = _; rw [one_nsmul,pow_zero]
  | succ i => exact chowNewton_line s L h i

theorem chowNewton_line_tensor (E F : X.Modules) (he : HasLocalFrames E 1) (hf : HasLocalFrames F 1) (i : ℕ) :
    chowNewton s (sheafTensor X.sheaf E F) (1*1) (he.tensor hf) i =
      newtonProduct (chowNewton s E 1 he) (chowNewton s F 1 hf) i := by
  have := noetherianOverField s
  let e := (hasLocalFrames_one E).mp he
  let g := (hasLocalFrames_one F).mp hf
  let a : AddMonoid.End (fieldChowFamily s) := Graded.cap s e
  let b : AddMonoid.End (fieldChowFamily s) := Graded.cap s g
  have H : Commute a b := by
    apply AddMonoidHom.ext
    intro z
    funext k
    exact DFunLike.congr_fun (ChowPush.separatedChowCap_comm s k g e) (z ((k+1)+1))
  change chowNewton s (sheafTensor X.sheaf E F) 1 _ i = _
  rw [chowNewton_line_all]
  let t : AddMonoid.End (fieldChowFamily s) := Graded.cap s (isRankOneSchemeModule_tensor e g)
  have ht : t = a+b := capFamily_tensor s e g
  change t ^ i = _
  rw [ht]
  exact (H.add_pow' i).trans (Finset.sum_congr rfl fun z _ ↦ congrArg (fun q ↦ i.choose z.1 • q)
    (congrArg₂ (·*·) (chowNewton_line_all s he z.1).symm (chowNewton_line_all s hf z.2).symm))

theorem chowNewton_rankZero {E : X.Modules} (he : HasLocalFrames E 0) (i : ℕ) :
    chowNewton s E 0 he i = 0 := by
  cases i with
  | zero => simp [chowNewton]
  | succ n =>
    let f : chernOperatorSubring s →+* AddMonoid.End (fieldChowFamily s) := (chernOperatorSubring s).subtype
    have hz : chernInSubring s E 0 he=1 := by
      apply PowerSeries.map_injective f (fun _ _ e ↦ Subtype.ext e)
      rw [map_one,chernInSubring,PowerSeries.map_toSubring,totalChern_rankZero]
    simp only [chowNewton,hz,ChowNewton.positive,ChowNewton.logarithmic,PowerSeries.derivative_one,
      zero_mul,map_zero,mul_zero]
    rfl

end Relative

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
