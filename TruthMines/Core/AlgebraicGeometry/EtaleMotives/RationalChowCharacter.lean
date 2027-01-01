/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NewtonTensorDescent
public import Mathlib.Data.Nat.Choose.Cast

/-! # The rational Chow Chern character

Factorial normalization of the integral Newton operations changes their binomial
tensor formula into the ordinary Cauchy product. The source of this character
is the actual locally free sheaf; no formal decomposition is supplied as data. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
open ProjectiveSpace TensorChangeBase
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (.of K))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Scalar extension of integral endomorphisms, preserving composition. -/
private def rationalEnd (A : Type*) [AddCommGroup A] :
    AddMonoid.End A →+* Module.End ℚ (TensorProduct ℤ ℚ A) :=
  (Module.End.baseChangeHom ℤ ℚ A).toRingHom.comp
    { toFun := AddMonoidHom.toIntLinearMap, map_zero' := rfl, map_one' := rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

private theorem factorial_weight (i j : ℕ) :
    (((i+j).factorial : ℚ)⁻¹) * (((i+j).choose i : ℕ) : ℚ) =
      (i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ := by
  rw [Nat.cast_add_choose ℚ]
  have hf (k : ℕ) : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

/-- The complete character as a series of operators; the ordinary homogeneous
Chow versions are given by `chowCharacterAt`. -/
def totalChowCharacter (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) :
    PowerSeries (Module.End ℚ (TensorProduct ℤ ℚ (fieldChowFamily s))) :=
  PowerSeries.mk (chowCharacterComponent s E r h)

@[simp] theorem totalChowCharacter_coeff (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) (i : ℕ) :
    PowerSeries.coeff i (totalChowCharacter s E r h) = chowCharacterComponent s E r h i :=
  PowerSeries.coeff_mk _ _

theorem totalChowCharacter_iso {E F : X.Modules} {r : ℕ} (he : HasLocalFrames E r) (hf : HasLocalFrames F r)
    (q : E ≅ F) : totalChowCharacter s E r he = totalChowCharacter s F r hf := by
  apply PowerSeries.ext
  intro i
  simp only [totalChowCharacter_coeff,chowCharacterComponent,chowNewton_iso s he hf q]

theorem totalChowCharacter_shortExact (S : ShortComplex X.Modules) (hs : S.ShortExact) (k b : ℕ)
    (hk : HasLocalFrames S.X₁ k) (he : HasLocalFrames S.X₂ (b+k)) (hf : HasLocalFrames S.X₃ b) :
    totalChowCharacter s S.X₂ (b+k) he = totalChowCharacter s S.X₁ k hk + totalChowCharacter s S.X₃ b hf := by
  apply PowerSeries.ext
  intro i
  simpa only [map_add,totalChowCharacter_coeff] using chowCharacterComponent_shortExact s S hs k b hk he hf i

theorem totalChowCharacter_tensor (E F : X.Modules) {r n : ℕ} (he : HasLocalFrames E r) (hf : HasLocalFrames F n) :
    totalChowCharacter s (sheafTensor X.sheaf E F) (r*n) (he.tensor hf) =
      totalChowCharacter s E r he * totalChowCharacter s F n hf := by
  let V := rationalEnd (fieldChowFamily s)
  apply PowerSeries.ext
  intro i
  rw [PowerSeries.coeff_mul]
  simp only [totalChowCharacter_coeff,chowCharacterComponent]
  change (i.factorial : ℚ)⁻¹ • V (chowNewton s (sheafTensor X.sheaf E F) (r*n) (he.tensor hf) i) = _
  rw [chowNewton_tensor,newtonProduct,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have e : x.1+x.2=i := Finset.mem_antidiagonal.mp hx
  rw [map_nsmul,map_mul]
  let f := V (chowNewton s E r he x.1)
  let g := V (chowNewton s F n hf x.2)
  change (i.factorial : ℚ)⁻¹ • (i.choose x.1 • (f*g)) =
    ((x.1.factorial : ℚ)⁻¹ • f) * ((x.2.factorial : ℚ)⁻¹ • g)
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,← e,factorial_weight]

private theorem newton_mem (E : X.Modules) (r : ℕ) (h : HasLocalFrames E r) (i : ℕ) :
    chowNewton s E r h i ∈ chernOperatorSubring s := by
  cases i with
  | zero => exact (chernOperatorSubring s).nsmul_mem (Subring.one_mem _) _
  | succ n => exact (ChowNewton.positive (chernInSubring s E r h) n).property

theorem chowNewton_comm (E F : X.Modules) {r n : ℕ} (he : HasLocalFrames E r) (hf : HasLocalFrames F n)
    (i j : ℕ) : Commute (chowNewton s E r he i) (chowNewton s F n hf j) := by
  let a : chernOperatorSubring s := ⟨_,newton_mem s E r he i⟩
  let b : chernOperatorSubring s := ⟨_,newton_mem s F n hf j⟩
  exact congrArg Subtype.val (mul_comm a b)

theorem totalChowCharacter_comm (E F : X.Modules) {r n : ℕ} (he : HasLocalFrames E r) (hf : HasLocalFrames F n) :
    Commute (totalChowCharacter s E r he) (totalChowCharacter s F n hf) := by
  let V := rationalEnd (fieldChowFamily s)
  apply PowerSeries.ext
  intro i
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  let g (j : ℕ×ℕ) := chowCharacterComponent s F n hf j.1 * chowCharacterComponent s E r he j.2
  simp only [totalChowCharacter_coeff]
  refine Eq.trans ?_ (Finset.Nat.sum_antidiagonal_swap (n:=i) (f:=g))
  apply Finset.sum_congr rfl
  intro j _
  change ((j.1.factorial:ℚ)⁻¹ • V (chowNewton s E r he j.1)) * ((j.2.factorial:ℚ)⁻¹ • V (chowNewton s F n hf j.2)) =
    ((j.2.factorial:ℚ)⁻¹ • V (chowNewton s F n hf j.2)) * ((j.1.factorial:ℚ)⁻¹ • V (chowNewton s E r he j.1))
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,mul_smul_comm,smul_smul,
    ((chowNewton_comm s E F he hf j.1 j.2).map V).eq,mul_comm (j.1.factorial:ℚ)⁻¹]

theorem chowCharacterComponent_zero (E : X.Modules) (r : ℕ) (he : HasLocalFrames E r) :
    chowCharacterComponent s E r he 0 = r • 1 := by
  let V := rationalEnd (fieldChowFamily s)
  change ((0:ℕ).factorial : ℚ)⁻¹ • V (r • 1) = _
  rw [map_nsmul,map_one]
  simp

/-- The exponential normalization of a line, coefficient by coefficient. -/
theorem chowCharacterComponent_line {L : X.Modules} (h : HasLocalFrames L 1) (i : ℕ) :
    letI := noetherianOverField s
    let c : AddMonoid.End (fieldChowFamily s) := Graded.cap s ((hasLocalFrames_one L).mp h)
    let v : Module.End ℚ (TensorProduct ℤ ℚ (fieldChowFamily s)) := c.toIntLinearMap.baseChange ℚ
    chowCharacterComponent s L 1 h i = (i.factorial : ℚ)⁻¹ • v^i := by
  have := noetherianOverField s
  let c : AddMonoid.End (fieldChowFamily s) := Graded.cap s ((hasLocalFrames_one L).mp h)
  let V := rationalEnd (fieldChowFamily s)
  change _ • V (chowNewton s L 1 h i) = _ • (V c)^i
  rw [chowNewton_line_all,map_pow]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
