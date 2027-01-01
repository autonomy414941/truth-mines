/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSheafChowChern
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChernPolynomialLineFactor

/-! # The monic signed polynomial for intrinsic Chow Chern classes -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open ProjectiveSpace
universe u v
namespace ProjectiveSpace.ChernPolynomial
variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]

/-- Isolate the leading coefficient and recover the standard signed
projective-bundle expansion, without treating coefficients as scalars. -/
theorem evaluate_zero_iff (T : B →+ B) (F : A →+ B) (n : ℕ) (b : ℕ → A) :
    evaluate T F (n+1) b = 0 ↔
      (∑ j : Fin (n+1), T^[n-j.val] (F (((-1:ℤ)^j.val) • b (j.val+1)))) =
        T^[n+1] (F (b 0)) := by
  have h : evaluate T F (n+1) b = T^[n+1] (F (b 0)) -
      (∑ j : Fin (n+1), T^[n-j.val] (F (((-1:ℤ)^j.val) • b (j.val+1)))) := by
    rw [evaluate,Fin.sum_univ_succ,sub_eq_add_neg,← Finset.sum_neg_distrib]
    simp only [Fin.val_zero,pow_zero,one_smul,Nat.sub_zero,Columns.rep_apply,Fin.val_succ,Nat.add_sub_add_right]
    apply congrArg (T^[n+1] (F (b 0)) + ·)
    apply Finset.sum_congr rfl
    intro j _
    simp only [pow_succ,mul_neg_one,neg_smul,map_zsmul,← Columns.rep_apply]
  rw [h,sub_eq_zero,eq_comm]
end ProjectiveSpace.ChernPolynomial

namespace Projectivization.Relative
variable {K : Type u} [Field K] {X : Scheme.{u}}
  (E : X.Modules) (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (n : ℕ) (he : HasLocalFrames E (n+1))
  [IsProper (projection E (n+1) he)] [Flat (projection E (n+1) he)]
  [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian (projectivization E (n+1) he)]
local notation "π" => projection E (n+1) he
local notation "H" => isPolarizedBundle E n he s
local notation "C" => Graded.cap (π ≫ s) (IsPolarizedBundle.rankOne n K π s _ H)
local notation "F" => Graded.pull π s (π ≫ s) rfl (polarized_pureDimension n K π s _ H)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem chowChern_monic (a : fieldChowFamily s) :
    ChernPolynomial.evaluate C F (n+1) (fun i ↦ chowChernFamily E s (n+1) he i a) = 0 := by
  apply (ChernPolynomial.evaluate_zero_iff ..).mpr
  simp only [chowChernFamily_zero, AddMonoidHom.id_apply]
  convert ChowChern.grothendieck_relation π s H a using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [chowChernFamily_succ E s he j]
  rfl

/-- Recovery of all coefficients through the rank from the intrinsic
Grothendieck relation, including the leading coefficient. -/
theorem chowChern_monic_unique (a : fieldChowFamily s) (b : ℕ → fieldChowFamily s)
    (b0 : b 0 = a) (hp : ChernPolynomial.evaluate C F (n+1) b = 0) :
    ∀ i, i ≤ n+1 → b i = chowChernFamily E s (n+1) he i a := by
  have H' := (ChernPolynomial.evaluate_zero_iff ..).mp hp
  rw [b0] at H'
  have eq := ChowChern.grothendieck_unique π s H a (fun j ↦ b (j.val+1)) H'
  intro i hi
  cases i with
  | zero => simpa only [chowChernFamily_zero,AddMonoidHom.id_apply] using b0
  | succ j =>
    let z : Fin (n+1) := ⟨j,by omega⟩
    change b (z.val+1) = chowChernFamily E s (n+1) he (z.val+1) a
    rw [chowChernFamily_succ E s he z]
    exact congrFun eq z

end Projectivization.Relative
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
