/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowChernLineKernel
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowChernSheafIsomorphism
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowChernLineNormalization
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Group.Hom.End

/-! # The total Chern operator and exact sequences with line kernel

The formal parameter packages all endomorphisms of the integral Chow groups;
all coefficients above the actual rank are zero. Products compose operators
in order, without assuming their commutation. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
open ProjectiveSpace
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (.of K))
  [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  {E F : X.Modules}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def totalChern (E : X.Modules) (d : ℕ) (h : HasLocalFrames E d) :
    PowerSeries (AddMonoid.End (fieldChowFamily s)) :=
  PowerSeries.mk (chowChernFamily E s d h)

@[simp] theorem totalChern_coeff (E : X.Modules) (d : ℕ) (h : HasLocalFrames E d) (i : ℕ) :
    PowerSeries.coeff i (totalChern s E d h) = chowChernFamily E s d h i :=
  PowerSeries.coeff_mk _ _

theorem totalChern_iso (r : ℕ) (he : HasLocalFrames E r) (hf : HasLocalFrames F r) (q : E ≅ F) :
    totalChern s E r he = totalChern s F r hf := by
  apply PowerSeries.ext
  intro i
  simpa only [totalChern_coeff] using chowChernFamily_iso s r he hf q i

theorem totalChern_rankZero (h : HasLocalFrames E 0) : totalChern s E 0 h = 1 := by
  apply PowerSeries.ext
  intro i
  cases i with
  | zero => rw [totalChern_coeff,chowChernFamily_zero,PowerSeries.coeff_zero_one]; rfl
  | succ j => rw [totalChern_coeff,chowChernFamily_above_rank E s 0 h (by omega),
      PowerSeries.coeff_one]; simp

section
variable {R : Type*} [Semiring R]

/-- The linear factor with constant term one and first coefficient l. -/
def lineSeries (l : R) : PowerSeries R := 1 + PowerSeries.X * PowerSeries.C l

private theorem lineSeries_zero (l : R) : PowerSeries.coeff 0 (lineSeries l) = 1 := by
  simp [lineSeries]

private theorem lineSeries_one (l : R) : PowerSeries.coeff 1 (lineSeries l) = l := by
  simp [lineSeries,PowerSeries.coeff_one]

private theorem lineSeries_rest (l : R) (n : ℕ) : PowerSeries.coeff (n+1+1) (lineSeries l) = 0 := by
  simp [lineSeries,PowerSeries.coeff_one,PowerSeries.coeff_X]

private theorem lineSeries_mul_zero (l : R) (p : PowerSeries R) :
    PowerSeries.coeff 0 (lineSeries l * p) = PowerSeries.coeff 0 p := by
  simp [lineSeries,add_mul,mul_assoc]

/-- Multiplication by the total Chern series of a line adds its first Chern
operator on the preceding coefficient; the coefficient ring need not commute. -/
theorem lineSeries_mul_succ (l : R) (p : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n+1) (lineSeries l * p) =
      PowerSeries.coeff (n+1) p + l * PowerSeries.coeff n p := by
  simp [lineSeries,add_mul,mul_assoc]
end

theorem totalChern_line (h : HasLocalFrames E 1) :
    letI := noetherianOverField s
    totalChern s E 1 h =
      lineSeries (R := AddMonoid.End (fieldChowFamily s)) (Graded.cap s ((hasLocalFrames_one E).mp h)) := by
  have := noetherianOverField s
  apply PowerSeries.ext
  intro i
  rw [totalChern_coeff]
  cases i with
  | zero => rw [lineSeries_zero,chowChernFamily_zero]; rfl
  | succ j =>
    cases j with
    | zero => rw [lineSeries_one]; exact chowChernFamily_line E h s
    | succ j => rw [lineSeries_rest,chowChernFamily_above_rank E s 1 h (by omega)]

theorem totalChern_lineKernel (S : ShortComplex X.Modules) (hs : S.ShortExact)
    (n : ℕ) (hk : HasLocalFrames S.X₁ 1) (he : HasLocalFrames S.X₂ (n+1+1))
    (hf : HasLocalFrames S.X₃ (n+1)) :
    totalChern s S.X₂ (n+1+1) he = totalChern s S.X₁ 1 hk * totalChern s S.X₃ (n+1) hf := by
  have := noetherianOverField s
  rw [totalChern_line s hk]
  apply PowerSeries.ext
  intro i
  rw [totalChern_coeff]
  cases i with
  | zero => rw [lineSeries_mul_zero,totalChern_coeff,chowChernFamily_zero,chowChernFamily_zero]
  | succ j =>
    rw [lineSeries_mul_succ,totalChern_coeff,totalChern_coeff]
    exact AddMonoidHom.ext (chowChernFamily_lineKernel_pos S hs s n he hf
      ((hasLocalFrames_one _).mp hk) j)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
