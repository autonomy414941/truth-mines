/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalClosedPointRows

/-! # Reindex a single divisorial contribution by its closed surface points -/
@[expose] public noncomputable section
open IsLocalRing WithZero
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
  [Algebra A B] [FaithfulSMul A B] [Module.Finite A B] [IsNoetherianRing A]
  [IsNoetherianRing B] [IsIntegrallyClosed B] [IsLocalRing A]
variable {F : Type v} [Field F] [Algebra B F] [IsFractionRing B F]
variable (hd : ringKrullDim A = 2) (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1)

include hd hp in
theorem strict_flag (w : p.asIdeal.primesOver B) (m : MaximalSpectrum (B ⧸ w.1)) :
    w.1 < (closedPointsOn w.1 m).1.asIdeal := by
  apply lt_of_le_of_ne (closedPointsOn w.1 m).2
  intro h
  have hmax : w.1.IsMaximal := h ▸ (closedPointsOn w.1 m).1.isMaximal
  letI := hmax
  letI := Ideal.primesOver.liesOver p.asIdeal w
  have hb : p.asIdeal.IsMaximal := (Ideal.primesOver.liesOver p.asIdeal w).over ▸
    (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) w.1)
  have hm := eq_maximalIdeal hb
  have he := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
  rw [← hm, hp, hd] at he
  norm_num at he

private theorem row_on_curve (q : PrimeSpectrum B) (m : MaximalSpectrum (B ⧸ q.asIdeal)) (x y : Fˣ) :
    row (closedPointsOn q.asIdeal m).1 q x y =
      atCenter (closedPointsOn q.asIdeal m).1 (onLocalSurface q m) x y := by
  unfold row
  rw [dif_pos (closedPointsOn q.asIdeal m).2]
  rfl

/-- A single normalized curve's contribution to the downstairs divisor equals
the sum of precisely the closed flags through it with their residue degrees. -/
theorem column (w : p.asIdeal.primesOver B) (x y : Fˣ) :
    let q : PrimeSpectrum B := ⟨w.1,w.property.1⟩
    upperSecond hd p hp w (DivisorTame.symbol q (branchHeight p hp w) x y) =
      ∑ᶠ P : MaximalSpectrum B, (P.asIdeal.inertiaDeg A : ℤ) * row P q x y := by
  let q : PrimeSpectrum B := ⟨w.1,w.property.1⟩
  letI := Ideal.primesOver.liesOver p.asIdeal w
  letI := surfacePrimeQuotient_krullDimLE hd p hp
  letI : IsLocalRing (A ⧸ p.asIdeal) := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let g (P : MaximalSpectrum B) := (P.asIdeal.inertiaDeg A : ℤ) * row P q x y
  have h : upperSecond hd p hp w (DivisorTame.symbol q (branchHeight p hp w) x y) =
      ∑ᶠ P : {P : MaximalSpectrum B // q.asIdeal ≤ P.asIdeal}, g P.1 := by
    unfold upperSecond
    apply finsum_eq_of_bijective (closedPointsOn w.1) (closedPointsOn w.1).bijective
    intro m
    let P := (closedPointsOn w.1 m).1
    have hl := strict_flag hd p hp w m
    have hs := localSurfaceDimension p hd w hp P hl
    rw [flagResidueDegree p w m]
    change _ * _ = _ * row P q x y
    congr 1
    have hrow := row_on_curve q m x y
    rw [hrow]
    unfold atCenter
    rw [dif_pos hs]
    exact branchFlag_eq_local hd p hp w m hl x y
  rw [finsum_subtype_eq_finsum_cond (f := g)] at h
  have eq (P : MaximalSpectrum B) : (∑ᶠ (_ : q.asIdeal ≤ P.asIdeal), g P) = g P := by
    by_cases hh : q.asIdeal ≤ P.asIdeal <;> simp [hh, g, row]
  simp only [eq] at h
  exact h

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
