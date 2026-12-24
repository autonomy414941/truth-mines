module

public import TruthMines.QuinticMass.Symplectic
public import TruthMines.QuinticMass.Gap

/-!
# A degree and intersection bound detected by the primes two and three
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

open TruthMines.Core.Geometry.Hodge
open scoped ComplexConjugate
open Module
open TorusLefschetzFrame TorusHodgeRiemann

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]


open LinearMap TorusIntegration

variable {L : Submodule ℤ V} {θ : V → V → ℝ}

omit [IsScalarTower ℝ ℂ V] in
theorem Form11.dual_injective (g : Form11 L θ) (v : Basis (Fin 8) ℤ L)
    (hn : (g.gram v).det ≠ 0) : Function.Injective g.toDual := by
  have e : (BilinForm.toMatrix v g.toDual).det ≠ 0 := by
    have h : BilinForm.toMatrix v g.toDual = (g.gram v).transpose := by
      ext i j
      rw [BilinForm.toMatrix_apply]
      rfl
    rwa [h,Matrix.det_transpose]
  have nd := BilinForm.nondegenerate_of_det_ne_zero g.toDual v e
  rw [← ker_eq_bot,ker_eq_bot']
  intro x hx
  apply nd.1 x
  intro y
  rw [hx]
  rfl

variable [DiscreteTopology L] [IsZLattice ℝ L] [FiniteDimensional ℝ V]
  {s : Blocks V} {B : Basis (Fin 4) ℂ V}

namespace Blocks.Adapted
variable (f : s.Adapted θ B) (pol : s.Polarized L θ) (v : Basis (Fin 8) ℤ L)
include f

theorem order : (Nat.card pol.form.Coker : ℝ) = cellVolume L B v ^ 2 := by
  have e := f.gram_abs pol v
  have n : (pol.form.gram v).det ≠ 0 := by
    intro h
    rw [h,Int.natAbs_zero,Nat.cast_zero] at e
    exact (sq_pos_of_pos (cellVolume_pos L B v)).ne e
  rw [← pol.form.gram_card v (pol.form.dual_injective v n)]
  exact e

theorem volume_bound (h2 : 2 ∣ Nat.card pol.form.Coker) (h3 : 3 ∣ Nat.card pol.form.Coker) :
    36 ≤ cellVolume L B v := by
  have hc : 0 < Nat.card pol.form.Coker := by
    have e : 0 < (Nat.card pol.form.Coker : ℝ) := by
      rw [f.order pol v]
      exact sq_pos_of_pos (cellVolume_pos L B v)
    exact_mod_cast e
  have : Finite pol.form.Coker := Nat.finite_of_card_ne_zero hc.ne'
  have ho := Nat.le_of_dvd hc (pol.divisibility h2 h3)
  have he : 1296 ≤ (Nat.card pol.form.Coker : ℝ) := by exact_mod_cast ho
  rw [f.order pol v] at he
  nlinarith [cellVolume_pos L B v]

end Blocks.Adapted

/-- For a primitive polarization with both inert primes in the discriminant
group, any invariant weakly positive integral class of type (2,2) with
nonzero mixed restriction has Hodge square at least 144. -/
theorem Integral22.bound {q : TorusDeRhamCohomology L 4} (hq : Integral22 q)
    (v : Basis (Fin 8) ℤ L) (pol : s.Polarized L θ) (ρ : PicardLeTwo L)
    (f : s.Adapted θ B) (prim : s.Primitive θ L)
    (h2 : 2 ∣ Nat.card pol.form.Coker) (h3 : 3 ∣ Nat.card pol.form.Coker)
    (hT : Fixed (rep q) s.T) (hw : WeakPositive (rep q)) (m : s.HasMixed (rep q)) :
    144 ≤ (torusHodgePairing B L v 4 (by decide) q q).re := by
  apply le_trans _ (hq.gap v pol ρ f prim hT hw m)
  linear_combination 4 * f.volume_bound pol v h2 h3

end

end TruthMines.QuinticMass
