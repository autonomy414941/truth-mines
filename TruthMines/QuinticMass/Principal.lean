module

public import TruthMines.QuinticMass.Scale

/-!
# No principal polarization on the mixed discriminant locus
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


open LinearMap

namespace Blocks
variable {s : Blocks V} {L : Submodule ℤ V} {θ δ : V → V → ℝ}
  {B : Basis (Fin 4) ℂ V} {p q : ℝ}

namespace Scaling
def rowFactor (p q : ℝ) (i : Fin 8) : ℝ := if i.val < 4 then p else q

theorem diagonal_det :
    (Matrix.diagonal (rowFactor p q)).det = (p*q)^4 := by
  rw [Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ,rowFactor]
  ring

variable (e : s.Scaling θ δ p q) (pol : s.Polarized L θ) (f : s.Adapted θ B) (g : Form11 L δ)
include e pol f

theorem scale_rows :
    BilinForm.toMatrix (realFrame B) g.bilinear =
    Matrix.diagonal (rowFactor p q) * BilinForm.toMatrix (realFrame B) pol.form.bilinear := by
  ext i j
  rw [Matrix.diagonal_mul,BilinForm.toMatrix_apply,BilinForm.toMatrix_apply]
  change δ (frame B i) (frame B j) = rowFactor p q i * θ (frame B i) (frame B j)
  by_cases hi : i.val < 4
  · have hz : s.Q (frame B i) = 0 := by rw [← f.low i hi,s.QP]
    rw [e _ _,hz,pol.form.left_zero,mul_zero,add_zero,← pol.restrict_P,
      f.low i hi,rowFactor,ite_eq_left hi]
  · have he : 4 ≤ i.val := Nat.le_of_not_lt hi
    have hz : s.P (frame B i) = 0 := by rw [← f.high i he,s.PQ]
    rw [e _ _,hz,pol.form.left_zero,mul_zero,zero_add,← pol.restrict_Q,
      f.high i he,rowFactor,ite_eq_right hi]

variable [DiscreteTopology L] [IsZLattice ℝ L] [FiniteDimensional ℝ V]
  (v : Basis (Fin 8) ℤ L)

theorem change_det :
    ((g.gram v).det : ℝ) = (p*q)^4 * ((pol.form.gram v).det : ℝ) := by
  change (Int.castRingHom ℝ) (g.gram v).det =
    _ * (Int.castRingHom ℝ) (pol.form.gram v).det
  rw [RingHom.map_det,RingHom.map_det,Adapted.gram_real (e.pol pol g) v,
    Adapted.gram_real pol v,Matrix.det_transpose,Matrix.det_transpose,
    ← BilinForm.toMatrix_mul_basis_toMatrix (realFrame B) (v.ofZLatticeBasis ℝ L) g.bilinear,
    ← BilinForm.toMatrix_mul_basis_toMatrix (realFrame B) (v.ofZLatticeBasis ℝ L) pol.form.bilinear,
    e.scale_rows pol f]
  simp only [Matrix.det_mul,diagonal_det]
  ring

theorem divides (prim : s.Primitive θ L) : (pol.form.gram v).det ∣ (g.gram v).det := by
  obtain ⟨k,hk⟩ := e.product_integral pol prim g
  refine ⟨k^4,Int.cast_injective (α := ℝ) ?_⟩
  rw [e.change_det pol f g v,hk,Int.cast_mul,Int.cast_pow,mul_comm]

end Scaling

namespace Adapted

variable [DiscreteTopology L] [IsZLattice ℝ L] [FiniteDimensional ℝ V]

theorem divides_all (f : s.Adapted θ B) (pol : s.Polarized L θ)
    (v : Basis (Fin 8) ℤ L) (prim : s.Primitive θ L) (ρ : PicardLeTwo L)
    (g : Form11 L δ) : (pol.form.gram v).det ∣ (g.gram v).det := by
  obtain ⟨p,q,e⟩ := pol.span f.unitAreas ρ g
  exact Scaling.divides (p := p) (q := q) e pol f g v prim

theorem not_principal (f : s.Adapted θ B) (pol : s.Polarized L θ)
    (v : Basis (Fin 8) ℤ L) (prim : s.Primitive θ L) (ρ : PicardLeTwo L)
    (h2 : 2 ∣ Nat.card pol.form.Coker) (h3 : 3 ∣ Nat.card pol.form.Coker)
    (g : Form11 L δ) : (g.gram v).det.natAbs ≠ 1 := by
  intro hp
  have hd := Int.natAbs_dvd_natAbs.mpr (f.divides_all pol v prim ρ g)
  rw [hp,Nat.dvd_one] at hd
  have he := f.gram_abs pol v
  rw [hd,Nat.cast_one] at he
  nlinarith [f.volume_bound pol v h2 h3]

end Adapted
end Blocks

end

end TruthMines.QuinticMass
