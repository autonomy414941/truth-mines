module

public import TruthMines.KugaSatakeContractions.LatticeLift
public import TruthMines.Core.Geometry.Hodge.ComplexTori.Torsion

/-!
# Isogenies on the marked quotients

A pair of rationally inverse maps can be cleared separately. Both
compositions on the actual tori are multiplication by the same integer.
Surjectivity and finiteness of the kernel follow from the corresponding
facts for multiplication on the quotient.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace Tori

open TruthMines.Core.Geometry.Hodge
open scoped TensorProduct Manifold ContDiff

variable {H : Type*} [AddCommGroup H] [Module ℚ H]
  {K : Type*} [AddCommGroup K] [Module ℚ K]

variable {J : Module.End ℝ (RealSpace H)} {J' : Module.End ℝ (RealSpace K)}

namespace Model

variable (M : Model J) (N : Model J')

namespace Hom

variable {M N}

/-- The analytic isogeny condition on the quotient groups. -/
def Isogeny (f : M.Hom N) : Prop := Function.Surjective f.map ∧ Finite f.map.ker

theorem multiple_on_torus (f : M.Hom N) (g : N.Hom M) {n : ℕ}
    (h : ∀ c, g.action (f.action c) = n • c) (p : M.torus) :
    g.map (f.map p) = n • p := by
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective p
  obtain ⟨z, rfl⟩ := M.chart.surjective w
  have hz : g.action.baseChange ℝ (f.action.baseChange ℝ z) = n • z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
    | tmul a c =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h]
      exact map_nsmul (TensorProduct.mk ℚ ℝ H a) n c
  rw [f.lift_projection, g.lift_projection, ← f.action_real, ← g.action_real, hz, map_nsmul]
  exact map_nsmul (QuotientAddGroup.mk' M.lattice.toAddSubgroup) n _

theorem isogeny_of_multiples (f : M.Hom N) (g : N.Hom M) {n : ℕ} (hn : 0 < n)
    (hl : ∀ c, g.action (f.action c) = n • c)
    (hr : ∀ c, f.action (g.action c) = n • c) : f.Isogeny := by
  constructor
  · intro y
    obtain ⟨x, hx⟩ := torus_nsmul_surjective N.lattice hn y
    exact ⟨g.map x, (g.multiple_on_torus f hr x).trans hx⟩
  have : Finite (torusTorsion n M.lattice) := Nat.finite_of_card_ne_zero (by
    rw [natCard_torusTorsion hn]
    exact pow_ne_zero _ hn.ne')
  have sub : f.map.ker ≤ torusTorsion n M.lattice := by
    intro x hx
    rw [AddSubgroup.torsionBy.nsmul_iff, ← f.multiple_on_torus g hl,
      AddMonoidHom.mem_ker.mp hx, map_zero]
  exact Finite.of_injective (Set.inclusion sub) (Set.inclusion_injective sub)

end Hom

end Model

end Tori

end TruthMines.KugaSatakeContractions
