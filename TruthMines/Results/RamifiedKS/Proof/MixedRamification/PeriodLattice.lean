module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.TorusFrame
public import TruthMines.Core.Geometry.Hodge.ComplexTori.Morphisms

/-!
# The cohomological torus of a real complex structure

The rational basis fixes an integral lattice on the real dual. The
resulting period coordinates and invariant one-forms are related by
the evaluation pairing.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open Graph Module
open scoped TensorProduct

variable {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

open TruthMines.Core.Geometry.Hodge

variable {J : Module.End ℝ (ℝ ⊗[ℚ] X)} {K : Module.End ℝ (ℝ ⊗[ℚ] Y)}

namespace Frame

variable (F : Frame X J) (G : Frame Y K)

def cycles : Module.Basis (Fin F.rank) ℝ (Chart F.dim) :=
  (F.basis.baseChange ℝ).dualBasis.map F.chart

def lattice := Submodule.span ℤ (Set.range F.cycles)

instance : DiscreteTopology F.lattice := by unfold lattice; infer_instance

instance : IsZLattice ℝ F.lattice := by unfold lattice; infer_instance

abbrev Torus := ComplexTorus F.lattice

def quotient : Chart F.dim →+ F.Torus := QuotientAddGroup.mk' F.lattice.toAddSubgroup

theorem compact_parameter : CompactParameter F.quotient := by
  let r := ∑ i, ‖F.cycles i‖
  refine ⟨Metric.closedBall 0 r,isCompact_closedBall _ _,fun t => ?_⟩
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨ZSpan.fract F.cycles x,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact ZSpan.norm_fract_le _ _
  · have e : F.quotient (ZSpan.floor F.cycles x) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 (ZSpan.floor F.cycles x).property
    rw [ZSpan.fract_apply,map_sub,e,sub_zero]
    rfl

theorem divisible : DivisibleSource F.Torus := by
  intro n hn t
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨F.quotient ((n : ℝ)⁻¹ • x),?_⟩
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀
    (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn.ne')]
  rfl

def form (v : ℝ ⊗[ℚ] X) : Chart F.dim →ₗ[ℝ] ℝ :=
  (Module.Dual.eval ℝ (ℝ ⊗[ℚ] X) v).comp F.chart.symm.toLinearMap

theorem form_apply (v : ℝ ⊗[ℚ] X) (x : Chart F.dim) :
    F.form v x = F.chart.symm x v := rfl

theorem cycles_repr (x : Chart F.dim) (i : Fin F.rank) :
    F.cycles.repr x i = F.form (1 ⊗ₜ[ℚ] F.basis i) x := by
  rw [cycles,Module.Basis.map_repr,LinearEquiv.trans_apply,
    Module.Basis.dualBasis_repr,
    Module.Basis.baseChange_apply,form_apply]

theorem complex_pullback (v : ℝ ⊗[ℚ] X) (x : Chart F.dim) :
    F.form (J v) x = F.form v (Complex.I • x) := by
  have e := F.mul_I (F.chart.symm x)
  rw [F.chart.apply_symm_apply] at e
  rw [← e,form_apply,form_apply,F.chart.symm_apply_apply]
  rfl

structure Presentation where
  count : ℕ
  coords : Coordinates (Fin count) F.Torus
  group : ProjectiveGroup coords
  analytic : Holomorphic coords F.quotient
  projection : ∃ (a : Fin F.dim → Fin count) (o : Fin count), Projects coords a o

end Frame

end KS

end

end TruthMines.MixedRamification
