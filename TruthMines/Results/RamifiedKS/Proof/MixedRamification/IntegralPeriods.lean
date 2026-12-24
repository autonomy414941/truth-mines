module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.PeriodLattice
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Marking

/-!
# Rational maps and integral periods

Taking the transpose on the covering spaces realizes the specified
pullback on one-forms. A common denominator depends only on the two
rational bases and the rational map.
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

def pull (f : X →ₗ[ℚ] Y) : Chart G.dim →ₗ[ℝ] Chart F.dim :=
  F.chart.toLinearMap.comp ((f.baseChange ℝ).dualMap.comp G.chart.symm.toLinearMap)

theorem pull_apply (f : X →ₗ[ℚ] Y) (x : Chart G.dim) :
    F.pull G f x = F.chart ((f.baseChange ℝ).dualMap (G.chart.symm x)) := rfl

theorem pull_form (f : X →ₗ[ℚ] Y) (v : ℝ ⊗[ℚ] X) (x : Chart G.dim) :
    F.form v (F.pull G f x) = G.form (f.baseChange ℝ v) x := by
  rw [form_apply,pull_apply,F.chart.symm_apply_apply]
  rfl

theorem pull_I (f : X →ₗ[ℚ] Y) (hf : ∀ v, f.baseChange ℝ (J v) = K (f.baseChange ℝ v))
    (x : Chart G.dim) :
    F.pull G f (Complex.I • x) = Complex.I • F.pull G f x := by
  have e := G.mul_I (G.chart.symm x)
  rw [G.chart.apply_symm_apply] at e
  rw [← e,pull_apply,G.chart.symm_apply_apply,pull_apply,← F.mul_I]
  apply congrArg F.chart
  apply LinearMap.ext
  intro u
  exact congrArg (G.chart.symm x) (hf u).symm

def complexPull (f : X →ₗ[ℚ] Y) (hf : ∀ v, f.baseChange ℝ (J v) = K (f.baseChange ℝ v)) :
    Chart G.dim →ₗ[ℂ] Chart F.dim where
  toFun := F.pull G f
  map_add' := map_add _
  map_smul' := by
    intro c x
    change F.pull G f (c • x) = c • F.pull G f x
    rw [← c.re_add_im,add_smul,add_smul,mul_smul,mul_smul,Complex.coe_smul,
      Complex.coe_smul,Complex.coe_smul,Complex.coe_smul,map_add,map_smul,map_smul,
      pull_I F G f hf]

theorem form_cycles (u : X) (i : Fin F.rank) :
    F.form (1 ⊗ₜ[ℚ] u) (F.cycles i) = (F.basis.repr u i : ℝ) := by
  rw [form_apply,cycles,Module.Basis.map_apply,F.chart.symm_apply_apply,
    Module.Basis.dualBasis_apply,Module.Basis.baseChange_repr_tmul,Rat.smul_def,mul_one]

theorem pull_cycles (f : X →ₗ[ℚ] Y) (i : Fin F.rank) (j : Fin G.rank) :
    F.cycles.repr (F.pull G f (G.cycles j)) i = (G.basis.repr (f (F.basis i)) j : ℝ) := by
  rw [cycles_repr,pull_form,LinearMap.baseChange_tmul,form_cycles]

theorem denominator (f : X →ₗ[ℚ] Y) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ x ∈ G.lattice, d • F.pull G f x ∈ F.lattice := by
  obtain ⟨d,v,hd,hv⟩ := clear (fun ij : Fin F.rank × Fin G.rank =>
    G.basis.repr (f (F.basis ij.1)) ij.2)
  refine ⟨d,hd,?_⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem u h =>
    obtain ⟨j,rfl⟩ := h
    rw [lattice,Module.Basis.mem_span_iff_repr_mem]
    intro i
    refine ⟨v (i,j),?_⟩
    rw [map_nsmul,Finsupp.coe_nsmul,Pi.smul_apply,pull_cycles,nsmul_eq_mul]
    change (v (i,j) : ℝ) = _
    exact_mod_cast (hv (i,j)).symm
  | zero => simp
  | add u v _ _ hu hv =>
    rw [map_add,smul_add]
    exact F.lattice.add_mem hu hv
  | smul n u _ hu =>
    rw [map_zsmul,smul_comm]
    exact F.lattice.smul_mem n hu

end Frame

end KS

end

end TruthMines.MixedRamification
