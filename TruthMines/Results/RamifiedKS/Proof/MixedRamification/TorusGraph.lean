module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.IntegralPeriods

/-!
# Realization by algebraic graphs on the period tori

The pullback identity concerns actual invariant differential forms
on the covering spaces. It determines the periods of the pullback
on every integral cycle.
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

open scoped Manifold ContDiff

def IsAnalytic (g : G.Torus →+ F.Torus) : Prop :=
  let _ := torusChartedSpace G.lattice
  let _ := torusChartedSpace F.lattice
  ContMDiff 𝓘(ℂ, Chart G.dim) 𝓘(ℂ, Chart F.dim) ω g

theorem algebraic_of_lift (P : F.Presentation) (Q : G.Presentation)
    {g : G.Torus →+ F.Torus} (L : Chart G.dim →L[ℂ] Chart F.dim)
    (e : ∀ x, g (G.quotient x) = F.quotient (L x)) :
    Graph.Algebraic Q.coords P.coords (fun a b => g a = b) := by
  obtain ⟨a,o,h⟩ := Q.projection
  apply algebraic_graph Q.group P.group G.divisible G.compact_parameter Q.analytic h g
  intro x
  obtain ⟨r,hr,ha⟩ := P.analytic (L x)
  refine ⟨r ∘ L,hr,fun i => ?_⟩
  simp only [Coordinates.pull,Function.comp_apply,e]
  exact (ha i).comp (L.analyticAt x)

/-- A graph and a positive integer denominator realizing the given
weight-one map on the invariant one-forms. The same graph is algebraic
in every pair of projective presentations. -/
def Realized (f : X →ₗ[ℚ] Y) : Prop :=
  ∃ (d : ℕ) (g : G.Torus →+ F.Torus) (L : Chart G.dim →L[ℂ] Chart F.dim),
    d ≠ 0 ∧ F.IsAnalytic G g ∧
    (∀ x, g (G.quotient x) = F.quotient (L x)) ∧
    (∀ v x, F.form v (L x) = (d : ℝ) * G.form (f.baseChange ℝ v) x) ∧
    ∀ (P : F.Presentation) (Q : G.Presentation),
      Graph.Algebraic Q.coords P.coords (fun a b => g a = b)

theorem realized (f : X →ₗ[ℚ] Y) (hf : ∀ v, f.baseChange ℝ (J v) = K (f.baseChange ℝ v)) :
    F.Realized G f := by
  obtain ⟨d,hd,hl⟩ := F.denominator G f
  let L := d • (F.complexPull G f hf).toContinuousLinearMap
  have hL (x) : L x = d • F.pull G f x := rfl
  let p : Chart G.dim →+ F.Torus := F.quotient.comp L.toAddMonoidHom
  have hker : G.lattice.toAddSubgroup ≤ p.ker := by
    intro x hx
    change F.quotient (L x) = 0
    rw [hL]
    exact (QuotientAddGroup.eq_zero_iff _).2 (hl x hx)
  let g := QuotientAddGroup.lift G.lattice.toAddSubgroup p hker
  have e (x) : g (G.quotient x) = F.quotient (L x) := rfl
  refine ⟨d,g,L,hd,torus_contMDiff_of_analytic_lift G.lattice F.lattice g L L.contDiff e,e,
    ?_,fun P Q => F.algebraic_of_lift G P Q L e⟩
  intro v x
  rw [hL,map_nsmul,pull_form,nsmul_eq_mul]

theorem form_injective : Function.Injective F.form := by
  intro v w h
  apply (F.basis.baseChange ℝ).ext_elem
  intro i
  have e := LinearMap.congr_fun h (F.cycles i)
  simpa only [form_apply,cycles,Module.Basis.map_apply,F.chart.symm_apply_apply,
    Module.Basis.dualBasis_apply] using e

end Frame

end KS

end

end TruthMines.MixedRamification
