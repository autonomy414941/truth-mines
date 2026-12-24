module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.PeakDerivative
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Theta sections realize arbitrary first derivatives
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Theta

open TruthMines.Core.Geometry.Hodge
open Finset Filter Complex
open scoped Topology ComplexConjugate Real

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {L : Submodule ℤ V}
variable (H : HermitianPolarization L)

variable [FiniteDimensional ℂ V]

def jets (n : ℕ) : Submodule ℂ (Module.Dual ℂ V) where
  carrier := {l | ∃ f ∈ peaks H n, f 0 = 0 ∧
    HasFDerivAt (fun x => gauge H n x * f x) l.toContinuousLinearMap 0}
  zero_mem' := by
    refine ⟨0,(peaks H _).zero_mem,rfl,?_⟩
    simp only [Pi.zero_apply,mul_zero]
    exact hasFDerivAt_const _ _
  add_mem' := by
    rintro l m ⟨f,hf,hf₀,df⟩ ⟨g,hg,hg₀,dg⟩
    refine ⟨f+g,(peaks H _).add_mem hf hg,by rw [Pi.add_apply,hf₀,hg₀,add_zero],?_⟩
    simp only [Pi.add_apply,mul_add]
    exact df.add dg
  smul_mem' := by
    rintro c l ⟨f,hf,hf₀,df⟩
    refine ⟨c • f,(peaks H _).smul_mem c hf,by rw [Pi.smul_apply,hf₀,smul_zero],?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c]
    exact df.const_smul c

variable [DiscreteTopology L] {n : ℕ}

theorem direction_ne (hn : Sharp H n) {w : V} (hw : (n:ℝ) * size H w = 1) :
    ∃ l ∈ jets H n, l w ≠ 0 := by
  let f := peak H n w - peak H n (-w)
  have hf : f ∈ peaks H n := Submodule.sub_mem _ (peak_mem H _ _) (peak_mem H _ _)
  have h₀ : f 0 = 0 := by simp [f,peak_reflect]
  let g := fun x => gauge H n x * f x
  let d := fderiv ℂ g 0
  have hd : HasFDerivAt g d 0 := ((peaks_le H hn.1 hf).1 0).differentiableAt.hasFDerivAt
  refine ⟨d.toLinearMap,⟨f,hf,h₀,hd⟩,?_⟩
  let u := fun t : ℂ => gauge H n (t • w) * peak H n w (t • w)
  have hu : Differentiable ℂ u :=
    (show Differentiable ℂ (fun z => gauge H n z * peak H n w z)
      from fun z => (analytic_peak H hn.1 w z).differentiableAt).comp
      (show Differentiable ℂ (fun t : ℂ => t • w) by fun_prop)
  have eq : (g ∘ fun t : ℂ => t • w) = fun t => u t - u (-t) := by
    funext t
    simp only [Function.comp_apply,g,f,Pi.sub_apply,peak_reflect,u,neg_smul,mul_sub,
      gauge,size_neg]
  have hh := hd.comp_hasDerivAt_of_eq (0:ℂ) ((hasDerivAt_id' (0:ℂ)).smul_const w)
    (by simp)
  rw [eq,one_smul] at hh
  have hu' := (hu 0).hasDerivAt
  have he := hu'.comp_of_eq (0:ℂ) (hasDerivAt_id' (0:ℂ)).neg (by simp)
  have hx : d w = deriv u 0 - deriv u 0 * -1 := hh.unique (hu'.sub he)
  change d w ≠ 0
  have e : deriv u 0 ≠ 0 := slope_ne H hn hw
  rw [hx,mul_neg_one,sub_neg_eq_add,← two_mul]
  exact mul_ne_zero two_ne_zero e

theorem all_jets (hn : Sharp H n) : jets H n = ⊤ := by
  rw [← Submodule.span_eq (jets H n)]
  apply Submodule.span_eq_top_of_ne_zero
  intro z hz
  let t := (Real.sqrt ((n:ℝ) * size H z))⁻¹
  have e : 0 < (n:ℝ) * size H z := mul_pos (by exact_mod_cast hn.1) (size_pos H hz)
  have h : (n:ℝ) * size H (t • z) = 1 := by
    rw [size_real,show t^2 = ((n:ℝ)*size H z)⁻¹ by
      unfold t;rw [inv_pow,Real.sq_sqrt e.le],mul_left_comm,inv_mul_cancel₀ e.ne']
  obtain ⟨l,hl,he⟩ := direction_ne H hn h
  exact ⟨l,hl,fun hv => he (by rw [← Complex.coe_smul,map_smul,hv,smul_zero])⟩

end Theta

end

end TruthMines.MixedRamification
