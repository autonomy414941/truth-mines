module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.AnalyticPeak
public import Mathlib.Analysis.Complex.Schwarz

/-!
# Theta sections on the universal cover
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

open Metric

def Covered (L : Submodule ℤ V) : Prop :=
  ∃ s : Set V, IsCompact s ∧ ∀ x : V, ∃ y ∈ s, x-y ∈ L

omit [NormedSpace ℂ V] in
theorem Covered.maximum {f : V → ℝ} (hL : Covered L) (hf : Continuous f)
    (he : ∀ (x : V) (w : L), f (x+w.val) = f x) : ∃ a, ∀ x, f x ≤ f a := by
  obtain ⟨s,hs,h⟩ := hL
  obtain ⟨y,hy,_⟩ := h 0
  obtain ⟨a,_,ha⟩ := hs.exists_isMaxOn ⟨y,hy⟩ hf.continuousOn
  refine ⟨a,fun x => ?_⟩
  obtain ⟨z,hz,hw⟩ := h x
  have e := he z ⟨x-z,hw⟩
  change f (z+(x-z)) = f z at e
  rw [add_sub_cancel] at e
  exact e.le.trans (ha hz)

def sections (n : ℕ) : Submodule ℂ (V → ℂ) where
  carrier := {f | (∀ x, AnalyticAt ℂ (fun z => gauge H n z * f z) x) ∧
    ∀ (x : V) (w : L), f (x+w.val) = factor H n w x * f x}
  zero_mem' := by
    constructor
    · intro x
      simp only [Pi.zero_apply,mul_zero]
      exact analyticAt_const
    · simp
  add_mem' := by
    intro f g hf hg
    constructor
    · intro x
      simp only [Pi.add_apply,mul_add]
      exact (hf.1 x).add (hg.1 x)
    · intro x w
      rw [Pi.add_apply,Pi.add_apply,hf.2,hg.2,mul_add]
  smul_mem' := by
    intro c f hf
    constructor
    · intro x
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c]
      exact (analyticAt_const (v := c)).fun_mul (hf.1 x)
    · intro x w
      rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hf.2,mul_left_comm]

variable {H} {n m : ℕ} {f g : V → ℂ}

theorem section_mul (hf : f ∈ sections H n) (hg : g ∈ sections H m) :
    f*g ∈ sections H (n+m) := by
  constructor
  · intro x
    simp only [Pi.mul_apply,gauge_add,mul_mul_mul_comm (gauge H n _) (gauge H m _)]
    exact (hf.1 x).fun_mul (hg.1 x)
  · intro x w
    rw [Pi.mul_apply,Pi.mul_apply,hf.2,hg.2,mul_mul_mul_comm,factor,factor,factor,
      Nat.cast_add,add_mul,Complex.exp_add]

variable [FiniteDimensional ℂ V]

theorem continuous_section (hf : f ∈ sections H n) : Continuous f := by
  have h : Continuous (fun z => gauge H n z * f z) :=
    continuous_iff_continuousAt.2 fun x => (hf.1 x).continuousAt
  have e : Continuous (gauge H n) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_size H)))
  refine (h.div e (gauge_ne H n)).congr ?_
  intro x
  exact mul_div_cancel_left₀ _ (gauge_ne H n x)

theorem section_max (hL : Covered L) (hf : f ∈ sections H n) : ∃ a, ∀ x, ‖f x‖ ≤ ‖f a‖ :=
  hL.maximum (continuous_section hf).norm fun x w => by rw [hf.2,norm_mul,factor_norm,one_mul]

variable (H)

theorem peak_section [DiscreteTopology L] (hn : 0 < n) (a : V) :
    peak H n a ∈ sections H n := ⟨analytic_peak H hn a,peak_shift H n a⟩

end Theta

end

end TruthMines.MixedRamification
