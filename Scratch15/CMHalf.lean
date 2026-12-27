module

public import Scratch15.CMTrace
public import Mathlib.Tactic.Module

/-! Splitting the two signs of minus left i times right i.
Only the commutation relations on the J-span are used. -/

public section
noncomputable section

open Submodule
open scoped RealInnerProductSpace
set_option autoImplicit false

namespace Projection.CM

variable {H V : Type*} [AddCommGroup H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (A : Action H V) (p : Phase H)

structure Frames (A : Action H V) where
  L : Module.End ℝ V
  R : Module.End ℝ V
  J : Module.End ℝ V
  ll : ∀ x, L (L x) = -x
  rr : ∀ x, R (R x) = -x
  jj : ∀ x, J (J x) = -x
  lr : ∀ x, L (R x) = R (L x)
  jr : ∀ x, J (R x) = R (J x)
  jl : ∀ x, J (L x) = - L (J x)
  lT : ∀ g x, L (A.T g x) = A.T g (L x)
  rT : ∀ g x, R (A.T g x) = A.T g (R x)
  jT : ∀ g x, J (A.T g x) = A.T g (J x)

theorem Action.commute {A : Action H V} {p : Phase H}
    (f : Module.End ℝ V) (hf : ∀ g x, f (A.T g x) = A.T g (f x))
    {x : V} (hx : x ∈ A.plane p) : f x ∈ A.plane p := by
  intro g
  rw [← hf, ← hf, ← map_add, hx g, map_smul]

namespace Frames

variable {A p} (F : Frames A)

def axes (p : Phase H) : Submodule ℝ V :=
  A.plane p ⊓ LinearMap.ker (F.L - F.R)

theorem mem {x : V} :
    x ∈ F.axes p ↔ x ∈ A.plane p ∧ F.L x = F.R x := by
  simp only [axes, mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]

theorem split : A.plane p ≤ F.axes p ⊔ (F.axes p).map F.J := by
  intro x hx
  have hrl := Action.commute F.R F.rT hx
  have hlr := Action.commute F.L F.lT hrl
  have h : F.L (F.L (F.R x)) = -F.R x := F.ll _
  have h' : F.R (F.L (F.R x)) = -F.L x := by
    rw [← F.lr, F.rr, map_neg]
  have hu : x - F.L (F.R x) ∈ F.axes p := by
    refine F.mem.mpr ⟨(A.plane p).sub_mem hx hlr, ?_⟩
    rw [map_sub, map_sub, h, h']
    abel
  have hw : F.J (x + F.L (F.R x)) ∈ F.axes p := by
    refine F.mem.mpr ⟨Action.commute F.J F.jT ((A.plane p).add_mem hx hlr), ?_⟩
    rw [← F.jr, ← neg_eq_iff_eq_neg.mpr (F.jl _), map_add F.L, map_add F.R, h, h']
    simp only [map_add, map_neg]
    abel
  refine mem_sup.mpr ⟨(2⁻¹ : ℝ) • (x - F.L (F.R x)), smul_mem _ _ hu,
    (2⁻¹ : ℝ) • (x + F.L (F.R x)), ?_, ?_⟩
  · refine mem_map.mpr ⟨-(2⁻¹ : ℝ) • F.J (x + F.L (F.R x)), smul_mem _ _ hw, ?_⟩
    rw [map_smul, F.jj, smul_neg, neg_smul, neg_neg]
  · module

variable [FiniteDimensional ℝ V]

theorem half : Module.finrank ℝ (A.plane p) ≤ 2 * Module.finrank ℝ (F.axes p) := by
  have h := finrank_mono (F.split (p := p))
  have h' := finrank_sup_add_finrank_inf_eq (F.axes p) ((F.axes p).map F.J)
  have h'' := finrank_map_le F.J (F.axes p)
  omega

theorem trace_bound {ι : Type*} [Fintype ι] (v : ι → V) (hv : LinearIndependent ℝ v)
    (m : ℝ) (h : ∀ a, ∑ i, ⟪A.T a (v i), v i⟫ = m * p.c a) :
    Fintype.card ι ≤ 2 * Module.finrank ℝ (F.axes p) := by
  let w : ι → A.plane p := fun i => ⟨v i, A.trace_plane p v m h i⟩
  have hw : LinearIndependent ℝ w := LinearIndependent.of_comp (A.plane p).subtype hv
  exact hw.fintype_card_le_finrank.trans F.half

end Frames
end Projection.CM
