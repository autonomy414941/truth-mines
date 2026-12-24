module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.FiniteSamples
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Evaluation on the finite-dimensional spaces of theta sections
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

def probes (V : Type) : Submodule ℂ (Module.Dual ℂ (V → ℂ)) :=
  Submodule.span ℂ (Set.range (fun x : V => (LinearMap.proj x : Module.Dual ℂ (V → ℂ))))

variable {φ : Module.Dual ℂ (V → ℂ)}

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem probe_sum {ι : Type} (hφ : φ ∈ probes V) {f : ι → V → ℂ} {g : V → ℂ}
    (hs : ∀ x, HasSum (fun i => f i x) (g x)) :
    HasSum (fun i => φ (f i)) (φ g) := by
  induction hφ using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨x,rfl⟩ := hp
    exact hs x
  | zero => simp
  | add p q _ _ hp hq => exact hp.add hq
  | smul c p _ hp => exact hp.mul_left c

def profile (n : ℕ) (φ : Module.Dual ℂ (V → ℂ)) (a : V) := conj (φ (peak H n a))

variable [FiniteDimensional ℂ V] {n : ℕ}

theorem profile_section [DiscreteTopology L] (hn : 0 < n) (hφ : φ ∈ probes V) :
    profile H n φ ∈ sections H n := by
  induction hφ using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨x,rfl⟩ := hp
    change (fun a => conj (peak H n a x)) ∈ _
    simp only [peak_conj]
    exact peak_section H hn x
  | zero =>
    unfold profile
    simp only [LinearMap.zero_apply,map_zero]
    exact (sections H n).zero_mem
  | add p q _ _ hp hq =>
    unfold profile
    simp only [LinearMap.add_apply,map_add]
    exact (sections H n).add_mem hp hq
  | smul c p _ hp =>
    unfold profile
    simp only [LinearMap.smul_apply,smul_eq_mul,map_mul]
    exact (sections H n).smul_mem (conj c) hp

theorem probe_max [DiscreteTopology L] (hL : Covered L) (hn : 0 < n) (hφ : φ ∈ probes V) :
    ∃ a, ∀ x, ‖φ (peak H n x)‖ ≤ ‖φ (peak H n a)‖ := by
  simpa only [profile,Complex.norm_conj] using section_max hL (profile_section H hn hφ)

theorem interpolate (hL : Covered L) {U : Type} [AddCommGroup U] [Module ℂ U]
    (S : U →ₗ[ℂ] (V → ℂ)) (K : U →ₗ[ℂ] ℂ) (hs : ∀ u, S u ∈ sections H n)
    (he : ∀ u, S u = 0 → K u = 0) :
    ∃ φ ∈ probes V, ∀ u, φ (S u) = K u := by
  classical
  obtain ⟨T,hT⟩ := samples H hL n
  let p : T → Module.Dual ℂ (V → ℂ) := fun t => LinearMap.proj t.val
  let q : T → Module.Dual ℂ U := fun t => (p t).comp S
  have h : ⨅ t, LinearMap.ker (q t) ≤ LinearMap.ker K := by
    intro u hu
    apply he u
    exact hT _ (hs u) (fun x hx => (Submodule.mem_iInf _).mp hu ⟨x,hx⟩)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (mem_span_of_iInf_ker_le_ker h)
  refine ⟨∑ t, c t • p t,Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨t.val,rfl⟩)),fun u => ?_⟩
  rw [← hc,LinearMap.sum_apply,LinearMap.sum_apply]
  rfl

theorem detect (hL : Covered L) {S : Submodule ℂ (V → ℂ)} (hS : S ≤ sections H n)
    {f : V → ℂ} (hf : f ∈ sections H n)
    (h : ∀ φ ∈ probes V, S ≤ LinearMap.ker φ → φ f = 0) : f ∈ S := by
  by_contra hn
  obtain ⟨ψ,hψ,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let j := (sections H n).subtype
  obtain ⟨φ,hφ,e⟩ := interpolate H hL j (ψ.comp j)
    (fun u => u.property) (fun u hu => by rw [LinearMap.comp_apply,hu,map_zero])
  apply hψ
  rw [show ψ f = φ f from (e ⟨f,hf⟩).symm]
  refine h φ hφ (fun g hg => ?_)
  change φ g = 0
  rw [show φ g = ψ g from e ⟨g,hS hg⟩]
  exact (Submodule.mem_bot ℂ).1 (hz ▸ (show ψ g ∈ S.map ψ from ⟨g,hg,rfl⟩))

end Theta

end

end TruthMines.MixedRamification
