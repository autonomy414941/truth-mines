module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Probes
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.CentralTerm

/-!
# The span of the peak sections and separation by evaluation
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

def peaks (n : ℕ) : Submodule ℂ (V → ℂ) :=
  Submodule.span ℂ (Set.range (peak H n))

theorem peak_mem (n : ℕ) (a : V) : peak H n a ∈ peaks H n :=
  Submodule.subset_span (Set.mem_range_self _)

variable [FiniteDimensional ℂ V] [DiscreteTopology L] {n : ℕ}

theorem peaks_le (hn : 0 < n) : peaks H n ≤ sections H n :=
  Submodule.span_le.mpr <| by
    rintro _ ⟨a,rfl⟩
    exact peak_section H hn a

theorem finite_peaks (hL : Covered L) (hn : 0 < n) : FiniteDimensional ℂ (peaks H n) := by
  have := finite_sections H hL n
  exact Submodule.finiteDimensional_of_le (peaks_le H hn)

theorem transfer {S : Submodule ℂ (V → ℂ)} (hL : Covered L) (hn : 0 < n)
    (h : S ≤ sections H n)
    (he : ∀ φ ∈ probes V, S ≤ LinearMap.ker φ → ∀ a, φ (peak H n a) = 0) :
    peaks H n ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact detect H hL h (peak_section H hn a) fun φ hφ hz => he φ hφ hz a

omit [FiniteDimensional ℂ V] [DiscreteTopology L] in
theorem peaks_vanish {φ : Module.Dual ℂ (V → ℂ)} (hz : ∀ a, φ (peak H n a) = 0) :
    peaks H n ≤ LinearMap.ker φ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact hz a

theorem contract {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {M : Submodule ℤ W} [DiscreteTopology M]
    (K : HermitianPolarization M) (hL : Covered L) (hn : 0 < n)
    {φ : Module.Dual ℂ (V → ℂ)} (hφ : φ ∈ probes V) {t : ℝ} (ht : 0 < t)
    (he : tail K t < 1/2) (a : V → M → V) (c : V → M → ℂ)
    (ha : ∀ b, a b 0 = b) (hc : ∀ b, c b 0 = 1)
    (hnorm : ∀ b v, ‖c b v‖ = Real.exp (-t * size K v))
    (hs : ∀ b, ∑' v, c b v * φ (peak H n (a b v)) = 0) :
    ∀ b, φ (peak H n b) = 0 := by
  obtain ⟨b,hb⟩ := probe_max H hL hn hφ
  let f := fun v : M => c b v * φ (peak H n (a b v))
  have hv : ∀ v, ‖f v‖ ≤ Real.exp (-t*size K v) * ‖φ (peak H n b)‖ := by
    intro v
    unfold f
    rw [norm_mul,hnorm]
    exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le
  have e := central_estimate K ht hv
  unfold f at e
  rw [hs,ha,hc,one_mul,zero_sub,norm_neg] at e
  intro z
  exact norm_le_zero_iff.mp ((hb z).trans (by nlinarith [norm_nonneg (φ (peak H n b))]))

end Theta

end

end TruthMines.MixedRamification
