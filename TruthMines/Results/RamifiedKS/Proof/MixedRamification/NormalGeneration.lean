module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Convolution
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.PeakSpan

/-!
# Generation of higher powers by the fixed large degree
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

variable [FiniteDimensional ℂ V] [DiscreteTopology L] {n m : ℕ}

theorem probe_product (hn : 0 < n) (hm : 0 < m)
    {φ : Module.Dual ℂ (V → ℂ)} (hφ : φ ∈ probes V) (b a : V) :
    HasSum (fun v : L => coeff H n m b a v *
      φ (peak H (n+m) (mix n m (b-v.val) a))) (φ (peak H n b * peak H m a)) := by
  have e := probe_sum hφ (f := fun v : L =>
    coeff H n m b a v • peak H (n+m) (mix n m (b-v.val) a))
    (g := peak H n b * peak H m a) (peak_mul H hn hm b a)
  simpa only [map_smul,smul_eq_mul] using e

theorem peak_product (hL : Covered L) (hn : 0 < n) (hm : 0 < m) (b a : V) :
    peak H n b * peak H m a ∈ peaks H (n+m) := by
  refine detect H hL (peaks_le H (by omega : 0 < n+m))
    (section_mul (peak_section H hn b) (peak_section H hm a)) ?_
  intro φ hφ he
  rw [← (probe_product H hn hm hφ b a).tsum_eq]
  have e (c : V) : φ (peak H (n+m) c) = 0 := he (peak_mem H _ c)
  simp [e]

theorem peaks_mul (hL : Covered L) (hn : 0 < n) (hm : 0 < m)
    {f g : V → ℂ} (hf : f ∈ peaks H n) (hg : g ∈ peaks H m) :
    f*g ∈ peaks H (n+m) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨b,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨a,rfl⟩ := hg
      exact peak_product H hL hn hm b a
    | zero => simp
    | add p q _ _ hp hq => rw [mul_add]; exact Submodule.add_mem _ hp hq
    | smul c p _ hp => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hp
  | zero => simp
  | add p q _ _ hp hq => rw [add_mul]; exact Submodule.add_mem _ hp hq
  | smul c p _ hp => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hp

theorem diagonal_span (hL : Covered L) (hn : Large H n) (hm : n ≤ m)
    {S : Submodule ℂ (V → ℂ)} (hS : S ≤ sections H (n+m))
    (h : ∀ a, peak H n a * peak H m a ∈ S) :
    peaks H (n+m) ≤ S := by
  have h₀ := hn.1
  have h₁ := rate_ge h₀ hm
  have ht : 0 < rate n m := (show 0 < (n:ℝ)/3 by positivity).trans_le h₁
  refine transfer H hL (by omega) hS (fun φ hφ he => ?_)
  refine contract H H hL (by omega) hφ ht (hn.2 _ h₁) (fun a v => mix n m (a-v.val) a)
    (fun a => coeff H n m a a) ?_ ?_ ?_ ?_
  · intro a
    simp [mix]
  · intro a
    simp [coeff,factor]
  · intro a v
    rw [coeff_norm,show a-v.val-a = -v.val by abel,size_neg]
  · intro a
    rw [(probe_product H h₀ (by omega : 0 < m) hφ a a).tsum_eq]
    exact he (h a)

theorem generated (hL : Covered L) (hn : Large H n) (hm : n ≤ m)
    {S : Submodule ℂ (V → ℂ)} (h : ∀ a, peak H n a * peak H m a ∈ S) :
    peaks H (n+m) ≤ S := by
  have h₀ := hn.1
  refine le_trans (diagonal_span H hL hn hm (S := S ⊓ sections H (n+m)) inf_le_right ?_)
    inf_le_left
  exact fun a => ⟨h a,section_mul (peak_section H h₀ _) (peak_section H (by omega) _)⟩

end Theta

end

end TruthMines.MixedRamification
