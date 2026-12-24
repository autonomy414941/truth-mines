module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.ThetaCoordinates

/-!
# Separation of all cosets in a single degree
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

variable {I : Type} {n k : ℕ} {P : I → V → ℂ}

theorem Large.mono {H : HermitianPolarization L} (hn : Large H n) (h : n ≤ k) :
    Large H k := by
  refine ⟨hn.1.trans_le h,fun t ht => hn.2 _ (le_trans ?_ ht)⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem scale_eq {x y : V} {c : ℂ} (he : coord P x = c • coord P y)
    {f : V → ℂ} (h : f ∈ liftable P k) : f x = c^k * f y := by
  obtain ⟨q,hq⟩ := h
  have e := hq x 1
  rw [one_smul,one_pow,one_mul,he,hq] at e
  exact e.symm

variable [FiniteDimensional ℂ V] [DiscreteTopology L] {H}

theorem Full.separates (hP : Full H n P) (hL : Covered L) (hn : Large H n)
    {x y : V} {c : ℂ} (he : coord P x = c • coord P y) : x-y ∈ L := by
  by_contra h
  obtain ⟨m,hm⟩ := eventually_atTop.1
    ((peak_decay H h).norm.eventually (gt_mem_nhds
      (show ‖(0:ℂ)‖ < 1/2 by norm_num)))
  let k := m+1
  have e : m ≤ k*n := (Nat.le_succ m).trans (Nat.le_mul_of_pos_right k hn.1)
  have hd := hn.mono (Nat.le_mul_of_pos_left n (Nat.succ_pos m))
  have hxy : ‖peak H (k*n) x y‖ < 1/2 := hm _ e
  have hyx : ‖peak H (k*n) y x‖ < 1/2 := by rw [← peak_conj,Complex.norm_conj];exact hxy
  have eq (a : V) : peak H (k*n) a x = c^k * peak H (k*n) a y :=
    scale_eq he (hP.powers hL hn (Nat.succ_pos m) (peak_mem H _ a))
  have h₁ := peak_diag H hd x
  have h₂ := peak_diag H hd y
  rw [eq x,norm_mul] at h₁
  rw [eq y,norm_mul] at hyx
  rcases le_total ‖c^k‖ 1 with h'|h'
  · exact (not_lt_of_ge ((mul_le_of_le_one_left (norm_nonneg _) h').trans hxy.le)) h₁
  · exact (not_lt_of_ge (h₂.le.trans (le_mul_of_one_le_left (norm_nonneg _) h'))) hyx

theorem Full.periodic (hP : Full H n P) (hn : 0 < n)
    (x : V) (w : L) : coord P (x+w.val) = factor H n w x • coord P x := by
  funext i
  exact (peaks_le H hn (hP.mem i)).2 x w

theorem Full.holomorphic (hP : Full H n P) (hn : 0 < n) (i : I) (x : V) :
    AnalyticAt ℂ (fun z => gauge H n z * P i z) x :=
  (peaks_le H hn (hP.mem i)).1 x

theorem exists_coordinates (H : HermitianPolarization L) (hL : Covered L) (hn : 0 < n) :
    ∃ (d : ℕ) (P : Fin d → V → ℂ), Full H n P := by
  have := finite_peaks H hL hn
  let b := Module.finBasis ℂ (peaks H n)
  refine ⟨_,fun i => (b i).val,?_⟩
  have hh := congrArg (Submodule.map (peaks H n).subtype) b.span_eq
  rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,
    ← Set.range_comp] at hh
  exact hh

end Theta

end

end TruthMines.MixedRamification
