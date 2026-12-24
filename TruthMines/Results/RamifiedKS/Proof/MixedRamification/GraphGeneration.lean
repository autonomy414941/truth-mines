module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.GraphPeaks
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.ThetaCoordinates

/-!
# A complete linear system on the graph of addition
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

variable {I : Type}

omit [NormedSpace ℂ V] in
theorem span_tensor {P : I → V → ℂ} {S : Submodule ℂ ((V × V) → ℂ)}
    (h : ∀ i j k, tensor3 (P i) (P j) (P k) ∈ S)
    {f g r : V → ℂ} (hf : f ∈ Submodule.span ℂ (Set.range P))
    (hg : g ∈ Submodule.span ℂ (Set.range P)) (hr : r ∈ Submodule.span ℂ (Set.range P)) :
    tensor3 f g r ∈ S := by
  induction hf using Submodule.span_induction with
  | zero => rw [show tensor3 0 g r = 0 by funext; simp [tensor3]];exact S.zero_mem
  | add x y _ _ hx hy =>
    rw [show tensor3 (x+y) g r = tensor3 x g r + tensor3 y g r by
      funext; simp [tensor3,add_mul]]
    exact S.add_mem hx hy
  | smul c x _ hx =>
    rw [show tensor3 (c • x) g r = c • tensor3 x g r by funext; simp [tensor3,mul_assoc]]
    exact S.smul_mem _ hx
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | zero => rw [show tensor3 (P i) 0 r = 0 by funext; simp [tensor3]];exact S.zero_mem
    | add x y _ _ hx hy =>
      rw [show tensor3 (P i) (x+y) r = tensor3 (P i) x r + tensor3 (P i) y r by
        funext; simp [tensor3,add_mul,mul_add]]
      exact S.add_mem hx hy
    | smul c x _ hx =>
      rw [show tensor3 (P i) (c • x) r = c • tensor3 (P i) x r by funext; simp [tensor3];ring]
      exact S.smul_mem _ hx
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      induction hr using Submodule.span_induction with
      | zero => rw [show tensor3 (P i) (P j) 0 = 0 by funext; simp [tensor3]];exact S.zero_mem
      | add x y _ _ hx hy =>
        rw [show tensor3 (P i) (P j) (x+y) = tensor3 (P i) (P j) x + tensor3 (P i) (P j) y by
          funext; simp [tensor3,mul_add]]
        exact S.add_mem hx hy
      | smul c x _ hx =>
        rw [show tensor3 (P i) (P j) (c • x) = c • tensor3 (P i) (P j) x by
          funext; simp [tensor3];ring]
        exact S.smul_mem _ hx
      | mem x hx =>
        obtain ⟨k,rfl⟩ := hx
        exact h i j k

def segre (P : I → V → ℂ) (i : I × I × I) := tensor3 (P i.1) (P i.2.1) (P i.2.2)

variable [FiniteDimensional ℂ V] [DiscreteTopology L] {n : ℕ} {H}

theorem Full.segre_full {P : I → V → ℂ} (hP : Full H n P) (hL : Covered L) (hn : Large H n) :
    Full (triple H) n (segre P) := by
  have := discrete_pair L
  let S := Submodule.span ℂ (Set.range (segre P))
  have hs : S ≤ peaks (triple H) n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j,k⟩,rfl⟩
    exact span_tensor (tensor3_mem H hL hn.1) (hP.mem i) (hP.mem j) (hP.mem k)
  have ht (x : V) : peak H n x ∈ Submodule.span ℂ (Set.range P) := by
    rw [show _ = peaks H n from hP]
    exact peak_mem H n x
  have he (a b c : V) : tensor3 (peak H n a) (peak H n b) (peak H n c) ∈ S :=
    span_tensor (P := P) (S := S) (fun i j k =>
      Submodule.subset_span (s := Set.range (segre P)) ⟨(i,j,k),rfl⟩) (ht a) (ht b) (ht c)
  refine le_antisymm hs (transfer (triple H) hL.pair hn.1
    (hs.trans (peaks_le _ hn.1)) (fun φ hφ hz => ?_))
  have h₀ := hn.1
  refine contract (triple H) H hL.pair h₀ hφ (show 0 < (n:ℝ)/3 by positivity)
    (hn.2 _ le_rfl) (fun a v => onto a.1 a.2 (a.1+a.2-v.val))
      (fun a => weight H n a.1 a.2 (a.1+a.2)) ?_ ?_ ?_ ?_
  · intro a
    simp [onto]
  · intro a
    simp [weight,factor]
  · intro a v
    rw [weight,norm_mul,factor_norm,one_mul,norm_exp,
      show a.1+a.2-v.val-(a.1+a.2) = -v.val by abel,size_neg]
    simp [div_eq_mul_inv]
  · intro a
    rw [(triple_probe H hn.1 hφ a.1 a.2 (a.1+a.2)).tsum_eq]
    exact hz (he _ _ _)

end Theta

end

end TruthMines.MixedRamification
