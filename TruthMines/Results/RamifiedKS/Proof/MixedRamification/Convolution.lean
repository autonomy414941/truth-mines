module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Mix
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Theta multiplication by an absolutely convergent change of lattice indices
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

def shear (A : Type) [AddCommGroup A] : A × A ≃ A × A where
  toFun p := (p.1 + p.2,p.2)
  invFun p := (p.1 - p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem collect {ι κ α β : Type} {f : ι → ℂ} {g : κ → ℂ}
    (hf : Summable f) (hg : Summable g) (e : α × β ≃ ι × κ)
    {A : α → ℂ} {B : α → β → ℂ}
    (h : ∀ a b, f (e (a,b)).1 * g (e (a,b)).2 = A a * B a b) :
    HasSum (fun a => A a * ∑' b, B a b) ((∑' i, f i) * ∑' j, g j) := by
  let F := fun p : ι × κ => f p.1 * g p.2
  have hF : Summable F := summable_mul_of_summable_norm hf.norm hg.norm
  have ht : Summable (fun p : α × β => F (e p)) := e.summable_iff.mpr hF
  have he (a : α) : A a * ∑' b, B a b = ∑' b, F (e (a,b)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun b => (h a b).symm
  rw [tsum_mul_tsum_of_summable_norm hf.norm hg.norm,← e.tsum_eq F,ht.tsum_prod]
  simpa only [he] using ht.prod.hasSum

variable [FiniteDimensional ℂ V] [DiscreteTopology L]

theorem peak_mul {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (b a z : V) :
    HasSum (fun v : L => coeff H n m b a v * peak H (n+m) (mix n m (b-v.val) a) z)
      (peak H n b z * peak H m a z) :=
  collect (summable_piece H hn b z) (summable_piece H hm a z) (shear L)
    (A := coeff H n m b a) (B := fun v => piece H (n+m) (mix n m (b-v.val) a) z)
    (piece_mix H hn b a z)

end Theta

end

end TruthMines.MixedRamification
