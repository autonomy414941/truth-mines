import TruthMines.PartitionStability.Mix
import Mathlib.LinearAlgebra.Lagrange

/-! Simultaneous recovery of independent blocks using a power basis. -/

open Finset Polynomial Module

namespace TruthMines.PartitionStability

noncomputable section

variable {K L E I J : Type} [Field K] [Field L] [Field E] [Algebra K E] [Algebra K L]
  [Fintype I] [Fintype J] {n : ℕ}

/-- Vanishing after mixing implies vanishing separately on each block. -/
def Copies (n : ℕ) (K : Type) [Field K] [Algebra K E] (w : I → E) : Prop :=
  ∀ (ι ο : Type) [Fintype ι] (T : Tensor n ι ο K) (x : Fin n → I × ι → K) (o : ο),
    contract (change E T) (mix w x) o = 0 →
    ∀ b : I, contract T (fun i j => x i (b,j)) o = 0

theorem interpolate [Infinite K] (P : PowerBasis K E) (m : ℕ) (hd : n*(m-1) < P.dim) :
    ∃ w : Fin m → E, Copies n K w := by
  let v (i : Fin m) := Infinite.natEmbedding K i.val
  have hv : Set.InjOn v ↑(univ : Finset (Fin m)) :=
    fun _ _ _ _ h => Fin.ext ((Infinite.natEmbedding K).injective h)
  let B := Lagrange.basis univ v
  refine ⟨fun b => aeval P.gen (B b),?_⟩
  intro ι ο _ T x o h b
  let Y (i : Fin n) (j : ι) := ∑ k, C (x i (k,j)) * B k
  let F : K[X] := ∑ f, C (T f o) * ∏ i, Y i (f i)
  have he : aeval P.gen F = 0 := by
    simpa only [F,Y,map_sum,map_mul,map_prod,aeval_C,contract,change,mix,Algebra.smul_def]
      using h
  have hy (i j) : (Y i j).natDegree ≤ m-1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_le _ _).trans ?_
    simp only [B, Lagrange.natDegree_basis hv (mem_univ k),card_univ,Fintype.card_fin,le_refl]
  have hf : F.natDegree ≤ n*(m-1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun f _ => (natDegree_C_mul_le _ _).trans
      ((natDegree_prod_le _ _).trans ?_)
    exact (sum_le_sum (s := univ) (fun i _ => hy i (f i))).trans (by simp)
  have hz : F = 0 := by
    by_contra hn
    have hh := natDegree_le_of_dvd (minpoly.dvd K P.gen he) hn
    rw [P.natDegree_minpoly] at hh
    exact hd.not_ge (hh.trans hf)
  have hu (i j) : evalRingHom (v b) (Y i j) = x i (b,j) := by
    rw [show Y i j = _ from rfl, map_sum,sum_eq_single b]
    · simp [B,Lagrange.eval_basis_self hv (mem_univ b)]
    · intro k _ hkb
      simp [B,Lagrange.eval_basis_of_ne hkb (mem_univ b)]
    · simp
  have ht := congrArg (evalRingHom (v b)) hz
  simp only [F,map_sum,map_mul,map_prod,hu,map_zero] at ht
  simpa [contract] using ht

theorem simple_copies [Infinite K] [FiniteDimensional K E] (hn : 0 < n) (P : PowerBasis K E) :
    ∃ (m : ℕ) (_ : Nonempty (Fin m)) (w : Fin m → E), Copies n K w ∧
      finrank K E ≤ n * m := by
  let m := (P.dim-1)/n+1
  have hd := finrank_pos (R := K) (M := E)
  rw [P.finrank] at hd
  have h : n*(m-1) < P.dim := by
    rw [show m - 1 = (P.dim-1)/n by rfl]
    exact lt_of_le_of_lt (Nat.mul_div_le _ _) (by omega)
  obtain ⟨w,hw⟩ := interpolate P m h
  have ht := Nat.lt_mul_div_succ (P.dim-1) hn
  exact ⟨m,⟨⟨0,Nat.succ_pos _⟩⟩,w,hw,by rw [P.finrank]; unfold m; omega⟩

theorem Copies.comp [Algebra L E] [IsScalarTower K L E] {u : I → L} {v : J → E}
    (hu : Copies n K u) (hv : Copies n L v) :
    Copies n K (fun a : I × J => u a.1 • v a.2) := by
  intro ι ο _ T x o h b
  let y (i : Fin n) (t : J × ι) := ∑ a, x i ((a,t.1),t.2) • u a
  have hm : mix v y = mix (fun a : I × J => u a.1 • v a.2) x := by
    funext i j
    simp only [mix, y, Fintype.sum_prod_type, sum_smul, smul_assoc]
    exact sum_comm
  have he : change E (change L T) = change E T := by
    funext f k
    exact (IsScalarTower.algebraMap_apply K L E _).symm
  have hs := hv ι ο (change L T) y o (by rw [hm,he]; exact h) b.2
  exact hu ι ο T (fun i t => x i ((t.1,b.2),t.2)) o hs b.1

end
end TruthMines.PartitionStability
