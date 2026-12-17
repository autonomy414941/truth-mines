module

public import TruthMines.SpinResonance.Hamiltonian
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open scoped RealInnerProductSpace
variable {N : ℕ}

abbrev Frame (N : ℕ) := Spin N ≃ₗᵢ[ℂ] Spin N

/-- U reads out a state in a full orthonormal energy eigenbasis indexed
by bit strings. Both its ordering and rotations within eigenspaces are free. -/
def Diagonalizes (w : Sites N → ℝ) (U : Frame N) :=
  ∃ E : Config N → ℝ, ∀ u, U (xxz w u) = diagonal E (U u)

private theorem commutes_scalars (w : Sites N → ℝ) (a : ℂ) (u : Spin N) :
    xxz w (a • u) = a • xxz w u := by
  have hd (d : Config N → ℝ) : diagonal d (a • u) = a • diagonal d u := by
    apply PiLp.ext
    intro i
    rw [diagonal_apply, PiLp.smul_apply, PiLp.smul_apply, diagonal_apply, smul_comm]
  have hs (j : Bonds N) : swapOp j (a • u) = a • swapOp j u := by
    apply PiLp.ext
    intro i
    rfl
  simp only [xxz_action, hd, hs, smul_add, Finset.smul_sum, smul_sub]

private def hermitian (w : Sites N → ℝ) : Spin N →ₗ[ℂ] Spin N where
  toFun := xxz w
  map_add' := map_add _
  map_smul' := commutes_scalars w

private theorem hermitian_symm (w : Sites N → ℝ) : (hermitian w).IsSymmetric := by
  intro u v
  change inner ℂ (xxz w u) v = inner ℂ u (xxz w v)
  have hd (d : Config N → ℝ) : inner ℂ (diagonal d u) v = inner ℂ u (diagonal d v) := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro s _
    simp [RCLike.inner_apply, mul_assoc, mul_left_comm]
  have hs (j : Bonds N) : inner ℂ (swapOp j u) v = inner ℂ u (swapOp j v) := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simpa only [swap_apply, permute_twice] using
      Equiv.sum_comp (permute j) (fun s => inner ℂ (u s) (v (permute j s)))
  rw [xxz_action, xxz_action, inner_add_left, inner_add_right, hd, sum_inner, inner_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by
    rw [inner_sub_left, inner_sub_right, hs])

/-- Diagonalizers exist at every volume and for every field. -/
theorem exists_diagonalizer (w : Sites N → ℝ) : ∃ U, Diagonalizes w U := by
  have h := hermitian_symm w
  have hn : Module.finrank ℂ (Spin N) = Fintype.card (Config N) :=
    (EuclideanSpace.equiv (Config N) ℂ).toLinearEquiv.finrank_eq.trans (by simp)
  let e := Fintype.equivFin (Config N)
  let b := h.eigenvectorBasis hn
  refine ⟨(b.reindex e.symm).repr, fun i => h.eigenvalues hn (e i), ?_⟩
  intro u
  apply PiLp.ext
  intro i
  have he := h.eigenvectorBasis_apply_self_apply hn u (e i)
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.reindex_apply, diagonal_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.reindex_apply]
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply] at he
  simp only [Complex.real_smul, Equiv.symm_symm, b]
  exact he

def readout (U : Frame N) : Op N := U.toLinearEquiv.toLinearMap.restrictScalars ℝ

@[simp] theorem readout_apply (U : Frame N) (u : Spin N) : readout U u = U u := rfl

theorem readout_inner (U : Frame N) (u v : Spin N) : ⟪U u, U v⟫ = ⟪u,v⟫ := by
  have h := norm_sub_sq_real (U u) (U v)
  rw [← map_sub, U.norm_map, U.norm_map, U.norm_map] at h
  linarith [norm_sub_sq_real u v]

end TruthMines.SpinResonance
