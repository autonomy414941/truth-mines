module

public import TruthMines.Results.ParityPolicy.Motion
public import Mathlib.RingTheory.Polynomial.Basic

/-!
Binary linear systems for polynomial kernels. A window of e coefficients
in each of n entries has dimension ne. Successive extraction of constant
terms controls the dimension of the solutions in any such window.
-/

@[expose] public section

open Matrix Polynomial Module TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

variable {ι : Type} [Fintype ι]

theorem window_dim (ι : Type) [Fintype ι] (e : ℕ) :
    finrank Bit (window ι e) = Fintype.card ι * e := by
  let : Module.Finite Bit (degreeLT Bit e) := Module.Finite.equiv (degreeLTEquiv Bit e).symm
  rw [(windowEquiv ι e).finrank_eq, finrank_pi_fintype]
  simp [(degreeLTEquiv Bit e).finrank_eq]

theorem mem_solutions {A : Matrix ι ι Poly} {e : ℕ} {v : Vec ι} :
    v ∈ solutions A e ↔ v ∈ window ι e ∧ A *ᵥ v = 0 := Iff.rfl

private def shift (ι : Type) : Vec ι →ₗ[Bit] Vec ι :=
  (LinearMap.lsmul Poly (Vec ι) X).restrictScalars Bit

private theorem strip_constant (A : Matrix ι ι Poly) (e : ℕ) :
    solutions A (e+1) ⊓ LinearMap.ker (residue ι) ≤ (solutions A e).map (shift ι) := by
  rintro v ⟨hv,h0⟩
  obtain ⟨hd,hk⟩ := mem_solutions.mp hv
  have hx (i : ι) : ∃ p : Poly, v i = X * p := X_dvd_iff.mpr (congrFun
    (show residue ι v = 0 from h0) i)
  choose w hw using hx
  have he : v = (X : Poly) • w := by
    funext i; rw [Pi.smul_apply,smul_eq_mul]; exact hw i
  refine ⟨w,mem_solutions.mpr ⟨mem_window.mpr ?_,?_⟩,he.symm⟩
  · intro i
    by_cases h : w i = 0
    · simp [h]
    · have h' := mem_window_succ.mp hd i
      rw [hw,natDegree_X_mul h] at h'
      exact (natDegree_lt_iff_degree_lt h).mp h'
  · rw [he,Matrix.mulVec_smul] at hk
    exact (smul_eq_zero.mp hk).resolve_left X_ne_zero

private theorem solutions_mono (A : Matrix ι ι Poly) (e : ℕ) :
    solutions A e ≤ solutions A (e+1) := by
  unfold solutions
  apply inf_le_inf_right
  intro v hv
  exact mem_window.mpr fun i => (mem_window.mp hv i).trans (by exact_mod_cast Nat.lt_succ_self e)

theorem solutions_upper (A : Matrix ι ι Poly) (e : ℕ) :
    finrank Bit (solutions A e) ≤ e * finrank Bit (binarySpace A e) := by
  induction e with
  | zero =>
    have h := Submodule.finrank_mono (show solutions A 0 ≤ window ι 0 from inf_le_left)
    simpa [window_dim] using h
  | succ e ih =>
    have h₁ := (Submodule.finrank_mono (strip_constant A e)).trans
      (Submodule.finrank_map_le _ _)
    have h₂ : binarySpace A e ≤ binarySpace A (e+1) :=
      Submodule.map_mono (solutions_mono A e)
    have h₃ := ih.trans (Nat.mul_le_mul_left _ (Submodule.finrank_mono h₂))
    rw [← (residue ι).finrank_map_add_finrank_inf_ker, Nat.succ_mul, add_comm]
    exact Nat.add_le_add_right (h₁.trans h₃) _

end

end TruthMines.ParityPolicy
