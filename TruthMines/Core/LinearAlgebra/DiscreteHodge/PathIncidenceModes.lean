module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Ring

/-!
# Oriented path incidence and open-boundary modes

One-dimensional factors for the Hodge Laplacians of rectangular lattice boxes.
There are `n+1` vertices and `n` open edges, with unit weights.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.LinearAlgebra.DiscreteHodge

open Matrix
open scoped Matrix

/-- The difference from the lower endpoint to the upper endpoint of each open edge. -/
noncomputable def pathIncidence (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  fun e v => (if v = e.succ then 1 else 0) - (if v = e.castSucc then 1 else 0)

theorem pathIncidence_mulVec {n : ℕ} (f : Fin (n + 1) → ℝ) (e : Fin n) :
    (pathIncidence n *ᵥ f) e = f e.succ - f e.castSucc := by
  classical
  simp [pathIncidence, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul]

/-- The vertex cosine mode before normalization. -/
noncomputable def pathVertexCos (n : ℕ) (θ : ℝ) : Fin (n + 1) → ℝ :=
  fun i => Real.cos (θ * ((i.1 : ℝ) + 1 / 2))

/-- The edge sine mode before normalization, with edge index shifted by one. -/
noncomputable def pathEdgeSin (n : ℕ) (θ : ℝ) : Fin n → ℝ :=
  fun i => Real.sin (θ * ((i.1 : ℝ) + 1))

theorem pathIncidence_vertexCos {n : ℕ} (θ : ℝ) (e : Fin n) :
    (pathIncidence n *ᵥ pathVertexCos n θ) e =
      -(2 * Real.sin (θ / 2)) * pathEdgeSin n θ e := by
  rw [pathIncidence_mulVec]
  simp only [pathVertexCos, pathEdgeSin, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one]
  rw [show θ * ((e.1 : ℝ) + 1 + 1 / 2) =
        θ * ((e.1 : ℝ) + 1) + θ / 2 by ring,
    show θ * ((e.1 : ℝ) + 1 / 2) = θ * ((e.1 : ℝ) + 1) - θ / 2 by ring,
    Real.cos_add, Real.cos_sub]
  ring


private noncomputable def pathIncoming {n : ℕ} (f : Fin n → ℝ) (v : Fin (n + 1)) : ℝ :=
  if h : 0 < v.1 then f ⟨v.1 - 1, by have := v.isLt; omega⟩ else 0

private noncomputable def pathOutgoing {n : ℕ} (f : Fin n → ℝ) (v : Fin (n + 1)) : ℝ :=
  if h : v.1 < n then f ⟨v.1, h⟩ else 0

private theorem pathIncoming_eq_sum {n : ℕ} (f : Fin n → ℝ) (v : Fin (n + 1)) :
    (∑ e : Fin n, if v = e.succ then f e else 0) = pathIncoming f v := by
  classical
  unfold pathIncoming
  by_cases h : 0 < v.1
  · rw [dite_eq_left h]
    let e : Fin n := ⟨v.1 - 1, by have := v.isLt; omega⟩
    have hv : v = e.succ := by
      apply Fin.ext
      change v.1 = e.1 + 1
      dsimp [e]
      omega
    change _ = f e
    rw [Finset.sum_eq_single e]
    · simp [hv]
    · intro j _ hj
      have hne : v ≠ j.succ := by
        intro hh
        apply hj
        apply Fin.ext
        have hh' := congrArg Fin.val (hh.symm.trans hv)
        simp only [Fin.val_succ] at hh'
        omega
      simp [hne]
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro e _
    have hne : v ≠ e.succ := by
      intro hv
      have hh := congrArg Fin.val hv
      simp only [Fin.val_succ] at hh
      omega
    simp [hne]

private theorem pathOutgoing_eq_sum {n : ℕ} (f : Fin n → ℝ) (v : Fin (n + 1)) :
    (∑ e : Fin n, if v = e.castSucc then f e else 0) = pathOutgoing f v := by
  classical
  unfold pathOutgoing
  by_cases h : v.1 < n
  · rw [dite_eq_left h]
    let e : Fin n := ⟨v.1, h⟩
    have hv : v = e.castSucc := Fin.ext rfl
    change _ = f e
    rw [Finset.sum_eq_single e]
    · simp [hv]
    · intro j _ hj
      have hne : v ≠ j.castSucc := by
        intro hh
        apply hj
        apply Fin.ext
        exact congrArg (fun i : Fin (n + 1) => i.1) (hh.symm.trans hv)
      simp [hne]
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro e _
    have hne : v ≠ e.castSucc := by
      intro hv
      have hh := congrArg Fin.val hv
      simp only [Fin.val_castSucc] at hh
      omega
    simp [hne]

private theorem pathIncidence_transpose_mulVec {n : ℕ} (f : Fin n → ℝ) (v : Fin (n + 1)) :
    ((pathIncidence n).transpose *ᵥ f) v = pathIncoming f v - pathOutgoing f v := by
  classical
  simp only [pathIncidence, Matrix.transpose_apply, Matrix.mulVec, dotProduct, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, pathIncoming_eq_sum, pathOutgoing_eq_sum]

private theorem pathIncoming_edgeSin {n : ℕ} (θ : ℝ) (v : Fin (n + 1)) :
    pathIncoming (pathEdgeSin n θ) v = Real.sin (θ * (v.1 : ℝ)) := by
  unfold pathIncoming
  split
  · rename_i h
    simp only [pathEdgeSin]
    rw [show (((v.1 - 1 : ℕ) : ℝ) + 1) = (v.1 : ℝ) by
      exact_mod_cast Nat.sub_add_cancel (show 1 ≤ v.1 by omega)]
  · rename_i h
    have hv : v.1 = 0 := by omega
    simp [hv]

private theorem pathOutgoing_edgeSin {n : ℕ} (θ : ℝ)
    (hθ : Real.sin (θ * ((n : ℝ) + 1)) = 0) (v : Fin (n + 1)) :
    pathOutgoing (pathEdgeSin n θ) v = Real.sin (θ * ((v.1 : ℝ) + 1)) := by
  unfold pathOutgoing
  split
  · rfl
  · rename_i hv
    have hEq : v.1 = n := by have := v.isLt; omega
    simpa [hEq] using hθ.symm

theorem pathIncidence_transpose_edgeSin {n : ℕ} (θ : ℝ)
    (hθ : Real.sin (θ * ((n : ℝ) + 1)) = 0) (v : Fin (n + 1)) :
    ((pathIncidence n).transpose *ᵥ pathEdgeSin n θ) v =
      -(2 * Real.sin (θ / 2)) * pathVertexCos n θ v := by
  rw [pathIncidence_transpose_mulVec, pathIncoming_edgeSin, pathOutgoing_edgeSin θ hθ]
  unfold pathVertexCos
  rw [show θ * (v.1 : ℝ) = θ * ((v.1 : ℝ) + 1 / 2) - θ / 2 by ring,
    show θ * ((v.1 : ℝ) + 1) = θ * ((v.1 : ℝ) + 1 / 2) + θ / 2 by ring,
    Real.sin_sub, Real.sin_add]
  ring


/-- Squared singular value of the path difference at angle θ. -/
noncomputable def pathModeEigenvalue (θ : ℝ) : ℝ :=
  4 * Real.sin (θ / 2) ^ 2

theorem pathVertexLaplacian_eigen {n : ℕ} (θ : ℝ)
    (hθ : Real.sin (θ * ((n : ℝ) + 1)) = 0) :
    ((pathIncidence n).transpose * pathIncidence n) *ᵥ pathVertexCos n θ =
      pathModeEigenvalue θ • pathVertexCos n θ := by
  have h : pathIncidence n *ᵥ pathVertexCos n θ =
      (-(2 * Real.sin (θ / 2))) • pathEdgeSin n θ := by
    funext e
    exact pathIncidence_vertexCos θ e
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]
  funext v
  simp only [Pi.smul_apply, smul_eq_mul, pathIncidence_transpose_edgeSin θ hθ, pathModeEigenvalue]
  ring

theorem pathEdgeLaplacian_eigen {n : ℕ} (θ : ℝ)
    (hθ : Real.sin (θ * ((n : ℝ) + 1)) = 0) :
    (pathIncidence n * (pathIncidence n).transpose) *ᵥ pathEdgeSin n θ =
      pathModeEigenvalue θ • pathEdgeSin n θ := by
  have h : (pathIncidence n).transpose *ᵥ pathEdgeSin n θ =
      (-(2 * Real.sin (θ / 2))) • pathVertexCos n θ := by
    funext v
    exact pathIncidence_transpose_edgeSin θ hθ v
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]
  funext e
  simp only [Pi.smul_apply, smul_eq_mul, pathIncidence_vertexCos, pathModeEigenvalue]
  ring


/-- Angles for the cosine vertex modes and sine edge modes on the open path. -/
noncomputable def pathModeAngle (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  (k.1 : ℝ) * Real.pi / ((n : ℝ) + 1)

theorem pathModeAngle_end {n : ℕ} (k : Fin (n + 1)) :
    Real.sin (pathModeAngle n k * ((n : ℝ) + 1)) = 0 := by
  rw [pathModeAngle, div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
  exact Real.sin_nat_mul_pi k.1

theorem pathModeAngle_mem {n : ℕ} (k : Fin (n + 1)) :
    pathModeAngle n k ∈ Set.Ico (0 : ℝ) Real.pi := by
  constructor
  · unfold pathModeAngle
    positivity
  · rw [pathModeAngle, div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
    have hk : (k.1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast k.isLt
    simpa only [mul_comm Real.pi] using mul_lt_mul_of_pos_right hk Real.pi_pos

theorem pathModeAngle_strictMono (n : ℕ) : StrictMono (pathModeAngle n) := by
  intro k l h
  apply div_lt_div_of_pos_right _ (by positivity)
  apply mul_lt_mul_of_pos_right _ Real.pi_pos
  exact_mod_cast (show k.1 < l.1 from h)

theorem pathModeEigenvalue_eq_cos (θ : ℝ) :
    pathModeEigenvalue θ = 2 * (1 - Real.cos θ) := by
  have h := Real.cos_two_mul (θ / 2)
  have ht : 2 * (θ / 2) = θ := by ring
  rw [ht] at h
  rw [pathModeEigenvalue, h]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

theorem pathModeEigenvalue_strictMono (n : ℕ) :
    StrictMono (fun k : Fin (n + 1) => pathModeEigenvalue (pathModeAngle n k)) := by
  intro k l h
  have hk := pathModeAngle_mem k
  have hl := pathModeAngle_mem l
  have hcos := Real.strictAntiOn_cos
    (show pathModeAngle n k ∈ Set.Icc 0 Real.pi from ⟨hk.1, hk.2.le⟩)
    (show pathModeAngle n l ∈ Set.Icc 0 Real.pi from ⟨hl.1, hl.2.le⟩)
    (pathModeAngle_strictMono n h)
  dsimp only
  rw [pathModeEigenvalue_eq_cos, pathModeEigenvalue_eq_cos]
  linarith

theorem pathVertexCos_ne_zero {n : ℕ} (k : Fin (n + 1)) :
    pathVertexCos n (pathModeAngle n k) ≠ 0 := by
  intro h
  have hv := congrFun h (0 : Fin (n + 1))
  have hk := pathModeAngle_mem k
  have hp : 0 < Real.cos (pathModeAngle n k / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hk.1, Real.pi_pos], by linarith [hk.2]⟩
  simp only [pathVertexCos, Fin.val_zero, Nat.cast_zero, zero_add, Pi.zero_apply,
    mul_one_div] at hv
  exact hp.ne' hv

theorem pathEdgeSin_ne_zero {n : ℕ} (k : Fin (n + 1)) (hk : 0 < k.1) :
    pathEdgeSin n (pathModeAngle n k) ≠ 0 := by
  intro h
  let e : Fin n := ⟨0, by have := k.isLt; omega⟩
  have hv := congrFun h e
  have hθp : 0 < pathModeAngle n k := by unfold pathModeAngle; positivity
  have hp : 0 < Real.sin (pathModeAngle n k) :=
    Real.sin_pos_of_pos_of_lt_pi hθp (pathModeAngle_mem k).2
  exact hp.ne' (by simpa [pathEdgeSin, e] using hv)


theorem pathVertexModes_linearIndependent (n : ℕ) :
    LinearIndependent ℝ (fun k : Fin (n + 1) => pathVertexCos n (pathModeAngle n k)) := by
  let L := ((pathIncidence n).transpose * pathIncidence n).mulVecLin
  refine Module.End.eigenvectors_linearIndependent' L _
    (pathModeEigenvalue_strictMono n).injective _ (fun k => ?_)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, pathVertexCos_ne_zero k⟩
  exact pathVertexLaplacian_eigen (pathModeAngle n k) (pathModeAngle_end k)

theorem pathEdgeModes_linearIndependent (n : ℕ) :
    LinearIndependent ℝ (fun k : Fin n => pathEdgeSin n (pathModeAngle n k.succ)) := by
  let L := (pathIncidence n * (pathIncidence n).transpose).mulVecLin
  refine Module.End.eigenvectors_linearIndependent' L _
    ((pathModeEigenvalue_strictMono n).injective.comp (Fin.succ_injective n)) _ (fun k => ?_)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, pathEdgeSin_ne_zero k.succ (by simp)⟩
  exact pathEdgeLaplacian_eigen (pathModeAngle n k.succ) (pathModeAngle_end k.succ)

/-- A complete vertex eigenbasis with open boundary conditions. -/
noncomputable def pathVertexBasis (n : ℕ) : Module.Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ) := by
  exact basisOfLinearIndependentOfCardEqFinrank' _ (pathVertexModes_linearIndependent n)
    (Module.finrank_fintype_fun_eq_card ℝ).symm

/-- A complete edge eigenbasis; the constant vertex mode has no edge counterpart. -/
noncomputable def pathEdgeBasis (n : ℕ) : Module.Basis (Fin n) ℝ (Fin n → ℝ) := by
  exact basisOfLinearIndependentOfCardEqFinrank' _ (pathEdgeModes_linearIndependent n)
    (Module.finrank_fintype_fun_eq_card ℝ).symm

theorem pathVertexBasis_apply (n : ℕ) (k : Fin (n + 1)) :
    pathVertexBasis n k = pathVertexCos n (pathModeAngle n k) := by
  simp [pathVertexBasis]

theorem pathEdgeBasis_apply (n : ℕ) (k : Fin n) :
    pathEdgeBasis n k = pathEdgeSin n (pathModeAngle n k.succ) := by
  simp [pathEdgeBasis]

end TruthMines.Core.LinearAlgebra.DiscreteHodge
