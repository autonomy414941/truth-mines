module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneModel
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniqueness of the group with a given self-adjoint strong generator

Two solutions with the same initial domain vector have a difference whose squared
norm has zero derivative by symmetry. Density then determines the full bounded
unitary operators. No inverse Stone theorem or uniqueness oracle is used.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A group transports a strong derivative at the origin to every real time. -/
theorem derivative_along_group (U : AddChar ℝ (H ≃ₗᵢ[ℂ] H)) {x v : H}
    (h : HasDerivAt (fun s : ℝ => U s x) v 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => U s x) (U t v) t := by
  have hh : HasDerivAt (fun s : ℝ => U s x) v (t-t) := by simpa using h
  have sh := hh.scomp (h := fun s : ℝ => s - t) t ((hasDerivAt_id t).sub_const t)
  let L := (U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have d := L.hasFDerivAt.comp_hasDerivAt t sh
  simp only [one_smul] at d
  change HasDerivAt (fun s : ℝ => U t (U (s-t) x)) (U t v) t at d
  have e : (fun s : ℝ => U t (U (s-t) x)) = (fun s : ℝ => U s x) := by
    funext s
    have a := congrArg (fun W : H ≃ₗᵢ[ℂ] H => W x) (U.map_add_eq_mul t (s-t))
    change U (t+(s-t)) x = U t (U (s-t) x) at a
    simpa using a.symm
  rwa [e] at d

omit [CompleteSpace H] in
/-- Graph invariance needs no separate assumption for uniqueness: commute the fixed
unitary past the orbit before differentiating at zero. -/
private theorem graph_map_of_derivative (A : H →ₗ.[ℂ] H) (U : AddChar ℝ (H ≃ₗᵢ[ℂ] H))
    (d : ∀ y z : H, HasDerivAt (fun t : ℝ => U t y) ((-Complex.I) • z) 0 ↔ (y,z) ∈ A.graph)
    {x z : H} (h : (x,z) ∈ A.graph) (t : ℝ) : (U t x,U t z) ∈ A.graph := by
  let L := (U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have h' := L.hasFDerivAt.comp_hasDerivAt 0 ((d x z).mpr h)
  change HasDerivAt (fun s : ℝ => U t (U s x)) (U t ((-Complex.I) • z)) 0 at h'
  have he : (fun s : ℝ => U t (U s x)) = (fun s : ℝ => U s (U t x)) := by
    funext s
    have eq : U t * U s = U s * U t := by
      rw [← U.map_add_eq_mul, add_comm t s, U.map_add_eq_mul]
    exact congrArg (fun W : H ≃ₗᵢ[ℂ] H => W x) eq
  rw [he,map_smul] at h'
  exact (d _ _).mp h'

/-- A densely defined self-adjoint Hamiltonian determines at most one unitary
evolution with the specified derivative graph; its invariance is derived, not assumed. -/
theorem equal_of_same_hamiltonian (A : H →ₗ.[ℂ] H) (ha : IsSelfAdjoint A)
    (U V : AddChar ℝ (H ≃ₗᵢ[ℂ] H))
    (du : ∀ y z : H, HasDerivAt (fun t : ℝ => U t y) ((-Complex.I) • z) 0 ↔ (y,z) ∈ A.graph)
    (dv : ∀ y z : H, HasDerivAt (fun t : ℝ => V t y) ((-Complex.I) • z) 0 ↔ (y,z) ∈ A.graph) : U = V := by
  have sa : A.adjoint = A := ha
  have form : A.IsFormalAdjoint A := by simpa only [sa] using A.adjoint_isFormalAdjoint ha.dense_domain
  have agree (x : A.domain) (t : ℝ) : U t (x:H) = V t (x:H) := by
    let z := A x
    let f (r : ℝ) := U r (x:H) - V r (x:H)
    let g (r : ℝ) := U r z - V r z
    have base : ((x:H),z) ∈ A.graph := A.mem_graph_iff.mpr ⟨x,rfl,rfl⟩
    have de (r : ℝ) : HasDerivAt f ((-Complex.I) • g r) r := by
      have a := derivative_along_group U ((du (x:H) z).mpr base) r
      have b := derivative_along_group V ((dv (x:H) z).mpr base) r
      simpa only [f,g,map_smul,smul_sub,Pi.sub_def] using a.sub b
    have gr (r : ℝ) : (f r,g r) ∈ A.graph :=
      A.graph.sub_mem (graph_map_of_derivative A U du base r) (graph_map_of_derivative A V dv base r)
    let F (r : ℝ) := inner ℂ (f r) (f r)
    have const (r : ℝ) : HasDerivAt F 0 r := by
      obtain ⟨a,hx,hz⟩ := A.mem_graph_iff.mp (gr r)
      have sym : inner ℂ (g r) (f r) = inner ℂ (f r) (g r) := by
        change (a : H) = f r at hx
        change A a = g r at hz
        rw [← hx, ← hz]
        exact form a a
      have fd := HasDerivAt.inner ℂ (de r) (de r)
      have e : inner ℂ (f r) ((-Complex.I) • g r) + inner ℂ ((-Complex.I) • g r) (f r) = 0 := by
        rw [inner_smul_right,inner_smul_left,sym]
        simp
      rwa [e] at fd
    have he := is_const_of_deriv_eq_zero (fun r => (const r).differentiableAt) (fun r => (const r).deriv) t 0
    have hzero : f 0 = 0 := by simp [f]
    have ee : inner ℂ (f t) (f t) = 0 := by simpa only [F,hzero,inner_zero_left] using he
    exact sub_eq_zero.mp (inner_self_eq_zero.mp ee)
  apply AddChar.ext
  intro t
  apply LinearIsometryEquiv.ext
  intro x
  exact ha.dense_domain.induction (fun y hy => agree ⟨y,hy⟩ t)
    (isClosed_eq (U t).continuous (V t).continuous) x

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution
