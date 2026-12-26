module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Linarith

/-! A finite weighted alternative for pointwise polyaffine support. The
cost need not be homogeneous, single-valued in minor coordinates, closed
or defined on a convex cone. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

open LinearMap
variable {I V : Type*} [AddCommGroup V] [Module ℝ V]

def evalAtoms (v : I → V) (a : I →₀ ℝ) : V := a.sum (fun i r => r • v i)

@[simp] theorem evalAtoms_single (v : I → V) (i : I) (r : ℝ) :
    evalAtoms v (Finsupp.single i r) = r • v i :=
  Finsupp.sum_single_index (zero_smul _ _)

@[simp] theorem evalAtoms_add (v : I → V) (a b : I →₀ ℝ) :
    evalAtoms v (a+b) = evalAtoms v a + evalAtoms v b :=
  Finsupp.sum_add_index' (fun i => zero_smul _ _) (fun i _ _ => add_smul _ _ _)

@[simp] theorem evalAtoms_zero (v : I → V) : evalAtoms v 0 = 0 := by simp [evalAtoms]

@[simp] theorem evalAtoms_smul (v : I → V) (r : ℝ) (a : I →₀ ℝ) :
    evalAtoms v (r • a) = r • evalAtoms v a := by
  classical
  by_cases hr : r=0
  · simp [hr]
  unfold evalAtoms Finsupp.sum
  rw [Finsupp.support_smul_eq _ hr,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [smul_smul]

private def weightedEpigraph (v : I → V) (c : I → ℝ) : PointedCone ℝ (V × ℝ) where
  carrier := {z | ∃ a : I →₀ ℝ, (∀ i, 0 ≤ a i) ∧ evalAtoms v a = z.1 ∧
    evalAtoms c a ≤ z.2}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro ⟨x,r⟩ ⟨y,s⟩ ⟨a,ha,hx,hr⟩ ⟨b,hb,hy,hs⟩
    exact ⟨a+b,fun i => add_nonneg (ha i) (hb i),
      by simpa using congrArg₂ (·+·) hx hy,by simpa using add_le_add hr hs⟩
  smul_mem' := by
    rintro ⟨t,ht⟩ ⟨x,r⟩ ⟨a,ha,hx,hr⟩
    exact ⟨t • a,fun i => mul_nonneg ht (ha i),by simp [hx],
      by simpa using mul_le_mul_of_nonneg_left hr ht⟩

/-- An actual linear lower support on a family of vectors follows from all
finite positive balances and algebraic positive generation of its ambient
space. No boundary-limit separation or support attainment is assumed. -/
theorem weighted_support (v : I → V) (c : I → ℝ)
    (positive : ∀ a : I →₀ ℝ, (∀ i, 0 ≤ a i) → evalAtoms v a = 0 → 0 ≤ evalAtoms c a)
    (covers : ∀ x, ∃ a : I →₀ ℝ, (∀ i, 0 ≤ a i) ∧ evalAtoms v a = x) :
    ∃ L : V →ₗ[ℝ] ℝ, ∀ i, L (v i) ≤ c i := by
  classical
  let E := weightedEpigraph v c
  let f : (V × ℝ) →ₗ.[ℝ] ℝ := ((0 : V →ₗ[ℝ] ℝ).toPMap ⊥).coprod
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).toPMap ⊤)
  have hpos : ∀ x : f.domain, (x : V × ℝ) ∈ E → 0 ≤ f x := by
    rintro ⟨⟨x,r⟩,hx⟩ ⟨a,ha,hv,hr⟩
    have hx₀ : x = 0 := hx.1
    change 0 ≤ 0+r
    simpa using (positive a ha (hv.trans hx₀)).trans hr
  have full : ∀ y : V × ℝ, ∃ x : f.domain, (x : V × ℝ) + y ∈ E := by
    rintro ⟨x,r⟩
    obtain ⟨a,ha,hx⟩ := covers x
    refine ⟨⟨(0,evalAtoms c a-r),⟨Submodule.zero_mem _,trivial⟩⟩,a,ha,by simpa using hx,?_⟩
    change evalAtoms c a ≤ evalAtoms c a-r+r
    linarith
  obtain ⟨g,hg,hgpos⟩ := riesz_extension E f hpos full
  have vert (r : ℝ) : g (0,r) = r := by
    simpa [f] using hg ⟨(0,r),⟨Submodule.zero_mem _,trivial⟩⟩
  refine ⟨-g.comp (LinearMap.inl ℝ V ℝ), fun i => ?_⟩
  have he : (v i,c i) ∈ E := ⟨Finsupp.single i 1,
    fun j => by by_cases hj : i = j <;> simp [hj,Finsupp.single_eq_of_ne],
    by simp,by simp⟩
  have hh := hgpos (v i,c i) he
  have eq : (v i,c i) = (v i,0) + (0,c i) := by simp
  rw [eq,map_add,vert] at hh
  change -g (v i,0) ≤ c i
  linarith

end TruthMines.Results.MorreyFlatRowSupport
end
