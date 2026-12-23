module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.Framing
public import TruthMines.Core.Geometry.Hodge.Semiregularity.Connection

/-!
# Varying the filtration in a fixed graded algebra

A graded change of frame, reducing to the identity over the central
fibre, moves all steps of a filtration together. It need not commute
with the differential. Stability of the moved subcomplex is a
separate integrability condition.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity

open TensorProduct DirectSum

variable {K R B : Type*} [Field K] [Ring R] [Algebra K R]
  [CommRing B] [Algebra K B]

namespace CurvedAlgebra

/-- An algebraic change of graded coordinates over the parameters. -/
structure Variation (A : CurvedAlgebra K R) (m : Ideal B) where
  change : B ⊗[K] R ≃ₐ[B] B ⊗[K] R
  central : ∀ x, change x - x ∈ coefficients m (⊤ : Submodule K R)
  homogeneous : ∀ n, ∀ x ∈ coefficients (⊤ : Ideal B) (A.degree n),
    change x ∈ coefficients (⊤ : Ideal B) (A.degree n)

variable {A : CurvedAlgebra K R} {m : Ideal B} (v : A.Variation m)

namespace Variation

/-- The pullback of a constant subspace in the new coordinates. -/
def term (N : Submodule K R) : Submodule K (B ⊗[K] R) :=
  (coefficients (⊤ : Ideal B) N).comap (v.change.toLinearMap.restrictScalars K)

theorem mem {N : Submodule K R} {x : B ⊗[K] R} :
    x ∈ v.term N ↔ v.change x ∈ coefficients (⊤ : Ideal B) N := Iff.rfl

def framing (N : Submodule K R) : Framing m N (v.term N) where
  g := v.change.toLinearEquiv
  central := v.central
  mem _ := v.mem

/-- A variation is integrable at N when its inverse image is a subcomplex. -/
def Stable (N : Submodule K R) : Prop :=
  ∀ x ∈ v.term N, A.D.lTensor B x ∈ v.term N

theorem mono {N U : Submodule K R} (h : N ≤ U) : v.term N ≤ v.term U :=
  fun _ hx => v.mem.mpr (coefficients.mono le_rfl h (v.mem.mp hx))

theorem full (x : B ⊗[K] R) : x ∈ v.term ⊤ := v.mem.mpr (coefficients.all _)

theorem mul {x y : B ⊗[K] R} {N U Z : Submodule K R}
    (hx : x ∈ v.term N) (hy : y ∈ v.term U)
    (h : ∀ a ∈ N, ∀ b ∈ U, a*b ∈ Z) : x*y ∈ v.term Z := by
  rw [v.mem,map_mul]
  exact coefficients.mono le_top le_rfl (coefficients.mul (v.mem.mp hx) (v.mem.mp hy) h)

theorem mul_left (I : A.DifferentialIdeal) (x : B ⊗[K] R) {y : B ⊗[K] R}
    (hy : y ∈ v.term I.sub) : x*y ∈ v.term I.sub :=
  v.mul (v.full x) hy (fun a _ => I.left a)

theorem mul_right (I : A.DifferentialIdeal) {x : B ⊗[K] R} (hx : x ∈ v.term I.sub)
    (y : B ⊗[K] R) : x*y ∈ v.term I.sub :=
  v.mul hx (v.full y) (fun a ha b _ => I.right b a ha)

private theorem commute (f : R →ₗ[K] R)
    (hf : ∀ i, ∃ c : K, ∀ z ∈ A.degree i, f z = c • z)
    (x : B ⊗[K] R) : v.change (f.lTensor B x) = f.lTensor B (v.change x) := by
  let g := v.change.toLinearMap.restrictScalars K
  change g (f.lTensor B x) = f.lTensor B (g x)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul b z =>
    induction z using Decomposition.inductionOn A.degree with
    | zero => simp
    | add x y hx hy => rw [tmul_add,map_add,map_add,hx,hy,map_add,map_add]
    | @homogeneous i u =>
      obtain ⟨c,hc⟩ := hf i
      have he (y : B ⊗[K] R) (hy : y ∈ coefficients (⊤ : Ideal B) (A.degree i)) :
          f.lTensor B y = c • y := by
        apply coefficients.induction hy
        · intro t _ z hz
          rw [LinearMap.lTensor_tmul,hc z hz,tmul_smul]
        · intro a b ha hb
          rw [map_add,ha,hb,smul_add]
      have ht : b ⊗ₜ[K] u.val ∈ coefficients (⊤ : Ideal B) (A.degree i) :=
        coefficients.tmul Submodule.mem_top u.property
      rw [he _ ht,map_smul]
      exact (he _ (v.homogeneous _ _ ht)).symm

theorem project (I : A.DifferentialIdeal) (i : ℤ) {x : B ⊗[K] R} (hx : x ∈ v.term I.sub) :
    (GradedAlgebra.proj A.degree i).lTensor B x ∈ v.term I.sub := by
  have he (j : ℤ) : ∃ c : K, ∀ z ∈ A.degree j, GradedAlgebra.proj A.degree i z = c • z := by
    by_cases h : j = i
    · subst j
      exact ⟨1,fun _ hz => by rw [GradedAlgebra.proj_apply,decompose_of_mem_same _ hz,one_smul]⟩
    · exact ⟨0,fun _ hz => by rw [GradedAlgebra.proj_apply,decompose_of_mem_ne _ hz h,zero_smul]⟩
  rw [v.mem,v.commute _ he]
  exact coefficients.map_mem _ (I.homogeneous i) (v.mem.mp hx)

theorem sign (I : A.DifferentialIdeal) {x : B ⊗[K] R} (hx : x ∈ v.term I.sub) :
    A.s.toLinearMap.lTensor B x ∈ v.term I.sub := by
  have he (i : ℤ) : ∃ c : K, ∀ z ∈ A.degree i, A.s.toLinearMap z = c • z := by
    refine ⟨if Even i then 1 else -1, fun z hz => ?_⟩
    change A.s z = _
    rw [A.parity i _ hz]
    split <;> simp
  rw [v.mem,v.commute _ he]
  exact coefficients.map_mem _ (fun _ hz => I.sign hz) (v.mem.mp hx)

end Variation
end CurvedAlgebra
end TruthMines.Core.Geometry.Hodge.Semiregularity
