module

public import TruthMines.Results.MultilinearStrength.Generic

/-! Orthogonality estimates for the skew matrices and the balanced flattening. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap Finset TruthMines.Core.Algebra.PolynomialStrength
noncomputable section

variable {K A I : Type} [Field K] [AddCommGroup A] [Module K A] [Fintype I]

def direct (I : Type) [Fintype I] (B : LinearMap.BilinForm K A) : LinearMap.BilinForm K (I → A) :=
  LinearMap.mk₂ K (fun x y : I → A => ∑ i, B (x i) (y i))
    (by intros; simp [sum_add_distrib]) (by intros; simp [mul_sum])
    (by intros; simp [sum_add_distrib]) (by intros; simp [mul_sum])

theorem direct_apply (B : LinearMap.BilinForm K A) (x y : I → A) :
    direct I B x y = ∑ i, B (x i) (y i) := rfl

theorem direct_nd (I : Type) [Fintype I] {B : LinearMap.BilinForm K A} (h : B.Nondegenerate) :
    (direct I B).Nondegenerate := by
  classical
  constructor
  · intro x hx
    funext i
    apply h.1
    intro v
    have he := hx (Pi.single i v)
    rw [direct_apply,sum_eq_single i] at he
    · simpa using he
    · intro j _ hj
      simp [hj]
    · simp
  intro x hx
  funext i
  apply h.2
  intro v
  have he := hx (Pi.single i v)
  rw [direct_apply,sum_eq_single i] at he
  · simpa using he
  · intro j _ hj
    simp [hj]
  · simp

theorem orthogonal [FiniteDimensional K A] {B : LinearMap.BilinForm K A} (h : B.Nondegenerate)
    (X Y : Submodule K A) (he : ∀ x ∈ X, ∀ y ∈ Y, B x y = 0) :
    finrank K X + finrank K Y ≤ finrank K A := by
  have hu : Y ≤ B.orthogonal X := fun y hy =>
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx => he x hx y hy
  have hh := Submodule.finrank_mono hu
  rw [LinearMap.BilinForm.finrank_orthogonal h] at hh
  have := X.finrank_le
  omega

def scalarPair (K : Type) [Field K] : LinearMap.BilinForm K (V K) :=
  LinearMap.mk₂ K (fun x y : V K => dot x.1 y.1 + dot x.2 y.2)
    (by intros; simp [dot,add_mul,sum_add_distrib,add_add_add_comm])
    (by intros; simp [dot,mul_sum,mul_add,mul_assoc])
    (by intros; simp [dot,mul_add,sum_add_distrib,add_add_add_comm])
    (by intros; simp [dot,mul_sum,mul_add,mul_left_comm])

theorem scalar_nd (K : Type) [Field K] : (scalarPair K).Nondegenerate := by
  have h (x : V K) (hx : ∀ y, scalarPair K x y = 0) : x = 0 := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simpa [scalarPair,dot,Pi.single_apply] using hx (Pi.single i 1,0)
    · simpa [scalarPair,dot,Pi.single_apply] using hx (0,Pi.single i 1)
  exact ⟨h,fun y hy => h _ fun x => by
    rw [show scalarPair K y x = scalarPair K x y by simp [scalarPair,dot_comm]]
    exact hy x⟩

theorem pairing_nd (K : Type) [Field K] : (pairing K).Nondegenerate := by
  have h (x : Double K) (hx : ∀ y, pairing K x y = 0) : x = 0 := by
    refine Prod.ext ((nondegenerate _ K).1 _ fun v => ?_) ((nondegenerate _ K).1 _ fun v => ?_)
    · simpa [pairing] using hx (v,0)
    · simpa [pairing] using hx (0,v)
  exact ⟨h,fun y hy => h _ fun x => by
    rw [show pairing K y x = pairing K x y by simp [pairing,pair_symm]]
    exact hy x⟩

end
end TruthMines.Results.MultilinearStrength
