module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.TorusFrame

/-!
# Rationality and metric on the dual period space

Rationality is tested on the embedded rational vector space, so it
does not depend on the choice of basis in a period frame.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open Module
open scoped TensorProduct

variable {X Y V : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup V] [Module ℚ V] {q : QuadraticForm ℚ V}

def RatCycle (u : Tangent X) : Prop :=
  ∀ x : X, ∃ a : ℚ, u (1 ⊗ₜ[ℚ] x) = (a : ℝ)

abbrev Pairing (X : Type) [AddCommGroup X] [Module ℚ X] :=
  LinearMap.BilinForm ℝ (Tangent X)

def Rational (E : Pairing X) : Prop :=
  ∀ u v, RatCycle u → RatCycle v → ∃ a : ℚ, E u v = (a : ℝ)

def RatEnd (f : Module.End ℝ (Tangent X)) : Prop :=
  ∀ u, RatCycle u → RatCycle (f u)

theorem RatCycle.transpose {u : Tangent Y} (hu : RatCycle u) (f : X →ₗ[ℚ] Y) :
    RatCycle ((f.baseChange ℝ).dualMap u) := by
  intro x
  rw [LinearMap.dualMap_apply,LinearMap.baseChange_tmul]
  exact hu _

structure MetricForm (g : Pairing X) : Prop where
  rat : Rational g
  symm : ∀ u v, g u v = g v u
  pos : ∀ u, u ≠ 0 → 0 < g u u

theorem MetricForm.nonneg {g : Pairing X} (h : MetricForm g) (u : Tangent X) :
    0 ≤ g u u := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (h.pos u hu).le

theorem metric_exists [FiniteDimensional ℚ X] : ∃ g : Pairing X, MetricForm g := by
  let b := finBasis ℚ X
  let g : Pairing X := LinearMap.mk₂ ℝ
    (fun u v : Tangent X => ∑ i, u (1 ⊗ₜ[ℚ] b i) * v (1 ⊗ₜ[ℚ] b i))
    (by intros; simp [add_mul,Finset.sum_add_distrib])
    (by intros; simp [mul_assoc,Finset.mul_sum])
    (by intros; simp [mul_add,Finset.sum_add_distrib])
    (by intros; simp [mul_left_comm,Finset.mul_sum])
  have e (u v) : g u v = ∑ i, u (1 ⊗ₜ[ℚ] b i) * v (1 ⊗ₜ[ℚ] b i) := rfl
  refine ⟨g,?_⟩
  constructor
  · intro u v hu hv
    choose a ha using hu
    choose c hc using hv
    exact ⟨∑ i, a (b i)*c (b i),by simp [e,ha,hc]⟩
  · intro u v
    simp only [e,mul_comm]
  · intro u hu
    have hh : ∃ i, u (1 ⊗ₜ[ℚ] b i) ≠ 0 := by
      by_contra! h
      apply hu
      apply (b.baseChange ℝ).ext
      intro i
      rw [Module.Basis.baseChange_apply,h,LinearMap.zero_apply]
    obtain ⟨i,hi⟩ := hh
    rw [e]
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,
      mul_self_pos.mpr hi⟩

theorem Rational.neg {E : Pairing X} (h : Rational E) : Rational (-E) := by
  intro u v hu hv
  obtain ⟨a,ha⟩ := h u v hu hv
  exact ⟨-a,by simp [ha]⟩

end KS

end

end TruthMines.MixedRamification
