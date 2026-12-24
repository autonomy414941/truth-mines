module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Definiteness
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Average

/-!
# The alternating form at the reference plane

The two positive generators are self-adjoint for the averaged metric.
Composing with their product makes all six generators skew.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open Module
open scoped TensorProduct

variable {X Y V : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup V] [Module ℚ V] {q : QuadraticForm ℚ V}

variable {g : Pairing X} {U D A : Module.End ℝ (Tangent X)}

def AdjointSign (g : Pairing X) (A : Module.End ℝ (Tangent X)) (s : ℝ) :=
  ∀ u v, g (A u) v = s * g u (A v)

theorem adjoint_of_conformal {d s : ℝ} (h : Conformal g A |d|)
    (hd : d ≠ 0) (hs : |d| = d*s) (ha : ∀ u, A (A u) = d • u) :
    AdjointSign g A s := by
  intro u v
  have e := h u (A v)
  rw [ha,map_smul,smul_eq_mul,hs,mul_assoc] at e
  exact mul_left_cancel₀ hd e

def alternatingPair (g : Pairing X) (U D : Module.End ℝ (Tangent X)) :
    Pairing X := LinearMap.comp g (D * U)

theorem alternatingPair_apply (u v : Tangent X) :
    alternatingPair g U D u v = g (D (U u)) v := rfl

theorem pair_skew (hg : MetricForm g) (hu : AdjointSign g U 1)
    (hv : AdjointSign g D 1) (he : ∀ u, D (U u) = -(U (D u))) (u v : Tangent X) :
    alternatingPair g U D u v = -(alternatingPair g U D v u) := by
  rw [alternatingPair_apply,alternatingPair_apply,he u,map_neg,LinearMap.neg_apply,
    hu,hv,one_mul,one_mul,hg.symm]

theorem pair_rat (hg : MetricForm g) (hu : RatEnd U) (hv : RatEnd D) :
    Rational (alternatingPair g U D) :=
  fun u v h h' => hg.rat _ v (hv _ (hu u h)) h'

theorem pair_definite (hg : MetricForm g) (hu : ∀ u, U (U u) = u) (hv : ∀ u, D (D u) = u) :
    Sign.Definite (alternatingPair g U D) (D * U) := by
  refine ⟨1,fun u h => ?_⟩
  rw [alternatingPair_apply,Rat.cast_one,one_mul]
  apply hg.pos
  intro h'
  have hh := congrArg (fun x => U (D x)) h'
  simp only [hv,hu,map_zero] at hh
  exact h hh

theorem skew_first (hu : AdjointSign g U 1) (he : ∀ u, D (U u) = -(U (D u))) :
    Sign.Skew (alternatingPair g U D) U := by
  intro u v
  rw [alternatingPair_apply,alternatingPair_apply,he (U u),map_neg,LinearMap.neg_apply,
    hu,one_mul]

theorem skew_second (hv : AdjointSign g D 1) (he : ∀ u, U (D u) = -(D (U u))) :
    Sign.Skew (alternatingPair g U D) D := by
  intro u v
  rw [alternatingPair_apply,alternatingPair_apply,he,map_neg,map_neg,
    LinearMap.neg_apply,hv,one_mul]

theorem skew_other (ha : AdjointSign g A (-1)) (hu : ∀ u, U (A u) = -(A (U u)))
    (hv : ∀ u, D (A u) = -(A (D u))) :
    Sign.Skew (alternatingPair g U D) A := by
  intro u v
  rw [alternatingPair_apply,alternatingPair_apply,hu,map_neg,hv,neg_neg,ha,neg_one_mul]

theorem skew_basis {Y : Type} [AddCommGroup Y] [Module ℝ Y] {ι : Type} (b : Basis ι ℝ Y) (A : Y →ₗ[ℝ] Module.End ℝ (Tangent X))
    {E : Pairing X} (h : ∀ i, Sign.Skew E (A (b i))) (x : Y) : Sign.Skew E (A x) := by
  have hx : x ∈ Submodule.span ℝ (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact h _
  | zero => intro u v; simp
  | add x y _ _ hx hy =>
    intro u v
    simp only [map_add,LinearMap.add_apply,neg_add,hx u v,hy u v]
  | smul c x _ hx =>
    intro u v
    simp only [map_smul,LinearMap.smul_apply,hx u v,smul_neg]

end KS

end

end TruthMines.MixedRamification
