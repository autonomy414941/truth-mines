module

public import TruthMines.Results.RingSpinMoments.MatrixField
public import TruthMines.Results.RingSpinMoments.Act
import Mathlib.Tactic.Abel

/-! From the projective parallel equation to the curvature test. -/
@[expose] public noncomputable section
open Filter Matrix
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


def nabla (A : Potential) (i : Axis) (ψ : Point → Vec) (p : Point) : Vec :=
  fderiv ℝ ψ p (frame i p) + action (t • A i) ψ p

lemma atPoint_smul (p : Point) (f : FieldFn) (M : MatFn) :
    atPoint p (f • M) = value p f • atPoint p M := by
  apply Matrix.ext
  intro i j
  exact (value p).map_mul f (M i j)

lemma atPoint_act (i : Axis) (p : Point) (M : MatFn) :
    atPoint p ((pd (frame i p)).toLinearMap.mapMatrix (t • M)) =
      atPoint p (t • M.map (act i)) := by
  apply Matrix.ext
  intro a b
  exact cart_product i p (M a b)

lemma nabla_twice {ψ : Point → Vec} {p : Point} (hψ : ContDiffAt ℝ 2 ψ p)
    (A : Potential) (i j : Axis) :
    nabla A i (nabla A j ψ) p =
      fderiv ℝ (fun q => fderiv ℝ ψ q (frame j q)) p (frame i p) +
        (atPoint p (t • (A j).map (act i)) *ᵥ ψ p +
          atPoint p (t • A j) *ᵥ fderiv ℝ ψ p (frame i p)) +
        (atPoint p (t • A i) *ᵥ fderiv ℝ ψ p (frame j p) +
          atPoint p ((t • A i) * (t • A j)) *ᵥ ψ p) := by
  have h := hψ.differentiableAt (by simp)
  have h' := (hψ.fderiv_right (m := 1) (by exact le_rfl)).differentiableAt (by simp)
  have e : DifferentiableAt ℝ (fun q => fderiv ℝ ψ q (frame j q)) p :=
    h'.clm_apply (frame_diff p j)
  unfold nabla
  rw [fderiv_fun_add e (action_diff h _), _root_.add_apply, action_deriv h, atPoint_act]
  unfold action
  rw [mulVec_add, mulVec_mulVec, map_mul]

lemma nabla_commutator {ψ : Point → Vec} {p : Point} (hψ : ContDiffAt ℝ 2 ψ p)
    (A : Potential) (i j : Axis) :
    nabla A i (nabla A j ψ) p - nabla A j (nabla A i ψ) p =
      value p t • (atPoint p (curl A i j) *ᵥ ψ p) := by
  rw [nabla_twice hψ, nabla_twice hψ, cart_commute hψ i j,
    ← smul_mulVec, ← atPoint_smul]
  simp only [curl, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, map_add, map_sub,
    add_mulVec, sub_mulVec]
  abel

lemma nabla_scale {ψ : Point → Vec} {p : Point} {c : Point → ℂ}
    (hψ : DifferentiableAt ℝ ψ p) (hc : DifferentiableAt ℝ c p)
    (A : Potential) (i : Axis) :
    nabla A i (fun q => c q • ψ q) p =
      c p • nabla A i ψ p + fderiv ℝ c p (frame i p) • ψ p := by
  unfold nabla action
  rw [fderiv_fun_smul hc hψ, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply, mulVec_smul, smul_add]
  abel

lemma nabla_eq {ψ : Point → Vec} {p : Point} {c : Point → ℂ}
    (hψ : DifferentiableAt ℝ ψ p) (hc : DifferentiableAt ℝ c p)
    (A : Potential) (i j : Axis) (h : ∀ᶠ q in 𝓝 p, nabla A j ψ q = c q • ψ q) :
    nabla A i (nabla A j ψ) p =
      c p • nabla A i ψ p + fderiv ℝ c p (frame i p) • ψ p := by
  rw [← nabla_scale hψ hc]
  have e : nabla A j ψ =ᶠ[𝓝 p] (fun q => c q • ψ q) := h
  change fderiv ℝ (nabla A j ψ) p (frame i p) +
    atPoint p (t • A i) *ᵥ nabla A j ψ p = _
  rw [e.fderiv_eq (𝕜 := ℝ), e.eq_of_nhds]
  rfl

def Equation (A : Potential) (ψ : Point → Vec) (α : Axis → Point → ℂ) (p : Point) :
    Prop := ψ p ≠ 0 ∧ ContDiffAt ℝ 2 ψ p ∧ ∀ i,
      DifferentiableAt ℝ (α i) p ∧ nabla A i ψ p = α i p • ψ p

lemma Equation.curl_mem {A : Potential} {ψ : Point → Vec} {α : Axis → Point → ℂ}
    {p : Point} (hp : p ≠ 0) (h : ∀ᶠ q in 𝓝 p, Equation A ψ α q)
    (i j : Axis) : atPoint p (curl A i j) ∈ stab (ψ p) := by
  obtain ⟨_,hψ,ha⟩ := h.self_of_nhds
  have eq (l m : Axis) := nabla_eq (hψ.differentiableAt (by simp)) (ha m).1 A l m
    (h.mono (fun _ he => (he.2.2 m).2))
  have hc := nabla_commutator hψ A i j
  rw [eq i j, eq j i, (ha i).2, (ha j).2, smul_comm (α j p) (α i p),
    add_sub_add_left_eq_sub, ← sub_smul] at hc
  apply stab_of_smul (value_t_ne hp)
  exact ⟨_, by rw [smul_mulVec]; exact hc.symm⟩

lemma ParallelLine.equation {A : Potential} (h : ParallelLine A) :
    ∃ (ψ : Point → Vec) (α : Axis → Point → ℂ), ψ 0 ≠ 0 ∧ ContinuousAt ψ 0 ∧
      ∀ᶠ p in 𝓝[≠] (0 : Point), Equation A ψ α p := by
  obtain ⟨ψ,α,hψ,hc,he⟩ := h
  refine ⟨ψ,α,hψ,hc,?_⟩
  filter_upwards [he] with p hp
  refine ⟨hp.1,hp.2.1,fun i => ⟨(hp.2.2 i).1, ?_⟩⟩
  unfold nabla action
  rw [atPoint_smul]
  exact (hp.2.2 i).2

end Kelvin

end TruthMines.Results.RingSpinMoments
