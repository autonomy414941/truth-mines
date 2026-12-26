module

public import TruthMines.Results.TwistDivisors.Euler.Diagonal

/-! # The full Euler product and the uncentered completion -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary.System

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Cross Polar LocalTheory
open scoped Classical

variable {L : ℕ} {h : ℝ} (A : System L h) (F : Frame L h) (V : Profile)

def first (i : Twist) (z : ℂ) :=
  ∑' p, (A.input p : ℂ) * atPrime i p (1/2+z)

def localLog (i : Twist) (s : ℂ) (p : Nat.Primes) :=
  (A.trace V p : ℂ) * atPrime i p s + A.law.rest p (A.trace V p) (atPrime i p s)

lemma sum_logs (hv : A.Solves F V) (i : Twist) {z : ℂ} (hz : h < z.re) :
    HasSum (A.localLog V i (1/2+z))
      (A.adjustment V i z + A.paired F V h i z + (A.first i z - A.offset i z)) := by
  have h₀ : lo ≤ z.re := by unfold lo; linarith [A.pos]
  have h₁ : HasSum (fun p => (A.input p : ℂ) * atPrime i p (1/2+z)) (A.first i z) :=
    (linear_sum A.input (by norm_num) A.input_bound i hz).hasSum
  have h₂ := recover hv i hz
  have h₃ := A.law.total_summable (A.allowed V) i h₀
  have he := (h₁.add h₂).add h₃.hasSum
  rw [show A.adjustment V i z + A.paired F V h i z + (A.first i z - A.offset i z) =
      A.first i z + (pair L V (probe Cross.kernel h i z) + A.paired F V h i z) +
        A.law.total (A.trace V) i z by unfold adjustment; ring]
  exact he.congr_fun fun p => by rw [localLog,trace,ofReal_add,add_mul]

lemma product (hv : A.Solves F V) (i : Twist) {z : ℂ} (hz : h < z.re) :
    ∃ w, HasProd (fun p => cexp (A.localLog V i (1/2+z) p)) w ∧
      F.factor i z * w = A.whole F V i z * cexp (A.first i z - A.offset i z) := by
  refine ⟨_,(A.sum_logs F V hv i hz).cexp,?_⟩
  rw [A.on_far_right F V i hz,exp_add,mul_assoc]

def Lam (i : Twist) (s : ℂ) := A.whole F V i (s-1/2)

lemma Lam_entire (i : Twist) : Differentiable ℂ (A.Lam F V i) :=
  (A.whole_entire F V i).comp (differentiable_id.sub_const _)

lemma Lam_fe (i : Twist) (s : ℂ) :
    A.Lam F V i s = F.phase i * A.Lam F V (dual i) (1-s) := by
  rw [Lam,Lam,A.whole_fe,show 1-s-1/2 = -(s-1/2) by ring]

lemma Lam_conj (i : Twist) (s : ℂ) : A.Lam F V (dual i) (conj s) = conj (A.Lam F V i s) := by
  rw [Lam,Lam,show conj s-1/2 = conj (s-1/2) by simp [map_ofNat], A.whole_conj]

lemma Lam_zero_re (i : Twist) {s : ℂ} (hz : A.Lam F V i s = 0) : s.re = 1 / 2 := by
  have he := A.zero_re F V i (z := s-1/2) hz
  norm_num at he
  linarith

lemma Lam_deriv_ne (i : Twist) {s : ℂ} (hz : A.Lam F V i s = 0) :
    deriv (A.Lam F V i) s ≠ 0 := by
  have he := (A.whole_entire F V i (s-1/2)).hasDerivAt.comp s ((hasDerivAt_id' s).sub_const (1/2))
  rw [mul_one] at he
  exact he.deriv.symm ▸ A.whole_simple F V i (z := s-1/2) hz

end TruthMines.Results.TwistDivisors.Boundary.System
