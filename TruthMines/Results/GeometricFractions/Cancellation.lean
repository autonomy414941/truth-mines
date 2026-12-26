module

public import TruthMines.Results.GeometricFractions.Truncation

/-!
# From a moving linear relation to small algebraic numbers

Multiply simultaneous approximations by the coefficients of the
relation. The common denominator multiplies zero.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions.Window

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open Asymptotics

variable {K I : Type} [Field K] [Fintype I] {σ : K →+* ℝ} {b : Pattern I K}
  {d : I → ℕ} (w : Window σ b)

def Relation (A : ℕ → Index d → K) :=
  ∀ n, ∑ s, σ (A n s) * w.powers s n = 0

theorem small_sum (hd : ∀ j i, 0 ≤ σ (b.t j i)) {A : ℕ → Index d → K} (ha : w.Relation A)
    {B : ℕ → ℝ} (hb : ∀ s, (fun n => σ (A n s)) =O[atTop] B) {k : ℕ}
    (Q : K[X]) (R : Index d → K[X]) (hp : ∀ s, Agree k ((Q : K⟦X⟧) * b.terms d s) (R s)) :
    (fun n => σ (∑ s, A n s * (R s).eval (w.z 0 n))) =O[atTop]
      fun n => B n * scale σ (w.z 0) k n := by
  let f (s : Index d) (n : ℕ) := σ (A n s) * (sample σ (w.z 0) (R s) n -
    sample σ (w.z 0) Q n * (w.product d k n * w.powers s n))
  have hf (s : Index d) : f s =O[atTop] fun n => B n * scale σ (w.z 0) k n := by
    exact (hb s).mul ((w.near_pade hd s Q _ (hp s)).2.2.neg_left.congr_left fun n => by ring)
  apply (IsBigO.sum (A := f) (s := univ) (fun s _ => hf s)).congr_left
  intro n
  simp only [f,Finset.sum_apply,mul_sub,sum_sub_distrib,map_sum,map_mul,sample]
  have hc : ∑ s, σ (A n s) * (σ (Q.eval (w.z 0 n)) * (w.product d k n * w.powers s n)) =
      σ (Q.eval (w.z 0 n)) * w.product d k n * (∑ s, σ (A n s) * w.powers s n) := by
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [hc,ha n,mul_zero,sub_zero]

end TruthMines.GeometricFractions.Window
