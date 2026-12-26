module

public import TruthMines.Results.GeometricFractions.Agreement
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Estimates at a moving real evaluation point

Congruences modulo T^m of polynomials become errors of order z^m at
z tending to zero. Products preserve fixed-order agreement for bounded
quantities.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open Asymptotics

variable {K I : Type} [Field K] {σ : K →+* ℝ} {z : ℕ → K}

def sample (σ : K →+* ℝ) (z : ℕ → K) (P : K[X]) (n : ℕ) := σ (P.eval (z n))

def scale (σ : K →+* ℝ) (z : ℕ → K) (k n : ℕ) := σ (z n) ^ k

theorem sample_bound (hz : Tendsto (fun n => σ (z n)) atTop (𝓝 0)) (P : K[X]) :
    sample σ z P =O[atTop] (fun _ => (1 : ℝ)) := by
  have he := ((P.map σ).continuous.continuousAt.tendsto.comp hz).isBigO_one ℝ
  exact he.congr_left fun n => by simp [sample,Polynomial.eval_map,Polynomial.eval₂_at_apply]

def Near (e f g : ℕ → ℝ) :=
  (f =O[atTop] fun _ => (1 : ℝ)) ∧ (g =O[atTop] fun _ => (1 : ℝ)) ∧
  (fun n => f n - g n) =O[atTop] e

namespace Near

variable {e f g u v : ℕ → ℝ}

theorem refl (e : ℕ → ℝ) (h : f =O[atTop] fun _ => (1 : ℝ)) : Near e f f :=
  ⟨h,h,by simpa using (isBigO_zero (E' := ℝ) e atTop)⟩

theorem trans (h : Near e f g) (h' : Near e g u) : Near e f u :=
  ⟨h.1,h'.2.1,(h.2.2.add h'.2.2).congr_left fun n => by ring⟩

theorem mul (h : Near e f g) (h' : Near e u v) :
    Near e (fun n => f n * u n) (fun n => g n * v n) := by
  refine ⟨(h.1.mul h'.1).congr_right (by simp),(h.2.1.mul h'.2.1).congr_right (by simp),?_⟩
  have ha := (h.2.2.mul h'.1).congr_right (g₂ := e) (by simp)
  have hb := (h.2.1.mul h'.2.2).congr_right (g₂ := e) (by simp)
  exact (ha.add hb).congr_left fun n => by ring

theorem pow (h : Near e f g) (k : ℕ) : Near e (fun n => f n ^ k) (fun n => g n ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact refl _ (isBigO_refl ..)
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem prod {S : Finset I} {f g : I → ℕ → ℝ} (h : ∀ i, Near e (f i) (g i)) :
    Near e (fun n => ∏ i ∈ S, f i n) (fun n => ∏ i ∈ S, g i n) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact refl _ (isBigO_refl ..)
  | @insert a S ha ih => simp only [prod_insert ha]; exact (h a).mul ih

theorem of_agree (hz : Tendsto (fun n => σ (z n)) atTop (𝓝 0))
    {A B : K[X]} {k : ℕ} (h : Agree k (A : K⟦X⟧) B) :
    Near (scale σ z k) (sample σ z A) (sample σ z B) := by
  refine ⟨sample_bound hz _,sample_bound hz _,?_⟩
  obtain ⟨P,hP⟩ := h.polynomial
  apply ((isBigO_refl (scale σ z k) atTop).mul (sample_bound hz P)).congr
  · intro n
    simpa [sample,scale,map_mul,map_sub,map_pow,Polynomial.eval_sub,Polynomial.eval_mul,
      Polynomial.eval_pow] using (congrArg (fun p : K[X] => σ (p.eval (z n))) hP).symm
  · simp

end Near

end TruthMines.GeometricFractions
