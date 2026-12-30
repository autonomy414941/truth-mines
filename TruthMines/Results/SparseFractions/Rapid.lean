module

public import TruthMines.Results.SparseFractions.Freedom
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Exact relations on sufficiently good algebraic approximations

The accuracy here is measured relative to the prefix length. At every
fixed exponential rate the rescaled error tends to zero. This condition
is preserved by polynomial operations. In a fixed number field, it forces
literal vanishing for a sequence of linear height cost tending to zero.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset Real
open TruthMines.Core.NumberTheory.Arith
open scoped Classical Topology

variable {K I : Type} [Field K] [NumberField K] {u : ℕ → ℕ}

/-- Approximation to every fixed exponential order in the prefix length. -/
def Rapid (u : ℕ → ℕ) (x : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ C : ℝ, Tendsto (fun n => exp (C * ((u n : ℝ) + 1)) * (x n - a)) atTop (𝓝 0)

namespace Rapid

variable {x y : ℕ → ℝ} {a b : ℝ}

theorem const (a : ℝ) : Rapid u (fun _ => a) a := by
  intro C
  simp

theorem tends (hx : Rapid u x a) : Tendsto x atTop (𝓝 a) := by
  simpa using (hx 0).add_const a

theorem add (hx : Rapid u x a) (hy : Rapid u y b) :
    Rapid u (fun n => x n + y n) (a+b) := by
  intro C
  have ht := (hx C).add (hy C)
  rw [zero_add] at ht
  exact ht.congr fun n => by ring

theorem mul (hx : Rapid u x a) (hy : Rapid u y b) :
    Rapid u (fun n => x n * y n) (a*b) := by
  intro C
  have ht := ((hx C).mul hy.tends).add ((hy C).mul_const a)
  rw [zero_mul,zero_mul,zero_add] at ht
  exact ht.congr fun n => by ring

theorem vanish (σ : K →+* ℝ) {v : ℕ → K} (hv : Fits u v)
    (hz : Rapid u (fun n => σ (v n)) 0) : ∀ᶠ n in atTop, v n = 0 := by
  obtain ⟨C,hC⟩ := hv
  let D : ℝ := Module.finrank ℚ K
  have hd : 0 ≤ D := Nat.cast_nonneg _
  have ht := (tendsto_zero_iff_abs_tendsto_zero _).mp (hz (D*C))
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  simp only [Function.comp_apply,sub_zero,abs_mul,abs_of_pos (exp_pos _)] at hn
  by_contra he
  have hb : |σ (v n)⁻¹| ≤ exp (D*C*((u n : ℝ)+1)) := by
    refine (abs_le σ (v n)⁻¹).trans (exp_le_exp.mpr ?_)
    rw [height_inv,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC n) hd
  have heq : |σ (v n)⁻¹| * |σ (v n)| = 1 := by
    rw [← abs_mul,← map_mul,inv_mul_cancel₀ he,map_one,abs_one]
  exact hn.not_ge (heq.ge.trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))

open MvPolynomial

theorem relation (σ : K →+* ℝ) {v : ℕ → I → K} {z : I → ℝ}
    (hv : ∀ i, Fits u (fun n => v n i))
    (hz : ∀ i, Rapid u (fun n => σ (v n i)) (z i))
    (P : MvPolynomial I ℚ) (hp : aeval z P = 0) :
    ∀ᶠ n in atTop, aeval (v n) P = 0 := by
  have he (Q : MvPolynomial I ℚ) :
      Fits u (fun n => aeval (v n) Q) ∧
        Rapid u (fun n => σ (aeval (v n) Q)) (aeval z Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      simp only [aeval_C,RingHom.map_rat_algebraMap]
      exact ⟨Fits.const _,const _⟩
    | add p q ih jh =>
      simp only [map_add]
      exact ⟨ih.1.add jh.1,ih.2.add jh.2⟩
    | mul_X p i ih =>
      simp only [map_mul,aeval_X]
      exact ⟨ih.1.mul (hv i),ih.2.mul (hz i)⟩
  obtain ⟨h₁,h₂⟩ := he P
  rw [hp] at h₂
  exact vanish σ h₁ h₂

end Rapid

end TruthMines.SparseFractions
