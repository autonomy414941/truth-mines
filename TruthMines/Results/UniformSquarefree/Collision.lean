module

public import TruthMines.Results.UniformSquarefree.Window
public import TruthMines.Results.UniformSquarefree.CellCount
public import Mathlib.Algebra.Polynomial.Taylor

/-! # A colliding pair forces a divisor of the auxiliary resultant -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

variable {p n r : ℕ} {D : ℤ} {q f : ℤ[X]}

lemma collision (hp : p.Prime) (hr : 0 < r) (hD : Resultant q D)
    (h₁ : (p : ℤ)^(r+1) ∣ q.eval (n : ℤ))
    (h₂ : (p : ℤ)^(r+1) ∣ q.eval ((n : ℤ) + (p : ℤ)^r)) :
    p ∣ D.natAbs := by
  obtain ⟨c,he⟩ := q.exists_mul_sq_add_linear_part_eq_eval_add (n : ℤ) ((p : ℤ)^r)
  have hc : (p : ℤ)^(r+1) ∣ c * ((p : ℤ)^r)^2 :=
    dvd_mul_of_dvd_right (by rw [← pow_mul]; exact pow_dvd_pow _ (by omega)) _
  rw [← he,dvd_add_left h₁,dvd_add_right hc,pow_succ',
    mul_dvd_mul_iff_right (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))] at h₂
  obtain ⟨a,b,hab⟩ := hD n
  rw [← Int.natCast_dvd,← hab]
  exact dvd_add (dvd_mul_of_dvd_right ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans h₁) _)
    (dvd_mul_of_dvd_right h₂ _)

lemma dense_cell (hp : p.Prime) (hr : 0 < r) (hD : Resultant q D) (hq : rat f ∣ rat q)
    (h : full f p (r+1) n r) : p ∣ (f.content * D).natAbs := by
  let g := C f.content * q
  have hg : Resultant g (f.content * D) := by
    intro i
    obtain ⟨a,b,hab⟩ := hD i
    refine ⟨a,b,?_⟩
    simp only [g,eval_mul,eval_C,derivative_C_mul,← hab]
    ring
  have hd (i : ℕ) (hi : i ≡ n [MOD p^r]) : (p : ℤ)^(r+1) ∣ g.eval (i : ℤ) := by
    rw [← Nat.cast_pow,eval_mul,eval_C]
    exact (Int.natCast_dvd.mpr (h i hi)).trans (absorb_content hq i)
  apply collision hp hr hg (hd _ (Nat.ModEq.refl _))
  simpa only [Nat.cast_add,Nat.cast_pow] using hd _ Nat.add_modEq_right

end UniformSquarefree
