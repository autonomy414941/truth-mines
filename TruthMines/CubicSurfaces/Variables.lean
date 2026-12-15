import TruthMines.CubicSurfaces.Extraction
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Keeping a nonzero polynomial nonzero when choosing the slope -/

open Finset MvPolynomial Filter
open scoped Classical
noncomputable section
namespace CubicSurfaces

abbrev Slot (m : ℕ) := Option (Fin m × Fin 2)
abbrev Samples (m : ℕ) := Fin m → Point

variable {m : ℕ}

def params (X K : ℕ) (u : Samples m) : Slot m → ℚ
  | none => (slope X K : ℚ)
  | some (i,j) => proj (u i) j

def assign (a : Slot m → ℚ) (t : ℚ) : Slot m → ℚ
  | none => t
  | some k => a (some k)

lemma slope_inj (K : ℕ) : Function.Injective (fun X => (slope X K : ℚ)) := by
  intro X Y he
  have he' : X^(2*K+1) = Y^(2*K+1) := by
    simp only [slope] at he
    exact_mod_cast he
  exact Nat.pow_left_injective (by omega : 2*K+1 ≠ 0) he'

lemma initial (K : ℕ) {p : MvPolynomial (Slot m) ℚ} (hp : p ≠ 0) :
    ∀ᶠ X : ℕ in atTop, ∃ a : Slot m → ℚ, a none = (slope X K : ℚ) ∧ eval a p ≠ 0 := by
  obtain ⟨a,ha⟩ : ∃ a : Slot m → ℚ, eval a p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun z => by rw [map_zero]; exact h z)
  let f : Slot m → Polynomial ℚ := fun i =>
    if i = none then Polynomial.X else Polynomial.C (a i)
  let g := eval₂Hom Polynomial.C f
  have he (t : ℚ) (r : MvPolynomial (Slot m) ℚ) :
      (g r).eval t = eval (assign a t) r := by
    induction r using MvPolynomial.induction_on with
    | C c => simp [g]
    | add r s hr hs => simp [hr,hs]
    | mul_X r i hr =>
      have hi : (g (X i)).eval t = assign a t i := by
        cases i <;> simp [g,f,assign]
      rw [map_mul,Polynomial.eval_mul,hr,hi,map_mul,eval_X]
  have hg : g p ≠ 0 := by
    intro hz
    have hu := he (a none) p
    have ht : assign a (a none) = a := by ext i; cases i <;> rfl
    exact ha (by rw [ht, hz, Polynomial.eval_zero] at hu; exact hu.symm)
  have ht := (slope_inj K).tendsto_cofinite.mono_left atTop_le_cofinite
  filter_upwards [ht.eventually (Polynomial.eventually_eval_ne_zero_cofinite hg)] with X hh
  exact ⟨assign a (slope X K),rfl,by rw [← he]; exact hh⟩

end CubicSurfaces
