module

public import TruthMines.Results.SquarefreeBoxes.Clearing
public import TruthMines.Results.SquarefreeBoxes.Shear

/-! # Putting a squarefree polynomial in the coordinates for projection -/

@[expose] public section

open Finset MvPolynomial
noncomputable section
namespace SquarefreeBoxes

variable {τ : Type}

lemma rational_flat (v : τ → ℕ) (F : MvPolynomial (Option τ) ℤ) :
    (flat v F).map (MvPolynomial.map (Int.castRingHom ℚ)) =
      optionEquivLeft ℚ τ (shear v ℚ (MvPolynomial.map (Int.castRingHom ℚ) F)) := by
  change Polynomial.map _ (optionEquivLeft ℤ τ (aeval (shift (-(fun i => (v i : ℤ)))) F)) =
    optionEquivLeft ℚ τ (aeval (shift (-(fun i => (v i : ℚ)))) _)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, hp]
    cases i <;> simp [shift]

lemma certificate_resultant {p : Poly τ} (hc : Certificate p) :
    ∃ G : MvPolynomial τ ℤ, G ≠ 0 ∧ ∀ t, Resultant (fibre p t) (output G t) := by
  obtain ⟨G,hG,a,b,he⟩ := hc
  refine ⟨G,hG,?_⟩
  intro t n
  let f := (aeval (R := ℤ) (fun i => (t i : ℤ))).toRingHom
  have hh := congrArg (fun q : Poly τ => (q.map f).eval (n : ℤ)) he
  refine ⟨(a.map f).eval (n : ℤ), (b.map f).eval (n : ℤ), ?_⟩
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C] at hh
  unfold fibre atBase
  rw [Polynomial.derivative_map]
  exact hh

theorem prepare [Fintype τ] {F : MvPolynomial (Option τ) ℤ}
    (hF : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) :
    ∃ v : τ → ℕ, Prepared (flat v F) := by
  obtain ⟨v,hv⟩ := choose_direction (F := F)
    (fun h => hF.ne_zero (by rw [h, map_zero]))
  refine ⟨v,flat_constant hv,certificate_resultant (certificate_integral ?_)⟩
  rw [rational_flat]
  exact transport_squarefree (optionEquivLeft ℚ τ).toMulEquiv
    (transport_squarefree (shear v ℚ).toMulEquiv hF)

def move (v : τ → ℕ) (x : Option τ → ℕ) : Option τ → ℕ
  | none => x none
  | some i => x (some i) + v i * x none

lemma move_injective (v : τ → ℕ) : Function.Injective (move v) := by
  intro x y he
  have h : x none = y none := congrFun he none
  funext j
  cases j with
  | none => exact h
  | some i => simpa [move,h] using congrFun he (some i)

lemma move_output (v : τ → ℕ) (F : MvPolynomial (Option τ) ℤ) (x : Option τ → ℕ) :
    (fibre (flat v F) (move v x ∘ some)).eval (move v x none : ℤ) = output F x := by
  rw [flat, ← output_fibre, show liftTuple (move v x ∘ some) (move v x none) = move v x from
    funext fun i => by cases i <;> rfl]
  change output (aeval (shift (-(fun i => (v i : ℤ)))) F) (move v x) = _
  unfold output
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul]
    cases i <;> simp [move, shift]

end SquarefreeBoxes
