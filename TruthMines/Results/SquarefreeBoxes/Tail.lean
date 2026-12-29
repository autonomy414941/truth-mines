module

public import TruthMines.Results.SquarefreeBoxes.Preparation

/-! # Large square divisors in a cube, uniformly in the cutoff -/

@[expose] public section

open Real Finset MvPolynomial
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {α τ : Type} [Fintype α] [Fintype τ]

def HasSquare (F : MvPolynomial α ℤ) (Z : ℝ) (x : α → ℕ) : Prop :=
  output F x ≠ 0 ∧ ∃ m : ℕ, Squarefree m ∧ Z < m ∧ (m : ℤ) ^ 2 ∣ output F x

lemma move_cube (v : τ → ℕ) {N : ℕ} {x : Option τ → ℕ} (hx : x ∈ cube (Option τ) N) :
    move v x ∈ cube (Option τ) ((1 + univ.sup v) * N) := by
  apply mem_cube.mpr
  rw [add_mul, one_mul]
  intro i
  cases i with
  | none => exact (mem_cube.mp hx none).trans_le (Nat.le_add_right _ _)
  | some i =>
    exact Nat.add_lt_add_of_lt_of_le (mem_cube.mp hx _)
      (Nat.mul_le_mul (le_sup (mem_univ i)) (mem_cube.mp hx none).le)

lemma option_tail {F : MvPolynomial (Option τ) ℤ}
    (hF : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ Z : ℝ, 0 < Z → Z ≤ N →
    ∀ s : Finset (Option τ → ℕ), (∀ x ∈ s, x ∈ cube (Option τ) N ∧ HasSquare F Z x) →
      Z * #s ≤ C * (N : ℝ)^Fintype.card (Option τ) * (N : ℝ)^ε := by
  obtain ⟨v,hv⟩ := prepare hF
  obtain ⟨C,hC,h⟩ := hv.projected hε
  let L := 1 + univ.sup v
  have hL : 0 < L := by unfold L; omega
  refine ⟨C * (L : ℝ)^Fintype.card τ * (L : ℝ)^(1+ε),by positivity,?_⟩
  intro N hN Z hZ hZN s hs
  have hn := Nat.le_mul_of_pos_left N hL
  rw [← card_image_of_injective s (move_injective v)]
  refine (h (L*N) (by positivity) Z hZ (hZN.trans (by exact_mod_cast hn)) _ ?_).trans_eq ?_
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hb,hh⟩ := hs x hx
    refine ⟨move_cube v hb, ?_⟩
    rw [Large, move_output]
    exact hh
  · rw [Nat.cast_mul, mul_pow, mul_rpow (by positivity) (by positivity),
      Fintype.card_option, pow_succ, rpow_add (by positivity : 0 < (N : ℝ)), rpow_one]
    ring

theorem cube_tail [Nonempty α] {F : MvPolynomial α ℤ}
    (hF : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ Z : ℝ, 0 < Z → Z ≤ N →
    ∀ s : Finset (α → ℕ), (∀ x ∈ s, x ∈ cube α N ∧ HasSquare F Z x) →
      Z * #s ≤ C * (N : ℝ)^Fintype.card α * (N : ℝ)^ε := by
  obtain ⟨a⟩ := ‹Nonempty α›
  let e := Equiv.optionSubtypeNe a
  let f (x : α → ℕ) := x ∘ e
  have hi : Function.Injective f := by
    intro x y he
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact congrFun he i
  have h : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) (rename e.symm F)) := by
    rw [map_rename]
    exact transport_squarefree (renameEquiv ℚ e.symm).toMulEquiv hF
  obtain ⟨C,hC,h⟩ := option_tail h hε
  refine ⟨C,hC,?_⟩
  intro N hN Z hZ hZN s hs
  rw [← card_image_of_injective s hi, ← Fintype.card_congr e]
  apply h N hN Z hZ hZN
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hb,hh⟩ := hs x hx
  refine ⟨mem_cube.mpr (fun i => mem_cube.mp hb (e i)), ?_⟩
  have he : output (rename e.symm F) (f x) = output F x := by
    simp [output,eval_rename,f,Function.comp_def]
  rw [HasSquare, he]
  exact hh

end SquarefreeBoxes
