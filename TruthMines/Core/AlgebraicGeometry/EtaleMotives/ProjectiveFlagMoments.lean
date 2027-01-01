/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Abel

/-! # Integral moment recovery for a hyperplane filtration

An additive proof used to identify the Chow coordinates, without assuming
that localization at a closed hyperplane is injective. -/

@[expose] public section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.Flag
universe u v
variable {A : Type u} [AddCommGroup A] {P : ℕ → Type v} [∀ n, AddCommGroup (P n)]
  (F : ∀ n, A →+ P n) (I : ∀ n, P n →+ P (n+1)) (C : ∀ n, P n →+ P n) (D : ∀ n, P n →+ A)

private def moment (n : ℕ) : ℕ → P n →+ A
  | 0 => D n
  | j+1 => (moment n j).comp (C n)

private theorem moment_closed
    (hD : ∀ n x, D (n+1) (I n x) = D n x)
    (hC : ∀ n x, C (n+1) (I n x) = I n (C n x)) (n j : ℕ) (x : P n) :
    moment C D (n+1) j (I n x) = moment C D n j x := by
  induction j generalizing x with
  | zero => exact hD n x
  | succ j ih => simpa only [moment,AddMonoidHom.comp_apply,hC] using ih (C n x)

private theorem moment_flat
    (h₀ : ∀ a, D 0 (F 0 a) = a) (hD' : ∀ n a, D (n+1) (F (n+1) a) = 0)
    (hCF : ∀ n a, C (n+1) (F (n+1) a) = I n (F n a))
    (hD : ∀ n x, D (n+1) (I n x) = D n x)
    (hC : ∀ n x, C (n+1) (I n x) = I n (C n x)) (n j : ℕ) (hj : j ≤ n) (a : A) :
    moment C D n j (F n a) = if j = n then a else 0 := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j; simpa only [eq_self,ite_true,moment] using h₀ a
  | succ n ih =>
    cases j with
    | zero => simpa only [moment,Nat.zero_ne_add_one,ite_false] using hD' n a
    | succ j =>
      change moment C D (n+1) j (C (n+1) (F (n+1) a)) = _
      rw [hCF,moment_closed I C D hD hC,ih _ (Nat.le_of_succ_le_succ hj)]
      simp


/-- Integration of the jth hyperplane power against the full cylinder.
Only the top power has nonzero pushforward, with positive sign. -/
theorem push_iterate_flat
    (h₀ : ∀ a, D 0 (F 0 a) = a) (hD' : ∀ n a, D (n+1) (F (n+1) a) = 0)
    (hCF : ∀ n a, C (n+1) (F (n+1) a) = I n (F n a))
    (hD : ∀ n x, D (n+1) (I n x) = D n x)
    (hC : ∀ n x, C (n+1) (I n x) = I n (C n x)) (n j : ℕ) (hj : j ≤ n) (a : A) :
    D n ((C n)^[j] (F n a)) = if j = n then a else 0 := by
  have H (b : P n) (d : ℕ) : D n ((C n)^[d] b) = moment C D n d b := by
    induction d generalizing b with
    | zero => rfl
    | succ d ih => exact ih (C n b)
  exact (H (F n a) j).trans (moment_flat F I C D h₀ hD' hCF hD hC n j hj a)

/-- Columns are arranged in ascending fibre dimension; the last is the
flat pullback, and all preceding columns lie in the actual hyperplane. -/
def expansion : (n : ℕ) → (Fin (n+1) → A) → P n
  | 0, a => F 0 (a 0)
  | n+1, a => I n (expansion n (fun j ↦ a j.castSucc)) + F (n+1) (a (Fin.last (n+1)))

/-- Successive localization generates the flag columns; the global proper
moment calculation independently detects the coefficients. -/
theorem expansion_surjective (h₀ : Function.Surjective (F 0))
    (hg : ∀ n z, ∃ b a, z = I n b + F (n+1) a) (n : ℕ) :
    Function.Surjective (expansion F I n) := by
  induction n with
  | zero =>
    intro z; obtain ⟨a,ha⟩ := h₀ z; exact ⟨fun _ ↦ a,ha⟩
  | succ n ih =>
    intro z; obtain ⟨u,v,e⟩ := hg n z; obtain ⟨a,ha⟩ := ih u
    refine ⟨Fin.snoc a v,?_⟩
    simpa only [expansion,Fin.snoc_castSucc,Fin.snoc_last,ha] using e.symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.Flag
