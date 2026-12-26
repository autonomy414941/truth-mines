module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudePoles

/-!
# Euler operators in the interior algebra and their regular traces
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


def E (s : ℝ) (n : ℕ) (f : A) := pole s * D f + n*f
def E2 (s : ℝ) (n : ℕ) (f : A) := E s (n+1) (E s (n+2) f)
def E4 (s t : ℝ) (n p : ℕ) (f : A) := E2 s n (E2 t p f)

lemma E_restrict (s : ℝ) (n : ℕ) {f : Fn} (hf : Regular f) :
    E s n (restrict f hf) = restrict (euler s n f) (euler_regular hf s n) := by
  rw [E, D_restrict]
  apply ext
  intro z
  simp [pole, euler, Complex.real_smul]

lemma four_regular (s t : ℝ) (n p : ℕ) {f : Fn} (hf : Regular f) :
    Regular (four s t n p f) :=
  euler_regular (euler_regular (euler_regular (euler_regular hf _ _) _ _) _ _) _ _

lemma E4_restrict (s t : ℝ) (n p : ℕ) {f : Fn} (hf : Regular f) :
    E4 s t n p (restrict f hf) = restrict (four s t n p f) (four_regular s t n p hf) := by
  rw [E4, E2, E2, E_restrict, E_restrict, E_restrict, E_restrict]
  rfl

lemma D_pole_succ (s : ℝ) (n : ℕ) (f : A) :
    D (pole s ^ (n+1) * f) = pole s ^ n * E s (n+1) f := by
  rw [D_mul, pow_succ, D_mul, D_pole, E, Nat.cast_succ]
  linear_combination f * pole_pow s n

lemma single_fourth (s : ℝ) (n : ℕ) (f : A) :
    D (D (D (D (pole s ^ (n+4) * f)))) = pole s ^ n * E4 s s n (n+2) f := by
  rw [D_pole_succ s (n+3), D_pole_succ s (n+2), D_pole_succ s (n+1), D_pole_succ s n]
  rfl

lemma D_nat (n : ℕ) : D (n:A) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

lemma D_E (s : ℝ) (n : ℕ) (f : A) : D (E s n f) = E s (n+1) (D f) := by
  rw [E, D_add, D_mul, D_pole, D_mul, D_nat, E, Nat.cast_succ]
  ring

lemma split_fourth {s : ℝ} (hs : s = 1 ∨ s = -1) (f : A) :
    D (D (D (D (radial^2 * f)))) = E4 s (-s) 2 0 f := by
  have hp : radial^2 * f = pole s^2 * (pole (-s)^2 * f) := by
    rw [← mul_assoc, ← mul_pow, pole_pair hs]
    ring
  rw [hp, D_pole_succ s 1, D_pole_succ s 0, pow_zero, one_mul, D_E, D_E, D_E, D_E,
    D_pole_succ (-s) 1, D_pole_succ (-s) 0, pow_zero, one_mul]
  rfl

end TruthMines.SubextremalKerrHorizonGluing.Latitude
