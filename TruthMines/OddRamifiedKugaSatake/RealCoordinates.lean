module

public import TruthMines.OddRamifiedKugaSatake.Detection
public import TruthMines.OddRamifiedKugaSatake.HodgeEnd

/-!
# Real coordinates at both embeddings of the real quadratic field

On the six-dimensional scalar extension the trace form is the sum
of the two ternary real forms. The two real coordinates per entry
together detect zero on the entire scalar extension.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM
open scoped QuadraticAlgebra TensorProduct

/-- The other real embedding. -/
def tau : E ℚ →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨-s, by rw [← sq, neg_sq, s_sq]; norm_num [Rat.smul_def]⟩

theorem tau_apply (a : E ℚ) : tau a = (a.re : ℝ) - s * (a.im : ℝ) := by
  rw [tau, QuadraticAlgebra.lift_apply_apply]
  simp [Rat.smul_def, mul_comm, sub_eq_add_neg]

@[simp] theorem tau_root : tau (root ℚ) = -s := by simp [tau_apply, root]

theorem trace_split (a : E ℚ) :
    ((QuadraticAlgebra.trace a : ℚ) : ℝ) = sigma a + tau a := by
  rw [sigma_apply, tau_apply, QuadraticAlgebra.trace_def]
  simp
  ring

theorem tau_positive {u : ℚ}
    (hp : ∃ a b : E ℚ, a ^ 2 + b ^ 2 = coefficient u) :
    0 < tau (coefficient u) := by
  obtain ⟨a, b, he⟩ := hp
  have hn : tau (coefficient u) ≠ 0 := (map_ne_zero_iff tau tau.injective).2
    (coefficient_ne_zero u)
  apply lt_of_le_of_ne _ hn.symm
  rw [← he, map_add, map_pow, map_pow]
  positivity

/-- The second rational component of an entry. -/
def componentIm (i : Fin 3) : Six →ₗ[ℚ] ℚ where
  toFun x := (x i).im
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Component at the distinguished embedding. -/
def pos (i : Fin 3) : Space Six →ₗ[ℝ] ℝ :=
  evaluateReal (component i) + s • evaluateReal (componentIm i)

/-- Component at the conjugate embedding. -/
def neg (i : Fin 3) : Space Six →ₗ[ℝ] ℝ :=
  evaluateReal (component i) - s • evaluateReal (componentIm i)

theorem pos_inc (i : Fin 3) (v : Six) : pos i (inc v) = sigma (v i) := by
  rw [pos, LinearMap.add_apply, LinearMap.smul_apply, evaluate_inc, evaluate_inc,
    smul_eq_mul, sigma_apply]
  rfl

theorem neg_inc (i : Fin 3) (v : Six) : neg i (inc v) = tau (v i) := by
  rw [neg, LinearMap.sub_apply, LinearMap.smul_apply, evaluate_inc, evaluate_inc,
    smul_eq_mul, tau_apply]
  rfl

/-- Reconstruct the i-th term in the scalar extension of the standard basis. -/
def term (i : Fin 3) (v : Six) (x : Space Six) :=
  evaluateReal (component i) x • inc v + evaluateReal (componentIm i) x • inc (act Six v)

theorem term_inc (i : Fin 3) (v x : Six) : term i v (inc x) = inc (x i • v) := by
  change term i v (inc x) = inc (fieldMap Six (x i) v)
  rw [term, evaluate_inc, evaluate_inc, Rat.cast_smul_eq_qsmul, Rat.cast_smul_eq_qsmul,
    fieldMap_apply, map_add, map_smul, map_smul]
  rfl

theorem recover_real (x : Space Six) :
    x = term 0 v₀ x + term 1 v₁ x + term 2 v₂ x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    have he : v = v 0 • v₀ + v 1 • v₁ + v 2 • v₂ := by
      funext i
      fin_cases i <;> simp [v₀, v₁, v₂]
    have h : inc v = term 0 v₀ (inc v) + term 1 v₁ (inc v) + term 2 v₂ (inc v) := by
      rw [term_inc, term_inc, term_inc, ← map_add, ← map_add, ← he]
    rw [← smul_inc]
    have hc := congrArg (fun x => c • x) h
    simp only [term, map_smul, smul_eq_mul, mul_smul, smul_add] at hc ⊢
    exact hc
  | add x y hx hy =>
    have h := congrArg₂ (· + ·) hx hy
    simp only [term, map_add, add_smul] at h ⊢
    exact h.trans (by module)

theorem coordinates_zero (x : Space Six) (p : ∀ i, pos i x = 0)
    (n : ∀ i, neg i x = 0) : x = 0 := by
  have h (i : Fin 3) (v : Six) : term i v x = 0 := by
    have a := p i
    have b := n i
    rw [pos, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at a
    rw [neg, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at b
    have u : evaluateReal (component i) x = 0 := by linear_combination (a + b) / 2
    have w : evaluateReal (componentIm i) x = 0 := (mul_eq_zero.mp
      (show s * evaluateReal (componentIm i) x = 0 by linear_combination (a - b) / 2)).resolve_left s_ne
    rw [term, u, w, zero_smul, zero_smul, zero_add]
  exact (recover_real x).trans (by rw [h, h, h, zero_add, zero_add])

end KS

end TruthMines.OddRamifiedKugaSatake
