import TruthMines.SpinTransport.Locality
import TruthMines.SpinTransport.Barrier

/-!
# Boundary independence at fixed time

A two-point function on any two chains agreeing out to distance `R` differs
by at most `barrier R 1 t`. This is a fixed-time estimate only. We do not
need a linear light cone.
-/

open Matrix
noncomputable section
namespace TruthMines.SpinTransport

variable {n n' p p' m k R : ℕ} {A : Chain n} {B : Chain n'} {t : ℝ}

private def gap (a : Axis) (i i' : ℕ) (s : ℝ) (X : Chain n) (Y : Chain n') :=
  pair (flow (generator n) s X) (spin n a i) -
  pair (flow (generator n') s Y) (spin n' a i')

private lemma short_gap (h : Linked n n' p p' m k A B) (a : Axis) (i i' : ℕ) (s : ℝ) :
    |gap a i i' s A B| ≤ 2 := by
  unfold gap
  refine (abs_sub _ _).trans ((add_le_add (pair_le _ _) (pair_le _ _)).trans ?_)
  rw [size_flow (generator_adj n), size_flow (generator_adj n'), size_unit h.units.1,
    size_unit h.units.2, spin_size, spin_size]
  norm_num

private lemma gap_estimate (h : Linked n n' p p' m k A B)
    (hl : R ≤ p) (hl' : R ≤ p') (hr : p+m+R ≤ n) (hr' : p'+m+R ≤ n')
    (a : Axis) {i : ℕ} (hi : i < m) (ht : 0 ≤ t) :
    |gap a (p+i) (p'+i) t A B| ≤ barrier R k t := by
  induction R generalizing p p' m k i A B t with
  | zero => exact (short_gap h a _ _ _).trans (barrier_trivial (by simp))
  | succ R ih =>
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    obtain ⟨p',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p' ≠ 0 by omega)
    let D (s : ℝ) := gap (n := n) (n' := n') a (p+1+i) (p'+1+i) s
    apply barrier_step (f := fun s => D s A B)
      (g := fun s => D s (rate (generator n) A) (rate (generator n') B)) ht
      (short_gap h a _ _ _)
    · simp only [D, gap, flow_zero, h.initial (by omega) (by omega) a hi, sub_self]
    · intro s
      exact (pair_deriv _ _ _ s).sub (pair_deriv _ _ _ s)
    · intro s hs
      apply h.estimate (by omega) (by omega) (D s)
      · intro X Y Z W
        simp only [D, gap, flow, mul_add, add_mul, pair_add_l]
        ring
      · intro X Y hxy
        have hx := ih hxy (by omega) (by omega) (by omega) (by omega)
          (i := 1+i) (by omega) hs.1.le
        simpa only [D, Nat.add_assoc] using hx

/-- Two-point function of the finite open chain with Pauli normalization. -/
def corr (n : ℕ) (a : Axis) (t : ℝ) (i j : ℕ) :=
  pair (flow (generator n) t (spin n a i)) (spin n a j)

theorem corr_compare (hl : R ≤ p) (hl' : R ≤ p') (hr : p+m+R ≤ n) (hr' : p'+m+R ≤ n')
    (a : Axis) {i j : ℕ} (hi : i < m) (hj : j < m) (ht : 0 ≤ t) :
    |corr n a t (p+i) (p+j) - corr n' a t (p'+i) (p'+j)| ≤ barrier R 1 t :=
  gap_estimate (.atom a i hi) hl hl' hr hr' a hj ht

end TruthMines.SpinTransport
