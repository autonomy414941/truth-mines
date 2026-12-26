module

public import TruthMines.Results.EFunctions.CyclicFrame

/-!
# Differentiating weighted tests

A test of weight w may mix under differentiation with tests of at
least that weight. A step costs at most one coefficient of vanishing,
including when the connection has a singularity at the origin.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open PowerSeries Matrix Finset

variable {I L J : Type} {g : Poly} {D : Connection g (I → Poly)}
    {f : L → Test I} {w : L → ℕ}

def Compatible (D : Connection g (I → Poly)) (f : L → Test I) (w : L → ℕ) : Prop :=
  ∀ (x : I → Poly) (l : L) (h : ℕ),
    X ^ (h+1) ∣ f l x → (∀ j, w l ≤ w j → X ^ h ∣ f j x) → X ^ h ∣ f l (D.op x)

lemma dvd_deriv {h : ℕ} {a : Series} (ha : X ^ (h+1) ∣ a) : X ^ h ∣ derivative a := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_derivative, X_pow_dvd_iff.mp ha _ (Nat.succ_lt_succ hi), zero_mul]

lemma Compatible.restrict [Fintype J] (h : Compatible D f w)
    {b : J → I → Poly} {C : Matrix J J Poly} (hs : Stable D b C) :
    Compatible (Connection.coordinates g Cᵀ) (restrictTests f b) w := by
  intro x l n h₁ h₂
  change _ ∣ f l (combine b _)
  rw [← hs.combine_op]
  exact h _ l n h₁ h₂

def Vanishes (f : L → Test I) (w : L → ℕ) (s H : ℕ) (p : I → Poly) : Prop :=
  ∀ l, X ^ (s*w l - H) ∣ f l p

lemma Compatible.iterate (h : Compatible D f w) {s H : ℕ} {p : I → Poly}
    (hp : Vanishes f w s H p) (k : ℕ) : Vanishes f w s (H+k) (D.op^[k] p) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro l
    by_cases hz : s*w l ≤ H+k.succ
    · simp [Nat.sub_eq_zero_of_le hz]
    apply h
    · exact dvd_trans (pow_dvd_pow _ (by omega)) (ih l)
    · intro j hj
      have hh := Nat.mul_le_mul_left s hj
      exact dvd_trans (pow_dvd_pow _ (by omega)) (ih j)

lemma det_dvd [Fintype J] [DecidableEq J] (M : Matrix J J Series) (m : J → ℕ)
    (h : ∀ i j, X ^ m j ∣ M i j) : X ^ ∑ j, m j ∣ M.det := by
  rw [Matrix.det_apply', ← prod_pow_eq_pow_sum]
  exact dvd_sum fun σ _ => dvd_mul_of_dvd_right
    (prod_dvd_prod_of_dvd _ _ fun j _ => h (σ j) j) _

lemma Compatible.det_order (h : Compatible D f w) {s H r : ℕ} {p : I → Poly}
    (hp : Vanishes f w s H p) {u : Fin r → L}
    (hu : testDet f (D.consecutive p r) u ≠ 0) :
    s * (∑ j, w (u j)) ≤ ord (testDet f (D.consecutive p r) u) + r * (H+r) := by
  let m (j : Fin r) := s*w (u j) - (H+r)
  have he : ∑ j, m j ≤ ord (testDet f (D.consecutive p r) u) := by
    refine (le_ord hu).mpr (det_dvd _ _ ?_)
    intro i j
    have := i.isLt
    exact dvd_trans (pow_dvd_pow _ (by unfold m; omega)) (h.iterate hp i.val (u j))
  rw [mul_sum]
  calc
    _ ≤ ∑ j, (m j + (H+r)) := sum_le_sum fun j _ => by unfold m; omega
    _ ≤ _ := by simpa [sum_add_distrib] using Nat.add_le_add_right he (r*(H+r))

end TruthMines.EFunctions
