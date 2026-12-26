module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Attainable counts on two cycles

A profile counts the preimages of one point on two cycles of sizes
$a,b$. The total score uses integer weights $N,M$. The averaging
condition below tests just linear functions of the first count and
the score. The proof uses the two coordinates separately even when
the score gives very little weight to the second cycle.
-/

@[expose] public section

namespace TruthMines.Results.TwoCycleReset

/-- Two families of short words, averaged with equal weights, send
$M/2$ points from the first cycle to the second and $N/2$ in reverse.
Uniform rotations within each cycle give the following mean change
in the first count. -/
def shift (a b M i j : ℕ) : ℚ :=
  (M : ℚ) / 2 * (j / (b : ℚ) - i / (a : ℚ))

def score (N M i j : ℕ) := N*i + M*j

/-- Abstract hypotheses on the attainable profiles through each time.
One step here may represent a whole block of letters. -/
structure Profiles (n a b N M : ℕ) (hit : ℕ → ℕ → ℕ → Prop) : Prop where
  left : 0 < a
  right : 0 < b
  le : a ≤ n
  le' : b ≤ n
  pos : 0 < M
  bound : M ≤ 2*n
  start : hit 0 1 0
  mono : ∀ {t u i j}, t ≤ u → hit t i j → hit u i j
  size : ∀ {t i j}, hit t i j → j ≤ b
  improve : ∀ {t i j}, hit t i j → 0 < i + j → i < a →
    ∃ x y, hit (t+1) x y ∧ score N M i j < score N M x y
  mean : ∀ {t i j}, hit t i j → ∀ p q c : ℚ,
    (∀ x y, hit (t+1) x y → p * x + q * score N M x y ≤ c) →
    p * ((i : ℚ) + shift a b M i j) + q * score N M i j ≤ c

namespace Profiles

variable {n a b N M t i j s K D : ℕ} {hit : ℕ → ℕ → ℕ → Prop}
    (P : Profiles n a b N M hit)

lemma shift_lower (ha : 0 < a) (hb : 0 < b) (hi : i ≤ s) (hK : s*b ≤ K*a) :
    (M : ℚ) * j - M*K ≤ 2*b * shift a b M i j := by
  have hh : (i : ℚ)*b ≤ K*(a : ℚ) := by
    exact_mod_cast (Nat.mul_le_mul_right _ hi).trans hK
  have he : 2*b * shift a b M i j = (M : ℚ) * (j - i*b/(a : ℚ)) := by
    unfold shift
    field_simp
  rw [he, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left ((div_le_iff₀ (by positivity)).mpr hh) _)
    (by positivity)

include P

/-- A profile with a maximal first count has a small second count. -/
lemma on_top (ht : hit t s j) (hK : s*b ≤ K*a)
    (hc : ∀ x y, hit (t+1) x y → x ≤ s) : j ≤ K := by
  have hp := P.pos
  have h := P.mean ht 1 0 s (by
    intro x y he
    simpa using (show (x : ℚ) ≤ s by exact_mod_cast hc x y he))
  have hh := shift_lower (M := M) (j := j) P.left P.right (le_refl s) hK
  have h₀ : shift a b M s j ≤ 0 := by linarith
  apply Nat.le_of_mul_le_mul_left _ hp
  have : (M : ℚ)*j ≤ M*K := by
    linarith only [hh, mul_nonpos_of_nonneg_of_nonpos
      (show (0:ℚ) ≤ 2*b by positivity) h₀]
  exact_mod_cast this

/-- Over h more steps with the first count capped at s, repeated
averaging bounds the score surplus by the current deficit. -/
lemma surplus (hK : s*b ≤ K*a) (h : ℕ) (ht : hit t i j)
    (hc : ∀ x y, hit (t+h) x y → x ≤ s) :
    (h : ℚ) * (score N M i j - (score N M s K : ℚ)) ≤
      2*b*((s : ℚ)-i) := by
  induction h generalizing t i j with
  | zero =>
    have hi : (i : ℚ) ≤ s := by exact_mod_cast hc _ _ (by simpa using ht)
    rw [Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hi)
  | succ h ih =>
    have hi := hc _ _ (P.mono (Nat.le_add_right _ _) ht)
    have h₁ := P.mean ht (2*b) h (2*b*s + h*(score N M s K : ℚ)) (by
      intro x y hxy
      have hh := ih hxy (by simpa only [Nat.succ_eq_add_one, add_assoc, add_comm 1] using hc)
      linarith only [hh])
    have hn : (N : ℚ)*i ≤ N*s := by exact_mod_cast Nat.mul_le_mul_left N hi
    have hh := shift_lower (M := M) (j := j) P.left P.right hi hK
    simp only [score, Nat.cast_add, Nat.cast_mul, Nat.cast_succ] at h₁ ⊢
    linarith only [h₁,hn,hh]

/-- If the weight ratio is moderate, the second count is still
controlled even off the top level. -/
lemma second_bound (ht : hit t i j) (hK : s*b ≤ K*a) (hs : s ≤ K)
    (hD : 0 < D) (hn : b ≤ D*D) (hr : N ≤ D*M)
    (hc : ∀ x y, hit (t+D) x y → x ≤ s) : j ≤ 4*K*D := by
  have hh := P.surplus hK D ht hc
  have hscore : score N M i j * D + 2*b*i ≤ score N M s K * D + 2*b*s := by
    have he : (score N M i j : ℚ) * D + 2*b*i ≤ (score N M s K : ℚ) * D + 2*b*s := by
      linarith only [hh]
    exact_mod_cast he
  have hh₁ := Nat.mul_le_mul_right D (Nat.mul_le_mul hr hs)
  have hh₂ : 2*b*s ≤ 2*(D*D)*K*M := (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hs).trans
    (Nat.le_mul_of_pos_right _ P.pos)
  have hh₃ : M*K*D ≤ M*K*D*D := Nat.le_mul_of_pos_right _ hD
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos P.pos hD)
  unfold score at hscore
  linarith only [hh₁,hh₂,hh₃,hscore,Nat.zero_le (N*i*D),Nat.zero_le (2*b*i)]

end Profiles
end TruthMines.Results.TwoCycleReset
