module

public import TruthMines.Results.SevenTermProgressions.Averaging
public import TruthMines.Results.SevenTermProgressions.LinearDigits
public import TruthMines.Results.SevenTermProgressions.QuadraticDigits
public import TruthMines.Results.SevenTermProgressions.Quartic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplying the three densities

Keep numerators and denominators separate. At each step the radius
interval is at least as large as the square of the free scale B.
Hence the extra cost of translation is at most linear in the dimension,
with a constant depending on the fixed base multiplier.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.SevenTermProgressions

def fee (b : ℤ) (d : ℕ) : ℤ :=
  (40000000*(d : ℤ)+1)^7 * (((d : ℤ)+1)*b^2+1)

theorem fee_pos (b : ℤ) (d : ℕ) : 0 < fee b d := by
  unfold fee
  positivity

private theorem combine {B b s M R T X Y Z : ℤ} {d : ℕ}
    (hB : 0 < B) (hb : 0 < b) (hs : 0 < s) (hM : B^2 ≤ M)
    (hR : 0 < R) (hT : 0 < T) (hZ : 0 ≤ Z)
    (pool : (s*B)^d ≤ (40000000*(d : ℤ)+1)^7 * X)
    (radii : R*M ≤ T*Y) (slice : X*Y ≤ (((d : ℤ)+1)*(b*B)^2+M)*Z) :
    (s^d*R)*(b*B)^d ≤ (b^d*T*fee b d)*Z := by
  have loss : ((d : ℤ)+1)*(b*B)^2+M ≤ (((d : ℤ)+1)*b^2+1)*M := by
    linarith [mul_le_mul_of_nonneg_left hM (show 0 ≤ ((d : ℤ)+1)*b^2 by positivity)]
  have he := slice.trans (mul_le_mul_of_nonneg_right loss hZ)
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  apply le_of_mul_le_mul_right _ hm
  let L := (40000000*(d : ℤ)+1)^7
  calc
    _ = b^d * ((s*B)^d * (R*M)) := by rw [mul_pow, mul_pow]; ring
    _ ≤ b^d * ((L * X) * (T * Y)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul pool radii (by positivity) (le_trans (by positivity) pool)) (by positivity)
    _ = (b^d*T*L) * (X*Y) := by ring
    _ ≤ (b^d*T*L) * (((((d : ℤ)+1)*b^2+1)*M)*Z) :=
      mul_le_mul_of_nonneg_left he (by unfold L; positivity)
    _ = _ := by unfold L fee; ring

/-- Fill a quadratic pool using a quartic-free set of radii. -/
theorem quadratic_stage {B M R T : ℤ} (hB : 0 < B) (e : ℕ)
    (hM : B^2 ≤ M) (hR : 0 < R) (hT : 0 < T)
    {A : Finset ℤ} (hA : A ⊆ Ico 0 M) (ha : NoQuartic A) (hr : R*M ≤ T*#A) :
    ∃ C : Finset ℤ, C ⊆ Ico 0 ((720*B)^e) ∧ NoQuadratic C ∧
      (184^e*R)*(720*B)^e ≤ (720^e*T*fee 720 e)*#C := by
  obtain ⟨X,hX,hl,hx⟩ := QuadraticTest.quadratic_pool hB e
  have hq : 0 < 720*B := by positivity
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  obtain ⟨C,hC,hc,⟨t,ht⟩,h⟩ := restrict_energy hq hm hX hl hA
  exact ⟨C,hC,descend_quadratic hq (by decide) (by omega) hC hc ha t ht,
    combine hB (by decide) (by decide) hM hR hT (by positivity) hx hr h⟩

/-- Fill a linear pool using a quadratic-free set of radii. -/
theorem linear_stage {B M R T : ℤ} (hB : 0 < B) (d : ℕ)
    (hM : B^2 ≤ M) (hR : 0 < R) (hT : 0 < T)
    {A : Finset ℤ} (hA : A ⊆ Ico 0 M) (ha : NoQuadratic A) (hr : R*M ≤ T*#A) :
    ∃ C : Finset ℤ, C ⊆ Ico 0 ((120000*B)^d) ∧ NoLinear C ∧
      (89982^d*R)*(120000*B)^d ≤ (120000^d*T*fee 120000 d)*#C := by
  obtain ⟨X,hX,hl,hx⟩ := LinearTest.linear_pool hB d
  have hq : 0 < 120000*B := by positivity
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  obtain ⟨C,hC,hc,⟨t,ht⟩,h⟩ := restrict_energy hq hm hX hl hA
  exact ⟨C,hC,descend_linear hq (by decide) (by omega) hC hc ha t ht,
    combine hB (by decide) (by decide) hM hR hT (by positivity) hx hr h⟩

theorem finish {N : ℕ} {M R T : ℤ} (hN : 0 < N) (hn : (N : ℤ) ≤ M)
    (hT : 0 < T) {A : Finset ℤ} (hA : A ⊆ Ico 0 M) (ha : NoLinear A)
    (hr : R*M ≤ T*#A) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      (∀ a r : ℕ, (∀ i : ℕ, i < 7 → a + i * r ∈ S) → r = 0) ∧
      R*N ≤ 2*T*#S := by
  obtain ⟨S,hS,hs,h⟩ := window hN hn hA ha
  refine ⟨S,hS,hs,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < M by omega)
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ (N : ℤ) by positivity),
    mul_le_mul_of_nonneg_left h hT.le]

end TruthMines.Results.SevenTermProgressions
