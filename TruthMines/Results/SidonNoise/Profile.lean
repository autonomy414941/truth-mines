module

public import TruthMines.Results.SidonNoise.Validation
public import TruthMines.Results.SidonNoise.Interpolation

/-!
# Certified families of dilated additive experiments
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonNoise

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory

/-- D and K are in ten-thousandths. A profile can be dilated by k
whenever the left and right boundary regions are disjoint. -/
def unit (n : ℕ) : ℝ := n / 10000

def Family (g D K : ℕ) : Prop :=
  ∀ (q k : ℕ), 0 < k → g*k < q → Available q (unit D*k) (unit K*k)

theorem family_of_valid {m d D K H : ℕ} {P V : Check.Rows} (hk : 0 < K)
    (h : Check.valid m d P V (D*100000) (K*100000) H = true) :
    Family (2*d-m) D K := by
  obtain ⟨p,u,hp⟩ := Check.profile h
  have he (n : ℕ) : Grid.val (n*100000) = unit n := by
    unfold Grid.val Grid.scale unit
    push_cast
    ring
  rw [he, he] at hp
  intro q k hw hg
  rw [Nat.sub_mul] at hg
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  apply hp.available (by omega) hw (by omega)
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hq) (by unfold unit; positivity)

/-- The target holds from a lower effective noise size onwards. -/
def Tail (D : ℝ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → D ≤ target q → RateLE q (log (size q) / 2)

def Fits (g : ℕ) (D : ℝ) : Prop := 0.45 ≤ D ∧ (g:ℝ) < (D - 0.45)^2

theorem Fits.lt {q g : ℕ} {D : ℝ} (h : Fits g D) (hq : 2 ≤ q) (ht : D ≤ target q) :
    g < q := by
  have hl : D-0.45 ≤ √(q:ℝ) := by linarith [target_le hq]
  have he := h.2.trans_le (pow_le_pow_left₀ (sub_nonneg.mpr h.1) hl 2)
  rw [sq_sqrt (Nat.cast_nonneg _)] at he
  exact_mod_cast he

theorem bridge {g D K h E J : ℕ} (f : Family g D K) (f' : Family h E J)
    (k l : ℕ) (b : ℝ)
    (ok : 0 < k ∧ 0 < l ∧ Fits (g*k) (unit D*k) ∧ Fits (h*l) (unit D*k) ∧
      Below b (unit D*k) (unit K*k) ∧ Below b (unit E*l) (unit J*l))
    (endpt : Tail (unit E*l)) : Tail (unit D*k) := by
  intro q hq ht
  rcases le_total (unit E*l) (target q) with he|he
  · exact endpt q hq he
  obtain ⟨hk,hl,h1,h2,h3,h4⟩ := ok
  exact interpolate hq (f q k hk (h1.lt hq ht)) (f' q l hl (h2.lt hq ht)) ht he h3 h4

end TruthMines.Results.SidonNoise
