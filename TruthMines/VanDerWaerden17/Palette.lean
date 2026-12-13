module

public import Init

/-!
# Palette inflation for arithmetic progressions

This is the interval palette construction of Kim, arXiv:2610.32000,
Theorem 2.1. A label specifies a consecutive group of colours to omit.
The final group can be shorter than the others.
-/

@[expose] public section

namespace TruthMines.VanDerWaerden17

/-- A colouring of `[0,n)` without monochromatic `k`-term progressions.
Values outside the interval do not enter the condition. -/
def Avoids (r n : Nat) (k : Nat := 17) : Prop :=
  ∃ f : Nat → Fin r, ∀ a d : Nat, 0 < d → a + (k-1)*d < n →
    ¬ ∀ i < k, f (a+i*d) = f a

/-- The usual positive-index forcing property for `W(r,k)`. -/
def Forces (r n : Nat) (k : Nat := 17) : Prop :=
  ∀ f : Nat → Fin r, ∃ a d : Nat, 0 < a ∧ 0 < d ∧ a + (k-1)*d ≤ n ∧
    ∀ i < k, f (a+i*d) = f a

theorem Avoids.lt_of_forces {r n m k : Nat} (a : Avoids r n k) (b : Forces r m k) :
    n < m := by
  obtain ⟨f, hf⟩ := a
  obtain ⟨x, d, hx, hd, he, same⟩ := b (fun j => f (j-1))
  apply Nat.lt_of_not_ge
  intro h
  apply hf (x-1) d hd (by omega)
  intro i hi
  rw [show x-1+i*d = x+i*d-1 by omega]
  exact same i hi

/-- A periodic labelling meeting every colour on each progression whose
step is nonzero modulo the period. Short orbits are included. -/
def Polychromatic (q h : Nat) (k : Nat := 17) : Prop :=
  ∃ m : Nat → Fin h, (∀ a, m a = m (a%q)) ∧
    ∀ a d, d % q ≠ 0 → ∀ c : Fin h, ∃ i < k, m (a+i*d) = c

/-- A periodic labelling meeting every colour within `j` steps also meets every colour within
`k ≥ j` steps. -/
theorem Polychromatic.mono {q h j k : Nat} (poly : Polychromatic q h j) (hjk : j ≤ k) :
    Polychromatic q h k := by
  obtain ⟨m, hm, hit⟩ := poly
  refine ⟨m, hm, fun a d hd c => ?_⟩
  obtain ⟨i, hi, e⟩ := hit a d hd c
  exact ⟨i, Nat.lt_of_lt_of_le hi hjk, e⟩

private def skip (width group x : Nat) : Nat :=
  if x < group*width then x else x+width

private theorem skip_inj {w g x y : Nat} (e : skip w g x = skip w g y) : x = y := by
  unfold skip at e
  split at e <;> split at e <;> omega

private theorem skip_misses (w g x : Nat) (hw : 0 < w) : skip w g x / w ≠ g := by
  unfold skip
  split
  · exact Nat.ne_of_lt ((Nat.div_lt_iff_lt_mul hw).mpr ‹_›)
  · have := (Nat.le_div_iff_mul_le hw).mpr (show (g+1)*w ≤ x+w by
      rw [Nat.succ_mul]
      omega)
    omega

/-- Inflate an interval colouring by a periodic labelling. A label omits a
group of width `w`, and the remaining palette holds all `s` input colours. -/
theorem Polychromatic.inflate {q h s n r k : Nat} (poly : Polychromatic q h k)
    (base : Avoids s n k) (w : Nat) (hq : 0 < q) (hw : 0 < w)
    (hr : r ≤ h*w) (hs : s+w ≤ r) : Avoids r (q*n) k := by
  obtain ⟨m, hm, hit⟩ := poly
  obtain ⟨f, hf⟩ := base
  let g : Nat → Fin r := fun x =>
    ⟨skip w (m x).val (f (x/q)).val, by
      have := (f (x/q)).isLt
      unfold skip
      split <;> omega⟩
  refine ⟨g, ?_⟩
  intro a d hd bound same
  by_cases z : d % q = 0
  · obtain ⟨u, rfl⟩ := Nat.dvd_of_mod_eq_zero z
    have hu : 0 < u := Nat.pos_of_mul_pos_left hd
    rw [Nat.mul_left_comm (k-1) q] at bound
    have lt := (Nat.div_lt_iff_lt_mul hq).mpr
      (show a + q*((k-1)*u) < n*q by rw [Nat.mul_comm n]; exact bound)
    rw [Nat.add_mul_div_left _ _ hq] at lt
    apply hf (a/q) u hu lt
    intro i hi
    have e := congrArg Fin.val (same i hi)
    change skip w (m (a+i*(q*u))).val (f ((a+i*(q*u))/q)).val =
      skip w (m a).val (f (a/q)).val at e
    rw [Nat.mul_left_comm i q, Nat.add_mul_div_left _ _ hq, hm (a+q*(i*u)),
      Nat.add_mul_mod_self_left, ← hm a] at e
    exact Fin.ext (skip_inj e)
  · let c : Fin h := ⟨(g a).val / w, (Nat.div_lt_iff_lt_mul hw).mpr
      (Nat.lt_of_lt_of_le (g a).isLt hr)⟩
    obtain ⟨i, hi, e⟩ := hit a d z c
    have eq := congrArg Fin.val (same i hi)
    have miss := skip_misses w (m (a+i*d)).val (f ((a+i*d)/q)).val hw
    change (g (a+i*d)).val / w ≠ (m (a+i*d)).val at miss
    rw [eq, e] at miss
    exact miss rfl

end TruthMines.VanDerWaerden17
