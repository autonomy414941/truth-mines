module

public import TruthMines.VanDerWaerdenSeventeen.Characters
public import TruthMines.VanDerWaerdenSeventeen.Words
public import TruthMines.VanDerWaerdenSeventeen.Palette

/-!
# The cyclic blocks and the binary interval

The cubic labelling has period `3 * 5557`. Its residue label is shifted by
minus the argument modulo three. This also covers the short orbits of size
three. For the binary interval we are free to change the label at a multiple
of the prime, since the windows never rely on residue zero.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenSeventeen

variable {p h b k u : ℕ} {w : ℕ → ℕ}

open Classical in
noncomputable def label (h : ℕ) (pos : 0 < h) (w : ℕ → ℕ) (x : ℕ) : Fin h :=
  if e : ∃ c : Fin h, (w c.val).testBit x then e.choose else ⟨0, pos⟩

theorem label_of_bit
    (unique : ∀ c < h, ∀ j < h, ∀ x, (w c).testBit x → (w j).testBit x → c = j)
    (pos : 0 < h)
    {c x : ℕ} (hc : c < h) (bit : (w c).testBit x) :
    (label h pos w x).val = c := by
  have e : ∃ j : Fin h, (w j.val).testBit x := ⟨⟨c, hc⟩, bit⟩
  rw [label, dite_eq_left e]
  exact unique _ e.choose.isLt c hc x e.choose_spec bit

private theorem label_zero (win : Windows p h b w k u) (pos : 0 < h) :
    label h pos w 0 = ⟨0, pos⟩ := by
  have empty : ¬ ∃ j : Fin h, (w j.val).testBit 0 := by
    rintro ⟨j, hit⟩
    rw [win.unused _ j.isLt] at hit
    contradiction
  rw [label, dite_eq_right empty]

theorem plain (win : Windows p h 1 w k u) (g : Generator p u) (pos : 0 < h) :
    Polychromatic p h k := by
  refine ⟨fun a => label h pos w (a%p), fun a => by simp only [Nat.mod_mod], ?_⟩
  intro a d hd c
  obtain ⟨i, hi, _, hit⟩ := win.progression g a d hd 0 (by decide) c.val c.isLt
  rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt c.isLt] at hit
  exact ⟨i, hi, Fin.ext (label_of_bit win.unique pos c.isLt hit)⟩

theorem quartic_block : Polychromatic 1301 4 :=
  plain quartic_windows quartic_generator (by decide)

theorem quintic_block : Polychromatic 61 5 :=
  plain quintic_windows quintic_generator (by decide)

/-- The cubic character index shifted by minus the argument modulo three. -/
noncomputable def cubicLabel (a : ℕ) : Fin 3 :=
  ⟨((label 3 (by decide) cubic (a%5557)).val + 2*(a%3))%3, Nat.mod_lt _ (by decide)⟩

theorem cubicLabel_of_zero (a : ℕ) (ha : a%5557 = 0) :
    (cubicLabel a).val = (2*a)%3 := by
  simp only [cubicLabel, ha, label_zero cubic_windows, Nat.zero_add]
  omega

/-- Identify the exact character used in the block, independently of the row generator. -/
theorem cubicLabel_of_pow (a j : ℕ) (ha : a%5557 = 2^j%5557) :
    (cubicLabel a).val = (j+2*a)%3 := by
  have bit (n : ℕ) : (cubic (n%3)).testBit (2^n%5557) := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      have hit := cubic_windows.dilate (n%3) (Nat.mod_lt _ (by decide)) _
        (Nat.mod_lt _ (by decide)) ih
      rw [Nat.mod_add_mod, Nat.mul_mod_mod, ← pow_succ'] at hit
      exact hit
  simp only [cubicLabel, ha, label_of_bit cubic_windows.unique (by decide)
    (Nat.mod_lt _ (by decide : 0 < 3)) (bit j)]
  omega

private theorem short_orbit (a d : ℕ) (hd : d % 16671 ≠ 0) (z : d % 5557 = 0)
    (c : Fin 3) : ∃ i < 17, cubicLabel (a+i*d) = c := by
  have step : d % 3 ≠ 0 := by
    intro hz
    rw [← Nat.mod_mod_of_dvd d (by decide : 3 ∣ 16671)] at hz
    rw [← Nat.mod_mod_of_dvd d (by decide : 5557 ∣ 16671)] at z
    omega
  have res (i : ℕ) : (a+i*d)%5557 = a%5557 := by
    rw [Nat.add_mod, Nat.mul_mod, z, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  have small : ∀ x y j k : Fin 3, y.val ≠ 0 → ∃ i : Fin 3,
      (j.val + 2*((x.val+i.val*y.val)%3))%3 = k.val := by decide +kernel
  obtain ⟨i, hi⟩ := small ⟨a%3, Nat.mod_lt _ (by decide)⟩ ⟨d%3, Nat.mod_lt _ (by decide)⟩
    (label 3 (by decide) cubic (a%5557)) c step
  refine ⟨i.val, by omega, Fin.ext ?_⟩
  simp only [cubicLabel, res]
  rw [Nat.add_mod a (i.val*d), ← Nat.mul_mod_mod i.val d 3, Nat.add_mod_mod]
  exact hi

/-- All 17-term progressions of nonzero step modulo 16671 see all three labels. -/
theorem cubicLabel_hits (a d : ℕ) (hd : d % 16671 ≠ 0) (c : Fin 3) :
    ∃ i < 17, cubicLabel (a+i*d) = c := by
  by_cases z : d % 5557 = 0
  · exact short_orbit a d hd z c
  obtain ⟨i, hi, _, bit⟩ := cubic_windows.progression cubic_generator a d z
    (d%3) (Nat.mod_lt _ (by decide)) ((c.val+a)%3) (Nat.mod_lt _ (by decide))
  refine ⟨i, hi, Fin.ext ?_⟩
  unfold cubicLabel
  simp only [label_of_bit cubic_windows.unique (by decide) (Nat.mod_lt _ (by decide : 0 < 3)) bit]
  rw [Nat.mod_add_mod (c.val+a) 3, ← Nat.add_mod_mod (c.val+a), Nat.mul_mod_mod,
    Nat.add_mod_mod, add_assoc c.val a, Nat.mod_add_mod, ← Nat.add_mod_mod _ (2*((a+i*d)%3)),
    Nat.mul_mod_mod, Nat.add_mod_mod, add_assoc, show a+i*d+2*(a+i*d) = 3*(a+i*d) by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]

theorem cubic_block : Polychromatic 16671 3 := by
  refine ⟨cubicLabel, ?_, cubicLabel_hits⟩
  intro a
  apply Fin.ext
  simp only [cubicLabel]
  rw [Nat.mod_mod_of_dvd _ (by decide : 5557 ∣ 16671),
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 16671)]

/-- Use a binary character block on a full interval with one extra endpoint.
The single flipped entry rules out the progression of step `p`. -/
theorem binary_base (win : Windows p 2 1 w k u) (g : Generator p u) (hk : 2 ≤ k) :
    Avoids 2 ((k-1)*p+1) k := by
  let f : ℕ → Fin 2 := fun x => if x = p then 1 else label 2 (by decide) w (x%p)
  refine ⟨f, ?_⟩
  intro a d hd bound same
  by_cases z : d % p = 0
  · have le := Nat.le_of_dvd hd (Nat.dvd_of_mod_eq_zero z)
    have da : d = p := le.antisymm' (Nat.le_of_mul_le_mul_left (by omega :
      (k-1)*d ≤ (k-1)*p) (by omega : 0 < k-1))
    have aa : a = 0 := by rw [da] at bound; omega
    have eq := same 1 (by omega)
    rw [da, aa, Nat.one_mul, Nat.zero_add] at eq
    have hp := g.large
    simp only [f, ite_eq_left, ite_eq_right (by omega : 0 ≠ p), Nat.zero_mod, label_zero win] at eq
    exact (by decide : (1 : Fin 2) ≠ ⟨0, by decide⟩) eq
  · let c := 1 - (f a).val
    have lt : c < 2 := by dsimp [c]; omega
    obtain ⟨i, hi, nz, bit⟩ := win.progression g a d z
      0 (by decide) c lt
    rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt lt] at bit
    have ne : a+i*d ≠ p := by
      intro eq
      exact nz (by rw [eq, Nat.mod_self])
    have e : (f (a+i*d)).val = c := by
      unfold f
      rw [ite_eq_right ne]
      exact label_of_bit win.unique (by decide) lt bit
    rw [same i hi] at e
    dsimp [c] at e
    omega

/-- The length `16 * 2899861 + 1` binary base, including the endpoint. -/
theorem binary_interval : Avoids 2 46397777 :=
  binary_base binary_windows binary_generator (by decide)

end TruthMines.VanDerWaerdenSeventeen
