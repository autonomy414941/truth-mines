module

public import TruthMines.Results.OddFuglede.Drop

/-!
# Lifting a common complement while retaining both summands of any collision
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

omit [Fintype J] in
lemma retain_two [NeZero m] [NeZero p] (B : J → ℤ) (i j : J)
    (he : (m : ℤ) ∣ B i - B j → ((p*m : ℕ) : ℤ) ∣ B i - B j) :
    ∃ (f : ZMod m → ZMod p) (a b : Pick B f), a.2.val = i ∧ b.2.val = j := by
  obtain ⟨⟨x, t⟩, hx⟩ := (digits p m).surjective (B i : ZMod (p*m))
  obtain ⟨⟨y, s⟩, hy⟩ := (digits p m).surjective (B j : ZMod (p*m))
  change assemble x t = _ at hx
  change assemble y s = _ at hy
  let f := fun v : ZMod m => if v = x then t else s
  have h1 : (B i : ZMod (p*m)) = assemble x (f x) := by simpa [f] using hx.symm
  have h2 : (B j : ZMod (p*m)) = assemble y (f y) := by
    by_cases ey : y = x
    · subst y
      have hh := he (by
        rw [same_iff, ← map_intCast (parentDigit p m), ← map_intCast (parentDigit p m) (B j),
          ← hx, ← hy, parentDigit_assemble, parentDigit_assemble])
      exact ((same_iff _ _ _).mp hh).symm.trans h1
    simpa [f, ey] using hy.symm
  exact ⟨f, ⟨x, i, h1⟩, ⟨y, j, h2⟩, rfl, rfl⟩

def sectionD (m : ℕ) (c : ℤ) (D : L → ℤ) (a : L) :=
  D a + m*(c-1)*(D a / m)

omit [Fintype L] in
lemma section_mod {c : ℤ} (hd : (b : ℤ) ∣ c-1) (D : L → ℤ) (a : L) :
    ((m*b : ℕ) : ℤ) ∣ sectionD m c D a - D a := by
  rw [sectionD, add_sub_cancel_left, Nat.cast_mul]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl _) hd) _

omit [Fintype L] in
lemma section_high {c : ℤ} (hs : (p : ℤ) ∣ c) {a d : L} (he : (m : ℤ) ∣ D a - D d) :
    ((p*m : ℕ) : ℤ) ∣ sectionD m c D a - sectionD m c D d := by
  rw [Nat.cast_mul]
  convert dvd_mul_of_dvd_left (mul_dvd_mul hs (dvd_refl (m : ℤ)))
    (down m D a - down m D d) using 1
  unfold sectionD
  have hh := delta he
  unfold down at *
  linear_combination hh

lemma Complete.selectors [NeZero p] [NeZero m] {c : ℤ} (hs : (p : ℤ) ∣ c)
    (hd : (b : ℤ) ∣ c - 1)
    (h : ∀ f : ZMod m → ZMod p, Fintype.card J = p * Fintype.card (Pick B f) ∧
      Complete (m*b) (takeLabel B f) D) :
    Complete (p*m*b) B (sectionD m c D) := by
  constructor
  · rw [(h (fun _ => 0)).1, mul_assoc, (h (fun _ => 0)).2.size, mul_assoc]
  intro i j a d he
  have hmb := dvd_trans (Int.natCast_dvd_natCast.mpr
    (show m*b ∣ p*m*b by rw [mul_assoc]; exact dvd_mul_left _ _)) he
  have he' : ((m*b : ℕ) : ℤ) ∣ B i - B j + (D a - D d) := by
    convert dvd_sub hmb (dvd_sub (section_mod (m := m) hd D a) (section_mod hd D d)) using 1
    ring
  have hn : (m : ℤ) ∣ B i - B j → ((p*m : ℕ) : ℤ) ∣ B i - B j := by
    intro ht
    have hu := (dvd_add_right ht).mp
      (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right m b)) he')
    exact (dvd_add_left (section_high hs hu)).mp
      (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)) he)
  obtain ⟨f, v, w, hv, hw⟩ := retain_two B i j hn
  obtain ⟨heq, h'⟩ := (h f).2.sep (i := v) (j := w) (x := a) (y := d) (by
    simpa only [takeLabel, hv, hw] using he')
  exact ⟨hv.symm.trans ((congrArg (fun q : Pick B f => q.2.val) heq).trans hw), h'⟩

end TruthMines.Results.OddFuglede
