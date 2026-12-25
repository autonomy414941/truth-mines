module

public import TruthMines.Results.OddFuglede.Sweep
public import Mathlib.Tactic.LinearCombination

/-!
# Rectangle completion at the primitive frequency
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] [IsAlgClosed K] {N m p r n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ}

def Flat (p : ℕ) {I : Type} (A : I → ℤ) := ∀ i j, (p : ℤ) ∣ A i - A j

def Tracks (p r : ℕ) {I : Type} (A : I → ℤ) :=
  ∀ i j, (r : ℤ) ∣ A i - A j → (p : ℤ) ∣ A i - A j

def Meets (N : ℕ) {J : Type} (B : J → ℤ) (x : ℤ) := ∃ j, (N : ℤ) ∣ B j - x

omit [Fintype I] in
lemma mixed (ha : ¬ Flat p A) (hb : ¬ Flat r A) :
    ∃ i j, ¬(p : ℤ) ∣ A i - A j ∧ ¬(r : ℤ) ∣ A i - A j := by
  by_contra! h
  unfold Flat at ha
  push Not at ha
  obtain ⟨i, j, hd⟩ := ha
  have hi (k : I) : (r : ℤ) ∣ A i - A k := by
    by_cases hk : (p : ℤ) ∣ A i - A k
    · have hkj : ¬(p : ℤ) ∣ A k - A j :=
        fun e => hd (by simpa using dvd_add hk e)
      convert dvd_sub (h i j hd) (h k j hkj) using 1
      ring_nf
    exact h i k hk
  apply hb
  intro u v
  convert dvd_sub (hi v) (hi u) using 1
  ring_nf

lemma Pair.prim (h : Pair K (p * m) A B) (hp : p.Prime) (hr : r.Prime)
    (e : p * m = r * p^(n+1)) (ha : ¬Flat p A) (hb : ¬Flat r A)
    {z : K} (hz : IsPrimitiveRoot z (p*m)) :
    ∑ t, z ^ (B t) = 0 := by
  obtain ⟨i, j, hn, hc⟩ := mixed ha hb
  have he : i ≠ j := by rintro rfl; simp at hn
  apply h.sweep (one_mul _).symm he (a := A i - A j) (by simp) _ hz
  rw [e]
  exact (coprime_int hr hc).mul_right ((coprime_int hp hn).pow_right _)

def mass (K : Type) [Field K] (N : ℕ) (B : J → ℤ) (x : ℤ) : K :=
  ∑ j, if (N : ℤ) ∣ B j - x then (N : K) else 0

lemma mass_empty (K : Type) [Field K] {x : ℤ} (h : ¬ Meets N B x) : mass K N B x = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (fun hd => h ⟨j, hd⟩)

lemma mass_hit (K : Type) [Field K] (hs : Sep N B) (j : J) : mass K N B (B j) = N := by
  unfold mass
  rw [sum_eq_single j]
  · simp
  · intro i _ ne
    exact ite_eq_right (fun hd => ne (hs hd))
  · simp

lemma Pair.rect (h : Pair K (p * m) A B) (hp : p.Prime) (hr : r.Prime)
    (e : p * m = r * p^(n+1)) (ha : ¬Flat p A) (hb : ¬Flat r A)
    (x u v : ℤ) :
    mass K (p*m) B x - mass K (p*m) B (x + u*m) =
    mass K (p*m) B (x + v*p^(n+1)) - mass K (p*m) B (x + v*p^(n+1) + u*m) := by
  have : NeZero ((p*m : ℕ) : K) := ⟨h.modulus⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (p*m)
  unfold mass
  simp only [← recover hz h.pos.ne', ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  by_cases hd : p ∣ t
  · have same (y : ℤ) : z ^ ((t : ℤ) * (-y)) = z ^ ((t : ℤ) * (-(y + u*m))) := by
      apply phase_eq hz h.pos.ne'
      obtain ⟨s, rfl⟩ := hd
      push_cast
      exact ⟨s*u, by ring⟩
    rw [same x, same (x + v*p^(n+1)), sub_self, sub_self]
  by_cases hd' : r ∣ t
  · have same (y : ℤ) : z ^ ((t : ℤ) * (-y)) = z ^ ((t : ℤ) * (-(y + v*p^(n+1)))) := by
      apply phase_eq hz h.pos.ne'
      obtain ⟨s, rfl⟩ := hd'
      rw [e]
      push_cast
      exact ⟨s*v, by ring⟩
    rw [same x, same (x + u*m), add_right_comm x (u*m)]
  have hc : t.Coprime (p*m) := by
    rw [e]
    exact (hr.coprime_iff_not_dvd.mpr hd').symm.mul_right
      ((hp.coprime_iff_not_dvd.mpr hd).symm.pow_right _)
  have he := h.prim hp hr e ha hb (hz.pow_of_coprime t hc)
  simp only [zpow_mul, zpow_natCast, he, mul_zero, sub_self]

end TruthMines.Results.OddFuglede
