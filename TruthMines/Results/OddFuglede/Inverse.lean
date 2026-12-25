module

public import TruthMines.Results.OddFuglede.Pair

/-!
# Periodicity from Fourier support in arbitrary characteristic
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p r n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ}

def Cycles (p m : ℕ) {J : Type} (B : J → ℤ) : Prop :=
  ∀ j (t : ℤ), ∃ k, ((p*m : ℕ) : ℤ) ∣ B k - (B j + t * m)

omit [Fintype I] in
lemma Sep.smaller (h : Sep m A) (d : m ∣ N) : Sep N A := by
  intro i j hd
  exact h ((Int.natCast_dvd_natCast.mpr d).trans hd)

lemma sum_root {z : K} (hz : IsPrimitiveRoot z N) (a : ℤ) :
    ∑ t ∈ range N, z ^ ((t : ℤ) * a) = if (N : ℤ) ∣ a then (N : K) else 0 := by
  simp only [zpow_mul' z _ a, zpow_natCast]
  split
  next hd => simp [(root_eq hz a).mpr hd]
  next hd =>
    have he := geom_sum_mul (z ^ a) N
    have hu : (z ^ a) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz.pow_eq_one, one_zpow]
    rw [hu, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (mt (root_eq hz _).mp hd))

lemma recover {z : K} (hz : IsPrimitiveRoot z N) (hn : N ≠ 0) (x : ℤ) :
    ∑ t ∈ range N, z ^ ((t : ℤ) * (-x)) * ∑ j, z ^ ((t : ℤ) * B j) =
      ∑ j, if (N : ℤ) ∣ B j - x then (N : K) else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_root hz]
  apply sum_congr rfl
  intro t _
  rw [← zpow_add₀ (hz.ne_zero hn)]
  congr 1
  ring

lemma cycles_of_support {z : K} (hz : IsPrimitiveRoot z (p*m))
    (hn : ((p*m : ℕ) : K) ≠ 0) (hs : Sep (p*m) B)
    (h : ∀ t : ℕ, ¬p ∣ t → ∑ j, z ^ ((t : ℤ) * B j) = 0) : Cycles p m B := by
  intro j u
  by_contra! hno
  have he : ∑ t ∈ range (p*m), z ^ ((t : ℤ) * (-B j)) * ∑ i, z ^ ((t : ℤ) * B i) =
      ∑ t ∈ range (p*m), z ^ ((t : ℤ) * (-(B j + u * m))) * ∑ i, z ^ ((t : ℤ) * B i) := by
    apply sum_congr rfl
    intro t _
    by_cases hd : p ∣ t
    · congr 1
      apply phase_eq hz (cast_ne hn)
      obtain ⟨v, rfl⟩ := hd
      push_cast
      exact ⟨v * u, by ring⟩
    · simp [h t hd]
  rw [recover hz (cast_ne hn), recover hz (cast_ne hn)] at he
  simp only [ite_eq_right (hno _), sum_const_zero] at he
  rw [sum_eq_single j] at he
  · exact hn (by simpa using he)
  · intro i _ ne
    exact ite_eq_right (fun hd => ne (hs hd))
  · simp

end TruthMines.Results.OddFuglede
