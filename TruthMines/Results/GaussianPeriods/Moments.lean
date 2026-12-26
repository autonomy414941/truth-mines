module

public import TruthMines.Results.GaussianPeriods.Integral

/-!
# Detecting all weights from one odd Kummer coordinate

Write τ for 2πi. If the X coordinate of B is τx/4, the normalized
displacement at XᵈY reduces to xᵈ times the Y-coordinate of the
Betti displacement. In the convolution, all shorter initial X runs
have a spare factor of four.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.GaussianPeriods

open TruthMines.Core.NumberTheory.Transcendence Curves Series
open MixedTate.Hoffman Actor
open TruthMines.Results.DeligneEulerSums

def normal (d : ℕ) := unitAt d / 4^d

theorem normal_ne (d : ℕ) : normal d ≠ 0 :=
  div_ne_zero (unitAt_ne _) (by norm_num)

theorem power {x : ℂ} (hx : Multiple 1 x) (i : ℕ) : Multiple 1 (x^i) := by
  obtain ⟨z,rfl⟩ := hx
  exact ⟨z^i,by simp⟩

theorem short_run {d i : ℕ} (hi : i < d) {x z : ℂ}
    (hx : Multiple 1 x) (hz : Multiple (unitAt (d-i)) z) :
    Multiple (2*normal d) ((period / 4 * x)^i / (i.factorial:ℂ) * z) := by
  have he : (period / 4 * x)^i / (i.factorial:ℂ) * z =
      x^i * (period^i / (i.factorial:ℂ) * z) / 4^i := by
    rw [mul_pow, div_pow]
    ring
  have hp := (power hx i).mul (choose_term hi.le hz)
  rw [one_mul] at hp
  obtain ⟨a, ha⟩ := hp
  have hb : (4:ℂ)^d = 4^i * 4^(d-i-1) * 4 := by
    rw [← pow_add, ← pow_succ, show i+(d-i-1)+1=d by omega]
  refine ⟨2 * 4^(d-i-1) * a, ?_⟩
  rw [he, ha, normal, hb, map_mul, map_mul, map_pow, map_ofNat, map_ofNat]
  field_simp
  ring

variable {A B : Series₂} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {reflFlag : Bool} {r : Actor A Γ reflFlag} {k : Shift r}
    {s : Γ} {x : ℂ}

theorem run_value (hb : IsShuffle B) (he : B [false] = period / 4 * x) (i : ℕ) :
    B (runX i) = (period / 4 * x)^i / (i.factorial : ℂ) := by
  rw [eq_div_iff (factorial_ne _), mul_comm, runX, hb.factorial_mul_replicate, he]

theorem moment (hb : IsShuffle B) (he : B [false] = period / 4 * x)
    (hx : Multiple 1 x) (hi : ∀ w, Multiple 1 (k.D s w)) (d : ℕ) :
    Multiple (2*normal d) (movement k B d s - normal d * x^d * k.D s [true]) := by
  rw [movement, ← Series.sub_apply, base, conv, r.aug_ψ, k.aug_zero, mul_zero,
      add_zero, Finset.sum_range_succ, Nat.sub_self, psi_start, run_value hb he]
  have hl : (period / 4 * x)^d / (d.factorial : ℂ) * (period * k.D s [true]) =
      normal d * x^d * k.D s [true] := by
    rw [normal, unitAt, pow_succ, mul_pow, div_pow]
    ring
  rw [hl, add_sub_cancel_right]
  apply mul_sum
  intro i him
  rw [run_value hb he]
  exact short_run (Finset.mem_range.mp him) hx (psi_integral r _ _ hi)

theorem odd_moment (hb : IsShuffle B) (he : B [false] = period / 4)
    (hi : ∀ w, Multiple 1 (k.D s w)) (ho : Multiple 2 (k.D s [true] - 1)) (d : ℕ) :
    Multiple (2*normal d) (movement k B d s - normal d) := by
  have h := moment hb (x := 1) (by rwa [mul_one]) (Multiple.self _) hi d
  rw [one_pow, mul_one] at h
  have h' := ho.mul (Multiple.self (normal d))
  convert h.add h' using 1
  ring

theorem even_moment (hi : r.ι = dyadic) (s : Γ) (d : ℕ) :
    Multiple (2*normal d) (r.move (oneY d) s) := by
  have hint (w) : Multiple 1 ((Shift.ordinaryShift r).D s w) := by
    change Multiple 1 (r.Δ r.ι s w)
    exact ⟨r.delta s w, by rw [Δ_apply, one_mul, hi]⟩
  have h := moment r.kz.toIsShuffle (x := 0)
    (by rw [r.kz.letter, mul_zero]) (Multiple.zero _) hint d
  have hy : (Shift.ordinaryShift r).D s [true] = 0 := by
    change r.Δ r.ι s [true] = 0
    rw [Δ_apply, r.delta_two s _ (by decide), map_zero]
  rw [hy, mul_zero, sub_zero] at h
  exact h

end TruthMines.Results.GaussianPeriods
