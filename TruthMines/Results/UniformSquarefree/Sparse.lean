module

public import TruthMines.Results.UniformSquarefree.Window
public import TruthMines.Results.SquarefreeBoxes.Uniform

/-! # A short interval bound for the reduced moduli -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

variable {τ : Type} {p : Poly τ} {t : τ → ℕ} {H ε C : ℝ} {D : ℤ}
  {f : ℤ[X]} {N r : ℕ}

lemma sparse (hc : ShortClassBound p t H ε C) (hD : Resultant (fibre p t) D)
    (hq : rat f ∣ rat (fibre p t)) (hr : 0 < r) (hN : 0 < N) (hH : 2 * (N : ℝ) ≤ H)
    (s : Finset ℕ) (hs : s ⊆ many f (r+1) N (f.content * D).natAbs)
    (hz : ∀ i ∈ s, 0 < i ∧ (fibre p t).eval (i : ℤ) ≠ 0) :
    (#s : ℝ) ≤ 2 * C * window (r+1) N * H ^ ε := by
  let T := window (r+1) N
  have ht : 1 ≤ T := window_ge hN _
  have ht' : 0 < T^r := pow_pos (zero_lt_one.trans_le ht) _
  have hw : T^r * T = (N : ℝ) := window_pow r N
  have hL : T^r ≤ 2 * (N : ℝ) := by
    have hu := le_mul_of_one_le_right ht'.le ht
    linarith
  apply le_of_mul_le_mul_left _ ht'
  change T^r * _ ≤ T^r * (2 * C * T * H ^ ε)
  rw [show T^r * (2*C*T*H^ε) = C * (2 * (N : ℝ) * H ^ ε) by rw [← hw]; ring]
  apply hc _ hH 1 _ Nat.one_pos ht' hL s
  · intro i hi
    have he := mem_range.mp (mem_filter.mp (hs hi)).1
    exact ⟨(hz i hi).1,by exact_mod_cast he.le⟩
  · simp
  intro _ i hi
  obtain ⟨m,hm,hg,hd⟩ := (mem_filter.mp (hs hi)).2.2
  have hg' : 1 < residual m (f.content * D).natAbs := by exact_mod_cast ht.trans_lt hg
  rw [TruthMines.Core.NumberTheory.PowerFree.value,← Int.natCast_dvd, Nat.cast_pow] at hd
  refine ⟨_, detection hD hq hr hm hg' (hz i hi).2 hd, ?_⟩
  rw [Nat.cast_one,one_mul,Nat.cast_pow]
  exact pow_lt_pow_left₀ hg (zero_lt_one.trans_le ht).le hr.ne'

end UniformSquarefree
