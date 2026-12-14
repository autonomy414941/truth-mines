module

public import TruthMines.IndependentBases.CommonDivisor
public import TruthMines.IndependentBases.Rescale
public import TruthMines.MahlerPeriods.AutomaticWords

/-!
# Linear block complexity in multiplicatively independent bases

An irrational real number cannot have linear block complexity in
both bases. This includes Liouville numbers. For non-Liouville
numbers the stronger limit is in `FiniteExponent`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open MahlerPeriods.Digits

variable {a b K L : ℕ} {x : ℝ}

section

variable [Sampling] {y : ℕ → ℚ} {i j t u : ℕ → ℕ}

private theorem periods_transverse (h : Cycle a x y i t) (h' : Cycle b x y j u)
    (hi : Independent a b) {p : ℕ} [Fact p.Prime] (hp : p ∣ a)
    (ha : 0 < rate realPlace (steps a t)) (hb : 0 < rate realPlace (steps b u)) :
    TransverseRates realPlace (primePlace p) (steps a t) (steps b u) := by
  unfold TransverseRates
  rw [steps_rate h.base h.period,steps_rate h'.base h'.period]
  intro he
  apply distinct h.base h'.base hi hp
  apply mul_right_cancel₀ (mul_pos ha hb).ne'
  linarith only [he]

private theorem impossible_cycles (h : Cycle a x y i t) (h' : Cycle b x y j u)
    (hi : Independent a b) (hw : LinearBound a x K) (hw' : LinearBound b x L)
    (hy : Moderate (den y)) (hq : 1 ≤ rate realPlace (den y)) : False := by
  obtain ⟨ha,hb,hg⟩ := h.small_preperiod h' hi (word_bound hw) (word_bound hw') hy
  have ht := h.real hy
  have hu := h'.real hy
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd h.base.ne'
  let : Fact p.Prime := ⟨hp⟩
  have hr := periods_transverse h h' hi hpa (by linarith only [ht,ha,hq])
    (by linarith only [hu,hb,hq])
  have hd := common_divisor h.period.1 h'.period.1 h.pre.1 h'.pre.1 hr
    (.of_forall fun n => ⟨a^t n,by simp [steps]⟩)
    (.of_forall fun n => ⟨b^u n,by simp [steps]⟩) h.divides h'.divides hy hg
  exact one_pos.not_ge (hq.trans hd)

end

/-- No irrational real number has block complexity O(n) in each of
two multiplicatively independent integer bases. -/
theorem incompatible (ha : 1 < a) (hb : 1 < b) (hi : Independent a b) (hx : Irrational x)
    (hw : LinearBound a x K) (hw' : LinearBound b x L) : False := by
  obtain ⟨s,z,i,j,t,u,hy,hq,h,h'⟩ := cycles ha hb hi hw hw' hx
  exact impossible_cycles h h' hi hw hw' hy hq

/-- The sum of the two complexities divided by n has infinite upper
limit, with no restriction on the irrationality exponent. -/
theorem unbounded (ha : 1 < a) (hb : 1 < b) (hi : Independent a b) (hx : Irrational x)
    (C : ℕ) : ∃ᶠ n in atTop, C*n < complexity a x n + complexity b x n := by
  by_contra h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp h)
  let f (n : ℕ) := complexity a x n + complexity b x n
  let B := C + ∑ n ∈ Finset.range N, f n
  have hl (n : ℕ) (hn : 0 < n) : f n ≤ B*n := by
    by_cases h : N ≤ n
    · exact (not_lt.mp (hN n h)).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
    · have h' : f n ≤ ∑ j ∈ Finset.range N, f j :=
        Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      exact (h'.trans (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_right _ hn)
  exact incompatible ha hb hi hx (K := B) (L := B)
    (fun n hn => (Nat.le_add_right ..).trans (hl n hn))
    (fun n hn => (Nat.le_add_left ..).trans (hl n hn))

/-- The two digit streams cannot both be automatic, even with
unrelated kernel bases. -/
theorem automatic {q r : ℕ} (ha : 1 < a) (hb : 1 < b) (hi : Independent a b)
    (hq : 1 < q) (hr : 1 < r) (hx : Irrational x)
    (h : IsAutomatic q (digit a x)) (h' : IsAutomatic r (digit b x)) : False :=
  incompatible ha hb hi hx (h.linearBound hq ha) (h'.linearBound hr hb)

end TruthMines.IndependentBases
