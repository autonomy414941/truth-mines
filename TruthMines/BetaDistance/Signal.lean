module

public import TruthMines.BetaExpansions.Nonintegral

/-!
# Polynomial filters of the digits

Apply a finite integer combination of forward shifts to both sides of
the orbit recursion. Holding a short block of raw digits fixed, the
filtered state depends affinely on the raw state with slope βQ(β).
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaDistance

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods TruthMines.BetaExpansions TruthMines.Cobham
open Filter Real Finset
open scoped Classical Topology

open TruthMines.Core.Combinatorics.Words

variable {β x : ℝ} {S : Finset ℕ} {q : ℕ → ℤ}

/-- The output of the filter Q on a word. The term indexed by k
samples the digit k steps ahead. -/
def signal (S : Finset ℕ) (q : ℕ → ℤ) (d : ℕ → ℤ) (i : ℕ) :=
  ∑ k ∈ S, q k * d (i+k)

theorem signal_finite (S : Finset ℕ) (q : ℕ → ℤ) {d : ℕ → ℤ} (hd : (Set.range d).Finite) :
    (Set.range (signal S q d)).Finite := by
  let : Fintype (Set.range d) := hd.fintype
  let f (z : S → Set.range d) := ∑ k : S, q k.val * (z k).val
  apply (Set.finite_range f).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨fun k => ⟨d (i+k.val),Set.mem_range_self _⟩,
    sum_coe_sort S (fun k => q k * d (i+k))⟩

def response (S : Finset ℕ) (q : ℕ → ℤ) (β x : ℝ) (i : ℕ) : ℂ :=
  ∑ k ∈ S, (q k : ℂ) * ((β : ℂ) * state β x (i+k))

theorem response_step (hβ : 1 < β) (S : Finset ℕ) (q : ℕ → ℤ) (x : ℝ) (i : ℕ) :
    response S q β x i =
      (signal S q (greedy β x) i : ℂ) + (β : ℂ)⁻¹ * response S q β x (i+1) := by
  unfold response signal
  rw [Int.cast_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [recursion hβ,Int.cast_mul,show i+k+1=i+1+k by omega]
  ring

theorem response_bound (hβ : 1 < β) (hx : x ∈ Set.Icc (0 : ℝ) 1) (S : Finset ℕ) (q : ℕ → ℤ) :
    ∃ D : ℝ, ∀ i, ‖response S q β x i‖ ≤ D := by
  have hp := zero_lt_one.trans hβ
  refine ⟨∑ k ∈ S, ‖(q k : ℂ)‖ * β,fun i => (norm_sum_le ..).trans ?_⟩
  refine sum_le_sum fun k _ => ?_
  have hi := state_mem β hx (i+k)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hi.1]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le hi.2) (norm_nonneg _)

theorem response_algebraic {E : IntermediateField qbar ℂ} (ha : IsAlgebraic ℚ β)
    (hz : IsAlgebraic E (x : ℂ)) (S : Finset ℕ) (q : ℕ → ℤ) :
    IsAlgebraic E (response S q β x 0) := by
  have hb : IsAlgebraic E (β : ℂ) :=
    (show IsAlgebraic ℚ (β : ℂ) from ha.algebraMap).extendScalars (algebraMap ℚ E).injective
  have hs (i : ℕ) : IsAlgebraic E (state β x i : ℂ) := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      change IsAlgebraic E (↑(β * state β x i - (greedy β x i : ℝ)) : ℂ)
      rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_intCast]
      exact (hb.mul ih).sub (isAlgebraic_intCast _)
  exact mem_algebraicClosure_iff.mp ((algebraicClosure E ℂ).sum_mem fun k _ =>
    mem_algebraicClosure_iff.mpr ((isAlgebraic_intCast _).mul (hb.mul (hs _))))

theorem periodic_of_response (hβ : 1 < β) (hq : ∑ k ∈ S, (q k : ℝ) * β^k ≠ 0)
    {i j : ℕ} (hij : i < j)
    (hd : block (greedy β x) (S.sup id) i = block (greedy β x) (S.sup id) j)
    (hr : response S q β x i = response S q β x j) :
    HasPeriodicTail (greedy β x) := by
  have h (k : ℕ) (hk : k ∈ S) :
      state β x (i+k) - state β x (j+k) = β^k * (state β x i - state β x j) :=
    state_difference fun l hl => congrFun hd ⟨l,hl.trans_le (le_sup (f := id) hk)⟩
  have he : (β : ℂ) * ((∑ k ∈ S, (q k : ℝ) * β^k : ℝ) : ℂ) *
      ((state β x i : ℂ) - state β x j) = 0 := by
    rw [← sub_eq_zero] at hr
    refine Eq.trans ?_ hr
    unfold response
    rw [Complex.ofReal_sum,mul_sum,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [← mul_sub,← mul_sub,← Complex.ofReal_sub (state β x (i+k)),h k hk]
    push_cast
    ring
  have hb : (β : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hβ).ne'
  have hs : state β x i = state β x j := Complex.ofReal_injective
    (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero hb (by exact_mod_cast hq))))
  have ht (k : ℕ) : state β x (i+k) = state β x (j+k) := by
    induction k with
    | zero => exact hs
    | succ k ih => rw [← Nat.add_assoc,← Nat.add_assoc j k,state,state,ih]
  refine ⟨i,j-i,Nat.sub_pos_of_lt hij,fun k => ?_⟩
  change greedy β x (i+(k+(j-i))) = greedy β x (i+k)
  rw [show i+(k+(j-i)) = j+k by omega,greedy,greedy,ht]

end TruthMines.BetaDistance
