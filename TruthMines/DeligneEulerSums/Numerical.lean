module

public import TruthMines.DeligneEulerSums.Boundary
import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.Series

/-!
# Numerical multiple polylogarithms and level-two Euler sums

For a string `s = [k₁, ..., kᵣ]` the positive indices of summation
satisfy `N ≥ n₁ > ... > nᵣ ≥ 1`. Only the outermost index carries
the factor `z^n₁`. The finite sums in the definitions use zero-based
indices. For `z = -1` the first term in depth one has negative sign.

We take ordinary ordered partial sums. The convergence theorem below
also applies when `k₁ = 1` and absolute convergence fails.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DeligneEulerSums

open Filter Topology Finset
open TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman

/-- The strict multiple harmonic sum with upper bound `N`. -/
def harmonic : List ℕ → ℕ → ℂ
  | [], _ => 1
  | k :: s, N => ∑ n ∈ range N, harmonic s n / ((n:ℂ)+1)^k

/-- The strict multiple polylogarithm cut off after the term in `z^N`. -/
def partialLi (z : ℂ) : List ℕ → ℕ → ℂ
  | [], _ => 1
  | k :: s, N => ∑ n ∈ range N, z^(n+1) * harmonic s n / ((n:ℂ)+1)^k

def multipleLi (z : ℂ) (s : List ℕ) : ℂ := limUnder atTop (partialLi z s)

/-- Alternating only on the largest summation variable. -/
def euler (s : List ℕ) := multipleLi (-1) s

variable {s : List ℕ} {z : ℂ}

theorem Positive.tail {k : ℕ} (h : Positive (k::s)) : Positive s :=
  fun i hi => h i (List.mem_cons_of_mem k hi)

namespace Expansion

theorem block {k : ℕ} (hk : k > 0) (s : List ℕ) (n : ℕ) :
    coeff (word (k::s)) (n+1) =
      -(∑ i ∈ range (n+1), coeff (word s) i) / ((n:ℂ)+1)^k := by
  have h := SeriesProof.f_block ((word s).map Confluence.aux) hk n
  rw [show word (k::s) = code [k] ++ word s by rw [word_cons, code_singleton]; simp,
    coeff, List.map_append, h]
  simp [coeff]

theorem harmonic_identity (hs : Positive s) (N : ℕ) :
    (∑ i ∈ range (N+1), coeff (word s) i) = (-1)^s.length * harmonic s N := by
  induction s generalizing N with
  | nil => simp [harmonic, coeff, apply_ite Complex.ofReal]
  | cons k s ih =>
    rw [sum_range_succ', coeff_zero, harmonic, mul_sum]
    have ne : word (k::s) ≠ [] := by simp [word_cons]
    rw [ite_eq_right ne, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [block (hs k (by simp)), ih hs.tail, List.length_cons, pow_succ]
    ring

theorem partial_identity (hs : Positive s) (z : ℂ) (N : ℕ) :
    (∑ i ∈ range (N+1), coeff (word s) i * z^i) = (-1)^s.length * partialLi z s N := by
  cases s with
  | nil => simp [partialLi, coeff, apply_ite Complex.ofReal, ite_mul]
  | cons k s =>
    rw [sum_range_succ', coeff_zero, partialLi, mul_sum]
    have ne : word (k::s) ≠ [] := by simp [word_cons]
    rw [ite_eq_right ne, zero_mul, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [block (hs k (by simp)), harmonic_identity hs.tail, List.length_cons, pow_succ (-1:ℂ)]
    ring

theorem limit (hs : Positive s) (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    Tendsto (partialLi z s) atTop (𝓝 ((-1:ℂ)^s.length * boundary (word s) z)) := by
  have h := (tendsto_partial (code_end s.reverse) hz hne).comp (tendsto_add_atTop_nat 1)
  apply (h.const_mul ((-1:ℂ)^s.length)).congr
  intro N
  change (-1:ℂ)^s.length * (∑ i ∈ range (N+1), coeff (word s) i * z^i) = _
  rw [partial_identity hs, ← mul_assoc, ← mul_pow]
  simp

end Expansion

theorem multipleLi_eq (hs : Positive s) (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    multipleLi z s = (-1:ℂ)^s.length * Expansion.boundary (word s) z :=
  (Expansion.limit hs hz hne).limUnder_eq

theorem tendsto_multipleLi (hs : Positive s) (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    Tendsto (partialLi z s) atTop (𝓝 (multipleLi z s)) := by
  rw [multipleLi_eq hs hz hne]
  exact Expansion.limit hs hz hne

theorem tendsto_euler (hs : Positive s) :
    Tendsto (partialLi (-1) s) atTop (𝓝 (euler s)) :=
  tendsto_multipleLi hs (by simp) (by norm_num)

@[simp] theorem multipleLi_nil (z : ℂ) : multipleLi z [] = 1 :=
  (show Tendsto (partialLi z []) atTop (𝓝 1) from tendsto_const_nhds).limUnder_eq

@[simp] theorem euler_nil : euler [] = 1 := multipleLi_nil _

end TruthMines.DeligneEulerSums
