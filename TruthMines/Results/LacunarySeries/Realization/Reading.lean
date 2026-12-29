module

public import TruthMines.Results.LacunarySeries.Realization.Bivariate
public import TruthMines.Results.LacunarySeries.Realization.Slopes

/-!
# Reading the gradient from a bivariate polynomial

After multiplication by `M`, the input terms have exponents `(1,l)`
in the two variables `M,N`. The output terms have exponents `(l,0)`.
The sole overlap is the output's first derivative with the input value.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Realization

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods

variable {b : ℕ} {c : Finset ι → ℕ} {ν : ℕ → ι}
variable {A : Coding b c ν} {i : ι} {s : Scale}

open MvPolynomial

/-- Bidegree in the output and input exponents, respectively. -/
def degreePair : Option ι × ℕ → Powers
  | (none,l) => Finsupp.single true l
  | (some _,l) => Finsupp.single true 1 + Finsupp.single false l

/-- Only one input is active in a sample. -/
def factor (i : ι) (d : ℂ) : Option ι × ℕ → ℂ
  | (none,_) => d
  | (some j,_) => if i = j then 1 else 0

def term (i : ι) (d : ℂ) (j : Option ι × ℕ) (a : ℂ) :=
  monomial (degreePair j) (factor i d j * a)

omit [Fintype ι] in
private theorem distinct {j k : Option ι × ℕ} (hj : j ≠ (none,1)) (hk : k ≠ (none,1))
    {d : ℂ} (hj' : factor i d j ≠ 0) (hk' : factor i d k ≠ 0)
    (he : degreePair j = degreePair k) : j = k := by
  have ht := DFunLike.congr_fun he true
  have hf := DFunLike.congr_fun he false
  rcases j with ⟨_ | j,l⟩ <;> rcases k with ⟨_ | k,m⟩ <;>
    simp [factor,degreePair] at ht hf hj hk hj' hk' ⊢ <;> grind

variable {J : Type} [Fintype J] {τ : J → Option ι × ℕ}

omit [Fintype ι] in
theorem read_term {d : ℂ} (hinj : Function.Injective τ) (hτ : ∀ t, τ t ≠ (none,1))
    (a : J → ℂ) (he : ∑ t, term i d (τ t) (a t) = 0)
    (j : J) (hj : factor i d (τ j) ≠ 0) : a j = 0 := by
  have hh := congrArg (fun q : MvPolynomial Bool ℂ => q.coeff (degreePair (τ j))) he
  rw [coeff_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hh
  · simpa [term,coeff_monomial,hj] using hh
  · intro k _ hne
    by_cases hk : factor i d (τ k) = 0
    · simp [term,hk]
    have hn : degreePair (τ k) ≠ degreePair (τ j) :=
      fun h => hne (hinj (distinct (hτ k) (hτ j) hk hj h))
    simp [term,coeff_monomial,hn]

namespace Sample

variable (h : Sample A i s)
include h

theorem red_digit (j : ι) :
    s.red (fun n => rat (digit ν (some j) n)) =
      algebraMap ℂ s.Residue (if i = j then 1 else 0) := by
  rw [← Scale.red_const]
  refine Scale.red_congr (slow_digit j) (slow_const _ _) ?_
  filter_upwards [h.row] with n hn
  simp [digit,hn,apply_ite rat]

theorem evaluate_term (j : Option ι × ℕ) (a : ℂ) :
    aeval (pair (s.red fun n => (A.M n : ℂ)) (s.red fun n => (A.N n : ℂ)))
      (term i (slope c i A.values) j a) =
      s.red (fun n => (A.M n : ℂ)) *
        (s.red (fun n => rat (A.coeff j n)) * algebraMap ℂ s.Residue a) := by
  rw [term,aeval_monomial,Finsupp.prod_pow,Fintype.prod_bool,map_mul]
  rcases j with ⟨_ | t,l⟩
  · have he : (fun n => rat (A.coeff (none,l) n)) =
        (fun n => (A.M n : ℂ)) ^ l * A.multiplier := by
      funext n
      simp [Coding.coeff,Coding.multiplier,weight]
    rw [he,Scale.red_mul (h.slow_M.pow _) slow_multiplier,Scale.red_pow h.slow_M]
    simp only [factor,← h.red_slope,degreePair,Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : false ≠ true),pow_zero,mul_one,pair,ite_true]
    ring_nf
  · have he : (fun n => rat (A.coeff (some t,l) n)) =
        (fun n => (A.N n : ℂ)) ^ l * (fun n => rat (digit ν (some t) n)) := by
      funext n
      simp [Coding.coeff,weight]
    rw [he,Scale.red_mul (h.slow_N.pow _) (slow_digit _),Scale.red_pow h.slow_N,h.red_digit]
    simp [factor,degreePair,pair]
    ring_nf

theorem moment_relation (τ : J → Option ι × ℕ)
    {p : MvPolynomial J PeriodComplex} (hp : LeastRelation (A.euler ∘ τ) p) :
    ∑ j, term i (slope c i A.values) (τ j) (aeval (A.euler ∘ τ) (pderiv j p)) = 0 := by
  apply algebraicIndependent_iff.mp h.independent_exponents
  have hv := first_variation A.hadamard_N (point_ne A.base) (norm_point A.base)
    (fun j => A.small (τ j)) (fun j => h.slow_coeff (τ j)) (fun j => A.common (τ j))
    h.one_mem h.least (h.index_eq h.one_mem) hp
  rw [map_sum]
  simp only [h.evaluate_term,← Finset.mul_sum,Function.comp_def,hv,mul_zero]

end Sample

end TruthMines.LacunarySeries.Realization
