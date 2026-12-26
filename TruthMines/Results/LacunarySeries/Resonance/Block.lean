module

public import TruthMines.Results.LacunarySeries.Resonance.Residues

/-!
# The leading block

Compare only the indices whose polynomials are nonzero. After division
by the largest model monomial, exactly the indices at fixed offsets and
of the same degree can contribute. Their ratios are powers of the base.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real Polynomial
open scoped Classical Topology

variable {ι : Type} {s : Scale} {z : ℂ} {r : ℝ} {e : ι → ℕ → ℕ} {a : ι → ℂ}
  {q : ι → Weight} {I : Finset ι} {D : ι → ℕ}

structure Block (s : Scale) (z : ℂ) (e : ι → ℕ → ℕ) (q : ι → Weight) (I : Finset ι) where
  i : ι
  J : Finset ι
  d : ι → ℕ
  sub : J ⊆ I
  mem : i ∈ J
  nz : ∀ j ∈ J, q j ≠ 0
  deg : ∀ j ∈ J, (q j).natDegree = (q i).natDegree
  offset : ∀ j ∈ J, ∀ᶠ n in s.along, e j n = e i n + d j
  rest : ∀ j ∈ I, j ∉ J → q j ≠ 0 →
    Tendsto (quotient s z (e i) (e j) (q i).natDegree (q j).natDegree) s.along (𝓝 0)

theorem block_exists (hz : z ≠ 0) (h : ‖z‖ < 1)
    (hd : ∀ i ∈ I, (q i).natDegree ≤ D i)
    (hn : ∃ i ∈ I, q i ≠ 0)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, Separated s (logRate z) (e i) (e j) (D i)) :
    Nonempty (Block s z e q I) := by
  let A := I.filter fun j => q j ≠ 0
  have hn' : A.Nonempty := Finset.filter_nonempty_iff.mpr hn
  obtain ⟨i,hi,hm⟩ := maximal_score s (logRate z) e (fun j => (q j).natDegree) hn'
  have hi' := (Finset.mem_filter.mp hi).1
  let P (j : ι) (d : ℕ) := ∀ᶠ n in s.along, e j n = e i n + d
  let J := A.filter fun j => (q j).natDegree = (q i).natDegree ∧ ∃ d, P j d
  let d (j : ι) := if h : ∃ d, P j d then h.choose else 0
  have hsub : J ⊆ A := Finset.filter_subset _ _
  refine ⟨⟨i,J,d,hsub.trans (Finset.filter_subset _ _),Finset.mem_filter.mpr
    ⟨hi,rfl,0,.of_forall fun _ => rfl⟩,fun j hj => (Finset.mem_filter.mp (hsub hj)).2,
    fun j hj => (Finset.mem_filter.mp hj).2.1,?_,?_⟩⟩
  · intro j hj
    have hex := (Finset.mem_filter.mp hj).2.2
    simpa only [d,dite_eq_left hex] using hex.choose_spec
  · intro j hj hj' hne
    have hjA : j ∈ A := Finset.mem_filter.mpr ⟨hj,hne⟩
    refine quotient_limit hz ((compare_score (logRate_pos hz h) (hsep _ hi' _ hj)
      (hsep _ hj _ hi') (hd i hi') (hd j hj) (hm.mono fun _ hh => hh j hjA)).resolve_left ?_)
    exact fun he => hj' (Finset.mem_filter.mpr ⟨hjA,he⟩)

namespace Block

variable (B : Block s z e q I)

def weight (hzP : z ∈ PeriodComplex) (j : ι) : PeriodComplex :=
  if j ∈ B.J then ⟨z ^ B.d j, pow_mem hzP _⟩ * (q j).leadingCoeff else 0

def divided (a : ι → ℂ) (j : ι) (n : ℕ) : ℂ :=
  z ^ e j n * factor (q j) (e j n) * a j / (z ^ e B.i n * (s.t n : ℂ) ^ (q B.i).natDegree)

theorem divided_limit (h : Regular s r e I) (hz : z ≠ 0) (hzP : z ∈ PeriodComplex)
    (a : ι → ℂ) (j : ι) (hj : j ∈ I) :
    Tendsto (B.divided a j) s.along
      (𝓝 (((B.weight hzP j : ℂ) * a j) * (r : ℂ) ^ (q B.i).natDegree)) := by
  by_cases hn : q j = 0
  · have hj' : j ∉ B.J := fun he => B.nz _ he hn
    unfold divided
    simp [weight,hj',hn,factor]
  let k := (q B.i).natDegree
  let l := (q j).natDegree
  let w := if j ∈ B.J then z ^ B.d j else 0
  have ht : Tendsto (quotient s z (e B.i) (e j) k l) s.along (𝓝 w) := by
    by_cases hj' : j ∈ B.J
    · simp only [w,ite_eq_left hj',l,B.deg _ hj',k]
      exact quotient_fixed hz (B.offset _ hj')
    · simp only [w,ite_eq_right hj']
      exact B.rest _ hj hj' hn
  have he : w * ((q j).leadingCoeff : ℂ) * (r : ℂ) ^ l * a j =
      ((B.weight hzP j : ℂ) * a j) * (r : ℂ) ^ (q B.i).natDegree := by
    by_cases hj' : j ∈ B.J
    · simp only [l,B.deg _ hj',w,weight,ite_eq_left hj']
      rw [show (↑((⟨z ^ B.d j,pow_mem hzP _⟩ : PeriodComplex) * (q j).leadingCoeff) : ℂ) =
        z ^ B.d j * ((q j).leadingCoeff : ℂ) from rfl]
      ring
    · simp [w,weight,hj']
  rw [← he,mul_assoc w]
  refine ((ht.mul (factor_limit (q j) (h.lim _ hj))).mul_const (a j)).congr' ?_
  filter_upwards [s.positive] with n hn'
  simp only [quotient,divided,k,l]
  field_simp [Complex.ofReal_ne_zero.mpr hn'.ne']

theorem leading (h : Regular s r e I) (hr : 0 < r) (hz : z ≠ 0) (hzP : z ∈ PeriodComplex)
    (ha : linear s z r e q a I = 0) :
    ∑ j ∈ I, (B.weight hzP j : ℂ) * a j = 0 := by
  have ht := tendsto_finsetSum I (B.divided_limit h hz hzP a)
  rw [← Finset.sum_mul] at ht
  apply (mul_eq_zero.mp (h.divide hz ha (B.sub B.mem) (q B.i).natDegree
    (ht.congr fun n => by rw [exactSum,Finset.sum_div];rfl))).resolve_right
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')

end Block

end TruthMines.LacunarySeries.Resonance
