module

public import TruthMines.LacunarySeries.Stabilization
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Recording exact prefixes alongside values

A cutoff at logarithmic size `t` keeps the powers of modulus at least
`exp (-t)`. A filter of cutoffs will let us stay away from the support
of each of the series under consideration. We record exact equality on
that filter using germs, with no passage to an asymptotic estimate.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter
open scoped Classical Topology

variable {ι : Type} {z : ℂ} {u : ι → ℕ → ℕ} {ρ : ι → ℝ}
  {c : ι → PeriodComplex}
  {G : Filter ℝ}

/-- Logarithmic decrease in modulus for one power. -/
def logRate (z : ℂ) : ℝ := -Real.log ‖z‖

theorem logRate_pos (hn : z ≠ 0) (hz : ‖z‖ < 1) : 0 < logRate z :=
  neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hn) hz)

theorem cutoff_tendsto (hG : G ≤ atTop) (hn : z ≠ 0) (hz : ‖z‖ < 1) :
    Tendsto (fun t => t / logRate z) G atTop :=
  (tendsto_id'.mpr hG).atTop_div_const (logRate_pos hn hz)

/-- Along the filter, the distance in exponent units to the whole
support tends to infinity. -/
def Avoids (G : Filter ℝ) (z : ℂ) (v : ℕ → ℕ) : Prop :=
  ∀ D : ℝ, ∀ᶠ t in G, ∀ k, D ≤ |(v k : ℝ) - t / logRate z|

/-- A series with coefficients in the curve-period field. -/
def alphabetValue (z : ℂ) (v : ℕ → ℕ) (d : ℕ → PeriodComplex) : ℂ :=
  ∑' k, (d k : ℂ) * z ^ v k

/-- Prefix at logarithmic size `t`. Under Hadamard gaps this is a finite
sum by `prefix_eq_sum`. -/
def alphabetPrefix (z : ℂ) (v : ℕ → ℕ) (d : ℕ → PeriodComplex) (t : ℝ) : ℂ :=
  ∑' k, if (v k : ℝ) ≤ t / logRate z then (d k : ℂ) * z ^ v k else 0

theorem prefix_eq_sum {v : ℕ → ℕ} {q : ℝ} (hv : Hadamard v q) (z : ℂ)
    (d : ℕ → PeriodComplex) (t : ℝ) :
    alphabetPrefix z v d t =
      ∑ k ∈ Finset.range (hv.cut (t / logRate z)), (d k : ℂ) * z ^ v k := by
  unfold alphabetPrefix
  rw [tsum_eq_sum (s := Finset.range (hv.cut (t / logRate z)))]
  · exact Finset.sum_congr rfl fun k hk =>
      ite_eq_left (hv.lt_cut.mp (Finset.mem_range.mp hk))
  · intro k hk
    exact ite_eq_right (fun h => hk (Finset.mem_range.mpr (hv.lt_cut.mpr h)))

abbrev Records (G : Filter ℝ) := ℂ × Germ G ℂ

def record (G : Filter ℝ) (a : ℂ) (f : ℝ → ℂ) : Records G :=
  (a,Germ.ofFun f)

theorem record_eq {a b : ℂ} {f g : ℝ → ℂ} :
    record G a f = record G b g ↔ a = b ∧ f =ᶠ[G] g :=
  Prod.mk.injEq _ _ _ _ ▸ Iff.and Iff.rfl Germ.coe_eq

theorem record_one (G : Filter ℝ) : record G 1 (fun _ => 1) = 1 := rfl

theorem smul_record (G : Filter ℝ) (d : PeriodComplex) (a : ℂ) (f : ℝ → ℂ) :
    d • record G a f = record G ((d : ℂ) * a) (fun t => (d : ℂ) * f t) := rfl

theorem sum_record (G : Filter ℝ) (I : Finset ι) (a : ι → ℂ) (f : ι → ℝ → ℂ) :
    ∑ i ∈ I, record G (a i) (f i) = record G (∑ i ∈ I, a i) (fun t => ∑ i ∈ I, f i t) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    rfl
  · rw [Prod.snd_sum]
    have he : (fun t => ∑ i ∈ I, f i t) = ∑ i ∈ I, f i := by ext; simp
    rw [he]
    exact (map_sum (Germ.coeRingHom G) f I).symm

/-- The actual series together with its prefixes along the filter. -/
def seriesRecord (G : Filter ℝ) (z : ℂ) (v : ℕ → ℕ) (d : ℕ → PeriodComplex) : Records G :=
  record G (alphabetValue z v d) (alphabetPrefix z v d)

def pureRecord (G : Filter ℝ) (z : ℂ) (v : ℕ → ℕ) : Records G :=
  seriesRecord G z v (fun _ => 1)

@[simp] theorem pureRecord_fst (G : Filter ℝ) (z : ℂ) (v : ℕ → ℕ) :
    (pureRecord G z v).1 = gapValue z v := by
  simp [pureRecord,seriesRecord,record,alphabetValue,gapValue]

theorem BalancedTerms.records [Fintype ι] {b : ι → ℕ → PeriodComplex}
    (hb : BalancedTerms u (fun i k => z ^ u i k * (b i k : ℂ) * (c i : ℂ)))
    (hs : ∀ i, Summable (fun k => (b i k : ℂ) * z ^ u i k))
    (hu : ∀ i, Hadamard (u i) (ρ i)) (hn : z ≠ 0) (hz : ‖z‖ < 1)
    (hP : z ∈ PeriodComplex) (hG : G ≤ atTop) (ha : ∀ i, Avoids G z (u i)) :
    ∃ a : PeriodComplex, ∑ i, c i • seriesRecord G z (u i) (b i) = a • (1 : Records G) := by
  let g (i : ι) (k : ℕ) := z ^ u i k * (b i k : ℂ) * (c i : ℂ)
  have hg (i : ι) : Summable (g i) := (hs i).mul_right (c i : ℂ) |>.congr fun k => by
    unfold g
    rw [mul_comm (z ^ u i k)]
  have he := hb.stabilizes hu (partialSum_tendsto hu hg)
  have hm := stabilized_mem hu he (fun _ => sum_mem fun i _ => sum_mem fun k _ =>
    mul_mem (mul_mem (pow_mem hP _) (b i k).property) (c i).property)
  refine ⟨⟨_,hm⟩,?_⟩
  rw [← record_one]
  simp only [seriesRecord,smul_record,sum_record,mul_one,record_eq]
  refine ⟨?_,?_⟩
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [alphabetValue, ← tsum_mul_left]
    exact tsum_congr fun k => by ring
  obtain ⟨D,_,he⟩ := he
  have hc : ∀ᶠ t in G, Clear u D (t / logRate z) :=
    eventually_all.mpr fun i => ha i D
  filter_upwards [(cutoff_tendsto hG hn hz).eventually he,hc] with t ht ht'
  refine Eq.trans ?_ (ht ht')
  unfold partialSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prefix_eq_sum (hu i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem Balanced.records [Fintype ι] (hb : Balanced z u c)
    (hu : ∀ i, Hadamard (u i) (ρ i)) (hn : z ≠ 0) (hz : ‖z‖ < 1)
    (hP : z ∈ PeriodComplex) (hG : G ≤ atTop) (ha : ∀ i, Avoids G z (u i)) :
    ∃ a : PeriodComplex, ∑ i, c i • pureRecord G z (u i) = a • (1 : Records G) := by
  refine BalancedTerms.records (b := fun _ _ => 1) ?_ ?_ hu hn hz hP hG ha
  · simpa only [OneMemClass.coe_one,mul_one] using
      (show BalancedTerms u (fun i k => z ^ u i k * (c i : ℂ)) from hb)
  · intro i
    simp only [OneMemClass.coe_one,one_mul]
    exact (summable_geometric_of_norm_lt_one hz).comp_injective (hu i).strictMono.injective

end TruthMines.LacunarySeries
