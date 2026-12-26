module

public import TruthMines.Results.LacunarySeries.Rescaling

/-!
# Reduction of a finite alphabet to pure series

Color each index by its coefficient, its exponent modulo the denominator
of the change of point, and whether the quotient is positive. Finite
color classes contribute constants. Every infinite class gives a new
Hadamard support at the chosen representative.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter
open scoped Classical Topology

variable {z : ℂ} {G : Filter ℝ} {β : ℂ} {d m r : ℕ} {v : ℕ → ℕ} {a : ℝ} {b : ℕ → PeriodComplex}

theorem alphabet_summable (hv : Hadamard v a) (hz : ‖z‖ < 1) (hb : (Set.range b).Finite) :
    Summable fun k => (b k : ℂ) * z ^ v k := by
  obtain ⟨B,hB⟩ := (hb.image fun d : PeriodComplex => ‖(d : ℂ)‖).bddAbove
  have hs : Summable (fun k => ‖z‖ ^ v k) :=
    (summable_geometric_of_norm_lt_one (by simpa using hz : ‖‖z‖‖ < 1)).comp_injective
      hv.strictMono.injective
  refine Summable.of_norm_bounded (hs.mul_left B) fun k => ?_
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (hB ⟨b k, Set.mem_range_self k,rfl⟩) (by positivity)

theorem alphabetPrefix_tendsto_of_summable (hv : Hadamard v a) (hz : z ∈ points)
    (hs : Summable fun k => (b k : ℂ) * z ^ v k) :
    Tendsto (alphabetPrefix z v b) atTop (𝓝 (alphabetValue z v b)) := by
  have ht := cutoff_tendsto le_rfl hz.2.1 hz.2.2
  have hcut : Tendsto (fun t => hv.cut (t / logRate z)) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (v k : ℝ))] with x hx
    exact (hv.lt_cut.mpr hx).le
  exact (hs.hasSum.tendsto_sum_nat.comp hcut).congr
    (fun t => (prefix_eq_sum hv z b t).symm)

theorem alphabetPrefix_tendsto (hv : Hadamard v a) (hz : z ∈ points)
    (hb : (Set.range b).Finite) :
    Tendsto (alphabetPrefix z v b) atTop (𝓝 (alphabetValue z v b)) :=
  alphabetPrefix_tendsto_of_summable hv hz (alphabet_summable hv hz.2.2 hb)

private def part (G : Filter ℝ) (z : ℂ) (v : ℕ → ℕ) (b : ℕ → PeriodComplex)
    (A : Set ℕ) : Records G :=
  record G (∑' k : A, (b k : ℂ) * z ^ v k)
    (fun t => ∑' k : A, if (v k : ℝ) ≤ t / logRate z then (b k : ℂ) * z ^ v k else 0)

private theorem decomposition (G : Filter ℝ) (hv : Hadamard v a)
    (hz : ‖z‖ < 1) (hb : (Set.range b).Finite) {V : Type} [Fintype V] (f : ℕ → V) :
    seriesRecord G z v b = ∑ i, part G z v b (f ⁻¹' {i}) := by
  unfold seriesRecord part
  rw [sum_record, record_eq]
  constructor
  · have hs := ((alphabet_summable hv hz hb).hasSum.tsum_fiberwise f).tsum_eq
    rw [tsum_fintype] at hs
    exact hs.symm
  · refine .of_forall fun t => ?_
    have hs : Summable (fun k => if (v k : ℝ) ≤ t / logRate z then
        (b k : ℂ) * z ^ v k else 0) := by
      exact summable_of_ne_finset_zero (s := Finset.range (hv.cut (t / logRate z)))
        fun k hk => ite_eq_right (fun h => hk (Finset.mem_range.mpr (hv.lt_cut.mpr h)))
    have he := (hs.hasSum.tsum_fiberwise f).tsum_eq
    rw [tsum_fintype] at he
    exact he.symm

private theorem finite_part (hG : G ≤ atTop) (hz : z ∈ points) (v : ℕ → ℕ)
    (b : ℕ → PeriodComplex) {A : Set ℕ} (hA : A.Finite) :
    part G z v b A ∈ recordSpace G := by
  let := hA.fintype
  let w : PeriodComplex := ⟨∑' i : A, (b i : ℂ) * z ^ v i, by
    rw [tsum_fintype]
    exact sum_mem fun i _ => mul_mem (b i).property (pow_mem (algebraic_period hz.1) _)⟩
  suffices part G z v b A = w • (1 : Records G) by
    rw [this]
    exact (recordSpace G).smul_mem w (one_mem_recordSpace G)
  rw [← record_one, smul_record, part, record_eq, mul_one]
  refine ⟨rfl, ?_⟩
  have ht := cutoff_tendsto hG hz.2.1 hz.2.2
  have he : ∀ᶠ t in G, ∀ k : A, (v k : ℝ) ≤ t / logRate z :=
    eventually_all.mpr fun k => ht.eventually (eventually_ge_atTop _)
  filter_upwards [he] with t ht'
  exact tsum_congr fun k => ite_eq_left (ht' k)

private theorem infinite_part (hz : z ∈ points) (hβ : β ∈ representatives)
    (hd : 0 < d) (hm : 0 < m) (hpow : z ^ d = β ^ m)
    (hv : Hadamard v a) (ha : Avoids G z v)
    {A : Set ℕ} (hA : A.Infinite) {w : PeriodComplex}
    (hb : ∀ i : A, b i = w) (hr : ∀ i : A, v i % d = r) (hle : ∀ i : A, d ≤ v i) :
    part G z v b A ∈ recordSpace G := by
  have : Infinite A := hA.to_subtype
  let f := Nat.Subtype.orderIsoOfNat A
  let u (k : ℕ) := v (f k)
  have he : part G z v b A = seriesRecord G z u (fun _ => w) := by
    rw [part,seriesRecord,record_eq]
    constructor
    · rw [← f.toEquiv.tsum_eq]
      simp only [hb, alphabetValue, u, OrderIso.coe_toEquiv]
    · refine .of_forall fun t => ?_
      dsimp only
      rw [← f.toEquiv.tsum_eq]
      simp only [hb, alphabetPrefix, u, OrderIso.coe_toEquiv]
  rw [he]
  have hu : Hadamard u a :=
    ⟨hv.gt,fun k => hv.pos _, fun k => hv.gap (f.strictMono (Nat.lt_succ_self k))⟩
  have hp (k : ℕ) : r + d * (u k / d) = u k := by
    rw [← hr (f k)]
    exact Nat.mod_add_div _ _
  exact constant_record_mem hz hβ hd hm hpow hu hp (fun k => Nat.div_pos (hle (f k)) hd)
    (fun D => (ha D).mono fun _ ht k => ht (f k)) w

/-- All records of finite-alphabet series belong to the space generated
by the constant and pure series at the chosen representatives. -/
theorem seriesRecord_mem (hG : G ≤ atTop) (hz : z ∈ points) (hv : Hadamard v a)
    (hb : (Set.range b).Finite) (ha : Avoids G z v) : seriesRecord G z v b ∈ recordSpace G := by
  obtain ⟨β,hβ,d,m,hd,hm,hpow⟩ := representative_exists hz
  let := hb.fintype
  let V := Set.range b × Fin d × Bool
  let f (k : ℕ) : V := (Set.rangeFactorization b k, ⟨_,Nat.mod_lt (v k) hd⟩, decide (d ≤ v k))
  rw [decomposition G hv hz.2.2 hb f]
  refine (recordSpace G).sum_mem fun j _ => ?_
  let A := f ⁻¹' {j}
  by_cases hA : A.Finite
  · exact finite_part hG hz v b hA
  have hh (i : A) : f i = j := i.property
  have hlarge (i : A) : d ≤ v i := by
    by_contra h
    have hsmall (k : A) : v k < d := by
      have hs := congrArg (fun x : V => x.2.2) ((hh k).trans (hh i).symm)
      simpa [f,h] using hs
    have : Infinite A := Set.Infinite.to_subtype hA
    exact Finite.false (Finite.of_injective (fun k : A => (⟨_,hsmall k⟩ : Fin d))
      (fun _ _ h => Subtype.ext (hv.strictMono.injective (congrArg Fin.val h))))
  exact infinite_part hz hβ hd hm hpow hv ha hA
    (w := j.1.val) (r := j.2.1.val)
    (fun i => congrArg (fun x : V => x.1.val) (hh i))
    (fun i => congrArg (fun x : V => x.2.1.val) (hh i)) hlarge

end TruthMines.LacunarySeries
