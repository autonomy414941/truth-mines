module

public import TruthMines.Results.LacunarySeries.Resonance.Spacing
public import TruthMines.Results.LacunarySeries.Rescaling

/-!
# Common roots for a finite set of algebraic points

Clear the denominators of the ratios of exponents. Each point becomes
a positive power of its class representative times a root of unity.
The change of exponents preserves log sizes exactly.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {ι : Type} {z w : ℂ}

/-- A change of point without any rounding in the exponents. -/
structure Dilation (z w : ℂ) where
  mem : w ∈ points
  m : ℕ
  pos : 0 < m
  ξ : PeriodComplex
  eq : z = (ξ : ℂ) * w ^ m
  torsion : ∃ a : ℕ, 0 < a ∧ ξ ^ a = 1

private theorem dilation_of_power (hz : z ∈ points) (hw : w ∈ points) {m a : ℕ}
    (hm : 0 < m) (ha : 0 < a) (he : z ^ a = (w ^ m) ^ a) :
    Nonempty (Dilation z w) := by
  let ξ : PeriodComplex := ⟨z / w ^ m,
    div_mem (algebraic_period hz.1) (pow_mem (algebraic_period hw.1) _)⟩
  have hn := pow_ne_zero m hw.2.1
  refine ⟨⟨hw,m,hm,ξ,(div_mul_cancel₀ _ hn).symm,a,ha,?_⟩⟩
  apply (algebraMap PeriodComplex ℂ).injective
  rw [map_pow,map_one]
  change (z / w ^ m) ^ a = 1
  rw [div_pow,he,div_self (pow_ne_zero _ hn)]

theorem common_roots [Fintype ι] {z : ι → ℂ} (hz : ∀ i, z i ∈ points) :
    ∃ w : ι → ℂ, Nonempty (∀ i, Dilation (z i) (w i)) ∧
      ∀ i j, SameRay (w i) (w j) → w i = w j := by
  choose β hβ a b ha hb he using fun i => representative_exists (hz i)
  let A := ∏ i, a i
  have hA : 0 < A := Finset.prod_pos fun i _ => ha i
  choose root hr using fun y : ℂ => IsAlgClosed.exists_pow_nat_eq y hA
  let w (i : ι) := root (β i)
  have hw (i : ι) : w i ^ A = β i := hr _
  have mem (i : ι) : w i ∈ points := by
    have h := representatives_subset (hβ i)
    refine ⟨IsAlgebraic.of_pow hA (by rw [hw]; exact h.1),?_,?_⟩
    · intro he'
      exact h.2.1 (by rw [← hw,he',zero_pow hA.ne'])
    · by_contra! hle
      exact h.2.2.not_ge (by rw [← hw,norm_pow]; exact one_le_pow₀ hle)
  have hd (i : ι) : Nonempty (Dilation (z i) (w i)) := by
    have hdiv : a i ∣ A := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    have hq := Nat.div_pos (Nat.le_of_dvd hA hdiv) (ha i)
    refine dilation_of_power (hz i) (mem i) (mul_pos (hb i) hq) (ha i) ?_
    rw [he,← pow_mul,mul_assoc,Nat.div_mul_cancel hdiv,mul_comm (b i),pow_mul,hw]
  refine ⟨w,⟨fun i => (hd i).some⟩,?_⟩
  rintro i j ⟨k,l,hk,hl,he'⟩
  have h : β i = β j := by
    refine representatives_unique (hβ i) (hβ j) ⟨k,l,hk,hl,?_⟩
    rw [← hw,← hw,← pow_mul,← pow_mul,mul_comm A k,mul_comm A l,pow_mul,he',pow_mul]
  exact congrArg root h

namespace Dilation

variable (d : Dilation z w) {u : ℕ → ℕ} {ρ : ℝ} {G : Filter ℝ}

theorem finite : (Set.range (fun n : ℕ => d.ξ ^ n)).Finite := by
  obtain ⟨a,ha,he⟩ := d.torsion
  refine ((Set.finite_Iio a).image (fun n => d.ξ ^ n)).subset ?_
  rintro _ ⟨n,rfl⟩
  refine ⟨n % a,Nat.mod_lt _ ha,?_⟩
  change d.ξ ^ (n % a) = d.ξ ^ n
  conv_rhs => rw [← Nat.mod_add_div n a,pow_add,pow_mul,he,one_pow,mul_one]

theorem power : ∃ a : ℕ, 0 < a ∧ z ^ a = (w ^ d.m) ^ a := by
  obtain ⟨a,ha,he⟩ := d.torsion
  have hξ : (d.ξ : ℂ) ^ a = 1 := by
    exact (map_pow (algebraMap PeriodComplex ℂ) _ _).symm.trans
      ((congrArg (algebraMap PeriodComplex ℂ) he).trans (map_one _))
  have h : z ^ a = (w ^ d.m) ^ a := by
    calc
      _ = ((d.ξ : ℂ) * w ^ d.m) ^ a := congrArg (· ^ a) d.eq
      _ = _ := by rw [mul_pow,hξ,one_mul]
  exact ⟨a,ha,h⟩

include d in
theorem related : SameRay z w := by
  obtain ⟨a,ha,he⟩ := d.power
  exact ⟨a,d.m * a,ha,mul_pos d.pos ha,he.trans (pow_mul _ _ _).symm⟩

theorem rate : logRate z = d.m * logRate w := by
  obtain ⟨a,ha,h⟩ := d.power
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr ha.ne' : (a : ℝ) ≠ 0)
  rw [← logRate_pow,h,logRate_pow,logRate_pow]

def support (u : ℕ → ℕ) (n : ℕ) : ℕ := d.m * u n

theorem size (u : ℕ → ℕ) (k : ℕ) :
    sizeAt w (d.support u) k = sizeAt z u k := by
  simp only [sizeAt,support,Nat.cast_mul,d.rate]
  ring

theorem gaps (hu : Hadamard u ρ) : Hadamard (d.support u) ρ := by
  refine ⟨hu.gt,fun k => mul_pos d.pos (hu.pos k),fun k => ?_⟩
  simp only [support,Nat.cast_mul,mul_left_comm ρ]
  exact mul_le_mul_of_nonneg_left (hu.step _) (Nat.cast_nonneg _)

theorem cut (t : ℝ) : t / logRate w = d.m * (t / logRate z) := by
  rw [d.rate]
  have hm := Nat.cast_ne_zero (R := ℝ) |>.mpr d.pos.ne'
  have hw := logRate_pos d.mem.2.1 d.mem.2.2
  field_simp

theorem avoids (hu : Avoids G z u) : Avoids G w (d.support u) := by
  intro D
  filter_upwards [hu D] with t ht k
  rw [support,Nat.cast_mul,d.cut t,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (ht k).trans (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast d.pos))

end Dilation

end TruthMines.LacunarySeries.Resonance
