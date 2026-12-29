module

public import TruthMines.Results.LacunarySeries.Resonance.Jets

/-!
# A common Hadamard support

At a fixed point all logarithmic shifts are automatically avoided.
Away from finitely many indices one may cut between any two
consecutive powers, so a constant affine sum forces its coefficients
to vanish term by term.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Resonance

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {ι : Type} {z : ℂ} {u : ℕ → ℕ} {ρ : ℝ} {b : ι → ℕ → PeriodComplex}

theorem common_spacing (hz : z ∈ points) (hu : Hadamard u ρ) (D : ι → ℕ) :
    Spacing (fun _ => z) (fun _ => u) D := by
  intro i j _ d hd _ C
  have hp := logRate_pos hz.2.1 hz.2.2
  have ht : Tendsto (sizeAt z u) atTop atTop := hu.grows.const_mul_atTop hp
  have hρ : 0 < ρ := one_pos.trans hu.gt
  let ε := (1 - ρ⁻¹) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hu.gt))
  have hs := ht.eventually ((isLittleO_log_id_atTop.const_mul_left (d : ℝ)).def hε)
  have hc := (ht.const_mul_atTop hε).eventually (eventually_ge_atTop C)
  have hl := ((tendsto_log_atTop.comp ht).const_mul_atTop (Nat.cast_pos.mpr hd :
    (0 : ℝ) < d)).eventually (eventually_ge_atTop C)
  filter_upwards [hs,hc,hl] with k hk hc' hl' l
  have hx : 0 < sizeAt z u k := mul_pos hp (Nat.cast_pos.mpr (hu.pos k))
  change C ≤ (d : ℝ) * log (sizeAt z u k) at hl'
  simp only [id_eq,Real.norm_eq_abs,abs_of_pos hx] at hk
  rcases le_or_gt k l with h | h
  · have hxy : sizeAt z u k ≤ sizeAt z u l :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hu.strictMono.monotone h)) hp.le
    exact le_trans (by linarith) (neg_le_abs _)
  · have hxy : sizeAt z u l ≤ ρ⁻¹ * sizeAt z u k := by
      rw [← mul_le_mul_iff_right₀ hρ,mul_inv_cancel_left₀ hρ.ne']
      unfold sizeAt
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hu.gap h) hp.le
    apply le_trans _ (le_abs_self _)
    unfold ε at *
    linarith [le_abs_self ((d : ℝ) * log (sizeAt z u k))]

private theorem common_prefix (hz : z ∈ points) (hu : Hadamard u ρ)
    (I : Finset ι) (c : ι → PeriodComplex) (a : PeriodComplex)
    (h : prefixCondition (fun _ => z) (fun _ => u) b I c a) :
    ∀ᶠ n in atTop, ∑ i ∈ I, (c i : ℂ) * ∑ k ∈ Finset.range (n+1),
      (b i k : ℂ) * z ^ u k = (a : ℂ) := by
  obtain ⟨D,hD,h⟩ := h
  have hp := logRate_pos hz.2.1 hz.2.2
  have ht := (tendsto_atTop_add_const_right atTop D hu.grows).const_mul_atTop hp
  have hg := hu.grows.const_mul_atTop (sub_pos.mpr hu.gt)
  filter_upwards [ht.eventually h,hg.eventually (eventually_ge_atTop (2*D+1))] with n hn hn'
  let t := logRate z * (u n + D)
  have he : t / logRate z = u n + D := mul_div_cancel_left₀ _ hp.ne'
  have hl (k : ℕ) (hk : k ≤ n) : (u k : ℝ) + D ≤ t / logRate z := by
    rw [he]
    exact add_le_add_left (Nat.cast_le.mpr (hu.strictMono.monotone hk)) _
  have hr (k : ℕ) (hk : n < k) : t / logRate z + D < (u k : ℝ) := by
    rw [he]
    linarith [hu.gap hk]
  have hc : ∀ k, D ≤ |(u k : ℝ) - t / logRate z| := by
    intro k
    rcases le_or_gt k n with h | h
    · exact le_trans (by linarith [hl k h]) (neg_le_abs _)
    · exact le_trans (by linarith [hr k h]) (le_abs_self _)
  have heq : hu.cut (t / logRate z) = n + 1 := by
    have ha := hu.lt_cut.mpr (show (u n : ℝ) ≤ t / logRate z by linarith [hl n le_rfl])
    have hb : ¬ n+1 < hu.cut (t / logRate z) :=
      fun h => (show t / logRate z < (u (n+1) : ℝ) by linarith [hr (n+1) (by omega)]).not_ge
        (hu.lt_cut.mp h)
    omega
  specialize hn (fun i _ => hc)
  change ∑ i ∈ I, (c i : ℂ) * alphabetPrefix z u (b i) t = (a : ℂ) at hn
  simpa only [prefix_eq_sum hu,heq] using hn

theorem common_affine (hz : z ∈ points) (hu : Hadamard u ρ)
    (hb : ∀ i, (Set.range (b i)).Finite) (I : Finset ι) (c : ι → PeriodComplex) :
    ∑ i ∈ I, c i • alphabetValue z u (b i) ∈ PeriodComplex ↔
      ∀ᶠ n in atTop, ∑ i ∈ I, c i * b i n = 0 := by
  let f (i : ι) (k : ℕ) := (c i : ℂ) * ((b i k : ℂ) * z ^ u k)
  have he (k : ℕ) : ∑ i ∈ I, f i k =
      ((∑ i ∈ I, c i * b i k : PeriodComplex) : ℂ) * z ^ u k := by
    simp [f,Finset.sum_mul,mul_assoc]
  constructor
  · intro hm
    let a : PeriodComplex := ⟨_,hm⟩
    have hh := (affine_iff (fun _ => hz) (fun _ => hu) hb I c a).mp rfl
    obtain ⟨N,hN⟩ := eventually_atTop.mp (common_prefix hz hu I c a hh)
    refine eventually_atTop.mpr ⟨N+1,?_⟩
    rintro (_|n) hn
    · omega
    have H := hN (n+1) (by omega)
    simp only [Finset.sum_range_succ _ (n+1),mul_add,Finset.sum_add_distrib,hN n (by omega),
      add_eq_left] at H
    change ∑ i ∈ I, f i (n+1) = 0 at H
    rw [he] at H
    exact Subtype.ext ((mul_eq_zero.mp H).resolve_right (pow_ne_zero _ hz.2.1))
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    have hs (i : ι) (_ : i ∈ I) : Summable (f i) :=
      (alphabet_summable hu hz.2.2 (hb i)).mul_left _
    have hl : ∑ i ∈ I, c i • alphabetValue z u (b i) = ∑' k, ∑ i ∈ I, f i k := by
      rw [Summable.tsum_finsetSum hs]
      exact Finset.sum_congr rfl fun i _ => by unfold f; rw [tsum_mul_left]; rfl
    rw [hl,tsum_eq_sum (s := Finset.range N)]
    · refine sum_mem fun k _ => ?_
      rw [he]
      exact mul_mem (Subtype.property _) (pow_mem (algebraic_period hz.1) _)
    · intro k hk
      rw [he,hN k (not_lt.mp (mt Finset.mem_range.mpr hk))]
      simp

/-- For one point on a common support, independence of *all*
the ordinary derivatives can be tested entirely on coefficient
sequences modulo finite support. -/
theorem common_derivatives_iff (hz : z ∈ points) (hu : Hadamard u ρ)
    (hb : ∀ i, (Set.range (b i)).Finite) :
    AlgebraicIndependent PeriodComplex
      (fun p : ι × ℕ => iteratedDeriv p.2 (fun x => alphabetValue x u (b p.1)) z) ↔
    ∀ (I : Finset ι) (c : ι → PeriodComplex),
      (∀ᶠ n in atTop, ∑ i ∈ I, c i * b i n = 0) → ∀ i ∈ I, c i = 0 := by
  rw [derivatives_iff (fun _ => hz) (fun _ => hu) hb (fun _ => common_spacing hz hu _)]
  let v (i : ι) := alphabetValue z u (b i)
  constructor
  · intro h I c hc
    let a : PeriodComplex := ⟨_,(common_affine hz hu hb I c).mpr hc⟩
    let d (i : Option ι) := i.elim (-a) c
    have he : ∑ i ∈ I.insertNone, d i • i.elim (1 : ℂ) v = 0 := by
      rw [Finset.sum_insertNone]
      change (-a) • (1 : ℂ) + ∑ i ∈ I, c i • v i = 0
      rw [neg_smul,neg_add_eq_zero,Algebra.smul_def,mul_one]
      rfl
    intro i hi
    exact linearIndependent_iff'.mp h I.insertNone d he (some i) (by simpa)
  · intro h
    have hh (I : Finset ι) (c : ι → PeriodComplex)
        (he : ∑ i ∈ I, c i • v i ∈ PeriodComplex) : ∀ i ∈ I, c i = 0 :=
      h I c ((common_affine hz hu hb I c).mp he)
    apply linearIndependent_option.mpr
    change LinearIndependent PeriodComplex v ∧ (1 : ℂ) ∉ Submodule.span PeriodComplex (Set.range v)
    constructor
    · exact linearIndependent_iff'.mpr fun I c he => hh I c (he.symm ▸ zero_mem _)
    · intro he
      obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp he
      change ∑ i ∈ c.support, c i • v i = 1 at hc
      have hh' := hh c.support c (hc.symm ▸ one_mem _)
      have hz' : ∑ i ∈ c.support, c i • v i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hh' i hi,zero_smul]
      exact one_ne_zero (hc.symm.trans hz')

end TruthMines.LacunarySeries.Resonance
