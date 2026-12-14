module

public import TruthMines.DigitFields.Raw

/-!
# The field of quotients of digit tables

The generators include all real numbers of linear digit complexity
in the chosen base, rational sequences of sublinear height, and the
power sequences that will normalize the growth of a small element.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitFields

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence LowComplexityNumbers MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open MahlerPeriods.Digits BetaExpansions

variable [Sampling] {x : Limit} {a K : ℕ}

theorem Raw.digits {z : ℝ} (ha : 1 < a) (hz : LinearBound a z K) : Raw a (real z) := by
  have ha' : (1:ℚ) < a := by exact_mod_cast ha
  have hh (k : ℕ) (hk : 0 < k) : (a:ℚ)⁻¹ ^ k ≠ 1 :=
    (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ ha') hk.ne').ne
  obtain ⟨A,iA,B,hB,h⟩ := uniform_prefixes (by positivity) hh
    (fun d => (d:ℚ)/a) (finite_digits ha z) (K*4)
  refine ⟨A,iA,B,hB,?_⟩
  intro τ D f r
  obtain ⟨s,hs,⟨j,hj⟩,hp⟩ := h (fun _ => digit a z) (fun _ _ => Set.mem_range_self _)
    (word_bound hz)
  obtain ⟨L,hL⟩ := exists_nat_gt (-r/log a)
  obtain ⟨t,ht,m,hm⟩ := hp L
  let V := shiftedBy (powers (a:ℚ)⁻¹) s
  have ho : 1 ∈ V := by simpa [hj] using mem_shiftedBy s j (powers (a:ℚ)⁻¹).one_mem
  let q := (pref a z 0 : ℚ) • (1 : ℕ → ℚ) + t
  have hq : q ∈ V := V.add_mem (V.smul_mem _ ho) ht
  have hmq := (suffix_written (p := 2) ha (Stock.moderate hs hB) hq).1
  refine ⟨s,q,hs,hmq,hq,?_⟩
  rw [f.hom_real,value_def hmq,real,RingHom.comp_apply,← map_sub]
  refine ⟨_,-(L*log a),rfl,by linarith only [(div_lt_iff₀ (log_base ha)).mp hL],?_⟩
  filter_upwards [hm] with n hn
  change ‖z - (q n : ℝ)‖ ≤ _
  have he : t n = fractional a z (m n) := hn.2.2
  rw [norm_sub_rev]
  simp only [q,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,he,
    Rat.cast_add,Rat.cast_intCast]
  exact fractional_error ha z hn.1

theorem Raw.zero : Raw a 0 := by simpa using Raw.rat (a := a) 0
theorem Raw.one : Raw a 1 := by simpa using Raw.rat (a := a) 1

def fractions (a : ℕ) : IntermediateField ℚ Limit where
  carrier := {x | ∃ d : Limit, Raw a d ∧ d ≠ 0 ∧ Raw a (d*x)}
  zero_mem' := ⟨1,Raw.one,one_ne_zero,by rw [mul_zero]; exact Raw.zero⟩
  one_mem' := ⟨1,Raw.one,one_ne_zero,by rw [mul_one]; exact Raw.one⟩
  add_mem' := by
    rintro x y ⟨d,hd,hd',hx⟩ ⟨e,he,he',hy⟩
    refine ⟨d*e,hd.mul he,mul_ne_zero hd' he',?_⟩
    rw [show d*e*(x+y) = (d*x)*e+d*(e*y) by ring]
    exact (hx.mul he).add (hd.mul hy)
  mul_mem' := by
    rintro x y ⟨d,hd,hd',hx⟩ ⟨e,he,he',hy⟩
    exact ⟨d*e,hd.mul he,mul_ne_zero hd' he',by rw [mul_mul_mul_comm]; exact hx.mul hy⟩
  inv_mem' := by
    rintro x ⟨d,hd,hd',hx⟩
    obtain rfl|hn := eq_or_ne x 0
    · exact ⟨1,Raw.one,one_ne_zero,by rw [inv_zero,mul_zero]; exact Raw.zero⟩
    exact ⟨d*x,hx,mul_ne_zero hd' hn,by rw [mul_inv_cancel_right₀ hn]; exact hd⟩
  algebraMap_mem' q := ⟨1,Raw.one,one_ne_zero,by rw [one_mul,eq_ratCast]; exact Raw.rat q⟩

theorem Raw.mem (h : Raw a x) : x ∈ fractions a :=
  ⟨1,Raw.one,one_ne_zero,by rw [one_mul]; exact h⟩

end TruthMines.DigitFields
