module

public import TruthMines.Results.LacunarySeries.Decay
public import TruthMines.Results.LacunarySeries.Profile
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Keeping the exponent factors and killing the tails

Take a residue field of the subexponential sequences modulo a maximal
ideal containing all exponentially small sequences. Constants embed,
diverging integer exponents give transcendental elements, and different
positive normalized limits remain different. This lets polynomial
interpolation detect the factors from differentiation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open Filter Real
open scoped Classical Topology

variable {s : Scale} {f g : ℕ → ℂ} {a b : ℝ}

namespace Scale

def slowAlgebra (s : Scale) : Subalgebra ℂ (ℕ → ℂ) where
  carrier := {f | Slow s f}
  algebraMap_mem' := slow_const s
  zero_mem' := slow_const s 0
  one_mem' := slow_const s 1
  add_mem' := Slow.add
  mul_mem' := Slow.mul

def fastIdeal (s : Scale) : Ideal s.slowAlgebra where
  carrier := {f | Fast s f.val}
  zero_mem' := fast_of_eventually_zero .rfl
  add_mem' := fun hf hg => Fast.add hf hg
  smul_mem' r f hf := by
    change Fast s (r.val * f.val)
    rw [mul_comm]
    exact Fast.mul hf r.property

theorem fastIdeal_proper (s : Scale) : s.fastIdeal ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one]
  rintro ⟨a, ha, he⟩
  have ht : Tendsto (fun _ => (1 : ℂ)) s.along (𝓝 0) := he.tendsto ha.le
  exact one_ne_zero (tendsto_const_nhds_iff.mp ht)

def maximal (s : Scale) : Ideal s.slowAlgebra :=
  (s.fastIdeal.exists_le_maximal s.fastIdeal_proper).choose

instance (s : Scale) : s.maximal.IsMaximal :=
  (s.fastIdeal.exists_le_maximal s.fastIdeal_proper).choose_spec.1

abbrev Residue (s : Scale) := s.slowAlgebra ⧸ s.maximal

instance (s : Scale) : Field s.Residue := Ideal.Quotient.field s.maximal

/-- Only used on subexponential sequences. -/
def red (s : Scale) (f : ℕ → ℂ) : s.Residue :=
  if h : Slow s f then Ideal.Quotient.mk s.maximal ⟨f,h⟩ else 0

theorem red_of_slow (hf : Slow s f) :
    s.red f = Ideal.Quotient.mk s.maximal ⟨f,hf⟩ := dite_eq_left hf

@[simp] theorem red_const (s : Scale) (z : ℂ) :
    s.red (fun _ => z) = algebraMap ℂ s.Residue z := by
  rw [red_of_slow (slow_const _ _)]
  exact Ideal.Quotient.mk_algebraMap ℂ s.maximal z

theorem red_add (hf : Slow s f) (hg : Slow s g) :
    s.red (f + g) = s.red f + s.red g := by
  rw [red_of_slow (hf.add hg), red_of_slow hf, red_of_slow hg, ← map_add]
  rfl

theorem red_sub (hf : Slow s f) (hg : Slow s g) :
    s.red (f - g) = s.red f - s.red g := by
  rw [red_of_slow (hf.sub hg), red_of_slow hf, red_of_slow hg, ← map_sub]
  rfl

theorem red_mul (hf : Slow s f) (hg : Slow s g) :
    s.red (f * g) = s.red f * s.red g := by
  rw [red_of_slow (hf.mul hg), red_of_slow hf, red_of_slow hg, ← map_mul]
  rfl

theorem red_pow (hf : Slow s f) (m : ℕ) : s.red (f ^ m) = (s.red f) ^ m := by
  rw [red_of_slow (hf.pow m), red_of_slow hf, ← map_pow]
  rfl

theorem red_fast (hf : Fast s f) : s.red f = 0 := by
  rw [red_of_slow hf.slow, Ideal.Quotient.eq_zero_iff_mem]
  exact (s.fastIdeal.exists_le_maximal s.fastIdeal_proper).choose_spec.2 hf

theorem red_limit {z : ℂ} (ha : 0 < a) (hf : Approximates s a f z) :
    Slow s f ∧ s.red f = algebraMap ℂ s.Residue z := by
  have h : Fast s (f - fun _ => z) := ⟨a,ha,hf⟩
  have h' : Slow s f := by simpa using h.slow.add (slow_const s z)
  have he := red_fast h
  rw [red_sub h' (slow_const _ _), red_const, sub_eq_zero] at he
  exact ⟨h', he⟩

theorem red_sum {ι : Type} (A : Finset ι) {x : ι → ℕ → ℂ} (hx : ∀ i, Slow s (x i)) :
    s.red (∑ i ∈ A, x i) = ∑ i ∈ A, s.red (x i) := by
  have hs : Slow s (∑ i ∈ A, x i) :=
    s.slowAlgebra.sum_mem fun i _ => hx i
  rw [red_of_slow hs]
  simp_rw [fun i => red_of_slow (hx i)]
  rw [← map_sum]
  congr 1
  exact Subtype.ext (by simp)

theorem red_ne_zero (hf : Slow s f) (h : ∀ᶠ n in s.along, 1 ≤ ‖f n‖) : s.red f ≠ 0 := by
  have hg : Slow s f⁻¹ := slow_of_bounded (C := 1) (by
    filter_upwards [h] with n hn
    rw [Pi.inv_apply, norm_inv]
    exact inv_le_one_of_one_le₀ hn)
  have he : f * f⁻¹ - 1 =ᶠ[s.along] 0 := by
    filter_upwards [h] with n hn
    have hn' := norm_pos_iff.mp (zero_lt_one.trans_le hn)
    simp [hn']
  have hz := red_fast (fast_of_eventually_zero he)
  change s.red (f * f⁻¹ - fun _ => 1) = 0 at hz
  rw [red_sub (hf.mul hg) (slow_const _ 1), red_mul hf hg] at hz
  change _ - s.red (fun _ => 1) = 0 at hz
  intro hzero
  simp [hzero] at hz

end Scale

variable {u : ℕ → ℕ} {r : ℝ}

theorem slow_exponent (hr : r ∈ profile u s) :
    Slow s (fun n => (exponent u s r n : ℂ)) := by
  intro a ha
  have ha' := neg_pos.mpr ha
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (s.grows.const_mul_atTop ha')
  have hm := (((normalized hr).div_const (-a)).mul h)
  rw [mul_zero] at hm
  refine decays_iff.mpr (hm.congr' ?_)
  filter_upwards [s.positive] with n ht
  simp only [Function.comp_apply, pow_one, neg_mul, neg_neg, Complex.norm_natCast]
  field_simp [ha.ne]

def residueExponent (u : ℕ → ℕ) (s : Scale) (r : ℝ) : s.Residue :=
  s.red (fun n => (exponent u s r n : ℂ))

theorem residueExponent_inj (u : ℕ → ℕ) (s : Scale) :
    Set.InjOn (residueExponent u s) (profile u s) := by
  intro x hx y hy he
  by_contra hne
  have hm := Scale.red_ne_zero ((slow_exponent hx).sub (slow_exponent hy))
  rw [Scale.red_sub (slow_exponent hx) (slow_exponent hy)] at hm
  apply hm _ (sub_eq_zero.mpr he)
  filter_upwards [indices_differ hx hy hne] with n hn
  have aux {a b : ℕ} (h : a < b) : 1 ≤ ‖(b : ℂ) - a‖ := by
    rw [← Nat.cast_sub h.le, Complex.norm_natCast, Nat.one_le_cast]
    exact Nat.sub_pos_of_lt h
  rw [Pi.sub_apply]
  rcases hn.lt_or_gt with h | h
  · rw [norm_sub_rev]
    exact aux h
  · exact aux h

theorem residueExponent_transcendental (hr : r ∈ profile u s) :
    Transcendental ℂ (residueExponent u s r) := by
  intro h
  have hm := mem_algebraicClosure_iff.mpr h
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ s.Residue),
    IntermediateField.mem_bot] at hm
  obtain ⟨z,hz⟩ := hm
  have hn := Scale.red_ne_zero ((slow_exponent hr).sub (slow_const s z))
  rw [Scale.red_sub (slow_exponent hr) (slow_const s z), Scale.red_const] at hn
  apply hn _ (sub_eq_zero.mpr hz.symm)
  filter_upwards [(exponent_grows hr).eventually (eventually_ge_atTop (1 + ‖z‖))] with n h'
  rw [Pi.sub_apply]
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [Complex.norm_natCast]
  exact le_sub_iff_add_le.mpr h'

end TruthMines.LacunarySeries
