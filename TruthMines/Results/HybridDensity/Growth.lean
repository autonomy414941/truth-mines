module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.HybridDensity.Reflection
import Mathlib.Analysis.PSeries

/-!
# A uniform strip estimate near the edge

Apply the fixed strip principle after translating the ordinate of interest
to height zero and the left edge to real part minus one. This preserves
the real conductor exponent without rounding it to an integer.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im height_add)

open HybridDensity Complex
open scoped ComplexConjugate

variable {d : ℕ} {F : Family d} {ξ : ℝ}

theorem right_bound (hf : F.Admissible) (hξ : 0 < ξ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ F.twists, ∀ s : ℂ, 1 + ξ ≤ s.re → ‖F.L x s‖ ≤ A := by
  let u := fun n : ℕ => (‖F.a n‖ ^ 2 + 1) / (n:ℝ)^(1+ξ)
  have hu : Summable u := by
    simpa only [u,add_div] using
      (hf.second ξ hξ).add (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1+ξ))
  refine ⟨max 1 (∑' n, u n), le_max_left _ _,fun x hx s hs => ?_⟩
  rw [← (hf.series x hx s (by linarith)).LSeries_eq]
  refine le_trans ?_ (le_max_right _ _)
  refine tsum_of_norm_bounded hu.hasSum (fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [u,Real.zero_rpow (by positivity : 1+ξ ≠ 0)]
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have ht : 0 < (n:ℝ) := by linarith
  rw [LSeries.norm_term_eq,ite_eq_right hn,norm_mul]
  unfold u
  refine div_le_div₀ (by positivity) ?_ (by positivity) (Real.rpow_le_rpow_of_exponent_le hn1 hs)
  exact (mul_le_of_le_one_right (norm_nonneg _) (x.χ.norm_le_one _)).trans
    (by nlinarith [sq_nonneg (‖F.a n‖ - 1)])

private theorem translated_order (hf : F.Admissible) {x : Twist} (hx : x ∈ F.twists) (c : ℂ) :
    ∃ (b : ℝ) (m : ℕ), 0 < b ∧
      ∀ z : ℂ, ‖F.L x (z+c)‖ ≤ Real.exp (b * (1 + ‖z‖)^m) := by
  obtain ⟨b,m,hb,hf'⟩ := hf.finiteOrder x hx
  refine ⟨b * (1 + ‖c‖)^m,m,by positivity,fun z => (hf' _).trans ?_⟩
  rw [mul_assoc,← mul_pow]
  have he : 1 + ‖z+c‖ ≤ (1 + ‖c‖) * (1 + ‖z‖) := by
    nlinarith [norm_add_le z c, mul_nonneg (norm_nonneg c) (norm_nonneg z)]
  gcongr

def power (d : ℕ) (ξ : ℝ) := (d:ℝ) * (1/2 + ξ)

theorem power_nonneg (d : ℕ) (hξ : 0 < ξ) : 0 ≤ power d ξ := by
  unfold power
  positivity

theorem power_le (d : ℕ) (hξ' : ξ ≤ 1/4) : power d ξ ≤ ((2*d:ℕ):ℝ) := by
  unfold power
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

def growth (F : Family d) (ξ C : ℝ) : Prop :=
  ∀ x ∈ F.twists, ∀ s : ℂ, -ξ ≤ s.re → s.re ≤ 4 →
    ‖F.L x s‖ ≤ C * ((x.q:ℝ) * (1 + |s.im|)) ^ power d ξ

theorem growth_bound (hf : F.Admissible) (hξ : 0 < ξ) (hξ' : ξ ≤ 1/4) :
    ∃ C : ℝ, 1 ≤ C ∧ growth F ξ C := by
  obtain ⟨A,hA,hr⟩ := right_bound hf hξ
  obtain ⟨R,hR,hf'⟩ := hf.reflection_bound (by norm_num : (1:ℝ)/2 < 3/4) le_rfl
  have hA0 : 0 < A := by linarith
  have hR0 : 0 < R := by linarith
  have hRA := one_le_mul_of_one_le_of_one_le hR hA
  have he := power_nonneg d hξ
  refine ⟨R * A * 12^(2*d),one_le_mul_of_one_le_of_one_le hRA (one_le_pow₀ (by norm_num)),?_⟩
  intro x hx s hs hs'
  let c := line (1-ξ) s.im
  let H := (x.q:ℝ) * (1 + |s.im|)
  have hH : 1 ≤ H := twist_height_ge_one x s.im
  have hH0 : 0 < H := by linarith
  let B := R * A * H ^ power d ξ
  have hB : 0 < B := by unfold B; positivity
  have hB' : A ≤ B := (le_mul_of_one_le_left hA0.le hR).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hH he))
  have hedge (z : ℂ) (hz : z.re = -1 ∨ z.re = 4) :
      ‖F.L x (z+c)‖ ≤ B * (1 + |z.im|)^(2*d) := by
    have hcr : (z+c).re = z.re + (1-ξ) := by simp [c]
    rcases hz with hl | hu
    · have hw : (z+c).re = -ξ := by linarith
      have ht := hf' x hx (z+c) (by linarith) (by linarith)
      rw [hw,sub_neg_eq_add] at ht
      have hq : (x.q:ℝ) * (1 + |(z+c).im|) ≤ H * (1 + |z.im|) := by
        rw [add_im,show c.im = s.im from line_im _ _,add_comm z.im]
        unfold H
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (height_add _ _) (by positivity)
      have hp := Real.rpow_le_rpow (by positivity) hq he
      rw [Real.mul_rpow hH0.le (by positivity)] at hp
      have hpow : (1 + |z.im|) ^ power d ξ ≤ (1 + |z.im|)^(2*d) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by simp) (power_le d hξ')
      have hu' := hr x hx (1-conj (z+c)) (by rw [sub_re,one_re,conj_re,hw]; linarith)
      refine ht.trans (le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (hp.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) hR0.le)
        hu' (norm_nonneg _) (by positivity)) ?_)
      unfold B
      exact le_of_eq (by ring)
    · exact (hr x hx _ (by linarith)).trans
        (hB'.trans (le_mul_of_one_le_right hB.le (one_le_pow₀ (by simp))))
  let z := line (s.re - (1-ξ)) 0
  have hz : z+c = s := by apply Complex.ext <;> simp [z,c]
  have hb := uniform_strip (F := fun z => F.L x (z+c))
    ((hf.differentiable_L hx).comp (differentiable_id.add_const c))
    (translated_order hf hx c) hB.le hedge (z := z)
    (by rw [show z.re = _ from line_re _ _]; linarith)
    (by rw [show z.re = _ from line_re _ _]; linarith)
  rw [hz,show z.im = 0 from line_im _ _,abs_zero,add_zero,one_pow,mul_one] at hb
  refine hb.trans (le_of_eq ?_)
  unfold B H
  ring

end TruthMines.Results.HybridDensity.LogFree
