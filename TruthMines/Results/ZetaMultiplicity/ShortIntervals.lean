module

public import TruthMines.Results.ZetaMultiplicity.WindowBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Large orders in every high interval of length O(1 / log log t)

The field and the order threshold are fixed throughout. The coefficient
of a signed minorant determines how much longer the main test must be
than the tests in the tail bound.
-/

@[expose] public noncomputable section

open Finset Filter Real
open scoped Classical

namespace TruthMines.ZetaMultiplicity

private theorem window_calc {w B l k M x y s : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hM : 0 < M) (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s)
    (h₁ : 8*k*M ≤ y) (h₂ : 4*l*B + 1 ≤ w/4*k)
    (h₃ : w/4*(k*M)*x ≤ l * ((k*M)^2*s + 4*B*M*x)) :
    1/(k*l)*x/y ≤ s := by
  rw [div_le_iff₀ hy,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  have h₄ : k*M ≤ y := by nlinarith
  apply le_of_mul_le_mul_left _ hM
  have he := mul_le_mul_of_nonneg_right h₂ (mul_pos hM hx).le
  have hu := mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ M*s*k*l)
  linarith only [he,hu,h₃]

variable (K : Type) [Field K] [NumberField K]

/-- At each sufficiently large height t, a finite set of zeros of
order at least n carries mass at least c log t / log log t within
distance A / log log t of t. -/
def ShortIntervals (n : ℕ) : Prop :=
  ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∃ S : Finset ℂ,
    (∀ z ∈ S, |z.im-t| ≤ A / log (log t) ∧ z.re = 1/2 ∧ zeta K z = 0 ∧
      ((n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (zeta K) z) ∧
    c * log t / log (log t) ≤ ∑ z ∈ S, (multiplicity K z : ℝ)

theorem short_intervals (line : OnLine) {n : ℕ} (h : 0 < certifiedDensity K n) :
    ShortIntervals K n := by
  obtain ⟨m,w,l,hm,hl,hw,hle⟩ := certified_positive K n h
  obtain ⟨B,hB,hp⟩ := prefix_bound K (line K)
  obtain ⟨k,hk⟩ := exists_nat_gt ((4*l*B+1)/(w/4))
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk₀ : 0 < k := by exact_mod_cast hk'
  have hu : 4*l*B+1 ≤ w/4*k := by
    rw [mul_comm (w/4)]
    exact ((div_lt_iff₀ (by positivity)).mp hk).le
  refine ⟨64*k,1/((k:ℝ)*l),by positivity,by positivity,?_⟩
  filter_upwards [width_bounds hk₀, hp k hk₀, hm.focus_lower line (slow_main hk₀) hw,
    eventually_gt_atTop (1:ℝ)] with t ht ht₁ ht₂ ht₃
  obtain ⟨R,hR₁,hR₂⟩ := (ht₁.and ht₂).exists
  let M := widthIndex k t
  let N := mainIndex k t
  let S := focusedZeros K R t M n
  have hp : (0:ℝ) < M := by exact_mod_cast ht.2.1
  refine ⟨S,?_,?_⟩
  · intro z hz
    obtain ⟨hz',hn,hg⟩ := mem_filter.mp hz
    have hm := ((mem_diskZeros K R z).mp hz').2
    have hl := line K z hm
    have he : multiplicity K z = zetaOrder K z := by
      rw [multiplicity, ite_eq_left (mult_strip K hm)]
    have hn' : z ≠ 1 := by rintro rfl; norm_num at hl
    refine ⟨?_,hl,by_contra (fun he' => ?_),?_⟩
    · rw [abs_sub_comm,le_div_iff₀ ht.1]
      have h₁ := mul_le_mul_of_nonneg_left ht.2.2.2 (abs_nonneg (t-z.im))
      have h₂ := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 16*(k:ℝ))
      unfold M at *
      linarith only [h₁,h₂]
    · exact hm (he.trans ((order_zero_iff K hn').mpr he'))
    rw [zeta_order, WithTop.coe_le_coe, ← he]
    exact hn
  have hs : (0:ℝ) ≤ ∑ z ∈ S, (multiplicity K z : ℝ) :=
    sum_nonneg fun z _ => by exact_mod_cast multiplicity_nonneg K z
  have hh := hR₂.trans ((tested_minorant K hm hle (focus_nonneg N t)).trans
    (mul_le_mul_of_nonneg_left (outside_bound K ht.2.1 N (n := n) hR₁) (Nat.cast_nonneg _)))
  refine window_calc (by positivity) hk' hp (log_pos ht₃) ht.1 hs ht.2.2.1 hu ?_
  simpa only [N,mainIndex,M,S,Nat.cast_mul] using hh

end TruthMines.ZetaMultiplicity
