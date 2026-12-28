module

public import TruthMines.Results.ZetaMultiplicity.ProbeZeta
public import TruthMines.Results.ZetaMultiplicity.GammaShift
public import TruthMines.Results.ZetaMultiplicity.EulerBound
import Mathlib.Tactic.Linarith

/-! # Reduction of the local counting bound to a Dirichlet series -/

@[expose] public noncomputable section

open Complex Filter
open scoped Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K] {s : ℂ}

private lemma completed_clear (hs : 1 < s.re) : Clear (completedZeta K) s := by
  refine ⟨completed_analytic K ?_ ?_, completed_right_ne K hs⟩ <;> rintro rfl <;> norm_num at hs

private lemma shift_clear {f : ℂ → ℂ} (h : Clear f (s+2)) :
    Clear (fun z => f (z+2)) s :=
  ⟨h.analytic.comp (f := fun z => z+2) (analyticAt_id.add analyticAt_const), h.ne⟩

theorem completed_increment {c : ℂ} {a b : ℕ} (hc : c ≠ 0)
    (ha : ∀ s : ℂ, 0 < s.re → arch K (s + 2) = arch K s * multiplier c a b s)
    (hs : 1 < s.re) (N : ℕ) :
    Real.log ‖completedZeta K (s + 2)‖ - Real.log ‖completedZeta K s‖ =
      Real.log ‖multiplier c a b s‖ + (Real.log ‖zeta K (s+2)‖ - Real.log ‖zeta K s‖) ∧
    triangle N (completedZeta K) s - triangle N (completedZeta K) (s+2) =
      triangle N (zeta K) s - triangle N (zeta K) (s+2) - triangle N (multiplier c a b) s := by
  have hp := zero_lt_one.trans hs
  have ht : 1 < (s+2).re := by norm_num; linarith
  have h₁ := completed_clear K hs
  have h₂ := completed_clear K ht
  have h₃ := zeta_clear K hs
  have h₄ := zeta_clear K ht
  have h₅ := multiplier_clear hc a b hp
  have he : (fun z => completedZeta K (z+2)) * zeta K =ᶠ[𝓝 s]
      completedZeta K * (fun z => zeta K (z+2)) * multiplier c a b := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hp)] with z hz
    have hz' : 0 < (z+2).re := by norm_num; linarith
    simp only [Pi.mul_apply, completed_eq K hz', completed_eq K hz, ha z hz, zeta]
    ring
  constructor
  · have hh := congrArg (fun z : ℂ => Real.log ‖z‖) he.eq_of_nhds
    simp only [Pi.mul_apply, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h₂.ne)
      (norm_ne_zero_iff.mpr h₃.ne), Real.log_mul
      (mul_ne_zero (norm_ne_zero_iff.mpr h₁.ne) (norm_ne_zero_iff.mpr h₄.ne))
      (norm_ne_zero_iff.mpr h₅.ne), Real.log_mul (norm_ne_zero_iff.mpr h₁.ne)
      (norm_ne_zero_iff.mpr h₄.ne)] at hh
    linarith
  · have hh := triangle_congr N he
    rw [triangle_mul N (shift_clear h₂) h₃, triangle_mul N (h₁.mul (shift_clear h₄)) h₅,
      triangle_mul N h₁ (shift_clear h₄), triangle_shift, triangle_shift] at hh
    linarith

def jetDifference (N : ℕ) (s : ℂ) : ℝ :=
  triangle N (zeta K) s - triangle N (zeta K) (s+2)

private lemma probe_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (s : ℂ), s.re = 3 / 2 → 2 ≤ |s.im| →
      probe N s (completedZeta K) ≤ C * N * (1 + Real.log (|s.im| + 3)) + |jetDifference K N s| := by
  obtain ⟨c, a, b, hc, _, ha⟩ := shift_arch K
  obtain ⟨D, hd⟩ := zeta_increment K
  let d := a + (b : ℝ)
  let A := Real.log ‖c‖ + D + 2 * (Real.log ‖completedZeta K (-2)‖ - Real.log ‖completedZeta K (-1)‖)
  have dp : 0 ≤ d := by unfold d; positivity
  refine ⟨100 * |A| + 101 * d, by positivity, ?_⟩
  intro N s hs ht
  obtain ⟨he, hu⟩ := completed_increment K hc ha (by linarith : 1 < s.re) N
  let L := Real.log (|s.im| + 3)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [abs_nonneg s.im])
  have hl : rise (fun z => Real.log ‖completedZeta K z‖) s ≤ |A| + d * L := by
    apply le_trans _ (add_le_add_left (le_abs_self A) _)
    rw [rise, he]
    unfold A d L
    linarith [hd s hs, multiplier_log hc a b hs]
  have hm : -(d * N) ≤ triangle N (multiplier c a b) s :=
    (abs_le.mp (multiplier_triangle hc a b N (by linarith : 0 < s.re) ht)).1
  have hn := (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
  rw [probe, hu, jetDifference]
  have hv := le_abs_self (triangle N (zeta K) s - triangle N (zeta K) (s+2))
  change _ ≤ (100 * |A| + 101 * d) * N * (1 + L) + _
  linarith [mul_le_mul_of_nonneg_left hl hn, mul_nonneg dp hn, mul_nonneg (mul_nonneg dp hn) hL,
    mul_nonneg (mul_nonneg (abs_nonneg A) hn) hL]

/-- At height `t` the zeroth order term costs at most a constant times
`N log (3 + |t|)`. Only a finite Taylor sum on the Euler-product side remains. -/
theorem local_jet (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ, s.re = 3 / 2 → 2 ≤ |s.im| →
      ∀ S : Finset ℂ, (∀ z ∈ S, multiplicity K z ≠ 0 ∧ N * |s.im - z.im| ≤ 1 / 2) →
      (∑ z ∈ S, (multiplicity K z : ℝ)) * ((N : ℝ) ^ 2 / 4) ≤
        C * N * (1 + Real.log (|s.im| + 3)) + |jetDifference K N s| := by
  obtain ⟨C, hC, h₁⟩ := local_probe K line
  obtain ⟨D, hD, h₂⟩ := probe_upper K
  refine ⟨C+D, by positivity, ?_⟩
  intro N hN s hs ht S hS
  have hp : 0 ≤ Real.log (|s.im| + 3) := Real.log_nonneg (by linarith)
  apply (h₁ N hN s hs ht S hS).trans
  linarith [h₂ N s hs ht, mul_nonneg (mul_nonneg hC (Nat.cast_nonneg N : 0 ≤ (N : ℝ))) hp]

end TruthMines.ZetaMultiplicity
