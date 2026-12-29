module

public import TruthMines.Results.ZetaMultiplicity.ProbeProduct
public import TruthMines.Results.ZetaMultiplicity.RiemannVonMangoldt
import Mathlib.Tactic.Linarith

/-! # Local zero counts from the logarithmic derivative of the completed zeta function -/

@[expose] public noncomputable section

open Complex Filter Metric Set
open scoped Topology Classical

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K] {N : ℕ} {s : ℂ}

/-- Integrate a test function against the divisor inside the product disk. -/
def tested (m : ℂ → ℤ) (R : ℝ) (u : ℂ → ℝ) : ℝ :=
  ∑ᶠ z, if ‖-1 - z‖ ≤ 2 * R then (m z : ℝ) * u z else 0

def diskZeros (R : ℝ) := (mult_finite K (2 * R)).toFinset

theorem mem_diskZeros (R : ℝ) (z : ℂ) :
    z ∈ diskZeros K R ↔ ‖-1 - z‖ ≤ 2 * R ∧ multiplicity K z ≠ 0 :=
  Set.Finite.mem_toFinset _

theorem tested_sum (m : ℂ → ℤ) (R : ℝ) (u : ℂ → ℝ) {S : Finset ℂ}
    (h : ∀ z, ‖-1 - z‖ ≤ 2 * R → m z ≠ 0 → z ∈ S) :
    tested m R u = ∑ z ∈ S, if ‖-1 - z‖ ≤ 2 * R then (m z : ℝ) * u z else 0 := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro z hz
  change (if ‖-1 - z‖ ≤ 2 * R then (m z : ℝ) * u z else 0) ≠ 0 at hz
  by_cases hx : ‖-1 - z‖ ≤ 2 * R
  · exact h z hx (by intro hm; simp [hm] at hz)
  · exact (hz (ite_eq_right hx)).elim

theorem zeta_tested (R : ℝ) (u : ℂ → ℝ) :
    tested (multiplicity K) R u = ∑ z ∈ diskZeros K R, (multiplicity K z : ℝ) * u z := by
  rw [tested_sum _ _ _ (S := diskZeros K R) (fun z hz hm => (mem_diskZeros K R z).mpr ⟨hz, hm⟩)]
  exact Finset.sum_congr rfl fun z hz => ite_eq_left ((mem_diskZeros K R z).mp hz).1

private lemma centered_probe {c : ℝ} (N : ℕ) (hs : 1 < s.re) :
    probe N s (centeredZeta K) c = probe N s poleFactor c + probe N s (completedZeta K) c := by
  have hp (z) (hz : z ∈ sites s) : z.re ≠ 0 ∧ z.re ≠ 1 := by
    rcases sites_outside hs hz with h | h <;> constructor <;> linarith
  have hn (z) (hz : z ∈ sites s) : z ≠ 0 ∧ z ≠ 1 := by
    constructor <;> rintro rfl <;> simpa using hp _ hz
  have he : ∀ z ∈ sites s, centeredZeta K =ᶠ[𝓝 z] poleFactor * completedZeta K := by
    intro z hz
    filter_upwards [eventually_ne_nhds (hn z hz).1, eventually_ne_nhds (hn z hz).2] with t ht hu
    exact centered_eq K ht hu
  rw [probe_congr N he]
  exact probe_mul N (fun z hz => ⟨poleFactor_analytic z, poleFactor_ne (hp z hz).1 (hp z hz).2⟩)
    fun z hz => ⟨completed_analytic K (hn z hz).1 (hn z hz).2,
      (sites_outside hs hz).elim (completed_left_ne K) (completed_right_ne K)⟩

private def correction (z : ℂ) : ℝ :=
  |(multiplicity K z : ℝ) - (vanish (completedZeta K) z : ℝ)|

/-- Two-sided estimate with a uniform pole allowance. The product radius
may depend on all the other parameters. In particular we may take finitely
many estimates on the very same disk, including ones for different fields. -/
theorem tested_probe :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ c : ℝ, |c| ≤ 100 →
      ∀ s : ℂ, 1 < s.re → 2 ≤ |s.im| →
      ∀ᶠ R : ℝ in atTop,
        |tested (multiplicity K) R (fun z => kernel N s z c) - probe N s (completedZeta K) c| ≤ C * N := by
  let P : Finset ℂ := {0, 1}
  let D := ∑ z ∈ P, correction K z
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 + D * 500, by positivity, ?_⟩
  intro N hN c hu s hs ht
  filter_upwards [(centered_strip K).probe_estimate hN hu hs,
    poleFactor_strip.probe_estimate hN hu hs, eventually_ge_atTop (1 : ℝ)] with R hc hp hr
  let T := (centered_strip K).zeros R ∪ poleFactor_strip.zeros R ∪ (diskZeros K R ∪ P)
  have he : P ⊆ T := Finset.subset_union_right.trans Finset.subset_union_right
  have h (z) (hz : z ∈ T) : z ∈ closedBall (-1 : ℂ) (2 * R) ∧ (0 ≤ z.re ∧ z.re ≤ 1) := by
    rw [mem_closedBall, dist_comm, dist_eq_norm_sub]
    simp only [T, Finset.mem_union, (centered_strip K).mem_zeros, poleFactor_strip.mem_zeros,
      mem_diskZeros, P, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ((⟨hz, ha⟩ | ⟨hz, ha⟩) | ⟨hz, ha⟩ | rfl | rfl)
    · exact ⟨hz, (centered_strip K).strip _ ha⟩
    · exact ⟨hz, poleFactor_strip.strip _ ha⟩
    · exact ⟨hz, (mult_strip K ha).1.le, (mult_strip K ha).2.le⟩
    · norm_num
      linarith
    · rw [show (-1 : ℂ) - 1 = -2 by ring, norm_neg, norm_ofNat]
      norm_num
      linarith
  specialize hc T (Finset.subset_union_left.trans Finset.subset_union_left) h
  specialize hp T (Finset.subset_union_right.trans Finset.subset_union_left) h
  simp only [centered_probe K N hs, vanish_centered, Int.cast_add, add_mul, Finset.sum_add_distrib] at hc
  have ha :
      |tested (multiplicity K) R (fun z => kernel N s z c) -
        ∑ z ∈ T, (vanish (completedZeta K) z : ℝ) * kernel N s z c| ≤ D * (500 * N) := by
    rw [tested_sum _ _ _ (S := T) (fun z hz hn =>
      Finset.mem_union_right _ (Finset.mem_union_left _ ((mem_diskZeros K R z).mpr ⟨hz,hn⟩)))]
    have hb (z) (hz : z ∈ T) : ‖-1 - z‖ ≤ 2 * R := by
      simpa only [mem_closedBall, dist_comm z, dist_eq_norm_sub] using (h z hz).1
    rw [Finset.sum_congr rfl (fun z hz => ite_eq_left (hb z hz)), ← Finset.sum_sub_distrib,
      ← Finset.sum_subset he (f := fun z => (multiplicity K z : ℝ) * kernel N s z c -
        (vanish (completedZeta K) z : ℝ) * kernel N s z c) (by
        intro z _ hz
        simp [P] at hz
        rw [mult_eq K _ hz.1 hz.2, sub_self])]
    unfold D
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun z hz => ?_)
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (kernel_pole N hu ht (by simpa [P] using hz)) (abs_nonneg _)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hc, abs_le.mp hp, abs_le.mp ha]

/-- Bound the zero mass of any short interval centered at the test height.
The constant is uniform in the degree of the kernel and the height. -/
theorem local_probe (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ, s.re = 3 / 2 → 2 ≤ |s.im| →
      ∀ S : Finset ℂ, (∀ z ∈ S, multiplicity K z ≠ 0 ∧ N * |s.im - z.im| ≤ 1 / 2) →
      (∑ z ∈ S, (multiplicity K z : ℝ)) * ((N : ℝ) ^ 2 / 4) ≤
        probe N s (completedZeta K) + C * N := by
  obtain ⟨C,hC,h⟩ := tested_probe K
  refine ⟨C,hC,?_⟩
  intro N hN s hs ht S hS
  have ev : ∀ᶠ R : ℝ in atTop, S ⊆ diskZeros K R := by
    apply (eventually_all_finset S).mpr
    intro z hz
    filter_upwards [eventually_ge_atTop (‖-1 - z‖ / 2)] with R hR
    exact (mem_diskZeros K R z).mpr ⟨by linarith, (hS z hz).1⟩
  obtain ⟨R, hb, hT⟩ := ((h N hN 100 (by norm_num) s (by linarith) ht).and ev).exists
  rw [zeta_tested] at hb
  rw [Finset.sum_mul]
  refine le_trans (b := ∑ z ∈ S, (multiplicity K z : ℝ) * kernel N s z) ?_ ?_
  · exact Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
      (kernel_near hs (line z (hS z hz).1) (hS z hz).2) (by exact_mod_cast multiplicity_nonneg K z)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hT ?_).trans ?_
  · intro z hz _
    exact mul_nonneg (by exact_mod_cast multiplicity_nonneg K z)
      (kernel_nonneg hN hs (line z ((mem_diskZeros K R z).mp hz).2))
  · linarith [(abs_le.mp hb).2]

end TruthMines.ZetaMultiplicity
