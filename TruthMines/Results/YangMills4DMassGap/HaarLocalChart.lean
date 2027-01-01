/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.Statement
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Local chart estimates for normalized compact Haar measure

A cube chart quantitatively comparable to a left-invariant chord distance
provides both Haar small-ball estimates. The hypotheses specify the actual
chart, not a Haar-volume conclusion. This does not assert that an arbitrary
compact topological group already has such a finite-dimensional chart.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Finset Set

namespace TruthMines.Results.YangMills4DMassGap.HaarLocalChart

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- The closed unit cube in the coordinate supremum norm. -/
def cube (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- A grid on the closed cube. For the zero mesh there is just one point. -/
def grid (N d : ℕ) (a : Fin d → Fin (N+1)) : Fin d → ℝ :=
  fun i => (a i).val / (N : ℝ)

theorem grid_mem (N d : ℕ) (a : Fin d → Fin (N+1)) : grid N d a ∈ cube d := by
  intro i
  unfold grid
  by_cases hN : N = 0
  · simp [hN]
  · have hNr : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    refine ⟨by positivity, (div_le_one hNr).2 ?_⟩
    exact_mod_cast Nat.le_of_lt_succ (a i).isLt

theorem grid_separation {N d : ℕ} (hN : 0 < N) {a b : Fin d → Fin (N+1)}
    (hab : a ≠ b) : 1 / (N : ℝ) ≤ ‖grid N d a - grid N d b‖ := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! h
    exact hab (funext h)
  have hval : (a i).val ≠ (b i).val := fun h => hi (Fin.ext h)
  have hdiff : (1 : ℝ) ≤ |((a i).val : ℝ) - (b i).val| := by
    rcases lt_or_gt_of_ne hval with h | h
    · have h' : (((a i).val : ℝ)+1) ≤ (b i).val := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith : ((a i).val : ℝ) - (b i).val ≤ 0)]
      linarith
    · have h' : (((b i).val : ℝ)+1) ≤ (a i).val := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith : 0 ≤ ((a i).val : ℝ) - (b i).val)]
      linarith
  calc
    _ ≤ |((a i).val : ℝ) - (b i).val| / N := div_le_div_of_nonneg_right hdiff hNr.le
    _ = ‖(grid N d a - grid N d b) i‖ := by
      simp only [grid, Pi.sub_apply, Real.norm_eq_abs]
      rw [← sub_div, abs_div, abs_of_pos hNr]
    _ ≤ _ := norm_le_pi_norm _ i

/-- Every point of the closed cube has a grid point within one mesh step. -/
theorem exists_grid_near {N d : ℕ} (hN : 0 < N) (x : Fin d → ℝ) (hx : x ∈ cube d) :
    ∃ a : Fin d → Fin (N+1), ‖grid N d a - x‖ ≤ 1/(N : ℝ) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let a (i : Fin d) : Fin (N+1) := ⟨⌊(N : ℝ)*x i⌋₊, Nat.lt_succ_of_le
    (Nat.floor_le_of_le (by nlinarith [(hx i).2]))⟩
  refine ⟨a, (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1/(N:ℝ))).2 ?_⟩
  intro i
  have hn := Nat.floor_le (mul_nonneg hNr.le (hx i).1)
  have hlt := Nat.lt_floor_add_one ((N : ℝ)*x i)
  have hle : ((a i).val : ℝ)/N ≤ x i := (div_le_iff₀ hNr).2 (by simpa [a,mul_comm] using hn)
  have hbound : x i - ((a i).val : ℝ)/N ≤ 1/N := by
    apply (le_div_iff₀ hNr).2
    field_simp
    linarith [show (N : ℝ)*x i < ((a i).val : ℝ)+1 by exact hlt]
  simp only [Pi.sub_apply, grid, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

variable (len : G → ℝ)

/-- Left translates of the closed length ball. -/
def lengthBall (x : G) (r : ℝ) : Set G := {y | len (x⁻¹*y) ≤ r}

omit [CompactSpace G] [SecondCountableTopology G] in
theorem measurableSet_lengthBall (hcont : Continuous len) (x : G) (r : ℝ) :
    MeasurableSet (lengthBall len x r) :=
  (isClosed_le (hcont.comp (continuous_const.mul continuous_id)) continuous_const).measurableSet

omit [SecondCountableTopology G] in
theorem measureReal_lengthBall (x : G) (r : ℝ) :
    (groupHaar G).real (lengthBall len x r) = (groupHaar G).real (lengthBall len 1 r) := by
  let : Measure.IsMulLeftInvariant (groupHaar G) := by unfold groupHaar; infer_instance
  unfold Measure.real
  have heq : lengthBall len x r = (fun y => x⁻¹*y) ⁻¹' lengthBall len 1 r := by
    ext y
    simp [lengthBall]
  rw [heq, measure_preimage_mul]

omit [SecondCountableTopology G] in
/-- Quantitative two-sided bounds from an actual coordinate cube chart.
The lower estimate needs a nonempty open patch in the image, as is true of
a local manifold chart after shrinking the coordinate cube. -/
theorem exists_ball_power_bounds
    (hcont : Continuous len) (hinv : ∀ g, len g⁻¹ = len g)
    (htri : ∀ g h, len (g*h) ≤ len g + len h)
    (d : ℕ) (φ : (Fin d → ℝ) → G) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hchart : ∀ x ∈ cube d, ∀ y ∈ cube d,
      a*‖x-y‖ ≤ len ((φ x)⁻¹*φ y) ∧ len ((φ x)⁻¹*φ y) ≤ b*‖x-y‖)
    (hopen : ∃ O : Set G, IsOpen O ∧ O.Nonempty ∧ O ⊆ φ '' cube d) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ 1 ∧ 0 < B ∧
      (∀ r, 0 < r → r ≤ 1 → A*r^d ≤ (groupHaar G).real (lengthBall len 1 r)) ∧
      ∀ r, 0 < r → (groupHaar G).real (lengthBall len 1 r) ≤ B*r^d := by
  obtain ⟨O,hO,hnO,hsub⟩ := hopen
  let μ := groupHaar G
  let : Measure.IsOpenPosMeasure μ := by dsimp [μ,groupHaar]; infer_instance
  have hμO : 0 < μ.real O := by
    unfold Measure.real
    exact ENNReal.toReal_pos (hO.measure_ne_zero μ hnO) (measure_ne_top _ _)
  let A := min 1 (μ.real O/(b+2)^d)
  let B := (3/a)^d
  refine ⟨A,B,?_,min_le_left _ _,by positivity,?_,?_⟩
  · exact lt_min (by norm_num) (div_pos hμO (by positivity))
  · intro r hr hr1
    let N : ℕ := ⌊b/r⌋₊+1
    have hN : 0 < N := by simp [N]
    have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
    have hbr : b/r < (N : ℝ) := by simpa [N] using Nat.lt_floor_add_one (b/r)
    let S (u : Fin d → Fin (N+1)) := lengthBall len (φ (grid N d u)) r
    have hcover : O ⊆ ⋃ u, S u := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := hsub hy
      obtain ⟨u,hu⟩ := exists_grid_near hN x hx
      refine mem_iUnion.mpr ⟨u,?_⟩
      exact (hchart _ (grid_mem N d u) _ hx).2.trans
        ((mul_le_mul_of_nonneg_left hu hb.le).trans (by
          rw [mul_one_div, div_le_iff₀ hNr]
          exact (div_lt_iff₀ hr).mp hbr |>.le.trans_eq (mul_comm _ _)))
    have hcoverμ : μ.real O ≤ ((N+1 : ℕ) : ℝ)^d * μ.real (lengthBall len 1 r) := by
      calc
        _ ≤ μ.real (⋃ u,S u) := measureReal_mono hcover
        _ ≤ ∑ u, μ.real (S u) := measureReal_iUnion_fintype_le S
        _ = _ := by
          simp_rw [S, μ, measureReal_lengthBall len]
          simp [Fintype.card_pi]
    have hmesh : ((N+1 : ℕ) : ℝ)*r ≤ b+2 := by
      have hf := Nat.floor_le (div_nonneg hb.le hr.le)
      simp only [N, Nat.cast_add, Nat.cast_one]
      have hfr := (le_div_iff₀ hr).mp hf
      nlinarith
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ ((N+1:ℕ):ℝ)*r) hmesh d
    rw [mul_pow] at hpow
    have hres : μ.real O*r^d ≤ (b+2)^d * μ.real (lengthBall len 1 r) := by
      calc
        _ ≤ (((N+1:ℕ):ℝ)^d*μ.real (lengthBall len 1 r))*r^d :=
          mul_le_mul_of_nonneg_right hcoverμ (by positivity)
        _ = ((((N+1:ℕ):ℝ)^d)*r^d)*μ.real (lengthBall len 1 r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow measureReal_nonneg
    apply (mul_le_mul_of_nonneg_right (min_le_right 1 (μ.real O/(b+2)^d)) (by positivity)).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (b+2)^d)]
    simpa only [mul_comm] using hres
  · intro r hr
    let N : ℕ := ⌊a/(3*r)⌋₊
    let S (u : Fin d → Fin (N+1)) := lengthBall len (φ (grid N d u)) r
    have hpair : Pairwise (fun u v => Disjoint (S u) (S v)) := by
      intro u v huv
      by_cases hN : N=0
      · exact False.elim (huv (funext fun i => Fin.ext (by
          have hu := (u i).isLt
          have hv := (v i).isLt
          omega)))
      have hNr : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
      apply Set.disjoint_left.mpr
      intro y hy hz
      have hy' : len ((φ (grid N d u))⁻¹*y) ≤ r := hy
      have hz' : len ((φ (grid N d v))⁻¹*y) ≤ r := hz
      have hlen : len ((φ (grid N d u))⁻¹*φ (grid N d v)) ≤ 2*r := by
        have h := htri ((φ (grid N d u))⁻¹*y) ((φ (grid N d v))⁻¹*y)⁻¹
        rw [hinv] at h
        have he : ((φ (grid N d u))⁻¹*y)*((φ (grid N d v))⁻¹*y)⁻¹ =
            (φ (grid N d u))⁻¹*φ (grid N d v) := by group
        rw [he] at h
        linarith
      have hf := Nat.floor_le (div_nonneg ha.le (by positivity : 0 ≤ 3*r))
      have hscale : 3*r ≤ a/N := by
        apply (le_div_iff₀ hNr).2
        have h := (le_div_iff₀ (by positivity : 0 < 3*r)).mp hf
        change (N : ℝ)*(3*r) ≤ a at h
        simpa only [mul_comm] using h
      have hsep := mul_le_mul_of_nonneg_left (grid_separation (Nat.pos_of_ne_zero hN) huv) ha.le
      have hch := (hchart _ (grid_mem N d u) _ (grid_mem N d v)).1
      rw [mul_one_div] at hsep
      linarith
    have hpack : ((N+1 : ℕ) : ℝ)^d*μ.real (lengthBall len 1 r) ≤ 1 := by
      calc
        _ = ∑ u, μ.real (S u) := by
          simp_rw [S, μ, measureReal_lengthBall len]
          simp [Fintype.card_pi]
        _ = μ.real (⋃ u,S u) := (measureReal_iUnion_fintype hpair
          (fun _ => measurableSet_lengthBall len hcont _ _)).symm
        _ ≤ μ.real univ := measureReal_mono (subset_univ _)
        _ = 1 := by simp [μ,Measure.real]
    have hmesh : a < ((N+1 : ℕ) : ℝ)*(3*r) := by
      have h := Nat.lt_floor_add_one (a/(3*r))
      exact (div_lt_iff₀ (by positivity : 0 < 3*r)).mp (by simpa [N] using h)
    have hpow : (a/(3*r))^d ≤ ((N+1:ℕ):ℝ)^d :=
      pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).2 hmesh.le) d
    have hm : (a/(3*r))^d*μ.real (lengthBall len 1 r) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hpow measureReal_nonneg).trans hpack
    have hd : 0 < (a/(3*r))^d := by positivity
    have hr' : μ.real (lengthBall len 1 r) ≤ 1/(a/(3*r))^d :=
      (le_div_iff₀ hd).2 (by rw [mul_comm]; exact hm)
    calc
      _ ≤ 1/(a/(3*r))^d := hr'
      _ = B*r^d := by dsimp [B]; rw [div_pow, one_div_div, mul_pow]; ring

end TruthMines.Results.YangMills4DMassGap.HaarLocalChart
