module

public import TruthMines.Results.ZetaMultiplicity.AllMultiplicities
public import TruthMines.Results.ZetaMultiplicity.PoissonLimit
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Critical-Line Orders and Short Intervals

Local mass, window bounds, short intervals, Fourier truncation, mean-square energy, spaced selection, abundance, and `Split.frequent_constituent`.
-/

@[expose] public noncomputable section
/-!
## LocalMass
-/

section

/-! # The same signed order combination at global and local scales -/


open Finset Filter Real
open scoped Topology Classical

namespace TruthMines.ZetaMultiplicity

/-- Location input used for all fields in a linear combination. -/
def OnLine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (z : ℂ), multiplicity K z ≠ 0 → z.re = 1/2

namespace HasMass

variable {m a : ℂ → ℤ} {w v : ℝ} {N : ℝ → ℕ}

theorem disk_support (hm : HasMass m w) (R : ℝ) :
    ∃ S : Finset ℂ, ∀ z, ‖-1 - z‖ ≤ 2*R → m z ≠ 0 → z ∈ S := by
  obtain ⟨S,hS⟩ := hm.support (2*R)
  exact ⟨S,fun z hz => hS z ((height_le_radius z).trans hz)⟩

private theorem normalized_sub (hm : HasMass m w) (ha : HasMass a v)
    (N : ℝ → ℕ) (x : ℝ × ℝ) :
    normalized (fun z => m z - a z) N x = normalized m N x - normalized a N x := by
  obtain ⟨S,hS⟩ := hm.disk_support x.2
  obtain ⟨T,hT⟩ := ha.disk_support x.2
  have hs : ∀ z, ‖-1-z‖ ≤ 2*x.2 → m z ≠ 0 → z ∈ S ∪ T :=
    fun z hz hn => mem_union_left _ (hS z hz hn)
  have ht : ∀ z, ‖-1-z‖ ≤ 2*x.2 → a z ≠ 0 → z ∈ S ∪ T :=
    fun z hz hn => mem_union_right _ (hT z hz hn)
  have hu : ∀ z, ‖-1-z‖ ≤ 2*x.2 → m z - a z ≠ 0 → z ∈ S ∪ T := by
    intro z hz hn
    by_cases h : m z = 0
    · exact ht z hz (fun he => hn (by rw [h,he,sub_zero]))
    exact hs z hz h
  unfold normalized
  rw [tested_sum _ _ _ hs, tested_sum _ _ _ ht, tested_sum _ _ _ hu, ← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro z _
  split <;> simp [sub_mul]

private theorem normalized_mul (hm : HasMass m w) (k : ℕ) (N : ℝ → ℕ) (x : ℝ × ℝ) :
    normalized (fun z => (k : ℤ) * m z) N x = k * normalized m N x := by
  obtain ⟨S,hS⟩ := hm.disk_support x.2
  have ht : ∀ z, ‖-1-z‖ ≤ 2*x.2 → (k : ℤ) * m z ≠ 0 → z ∈ S :=
    fun z hz hn => hS z hz (right_ne_zero_of_mul hn)
  unfold normalized
  rw [tested_sum _ _ _ ht, tested_sum _ _ _ hS, ← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro z _
  split <;> simp [mul_assoc]

theorem local_limit (hm : HasMass m w) (line : OnLine) (hN : Slow N) :
    Tendsto (normalized m N) highDisks (𝓝 (w / 2)) := by
  induction hm with
  | zeta K => exact focus_limit K (line K) hN
  | zero =>
    have he : normalized (fun _ => 0) N = fun _ => 0 := by funext x; simp [normalized,tested]
    rw [he,zero_div]; exact tendsto_const_nhds
  | sub hm ha ih ia =>
    rw [sub_div]
    exact (ih.sub ia).congr fun x => (normalized_sub hm ha N x).symm
  | mul hm k ih =>
    rw [mul_div_assoc]
    exact (ih.const_mul (k:ℝ)).congr fun x => (normalized_mul hm k N x).symm
  | @of_mul m w k hk hm ih =>
    have hn : (k : ℝ) ≠ 0 := by positivity
    have hh := ih.const_mul (k:ℝ)⁻¹
    rw [← mul_div_assoc,inv_mul_cancel_left₀ hn] at hh
    refine hh.congr fun x => ?_
    rw [normalized_mul (.of_mul hk hm) k,inv_mul_cancel_left₀ hn]

theorem focus_lower (hm : HasMass m w) (line : OnLine) (hN : Slow N) (hw : 0 < w) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ R : ℝ in atTop,
      w/4 * N t * log t ≤ tested m R (focus (N t) t) := by
  have he := disks_iff.mp ((hm.local_limit line hN).eventually
    (lt_mem_nhds (show w/4 < w/2 by linarith)))
  filter_upwards [he,eventually_gt_atTop (1:ℝ),hN.grows.eventually (eventually_gt_atTop 0)]
    with t ht hl hn
  filter_upwards [ht] with R hR
  have hp := log_pos hl
  rw [mul_assoc]
  exact ((lt_div_iff₀ (by positivity : 0 < N t * log t)).mp hR).le

end HasMass

end TruthMines.ZetaMultiplicity

end

/-!
## Truncate
-/

section

/-! # A short Dirichlet polynomial for the local counting bound -/


open Finset Real Filter

namespace TruthMines.ZetaMultiplicity

/-- Only indices up to `exp (32 N)` are retained. -/
def cutoff (N : ℕ) : Finset ℕ := Icc 1 ⌊exp (32 * N)⌋₊

theorem mem_cutoff {N m : ℕ} : m ∈ cutoff N ↔ 0 < m ∧ (m : ℝ) ≤ exp (32 * N) := by
  rw [cutoff, mem_Icc, Nat.le_floor_iff (exp_pos _).le]
  rfl

theorem cutoff_size (N : ℕ) : ((cutoff N).card : ℝ) ≤ exp (32 * N) := by
  rw [cutoff, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le (exp_pos _).le

theorem cutoff_log {N m : ℕ} (hm : m ∈ cutoff N) : log m ≤ 32 * (N : ℝ) := by
  obtain ⟨hl, hu⟩ := mem_cutoff.mp hm
  exact (log_le_iff_le_exp (by positivity)).mpr hu

/-- Real coefficients evaluated on a vertical line. -/
def poly (S : Finset ℕ) (b : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ m ∈ S, (b m : ℂ) * phase (log m) t

variable (K : Type) [Field K] [NumberField K]

theorem truncate (N : ℕ) (t : ℝ) :
    |jetDifference K N (linePoint t)| ≤
      ‖poly (cutoff N) (sampleCoeff K N) t‖ + N * mass K (9 / 8) := by
  let f (m : ℕ) := sampleCoeff K N m * (phase (log m) t).re
  let g (m : ℕ) := if m ∈ cutoff N then f m else 0
  let P := poly (cutoff N) (sampleCoeff K N) t
  have hg : HasSum g P.re := by
    have h : HasSum g (∑ m ∈ cutoff N, g m) :=
      hasSum_sum_of_ne_finset_zero fun m hm => by simp [g, hm]
    convert h using 1
    unfold P poly
    rw [Complex.re_sum]
    exact sum_congr rfl fun m hm => by simp [g, hm, f]
  have he : ‖-jetDifference K N (linePoint t) - P.re‖ ≤ N * mass K (9 / 8) := by
    apply ((sample_sum K N t).sub hg).norm_le_of_bounded
      ((mass_sum K (show (1 : ℝ) < 9/8 by norm_num)).mul_left (N : ℝ))
    intro m
    by_cases hm : m ∈ cutoff N
    · simp only [g, hm, ↓reduceIte, f, sub_self, norm_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mangoldt_nonneg K m) (exp_pos _).le)
    simp only [g, hm, ↓reduceIte, sub_zero, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sampleCoeff_nonneg K)]
    refine (mul_le_of_le_one_right (sampleCoeff_nonneg K)
      ((Complex.abs_re_le_norm _).trans_eq (phase_norm _ _))).trans ?_
    by_cases h : m = 0
    · simp [h, sampleCoeff, mangoldt_zero]
    rw [mem_cutoff] at hm
    exact sampleCoeff_tail K ((log_exp _).symm.le.trans (log_le_log (exp_pos _)
      (le_of_not_ge fun h' => hm ⟨Nat.pos_of_ne_zero h, h'⟩)))
  rw [Real.norm_eq_abs] at he
  have hh := Complex.abs_re_le_norm P
  change _ ≤ ‖P‖ + _
  linarith [abs_neg (jetDifference K N (linePoint t)), abs_sub_abs_le_abs_sub
    (-jetDifference K N (linePoint t)) P.re]

private lemma coeff_sq {N m : ℕ} (hN : 0 < N) (hm : m ∈ cutoff N) :
    sampleCoeff K N m ^ 2 ≤
      (N : ℝ)^2 * (Module.finrank ℚ K * (32 * N : ℝ)) * exp 32 *
        (mangoldt K m * exp (-(1 + 1 / (N : ℝ)) * log m)) := by
  have h := mangoldt_nonneg K m
  have hlog := cutoff_log hm
  have hm' := (mangoldt_bound K m).trans
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
  have he : exp (-log m) ≤ exp 32 * exp (-(1 + 1/(N:ℝ)) * log m) := by
    rw [← exp_add, exp_le_exp]
    field_simp
    linarith
  calc
    _ ≤ ((N : ℝ) * mangoldt K m * exp (-(1/2) * log m))^2 :=
      pow_le_pow_left₀ (sampleCoeff_nonneg K) (sampleCoeff_le K) _
    _ = ((N:ℝ)^2 * mangoldt K m) * mangoldt K m * exp (-log m) := by
      rw [mul_pow, sq (exp _), ← exp_add, show -(1/2) * log m + -(1/2) * log m =
        -log m by ring]
      ring
    _ ≤ ((N:ℝ)^2 * mangoldt K m) * (Module.finrank ℚ K * (32*N:ℝ)) *
        (exp 32 * exp (-(1 + 1/(N:ℝ)) * log m)) := by gcongr
    _ = _ := by ring

/-- The factor `N^4` exactly cancels the square of the height of the kernel. -/
theorem sum_coeff_sq :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∑ m ∈ cutoff N, sampleCoeff K N m ^ 2 ≤ C * (N:ℝ)^4 := by
  refine ⟨64 * Module.finrank ℚ K * exp 32, by positivity, ?_⟩
  filter_upwards [mass_le K, eventually_gt_atTop 0] with N h hN
  have hm := mass_sum K (show (1:ℝ) < 1 + 1/N by simp; positivity)
  have he := (hm.summable.sum_le_tsum (cutoff N) fun m _ =>
    mul_nonneg (mangoldt_nonneg K m) (exp_pos _).le).trans (hm.tsum_eq.le.trans h)
  refine (sum_le_sum (fun m h' => coeff_sq K hN h')).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

end TruthMines.ZetaMultiplicity

end

/-!
## Frequencies
-/

section

/-! # Cancellation between different frequencies on an arithmetic progression

The step is chosen so that the exponential map is bi-Lipschitz on the
whole range of frequency differences after rescaling.
-/


open Finset Real

namespace TruthMines.ZetaMultiplicity

/-- Reciprocal of the mesh size. -/
def mesh (N : ℕ) : ℝ := 64 * N

/-- A grid starting at `-T`. -/
def grid (N : ℕ) (T : ℝ) (k : ℕ) : ℝ := -T + k / mesh N

theorem mesh_pos {N : ℕ} (hN : 0 < N) : 0 < mesh N := by unfold mesh; positivity

theorem mesh_le {N : ℕ} (hN : 0 < N) : 64 ≤ mesh N := by
  unfold mesh
  have h : (1:ℝ) ≤ N := by exact_mod_cast hN
  linarith

private lemma log_gap {m n : ℕ} {X : ℝ} (hm : 0 < m) (hmn : m < n) (hn : (n : ℝ) ≤ X) :
    1 ≤ X * (log n - log m) := by
  have hn' := hm.trans hmn
  have hle : (m:ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have he := log_le_sub_one_of_pos (show (0:ℝ) < m/n by positivity)
  rw [log_div (by positivity) (by positivity)] at he
  have hb : (1 : ℝ) / n ≤ log n - log m := by
    have hu : (m:ℝ)/n + 1/n ≤ 1 := by
      rw [← add_div, div_le_one (by positivity)]
      exact hle
    linarith
  exact ((div_le_iff₀' (by positivity : 0 < (n : ℝ))).mp hb).trans
    (mul_le_mul_of_nonneg_right hn (le_trans (by positivity) hb))

private lemma norm_lower {x : ℝ} (hx : |x| ≤ 1/2) :
    |x| ≤ 2 * ‖Complex.exp (↑x * Complex.I) - 1‖ := by
  let z := (x : ℂ) * Complex.I
  have he : ‖z‖ = |x| := by simp [z]
  have hu : ‖z‖ - ‖Complex.exp z - 1‖ ≤ ‖z‖^2 := by
    apply (norm_sub_norm_le z _).trans
    rw [norm_sub_rev]
    exact Complex.norm_exp_sub_one_sub_id_le (by rw [he]; linarith)
  change |x| ≤ 2 * ‖Complex.exp z - 1‖
  rw [he] at hu
  nlinarith [abs_nonneg x]

private lemma geometric {H X x : ℝ} (hH : 0 < H) (hX : 0 < X)
    (hu : |x| ≤ H/2) (hl : 1 ≤ X * |x|) (L : ℕ) :
    ‖∑ k ∈ range L, (phase x (1/H))^k‖ ≤ 4 * H * X := by
  let z := phase x (1/H)
  let a := ∑ k ∈ range L, z^k
  have hn := norm_lower (x := -x * (1/H)) (by
    rw [← div_eq_mul_one_div, abs_div, abs_neg, abs_of_pos hH, div_le_iff₀ hH]; linarith)
  change |-x * (1/H)| ≤ 2 * ‖z - 1‖ at hn
  rw [← div_eq_mul_one_div, abs_div, abs_neg, abs_of_pos hH, div_le_iff₀ hH] at hn
  have h1 := hl.trans (mul_le_mul_of_nonneg_left hn hX.le)
  have h2 : ‖a‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, show a * (z - 1) = _ from geom_sum_mul z L]
    exact (norm_sub_le _ _).trans (by simp [z, norm_pow]; norm_num)
  change ‖a‖ ≤ _
  calc
    ‖a‖ ≤ ‖a‖ * (X * (2 * ‖z - 1‖ * H)) := le_mul_of_one_le_right (norm_nonneg _) h1
    _ = 2 * H * X * (‖a‖ * ‖z - 1‖) := by ring
    _ ≤ 2 * H * X * 2 := by gcongr
    _ = _ := by ring

private lemma phase_grid (x : ℝ) (N : ℕ) (T : ℝ) (k : ℕ) :
    phase x (grid N T k) = phase x (-T) * (phase x (1 / mesh N)) ^ k := by
  rw [phase, phase, phase, ← Complex.exp_nat_mul, ← Complex.exp_add, grid]
  push_cast
  congr 1
  ring

theorem different_frequencies {N m n : ℕ} (hN : 0 < N) (hm : m ∈ cutoff N)
    (hn : n ∈ cutoff N) (hne : m ≠ n) (T : ℝ) (L : ℕ) :
    ‖∑ k ∈ range L, phase (log m - log n) (grid N T k)‖ ≤
      4 * mesh N * exp (32 * N) := by
  have hu : |log m - log n| ≤ mesh N / 2 := by
    unfold mesh
    rw [abs_le]
    constructor <;> linarith [cutoff_log hm, cutoff_log hn,
      log_natCast_nonneg m, log_natCast_nonneg n]
  have hl : 1 ≤ exp (32 * N) * |log m - log n| := by
    obtain ⟨hlm, hum⟩ := mem_cutoff.mp hm
    obtain ⟨hln, hun⟩ := mem_cutoff.mp hn
    rcases lt_or_gt_of_ne hne with h|h
    · rw [abs_sub_comm]
      exact (log_gap hlm h hun).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le)
    exact (log_gap hln h hum).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le)
  simp_rw [phase_grid]
  rw [← mul_sum, norm_mul, phase_norm, one_mul]
  exact geometric (mesh_pos hN) (exp_pos _) hu hl L

end TruthMines.ZetaMultiplicity

end

/-!
## Grid
-/

section

/-! # A sampling grid at the scale of the mean spacing -/


open Finset Real Filter

namespace TruthMines.ZetaMultiplicity

/-- The mesh is between `1 / log T` and `2 / log T`. -/
structure Resolution (N : ℕ) (T : ℝ) : Prop where
  pos : 0 < N
  three : 3 ≤ T
  lo : mesh N ≤ log T
  hi : log T ≤ 2 * mesh N

theorem resolutions (n : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∃ N : ℕ, n ≤ N ∧ Resolution N T := by
  filter_upwards [eventually_ge_atTop 3,
    tendsto_log_atTop.eventually (eventually_ge_atTop (64 * (n + 1 : ℝ)))] with T hT hn
  let N := ⌊log T / 64⌋₊
  have hp : (0 : ℝ) ≤ log T / 64 := by linarith
  have h : n+1 ≤ N := (Nat.le_floor_iff hp).mpr (by push_cast; linarith)
  have hl : (N : ℝ) ≤ log T / 64 := Nat.floor_le hp
  have hu : log T / 64 < N + 1 := Nat.lt_floor_add_one _
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact ⟨N, by omega, by omega, hT, by unfold mesh; linarith, by unfold mesh; linarith⟩

/-- Number of samples, counting the left endpoint. -/
def span (N : ℕ) (T : ℝ) : ℕ := ⌊2 * T * mesh N⌋₊ + 1

/-- Left endpoint index of the cell containing the ordinate `t`. -/
def cell (N : ℕ) (T t : ℝ) : ℕ := ⌊(t + T) * mesh N⌋₊

variable {N : ℕ} {T t u : ℝ}

theorem Resolution.mesh_one (h : Resolution N T) : 1 ≤ mesh N :=
  le_trans (by norm_num) (mesh_le h.pos)

theorem Resolution.span_le (h : Resolution N T) :
    (span N T : ℝ) ≤ 3 * T * mesh N := by
  have hp := mesh_pos h.pos
  have ht := h.three
  unfold span
  push_cast
  linarith [Nat.floor_le (show 0 ≤ 2*T*mesh N by positivity),
    mul_le_mul_of_nonneg_left h.mesh_one (show 0 ≤ T by linarith)]

theorem Resolution.cell_mem (h : Resolution N T) (ht : |t| ≤ T) :
    cell N T t ∈ range (span N T) := by
  rw [mem_range, span, cell, Nat.lt_succ_iff]
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp ht).2])
    (mesh_pos h.pos).le)

theorem Resolution.grid_le (h : Resolution N T) {k : ℕ} (hk : k ∈ range (span N T)) :
    |grid N T k| ≤ T := by
  rw [mem_range, span, Nat.lt_succ_iff] at hk
  have hp := mesh_pos h.pos
  have ht := h.three
  have hu := (Nat.le_floor_iff (by positivity : 0 ≤ 2*T*mesh N)).mp hk
  rw [grid, abs_le]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  linarith [(div_le_iff₀ hp).mpr hu]

theorem Resolution.cell_bounds (h : Resolution N T) (ht : |t| ≤ T) :
    (cell N T t : ℝ) ≤ (t+T) * mesh N ∧ (t+T) * mesh N < cell N T t + 1 :=
  ⟨Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp ht).1]) (mesh_pos h.pos).le),
    Nat.lt_floor_add_one _⟩

theorem Resolution.near (h : Resolution N T) (ht : |t| ≤ T) :
    N * |grid N T (cell N T t) - t| ≤ 1 / 2 ∧ |grid N T (cell N T t) - t| ≤ 1 := by
  obtain ⟨ha, hb⟩ := h.cell_bounds ht
  have hp := mesh_pos h.pos
  have he : |grid N T (cell N T t) - t| * mesh N ≤ 1 := by
    rw [← abs_of_pos hp, ← abs_mul, abs_le, grid]
    constructor <;> field_simp <;> linarith
  have h1 := mul_le_mul_of_nonneg_left h.mesh_one (abs_nonneg (grid N T (cell N T t) - t))
  constructor
  · unfold mesh at he
    linarith
  · linarith

theorem Resolution.away (h : Resolution N T) (ht : |t| ≤ T) (hl : 3 < |t|) :
    2 ≤ |grid N T (cell N T t)| := by
  linarith [(h.near ht).2, abs_abs_sub_abs_le_abs_sub (grid N T (cell N T t)) t,
    neg_le_abs (|grid N T (cell N T t)| - |t|)]

private lemma Resolution.gap (h : Resolution N T) (ht : |t| ≤ T) (hu : |u| ≤ T)
    (hc : cell N T t + 2 ≤ cell N T u) : 1 ≤ log T * |t-u| := by
  have h' : (cell N T t:ℝ) + 2 ≤ cell N T u := by exact_mod_cast hc
  have he : 1 ≤ mesh N * (u-t) := by
    linarith [(h.cell_bounds ht).2, (h.cell_bounds hu).1]
  rw [abs_sub_comm]
  exact he.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (mesh_pos h.pos).le).trans
    (mul_le_mul_of_nonneg_right h.lo (abs_nonneg _)))

theorem Resolution.separated (h : Resolution N T) (ht : |t| ≤ T) (hu : |u| ≤ T)
    (hne : cell N T t ≠ cell N T u) (hp : cell N T t % 2 = cell N T u % 2) :
    1 ≤ log T * |t-u| := by
  rcases lt_or_gt_of_ne hne with hh | hh
  · exact h.gap ht hu (by omega)
  rw [abs_sub_comm]
  exact h.gap hu ht (by omega)

end TruthMines.ZetaMultiplicity

end

/-!
## MeanSquare
-/

section

/-! # Mean square of the short Dirichlet polynomial on the grid -/


open Finset Real Filter
open scoped ComplexConjugate

namespace TruthMines.ZetaMultiplicity

private lemma phase_mul (x y t : ℝ) :
    phase x t * conj (phase y t) = phase (x - y) t := by
  rw [phase, phase, phase, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  push_cast
  congr 1
  ring

private lemma expand_poly (S : Finset ℕ) (b : ℕ → ℝ) (t : ℝ) :
    ‖poly S b t‖^2 = ∑ m ∈ S, ∑ n ∈ S,
      b m * b n * (phase (log m - log n) t).re := by
  have he := congrArg Complex.re (Complex.mul_conj' (poly S b t))
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at he
  rw [← he, poly, map_sum, sum_mul, Complex.re_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum, Complex.re_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.re_ofReal_mul, Complex.ofReal_mul, ← phase_mul]
  congr 1
  ring

variable {N : ℕ}

private lemma pair_le (b : ℕ → ℝ) (hN : 0 < N) (T : ℝ) (L m n : ℕ)
    (hm : m ∈ cutoff N) (hn : n ∈ cutoff N) :
    ∑ k ∈ range L, b m * b n * (phase (log m - log n) (grid N T k)).re ≤
      (if m = n then L * b m ^ 2 else 0) +
      (4 * mesh N * exp (32 * N)) * (b m ^ 2 + b n ^ 2) := by
  have h := mesh_pos hN
  by_cases hmn : m = n
  · subst n
    simp only [↓reduceIte, sub_self, phase, neg_zero, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, Complex.one_re, mul_one, sum_const, card_range, nsmul_eq_mul, ← sq]
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right hmn, zero_add, ← mul_sum, ← Complex.re_sum]
  have hb : |b m * b n| ≤ b m ^ 2 + b n ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (b m + b n), sq_nonneg (b m - b n)]
  apply (le_abs_self _).trans
  rw [abs_mul, mul_comm]
  exact mul_le_mul ((Complex.abs_re_le_norm _).trans
    (different_frequencies hN hm hn hmn T L)) hb (abs_nonneg _) (by positivity)

theorem mean_square (b : ℕ → ℝ) (hN : 0 < N) (T : ℝ) (L : ℕ) :
    ∑ k ∈ range L, ‖poly (cutoff N) b (grid N T k)‖ ^ 2 ≤
      (L + 8 * mesh N * exp (64 * N)) * (∑ m ∈ cutoff N, b m ^ 2) := by
  let S := cutoff N
  let B := 4 * mesh N * exp (32 * N)
  have he : ∀ m ∈ S,
      ∑ n ∈ S, ((if m = n then L * b m ^ 2 else 0) + B * (b m^2 + b n^2)) =
        L * b m ^ 2 + B * (S.card * b m ^ 2 + ∑ n ∈ S, b n ^ 2) := by
    intro m hm
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left hm, ← mul_sum, sum_add_distrib, sum_const,
      nsmul_eq_mul]
  simp_rw [expand_poly]
  rw [sum_comm]
  calc
    _ ≤ ∑ m ∈ S, ∑ n ∈ S,
          ((if m = n then L * b m ^ 2 else 0) + B * (b m^2 + b n^2)) := by
      refine sum_le_sum fun m hm => ?_
      rw [sum_comm]
      exact sum_le_sum fun n hn => pair_le b hN T L m n hm hn
    _ = (L + 2 * B * S.card) * (∑ m ∈ S, b m ^ 2) := by
      rw [sum_congr rfl he, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib,
        ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) (sum_nonneg fun _ _ => sq_nonneg _)
      have h := mesh_pos hN
      refine (mul_le_mul_of_nonneg_left (cutoff_size N) (by unfold B; positivity)).trans_eq ?_
      rw [show (64:ℝ) * N = 32 * N + 32 * N by ring, exp_add]
      unfold B
      ring

end TruthMines.ZetaMultiplicity

end

/-!
## Energy
-/

section

/-! # The sum of squares of the weighted counts in the cells

At the same resolution as the sampling grid, a cell with many zeros
forces an above-average value of a Dirichlet polynomial. This controls
concentration of both individual multiplicities and clusters of zeros.
-/


open Finset Real Filter
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {N : ℕ} {T : ℝ}

private lemma Resolution.log_le (h : Resolution N T) {t : ℝ} (ht : |t| ≤ T) :
    1 + log (|t| + 3) ≤ 130 * (N : ℝ) := by
  have ht' := h.three
  have he := log_le_log (show 0 < |t| + 3 by positivity)
    (show |t| + 3 ≤ 2 * T by linarith)
  rw [log_mul (by norm_num) (by linarith)] at he
  have hu := h.hi
  unfold mesh at hu
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast h.pos
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private lemma poly_mean (h : Resolution N T) {b : ℕ → ℝ} {C : ℝ}
    (hb : ∑ m ∈ cutoff N, b m ^ 2 ≤ C * (N : ℝ)^4) :
    ∑ k ∈ range (span N T), ‖poly (cutoff N) b (grid N T k)‖ ^ 2 ≤
      11 * T * mesh N * (C * (N:ℝ)^4) := by
  have ht := h.three
  have hp := mesh_pos h.pos
  have hc : exp (64 * N) ≤ T := (le_log_iff_exp_le (by linarith)).mp h.lo
  refine (mean_square b h.pos T _).trans (mul_le_mul ?_ hb (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity))
  linarith [h.span_le, mul_le_mul_of_nonneg_left hc hp.le]

private lemma square_scale {a b d n : ℝ} (ha : 0 ≤ a)
    (h : a * (n^2 / 4) ≤ d * n^2 + b) :
    a ^ 2 * n^4 ≤ 32 * d^2 * n^4 + 32 * b ^ 2 := by
  have he := pow_le_pow_left₀ (mul_nonneg ha (by positivity)) h 2
  nlinarith only [he, sq_nonneg (d*n^2 - b)]

private lemma pointwise_to_mean (h : Resolution N T) {b f : ℕ → ℝ} {C D : ℝ}
    (hb : ∑ m ∈ cutoff N, b m ^ 2 ≤ C * (N : ℝ)^4)
    (hf : ∀ k ∈ range (span N T), 0 ≤ f k ∧
      f k * ((N:ℝ)^2 / 4) ≤ D * (N:ℝ)^2 + ‖poly (cutoff N) b (grid N T k)‖) :
    ∑ k ∈ range (span N T), f k ^ 2 ≤ (96 * D^2 + 352 * C) * T * mesh N := by
  have hp : (0:ℝ) < N := by exact_mod_cast h.pos
  apply le_of_mul_le_mul_right _ (pow_pos hp 4)
  rw [sum_mul]
  have hs := sum_le_sum fun k hk => square_scale (hf k hk).1 (hf k hk).2
  apply hs.trans
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  have he := poly_mean h hb
  linarith only [he, mul_le_mul_of_nonneg_right h.span_le
    (by positivity : 0 ≤ D^2 * (N:ℝ)^4)]

variable (K : Type) [Field K] [NumberField K]

/-- Multiplicity in one grid cell. -/
def cellMass (N : ℕ) (T : ℝ) (S : Finset ℂ) (k : ℕ) : ℝ :=
  ∑ z ∈ S with cell N T z.im = k, (multiplicity K z : ℝ)

theorem cellMass_nonneg (S : Finset ℂ) (k : ℕ) :
    0 ≤ cellMass K N T S k :=
  sum_nonneg fun z _ => by exact_mod_cast multiplicity_nonneg K z

/-- A bound for the second moment in cells of length comparable to the
mean spacing. A set of zeros may be arbitrarily thinned before counting. -/
theorem cell_square (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, Resolution N T →
      ∀ S : Finset ℂ, (∀ z ∈ S, 3 < |z.im| ∧ |z.im| ≤ T ∧ multiplicity K z ≠ 0) →
      ∑ k ∈ range (span N T), cellMass K N T S k ^ 2 ≤ B * (T * log T) := by
  obtain ⟨C, hC, hcount⟩ := local_jet K line
  obtain ⟨A, hA, hs⟩ := sum_coeff_sq K
  let D := 130 * C + mass K (9 / 8)
  have hm := mass_nonneg K (show (1:ℝ) < 9/8 by norm_num)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨1 + (96 * D^2 + 352 * A), by positivity, ?_⟩
  filter_upwards [hs] with N hN
  intro T h S hS
  have ht := h.three
  have hp : (1 : ℝ) ≤ N := by exact_mod_cast h.pos
  apply le_trans (b := (96 * D^2 + 352 * A) * T * mesh N)
  · apply pointwise_to_mean h hN
    intro k hk
    refine ⟨cellMass_nonneg K S k, ?_⟩
    let U := S.filter fun z => cell N T z.im = k
    change (∑ z ∈ U, (multiplicity K z : ℝ)) * _ ≤ _
    by_cases hu : U.Nonempty
    · obtain ⟨z, hz⟩ := hu
      obtain ⟨hzs, he⟩ := mem_filter.mp hz
      have hw : 2 ≤ |grid N T k| := he ▸ h.away (hS z hzs).2.1 (hS z hzs).1
      have h₁ := hcount N h.pos (linePoint (grid N T k)) (linePoint_re _) (by simpa) U (by
        intro w hwu
        obtain ⟨hws, hew⟩ := mem_filter.mp hwu
        rw [linePoint_im, ← hew]
        exact ⟨(hS w hws).2.2, (h.near (hS w hws).2.1).1⟩)
      rw [linePoint_im] at h₁
      have h₂ := mul_le_mul_of_nonneg_left (h.log_le (h.grid_le hk))
        (show 0 ≤ C * N by positivity)
      have h₃ := truncate K N (grid N T k)
      unfold D
      linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_left
        (show (N:ℝ) ≤ (N:ℝ)^2 by nlinarith) hm]
    · rw [not_nonempty_iff_eq_empty.mp hu, sum_empty, zero_mul]
      positivity
  rw [mul_assoc]
  exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h.lo (by linarith))
    (mul_nonneg (by linarith) (mesh_pos h.pos).le) (by positivity)

end TruthMines.ZetaMultiplicity

end

/-!
## Selection
-/

section

/-! # Selecting zeros at a prescribed minimum spacing -/


open Finset Real Filter
open scoped Classical

namespace TruthMines.ZetaMultiplicity

private lemma parity (S : Finset ℕ) :
    ∃ U ⊆ S, S.card ≤ 2 * U.card ∧ ∀ i ∈ U, ∀ j ∈ U, i % 2 = j % 2 := by
  let p := fun i : ℕ => i % 2 = 0
  have he := card_filter_add_card_filter_not (s := S) p
  by_cases h : S.card ≤ 2 * (S.filter p).card
  · exact ⟨_, filter_subset p S, h, fun i hi j hj =>
      (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm⟩
  refine ⟨_, filter_subset (fun i => ¬p i) S, by omega, ?_⟩
  intro i hi j hj
  have hi' : ¬ i % 2 = 0 := (mem_filter.mp hi).2
  have hj' : ¬ j % 2 = 0 := (mem_filter.mp hj).2
  omega

variable {N : ℕ} {T : ℝ}

private lemma choose_spaced (h : Resolution N T) (S : Finset ℂ) (hs : ∀ z ∈ S, |z.im| ≤ T) :
    ∃ U ⊆ S, Spaced T U ∧ (S.image (fun z => cell N T z.im)).card ≤ 2 * U.card := by
  let f := fun z : ℂ => cell N T z.im
  obtain ⟨V, hv, hc, hp⟩ := parity (S.image f)
  let g (i : ℕ) := Classical.epsilon fun z => z ∈ S ∧ f z = i
  have hg (i : ℕ) (hi : i ∈ V) : g i ∈ S ∧ f (g i) = i :=
    Classical.epsilon_spec (mem_image.mp (hv hi))
  have hi : Set.InjOn g V := by
    intro i hi j hj he
    exact (hg i hi).2.symm.trans ((congrArg f he).trans (hg j hj).2)
  refine ⟨V.image g, ?_, ?_, by rwa [card_image_of_injOn hi]⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact (hg i hi).1
  intro z hz w hw hzw
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
  refine h.separated (hs _ (hg i hi).1) (hs _ (hg j hj).1) ?_ ?_
  · change f (g i) ≠ f (g j)
    rw [(hg i hi).2, (hg j hj).2]
    exact fun e => hzw (congrArg g e)
  change f (g i) % 2 = f (g j) % 2
  rw [(hg i hi).2, (hg j hj).2]
  exact hp i hi j hj

variable (K : Type) [Field K] [NumberField K]

theorem select_cells (h : Resolution N T) (S : Finset ℂ) (hs : ∀ z ∈ S, |z.im| ≤ T) :
    ∃ U ⊆ S, Spaced T U ∧
      (∑ z ∈ S, (multiplicity K z : ℝ))^2 ≤
      (2 * U.card : ℝ) * ∑ k ∈ range (span N T), cellMass K N T S k ^ 2 := by
  let f := fun z : ℂ => cell N T z.im
  let V := S.image f
  obtain ⟨U, hU, hsep, hc⟩ := choose_spaced h S hs
  refine ⟨U, hU, hsep, ?_⟩
  have ht : ∀ z ∈ S, f z ∈ V := fun z hz => mem_image_of_mem f hz
  have hv : V ⊆ range (span N T) := by
    intro k hk
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hk
    exact h.cell_mem (hs z hz)
  have he : ∑ k ∈ V, cellMass K N T S k = ∑ z ∈ S, (multiplicity K z : ℝ) :=
    sum_fiberwise_of_maps_to ht _
  have hb := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℝ)) (cellMass K N T S)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, he] at hb
  exact hb.trans (mul_le_mul (by exact_mod_cast hc)
    (sum_le_sum_of_subset_of_nonneg hv fun _ _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

end TruthMines.ZetaMultiplicity

end

/-!
## Abundance
-/

section

/-! # From multiplicity-weighted density to separated sets of zeros -/


open Finset Filter Real Topology
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

/-- At every large enough height, there are at least `c * T log T` ordinates
with pairwise spacing at least `1 / log T`, all of multiplicity at least `n`. -/
def ManySpaced (n : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
    ∃ S : Finset ℂ, c * (T * log T) ≤ S.card ∧ Spaced T S ∧
      ∀ z ∈ S, |z.im| ≤ T ∧ z.re = 1/2 ∧ zeta K z = 0 ∧
        ((n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (zeta K) z

private def high (n : ℕ) (T : ℝ) : Finset ℂ :=
  (zerosUpTo K T).filter fun z => 3 < |z.im| ∧ (n : ℤ) ≤ multiplicity K z

private lemma high_mass (n : ℕ) {T : ℝ} (hT : 3 ≤ T) :
    ∑ z ∈ high K n T, (multiplicity K z : ℝ) =
      heightCount (large n (multiplicity K)) T - heightCount (large n (multiplicity K)) 3 := by
  let S := zerosUpTo K T
  have he (t : ℝ) (ht : t ≤ T) (z : ℂ) (hz : |z.im| ≤ t) (hn : large n (multiplicity K) z ≠ 0) :
      z ∈ S := (mem_zerosUpTo K T z).mpr ⟨hz.trans ht, by
    intro e
    simp [large, e] at hn⟩
  rw [high, sum_filter, height_sum _ _ (he T le_rfl), height_sum _ _ (he 3 hT), ← sum_sub_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [ite_eq_left ((mem_zerosUpTo K T z).mp hz).1]
  by_cases ht : |z.im| ≤ 3
  · simp [ht, not_lt.mpr ht]
  simp [ht, lt_of_not_ge ht, large]

private lemma high_lower {n : ℕ} (h : 0 < liminf (proportion K n) atTop) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℝ in atTop,
      a * scale T ≤ ∑ z ∈ high K n T, (multiplicity K z : ℝ) := by
  obtain ⟨c, hc, hc'⟩ := exists_between h
  have hl : IsBoundedUnder (· ≥ ·) atTop (proportion K n) :=
    ⟨0, eventually_map.mpr (.of_forall fun x => (proportion_mem K n x).1)⟩
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  obtain ⟨d, hd₀, hd'⟩ := exists_between (show 0 < (Module.finrank ℚ K : ℝ)/π by positivity)
  have hp : 0 < c*d/2 := by positivity
  refine ⟨c*d/2, hp, ?_⟩
  filter_upwards [eventually_ge_atTop 3, eventually_lt_of_lt_liminf hc' hl,
    (riemannVonMangoldt K).eventually (lt_mem_nhds hd'),
    (scale_top.const_mul_atTop hp).eventually
      (eventually_ge_atTop (heightCount (large n (multiplicity K)) 3))] with T ht h₁ h₂ h₃
  have hs := scale_pos (show 1 < T by linarith)
  have hh := (lt_div_iff₀ hs).mp h₂
  have hn : 0 < heightCount (multiplicity K) T := lt_trans (by positivity) hh
  have hp' := (lt_div_iff₀ hn).mp h₁
  rw [high_mass K n ht]
  linarith only [hp', mul_lt_mul_of_pos_left hh hc, h₃]

private lemma card_lower {a b s m x : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hl : a*s ≤ m) (hu : m^2 ≤ 2*x*(b*s)) :
    a^2 / (2*b) * s ≤ x := by
  apply le_of_mul_le_mul_right _ hs
  rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hu, pow_le_pow_left₀ (by positivity) hl 2]

theorem many_of_density (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1 / 2)
    {n : ℕ} (h : 0 < liminf (proportion K n) atTop) : ManySpaced K n := by
  obtain ⟨a, ha, hl⟩ := high_lower K h
  obtain ⟨b, hb, he⟩ := cell_square K line
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 he
  refine ⟨a^2 / (2*b), by positivity, ?_⟩
  filter_upwards [hl, resolutions n₀] with T hT hr
  obtain ⟨N, hn, hr⟩ := hr
  have hs (z : ℂ) (hz : z ∈ high K n T) : 3 < |z.im| ∧ |z.im| ≤ T ∧ multiplicity K z ≠ 0 :=
    ⟨(mem_filter.mp hz).2.1, (mem_zerosUpTo K T z).mp (mem_filter.mp hz).1⟩
  obtain ⟨U, hU, hsp, hu⟩ := select_cells K hr (high K n T) fun z hz => (hs z hz).2.1
  refine ⟨U, card_lower ha hb (scale_pos (by linarith [hr.three])) hT
    (hu.trans (mul_le_mul_of_nonneg_left (hn₀ N hn T hr _ hs) (by positivity))), hsp, ?_⟩
  intro z hz
  have hm := (hs z (hU hz)).2.2
  have hl := line z hm
  have hz' : multiplicity K z = zetaOrder K z := by
    rw [multiplicity, ite_eq_left (mult_strip K hm)]
  have hn : z ≠ 1 := by rintro rfl; norm_num at hl
  refine ⟨(hs z (hU hz)).2.1, hl, by_contra (fun he => ?_), ?_⟩
  · exact hm (hz'.trans ((order_zero_iff K hn).mpr he))
  rw [zeta_order, WithTop.coe_le_coe, ← hz']
  exact (mem_filter.mp (hU hz)).2.2

end TruthMines.ZetaMultiplicity

end

/-!
## Bounding the contribution from outside a window

A long Fejér test is controlled away from its center by an average
of shorter tests. This bounds the tails even at heights where the
test with a single shorter length would nearly vanish.
-/

section

open Finset Filter Real
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K] {n l M : ℕ} {m : ℂ → ℤ} {w t R : ℝ}

theorem tested_minorant (hm : HasMass m w)
    (hle : ∀ z, m z ≤ (l : ℤ) * large n (multiplicity K) z) {u : ℂ → ℝ} (hu : ∀ z, 0 ≤ u z) :
    tested m R u ≤ l * ∑ z ∈ diskZeros K R, (large n (multiplicity K) z : ℝ) * u z := by
  obtain ⟨S,hS⟩ := hm.disk_support R
  let T := S ∪ diskZeros K R
  have hs : ∀ z, ‖-1-z‖ ≤ 2*R → m z ≠ 0 → z ∈ T := fun z hz hn =>
    mem_union_left _ (hS z hz hn)
  have he : ∑ z ∈ diskZeros K R, (large n (multiplicity K) z : ℝ) * u z =
      ∑ z ∈ T, if ‖-1-z‖ ≤ 2*R then (large n (multiplicity K) z : ℝ) * u z else 0 := by
    trans ∑ z ∈ diskZeros K R, if ‖-1-z‖ ≤ 2*R then (large n (multiplicity K) z : ℝ) * u z else 0
    · exact sum_congr rfl fun z hz => (ite_eq_left ((mem_diskZeros K R z).mp hz).1).symm
    apply sum_subset (show diskZeros K R ⊆ T from fun _ hz => mem_union_right _ hz)
    intro z _ hz
    rw [mem_diskZeros] at hz
    split
    · next h => simp [large,show multiplicity K z = 0 by by_contra hn; exact hz ⟨h,hn⟩]
    · rfl
  rw [tested_sum _ _ _ hs,he,mul_sum]
  refine sum_le_sum fun z _ => ?_
  split
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle z) (hu z)
  · simp

def focusedZeros (R t : ℝ) (M n : ℕ) : Finset ℂ :=
  (diskZeros K R).filter fun z => (n : ℤ) ≤ multiplicity K z ∧ M * |t-z.im| ≤ 4

private theorem pointwise (N : ℕ) (z : ℂ) :
    M * ((large n (multiplicity K) z : ℝ) * focus N t z) ≤
      M * (N:ℝ)^2 * (if (n:ℤ) ≤ multiplicity K z ∧ M * |t-z.im| ≤ 4
        then (multiplicity K z : ℝ) else 0) +
      4 * ∑ j ∈ range M, (multiplicity K z : ℝ) * focus (j+1) t z := by
  have hp : (0:ℝ) ≤ multiplicity K z := by exact_mod_cast multiplicity_nonneg K z
  have he : 0 ≤ ∑ j ∈ range M, (multiplicity K z : ℝ) * focus (j+1) t z :=
    sum_nonneg fun j _ => mul_nonneg hp (focus_nonneg _ _ _)
  by_cases hn : (n : ℤ) ≤ multiplicity K z
  · simp only [large,hn,ite_true,true_and]
    by_cases h : M * |t-z.im| ≤ 4
    · rw [ite_eq_left h]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [mul_comm (multiplicity K z : ℝ), ← mul_assoc]
      gcongr
      exact focus_le N t z
    rw [ite_eq_right h, mul_zero, zero_add, ← mul_sum, mul_left_comm, mul_left_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (focus_tail (not_le.mp h).le N) hp
  · simp [large,hn,he]

theorem outside_bound (hM : 0 < M) (N : ℕ) {B : ℝ}
    (h : ∀ j ∈ range M, tested (multiplicity K) R (focus (j+1) t) ≤ B * M * log t) :
    ∑ z ∈ diskZeros K R, (large n (multiplicity K) z : ℝ) * focus N t z ≤
      (N : ℝ)^2 * (∑ z ∈ focusedZeros K R t M n, (multiplicity K z : ℝ)) +
        4 * B * M * log t := by
  have hu := sum_le_sum (s := diskZeros K R) fun z _ => pointwise K (M := M) (n := n) (t := t) N z
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_filter, sum_comm] at hu
  have hv := sum_le_sum h
  simp only [zeta_tested, sum_const, card_range, nsmul_eq_mul] at hv
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (M:ℝ))
  rw [mul_add, ← mul_assoc]
  refine hu.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end TruthMines.ZetaMultiplicity

end

/-!
## Large orders in every high interval of length O(1 / log log t)

The field and the order threshold are fixed throughout. The coefficient
of a signed minorant determines how much longer the main test must be
than the tests in the tail bound.
-/

section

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

end

/-!
## Multiplicities on the critical line

We first verify that the particular continuation used for orders
satisfies the series-based specification in the extended Riemann
hypothesis. We allow any continuation in the final statement.
-/

section

open Finset Filter Real
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin ERH
open scoped MatrixGroups Classical Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

theorem zeta_specification : IsDedekindZeta K (zeta K) :=
  ⟨fun _ hs => (zeta_analytic K hs).differentiableAt.differentiableWithinAt, fun _ hs => zeta_eq K hs⟩

theorem onLine : OnLine := by
  intro K _ _ z hz
  obtain ⟨hl,hu⟩ := mult_strip K hz
  refine extended_riemann_hypothesis K (zeta K) (zeta_specification K) z hl hu ?_
  by_contra he
  have hn : z ≠ 1 := by rintro rfl; norm_num at hu
  exact hz ((ite_eq_left (And.intro hl hu)).trans ((order_zero_iff K hn).mpr he))

theorem critical_transfer {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    {n : ℕ} {z : ℂ} (hz : z.re = 1/2) (he : zeta K z = 0)
    (ho : ((n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (zeta K) z) :
    CriticalZero Z n z ∧ (meromorphicOrderAt Z z).untopD 0 = multiplicity K z := by
  have hn : z ∈ ({1}ᶜ : Set ℂ) := by change z ≠ 1; rintro rfl; norm_num at hz
  have hu := hZ.eqOn (zeta_specification K)
  have heq : meromorphicOrderAt Z z = meromorphicOrderAt (zeta K) z := by
    apply meromorphicOrderAt_congr
    apply EventuallyEq.filter_mono _ nhdsWithin_le_nhds
    filter_upwards [isOpen_compl_singleton.mem_nhds hn] with s hs using hu hs
  refine ⟨⟨hz,(hu hn).trans he,heq.symm ▸ ho⟩,?_⟩
  rw [heq,multiplicity,ite_eq_left (by rw [hz]; norm_num : 0 < z.re ∧ z.re < 1)]
  rfl

theorem frequent_of_certified {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    {n : ℕ} (h : 0 < certifiedDensity K n) : Frequent Z n := by
  constructor
  · obtain ⟨c,hc,he⟩ := many_of_density K (onLine K) (h.trans_le (certified_le _ _))
    refine ⟨c,hc,?_⟩
    filter_upwards [he] with T ht
    obtain ⟨S,hs,hsp,hu⟩ := ht
    refine ⟨S,hs,hsp,fun z hz => ?_⟩
    obtain ⟨ha,hb,hc,hd⟩ := hu z hz
    exact ⟨ha,(critical_transfer K hZ hb hc hd).1⟩
  · obtain ⟨A,c,hA,hc,he⟩ := short_intervals K onLine h
    refine ⟨A,c,hA,hc,?_⟩
    filter_upwards [he] with t ht
    obtain ⟨S,hu,hs⟩ := ht
    refine ⟨S,fun z hz => ?_,hs.trans_eq (sum_congr rfl fun z hz => ?_)⟩
    · obtain ⟨ha,hb,hc,hd⟩ := hu z hz
      exact ⟨ha,(critical_transfer K hZ hb hc hd).1⟩
    · obtain ⟨_,hb,hc,hd⟩ := hu z hz
      rw [(critical_transfer K hZ hb hc hd).2]

namespace Split

variable {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

/-- Every permutation multiplicity in every fixed field of an even
SL₂ action occurs as a lower bound for orders at many distinct,
well-separated zeros and in every sufficiently high short interval. -/
theorem frequent_constituent (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (H : Subgroup SL(2,F)) (i : Irr ℂ SL(2,F))
    {Z : ℂ → ℂ} (hZ : IsDedekindZeta (subfield ρ H) Z) :
    Frequent Z ((cosetRep H).mult i) :=
  frequent_of_certified _ hZ (constituent_certificate ρ hρ H i)

end Split
end TruthMines.ZetaMultiplicity

end
