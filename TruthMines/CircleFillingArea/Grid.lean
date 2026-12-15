module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Square grids for boundary actions

We use half-open cells to keep the integral identities exact even on grid lines.
A cell will carry the circulation of a one-form divided by the area of the
parameter cell. The sum of the unscaled circulations only sees the four sides.
-/

open MeasureTheory Set
open scoped ENNReal

@[expose] public noncomputable section

namespace TruthMines.CircleFillingArea

abbrev Plane := ℝ × ℝ

/-- Domain used for integration. The sides of a patch use the closed square. -/
def square : Set Plane := Ico 0 1 ×ˢ Ico 0 1

lemma measurableSet_square : MeasurableSet square :=
  measurableSet_Ico.prod measurableSet_Ico

lemma volume_square : volume square = 1 := by
  change (volume.prod volume) (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) = _
  simp [Measure.prod_prod, Real.volume_Ico]

namespace Grid

/-- The parameter of a vertex along one side, with `n` intervals. -/
def coord (n i : ℕ) : ℝ := i / (n : ℝ)

/-- The integer address of the square containing a point. -/
def index (n : ℕ) (x : Plane) : ℕ × ℕ := (⌊x.1 * n⌋₊, ⌊x.2 * n⌋₊)

private def band (n i : ℕ) : Set ℝ := Ico (coord n i) (coord n (i + 1))

private def cell (n : ℕ) (p : ℕ × ℕ) : Set Plane := band n p.1 ×ˢ band n p.2

private def pairs (n : ℕ) := Finset.range n ×ˢ Finset.range n

variable {n : ℕ}

lemma coord_zero (n : ℕ) : coord n 0 = 0 := by simp [coord]

lemma coord_self (hn : 0 < n) : coord n n = 1 := by
  exact div_self (by positivity)

lemma coord_add_one (n i : ℕ) : coord n (i + 1) = coord n i + (n : ℝ)⁻¹ := by
  simp [coord, add_div]

private lemma mem_band_iff (hn : 0 < n) {i : ℕ} {x : ℝ} :
    x ∈ band n i ↔ (i : ℝ) ≤ x * n ∧ x * n < i + (1 : ℝ) := by
  have hn' : 0 < (n : ℝ) := by positivity
  simp only [band, mem_Ico, coord, div_le_iff₀ hn', lt_div_iff₀ hn', Nat.cast_add, Nat.cast_one]

private lemma index_eq (hn : 0 < n) {p : ℕ × ℕ} {x : Plane}
    (h : x ∈ cell n p) : index n x = p := by
  obtain ⟨hl, hr⟩ := h
  have hx := (mem_band_iff hn).1 hl
  have hy := (mem_band_iff hn).1 hr
  exact Prod.ext ((Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hx.1)).2 hx)
    ((Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hy.1)).2 hy)

private lemma band_subset (hn : 0 < n) {i : ℕ} (hi : i < n) :
    band n i ⊆ Ico 0 1 := by
  have hn' : 0 < (n : ℝ) := by positivity
  intro x hx
  obtain ⟨hl, hu⟩ := hx
  refine ⟨le_trans (show 0 ≤ coord n i by unfold coord; positivity) hl, hu.trans_le ?_⟩
  rw [coord, div_le_iff₀ hn', one_mul]
  exact_mod_cast hi

private lemma cell_cover (hn : 0 < n) : (⋃ p ∈ pairs n, cell n p) = square := by
  ext x
  simp only [mem_iUnion, pairs, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨p, ⟨hi, hj⟩, hp⟩
    exact ⟨band_subset hn hi hp.1, band_subset hn hj hp.2⟩
  · rintro ⟨hx, hy⟩
    have hn' : 0 < (n : ℝ) := by positivity
    have aux (y : ℝ) (hy' : y ∈ Ico 0 1) :
        ⌊y * n⌋₊ < n ∧ y ∈ band n ⌊y * n⌋₊ := by
      have hp := mul_nonneg hy'.1 hn'.le
      exact ⟨(Nat.floor_lt hp).2 (by simpa using mul_lt_mul_of_pos_right hy'.2 hn'),
        (mem_band_iff hn).2 ⟨Nat.floor_le hp, Nat.lt_floor_add_one _⟩⟩
    exact ⟨index n x, ⟨(aux x.1 hx).1, (aux x.2 hy).1⟩, (aux x.1 hx).2, (aux x.2 hy).2⟩

private lemma cell_measurable (n : ℕ) (p : ℕ × ℕ) : MeasurableSet (cell n p) :=
  measurableSet_Ico.prod measurableSet_Ico

private lemma cell_integrable (hn : 0 < n) (v : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    IntegrableOn (fun x ↦ v (index n x)) (cell n p) := by
  have hfin : volume (cell n p) ≠ ∞ := by
    change (volume.prod volume) (band n p.1 ×ˢ band n p.2) ≠ ∞
    rw [Measure.prod_prod]
    unfold band
    rw [Real.volume_Ico, Real.volume_Ico]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  exact (integrableOn_const (C := v p) hfin).congr_fun
    (fun _ hx ↦ congrArg v (index_eq hn hx).symm) (cell_measurable n p)

theorem integrableOn_step (hn : 0 < n) (v : ℕ × ℕ → ℝ) :
    IntegrableOn (fun x ↦ v (index n x)) square := by
  rw [← cell_cover hn, integrableOn_finset_iUnion]
  exact fun p _ ↦ cell_integrable hn v p

private lemma cell_area (n : ℕ) (p : ℕ × ℕ) :
    volume.real (cell n p) = ((n : ℝ)⁻¹) ^ 2 := by
  change (volume.prod volume).real (band n p.1 ×ˢ band n p.2) = _
  rw [measureReal_prod_prod]
  simp [band, Real.volume_real_Ico, coord_add_one, sq]

/-- Integrating the values on the cells gives their uniform average. -/
theorem integral_step (hn : 0 < n) (v : ℕ × ℕ → ℝ) :
    (∫ x in square, v (index n x)) =
      ((n : ℝ)⁻¹)^2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, v (i, j) := by
  have hd : (↑(pairs n) : Set (ℕ × ℕ)).Pairwise (Function.onFun Disjoint (cell n)) := by
    intro p _ q _ hne
    exact disjoint_left.2 fun _ hp hq ↦ hne ((index_eq hn hp).symm.trans (index_eq hn hq))
  rw [← cell_cover hn, integral_biUnion_finset (pairs n) (fun p _ ↦ cell_measurable n p)
    hd (fun p _ ↦ cell_integrable hn v p)]
  change _ = _ * (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, v (i, j))
  rw [← Finset.sum_product _ _ v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [setIntegral_congr_fun (g := fun _ ↦ v p) (cell_measurable n p)
    (fun _ hx ↦ congrArg v (index_eq hn hx)), setIntegral_const, cell_area, smul_eq_mul]

variable {X : Type*}

/-- Sum of oriented edge values along a sampled path. -/
def action (W : X → X → ℝ) (c : ℝ → X) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, W (c (coord n i)) (c (coord n (i + 1)))

/-- The order on the four sides is bottom, right, top, left. -/
def boundaryAction (W : X → X → ℝ) (f : Plane → X) (n : ℕ) : ℝ :=
  action W (fun t ↦ f (t, 0)) n + action W (fun t ↦ f (1, t)) n -
    action W (fun t ↦ f (t, 1)) n - action W (fun t ↦ f (0, t)) n

/-- Corners are listed counterclockwise, starting in the lower left. -/
def loop (W : X → X → ℝ) (a b c d : X) : ℝ :=
  W a b + W b c - W d c - W a d

/-- Circulation on the grid square with address `p`. -/
def flux (W : X → X → ℝ) (f : Plane → X) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  loop W (f (coord n p.1, coord n p.2)) (f (coord n (p.1 + 1), coord n p.2))
    (f (coord n (p.1 + 1), coord n (p.2 + 1))) (f (coord n p.1, coord n (p.2 + 1)))

/-- Cancellation is exact for every function on pairs of vertices. -/
theorem sum_flux (hn : 0 < n) (W : X → X → ℝ) (f : Plane → X) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, flux W f n (i, j)) =
      boundaryAction W f n := by
  let hor (i j : ℕ) := W (f (coord n i, coord n j)) (f (coord n (i + 1), coord n j))
  let ver (j i : ℕ) := W (f (coord n i, coord n j)) (f (coord n i, coord n (j + 1)))
  have split (i j : ℕ) :
      flux W f n (i, j) = (ver j (i + 1) - ver j i) - (hor i (j + 1) - hor i j) := by
    simp only [flux, loop, hor, ver]
    ring
  simp_rw [split, Finset.sum_sub_distrib (f := fun j ↦ ver j (_ + 1) - ver j _)]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp_rw [Finset.sum_range_sub]
  simp only [ver, hor, coord_zero, coord_self hn, Finset.sum_sub_distrib,
    boundaryAction, action]
  ring

/-- A step function in the parameter square. -/
def density (W : X → X → ℝ) (f : Plane → X) (n : ℕ) (x : Plane) : ℝ :=
  (n : ℝ)^2 * flux W f n (index n x)

theorem integrableOn_density (hn : 0 < n) (W : X → X → ℝ) (f : Plane → X) :
    IntegrableOn (density W f n) square :=
  integrableOn_step hn (fun p ↦ (n : ℝ)^2 * flux W f n p)

/-- The boundary action is the integral of the normalized grid circulation. -/
theorem integral_density (hn : 0 < n) (W : X → X → ℝ) (f : Plane → X) :
    (∫ x in square, density W f n x) = boundaryAction W f n := by
  rw [show density W f n = fun x ↦ (n : ℝ)^2 * flux W f n (index n x) from rfl,
    integral_const_mul, integral_step hn, sum_flux hn]
  field_simp

end Grid

end TruthMines.CircleFillingArea
