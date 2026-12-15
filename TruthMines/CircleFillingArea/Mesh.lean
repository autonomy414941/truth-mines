module

public import TruthMines.CircleFillingArea.Mass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Sampling a patch by a finite triangle chain

Each cell is cut along its northwest to southeast diagonal. We estimate the
excess of the cost density over the area element. The excess goes to zero
even when the map to the space of profiles has a singular differential.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace TruthMines.CircleFillingArea

structure Triangle (X : Type*) where
  a : X
  b : X
  c : X

variable {X ι : Type*}

def Triangle.boundary (W : X → X → ℝ) (t : Triangle X) : ℝ :=
  W t.a t.b + W t.b t.c + W t.c t.a

def Triangle.cost (t : Triangle (ι → ℝ)) : ℝ := mass (t.b - t.a) (t.c - t.a) / 2

def Triangle.In (S : Set X) (t : Triangle X) : Prop := t.a ∈ S ∧ t.b ∈ S ∧ t.c ∈ S

namespace Grid

/-- Two consistently oriented triangles. -/
def cut (a b c d : X) : Bool → Triangle X
  | false => ⟨a, b, d⟩
  | true => ⟨c, d, b⟩

def mesh (f : Plane → X) (n i j : ℕ) : Bool → Triangle X :=
  cut (f (coord n i, coord n j)) (f (coord n (i + 1), coord n j))
    (f (coord n (i + 1), coord n (j + 1))) (f (coord n i, coord n (j + 1)))

lemma mesh_in {S : Set X} {f : Plane → X} (hf : ∀ x, f x ∈ S) (n i j : ℕ) (b : Bool) :
    (mesh f n i j b).In S := by
  cases b <;> exact ⟨hf _, hf _, hf _⟩

lemma sum_mesh_boundary {W : X → X → ℝ} (hW : ∀ x y, W x y = -W y x)
    (f : Plane → X) {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ b : Bool, (mesh f n i j b).boundary W) =
      boundaryAction W f n := by
  rw [← sum_flux hn W f]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h (a b c d : X) : ∑ k : Bool, (cut a b c d k).boundary W = loop W a b c d := by
    rw [Fintype.sum_bool]
    simp only [Triangle.boundary, cut, loop]
    rw [hW c d, hW d a, hW d b]
    ring
  exact h _ _ _ _

def cellCost (f : Plane → ι → ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  ∑ b : Bool, (mesh f n p.1 p.2 b).cost

def costDensity (f : Plane → ι → ℝ) (n : ℕ) (x : Plane) : ℝ :=
  (n : ℝ)^2 * cellCost f n (index n x)

theorem integrableOn_costDensity (f : Plane → ι → ℝ) (n : ℕ) :
    IntegrableOn (costDensity f n) square := by
  by_cases hn : n = 0
  · rw [show costDensity f n = fun _ ↦ 0 from by funext x; simp [hn, costDensity]]
    exact integrableOn_zero
  exact integrableOn_step (Nat.pos_of_ne_zero hn) (fun p ↦ (n : ℝ)^2 * cellCost f n p)

theorem integral_costDensity (f : Plane → ι → ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ x in square, costDensity f n x) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ b : Bool, (mesh f n i j b).cost := by
  unfold costDensity
  rw [integral_const_mul, integral_step hn]
  simp only [cellCost]
  field_simp

variable [Fintype ι]

private lemma costDensity_slope (f : Plane → ι → ℝ) {n : ℕ} (hn : 0 < n) (x : Plane) :
    costDensity f n x =
      (mass (slope f x (1, 0) (0, 0) n) (slope f x (0, 1) (0, 0) n) +
       mass (slope f x (1, 1) (0, 1) n) (slope f x (1, 1) (1, 0) n)) / 2 := by
  have aux (a b c d : ι → ℝ) :
      ∑ k : Bool, (cut a b c d k).cost =
        (mass (b - a) (d - a) + mass (c - d) (c - b)) / 2 := by
    rw [Fintype.sum_bool]
    simp only [cut, Triangle.cost]
    rw [← mass_neg (d - c) (b - c), neg_sub, neg_sub]
    ring
  simp only [costDensity, cellCost, mesh, aux, slope, mass_scale (by positivity : (n : ℝ) ≠ 0),
    vertex, Prod.smul_mk, Prod.mk_add_mk, coord_add_one, smul_eq_mul, mul_zero, mul_one, add_zero]
  ring

theorem costDensity_le {f : Plane → ι → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (n : ℕ) (x : Plane) :
    costDensity f n x ≤ (2 * ((K : ℝ) + 1)) ^ 2 := by
  by_cases hn : n = 0
  · simp only [hn, costDensity, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]
    exact sq_nonneg _
  have aux (r s : Plane) (hrs : ‖r - s‖ = 1) : ‖slope f x r s n‖ ≤ (K : ℝ) + 1 := by
    have h := norm_slope_le hf (Nat.pos_of_ne_zero hn) x r s
    rw [hrs, mul_one] at h
    linarith
  have hp : 0 < (K : ℝ) + 1 := by positivity
  have h₁ := mass_le_square hp (aux (1, 0) (0, 0) (by simp [Prod.norm_def]))
    (aux (0, 1) (0, 0) (by simp [Prod.norm_def]))
  have h₂ := mass_le_square hp (aux (1, 1) (0, 1) (by simp [Prod.norm_def]))
    (aux (1, 1) (1, 0) (by simp [Prod.norm_def]))
  rw [costDensity_slope _ (Nat.pos_of_ne_zero hn)]
  linarith

theorem tendsto_excess {f : Plane → ι → ℝ} {x : Plane} (hx : x ∈ square)
    (hf : DifferentiableAt ℝ f x) {A : Plane ≃ₗ[ℝ] Plane}
    (hL : ∀ w i, (fderiv ℝ f x w i) ^ 2 ≤ lengthSq (A w)) :
    Tendsto (fun n ↦ max (costDensity f n x - |frameDet A|) 0) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le (le_max_right _ _),
    fun b hb ↦ ?_⟩
  have hl (r s d : Plane) (h : r - s = d) :
      Tendsto (slope f x r s) atTop (𝓝 (fderiv ℝ f x d)) := by
    rw [← h]
    exact tendsto_slope hx _ _ hf.hasFDerivAt
  have ht : |frameDet A| < |frameDet A| + b := by linarith
  have h₁ := mass_eventually_lt (hl (1, 0) (0, 0) (1, 0) (by ext <;> simp))
    (hl (0, 1) (0, 0) (0, 1) (by ext <;> simp)) hL ht
  have h₂ := mass_eventually_lt (hl (1, 1) (0, 1) (1, 0) (by ext <;> simp))
    (hl (1, 1) (1, 0) (0, 1) (by ext <;> simp)) hL ht
  filter_upwards [eventually_gt_atTop 0, h₁, h₂] with n hn hn₁ hn₂
  rw [costDensity_slope _ hn]
  exact max_lt (by linarith) hb

end Grid

variable [PseudoMetricSpace X] [Fintype ι]

/-- At every mesh size the cost is bounded by the patch area plus an error
that tends to zero. This uses only a one-sided estimate on triangle costs. -/
theorem Patch.mesh_bound (P : Patch X) {F : X → ι → ℝ} (hF : LipschitzWith 1 F) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n : ℕ, 0 < n →
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ b : Bool,
        (Grid.mesh (F ∘ P.map) n i j b).cost) ≤ P.area + e n := by
  let μ : Measure Plane := volume.restrict square
  let f := F ∘ P.map
  let a := fun x ↦ |frameDet (P.frame x)|
  let g := fun n x ↦ max (Grid.costDensity f n x - a x) 0
  have ha : Integrable a μ := P.integrable
  have hg (n : ℕ) : Integrable (g n) μ :=
    Integrable.pos_part (Integrable.sub (Grid.integrableOn_costDensity f n) ha)
  refine ⟨fun n ↦ ∫ x, g n x ∂μ, ?_, ?_⟩
  · have hf : LipschitzWith (1 * P.bound) f := hF.comp P.lipschitz
    let B : Plane → ℝ := fun _ ↦ (2 * (((1 * P.bound : ℝ≥0) : ℝ) + 1)) ^ 2
    have hB : Integrable B μ := integrableOn_const (by rw [volume_square]; simp)
    have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖g n x‖ ≤ B x := by
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (show 0 ≤ g n x from le_max_right _ _)]
      exact max_le ((sub_le_self _ (abs_nonneg _)).trans (Grid.costDensity_le hf n x))
        (sq_nonneg _)
    let : (volume : Measure Plane).IsAddHaarMeasure :=
      inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem measurableSet_square,
        ae_restrict_of_ae (hf.ae_differentiableAt (μ := volume)), P.differential_bound hF]
        with x hx hfx hL
      exact Grid.tendsto_excess hx hfx hL
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence B
      (fun n ↦ (hg n).aestronglyMeasurable) hB hbound hlim
  · intro n hn
    rw [← Grid.integral_costDensity _ hn]
    change (∫ x, Grid.costDensity f n x ∂μ) ≤ (∫ x, a x ∂μ) + ∫ x, g n x ∂μ
    rw [← integral_add ha (hg n)]
    exact integral_mono (Grid.integrableOn_costDensity f n) (ha.add (hg n))
      (fun x ↦ sub_le_iff_le_add'.mp (le_max_left _ _))

end TruthMines.CircleFillingArea
