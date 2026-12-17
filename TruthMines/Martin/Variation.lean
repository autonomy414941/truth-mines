module

public import TruthMines.Martin.Generate
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Transporting finite energy bounds to probabilities of events -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [Fintype Ω]
  [MeasurableSingletonClass Ω] {π : Measure A} [IsProbabilityMeasure π] {T : A → Ω}
  {δ : ℝ} {g : Ω → Ω}

def amplitude (π : Measure A) (T : A → Ω) (z : Ω) : ℝ := √(π.real (T ⁻¹' {z}))

def Controls (π : Measure A) (T : A → Ω) (g : Ω → Ω) (δ : ℝ) :=
  ∀ s : Set Ω, |π.real (T ⁻¹' (g ⁻¹' s)) - π.real (T ⁻¹' s)| ≤ δ

omit [Fintype Ω] in
theorem amp_sum (ht : Measurable T) (s : Finset Ω) :
    ∑ z ∈ s, amplitude π T z ^ 2 = π.real (T ⁻¹' ↑s) := by
  simp only [amplitude,Real.sq_sqrt measureReal_nonneg]
  rw [← biUnion_preimage_singleton]
  exact (measureReal_biUnion_finset (μ:=π) (pairwiseDisjoint_fiber T ↑s)
    (fun z _ => ht (measurableSet_singleton z))).symm

theorem amp_norm (π : Measure A) [IsProbabilityMeasure π] (ht : Measurable T) :
    ∑ z, amplitude π T z ^ 2 = 1 := by rw [amp_sum ht]; simp

omit [Fintype Ω] in
theorem amp_move (ht : Measurable T) (hg : Function.Involutive g) (s : Finset Ω) :
    ∑ z ∈ s, (amplitude π T (g z)^2 - amplitude π T z^2) =
      π.real (T ⁻¹' (g ⁻¹' ↑s)) - π.real (T ⁻¹' ↑s) := by
  rw [Finset.sum_sub_distrib,← Finset.sum_image (f:=fun z => amplitude π T z ^ 2) (s:=s) hg.injective.injOn,amp_sum ht,amp_sum ht,
    Finset.coe_image]
  congr 3
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [mem_preimage, hg]
  · intro hz
    exact ⟨g z,hz,hg z⟩

theorem sq_diff_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a-b)^2 ≤ |a^2-b^2| := by
  rcases le_total a b with h | h
  · nlinarith [neg_le_abs (a^2-b^2)]
  · nlinarith [le_abs_self (a^2-b^2)]

theorem Controls.energy_le (h : Controls π T g δ) (ht : Measurable T)
    (hg : Function.Involutive g) : energy (amplitude π T) g ≤ 2*δ := by
  let v := amplitude π T
  let f (z : Ω) := v (g z)^2 - v z^2
  have hh (s : Finset Ω) : |∑ z ∈ s, f z| ≤ δ := (amp_move (π:=π) ht hg s).symm ▸ h ↑s
  have hv (z : Ω) : 0 ≤ v z := Real.sqrt_nonneg _
  calc
    _ ≤ ∑ z, |f z| := Finset.sum_le_sum fun z _ => sq_diff_le _ _ (hv _) (hv _)
    _ = (∑ z with 0 ≤ f z, f z) - ∑ z with ¬0 ≤ f z, f z := by
      rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : 0 ≤ f z
      · simp [hz,abs_of_nonneg hz]
      · simp [hz,abs_of_neg (not_le.mp hz)]
    _ ≤ _ := by
      linarith [(abs_le.mp (hh (Finset.univ.filter (fun z => 0 ≤ f z)))).2,
        (abs_le.mp (hh (Finset.univ.filter (fun z => ¬0 ≤ f z)))).1]

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem variation_le {v : Ω → ℝ} (hn : ∑ z, v z^2 = 1) (hg : Function.Involutive g) :
    (∑ z, |v (g z)^2 - v z^2|)^2 ≤ energy v g * 4 := by
  have hh : ∑ z, (v (g z) + v z)^2 ≤ 4 := by
    have hh' : ∑ z, v (g z)^2 = 1 := (Equiv.sum_comp hg.toPerm fun z => v z^2).trans hn
    calc
      _ ≤ ∑ z, (2*v (g z)^2 + 2*v z^2) :=
        Finset.sum_le_sum fun z _ => by nlinarith [sq_nonneg (v (g z) - v z)]
      _ = 4 := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum, hn,hh']; norm_num
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => |v (g z)-v z|)
    (fun z => |v (g z)+v z|)
  simp only [← abs_mul, show ∀ x y : ℝ, (x-y)*(x+y) = x^2-y^2 by intros; ring, sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left hh (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem controls_of_energy (ht : Measurable T) (hg : Function.Involutive g)
    (h : energy (amplitude π T) g ≤ δ) : Controls π T g (√(δ*4)) := by
  intro s
  rw [← Set.coe_toFinset s, ← amp_move ht hg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => abs_nonneg _)).trans ?_
  exact Real.le_sqrt_of_sq_le ((variation_le (amp_norm π ht) hg).trans
    (mul_le_mul_of_nonneg_right h (by norm_num)))

end TruthMines.Martin
