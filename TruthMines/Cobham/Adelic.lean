module

public import TruthMines.Cobham.Sequences

/-!
# The cost of testing a basis of shifted blocks

For a fixed change of basis over the curve-period field, the total
improvement in the archimedean logarithms is bounded in terms of just
the heights of the underlying blocks. For pure shifts even an individual
form cannot improve on any coordinate it uses by a positive linear margin.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Cobham

open Core.NumberTheory Arith Transcendence.CurvePeriods
open MahlerPeriods LacunarySeries Filter Real
open scoped Classical

variable (K : Type) [Field K] [NumberField K] [Algebra K ℂ]

/-- Local weight of the chosen embedding, independent of the marked set. -/
def mass : ℝ := (Place.inf (.mk (algebraMap K ℂ))).weight

theorem mass_pos : 0 < mass K := Place.weight_pos _

def logSize (z : ℂ) : ℝ := mass K * log ‖z‖

theorem logSize_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    logSize K (z * w) = logSize K z + logSize K w := by
  rw [logSize, logSize, logSize, norm_mul, log_mul (norm_ne_zero_iff.mpr hz)
    (norm_ne_zero_iff.mpr hw), mul_add]

variable {K} {I J A : Type} [Fintype I] [Fintype J] [Fintype A] [Sampling]

def lin (b : J → ℂ) (v : J → K) : ℂ := ∑ j, b j * algebraMap K ℂ (v j)

omit [Sampling] in
theorem lin_map (b v : J → K) :
    lin (algebraMap K ℂ ∘ b) v = algebraMap K ℂ (∑ j, b j * v j) := by
  simp [lin]

omit [Algebra K ℂ] in
private theorem proj_bound [Nonempty J] {v : J → ℕ → K}
    (hi : LinearIndependent K (atScale ∘ v)) (hv : ∀ j, Moderate (v j)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in along, projHt (fun j => v j n) ≤ B * n := by
  obtain ⟨B,hB,h⟩ := height_sum hv
  refine ⟨B,hB,?_⟩
  filter_upwards [h, (escapes hi).eventually_ne] with n hn hn'
  exact (projHt_le_heights hn').trans hn

theorem shift_lower {u : I → ℕ → K} (hu : ∀ i, u i ∈ shifts K)
    (hi : LinearIndependent K (atScale ∘ u)) (b : I → K) (i : I) (hb : b i ≠ 0) :
    ∀ᶠ n in along, (∑ k, b k * u k n) ≠ 0 ∧
      logSize K (algebraMap K ℂ (u i n)) ≤
        logSize K (algebraMap K ℂ (∑ k, b k * u k n)) + n := by
  have : Nonempty I := ⟨i⟩
  obtain ⟨B,hB,hHt⟩ := proj_bound hi (fun j => (hu j).1)
  obtain ⟨S,hS⟩ := common_marks hu
  let σ := algebraMap K ℂ
  let w := evaluation S σ
  have ht := one_form (escapes hi) scale_tendsto hB hHt w σ (fun _ => rfl)
    (σ ∘ b) (fun j => mem_coeffField (b := w.val.base) σ (b j)) i (map_ne_zero_of_mem_nonZeroDivisors σ σ.injective
      (mem_nonZeroDivisors_of_ne_zero hb)) zero_lt_one
  filter_upwards [ht] with n hn
  have he : (∑ j, (σ ∘ b) j * σ (u j n)) = σ (∑ j, b j * u j n) := lin_map b _
  have hn' := hn.2 (fun _ => 1) (fun j => u j n) (fun _ => (one_mul _).symm)
    (fun j => hS j n)
  have hp : 0 < ‖(∑ j, (σ ∘ b) j * σ (u j n) : ℂ)‖ := hn.1
  rw [he, norm_pos_iff] at hp
  refine ⟨fun h => hp (by rw [h, map_zero]), ?_⟩
  erw [he] at hn'
  simp only [height_one, Finset.sum_const_zero, mul_zero, add_zero, one_mul] at hn'
  exact hn'

theorem basis_upper [Nonempty J] {v : J → ℕ → K} (hi : LinearIndependent K (atScale ∘ v))
    {x : A → ℕ → K} (hx : ∀ i, Moderate (x i)) (a : J → A)
    {t : J → ℕ → K} (ht : ∀ j, t j ∈ shifts K) (hv : ∀ j, v j = x (a j) * t j)
    (M : J → J → ℂ) (hM : ∀ j k, M j k ∈ PeriodComplex) (h : LinearIndependent ℂ M) :
    ∀ᶠ n in along, (∀ j, lin (M j) (fun k => v k n) ≠ 0) ∧
      (∑ j, logSize K (algebraMap K ℂ (v j n))) -
        (∑ j, logSize K (lin (M j) (fun k => v k n))) ≤
        2 * Fintype.card J * (∑ i, height (x i n)) + n := by
  obtain ⟨B,hB,hHt⟩ := proj_bound hi (fun j => hv j ▸ (hx (a j)).mul (ht j).1)
  obtain ⟨S,hS⟩ := common_marks ht
  let σ := algebraMap K ℂ
  let w := evaluation S σ
  have hm := matrix_forms (escapes hi) scale_tendsto hB hHt w σ (fun _ => rfl)
    M hM h zero_lt_one A a
  filter_upwards [hm] with n hn
  refine ⟨fun j => norm_pos_iff.mp (hn.1 j), ?_⟩
  have hb := hn.2 (fun i => x i n) (fun j => t j n) (fun j => congrFun (hv j) n)
    (fun j => hS j n)
  refine hb.trans ?_
  have hle : (∑ j, height (x (a j) n)) ≤ (Fintype.card J : ℝ) * ∑ i, height (x i n) := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j _ => Finset.single_le_sum (f := fun i => height (x i n))
      (fun _ _ => height_nonneg _) (Finset.mem_univ _)
  linarith only [hle]

end TruthMines.Cobham
