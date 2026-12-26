module

public import TruthMines.Results.WilsonSlabOverlap.Rotation
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace
variable {ι : Type}

abbrev Rows (ι : Type) := PiLp 2 (fun _ : ι => ℍ)

def rows (x : ι → ℍ) : Rows ι := WithLp.toLp 2 x

@[simp] theorem rows_get (x : ι → ℍ) (i : ι) : rows x i = x i := rfl

def signals (X : ι → ℍ) : (ℍ →ₗ[ℝ] ℍ) →ₗ[ℝ] Rows ι where
  toFun T := rows fun i => T (X i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem signal_get (X : ι → ℍ) (T : ℍ →ₗ[ℝ] ℍ) (i : ι) :
    signals X T i = T (X i) := rfl

theorem signal_rank (X : ι → ℍ) : Module.finrank ℝ (signals X).range ≤ 16 := by
  refine (signals X).finrank_range_le.trans ?_
  rw [Module.finrank_linearMap ℝ ℝ,Quaternion.finrank_eq_four]

variable [Fintype ι]

/-- Failure of the score test. Openness only requires testing fixed linear maps. -/
def Loud (t K : ℝ) (X : ι → ℍ) (Y : Rows ι) : Prop :=
  ∃ T, 16 * K * ‖signals X T‖ < |t * ⟪signals X T,Y⟫|

theorem loud_open {Ω : Type} [TopologicalSpace Ω] (t K : ℝ) {X : Ω → ι → ℍ}
    {Y : Ω → Rows ι} (hX : Continuous X) (hY : Continuous Y) :
    IsOpen {p | Loud t K (X p) (Y p)} := by
  rw [show {p | Loud t K (X p) (Y p)} =
      ⋃ T, {p | 16 * K * ‖signals (X p) T‖ < |t * ⟪signals (X p) T,Y p⟫|} by
        ext; simp [Loud]]
  refine isOpen_iUnion fun T => ?_
  have h : Continuous (fun p => signals (X p) T) :=
    (PiLp.continuous_toLp 2 (fun _ : ι => ℍ)).comp
      (continuous_pi fun i => T.continuous_of_finiteDimensional.comp
        ((continuous_apply i).comp hX))
  exact isOpen_lt (continuous_const.mul h.norm)
    (continuous_const.mul (h.inner (𝕜:=ℝ) hY)).abs

private theorem finite_test (V : Submodule ℝ (Rows ι)) {t K : ℝ} (hK : 0 ≤ K)
    (Y : Rows ι) (hV : Module.finrank ℝ V ≤ 16)
    (B : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (h : ∀ j, |t * ⟪(B j : Rows ι),Y⟫| ≤ K) (v : V) :
    |t * ⟪(v : Rows ι),Y⟫| ≤ 16 * K * ‖v‖ := by
  have he : (v : Rows ι) = ∑ j, B.repr v j • (B j : Rows ι) := by
    simpa using (congrArg V.subtype (B.sum_repr v)).symm
  calc
    _ = |∑ j, (B.repr v j) * (t * ⟪(B j : Rows ι),Y⟫)| := by
      rw [he, sum_inner, Finset.mul_sum]
      simp only [real_inner_smul_left,mul_left_comm]
    _ ≤ ∑ _j : Fin (Module.finrank ℝ V), K * ‖v‖ := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
      have h' : |B.repr v j| ≤ ‖v‖ := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ _).trans_eq (B.repr.norm_map v)
      rw [abs_mul,mul_comm]
      exact mul_le_mul (h j) h' (abs_nonneg _) hK
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      have hd : (Module.finrank ℝ V : ℝ) ≤ 16 := by exact_mod_cast hV
      exact mul_le_mul_of_nonneg_right hd (by positivity)

theorem projection_test (X : ι → ℍ) {t K : ℝ} (hK : 0 ≤ K) :
    ∃ d : ℕ, d ≤ 16 ∧ ∃ u : Fin d → Rows ι, (∀ j, ‖u j‖ = 1) ∧
      ∀ Y : Rows ι, Loud t K X Y → ∃ j, K < |t * ⟪u j,Y⟫| := by
  let V := (signals X).range
  let B := stdOrthonormalBasis ℝ V
  refine ⟨_,signal_rank X,fun j => B j,fun j => B.norm_eq_one j,?_⟩
  rintro Y ⟨T,hT⟩
  by_contra! h
  exact (not_lt.mpr (finite_test V hK Y (signal_rank X) B h
    ⟨signals X T,T,rfl⟩)) hT

end TruthMines.Results.WilsonSlabOverlap
