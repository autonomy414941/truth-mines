module

public import TruthMines.Results.MorreyFlatRowSupport.ForestValue
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! Transport as a tagged node operation preserving the old measure and
adding exactly one correcting leaf on the prescribed first row. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport
namespace ForestNode

variable {P K : Set Row} {b : Row}

theorem singular_correction {b p q z : Row} {w m : ℝ}
    (hz : area (p-b) (q-z) = 0) :
    (rows p q - rows b (correctionRow w m q z)).det = 0 := by
  rw [rows_sub_rows,← area_eq_det]
  simp only [area,correctionRow,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul] at *
  linear_combination (1+w/(m-w))*hz

def dilute (hP : Convex ℝ P) (hK : Convex ℝ K) (hb : b ∈ P)
    (x : ForestNode P K b) (z : Row) (m : ℝ) (hm : x.w < m)
    (hz : area (x.p-b) (x.q-z) = 0) (hy : correctionRow x.w m x.q z ∈ K) :
    ForestNode P K b :=
  merge hP hK x (flat hb (m-x.w) (sub_pos.mpr hm) _ hy) (singular_correction hz)

theorem dilute_data (hP : Convex ℝ P) (hK : Convex ℝ K) (hb : b ∈ P)
    (x : ForestNode P K b) (z : Row) (m : ℝ) (hm : x.w < m)
    (hz : area (x.p-b) (x.q-z) = 0) (hy : correctionRow x.w m x.q z ∈ K) :
    let y := dilute hP hK hb x z m hm hz hy
    y.μ = x.μ ∧ y.n = x.n ∧ y.k = x.k+1 ∧ y.w = m ∧
      y.q = z ∧ y.p = transportedFirst x.w m b x.p ∧ y.value = x.value := by
  dsimp only
  have hw := x.hw
  have hm₀ : m ≠ 0 := ne_of_gt (hw.trans hm)
  have hd : m-x.w ≠ 0 := ne_of_gt (sub_pos.mpr hm)
  have he : x.w+(m-x.w)=m := by ring
  refine ⟨by simp [dilute,merge,flat],by simp [dilute,merge,flat],rfl,he,?_,?_,?_⟩
  · ext j
    simp only [dilute,merge,flat,avg,he,correctionRow,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  · ext j
    simp only [dilute,merge,flat,avg,he,transportedFirst,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  · funext s
    let f := flat hb (m-x.w) (sub_pos.mpr hm) (correctionRow x.w m x.q z) hy
    have hd' : (rows x.p x.q - rows f.p f.q).det = 0 := singular_correction hz
    calc
      _ = x.value s + f.value s := value_add_of_rankOne hP hK x f hd' s
      _ = x.value s := by simp [f]

end ForestNode
end TruthMines.Results.MorreyFlatRowSupport
end
