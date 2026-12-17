module

public import TruthMines.SpinResonance.Tuning
public import TruthMines.SpinResonance.Disorder

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open Set MeasureTheory
open scoped ENNReal

variable {K n : ℕ} {W : ℝ}

/-- Disjoint geometric bands within the allowed disorder range. -/
def scale (i : ℕ) : ℝ := 256 * 4^i

def band (i : ℕ) := Icc (scale i) (2 * scale i)

theorem scale_min (i : ℕ) : 256 ≤ scale i := by
  unfold scale
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := i)]

theorem scale_pos (i : ℕ) : 0 < scale i := by linarith [scale_min i]

theorem scale_max (h : 512*4^K ≤ W) (i : Fin K) : 2*scale i.val ≤ W := by
  unfold scale
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) i.isLt.le
  linarith

theorem band_sep {i j : ℕ} (h : i < j) : 2*scale i < scale j := by
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.succ_le_of_lt h)
  rw [pow_succ] at he
  unfold scale
  linarith [show (0:ℝ) < 4^i by positivity]

def shield (W : ℝ) (m : ℕ) : Set (Fin m → ℝ) := univ.pi fun _ => Icc (W/2) W

def box (W : ℝ) (k : Fin n → Fin K) : Set (Background n) :=
  (univ.pi fun i => band (k i).val) ×ˢ
    shield W (buffer n) ×ˢ shield W (buffer n) ×ˢ Icc 0 1

/-- A transmission budget for this box, held fixed in the projection. -/
def width (k : Fin n → Fin K) : ℝ := (∏ i, (4 * scale (k i).val)⁻¹) / 128

def trial (W : ℝ) (k : Fin n → Fin K) : Set (Fields n) :=
  (Prod.fst ⁻¹' box W k) ∩ strip n (width k)

/-- Explicit measurable event depending only on 5n+6 consecutive fields. -/
def success (W : ℝ) (K n : ℕ) : Set (Fields n) := ⋃ k : Fin n → Fin K, trial W k

theorem box_measurable (W : ℝ) (k : Fin n → Fin K) : MeasurableSet (box W k) := by
  have hs : MeasurableSet (shield W (buffer n)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  exact (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).prod (hs.prod (hs.prod measurableSet_Icc))

theorem trial_measurable (W : ℝ) (k : Fin n → Fin K) : MeasurableSet (trial W k) :=
  ((box_measurable W k).preimage measurable_fst).inter (strip_closed _).measurableSet

theorem success_measurable (W : ℝ) (K n : ℕ) : MeasurableSet (success W K n) :=
  MeasurableSet.iUnion (trial_measurable W)

theorem trial_disjoint (W : ℝ) : Pairwise (fun i j : Fin n → Fin K =>
    Disjoint (trial W i) (trial W j)) := by
  intro i j hij
  refine disjoint_left.mpr ?_
  intro f hi hj
  apply hij
  funext t
  have h₁ : f.1.1 t ∈ band (i t).val := mem_univ_pi.mp hi.1.1 t
  have h₂ : f.1.1 t ∈ band (j t).val := mem_univ_pi.mp hj.1.1 t
  rcases lt_trichotomy (i t).val (j t).val with h | h | h
  · exact False.elim ((band_sep h).not_ge (h₂.1.trans h₁.2))
  · exact Fin.ext h
  · exact False.elim ((band_sep h).not_ge (h₁.1.trans h₂.2))

theorem width_bounds (k : Fin n → Fin K) : 0 < width k ∧ width k ≤ 1 := by
  have hp := scale_pos
  constructor
  · exact div_pos (Finset.prod_pos fun i _ => inv_pos.mpr (mul_pos (by norm_num) (hp _))) (by norm_num)
  · have h : (∏ i, (4 * scale (k i).val)⁻¹) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => inv_nonneg.mpr (by linarith [hp (k i).val]))
        (fun i _ => inv_le_one_of_one_le₀ (by linarith [scale_min (k i).val]))
    unfold width
    linarith

theorem success_resonant (hs : 512*4^K ≤ W) {f : Fields n} (hf : f ∈ success W K n) :
    Resonance W f := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp hf
  have hb : f.1 ∈ box W k := hk.1
  have hi (i : Fin n) : f.1.1 i ∈ band (k i).val := mem_univ_pi.mp hb.1 i
  obtain ⟨e,he,h₁,h₂⟩ := hk.2
  refine ⟨fun i => ⟨(scale_min _).trans (hi i).1, (hi i).2.trans (scale_max hs _)⟩,
    fun i => (mem_univ_pi.mp hb.2.1 i).1, fun i => (mem_univ_pi.mp hb.2.2.1 i).1,
    e, he, h₁, h₂.trans ?_⟩
  rw [width, coupling, ← Fin.prod_univ_eq_prod_range]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.prod_le_prod₀
  · exact fun i _ => inv_nonneg.mpr (by linarith [scale_pos (k i).val])
  · intro i _
    rw [extend_val]
    exact inv_anti₀ (by linarith [(hi i).1, scale_min (k i).val])
      (by linarith [(hi i).2, scale_min (k i).val])

end TruthMines.SpinResonance
