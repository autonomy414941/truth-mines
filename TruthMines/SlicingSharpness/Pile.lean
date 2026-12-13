module

public import TruthMines.SlicingSharpness.Parameters

/-!
# Mixing bands on dyadically separated radii
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {d m N i : ℕ} [NeZero d] {q : ℝ}

def component (d : ℕ) [NeZero d] (m : ℕ) (q : ℝ) (N i : ℕ) (b : Bool) :=
  band d (radius i) (spacing m q N i) (2*m) b

def pile (d : ℕ) [NeZero d] (m : ℕ) (q : ℝ) (N : ℕ) (b : Bool) :=
  (∑ i ∈ Finset.range N, ENNReal.ofReal (mass q i) • component d m q N i b) +
    ENNReal.ofReal (residue q N) • Measure.dirac (0:Space d)

instance component_prob (d : ℕ) [NeZero d] (m : ℕ) (q : ℝ) (N i : ℕ) (b : Bool) :
    IsProbabilityMeasure (component d m q N i b) := by unfold component; infer_instance

lemma pile_prob (d : ℕ) [NeZero d] (m : ℕ) (hq : 1 < q) (N : ℕ) (b : Bool) :
    IsProbabilityMeasure (pile d m q N b) := by
  constructor
  have hp (i : ℕ) (_ : i ∈ Finset.range N) : 0 ≤ mass q i := (mass_pos hq _).le
  simp only [pile,Measure.add_apply,Measure.finsetSum_apply,Measure.smul_apply,measure_univ,
    smul_eq_mul,mul_one,← ENNReal.ofReal_sum_of_nonneg hp,← ENNReal.ofReal_add
    (Finset.sum_nonneg hp) (residue_pos ..).le,mass_sum,ENNReal.ofReal_one]

lemma ae_pile {p : Space d → Prop} {b : Bool} (h0 : p 0)
    (h : ∀ i < N, ∀ᵐ x ∂component d m q N i b, p x) :
    ∀ᵐ x ∂pile d m q N b, p x := by
  rw [pile,ae_add_measure_iff,ae_finsetSum_measure_iff]
  exact ⟨fun i hi => Measure.ae_smul_measure (h i (Finset.mem_range.mp hi)) _,
    Measure.ae_smul_measure (by simpa using h0) _⟩

lemma component_inside (d : ℕ) [NeZero d] (m : ℕ) (hq : 1 < q) (hi : i < N) (b : Bool) :
    Inside (component d m q N i b) (extent (2*m) * radius i) := by
  have he : max |radius i| |spacing m q N i| = radius i := by
    rw [abs_of_pos (radius_pos' _),abs_of_pos (spacing_pos ..)]
    exact max_eq_left (by linarith [spacing_small m hq hi,radius_pos' i])
  simpa only [he,component] using band_inside d (radius i) (spacing m q N i) (2*m) b

lemma pile_inside (d : ℕ) [NeZero d] (m : ℕ) (hq : 1 < q) (N : ℕ) (b : Bool) :
    Inside (pile d m q N b) (extent (2*m) * radius N) := by
  refine ae_pile (by rw [norm_zero]; exact (mul_pos (extent_pos _) (radius_pos' _)).le)
    (fun i hi => ?_)
  filter_upwards [component_inside d m hq hi b] with x hx using
    hx.trans (mul_le_mul_of_nonneg_left (radius_mono hi.le) (extent_pos _).le)

lemma pile_integral (m N : ℕ) (hq : 1 < q) (b : Bool) {f : Space d → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂pile d m q N b) =
      (∑ i ∈ Finset.range N, mass q i * ∫ x, f x ∂component d m q N i b) + residue q N * f 0 := by
  have hi (i : ℕ) (hi : i ∈ Finset.range N) :
      Integrable f (ENNReal.ofReal (mass q i) • component d m q N i b) :=
    ((component_inside d m hq (Finset.mem_range.mp hi) b).int hf).smul_measure ENNReal.ofReal_ne_top
  rw [pile,integral_add_measure (integrable_finsetSum_measure.mpr hi)
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top),
    integral_finsetSum_measure hi]
  simp only [integral_smul_measure,smul_eq_mul,integral_dirac,
    ENNReal.toReal_ofReal (mass_pos hq _).le,ENNReal.toReal_ofReal (residue_pos ..).le]

lemma pile_real (m N : ℕ) (hq : 1 < q) (b : Bool) (s : Set (Space d)) (h : 0 ∉ s) :
    (pile d m q N b).real s =
      ∑ i ∈ Finset.range N, mass q i * (component d m q N i b).real s := by
  simp only [Measure.real_def,pile,Measure.add_apply,Measure.finsetSum_apply,
    Measure.smul_apply,smul_eq_mul]
  rw [Measure.dirac_apply,indicator_of_notMem h,mul_zero,add_zero,ENNReal.toReal_sum
    (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mass_pos hq _).le]

end TruthMines.SlicingSharpness
