module

public import TruthMines.Core.Analysis.TransportDual.DiracMixture
public import TruthMines.Results.SlicingSharpness.PileBounds

/-!
# A uniform lower bound at the far end of the adjustment
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {d m N : ℕ} [NeZero d] {V : Submodule ℝ (Space d)} {q : ℝ}

lemma unit_mass (d m : ℕ) [NeZero d] (hq : 1 < q) (hN : 0 < N) :
    share q ≤ (pile d m q N true).real {x | 1 ≤ ‖x‖} := by
  have he : (component d m q N 0 true).real {x | 1 ≤ ‖x‖} = 1 := by
    refine (measureReal_congr (t := univ) ?_).trans probReal_univ
    filter_upwards [band_coords d (radius 0) (spacing_pos m q N 0).le (2*m) true] with x hx
    have hl : 1 ≤ coord x := by simpa [start,radius] using hx.1
    have hu := coord_lip x 0
    rw [coord_zero,sub_zero,dist_zero_right] at hu
    exact propext ⟨fun _ => trivial,fun _ => hl.trans ((le_abs_self _).trans hu)⟩
  rw [pile_real m N hq true _ (by simp)]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
    mass q i * (component d m q N i true).real {x | 1 ≤ ‖x‖})
    (fun i _ => mul_nonneg (mass_pos_of_pos (zero_lt_one.trans hq) i).le measureReal_nonneg) (Finset.mem_range.mpr hN))
  simp [he,mass,residue,radius]

def basePrice (m : ℕ) (q : ℝ) :=
  absolute ^ critical m q * lossFactor q * (extent (2*m)^q)^(1-mix m q)

lemma basePrice_pos (m : ℕ) (hq : 1 < q) : 0 < basePrice m q := by
  have ha := zero_lt_one.trans_le absolute_ge
  have hf : 0 < lossFactor q := div_pos (by linarith) (by linarith)
  have he := extent_pos (2*m)
  unfold basePrice
  positivity

def limitSize (m : ℕ) (q : ℝ) := (share q / basePrice m q) ^ (mix m q)⁻¹

lemma limitSize_pos (m : ℕ) (hq : 1 < q) : 0 < limitSize m q :=
  Real.rpow_pos_of_pos (div_pos (share_pos_of_pos (zero_lt_one.trans hq)) (basePrice_pos m hq)) _

theorem anchor (hm : 0 < m) (hd : m < d) (hv : Module.finrank ℝ V = m)
    (hq : 1 < q) (hN : 0 < N) :
    limitSize m q ≤ average (pile d m q N true) (Measure.dirac 0) V := by
  have hμ := pile_prob d m hq N true
  have h₁ := pile_tails d m hq N true
  have h₂ : Tails (Measure.dirac (0:Space d)) q (extent (2*m)^q) := by
    simpa [diracMixture] using (diracMixture_tails h₁ (show (0:ℝ) ∈ Icc 0 1 by simp))
  obtain ⟨γ,hγ,hl,hr,hw⟩ := weak_endpoint hm hd hv hq h₁ h₂
  have h0 : ∀ᵐ z ∂γ, z.2 = 0 := by
    apply ae_of_ae_map measurable_snd.aemeasurable (p := fun y => y = 0)
    change ∀ᵐ y ∂γ.snd, y = 0
    rw [hr]
    simp
  have hM : (pile d m q N true).real {x | 1 ≤ ‖x‖} = γ.real {z | 1 ≤ dist z.1 z.2} := by
    rw [← hl,Measure.real_def,Measure.fst_apply (measurableSet_le (by fun_prop) (by fun_prop))]
    apply measureReal_congr
    filter_upwards [h0] with z hz
    simp [hz]
  have h := hw 1 one_pos
  rw [Real.one_rpow,one_mul,← hM] at h
  rw [limitSize,Real.rpow_inv_le_iff_of_pos (div_pos (share_pos_of_pos (zero_lt_one.trans hq)) (basePrice_pos m hq)).le
    (average_nn V (h₁.first hq) (h₂.first hq)) (mix_pos m hq),div_le_iff₀' (basePrice_pos m hq)]
  exact (unit_mass d m hq hN).trans h

end TruthMines.SlicingSharpness
