/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.AdditiveWindow
public import TruthMines.Results.TripleProductFiberObstruction.ChartMatrices

/-!
# Uniformity of the two pivot averages

First choose a common frequency window for the two Whittaker families.
Shrink the GL₂ lift *after* that choice so that every right translation
in the whole averaging box still lies in the required compact level.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open Matrix Topology Filter
open scoped NNReal

open scoped Classical

variable {D : InducingData} (W : Probes D)

private lemma window_subset {A : Set Kˣ} (hA : A ∈ 𝓝 1) :
    ∃ R : ℝ≥0, 1 ≤ R ∧ window R ⊆ A := by
  rw [Units.isOpenEmbedding_val.isEmbedding.isInducing.nhds_eq_comap] at hA
  obtain ⟨s,hs,hsA⟩ := mem_comap.mp hA
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp hs
  let R : ℝ≥0 := ⟨max 1 ε⁻¹,le_max_of_le_left zero_le_one⟩
  have hr : 1 ≤ (R : ℝ) := le_max_left _ _
  refine ⟨R,hr,fun x hx => hsA (hεs ?_)⟩
  rw [Metric.mem_ball,dist_eq_norm]
  change ‖(x : K)-1‖ < ε
  have hi := (mul_inv_lt_iff₀ hε).mp
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right 1 ε⁻¹) (norm_nonneg _))
      (show ‖(x : K)-1‖ * max 1 ε⁻¹ < 1 from hx))
  simpa using hi

private lemma right_level (R : ℝ≥0) :
    ∀ᶠ h in 𝓝 (1 : G 2), ∀ w : ↥(box R), ∀ p y,
      W.aux p (y * h * upper w.val) = W.aux p (y * upper w.val) := by
  obtain ⟨s,hs,ho,h1⟩ := mem_nhds_iff.mp W.aux_level
  let f (a : G 2 × ↥(box R)) := (upper a.2.val)⁻¹ * a.1 * upper a.2.val
  have hc : Continuous f := by
    have hu := upper_continuous.comp
      (continuous_subtype_val.comp (continuous_snd (X := G 2) (Y := ↥(box R))))
    exact (hu.inv.mul continuous_fst).mul hu
  obtain ⟨A,B,ha,_,ha₁,hb,h⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : G 2)))
    (isCompact_univ (X := ↥(box R))) (ho.preimage hc) (by
      rintro ⟨y,w⟩ ⟨hy,_⟩
      obtain rfl := Set.mem_singleton_iff.mp hy
      simpa [f] using h1)
  filter_upwards [ha.mem_nhds (ha₁ rfl)] with y hy
  intro w p g
  have hl := hs (h (show (y,w) ∈ A ×ˢ B from ⟨hy,hb (Set.mem_univ w)⟩)) p (g * upper w.val)
  change W.aux p (g * upper w.val * ((upper w.val)⁻¹ * y * upper w.val)) = _ at hl
  simpa only [mul_assoc, mul_inv_cancel_left] using hl

private lemma averaged (R : ℝ≥0) :
    ∀ᶠ h in 𝓝 (1 : G 2), ∀ p g x t,
      kernel D W R R p g h x t =
        (if t ∈ window R then W.main p (argument (diag x 1 * h) t * g) else 0) *
        (if x ∈ window R then W.aux p (diag x 1) else 0) := by
  filter_upwards [right_level W R] with h hh
  intro p g x t
  have hm (y : G 2) (w : ↥(box R)) :
      W.main p (argument y t * (root w.val * g)) =
      D.ψ ((t : K) * w.val) * W.main p (argument y t * g) := by
    rw [← mul_assoc,argument_root,mul_assoc,W.main_root]
  have ha (w : ↥(box R)) : W.aux p (diag x 1 * h * upper w.val) =
      D.ψ (-(x : K) * w.val) * W.aux p (diag x 1) := by
    rw [hh,diag_upper,W.aux_root,neg_mul]
  simp only [kernel]
  rw [shifted_eq D R (φ := fun w => W.main p
    (argument (diag x 1 * h) t * (root w * g))) (hm (diag x 1 * h)),
    shifted_eq D R (φ := fun w => W.aux p (diag x 1 * h * upper w)) ha]
  rw [show (-1 : K) + t = (t : K)-1 by ring,show 1 + -(x : K) = -((x : K)-1) by ring,
    norm_neg]
  rfl

private lemma near_one :
    ∀ᶠ z : (Kˣ × Kˣ) × (G 4 × G 2) in 𝓝 1, ∀ p,
      W.main p (argument (diag z.1.1 1 * z.2.2) z.1.2 * z.2.1) = 1 ∧
      W.aux p (diag z.1.1 1) = 1 ∧ ‖(GeneralLinearGroup.det z.2.2 : K)‖ = 1 := by
  let A := (Kˣ × Kˣ) × (G 4 × G 2)
  let d (z : A) := diag z.1.1 1
  let m (z : A) := argument (d z * z.2.2) z.1.2 * z.2.1
  let n (z : A) := (GeneralLinearGroup.det z.2.2 : K)
  have hd : Continuous d := diag_continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_const)
  have hm : Continuous m := (argument_continuous.comp
    ((hd.mul (continuous_snd.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst))).mul (continuous_fst.comp continuous_snd)
  have hn : Continuous n := (Units.continuous_val.comp
    (continuous_snd.comp continuous_snd)).matrix_det
  have hd₁ : d 1 = 1 := diag_one
  have hm₁ : m 1 = 1 := by
    change argument (d 1 * 1) 1 * 1 = _
    rw [hd₁,mul_one,mul_one,argument_one]
  have hn₁ : n 1 = 1 := by simp [n]
  have ht := hd.tendsto 1
  have hu := hm.tendsto 1
  have hv := (hn.sub (continuous_const (y := (1 : K)))).norm.tendsto 1
  rw [hd₁] at ht
  rw [hm₁] at hu
  change Tendsto (fun z => ‖n z - 1‖) (𝓝 (1 : A)) (𝓝 ‖n 1 - 1‖) at hv
  rw [hn₁,sub_self,norm_zero] at hv
  filter_upwards [ht.eventually W.aux_level,hu.eventually W.main_one,
      hv.eventually (gt_mem_nhds zero_lt_one)] with z hz hy hn'
  intro p
  have ha := hz p 1
  rw [one_mul,W.aux_one] at ha
  exact ⟨hy p,ha,TruthMines.Results.SelfDualConverseSharpness.norm_one_of_norm_sub_one_lt hn'⟩

public theorem kernel_localization :
    ∃ R : ℝ≥0, 1 ≤ R ∧ ∀ᶠ z : G 4 × G 2 in 𝓝 1,
      ‖(GeneralLinearGroup.det z.2 : K)‖ = 1 ∧
      ∀ p x t, kernel D W R R p z.1 z.2 x t =
        if x ∈ window R ∧ t ∈ window R then 1 else 0 := by
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (near_one W)
  obtain ⟨X,hX,T,hT,hXT⟩ := mem_nhds_prod_iff.mp hA
  obtain ⟨R,hr,hs⟩ := window_subset (inter_mem hX hT)
  refine ⟨R,hr,?_⟩
  filter_upwards [hB, (continuous_snd.tendsto (1 : G 4 × G 2)).eventually
    (averaged W R)] with z hz ha
  refine ⟨(hAB (show (1,z) ∈ A ×ˢ B from ⟨mem_of_mem_nhds hA,hz⟩)
    (1 : Label)).2.2,?_⟩
  intro p x t
  rw [ha]
  by_cases hx : x ∈ window R
  · by_cases ht : t ∈ window R
    · have h := hAB (show ((x,t),z) ∈ A ×ˢ B from
        ⟨hXT ⟨(hs hx).1,(hs ht).2⟩,hz⟩) p
      simp only at h
      simp [ht,hx,h.1,h.2.1]
    · simp [ht]
  · simp [hx]

end TruthMines.Results.TripleProductFiberObstruction.Chart
