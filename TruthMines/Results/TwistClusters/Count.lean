module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistClusters.Tests

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line)

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # The local counting argument for a product with a common mean bound -/

open Metric

variable {ι : Type*} {S : Finset ι} {f g : ι → ℂ → ℂ} {t L M κ D r c σ h : ℝ}

private theorem near_point {f g : ℂ → ℂ} (hf : Multiple f g) (hr : 0 < r)
    {k : ℕ} (hk : 1 ≤ k) (hh : h ≤ r) (hcl : Cluster f σ t h k)
    (hfar : ¬ Far g (σ+10*r) t r) (hgood : 1/2 ≤ ‖g (line (σ+5*r) t)‖) :
    ∃ z : ℂ, dist z (line (σ+5*r) t) ≤ 12*r ∧
      Real.exp (k * Real.log 2) / 4 ≤ ‖g z - 1‖ := by
  obtain ⟨Z,hz,hc⟩ := hcl
  rw [show 12*r = 2*(6*r) by ring]
  refine hf.large hk hc (by positivity) (fun w hw => ?_) hgood
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hz w hw
  have hw' : w.re < σ + 10*r := lt_of_not_ge fun he =>
    hfar ⟨w,hf.zero h₀,he,h₂,h₃.trans hh⟩
  have h : |w.re-(σ+5*r)| ≤ 5*r := abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨h₀,within (by linarith)⟩

private theorem split_card (S : Finset ι) (P : ι → Prop) [DecidablePred P]
    {A B : ℝ} (ha : ((S.filter P).card : ℝ) ≤ A)
    (hb : ((S.filter (fun i => ¬ P i)).card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ A+B := by
  rw [← card_filter_add_card_filter_not (s := S) P,Nat.cast_add]
  exact add_le_add ha hb

theorem Envelope.count (e : Envelope g S t L M κ D)
    (hf : ∀ i ∈ S, Multiple (f i) (g i)) (hs : 1/2 ≤ σ) (hs' : σ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (hc : 0 < c) (hr : 0 < r) (hr' : r ≤ 1/64)
    (hscale : r*L = c*k) (hgap : (29*D+κ)*c ≤ Real.log 2)
    (hh : h ≤ r) (hz : ∀ i ∈ S, Cluster (f i) σ t h k) :
    (S.card : ℝ) ≤ (fee κ c + 68) * cost M κ L σ r := by
  let P := fun i => Far (g i) (σ+10*r) t r
  let U := S.filter (fun i => ¬ P i)
  let Q := fun i => ‖g i (line (σ+5*r) t)‖ < 1/2
  have hl : c ≤ r*L := by
    rw [hscale]
    exact le_mul_of_one_le_right hc.le (by exact_mod_cast hk)
  rw [add_mul,show (68:ℝ) = 4 + 64 by norm_num,add_mul]
  refine split_card S P ((e.restrict (filter_subset _ _)).far hr hr' hc hl hs
    (fun _ hi => (mem_filter.mp hi).2)) ?_
  have eu := e.restrict (show U ⊆ S from filter_subset _ _)
  refine split_card U Q ((eu.restrict (filter_subset _ _)).small hr hr' hs hs'
    (fun _ hi => (mem_filter.mp hi).2)) ?_
  refine (eu.restrict (filter_subset _ _)).big hr hr' hs hs' (k := k) ?_ ?_
  · rw [hscale,← mul_assoc,mul_comm (k : ℝ)]
    exact mul_le_mul_of_nonneg_right hgap (by positivity)
  intro i hi
  obtain ⟨hi,hq⟩ := mem_filter.mp hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  exact near_point (hf i hi) hr hk hh (hz i hi) hp (le_of_not_gt hq)

end TruthMines.Results.TwistClusters
