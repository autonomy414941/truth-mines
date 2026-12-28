/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.Statement

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

abbrev Grad4 := Vec4 →L[ℝ] ℝ
abbrev Hess4 := Vec4 →L[ℝ] Grad4

/-- The compact horizon is joined by finitely many actual smooth ambient
curves, with a uniform speed bound, not by a global coordinate chart. -/
structure BoundedPath4 (K : Set Vec4) (L : ℝ) (p q : Vec4) where
  curve : ℝ→Vec4
  velocity : ℝ→Vec4
  start_eq : curve 0=p
  end_eq : curve 1=q
  maps : MapsTo curve (Icc (0:ℝ) 1) K
  deriv : ∀ t∈Icc (0:ℝ) 1, HasDerivAt curve (velocity t) t
  speed : ∀ t∈Icc (0:ℝ) 1, ‖velocity t‖≤L

structure ThreePaths4 (K : Set Vec4) (L : ℝ) (p q : Vec4) where
  mid1 : Vec4
  mid2 : Vec4
  first : BoundedPath4 K L p mid1
  second : BoundedPath4 K L mid1 mid2
  third : BoundedPath4 K L mid2 q

lemma pathGradient_bound {U K : Set Vec4} (hU : IsOpen U) (hKU : K⊆U)
    {f : Vec4→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {C : Vec4→Grad4→L[ℝ] Hess4} {R : Vec4→Hess4}
    {c δ L d : ℝ} (hc : 0≤c) (hδ : 0≤δ) (_hL : 0≤L)
    (hC : ∀ x∈K, ∀ v : Grad4, ‖C x v‖≤c*‖v‖) (hR : ∀ x∈K, ‖R x‖≤δ)
    (heq : ∀ x∈K, fderiv ℝ (fderiv ℝ f) x=C x (fderiv ℝ f x)+R x)
    {p q : Vec4} (P : BoundedPath4 K L p q) (hp : ‖fderiv ℝ f p‖≤d) :
    ‖fderiv ℝ f q‖≤gronwallBound d (c*L) (δ*L) 1 := by
  let G : ℝ→Grad4 := fun t => fderiv ℝ f (P.curve t)
  let V : ℝ→Grad4 := fun t => fderiv ℝ (fderiv ℝ f) (P.curve t) (P.velocity t)
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by simp)
  have hG (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt G (V t) t :=
    ((hdf.contDiffAt (hU.mem_nhds (hKU (P.maps ht)))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (P.deriv t ht)
  have hGc : ContinuousOn G (Icc (0:ℝ) 1) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hbound (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖V t‖≤(c*L)*‖G t‖+δ*L := by
    have ht' : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
    have hh := P.maps ht'
    calc
      ‖V t‖≤‖fderiv ℝ (fderiv ℝ f) (P.curve t)‖*‖P.velocity t‖ :=
        (fderiv ℝ (fderiv ℝ f) (P.curve t)).le_opNorm _
      _≤(c*‖G t‖+δ)*‖P.velocity t‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [heq _ hh]
        calc
          ‖C (P.curve t) (fderiv ℝ f (P.curve t))+R (P.curve t)‖≤
              ‖C (P.curve t) (G t)‖+‖R (P.curve t)‖ := by
            change ‖C (P.curve t) (G t)+R (P.curve t)‖≤_
            exact norm_add_le (C (P.curve t) (G t)) (R (P.curve t))
          _≤c*‖G t‖+δ :=
            add_le_add (hC _ hh (G t)) (hR _ hh)
      _≤(c*‖G t‖+δ)*L := mul_le_mul_of_nonneg_left (P.speed t ht') (add_nonneg (mul_nonneg hc (norm_nonneg _)) hδ)
      _=(c*L)*‖G t‖+δ*L := by ring
  have h0 : ‖G 0‖≤d := by simpa [G,P.start_eq] using hp
  have hend := norm_le_gronwallBound_of_norm_deriv_right_le hGc
      (fun t ht => (hG t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) h0 hbound 1
      ⟨zero_le_one,le_rfl⟩
  simpa [G,P.end_eq] using hend

lemma pathValue_bound {U K : Set Vec4} (hU : IsOpen U) (hKU : K⊆U)
    {f : Vec4→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {L B : ℝ} (hB : 0≤B) (hG : ∀ x∈K, ‖fderiv ℝ f x‖≤B)
    {p q : Vec4} (P : BoundedPath4 K L p q) :
    ‖f q-f p‖≤B*L := by
  let F := fun t => f (P.curve t)
  let G := fun t => fderiv ℝ f (P.curve t) (P.velocity t)
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt F (G t) t :=
    ((hf.contDiffAt (hU.mem_nhds (hKU (P.maps ht)))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (P.deriv t ht)
  have hnorm (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖G t‖≤B*L := by
    have ht' : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
    exact ((fderiv ℝ f (P.curve t)).le_opNorm _).trans
      (mul_le_mul (hG _ (P.maps ht')) (P.speed t ht') (norm_nonneg _) hB)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hd t ht).hasDerivWithinAt) hnorm
  simpa [F,P.start_eq,P.end_eq] using hh

lemma gronwallBound_hom_scale (d k e δ : ℝ) :
    gronwallBound (d*δ) k (e*δ) 1=gronwallBound d k e 1*δ := by
  by_cases hk : k=0
  · subst k
    simp [gronwallBound_K0]
    ring
  · rw [gronwallBound_of_K_ne_0 hk,gronwallBound_of_K_ne_0 hk]
    ring

lemma pathGradient_global_bound {U K : Set Vec4} (hU : IsOpen U) (hKU : K⊆U)
    (hK : IsCompact K) (hn : K.Nonempty) {r : Vec4→Vec4} (hr : MapsTo r U K)
    {f : Vec4→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hfr : ∀ q∈U, f (r q)=f q)
    {C : Vec4→Grad4→L[ℝ] Hess4} {R : Vec4→Hess4}
    {c δ L : ℝ} (hc : 0≤c) (hδ : 0≤δ) (hL : 0≤L)
    (hC : ∀ x∈K, ∀ v : Grad4, ‖C x v‖≤c*‖v‖) (hR : ∀ x∈K, ‖R x‖≤δ)
    (heq : ∀ x∈K, fderiv ℝ (fderiv ℝ f) x=C x (fderiv ℝ f x)+R x)
    (hpath : ∀ p∈K, ∀ q∈K, Nonempty (ThreePaths4 K L p q)) :
    let B₁ := gronwallBound 0 (c*L) L 1
    let B₂ := gronwallBound B₁ (c*L) L 1
    let B₃ := gronwallBound B₂ (c*L) L 1
    ∀ q∈K, ‖fderiv ℝ f q‖≤B₃*δ := by
  dsimp only
  obtain ⟨p,hp,hmax⟩ := hK.exists_isMaxOn hn (hf.continuousOn.mono hKU)
  have hmax' : IsLocalMax f p := by
    filter_upwards [hU.mem_nhds (hKU hp)] with y hy
    rw [←hfr y hy]
    exact hmax (hr hy)
  have hz : fderiv ℝ f p=0 := hmax'.fderiv_eq_zero
  intro q hq
  let P := Classical.choice (hpath p hp q hq)
  have h1 := pathGradient_bound hU hKU hf hc hδ hL hC hR heq P.first (by rw [hz,norm_zero])
  have h1' : ‖fderiv ℝ f P.mid1‖≤gronwallBound (0*δ) (c*L) (L*δ) 1 := by
    simpa only [zero_mul,mul_comm δ L] using h1
  rw [gronwallBound_hom_scale] at h1'
  have h2 := pathGradient_bound hU hKU hf hc hδ hL hC hR heq P.second h1'
  rw [mul_comm δ L,gronwallBound_hom_scale] at h2
  have h3 := pathGradient_bound hU hKU hf hc hδ hL hC hR heq P.third h2
  rw [mul_comm δ L,gronwallBound_hom_scale] at h3
  exact h3

lemma pathValue_global_bound {U K : Set Vec4} (hU : IsOpen U) (hKU : K⊆U)
    {f : Vec4→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {L B : ℝ} (hB : 0≤B) (hG : ∀ x∈K, ‖fderiv ℝ f x‖≤B)
    {p q : Vec4} (P : ThreePaths4 K L p q) :
    ‖f q-f p‖≤3*B*L := by
  have h1 := pathValue_bound hU hKU hf hB hG P.first
  have h2 := pathValue_bound hU hKU hf hB hG P.second
  have h3 := pathValue_bound hU hKU hf hB hG P.third
  calc
    ‖f q-f p‖=‖(f q-f P.mid2)+(f P.mid2-f P.mid1)+(f P.mid1-f p)‖ := by congr 1; ring
    _≤‖f q-f P.mid2‖+‖f P.mid2-f P.mid1‖+‖f P.mid1-f p‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _≤3*B*L := by linarith

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
