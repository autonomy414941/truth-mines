module
public import TruthMines.Results.MyersPerryRigidity.FramePropagation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Compact control of image frames when the point and its image stay in a compact set. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Returns

variable {D : Tube} {K : Set Vec5}

theorem frame_bound {m : Sym2Field5} {U : Set Vec5} (h : Patch m U)
    (hpos : ∀ z ∈ U, ∀ v : Vec5, v ≠ 0 → 0 < bilinForm5 (m z) v v)
    (hk : IsCompact K) (hi : K ⊆ U) (hne : K.Nonempty) :
    ∃ C, ∀ F, Rigid.Preserves m U F → ∀ x ∈ K, F x ∈ K → ‖fderiv ℝ F x‖ ≤ C := by
  let b := fun z : Vec5 × Vec5 => bilinForm5 (m z.1) z.2 z.2
  let S := Metric.sphere (0 : Vec5) 1
  have hc : ContinuousOn b (K ×ˢ S) := by
    unfold b bilinForm5
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    have hg := (h.hg i j).continuousOn.comp (continuous_fst.continuousOn)
      (show MapsTo Prod.fst (K ×ˢ S) U from fun _ hz => hi hz.1)
    exact (hg.mul ((proj5CLM i).continuous.comp continuous_snd).continuousOn).mul
      ((proj5CLM j).continuous.comp continuous_snd).continuousOn
  have hp : IsCompact (K ×ˢ S) := hk.prod (isCompact_sphere _ _)
  have hn : (K ×ˢ S).Nonempty :=
    hne.prod ⟨basisVec5 0,by simp [S,basisVec5]⟩
  obtain ⟨p,hp',hmin⟩ := hp.exists_isMinOn hn hc
  obtain ⟨q,_,hmax⟩ := hp.exists_isMaxOn hn hc
  have hp₀ : 0 < b p := by
    apply hpos _ (hi hp'.1)
    intro he
    have hs : p.2 ∈ S := hp'.2
    simp [he,S] at hs
  refine ⟨Real.sqrt (b q / b p),fun F hF x hx hy => ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
  intro u hu
  let v := fderiv ℝ F x u
  by_cases hv : v = 0
  · exact (norm_eq_zero.mpr hv).le.trans (Real.sqrt_nonneg _)
  have hn' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hu' : u ∈ S := by simpa [S,Metric.mem_sphere] using hu
  have hv' : ‖v‖⁻¹ • v ∈ S := by simp [S,norm_smul,hn']
  have hm : b p ≤ b (F x,‖v‖⁻¹ • v) := hmin (show (F x,‖v‖⁻¹ • v) ∈ K ×ˢ S from ⟨hy,hv'⟩)
  have hb : b (x,u) ≤ b q := hmax (show (x,u) ∈ K ×ˢ S from ⟨hx,hu'⟩)
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hp₀).mpr
  refine (mul_le_mul_of_nonneg_left hm (sq_nonneg ‖v‖)).trans (le_trans ?_ hb)
  change ‖v‖^2 * bilinForm5 (m (F x)) _ _ ≤ _
  rw [bilinForm5_smul_left,bilinForm5_symm (h.hs _ (hi hy)),bilinForm5_smul_left]
  have he : bilinForm5 (m (F x)) v v = b (x,u) := hF.metric _ (hi hx) u u
  rw [he]
  field_simp
  exact le_rfl

def sample (F G : VecField5) (x : Vec5) : Frame × Frame :=
  (jet F x,jet G (F x))

variable {F G : ℕ → VecField5} {x : Vec5}

theorem compact_samples (hk : IsCompact K) (hi : K ⊆ D.region) (hx : x ∈ K)
    (hf : ∀ n, Motion D (F n)) (hg : ∀ n, Motion D (G n))
    (h₁ : ∀ n, F n x ∈ K) (h₂ : ∀ n, G n (F n x) ∈ K) :
    ∃ (j : Frame × Frame) (φ : ℕ → ℕ), StrictMono φ ∧ j.1.1 ∈ D.region ∧ j.2.1 ∈ D.region ∧
      Tendsto (fun n => sample (F (φ n)) (G (φ n)) x) atTop (𝓝 j) := by
  obtain ⟨C,hC⟩ := frame_bound D.regular D.positive hk hi ⟨_,hx⟩
  let J := K ×ˢ Metric.closedBall (0 : Vec5 →L[ℝ] Vec5) C
  have hc : IsCompact J := hk.prod (isCompact_closedBall _ _)
  have hb {f : VecField5} (hm : Motion D f) {y} (hy : y ∈ K) (hz : f y ∈ K) : jet f y ∈ J :=
    ⟨hz,by rw [Metric.mem_closedBall,dist_zero_right]; exact hC _ hm.toPreserves _ hy hz⟩
  have hm (n) : sample (F n) (G n) x ∈ J ×ˢ J :=
    ⟨hb (hf n) hx (h₁ n),hb (hg n) (h₁ n) (h₂ n)⟩
  obtain ⟨j,hj,φ,hφ,ht⟩ := (hc.prod hc).tendsto_subseq hm
  exact ⟨j,φ,hφ,hi hj.1.1,hi hj.2.1,ht⟩

end Returns

end TruthMines.Results.MyersPerryRigidity
