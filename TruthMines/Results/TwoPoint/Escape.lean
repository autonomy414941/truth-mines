module

public import TruthMines.Results.TwoPoint.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Pencils based at escaping points tend to a parallel projection -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.TwoPoint

def dot (a : Plane) := proj a.1 a.2

@[fun_prop] theorem continuous_dot : Continuous (fun z : Plane × Plane => dot z.1 z.2) := by
  unfold dot proj
  fun_prop

theorem dot_pos (w : Plane) (hw : ‖w‖ = 1) : 0 < dot w w := by
  have hn : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
    by_contra! h
    simp [Prod.norm_def, h.1, h.2] at hw
  unfold dot proj
  rcases hn with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg w.1, sq_nonneg w.2]

def Based (S : Set Plane) (a b : Plane) :=
  a ≠ 0 ∧ ∃ p ∈ S, dot a p = 0 ∧ dot b p + 1 = 0

def perp (w : Plane) : Plane := (w.2,-w.1)

theorem based_normalize {S : Set Plane} {p : Plane} (hp : p ∈ S) (hn : 0 < ‖p‖)
    {w : Plane} (hw : w = ‖p‖⁻¹ • p) (h₁ : ‖w‖ = 1) :
    Based S (perp w) ((-‖p‖⁻¹ / dot w w) • w) := by
  have hz : perp w ≠ 0 := by
    intro he
    have hu : w.2 = 0 := congr_arg Prod.fst he
    have hv : -w.1 = 0 := congr_arg Prod.snd he
    simp [Prod.norm_def, hu, neg_eq_zero.mp hv] at h₁
  have hsmul (r : ℝ) (v : Plane) : r • v = (r * v.1, r * v.2) := rfl
  refine ⟨hz,p,hp,?_,?_⟩
  · rw [hw]
    simp only [dot, proj, perp, hsmul]
    ring
  · have hh := (dot_pos w h₁).ne'
    have he : p = ‖p‖ • w := by rw [hw, smul_inv_smul₀ hn.ne']
    calc
      _ = (-‖p‖⁻¹ / dot w w) * ‖p‖ * dot w w + 1 := by
        conv_lhs => arg 1; arg 2; rw [he]
        simp only [dot, proj, hsmul]
        ring
      _ = 0 := by field_simp; ring

theorem IsTwoPoint.escape {S : Set Plane} (hs : IsTwoPoint S) :
    ∃ (a b : ℕ → Plane) (u : Plane), ‖u‖ = 1 ∧ Tendsto a atTop (𝓝 u) ∧
      Tendsto b atTop (𝓝 0) ∧ ∀ n, Based S (a n) (b n) := by
  have hex (n : ℕ) : ∃ p ∈ S, (n:ℝ) + 1 ≤ ‖p‖ := by
    obtain ⟨p,hp,_,_,_,he,_⟩ := hs.2 1 0 (.inl one_ne_zero) (n+1)
    simp [proj] at he
    refine ⟨p,hp,?_⟩
    rw [Prod.norm_def, Real.norm_eq_abs, he]
    exact (le_abs_self _).trans (le_max_left _ _)
  choose p hp hlarge using hex
  have hn (n : ℕ) : 0 < ‖p n‖ := lt_of_lt_of_le (by positivity) (hlarge n)
  have ht : Tendsto (fun n => ‖p n‖) atTop atTop :=
    tendsto_atTop_mono (fun n => le_trans (le_add_of_nonneg_right zero_le_one) (hlarge n))
      tendsto_natCast_atTop_atTop
  let w := fun n => ‖p n‖⁻¹ • p n
  have hw (n : ℕ) : ‖w n‖ = 1 := by
    rw [show w n = _ from rfl, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn n).ne']
  obtain ⟨v,hv,φ,hφ,hlim⟩ := (isCompact_sphere (0:Plane) 1).tendsto_subseq
    (x := w) (fun n => by simpa [Metric.mem_sphere] using hw n)
  have hv₁ : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
  refine ⟨fun n => perp (w (φ n)), fun n => (-‖p (φ n)‖⁻¹ / dot (w (φ n)) (w (φ n))) • w (φ n),
    perp v, ?_, ?_, ?_, fun n => based_normalize (hp _) (hn _) rfl (hw _)⟩
  · simpa [perp, Prod.norm_def, max_comm] using hv₁
  · exact (show Continuous perp from by unfold perp; fun_prop).continuousAt.tendsto.comp hlim
  · have he := (ht.comp hφ.tendsto_atTop).inv_tendsto_atTop.neg
    have hd := continuous_dot.continuousAt.tendsto.comp (hlim.prodMk_nhds hlim)
    have h := (he.div hd (dot_pos v hv₁).ne').smul hlim
    rw [neg_zero, zero_div, zero_smul] at h
    exact h

end TruthMines.Results.TwoPoint
