module

public import DirectSCC.Flow.Expansion
import TruthMines.Core.Geometry.Lorentzian.NullOptics.FocusingBound
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Contraction bound without a regular limit for the shape operator -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow


lemma expansion_upper {θ : ℝ → ℝ}
    (h : ∀ s ∈ Ioo (0:ℝ) 1, ∃ a : ℝ, HasDerivAt θ a s ∧ θ s ^ 2 ≤ -4 * a)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : t * θ t ≤ 4 := by
  have hd (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      HasDerivAt θ (deriv θ s) s ∧ θ s ^ 2 ≤ -4 * deriv θ s := by
    obtain ⟨a,ha,he⟩ := h s hs
    rw [ha.deriv]
    exact ⟨ha,he⟩
  have hm : AntitoneOn θ (Ioo (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · exact fun x hx => (hd x hx).1.continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).1.differentiableAt.differentiableWithinAt
    · intro x hx
      linarith [(hd x (interior_subset hx)).2,sq_nonneg (θ x)]
  by_cases hz : θ t ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos ht.1.le hz).trans (by norm_num)
  have hp := not_le.mp hz
  have est (a : ℝ) (ha : a ∈ Ioo (0:ℝ) t) : (t-a) * θ t ≤ 4 := by
    have sub : Icc a t ⊆ Ioo (0:ℝ) 1 :=
      fun _ hs => ⟨ha.1.trans_le hs.1,hs.2.trans_lt ht.2⟩
    have pos (s : ℝ) (hs : s ∈ Icc a t) : 0 < θ s := hp.trans_le (hm (sub hs) ht hs.2)
    have hi (s : ℝ) (hs : s ∈ Icc a t) :
        HasDerivAt θ⁻¹ (-deriv θ s / θ s ^ 2) s :=
      (hd s (sub hs)).1.inv (pos s hs).ne'
    have hr (s : ℝ) (hs : s ∈ interior (Icc a t)) : (1/4:ℝ) ≤ deriv θ⁻¹ s := by
      have h' := interior_subset hs
      rw [(hi s h').deriv]
      apply (le_div_iff₀ (sq_pos_of_pos (pos s h'))).mpr
      linarith [(hd s (sub h')).2]
    have he := (convex_Icc a t).mul_sub_le_image_sub_of_le_deriv
      (f := θ⁻¹) (fun s hs => (hi s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hi s (interior_subset hs)).differentiableAt.differentiableWithinAt) hr
      a (left_mem_Icc.mpr ha.2.le) t (right_mem_Icc.mpr ha.2.le) ha.2.le
    change 1 / 4 * (t - a) ≤ (θ t)⁻¹ - (θ a)⁻¹ at he
    have hu : t-a ≤ 4 / θ t := by
      rw [div_eq_mul_inv]
      linarith [inv_pos.mpr (pos a (left_mem_Icc.mpr ha.2.le))]
    exact (le_div_iff₀ hp).mp hu
  by_contra! he
  have ha : 0 < t - 4 / θ t := sub_pos.mpr ((div_lt_iff₀ hp).mpr he)
  obtain ⟨a,ha',ha''⟩ := exists_between ha
  have hlt : a < t := ha''.trans (sub_lt_self t (by positivity))
  exact ((lt_sub_comm.mp ha'') |>.not_ge) ((le_div_iff₀ hp).mpr (est a ⟨ha',hlt⟩))

lemma scaled_antitone {Q θ : ℝ → ℝ}
    (h : ∀ s ∈ Ioo (0:ℝ) 1, ∃ a : ℝ, HasDerivAt θ a s ∧ θ s ^ 2 ≤ -4 * a)
    (hq : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt Q (Q s * θ s) s)
    (hp : ∀ s ∈ Ioo (0:ℝ) 1, 0 ≤ Q s) :
    AntitoneOn (fun s => Q s / s ^ 4) (Ioo (0:ℝ) 1) := by
  have hd (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :=
    (hq s hs).div ((hasDerivAt_id' s).pow 4) (pow_ne_zero 4 hs.1.ne')
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro x hx
  have hy := interior_subset hx
  have h1 := expansion_upper h hy
  change deriv (Q / (fun x : ℝ => x) ^ 4) x ≤ 0
  rw [(hd x hy).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have h2 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (hp x hy) (pow_nonneg hy.1.le 3)) (sub_nonpos.mpr h1)
  norm_num
  linarith only [h2]

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
