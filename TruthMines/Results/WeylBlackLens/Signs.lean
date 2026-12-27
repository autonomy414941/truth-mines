module

public import TruthMines.Results.WeylBlackLens.AxisPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leading dyads and the mass test at the marked endpoint
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods} {i : ℝ} {d : End}

variable {u : ℝ → ℝ} {b : ℝ}

theorem leading_value (h : Exterior w c e) (hi : i ∈ d.cuts e)
    (hu : Tendsto u (𝓝[>] i) (𝓝 0))
    (hb : Tendsto (fun x => u x * (c.beside d (d.height e.h i)).scale (d.height e.h x))
      (𝓝[>] i) (𝓝 b)) :
    let j := c.beside d (d.height e.h i)
    let v := j.b (d.height e.h i)
    Tendsto (fun x => u x • j.value w (d.height e.h x)) (𝓝[>] i) (𝓝 (b • vecMulVec v v)) := by
  have hk := (d.locate e i).mpr hi
  obtain ⟨G,hg⟩ := h.metric_exists hi
  have hy := (h.regular.junction d _ hk).2.tendsto.comp
    ((d.to_out e.h i).mono_right (d.germ_le _))
  have hm := (hu.smul hg.neg).add (hb.smul (dyad_limit hy hy))
  simpa only [Rod.value,smul_add,smul_smul,zero_smul,zero_add,Function.comp_def] using! hm

theorem leading_matrix (h : Exterior w c e) (hi : i ∈ d.cuts e)
    (hu : Tendsto u (𝓝[>] i) (𝓝 0))
    (hb : Tendsto (fun x => u x * (c.beside d (d.height e.h i)).scale (d.height e.h x))
      (𝓝[>] i) (𝓝 b)) :
    ∃ v : Vec, v ≠ 0 ∧ Tendsto (fun x => u x • c.matrix d (cuts e) (d.height e.h x))
      (𝓝[>] i) (𝓝 (b • vecMulVec v v)) := by
  let k := d.height e.h i
  let T := d.side (cuts e) k
  let v := (c.beside d k).b k
  let Y := c.walk d T
  have hk := (d.locate e i).mpr hi
  have ht : k ∉ T := fun hh => d.not_before _ (End.mem_side.mp hh).2
  have hy : (Y k).det = 1 := Line.walk_det h.regular.toRaw d (d.side_subset _ _) ht
  have hv : v ≠ 0 := by
    have he : (c.beside d k).n ⬝ᵥ v = 1 := (h.regular.junction d _ hk).1.2
    intro hz
    simp [hz] at he
  refine ⟨Y k *ᵥ v,fun he => hv (eq_zero_of_mulVec_eq_zero (by rw [hy]; exact one_ne_zero) he),?_⟩
  have hw := (c.walk_limit d ht).tendsto.comp ((d.to_out e.h i).mono_right (d.germ_le _))
  have hm := (hw.mul (h.leading_value hi hu hb)).mul (tr_limit hw)
  rw [mul_smul_comm,smul_mul_assoc,dyad_congr] at hm
  apply hm.congr'
  filter_upwards [h.above_value hi] with x hx
  simp only [Function.comp_apply,hx,mul_smul_comm,smul_mul_assoc,T,k]

theorem time_residue (h : Exterior w c e) (hi : i ∈ d.cuts e)
    (hb : 0 ≤ b) (ht : Tendsto (fun x => (x-i)*
      (c.beside d (d.height e.h i)).scale (d.height e.h x)) (𝓝[>] i) (𝓝 b)) :
    ∃ y ≥ 0, Tendsto (fun x => (x-i)*(spectral c e d x 0 0 - 1)) (𝓝[>] i) (𝓝 y) := by
  obtain ⟨v,_,hv⟩ := h.leading_matrix hi (approach_zero i) ht
  have he := (elem_limit hv 0 0).sub (approach_zero i)
  rw [sub_zero,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply] at he
  refine ⟨_,mul_nonneg hb (mul_self_nonneg _),he.congr (fun x => ?_)⟩
  simp [spectral,End.view,mul_sub]

end Exterior

/-! ## Mass forces the negative horizon residue or a genuine double pole -/

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods} {i : ℝ} {d : End}

variable (h : Exterior w c e)

include h

theorem exclude_simple
    {μ : ℝ} (hμ : 0 < μ)
    (hm : Tendsto (fun x => x*(spectral c e d x 0 0-1)) atTop (𝓝 (-μ)))
    {a : ℝ} (ha : 0 ≤ a)
    (ht : Tendsto (fun x => x*(c.beside d (d.height e.h 0)).scale (d.height e.h x))
      (𝓝[>] 0) (𝓝 a)) : False := by
  have hc : Clears (d.cuts e) e.h (fun _ => 1) := by
    simpa using! Clears.linear (d.cuts e) e.h 0 1
  apply residue_budget ((h.rational d 0 0).sub hc) (h.horizon_zero d) hμ hm
  intro t hti
  by_cases he : t = 0
  · subst t
    exact h.time_residue hti ha (by simpa using! ht)
  obtain ⟨b,hb,hg⟩ := h.simple_positive hti he
  exact h.time_residue hti hb.le hg

theorem segment_pole
    {μ : ℝ} (hμ : 0 < μ)
    (hm : Tendsto (fun x => x*(spectral c e d x 0 0-1)) atTop (𝓝 (-μ)))
    (hp : e.h ≠ 0) :
    ∃ b > 0, Tendsto (fun x => -x*(c.beside d (d.height e.h 0)).scale (d.height e.h x))
      (𝓝[>] 0) (𝓝 b) := by
  have hi := h.horizon_zero d
  obtain ⟨f,hf,he⟩ := h.scale_clear hi
  obtain ⟨b,hb⟩ := simple_limit hf hi (.inl hp)
  simp only [sub_zero] at hb
  have ht : Tendsto (fun x => x*(c.beside d (d.height e.h 0)).scale (d.height e.h x))
      (𝓝[>] 0) (𝓝 b) := hb.congr' (by filter_upwards [he] with x hx using congrArg (x*·) hx)
  have hn : b < 0 := lt_of_not_ge (fun h0 => h.exclude_simple hμ hm h0 ht)
  exact ⟨-b,neg_pos.mpr hn,by simpa only [neg_mul] using! ht.neg⟩

theorem puncture_pole
    {μ : ℝ} (hμ : 0 < μ)
    (hm : Tendsto (fun x => x*(spectral c e d x 0 0-1)) atTop (𝓝 (-μ)))
    (hp : e.h = 0) :
    ∃ b > 0, Tendsto (fun x => x^2*(c.beside d (d.height e.h 0)).scale (d.height e.h x))
      (𝓝[>] 0) (𝓝 b) := by
  have hi := h.horizon_zero d
  obtain ⟨f,hf,he⟩ := h.scale_clear hi
  obtain ⟨b,hb⟩ := bound_pole hf hi
  simp only [hp,ite_true,sub_zero,← sq] at hb
  have ht : Tendsto (fun x => x^2*(c.beside d (d.height e.h 0)).scale (d.height e.h x))
      (𝓝[>] 0) (𝓝 b) := hb.congr' (by filter_upwards [he] with x hx using congrArg (x^2*·) hx)
  have ha := h.axis_positive hi (.inr hp)
  have hn : 0 ≤ b := by
    apply ge_of_tendsto ht
    filter_upwards [ha] with x hx using mul_nonneg (sq_nonneg _) hx.le
  refine ⟨b,hn.lt_of_ne ?_,ht⟩
  intro hz
  have hg := (mero_id 0).fun_mul (mero_cleared hf 0)
  obtain ⟨a,hu⟩ := lose_order hg (by simpa only [sub_zero,← mul_assoc,← sq,← hz] using! hb)
  have hv : Tendsto (fun x => x*(c.beside d (d.height e.h 0)).scale (d.height e.h x))
      (𝓝[>] 0) (𝓝 a) := hu.congr' (by filter_upwards [he] with x hx using congrArg (x*·) hx)
  apply h.exclude_simple hμ hm _ hv
  apply ge_of_tendsto hv
  filter_upwards [ha,self_mem_nhdsWithin] with x hx h0 using
    (mul_pos (mem_Ioi.mp h0) hx).le

end Exterior

/-! ## Every leading coefficient has the required strict trace sign -/

/-- Uniform sign convention in an outward coordinate. -/
def weight (h i x : ℝ) :=
  if i = 0 then (if h = 0 then x^2 else -x) else x-i

theorem weight_zero (h i : ℝ) : Tendsto (weight h i) (𝓝[>] i) (𝓝 0) := by
  have ht := (show Tendsto (fun x => x) (𝓝[>] i) (𝓝 i) from tendsto_id.mono_left
    nhdsWithin_le_nhds)
  unfold weight
  by_cases hi : i = 0
  · subst i
    by_cases hh : h = 0
    · simpa [hh] using! ht.pow 2
    · simpa [hh] using! ht.neg
  simpa [hi] using! ht.sub_const i

theorem weight_mero (h i : ℝ) : MeromorphicAt (weight h i) i := by
  unfold weight
  by_cases hi : i = 0
  · by_cases hh : h = 0
    · simpa [hi,hh] using! (mero_id i).fun_pow 2
    · simpa [hi,hh] using! (mero_id i).fun_neg
  simpa [hi] using! (mero_id i).fun_sub (mero_const i)

namespace Exterior
variable {w : Weyl} {c : Line} {e : Rods} {i : ℝ} {d : End}

theorem signed_scale (h : Exterior w c e)
    {μ : ℝ} (hμ : 0 < μ)
    (hm : Tendsto (fun x => x*(spectral c e d x 0 0-1)) atTop (𝓝 (-μ)))
    (hi : i ∈ d.cuts e) : ∃ b > 0, Tendsto (fun x => weight e.h i x *
      (c.beside d (d.height e.h i)).scale (d.height e.h x)) (𝓝[>] i) (𝓝 b) := by
  by_cases hn : i = 0
  · subst i
    by_cases he : e.h = 0
    · simp only [weight,he,ite_true]
      simpa only [he] using! h.puncture_pole hμ hm he
    · simpa only [weight,ite_true,ite_eq_right he] using! h.segment_pole hμ hm he
  simpa only [weight,ite_eq_right hn] using! h.simple_positive hi hn

/-- The leading dyad controls the trace after every nonsingular
diagonal congruence, including the mass normalization. -/
theorem signs (h : Exterior w c e)
    {μ : ℝ} (hμ : 0 < μ)
    (hm : Tendsto (fun x => x*(spectral c e d x 0 0-1)) atTop (𝓝 (-μ)))
    (hi : i ∈ d.cuts e) (W : Vec) (hw : ∀ j, 0 < W j) :
    ∃ a > 0, Tendsto (fun x => weight e.h i x * ∑ j, W j * spectral c e d x j j)
      (𝓝[≠] i) (𝓝 a) := by
  obtain ⟨b,hb,hg⟩ := h.signed_scale hμ hm hi
  obtain ⟨u,hu,ht⟩ := h.leading_matrix hi (weight_zero e.h i) hg
  refine ⟨∑ j, W j * (b * (u (d.labels j) * u (d.labels j))),?_,?_⟩
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
    refine Finset.sum_pos' (fun j _ =>
      mul_nonneg (hw _).le (mul_nonneg hb.le (mul_self_nonneg _))) ?_
    refine ⟨d.labels j,Finset.mem_univ _,?_⟩
    rw [d.labels_invol]
    exact mul_pos (hw _) (mul_pos hb (mul_self_pos.mpr hj))
  · apply from_right ((weight_mero e.h i).fun_mul (h.mero_weighted_trace d i W))
    simp_rw [Finset.mul_sum]
    refine tendsto_finsetSum _ fun j _ => ?_
    have he := (elem_limit ht (d.labels j) (d.labels j)).const_mul (W j)
    rw [Matrix.smul_apply,smul_eq_mul,vecMulVec_apply] at he
    apply he.congr
    intro x
    simp only [spectral,End.view,Matrix.smul_apply,smul_eq_mul,submatrix_apply,mul_left_comm]

end Exterior

end

end TruthMines.Results.WeylBlackLens
