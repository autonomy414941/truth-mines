module

public import TruthMines.Results.TwistClusters.Vector
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Continuing an imaginary translation of a polynomial

We use an exponential type bound in a half-plane, with a polynomial
loss in the translation parameter. Only the bound on the imaginary
axis needs to be uniform.
-/

open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem off_pole {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ ‖1 + z‖ := by
  simpa using (show (1:ℝ) ≤ (1+z).re by simp [hz]).trans (re_le_norm (1 + z))

private theorem damping_at {z : ℂ} (hz : 0 ≤ z.re) :
    1 + |z.im| ≤ 2 * ‖1 + z‖ := by
  have h := abs_im_le_norm (1 + z)
  rw [add_im,one_im,zero_add] at h
  linarith [off_pole hz]

private def damp (f : ℂ → E) (b a : ℝ) (m : ℕ) (z : ℂ) : E :=
  (Complex.exp ((b:ℂ) * (z - a)) / (1+z)^m) • f z

private theorem damp_diff {U : Set ℂ} (hU : ∀ z ∈ U, 0 ≤ z.re)
    {f : ℂ → E} (hf : Differentiable ℂ f) (b a : ℝ) (m : ℕ) :
    DifferentiableOn ℂ (damp f b a m) U := by
  apply DifferentiableOn.smul _ hf.differentiableOn
  apply DifferentiableOn.div (by fun_prop) (by fun_prop)
  intro z hz
  exact pow_ne_zero _ (norm_pos_iff.mp (zero_lt_one.trans_le (off_pole (hU _ hz))))

private theorem damp_norm (f : ℂ → E) (b a : ℝ) (m : ℕ) (z : ℂ) :
    ‖damp f b a m z‖ = Real.exp (b * (z.re-a)) * ‖f z‖ / ‖1 + z‖ ^ m := by
  rw [damp, norm_smul,norm_div,norm_pow,norm_exp,re_ofReal_mul,sub_re,ofReal_re,div_mul_eq_mul_div]

private theorem damp_le {f : ℂ → E} {a b K : ℝ} {m : ℕ} {z : ℂ}
    (hz : 0 ≤ z.re) (hK : 0 ≤ K)
    (hb : Real.exp (b * (z.re-a)) * ‖f z‖ ≤ K * (1+|z.im|)^m) :
    ‖damp f b a m z‖ ≤ K * 2 ^ m := by
  have h := off_pole hz
  rw [damp_norm, div_le_iff₀ (by positivity),mul_assoc,← mul_pow]
  exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (damping_at hz) _) hK)

theorem type_estimate {f : ℂ → E} (hf : Differentiable ℂ f)
    {b B C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hB : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ B * Real.exp (b * z.re))
    (h : ∀ v : ℝ, ‖f (v * I)‖ ≤ C * (1 + |v|)^m)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖f z‖ ≤ C * 2 ^ m * ‖1 + z‖ ^ m * Real.exp (b * z.re) := by
  let g := damp f (-b) 0 m
  have hd : DifferentiableOn ℂ g {z | 0 ≤ z.re} := damp_diff (fun _ h => h) hf _ _ _
  have hc : DiffContOnCl ℂ g {z | 0 < z.re} := by
    have hsub : {z : ℂ | 0 < z.re} ⊆ {z : ℂ | 0 ≤ z.re} := fun w h => (show 0 < w.re from h).le
    exact ⟨hd.mono hsub,hd.continuousOn.mono (closure_minimal hsub
      (isClosed_le continuous_const continuous_re))⟩
  have hbound (w : ℂ) (hw : 0 ≤ w.re) : ‖g w‖ ≤ B := by
    unfold g
    rw [damp_norm, sub_zero,neg_mul,Real.exp_neg,inv_mul_eq_div]
    refine (div_le_self (by positivity) (one_le_pow₀ (off_pole hw))).trans ?_
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (hB w hw)
  have hg : ‖g z‖ ≤ C * 2 ^ m := by
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real hc ?_ ?_ ?_ hz
    · refine ⟨0,by norm_num,0,Asymptotics.IsBigO.of_bound B ?_⟩
      refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
      simpa using hbound w (show 0 < w.re from hw).le
    · exact ⟨B,(eventually_ge_atTop (0:ℝ)).mono fun u hu => hbound _ (by simpa using hu)⟩
    intro v
    apply damp_le (by simp) hC
    simpa using h v
  have hp := off_pole hz
  unfold g at hg
  rw [damp_norm, sub_zero,neg_mul,Real.exp_neg,inv_mul_eq_div,
    div_le_iff₀ (by positivity),div_le_iff₀ (Real.exp_pos _)] at hg
  exact hg

/-- Interpolation in the vertical variable after translating the center
of the interval to ordinate zero. The constant in the interior polynomial
bound need not be uniform. -/
theorem weighted_strip {f : ℂ → E} (hf : Differentiable ℂ f)
    {l h x b B C : ℝ} {m : ℕ} (hl : 0 ≤ l) (hlh : l < h) (hb : 0 ≤ b)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (crude : ∀ z : ℂ, l ≤ z.re → z.re ≤ h → ‖f z‖ ≤ B * (1 + |z.im|)^m)
    (edge : ∀ z : ℂ, z.re = l ∨ z.re = h →
      Real.exp (b * (z.re - x)) * ‖f z‖ ≤ C * (1 + |z.im|)^m)
    {z : ℂ} (hz : l ≤ z.re) (hz' : z.re ≤ h) :
    Real.exp (b * (z.re - x)) * ‖f z‖ ≤ C * 2 ^ m * ‖1+z‖^m := by
  let U := Complex.re ⁻¹' Ioo l h
  let V := Complex.re ⁻¹' Icc l h
  have huv : U ⊆ V := preimage_mono Ioo_subset_Icc_self
  have hcl : closure U ⊆ V := closure_minimal huv (isClosed_Icc.preimage continuous_re)
  have hd : DifferentiableOn ℂ (damp f b x m) V :=
    damp_diff (fun _ hw => hl.trans hw.1) hf _ _ _
  have hc : DiffContOnCl ℂ (damp f b x m) U :=
    ⟨hd.mono huv,hd.continuousOn.mono hcl⟩
  have ht : ‖damp f b x m z‖ ≤ C * 2 ^ m := by
    refine PhragmenLindelof.vertical_strip hc ?_
      (fun w hw => damp_le (hl.trans hw.ge) hC (edge w (.inl hw)))
      (fun w hw => damp_le ((hl.trans hlh.le).trans hw.ge) hC (edge w (.inr hw))) hz hz'
    let K := Real.exp (b * (h - x)) * B
    refine ⟨0, div_pos Real.pi_pos (sub_pos.mpr hlh),0,Asymptotics.IsBigO.of_bound (K * 2^m) ?_⟩
    refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
    have hw' := huv hw
    simp only [zero_mul,Real.exp_zero,norm_one,mul_one]
    apply damp_le (hl.trans hw'.1) (by unfold K; positivity)
    unfold K
    rw [mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr (by gcongr; exact hw'.2)) (crude w hw'.1 hw'.2)
      (norm_nonneg _) (Real.exp_pos _).le
  have h1 := off_pole (hl.trans hz)
  rwa [damp_norm,div_le_iff₀ (by positivity)] at ht

end TruthMines.Results.TwistClusters
