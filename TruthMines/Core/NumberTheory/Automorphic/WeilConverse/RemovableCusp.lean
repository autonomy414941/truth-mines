module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.Height

/-! # A periodic holomorphic function of polynomial height growth is bounded at the cusp -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Filter Function Set Asymptotics
open scoped Manifold Topology Real
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse

/-- Integral periods move every point into its standard width-h strip while
preserving height and the value of the function. -/
theorem reduce_to_period_strip {F : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hp : Periodic (F ∘ UpperHalfPlane.ofComplex) (h : ℂ)) (z : ℍ) :
    ∃ w : ℍ, |w.re| ≤ h ∧ w.im = z.im ∧ F w = F z := by
  let n := ⌊z.re / h⌋
  let w := (-(n : ℝ)*h) +ᵥ z
  have hx : w.re = z.re-(n : ℝ)*h := by
    change ((-(n : ℝ)*h : ℝ) + z.re) = _; ring
  have lo := (le_div_iff₀ hh).mp (Int.floor_le (z.re/h))
  have hi := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (z.re/h))
  change (n : ℝ)*h ≤ z.re at lo
  change z.re < ((n : ℝ)+1)*h at hi
  have hw : |w.re| ≤ h := by rw [hx, abs_of_nonneg (sub_nonneg.mpr lo)]; linarith
  have e : (w : ℂ) = (z : ℂ) + ((-n : ℤ) : ℂ)*(h : ℂ) := by
    dsimp [w]; push_cast; ring
  have f := hp.int_mul (-n) (z : ℂ)
  rw [← e] at f
  exact ⟨w,hw,by simp [w],by simpa using f⟩

/-- The exponential q parameter converts arbitrary polynomial growth in the
height to o(1/q). Riemann's removable singularity theorem then gives boundedness. -/
theorem bounded_of_periodic_polynomial {F : ℍ → ℂ} (hF : MDiff F) {h : ℝ} (hh : 0 < h)
    (hp : Periodic (F ∘ UpperHalfPlane.ofComplex) (h : ℂ)) {d K : ℝ} (_hK : 0 ≤ K)
    (hb : ∀ z : ℍ, 1 ≤ z.im → ‖F z‖ ≤ K*z.im^d) : IsBoundedAtImInfty F := by
  let G := Function.Periodic.cuspFunction h (F ∘ UpperHalfPlane.ofComplex)
  let U (q : ℂ) := UpperHalfPlane.ofComplex (Function.Periodic.invQParam h q)
  let Y (q : ℂ) := (U q).im
  let b := 2*Real.pi/h
  have hb' : 0 < b := by dsimp [b]; positivity
  have hy : Tendsto Y (𝓝[≠] (0 : ℂ)) atTop := by
    have e : Tendsto U (𝓝[≠] (0:ℂ)) (comap UpperHalfPlane.im atTop) :=
      tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto hh)
    exact (tendsto_comap : Tendsto UpperHalfPlane.im (comap UpperHalfPlane.im (atTop : Filter ℝ)) atTop).comp e
  have hhol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ (F ∘ UpperHalfPlane.ofComplex) z := by
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0:ℝ))] with z hz
    exact (UpperHalfPlane.mdifferentiable_iff.mp hF).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hdif := Function.Periodic.eventually_differentiableAt_cuspFunction_nhds_ne_zero hh hp hhol
  have hqe : ∀ᶠ q in 𝓝[≠] (0 : ℂ), G q = F (U q) ∧ ‖q‖=Real.exp (-b*Y q) := by
    filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ),
      (tendsto_norm_nhdsNE_zero.mono_right nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with q hq h1
    have hq' : q ≠ 0 := hq
    have he := Periodic.im_invQParam_pos_of_norm_lt_one hh h1 hq'
    have e : (U q : ℂ) = Periodic.invQParam h q := by
      simp [U, UpperHalfPlane.ofComplex_apply_of_im_pos he]
    refine ⟨Periodic.cuspFunction_eq_of_nonzero h _ hq', ?_⟩
    have hparam : Periodic.qParam h (U q : ℂ) = q := by rw [e,Periodic.qParam_right_inv hh.ne' hq']
    rw [← hparam, Periodic.norm_qParam]
    congr 1
    change -2*π*(U q).im/h = -(2*π/h)*(U (Periodic.qParam h (U q : ℂ))).im
    rw [hparam]; ring
  have small : Tendsto (fun q : ℂ => G q * q) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d b hb').comp hy
    have htop := ht.const_mul K
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (by simpa using htop)
    filter_upwards [hqe, hy.eventually (eventually_ge_atTop (1:ℝ))] with q hq h1
    rw [norm_mul,hq.1,hq.2]
    calc _ ≤ (K*(Y q)^d) * Real.exp (-b*(Y q)) :=
            mul_le_mul_of_nonneg_right (hb (U q) h1) (Real.exp_nonneg _)
         _ = _ := by ring
  have hq0 : Tendsto (fun q : ℂ => q) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hdiff := small.sub (tendsto_const_nhds.mul hq0 : Tendsto
    (fun q : ℂ => G 0 * q) (𝓝[≠] 0) (𝓝 (G 0 * 0)))
  have little : (fun q : ℂ => G q - G 0) =o[𝓝[≠] 0] fun q => (q-0)⁻¹ := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with q hq using by simp_all
    · simpa [div_eq_mul_inv,sub_mul] using hdiff
  have hlim := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO hdif little
  have hqt := (Periodic.qParam_tendsto hh).comp UpperHalfPlane.tendsto_coe_atImInfty
  have hfin := hlim.comp hqt
  have hf : Tendsto F UpperHalfPlane.atImInfty (𝓝 (limUnder (𝓝[≠] 0) G)) := by
    convert hfin using 1
    funext z
    exact (UpperHalfPlane.eq_cuspFunction z hh.ne' hp).symm
  let L := limUnder (𝓝[≠] 0) G
  have eb : ∀ᶠ z in atImInfty, ‖F z‖ ≤ ‖L‖+1 :=
    hf.norm.eventually (ge_mem_nhds (by linarith : ‖L‖ < ‖L‖+1))
  obtain ⟨Y,hY⟩ := (atImInfty_mem {z : ℍ | ‖F z‖ ≤ ‖L‖+1}).mp eb
  exact isBoundedAtImInfty_iff.mpr ⟨_,Y,hY⟩

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
