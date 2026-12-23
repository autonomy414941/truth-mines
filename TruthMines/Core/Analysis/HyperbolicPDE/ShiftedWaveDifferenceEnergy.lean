module

public import TruthMines.Core.Analysis.HyperbolicPDE.ShiftedWaveSteklov
import TruthMines.Core.Analysis.HyperbolicPDE.CauchyMomentum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Uniform difference energy for one-sided Steklov approximations

For the material wave equation, the averaged skew part is exactly orthogonal to the
state even though the original state lacks a time derivative. Combining the signed
work identity with a time-average anchor gives a uniform estimate all the way to the
closed endpoints on which both translated windows stay inside the physical slab.
-/
set_option autoImplicit false
@[expose] public noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
open TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Steklov
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Steklov
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem meanFieldAC (z : GlobalL2 X) (h a b : ℝ) :
    AbsolutelyContinuousOnInterval (meanField z h) a b := by
  have loc : LocallyIntegrable (z : ℝ → X) volume := (Lp.memLp z).locallyIntegrable (by norm_num)
  have ls : LocallyIntegrable (fun r : ℝ => z (r+h)) volume :=
    ((Lp.memLp z).comp_measurePreserving (measurePreserving_add_right volume h)).locallyIntegrable (by norm_num)
  have ic (s t : ℝ) : IntervalIntegrable (z : ℝ → X) volume s t :=
    intervalIntegrable_iff.mpr ((loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  let C : X := ∫ t in a..a+h, z t
  let A (r : ℝ) := ∫ t in a..r, z (t+h)
  let B (r : ℝ) := ∫ t in a..r, z t
  have val (r : ℝ) : integralPath z h r = C + A r - B r := by
    dsimp only [C,A,B,integralPath]
    rw [intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_add_adjacent_intervals (ic a (a+h)) (ic (a+h) (r+h)),
      intervalIntegral.integral_interval_sub_left (ic a (r+h)) (ic a r)]
  have c : AbsolutelyContinuousOnInterval (fun _ : ℝ => C) a b :=
    (show ContDiff ℝ 1 (fun _ : ℝ => C) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval
  have ish : IntervalIntegrable (fun r : ℝ => z (r+h)) volume a b := intervalIntegrable_iff.mpr
    ((ls.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have ab := (c.add (bochner_primitive_ac ish left_mem_uIcc)).sub
    (bochner_primitive_ac (ic a b) left_mem_uIcc)
  apply (ab.const_smul h⁻¹).congr
  intro r _
  change h⁻¹ • (C+A r-B r) = h⁻¹ • integralPath z h r
  rw [val]

omit [CompleteSpace X] in
set_option backward.isDefEq.respectTransparency false in
/-- Material energy balance for an absolutely continuous approximate state whose momentum
derivative is a forcing plus an exactly skew-orthogonal material part. -/
private theorem material_work {a b : ℝ} (B D : ℝ → X →L[ℝ] X) (z y g : ℝ → X)
    (acB : AbsolutelyContinuousOnInterval B a b) (acz : AbsolutelyContinuousOnInterval z a b)
    (bs : ∀ t ∈ uIcc a b, ∀ u v, inner ℝ (B t u) v = inner ℝ (B t v) u)
    (db : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt B (D t) t)
    (dz : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt z (y t) t)
    (orth : ∀ᵐ t : ℝ, t ∈ uIcc a b → inner ℝ (D t (z t)+ B t (y t) - g t) (z t) = 0) :
    inner ℝ (B b (z b)) (z b) - inner ℝ (B a (z a)) (z a) =
      ∫ r in a..b, 2 * inner ℝ (g r) (z r) - inner ℝ (D r (z r)) (z r) := by
  let F (t : ℝ) := inner ℝ (B t (z t)) (z t)
  have acw : AbsolutelyContinuousOnInterval (fun r => B r (z r)) a b :=
    ac_apply acB acz
  have ac : AbsolutelyContinuousOnInterval F a b :=
    ac_apply (E := X) (F := ℝ) (A := fun r => innerSL ℝ (B r (z r))) (u := z)
      ((innerSL ℝ).lipschitzWith.comp_absolutelyContinuousOnInterval acw) acz
  change F b-F a = _
  rw [←ac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [db,dz,orth] with t ht hz ho hmem
  have mt := uIoc_subset_uIcc hmem
  have h := (((ht mt).clm_apply (hz mt)).inner ℝ (hz mt)).deriv
  change deriv F t = _ at h
  rw [h]
  simp only [inner_add_left]
  have zero := ho mt
  rw [inner_sub_left,inner_add_left] at zero
  have sym := bs t mt (z t) (y t)
  linarith only [zero,sym]

private theorem inverse_mean_increment (R : X →L[ℝ] X) (B : ℝ → X →L[ℝ] X)
    (z f : GlobalL2 X) {s t : ℝ} (p₀ : X)
    (eq : (fun r => R (B r (z r))) =ᵐ[slab s t] fun r =>
      p₀ + ∫ v in s..r, z v + R (f v)) (h : ℝ) :
    ∀ᵐ r : ℝ, r ∈ Ioc s t → r+h ∈ Ioc s t →
    R (h⁻¹ • (B (r+h) (z (r+h))-B r (z r)) - meanField f h r) = meanField z h r := by
  have ic (y : GlobalL2 X) (a b : ℝ) : IntervalIntegrable (y : ℝ → X) volume a b :=
    intervalIntegrable_iff.mpr (((Lp.memLp y).locallyIntegrable (by norm_num)).integrableOn_isCompact
      isCompact_uIcc |>.mono_set uIoc_subset_uIcc)
  have ir (a b : ℝ) : IntervalIntegrable (fun v => R (f v)) volume a b :=
    ⟨R.integrable_comp (ic f a b).1,R.integrable_comp (ic f a b).2⟩
  have its (a b : ℝ) := (ic z a b).add (ir a b)
  have ea : ∀ᵐ r : ℝ, r ∈ Ioc s t → R (B r (z r)) =
      p₀ + ∫ v in s..r, z v + R (f v) := (ae_restrict_iff' measurableSet_Ioc).mp eq
  filter_upwards [ea,(measurePreserving_add_right volume h).quasiMeasurePreserving.ae ea] with r er eh
  intro hr hrh
  have a := er hr
  have b : R (B (r+h) (z (r+h))) = p₀ + ∫ v in s..r+h, z v + R (f v) := eh hrh
  rw [map_sub,map_smul,map_sub,b,a,add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (its s (r+h)) (its s r)]
  unfold meanField integralPath
  rw [map_smul,← R.intervalIntegral_comp_comm (ic f r (r+h)),intervalIntegral.integral_add (ic z r (r+h)) (ir r (r+h)),
    smul_add,add_sub_cancel_right]


omit [CompleteSpace X] in
private theorem L2_norm_square (z : GlobalL2 X) : (∫ r : ℝ, ‖z r‖^2) = ‖z‖^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun r => (real_inner_self_eq_norm_sq _).symm)

omit [CompleteSpace X] in
private theorem work_oscillation {a b : ℝ} (z f : GlobalL2 X) (D : ℝ → X →L[ℝ] X)
    (K : ℝ) (kD : ∀ᵐ r : ℝ, ‖D r‖ ≤ K) :
    |∫ r in a..b, 2 * inner ℝ (f r) (z r) - inner ℝ (D r (z r)) (z r)| ≤
      2 * (‖f‖*‖z‖) + K * ‖z‖^2 := by
  let g (r : ℝ) := 2*(‖f r‖*‖z r‖) + K*‖z r‖^2
  have ig : Integrable g := ((Lp.memLp f).norm.integrable_mul (Lp.memLp z).norm |>.const_mul (2:ℝ)).add
    ((Lp.memLp z).norm.integrable_sq.const_mul _)
  have maj : ∀ᵐ r : ℝ, ‖2 * inner ℝ (f r) (z r) - inner ℝ (D r (z r)) (z r)‖ ≤ g r := by
    filter_upwards [kD] with r hr
    calc
      _ ≤ ‖2 * inner ℝ (f r) (z r)‖ + ‖inner ℝ (D r (z r)) (z r)‖ := norm_sub_le _ _
      _ ≤ g r := by
        dsimp only [g]
        rw [norm_mul,Real.norm_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
        apply add_le_add (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num))
        calc
          _ ≤ ‖D r (z r)‖ * ‖z r‖ := norm_inner_le_norm _ _
          _ ≤ (K*‖z r‖)*‖z r‖ := mul_le_mul_of_nonneg_right
            (((D r).le_opNorm _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))) (norm_nonneg _)
          _ = _ := by ring
  have nonneg : ∀ᵐ r : ℝ, 0 ≤ g r := maj.mono fun _ hr => (norm_nonneg _).trans hr
  calc
    _ ≤ ∫ r in uIoc a b, ‖2 * inner ℝ (f r) (z r) - inner ℝ (D r (z r)) (z r)‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ r in uIoc a b, g r := integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) ig.integrableOn (ae_restrict_of_ae maj)
    _ ≤ ∫ r : ℝ, g r := setIntegral_le_integral ig nonneg
    _ ≤ _ := by
      dsimp only [g]
      have i₁ : Integrable (fun r : ℝ => 2 * (‖f r‖ * ‖z r‖)) := ((Lp.memLp f).norm.integrable_mul (Lp.memLp z).norm).const_mul _
      have i₂ : Integrable (fun r : ℝ => K * ‖z r‖^2) := (Lp.memLp z).norm.integrable_sq.const_mul _
      rw [integral_add i₁ i₂,integral_const_mul,integral_const_mul,L2_norm_square]
      linarith only [integral_norm_product_le f z]

omit [CompleteSpace X] in
/-- A time-average anchor avoids choosing a pointwise convergent subsequence. It
turns the L² norm and total energy oscillation into a uniform closed-slab bound. -/
private theorem average_anchor (z : GlobalL2 X) (Z : ℝ → X) (E : ℝ → ℝ) {a b c M V : ℝ}
    (ab : a<b) (M0 : 0 ≤ M) (he : ∀ᵐ r : ℝ, r ∈ Ioc a b → z r = Z r)
    (elow : ∀ r ∈ Icc a b, c*‖Z r‖^2 ≤ E r)
    (ehigh : ∀ r ∈ Icc a b, E r ≤ M*‖Z r‖^2)
    (osc : ∀ r ∈ Icc a b, ∀ u ∈ Icc a b, E r-E u ≤ V) :
    ∀ r ∈ Icc a b, c*‖Z r‖^2 ≤ (M/(b-a))*‖z‖^2 + V := by
  intro r hr
  have val (u : ℝ) (hu : u ∈ Icc a b) : c*‖Z r‖^2 - V ≤ M*‖Z u‖^2 := by
    linarith only [elow r hr,ehigh u hu,osc r hr u hu]
  have valae : ∀ᵐ u ∂volume.restrict (Ioc a b), c*‖Z r‖^2 - V ≤ M*‖z u‖^2 := by
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u hx hu
    rw [hx hu]; exact val u (Ioc_subset_Icc_self hu)
  have i1 : Integrable (fun _ : ℝ => c*‖Z r‖^2 - V) (volume.restrict (Ioc a b)) := integrable_const _
  have iz := (Lp.memLp z).norm.integrable_sq
  have hi := integral_mono_ae i1 (iz.const_mul M).integrableOn valae
  have lo : (∫ _ : ℝ in Ioc a b, c*‖Z r‖^2-V) = (b-a)*(c*‖Z r‖^2-V) := by
    rw [←intervalIntegral.integral_of_le ab.le,intervalIntegral.integral_const]; simp
  have up : (∫ u : ℝ in Ioc a b, M*‖z u‖^2) ≤ M*‖z‖^2 := by
    rw [integral_const_mul,←L2_norm_square]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral iz (.of_forall fun _ => sq_nonneg _)) M0
  have bound := hi.trans up
  rw [lo] at bound
  have d := sub_pos.mpr ab
  have h : c*‖Z r‖^2-V ≤ (M*‖z‖^2)/(b-a) :=
    (le_div_iff₀ d).mpr (by simpa only [mul_comm (b-a)] using bound)
  calc
    _ ≤ (M*‖z‖^2)/(b-a) + V := by linarith only [h]
    _ = _ := by ring

/-- On an interval where both translated windows stay in the physical slab, two
regularized states satisfy the *same* energy law with their actual forcing
difference. The skew derivative is eliminated exactly, not by estimating it. -/
theorem difference_work (R : X →L[ℝ] X) (B D : ℝ → X →L[ℝ] X)
    {s t : ℝ} (p₀ : X) (z f : GlobalL2 X)
    (eq : (fun r => R (B r (z r))) =ᵐ[slab s t] fun r =>
      p₀ + ∫ v in s..r, z v + R (f v))
    (sk : ∀ x : X, inner ℝ x (R x) = 0)
    (db : ∀ᵐ r : ℝ, HasDerivAt B (D r) r) (e : ℝ → GlobalL2 X)
    (de : ∀ h : ℝ, ∀ᵐ r : ℝ, HasDerivAt (fun t => B t (meanField z h t))
      (h⁻¹ • (B (r+h) (z (r+h))-B r (z r))+e h r) r)
    (h k a b : ℝ) (acB : AbsolutelyContinuousOnInterval B a b)
    (bs : ∀ r ∈ uIcc a b, ∀ x y, inner ℝ (B r x) y = inner ℝ (B r y) x)
    (valid : ∀ᵐ r : ℝ, r ∈ uIcc a b → r ∈ Ioc s t ∧ r+h ∈ Ioc s t ∧ r+k ∈ Ioc s t) :
    let Z (r : ℝ) := meanField z h r-meanField z k r
    let G := (meanL2 f h+e h)-(meanL2 f k+e k)
    inner ℝ (B b (Z b)) (Z b)-inner ℝ (B a (Z a)) (Z a) =
      ∫ r in a..b, 2*inner ℝ (G r) (Z r)-inner ℝ (D r (Z r)) (Z r) := by
  dsimp only
  let y (u r : ℝ) := u⁻¹ • (z (r+u)-z r)
  let q (u r : ℝ) := u⁻¹ • (B (r+u) (z (r+u))-B r (z r))
  apply material_work B D _ (fun r => y h r-y k r) _ acB ((meanFieldAC z h a b).sub (meanFieldAC z k a b)) bs
  · exact db.mono fun _ hr _ => hr
  · filter_upwards [meanField_hasDerivAt_ae z h,meanField_hasDerivAt_ae z k] with r hr kr _
    exact hr.sub kr
  · filter_upwards [valid,db,de h,de k,meanField_hasDerivAt_ae z h,meanField_hasDerivAt_ae z k,
      inverse_mean_increment R B z f p₀ eq h,inverse_mean_increment R B z f p₀ eq k,
      meanL2_ae f h,meanL2_ae f k,Lp.coeFn_sub (meanL2 f h+e h) (meanL2 f k+e k),
      Lp.coeFn_add (meanL2 f h) (e h),Lp.coeFn_add (meanL2 f k) (e k)] with r vr hb dh dk vh vk ih ik fh fk gdef ah ak mr
    obtain ⟨r0,rh,rk⟩ := vr mr
    have d₁ : D r (meanField z h r)+B r (y h r) = q h r+e h r := (hb.clm_apply vh).unique dh
    have d₂ : D r (meanField z k r)+B r (y k r) = q k r+e k r := (hb.clm_apply vk).unique dk
    let U := (q h r-meanField f h r)-(q k r-meanField f k r)
    have ru : R U = meanField z h r-meanField z k r := by
      dsimp only [U]; rw [map_sub]; exact congrArg₂ (·-·) (ih r0 rh) (ik r0 rk)
    change ((meanL2 f h+e h)-(meanL2 f k+e k)) r =
      (meanL2 f h+e h) r-(meanL2 f k+e k) r at gdef
    change (meanL2 f h+e h) r = meanL2 f h r+e h r at ah
    change (meanL2 f k+e k) r = meanL2 f k r+e k r at ak
    simp only [Pi.sub_apply]
    rw [gdef,ah,ak,fh,fk,map_sub,map_sub]
    have v : D r (meanField z h r) - D r (meanField z k r) +
        (B r (y h r) - B r (y k r)) -
          (meanField f h r+e h r-(meanField f k r+e k r)) = U := by
      calc
        _ = (D r (meanField z h r)+B r (y h r)) -
            (D r (meanField z k r)+B r (y k r)) -
            (meanField f h r+e h r-(meanField f k r+e k r)) := by abel
        _ = _ := by rw [d₁,d₂]; dsimp only [U]; abel
    rw [v,←ru]
    exact sk U

/-- Simultaneous forward or backward windows include their time endpoints once null
singletons have been removed. No open-slab representative is evaluated pointwise. -/
private theorem valid_windows {s t a b h k : ℝ}
    (cov : ∀ r ∈ Icc a b, r ∈ Icc s t ∧ r+h ∈ Icc s t ∧ r+k ∈ Icc s t)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ∀ᵐ r : ℝ, r ∈ uIcc u v → r ∈ Ioc s t ∧ r+h ∈ Ioc s t ∧ r+k ∈ Ioc s t := by
  filter_upwards [(volume : Measure ℝ).ae_ne s,(volume : Measure ℝ).ae_ne (s-h),
    (volume : Measure ℝ).ae_ne (s-k)] with r r0 rh rk mr
  have inc : uIcc u v ⊆ Icc a b := uIcc_subset_Icc hu hv
  obtain ⟨w,wh,wk⟩ := cov r (inc mr)
  exact ⟨⟨lt_of_le_of_ne w.1 (Ne.symm r0),w.2⟩,
    ⟨lt_of_le_of_ne wh.1 (fun eq => rh (by linarith)),wh.2⟩,
    ⟨lt_of_le_of_ne wk.1 (fun eq => rk (by linarith)),wk.2⟩⟩

/-- Squared uniform Cauchy estimate on any closed overlap-compatible slab. -/
theorem uniform_difference (R : X →L[ℝ] X) (B D : ℝ → X →L[ℝ] X)
    {s t : ℝ} (p₀ : X) (z f : GlobalL2 X)
    (eq : (fun r => R (B r (z r))) =ᵐ[slab s t] fun r =>
      p₀ + ∫ v in s..r, z v + R (f v))
    (sk : ∀ x : X, inner ℝ x (R x) = 0)
    (K : ℝ≥0) (lip : LipschitzWith K B) (db : ∀ᵐ r : ℝ, HasDerivAt B (D r) r)
    (bd : ∀ᵐ r : ℝ, ‖D r‖ ≤ (K:ℝ))
    (e : ℝ → GlobalL2 X)
    (de : ∀ h : ℝ, ∀ᵐ r : ℝ, HasDerivAt (fun r => B r (meanField z h r))
      (h⁻¹ • (B (r+h) (z (r+h))-B r (z r))+e h r) r)
    {a b c M : ℝ} (ab : a<b) (M0 : 0 ≤ M)
    (bs : ∀ r ∈ Icc a b, ∀ x y, inner ℝ (B r x) y = inner ℝ (B r y) x)
    (co : ∀ r ∈ Icc a b, ∀ x, c*‖x‖^2 ≤ inner ℝ (B r x) x)
    (hi : ∀ r ∈ Icc a b, ‖B r‖ ≤ M)
    (h k : ℝ) (cov : ∀ r ∈ Icc a b, r ∈ Icc s t ∧ r+h ∈ Icc s t ∧ r+k ∈ Icc s t) :
    let v := meanL2 z h-meanL2 z k
    let g := (meanL2 f h+e h)-(meanL2 f k+e k)
    ∀ r ∈ Icc a b, c*‖meanField z h r-meanField z k r‖^2 ≤
      (M/(b-a))*‖v‖^2+(2*(‖g‖*‖v‖)+(K:ℝ)*‖v‖^2) := by
  let v := meanL2 z h-meanL2 z k
  let g := (meanL2 f h+e h)-(meanL2 f k+e k)
  let Z := fun r => meanField z h r-meanField z k r
  let E := fun r => inner ℝ (B r (Z r)) (Z r)
  have vz : ⇑v =ᵐ[volume] Z := by
    filter_upwards [Lp.coeFn_sub (meanL2 z h) (meanL2 z k),meanL2_ae z h,meanL2_ae z k] with r he hh hk
    exact he.trans (congrArg₂ (·-·) hh hk)
  apply average_anchor v Z E ab M0 (vz.mono (fun _ hr _ => hr)) (fun r hr => co r hr _)
  · intro r hr
    calc
      E r ≤ ‖B r (Z r)‖*‖Z r‖ := real_inner_le_norm _ _
      _ ≤ M * ‖Z r‖ * ‖Z r‖ := mul_le_mul_of_nonneg_right
        (((B r).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hi r hr) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  · intro r hr u hu
    have inc : uIcc u r ⊆ Icc a b := uIcc_subset_Icc hu hr
    have energy := difference_work R B D p₀ z f eq sk db e de h k u r
      lip.lipschitzOnWith.absolutelyContinuousOnInterval (fun w hw => bs w (inc hw))
      (valid_windows cov hu hr)
    change E r-E u = ∫ w in u..r, 2*inner ℝ (g w) (Z w)-inner ℝ (D w (Z w)) (Z w) at energy
    rw [energy]
    calc
      _ = ∫ w in u..r, 2*inner ℝ (g w) (v w)-inner ℝ (D w (v w)) (v w) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [vz] with w hw hm; rw [hw]
      _ ≤ |∫ w in u..r, 2*inner ℝ (g w) (v w)-inner ℝ (D w (v w)) (v w)| := le_abs_self _
      _ ≤ _ := work_oscillation v g D K bd

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Steklov
