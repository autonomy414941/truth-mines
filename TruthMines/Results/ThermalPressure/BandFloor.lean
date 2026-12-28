module

public import TruthMines.Results.ThermalPressure.Regular
public import TruthMines.Results.ThermalPressure.ThermalLink
public import TruthMines.Results.ThermalPressure.Step
public import TruthMines.Results.ThermalPressure.Transfer

/-!
# Uniform magnetic spectral weight from one-link fluctuations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

/-!
## A volume-independent Haar variance in each ordinary spatial plaquette
-/

section

variable {L : ℕ} [NeZero L]

open scoped Quaternion

/-- Haar mean square. Only strict positivity is needed. -/
def spread : ℝ := ∫ x, (halfTrace x)^2 ∂linkHaar

theorem spread_pos : 0 < spread := by
  have hc : Continuous (fun x : Spin => (halfTrace x)^2) := continuous_halfTrace.pow 2
  exact integral_pos_of_integrable_nonneg_nonzero (x := (1 : Spin)) hc (compact_int hc)
    (fun _ => sq_nonneg _) (by simp [halfTrace_eq])

theorem trace_variance (a : ℝ) :
    spread ≤ ∫ x, (a - halfTrace x)^2 ∂linkHaar := by
  let y := unquat (-1 : ℍ) (by simp)
  have he (x : Spin) : halfTrace (y*x) = -halfTrace x := by
    simp only [halfTrace_eq, y, quat_mul, quat_unquat, neg_one_mul, Quaternion.re_neg]
  let F (x : Spin) := (a - halfTrace x)^2
  have hc : Continuous F := (continuous_const.sub continuous_halfTrace).pow _
  have hd : Continuous (fun x : Spin => F (y*x)) := hc.comp (continuous_const.mul continuous_id)
  have h : 2 * spread ≤ (∫ x, F (y*x) ∂linkHaar) + ∫ x, F x ∂linkHaar := by
    rw [spread, ← integral_const_mul, ← integral_add (compact_int hd) (compact_int hc)]
    refine integral_mono (compact_int (continuous_const.mul (continuous_halfTrace.pow 2)))
      (compact_int (hd.add hc)) fun x => ?_
    dsimp only [Pi.add_apply, F]
    rw [he]
    nlinarith [sq_nonneg a]
  rw [integral_mul_left_eq_self] at h
  change spread ≤ ∫ x, F x ∂linkHaar
  linarith

/-- Real-valued plaquette multiplier before embedding into complex L². -/
def magnetic (f : Face L) : C(Slice L, ℝ) :=
  ⟨fun V => halfTrace (plaquetteHolonomy (sliceLift V) f.1),
    continuous_halfTrace.comp ((continuous_plaquetteHolonomy f.1).comp continuous_sliceLift)⟩

omit [NeZero L] in
private theorem shifted (hL : 2 ≤ L) (a : Point L) (j : Fin 4) (hj : j ≠ 0) :
    shiftSite a j ≠ a := by
  intro he
  have h := congrFun he j
  rw [shiftSite, Function.update_self, add_eq_left] at h
  have : Fact (1 < L) := ⟨hL⟩
  have hn : (1 : ZMod (sliceLengths (cube L) j)) ≠ 0 := by
    revert hj
    refine Fin.cases ?_ (fun k _ => ?_) j
    · exact fun h0 => (h0 rfl).elim
    exact one_ne_zero (α := ZMod L)
  exact hn h

omit [NeZero L] in
theorem magnetic_variance (hL : 2 ≤ L) (f : Face L) (U : Slice L) (a : ℝ) :
    spread ≤ ∫ x, (a - magnetic f (move (first f) x U))^2 ∂linkHaar := by
  have hb : second f ≠ first f :=
    fun he => f.1.2.ne (congrArg (fun e : Edge L => e.1.2) he).symm
  have hc : third f ≠ first f :=
    fun he => shifted hL _ _ (both_ne L f) (congrArg (fun e : Edge L => e.1.1) he)
  have hd : fourth f ≠ first f :=
    fun he => f.1.2.ne (congrArg (fun e : Edge L => e.1.2) he).symm
  let b := U (first f)
  let c := U (second f) * ((U (third f))⁻¹ * (U (fourth f))⁻¹)
  have he (x : Spin) : magnetic f (move (first f) x U) = halfTrace (b*x*c) := by
    simp only [magnetic, ContinuousMap.coe_mk, face_formula, moved, fixed hb, fixed hc, fixed hd,
      b, c, mul_assoc]
  simp only [he]
  rw [integral_mul_left_eq_self (fun x => (a - halfTrace (x*c))^2),
    integral_mul_right_eq_self (fun x => (a - halfTrace x)^2)]
  exact trace_variance a

end

/-!
## Local oscillation on the time cylinder
-/

section

variable {L : ℕ} [NeZero L]

/-- Lower bound after paying for the change of one link in the two
positive factors touching the selected slice. -/
def fluctuation (β : ℝ) : ℝ := spread * Real.exp (-(4 * rate β))

theorem fluctuation_pos (β : ℝ) : 0 < fluctuation β :=
  mul_pos spread_pos (Real.exp_pos _)

theorem weight_move {β : ℝ} (hβ : 0 ≤ β) {v : State L} {g : C(Slice L, ℝ)}
    (hg : Regular β v g) (e : Edge L) (x : Spin) (U V : Slice L) :
    Real.exp (-(4 * rate β)) * (bareKernel β U V * g V) ≤
      bareKernel β U (move e x V) * g (move e x V) := by
  let W := move e x V
  let a := rate β * chord x⁻¹ 1
  have h := mul_le_mul (bare_move_right hβ e x⁻¹ U W) (hg.ratio e x⁻¹ W)
    (hg.pos _) (mul_nonneg (Real.exp_pos _).le (bare_positive _ _ _).le)
  have hb : a+a ≤ 4 * rate β := by
    unfold a
    linarith [mul_le_mul_of_nonneg_left (chord_le_two x⁻¹ 1) (rate_nonneg β)]
  rw [show move e x⁻¹ W = V from move_inverse e x V,
    mul_mul_mul_comm (Real.exp a), ← Real.exp_add] at h
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb)
    (mul_nonneg (bare_positive _ _ _).le (hg.pos _)))

theorem variance_weighted {β : ℝ} (hβ : 0 ≤ β) (hL : 2 ≤ L) (f : Face L)
    {v : State L} {g : C(Slice L, ℝ)} (hg : Regular β v g) (U : Slice L) (a : ℝ) :
    fluctuation β * (∫ V, bareKernel β U V * g V ∂law L) ≤
      ∫ V, (a - magnetic f V)^2 * (bareKernel β U V * g V) ∂law L := by
  let e := first f
  let w (V : Slice L) := bareKernel β U V * g V
  let F (V : Slice L) := (a - magnetic f V)^2 * w V
  have hw : Continuous w := (bare_row_cont β U).mul g.continuous
  have hf : Continuous F := ((continuous_const.sub (magnetic f).continuous).pow 2).mul hw
  have hi : Integrable (Function.uncurry (fun x V => F (move e x V)))
      (linkHaar.prod (law L)) := compact_int (hf.comp (continuous_move e))
  have he : ∫ V, F V ∂law L = ∫ x, ∫ V, F (move e x V) ∂law L ∂linkHaar := by
    unfold move
    simp only [integral_mul_right_eq_self F, integral_const, probReal_univ, one_smul]
  change fluctuation β * (∫ V, w V ∂law L) ≤ ∫ V, F V ∂law L
  rw [he, integral_integral_swap hi, ← integral_const_mul]
  refine integral_mono ((compact_int hw).const_mul _) hi.integral_prod_right fun V => ?_
  have hc : Continuous (fun x => (a - magnetic f (move e x V))^2) :=
    (continuous_const.sub ((magnetic f).continuous.comp
      ((continuous_move e).comp (continuous_id.prodMk continuous_const)))).pow _
  have h0 : 0 ≤ w V := mul_nonneg (bare_positive _ _ _).le (hg.pos V)
  rw [fluctuation, mul_assoc]
  refine (mul_le_mul_of_nonneg_right (magnetic_variance hL f V a)
    (mul_nonneg (Real.exp_pos _).le h0)).trans ?_
  rw [← integral_mul_const]
  refine integral_mono ((compact_int hc).mul_const _)
    (compact_int (hf.comp ((continuous_move e).comp
      (continuous_id.prodMk continuous_const)))) fun x => ?_
  exact mul_le_mul_of_nonneg_left (weight_move hβ hg e x U V) (sq_nonneg _)

end

/-!
## Real representatives and the double commutator
-/

section

variable {L : ℕ} [NeZero L]

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

/-- A real representative of a physical vector. -/
def Realized (v : State L) (g : Slice L → ℝ) : Prop :=
  ⇑v.1 =ᵐ[law L] fun U => (g U : ℂ)

namespace Realized

variable {v w : State L} {g k : Slice L → ℝ}

theorem add (hv : Realized v g) (hw : Realized w k) :
    Realized (v+w) (fun U => g U + k U) := by
  unfold Realized at *
  refine (Lp.coeFn_add v.1 w.1).trans ?_
  filter_upwards [hv, hw] with U h j
  rw [Pi.add_apply, h, j, Complex.ofReal_add]

theorem sub (hv : Realized v g) (hw : Realized w k) :
    Realized (v-w) (fun U => g U - k U) := by
  unfold Realized at *
  refine (Lp.coeFn_sub v.1 w.1).trans ?_
  filter_upwards [hv, hw] with U h j
  rw [Pi.sub_apply, h, j, Complex.ofReal_sub]

theorem multiply (hv : Realized v g) (f : Face L) :
    Realized ((loop f).M v) (fun U => magnetic f U * g U) := by
  unfold Realized at *
  refine (observable_apply (loop f) v).trans ?_
  filter_upwards [hv] with U h
  rw [h, Complex.ofReal_mul]
  rfl

theorem step (hv : Realized v g) {β : ℝ} (hβ : 0 ≤ β) :
    Realized ((transfer 2 (cube L) hβ).op v)
      (fun U => ∫ V, bareKernel β U V * g V ∂law L) :=
  (transfer_ae hβ v).trans (Filter.Eventually.of_forall (output_rep hv))

end Realized

/-- The double commutator has kernel proportional to the square of the
difference of two adjacent plaquettes. -/
def oscillation (A T : Op L) : Op L :=
  A*A*T + T*(A*A) - (A*T*A + A*T*A)

theorem oscillation_rep {β : ℝ} (hβ : 0 ≤ β) (f : Face L)
    {v : State L} {g : C(Slice L, ℝ)} (hv : Realized v g) :
    Realized (oscillation (loop f).M (transfer 2 (cube L) hβ).op v) (fun U =>
      ∫ V, (magnetic f U - magnetic f V)^2 * (bareKernel β U V * g V) ∂law L) := by
  let t₀ := ((hv.step hβ).multiply f).multiply f
  let t₁ := ((hv.multiply f).step hβ).multiply f
  let t₂ := ((hv.multiply f).multiply f).step hβ
  unfold Realized
  refine Filter.EventuallyEq.trans ((t₀.add t₂).sub (t₁.add t₁)) ?_
  refine Filter.Eventually.of_forall fun U => ?_
  dsimp only
  have h0 := bare_row_cont β U
  have h1 := (magnetic f).continuous
  have h2 := g.continuous
  have i0 : Integrable (fun V => magnetic f U * (magnetic f U * (bareKernel β U V * g V)))
      (law L) := compact_int (continuous_const.mul (continuous_const.mul (h0.mul h2)))
  have i1 : Integrable (fun V => magnetic f U * (bareKernel β U V * (magnetic f V * g V)))
      (law L) := compact_int (continuous_const.mul (h0.mul (h1.mul h2)))
  have i2 : Integrable (fun V => bareKernel β U V * (magnetic f V * (magnetic f V * g V)))
      (law L) := compact_int (h0.mul (h1.mul (h1.mul h2)))
  simp only [← integral_const_mul]
  rw [← integral_add i0 i2, ← integral_add i1 i1]
  erw [← integral_sub (i0.add i2) (i1.add i1)]
  apply congrArg Complex.ofReal
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only [Pi.add_apply]
  ring

end

/-!
## An adjacent-time fluctuation for every physical plaquette
-/

section

variable {L : ℕ} [NeZero L]

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

theorem oscillation_bound {β : ℝ} (hβ : 0 ≤ β) (hL : 2 ≤ L) (f : Face L)
    {u v : State L} {k g : C(Slice L, ℝ)} (hu : Regular β u k) (hv : Regular β v g) :
    fluctuation β * (⟪u, (transfer 2 (cube L) hβ).op v⟫_ℂ).re ≤
      (⟪u, oscillation (loop f).M (transfer 2 (cube L) hβ).op v⟫_ℂ).re := by
  let T := transfer 2 (cube L) hβ
  let B := oscillation (loop f).M T.op
  have hv' : Realized v g := hv.ae
  have h1 := hv'.step hβ
  have h2 := oscillation_rep hβ f hv'
  unfold Realized at h1 h2
  rw [inner_real_law, inner_real_law, ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℂ) u.1 (T.op v).1).re.const_mul _)
    (L2.integrable_inner (𝕜 := ℂ) u.1 (B v).1).re ?_
  filter_upwards [hu.ae,h1,h2] with U h j l
  change fluctuation β * (⟪u.1 U,(T.op v).1 U⟫_ℂ).re ≤ (⟪u.1 U,(B v).1 U⟫_ℂ).re
  change u.1 U = _ at h
  change (T.op v).1 U = _ at j
  change (B v).1 U = _ at l
  rw [RCLike.inner_apply, RCLike.inner_apply, h, j, l, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (variance_weighted hβ hL f hv U (magnetic f U)) (hu.pos U)

set_option maxHeartbeats 650000 in
theorem thermal_oscillation {β : ℝ} (hβ : 0 ≤ β) (hL : 2 ≤ L)
    {p : ℕ} (hp : 4 ≤ p) (f : Face L) :
    let T := transfer 2 (cube L) hβ
    let A := (loop f).M
    fluctuation β ≤ 2 * (thermalSq T p A - (T.pair p 0 1 A).re) := by
  let T := transfer 2 (cube L) hβ
  let A := (loop f).M
  have hs : star A = A := loop_star f
  have hn : 0 < p-1 := by omega
  have hp' : 0 < p := by omega
  have ha := trace_bound hβ (p := p-1) (by omega) T.op (oscillation A T.op) (fluctuation β)⁻¹
    (fun _ _ _ _ hu hv => (le_inv_mul_iff₀ (fluctuation_pos _)).mpr
      (oscillation_bound hβ hL f hu hv))
  have hb : T.insertTrace (p-1) T.op = ↑(T.Z p) := by
    simpa only [one_mul, Nat.sub_add_cancel hp', trace_identity] using trace_right T (p-1) 1
  rw [le_inv_mul_iff₀ (fluctuation_pos _), hb, Complex.ofReal_re, oscillation,
    trace_sub _ hn, trace_add _ hn, trace_add _ hn, trace_right, trace_left,
    Nat.sub_add_cancel hp', Complex.sub_re, Complex.add_re, Complex.add_re] at ha
  change fluctuation β ≤ 2 * (thermalSq T p A - (T.pair p 0 1 A).re)
  apply le_of_mul_le_mul_right _ (T.pos p hp')
  rw [mul_assoc, sub_mul, pair_zero_Z _ hp', pair_one_Z _ hp', hs]
  linarith

end

/-!
## Uniformly positive magnetic weight at finite positive energy
-/

section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

theorem dress_loop (β : ℝ) {L : ℕ} [NeZero L] (f : Face L) :
    dress β (loop f).M = (loop f).M := by
  rw [dress, mul_assoc, (observable_commute (loop f) (wall Finset.univ β)).eq,
    ← mul_assoc, wall_add, neg_add_cancel, wall_zero, one_mul]

/-- Uniform tightness at the large-energy end. This uses a single step,
without iterating or sending the period to infinity. -/
theorem magnetic_tail {β ε : ℝ} (hβ : 0 < β) (he : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (L : ℕ) [NeZero L] (f : Face L) (p : ℕ), 3 ≤ p → ∀ r : ℝ,
      below (transfer 2 (cube L) hβ.le) p r (loop f).M ≤ 2*r^2*M^2 + 2*ε := by
  obtain ⟨M,hm,h⟩ := local_step hβ 4 8 he
  refine ⟨M,hm,?_⟩
  intro L inst f p hp r
  obtain ⟨Y,Z,_,_,hy,_,ht,hz⟩ :=
    h L (sides f) (loop f).M (sides_card f) (Inside.loop_mem f) (Tame.plaquette f)
  have hi := step_below _ (by omega : 0 < p) ht (hz p hp).2 hy r
  rwa [dress_loop, loop_star] at hi

/-- Positive mass in one compact band of strictly positive energies.
The parameters do not involve the spatial side or the thermal period. -/
theorem magnetic_floor {β : ℝ} (hβ : 0 < β) :
    ∃ r q : ℝ, 0 < r ∧ r ≤ q ∧ q < 1 ∧
      ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ p : ℕ, 4 ≤ p → ∀ f : Face L,
        fluctuation β / 8 ≤ intervalMass (transfer 2 (cube L) hβ.le) p r q (loop f).M := by
  let d := fluctuation β
  have hd : 0 < d := fluctuation_pos _
  obtain ⟨M,_,hM⟩ := magnetic_tail hβ (show 0 < d/16 by positivity)
  let q := 1 - min (1/2) (d/8)
  have hq : q < 1 := sub_lt_self _ (lt_min (by norm_num) (by positivity))
  have hqp : 0 < q := sub_pos.mpr ((min_le_left ..).trans_lt (by norm_num))
  have hq1 : 1-q ≤ d/8 := by rw [show 1-q = min (1/2) (d/8) from sub_sub_cancel ..]; exact min_le_right ..
  obtain ⟨a,ha,ha'⟩ := choose_small (f := fun u : ℝ => 2*u^2*M^2) (by fun_prop)
    (b := d/8) (by simpa using (show 0 < d/8 by positivity))
  let r := min q a
  have hr : 0 < r := lt_min hqp ha
  have hrr : 2*r^2*M^2 ≤ d/8 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le (min_le_right q a) 2) (by norm_num)) (sq_nonneg M)).trans ha'.le
  refine ⟨r,q,hr,min_le_left ..,hq,?_⟩
  intro L inst hL p hp f
  let T := transfer 2 (cube L) hβ.le
  have hi := interval_lower T r q (by omega : 1 < p) hq.le _ (loop_bound f)
  have hg := thermal_oscillation hβ.le hL hp f
  have ht := hM L f p (by omega) r
  change d ≤ 2 * (thermalSq T p (loop f).M - (T.pair p 0 1 (loop f).M).re) at hg
  change d/8 ≤ intervalMass T p r q (loop f).M
  linarith

end

end TruthMines.ThermalPressure
