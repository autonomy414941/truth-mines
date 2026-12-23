module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Polyakov
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopReflection

/-!
# Positivity and log-convexity of the physical winding-line two-point function

Reflection in a plane of sites supplies the even-distance diagonal forms;
reflection halfway between two slices supplies the odd-distance diagonal forms.
The winding trace is gauge invariant because the path closes exactly
after its own period (also for a one-link period).
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

open SU2WilsonBessel

variable {L : Fin 4 → ℕ}

/-- Same transverse site but with arbitrary separation coordinate on the periodic axis. -/
def slice (x : Site4D L) (t : ZMod (L 0)) : Site4D L := Function.update x 0 t

@[simp] theorem slice_zero_coord (x : Site4D L) (t : ZMod (L 0)) : slice x t 0 = t := by simp [slice]

private theorem shift_slice (x : Site4D L) (s t : ZMod (L 0)) :
    timeShiftSite s (slice x t) = slice x (t+s) := by
  funext k
  by_cases hk : k = 0
  · subst k; simp [slice,timeShiftSite,add_comm]
  · simp [slice,timeShiftSite,hk]

private theorem reflect_slice (x : Site4D L) (t : ZMod (L 0)) :
    siteReflect (slice x t) = slice x (-t) := by
  funext k
  by_cases hk : k = 0
  · subst k; simp [slice,siteReflect]
  · simp [slice,siteReflect,hk]

private theorem winding_gauge (d : Fin 4) (x : Site4D L) (g : Site4D L → SUN 2) (U : GaugeConfig 2 L) :
    windingTrace d x (gaugeTransform g U) = windingTrace d x U := by
  have per : shiftSiteN x d (L d) = x := by
    funext k
    by_cases h : k = d
    · subst k; simp [shiftSiteN_coord]
    · simp [shiftSiteN_coord, h]
  unfold windingTrace halfTrace
  rw [straightHolonomy_gaugeTransform, per]
  change ((g x).1 * _ * ((g x)⁻¹).1).trace.re / 2 = _
  rw [Matrix.trace_mul_comm, ← mul_assoc]
  change (((g x)⁻¹ * g x).1 * _).trace.re / 2 = _
  rw [inv_mul_cancel]
  simp

private theorem winding_linkSupport (d : Fin 4) (hd : d ≠ 0) {M : ℕ} (x : Site4D L)
    (hx : 1 ≤ (x 0).val ∧ (x 0).val ≤ M) (U V : GaugeConfig 2 L)
    (h : ∀ e, IsLinkPosHalf M e → U e = V e) : windingTrace d x U = windingTrace d x V := by
  apply congrArg halfTrace
  apply straightHolonomy_congr_slots
  intro j _
  exact h _ (by simpa [IsLinkPosHalf, hd, shiftSiteN_coord, Ne.symm hd] using hx)

private theorem winding_reflect (d : Fin 4) (hd : d ≠ 0) (x : Site4D L) (t : ZMod (L 0))
    (U : GaugeConfig 2 L) :
    windingTrace d (slice x t) (siteReflectConfig U) = windingTrace d (slice x (-t)) U := by
  simp only [windingTrace, straightHolonomy_siteReflect_space U hd, reflect_slice]

private theorem winding_shift (d : Fin 4) (x : Site4D L) (t s : ZMod (L 0)) (U : GaugeConfig 2 L) :
    windingTrace d (slice x t) (timeShiftConfig s U) = windingTrace d (slice x (t+s)) U := by
  simp only [windingTrace, straightHolonomy_timeShiftConfig, shift_slice]

private theorem winding_linkReflect (d : Fin 4) (hd : d ≠ 0) (x : Site4D L) (t : ZMod (L 0))
    (U : GaugeConfig 2 L) :
    windingTrace d (slice x t) (linkReflectConfig U) = windingTrace d (slice x (1-t)) U := by
  simp only [linkReflectConfig, winding_reflect d hd, winding_shift, sub_eq_neg_add]

variable [∀ μ, NeZero (L μ)]

/-- The actual two-point function of two identical parallel Polyakov lines. -/
noncomputable def correlation (β : ℝ) (d : Fin 4) (x : Site4D L) (r : ZMod (L 0)) : ℝ :=
  wilsonExpectation 2 L β (fun U => windingTrace d (slice x 0) U * windingTrace d (slice x r) U)

private theorem correlation_pair (β : ℝ) (d : Fin 4) (x : Site4D L) (t s : ZMod (L 0)) :
    wilsonExpectation 2 L β (fun U => windingTrace d (slice x t) U * windingTrace d (slice x s) U)
      = correlation β d x (s-t) := by
  unfold correlation
  rw [← wilsonExpectation_timeShiftConfig β t (fun U =>
    windingTrace d (slice x 0) U * windingTrace d (slice x (s-t)) U)]
  simp only [winding_shift, zero_add, sub_add_cancel]

private theorem site_pair (β : ℝ) (d : Fin 4) (hd : d ≠ 0) (x : Site4D L) (i j : ℕ) :
    wilsonExpectation 2 L β (fun U => windingTrace d (slice x i) (siteReflectConfig U) *
      windingTrace d (slice x j) U) = correlation β d x ((i+j : ℕ) : ZMod (L 0)) := by
  simp [winding_reflect d hd, correlation_pair, add_comm]

private theorem link_pair (β : ℝ) (d : Fin 4) (hd : d ≠ 0) (x : Site4D L) (i j : ℕ) :
    wilsonExpectation 2 L β (fun U => windingTrace d (slice x (i+1)) (linkReflectConfig U) *
      windingTrace d (slice x (j+1)) U) = correlation β d x ((i+1+j : ℕ) : ZMod (L 0)) := by
  simp only [winding_linkReflect d hd, correlation_pair, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

private theorem positive_site {M : ℕ} (he : L 0 = 2*M) (β : ℝ) (d : Fin 4) (hd : d ≠ 0)
    (x : Site4D L) (i : ℕ) (hi : i ≤ M) :
    0 ≤ correlation β d x ((i+i : ℕ) : ZMod (L 0)) := by
  have hM := NeZero.pos (L 0)
  have hs : ((slice x (i : ZMod (L 0))) 0).val ≤ M := by
    simpa only [slice_zero_coord, ZMod.val_natCast_of_lt (by omega : i < L 0)] using hi
  let F := windingTrace d (slice x (i : ZMod (L 0)))
  have h := (wilsonExpectationC_siteReflect_pos he β (F := fun U => (F U : ℂ))
    (Complex.continuous_ofReal.comp (continuous_windingTrace _ _))
    (fun U V h => congrArg Complex.ofReal (winding_support d hd _ hs U V h))).2
  simpa only [F, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    wilsonExpectationC_ofReal_eq, Complex.ofReal_re, site_pair β d hd] using h

private theorem positive_link {M : ℕ} (he : L 0 = 2*M) (hm : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β)
    (d : Fin 4) (hd : d ≠ 0) (x : Site4D L) (i : ℕ) (hi : i < M) :
    0 ≤ correlation β d x ((i+1+i : ℕ) : ZMod (L 0)) := by
  have hs : 1 ≤ (slice x ((i:ZMod (L 0))+1) 0).val ∧ (slice x ((i:ZMod (L 0))+1) 0).val ≤ M := by
    rw [slice_zero_coord, ← Nat.cast_succ, ZMod.val_natCast_of_lt (by omega : i+1 < L 0)]
    omega
  let F := windingTrace d (slice x ((i:ZMod (L 0))+1))
  have h := (wilsonExpectationC_linkReflect_pos he hm hβ (F := fun U => (F U : ℂ))
    (Complex.continuous_ofReal.comp (continuous_windingTrace _ _))
    (fun g U => congrArg Complex.ofReal (winding_gauge d _ g U))
    (fun U V h => congrArg Complex.ofReal (winding_linkSupport d hd _ hs U V h))).2
  simpa only [F, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    wilsonExpectationC_ofReal_eq, Complex.ofReal_re, link_pair β d hd] using h

private theorem site_schwarz {M : ℕ} (he : L 0 = 2*M) (β : ℝ) (d : Fin 4) (hd : d ≠ 0)
    (x : Site4D L) (i j : ℕ) (hi : i ≤ M) (hj : j ≤ M) :
    correlation β d x ((i+j : ℕ) : ZMod (L 0)) ^ 2 ≤
    correlation β d x ((i+i : ℕ) : ZMod (L 0)) * correlation β d x ((j+j : ℕ) : ZMod (L 0)) := by
  have hL := NeZero.pos (L 0)
  have hloc (k : ℕ) (hk : k ≤ M) :
      ((slice x (k:ZMod (L 0))) 0).val ≤ M := by
    simpa only [slice_zero_coord, ZMod.val_natCast_of_lt (by omega : k < L 0)] using hk
  simpa only [site_pair β d hd] using reflectedCS he β
    (windingTrace d (slice x i)) (windingTrace d (slice x j))
    (continuous_windingTrace _ _) (continuous_windingTrace _ _)
    (winding_support d hd _ (hloc i hi)) (winding_support d hd _ (hloc j hj))

private theorem link_schwarz {M : ℕ} (he : L 0 = 2*M) (hm : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β)
    (d : Fin 4) (hd : d ≠ 0) (x : Site4D L) (i j : ℕ) (hi : i < M) (hj : j < M) :
    correlation β d x ((i+1+j : ℕ) : ZMod (L 0)) ^ 2 ≤
    correlation β d x ((i+1+i : ℕ) : ZMod (L 0)) * correlation β d x ((j+1+j : ℕ) : ZMod (L 0)) := by
  have hloc (k : ℕ) (hk : k < M) :
      1 ≤ (slice x ((k:ZMod (L 0))+1) 0).val ∧ (slice x ((k:ZMod (L 0))+1) 0).val ≤ M := by
    rw [slice_zero_coord, ← Nat.cast_succ, ZMod.val_natCast_of_lt (by omega : k+1 < L 0)]
    omega
  simpa only [link_pair β d hd] using wilsonExpectation_linkReflect_cauchy_schwarz_real he hm hβ
    (continuous_windingTrace d (slice x ((i:ZMod (L 0))+1)))
    (continuous_windingTrace d (slice x ((j:ZMod (L 0))+1)))
    (winding_gauge d _) (winding_gauge d _)
    (winding_linkSupport d hd _ (hloc i hi)) (winding_linkSupport d hd _ (hloc j hj))

theorem correlation_nonneg {M : ℕ} (he : L 0 = 2*M) (hm : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β)
    (d : Fin 4) (hd : d ≠ 0) (x : Site4D L) (k : ℕ) (hk : k ≤ M) :
    0 ≤ correlation β d x (k : ZMod (L 0)) := by
  let j := k / 2
  by_cases h : k % 2 = 0
  · have eq : k = j+j := by dsimp [j]; omega
    rw [eq]; exact positive_site he β d hd x j (by omega)
  · have eq : k = j+1+j := by dsimp [j]; omega
    rw [eq]; exact positive_link he hm hβ d hd x j (by omega)

theorem correlation_logConvex {M : ℕ} (he : L 0 = 2*M) (hm : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β)
    (d : Fin 4) (hd : d ≠ 0) (x : Site4D L) (k : ℕ) (hk : k+2 ≤ M) :
    correlation β d x ((k+1 : ℕ) : ZMod (L 0)) ^ 2 ≤
    correlation β d x (k : ZMod (L 0)) * correlation β d x ((k+2 : ℕ) : ZMod (L 0)) := by
  let j := k / 2
  by_cases h : k % 2 = 0
  · have a : j+j = k := by dsimp [j]; omega
    have b : j+(j+1) = k+1 := by omega
    have c : (j+1)+(j+1) = k+2 := by omega
    simpa only [a,b,c] using site_schwarz he β d hd x j (j+1) (by omega) (by omega)
  · have a : j+1+j = k := by dsimp [j]; omega
    have b : j+1+(j+1) = k+1 := by omega
    have c : (j+1)+1+(j+1) = k+2 := by omega
    simpa only [a,b,c] using link_schwarz he hm hβ d hd x j (j+1) (by omega) (by omega)

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
