/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticMetricIsometryRigidity
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticKillingPoleRotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Smooth pole periods of an actual complete Killing flow

Two critical poles in the same connected open surface share the true
period group of the isometric flow. The first-jet rotation identity
at either pole is the actual global period, by native metric-isometry
rigidity. Evaluating that period at the opposite pole gives the
integer rotation number; the reverse period gives the opposite
inequality. This is the smooth no-strut condition in BY3 Step 4,
without an assumed global polar chart or spherical topology.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
open TruthMines.Results.StaticDeSitterSimpleRicciRigidity.BoundaryMetricRigidity

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.BoundaryKillingFlow

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace E N]
  [T2Space N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ N

omit [T2Space N] in
/-- The time slice is an actual smooth metric isometry of its admitted
domain, not an externally supplied circle action. -/
theorem timeSlice_metric_isometry (g : PseudoRiemannianMetric I₀ N)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : N → Type _))
    (hmet : g.Compatible D) (htor : D.torsion = 0) (X : Fld)
    (hX : ContMDiff I₀ (I₀).tangent ∞ (T% X))
    (hkill : ∀ p u v, g.form p (D X p u) v + g.form p u (D X p v) = 0)
    (F : NativeMaximalFlow X) (t : ℝ) :
    IsMetricLocalIsometry g g (F.timeSlice t) := by
  refine ⟨(F.timeSlice_smooth t).1,(F.timeSlice_smooth t).2,?_⟩
  intro p hp u v
  exact metric_isometry_of_killing g D hmet htor X hX hkill F hp u v

/-- The first-jet identity at a true fixed pole makes its full rotation
time an actual period on the connected open component. -/
theorem fixedFlow_period_on_component (g : PseudoRiemannianMetric I₀ N)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : N → Type _))
    (hmet : g.Compatible D) (htor : D.torsion = 0) (X : Fld)
    (hX : ContMDiff I₀ (I₀).tangent ∞ (T% X))
    (hkill : ∀ p u v, g.form p (D X p u) v + g.form p u (D X p v) = 0)
    (F : NativeMaximalFlow X) (hdom : F.domain = univ)
    {U : Set N} (oU : IsOpen U) (pU : IsPreconnected U)
    (p : N) (hpU : p ∈ U) (hp : X p = 0)
    (J : E →L[ℝ] E) (hJ : ∀ v : E, J (J v) = -v)
    (a : ℝ) (ha : a ≠ 0) (hD : ∀ v : E, D X p v = a • J v) :
    EqOn (F.flow (2*Real.pi/a)) id U := by
  let t := 2*Real.pi/a
  let e := F.timeSlice t
  let e₀ := OpenPartialHomeomorph.refl N
  have hs : e.source = univ := by
    ext x
    change (t,x) ∈ F.domain ↔ x ∈ univ
    rw [hdom]
    simp
  have hs₀ : e₀.source = univ := rfl
  have hi : IsMetricLocalIsometry g g e :=
    timeSlice_metric_isometry g D hmet htor X hX hkill F t
  have hi₀ : IsMetricLocalIsometry g g e₀ := by
    refine ⟨contMDiff_id.contMDiffOn,contMDiff_id.contMDiffOn,?_⟩
    intro x hx v w
    change g.form x (mfderiv I₀ I₀ id x v) (mfderiv I₀ I₀ id x w) = g.form x v w
    rw [mfderiv_id]
    rfl
  have hv : e p = e₀ p := maximalFlow_fixed_of_zero X F p hp t
  have hangle : a*t = 2*Real.pi := by dsimp [t]; field_simp [ha]
  have hdiff (v : E) : (mfderiv I₀ I₀ (e : N → N) p v : E) = v := by
    change (mfderiv I₀ I₀ (F.flow t) p v : E) = v
    rw [fixedFlow_differential_rotation D htor X hX F hdom p hp J hJ a hD v t,
      hangle,Real.cos_two_pi,Real.sin_two_pi,one_smul,zero_smul,add_zero]
  have hd : mfderiv I₀ I₀ e p = hv ▸ mfderiv I₀ I₀ e₀ p := by
    have hder₀ : (mfderiv I₀ I₀ (e₀ : N → N) p : E →L[ℝ] E) =
        ContinuousLinearMap.id ℝ E := by
      change (mfderiv I₀ I₀ id p : E →L[ℝ] E) = _
      rw [mfderiv_id]
      rfl
    have hcast : ∀ {q q' : N} (h : q = q')
        (L : TangentSpace I₀ p →L[ℝ] TangentSpace I₀ q'),
        (h ▸ L : TangentSpace I₀ p →L[ℝ] TangentSpace I₀ q) = (L : E →L[ℝ] E) := by
      rintro _ _ rfl _
      rfl
    have hde : (mfderiv I₀ I₀ (e : N → N) p : E →L[ℝ] E) =
        ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext hdiff
    exact hde.trans (hder₀.symm.trans (hcast hv (mfderiv I₀ I₀ e₀ p)).symm)
  have he := metricIsometry_agrees_on_preconnected hi hi₀ hs hs₀ oU pU
    (by rw [hs]; exact subset_univ _) (by rw [hs₀]; exact subset_univ _) hpU hv hd
  exact he

/-- Evaluating a genuine global period at another actual fixed pole gives
an integer rotation number in its tangent fibre. -/
theorem fixedFlow_period_ratio [Nontrivial E] (g : PseudoRiemannianMetric I₀ N)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : N → Type _))
    (htor : D.torsion = 0) (X : Fld)
    (hX : ContMDiff I₀ (I₀).tangent ∞ (T% X))
    (F : NativeMaximalFlow X) (hdom : F.domain = univ)
    {U : Set N} (oU : IsOpen U) (q : N) (hqU : q ∈ U) (hq : X q = 0)
    (J : E →L[ℝ] E) (hJ : ∀ v : E, J (J v) = -v)
    (hskew : ∀ v : E, g.form q (J v) v = 0)
    (hpos : ∀ v : E, v ≠ 0 → 0 < g.form q v v)
    (a b : ℝ) (ha : a ≠ 0) (hD : ∀ v : E, D X q v = b • J v)
    (hper : EqOn (F.flow (2*Real.pi/a)) id U) :
    ∃ n : ℤ, (n : ℝ) = b/a := by
  let t := 2*Real.pi/a
  have hgerm : F.flow t =ᶠ[𝓝 q] id := by
    filter_upwards [oU.mem_nhds hqU] with x hx
    exact hper hx
  have hd := hgerm.mfderiv_eq (I := I₀) (I' := I₀)
  rw [mfderiv_id] at hd
  obtain ⟨v,hv⟩ := exists_ne (0 : E)
  have hval : (mfderiv I₀ I₀ (F.flow t) q v : E) = v := by
    have hh := congrArg (fun L : E →L[ℝ] E => L v) hd
    change Eq (α := E) ((mfderiv I₀ I₀ (F.flow t) q) v) v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, tangentSpaceCast] at hh
    exact hh.trans (by rfl)
  have hrot := fixedFlow_differential_rotation D htor X hX F hdom q hq J hJ b hD v t
  rw [hval] at hrot
  have heq := congrArg (fun w : E => g.form q w v) hrot.symm
  have hcos : Real.cos (b*t) = 1 := by
    have hh : Real.cos (b*t) * g.form q v v = 1 * g.form q v v := by
      simpa [map_add,map_smul,add_apply,
        smul_apply,hskew] using heq
    exact mul_right_cancel₀ (ne_of_gt (hpos v hv)) hh
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff (b*t)).1 hcos
  refine ⟨n,?_⟩
  have hpi : 2*Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  calc
    (n : ℝ) = ((n : ℝ)*(2*Real.pi))/(2*Real.pi) := by field_simp [hpi]
    _ = b/a := by
      rw [hn]
      dsimp [t]
      field_simp [ha,Real.pi_ne_zero]

/-- The true north and south angular rates have equal magnitude and
opposite signs. This is the geometric smooth-pole regularity condition,
deduced from the actual complete flow and intrinsic metric. -/
theorem equal_signed_pole_rates [Nontrivial E] (g : PseudoRiemannianMetric I₀ N)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : N → Type _))
    (hmet : g.Compatible D) (htor : D.torsion = 0) (X : Fld)
    (hX : ContMDiff I₀ (I₀).tangent ∞ (T% X))
    (hkill : ∀ p u v, g.form p (D X p u) v + g.form p u (D X p v) = 0)
    (hpos : ∀ p (v : E), v ≠ 0 → 0 < g.form p v v)
    (F : NativeMaximalFlow X) (hdom : F.domain = univ)
    {U : Set N} (oU : IsOpen U) (pU : IsPreconnected U)
    (p q : N) (hpU : p ∈ U) (hqU : q ∈ U) (hp : X p = 0) (hq : X q = 0)
    (Jp Jq : E →L[ℝ] E)
    (hJp : ∀ v : E, Jp (Jp v) = -v) (hJq : ∀ v : E, Jq (Jq v) = -v)
    (hsp : ∀ v : E, g.form p (Jp v) v = 0)
    (hsq : ∀ v : E, g.form q (Jq v) v = 0)
    (a b : ℝ) (ha : 0 < a) (hb : b < 0)
    (hDp : ∀ v : E, D X p v = a • Jp v)
    (hDq : ∀ v : E, D X q v = b • Jq v) :
    a+b = 0 := by
  have hpera := fixedFlow_period_on_component g D hmet htor X hX hkill F hdom
    oU pU p hpU hp Jp hJp a ha.ne' hDp
  have hperb := fixedFlow_period_on_component g D hmet htor X hX hkill F hdom
    oU pU q hqU hq Jq hJq b hb.ne hDq
  obtain ⟨k,hk⟩ := fixedFlow_period_ratio g D htor X hX F hdom
    oU q hqU hq Jq hJq hsq (hpos q) a b ha.ne' hDq hpera
  obtain ⟨l,hl⟩ := fixedFlow_period_ratio g D htor X hX F hdom
    oU p hpU hp Jp hJp hsp (hpos p) b a hb.ne hDp hperb
  have hkneg : (k : ℝ) < 0 := by rw [hk]; exact div_neg_of_neg_of_pos hb ha
  have hlneg : (l : ℝ) < 0 := by rw [hl]; exact div_neg_of_pos_of_neg ha hb
  have hkz : k < 0 := by exact_mod_cast hkneg
  have hlz : l < 0 := by exact_mod_cast hlneg
  have hk1 : k ≤ -1 := by omega
  have hl1 : l ≤ -1 := by omega
  have hkR : b/a ≤ -1 := by rw [←hk]; exact_mod_cast hk1
  have hlR : a/b ≤ -1 := by rw [←hl]; exact_mod_cast hl1
  have h₁ := (div_le_iff₀ ha).mp hkR
  have h₂ := (div_le_iff_of_neg hb).mp hlR
  linarith

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.BoundaryKillingFlow
