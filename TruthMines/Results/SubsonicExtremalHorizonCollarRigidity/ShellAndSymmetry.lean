/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.EntryGeometry
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The genuine shell symmetries and the periodic vacuum collar

The diagonal stationary action and its actual Fréchet derivatives yield
periodicity in the null-generator coordinate even when the rotation has
fixed axes or finite stabilizers. These facts use the specified action,
not a replacement linear or free torus action.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

@[simp] lemma proj4_embed4 (v : ℝ) (X : E4) : proj4 (embed4 v X) = X := by
  funext a; rfl

@[simp] lemma embed4_zero_coord (v : ℝ) (X : E4) : embed4 v X 0 = v := rfl

@[simp] lemma embed4_succ_coord (v : ℝ) (X : E4) (a : I4) : embed4 v X a.succ = X a := rfl

@[simp] lemma embed4_proj4 (x : E) : embed4 (x 0) (proj4 x) = x := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

/-- The spatial projection in the specified product norm. -/
def proj4CLM : E →L[ℝ] E4 :=
  ContinuousLinearMap.pi (fun a : I4 => ContinuousLinearMap.proj a.succ)

@[simp] lemma proj4CLM_apply (x : E) : proj4CLM x = proj4 x := rfl

/-- Insert the time component, using the native product continuous linear maps. -/
def embed4CLM : (ℝ × E4) →L[ℝ] E :=
  ContinuousLinearMap.pi
    (Fin.cases (ContinuousLinearMap.fst ℝ ℝ E4)
      (fun a : I4 => (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℝ ℝ E4)))

@[simp] lemma embed4CLM_apply (p : ℝ × E4) : embed4CLM p = embed4 p.1 p.2 := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

lemma continuous_proj4 : Continuous proj4 := proj4CLM.continuous

lemma contDiff_proj4 : ContDiff ℝ ∞ proj4 := proj4CLM.contDiff

lemma contDiff_embed4 : ContDiff ℝ ∞ (fun p : ℝ × E4 => embed4 p.1 p.2) := by
  have h : (fun p : ℝ × E4 => embed4CLM p) = fun p => embed4 p.1 p.2 :=
    funext embed4CLM_apply
  rw [← h]
  exact embed4CLM.contDiff

lemma form_basis (m : Matrix I I ℝ) (i j : I) : form m (e i) (e j) = m i j := by
  simp [form, e, Pi.single_apply]

namespace HorizonShell4

lemma collar_isOpen (S : HorizonShell4) (ε : ℝ) : IsOpen (S.collar ε) := by
  have h : IsOpen (S.U_shell ∩ (fun X : E4 => |S.r_fn X|) ⁻¹' Iio ε) :=
    (continuous_abs.comp_continuousOn S.smooth_r.continuousOn).isOpen_inter_preimage
      S.isOpen_shell isOpen_Iio
  exact h.preimage continuous_proj4

lemma collar_mono (S : HorizonShell4) {ε η : ℝ} (h : ε ≤ η) :
    S.collar ε ⊆ S.collar η :=
  fun _ hx => ⟨hx.1, hx.2.trans_le h⟩

lemma rotFlow5_mapsTo (S : HorizonShell4) (θ ε : ℝ) :
    MapsTo (S.rotFlow5 θ) (S.collar ε) (S.collar ε) := by
  intro x hx
  change proj4 (embed4 (x 0) (S.rotFlow θ (proj4 x))) ∈ S.U_shell ∧
    |S.r_fn (proj4 (embed4 (x 0) (S.rotFlow θ (proj4 x))))| < ε
  rw [proj4_embed4, S.rot_preserves_r θ _ hx.1]
  exact ⟨S.rot_mapsTo θ hx.1, hx.2⟩

lemma stationaryFlow_mapsTo (S : HorizonShell4) (Ω s ε : ℝ) :
    MapsTo (S.stationaryFlow Ω s) (S.collar ε) (S.collar ε) := by
  intro x hx
  change proj4 (embed4 (x 0 + s) (S.rotFlow (s * Ω) (proj4 x))) ∈ S.U_shell ∧
    |S.r_fn (proj4 (embed4 (x 0 + s) (S.rotFlow (s * Ω) (proj4 x))))| < ε
  rw [proj4_embed4, S.rot_preserves_r (s * Ω) _ hx.1]
  exact ⟨S.rot_mapsTo (s * Ω) hx.1, hx.2⟩

lemma vTranslationFlow_mapsTo (S : HorizonShell4) (s ε : ℝ) :
    MapsTo (vTranslationFlow s) (S.collar ε) (S.collar ε) := by
  intro x hx
  simpa only [vTranslationFlow, collar, proj4_embed4, Set.mem_ofPred_eq] using hx

lemma vTranslationFlow_eq_add (s : ℝ) :
    vTranslationFlow s = (fun x : E => x + s • e 0) := by
  funext x i
  refine Fin.cases ?_ (fun a => ?_) i
  · simp [vTranslationFlow, e]
  · simp [vTranslationFlow, e, proj4, Fin.succ_ne_zero]

lemma vTranslationFlow_fderiv (s : ℝ) (x : E) :
    fderiv ℝ (vTranslationFlow s) x = ContinuousLinearMap.id ℝ E := by
  rw [vTranslationFlow_eq_add s]
  exact ((hasFDerivAt_id x).add_const (s • e 0)).fderiv

lemma rotAfterStationary (S : HorizonShell4) (Ω s : ℝ) {x : E}
    (hx : proj4 x ∈ S.U_shell) :
    S.rotFlow5 (-(s * Ω)) (S.stationaryFlow Ω s x) = vTranslationFlow s x := by
  unfold rotFlow5 stationaryFlow vTranslationFlow
  rw [embed4_zero_coord, proj4_embed4, ← S.rot_add _ _ _ hx, neg_add_cancel,
    S.rot_zero _ hx]

lemma rotFlow_neg_period (S : HorizonShell4) {X : E4} (hX : X ∈ S.U_shell) :
    S.rotFlow (-(2 * Real.pi)) X = X := by
  have h := S.rot_add (-(2 * Real.pi)) (2 * Real.pi) X hX
  rw [neg_add_cancel, S.rot_zero X hX, S.rot_period X hX] at h
  exact h.symm

/-- Smoothness of the actual rotation in every open shell, including axes. -/
lemma contDiffOn_rotFlow5 (S : HorizonShell4) (θ ε : ℝ) :
    ContDiffOn ℝ ∞ (S.rotFlow5 θ) (S.collar ε) := by
  have hpre : ContDiffOn ℝ ∞ (fun x : E => (θ, proj4 x)) (S.collar ε) :=
    (contDiff_const.prodMk contDiff_proj4).contDiffOn
  have hm : MapsTo (fun x : E => (θ, proj4 x)) (S.collar ε) (univ ×ˢ S.U_shell) :=
    fun x hx => ⟨mem_univ _, hx.1⟩
  have hr := S.smooth_rot.comp hpre hm
  have ht : ContDiffOn ℝ ∞ (fun x : E => x 0) (S.collar ε) :=
    (ContinuousLinearMap.proj (0 : I) : E →L[ℝ] ℝ).contDiff.contDiffOn
  have hpair : ContDiffOn ℝ ∞ (fun x : E => (x 0, S.rotFlow θ (proj4 x))) (S.collar ε) :=
    ht.prodMk hr
  exact contDiff_embed4.comp_contDiffOn hpair

lemma contDiffOn_stationaryFlow (S : HorizonShell4) (Ω s ε : ℝ) :
    ContDiffOn ℝ ∞ (S.stationaryFlow Ω s) (S.collar ε) := by
  have hpre : ContDiffOn ℝ ∞ (fun x : E => (s * Ω, proj4 x)) (S.collar ε) :=
    (contDiff_const.prodMk contDiff_proj4).contDiffOn
  have hm : MapsTo (fun x : E => (s * Ω, proj4 x)) (S.collar ε) (univ ×ˢ S.U_shell) :=
    fun x hx => ⟨mem_univ _, hx.1⟩
  have hr := S.smooth_rot.comp hpre hm
  have ht : ContDiff ℝ ∞ (fun x : E => x 0 + s) :=
    ((ContinuousLinearMap.proj (0 : I) : E →L[ℝ] ℝ).contDiff).add contDiff_const
  exact contDiff_embed4.comp_contDiffOn (ht.contDiffOn.prodMk hr)

/-- A positive null-generator period forced by the diagonal stationary action. -/
def period (Ω : ℝ) : ℝ := 2 * Real.pi / |Ω|

lemma period_pos {Ω : ℝ} (hΩ : Ω ≠ 0) : 0 < period Ω :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) (abs_pos.mpr hΩ)

lemma stationaryFlow_period_eq_translation (S : HorizonShell4) {Ω : ℝ} (hΩ : Ω ≠ 0)
    {x : E} (hx : proj4 x ∈ S.U_shell) :
    S.stationaryFlow Ω (period Ω) x = vTranslationFlow (period Ω) x := by
  unfold stationaryFlow vTranslationFlow
  congr 1
  rcases lt_or_gt_of_ne hΩ with hneg | hpos
  · have h : period Ω * Ω = -(2 * Real.pi) := by
      unfold period
      rw [abs_of_neg hneg]
      field_simp [hΩ]
    rw [h, S.rotFlow_neg_period hx]
  · have h : period Ω * Ω = 2 * Real.pi := by
      unfold period
      rw [abs_of_pos hpos]
      field_simp [hΩ]
    rw [h, S.rot_period _ hx]

end HorizonShell4

/-- The metric is genuinely periodic in the null-generator coordinate: the
derivative of the stationary action at one full rotation is the identity,
not merely an action with the same point value. -/
theorem metric_periodic_translation_base
    {S : HorizonShell4} {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0)
    {x : E} (hx : x ∈ S.collar S.r₀) :
    g (HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) x) = g x := by
  let P := HorizonShell4.period Ω
  have he : S.stationaryFlow Ω P =ᶠ[𝓝 x] HorizonShell4.vTranslationFlow P := by
    filter_upwards [(S.collar_isOpen S.r₀).mem_nhds hx] with y hy
    exact S.stationaryFlow_period_eq_translation hΩ hy.1
  have hd : fderiv ℝ (S.stationaryFlow Ω P) x = ContinuousLinearMap.id ℝ E :=
    (he.fderiv_eq (𝕜 := ℝ)).trans (HorizonShell4.vTranslationFlow_fderiv P x)
  ext i j
  have h := hg.stationary_isometry P x hx (e i) (e j)
  rw [hd, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    he.eq_of_nhds, form_basis, form_basis] at h
  exact h

theorem metric_periodic_translation
    {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hΩ : Ω ≠ 0) (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {x : E} (hx : x ∈ S.collar S.r₀) :
    g (HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) x) = g x :=
  metric_periodic_translation_base hg.toGaussianNullVacuumData4 hΩ hx

/-- Once rotation rigidity has been proved on a subcollar, the given
stationary isometry yields the null-generator translations on that same
subcollar. No analyticity or extra Killing assumption is needed. -/
theorem vTranslationFlow_isometry_of_collarRigidity
    {S : HorizonShell4} {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {ε : ℝ} (hε : ε ≤ S.r₀)
    (hrot : ∀ θ : ℝ, ∀ x ∈ S.collar ε, ∀ u v,
      form (g (S.rotFlow5 θ x))
        (fderiv ℝ (S.rotFlow5 θ) x u) (fderiv ℝ (S.rotFlow5 θ) x v) = form (g x) u v) :
    ∀ s : ℝ, ∀ x ∈ S.collar ε, ∀ u v,
      form (g (HorizonShell4.vTranslationFlow s x))
        (fderiv ℝ (HorizonShell4.vTranslationFlow s) x u)
        (fderiv ℝ (HorizonShell4.vTranslationFlow s) x v) = form (g x) u v := by
  intro s x hx u v
  let T := S.stationaryFlow Ω s
  let Z := S.rotFlow5 (-(s * Ω))
  have hTx : T x ∈ S.collar ε := S.stationaryFlow_mapsTo Ω s ε hx
  have hTd : DifferentiableAt ℝ T x :=
    ((S.contDiffOn_stationaryFlow Ω s ε).contDiffAt
      ((S.collar_isOpen ε).mem_nhds hx)).differentiableAt (by simp)
  have hZd : DifferentiableAt ℝ Z (T x) :=
    ((S.contDiffOn_rotFlow5 (-(s * Ω)) ε).contDiffAt
      ((S.collar_isOpen ε).mem_nhds hTx)).differentiableAt (by simp)
  have he : Z ∘ T =ᶠ[𝓝 x] HorizonShell4.vTranslationFlow s := by
    filter_upwards [(S.collar_isOpen ε).mem_nhds hx] with y hy
    exact S.rotAfterStationary Ω s hy.1
  have hd : fderiv ℝ (HorizonShell4.vTranslationFlow s) x =
      (fderiv ℝ Z (T x)).comp (fderiv ℝ T x) :=
    (he.fderiv_eq (𝕜 := ℝ)).symm.trans (fderiv_comp x hZd hTd)
  rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← he.eq_of_nhds]
  exact (hrot (-(s * Ω)) (T x) hTx (fderiv ℝ T x u) (fderiv ℝ T x v)).trans
    (hg.stationary_isometry s x (S.collar_mono hε hx) u v)

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
