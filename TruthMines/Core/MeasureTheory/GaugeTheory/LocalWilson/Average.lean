module

public import TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson.Geometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Elimination of a transported link by Wilson resampling

The Wilson factor K(X,Y) couples a transported bottom edge X to its successor Y.
Write D for the rest of the incident weight, supported on later layers. Instead
of estimating any inverse of K, test a putative annihilator against a family
of later insertions and apply the separation theorem on one group copy.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson

open _root_.MeasureTheory
open scoped Matrix

variable {N : ℕ}

theorem continuous_average {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] {f : X → Y → ℂ}
    (hf : Continuous (Function.uncurry f)) : Continuous fun x => ∫ y, f x y ∂ν := by
  let q : C(Y, C(X, ℂ)) := ContinuousMap.curry ⟨_, hf.comp continuous_swap⟩
  have hi : Integrable q ν :=
    q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (fun x => ∫ y, f x y ∂ν) = ⇑(∫ y, q y ∂ν) := by
    funext x
    exact (ContinuousMap.integral_apply hi x).symm
  rw [he]
  exact ContinuousMap.continuous _

namespace Edge

variable (e : Edge) (β : ℝ)

/-- Resample Y against the local weight and divide by the original weight.
This linear operator preserves pairings against functions independent
of Y under a Wilson law. It need not preserve constants pointwise. -/
def resample (W : C(LinkField (SUN N), ℂ)) (hn : ∀ ω, W ω ≠ 0)
    (F : C(LinkField (SUN N), ℂ)) : C(LinkField (SUN N), ℂ) where
  toFun ω := (W ω)⁻¹ * ∫ v, W (Function.update ω e.upper v) *
    F (Function.update ω e.upper v) ∂sunHaar N
  continuous_toFun := by
    apply (W.continuous.inv₀ hn).mul
    apply continuous_average
    exact (W.continuous.comp (continuous_update e.upper)).mul
      (F.continuous.comp (continuous_update e.upper))

variable (D : C(LinkField (SUN N), ℂ))

/-- Hold the lower link at z and vary only its successor. -/
private def profile (F : C(LinkField (SUN N), ℂ)) (z : SUN N) (ω : LinkField (SUN N)) : ℂ :=
  ∫ v, kinetic β z v * D (Function.update ω e.upper v) *
    F (e.put (Function.update ω e.upper v) z) ∂sunHaar N

private theorem continuous_profile (F : C(LinkField (SUN N), ℂ)) {X : Type*}
    [TopologicalSpace X] [CompactSpace X] {z : X → SUN N} {ω : X → LinkField (SUN N)}
    (hz : Continuous z) (hω : Continuous ω) :
    Continuous fun x => e.profile β D F (z x) (ω x) := by
  unfold profile
  apply continuous_average
  have hu : Continuous fun p : X × SUN N => Function.update (ω p.1) e.upper p.2 :=
    (continuous_update e.upper).comp ((hω.comp continuous_fst).prodMk continuous_snd)
  exact ((continuous_kinetic β (hz.comp continuous_fst) continuous_snd).mul
    (D.continuous.comp hu)).mul (F.continuous.comp (e.continuous_put hu (hz.comp continuous_fst)))

private def later (hD : ∀ ω, D ω ≠ 0) (F : C(LinkField (SUN N), ℂ)) (u : SUN N) :
    C(LinkField (SUN N), ℂ) :=
  ⟨fun ω => (D ω)⁻¹ * e.profile β D F (u⁻¹ * ω e.upper) ω,
    (D.continuous.inv₀ hD).mul (e.continuous_profile β D F
      (continuous_const.mul (continuous_apply e.upper)) continuous_id)⟩

private theorem later_reads (hD : ∀ ω, D ω ≠ 0) {b : ℕ} (hb : 1 ≤ b)
    (hd : DependsOnWindow 1 b D) {S : Finset Edge} {F : C(LinkField (SUN N), ℂ)}
    (hf : Reads (insert e S) b F) (u : SUN N) : Reads S b (e.later β D hD F u) := by
  intro ω ω' h0 h1
  have hy : ω e.upper = ω' e.upper := h1 e.upper (by simp) (by simp [hb])
  simp only [later, ContinuousMap.coe_mk, hd ω ω' h1, hy, profile]
  refine congrArg (_ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_))
  have hv : ∀ a : LinkZ4, 1 ≤ a.1 0 → a.1 0 ≤ b →
      Function.update ω e.upper v a = Function.update ω' e.upper v a := by
    intro a ha ha'
    by_cases he : a = e.upper
    · subst a
      simp
    · simp only [Function.update_of_ne he, h1 a ha ha']
  rw [hd _ _ hv]
  congr 1
  apply hf
  · intro d hd'
    rcases Finset.mem_insert.mp hd' with rfl | hm
    · rw [carried_put, carried_put]
    · by_cases he : d = e
      · subst d
        rw [carried_put, carried_put]
      · rw [carried_other_put _ he, carried_other_put _ he, carried_update, carried_update, h0 d hm]
  · intro a ha ha'
    rw [put_later _ _ _ ha, put_later _ _ _ ha]
    exact hv a ha ha'

variable (W : C(LinkField (SUN N), ℂ))

/-- Rotate the fixed lower link before taking the averaged insertion. -/
private def response (hn : ∀ ω, W ω ≠ 0) (F : C(LinkField (SUN N), ℂ)) :
    C(SUN N, C(LinkField (SUN N), ℂ)) :=
  ContinuousMap.curry ⟨fun p : SUN N × (LinkField (SUN N)) =>
    (W p.2)⁻¹ * e.profile β D F (p.1⁻¹ * e.carried p.2) p.2,
    ((W.continuous.comp continuous_snd).inv₀ fun p => hn p.2).mul
      (e.continuous_profile β D F (continuous_fst.inv.mul
        (e.continuous_carried.comp continuous_snd)) continuous_snd)⟩

private theorem response_one (hn : ∀ ω, W ω ≠ 0)
    (hw : ∀ ω, W ω = kinetic β (e.carried ω) (ω e.upper) * D ω) (F : C(LinkField (SUN N), ℂ)) :
    e.response β D W hn F 1 = e.resample W hn F := by
  ext ω
  change (W ω)⁻¹ * e.profile β D F ((1 : SUN N)⁻¹ * e.carried ω) ω = _
  rw [inv_one, one_mul]
  apply congrArg ((W ω)⁻¹ * ·)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  dsimp only
  rw [hw, Function.update_self, ← e.carried_update e ω v, put_carried]

private theorem haar_substitution (u x : SUN N) (F : SUN N → ℂ) :
    (∫ v, F v ∂sunHaar N) = ∫ g, F (u * g⁻¹ * x) ∂sunHaar N := by
  rw [← integral_mul_right_eq_self F x,
    ← integral_mul_left_eq_self (fun v => F (v * x)) u,
    ← integral_inv_eq_self (fun v => F (u * v * x))]

private theorem response_integral (hn : ∀ ω, W ω ≠ 0) (hD : ∀ ω, D ω ≠ 0)
    (hw : ∀ ω, W ω = kinetic β (e.carried ω) (ω e.upper) * D ω)
    (F : C(LinkField (SUN N), ℂ)) (u : SUN N) :
    (∫ g, kinetic β g u • e.response β D W hn F g ∂sunHaar N) =
      e.resample W hn (e.later β D hD F u) := by
  have hi : Integrable (fun g => kinetic β g u • e.response β D W hn F g) (sunHaar N) :=
    ((continuous_kinetic β continuous_id (continuous_const (y := u))).smul
      (e.response β D W hn F).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  ext ω
  rw [ContinuousMap.integral_apply hi]
  simp only [resample, ContinuousMap.coe_mk]
  rw [← integral_const_mul]
  conv_rhs => rw [haar_substitution u (e.carried ω)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  let v := u * g⁻¹ * e.carried ω
  let ω' := Function.update ω e.upper v
  have hk : kinetic β (e.carried ω) v = kinetic β g u := by
    have he : e.carried ω * v⁻¹ = g * u⁻¹ := by unfold v; group
    unfold kinetic
    rw [he]
  have hy : ω' e.upper = v := Function.update_self _ _ _
  have hv : u⁻¹ * v = g⁻¹ * e.carried ω := by unfold v; group
  have hg : e.profile β D F (g⁻¹ * e.carried ω) ω' =
      e.profile β D F (g⁻¹ * e.carried ω) ω := by simp only [profile, ω', Function.update_idem]
  change kinetic β g u * ((W ω)⁻¹ * e.profile β D F (g⁻¹ * e.carried ω) ω) =
    (W ω)⁻¹ * (W ω' * ((D ω')⁻¹ * e.profile β D F (u⁻¹ * ω' e.upper) ω'))
  rw [hw ω', hy, hv, hg, show e.carried ω' = e.carried ω from e.carried_update _ _ _, hk,
    mul_assoc (kinetic β g u) (D ω'), mul_inv_cancel_left₀ (hD ω'), mul_left_comm]

/-- If a continuous functional is unchanged by resampling the upper link,
annihilation on the smaller window propagates across one more initial edge.
No positivity or invertibility of an infinite-dimensional operator is assumed. -/
theorem eliminate [NeZero N] (hβ : 0 < β) {b : ℕ} (hb : 1 ≤ b)
    (hd : DependsOnWindow 1 b D) (hD : ∀ ω, D ω ≠ 0)
    (hn : ∀ ω, W ω ≠ 0) (hw : ∀ ω, W ω = kinetic β (e.carried ω) (ω e.upper) * D ω)
    (ℓ : C(LinkField (SUN N), ℂ) →L[ℂ] ℂ)
    (hℓ : ∀ B : C(LinkField (SUN N), ℂ), DependsOnWindow 0 b B → ℓ (e.resample W hn B) = ℓ B)
    {S : Finset Edge} (ih : ∀ B : C(LinkField (SUN N), ℂ), Reads S b B → ℓ B = 0)
    (F : C(LinkField (SUN N), ℂ)) (hf : Reads (insert e S) b F) : ℓ F = 0 := by
  rw [← hℓ F hf.window, ← e.response_one β D W hn hw F]
  apply response_zero hβ ℓ (e.response β D W hn F)
  intro u
  have hl := e.later_reads β D hD hb hd hf u
  rw [e.response_integral β D W hn hD hw F u, hℓ _ hl.window, ih _ hl]

end Edge

end TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson
