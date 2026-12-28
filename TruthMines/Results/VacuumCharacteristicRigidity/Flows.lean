module
public import TruthMines.Results.VacuumCharacteristicRigidity.Comparison
public import TruthMines.Results.VacuumCharacteristicRigidity.Equations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Restricting the optical equations to the three real flows -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

omit [IsManifold I₄ ∞ M] in
theorem Moves.along {γ : ℝ → M} {t x : ℝ} {v : TangentSpace I₄ (γ t)}
    (h : Moves γ t v) {f : M → ℝ} (hf : Rate v f x) :
    HasDerivAt (f ∘ γ) x t := by
  unfold Moves at h
  have hh := hf.1.hasMFDerivAt.comp t h
  let T : ℝ →L[ℝ] ℝ := (mfderiv I₄ 𝓘(ℝ,ℝ) f (γ t)).comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v)
  have H : HasFDerivAt (f ∘ γ) T t := hh.hasFDerivAt
  have e : T 1 = x := by
    change mvfderiv I₄ f (γ t) ((1 : ℝ) • v) = _
    rw [one_smul,hf.2]
  rw [← e]
  exact hasFDerivAt_iff_hasDerivAt.mp H

variable {A : Marking M} {S : Set M} {d ε : ℝ} {p : M}
  (H : Band A S d ε) {γ : ℝ → M} (G : Generator A S d γ)

/-- Affine generator speed in the variable t, with z=d(1-t). -/
def speedR (d t : ℝ) : ℝ := 4*d*(d*(1-t))^3

include G in
omit [IsManifold I₄ ∞ M] in
theorem Generator.along {t c : ℝ} (ht : t ∈ Ico (0:ℝ) 1)
    {f : M → ℝ} (hf : Rate (A.out (γ t)) f c) :
    HasDerivAt (f ∘ γ) (speedR d t*c) t := by
  apply (G.moves _ ht).along
  refine ⟨hf.1,?_⟩
  rw [map_smul,smul_eq_mul,hf.2,G.location t ht]
  rfl

theorem speed_pos {t d : ℝ} (hd : 0 < d) (ht : t ∈ Ico (0:ℝ) 1) : 0 < speedR d t := by
  have hp := sub_pos.mpr ht.2
  unfold speedR
  positivity

namespace Band
omit [IsManifold I₄ ∞ M]

include H

theorem pos : 0 < ε := H.width.trans_le H.small
theorem at_most : ε ≤ 1 := by linarith only [H.size]

/-- Violation of a barrier on the cut is amplified along the cut itself. -/
theorem cut_barrier (f : M → ℝ) (cap : ℝ) (bound : ∀ x ∈ S, f x ≤ cap)
    (step : ∀ x ∈ S, A.z x = d → ∃ v, Rate (A.cyl x) f v ∧ (0 < f x → f x ≤ 16*v))
    (hp : p ∈ S) (hd : A.z p = d) : f p ≤ 0 := by
  by_contra! h0
  have hc := h0.trans_le (bound _ hp)
  let b := 32*cap/f p
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨γ,hp',hγ⟩ := H.flow.cylinder p hp hd b hb
  have h := grow_to_end hb.le (f := f ∘ γ) (by simpa [hp'] using h0) fun t ht => by
    obtain ⟨hx,hh,hd'⟩ := hγ t ht
    obtain ⟨v,hv,he⟩ := step (γ t) hx hh
    exact ⟨v,hd'.along hv,he⟩
  have eq : f p/32*b = cap := by unfold b; field_simp
  simp only [Function.comp_apply,hp',eq] at h
  linarith [bound (γ b) (hγ b (right_mem_Icc.mpr hb.le)).1]

theorem incoming_barrier (f : M → ℝ) (cap : ℝ) (bound : ∀ x ∈ S, f x ≤ cap)
    (cut : ∀ x ∈ S, A.z x = d → f x ≤ 0)
    (step : ∀ x ∈ S, ∃ v, Rate (A.inc x) f v ∧ (0 < f x → f x ≤ 16*v))
    (hp : p ∈ S) : f p ≤ 0 := by
  by_contra! h0
  have hc := h0.trans_le (bound _ hp)
  let b := 32*cap/f p
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨s,γ,hs,hp',hγ,he⟩ := H.flow.incoming p hp b hb
  have h := grow_to_end hs (f := f ∘ γ) (by simpa [hp'] using h0) fun t ht => by
    obtain ⟨hx,hd'⟩ := hγ t ht
    obtain ⟨v,hv,he'⟩ := step (γ t) hx
    exact ⟨v,hd'.along hv,he'⟩
  simp only [Function.comp_apply,hp'] at h
  have hx := (hγ s (right_mem_Icc.mpr hs)).1
  rcases he with he|he
  · linarith [mul_nonneg (by positivity : 0 ≤ f p/32) hs,cut _ hx he]
  have eq : f p/32*b = cap := by unfold b; field_simp
  linarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ f p/32),bound _ hx]

end Band

end TruthMines.Results.VacuumCharacteristicRigidity
