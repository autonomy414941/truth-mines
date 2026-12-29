module
public import TruthMines.Results.MyersPerryRigidity.VelocityFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sequential first variations with a common infinitesimal scale. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Asymptotics
namespace Returns

structure Scale where
  r : ℕ → ℝ
  ne : ∀ n, r n ≠ 0
  small : Tendsto r atTop (𝓝 0)

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

def Rise (e : Scale) (f : ℕ → A) (x v : A) :=
  Tendsto (fun n => (e.r n)⁻¹ • (f n - x)) atTop (𝓝 v)

namespace Rise

variable {e : Scale} {f g : ℕ → A} {x v w : A}

theorem unique (h : Rise e f x v) (h' : Rise e f x w) : v = w :=
  tendsto_nhds_unique h h'

theorem constant (e : Scale) (x : A) : Rise e (fun _ => x) x 0 := by
  simp [Rise]

theorem congr (h : Rise e f x v) (he : f =ᶠ[atTop] g) : Rise e g x v := by
  apply Tendsto.congr' _ (show Tendsto _ _ _ from h)
  filter_upwards [he] with n hn
  rw [hn]

theorem limit (h : Rise e f x v) : Tendsto f atTop (𝓝 x) := by
  unfold Rise at h
  have hh := (e.small.smul h).add (tendsto_const_nhds (x := x))
  simp only [zero_smul,zero_add] at hh
  apply hh.congr'
  exact Eventually.of_forall fun n => by dsimp only; rw [smul_inv_smul₀ (e.ne n),sub_add_cancel]

theorem bound (h : Rise e f x v) : (fun n => f n - x) =O[atTop] e.r := by
  unfold Rise at h
  let C := ‖v‖+1
  have hC := h.norm.eventually (gt_mem_nhds (show ‖v‖ < C from lt_add_of_pos_right _ one_pos))
  apply isBigO_iff.mpr
  refine ⟨C,?_⟩
  filter_upwards [hC] with n hn
  have h' : ‖(e.r n)⁻¹ • (f n-x)‖ ≤ C := le_of_lt hn
  calc
    ‖f n - x‖ = ‖e.r n • ((e.r n)⁻¹ • (f n - x))‖ := by rw [smul_inv_smul₀ (e.ne n)]
    _ ≤ C * ‖e.r n‖ := by rw [norm_smul,mul_comm]; exact mul_le_mul_of_nonneg_right h' (norm_nonneg _)

theorem comp (h : Rise e f x v) {F : A → B} {L : A →L[ℝ] B} (hd : HasFDerivAt F L x) :
    Rise e (fun n => F (f n)) (F x) (L v) := by
  have he := ((hasFDerivAt_iff_isLittleO.mp hd).comp_tendsto h.limit).trans_isBigO h.bound
  have hu := he.tendsto_inv_smul_nhds_zero
  have hl : Tendsto (fun n => L ((e.r n)⁻¹ • (f n - x))) atTop (𝓝 (L v)) :=
    (L.continuous.tendsto v).comp h
  simp only [map_smul] at hl
  have hv := hu.add hl
  rw [zero_add] at hv
  apply hv.congr'
  exact Eventually.of_forall fun n => by
    simp only [Function.comp_apply,smul_sub,sub_add_cancel]

theorem prod {g : ℕ → B} {y w : B} (h : Rise e f x v) (hg : Rise e g y w) :
    Rise e (fun n => (f n,g n)) (x,y) (v,w) := by
  unfold Rise at *
  exact h.prodMk_nhds hg

theorem fst {p : ℕ → A × B} {y w : A × B} (h : Rise e p y w) :
    Rise e (fun n => (p n).1) y.1 w.1 :=
  h.comp (ContinuousLinearMap.fst ℝ A B).hasFDerivAt

theorem snd {p : ℕ → A × B} {y w : A × B} (h : Rise e p y w) :
    Rise e (fun n => (p n).2) y.2 w.2 :=
  h.comp (ContinuousLinearMap.snd ℝ A B).hasFDerivAt

end Rise

end Returns

end TruthMines.Results.MyersPerryRigidity
