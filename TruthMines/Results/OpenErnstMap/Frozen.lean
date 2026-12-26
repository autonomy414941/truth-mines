module

public import TruthMines.Results.OpenErnstMap.Leading
public import TruthMines.Results.ErnstFiberRigidity.Continuation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

namespace TruthMines.Results.OpenErnstMap

/-! # The symbol on a single disk, including the normal component -/

variable {n k : ℕ} {F a : Plane → ℂ}

lemma freeze (hs : DiscSmooth F) (ha : DiscSmooth a) (hf : Order (n+1) F)
    (hp : Order (n+1) (fun w => cr (a w) F w)) :
    Order (n+1) (cr (a 0) F) := by
  have hd := one_of_zero (F := fun w => a w - a 0)
    (ha.mono fun _ hw => hw.sub contDiffAt_const) (sub_self _)
  have hq := mul_order hd (complex_diff hs hf ey)
  rw [add_comm 1] at hq
  apply (diff_order hp hq).congr
  filter_upwards with w
  simp only [cr]
  ring

lemma last_order {E : Type} [NormedAddCommGroup E] {G : Plane → E}
    (hg : Order 1 G) (hn : ¬ Flat G) : ∃ k : ℕ, 0 < k ∧ Order k G ∧ ¬ Order (k+1) G := by
  by_contra hc
  apply hn
  intro n
  induction n with
  | zero => exact weaker hg (by decide)
  | succ n ih =>
    by_cases he : n = 0
    · exact he ▸ hg
    exact by_contradiction fun hh => hc ⟨n, Nat.pos_of_ne_zero he, ih, hh⟩

namespace Frozen

variable {D : Disk} {x : Base}

def coefficient (D : Disk) (x : Base) (w : Plane) :=
  complexify (D.s (x,w)) (D.d (x,w))

def component (D : Disk) (x : Base) (i : Ix) (w : Plane) := D.u (x,w) i

def proj (i : Ix) : DataSpace →L[ℝ] ℂ := PiLp.proj 2 (fun _ : Ix => ℂ) i

structure Model (D : Disk) (x : Base) : Prop where
  smooth : ∀ᶠ w in 𝓝 (0 : Plane), D.SmoothAt (x,w)
  tests : ∃ K : ℝ, 0 < K ∧ ∀ᶠ w in 𝓝 (0 : Plane), D.Tests K (x,w)

namespace Model

variable (h : Model D x)
include h

lemma state_smooth : DiscSmooth (slice D.u x) :=
  h.smooth.mono fun _ hw => slice_smooth hw.u

lemma defect_smooth : DiscSmooth (slice D.z x) :=
  h.smooth.mono fun _ hw => slice_smooth hw.z

lemma coef_smooth : DiscSmooth (coefficient D x) :=
  h.smooth.mono fun _ hw => smoothComplex (slice_smooth hw.s) (slice_smooth hw.d)

lemma comp_smooth (i : Ix) : DiscSmooth (component D x i) :=
  h.state_smooth.mono fun w hw => (proj i).contDiff.contDiffAt.comp w hw

lemma defect_order (hu : Order k (slice D.u x)) :
    Order (k+1) (slice D.z x) := by
  obtain ⟨K,hK,ht⟩ := h.tests
  have hd := h.defect_smooth
  have ht' (n : ℕ) (hn : n ≤ k+1) : Order n (slice D.z x) := by
    induction n with
    | zero => exact order_zero hd.self_of_nhds.continuousAt
    | succ n ih =>
      obtain ⟨B,hb,hv⟩ := weaker hu (Nat.le_of_succ_le_succ hn)
      obtain ⟨C,hc,hh⟩ := ih (Nat.le_of_succ_le hn)
      apply euler_order (hd.mono fun _ hw => hw.differentiableAt (by simp))
      refine ⟨K * (B+C),by positivity,?_⟩
      filter_upwards [hh,hv,ht] with w hw hw' hq
      apply hq.2.trans
      change ‖w‖ * (K * (‖slice D.u x w‖ + ‖slice D.z x w‖)) ≤ _
      have he := mul_le_mul_of_nonneg_left (add_le_add hw' hw) hK.le
      exact (mul_le_mul_of_nonneg_left he (norm_nonneg w)).trans
        (by rw [pow_succ]; exact le_of_eq (by ring))
  exact ht' _ le_rfl

lemma first_order (hu : Order k (slice D.u x)) :
    Order k (slice D.first x) := by
  obtain ⟨C,hc,hh⟩ := weaker (h.defect_order hu) (Nat.le_succ _)
  obtain ⟨B,hb,hv⟩ := hu
  obtain ⟨K,hK,ht⟩ := h.tests
  refine ⟨K * (B+C),by positivity,?_⟩
  filter_upwards [hh,hv,ht] with w hw hw' hq
  apply hq.1.trans
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hw' hw) hK.le

lemma component_first (i : Ix) : ∀ᶠ w in 𝓝 (0 : Plane),
    proj i (slice D.first x w) = cr (coefficient D x w) (component D x i) w := by
  filter_upwards [h.state_smooth] with w hw
  have he (v : Plane) : along v (component D x i) w = proj i (along v (slice D.u x) w) := by
    change fderiv ℝ (proj i ∘ slice D.u x) w v = _
    rw [((proj i).hasFDerivAt.comp w (hw.differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl
  have hi (b : DataSpace) : proj i (rot b) = Complex.I * proj i b := rfl
  rw [cr, he, he]
  change proj i (D.first (x,w)) = _
  rw [Disk.first,map_add,map_add,map_smul,map_smul,hi,
    Complex.real_smul,Complex.real_smul,← Complex.re_add_im (coefficient D x w)]
  simp only [coefficient,complexify]
  ring

lemma component_cr (hk : 0 < k) (hu : Order k (slice D.u x)) (i : Ix) :
    Order k (cr (coefficient D x 0) (component D x i)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply freeze (h.comp_smooth i) h.coef_smooth (mapped hu (proj i))
  exact (mapped (h.first_order hu) (proj i)).congr (h.component_first i)

end Model
end Frozen

end TruthMines.Results.OpenErnstMap
end
