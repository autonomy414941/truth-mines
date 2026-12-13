module

public import TruthMines.WeakSlicing.Smoothing

/-!
# Projected tests translated along a retained direction
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar

open scoped InnerProductSpace

namespace Slab

variable {d n : ℕ} (A : Slab d n)

def lift (s : ℝ) (z : A.V) := (z:Space d) + √s • A.e

lemma lift_norm (s : ℝ) (z : A.V) : ‖A.lift s z‖^2 = (√s)^2 + ‖z‖^2 := by
  have h := split_norm A.V (√s • A.e) z
  rw [map_smul,Submodule.starProjection_eq_self_iff.mpr A.he,norm_smul,A.hu,
    Real.norm_of_nonneg (sqrt_nonneg s), mul_one] at h
  exact h

lemma lift_ge (s : ℝ) (z : A.V) : ‖z‖ ≤ ‖A.lift s z‖ := by
  nlinarith [A.lift_norm s z,norm_nonneg (A.lift s z),sq_nonneg (√s)]

def test (f : Test d) (s : ℝ) (g : Orth d) (b : Disk d) :=
  ∫ z : A.V in closedBall 0 5, f (turn g (A.lift s z + b.val))

@[fun_prop] lemma test_cont {X : Type*} [TopologicalSpace X] {s : X → ℝ} {g : X → Orth d}
    {b : X → Disk d} (f : Test d) (hs : Continuous s) (hg : Continuous g) (hb : Continuous b) :
    Continuous (fun x => A.test f (s x) (g x) (b x)) := by
  have h : Continuous (fun p : ℝ × Orth d × Disk d =>
      A.test f p.1 p.2.1 p.2.2) := by
    apply continuous_parametric_integral_of_continuous _ (isCompact_closedBall _ _)
    unfold Function.uncurry lift
    fun_prop
  have hc := h.comp (hs.prodMk (hg.prodMk hb))
  exact hc

lemma test_lip {f : Test d} {L : ℝ}
    (h : ∀ x y, |f x - f y| ≤ L * dist x y) (s : ℝ) (g : Orth d) (b c : Disk d) :
    |A.test f s g b - A.test f s g c| ≤ 5^(2*n+1) * unitVolume A.V * L * dist b c := by
  let G (x : Disk d) (z : A.V) := f (turn g (A.lift s z + x.val))
  have hi (x : Disk d) : IntegrableOn (G x) (closedBall 0 5) volume :=
    (show Continuous (G x) by unfold G lift; fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  rw [test,test,← integral_sub (hi b) (hi c),← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (isCompact_closedBall _ _).measure_lt_top (C := L * dist b c) ?_).trans_eq ?_
  · intro z _
    rw [Real.norm_eq_abs]
    refine (h _ _).trans_eq ?_
    rw [(turn _).dist_map,dist_add_left,Subtype.dist_eq]
  rw [Measure.addHaar_real_closedBall _ _ (by norm_num), A.hv, ← unitVolume]
  ring

lemma test_eq {f : Test d} (hf : vanishes f 4) (s : ℝ) (g : Orth d) (x : Disk d) :
    A.test f s g (proj A.V g x) = ∫ z : A.V, f (x.val + turn g (A.lift s z)) := by
  have ht := translate_plane A.V (back g x.val) (fun u => f (turn g (u+√s • A.e)))
  simp only [add_right_comm _ (back g x.val)] at ht
  have he (z : A.V) : x.val + turn g (A.lift s z) =
      turn g ((z:Space d) + √s • A.e + back g x.val) := by
    rw [map_add, turn_back, add_comm]
    rfl
  simp_rw [he]
  rw [ht]
  simp_rw [add_right_comm _ (A.Vᗮ.starProjection (back g x.val))]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  simp only [mem_closedBall, dist_zero_right, not_le] at hz
  apply hf
  rw [(turn _).norm_map]
  have h := norm_sub_le (A.lift s z + (proj A.V g x).val) (proj A.V g x).val
  rw [add_sub_cancel_right] at h
  linarith [disk_bound (proj A.V g x), A.lift_ge s z]

def shifted (f : Test d) (s : ℝ) (x : Disk d) :=
  ∫ g, A.test f s g (proj A.V g x) ∂orthHaar d

@[fun_prop] lemma shifted_cont {X : Type*} [TopologicalSpace X]
    {s : X → ℝ} {b : X → Disk d} (f : Test d) (hs : Continuous s) (hb : Continuous b) :
    Continuous (fun x => A.shifted f (s x) (b x)) := by
  have h : Continuous (fun p : ℝ × Disk d => A.shifted f p.1 p.2) := by
    apply average_cont
    unfold Function.uncurry
    fun_prop
  have hc := h.comp (hs.prodMk hb)
  exact hc

lemma shifted_high {f : Test d} (hf : vanishes f 4) {s : ℝ}
    (hs : 25 < s) (x : Disk d) : A.shifted f s x = 0 := by
  unfold shifted
  simp_rw [A.test_eq hf]
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun g => integral_eq_zero_of_ae (ae_of_all _ fun z => hf _ ?_)
  have h := norm_sub_le (x.val + turn g (A.lift s z)) x.val
  rw [add_sub_cancel_left,LinearIsometryEquiv.norm_map] at h
  have e := A.lift_norm s z
  rw [sq_sqrt (by linarith)] at e
  have hl : 5 < ‖A.lift s z‖ := by nlinarith [norm_nonneg (A.lift s z),sq_nonneg ‖z‖]
  linarith [disk_bound x]

variable [NeZero d]

theorem shifted_orbit {f : Test d} (hf : vanishes f 4) {s : ℝ} (hs : 0 ≤ s)
    (x : Disk d) :
    A.shifted f s x = ∫ z : A.V, orbit (offset x.val f) (s + ‖z‖^2) := by
  let G (g : Orth d) (z : A.V) := f (x.val + turn g (A.lift s z))
  have hi : Integrable (Function.uncurry G) ((orthHaar d).prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport (by unfold Function.uncurry G lift; fun_prop)
    refine HasCompactSupport.intro (isCompact_univ.prod
      (isCompact_closedBall (0:A.V) 5)) fun a ha => ?_
    simp only [Set.mem_prod,mem_univ,true_and,mem_closedBall,dist_zero_right,not_le] at ha
    apply hf
    have e := norm_sub_le (x.val + turn a.1 (A.lift s a.2)) x.val
    rw [add_sub_cancel_left,LinearIsometryEquiv.norm_map] at e
    linarith [A.lift_ge s a.2, disk_bound x]
  unfold shifted
  simp_rw [A.test_eq hf]
  rw [integral_integral_swap (f := G) hi]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have he := spin (offset x.val f) (A.lift s z)
  rwa [A.lift_norm, sq_sqrt hs] at he

end Slab

end TruthMines.WeakSlicing
