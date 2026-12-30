module

public import TruthMines.Results.WeakSlicing.Smoothing

/-!
# Projected tests translated along a retained direction
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar

open scoped InnerProductSpace

namespace Slab

variable {d n l : ℕ} (A : Slab d n l)

def lift (s : ℝ) (z : A.V) := (z:Space d) + √s • A.e

lemma lift_norm (s : ℝ) (z : A.V) : ‖A.lift s z‖^2 = (√s)^2 + ‖z‖^2 := by
  have h := split_norm A.V (√s • A.e) z
  rw [map_smul,Submodule.starProjection_eq_self_iff.mpr A.he,norm_smul,A.hu,
    Real.norm_of_nonneg (sqrt_nonneg s), mul_one] at h
  exact h

lemma lift_ge (s : ℝ) (z : A.V) : ‖z‖ ≤ ‖A.lift s z‖ := by
  nlinarith [A.lift_norm s z,norm_nonneg (A.lift s z),sq_nonneg (√s)]

variable (K R : ℝ)

/-- The input ball has radius K, whereas the test has support in radius 5R.
Only the latter enters the volume of the integrating fiber. -/
def test (f : Test d) (s : ℝ) (g : Orth d) (b : Disk d) :=
  ∫ z : A.V in closedBall 0 (5*R), f (turn g (A.lift s z + K • b.val))

@[fun_prop] lemma test_cont {X : Type*} [TopologicalSpace X] {s : X → ℝ} {g : X → Orth d}
    {b : X → Disk d} (f : Test d) (hs : Continuous s) (hg : Continuous g) (hb : Continuous b) :
    Continuous (fun x => A.test K R f (s x) (g x) (b x)) := by
  have h : Continuous (fun p : ℝ × Orth d × Disk d =>
      A.test K R f p.1 p.2.1 p.2.2) := by
    apply continuous_parametric_integral_of_continuous _ (isCompact_closedBall _ _)
    unfold Function.uncurry lift
    fun_prop
  have hc := h.comp (hs.prodMk (hg.prodMk hb))
  exact hc

variable {K R}

lemma test_lip (hK : 0 < K) (hR : 0 < R) {f : Test d} {L : ℝ}
    (h : ∀ x y, |f x - f y| ≤ L * dist x y) (s : ℝ) (g : Orth d) (b c : Disk d) :
    |A.test K R f s g b - A.test K R f s g c| ≤
      (5*R)^(2*n+l) * unitVolume A.V * (L*K) * dist b c := by
  let G (x : Disk d) (z : A.V) := f (turn g (A.lift s z + K • x.val))
  have hi (x : Disk d) : IntegrableOn (G x) (closedBall 0 (5*R)) volume :=
    (show Continuous (G x) by unfold G lift; fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  rw [test,test,← integral_sub (hi b) (hi c),← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (isCompact_closedBall _ _).measure_lt_top (C := L*K * dist b c) ?_).trans_eq ?_
  · intro z _
    rw [Real.norm_eq_abs]
    refine (h _ _).trans_eq ?_
    rw [(turn _).dist_map,dist_add_left,dist_smul₀,Real.norm_of_nonneg hK.le,Subtype.dist_eq,
      mul_assoc]
  rw [Measure.addHaar_real_closedBall _ _ (by positivity), A.hv, ← unitVolume]
  ring

lemma test_eq {f : Test d} (hf : vanishes f (5*R)) (K s : ℝ) (g : Orth d) (x : Disk d) :
    A.test K R f s g (proj A.V g x) = ∫ z : A.V, f (K • x.val + turn g (A.lift s z)) := by
  have ht := translate_plane A.V (back g (K • x.val)) (fun u => f (turn g (u+√s • A.e)))
  simp only [add_right_comm _ (back g (K • x.val))] at ht
  have he (z : A.V) : K • x.val + turn g (A.lift s z) =
      turn g ((z:Space d) + √s • A.e + back g (K • x.val)) := by
    rw [map_add, turn_back, add_comm]
    rfl
  simp_rw [he]
  rw [ht]
  simp_rw [add_right_comm _ (A.Vᗮ.starProjection (back g (K • x.val))),map_smul]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  simp only [mem_closedBall, dist_zero_right, not_le] at hz
  apply hf
  rw [(turn _).norm_map,lift,add_assoc]
  let w := √s • A.e + K • (proj A.V g x).val
  have hw : w ∈ A.Vᗮ := A.Vᗮ.add_mem (A.Vᗮ.smul_mem _ A.he)
    (A.Vᗮ.smul_mem _ (A.Vᗮ.orthogonalProjectionOnto _).property)
  have he := split_norm A.V w z
  rw [Submodule.starProjection_eq_self_iff.mpr hw] at he
  exact hz.trans_le (show ‖z‖ ≤ ‖(z:Space d) + w‖ by
    nlinarith [sq_nonneg ‖w‖,norm_nonneg ((z:Space d) + w)])

variable (K R)

def shifted (f : Test d) (s : ℝ) (x : Disk d) :=
  ∫ g, A.test K R f s g (proj A.V g x) ∂orthHaar d

@[fun_prop] lemma shifted_cont {X : Type*} [TopologicalSpace X]
    {s : X → ℝ} {b : X → Disk d} (f : Test d) (hs : Continuous s) (hb : Continuous b) :
    Continuous (fun x => A.shifted K R f (s x) (b x)) := by
  have h : Continuous (fun p : ℝ × Disk d => A.shifted K R f p.1 p.2) := by
    apply average_cont
    unfold Function.uncurry
    fun_prop
  have hc := h.comp (hs.prodMk hb)
  exact hc

variable {K R}

lemma scaled_norm (hK : 0 < K) (x : Disk d) : ‖K • x.val‖ ≤ K := by
  rw [norm_smul,Real.norm_of_nonneg hK.le]
  exact mul_le_of_le_one_right hK.le (disk_bound x)

lemma shifted_high {f : Test d} (hK : 0 < K) (hf : vanishes f (5*R)) {s : ℝ}
    (hs : (5*R+K)^2 < s) (x : Disk d) : A.shifted K R f s x = 0 := by
  unfold shifted
  simp_rw [A.test_eq hf]
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun g => integral_eq_zero_of_ae (ae_of_all _ fun z => hf _ ?_)
  have h := norm_sub_le (K • x.val + turn g (A.lift s z)) (K • x.val)
  rw [add_sub_cancel_left,LinearIsometryEquiv.norm_map] at h
  have e := A.lift_norm s z
  rw [sq_sqrt ((sq_nonneg _).trans hs.le)] at e
  have hl : 5*R+K < ‖A.lift s z‖ := by nlinarith [norm_nonneg (A.lift s z),sq_nonneg ‖z‖]
  linarith [scaled_norm hK x]

variable [NeZero d]

theorem shifted_orbit {f : Test d} (hf : vanishes f (5*R)) (K : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (x : Disk d) :
    A.shifted K R f s x = ∫ z : A.V, orbit (offset (K • x.val) f) (s + ‖z‖^2) := by
  let G (g : Orth d) (z : A.V) := f (K • x.val + turn g (A.lift s z))
  have hi : Integrable (Function.uncurry G) ((orthHaar d).prod volume) :=
    plane_int A.V hf _ _
  unfold shifted
  simp_rw [A.test_eq hf]
  rw [integral_integral_swap (f := G) hi]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have he := spin (offset (K • x.val) f) (A.lift s z)
  rwa [A.lift_norm, sq_sqrt hs] at he

end Slab

end TruthMines.WeakSlicing
