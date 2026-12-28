module
public import TruthMines.Results.VacuumCharacteristicRigidity.GridGradient
public import TruthMines.Results.VacuumCharacteristicRigidity.StripStep
public import TruthMines.Results.VacuumCharacteristicRigidity.ObserverNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Iteration with different local coordinates on each angular box -/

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
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField I₄ M} {A : Marking M}
  {S : Set M} {d ε : ℝ} {p : M}
variable (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn V ∞ D.toFun W)
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  (hr : ∀ p, ricciTensor D hs ht p = 0)


namespace Layer
variable {S' : Set M} (P : NullPair g T A S') (sub : S ⊆ S')
  (H : Band A S d ε) (K : Layer g D T A S d ε)
  (hT : ContMDiff I₄ (I₄).tangent ∞ (T% T))

include H K

private theorem chart (hp : p ∈ S) :
    ∃ R : Grid M, R.Strip g D T A S d ε (A.z p) (min (2*A.z p) d) p := by
  obtain ⟨R,h⟩ := K.boxes _ hp
  obtain ⟨hz,hd⟩ := H.scales _ hp
  exact ⟨R,H,h,hz,le_min (by linarith) hd,min_le_left _ _,hd.trans H.small⟩

include P sub hT

omit H in
/-- The same invariant may be computed using any of the local frames. -/
private theorem invariant (hp : p ∈ S) {B : Frame g D A.r p} (C : Calibrated g D T A ε p B) :
    speed g D T (A.out p) = Real.sqrt B.val.torsionSq := by
  rw [speed,← C.out.self_of_nhds,C.outgoing P (sub hp) (K.scales _ hp).1
    ((hT _).mdifferentiableAt (by simp))]

private theorem initial (hp : p ∈ S) (he : A.z p = d) : speed g D T (A.out p) ≤ ε := by
  obtain ⟨B,C,h⟩ := (K.cut p hp he).2
  rw [K.invariant P sub hT hp C]
  exact (Real.sqrt_le_left H.pos.le).mpr h

include hs ht hr

private theorem move (hp : p ∈ S) :
    ∃ y ∈ S, A.z y = min (2*A.z p) d ∧
      speed g D T (A.out p) ≤ speed g D T (A.out y) + 2000000*ε*A.z p := by
  obtain ⟨R,hh⟩ := K.chart H hp
  have l := left_mem_Icc.mpr (sq_nonneg (A.z p))
  obtain ⟨hy,hq,_,_,_,B,C⟩ := hh.box.grid _ (left_mem_Icc.mpr hh.nonneg)
    _ (Grid.Strip.short l) _ l
  obtain ⟨_,_,_,_,_,B',C'⟩ := hh.box.grid _ (right_mem_Icc.mpr hh.nonneg)
    _ (Grid.Strip.short l) _ l
  refine ⟨_,hy,?_,?_⟩
  · rw [sub_zero] at hq
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (hh.pos.le.trans hh.top) hq.le)
      (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (H.scales _ hy).1.le hq.ge)
  have right : speed g D T (A.out p) =
      (R.val ((min (2*A.z p) d)^4 - A.z p^4) 0 0).q := by
    have h := K.invariant P sub hT
      (hh.box.grid _ (right_mem_Icc.mpr hh.nonneg) _ (Grid.Strip.short l) _ l).1 C'.cal
    rw [Frame.val,C'.coeff,Spin.torsionSq,Spin.map,hh.box.corner,hh.box.aligned.1,
      zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,Real.sqrt_sq hh.box.aligned.2] at h
    rw [h,Grid.val,Spin.map,hh.box.corner]
  have left : (R.val 0 0 0).q ≤ speed g D T (A.out (R.point 0 0 0)) := by
    rw [K.invariant P sub hT hy C.cal,Frame.val,C.coeff]
    change (R.val 0 0 0).q ≤ Real.sqrt (R.val 0 0 0).torsionSq
    apply (le_abs_self _).trans
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  rw [right]
  exact (hh.step hs ht hr).trans (add_le_add_left left _)

/-- The deficit term pays for the sum of widths of all remaining strips,
including the last, possibly partial strip adjacent to the initial cut. -/
private theorem bound (hp : p ∈ S) : speed g D T (A.out p) ≤ 2*ε := by
  have budget (j : ℕ) (x : M) (hx : x ∈ S) (hj : d ≤ 2^j*A.z x) :
      speed g D T (A.out x) ≤ ε + 2000000*ε*(2*d-A.z x) := by
    induction j generalizing x with
    | zero =>
      rw [pow_zero,one_mul] at hj
      have h := (H.scales _ hx).2.antisymm hj
      refine (K.initial P sub H hT hx h).trans (le_add_of_nonneg_right ?_)
      rw [h,two_mul,add_sub_cancel_right]
      exact mul_nonneg (by linarith only [H.pos]) H.width.le
    | succ j ih =>
      obtain ⟨y,hy,e,b⟩ := K.move hs ht hr P sub H hT hx
      have ep := H.pos
      rcases le_total (2*A.z x) d with hl|hl
      · rw [min_eq_left hl] at e
        have h : d ≤ 2^j*A.z y := by rw [e,← mul_assoc,← pow_succ];exact hj
        have q := ih y hy h
        rw [e] at q
        linarith only [q,b]
      · rw [min_eq_right hl] at e
        linarith only [b,K.initial P sub H hT hy e,
          mul_le_mul_of_nonneg_left (H.scales _ hx).2 ep.le]
  have hz := (H.scales _ hp).1
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (d / A.z p) (one_lt_two : (1:ℝ)<2)
  have h := budget j p hp ((div_lt_iff₀ hz).mp hj).le
  linarith only [h,H.sq,mul_le_mul_of_nonneg_left H.small H.pos.le,
    mul_nonneg H.pos.le hz.le,H.pos]

theorem frame_small (hp : p ∈ S) :
    ∃ B : Frame g D A.r p, Calibrated g D T A ε p B ∧
      B.val.torsionSq ≤ 32*ε^2 ∧ B.val.f^2 + B.val.g^2 ≤ ε^2 := by
  obtain ⟨_,h⟩ := K.chart H hp
  obtain ⟨B,C,e⟩ := h.gradient
  refine ⟨B,C,?_,e⟩
  have hi := K.bound hs ht hr P sub H hT hp
  rw [K.invariant P sub hT hp C,Real.sqrt_le_iff] at hi
  linarith only [hi.2,sq_nonneg ε]

end Layer

end TruthMines.Results.VacuumCharacteristicRigidity
