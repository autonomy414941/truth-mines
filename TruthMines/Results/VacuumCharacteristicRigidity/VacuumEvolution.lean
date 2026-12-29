module
public import TruthMines.Results.VacuumCharacteristicRigidity.NullEquations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Optical evolution on a genuine affine vacuum layer -/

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

namespace NullPair

variable (P : NullPair g T A S)

include P in
theorem r_rate (hp : p ∈ S) (v : TangentSpace I₄ p) :
    Rate v A.r (g.form p (A.R p) v / 2) := by
  have h : Rate v A.u (-g.form p (A.R p) v / 2) := ⟨P.diff_u p hp,P.du p hp v⟩
  convert h.neg using 1
  · rfl
  · ring

include P in
theorem inc_r (hp : p ∈ S) : Rate (A.inc p) A.r (-A.r p) := by
  have h := P.r_rate hp (A.inc p)
  have hl := (P.null_frame p hp).2.2.1
  unfold Marking.inc at h ⊢
  rw [map_smul,smul_eq_mul,g.symmetric,hl] at h
  convert h using 1
  ring

include P in
theorem inc_w (hp : p ∈ S) : Rate (A.inc p) A.w (A.r p*A.F p) := by
  refine ⟨P.diff_w _ hp,?_⟩
  obtain ⟨hl,_,hp',_⟩ := P.null_frame p hp
  rw [P.dw p hp]
  simp only [Marking.inc,map_smul,smul_eq_mul,hl,g.symmetric p (A.R p) (A.L p),hp']
  ring

end NullPair

/-- The optical and lapse estimates use only pointwise frames with
the weighted angular tests. Neither a bound on the angular gradient of F,
nor any local box, nor a torsion bound at the cut enters. -/
structure ScreenLayer (g : LorentzianMetric I₄ M) (D : Conn) (T : Fld)
    (A : Marking M) (S : Set M) (d ε : ℝ) : Prop where
  width : 0 < d
  small : d ≤ ε
  size : 10^8 * ε ≤ 1
  scales : ∀ p ∈ S, 0 < A.r p ∧ 0 < A.z p ∧ A.z p ≤ d
  cut : ∀ p ∈ S, A.z p = d → CutData A d ε p
  flow : Coverage A S d
  z_diff : ∀ p ∈ S, MDifferentiableAt I₄ 𝓘(ℝ,ℝ) A.z p
  fourth : ∀ p ∈ S, ∀ᶠ y in 𝓝 p, A.r y * A.z y ^ 4 = -A.w y
  frame : ∀ p ∈ S, ∃ B : Frame g D A.r p, Calibrated g D T A ε p B

theorem Layer.screenLayer (H : Layer g D T A S d ε) : ScreenLayer g D T A S d ε := by
  refine ⟨H.width,H.small,H.size,H.scales,fun p hp he => (H.cut p hp he).1,
    ⟨H.flow,H.rays⟩,H.z_diff,H.fourth,?_⟩
  intro p hp
  obtain ⟨P,B⟩ := H.boxes p hp
  obtain ⟨_,hz,hd⟩ := H.scales p hp
  have hh : A.z p ≤ min (2*A.z p) d := le_min (by linarith) hd
  have key := B.grid _ (right_mem_Icc.mpr (sub_nonneg.mpr (pow_le_pow_left₀ hz.le hh 4)))
    0 ⟨le_rfl,by positivity⟩ 0 ⟨le_rfl,by positivity⟩
  obtain ⟨F,hF⟩ := key.2.2.2.2.2
  rw [← B.corner]
  exact ⟨F,hF.cal⟩

namespace ScreenLayer

variable (H : ScreenLayer g D T A S d ε) {S' : Set M}
  (P : NullPair g T A S') (sub : S ⊆ S')

include H P sub in
theorem z_rate (hp : p ∈ S) :
    Rate (A.inc p) A.z ((A.z p^4 - A.F p)/(4*A.z p^3)) := by
  have hz := Rate.self (A.inc p) (H.z_diff p hp)
  have h₁ := (P.inc_r (sub hp)).mul hz.square.square
  have h₂ := (P.inc_w (sub hp)).neg
  have eq : (fun x => A.r x * (A.z x ^ 2) ^ 2) =ᶠ[𝓝 p] fun x => -A.w x := by
    filter_upwards [H.fourth p hp] with y hy
    rw [← hy]
    ring
  have he := h₁.2.symm.trans (h₂.replace eq).2
  have hr := (H.scales _ hp).1
  have hpos := (H.scales _ hp).2.1
  refine ⟨H.z_diff _ hp,?_⟩
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ hr.ne'
  linarith only [he]

variable (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn V ∞ D.toFun W)
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  (hr : ∀ p, ricciTensor D hs ht p = 0)

include H P sub hs ht hc hr in
theorem laws (hp : p ∈ S) : Nonempty (Equations A ε p) := by
  obtain ⟨B,h⟩ := H.frame p hp
  obtain ⟨rp,zp,_⟩ := H.scales _ hp
  have r0 := B.contraction_zero hs ht (hr p)
  have ro := B.screen_out hs ht hc (hr p) rp
  have ri := B.screen_inn hs ht hc (hr p) rp
  have h1 := B.val.angular_bounds B.jet zp h.screen
  obtain ⟨bw,bq,bz,bb,bp⟩ := h1
  have ha : A.a p = B.val.a := h.tr_out.self_of_nhds
  have hl : A.l p = B.val.l := h.tr_inc.self_of_nhds
  have hk : A.κ p = B.val.κ := h.inaffinity.self_of_nhds
  have hX : A.X p = B.val.square := h.optic.self_of_nhds
  have hY : A.Y p = B.val.shear := h.shear.self_of_nhds
  have out := h.out.self_of_nhds
  have inc := h.inc.self_of_nhds
  obtain ⟨a,x,y,l,u,v,k,_⟩ := B.regular
  have ra (i : Fin 4) := (Rate.self (B.E i p) a).replace h.tr_out
  have rl := (Rate.self (B.E 0 p) l).replace h.tr_inc
  have rf := h.f_smooth.self_of_nhds
  have rf' : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) A.f p :=
    ContMDiffAt.mdifferentiableAt rf (by simp)
  refine ⟨⟨B.val.pair,B.val.trSource B.jet 1,
    B.val.drift B.jet (B.rate 2 A.f) (B.rate 3 A.f),B.val.lapseSource B.jet,
    B.val.shearForce B.jet,B.val.exteriorForce B.jet,?_,?_,?_,?_,bw,bq,bz,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,H.z_rate P sub hp⟩⟩
  · rw [hX]; exact B.val.square_nonneg
  · rw [hY]; exact B.val.shear_nonneg
  · rw [hX,ha]; exact B.val.trace_le
  · rw [hX,hY]; exact B.val.pair_le
  · rwa [hY]
  · rwa [hX]
  · rw [← out]; exact ⟨rf',h.area.self_of_nhds⟩
  · rw [← out,hX,← B.val.ray_zero B.jet r0]; exact ra 0
  · rw [← out,ha,hl,← B.val.l_zero B.jet ro]; exact rl
  · have hh := B.commute h.f_smooth (ra 0).1 h.e_diff h.area h.area_inc
    rw [B.commutator ht] at hh
    have hfa : B.rate 0 A.f = B.val.a := h.area.self_of_nhds.trans ha
    have hva : B.rate 1 A.a = (B.jet 1).a := (ra 1).2
    rw [hfa,hva] at hh
    rw [← out,← B.val.drift_zero B.jet ro ri _ _ _ hh]
    exact (Rate.self _ h.e_diff).sub rl
  · rw [← out,ha,hl,hY,← B.val.shear_zero B.jet ro]
    exact (((Rate.self _ u).square.add (Rate.self _ v).square).scale 2).replace h.shear
  · rw [← out,ha,hl,← B.val.kappa_zero B.jet r0 ro]
    exact (Rate.self _ k).replace h.inaffinity
  · rw [← out]; exact ⟨h.F_diff,h.F_rate⟩
  · rw [← inc]; exact ⟨rf',h.area_inc.self_of_nhds⟩
  · rw [← inc,hX,hk,ha,hl,← B.val.exterior_zero B.jet ri]
    exact ((Rate.self _ a).square.half.add
      (((Rate.self _ x).square.add (Rate.self _ y).square).scale 2)).replace h.optic

include H P sub hs ht hc hr in
theorem band : Band A S d ε :=
  ⟨H.width,H.small,H.size,fun _ hp => (H.scales _ hp).2,H.cut,
    H.flow,fun _ hp => H.laws P sub hs ht hc hr hp⟩

end ScreenLayer

end TruthMines.Results.VacuumCharacteristicRigidity
