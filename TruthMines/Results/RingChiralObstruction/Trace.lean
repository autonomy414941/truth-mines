module

public import TruthMines.Results.RingChiralObstruction.Connection
public import TruthMines.Core.Analysis.ODE.SmoothFlow
public import TruthMines.Results.RingChiralObstruction.Frames
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Extension across the face by normal transport

The one-sided trace of a parallel endomorphism is smooth in the tangential
variables. Its parallel equation follows by continuity. No descent or
a priori boundary value of the field enters this argument.
-/

@[expose] public section
noncomputable section

open Set Filter VectorField
open scoped ContDiff Topology

namespace TruthMines.Results.RingChiralObstruction

open TruthMines.Core.Analysis.ODE Metric

lemma side_open : IsOpen side := isOpen_Ioo.prod isClosed_singleton.isOpen_compl

def velocity (H : Collar) (z : ℝ × EndA × E) : EndA :=
  z.2.1.comp (H.Γ (z.1,z.2.2) N) - (H.Γ (z.1,z.2.2) N).comp z.2.1

def normalBox : Set (ℝ × EndA × E) := {z | (z.1,z.2.2) ∈ tube}

lemma velocity_smooth (H : Collar) : ContDiffOn ℝ ∞ (velocity H) normalBox := by
  have d : ContDiffOn ℝ ∞ (fun z : ℝ × EndA × E => H.Γ (z.1,z.2.2) N) normalBox :=
    (H.smoothΓ.comp (by fun_prop : ContDiffOn ℝ ∞
      (fun z : ℝ × EndA × E => (z.1,z.2.2)) normalBox) (fun _ h => h)).clm_apply contDiffOn_const
  have b : ContDiffOn ℝ ∞ (fun z : ℝ × EndA × E => z.2.1) normalBox := by fun_prop
  exact (b.clm_comp d).sub (d.clm_comp b)

lemma normal_deriv {H : Collar} {Q : A → EndA}
    (hs : ContDiffOn ℝ ∞ Q side) (hp : ∀ p ∈ side, ParallelAt H Q p)
    {x : E} {t : ℝ} (h : (t,x) ∈ side) (r : ℝ) :
    HasDerivAt (fun s => r • Q (s,x)) (velocity H (t,r • Q (t,x),x)) t := by
  have d : HasDerivAt (fun s => (s,x)) N t := (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have D := ((hs.contDiffAt (side_open.mem_nhds h)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t d
  rw [hp _ h] at D
  convert D.const_smul r using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    simp [velocity,smul_sub]

/-- A solution given only at positive times extends smoothly. Rescale
its value on a positive slice into a single flow box around the zero
solution. No uniform bounds or limits at the seam are assumed. -/
theorem extend_normal {H : Collar} {Q : A → EndA}
    (hs : ContDiffOn ℝ ∞ Q side) (hp : ∀ p ∈ side, ParallelAt H Q p)
    {x : E} (hx : x ∈ U) :
    ∃ G : A → EndA, ContDiffAt ℝ ∞ G (0,x) ∧
      ∀ᶠ p in 𝓝 ((0,x) : A), 0 < p.1 → Q p = G p := by
  have op : IsOpen normalBox :=
    tube_open.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hv := velocity_smooth H
  have hv1 := hv.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨P,_⟩ := exists_localFlow op hv1
    (show ((0,0,x) : ℝ × EndA × E) ∈ normalBox from on_face hx)
  let d := min P.timeRadius 1
  have hd : 0 < d := lt_min P.timeRadius_pos one_pos
  let b := d/2
  have hb : b ∈ Ioo 0 d := ⟨half_pos hd,half_lt_self hd⟩
  have hb' : b ∈ Ioo 0 1 := ⟨hb.1,hb.2.trans_le (min_le_right ..)⟩
  have ht : Ioo 0 d ⊆ Ioo (0-P.timeRadius) (0+P.timeRadius) :=
    Ioo_subset_Ioo (sub_le_self _ P.timeRadius_pos.le) (by simp [d])
  have hq : ContDiffAt ℝ ∞ (fun y => Q (b,y)) x :=
    (hs.contDiffAt (side_open.mem_nhds (show (b,x) ∈ side from ⟨hb',hx⟩))).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  have small : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r • Q (b,x) ∈ ball (0 : EndA) P.xRadius := by
    have h : Continuous (fun r : ℝ => r • Q (b,x)) := by fun_prop
    exact (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (isOpen_ball.eventually_mem (by simpa using P.xRadius_pos))
  obtain ⟨r,hr,hm⟩ := (eventually_mem_nhdsWithin.and small).exists
  let a := fun y => r • Q (b,y)
  have ac : ContDiffAt ℝ ∞ a x := hq.const_smul r
  let G := fun p : A => r⁻¹ • P.flow p.1 b (a p.2) p.2
  refine ⟨G,?_,?_⟩
  · have init : (0 : ℝ) ∈ Ioo (0-P.timeRadius) (0+P.timeRadius) := by
      simp [P.timeRadius_pos]
    have pt := (P.contDiffOn_flow (by simp) le_rfl op hv).contDiffAt
      (x := (0,b,a x,x)) ((isOpen_Ioo.prod
        (isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball))).mem_nhds
          ⟨init, ht hb, hm,mem_ball_self P.pRadius_pos⟩)
    have c : ContDiffAt ℝ ∞ (fun p : A => (p.1,b,a p.2,p.2)) (0,x) :=
      contDiffAt_fst.prodMk (contDiffAt_const.prodMk ((ac.comp (0,x) contDiffAt_snd).prodMk
        contDiffAt_snd))
    exact (pt.comp (0,x) c).const_smul r⁻¹
  · have am : ∀ᶠ y in 𝓝 x, a y ∈ ball (0 : EndA) P.xRadius :=
      ac.continuousAt.eventually (isOpen_ball.eventually_mem hm)
    have eb : ∀ᶠ p in 𝓝 ((0,x) : A), p.2 ∈ ball x P.pRadius :=
      continuousAt_snd.eventually (ball_mem_nhds x P.pRadius_pos)
    filter_upwards [continuousAt_snd.eventually am, eb,tube_open.mem_nhds (on_face hx),
      continuousAt_fst.eventually (gt_mem_nhds hd)] with p ap bp sp dp
    intro pos
    have eq := P.eqOn_of_hasDerivAt op hv1 (γ := fun s => r • Q (s,p.2)) ht hb ap bp
      (fun t ts => by
        have tm := ts.2.trans_le (show d ≤ 1 from min_le_right ..)
        exact ⟨normal_deriv hs hp ⟨⟨ts.1,tm⟩,sp.2⟩ r,⟨by linarith [ts.1],tm⟩,sp.2⟩) rfl
    have e := eq (show p.1 ∈ Ioo 0 d from ⟨pos,dp⟩)
    change r • Q p = P.flow p.1 b (a p.2) p.2 at e
    unfold G
    rw [← e,inv_smul_smul₀ (ne_of_gt (show 0 < r from hr))]

/-- Normal convergence lets us differentiate along the seam. -/
structure TraceData (H : Collar) (Q : A → EndA) (x : E) : Prop where
  limit : Tendsto (fun t => Q (t,x)) (𝓝[>] (0 : ℝ)) (𝓝 (traceQ Q x))
  smooth : ContDiffAt ℝ ∞ (traceQ Q) x
  parallel : ∀ v, fderiv ℝ (traceQ Q) x v =
    (traceQ Q x).comp (H.Γ (0,x) (tanMap v)) - (H.Γ (0,x) (tanMap v)).comp (traceQ Q x)

lemma normal_limit {x : E} {G Q : A → EndA}
    (c : ContinuousAt G (0,x))
    (e : ∀ᶠ p in 𝓝 ((0,x) : A), 0 < p.1 → Q p = G p) :
    Tendsto (fun t => Q (t,x)) (𝓝[>] (0 : ℝ)) (𝓝 (G (0,x))) := by
  have l : Tendsto (fun t => (t,x)) (𝓝[>] (0 : ℝ)) (𝓝 (0,x)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  apply (c.tendsto.comp l).congr'
  filter_upwards [l.eventually e,eventually_mem_nhdsWithin] with t ht tp using (ht tp).symm

lemma trace_data {H : Collar} {Q : A → EndA}
    (hs : ContDiffOn ℝ ∞ Q side) (hp : ∀ p ∈ side, ParallelAt H Q p)
    {x : E} (hx : x ∈ U) : TraceData H Q x := by
  obtain ⟨G,c,e⟩ := extend_normal hs hp hx
  have l := normal_limit c.continuousAt e
  have eq : traceQ Q =ᶠ[𝓝 x] fun y => G (0,y) := by
    have t : Tendsto (fun y : E => ((0,y) : A)) (𝓝 x) (𝓝 (0,x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [t.eventually (eventually_eventually_nhds.mpr e),
      t.eventually ((c.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))] with y he hy
    exact (normal_limit (hy.continuousAt) he).limUnder_eq
  have et : traceQ Q x = G (0,x) := eq.eq_of_nhds
  refine ⟨et.symm ▸ l, (c.comp x tanMap.contDiff.contDiffAt).congr_of_eventuallyEq eq, ?_⟩
  intro v
  have de : HasFDerivAt (traceQ Q) ((fderiv ℝ G (0,x)).comp tanMap) x :=
    (((c.differentiableAt (by simp)).hasFDerivAt.comp x tanMap.hasFDerivAt)).congr_of_eventuallyEq eq
  rw [de.fderiv,ContinuousLinearMap.comp_apply,et]
  have hG := (c.fderiv_right (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)).continuousAt
  have a : ContinuousAt (fun p => fderiv ℝ G p (tanMap v)) (0,x) :=
    hG.clm_apply continuousAt_const
  have b : ContinuousAt (fun p => H.Γ p (tanMap v)) (0,x) :=
    (H.smoothΓ.continuousOn.continuousAt (tube_open.mem_nhds (on_face hx))).clm_apply
      continuousAt_const
  have d := (c.continuousAt.clm_comp b).sub (b.clm_comp c.continuousAt)
  have t : Tendsto (fun s : ℝ => (s,x)) (𝓝[>] (0 : ℝ)) (𝓝 (0,x)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  apply tendsto_nhds_unique_of_eventuallyEq (a.tendsto.comp t) (d.tendsto.comp t)
  filter_upwards [t.eventually (eventually_eventually_nhds.mpr e),
    eventually_mem_nhdsWithin, t.eventually (tube_open.mem_nhds (on_face hx))] with s h sp hm
  have pos : 0 < s := sp
  have ev : Q =ᶠ[𝓝 (s,x)] G := by
    filter_upwards [h,continuousAt_fst.eventually (lt_mem_nhds pos)] with y hy hpos using hy hpos
  have hh := hp (s,x) ⟨⟨pos,hm.1.2⟩,hx⟩ (tanMap v)
  rw [ev.fderiv_eq,ev.eq_of_nhds] at hh
  exact hh

/-! Limiting relations on the hypersurface. -/
variable {H : Collar} {Q : Fin 3 → A → EndA} {x : E}

lemma app_limit {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → V →L[ℝ] W} {u : ℝ → V} {a : V →L[ℝ] W} {v : V}
    (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 a)) (hu : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 v)) :
    Tendsto (fun t => f t (u t)) (𝓝[>] (0 : ℝ)) (𝓝 (a v)) :=
  ((continuous_fst.clm_apply continuous_snd :
    Continuous (fun p : (V →L[ℝ] W) × V => p.1 p.2)).tendsto _).comp (hf.prodMk_nhds hu)

lemma on_side (hx : x ∈ U) : ∀ᶠ t in 𝓝[>] (0 : ℝ), (t,x) ∈ side := by
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show (0 : ℝ) < 1 from zero_lt_one))] with t h k using ⟨⟨h,k⟩,hx⟩

namespace ParallelTriple

theorem data (q : ParallelTriple H Q) (hx : x ∈ U) (i : Fin 3) : TraceData H (Q i) x :=
  trace_data (q.1 i) (q.2.2 i) hx

theorem quat (q : ParallelTriple H Q) (hx : x ∈ U) :
    QuaternionAt (H.g (0,x)) (J Q x) := by
  have lim (i : Fin 3) := (q.data hx i).limit
  have g : Tendsto (fun t => H.g (t,x)) (𝓝[>] (0 : ℝ)) (𝓝 (H.g (0,x))) :=
    (H.smooth.continuousOn.continuousAt (tube_open.mem_nhds (on_face hx))).tendsto.comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
  refine ⟨fun i v w => ?_,fun i v => ?_,fun v => ?_⟩
  · apply tendsto_nhds_unique_of_eventuallyEq
      (app_limit (app_limit g (app_limit (lim i) (tendsto_const_nhds (x := v)))) tendsto_const_nhds)
      (app_limit (app_limit g tendsto_const_nhds) (app_limit (lim i) tendsto_const_nhds)).neg
    filter_upwards [on_side hx] with t h using (q.2.1 _ h).1 i v w
  · apply tendsto_nhds_unique_of_eventuallyEq
      (app_limit (lim i) (app_limit (lim i) tendsto_const_nhds)) tendsto_const_nhds
    filter_upwards [on_side hx] with t h using (q.2.1 _ h).2.1 i v
  · apply tendsto_nhds_unique_of_eventuallyEq
      (app_limit (lim 0) (app_limit (lim 1) tendsto_const_nhds))
      (app_limit (lim 2) tendsto_const_nhds)
    filter_upwards [on_side hx] with t h using (q.2.1 _ h).2.2 v

end ParallelTriple

end TruthMines.Results.RingChiralObstruction
