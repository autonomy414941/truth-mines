module

public import TruthMines.Results.RingChiralObstruction.Transport
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import TruthMines.Results.RingChiralObstruction.Rotor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Two flow balls

Compare the two radii 2π/3 and π. At the first, the velocity derivative
is invertible. At the second, moving the initial direction changes the
endpoint very little. Continue a fixed target while varying the center.
This puts each boundary in the interior chart of the other ball.
-/

@[expose] public section
noncomputable section

open Set Filter VectorField
open scoped ContDiff Topology

namespace TruthMines.Results.RingChiralObstruction

open Metric
open Real
open scoped RealInnerProductSpace

namespace Frame

variable {F : Frame} (h : F.Close) {x : E} {v : V}

include h in
lemma fixed_bound (hx : x ∈ U) (hv : ‖v‖ ≤ radius) (w : E) (b : V)
    (z : fderiv ℝ F.shoot (x,v) (w,b) = 0) :
    49 * ‖b‖ ≤ 160 * ‖F.read x w‖ := by
  have e : F.speed x v w b 1 = 0 := by
    change F.read _ (fderiv ℝ F.shoot (x,v) (w,b)) = 0
    rw [z,map_zero]
  simpa only [F.speed_zero] using (F.motion h hx v b w).inner_bound hv e

include h in
lemma regular (hx : x ∈ U) (hv : ‖v‖ ≤ radius) (b : V)
    (z : fderiv ℝ F.shoot (x,v) (0,b) = 0) : b = 0 := by
  have k := fixed_bound h hx hv _ _ z
  rw [map_zero,norm_zero] at k
  exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))

def packed (F : Frame) (p : E × V) := (p.1,F.shoot p)

include h in
lemma invertible (hx : x ∈ U) (hv : ‖v‖ ≤ radius) :
    ∃ L : (E × V) ≃L[ℝ] (E × E), HasStrictFDerivAt F.packed L.toContinuousLinearMap (x,v) := by
  let T := (ContinuousLinearMap.fst ℝ E V).prod (fderiv ℝ F.shoot (x,v))
  have f := F.shoot_smooth hx v
  have d : HasFDerivAt F.packed T (x,v) :=
    (hasFDerivAt_fst).prodMk ((f.differentiableAt (by simp)).hasFDerivAt)
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    rintro ⟨w,b⟩ e
    have z : w = 0 := congrArg Prod.fst e
    subst w
    exact Prod.ext rfl (regular h hx hv b (congrArg Prod.snd e))
  have rank : Module.finrank ℝ (E × V) = Module.finrank ℝ (E × E) := by
    simp [Module.finrank_prod,E,V]
  let L := (LinearEquiv.ofInjectiveOfFinrankEq T.toLinearMap inj rank).toContinuousLinearEquiv
  exact ⟨L,(contDiffAt_fst.prodMk f).hasStrictFDerivAt' d (by simp)⟩

include h in
/-- Follow a moving center while keeping the endpoint fixed. -/
theorem compensation {γ : ℝ → E} {s : ℝ} {w : E} (hx : γ s ∈ U) (hv : ‖v‖ ≤ radius)
    (d : HasDerivAt γ w s) (low : ‖F.read (γ s) w‖ ≤ 1/4) :
    ∃ f : ℝ → V, f s = v ∧ (∃ b, HasDerivAt f b s ∧ ‖b‖ < 1) ∧
      ∀ᶠ t in 𝓝 s, F.shoot (γ t,f t) = F.shoot (γ s,v) := by
  obtain ⟨L,H⟩ := invertible h hx hv
  let z := F.shoot (γ s,v)
  let P := fun t => (γ t,z)
  let G := H.localInverse F.packed L (γ s,v)
  have dp : HasDerivAt P (w,0) s := d.prodMk (hasDerivAt_const s z)
  have dg : HasDerivAt (G ∘ P) (L.symm (w,0)) s :=
    H.to_localInverse.hasFDerivAt.comp_hasDerivAt s dp
  have eg : G (P s) = (γ s,v) := H.localInverse_apply_image
  have ev : ∀ᶠ t in 𝓝 s, F.packed (G (P t)) = P t :=
    dp.continuousAt.eventually H.eventually_right_inverse
  let f := fun t => (G (P t)).2
  let b := (L.symm (w,0)).2
  have df : HasDerivAt f b s := dg.snd
  have a : ∀ᶠ t in 𝓝 s, F.shoot (γ t,f t) = z := by
    filter_upwards [ev] with t ht
    have e : γ t = (G (P t)).1 := (congrArg Prod.fst ht).symm
    rw [e]
    exact congrArg Prod.snd ht
  have ef : f s = v := congrArg Prod.snd eg
  refine ⟨f,ef,⟨b,df,?_⟩,a⟩
  have cd := (F.shoot_smooth hx v).differentiableAt (by simp)
  have r : HasDerivAt (fun t => (γ t,f t)) (w,b) s := d.prodMk df
  have dd := cd.hasFDerivAt.comp_hasDerivAt_of_eq s r (by simp [ef])
  have zero := dd.unique ((hasDerivAt_const s z).congr_of_eventuallyEq a)
  linarith [fixed_bound h hx hv w b zero]

end Frame

namespace Frame
variable {F : Frame} (h : F.Close)

/-- Path of centers, measured in the reciprocal coframe of the cover. -/
def Slow (F : Frame) (γ : ℝ → E) : Prop :=
  ∀ t : ℝ, γ t ∈ U ∧ ∃ w, HasDerivAt γ w t ∧ ‖F.read (γ t) w‖ ≤ 1/4

include h in
lemma opposite {x : E} (hx : x ∈ U) {e f u : V}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (o : ⟪e,f⟫ = 0) (hu : ‖u‖ = 1) :
    ∃ γ, F.Slow γ ∧ γ 0 = F.shoot (x,π • e) ∧ γ 1 = F.shoot (x,π • u) := by
  obtain ⟨a,a₀,a₁,b⟩ := Arc.join he hf o hu
  refine ⟨fun s => F.shoot (x,a s), fun t => ?_, by simp [a₀],by simp [a₁]⟩
  obtain ⟨m,v,d,ortho,l⟩ := b t
  have dd : HasDerivAt (fun s => (x,a s)) (0,v) t := (hasDerivAt_const t x).prodMk d
  have r := ((F.shoot_smooth hx (a t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t dd
  refine ⟨F.run_mem hx 1 _,_,r,?_⟩
  have low := (F.motion h hx (a t) v 0).outer_bound m ortho (by simp [speed_zero])
  change ‖F.speed x (a t) 0 v 1‖ ≤ _
  nlinarith [pi_upper,pi_pos]

variable {γ : ℝ → E}

lemma Slow.cont (low : F.Slow γ) : Continuous γ :=
  continuous_iff_continuousAt.mpr fun t => ((low t).2.choose_spec.1).continuousAt

include h in
private lemma move_back (low : F.Slow γ) {s : ℝ} {v : V} (hs : s ∈ Icc (0:ℝ) 1)
    (positive : 0 < s) (bound : ‖v‖ ≤ π/3+1-s) :
    ∃ t ∈ Icc (0:ℝ) 1, ∃ u : V,
      ‖u‖ ≤ π/3+1-t ∧ F.shoot (γ t,u) = F.shoot (γ s,v) ∧ t < s := by
  obtain ⟨hx,w,d,k⟩ := low s
  obtain ⟨f,eq,⟨b,df,small⟩,fixed⟩ := compensation h hx (by linarith [radius_room] : ‖v‖ ≤ radius)
    d k
  have m := (df.hasDerivWithinAt (s := Iio s)).limsup_slope_norm_le small
  obtain ⟨t,⟨⟨mt,et⟩,lt⟩,gt⟩ := (m.and ((fixed.filter_mono nhdsWithin_le_nhds))).and
    self_mem_nhdsWithin |>.and (eventually_gt_nhds positive |>.filter_mono
      nhdsWithin_le_nhds) |>.exists
  have lt' : t < s := lt
  refine ⟨t,⟨gt.le,lt'.le.trans hs.2⟩,f t,?_,et,lt'⟩
  rw [inv_mul_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr lt'.ne)),
    mul_one,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr lt'),eq] at mt
  linarith

include h in
/-- Compact continuation in the velocity ball, with a moving radius.
No global injectivity of a flow chart is required. -/
theorem follow (low : F.Slow γ) {v : V} (hb : ‖v‖ ≤ π/3) :
    ∃ u ∈ ball (0:V) radius, F.shoot (γ 0,u) = F.shoot (γ 1,v) := by
  let z := F.shoot (γ 1,v)
  let K : Set (ℝ × V) := (Icc (0:ℝ) 1 ×ˢ closedBall 0 radius) ∩
    {p | ‖p.2‖ ≤ π/3+1-p.1} ∩ {p | F.shoot (γ p.1,p.2) = z}
  have cont : Continuous (fun p : ℝ × V => F.shoot (γ p.1,p.2)) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have m : ContinuousAt (fun z : ℝ × V => (γ z.1,z.2)) p :=
      ((low.cont.comp continuous_fst).prodMk continuous_snd).continuousAt
    exact (F.shoot_smooth (low p.1).1 p.2).continuousAt.comp (f := fun z : ℝ × V => (γ z.1,z.2)) m
  have ck : IsCompact K :=
    ((isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
      (isClosed_le continuous_snd.norm (continuous_const.sub continuous_fst))).inter_right
        (isClosed_eq cont continuous_const)
  have ne : K.Nonempty := ⟨(1,v),⟨⟨right_mem_Icc.mpr zero_le_one,
    mem_closedBall_zero_iff.mpr (by linarith [radius_room])⟩,by change ‖v‖ ≤ π/3+1-1; linarith⟩,rfl⟩
  obtain ⟨⟨s,w⟩,⟨⟨⟨hs,_⟩,h₀⟩,hw⟩,minimal⟩ := ck.exists_isMinOn ne continuous_fst.continuousOn
  change ‖w‖ ≤ π/3+1-s at h₀
  change s ∈ Icc (0:ℝ) 1 at hs
  change F.shoot (γ s,w) = z at hw
  rcases hs.1.eq_or_lt with e|pos
  · subst s
    exact ⟨w,mem_ball_zero_iff.mpr (by linarith [radius_room]),hw⟩
  obtain ⟨t,ht,u,r,et,lt⟩ := move_back h low hs pos h₀
  have m : (t,u) ∈ K := ⟨⟨⟨ht, mem_closedBall_zero_iff.mpr (by linarith [ht.1,radius_room])⟩,r⟩,
    et.trans hw⟩
  exact False.elim (lt.not_ge (minimal m))

end Frame

namespace Frame

variable {F : Frame} (h : F.Close) {x : E}

def patch (F : Frame) (x : E) (B : Set V) := (fun v => F.shoot (x,v)) '' B

include h in
theorem open_patch (hx : x ∈ U) : IsOpen (F.patch x (ball 0 radius)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨L,H⟩ := invertible h hx (mem_ball_zero_iff.mp hv).le
  let z := F.shoot (x,v)
  let G := H.localInverse F.packed L (x,v)
  have P : Tendsto (fun y => (x,y)) (𝓝 z) (𝓝 (F.packed (x,v))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have C : Tendsto (fun y => G (x,y)) (𝓝 z) (𝓝 (x,v)) := by
    have c := H.localInverse_continuousAt.tendsto.comp P
    rw [H.localInverse_apply_image] at c
    exact c
  filter_upwards [P.eventually H.eventually_right_inverse,C.snd_nhds (isOpen_ball.mem_nhds hv)]
    with y hy hm
  refine ⟨(G (x,y)).2,hm,?_⟩
  change F.shoot (x,(G (x,y)).2) = y
  have e : (G (x,y)).1 = x := congrArg Prod.fst hy
  have m : F.shoot ((G (x,y)).1,(G (x,y)).2) = y := congrArg Prod.snd hy
  rwa [e] at m

include h in
lemma cover_patch (hx : x ∈ U) {e f : V}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (o : ⟪e,f⟫ = 0) :
    F.patch x (closedBall 0 radius) ⊆
    F.patch x (ball 0 radius) ∪ F.patch (F.shoot (x,π • e)) (ball 0 radius) := by
  rintro _ ⟨v,hv,rfl⟩
  rcases (mem_closedBall_zero_iff.mp hv).lt_or_eq with l|l
  · exact Or.inl ⟨v,mem_ball_zero_iff.mpr l,rfl⟩
  obtain ⟨u,hu,eu⟩ := normalized_v (l.symm ▸ radius_pos : 0 < ‖v‖)
  rw [l] at eu
  obtain ⟨γ,low,a,b⟩ := opposite h hx he hf o hu
  obtain ⟨w,hw,d⟩ := follow h low (v := (-π/3) • u)
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_neg (by linarith [pi_pos]),hu]; linarith)
  rw [a,b,F.slide hx,show -π/3 + π = radius by unfold radius; ring,← eu] at d
  exact Or.inr ⟨w,hw,d⟩

lemma compact_patch (F : Frame) (hx : x ∈ U) :
    IsCompact (F.patch x (closedBall 0 radius)) := by
  refine (isCompact_closedBall ..).image_of_continuousOn ?_
  intro v _
  have c := (F.shoot_smooth hx v).comp v (contDiffAt_const.prodMk contDiffAt_id)
  exact c.continuousAt.continuousWithinAt

lemma patch_sub (F : Frame) (y : E) : F.patch y (ball 0 radius) ⊆ F.patch y (closedBall 0 radius) :=
  image_mono ball_subset_closedBall

include h in
/-- Two compact images cover each other's boundary. Their union would then
be both open and closed in the whole position space, while missing zero. -/
theorem two_balls : False := by
  let e := basisV 0
  let f := basisV 1
  have he : ‖e‖ = 1 := basisV_unit _
  have hf : ‖f‖ = 1 := basisV_unit _
  have off : ⟪e,f⟫ = 0 := by simp [e,f,basisV,EuclideanSpace.inner_single_left]
  let x : E := 1
  have hx : x ∈ U := one_ne_zero
  let y := F.shoot (x,π • e)
  have hy : y ∈ U := F.run_mem hx _ _
  have rev : F.shoot (y,π • (-e)) = x := by
    unfold y
    rw [smul_neg,← neg_smul,F.slide hx,neg_add_cancel,F.radial hx,Generator.zero]
  let S := F.patch x (ball 0 radius) ∪ F.patch y (ball 0 radius)
  have equal : S = F.patch x (closedBall 0 radius) ∪ F.patch y (closedBall 0 radius) := by
    apply Subset.antisymm (union_subset_union (F.patch_sub x) (F.patch_sub y))
    apply union_subset (cover_patch h hx he hf off)
    have t := cover_patch h hy (e := -e) (by rw [norm_neg,he]) hf (by rw [inner_neg_left,off,neg_zero])
    rw [rev,union_comm] at t
    exact t
  have comp : IsCompact S := equal.symm ▸ (F.compact_patch hx).union (F.compact_patch hy)
  have cl : IsClopen S := ⟨comp.isClosed, (open_patch h hx).union (open_patch h hy)⟩
  have ne : S.Nonempty := ⟨_,Or.inl ⟨0,mem_ball_self radius_pos,rfl⟩⟩
  have sub : S ⊆ U := by
    rintro _ (⟨v,_,rfl⟩|⟨v,_,rfl⟩)
    · exact F.run_mem hx _ v
    · exact F.run_mem hy _ v
  rw [cl.eq_univ ne] at sub
  exact (show (0:E) ≠ 0 from sub (mem_univ _)) rfl

end Frame

end TruthMines.Results.RingChiralObstruction
