import HorizonLength
import TruthMines.Core.Geometry.Lorentzian.Jacobi.LinearData
import TruthMines.Core.Geometry.Lorentzian.MetricCurvatureSymmetry
open Set Filter Topology
noncomputable section

open Bundle FiberBundle TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.Jacobi
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace StaticLength
variable {F Y : ℝ → ℝ} {L c Λ A B δ t K k : ℝ}

/-- The cap argument can use different expansions on every shorter interval. -/
theorem noBarrier (cpos : 0 < c) (hl : 0 ≤ Λ) (hK : k < K)
    (barrier : ∀ r ∈ Ioo 0 L, ∃ Y, interiorRate F Y Λ r ∧
      (∀ x ∈ Ioo 0 δ, x < L → L-x < r → K ≤ -Y (L-x)))
    (bound : ∀ x ∈ Ioo 0 L, F x ≤ c*(L-x))
    (grad : ∀ x ∈ Ioo 0 δ, -deriv F (L-x) / 2 ≤ k)
    (hδ : 0 < δ) (len : 0 < L) : False := by
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr (lt_min hδ len)
  obtain ⟨x,hx,small⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 z from
    Ioo_mem_nhdsGT hz.1).and (Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot (Real.log z - c*(K-k)⁻¹)))).exists
  obtain ⟨zd,zl⟩ := lt_min_iff.mp hz.2
  obtain ⟨r,rx,rl⟩ := exists_between (sub_lt_self L hx.1)
  obtain ⟨Y,h,gap⟩ := barrier r ⟨lt_trans (sub_pos.2 (hx.2.trans zl)) rx,rl⟩
  let J := Ioo (L-r) (min δ L)
  have part {s : ℝ} (hs : s ∈ J) : s ∈ Ioo 0 δ ∧ L-s ∈ Ioo 0 r := by
    obtain ⟨sd,sl⟩ := lt_min_iff.mp hs.2
    exact ⟨⟨lt_trans (sub_pos.mpr rl) hs.1,sd⟩,sub_pos.2 sl,by linarith [hs.1]⟩
  let U := fun s => -Y (L-s)
  have big {s} (hs : s ∈ J) : K ≤ U s :=
    gap s (part hs).1 (lt_min_iff.mp hs.2).2 (part hs).2.2
  let g := fun s => Real.log s - c*(U s-k)⁻¹
  have rate (s : ℝ) (hs : s ∈ J) :
      HasDerivAt g (1/s - c*(-deriv Y (L-s)/(U s-k)^2)) s := by
    have dh : HasDerivAt U (deriv Y (L-s)) s := by
      simpa [Function.comp_def,U] using!
        (((h _ (part hs).2).2.2.1.hasDerivAt.comp s ((hasDerivAt_id' s).const_sub L)).neg)
    exact ((hasDerivAt_id' s).log (part hs).1.1.ne').sub
      (((dh.sub_const k).inv (sub_pos.mpr (hK.trans_le (big hs))).ne').const_mul c)
  have gd : DifferentiableOn ℝ g J :=
    fun s hs => (rate s hs).differentiableAt.differentiableWithinAt
  have gm : AntitoneOn g J := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) gd.continuousOn (gd.mono interior_subset)
    intro s hsi
    have hs : s ∈ J := interior_subset hsi
    obtain ⟨hp,_,_,hy⟩ := h _ (part hs).2
    have a0 := grad s (part hs).1
    have a1 := sub_pos.mpr (hK.trans_le (big hs))
    have df : (U s-k)^2 / F (L-s) ≤ -deriv Y (L-s) := by
      have sq : (U s-k)^2 ≤ (Y (L-s)-deriv F (L-s)/2)^2 := by
        rw [← neg_sq (Y (L-s)-_)]
        gcongr
        unfold U
        linarith
      linarith [div_le_div_of_nonneg_right sq hp.le]
    have m : (1:ℝ)/s ≤ c * (-deriv Y (L-s)/(U s-k)^2) := by
      have a2 := (part hs).1.1
      calc
        _ ≤ c * ((U s-k)^2 / F (L-s) / (U s-k)^2) := by
          have q := bound (L-s) ⟨(part hs).2.1,(part hs).2.2.trans rl⟩
          field_simp
          linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right df (sq_nonneg _)) cpos.le
    rw [(rate s hs).deriv]
    exact sub_nonpos.mpr m
  have xj : x ∈ J := ⟨by linarith,hx.2.trans hz.2⟩
  have zj : z ∈ J := ⟨xj.1.trans hx.2,hz.2⟩
  have ug : Real.log z - c*(K-k)⁻¹ ≤ g z := by
    unfold g
    have h := sub_pos.mpr hK
    gcongr
    exact big zj
  have ux : g x ≤ Real.log x :=
    sub_le_self _ (mul_nonneg cpos.le (inv_nonneg.mpr
      (sub_nonneg.mpr (hK.trans_le (big xj)).le)))
  exact small.not_ge (ug.trans ((gm xj zj hx.2.le).trans ux))

/-- Arbitrary right truncations are enough. No compatibility, limit or
bound on the expansion at the moving end is assumed. -/
theorem shortMatrix
    (family : ∀ r ∈ Ioo 0 L, ∃ Y, interiorRate F Y Λ r)
    (hl : 0 ≤ Λ) (hc : 0 < c) (len : 0 < L)
    (bound : ∀ x ∈ Ioo 0 L, 0 < F x ∧ F x ≤ c*x ∧ F x ≤ c*(L-x))
    (left : ∀ k > A, ∀ᶠ x in 𝓝[>] 0, deriv F x / 2 ≤ k)
    (right : ∀ k > B, ∀ᶠ x in 𝓝[>] 0, -deriv F (L-x) / 2 ≤ k)
    (a w : ℝ) : Λ*L*(a^2+a*w+w^2)/3 ≤ A*a^2+B*w^2 := by
  by_contra! big
  have limK : Tendsto (fun K => A*a^2+K*w^2) (𝓝[>] B) (𝓝 (A*a^2+B*w^2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (show ContinuousAt (fun K => A*a^2+K*w^2) B by fun_prop).tendsto
  obtain ⟨K,hK,klt⟩ := ((show ∀ᶠ k in 𝓝[>] B, k ∈ Ioi B from self_mem_nhdsWithin).and (limK.eventually (gt_mem_nhds big))).exists
  obtain ⟨k,hk,kK⟩ := exists_between (show B < K from hK)
  let b := (w-a)/L
  have small : A*a^2 < -(K*(a+b*L)^2) + Λ*(a*a*L + a*b*L^2 + b^2*L^3/3) := by
    dsimp [b]
    change A*a^2+K*w^2 < _ at klt
    field_simp at klt ⊢
    linarith
  have fs : Tendsto (fun x => F (L-x)) (𝓝[>] 0) (𝓝 0) := by
    have e : ∀ᶠ x in 𝓝[>] (0:ℝ), L-x ∈ Ioo 0 L := by
      filter_upwards [Ioo_mem_nhdsGT len] with x hx using ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
    apply squeeze_zero' _ _ (show Tendsto (fun x : ℝ => c*x) (𝓝[>] 0) (𝓝 0) by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (show ContinuousAt (fun x => c*x) 0 by fun_prop).tendsto))
    · filter_upwards [e] with x hx using (bound _ hx).1.le
    · filter_upwards [e] with x hx using (by simpa using (bound _ hx).2.2)
  have lim : Tendsto (fun x => flux F (fun _ => -K) Λ a b (L-x)) (𝓝[>] 0)
      (𝓝 (-(K*(a+b*L)^2) + Λ*(a*a*L + a*b*L^2 + b^2*L^3/3))) := by
    unfold flux
    have g : Tendsto (fun x : ℝ => L-x) (𝓝[>] 0) (𝓝 L) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (show ContinuousAt (fun x => L-x) 0 by fun_prop).tendsto)
    rw [mul_comm K]
    simpa only [sub_zero,zero_mul,mul_neg] using
      (((((tendsto_const_nhds (x := a)).add (g.const_mul b)).pow 2).mul_const (-K)).sub
        ((fs.mul ((tendsto_const_nhds (x := a)).add (g.const_mul b))).mul_const b)).add
        (((g.const_mul (a*a)).add ((g.pow 2).const_mul (a*b))).add
          (((g.pow 3).const_mul (b^2)).div_const 3) |>.const_mul Λ)
  obtain ⟨δ,hδ,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((right k hk).and (lim.eventually (lt_mem_nhds small)))
  refine noBarrier hc hl kK ?_ (fun x hx => (bound x hx).2.2)
    (fun x hx => (hg hx).1) hδ len
  intro r hr
  obtain ⟨Y,h⟩ := family r hr
  refine ⟨Y,h,?_⟩
  intro x hx xl xr
  have upper := leftFlux h hl hc (fun t ht => (bound t ⟨ht.1,ht.2.trans hr.2⟩).2.1)
    left a b (show L-x ∈ Ioo 0 r from ⟨sub_pos.mpr xl,xr⟩)
  by_contra! low
  apply (show A*a^2 < flux F (fun _ => -K) Λ a b (L-x) from (hg hx).2).not_ge
  apply le_trans _ upper
  unfold flux
  gcongr
  linarith

#print axioms shortMatrix
end StaticLength

open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
namespace StaticLength
section Curve

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (g : PseudoRiemannianMetric 𝓘(ℝ,E) M)
  (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
  (ht : D.torsion = 0)
  {γ : ℝ → M} {P : (t : ℝ) → TangentSpace 𝓘(ℝ,E) (γ t)} {J : Set ℝ} {x : ℝ}

variable [T2Space M]

/-- Initial data based at any interior point on a geodesic, by the
finite dimension of the actual Jacobi space and Cauchy uniqueness. -/
theorem dataAt (o : IsOpen J) (ord : J.OrdConnected) (geo : IsGeodesicOn D γ J)
    (hz : 0 ∈ J) (hx : x ∈ J) (v : TangentSpace 𝓘(ℝ,E) (γ x)) :
    ∃ P, IsJacobiOn D hs ht γ P J ∧ P x = 0 ∧ alongRate D γ P x = v := by
  let T := jacobiInitialEquiv D hs ht o ord geo hz
  let _ : FiniteDimensional ℝ (jacobiSpace D hs ht o geo) :=
    FiniteDimensional.of_injective T.toLinearMap T.injective
  let A : jacobiSpace D hs ht o geo →ₗ[ℝ] E × E :=
    { toFun := fun P => ((P.1 x : E),(alongRate D γ P.1 x : E))
      map_add' := by
        intro V W
        exact Prod.ext rfl (alongRate_add D
          (V.2.1.1.contMDiffAt (o.mem_nhds hx)) (W.2.1.1.contMDiffAt (o.mem_nhds hx)))
      map_smul' := by
        intro a V
        exact Prod.ext rfl (alongRate_smul D a (V.2.1.1.contMDiffAt (o.mem_nhds hx))) }
  have inj : Function.Injective A := by
    intro V W eq
    apply T.injective
    have e := jacobi_unique D hs ht o ord geo V.2.1 W.2.1 hx
      ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩ _ hz
    exact Prod.ext e.1 e.2
  obtain ⟨V,e⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank T.finrank_eq).mp inj (0,v)
  exact ⟨V.1,V.2.1,congrArg Prod.fst e,congrArg Prod.snd e⟩

omit [T2Space M] in
theorem symmetric (met : g.Compatible D) (p : M) (u v w : TangentSpace 𝓘(ℝ,E) p) :
    g.form p v (tidal D hs ht p u w) = g.form p w (tidal D hs ht p u v) := by
  let R := curvatureTensor D hs ht p
  have z : R u w v = - R w u v := curvature_skew D (extend E u) (extend E w) (extend E v) p
  have e : g.form p (R v u w + R u w v + R w v u) u = 0 := by
    rw [show R v u w + R u w v + R w v u = 0 from curvatureTensor_bianchi D hs ht p v u w]
    simp
  rw [z] at e
  simp only [map_add,map_neg,add_apply,neg_apply] at e
  rw [g.symmetric p v,g.symmetric p w]
  change g.form p (R w u u) v = g.form p (R v u u) w
  have skew (a b c d : TangentSpace 𝓘(ℝ,E) p) : g.form p (R a b c) d = -g.form p (R a b d) c :=
    curvatureTensor_metric_skew g D met hs ht p a b c d
  linarith [skew v u w u,skew w u v u,skew w v u u]

theorem wrRate {a b c d : ℝ → ℝ} {x u v w z : ℝ} (vw : v = w)
    (da : DifferentiableAt ℝ a x) (db : DifferentiableAt ℝ b x)
    (dc : DifferentiableAt ℝ c x) (dd : DifferentiableAt ℝ d x)
    (aa : HasDerivAt (deriv a) (-(u*a x+v*c x)) x)
    (bb : HasDerivAt (deriv b) (-(u*b x+v*d x)) x)
    (cc : HasDerivAt (deriv c) (-(w*a x+z*c x)) x)
    (ee : HasDerivAt (deriv d) (-(w*b x+z*d x)) x) :
    HasDerivAt (wr a b c d) 0 x := by
  have h := (((da.hasDerivAt.mul bb).sub (db.hasDerivAt.mul aa)).add
    (dc.hasDerivAt.mul ee)).sub (dd.hasDerivAt.mul cc)
  convert h using 1
  · rfl
  rw [vw]
  ring

theorem twoNonzero {a b c d : ℝ} (hyp : ∀ j k : ℝ, j*a+k*b = 0 → j*c+k*d = 0 →
    j = 0 ∧ k = 0) : a*d - b*c ≠ 0 := by
  intro h
  obtain ⟨hb,ha⟩ := hyp (-b) a (by ring) (by linarith)
  obtain ⟨hd,hc⟩ := hyp (-d) c (by linarith) (by ring)
  have : (1:ℝ) = 0 := (hyp 1 0 (by rw [ha]; ring) (by rw [hc]; ring)).1
  exact one_ne_zero this

/-- No two distinct interior parameter values support a nontrivial
Jacobi field vanishing at both. -/
def disconjugate (γ : ℝ → M) (J : Set ℝ) : Prop :=
  ∀ (V : (s : ℝ) → TangentSpace 𝓘(ℝ,E) (γ s)), IsJacobiOn D hs ht γ V J →
    ∀ t ∈ J, ∀ s ∈ J, s < t → V t = 0 → V s = 0 → alongRate D γ V t = 0

variable (b : (t : ℝ) → Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ,E) (γ t)))
  {V W : (s : ℝ) → TangentSpace 𝓘(ℝ,E) (γ s)}
  (par : Parallel g D b J) (met : g.Compatible D) (o : IsOpen J)
  (ord : J.OrdConnected) (geo : IsGeodesicOn D γ J)
  (jV : IsJacobiOn D hs ht γ V J) (jW : IsJacobiOn D hs ht γ W J) {t : ℝ}

omit [T2Space M] in
include par met o ord geo jV jW in
theorem lagrange (hx : x ∈ J) (h : t ∈ J) (v0 : V t = 0) (w0 : W t = 0) :
    wr (comp g b V 1) (comp g b W 1) (comp g b V 2) (comp g b W 2) x = 0 := by
  have v (i : Fin 3) {z : ℝ} (hy : z ∈ J) := first g D b par o geo.1 met jV.1 i hy
  have w (i : Fin 3) {z : ℝ} (hy : z ∈ J) := first g D b par o geo.1 met jW.1 i hy
  have rate (z : ℝ) (hz : z ∈ J) :
      HasDerivAt (wr (comp g b V 1) (comp g b W 1) (comp g b V 2) (comp g b W 2)) 0 z := by
    have v2 := second (x := z) g D hs ht b par o geo.1 met jV
    have w2 := second (x := z) g D hs ht b par o geo.1 met jW
    exact wrRate (symmetric g D hs ht met _ _ _ _) (v 1 hz).differentiableAt
      (w 1 hz).differentiableAt (v 2 hz).differentiableAt (w 2 hz).differentiableAt
      (v2 1 hz) (w2 1 hz) (v2 2 hz) (w2 2 hz)
  rw [o.is_const_of_deriv_eq_zero ord.isPreconnected
    (fun r hr => (rate r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (rate r hr).deriv) hx h]
  simp [wr,comp,v0,w0]

omit [T2Space M] in
include par met o ord geo jV jW in
theorem spanOn (nc : disconjugate D hs ht γ J) (hx : x ∈ J) (h : t ∈ J) (xt : x < t)
    (v0 : V t = 0) (w0 : W t = 0)
    (v1 : alongRate D γ V t = b t 1) (w1 : alongRate D γ W t = b t 2) :
    det (comp g b V 1) (comp g b W 1) (comp g b V 2) (comp g b W 2) x ≠ 0 := by
  apply twoNonzero
  intro j k u v
  let U := j • V + k • W
  have jU : IsJacobiOn D hs ht γ U J :=
    (jV.smul D hs ht o geo.1 j).add D hs ht o geo.1 (jW.smul D hs ht o geo.1 k)
  have u0 : U t = 0 := by simp [U,v0,w0]
  have u1 : alongRate D γ U t = j • b t 1 + k • b t 2 := by
    have n := o.mem_nhds h
    unfold U
    rw [alongRate_add D ((jV.smul D hs ht o geo.1 j).1.contMDiffAt n)
        ((jW.smul D hs ht o geo.1 k).1.contMDiffAt n),
      alongRate_smul D j (jV.1.contMDiffAt n),alongRate_smul D k (jW.1.contMDiffAt n),v1,w1]
  have t0 : g.form (γ t) (alongRate D γ U t) (curveVelocity (I := 𝓘(ℝ,E)) γ t) = 0 := by
    rw [u1,← (par.ortho t h).1,g.symmetric,← (par.ortho t h).2]
    simp [Module.Basis.repr_self]
  have n0 : g.form (γ x) (b x 0) (U x) = 0 := by
    rw [(par.ortho x hx).1,g.symmetric,jacobi_tangential_affine g D hs ht met geo o ord jU h hx,t0,u0]
    simp
  have c (i : Fin 3) : g.form (γ x) (b x i) (U x) =
      j*comp g b V i x + k*comp g b W i x := by
    simp [U,comp]
  have mid : U x = 0 := by
    have e := (b x).sum_repr (U x)
    rw [Fin.sum_univ_three,(par.ortho x hx).2,(par.ortho x hx).2,(par.ortho x hx).2,
      n0,c 1,c 2,u,v] at e
    simpa using e.symm
  have e := nc U jU t h x hx xt u0 mid
  rw [u1] at e
  have m (i : Fin 3) := congrArg (fun y => (b t).repr y i) e
  constructor
  · simpa [Module.Basis.repr_self,Finsupp.single_apply] using m 1
  · simpa [Module.Basis.repr_self,Finsupp.single_apply] using m 2

include par met o ord geo in
theorem expandBefore (nc : disconjugate D hs ht γ J) (hz : 0 ∈ J) (h : t ∈ J)
    {F : ℝ → ℝ} {Λ : ℝ} (hf : ∀ x ∈ J, 0 < F x ∧ DifferentiableAt ℝ F x)
    (ric : ∀ x ∈ J, 2*Λ/F x + 2*(deriv F x/(2*F x))^2 ≤
      ricciTensor D hs ht (γ x) (curveVelocity (I := 𝓘(ℝ,E)) γ x)
        (curveVelocity (I := 𝓘(ℝ,E)) γ x)) :
    ∃ Y : ℝ → ℝ, ∀ x ∈ J, x < t → DifferentiableAt ℝ Y x ∧
      deriv Y x + Λ + (Y x - deriv F x/2)^2 / F x ≤ 0 := by
  obtain ⟨V,jV,v0,v1⟩ := dataAt D hs ht o ord geo hz h (b t 1)
  obtain ⟨W,jW,w0,w1⟩ := dataAt D hs ht o ord geo hz h (b t 2)
  refine ⟨expand F (comp g b V 1) (comp g b W 1) (comp g b V 2) (comp g b W 2),?_⟩
  intro x hx xt
  have span := spanOn g D hs ht b par met o ord geo jV jW nc hx h xt v0 w0 v1 w1
  have lag := lagrange g D hs ht b par met o ord geo jV jW hx h v0 w0
  obtain ⟨hp,df⟩ := hf x hx
  have v (i : Fin 3) {t : ℝ} (hy : t ∈ J) := first g D b par o geo.1 met jV.1 i hy
  have w (i : Fin 3) {t : ℝ} (hy : t ∈ J) := first g D b par o geo.1 met jW.1 i hy
  have e := ric x hx
  rw [transverse g D hs ht _ (par.ortho x hx)] at e
  refine getRate hp df e span lag (v 1 hx).differentiableAt (w 1 hx).differentiableAt
    (v 2 hx).differentiableAt (w 2 hx).differentiableAt ?_
  have v2 := second (x := x) g D hs ht b par o geo.1 met jV
  have w2 := second (x := x) g D hs ht b par o geo.1 met jW
  exact d2det o hx (fun y hy =>
    ⟨(v 1 hy).differentiableAt,(w 1 hy).differentiableAt,
      (v 2 hy).differentiableAt,(w 2 hy).differentiableAt⟩)
    (v2 1 hx) (w2 1 hx) (v2 2 hx) (w2 2 hx)

theorem translate {F : ℝ → ℝ} {x l : ℝ} (h : DifferentiableAt ℝ F (x+l)) :
    HasDerivAt (fun s => F (s+l)) (deriv F (x+l)) x := by
  simpa only [Function.comp_def,mul_one] using
    (h.hasDerivAt.comp x ((hasDerivAt_id' x).add_const l))

include met in
/-- Every geodesic exceeding the sharp length bound has an interior
conjugate pair. The origin of affine time can be any interior point. -/
theorem sharpDisconjugate {l r c Λ A B : ℝ} {F : ℝ → ℝ} (ll : l < 0) (rr : 0 < r)
    (hl : 0 ≤ Λ) (ha : 0 < A) (hb : 0 < B) (hc : 0 < c)
    (geom : IsGeodesicOn D γ (Ioo l r)) (pb : Parallel g D b (Ioo l r))
    (nc : disconjugate D hs ht γ (Ioo l r))
    (hf : ∀ x ∈ Ioo l r, 0 < F x ∧ DifferentiableAt ℝ F x)
    (ric : ∀ x ∈ Ioo l r, 2*Λ/F x + 2*(deriv F x/(2*F x))^2 ≤
      ricciTensor D hs ht (γ x) (curveVelocity (I := 𝓘(ℝ,E)) γ x)
        (curveVelocity (I := 𝓘(ℝ,E)) γ x))
    (bound : ∀ x ∈ Ioo l r, F x ≤ c*(x-l) ∧ F x ≤ c*(r-x))
    (left : ∀ k > A, ∀ᶠ x in 𝓝[>] 0, deriv F (x+l) / 2 ≤ k)
    (right : ∀ k > B, ∀ᶠ x in 𝓝[>] 0, -deriv F (r-x) / 2 ≤ k) :
    Λ*(r-l) ≤ 2*(A+B) - Real.sqrt ((A+B)^2 + 3*(A-B)^2) := by
  have len := sub_pos.mpr (ll.trans rr)
  have part (x : ℝ) (hx : x ∈ Ioo 0 (r-l)) : x+l ∈ Ioo l r :=
    ⟨lt_add_of_pos_left _ hx.1,lt_sub_iff_add_lt.mp hx.2⟩
  have df (x : ℝ) (hx : x ∈ Ioo 0 (r-l)) :=
    translate (x := x) (l := l) (hf _ (part x hx)).2
  refine sharp ha hb (shortMatrix (F := fun s => F (s+l)) ?_ hl hc len ?_ ?_ ?_)
  · intro u hu
    obtain ⟨Y,hy⟩ := expandBefore g D hs ht b pb met isOpen_Ioo ordConnected_Ioo geom
      nc ⟨ll,rr⟩ (part u hu) hf ric
    refine ⟨fun s => Y (s+l),?_⟩
    intro s h
    have he : s ∈ Ioo 0 (r-l) := ⟨h.1,h.2.trans hu.2⟩
    obtain ⟨dy,e⟩ := hy _ (part s he) (add_lt_add_left h.2 l)
    have dr := translate (x := s) (l := l) dy
    refine ⟨(hf _ (part s he)).1,(df s he).differentiableAt,dr.differentiableAt,?_⟩
    rwa [dr.deriv,(df s he).deriv]
  · intro x hx
    obtain ⟨a,d⟩ := bound _ (part x hx)
    refine ⟨(hf _ (part x hx)).1,by simpa using a,?_⟩
    rwa [show r-l-x = r-(x+l) by ring]
  · intro k hk
    filter_upwards [left k hk,Ioo_mem_nhdsGT len] with x hg hx
    rwa [(df x hx).deriv]
  · intro k hk
    filter_upwards [right k hk,Ioo_mem_nhdsGT len] with x hg hx
    have h : r-l-x ∈ Ioo 0 (r-l) := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
    rwa [(df _ h).deriv,show r-l-x+l = r-x by ring]

#print axioms sharpDisconjugate
end Curve
end StaticLength
