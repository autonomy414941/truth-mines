module

public import TruthMines.Core.Geometry.Lorentzian.AffineGermRigidity
public import TruthMines.VacuumTrappedSurfaces.NativeMarkedVacuumGerm
/-!
# First-jet rigidity of genuine Lorentzian local isometries

In native manifold charts an isometry preserves the Levi-Civita symbols because
it pulls back the metric. Its full matrix of second derivatives is determined
by its first jet, so equality of value and first derivative propagates to a
neighborhood. This is the local step in Sbierski, Lemma 3.1, in the
equal-dimensional setting relevant for developments.
-/
@[expose] public section
open Set Filter Finset Bundle Matrix
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.VacuumTrappedSurfaces.WaveCoordinates
namespace TruthMines.VacuumTrappedSurfaces.IsometryGerm
noncomputable section
set_option autoImplicit false
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "B4" => Vec4→L[ℝ]Vec4→L[ℝ]Vec4
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
def symbol (G:PseudoRiemannianMetric I₄ M) (c:OpenPartialHomeomorph M Vec4) (x:Vec4):B4:=
  symbolMap4 G c (c.symm x)
theorem symbol_smooth (G:PseudoRiemannianMetric I₄ M) (c:OpenPartialHomeomorph M Vec4)
    (hc:c∈IsManifold.maximalAtlas I₄ ∞ M) {x:Vec4} (hx:x∈c.target):
    ContDiffAt ℝ ∞ (symbol G c) x := by
  exact ((symbolMap4_smooth G c hc (c.map_target hx)).comp x (contMDiffAt_symm_of_mem_maximalAtlas hc hx)).contDiffAt

theorem symbol_axes (G:PseudoRiemannianMetric I₄ M) (c:OpenPartialHomeomorph M Vec4)
    {x:Vec4} (hx:x∈c.target)(a b k:Fin 4):
    (symbol G c x (basisVec4 a) (basisVec4 b)) k=christoffel4 (metricInChart4 G c) x k a b :=by
  have eq:=symbolMap4_basis G c (c.symm x) a b k
  rw [c.right_inv hx] at eq
  exact eq.trans (christoffel4_symm_on c.open_target (fun y _=>by ext i j;exact metricInChart4_symm G c y j i) hx k b a)

theorem symbol_contract (G:PseudoRiemannianMetric I₄ M) (c:OpenPartialHomeomorph M Vec4)
    {x:Vec4} (hx:x∈c.target)(v w:Vec4)(k:Fin 4):
    (symbol G c x v w) k = ∑a,∑b,christoffel4 (metricInChart4 G c) x k a b*v a*w b :=by
  change (EuclideanSpace.proj k) (symbol G c x v w)=_
  conv_lhs => rw [vec4_eq_sum_basisVec4 v,vec4_eq_sum_basisVec4 w]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>?_
  change _*( _ *(symbol G c x (basisVec4 a) (basisVec4 b)) k)=_
  rw [symbol_axes G c hx];ring

private theorem hess_coord {φ:Vec4→Vec4} {U:Set Vec4} (o:IsOpen U) (sm:ContDiffOn ℝ 2 φ U)
    {x:Vec4} (hx:x∈U) (a b k:Fin 4):
    pderiv4 a (pderiv4 b (fun z=>φ z k)) x =
      (fderiv ℝ (fderiv ℝ φ) x (basisVec4 a) (basisVec4 b)) k :=by
  let P:(Vec4→L[ℝ]Vec4)→L[ℝ]ℝ:=(EuclideanSpace.proj k).comp (ContinuousLinearMap.apply ℝ Vec4 (basisVec4 b))
  have eq:pderiv4 b (fun z=>φ z k)=ᶠ[𝓝 x] P∘fderiv ℝ φ:=by
    filter_upwards [o.mem_nhds hx] with z hz
    exact jacobianMat4_eq_fderiv_apply ((sm.contDiffAt (o.mem_nhds hz)).differentiableAt (by norm_num)) k b
  rw [pderiv4_eq_of_eventuallyEq eq]
  unfold pderiv4
  have hd:=((sm.contDiffAt (o.mem_nhds hx)).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  rw [(P.hasFDerivAt.comp x hd.hasFDerivAt).fderiv];rfl

/-- Covariant preservation expressed in matrices implies the actual signed
second-order equation for every coordinate jet. -/
theorem hess_isometry_axis {h g:Sym2Field4} {U V:Set Vec4} {φ:Vec4→Vec4}
    (iso:IsLocalIsometry4 ⊤ h g U V φ) (sg:∀p q,ContDiffOn ℝ 1 (fun y=>g y p q) V)
    (symm:∀y∈V,(g y).IsSymm) (det:∀y∈V,(g y).det≠0) {x:Vec4} (hx:x∈U) (k a b:Fin 4):
    (fderiv ℝ (fderiv ℝ φ) x (basisVec4 a) (basisVec4 b)) k =
      (∑s,jacobianMat4 φ x k s * christoffel4 h x s a b) -
      ∑p,∑q,christoffel4 g (φ x) k p q * jacobianMat4 φ x p a * jacobianMat4 φ x q b :=by
  let J:=jacobianMat4 φ x
  let Z:=fun k=> (∑p,∑q,christoffel4 g (φ x) k p q * J p a * J q b) +
    pderiv4 a (pderiv4 b (fun z=>φ z k)) x
  have d:IsUnit J.det:=isUnit_iff_ne_zero.2 (iso.jacobian_det_ne_zero x hx)
  have sm : ContDiffOn ℝ 2 φ U:=iso.contDiff.of_le (by norm_num)
  have inv : (fun j=>christoffel4 h x j a b)=J⁻¹.mulVec Z:=by
    funext j
    exact (christoffel4_congr_open iso.isOpen_src (fun y hy=>(iso.pullback_metric y hy).symm) hx j a b).trans
      (christoffel4_pullback_on iso.isOpen_src iso.isOpen_dst iso.mapsTo sm sg symm hx d
        (isUnit_iff_ne_zero.2 (det _ (iso.mapsTo hx))) j a b)
  have resolved:=congrArg J.mulVec inv
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv J d,Matrix.one_mulVec] at resolved
  have eq:=congrFun resolved k
  change (∑s,J k s*christoffel4 h x s a b)=_+pderiv4 a (pderiv4 b (fun z=>φ z k)) x at eq
  rw [←hess_coord iso.isOpen_src sm hx]
  change _=(∑s,J k s*christoffel4 h x s a b) - ∑p,∑q,christoffel4 g (φ x) k p q * J p a * J q b
  linarith

theorem bilin_ext_axes (A B:B4) (h:∀a b,A (basisVec4 a) (basisVec4 b)=B (basisVec4 a) (basisVec4 b)):A=B:=by
  have q(a:Fin 4):A (basisVec4 a)=B (basisVec4 a):=by
    apply ContinuousLinearMap.ext;intro w
    conv_lhs => rw [vec4_eq_sum_basisVec4 w]
    conv_rhs => rw [vec4_eq_sum_basisVec4 w]
    simp only [map_sum,map_smul,h]
  apply ContinuousLinearMap.ext;intro v
  conv_lhs => rw [vec4_eq_sum_basisVec4 v]
  conv_rhs => rw [vec4_eq_sum_basisVec4 v]
  simp only [map_sum,map_smul,q]

variable {N:Type*} [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]

/-- A local isometry of (not necessarily vacuum) Lorentzian chart metrics
genuinely preserves both Levi-Civita connections as a bilinear identity. -/
theorem local_isometry_affine (G:LorentzianMetric I₄ M) (H:LorentzianMetric I₄ N)
    (c:OpenPartialHomeomorph M Vec4) (d:OpenPartialHomeomorph N Vec4)
    (hd:d∈IsManifold.maximalAtlas I₄ ∞ N) {φ:Vec4→Vec4} {U V:Set Vec4}
    (iU:U⊆c.target) (iV:V⊆d.target)
    (iso:IsLocalIsometry4 ⊤ (metricInChart4 G.toPseudoRiemannianMetric c)
      (metricInChart4 H.toPseudoRiemannianMetric d) U V φ) {x:Vec4} (hx:x∈U)(v w:Vec4):
    fderiv ℝ (fderiv ℝ φ) x v w = fderiv ℝ φ x (symbol G.toPseudoRiemannianMetric c x v w) -
      symbol H.toPseudoRiemannianMetric d (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x w) :=by
  let S:=symbol G.toPseudoRiemannianMetric c
  let T:=symbol H.toPseudoRiemannianMetric d
  let L:=fderiv ℝ φ x
  let A:B4:=fderiv ℝ (fderiv ℝ φ) x
  let B:B4:=(ContinuousLinearMap.snd ℝ Vec4 (Vec4→L[ℝ]Vec4)).comp
    (AffineGerm.affineJetField S T (x,φ x,L))
  have reg (i j:Fin 4):ContDiffOn ℝ 1 (fun y=>metricInChart4 H.toPseudoRiemannianMetric d y i j) V:=
    fun y hy=>((metricInChart4_contDiffAt H.toPseudoRiemannianMetric d hd i j (iV hy)).of_le (by simp)).contDiffWithinAt
  have lor (y:Vec4)(hy:y∈V):IsLorentzianMatrix4 (metricInChart4 H.toPseudoRiemannianMetric d y):=by
    have h:=ManifoldVacuum.chart_has_lorentzian_signature H d hd (d.map_target (iV hy))
    rwa [d.right_inv (iV hy)] at h
  have D:DifferentiableAt ℝ φ x:=(iso.contDiff.contDiffAt (iso.isOpen_src.mem_nhds hx)).differentiableAt (by simp)
  have ab:A=B:=by
    apply bilin_ext_axes
    intro a b
    apply WithLp.ofLp_injective;funext k
    have hh:=hess_isometry_axis iso reg (fun y hy=>(lor y hy).isSymm) (fun y hy=>ne_of_lt (lor y hy).det_neg) hx k a b
    change _=(L (S x (basisVec4 a) (basisVec4 b))) k-(T (φ x) (L (basisVec4 a)) (L (basisVec4 b))) k
    rw [hh,symbol_contract H.toPseudoRiemannianMetric d (iV (iso.mapsTo hx))]
    have jet (a p:Fin 4):(L (basisVec4 a)) p=jacobianMat4 φ x p a:=(jacobianMat4_eq_fderiv_apply D p a).symm
    simp only [jet]
    congr 1
    have l:=congrFun (jacobian_action D (S x (basisVec4 a) (basisVec4 b))) k
    rw [l]
    change _=∑s,jacobianMat4 φ x k s * (S x (basisVec4 a) (basisVec4 b)) s
    simp only [S,symbol_axes G.toPseudoRiemannianMetric c (iU hx)]
  exact congrArg (fun D:B4=>D v w) ab


/-- A smooth Lorentzian local isometry in dimension four is fixed as a germ by
one value and one true differential. Neither spacetime need be vacuum. -/
theorem isometries_agree_of_first_jet (G:LorentzianMetric I₄ M) (H:LorentzianMetric I₄ N)
    (c:OpenPartialHomeomorph M Vec4) (d:OpenPartialHomeomorph N Vec4)
    (hc:c∈IsManifold.maximalAtlas I₄ ∞ M) (hd:d∈IsManifold.maximalAtlas I₄ ∞ N)
    {f g:Vec4→Vec4} {U V W Z:Set Vec4}
    (u:U⊆c.target) (v:V⊆d.target) (w:W⊆c.target) (z:Z⊆d.target)
    (F:IsLocalIsometry4 ⊤ (metricInChart4 G.toPseudoRiemannianMetric c)
      (metricInChart4 H.toPseudoRiemannianMetric d) U V f)
    (G':IsLocalIsometry4 ⊤ (metricInChart4 G.toPseudoRiemannianMetric c)
      (metricInChart4 H.toPseudoRiemannianMetric d) W Z g)
    {p:Vec4} (pu:p∈U) (pw:p∈W) (val:f p=g p) (jet:fderiv ℝ f p=fderiv ℝ g p) :
    (fun x=>(f x,fderiv ℝ f x))=ᶠ[𝓝 p] (fun x=>(g x,fderiv ℝ g x)) := by
  apply AffineGerm.affine_maps_agree_of_first_jet
    ((symbol_smooth G.toPseudoRiemannianMetric c hc (u pu)).of_le (by simp))
    ((symbol_smooth H.toPseudoRiemannianMetric d hd (v (F.mapsTo pu))).of_le (by simp)) val jet
  · filter_upwards [F.isOpen_src.mem_nhds pu] with x hx
    exact ⟨(F.contDiff.contDiffAt (F.isOpen_src.mem_nhds hx)).of_le (by norm_num),
      local_isometry_affine G H c d hd u v F hx⟩
  · filter_upwards [G'.isOpen_src.mem_nhds pw] with x hx
    exact ⟨(G'.contDiff.contDiffAt (G'.isOpen_src.mem_nhds hx)).of_le (by norm_num),
      local_isometry_affine G H c d hd w z G' hx⟩

/-- Writing a native isometry in two chart models yields the same actual
metric-and-derivative condition used in the affine rigidity theorem. -/
theorem isometry_in_charts (G:LorentzianMetric I₄ M) (H:LorentzianMetric I₄ N)
    (c:OpenPartialHomeomorph M Vec4) (d:OpenPartialHomeomorph N Vec4)
    (hc:c∈IsManifold.maximalAtlas I₄ ∞ M) (hd:d∈IsManifold.maximalAtlas I₄ ∞ N)
    (F:OpenPartialHomeomorph M N) (iso:G.IsLocalIsometry H F) :
    let e:=(c.symm.trans F).trans d
    IsLocalIsometry4 ⊤ (metricInChart4 G.toPseudoRiemannianMetric c)
      (metricInChart4 H.toPseudoRiemannianMetric d) e.source e.target e ∧
    ∀q∈c.source, q∈F.source→F q∈d.source→∀v:TangentSpace I₄ q,
      fderiv ℝ (e:Vec4→Vec4) (c q) (mvfderiv I₄ c q v) =
        mvfderiv I₄ d (F q) (mfderiv I₄ I₄ F q v) :=by
  let e:=(c.symm.trans F).trans d
  have src {x:Vec4} (h:x∈e.source) : (x∈c.target ∧ c.symm x∈F.source) ∧ F (c.symm x)∈d.source:=h
  have dst {y:Vec4} (h:y∈e.target) : y∈d.target ∧ d.symm y∈F.target ∧ F.symm (d.symm y)∈c.source:=h
  have se:ContDiffOn ℝ ∞ (e:Vec4→Vec4) e.source:=by
    intro x hx
    obtain ⟨⟨xc,xF⟩,xd⟩:=src hx
    have m:=((contMDiffAt_of_mem_maximalAtlas hd xd).comp x
      ((iso.1.contMDiffAt (F.open_source.mem_nhds xF)).comp x (contMDiffAt_symm_of_mem_maximalAtlas hc xc)))
    exact m.contDiffAt.contDiffWithinAt
  have si:ContDiffOn ℝ ∞ (e.symm:Vec4→Vec4) e.target:=by
    intro x hx
    obtain ⟨xd,xF,xc⟩:=dst hx
    have m:=((contMDiffAt_of_mem_maximalAtlas hc xc).comp x
      ((iso.2.1.contMDiffAt (F.open_target.mem_nhds xF)).comp x (contMDiffAt_symm_of_mem_maximalAtlas hd xd)))
    exact m.contDiffAt.contDiffWithinAt
  have cm {q:M} (cq:q∈c.source) (fq:q∈F.source) (dq:F q∈d.source):c q∈e.source:=by
    change (c q∈c.target ∧ c.symm (c q)∈F.source) ∧ F (c.symm (c q))∈d.source
    rw [c.left_inv cq];exact ⟨⟨c.map_source cq,fq⟩,dq⟩
  have chain (q:M) (cq:q∈c.source) (fq:q∈F.source) (dq:F q∈d.source) (v:TangentSpace I₄ q) :
      fderiv ℝ (e:Vec4→Vec4) (c q) (mvfderiv I₄ c q v) = mvfderiv I₄ d (F q) (mfderiv I₄ I₄ F q v):=by
    have ed:MDifferentiableAt I₄ I₄ (e:Vec4→Vec4) (c q):=
      ((se.contDiffAt (e.open_source.mem_nhds (cm cq fq dq))).differentiableAt (by simp)).mdifferentiableAt
    have same : (e:Vec4→Vec4)∘(c:M→Vec4)=ᶠ[𝓝 q] (d:N→Vec4)∘(F:M→N):=by
      filter_upwards [c.open_source.mem_nhds cq] with y hy
      change d (F (c.symm (c y)))=d (F y);rw [c.left_inv hy]
    have vq:mvfderiv I₄ ((e:Vec4→Vec4)∘(c:M→Vec4)) q v=mvfderiv I₄ ((d:N→Vec4)∘(F:M→N)) q v:=by
      unfold mvfderiv;rw [same.mfderiv_eq (I:=I₄) (I':=I₄)];rfl
    rw [mvfderiv_comp q ed ((contMDiffAt_of_mem_maximalAtlas hc cq).mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,mvfderiv_eq_fderiv,
      mvfderiv_comp q ((contMDiffAt_of_mem_maximalAtlas hd dq).mdifferentiableAt (by simp))
        ((iso.1.contMDiffAt (F.open_source.mem_nhds fq)).mdifferentiableAt (by simp)),ContinuousLinearMap.comp_apply] at vq
    exact vq
  refine ⟨⟨e.open_source,e.open_target,se,e.mapsTo,fun x hx=>(jacobian_inverse e se si hx).2.2.1,?_⟩,chain⟩
  intro x hx
  obtain ⟨⟨xc,xF⟩,xd⟩:=src hx
  let q:=c.symm x
  let E:=fun i:Fin 4=>AtlasChart.field c (basisVec4 i) q
  have cq:q∈c.source:=c.map_target xc
  have cx:c q=x:=c.right_inv xc
  have ee:e x=d (F q):=rfl
  have frame(i:Fin 4):mvfderiv I₄ c q (E i)=basisVec4 i:=AtlasChart.push_field c hc _ cq
  have jac(i:Fin 4) : fderiv ℝ (e:Vec4→Vec4) x (basisVec4 i) =
      mvfderiv I₄ d (F q) (mfderiv I₄ I₄ F q (E i)):=by
    simpa only [frame,cx] using chain q cq xF xd (E i)
  have diff: DifferentiableAt ℝ (e:Vec4→Vec4) x:=(se.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  ext i j
  have paired:=pullbackSym2_4_to_bilinForm4 (g₁:=pullbackSym2_4 e (metricInChart4 H.toPseudoRiemannianMetric d))
    (g₂:=metricInChart4 H.toPseudoRiemannianMetric d) diff rfl (basisVec4 i) (basisVec4 j)
  have pair:=chart_matrix_pairing H.toPseudoRiemannianMetric d hd xd (mfderiv I₄ I₄ F q (E i)) (mfderiv I₄ I₄ F q (E j))
  rw [jac,jac,ee] at paired
  have bind:=paired.symm.trans (pair.trans (iso.2.2 q xF (E i) (E j)))
  change pullbackSym2_4 e (metricInChart4 H.toPseudoRiemannianMetric d) x i j=G.form q (E i) (E j)
  simpa only [bilinForm4,basisVec4_apply,mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] using bind

/-- On two genuine smooth Lorentzian manifolds of dimension four, equal native
tangent maps at a single point determine the isometry on an entire neighborhood.
The hypotheses refer to actual bundle values, so no identification of different
tangent fibres is implicit. Ricci flatness is not needed. -/
theorem lorentzian_isometries_agree_of_first_jet (G:LorentzianMetric I₄ M) (H:LorentzianMetric I₄ N)
    (F K:OpenPartialHomeomorph M N) (hF:G.IsLocalIsometry H F) (hK:G.IsLocalIsometry H K)
    {p:M} (pf:p∈F.source) (pk:p∈K.source) (val:F p=K p)
    (jet:∀v:TangentSpace I₄ p,tangentMap I₄ I₄ (F:M→N) ⟨p,v⟩ = tangentMap I₄ I₄ (K:M→N) ⟨p,v⟩) :
    (F:M→N)=ᶠ[𝓝 p] (K:M→N) :=by
  let c:=chartAt Vec4 p
  let d:=chartAt Vec4 (F p)
  have hc:c∈IsManifold.maximalAtlas I₄ ∞ M:=IsManifold.chart_mem_maximalAtlas p
  have hd:d∈IsManifold.maximalAtlas I₄ ∞ N:=IsManifold.chart_mem_maximalAtlas (F p)
  let f:=(c.symm.trans F).trans d
  let g:=(c.symm.trans K).trans d
  obtain ⟨iF,df⟩:=isometry_in_charts G H c d hc hd F hF
  obtain ⟨iK,dk⟩:=isometry_in_charts G H c d hc hd K hK
  have pc:p∈c.source:=mem_chart_source Vec4 p
  have pd:F p∈d.source:=mem_chart_source Vec4 (F p)
  have kd:K p∈d.source:=val ▸ pd
  have f0:c p∈f.source:=by
    change (c p∈c.target ∧ c.symm (c p)∈F.source) ∧ F (c.symm (c p))∈d.source
    rw [c.left_inv pc];exact ⟨⟨c.map_source pc,pf⟩,pd⟩
  have k0:c p∈g.source:=by
    change (c p∈c.target ∧ c.symm (c p)∈K.source) ∧ K (c.symm (c p))∈d.source
    rw [c.left_inv pc];exact ⟨⟨c.map_source pc,pk⟩,kd⟩
  have e0:f (c p)=g (c p):=by
    change d (F (c.symm (c p)))=d (K (c.symm (c p)));rw [c.left_inv pc,val]
  have e1:fderiv ℝ (f:Vec4→Vec4) (c p)=fderiv ℝ (g:Vec4→Vec4) (c p):=by
    apply ContinuousLinearMap.ext;intro w
    let v:=AtlasChart.field c w p
    have a:=df p pc pf pd v
    have b:=dk p pc pk kd v
    have vf:mvfderiv I₄ c p v=w:=AtlasChart.push_field c hc w pc
    rw [vf] at a b
    exact a.trans ((congrArg (fun X:TangentBundle I₄ N => mvfderiv I₄ d X.1 X.2) (jet v)).trans b.symm)
  have all:=isometries_agree_of_first_jet G H c d hc hd (fun _ h=>(h.1).1) (fun _ h=>h.1)
    (fun _ h=>(h.1).1) (fun _ h=>h.1) iF iK f0 k0 e0 e1
  have eq1:=((contMDiffAt_of_mem_maximalAtlas hc pc).continuousAt.tendsto.eventually all)
  have fne:∀ᶠ q in 𝓝 p,F q∈d.source:=
    ((hF.1.contMDiffAt (F.open_source.mem_nhds pf)).continuousAt.tendsto) (d.open_source.mem_nhds pd)
  have kne:∀ᶠ q in 𝓝 p,K q∈d.source:=
    ((hK.1.contMDiffAt (K.open_source.mem_nhds pk)).continuousAt.tendsto) (d.open_source.mem_nhds kd)
  filter_upwards [c.open_source.mem_nhds pc,eq1,fne,kne] with q qc eq fq kq
  apply d.injOn fq kq
  have qq:=congrArg Prod.fst eq
  change d (F (c.symm (c q)))=d (K (c.symm (c q))) at qq
  rwa [c.left_inv qc] at qq


/-- Equality of germs applies to the genuine tangent map, including its base point. -/
theorem tangentMap_congr_germ {f g:M→N} {p:M} (ag:f=ᶠ[𝓝 p] g) (w:TangentSpace I₄ p) :
    tangentMap I₄ I₄ f ⟨p,w⟩=tangentMap I₄ I₄ g ⟨p,w⟩ :=by
  have atp:f p=g p:=ag.self_of_nhds
  refine TotalSpace.ext atp ?_
  rw [tangentMap,atp,tangentMap,ag.mfderiv_eq (I:=I₄) (I':=I₄)]
  rfl

private theorem eq_of_push_in_chart (d:OpenPartialHomeomorph N Vec4)
    (hd:d∈IsManifold.maximalAtlas I₄ ∞ N) {X Y:TangentBundle I₄ N}
    (base:X.1=Y.1) (hx:X.1∈d.source)
    (coord:mvfderiv I₄ d X.1 X.2=mvfderiv I₄ d Y.1 Y.2):X=Y:=by
  rcases X with ⟨a,v⟩;rcases Y with ⟨b,w⟩
  dsimp only at base hx coord
  subst b
  have e:v=w:=(AtlasConnection.mvfderiv_chart_isInvertible d hd hx).injective coord
  cases e;rfl

private theorem smooth_push_coords (c:OpenPartialHomeomorph M Vec4)
    (d:OpenPartialHomeomorph N Vec4) (hc:c∈IsManifold.maximalAtlas I₄ ∞ M)
    (hd:d∈IsManifold.maximalAtlas I₄ ∞ N) (F:M→N) {p:M} (pc:p∈c.source) (pd:F p∈d.source)
    (reg:ContMDiffAt I₄ I₄ ∞ F p) (w:Vec4) :
    ContinuousAt (fun q=>mvfderiv I₄ d (F q) (mfderiv I₄ I₄ F q (AtlasChart.field c w q))) p:=by
  let X:TangentBundle I₄ M:=⟨p,AtlasChart.field c w p⟩
  have cf:=AtlasChart.field_smooth c hc w pc
  have mt:ContMDiffAt (I₄).tangent (I₄).tangent ∞ (tangentMap I₄ I₄ F) X:=reg.contMDiffAt_tangentMap (by simp)
  have dt:ContMDiffAt (I₄).tangent (I₄).tangent ∞ (tangentMap I₄ I₄ d) (tangentMap I₄ I₄ F X):=
    (contMDiffAt_of_mem_maximalAtlas hd pd).contMDiffAt_tangentMap (by simp)
  have proj:=(contMDiff_snd_tangentBundle_modelSpace (n:=∞) Vec4 I₄).contMDiffAt
    (x:=tangentMap I₄ I₄ d (tangentMap I₄ I₄ F X))
  exact (proj.comp p (dt.comp p (mt.comp p cf))).continuousAt

/-- An equal-dimensional Lorentzian isometry is uniquely determined on an
entire connected domain by a value and its derivative at one point.
Sbierski, Lemma 3.1, for Hausdorff target developments. The common connected
set may be an arbitrary subset of the two original open domains. -/
theorem lorentzian_isometries_agree_on_connected [T2Space N]
    (G:LorentzianMetric I₄ M) (H:LorentzianMetric I₄ N)
    (F K:OpenPartialHomeomorph M N) (hF:G.IsLocalIsometry H F) (hK:G.IsLocalIsometry H K)
    {s:Set M} (sc:IsPreconnected s) (sf:s⊆F.source) (sk:s⊆K.source)
    {p:M} (ip:p∈s) (val:F p=K p)
    (jet:∀v:TangentSpace I₄ p,tangentMap I₄ I₄ (F:M→N) ⟨p,v⟩=tangentMap I₄ I₄ (K:M→N) ⟨p,v⟩) :
    Set.EqOn (F:M→N) (K:M→N) s :=by
  let A:Set M:={x|(F:M→N)=ᶠ[𝓝 x] (K:M→N)}
  have op:IsOpen A:=isOpen_iff_mem_nhds.2 fun x (hx:(F:M→N)=ᶠ[𝓝 x] (K:M→N))=>hx.eventually_nhds
  have seed:p∈A:=lorentzian_isometries_agree_of_first_jet G H F K hF hK (sf ip) (sk ip) val jet
  have lim:closure A ∩ s⊆A:=by
    intro x hx
    have freq:∃ᶠ q in 𝓝 x,q∈A:=mem_closure_iff_frequently.1 hx.1
    have xf:=sf hx.2
    have xk:=sk hx.2
    have smf:=hF.1.contMDiffAt (F.open_source.mem_nhds xf)
    have smk:=hK.1.contMDiffAt (K.open_source.mem_nhds xk)
    have value:F x=K x:=by
      by_contra he
      obtain ⟨q,ha,ne⟩:=(freq.and_eventually ((smf.continuousAt.ne_iff_eventually_ne smk.continuousAt).1 he)).exists
      have eq:(F:M→N)=ᶠ[𝓝 q] (K:M→N):=ha
      exact ne eq.self_of_nhds
    apply lorentzian_isometries_agree_of_first_jet G H F K hF hK xf xk value
    intro v
    let c:=chartAt Vec4 x
    let d:=chartAt Vec4 (F x)
    have hc:c∈IsManifold.maximalAtlas I₄ ∞ M:=IsManifold.chart_mem_maximalAtlas x
    have hd:d∈IsManifold.maximalAtlas I₄ ∞ N:=IsManifold.chart_mem_maximalAtlas (F x)
    have xc:x∈c.source:=mem_chart_source Vec4 x
    have fd:F x∈d.source:=mem_chart_source Vec4 (F x)
    have kd:K x∈d.source:=value ▸ fd
    let w:=mvfderiv I₄ c x v
    have rep:AtlasChart.field c w x=v:=by
      apply (AtlasConnection.mvfderiv_chart_isInvertible c hc xc).injective
      exact AtlasChart.push_field c hc w xc
    apply eq_of_push_in_chart d hd value fd
    change mvfderiv I₄ d (F x) (mfderiv I₄ I₄ F x v)=mvfderiv I₄ d (K x) (mfderiv I₄ I₄ K x v)
    rw [←rep]
    let f:=fun q=>mvfderiv I₄ d (F q) (mfderiv I₄ I₄ F q (AtlasChart.field c w q))
    let g:=fun q=>mvfderiv I₄ d (K q) (mfderiv I₄ I₄ K q (AtlasChart.field c w q))
    change f x=g x
    by_contra he
    have ev:∀ᶠ q in 𝓝 x,f q≠g q:=((smooth_push_coords c d hc hd F xc fd smf w).ne_iff_eventually_ne
      (smooth_push_coords c d hc hd K xc kd smk w)).1 he
    obtain ⟨q,ha,ne⟩:=(freq.and_eventually ev).exists
    exact ne (congrArg (fun X:TangentBundle I₄ N=>mvfderiv I₄ d X.1 X.2)
      (tangentMap_congr_germ ha (AtlasChart.field c w q)))
  have all:=sc.subset_of_closure_inter_subset op ⟨p,ip,seed⟩ lim
  intro x xs
  have h:(F:M→N)=ᶠ[𝓝 x] (K:M→N):=all xs
  exact h.self_of_nhds


end
end TruthMines.VacuumTrappedSurfaces.IsometryGerm
