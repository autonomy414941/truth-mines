module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Two-sided local collars in the original hypersurface parametrization

A smooth codimension-one spacelike immersion and its prescribed timelike unit
normal produce a local product diffeomorphism, without a Gaussian-chart
assumption. The linear-algebra argument needs only one separating covector.
-/
@[expose] public section
open Filter Set
open scoped ContDiff Topology
noncomputable section
namespace TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar
set_option autoImplicit false
variable {E V :Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- The usual inverse function theorem, retaining an open neighborhood on
which the original map (not an unspecified extension) and inverse are smooth. -/
theorem smoothInverseOn {N:Set E} (oN:IsOpen N) {f:E→V}
    (sf:ContDiffOn ℝ ∞ f N) {a:E} (ha:a∈N) (L:E≃L[ℝ]V)
    (d:HasFDerivAt f (L:E→L[ℝ]V) a) :
    ∃e:OpenPartialHomeomorph E V,(e:E→V)=f ∧ a∈e.source ∧ e.source⊆N ∧
      ContDiffOn ℝ ∞ (e:E→V) e.source ∧ ContDiffOn ℝ ∞ (e.symm:V→E) e.target := by
  have s:=sf.contDiffAt (oN.mem_nhds ha)
  let e:=s.toOpenPartialHomeomorph f d (by simp)
  have i:fderiv ℝ f a=L:=d.fderiv
  have good : (fderiv ℝ f a).IsInvertible := ⟨L,i.symm⟩
  have ev:∀ᶠ x in 𝓝 a,(fderiv ℝ f x).IsInvertible :=
    (s.fderiv_right (m:=1) (by simp)).continuousAt.tendsto.eventually good.eventually_nhds
  obtain ⟨W,sub,ow,aW⟩:=mem_nhds_iff.mp (inter_mem (oN.mem_nhds ha) ev)
  let φ:=e.restrOpen W ow
  have ae:a∈φ.source:=⟨s.mem_toOpenPartialHomeomorph_source d (by simp),aW⟩
  have esub:φ.source⊆N:=fun x h=>(sub h.2).1
  have reg:ContDiffOn ℝ ∞ (φ:E→V) φ.source:=sf.mono esub
  refine ⟨φ,rfl,ae,esub,reg,?_⟩
  intro q hq
  have hy:φ.symm q∈φ.source:=φ.map_target hq
  have sy:=reg.contDiffAt (φ.open_source.mem_nhds hy)
  obtain ⟨P,hP⟩:=(sub hy.2).2
  have dy:HasFDerivAt φ (P:E→L[ℝ]V) (φ.symm q):=by rw [hP];exact (sy.differentiableAt (by simp)).hasFDerivAt
  exact (φ.contDiffAt_symm hq dy sy).contDiffWithinAt

/-- Extend a parametrized initial hypersurface for positive and negative
times using the prescribed vector field along the surface. -/
def collar (ι n:E→V) (q:ℝ×E):V:=ι q.2+q.1 • n q.2

def collarTangent (L:E→L[ℝ]V) (n:V):(ℝ×E)→L[ℝ]V:=
  L.comp (ContinuousLinearMap.snd ℝ ℝ E) + (ContinuousLinearMap.fst ℝ ℝ E).smulRight n

omit [CompleteSpace E] [CompleteSpace V] in
theorem tangent_on_slice {ι n:E→V} {p:E} (i:DifferentiableAt ℝ ι p) (s:DifferentiableAt ℝ n p):
    HasFDerivAt (collar ι n) (collarTangent (fderiv ℝ ι p) (n p)) (0,p) :=by
  let A:=ContinuousLinearMap.fst ℝ ℝ E
  let B:=ContinuousLinearMap.snd ℝ ℝ E
  have I:=i.hasFDerivAt.comp ((0:ℝ),p) B.hasFDerivAt
  have N:=s.hasFDerivAt.comp ((0:ℝ),p) B.hasFDerivAt
  have U:=I.add (A.hasFDerivAt.smul N)
  have az:A ((0:ℝ),p)=0:=rfl
  rw [az,zero_smul,zero_add] at U
  exact U

/-- A smooth codimension-one immersion and a transverse vector field give an actual two-sided local collar, in the original spatial parametrization. -/
theorem transverse_embedding_collar [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (dim:Module.finrank ℝ (ℝ×E)=Module.finrank ℝ V)
    {ι n:E→V} {D:Set E} (oD:IsOpen D) {p:E} (hp:p∈D)
    (si:ContDiffOn ℝ ∞ ι D) (sn:ContDiffOn ℝ ∞ n D)
    (ell:V→L[ℝ]ℝ) (transverse:ell (n p)≠0) (orth:∀v:E,ell (fderiv ℝ ι p v)=0)
    (immersion:Function.Injective (fderiv ℝ ι p))
    {U:Set V} (oU:IsOpen U) (ip:ι p∈U):
    ∃e:OpenPartialHomeomorph (ℝ×E) V,(e:ℝ×E→V)=collar ι n ∧ (0,p)∈e.source ∧
      e.target⊆U ∧ (∀q∈e.source,q.2∈D) ∧ ContDiffOn ℝ ∞ (e:ℝ×E→V) e.source ∧
      ContDiffOn ℝ ∞ (e.symm:V→ℝ×E) e.target ∧
      ∀y∈D, e (0,y)=ι y ∧ fderiv ℝ e (0,y)=collarTangent (fderiv ℝ ι y) (n y) :=by
  let L:=fderiv ℝ ι p
  let J:=collarTangent L (n p)
  have ker (q:ℝ×E) (hq:J q=0):q=0:=by
    have Q:L q.2+q.1 • n p=0:=hq
    have BQ:=congrArg ell Q
    rw [map_add,map_smul,orth,map_zero,smul_eq_mul,zero_add] at BQ
    have time:q.1=0:=(mul_eq_zero.mp BQ).resolve_right transverse
    rw [time,zero_smul,add_zero] at Q
    have space:q.2=0:=immersion (Q.trans L.map_zero.symm)
    exact Prod.ext time space
  have inj:Function.Injective J:=by
    intro q z same
    apply sub_eq_zero.1;apply ker;rw [map_sub,same,sub_self]
  let P:(ℝ×E)≃L[ℝ]V:=
    (J.toLinearMap.linearEquivOfInjective inj dim).toContinuousLinearEquiv
  have Pj:(P:(ℝ×E)→L[ℝ]V)=J:=by apply ContinuousLinearMap.ext;intro q;rfl
  let W:Set (ℝ×E):=Prod.snd ⁻¹' D
  have oW:IsOpen W:=oD.preimage continuous_snd
  have sW:ContDiffOn ℝ ∞ (collar ι n) W:=
    (si.comp contDiff_snd.contDiffOn (fun _ h=>h)).add (contDiff_fst.contDiffOn.smul (sn.comp contDiff_snd.contDiffOn (fun _ h=>h)))
  have qW:(0,p)∈W:=hp
  have qp:collar ι n (0,p)∈U:=by simpa [collar] using ip
  obtain ⟨W',inc,op,q'⟩:=mem_nhds_iff.mp (inter_mem (oW.mem_nhds qW) ((sW.contDiffAt (oW.mem_nhds qW)).continuousAt.preimage_mem_nhds (oU.mem_nhds qp)))
  have d:HasFDerivAt (collar ι n) (P:(ℝ×E)→L[ℝ]V) (0,p):=by
    rw [Pj];exact tangent_on_slice ((si.contDiffAt (oD.mem_nhds hp)).differentiableAt (by simp))
      ((sn.contDiffAt (oD.mem_nhds hp)).differentiableAt (by simp))
  obtain ⟨e,eq,qe,sub,se,es⟩:=smoothInverseOn op (sW.mono fun _ h=>(inc h).1) q' P d
  refine ⟨e,eq,qe,?_,fun _ h=>(inc (sub h)).1,se,es,?_⟩
  · intro z hz
    have bound:collar ι n (e.symm z)∈U:=(inc (sub (e.map_target hz))).2
    rw [←eq,e.right_inv hz] at bound;exact bound
  · intro y hy
    rw [eq]
    exact ⟨by simp [collar],(tangent_on_slice ((si.contDiffAt (oD.mem_nhds hy)).differentiableAt (by simp))
      ((sn.contDiffAt (oD.mem_nhds hy)).differentiableAt (by simp))).fderiv⟩
/-- In a Lorentzian tangent model the unit, orthogonality and positivity
conditions on a spacelike parametrization supply transversality, not an
assumed coordinate change. -/
theorem parametrized_spacelike_collar [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (dim:Module.finrank ℝ (ℝ×E)=Module.finrank ℝ V)
    {ι n:E→V} {D:Set E} (oD:IsOpen D) {p:E} (hp:p∈D)
    (si:ContDiffOn ℝ ∞ ι D) (sn:ContDiffOn ℝ ∞ n D)
    (B:V→L[ℝ]V→L[ℝ]ℝ) (unit:B (n p) (n p)= -1)
    (orth:∀v:E,B (n p) (fderiv ℝ ι p v)=0)
    (spacelike:∀v:E,v≠0→0<B (fderiv ℝ ι p v) (fderiv ℝ ι p v))
    {U:Set V} (oU:IsOpen U) (ip:ι p∈U):
    ∃e:OpenPartialHomeomorph (ℝ×E) V,(e:ℝ×E→V)=collar ι n ∧ (0,p)∈e.source ∧
      e.target⊆U ∧ (∀q∈e.source,q.2∈D) ∧ ContDiffOn ℝ ∞ (e:ℝ×E→V) e.source ∧
      ContDiffOn ℝ ∞ (e.symm:V→ℝ×E) e.target ∧
      ∀y∈D, e (0,y)=ι y ∧ fderiv ℝ e (0,y)=collarTangent (fderiv ℝ ι y) (n y) :=by
  apply transverse_embedding_collar dim oD hp si sn (B (n p)) (by rw [unit];norm_num) orth _ oU ip
  intro v w eq
  by_contra ne
  have pos:=spacelike (v-w) (sub_ne_zero.2 ne)
  rw [map_sub,eq,sub_self,map_zero] at pos
  simp at pos
end TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar
