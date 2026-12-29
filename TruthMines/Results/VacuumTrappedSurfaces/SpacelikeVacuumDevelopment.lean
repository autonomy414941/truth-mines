module

public import TruthMines.Results.VacuumTrappedSurfaces.MarkedVacuumGerm
public import TruthMines.Results.VacuumTrappedSurfaces.SpacelikeNormalFrame

/-!
# Marked local geometric uniqueness for arbitrary smooth vacuum developments in charts

The hypersurface is the embedded time-zero slice; no chart restriction is placed
on the lapse or shift. A normal collar reduces to the proved wave-coordinate
isometry theorem, and conjugation returns the isometry in the original gauges.
-/
@[expose] public section
open Finset Set Matrix Filter
open scoped ContDiff Topology
open TruthMines.BlackHoleUniqueness TruthMines.BlackHoleUniqueness.HarmonicReduced
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
namespace TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open TruthMines.VacuumTrappedSurfaces TruthMines.VacuumTrappedSurfaces.GaussianData
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
noncomputable section
set_option autoImplicit false

open TruthMines.Core.Geometry.Lorentzian

/-- The shared transverse collar, expressed in the original four coordinates. -/
def normalCollar (n : Vec3 → Vec4) : Vec4 → Vec4 :=
  SpacelikeCollar.collar initialSlice n ∘ splitChart

@[simp] theorem collar_fixes (n : Vec3 → Vec4) (y : Vec3) :
    normalCollar n (initialSlice y) = initialSlice y := by
  simp [normalCollar, SpacelikeCollar.collar]

private theorem slice_fderiv (y : Vec3) : fderiv ℝ initialSlice y = sliceEmbedding := by
  rw [← show (sliceEmbedding : Vec3 → Vec4) = initialSlice from funext sliceEmbedding_eq]
  exact sliceEmbedding.fderiv

/-- The coordinate matrix of the shared collar derivative. -/
theorem collar_jacobian {n : Vec3 → Vec4} {D : Set Vec3} (oD : IsOpen D)
    (sn : ContDiffOn ℝ ∞ n D) {y : Vec3} (hy : y ∈ D) :
    jacobianMat4 (normalCollar n) (initialSlice y) = normalJac (n y) := by
  let J := SpacelikeCollar.collarTangent (fderiv ℝ initialSlice y) (n y)
  have H : HasFDerivAt (SpacelikeCollar.collar initialSlice n) J
      (splitChart (initialSlice y)) := by
    rw [split_initial]
    exact SpacelikeCollar.tangent_on_slice (initialSlice_smooth.differentiable (by simp) y)
      ((sn.contDiffAt (oD.mem_nhds hy)).differentiableAt (by simp))
  have d : HasFDerivAt (normalCollar n) (J.comp splitChart.toContinuousLinearMap)
      (initialSlice y) := H.comp _ splitChart.toContinuousLinearMap.hasFDerivAt
  have jt : chartJet (normalCollar n) (initialSlice y) 0 = n y := by
    unfold chartJet
    rw [d.fderiv]
    change J (splitChart (EuclideanSpace.single 0 1)) = n y
    rw [split_time_axis]
    simp [J, SpacelikeCollar.collarTangent]
  have js (j : Fin 3) : chartJet (normalCollar n) (initialSlice y) j.succ = basisVec4 j.succ := by
    unfold chartJet
    rw [d.fderiv]
    change J (splitChart (EuclideanSpace.single j.succ 1)) = basisVec4 j.succ
    rw [split_spatial_axis]
    change fderiv ℝ initialSlice y (EuclideanSpace.single j 1) + (0 : ℝ) • n y = basisVec4 j.succ
    rw [zero_smul, add_zero, slice_fderiv, sliceEmbedding_eq]
    apply splitChart.injective
    exact (split_initial _).trans (split_spatial_axis j).symm
  ext k a
  rw [← jet_component d.differentiableAt]
  refine Fin.cases ?_ (fun b => ?_) a
  · rw [jt]; rfl
  · rw [js]; simp [normalJac, basisVec4_apply, Matrix.one_apply]

/-- Coordinate adapter for the general transverse embedding collar. The
only additional output is its Jacobian in the `Fin 4` coordinate basis. -/
theorem transverse_collar_chart {n : Vec3 → Vec4} {D : Set Vec3} (oD : IsOpen D)
    (sn : ContDiffOn ℝ ∞ n D) {p : Vec3} (hp : p ∈ D) (positive : 0 < n p 0)
    {O : Set Vec4} (oO : IsOpen O) (pO : initialSlice p ∈ O) :
    ∃ e : OpenPartialHomeomorph Vec4 Vec4, (e : Vec4 → Vec4) = normalCollar n ∧ initialSlice p ∈ e.source ∧
      e.target ⊆ O ∧ (∀ z ∈ e.source, (splitChart z).2 ∈ D) ∧
      ContDiffOn ℝ ∞ (e : Vec4 → Vec4) e.source ∧ ContDiffOn ℝ ∞ (e.symm : Vec4 → Vec4) e.target ∧
      ∀ y ∈ D, initialSlice y ∈ e.source → e (initialSlice y) = initialSlice y ∧
        jacobianMat4 e (initialSlice y) = normalJac (n y) := by
  let ell := (ContinuousLinearMap.fst ℝ ℝ Vec3).comp splitChart.toContinuousLinearMap
  have transv : ell (n p) ≠ 0 := by
    change (splitChart (n p)).1 ≠ 0
    simpa only [WaveEvolution.split_time] using positive.ne'
  have orth (v : Vec3) : ell (fderiv ℝ initialSlice p v) = 0 := by
    rw [slice_fderiv, sliceEmbedding_eq]
    change (splitChart (initialSlice v)).1 = 0
    rw [split_initial]
  have inj : Function.Injective (fderiv ℝ initialSlice p) := by
    rw [slice_fderiv]
    intro v w h
    simpa only [sliceEmbedding_eq, split_initial] using
      congrArg (fun z : Vec4 => (splitChart z).2) h
  obtain ⟨P, hP, pP, tP, sP, reg, inv, _⟩ := SpacelikeCollar.transverse_embedding_collar
    splitChart.symm.toLinearEquiv.finrank_eq oD hp initialSlice_smooth.contDiffOn sn
    ell transv orth inj oO pO
  let l := splitChart.toHomeomorph.toOpenPartialHomeomorph
  let e := l.trans P
  have defE : (e : Vec4 → Vec4) = normalCollar n := by
    change (P : ℝ × Vec3 → Vec4) ∘ splitChart = _
    rw [hP]; rfl
  refine ⟨e, defE, ⟨Set.mem_univ _, ?_⟩, (fun _ h => tP h.1),
    (fun _ h => sP _ h.2), reg.comp splitChart.contDiff.contDiffOn (fun _ h => h.2),
    splitChart.symm.contDiff.comp_contDiffOn (inv.mono (fun _ h => h.1)), ?_⟩
  · change splitChart (initialSlice p) ∈ P.source
    simpa only [split_initial] using pP
  · intro y hy _
    rw [defE]; exact ⟨collar_fixes n y, collar_jacobian oD sn hy⟩

end
end TruthMines.VacuumTrappedSurfaces.WaveCoordinates

namespace TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open TruthMines.VacuumTrappedSurfaces TruthMines.VacuumTrappedSurfaces.GaussianData
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
set_option autoImplicit false
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

theorem smooth_initial_normal {h:Sym2Field4} {O:Set Vec4} {D:Set Vec3}
    (vac:SatisfiesEinsteinVacuum4 h O) (maps:MapsTo initialSlice D O)
    (space:∀y∈D,((h (initialSlice y)).submatrix Fin.succ Fin.succ).PosDef) :
    ContDiffOn ℝ ∞ (fun y=>markedNormal (h (initialSlice y))) D := by
  apply contDiffOn_piLp' 2
  intro k y hy
  have inv(i j:Fin 4):ContDiffAt ℝ ∞ (fun x=>(h (initialSlice x))⁻¹ i j) y :=
    (contDiffAt_matrix_inv_entry4 (fun i j=>(vac.smooth i j).contDiffAt (vac.isOpen_domain.mem_nhds (maps hy)))
      (ne_of_lt (vac.lorentzian _ (maps hy)).det_neg) i j).comp y initialSlice_smooth.contDiffAt
  have positive:=neg_pos.2 (inverse_time_negative (vac.lorentzian _ (maps hy)) (space y hy))
  have sr:= (inv 0 0).neg.sqrt (ne_of_gt positive)
  exact (((sr.inv (ne_of_gt (Real.sqrt_pos.2 positive))).neg).mul (inv k 0)).contDiffWithinAt

theorem normal_inverse_row {n:Vec4} (non:n 0≠0) (s:Fin 4) :
    (normalJac n)⁻¹ 0 s=(n 0)⁻¹*(1:M) 0 s := by
  let J:=normalJac n
  have jd:IsUnit J.det:=isUnit_iff_ne_zero.2 (by rw [show J.det=n 0 from det_normalJac n];exact non)
  have raw:=congrArg (fun A:M=>A 0 s) (Matrix.mul_nonsing_inv J jd)
  change (∑r,J 0 r*J⁻¹ r s)=(1:M) 0 s at raw
  have horiz(i:Fin 3):J 0 i.succ=0:=by simp [J,normalJac,Matrix.one_apply,ne_of_lt (Fin.succ_pos i)]
  rw [GaussianData.split_time] at raw
  simp only [horiz,zero_mul,sum_const_zero,add_zero] at raw
  change n 0*J⁻¹ 0 s=(1:M) 0 s at raw
  change J⁻¹ 0 s=(n 0)⁻¹*(1:M) 0 s
  rw [←raw];field_simp [non]

theorem normal_second_form_value {A:M} (lor:IsLorentzianMatrix4 A)
    (space:(A.submatrix Fin.succ Fin.succ).PosDef) (v:Fin 4→ℝ) :
    (∑a,∑b,A a b*markedNormal A a*v b)= -(markedNormal A 0)⁻¹*v 0 := by
  have det:=isUnit_iff_ne_zero.2 (ne_of_lt lor.det_neg)
  calc
    _=∑b,(∑a,A b a*markedNormal A a)*v b :=by
      rw [sum_comm]
      refine sum_congr rfl fun b _=>?_
      rw [sum_mul]
      exact sum_congr rfl fun a _=>by rw [lor.isSymm.apply a b]
    _=∑b,(-(Real.sqrt (-A⁻¹ 0 0))⁻¹*(1:M) b 0)*v b :=
      sum_congr rfl fun b _=>congrArg (fun t:ℝ=>t*v b) (normal_pair A det b)
    _=_:=by rw [normal_time_positive A (inverse_time_negative lor space)];simp [Matrix.one_apply]

end TruthMines.VacuumTrappedSurfaces.WaveCoordinates

namespace TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open TruthMines.VacuumTrappedSurfaces TruthMines.VacuumTrappedSurfaces.GaussianData
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
set_option autoImplicit false
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

private theorem pulled_normal_second {Φ:Vec4→Vec4} {h:Sym2Field4} {V O:Set Vec4} {Ω:Set Vec3}
    (vac:SatisfiesEinsteinVacuum4 h O) (oV:IsOpen V) (oΩ:IsOpen Ω) (maps:MapsTo Φ V O)
    (sm:ContDiffOn ℝ ∞ Φ V) (fix:∀y∈Ω,initialSlice y∈V→Φ (initialSlice y)=initialSlice y)
    {y:Vec3} (hy:y∈Ω) (zy:initialSlice y∈V)
    (space:((h (initialSlice y)).submatrix Fin.succ Fin.succ).PosDef)
    (J:jacobianMat4 Φ (initialSlice y)=normalJac (markedNormal (h (initialSlice y)))) (i j:Fin 3) :
    -christoffel4 (pullbackSym2_4 Φ h) (initialSlice y) 0 i.succ j.succ =
      ∑a:Fin 4,∑b:Fin 4,h (initialSlice y) a b*markedNormal (h (initialSlice y)) a*
        christoffel4 h (initialSlice y) b i.succ j.succ := by
  let z:=initialSlice y
  let n:=markedNormal (h z)
  have f:=fix y hy zy
  have zo:initialSlice y∈O:=by rw [←f];exact maps zy
  have L:=vac.lorentzian _ zo
  have pos:0<n 0:=(unit_normal_of_spacelike L space).1
  have det:IsUnit (jacobianMat4 Φ (initialSlice y)).det:=by rw [J,det_normalJac];exact isUnit_iff_ne_zero.2 (ne_of_gt pos)
  have r:=christoffel4_pullback_on oV vac.isOpen_domain maps (sm.of_le (by norm_num))
    (fun a b=>(vac.smooth a b).of_le (by norm_num)) (fun x hx=>(vac.lorentzian x hx).isSymm) zy det
    (isUnit_iff_ne_zero.2 (ne_of_lt (vac.lorentzian _ (maps zy)).det_neg)) 0 i.succ j.succ
  have tang(l:Fin 4):
      (∑p,∑q,christoffel4 h (Φ (initialSlice y)) l p q*jacobianMat4 Φ (initialSlice y) p i.succ*jacobianMat4 Φ (initialSlice y) q j.succ)
      =christoffel4 h z l i.succ j.succ :=by
    rw [f,J];simp [normalJac,Matrix.one_apply,z]
  have jr (l:Fin 4):(jacobianMat4 Φ (initialSlice y))⁻¹ 0 l=(n 0)⁻¹*(1:M) 0 l :=by
    rw [J];exact normal_inverse_row (ne_of_gt pos) l
  simp only [tang,slice_tangential_hessian oV oΩ sm fix hy zy,add_zero,jr] at r
  rw [r,normal_second_form_value L space]
  simp [z,n,Matrix.one_apply]

/-- Every genuine coordinate development of spacelike vacuum data has a smooth
normal collar. It is normalized only along the initial surface; the two geometric
forms are transported from their original ambient covariant formulas. -/
theorem normal_collar_of_vacuum {Ω:Set Vec3} (oΩ:IsOpen Ω) {p:Vec3} (hp:p∈Ω)
    (g k:Sym2Field3) (pos:∀y∈Ω,(g y).PosDef) {O:Set Vec4} {h:Sym2Field4}
    (vac:SatisfiesEinsteinVacuum4 h O) (pO:initialSlice p∈O)
    (data:HasSpacelikeCoordinateData h g k Ω O) :
    ∃e:OpenPartialHomeomorph Vec4 Vec4,initialSlice p∈e.source ∧ initialSlice p∈e.target ∧ e.target⊆O ∧
      ContDiffOn ℝ ∞ (e:Vec4→Vec4) e.source ∧ ContDiffOn ℝ ∞ (e.symm:Vec4→Vec4) e.target ∧
      (∀y∈Ω,initialSlice y∈e.source→e (initialSlice y)=initialSlice y ∧
        jacobianMat4 e (initialSlice y)=normalJac (markedNormal (h (initialSlice y)))) ∧
      SatisfiesEinsteinVacuum4 (pullbackSym2_4 e h) e.source ∧
      ∀y∈Ω,initialSlice y∈e.source→
        pullbackSym2_4 e h (initialSlice y)=border (-1) 0 (g y) ∧
        ∀i j:Fin 3,-christoffel4 (pullbackSym2_4 e h) (initialSlice y) 0 i.succ j.succ=k y i j := by
  let D:=Ω∩initialSlice ⁻¹' O
  have oD:IsOpen D:=oΩ.inter (vac.isOpen_domain.preimage initialSlice_smooth.continuous)
  have init:MapsTo initialSlice D O:=fun _ hy=>hy.2
  let n:=fun y=>markedNormal (h (initialSlice y))
  have P(y)(hy:y∈D):((h (initialSlice y)).submatrix Fin.succ Fin.succ).PosDef:=
    (data y hy.1 hy.2).1.symm ▸ pos y hy.1
  have sn:ContDiffOn ℝ ∞ n D:=smooth_initial_normal vac init P
  have pD:p∈D:=⟨hp,pO⟩
  have tp:0<n p 0:=(unit_normal_of_spacelike (vac.lorentzian _ pO) (P p pD)).1
  obtain ⟨e,he,z,tar,slice,se,si,fix⟩:=transverse_collar_chart oD sn pD tp vac.isOpen_domain pO
  have ix(y)(sy:initialSlice y∈e.source):y∈D:=by simpa only [split_initial] using slice _ sy
  have marks(y)(hy:y∈Ω)(zy:initialSlice y∈e.source):e (initialSlice y)=initialSlice y ∧
      jacobianMat4 e (initialSlice y)=normalJac (markedNormal (h (initialSlice y))):=fix y (ix y zy) zy
  have t:=e.map_source z
  rw [(marks p hp z).1] at t
  have maps:MapsTo e e.source O:=fun x hx=>tar (e.map_source hx)
  refine ⟨e,z,t,tar,se,si,marks,vacuum_pullback vac e.open_source maps se (fun x hx=>(jacobian_inverse e se si hx).2.2.1),?_⟩
  intro y hy zy
  have dy:=ix y zy
  have a:=marks y hy zy
  have b:=data y hy dy.2
  refine ⟨?_,fun i j=>(pulled_normal_second vac e.open_source oΩ maps se (fun u hu uz=>(marks u hu uz).1)
    hy zy (P y dy) a.2 i j).trans (b.2 i j)⟩
  unfold pullbackSym2_4
  rw [a.1,a.2,(normal_frame_gram (vac.lorentzian _ dy.2) (P y dy)).2,b.1]
end TruthMines.VacuumTrappedSurfaces.WaveCoordinates

namespace TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open TruthMines.VacuumTrappedSurfaces TruthMines.VacuumTrappedSurfaces.GaussianData
set_option autoImplicit false
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

private theorem normalJac_time (n:Vec4): (normalJac n).mulVec (basisVec4 0).ofLp=n.ofLp:=by
  funext k
  change (∑a,normalJac n k a*basisVec4 0 a)=n k
  simp [basisVec4_apply,normalJac]

/-- Marked geometric uniqueness of smooth vacuum developments in general
spacelike coordinates. Arbitrary lapse and shift are allowed on and off the
initial slice. The resulting smooth local isometry fixes that actual slice
and transports its marked normal under the real Frechet derivative. -/
theorem local_geometric_uniqueness : MarkedSpacelikeVacuumGermUniqueness := by
  intro Ω p g k U V h₁ h₂ oΩ hp pos v₁ v₂ p₁ p₂ raw₁ raw₂
  obtain ⟨a,pa,atp,ta,sa,ra,ma,va,ia⟩:=normal_collar_of_vacuum oΩ hp g k pos v₁ p₁ raw₁
  obtain ⟨b,pb,btp,tb,sb,rb,mb,vb,ib⟩:=normal_collar_of_vacuum oΩ hp g k pos v₂ p₂ raw₂
  obtain ⟨T,pT,srcT,tgtT,iso,rt,fixT⟩:=slice_normalized_geometric_uniqueness oΩ hp g k pos
    (pullbackSym2_4 a h₁) (pullbackSym2_4 b h₂) va vb pa pb ia ib
  let R:=a.symm.restrOpen (a.source∩b.source) (a.open_source.inter b.open_source)
  let P:=T.trans b
  let F:=R.trans P
  have ss(x)(hx:x∈F.source):x∈a.target ∧ x∈a.source∩b.source ∧ a.symm x∈T.source ∧ T (a.symm x)∈b.source :=
    ⟨hx.1.1,hx.1.2,hx.2.1,hx.2.2⟩
  have tt(x)(hx:x∈F.target):x∈b.target ∧ b.symm x∈T.target ∧ T.symm (b.symm x)∈a.source :=
    ⟨hx.1.1,hx.1.2,hx.2.1⟩
  have sP:ContDiffOn ℝ ∞ (P:Vec4→Vec4) P.source:=
    sb.comp (iso.contDiff.mono (fun x hx=>hx.1)) (fun x hx=>hx.2)
  have tP:ContDiffOn ℝ ∞ (P.symm:Vec4→Vec4) P.target:=
    rt.comp (rb.mono (fun x hx=>hx.1)) (fun x hx=>hx.2)
  have sF:ContDiffOn ℝ ∞ (F:Vec4→Vec4) F.source:=
    sP.comp (ra.mono (fun x hx=>(ss x hx).1)) (fun x hx=>hx.2)
  have tF:ContDiffOn ℝ ∞ (F.symm:Vec4→Vec4) F.target:=
    sa.comp (tP.mono (fun x hx=>hx.1)) (fun x hx=>(tt x hx).2.2)
  have d₁(x)(hx:x∈F.source):DifferentiableAt ℝ (a.symm:Vec4→Vec4) x:=
    (ra.contDiffAt (a.open_target.mem_nhds (ss x hx).1)).differentiableAt (by simp)
  have d₂(x)(hx:x∈F.source):DifferentiableAt ℝ (T:Vec4→Vec4) (a.symm x):=
    (iso.contDiff.contDiffAt (T.open_source.mem_nhds (ss x hx).2.2.1)).differentiableAt (by simp)
  have d₃(x)(hx:x∈F.source):DifferentiableAt ℝ (b:Vec4→Vec4) (T (a.symm x)):=
    (sb.contDiffAt (b.open_source.mem_nhds (ss x hx).2.2.2)).differentiableAt (by simp)
  have ap:=a.left_inv pa
  rw [(ma p hp pa).1] at ap
  have fp:initialSlice p∈F.source:=by
    change (initialSlice p∈a.target ∧ initialSlice p∈a.source∩b.source) ∧
      a.symm (initialSlice p)∈T.source ∧ T (a.symm (initialSlice p))∈b.source
    rw [ap,(fixT p hp pT).1]
    exact ⟨⟨atp,pa,pb⟩,pT,pb⟩
  refine ⟨F,fp,fun x hx=>ta (ss x hx).1,fun x hx=>tb (tt x hx).1,
    ⟨F.open_source,F.open_target,sF,fun _ hx=>F.map_source hx,fun x hx=>(jacobian_inverse F sF tF hx).2.2.1,?_⟩,tF,?_⟩
  · intro x hx
    have s:=ss x hx
    have bT:pullbackSym2_4 ((b:Vec4→Vec4)∘T) h₂ (a.symm x)=pullbackSym2_4 a h₁ (a.symm x) :=
      (pullbackSym2_4_comp (T:=h₂) (d₃ x hx) (d₂ x hx)).trans (iso.pullback_metric _ s.2.2.1)
    change pullbackSym2_4 (((b:Vec4→Vec4)∘T)∘a.symm) h₂ x=h₁ x
    rw [pullbackSym2_4_comp (T:=h₂) ((d₃ x hx).comp _ (d₂ x hx)) (d₁ x hx)]
    change (jacobianMat4 a.symm x).transpose*pullbackSym2_4 ((b:Vec4→Vec4)∘T) h₂ (a.symm x)*jacobianMat4 a.symm x=h₁ x
    rw [bT]
    exact pullback_inverse_chart h₁ a.symm ra sa s.1
  · intro y hy zy
    let z:=initialSlice y
    let n₁:=markedNormal (h₁ z)
    let n₂:=markedNormal (h₂ z)
    have s:=ss _ zy
    have A:=ma y hy s.2.1.1
    have B:=mb y hy s.2.1.2
    have aInv:=a.left_inv s.2.1.1
    rw [A.1] at aInv
    have zT:initialSlice y∈T.source:=aInv ▸ s.2.2.1
    have t:=fixT y hy zT
    have K:jacobianMat4 a.symm z * normalJac n₁=1:=
      by simpa only [A.1,A.2] using (jacobian_inverse a sa ra s.2.1.1).1
    have j:jacobianMat4 F z=(normalJac n₂)*jacobianMat4 a.symm z:=by
      change jacobianMat4 (((b:Vec4→Vec4)∘T)∘a.symm) (initialSlice y)=_
      rw [jacobianMat4_comp ((d₃ _ zy).comp _ (d₂ _ zy)) (d₁ _ zy),jacobianMat4_comp (d₃ _ zy) (d₂ _ zy),
        aInv,t.1,t.2,B.2,Matrix.mul_one]
    refine ⟨by change b (T (a.symm (initialSlice y)))=initialSlice y;rw [aInv,t.1,B.1],?_⟩
    have d: DifferentiableAt ℝ (F:Vec4→Vec4) z:=(sF.contDiffAt (F.open_source.mem_nhds zy)).differentiableAt (by simp)
    apply WithLp.ofLp_injective
    rw [jacobian_action d n₁,j]
    change (normalJac n₂*jacobianMat4 a.symm z).mulVec n₁.ofLp=n₂.ofLp
    nth_rw 1 [←normalJac_time n₁]
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,K,Matrix.mul_one]
    exact normalJac_time n₂

end TruthMines.VacuumTrappedSurfaces.WaveCoordinates
