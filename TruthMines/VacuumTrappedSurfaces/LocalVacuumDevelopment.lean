module

public import TruthMines.VacuumTrappedSurfaces.GaussianConstraints
public import TruthMines.BlackHoleUniqueness.HarmonicGaugePropagation
public import TruthMines.BlackHoleUniqueness.IntrinsicVacuumRealization

/-!
# A genuine local vacuum spacetime for smooth constrained initial data

The smooth local harmonic-coordinate construction of Fourès-Bruhat is applied
to the established intrinsic Hamiltonian and momentum constraints. The metric
is a genuine Lorentzian metric on an open four-manifold. The result is a local
chart germ, not geometric uniqueness modulo diffeomorphism or maximality.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter Finset Matrix Set
open scoped ContDiff Topology
open TruthMines.BlackHoleUniqueness
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.BlackHoleUniqueness.HarmonicReduced

namespace TruthMines.VacuumTrappedSurfaces.GaussianData

open scoped Matrix.Norms.Operator Manifold
open TruthMines.Core.Geometry.Lorentzian ManifoldConnection

private theorem gaussian_det {m:Mat3} : (border (-1) 0 m).det= -m.det := by
  rw [Matrix.det_succ_row_zero,split_time]
  have sub : (border (-1) 0 m).submatrix Fin.succ Fin.succ=m := by ext i j;rfl
  simp [sub,border_0s]


private theorem initial_regularity {g k:Sym2Field3} {Ω:Set Vec3} (oΩ:IsOpen Ω)
    (sg:∀i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω)
    (sk:∀i j,ContDiffOn ℝ ∞ (fun y=>k y i j) Ω)
    (pos:∀y∈Ω,(g y).PosDef) (sy:∀y∈Ω,(k y).IsSymm) :
    ContDiffOn ℝ ∞ (fun x=>pack (border (-1) 0 (g x))) Ω ∧
    ContDiffOn ℝ ∞ (fun x=>pack (velocityMatrix g k x)) Ω := by
  have hG (x) (hx:x∈Ω) := DifferentialBianchi4.smooth_matrix (fun i j=>(sg i j).contDiffAt (oΩ.mem_nhds hx))
  have kinv (i j:Fin 3) : ContDiffOn ℝ ∞ (fun x=>(g x)⁻¹ i j) Ω := by
    intro x hx
    let u: (Mat3)ˣ := (pos x hx).isUnit.unit
    have ci: ContDiffAt ℝ ∞ Ring.inverse (g x) := by
      simpa only [u,IsUnit.unit_spec] using (contDiffAt_ringInverse (n:=∞) ℝ u)
    let l : Mat3→L[ℝ]ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (l.contDiff.contDiffAt.comp x (ci.comp x (hG x hx))).contDiffWithinAt
  have pd(a i j:Fin 3) : ContDiffOn ℝ ∞ (pderiv3 a (fun y=>g y i j)) Ω := by
    intro x hx
    let e : (Vec3→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 a)
    exact (e.contDiff.contDiffAt.comp x (((sg i j).contDiffAt (oΩ.mem_nhds hx)).fderiv_right (by simp))).contDiffWithinAt
  have trace : ContDiffOn ℝ ∞ (covTrace3 g k) Ω :=
    ContDiffOn.sum fun i _=>ContDiffOn.sum fun j _=>(kinv i j).mul (sk i j)
  have shift (i:Fin 3) : ContDiffOn ℝ ∞ (fun x=>shiftRate g x i) Ω :=
    ContDiffOn.sum fun a _=>ContDiffOn.sum fun b _=>
      (kinv a b).mul ((pd a i b).sub (contDiffOn_const.mul (pd i a b)))
  have velsym (x) (hx:x∈Ω) : (velocityMatrix g k x).IsSymm := by
    refine border_symmetric _ _ ?_
    ext i j
    exact congrArg (fun t:ℝ=> -2*t) ((sy x hx).apply i j)
  constructor
  · apply pack_smoothOn _ (fun x hx=>border_symmetric _ _ (pos x hx).isHermitian.isSymm)
    intro i j
    refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact sg a b
  · apply pack_smoothOn _ velsym
    intro i j
    refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j
    · exact contDiffOn_const.mul trace
    · exact shift b
    · exact shift a
    · exact contDiffOn_const.mul (sk a b)

/-- Solving the *original* harmonic reduced metric with lapse one and zero shift
on the initial surface, its induced metric and second fundamental form are the
prescribed intrinsic data. The native Ricci tensor is zero on a neighborhood. -/
theorem local_ricci_flat_from_initial_data {g k:Sym2Field3} {Ω:Set Vec3} (oΩ:IsOpen Ω)
    (sg:∀i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω) (sk:∀i j,ContDiffOn ℝ ∞ (fun y=>k y i j) Ω)
    (constraint:SatisfiesVacuumConstraints3 g k Ω) {p:Vec3} (hp:p∈Ω) :
    ∃ (O:Set Vec4) (u:Vec4→MetricValues), initialSlice p∈O ∧
      IsSolution reducedPrincipal reducedSource Ω metricDomain
        (fun y=>pack (border (-1) 0 (g y))) (fun y=>pack (velocityMatrix g k y)) O u ∧
      (∀ᶠ z in 𝓝 (initialSlice p), (∀j,HarmonicReduced.gauge (fun y=>metricMatrix (u y)) j z=0) ∧
        ∀i j,ricci4 (fun y=>metricMatrix (u y)) z i j=0) := by
  let u₀:=fun x=>pack (border (-1) 0 (g x))
  let u₁:=fun x=>pack (velocityMatrix g k x)
  have bval (x) (hx:x∈Ω) : metricMatrix (u₀ x)=border (-1) 0 (g x) := by
    exact matrix_pack (border_symmetric _ _ (constraint.riemannian x hx).isHermitian.isSymm)
  have bvel (x) (hx:x∈Ω) : metricMatrix (u₁ x)=velocityMatrix g k x := by
    apply matrix_pack
    refine border_symmetric _ _ ?_
    ext i j
    exact congrArg (fun t:ℝ=> -2*t) ((constraint.symExtrinsic x hx).apply i j)
  have time (x) (hx:x∈Ω) : reducedPrincipal (initialSlice x,u₀ x) 0 0<0 := by
    change (metricMatrix (u₀ x))⁻¹ 0 0<0
    rw [bval x hx,gaussian_inverse (constraint.riemannian x hx),border_00];norm_num
  have space (v:Fin 3→ℝ) (hv:v≠0) :
      0<∑i,∑j,reducedPrincipal (initialSlice p,u₀ p) i.succ j.succ*v i*v j := by
    change 0<∑i:Fin 3,∑j:Fin 3,(metricMatrix (u₀ p))⁻¹ i.succ j.succ*v i*v j
    rw [bval p hp];exact gaussian_spatial_positive (constraint.riemannian p hp) hv
  have dom : (initialSlice p,u₀ p)∈metricDomain := by
    change (metricMatrix (u₀ p)).det≠0
    rw [bval p hp,gaussian_det];exact neg_ne_zero.mpr (ne_of_gt (constraint.riemannian p hp).det_pos)
  obtain ⟨r₀,r₁⟩:=initial_regularity oΩ sg sk constraint.riemannian constraint.symExtrinsic
  obtain ⟨O,u,ip,sol,_⟩:=reducedVacuumCauchy Ω p u₀ u₁ oΩ hp dom r₀ r₁ (time p hp) space
  refine ⟨O,u,ip,sol,?_⟩
  let h:=fun z=>metricMatrix (u z)
  let D:=Ω∩initialSlice ⁻¹' O
  have oD:IsOpen D:=oΩ.inter (sol.1.preimage WaveEvolution.initialSlice_smooth.continuous)
  have inc (y:Vec3) (hy:y∈D) : initialSlice y∈O := hy.2
  have sm (i j:Fin 4):ContDiffOn ℝ ∞ (fun z=>h z i j) O :=
    (EuclideanSpace.proj (metricSlot i j):MetricValues→L[ℝ]ℝ).contDiff.comp_contDiffOn sol.2.1
  have determinant (z) (hz:z∈O) : (h z).det≠0 := (sol.2.2.1 z hz).1
  have sv (y) (hy:y∈D) : h (initialSlice y)=border (-1) 0 (g y) :=
    (congrArg metricMatrix (sol.2.2.2 y hy.1 hy.2).1).trans (bval y hy.1)
  have tv (y) (hy:y∈D) (i j:Fin 4) : DG h (initialSlice y) 0 i j=velocityMatrix g k y i j := by
    have J:=metricMatrix_chartJet ((sol.2.1.contDiffAt (sol.1.mem_nhds hy.2)).differentiableAt (by simp))
    rw [show DG h (initialSlice y)=_ from J]
    change metricMatrix (chartJet u (initialSlice y) 0) i j=_
    rw [(sol.2.2.2 y hy.1 hy.2).2,bvel y hy.1]
  have sp (y) (hy:y∈D) := gaussian_spatial_jet
    (fun i j=>((sm i j).contDiffAt (sol.1.mem_nhds hy.2)).differentiableAt (by simp))
    (Filter.mem_of_superset (oD.mem_nhds hy) (fun z hz=>sv z hz))
  apply HarmonicGauge.ten_vacuum_of_normal_constraints sol.1 u sol.2.1
    (fun z hz=>(sol.2.2.1 z hz).1) (fun z hz=>(sol.2.2.1 z hz).2) Ω oΩ p hp ip
  · intro y hy hyO j
    exact gaussian_gauge (constraint.riemannian y hy) (sv y ⟨hy,hyO⟩) (tv y ⟨hy,hyO⟩) (sp y ⟨hy,hyO⟩) j
  · intro y hy hyO
    rw [(sol.2.2.2 y hy hyO).1];exact time y hy
  · rw [(sol.2.2.2 p hp ip).1];exact space
  · intro y hy hyO j
    let yD : y∈D := ⟨hy,hyO⟩
    have posD (z) (hz:z∈D) := constraint.riemannian z hz.1
    have ⟨G,C⟩:=gaussian_riemann_splits oD sol.1 sm determinant inc posD sv tv yD
    exact gaussian_normal_constraints (posD y yD) (sv y yD)
      (HarmonicGauge.metric_skew_native sol.1 sm (fun z _=>metricMatrix_symmetric (u z)) determinant hyO)
      ((contracted_gauss (constraint.symExtrinsic y hy) G).trans (constraint.hamiltonian y hy))
      (fun r=>(contracted_codazzi oD posD (fun z hz=>constraint.symExtrinsic z hz.1) yD
        (fun i j=>((sg i j).contDiffAt (oΩ.mem_nhds hy)).differentiableAt (by simp))
        (fun i j=>((sk i j).contDiffAt (oΩ.mem_nhds hy)).differentiableAt (by simp)) C r).trans
          (by linarith [constraint.momentum y hy r])) j

private theorem lorentzian_near_initial {h:Sym2Field4} {z₀:Vec4} {m:Mat3} (pos:m.PosDef)
    (value:h z₀=border (-1) 0 m) (sym:∀z,(h z).IsSymm)
    (sm:∀i j,ContDiffAt ℝ ∞ (fun z=>h z i j) z₀) :
    ∀ᶠ z in 𝓝 z₀,IsLorentzianMatrix4 (h z) := by
  let A (z:Vec4):Mat3:=Matrix.of fun i j=>h z i.succ j.succ
  have ae : A z₀=m := by ext i j;change h z₀ i.succ j.succ=_;rw [value];rfl
  obtain ⟨V,K,L,vo,vc,_,_,fac⟩:=SpatialFrame.smooth_local_spatial_frame m pos
  have aV : ∀ᶠ z in 𝓝 z₀,A z∈V :=
    (DifferentialBianchi4.smooth_matrix (F:=A) (fun i j=>sm i.succ j.succ)).continuousAt.tendsto.eventually (vo.mem_nhds (ae.symm ▸ vc))
  have tneg : ∀ᶠ z in 𝓝 z₀,h z 0 0<0 := ((sm 0 0).continuousAt.tendsto).eventually
    (Iio_mem_nhds (show h z₀ 0 0<0 by rw [value,border_00];norm_num))
  have dneg : ∀ᶠ z in 𝓝 z₀,(h z).det<0 := (contDiffAt_matrix_det4 sm).continuousAt.tendsto.eventually
    (Iio_mem_nhds (show (h z₀).det<0 by rw [value,gaussian_det];exact neg_neg_of_pos pos.det_pos))
  filter_upwards [aV,tneg,dneg] with z av tt dd
  obtain ⟨_,inv,gram⟩:=fac (A z) av
  have sy:(A z).IsSymm:=by ext i j;exact (sym z).apply i.succ j.succ
  have inj:Function.Injective (K (A z)).mulVec := by
    intro x y eq
    have e:=congrArg (L (A z)).mulVec eq
    simpa only [Matrix.mulVec_mulVec,inv,one_mulVec] using e
  have apos:(A z).PosDef:=by
    rw [←gram sy]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.PosDef.conjTranspose_mul_self (K (A z)) inj
  refine ⟨sym z,dd,⟨basisVec4 0,?_⟩,⟨basisVec4 1,basisVec4 2,basisVec4 3,?_⟩⟩
  · simpa [quadForm4,bilinForm4,basisVec4_apply,mul_ite,ite_mul] using tt
  · intro a b c hc
    let v:Fin 3→ℝ:=![a,b,c]
    have vn:v≠0 := by
      intro e
      obtain ha|hb|hc:=hc
      · exact ha (congrFun e 0)
      · exact hb (congrFun e 1)
      · exact hc (congrFun e 2)
    let w:=a • basisVec4 1 + b • basisVec4 2 + c • basisVec4 3
    have ew (i:Fin 4):w i=Fin.cases 0 v i := by
      fin_cases i <;> simp [w,v,basisVec4_apply,PiLp.add_apply,PiLp.smul_apply] <;> rfl
    change 0<quadForm4 (h z) w
    unfold quadForm4 bilinForm4
    simp only [ew,split_time,Fin.cases_zero,Fin.cases_succ,mul_zero,zero_mul,sum_const_zero,zero_add]
    have hp:=apos.dotProduct_mulVec_pos vn
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum] at hp
    simpa only [A,Matrix.of_apply,mul_left_comm,mul_comm,mul_assoc] using hp

/-- A genuine smooth intrinsic four-dimensional vacuum Lorentzian metric on an
open spacetime around any point of smooth vacuum initial data. In these
normalized harmonic coordinates the initial unit normal is the time coordinate
vector, the induced metric is exactly the prescribed spatial metric, and the
second fundamental form is exactly the prescribed tensor (minus the ambient
time Christoffel). Neither a spacetime metric nor spacetime constraints are
assumed among the input data. This is local chart existence, not geometric
uniqueness or maximal global hyperbolicity. -/
theorem local_vacuum_development {g k:Sym2Field3} {Ω:Set Vec3} (oΩ:IsOpen Ω)
    (sg:∀i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω) (sk:∀i j,ContDiffOn ℝ ∞ (fun y=>k y i j) Ω)
    (constraint:SatisfiesVacuumConstraints3 g k Ω) {p:Vec3} (hp:p∈Ω) :
    ∃ (U:TopologicalSpace.Opens Vec4) (h:Sym2Field4) (G:LorentzianMetric 𝓘(ℝ,Vec4) U),
      initialSlice p∈U ∧ G.IsVacuum ∧ SatisfiesEinsteinVacuum4 h U ∧
      (∀q:U,∀z∈U,metricInChart4 G.toPseudoRiemannianMetric (chartAt Vec4 q) z=h z) ∧
      (∀z∈U,∀j,HarmonicReduced.gauge h j z=0) ∧
      ∀y∈Ω,initialSlice y∈U→h (initialSlice y)=border (-1) 0 (g y) ∧
        ∀i j:Fin 3,-christoffel4 h (initialSlice y) 0 i.succ j.succ=k y i j := by
  obtain ⟨O,u,ip,sol,vac⟩:=local_ricci_flat_from_initial_data oΩ sg sk constraint hp
  let h:Sym2Field4:=fun z=>metricMatrix (u z)
  have sm(i j:Fin 4):ContDiffOn ℝ ∞ (fun z=>h z i j) O :=
    (EuclideanSpace.proj (metricSlot i j):MetricValues→L[ℝ]ℝ).contDiff.comp_contDiffOn sol.2.1
  let D:=Ω∩initialSlice ⁻¹' O
  have oD:IsOpen D:=oΩ.inter (sol.1.preimage WaveEvolution.initialSlice_smooth.continuous)
  have sv (y) (hy:y∈D) : h (initialSlice y)=border (-1) 0 (g y) :=
    (congrArg metricMatrix (sol.2.2.2 y hy.1 hy.2).1).trans
      (matrix_pack (border_symmetric _ _ (constraint.riemannian y hy.1).isHermitian.isSymm))
  have hpD:p∈D := ⟨hp,ip⟩
  have lor := lorentzian_near_initial (constraint.riemannian p hp) (sv p hpD)
    (fun z=>metricMatrix_symmetric (u z)) (fun i j=>(sm i j).contDiffAt (sol.1.mem_nhds ip))
  obtain ⟨V,sub,ov,pV⟩:=mem_nhds_iff.mp (inter_mem (sol.1.mem_nhds ip) (inter_mem lor vac))
  let U:TopologicalSpace.Opens Vec4:=⟨V,ov⟩
  have hU:SatisfiesEinsteinVacuum4 h U :=
    ⟨ov,fun i j=>(sm i j).mono (fun z hz=>(sub hz).1),fun z hz=>(sub hz).2.1,fun z hz=>(sub hz).2.2.2⟩
  obtain ⟨G,rep,hG⟩:=(ManifoldVacuum.signedVacuumRealization4_holds U h).1 hU
  refine ⟨U,h,G,pV,hG,hU,rep,fun z hz=>(sub hz).2.2.1,?_⟩
  intro y hy yU
  let hyD : y∈D := ⟨hy,(sub yU).1⟩
  refine ⟨sv y hyD,?_⟩
  have smy := (sol.2.1.contDiffAt (sol.1.mem_nhds hyD.2)).differentiableAt (by simp)
  have vel(i j:Fin 4):DG h (initialSlice y) 0 i j=velocityMatrix g k y i j := by
    rw [show DG h (initialSlice y)=_ from metricMatrix_chartJet smy]
    change metricMatrix (chartJet u (initialSlice y) 0) i j=_
    rw [(sol.2.2.2 y hy hyD.2).2]
    apply congrArg (fun m:Mat4=>m i j)
    apply matrix_pack
    refine border_symmetric _ _ ?_
    ext a b
    exact congrArg (fun t:ℝ=> -2*t) ((constraint.symExtrinsic y hy).apply a b)
  have space:=gaussian_spatial_jet (fun i j=>((sm i j).contDiffAt (sol.1.mem_nhds hyD.2)).differentiableAt (by simp))
    (Filter.mem_of_superset (oD.mem_nhds hyD) (fun z hz=>sv z hz))
  have c:=(gaussian_christoffels (constraint.riemannian y hy) (sv y hyD) vel space).1
  intro i j
  rw [c,neg_neg]
end TruthMines.VacuumTrappedSurfaces.GaussianData
