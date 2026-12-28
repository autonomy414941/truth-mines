module

public import TruthMines.Results.BlackHoleUniqueness.TenComponentHarmonicWave
public import TruthMines.Results.VacuumTrappedSurfaces.DiffeoPullback

/-!
# Gauss and Codazzi for a normalized initial vacuum slice

The spatial Hamiltonian and momentum in the original three-dimensional data
types are exactly the normal projections of the four-dimensional Einstein
tensor, with the coordinate field and sign convention used by the wave solver.
No ambient field equation enters this identification.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter Finset Matrix Set
open scoped ContDiff Topology
open TruthMines.BlackHoleUniqueness
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.BlackHoleUniqueness.HarmonicReduced

namespace TruthMines.VacuumTrappedSurfaces.GaussianData

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- A symmetric time--space border; the spatial block itself need only be
symmetric on the chosen initial data domain. -/
def border (a : ℝ) (b : Fin 3 → ℝ) (m : Mat3) : Mat4 :=
  Matrix.of (Fin.cases (Fin.cases a b) (fun i => Fin.cases (b i) (m i)))

@[simp] theorem border_00 (a : ℝ) (b : Fin 3 → ℝ) (m : Mat3) : border a b m 0 0=a := rfl
@[simp] theorem border_0s (a : ℝ) (b : Fin 3 → ℝ) (m : Mat3) (i : Fin 3) :
    border a b m 0 i.succ=b i := rfl
@[simp] theorem border_s0 (a : ℝ) (b : Fin 3 → ℝ) (m : Mat3) (i : Fin 3) :
    border a b m i.succ 0=b i := rfl
@[simp] theorem border_ss (a : ℝ) (b : Fin 3 → ℝ) (m : Mat3) (i j : Fin 3) :
    border a b m i.succ j.succ=m i j := rfl

theorem border_symmetric (a : ℝ) (b : Fin 3 → ℝ) {m : Mat3} (hs : m.IsSymm) :
    (border a b m).IsSymm := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
  · rfl
  · rfl
  · rfl
  · exact hs.apply i j

theorem split_time (f : Fin 4→ℝ) : ∑i,f i=f 0+∑j:Fin 3,f j.succ :=
  Fin.sum_univ_succ f

theorem gaussian_inverse {m : Mat3} (hm : m.PosDef) :
    (border (-1) 0 m)⁻¹=border (-1) 0 m⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
  · simp [Matrix.mul_apply,split_time]
  · simp [Matrix.mul_apply,split_time,ne_of_lt (Fin.succ_pos _)]
  · simp [Matrix.mul_apply,split_time]
  · have hh:=congrArg (fun z:Mat3=>z i j) (m.mul_nonsing_inv (m.isUnit_iff_isUnit_det.mp hm.isUnit))
    simpa [Matrix.mul_apply,split_time,Matrix.one_apply] using hh

theorem gaussian_spatial_positive {m : Mat3} (hm : m.PosDef)
    {v : Fin 3→ℝ} (hv : v≠0) :
    0<∑i:Fin 3,∑j:Fin 3,(border (-1) 0 m)⁻¹ i.succ j.succ*v i*v j := by
  rw [gaussian_inverse hm]
  have h:=hm.inv.dotProduct_mulVec_pos hv
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum] at h
  simpa only [border_ss,mul_left_comm,mul_comm,mul_assoc] using h

/-- Both the normal lapse rate and the initial shift rate are fixed by the
four harmonic coordinate conditions. -/
def shiftRate (g : Sym2Field3) (x : Vec3) (i : Fin 3) : ℝ :=
  ∑a,∑b,(g x)⁻¹ a b*(pderiv3 a (fun y=>g y i b) x-(1/2:ℝ)*pderiv3 i (fun y=>g y a b) x)

def velocityMatrix (g k : Sym2Field3) (x : Vec3) : Mat4 :=
  border (2*covTrace3 g k x) (shiftRate g x) (fun i j=> -2*k x i j)

noncomputable def pack (A : Mat4) : MetricValues := by
  classical
  exact if h:A.IsSymm then metricStateEquiv.symm ⟨A,h⟩ else 0

theorem matrix_pack {A : Mat4} (h : A.IsSymm) : metricMatrix (pack A)=A := by
  simp only [pack,dite_eq_left h]
  exact congrArg Subtype.val (metricStateEquiv.apply_symm_apply ⟨A,h⟩)

theorem pack_smoothOn {A : Vec3 → Mat4} {Ω : Set Vec3}
    (s : ∀i j,ContDiffOn ℝ ∞ (fun x=>A x i j) Ω) (h : ∀x∈Ω,(A x).IsSymm) :
    ContDiffOn ℝ ∞ (fun x=>pack (A x)) Ω := by
  apply contDiffOn_piLp' 2
  intro c
  obtain ⟨i,j,slot⟩:=metricSlot_surjective c
  rw [←slot]
  exact (s i j).congr (fun x hx=>congrArg (fun B:Mat4=>B i j) (matrix_pack (h x hx)))

theorem gaussian_gauge {h : Sym2Field4} {g k : Sym2Field3} {x : Vec3}
    (pos : (g x).PosDef)
    (value : h (initialSlice x)=border (-1) 0 (g x))
    (time : ∀i j,DG h (initialSlice x) 0 i j=velocityMatrix g k x i j)
    (space : ∀(a : Fin 3) (i j : Fin 4),DG h (initialSlice x) a.succ i j=
      border 0 0 (fun i j=>pderiv3 a (fun y=>g y i j) x) i j)
    (j : Fin 4) : HarmonicReduced.gauge h j (initialSlice x)=0 := by
  unfold HarmonicReduced.gauge
  rw [value,gaussian_inverse pos]
  refine Fin.cases ?_ (fun j=>?_) j
  · simp only [split_time,Pi.zero_apply,
      zero_mul,sum_const_zero,add_zero,zero_add,gaugeNum,time,space,velocityMatrix,border,Matrix.of_apply,Fin.cases_zero,Fin.cases_succ]
    have tr : (∑a,∑b,(g x)⁻¹ a b*(0-(1/2:ℝ)*(-2*k x a b)))=covTrace3 g k x := by
      unfold covTrace3
      exact sum_congr rfl fun a _=>sum_congr rfl fun b _=>by ring
    rw [tr]
    ring
  · simp only [split_time,Pi.zero_apply,
      zero_mul,sum_const_zero,add_zero,zero_add,gaugeNum,time,space,velocityMatrix,border,Matrix.of_apply,Fin.cases_zero,Fin.cases_succ]
    unfold shiftRate
    ring


/-- The time components of the Ricci trace contain no independent
normal curvature in the Einstein constraints. -/
theorem normal_curvature_traces {m:Mat3} (pos:m.PosDef)
    (R:Fin 4→Fin 4→Fin 4→Fin 4→ℝ)
    (low:∀ e b i j,(∑a,border (-1) 0 m e a*R a b i j)=
      -∑a,border (-1) 0 m b a*R a e i j)
    (dir:∀ a b i j,R a b i j= -R a b j i) :
    (∑a,R a 0 a 0) = -∑i:Fin 3,∑j:Fin 3,m⁻¹ i j * R 0 i.succ 0 j.succ ∧
    ∀k:Fin 3,(∑a,R a 0 a k.succ)=∑i:Fin 3,∑j:Fin 3,m⁻¹ i j * R 0 j.succ i.succ k.succ := by
  have z (i j:Fin 4) : R 0 0 i j=0 := by
    have e:=low 0 0 i j
    simp only [split_time,border_00,border_0s,Pi.zero_apply,zero_mul,sum_const_zero,
      add_zero,neg_one_mul] at e
    linarith
  have lowered (b:Fin 3) (i j:Fin 4) :
      R 0 b.succ i j = (m.mulVec (fun a=>R a.succ 0 i j)) b := by
    have e:=low 0 b.succ i j
    simp only [split_time,border_00,border_0s,border_s0,border_ss,Pi.zero_apply,
      zero_mul,sum_const_zero,add_zero,zero_add,neg_one_mul] at e
    change R 0 b.succ i j=∑a,m b a*R a.succ 0 i j
    linarith
  have raised (a : Fin 3) (i j : Fin 4) :
      R a.succ 0 i j=∑b:Fin 3,m⁻¹ a b*R 0 b.succ i j := by
    simp_rw [lowered]
    change R a.succ 0 i j=(m⁻¹.mulVec (m.mulVec (fun b=>R b.succ 0 i j))) a
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (m.isUnit_iff_isUnit_det.mp pos.isUnit),one_mulVec]
  constructor
  · rw [split_time,z,zero_add]
    simp_rw [raised,dir 0 _ _ 0,mul_neg,sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
    have hsym : m.IsSymm := by simpa using pos.isHermitian
    rw [hsym.inv.apply i j]
  · intro k
    rw [split_time,z,zero_add]
    exact sum_congr rfl fun i _=>raised i i.succ k.succ

theorem gaussian_normal_constraints {h:Sym2Field4} {x:Vec4} {m:Mat3} (pos:m.PosDef)
    (value:h x=border (-1) 0 m)
    (low:∀ e b i j,(∑a,h x e a*riemann4 h x a b i j)=
      -∑a,h x b a*riemann4 h x a e i j)
    (gauss:(∑i:Fin 3,∑j:Fin 3,m⁻¹ i j*(∑s:Fin 3,riemann4 h x s.succ i.succ s.succ j.succ))=0)
    (codazzi:∀k:Fin 3,(∑i:Fin 3,∑j:Fin 3,m⁻¹ i j*riemann4 h x 0 j.succ i.succ k.succ)=0) :
    ∀j:Fin 4,2*(∑i,(h x)⁻¹ 0 i*ricci4 h x i j)-
      (if j=0 then ∑a,∑b,(h x)⁻¹ a b*ricci4 h x a b else 0)=0 := by
  have tr:=normal_curvature_traces pos (riemann4 h x) (by simpa only [value] using low)
    (riemann4_skew_directions h x)
  change ricci4 h x 0 0= -∑i:Fin 3,∑j:Fin 3,m⁻¹ i j*riemann4 h x 0 i.succ 0 j.succ ∧
    ∀k:Fin 3,ricci4 h x 0 k.succ=∑i:Fin 3,∑j:Fin 3,m⁻¹ i j*riemann4 h x 0 j.succ i.succ k.succ at tr
  have spatial_trace :
      (∑i:Fin 3,∑j:Fin 3,m⁻¹ i j*ricci4 h x i.succ j.succ)=
      ∑i:Fin 3,∑j:Fin 3,m⁻¹ i j*riemann4 h x 0 i.succ 0 j.succ := by
    have ex (i j:Fin 3) : ricci4 h x i.succ j.succ=riemann4 h x 0 i.succ 0 j.succ+
        ∑s:Fin 3,riemann4 h x s.succ i.succ s.succ j.succ := split_time _
    simp_rw [ex,mul_add,sum_add_distrib]
    rw [gauss,add_zero]
  intro j
  rw [value,gaussian_inverse pos]
  refine Fin.cases ?_ (fun k=>?_) j
  · simp only [ite_true,eq_self,split_time,border_00,border_0s,border_s0,border_ss,
      Pi.zero_apply,zero_mul,sum_const_zero,add_zero,zero_add,neg_one_mul,spatial_trace]
    linarith [tr.1]
  · simp only [Fin.succ_ne_zero,ite_false,split_time,border_00,border_0s,border_s0,border_ss,
      Pi.zero_apply,zero_mul,sum_const_zero,add_zero,zero_add,neg_one_mul,sub_zero,tr.2 k,codazzi k]
    ring


/-- At an initial point all spatial derivatives of a spacetime field are
derivatives of its trace on the actual coordinate slice. -/
theorem tangential_trace {f:Vec4→ℝ} {F:Vec3→ℝ} {x:Vec3}
    (reg:DifferentiableAt ℝ f (initialSlice x)) (ag:(f ∘ initialSlice)=ᶠ[𝓝 x] F)
    (i:Fin 3) : pderiv4 i.succ f (initialSlice x)=pderiv3 i F x :=
  (WaveEvolution.initial_spatial_jet f x reg i).trans (pderiv3_eq_of_eventuallyEq ag i)

theorem gaussian_spatial_jet {h:Sym2Field4} {g:Sym2Field3} {x:Vec3}
    (sm:∀i j,DifferentiableAt ℝ (fun y=>h y i j) (initialSlice x))
    (eq:∀ᶠ y in 𝓝 x,h (initialSlice y)=border (-1) 0 (g y)) (a:Fin 3) (i j:Fin 4) :
    DG h (initialSlice x) a.succ i j =
      border 0 0 (fun i j=>pderiv3 a (fun y=>g y i j) x) i j := by
  have e : ((fun z=>h z i j) ∘ initialSlice) =ᶠ[𝓝 x] (fun y=>border (-1) 0 (g y) i j) :=
    eq.mono fun y hy=>congrArg (fun B:Mat4=>B i j) hy
  change pderiv4 a.succ (fun z=>h z i j) (initialSlice x) = _
  rw [tangential_trace (sm i j) e a]
  refine Fin.cases ?_ (fun k=>?_) i <;> refine Fin.cases ?_ (fun l=>?_) j
  · simp [pderiv3,border,Matrix.of_apply]
  · simp [pderiv3,border,Matrix.of_apply]
  · simp [pderiv3,border,Matrix.of_apply]
  · rfl

def raisedK (g k:Sym2Field3) (x:Vec3) (a b:Fin 3) : ℝ :=
  ∑d,(g x)⁻¹ a d * k x b d

/-- The actual four-dimensional Levi-Civita symbols with spatial lower slots
give the intrinsic connection and second fundamental form. -/
theorem gaussian_christoffels {h:Sym2Field4} {g k:Sym2Field3} {x:Vec3}
    (pos:(g x).PosDef) (value:h (initialSlice x)=border (-1) 0 (g x))
    (time:∀i j,DG h (initialSlice x) 0 i j=velocityMatrix g k x i j)
    (space:∀(r:Fin 3)(i j:Fin 4),DG h (initialSlice x) r.succ i j=
      border 0 0 (fun i j=>pderiv3 r (fun y=>g y i j) x) i j) :
    (∀i j:Fin 3,christoffel4 h (initialSlice x) 0 i.succ j.succ = -k x i j) ∧
    (∀r i:Fin 3,christoffel4 h (initialSlice x) r.succ i.succ 0= -raisedK g k x r i) ∧
    (∀i:Fin 3,christoffel4 h (initialSlice x) 0 i.succ 0=0) ∧
    (∀r i j:Fin 3,christoffel4 h (initialSlice x) r.succ i.succ j.succ=christoffel3 g x r i j) := by
  let z:=initialSlice x
  have C (r i j:Fin 4):christoffel4 h z r i j =
      (1/2:ℝ)*∑d,border (-1) 0 (g x)⁻¹ r d*(DG h z i j d+DG h z j i d-DG h z d i j) := by
    change (1/2:ℝ)*∑d,(h z)⁻¹ r d*_=_
    simp only [z,value,gaussian_inverse pos,DG]
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    rw [C]
    simp only [z,split_time,Pi.zero_apply,zero_mul,
      sum_const_zero,add_zero,space,time,velocityMatrix,border,Matrix.of_apply,Fin.cases_zero,Fin.cases_succ]
    ring
  · intro r i
    rw [C]
    simp only [z,split_time,Pi.zero_apply,zero_mul,
      zero_add,space,time,velocityMatrix,border,Matrix.of_apply,Fin.cases_zero,Fin.cases_succ,sub_zero]
    unfold raisedK
    simp only [mul_sum,←sum_neg_distrib]
    exact sum_congr rfl fun a _=>by ring
  · intro i
    rw [C]
    simp only [z,split_time,Pi.zero_apply,zero_mul,
      sum_const_zero,add_zero,zero_add,space,time,velocityMatrix,border,Matrix.of_apply,Fin.cases_zero,Fin.cases_succ]
    ring
  · intro r i j
    rw [C]
    simp only [z,split_time,Pi.zero_apply,
      zero_mul,add_zero,zero_add,space,time,velocityMatrix,border,Matrix.of_apply,Fin.cases_zero,Fin.cases_succ,christoffel3]


/-- Local metric symmetry suffices for the native spatial torsion identity. -/
private theorem spatial_torsion {g:Sym2Field3} {D:Set Vec3} (oD:IsOpen D)
    (sym:∀y∈D,(g y).IsSymm) {x:Vec3} (hx:x∈D) (c i j:Fin 3) :
    christoffel3 g x c i j=christoffel3 g x c j i := by
  classical
  let G:Sym2Field3:=D.indicator g
  have eq : EqOn G g D := fun y hy=>Set.indicator_of_mem hy _
  have hs (y:Vec3) : (G y).IsSymm := by
    by_cases hy:y∈D
    · rw [eq hy];exact sym y hy
    · simp [G,hy]
  calc
    christoffel3 g x c i j=christoffel3 G x c i j := (christoffel3_eq_of_eqOn_open oD eq hx c i j).symm
    _=christoffel3 G x c j i := christoffel3_symm hs x c i j
    _=christoffel3 g x c j i := christoffel3_eq_of_eqOn_open oD eq hx c j i

/-- Gauss and Codazzi for the genuine ambient and spatial coordinate curvatures.
The tangential derivatives on the slice are identified via its embedding;
second normal metric derivatives do not enter either expression. -/
theorem gaussian_riemann_splits {h:Sym2Field4} {g k:Sym2Field3}
    {D:Set Vec3} (oD:IsOpen D) {O:Set Vec4} (oO:IsOpen O)
    (sm:∀i j,ContDiffOn ℝ ∞ (fun z=>h z i j) O) (det:∀z∈O,(h z).det≠0)
    (inc:∀y∈D,initialSlice y∈O) (pos:∀y∈D,(g y).PosDef)
    (val:∀y∈D,h (initialSlice y)=border (-1) 0 (g y))
    (vel:∀y∈D,∀i j,DG h (initialSlice y) 0 i j=velocityMatrix g k y i j)
    {x:Vec3} (hx:x∈D) :
    (∀r i a b:Fin 3,riemann4 h (initialSlice x) r.succ i.succ a.succ b.succ=
      riemannCurv3 g x r i a b+raisedK g k x r a*k x b i-raisedK g k x r b*k x a i) ∧
    (∀i a b:Fin 3,riemann4 h (initialSlice x) 0 i.succ a.succ b.succ =
      -pderiv3 a (fun y=>k y b i) x+pderiv3 b (fun y=>k y a i) x+
        ∑l:Fin 3,((-k x a l)*christoffel3 g x l b i-(-k x b l)*christoffel3 g x l a i)) := by
  have sym (y) (hy:y∈D) : (g y).IsSymm := by simpa using (pos y hy).isHermitian
  have C (y) (hy:y∈D) := gaussian_christoffels (pos y hy) (val y hy) (vel y hy)
    (gaussian_spatial_jet (fun i j=>((sm i j).contDiffAt (oO.mem_nhds (inc y hy))).differentiableAt (by simp))
      (Filter.mem_of_superset (oD.mem_nhds hy) (fun z hz=>val z hz)))
  have dC (r i j:Fin 4) : DifferentiableAt ℝ (fun z=>christoffel4 h z r i j) (initialSlice x) :=
    ((contDiffOn_christoffel4 oO sm det r i j).contDiffAt (oO.mem_nhds (inc x hx))).differentiableAt (by simp)
  have tang (r a b i:Fin 3) :
      pderiv4 a.succ (fun z=>christoffel4 h z r.succ b.succ i.succ) (initialSlice x)=
      pderiv3 a (fun y=>christoffel3 g y r i b) x :=
    tangential_trace (dC _ _ _) (Filter.mem_of_superset (oD.mem_nhds hx) (fun y hy=>
      ((C y hy).2.2.2 r b i).trans (spatial_torsion oD sym hy r b i))) a
  have normal (a b i:Fin 3) :
      pderiv4 a.succ (fun z=>christoffel4 h z 0 b.succ i.succ) (initialSlice x)=
      -pderiv3 a (fun y=>k y b i) x := by
    have hh:=tangential_trace (dC 0 b.succ i.succ)
      (F:=fun y=>-k y b i) (Filter.mem_of_superset (oD.mem_nhds hx) (fun y hy=>(C y hy).1 b i)) a
    simpa only [pderiv3,fderiv_fun_neg,_root_.neg_apply] using hh
  obtain ⟨normalC,shapeC,mixedC,spatialC⟩:=C x hx
  constructor
  · intro r i a b
    have e: (∑l:Fin 3,(christoffel3 g x r a l*christoffel3 g x l b i-
        christoffel3 g x r b l*christoffel3 g x l a i))=
        ∑l:Fin 3,(christoffel3 g x r a l*christoffel3 g x l i b-
          christoffel3 g x r b l*christoffel3 g x l i a) :=
      sum_congr rfl fun l _=>by rw [spatial_torsion oD sym hx l b i,spatial_torsion oD sym hx l a i]
    unfold riemann4 riemannCurv3
    rw [tang,tang,split_time]
    simp only [shapeC,normalC,spatialC]
    rw [e]
    ring
  · intro i a b
    unfold riemann4
    rw [normal,normal,split_time]
    simp only [mixedC,normalC,spatialC,zero_mul,sub_self,zero_add]
    ring


/-- Double contraction of Gauss gives the intrinsic Hamiltonian polynomial
in the established initial-data conventions. -/
theorem contracted_gauss {h:Sym2Field4} {g k:Sym2Field3} {x:Vec3}
    (sym:(k x).IsSymm)
    (gauss:∀r i a b:Fin 3,riemann4 h (initialSlice x) r.succ i.succ a.succ b.succ=
      riemannCurv3 g x r i a b+raisedK g k x r a*k x b i-raisedK g k x r b*k x a i) :
    (∑i:Fin 3,∑j:Fin 3,(g x)⁻¹ i j*(∑s:Fin 3,riemann4 h (initialSlice x) s.succ i.succ s.succ j.succ))=
      scalarCurvature3 g x+(covTrace3 g k x)^2-covNormSq3 g k x := by
  let T:Mat3:=(g x)⁻¹
  let K:Mat3:=k x
  let v:=covTrace3 g k x
  have vdef:(∑s:Fin 3,raisedK g k x s s)=v := rfl
  have tr:(∑i:Fin 3,∑j:Fin 3,T i j*(∑s:Fin 3,raisedK g k x s s*K j i))=v^2 := by
    simp_rw [←sum_mul,vdef]
    have e:v*(∑i:Fin 3,∑j:Fin 3,T i j*K i j)=v^2 := by change v*v=v^2; ring
    rw [←e]
    simp_rw [mul_sum]
    exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by
      have sy:K j i=K i j:=sym.apply i j
      rw [sy]; ring
  have nm:(∑i:Fin 3,∑j:Fin 3,T i j*(∑s:Fin 3,raisedK g k x s j*K s i))=covNormSq3 g k x := by
    change (∑i:Fin 3,∑j:Fin 3,T i j*(∑s:Fin 3,(∑d:Fin 3,T s d*K j d)*K s i))=
      ∑i:Fin 3,∑j:Fin 3,∑a:Fin 3,∑b:Fin 3,T i a*T j b*K i j*K a b
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    refine sum_congr rfl fun i _=>?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun s _=>sum_congr rfl fun j _=>sum_congr rfl fun d _=>by
      have sy:K s i=K i s:=sym.apply i s
      rw [sy];ring
  have one (i j:Fin 3) :
      (∑s:Fin 3,riemann4 h (initialSlice x) s.succ i.succ s.succ j.succ)=
      ricci3 g x i j+(∑s:Fin 3,raisedK g k x s s*K j i)-(∑s:Fin 3,raisedK g k x s j*K s i) := by
    simp_rw [gauss,Finset.sum_sub_distrib,Finset.sum_add_distrib,←ricci3_eq_sum_riemannCurv3]
    rfl
  change (∑i:Fin 3,∑j:Fin 3,T i j*(∑s:Fin 3,riemann4 h (initialSlice x) s.succ i.succ s.succ j.succ))=_
  simp_rw [one,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [tr,nm]
  rfl


/-- Covariant constancy of the inverse spatial metric in the native Cartesian
slots, derived from the derivative of the actual matrix inverse. -/
theorem inverse_spatial_derivative {g:Sym2Field3} {D:Set Vec3} (oD:IsOpen D)
    (pos:∀y∈D,(g y).PosDef) {x:Vec3} (hx:x∈D)
    (dg:∀a b,DifferentiableAt ℝ (fun y=> g y a b) x) (r a b:Fin 3) :
    pderiv3 r (fun y=>(g y)⁻¹ a b) x =
      -((∑l:Fin 3,christoffel3 g x a r l*(g x)⁻¹ l b)+
        ∑l:Fin 3,(g x)⁻¹ a l*christoffel3 g x b r l) := by
  let G:=g x
  let T:=G⁻¹
  let P:Mat3:=fun i j=>pderiv3 r (fun y=>g y i j) x
  let L:Mat3:=fun i j=>christoffel3 g x i r j
  let M:Mat3:=fun i j=>P j i+pderiv3 j (fun y=>g y r i) x-pderiv3 i (fun y=>g y r j) x
  have un:IsUnit G.det:=G.isUnit_iff_isUnit_det.mp (pos x hx).isUnit
  have Gs:G.IsSymm:=by simpa using (pos x hx).isHermitian
  have Psg(i j:Fin 3):P i j=P j i := pderiv3_eq_of_eventuallyEq
    (Filter.mem_of_superset (oD.mem_nhds hx) (fun y hy=>((pos y hy).isHermitian.isSymm).apply j i)) r
  have Lrep:L=(1/2:ℝ) • (T*M) := by ext i j;rfl
  have lp:G*L=(1/2:ℝ) • M := by
    rw [Lrep,Matrix.mul_smul,←Matrix.mul_assoc,G.mul_nonsing_inv un,one_mul]
  have rp:Lᵀ*G=(1/2:ℝ) • Mᵀ := by
    simpa only [Matrix.transpose_mul,Gs.eq,Matrix.transpose_smul] using congrArg Matrix.transpose lp
  have compat:P=G*L+Lᵀ*G := by
    rw [lp,rp]
    ext i j
    change P i j=(1/2:ℝ)*(P j i+_ -_)+(1/2:ℝ)*(P i j+_ -_)
    rw [Psg j i]
    ring
  have tp:T*P*T=L*T+T*Lᵀ := by
    rw [compat,mul_add,add_mul]
    calc
      T*(G*L)*T+T*(Lᵀ*G)*T=((T*G)*L)*T+(T*Lᵀ)*(G*T) := by simp only [Matrix.mul_assoc]
      _=L*T+T*Lᵀ := by simp only [T,G.nonsing_inv_mul un,G.mul_nonsing_inv un,one_mul,mul_one]
  have d : pderiv3 r (fun y=>(g y)⁻¹ a b) x= -(T*P*T) a b := by
    rw [pderiv3_matrix_inv_entry3 un dg]
    change -(∑i:Fin 3,∑j:Fin 3,T a i*P i j*T j b)= -(∑j:Fin 3,(∑i:Fin 3,T a i*P i j)*T j b)
    simp_rw [sum_mul]
    rw [Finset.sum_comm]
  rw [d,tp]
  rfl

/-- Contracting the Codazzi components gives the gradient of the intrinsic
trace minus the native covariant divergence. -/
theorem contracted_codazzi {h:Sym2Field4} {g k:Sym2Field3} {D:Set Vec3} (oD:IsOpen D)
    (pos:∀y∈D,(g y).PosDef) (sym:∀y∈D,(k y).IsSymm) {x:Vec3} (hx:x∈D)
    (dg:∀a b,DifferentiableAt ℝ (fun y=>g y a b) x)
    (dk:∀a b,DifferentiableAt ℝ (fun y=>k y a b) x)
    (cod:∀i a b:Fin 3,riemann4 h (initialSlice x) 0 i.succ a.succ b.succ =
      -pderiv3 a (fun y=>k y b i) x+pderiv3 b (fun y=>k y a i) x+
        ∑l:Fin 3,((-k x a l)*christoffel3 g x l b i-(-k x b l)*christoffel3 g x l a i))
    (r:Fin 3) :
    (∑i:Fin 3,∑j:Fin 3,(g x)⁻¹ i j*riemann4 h (initialSlice x) 0 j.succ i.succ r.succ)=
      pderiv3 r (covTrace3 g k) x-covDiv3 g k x r := by
  have un: IsUnit (g x).det := (g x).isUnit_iff_isUnit_det.mp (pos x hx).isUnit
  have Gs:(g x).IsSymm:=(pos x hx).isHermitian.isSymm
  have dki(a b:Fin 3):DifferentiableAt ℝ (fun y=>(g y)⁻¹ a b) x :=
    differentiableAt_matrix_inv_entry3 dg un a b
  have tr: pderiv3 r (covTrace3 g k) x=
      ∑a:Fin 3,∑b:Fin 3,(
        -((∑l:Fin 3,christoffel3 g x a r l*(g x)⁻¹ l b)+
            ∑l:Fin 3,(g x)⁻¹ a l*christoffel3 g x b r l)*k x a b+
        (g x)⁻¹ a b*pderiv3 r (fun y=>k y a b) x) := by
    unfold covTrace3
    rw [pderiv3_sum univ (fun a _=>DifferentiableAt.fun_sum fun b _=>(dki a b).fun_mul (dk a b)) r]
    refine sum_congr rfl fun a _=>?_
    rw [pderiv3_sum univ (fun b _=>(dki a b).fun_mul (dk a b)) r]
    refine sum_congr rfl fun b _=>?_
    rw [pderiv3_mul (dki a b) (dk a b) r,inverse_spatial_derivative oD pos hx dg]
  have sk(a b:Fin 3):k x a b=k x b a:=(sym x hx).apply b a
  have st(a b:Fin 3):(g x)⁻¹ a b=(g x)⁻¹ b a:=Gs.inv.apply b a
  have sd(a b c:Fin 3):pderiv3 a (fun y=>k y b c) x=pderiv3 a (fun y=>k y c b) x :=
    pderiv3_eq_of_eventuallyEq (Filter.mem_of_superset (oD.mem_nhds hx) (fun y hy=>(sym y hy).apply c b)) a
  have sc(c a b:Fin 3):christoffel3 g x c a b=christoffel3 g x c b a :=
    spatial_torsion oD (fun y hy=>(pos y hy).isHermitian.isSymm) hx c a b
  simp only [tr,cod,covDiv3,Fin.sum_univ_three]
  simp only [sd,sk,st,sc]
  ring

end TruthMines.VacuumTrappedSurfaces.GaussianData
