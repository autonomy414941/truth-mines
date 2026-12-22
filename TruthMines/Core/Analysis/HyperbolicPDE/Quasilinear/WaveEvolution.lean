module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.FramedReduction
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.PhysicalConsistency
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.LocalCoefficients
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.CStarAlgebra.Matrix
/-! # Independent symmetric evolution of a genuine quasilinear wave field

On the actual Euclidean spacetime chart the position, velocity and the three
coframe derivatives form one finite-dimensional symmetric transport problem.
We prove regularity of its coefficients including the derivative of the variable
coframe, reconstruct all original first derivatives, propagate compatibility on
a genuine two-sided cylinder, and recover the second-order nondivergence law.
The input field for the reconstruction need not have compatible spatial
derivatives away from the initial surface: compatibility is proved by evolution.

This is the coordinate reduction used in applying the local Cauchy theorem of
Hughes, Kato, and Marsden to a common second-order principal symbol.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Function Set Filter Finset
open scoped Matrix Matrix.Norms.Operator ContDiff Topology
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
namespace WaveEvolution
local notation "ST" => EuclideanSpace ℝ (Fin 4)
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "V" => EuclideanSpace ℝ
abbrev StateIndex (m:ℕ) := Option (Option (Fin 3)) × Fin m
/-- The ordinary time--space Cartesian splitting of the same Euclidean
spacetime chart used by the second-order equation. -/
def splitChart : ST ≃L[ℝ] ℝ × X :=
  let e := (LinearEquiv.piCongrLeft ℝ (fun _ : Option (Fin 3) => ℝ) (finSuccEquiv 3)).trans
    (LinearEquiv.piOptionEquivProd ℝ)
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 4=>ℝ)).trans e.toContinuousLinearEquiv).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 3=>ℝ)).symm)

@[simp] theorem split_time (x:ST) : (splitChart x).1=x 0 := by
  change x ((finSuccEquiv 3).symm none)=x 0
  rw [finSuccEquiv_symm_none]

@[simp] theorem split_space (x:ST) (j:Fin 3) : (splitChart x).2 j=x j.succ := by
  change x ((finSuccEquiv 3).symm (some j))=x j.succ
  rw [finSuccEquiv_symm_some]

@[simp] theorem split_initial (x:X) : splitChart (initialSlice x)=((0:ℝ),x) := by
  apply Prod.ext
  · rw [split_time];rfl
  · ext i; rw [split_space];rfl

@[simp] theorem split_time_axis :
    splitChart (EuclideanSpace.single (0:Fin 4) (1:ℝ)) = ((1:ℝ),(0:X)) := by
  apply Prod.ext
  · simp
  · ext i
    simp

@[simp] theorem split_spatial_axis (j:Fin 3) :
    splitChart (EuclideanSpace.single j.succ (1:ℝ)) = ((0:ℝ),EuclideanSpace.single j (1:ℝ)) := by
  apply Prod.ext
  · simp
  · ext i
    simp [PiLp.single_apply]

/-- Physical field, velocity, and three independent coframe derivatives share
one Euclidean state. Reading any of its five fields is a genuine linear map. -/
def readSlot {m:ℕ} (a:Option (Option (Fin 3))) : EuclideanSpace ℝ (StateIndex m) →L[ℝ] V (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin m=>ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i=>EuclideanSpace.proj (a,i)))

@[simp] theorem readSlot_apply {m:ℕ} (a:Option (Option (Fin 3))) (v:EuclideanSpace ℝ (StateIndex m)) (i:Fin m) :
    readSlot a v i=v (a,i) := rfl

/-- Block-copy of the *same* four-component symmetric flux for each physical
field component, and zero derivative in the position row. -/
def packedMatrix {m:ℕ} (M:Matrix (Option (Fin 3)) (Option (Fin 3)) ℝ) :
    Matrix (StateIndex m) (StateIndex m) ℝ := Matrix.of fun i j=>
  match i.1,j.1 with
  | some a,some b => if i.2=j.2 then M a b else 0
  | _,_ => 0

theorem packedMatrix_symmetric {m:ℕ} {M:Matrix (Option (Fin 3)) (Option (Fin 3)) ℝ} (s:M.IsSymm) :
    (packedMatrix (m:=m) M).IsSymm := by
  apply Matrix.IsSymm.ext
  rintro ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b <;> simp [packedMatrix,eq_comm,s.apply]

theorem packedMatrix_zeroRow {m:ℕ} (M:Matrix (Option (Fin 3)) (Option (Fin 3)) ℝ)
    (v:StateIndex m→ℝ) (i:Fin m) : (packedMatrix M *ᵥ v) (none,i)=0 := by
  simp [Matrix.mulVec,dotProduct,packedMatrix]

theorem packedMatrix_fluxRow {m:ℕ} (M:Matrix (Option (Fin 3)) (Option (Fin 3)) ℝ)
    (v:StateIndex m→ℝ) (i:Fin m) (a:Option (Fin 3)) :
    (packedMatrix M *ᵥ v) (some a,i)=(M *ᵥ fun d=>v (some d,i)) a := by
  classical
  simp [Matrix.mulVec,dotProduct,packedMatrix,Fintype.sum_prod_type,Fintype.sum_option,ite_mul]

def packedFlux {m:ℕ} (M:Matrix (Option (Fin 3)) (Option (Fin 3)) ℝ) :
    EuclideanSpace ℝ (StateIndex m) →L[ℝ] EuclideanSpace ℝ (StateIndex m) := Matrix.toEuclideanCLM (n:=StateIndex m) (𝕜:=ℝ) (packedMatrix M)

theorem packedFlux_symmetric {m:ℕ} {M:Matrix (Option (Fin 3)) (Option (Fin 3)) ℝ} (s:M.IsSymm) :
    (packedFlux (m:=m) M).toLinearMap.IsSymmetric := by
  change (packedMatrix (m:=m) M).toEuclideanLin.IsSymmetric
  exact Matrix.isSymmetric_toEuclideanLin_iff.2 (Matrix.isHermitian_iff_isSymm.2 (packedMatrix_symmetric s))

/-- The time derivative in the spacetime chart is the ordinary time derivative
in the evolution coordinates, for every differentiable physical field. -/
theorem chartJet_time {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f:(ℝ×X)→H) (x:ST) (d:DifferentiableAt ℝ f (splitChart x)) :
    chartJet (f ∘ splitChart) x 0 = deriv (fun t=>f (t,(splitChart x).2)) (splitChart x).1 := by
  let s:=splitChart x
  have ds:=d.hasFDerivAt.comp x splitChart.hasFDerivAt
  have line:HasDerivAt (fun t:ℝ=>(t,s.2)) ((1:ℝ),(0:X)) s.1 :=
    (hasDerivAt_id s.1).prodMk (hasDerivAt_const s.1 s.2)
  have dt:=d.hasFDerivAt.comp_hasDerivAt s.1 line
  unfold chartJet
  rw [ds.fderiv]
  change fderiv ℝ f s (splitChart (EuclideanSpace.single (0:Fin 4) (1:ℝ))) = _
  rw [split_time_axis]
  exact dt.deriv.symm

theorem chartJet_space {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f:(ℝ×X)→H) (x:ST) (d:DifferentiableAt ℝ f (splitChart x)) (j:Fin 3) :
    chartJet (f ∘ splitChart) x j.succ =
      fderiv ℝ (fun y=>f ((splitChart x).1,y)) (splitChart x).2 (EuclideanSpace.single j (1:ℝ)) := by
  let s:=splitChart x
  have ds:=d.hasFDerivAt.comp x splitChart.hasFDerivAt
  have line := hasFDerivAt_prodMk_right (𝕜:=ℝ) s.1 s.2
  have dt := d.hasFDerivAt.comp s.2 line
  unfold chartJet
  rw [ds.fderiv]
  change fderiv ℝ f s (splitChart (EuclideanSpace.single j.succ (1:ℝ))) = _
  rw [split_spatial_axis]
  exact congrArg (fun L : X →L[ℝ] H=>L (EuclideanSpace.single j (1:ℝ))) dt.fderiv.symm

def chartPhase {m:ℕ} (p:((ℝ×X)×EuclideanSpace ℝ (StateIndex m))) : ST × V (Fin m) :=
  (splitChart.symm p.1,readSlot none p.2)

def stateJet {m:ℕ} (D:SpatialFrame.Mat 3) (v:EuclideanSpace ℝ (StateIndex m)) : Fin 4→V (Fin m) :=
  Fin.cases (readSlot (some none) v) (fun k=>WithLp.toLp 2 (fun c=>(D *ᵥ fun i=>v (some (some i),c)) k))

def flux {m:ℕ} (A:Principal m) (K:ST × V (Fin m)→SpatialFrame.Mat 3)
    (j:Fin 3) (p:((ℝ×X)×EuclideanSpace ℝ (StateIndex m))) :=
  packedFlux (m:=m) (principalFlux (shiftSpeed (A (chartPhase p))) (K (chartPhase p)) j)

/-- Every term is evaluated on the independent packed state itself; in
particular the coframe derivative uses the recovered jet, not any hidden
differentiation of the unknown. -/
def forcing {m:ℕ} (A:Principal m) (F:Source m) (K D:ST × V (Fin m)→SpatialFrame.Mat 3)
    (p:((ℝ×X)×EuclideanSpace ℝ (StateIndex m))) : EuclideanSpace ℝ (StateIndex m) :=
  let q:=chartPhase p
  let J:=stateJet (D q) p.2
  WithLp.toLp 2 (fun i=>match i.1 with
    | none => (readSlot (some none) p.2) i.2
    | some a => framedSource (A q) (K q) (phaseCoframeJet K q.1 q.2 J)
      (D q *ᵥ fun d=>p.2 (some (some d),i.2)) ((F (q.1,q.2,J)) i.2) a)

theorem flux_isSymmetric {m:ℕ} (A:Principal m) (K:ST × V (Fin m)→SpatialFrame.Mat 3)
    (j:Fin 3) (p:((ℝ×X)×EuclideanSpace ℝ (StateIndex m))) : (flux A K j p).toLinearMap.IsSymmetric :=
  packedFlux_symmetric (principalFlux_symmetric _ _ _)

theorem coordinate_jet {κ:Type*} [Fintype κ] (h:ST→V κ) {x:ST}
    (dh:DifferentiableAt ℝ h x) (a:Fin 4) (c:κ) :
    chartJet (fun y=>h y c) x a=(chartJet h x a) c := by
  let L:V κ→L[ℝ]ℝ := EuclideanSpace.proj c
  change fderiv ℝ (L ∘ h) x (EuclideanSpace.single a 1)=_
  rw [(L.hasFDerivAt.comp x dh.hasFDerivAt).fderiv]
  rfl

private theorem slot_jet {m:ℕ} (a : Option (Option (Fin 3))) (h:ST→EuclideanSpace ℝ (StateIndex m)) {x:ST}
    (dh:DifferentiableAt ℝ h x) (i:Fin 4) :
    chartJet (fun y=>readSlot a (h y)) x i = readSlot a (chartJet h x i) := by
  change fderiv ℝ (readSlot a ∘ h) x (EuclideanSpace.single i 1)=_
  rw [((readSlot a).hasFDerivAt.comp x dh.hasFDerivAt).fderiv]
  rfl

private theorem flux_position {m:ℕ} (A:Principal m) (K:ST × V (Fin m)→SpatialFrame.Mat 3)
    (d:Fin 3) (p:((ℝ×X)×EuclideanSpace ℝ (StateIndex m))) (v:EuclideanSpace ℝ (StateIndex m)) (c:Fin m) :
    (flux A K d p v) (none,c)=0 := packedMatrix_zeroRow _ _ _

private theorem flux_framed {m:ℕ} (A:Principal m) (K:ST × V (Fin m)→SpatialFrame.Mat 3)
    (d:Fin 3) (p:((ℝ×X)×EuclideanSpace ℝ (StateIndex m))) (v:EuclideanSpace ℝ (StateIndex m)) (c:Fin m) (a:Option (Fin 3)) :
    (flux A K d p v) (some a,c)=
      (principalFlux (shiftSpeed (A (chartPhase p))) (K (chartPhase p)) d *ᵥ fun e=>v (some e,c)) a :=
  packedMatrix_fluxRow _ _ _ _

/-- Coordinate equation of the independent packed field, with an ordinary
algebraic flux and the actual five component groups. -/
def packedAt {m:ℕ} (A:Principal m) (F:Source m) (K D:ST × V (Fin m)→SpatialFrame.Mat 3)
    (h:ST→EuclideanSpace ℝ (StateIndex m)) (x:ST) : Prop :=
  let p := (splitChart x,h x)
  chartJet h x 0 = (∑ j,flux A K j p (chartJet h x j.succ)) + forcing A F K D p

theorem packedAt_iff_firstOrder {m:ℕ} (A:Principal m) (F:Source m) (K D:ST × V (Fin m)→SpatialFrame.Mat 3)
    (h:ST→EuclideanSpace ℝ (StateIndex m)) (x:ST) (dh:DifferentiableAt ℝ h x) :
    packedAt A F K D h x ↔ FirstOrderWaveAt A F K D (fun y=>readSlot none (h y))
      (fun a y=>readSlot (some a) (h y)) x := by
  classical
  let p := (splitChart x,h x)
  let q := (x,readSlot none (h x))
  let J := stateJet (D q) (h x)
  let P := fun a y=>readSlot (some a) (h y)
  have phase : chartPhase p = q := Prod.ext (splitChart.symm_apply_apply x) rfl
  have recovery : recoveredJet (D q) P x = J := rfl
  let rhs:= (∑ j,flux A K j p (chartJet h x j.succ)) + forcing A F K D p
  have row (i:StateIndex m) : rhs i = (∑ j,flux A K j p (chartJet h x j.succ) i) + forcing A F K D p i := by
    let l : EuclideanSpace ℝ (StateIndex m)→L[ℝ]ℝ:=EuclideanSpace.proj i
    change l (_+_) = _ + _
    rw [map_add,map_sum];rfl
  have pos (c:Fin m) : rhs (none,c)=P none x c := by simp only [row,flux_position,sum_const_zero,zero_add];rfl
  have grd (a:Option (Fin 3)) (c:Fin m) : rhs (some a,c)=
      firstOrderRate (A q) (K q) (D q) (phaseCoframeJet K x q.2 J) ((F (x,q.2,J)) c)
        (fun d y=>P d y c) x a := by
    simp only [row,flux_framed,phase,firstOrderRate]
    congr 1
    · apply sum_congr rfl
      intro j _
      congr 2
      funext e
      exact (coordinate_jet h dh j.succ (some e,c)).symm
    · simp only [forcing,phase];rfl
  change chartJet h x 0 = rhs ↔ (chartJet (fun y=>readSlot none (h y)) x 0=P none x ∧ _)
  rw [slot_jet none h dh]
  constructor
  · intro eq
    refine ⟨?_,fun c a=>?_⟩
    · ext c
      exact (congrArg (fun v:EuclideanSpace ℝ (StateIndex m)=>v (none,c)) eq).trans (pos c)
    · change chartJet (fun y=>h y (some a,c)) x 0=_
      rw [coordinate_jet h dh,recovery]
      exact (congrArg (fun v:EuclideanSpace ℝ (StateIndex m)=>v (some a,c)) eq).trans (grd a c)
  · rintro ⟨time,framed⟩
    ext ⟨i,c⟩
    cases i with
    | none => exact (congrArg (fun v:V (Fin m)=>v c) time).trans (pos c).symm
    | some a =>
      have hc := framed c a
      change chartJet (fun y=>h y (some a,c)) x 0=_ at hc
      rw [coordinate_jet h dh,recovery] at hc
      exact hc.trans (grd a c).symm

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem smoothPackedOp {m : ℕ} {Ω : Set Y} {M : Y → Matrix (Option (Fin 3)) (Option (Fin 3)) ℝ}
    (s : ∀ a b,ContDiffOn ℝ ∞ (fun y=>M y a b) Ω) : ContDiffOn ℝ ∞ (fun y=>packedFlux (m:=m) (M y)) Ω := by
  let M₁ := Matrix (StateIndex m) (StateIndex m) ℝ
  let make : (StateIndex m→StateIndex m→ℝ) →L[ℝ] M₁ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  let act : M₁→L[ℝ](EuclideanSpace ℝ (StateIndex m) →L[ℝ] EuclideanSpace ℝ (StateIndex m)) :=
    (Matrix.toEuclideanCLM (n:=StateIndex m) (𝕜:=ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  have h (i j:StateIndex m) : ContDiffOn ℝ ∞ (fun y=>packedMatrix (M y) i j) Ω := by
    rcases i with ⟨a,c⟩; rcases j with ⟨d,e⟩
    cases a with
    | none => exact contDiffOn_const
    | some a =>
      cases d with
      | none => exact contDiffOn_const
      | some d =>
        by_cases h:c=e
        · simpa only [packedMatrix,Matrix.of_apply,ite_eq_left h] using s a d
        · simpa only [packedMatrix,Matrix.of_apply,ite_eq_right h] using (contDiffOn_const (c:=(0:ℝ)) : ContDiffOn ℝ ∞ _ Ω)
  exact act.contDiff.comp_contDiffOn (make.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun i=>contDiffOn_pi.2 (h i)))

theorem chartPhase_smooth {m:ℕ} : ContDiff ℝ ∞ (chartPhase (m:=m)) :=
  (splitChart.symm.contDiff.comp contDiff_fst).prodMk ((readSlot (m:=m) none).contDiff.comp contDiff_snd)

/-- On the true hyperbolic phase chart, all packed fluxes and the full forcing
(including the derivatives of the variable coframe) are smooth in the physical
state. No spatial derivative of the evolving packed unknown occurs in the source. -/
theorem smooth_coefficients {m:ℕ} (A:Principal m) (F:Source m) (K D:ST × V (Fin m)→SpatialFrame.Mat 3)
    {U:Set (ST × V (Fin m))} (oU:IsOpen U) (sA:∀i j,ContDiffOn ℝ ∞ (fun q=>A q i j) U)
    (sF:ContDiffOn ℝ ∞ F {z| (z.1,z.2.1)∈U}) (sK:ContDiffOn ℝ ∞ K U)
    (sD:ContDiffOn ℝ ∞ D U) (n0:∀q∈U,A q 0 0≠0) :
    (∀j,ContDiffOn ℝ ∞ (flux A K j) (chartPhase ⁻¹' U)) ∧
    ContDiffOn ℝ ∞ (forcing A F K D) (chartPhase ⁻¹' U) := by
  let Z := ((ℝ×X)×EuclideanSpace ℝ (StateIndex m))
  let Ω : Set Z := chartPhase ⁻¹' U
  let maps : MapsTo (chartPhase (m:=m)) Ω U := fun _ h=>h
  have sq := (chartPhase_smooth (m:=m)).contDiffOn (s:=Ω)
  have a (i j : Fin 4) : ContDiffOn ℝ ∞ (fun p : Z=>A (chartPhase p) i j) Ω := (sA i j).comp sq maps
  let entry := fun i k : Fin 3=>(Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap
  have ke (i k:Fin 3) : ContDiffOn ℝ ∞ (fun q=>K q i k) U := (entry i k).contDiff.comp_contDiffOn sK
  have k (i j:Fin 3) : ContDiffOn ℝ ∞ (fun p:Z=>K (chartPhase p) i j) Ω := (ke i j).comp sq maps
  have d (i j:Fin 3) : ContDiffOn ℝ ∞ (fun p:Z=>D (chartPhase p) i j) Ω :=
    ((entry i j).contDiff.comp_contDiffOn sD).comp sq maps
  have slot (a:Option (Option (Fin 3))) (c:Fin m) : ContDiffOn ℝ ∞ (fun p:Z=>p.2 (a,c)) Ω :=
    (EuclideanSpace.proj (𝕜:=ℝ) (a,c)).contDiff.comp_contDiffOn contDiffOn_snd
  have z (i:Fin 3) (c:Fin m) :
      ContDiffOn ℝ ∞ (fun p:Z=>(D (chartPhase p) *ᵥ (fun h=>p.2 (some (some h),c))) i) Ω :=
    by
      change ContDiffOn ℝ ∞ (fun p:Z=>∑ l:Fin 3,D (chartPhase p) i l * p.2 (some (some l),c)) Ω
      exact ContDiffOn.sum (fun l _=>(d i l).mul (slot (some (some l)) c))
  have jreg (i:Fin 4) : ContDiffOn ℝ ∞ (fun p:Z=>stateJet (D (chartPhase p)) p.2 i) Ω := by
    induction i using Fin.cases with
    | zero => exact (readSlot (m:=m) (some none)).contDiff.comp_contDiffOn contDiffOn_snd
    | succ i => exact (contDiffOn_piLp 2).2 (z i)
  have dK (a:Fin 4) (i j:Fin 3) : ContDiffOn ℝ ∞ (fun p:Z=>
      phaseCoframeJet K (chartPhase p).1 (chartPhase p).2 (stateJet (D (chartPhase p)) p.2) a i j) Ω := by
    have deriv : ContDiffOn ℝ ∞ (fderiv ℝ (fun q=>K q i j)) U := fun q h=>
      (((ke i j).contDiffAt (oU.mem_nhds h)).fderiv_right (by simp)).contDiffWithinAt
    exact (deriv.comp sq maps).clm_apply (contDiffOn_const.prodMk (jreg a))
  have src : ContDiffOn ℝ ∞ (fun p:Z=>F ((chartPhase p).1,(chartPhase p).2,stateJet (D (chartPhase p)) p.2)) Ω :=
    sF.comp (sq.fst.prodMk (sq.snd.prodMk (contDiffOn_pi.2 jreg))) (fun _ h=>h)
  have srcC (c:Fin m) : ContDiffOn ℝ ∞ (fun p:Z=>(F ((chartPhase p).1,(chartPhase p).2,stateJet (D (chartPhase p)) p.2)) c) Ω :=
    (EuclideanSpace.proj (𝕜:=ℝ) c).contDiff.comp_contDiffOn src
  have correction (s:Fin 4) (i:Fin 3) (c:Fin m) : ContDiffOn ℝ ∞ (fun p:Z=>
      (phaseCoframeJet K (chartPhase p).1 (chartPhase p).2 (stateJet (D (chartPhase p)) p.2) s *ᵥ
      (D (chartPhase p) *ᵥ fun l=>p.2 (some (some l),c))) i) Ω :=
    by
      change ContDiffOn ℝ ∞ (fun p:Z=>∑j:Fin 3,phaseCoframeJet K (chartPhase p).1
        (chartPhase p).2 (stateJet (D (chartPhase p)) p.2) s i j *
        (D (chartPhase p) *ᵥ fun l=>p.2 (some (some l),c)) j) Ω
      exact ContDiffOn.sum (fun j _=>(dK s i j).mul (z j c))
  constructor
  · intro j
    apply smoothPackedOp
    intro r s
    cases r with
    | none =>
      cases s with
      | none =>
        change ContDiffOn ℝ ∞ (fun p:Z=>2*A (chartPhase p) 0 j.succ / (-A (chartPhase p) 0 0)) Ω
        exact (contDiffOn_const.mul (a 0 j.succ)).div (a 0 0).neg (fun p hp=>neg_ne_zero.mpr (n0 _ (maps hp)))
      | some e => exact k e j
    | some e =>
      cases s with
      | none => exact k e j
      | some _ => exact contDiffOn_const
  · apply (contDiffOn_piLp 2).2
    rintro ⟨r,c⟩
    cases r with
    | none => exact slot (some none) c
    | some a' =>
      cases a' with
      | none =>
        exact ((srcC c).div (a 0 0) (fun p hp=>n0 _ (maps hp))).sub
          (ContDiffOn.sum fun j _=>ContDiffOn.sum (fun i _=>(k i j).mul (correction j.succ i c)))
      | some i => exact correction 0 i c

/-- The unregularized pointwise physical evolution is equivalent to the
coordinate first-order system, with the same independent spatial derivatives. -/
theorem packedAt_iff_evolution {m:ℕ} (A:Principal m) (F:Source m)
    (K D:ST × V (Fin m)→SpatialFrame.Mat 3) (H:(ℝ×X)→EuclideanSpace ℝ (StateIndex m))
    (x:ST) (dh:DifferentiableAt ℝ H (splitChart x)) :
    packedAt A F K D (H ∘ splitChart) x ↔
    HasDerivAt (fun t=>H (t,(splitChart x).2))
      (physicalTransport (EuclideanSpace.basisFun (Fin 3) ℝ) (flux A K) (forcing A F K D)
        (splitChart x).1 (fun y=>H ((splitChart x).1,y)) (splitChart x).2) (splitChart x).1 := by
  let s:=splitChart x
  let b:=EuclideanSpace.basisFun (Fin 3) ℝ
  let R:=physicalTransport b (flux A K) (forcing A F K D) s.1 (fun y=>H (s.1,y)) s.2
  have sp (j:Fin 3) : chartJet (H ∘ splitChart) x j.succ = fderiv ℝ (fun y=>H (s.1,y)) s.2 (b j) := by
    simpa only [b,s,EuclideanSpace.basisFun_apply] using chartJet_space H x dh j
  have eqr : (∑j,flux A K j (s,H s) (chartJet (H ∘ splitChart) x j.succ)) +
      forcing A F K D (s,H s) = R := by
    simp only [sp]; rfl
  have line : HasDerivAt (fun t:ℝ=>(t,s.2)) ((1:ℝ),(0:X)) s.1 :=
    (hasDerivAt_id s.1).prodMk (hasDerivAt_const s.1 s.2)
  have td : DifferentiableAt ℝ (fun t=>H (t,s.2)) s.1 := (dh.hasFDerivAt.comp_hasDerivAt _ line).differentiableAt
  change chartJet (H ∘ splitChart) x 0 = (∑ j,flux A K j (s,H s) (chartJet (H ∘ splitChart) x j.succ)) +
    forcing A F K D (s,H s) ↔ HasDerivAt (fun t=>H (t,s.2)) R s.1
  rw [chartJet_time H x dh,eqr]
  exact ⟨fun e=>e ▸ td.hasDerivAt,fun d=>d.deriv⟩

def sliceEmbedding : X →L[ℝ] ST := splitChart.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ X)

theorem sliceEmbedding_eq (y:X) : sliceEmbedding y=initialSlice y :=
  splitChart.injective ((splitChart.apply_symm_apply ((0:ℝ),y)).trans (split_initial y).symm)

theorem initialSlice_smooth : ContDiff ℝ ∞ initialSlice := by
  rw [←show (⇑sliceEmbedding : X→ST)=initialSlice from funext sliceEmbedding_eq]
  exact sliceEmbedding.contDiff

@[simp] theorem split_translate_initial (y:X) (t:ℝ):
    splitChart (initialSlice y + t • EuclideanSpace.single (0:Fin 4) (1:ℝ)) = (t,y) := by
  rw [map_add,map_smul,split_initial,split_time_axis]
  ext <;> simp

/-- Arbitrary local displacement and velocity are sent to actual compatible
framed Cauchy data; the coordinate gradients really differentiate the input. -/
def datum {m:ℕ} (K:ST × V (Fin m)→SpatialFrame.Mat 3) (u₀ u₁:X→V (Fin m)) (x:X) :
    EuclideanSpace ℝ (StateIndex m) :=
  WithLp.toLp 2 (fun i=>match i.1 with
    | none => u₀ x i.2
    | some none => u₁ x i.2
    | some (some j) => ∑k:Fin 3,K (initialSlice x,u₀ x) j k *
      fderiv ℝ (fun y=>u₀ y i.2) x (EuclideanSpace.single k (1:ℝ)))

@[simp] theorem datum_value {m:ℕ} (K:ST × V (Fin m)→SpatialFrame.Mat 3) (u₀ u₁:X→V (Fin m)) (x:X) :
    readSlot none (datum K u₀ u₁ x) = u₀ x := rfl

@[simp] theorem datum_velocity {m:ℕ} (K:ST × V (Fin m)→SpatialFrame.Mat 3) (u₀ u₁:X→V (Fin m)) (x:X) :
    readSlot (some none) (datum K u₀ u₁ x) = u₁ x := rfl

theorem datum_smooth {m:ℕ} (K:ST × V (Fin m)→SpatialFrame.Mat 3) (u₀ u₁:X→V (Fin m))
    {Ω:Set X} (oΩ:IsOpen Ω) (s₀:ContDiffOn ℝ ∞ u₀ Ω) (s₁:ContDiffOn ℝ ∞ u₁ Ω)
    {U:Set (ST × V (Fin m))} (sk:ContDiffOn ℝ ∞ K U) (inside:∀x∈Ω,(initialSlice x,u₀ x)∈U):
    ContDiffOn ℝ ∞ (datum K u₀ u₁) Ω := by
  have frame := sk.comp (initialSlice_smooth.contDiffOn.prodMk s₀) inside
  apply (contDiffOn_piLp 2).2
  rintro ⟨a,c⟩
  cases a with
  | none => exact (EuclideanSpace.proj c : V (Fin m)→L[ℝ]ℝ).contDiff.comp_contDiffOn s₀
  | some a =>
    cases a with
    | none => exact (EuclideanSpace.proj c : V (Fin m)→L[ℝ]ℝ).contDiff.comp_contDiffOn s₁
    | some i =>
      have co := (EuclideanSpace.proj c : V (Fin m)→L[ℝ]ℝ).contDiff.comp_contDiffOn s₀
      have grad : ContDiffOn ℝ ∞ (fderiv ℝ (fun y=>u₀ y c)) Ω := fun x h=>
        ((co.contDiffAt (oΩ.mem_nhds h)).fderiv_right (by simp)).contDiffWithinAt
      change ContDiffOn ℝ ∞ (fun x=>∑k:Fin 3,K (initialSlice x,u₀ x) i k *
        fderiv ℝ (fun y=>u₀ y c) x (EuclideanSpace.single k (1:ℝ))) Ω
      apply ContDiffOn.sum
      intro k _
      let l:= (Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap
      exact (l.contDiff.comp_contDiffOn frame).mul (grad.clm_apply contDiffOn_const)

/-- Reading a coordinate derivative on the actual initial chart gives exactly
the physical slice derivative. -/
theorem initial_spatial_jet {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (u:ST→H) (x:X) (hu:DifferentiableAt ℝ u (initialSlice x)) (k:Fin 3) :
    chartJet u (initialSlice x) k.succ =
    fderiv ℝ (u ∘ initialSlice) x (EuclideanSpace.single k (1:ℝ)) := by
  have e : (initialSlice:X→ST) = sliceEmbedding := funext (fun y=>(sliceEmbedding_eq y).symm)
  have du:DifferentiableAt ℝ u (sliceEmbedding x) := sliceEmbedding_eq x ▸ hu
  have dt:=du.hasFDerivAt.comp x sliceEmbedding.hasFDerivAt
  have axis:sliceEmbedding (EuclideanSpace.single k (1:ℝ))=EuclideanSpace.single k.succ (1:ℝ) :=
    splitChart.injective ((splitChart.apply_symm_apply ((0:ℝ),EuclideanSpace.single k (1:ℝ))).trans (split_spatial_axis k).symm)
  rw [e,dt.fderiv]
  change fderiv ℝ u (sliceEmbedding x) (EuclideanSpace.single k.succ (1:ℝ)) =
    fderiv ℝ u (sliceEmbedding x) (sliceEmbedding (EuclideanSpace.single k 1))
  rw [axis]

/-- First-order evolution is local in the independent field and its first
derivatives; replacing that field by an equal germ preserves the equation. -/
theorem firstOrder_congr {m:ℕ} (A:Principal m) (F:Source m)
    (K D:ST × V (Fin m)→SpatialFrame.Mat 3) (u:ST→V (Fin m))
    (P Q:Option (Fin 3)→ST→V (Fin m)) (x:ST) (same:∀a,P a=ᶠ[𝓝 x] Q a) :
    FirstOrderWaveAt A F K D u P x ↔ FirstOrderWaveAt A F K D u Q x := by
  have v(a):P a x=Q a x:=(same a).self_of_nhds
  have J : recoveredJet (D (x,u x)) P x=recoveredJet (D (x,u x)) Q x := by
    unfold recoveredJet
    simp only [v]
  have eqj (a) (c:Fin m) (i:Fin 4):chartJet (fun y=>P a y c) x i=chartJet (fun y=>Q a y c) x i:=by
    have e:(fun y=>P a y c)=ᶠ[𝓝 x](fun y=>Q a y c) := (same a).mono (fun y h=>congrArg (fun z:V (Fin m)=>z c) h)
    exact congrArg (fun L:ST→L[ℝ]ℝ=>L (EuclideanSpace.single i (1:ℝ))) e.fderiv_eq
  unfold FirstOrderWaveAt firstOrderRate
  simp only [J,v,eqj]

/-- Initial compatibility uses the actual spatial derivative of the displacement
germ, not an independent supplied gradient equality. -/
theorem initial_defect_zero {m:ℕ} (K:ST × V (Fin m)→SpatialFrame.Mat 3) (u₀ u₁:X→V (Fin m))
    (u:ST→V (Fin m)) (P:Option (Fin 3)→ST→V (Fin m)) {W:Set X} (oW:IsOpen W)
    (ini:∀ y∈W,u (initialSlice y)=u₀ y)
    (iniP:∀ y∈W,∀i c,P (some i) (initialSlice y) c=(datum K u₀ u₁ y) (some (some i),c))
    {y:X} (hy:y∈W) (du:DifferentiableAt ℝ u (initialSlice y)) (c:Fin m) :
    waveDefect K u P c (initialSlice y)=0 := by
  have same : (fun z:X=>u (initialSlice z) c)=ᶠ[𝓝 y](fun z=>u₀ z c) := by
    filter_upwards [oW.mem_nhds hy] with z hz using congrArg (fun a:V (Fin m)=>a c) (ini z hz)
  have grad (j:Fin 3) :
      chartJet (fun z=>u z c) (initialSlice y) j.succ = fderiv ℝ (fun z=>u₀ z c) y (EuclideanSpace.single j 1) := by
    have dc := (EuclideanSpace.proj c:V (Fin m)→L[ℝ]ℝ).differentiableAt.comp _ du
    exact (initial_spatial_jet (fun z=>u z c) y dc j).trans
      (congrArg (fun L:X→L[ℝ]ℝ=>L (EuclideanSpace.single j 1)) same.fderiv_eq)
  funext i
  change P (some i) (initialSlice y) c - framedGradient (fun z=>K (z,u z)) (fun z=>u z c) i (initialSlice y) = 0
  rw [iniP y hy i c]
  simp only [datum,framedGradient,ini y hy,grad,PiLp.toLp_apply,sub_self]

/-- From genuine first-order evolution and Cauchy data, recover the original
second-order equation on a full two-sided open cylinder. Defect propagation is
integrated on each actual time segment, and the first-order derivative terms
are transferred using equality of fields on an open neighborhood. -/
theorem recover_wave_on_cylinder {m:ℕ} (A:Principal m) (F:Source m)
    (K D:ST × V (Fin m)→SpatialFrame.Mat 3) (u:ST→V (Fin m)) (P:Option (Fin 3)→ST→V (Fin m))
    {N:Set ST} (oN:IsOpen N) (su:ContDiffOn ℝ 2 u N)
    (sP:∀x∈N,∀i,DifferentiableAt ℝ (P (some i)) x)
    (sK:∀x∈N,ContDiffAt ℝ 1 K (x,u x)) (cD:∀x∈N,ContinuousAt D (x,u x))
    (factors:∀x∈N,A (x,u x) 0 0≠0 ∧ (A (x,u x)).IsSymm ∧
      (K (x,u x))ᵀ * K (x,u x)=spatialBlock (A (x,u x)) ∧ D (x,u x)*K (x,u x)=1)
    (sys:∀x∈N,FirstOrderWaveAt A F K D u P x)
    {τ:ℝ} (tp:0<τ) {W:Set X} (oW:IsOpen W)
    (tube:∀t∈Icc (-τ) τ,∀y∈W,initialSlice y+t • EuclideanSpace.single (0:Fin 4) (1:ℝ)∈N)
    (u₀ u₁:X→V (Fin m)) (iv:∀y∈W,u (initialSlice y)=u₀ y)
    (ip:∀y∈W,∀i c,P (some i) (initialSlice y) c=(datum K u₀ u₁ y) (some (some i),c)) :
    ∀x,splitChart x ∈ Ioo (-τ) τ ×ˢ W → WaveEquation A F u x := by
  let O:=splitChart ⁻¹' (Ioo (-τ) τ ×ˢ W)
  have op:IsOpen O := (isOpen_Ioo.prod oW).preimage splitChart.continuous
  have v0 : (0:ℝ) ∈ Ioo (-τ) τ := ⟨neg_lt_zero.mpr tp,tp⟩
  have repr (x:ST) : initialSlice (splitChart x).2+(splitChart x).1 • EuclideanSpace.single (0:Fin 4) (1:ℝ)=x :=
    splitChart.injective (split_translate_initial _ _)
  have sub:O⊆N := fun x h=> by
    have d : splitChart x∈Ioo (-τ) τ ×ˢ W := h
    rw [←repr x]
    exact tube _ (Ioo_subset_Icc_self d.1) _ d.2
  have vanishes (x:ST) (hx:x∈O) (c:Fin m) : waveDefect K u P c x=0 := by
    have d : splitChart x∈Ioo (-τ) τ ×ˢ W := hx
    let y := (splitChart x).2
    have zeroN:initialSlice y∈N := by simpa only [zero_smul,add_zero] using tube 0 (Ioo_subset_Icc_self v0) y d.2
    have z:=initial_defect_zero K u₀ u₁ u P oW iv ip d.2
      ((su.contDiffAt (oN.mem_nhds zeroN)).differentiableAt (by norm_num)) c
    have q:=waveDefect_zero_on_time_segment A F K D u P oN su sP sK cD (fun a ha=>(factors a ha).2.2.2)
      sys (initialSlice y) v0 c (fun s hs=>tube s hs y d.2) (by simpa only [zero_smul,add_zero] using z)
    exact repr x ▸ q (splitChart x).1 (Ioo_subset_Icc_self d.1)
  have equal (a) (x:ST) (hx:x∈O) : P a x=waveFrame K u a x := by
    ext c
    cases a with
    | none =>
      change P none x c = chartJet (fun z=>u z c) x 0
      rw [coordinate_jet u ((su.contDiffAt (oN.mem_nhds (sub hx))).differentiableAt (by norm_num))]
      exact congrArg (fun z:V (Fin m)=>z c) (sys x (sub hx)).1.symm
    | some i =>
      have z:=congrFun (vanishes x hx c) i
      exact sub_eq_zero.1 z
  intro x hx
  have into:=sub hx
  have sk (i j:Fin 3):DifferentiableAt ℝ (fun q=>K q i j) (x,u x) :=
    ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).differentiableAt.comp _ ((sK x into).differentiableAt one_ne_zero)
  apply (waveEquation_iff_firstOrder A F K D u x (su.contDiffAt (oN.mem_nhds into)) sk
    (factors x into).1 (factors x into).2.1 (factors x into).2.2.1 (factors x into).2.2.2).2
  apply (firstOrder_congr A F K D u P (waveFrame K u) x _).1 (sys x into)
  intro a
  filter_upwards [op.mem_nhds hx] with z hz using equal a z hz

/-- A single common phase region with a genuine smooth coframe and inverse
for the normalized spatial principal block. The coframe is extended smoothly
off the region so that all perturbed Cauchy data are defined; the metric
factorization is asserted only on the original hyperbolic region. -/
structure WaveChart {m:ℕ} (A:Principal m) (W:Set (ST × V (Fin m))) where
  region : Set (ST × V (Fin m))
  coframe : ST × V (Fin m) → SpatialFrame.Mat 3
  inverse : ST × V (Fin m) → SpatialFrame.Mat 3
  open_region : IsOpen region
  subset_domain : region ⊆ W
  smooth_coframe : ContDiff ℝ ∞ coframe
  smooth_inverse : ContDiffOn ℝ ∞ inverse region
  factors : ∀z∈region,A z 0 0<0 ∧ inverse z*coframe z=1 ∧
    (coframe z)ᵀ * coframe z=spatialBlock (A z)

theorem waveChart_exists {m:ℕ} (A:Principal m) {W:Set (ST × V (Fin m))} {z₀:ST × V (Fin m)}
    (oW:IsOpen W) (hW:z₀∈W) (sA:∀i j,ContDiffOn ℝ ∞ (fun z=>A z i j) W)
    (sym:∀z∈W,(A z).IsSymm) (time:A z₀ 0 0<0)
    (space:∀v:Fin 3→ℝ,v≠0 → 0<∑i,∑j,A z₀ i.succ j.succ*v i*v j) :
    ∃ chart:WaveChart A W,z₀∈chart.region := by
  obtain ⟨U,K,D,oU,zU,uW,sK,sD,fac⟩:=coefficient_frames A oW hW sA sym time space
  obtain ⟨O,_,K',oO,zO,oU',_,_,sk,equal,_,_,_⟩ :=
    localize_constrained_coefficient oU zU sK (⊤ : Submodule ℝ (SpatialFrame.Mat 3)) 0 (by simp) (by simp)
  exact ⟨⟨O,K',D,oO,oU'.trans uW,sk,sD.mono oU',fun z hz=>by
    obtain ⟨t,_,inv,gram⟩:=fac _ (oU' hz)
    rw [equal hz];exact ⟨t,inv,gram⟩⟩,zO⟩

theorem WaveChart.regularity {m:ℕ} {A:Principal m} {W:Set (ST × V (Fin m))}
    (c:WaveChart A W) (F:Source m) (sA:∀ i j,ContDiffOn ℝ ∞ (fun q=>A q i j) W)
    (sF:ContDiffOn ℝ ∞ F {q|(q.1,q.2.1)∈W}) :
    (∀j,ContDiffOn ℝ ∞ (flux A c.coframe j) (chartPhase ⁻¹' c.region)) ∧
    ContDiffOn ℝ ∞ (forcing A F c.coframe c.inverse) (chartPhase ⁻¹' c.region) :=
  smooth_coefficients A F _ _ c.open_region (fun i j=>(sA i j).mono c.subset_domain)
    (sF.mono (fun _ h=>c.subset_domain h)) c.smooth_coframe.contDiffOn c.smooth_inverse
    (fun q h=>(c.factors q h).1.ne)

def cylinder (τ:ℝ) (B:Set X) : Set ST := splitChart ⁻¹' (Ioo (-τ) τ ×ˢ B)

theorem inner_tube {N:Set (ℝ×X)} (oN:IsOpen N) {p:X} (hn:((0:ℝ),p)∈N) :
    ∃τ:ℝ,0<τ ∧ ∀t∈Icc (-τ) τ,∀ y∈Metric.ball p τ,(t,y)∈N := by
  obtain ⟨R,rp,ball⟩:=Metric.mem_nhds_iff.1 (oN.mem_nhds hn)
  refine ⟨R/2,half_pos rp,fun t ht y hy=>ball ?_⟩
  apply Metric.mem_ball.2
  rw [Prod.dist_eq,Real.dist_eq,sub_zero]
  exact max_lt ((abs_le.2 ht).trans_lt (half_lt_self rp)) ((Metric.mem_ball.1 hy).trans (half_lt_self rp))

/-- Evaluate the genuine first-order solution on the true spacetime chart.
The compatibility ODE, Fréchet derivatives of the actual initial trace, and
the original nondivergence equation are discharged inside this theorem. -/
theorem solution_of_evolution {m:ℕ} (A:Principal m) (F:Source m) {W:Set (ST × V (Fin m))}
    (c:WaveChart A W) (sym:∀z∈W,(A z).IsSymm) (Ω:Set X) (u₀ u₁:X→V (Fin m))
    {N:Set (ℝ×X)} (oN:IsOpen N) (H:(ℝ×X)→EuclideanSpace ℝ (StateIndex m)) (sH:ContDiffOn ℝ ∞ H N)
    (sys:∀q∈N,chartPhase (q,H q)∈c.region ∧ HasDerivAt (fun t=>H (t,q.2))
      (physicalTransport (EuclideanSpace.basisFun (Fin 3) ℝ) (flux A c.coframe)
        (forcing A F c.coframe c.inverse) q.1 (fun y=>H (q.1,y)) q.2) q.1)
    (ini:∀y,((0:ℝ),y)∈N → H (0,y)=datum c.coframe u₀ u₁ y)
    {τ:ℝ} (tp:0<τ) {B:Set X} (oB:IsOpen B)
    (tube:∀t∈Icc (-τ) τ,∀y∈B,(t,y)∈N) :
    IsSolution A F Ω W u₀ u₁ (cylinder τ B) (fun x=>readSlot none (H (splitChart x))) := by
  let N₄:=splitChart ⁻¹' N
  let h:=H ∘ splitChart
  let u:=fun x:ST=>readSlot none (h x)
  let P:=fun a x=>readSlot (some a) (h x)
  have matchPhase (x:ST) : chartPhase (splitChart x,h x)=(x,u x) := Prod.ext (splitChart.symm_apply_apply x) rfl
  have on₄:IsOpen N₄:=oN.preimage splitChart.continuous
  have smoothH:ContDiffOn ℝ ∞ h N₄:=sH.comp splitChart.contDiff.contDiffOn (fun _ x=>x)
  have smoothU:ContDiffOn ℝ ∞ u N₄:=(readSlot (m:=m) none).contDiff.comp_contDiffOn smoothH
  have smoothP(a):ContDiffOn ℝ ∞ (P a) N₄:=(readSlot (m:=m) (some a)).contDiff.comp_contDiffOn smoothH
  have phase(x:ST)(hx:x∈N₄):(x,u x)∈c.region := matchPhase x ▸ (sys (splitChart x) hx).1
  have first (x:ST)(hx:x∈N₄):FirstOrderWaveAt A F c.coframe c.inverse u P x := by
    have sd := (sH.contDiffAt (oN.mem_nhds hx)).differentiableAt (by simp)
    apply (packedAt_iff_firstOrder A F c.coframe c.inverse h x ((smoothH.contDiffAt (on₄.mem_nhds hx)).differentiableAt (by simp))).1
    exact (packedAt_iff_evolution A F c.coframe c.inverse H x sd).2 (sys (splitChart x) hx).2
  have zero:(0:ℝ)∈Icc (-τ) τ:=⟨neg_nonpos.mpr tp.le,tp.le⟩
  have traceH(y:X)(hy:y∈B):h (initialSlice y)=datum c.coframe u₀ u₁ y:=by
    simpa only [h,Function.comp_apply,split_initial] using ini y (tube 0 zero y hy)
  have iv(y:X)(hy:y∈B):u (initialSlice y)=u₀ y:=by
    change readSlot none (h (initialSlice y))=_
    rw [traceH y hy,datum_value]
  have ip(y:X)(hy:y∈B)(i:Fin 3)(a:Fin m) :
      P (some i) (initialSlice y) a=datum c.coframe u₀ u₁ y (some (some i),a):=by
    change (h (initialSlice y)) _=_
    rw [traceH y hy]
  have chartTube(t:ℝ)(ht:t∈Icc (-τ) τ)(y:X)(hy:y∈B):initialSlice y + t • EuclideanSpace.single (0:Fin 4) (1:ℝ) ∈ N₄:=by
    change splitChart _∈N
    rw [split_translate_initial]
    exact tube t ht y hy
  have wave:=recover_wave_on_cylinder A F c.coframe c.inverse u P on₄ (smoothU.of_le (by simp))
    (fun x hx i=>((smoothP (some i)).contDiffAt (on₄.mem_nhds hx)).differentiableAt (by simp))
    (fun _ _=>c.smooth_coframe.contDiffAt.of_le (by simp))
    (fun x hx=>c.smooth_inverse.continuousOn.continuousAt (c.open_region.mem_nhds (phase x hx)))
    (fun x hx=>⟨(c.factors _ (phase x hx)).1.ne,sym _ (c.subset_domain (phase x hx)),
      (c.factors _ (phase x hx)).2.2,(c.factors _ (phase x hx)).2.1⟩) first tp oB chartTube u₀ u₁ iv ip
  have sub:cylinder τ B ⊆ N₄ := by
    intro x h
    have q:splitChart x∈Ioo (-τ) τ ×ˢ B:=h
    exact tube _ (Ioo_subset_Icc_self q.1) _ q.2
  refine ⟨(isOpen_Ioo.prod oB).preimage splitChart.continuous,smoothU.mono sub,
    fun x hx=>⟨c.subset_domain (phase x (sub hx)),wave x hx⟩,fun y _ hy=>?_⟩
  have yB:y∈B:=by
    have z:splitChart (initialSlice y)∈Ioo (-τ) τ ×ˢ B:=hy
    simpa only [split_initial] using z.2
  refine ⟨iv y yB,?_⟩
  change chartJet u (initialSlice y) 0=_
  rw [(first _ (sub hy)).1]
  change readSlot (some none) (h (initialSlice y))=_
  rw [traceH y yB,datum_velocity]

end WaveEvolution
end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
