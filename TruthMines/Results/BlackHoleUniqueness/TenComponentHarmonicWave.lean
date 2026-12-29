module

public import TruthMines.Results.BlackHoleUniqueness.HarmonicReducedEquation
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveWellPosed
public import Mathlib.Data.Sym.Card
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Ten symmetric metric coordinates for the reduced vacuum wave equation
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Finset Matrix Set Topology
open scoped ContDiff Matrix Matrix.Norms.Operator
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
namespace TruthMines.BlackHoleUniqueness.HarmonicReduced

/-- Symmetry of the algebraic Ricci remainder on every genuine symmetric metric first jet. -/
theorem lowerOrder_symmetric (k:Matrix I I ℝ) (d:OneJet)
    (hk:k.IsSymm) (hd:∀ p a b,d p a b=d p b a) (i j:I) :
    lowerOrder k d i j=lowerOrder k d j i := by
  let G:=fun p:I=>Matrix.of (fun a b:I=>d p a b)
  let R:=fun p:I=>Matrix.of (fun a b:I=>invRate k d p a b)
  have gs (p:I) : (G p).IsSymm := by
    ext a b
    exact hd p b a
  have rm (p:I) : R p= -(k*G p*k) := by
    ext a b
    change -(∑ l,∑ n,k a l*d p l n*k n b)= -(∑ n,(∑ l,k a l*d p l n)*k n b)
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have rs (p:I) : (R p).IsSymm := by
    change (R p)ᵀ=R p
    rw [rm,Matrix.transpose_neg,Matrix.transpose_mul,Matrix.transpose_mul,hk.eq,(gs p).eq,Matrix.mul_assoc]
  have rsym (p a b:I) : invRate k d p a b=invRate k d p b a := (rs p).apply b a
  have cn (v w a:I) : christNum d v w a=christNum d w v a := by
    unfold christNum
    rw [hd a v w]
    ring
  have fc (r v w:I) : firstChrist k d r v w=firstChrist k d r w v := by
    unfold firstChrist
    simp_rw [cn v w]
  have cs (v w:I) : christSquare k d v w=christSquare k d w v := by
    have q : (∑ a,∑ m,firstChrist k d a w m*firstChrist k d m a v)=
        ∑ a,∑ m,firstChrist k d a v m*firstChrist k d m a w := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro a _
      rw [fc a w m,fc m a v,mul_comm]
    simp only [christSquare,Finset.sum_sub_distrib]
    rw [q]
    apply congrArg (fun z:ℝ=>z-_)
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro m _
    rw [fc m w v]
  let Z:=fun p t:I=>∑ a,∑ b,invRate k d p a b*d t a b
  have contraction (p t:I) : (∑ a,∑ b,invRate k d p a b*christNum d a t b)=Z p t := by
    have q : (∑ a,∑ b,invRate k d p a b*d b a t) =∑ a,∑ b,invRate k d p a b*d a t b := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      rw [rsym p a b,hd b a t]
    simp only [christNum,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [q]
    dsimp only [Z]
    ring
  have tr (p t:I) : Z p t= -Matrix.trace ((k*G p)*(k*G t)) := by
    have base : Z p t=Matrix.trace (R p*G t) := by
      change (∑ a,∑ b,invRate k d p a b*d t a b)=∑ a,∑ b,invRate k d p a b*d t b a
      exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>
        congrArg (fun c:ℝ=>invRate k d p a b*c) (hd t a b)
    rw [base,rm,Matrix.neg_mul,Matrix.trace_neg,Matrix.mul_assoc (k*G p)]
  have zsym (p t:I) : Z p t=Z t p := by
    rw [tr,tr,Matrix.trace_mul_comm (k*G p) (k*G t)]
  have ins : invTrace k d i j=invTrace k d j i := by
    simp only [invTrace,Finset.sum_sub_distrib]
    rw [contraction,contraction,zsym j i]
    apply congrArg (fun z:ℝ=>z-_)
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [cn j i]
  unfold lowerOrder
  rw [cs i j,ins]
  ring

/-- The ten actual independent coordinates are unordered pairs of four indices,
with repeated indices retained on the diagonal. -/
def metricPairs : Sym2 I ≃ Fin 10 :=
  Fintype.equivFinOfCardEq (by rw [Sym2.card]; decide)

abbrev MetricValues := EuclideanSpace ℝ (Fin 10)

def metricSlot (i j:I) : Fin 10 := metricPairs s(i,j)

/-- No smooth chart-open set of 16 arbitrary matrices is used: all ten-coordinate
states reconstruct a symmetric bilinear form identically. -/
def metricMatrix (v:MetricValues) : Matrix I I ℝ :=
  Matrix.of (fun i j=>v (metricSlot i j))

theorem metricMatrix_symmetric (v:MetricValues) : (metricMatrix v).IsSymm := by
  ext i j
  change v (metricPairs s(j,i))=v (metricPairs s(i,j))
  rw [Sym2.eq_swap]

def metricFirstJet (d:Fin 4→MetricValues) : OneJet :=
  fun a i j=>d a (metricSlot i j)

theorem metricFirstJet_symm (d:Fin 4→MetricValues) (a i j:I) :
    metricFirstJet d a i j=metricFirstJet d a j i :=
  (metricMatrix_symmetric (d a)).apply j i

/-- Projection of the actual first derivative of a ten-component metric
agrees with the coordinate derivative of every symmetric matrix entry. -/
theorem metricMatrix_chartJet {u : Vec4 → MetricValues} {x : Vec4} (du : DifferentiableAt ℝ u x) :
    DG (fun y=>metricMatrix (u y)) x = metricFirstJet (chartJet u x) := by
  funext a i j
  let r : MetricValues →L[ℝ] ℝ := EuclideanSpace.proj (metricSlot i j)
  change fderiv ℝ (r ∘ u) x (basisVec4 a) = r (fderiv ℝ u x (basisVec4 a))
  rw [(r.hasFDerivAt.comp x du.hasFDerivAt).fderiv]
  rfl

/-- The actual common inverse matrix of the ten-component metric state. -/
def reducedPrincipal : Principal 10 := fun z=>(metricMatrix z.2)⁻¹

theorem reducedPrincipal_symm (z:Vec4×MetricValues) : (reducedPrincipal z).IsSymm :=
  (metricMatrix_symmetric z.2).inv

/-- The nonlinear source written in ten genuine independent metric coordinates. -/
def reducedSource : Source 10 := fun z=>
  WithLp.toLp 2 fun t=>Sym2.lift ⟨fun i j=>2*lowerOrder (reducedPrincipal (z.1,z.2.1)) (metricFirstJet z.2.2) i j,
    fun i j=>congrArg (fun a:ℝ=>2*a)
      (lowerOrder_symmetric _ _ (reducedPrincipal_symm _) (metricFirstJet_symm _) i j)⟩
    (metricPairs.symm t)

theorem reducedSource_apply (x:Vec4) (v:MetricValues) (J:Fin 4→MetricValues) (i j:I) :
    reducedSource (x,v,J) (metricSlot i j) =
      2*lowerOrder (reducedPrincipal (x,v)) (metricFirstJet J) i j := by
  simp [reducedSource,metricSlot]


private def symPackL : MetricValues→L[ℝ]Matrix I I ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun:=metricMatrix
    map_add':=fun v w=>by ext i j; rfl
    map_smul':=fun c v=>by ext i j; rfl }

/-- A genuine open domain of nondegenerate metrics in independent state coordinates. -/
def metricDomain : Set (Vec4×MetricValues) := {z| (metricMatrix z.2).det≠0}

theorem metricDomain_open : IsOpen metricDomain :=
  (isOpen_ne (x:=(0:ℝ))).preimage ((symPackL.continuous.comp continuous_snd).matrix_det)

private theorem normalizedInverse_smoothAt {z:Vec4×MetricValues} (h:z∈metricDomain) :
    ContDiffAt ℝ ∞ reducedPrincipal z := by
  have un := (metricMatrix z.2).isUnit_iff_isUnit_det.2 (isUnit_iff_ne_zero.2 h)
  have cinv : ContDiffAt ℝ ∞ Ring.inverse (metricMatrix z.2) := by
    simpa only [un.unit_spec] using (contDiffAt_ringInverse (n:=∞) ℝ un.unit)
  have mat : ContDiffAt ℝ ∞ (fun w:Vec4×MetricValues=>metricMatrix w.2) z :=
    symPackL.contDiff.contDiffAt.comp z contDiffAt_snd
  change ContDiffAt ℝ ∞ (fun w:Vec4×MetricValues=>(metricMatrix w.2)⁻¹) z
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact cinv.comp z mat

private def entryL (i j:I) : Matrix I I ℝ→L[ℝ]ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

/-- Every independent slot is the value of an actual pair of coordinate indices. -/
theorem metricSlot_surjective (c:Fin 10) : ∃ i j:I,metricSlot i j=c := by
  have cover (q:Sym2 I) : ∃i j:I, s(i,j)=q := by
    induction q using Sym2.ind with
    | _ i j => exact ⟨i,j,rfl⟩
  obtain ⟨i,j,h⟩:=cover (metricPairs.symm c)
  exact ⟨i,j,(congrArg metricPairs h).trans (metricPairs.apply_symm_apply c)⟩

/-- Independent coordinates of every symmetric matrix, including its diagonal. -/
def metricCoordinates (g:Matrix I I ℝ) (hg:g.IsSymm) : MetricValues :=
  WithLp.toLp 2 fun t=>Sym2.lift ⟨fun i j=>g i j, fun i j=>hg.apply j i⟩ (metricPairs.symm t)

theorem metricMatrix_coordinates (g:Matrix I I ℝ) (hg:g.IsSymm) :
    metricMatrix (metricCoordinates g hg)=g := by
  ext i j
  change Sym2.lift _ (metricPairs.symm (metricPairs s(i,j)))=g i j
  rw [Equiv.symm_apply_apply]
  rfl

theorem coordinates_metricMatrix (v:MetricValues) :
    metricCoordinates (metricMatrix v) (metricMatrix_symmetric v)=v := by
  ext c
  obtain ⟨i,j,rfl⟩:=metricSlot_surjective c
  change metricMatrix (metricCoordinates (metricMatrix v) (metricMatrix_symmetric v)) i j = metricMatrix v i j
  rw [metricMatrix_coordinates]

/-- The state space is equivalent to all symmetric four-dimensional matrices.
The inverse packs the independently prescribed Cauchy metric and velocity. -/
def metricStateEquiv : MetricValues ≃ {m : Matrix I I ℝ // m.IsSymm} where
  toFun := fun v => ⟨metricMatrix v, metricMatrix_symmetric v⟩
  invFun := fun m => metricCoordinates m.val m.prop
  left_inv := coordinates_metricMatrix
  right_inv := fun m => Subtype.ext (metricMatrix_coordinates m.val m.prop)

/-- The entire ten-dimensional coefficient and source package is smooth on an open
set of independent metric states, and the common inverse is symmetric there. -/
theorem reducedCoefficients_regular :
    (∀ i j,ContDiffOn ℝ ∞ (fun z=>reducedPrincipal z i j) metricDomain) ∧
    (∀ z∈metricDomain,(reducedPrincipal z).IsSymm) ∧
    ContDiffOn ℝ ∞ reducedSource {z| (z.1,z.2.1)∈metricDomain} := by
  have reg (i j:I) : ContDiffOn ℝ ∞ (fun z=>reducedPrincipal z i j) metricDomain := by
    intro z hz
    exact ((entryL i j).contDiff.contDiffAt.comp z (normalizedInverse_smoothAt hz)).contDiffWithinAt
  refine ⟨reg,fun z _=>reducedPrincipal_symm z,?_⟩
  apply contDiffOn_piLp' 2
  intro c
  obtain ⟨i,j,rfl⟩ := metricSlot_surjective c
  let discard:=fun z:Vec4×MetricValues×(Fin 4→MetricValues)=>(z.1,z.2.1)
  let dom: Set (Vec4×MetricValues×(Fin 4→MetricValues)) :={z|discard z∈metricDomain}
  have proj : ContDiff ℝ ∞ discard := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have a : ContDiffOn ℝ ∞ (fun z=>fun i j:I=>reducedPrincipal (discard z) i j) dom :=
    contDiffOn_pi.2 fun i=>contDiffOn_pi.2 fun j=>
      (reg i j).comp proj.contDiffOn (fun _ h=>h)
  have d : ContDiff ℝ ∞ (fun z:Vec4×MetricValues×(Fin 4→MetricValues)=>metricFirstJet z.2.2) := by
    apply contDiff_pi.2
    intro r
    apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    exact (EuclideanSpace.proj (metricSlot i j):MetricValues→L[ℝ]ℝ).contDiff.comp
      ((contDiff_apply ℝ _ r).comp (contDiff_snd.comp contDiff_snd))
  have lo := (lowerOrder_smooth i j).comp_contDiffOn (a.prodMk d.contDiffOn)
  have eq : (fun z:Vec4×MetricValues×(Fin 4→MetricValues)=>reducedSource z (metricSlot i j)) =
      fun z=>2*lowerOrder (reducedPrincipal (discard z)) (metricFirstJet z.2.2) i j :=
    funext fun z=>reducedSource_apply z.1 z.2.1 z.2.2 i j
  rw [eq]
  exact contDiffOn_const.mul lo

/-- In an actual harmonic chart, all sixteen coordinate vacuum Ricci equations for a
symmetric metric are equivalent to precisely ten components of the one shared
quasilinear wave system. This does not assert that the gauge propagates. -/
theorem vacuum_iff_ten_wave (u:Vec4→MetricValues) {U:Set Vec4} (oU:IsOpen U)
    (regular:ContDiffOn ℝ 2 u U) (dom:∀x∈U,(x,u x)∈metricDomain)
    (gauge:∀x∈U,∀a,contractedGamma (fun y=>metricMatrix (u y)) x a=0)
    {x:Vec4} (hx:x∈U) :
    (∀ i j,ricci4 (fun y=>metricMatrix (u y)) x i j=0) ↔
      WaveEquation reducedPrincipal reducedSource u x := by
  let g:=fun y=>metricMatrix (u y)
  have reg (i j:I) : ContDiffOn ℝ 2 (fun z=>g z i j) U :=
    (EuclideanSpace.proj (metricSlot i j):MetricValues→L[ℝ]ℝ).contDiff.comp_contDiffOn regular
  have du := (regular.contDiffAt (oU.mem_nhds hx)).differentiableAt (by norm_num)
  have jet : DG g x=metricFirstJet (chartJet u x) := metricMatrix_chartJet du
  have one (i j:I) : ricci4 g x i j=0 ↔
      principalValue (reducedPrincipal (x,u x)) (fun y=>u y (metricSlot i j)) x=
        reducedSource (x,u x,chartJet u x) (metricSlot i j) := by
    rw [reducedSource_apply,←jet]
    exact vacuum_iff_principalValue g oU (fun y _=>metricMatrix_symmetric (u y))
      (fun y hy=>isUnit_iff_ne_zero.2 (dom y hy)) reg gauge hx i j
  constructor
  · intro v c
    obtain ⟨i,j,rfl⟩:=metricSlot_surjective c
    exact (one i j).1 (v i j)
  · intro w i j
    exact (one i j).2 (w (metricSlot i j))

/-- Smooth local existence, unrestricted germ uniqueness and common-domain smooth
continuous dependence for the ten independent entries of the actual symmetric
four-dimensional reduced Einstein metric. The analytic Cauchy theorem is proved,
not a hypothesis. The vacuum conclusion here requires the harmonic gauge on the
indicated open subdomain; initial constraint propagation is a separate theorem. -/
theorem reducedVacuumCauchy
    (Ω:Set (EuclideanSpace ℝ (Fin 3))) (p:EuclideanSpace ℝ (Fin 3))
    (u₀ u₁:EuclideanSpace ℝ (Fin 3)→MetricValues)
    (op:IsOpen Ω) (hp:p∈Ω) (dom:(initialSlice p,u₀ p)∈metricDomain)
    (r₀:ContDiffOn ℝ ∞ u₀ Ω) (r₁:ContDiffOn ℝ ∞ u₁ Ω)
    (ht:reducedPrincipal (initialSlice p,u₀ p) 0 0<0)
    (hs:∀v:Fin 3→ℝ,v≠0→0<∑ i,∑ j,reducedPrincipal (initialSlice p,u₀ p) i.succ j.succ*v i*v j) :
    ∃ (N:Set Vec4) (u:Vec4→MetricValues), initialSlice p∈N ∧
      IsSolution reducedPrincipal reducedSource Ω metricDomain u₀ u₁ N u ∧
      DataDependence reducedPrincipal reducedSource Ω metricDomain p u₀ u₁ N u ∧
      (∀ (N':Set Vec4) (u':Vec4→MetricValues),initialSlice p∈N'→
        IsSolution reducedPrincipal reducedSource Ω metricDomain u₀ u₁ N' u'→
        ∃O:Set Vec4,IsOpen O ∧ initialSlice p∈O ∧ O⊆N∩N' ∧ EqOn u u' O) ∧
      ∀O⊆N,IsOpen O→(∀x∈O,∀a,contractedGamma (fun y=>metricMatrix (u y)) x a=0)→
        ∀x∈O,∀i j,ricci4 (fun y=>metricMatrix (u y)) x i j=0 := by
  obtain ⟨reg,sym,src⟩:=reducedCoefficients_regular
  obtain ⟨N,u,hpN,sol,unique,dep⟩:=
    WaveEvolution.smooth_quasilinear_wave_local_cauchy 10 reducedPrincipal reducedSource Ω metricDomain p u₀ u₁
    op hp metricDomain_open dom r₀ r₁ reg src sym ht hs
  refine ⟨N,u,hpN,sol,dep,unique,?_⟩
  intro O sub oO gauge x hx
  exact (vacuum_iff_ten_wave u oO ((sol.2.1.mono sub).of_le (by norm_num))
    (fun y hy=>(sol.2.2.1 y (sub hy)).1) gauge hx).2 (sol.2.2.1 x (sub hx)).2

end TruthMines.BlackHoleUniqueness.HarmonicReduced
