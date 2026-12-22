module

public import TruthMines.BlackHoleUniqueness.TwiceContractedBianchi
public import TruthMines.BlackHoleUniqueness.TenComponentHarmonicWave

/-!
# Propagation of the harmonic constraint

Twice-contracted Bianchi yields a homogeneous linear system for the lowered
coordinate gauge. The proved wave Cauchy uniqueness theorem propagates zero
data. On the initial slice, the normal Einstein constraints imply the missing
normal derivative. No vacuum equation nor spacetime gauge is assumed.
-/

@[expose] public section
set_option autoImplicit false
open TruthMines.BlackHoleUniqueness
open scoped ContDiff Topology

namespace TruthMines.BlackHoleUniqueness.HarmonicGauge
open Finset Filter Set
open scoped ContDiff Topology
open DifferentialBianchi4 HarmonicReduced

private theorem trace_symmetric_gradient {ι : Type*} [Fintype ι]
    (k : ι → ι → ℝ) (sy : ∀ a b, k a b = k b a)
    (K D : ι → ι → ι → ℝ) (sk : ∀ a b j, K a b j = K b a j)
    (jet : ∀ b i j, 2 * D b i j = K i b j + K i j b) (j : ι)
    (bianchi : 2 * (∑ b, ∑ i, k b i * D b i j) = ∑ b, ∑ i, k b i * D b j i) :
    (∑ b, ∑ i, k b i * K b i j) = 0 := by
  classical
  let T (F : ι → ι → ℝ) := ∑ b, ∑ i, k b i * F b i
  have scalar (F A B : ι → ι → ℝ) (h : ∀ b i, 2 * F b i = A b i + B b i) :
      2 * T F = T A + T B := by
    dsimp only [T]
    simp_rw [Finset.mul_sum]
    rw [←Finset.sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [←Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    calc
      2 * (k b i * F b i) = k b i * (2 * F b i) := by ring
      _ = _ := by rw [h,mul_add]
  let R := T (fun b i => K i j b)
  have one := scalar (fun b i=>D b i j) (fun b i=>K b i j) (fun b i=>K i j b)
    (fun b i=> (jet b i j).trans (by rw [sk i b j]))
  have two := scalar (fun b i=>D b j i) (fun b i=>K j b i) (fun b i=>K j i b)
    (fun b i=>jet b j i)
  have first : T (fun b i => K j b i) = R := by
    dsimp only [T,R]
    rw [Finset.sum_comm (f:=fun b i=>k b i * K j b i)]
    refine sum_congr rfl fun b _=>sum_congr rfl fun i _=>?_
    rw [sy i b,sk j i b]
  have second : T (fun b i => K j i b) = R := by
    apply congrArg T
    funext b i; exact sk j i b
  rw [first,second] at two
  change 2 * T (fun b i=>D b i j) = T (fun b i=>D b j i) at bianchi
  change 2 * T (fun b i=>D b i j) = T (fun b i=>K b i j) + R at one
  change T (fun b i=>K b i j) = 0
  linarith

/-- For a reduced metric, the twice-contracted identity forces a homogeneous
linear wave system for the lowered gauge covector. No vacuum or harmonic
condition is needed. All coefficients are taken from the metric itself. -/
theorem subsidiary_native {h : Sym2Field4} {O : Set Vec4} (op : IsOpen O)
    (sm : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h z a b) O)
    (sy : ∀ z ∈ O, (h z).IsSymm) (det : ∀ z ∈ O, (h z).det ≠ 0)
    (C : Fin 4 → Vec4 → ℝ) (sc : ∀j,ContDiffOn ℝ (⊤ : ℕ∞) (C j) O)
    (reduced : ∀z∈O,∀i j,2*ricci4 h z i j=pderiv4 i (C j) z+pderiv4 j (C i) z)
    {x : Vec4} (hx : x∈O) (j : Fin 4) :
    (∑ a,∑ b,((h x)⁻¹) a b*pderiv4 a (pderiv4 b (C j)) x) =
      ∑ a,∑ b,((h x)⁻¹) a b*(∑s,christoffel4 h x s a b*
        (pderiv4 s (C j) x+pderiv4 j (C s) x)) := by
  classical
  let G := christoffel4 h x
  let P := fun a j=>pderiv4 a (C j) x
  let H := fun a b j=>pderiv4 a (pderiv4 b (C j)) x
  let L := fun a b j=>∑s,G s a b * (P s j+P j s)
  let K := fun a b j=>H a b j - L a b j
  have PC (a j : Fin 4) : DifferentiableAt ℝ (pderiv4 a (C j)) x :=
    ((contDiffOn_pderiv4_top a op (sc j)).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have dh (a b j : Fin 4) : 2*pderiv4 a (fun y=>ricci4 h y b j) x = H a b j+H a j b := by
    have der:=((contDiffOn_ricci4 op sm det b j).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
    have eq : (fun y=>2*ricci4 h y b j)=ᶠ[𝓝 x] fun y=>pderiv4 b (C j) y+pderiv4 j (C b) y :=
      Filter.mem_of_superset (op.mem_nhds hx) (fun y hy=>reduced y hy b j)
    exact (pderiv4_const_mul der 2 a).symm.trans ((pderiv4_eq_of_eventuallyEq eq a).trans
      (pderiv4_add (PC b j) (PC j b) a))
  have jet (b a j : Fin 4) : 2 * ricciDerivative h x b a j = K a b j + K a j b := by
    have con : 2*(∑s,(G s a b * ricci4 h x s j + G s a j * ricci4 h x b s)) =
        L a b j + L a j b := by
      dsimp only [L,P]
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      refine sum_congr rfl fun s _=>?_
      calc
        _ = G s a b * (2*ricci4 h x s j)+ G s a j *(2*ricci4 h x b s) := by ring
        _ = _ := by rw [reduced x hx s j,reduced x hx b s]; ring
    change 2*(pderiv4 a (fun y=>ricci4 h y b j) x -
      ∑s,(G s a b * ricci4 h x s j + G s a j * ricci4 h x b s)) =
        (H a b j - L a b j) + (H a j b - L a j b)
    rw [mul_sub,dh,con]
    ring
  have sk (a b j : Fin 4) : K a b j = K b a j := by
    have eq := pderiv4_comm a b ((sc j).contDiffAt (op.mem_nhds hx) |>.of_le (by norm_num))
    have lc : L a b j = L b a j := by
      refine sum_congr rfl fun s _=>?_
      dsimp only [G]; rw [christoffel4_symm_on op sy hx s a b]
    exact congrArg₂ (·-·) eq lc
  let k : Matrix (Fin 4) (Fin 4) ℝ := (h x)⁻¹
  have tr := trace_symmetric_gradient (fun a b=>k a b) (fun a b=>(sy x hx).inv.apply b a)
    K (ricciDerivative h x) sk jet j (twice_contracted_native op sm sy det hx j)
  change (∑ a,∑ b,k a b*(H a b j-L a b j))=0 at tr
  simp_rw [mul_sub,Finset.sum_sub_distrib] at tr
  exact sub_eq_zero.mp tr

end TruthMines.BlackHoleUniqueness.HarmonicGauge


namespace TruthMines.BlackHoleUniqueness.HarmonicGauge
open Filter Finset Set HarmonicReduced
open scoped ContDiff Topology
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear

theorem gauge_smooth {h : Sym2Field4} {O : Set Vec4} (op : IsOpen O)
    (sm : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h z a b) O)
    (det : ∀ z ∈ O, (h z).det ≠ 0) (j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (gauge h j) O := by
  intro x hx
  have val (a b : Fin 4) := (sm a b).contDiffAt (op.mem_nhds hx)
  have grad (a b c : Fin 4) :=
    (contDiffOn_pderiv4_top a op (sm b c)).contDiffAt (op.mem_nhds hx)
  unfold HarmonicReduced.gauge
  refine (ContDiffAt.sum fun a _=>ContDiffAt.sum fun b _=>?_).contDiffWithinAt
  exact (contDiffAt_matrix_inv_entry4 val (det x hx) a b).mul
    ((grad a j b).sub (contDiffAt_const.mul (grad j a b)))

/-- Every actual solution of the ten-component reduced metric equation has
twice its native Ricci tensor equal to the coordinate symmetric gradient of
the lowered gauge. This is valid before the harmonic constraints are propagated. -/
theorem reduced_ten_ricci {O : Set Vec4} (op : IsOpen O) (u : Vec4 → MetricValues)
    (regular : ContDiffOn ℝ ∞ u O) (dom : ∀x∈O,(x,u x)∈metricDomain)
    (wave : ∀x∈O,WaveEquation reducedPrincipal reducedSource u x)
    {x : Vec4} (hx : x∈O) (i j : Fin 4) :
    2*ricci4 (fun y=>metricMatrix (u y)) x i j =
      pderiv4 i (gauge (fun y=>metricMatrix (u y)) j) x+
      pderiv4 j (gauge (fun y=>metricMatrix (u y)) i) x := by
  let h := fun y=>metricMatrix (u y)
  have du := (regular.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have jet : DG h x = metricFirstJet (chartJet u x) := metricMatrix_chartJet du
  have reg (k l : Fin 4) : ContDiffAt ℝ 2 (fun y=>h y k l) x :=
    ((EuclideanSpace.proj (metricSlot k l):MetricValues→L[ℝ]ℝ).contDiff.comp_contDiffOn
      (regular.of_le (by norm_num))).contDiffAt (op.mem_nhds hx)
  have principal := wave x hx (metricSlot i j)
  have source : reducedSource (x,u x,chartJet u x) (metricSlot i j) =
      2*lowerOrder (h x)⁻¹ (DG h x) i j := by
    rw [jet]; exact reducedSource_apply x (u x) (chartJet u x) i j
  rw [source] at principal
  have b := ricci_wave_formula h x (Filter.Eventually.of_forall (fun y=>metricMatrix_symmetric (u y)))
    reg (isUnit_iff_ne_zero.2 (dom _ hx)) i j
  change (∑ a,∑ b,((h x)⁻¹) a b*pderiv4 a (pderiv4 b (fun y=>h y i j)) x) =
    2*lowerOrder (h x)⁻¹ (DG h x) i j at principal
  rw [principal] at b
  change 2*ricci4 h x i j = pderiv4 i (gauge h j) x+pderiv4 j (gauge h i) x
  linarith

end TruthMines.BlackHoleUniqueness.HarmonicGauge


namespace TruthMines.BlackHoleUniqueness.HarmonicGauge
open Finset Set Filter
open scoped ContDiff Topology
open HarmonicReduced
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
noncomputable section
local notation "Slice" => EuclideanSpace ℝ (Fin 3)
local notation "Cov4" => EuclideanSpace ℝ (Fin 4)
local notation "TJet" => Vec4 × Cov4 × (Fin 4 → Cov4)

def subsidiaryPrincipal (h : Sym2Field4) : Principal 4 := fun z=>(h z.1)⁻¹

def subsidiarySource (h : Sym2Field4) : Source 4 := fun z=>WithLp.toLp 2 (fun j=>
  ∑a,∑b,((h z.1)⁻¹) a b * (∑s,christoffel4 h z.1 s a b *
    (z.2.2 s j + z.2.2 j s)))

def gaugeVector (h : Sym2Field4) (x : Vec4) : Cov4 :=
  WithLp.toLp 2 (fun j=>HarmonicReduced.gauge h j x)

theorem subsidiary_coefficients {h : Sym2Field4} {O : Set Vec4} (op : IsOpen O)
    (sm : ∀a b,ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>h z a b) O)
    (det : ∀z∈O,(h z).det≠0) :
    (∀a b,ContDiffOn ℝ ∞ (fun z=>subsidiaryPrincipal h z a b) {z | z.1 ∈ O}) ∧
    ContDiffOn ℝ ∞ (subsidiarySource h) {z | z.1 ∈ O} := by
  have inv (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z=>((h z)⁻¹) a b) O := by
    intro x hx
    exact (contDiffAt_matrix_inv_entry4 (fun i j=>(sm i j).contDiffAt (op.mem_nhds hx))
      (det x hx) a b).contDiffWithinAt
  have invj (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z : TJet=>((h z.1)⁻¹) a b) {z | z.1∈O} :=
    (inv a b).comp contDiff_fst.contDiffOn (fun _ hy=>hy)
  have ch (s a b : Fin 4) : ContDiffOn ℝ ∞ (fun z : TJet=>christoffel4 h z.1 s a b) {z | z.1∈O} :=
    (contDiffOn_christoffel4 op sm det s a b).comp contDiff_fst.contDiffOn (fun _ hy=>hy)
  have proj (s j : Fin 4) : ContDiff ℝ ∞ (fun z : TJet=>z.2.2 s j) := by fun_prop
  refine ⟨fun a b=>(inv a b).comp contDiff_fst.contDiffOn (fun _ hy=>hy),?_⟩
  apply (contDiffOn_piLp 2).2
  intro j
  change ContDiffOn ℝ ∞ (fun z : TJet=>∑a,∑b,((h z.1)⁻¹) a b * (∑s,christoffel4 h z.1 s a b * (z.2.2 s j + z.2.2 j s))) {z | z.1∈O}
  exact ContDiffOn.sum (fun a _=>ContDiffOn.sum (fun b _=>(invj a b).mul
    (ContDiffOn.sum (fun s _=>(ch s a b).mul ((proj s j).add (proj j s)).contDiffOn))))

theorem gaugeVector_smooth {h : Sym2Field4} {O : Set Vec4} (op : IsOpen O)
    (sm : ∀a b,ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>h z a b) O)
    (det : ∀z∈O,(h z).det≠0) : ContDiffOn ℝ ∞ (gaugeVector h) O :=
  (contDiffOn_piLp 2).2 (fun j=>gauge_smooth op sm det j)

theorem gaugeVector_jet {h : Sym2Field4} {x : Vec4}
    (sd : DifferentiableAt ℝ (gaugeVector h) x) (a j : Fin 4) :
    chartJet (gaugeVector h) x a j = pderiv4 a (HarmonicReduced.gauge h j) x := by
  let r : Cov4→L[ℝ]ℝ := EuclideanSpace.proj j
  change r (fderiv ℝ (gaugeVector h) x (basisVec4 a)) =
    fderiv ℝ (r ∘ gaugeVector h) x (basisVec4 a)
  rw [(r.hasFDerivAt.comp x sd.hasFDerivAt).fderiv]
  rfl

theorem gaugeVector_wave {h : Sym2Field4} {O : Set Vec4} (op : IsOpen O)
    (sm : ∀a b,ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>h z a b) O)
    (sy : ∀ z∈O,(h z).IsSymm) (det : ∀z∈O,(h z).det≠0)
    (reduced : ∀z∈O,∀i j,2*ricci4 h z i j =
      pderiv4 i (HarmonicReduced.gauge h j) z +pderiv4 j (HarmonicReduced.gauge h i) z)
    {x : Vec4} (hx:x∈O) : WaveEquation (subsidiaryPrincipal h) (subsidiarySource h) (gaugeVector h) x := by
  intro j
  have s := ((gaugeVector_smooth op sm det).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  change (∑a,∑b,((h x)⁻¹) a b * pderiv4 a (pderiv4 b (HarmonicReduced.gauge h j)) x) =
    ∑a,∑b,((h x)⁻¹) a b * (∑s,christoffel4 h x s a b *
      (chartJet (gaugeVector h) x s j + chartJet (gaugeVector h) x j s))
  simp_rw [gaugeVector_jet s]
  exact subsidiary_native op sm sy det (HarmonicReduced.gauge h) (gauge_smooth op sm det) reduced hx j

/-- The reduced Einstein gauge is propagated from zero Cauchy data, not
assumed zero on an open spacetime neighborhood. The use of existence and
uniqueness is the proved quasilinear wave theorem, not a PDE hypothesis. -/
theorem gaugeVector_vanishes {h : Sym2Field4} {O : Set Vec4} (op : IsOpen O)
    (sm : ∀a b,ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>h z a b) O)
    (sy : ∀ z∈O,(h z).IsSymm) (det : ∀z∈O,(h z).det≠0)
    (reduced : ∀z∈O,∀i j,2*ricci4 h z i j =
      pderiv4 i (HarmonicReduced.gauge h j) z+pderiv4 j (HarmonicReduced.gauge h i) z)
    (Ω : Set Slice) (oΩ : IsOpen Ω) (p : Slice) (hp : p∈Ω) (ip : initialSlice p∈O)
    (ht : ((h (initialSlice p))⁻¹) 0 0<0)
    (hs : ∀v:Fin 3→ℝ,v≠0→0<∑i,∑j,((h (initialSlice p))⁻¹) i.succ j.succ*v i*v j)
    (zero : ∀y∈Ω,initialSlice y∈O→gaugeVector h (initialSlice y)=0 ∧
      chartJet (gaugeVector h) (initialSlice y) 0=0) :
    gaugeVector h =ᶠ[𝓝 (initialSlice p)] (fun _=>0) := by
  let W : Set (Vec4 × Cov4) := {z | z.1 ∈ O}
  let Z : Slice→Cov4 := fun _=>0
  let T : Vec4→Cov4 := fun _=>0
  obtain ⟨sa,sf⟩ := subsidiary_coefficients op sm det
  have zeroJ (x : Vec4) (a : Fin 4) : chartJet T x a = 0 := by simp [T,chartJet]
  have sol0 : IsSolution (subsidiaryPrincipal h) (subsidiarySource h) Ω W Z Z O T := by
    refine ⟨op,contDiffOn_const,fun x hx=>⟨hx,?_⟩,fun y _ _=>⟨rfl,zeroJ _ _⟩⟩
    intro j
    simp [principalValue,subsidiarySource,T,chartJet]
  have sols : IsSolution (subsidiaryPrincipal h) (subsidiarySource h) Ω W Z Z O (gaugeVector h) :=
    ⟨op,gaugeVector_smooth op sm det,fun x hx=>⟨hx,gaugeVector_wave op sm sy det reduced hx⟩,zero⟩
  obtain ⟨N,u,iN,_,unique,_⟩ := WaveEvolution.smooth_quasilinear_wave_local_cauchy
    4 (subsidiaryPrincipal h) (subsidiarySource h) Ω W p Z Z oΩ hp (op.preimage continuous_fst)
    ip contDiffOn_const contDiffOn_const sa sf (fun z hz=>(sy z.1 hz).inv) ht hs
  obtain ⟨L,oL,iL,_,l⟩ := unique O (gaugeVector h) ip sols
  obtain ⟨R,oR,iR,_,r⟩ := unique O T ip sol0
  filter_upwards [oL.mem_nhds iL,oR.mem_nhds iR] with x xl xr
  exact (l xl).symm.trans (r xr)

end
end TruthMines.BlackHoleUniqueness.HarmonicGauge

open Finset
namespace TruthMines.BlackHoleUniqueness.HarmonicReduced
/-- On an initial slice where the harmonic gauge vanishes, the symmetric reduced
Ricci tensor has only normal gauge derivatives. The normal Einstein constraints
then kill *all* these derivatives, without a zero-shift assumption. -/
theorem normal_constraints_force_gauge_velocity {I : Type*} [Fintype I] [DecidableEq I]
    (n : I) (k R : I → I → ℝ) (v : I → ℝ)
    (sym : ∀ a b, k a b = k b a) (timelike : k n n ≠ 0)
    (red : ∀ i j, 2 * R i j = (if i = n then v j else 0) + (if j = n then v i else 0))
    (constraint : ∀ j, 2 * (∑ i, k n i * R i j) -
      (if j = n then ∑ a, ∑ b, k a b * R a b else 0) = 0) : ∀ j, v j = 0 := by
  classical
  have row (j : I) : 2 * (∑ i, k n i * R i j) =
      k n n * v j + (if j = n then ∑ i, k n i * v i else 0) := by
    calc
      _ = ∑ i, k n i * (2 * R i j) := by rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
      _ = _ := by
        simp_rw [red, mul_add, sum_add_distrib]
        by_cases e : j = n <;> simp [e, mul_ite]
  have trL : (∑ a, ∑ b, k a b * (if a = n then v b else 0)) = ∑ b, k n b * v b := by
    rw [sum_comm]
    simp [mul_ite]
  have trR : (∑ a, ∑ b, k a b * (if b = n then v a else 0)) = ∑ a, k n a * v a := by
    simp only [mul_ite, mul_zero, sum_ite_eq']
    refine sum_congr rfl fun a _ => ?_
    simp [sym a n]
  have tr : (∑ a, ∑ b, k a b * R a b) = ∑ a, k n a * v a := by
    have twice : 2 * (∑ a, ∑ b, k a b * R a b) =
        (∑ b, k n b * v b) + ∑ a, k n a * v a := by
      calc
        _ = ∑ a, ∑ b, k a b * (2 * R a b) := by
          simp only [mul_sum]
          exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
        _ = _ := by simp_rw [red, mul_add, sum_add_distrib]; rw [trL, trR]
    linarith
  intro j
  have h := constraint j
  rw [row, tr] at h
  exact (mul_eq_zero.mp (by linarith : k n n * v j = 0)).resolve_left timelike
end TruthMines.BlackHoleUniqueness.HarmonicReduced



namespace TruthMines.BlackHoleUniqueness.HarmonicGauge
open Finset Set Filter
open scoped ContDiff Topology
open HarmonicReduced
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
noncomputable section
local notation "Slice" => EuclideanSpace ℝ (Fin 3)
local notation "Cov4" => EuclideanSpace ℝ (Fin 4)

/-- Zero initial gauge and the normal, trace-reversed Einstein constraints
force the full initial gauge velocity. Tangential derivatives are obtained
by pulling the actual gauge onto the open initial spatial slice. -/
theorem velocity_of_constraints {h : Sym2Field4} {O : Set Vec4} (op : IsOpen O)
    (sm : ∀a b,ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>h z a b) O)
    (sy : ∀ z∈O,(h z).IsSymm) (det : ∀z∈O,(h z).det≠0)
    (red : ∀z∈O,∀i j,2*ricci4 h z i j =
      pderiv4 i (HarmonicReduced.gauge h j) z+pderiv4 j (HarmonicReduced.gauge h i) z)
    {Ω : Set Slice} (oΩ : IsOpen Ω)
    (ic : ∀y∈Ω,initialSlice y∈O→∀j,HarmonicReduced.gauge h j (initialSlice y)=0)
    {y : Slice} (hy : y∈Ω) (iO : initialSlice y∈O)
    (normal : ((h (initialSlice y))⁻¹) 0 0 ≠ 0)
    (ec : ∀j,2*(∑ i,((h (initialSlice y))⁻¹) 0 i * ricci4 h (initialSlice y) i j) -
      (if j=0 then ∑ a,∑ b,((h (initialSlice y))⁻¹) a b * ricci4 h (initialSlice y) a b else 0)=0) :
    gaugeVector h (initialSlice y)=0 ∧ chartJet (gaugeVector h) (initialSlice y) 0=0 := by
  let x:=initialSlice y
  let C:=HarmonicReduced.gauge h
  let k : Matrix (Fin 4) (Fin 4) ℝ := (h x)⁻¹
  have vv (j) : DifferentiableAt ℝ (C j) x :=
    ((gauge_smooth op sm det j).contDiffAt (op.mem_nhds iO)).differentiableAt (by simp)
  have tangent (a : Fin 3) (j : Fin 4) : pderiv4 a.succ (C j) x = 0 := by
    have e : (C j ∘ initialSlice) =ᶠ[𝓝 y] (fun _=>0) := by
      filter_upwards [oΩ.mem_nhds hy,
        (op.preimage WaveEvolution.initialSlice_smooth.continuous).mem_nhds iO] with w hw iw
      exact ic w hw iw j
    change chartJet (C j) (initialSlice y) a.succ = 0
    rw [WaveEvolution.initial_spatial_jet (C j) y (vv j) a,e.fderiv_eq]
    simp
  have rate (a j : Fin 4) : pderiv4 a (C j) x = if a=0 then pderiv4 0 (C j) x else 0 := by
    refine Fin.cases ?_ (fun b=>?_) a
    · simp
    · simpa using tangent b j
  have v := normal_constraints_force_gauge_velocity (0 : Fin 4) (fun a b=>k a b)
    (ricci4 h x) (fun j=>pderiv4 0 (C j) x) (fun a b=>(sy x iO).inv.apply b a) normal
    (fun i j=>(red x iO i j).trans (congrArg₂ (·+·) (rate i j) (rate j i))) ec
  constructor
  · ext j; exact ic y hy iO j
  · ext j
    have sd := ((gaugeVector_smooth op sm det).contDiffAt (op.mem_nhds iO)).differentiableAt (by simp)
    exact (gaugeVector_jet sd 0 j).trans (v j)

/-- The actual nonlinear ten-component reduced solution is vacuum on a
spacetime neighborhood if its initial gauge and normal Einstein constraints
hold. The scalar and vector constraint equations purely in spatial data are
a separate Gauss–Codazzi identification. -/
theorem ten_vacuum_of_normal_constraints {O : Set Vec4} (op : IsOpen O) (u : Vec4→MetricValues)
    (regular : ContDiffOn ℝ ∞ u O) (dom : ∀x∈O,(x,u x)∈metricDomain)
    (wave : ∀x∈O,WaveEquation reducedPrincipal reducedSource u x)
    (Ω : Set Slice) (oΩ : IsOpen Ω) (p : Slice) (hp : p∈Ω) (ip : initialSlice p∈O)
    (ic : ∀y∈Ω,initialSlice y∈O→∀j,HarmonicReduced.gauge (fun z=>metricMatrix (u z)) j (initialSlice y)=0)
    (time : ∀y∈Ω,initialSlice y∈O→ (reducedPrincipal (initialSlice y,u (initialSlice y))) 0 0<0)
    (space : ∀v:Fin 3→ℝ,v≠0→0<∑i,∑j,reducedPrincipal (initialSlice p,u (initialSlice p)) i.succ j.succ*v i*v j)
    (ec : ∀y∈Ω,initialSlice y∈O→∀j,
      let x := initialSlice y
      let h := fun z=>metricMatrix (u z)
      2*(∑i,((h x)⁻¹) 0 i * ricci4 h x i j) -
        (if j=0 then ∑a,∑b,((h x)⁻¹) a b * ricci4 h x a b else 0)=0) :
    ∀ᶠ x in 𝓝 (initialSlice p),
      (∀ j,HarmonicReduced.gauge (fun z=>metricMatrix (u z)) j x=0) ∧
      ∀i j,ricci4 (fun z=>metricMatrix (u z)) x i j =0 := by
  let h:=fun z=>metricMatrix (u z)
  have sm (a b : Fin 4) : ContDiffOn ℝ ∞ (fun x=>h x a b) O :=
    (EuclideanSpace.proj (metricSlot a b):MetricValues→L[ℝ]ℝ).contDiff.comp_contDiffOn regular
  have det (x) (hx : x∈O) : (h x).det≠0 := dom x hx
  have sy (x : Vec4) (_ : x∈O) : (h x).IsSymm := metricMatrix_symmetric _
  have red:=fun x (hx:x∈O) i j=>reduced_ten_ricci op u regular dom wave hx i j
  have c := gaugeVector_vanishes op sm sy det red Ω oΩ p hp ip (time p hp ip) space
    (fun y hy iO=>velocity_of_constraints op sm sy det red oΩ ic hy iO
      (ne_of_lt (time y hy iO)) (ec y hy iO))
  have cj (j : Fin 4) : HarmonicReduced.gauge h j =ᶠ[𝓝 (initialSlice p)] (fun _=>0) :=
    c.mono fun x ex=>congrArg (fun v:Cov4=>v j) ex
  have df (j : Fin 4) : ∀ᶠ x in 𝓝 (initialSlice p), fderiv ℝ (HarmonicReduced.gauge h j) x=0 := by
    exact ((cj j).fderiv (𝕜:=ℝ)).mono (fun x ex=>by simpa using ex)
  filter_upwards [Filter.eventually_all.2 cj,Filter.eventually_all.2 df,op.mem_nhds ip] with x cx d hx
  refine ⟨cx,fun i j=>?_⟩
  have rr:=red x hx i j
  change 2*ricci4 h x i j = pderiv4 i (HarmonicReduced.gauge h j) x+pderiv4 j (HarmonicReduced.gauge h i) x at rr
  simp only [pderiv4,d i,d j,zero_apply,zero_add] at rr
  exact (mul_eq_zero.mp rr).resolve_left (by norm_num)

end
end TruthMines.BlackHoleUniqueness.HarmonicGauge
