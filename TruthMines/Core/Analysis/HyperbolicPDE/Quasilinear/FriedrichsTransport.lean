module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.RegularizedCauchy
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.CoefficientEstimates
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-! # Coupled quasilinear Friedrichs approximants on the physical Sobolev pivot -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ContDiff LineDeriv BesselPotentialSpace SchwartzMap InnerProductSpace
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open RealRegularization
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "μ" => (volume:Measure X)
variable {ι:Type*} [Fintype ι]
local notation "Val" => EuclideanSpace ℝ ι
local notation "Jet" => EuclideanSpace ℝ (Option (Fin 3)×ι)
local notation "Pivot" => Lp Val 2 μ
local notation "Packed" => Lp Jet 2 μ
local notation "Phase" => (ℝ×X)×Val
local notation "Coeffs" => (Fin 3→Val→L[ℝ]Val)×Val

/-- Read the value (none) or a first spatial derivative (some j) of the packed jet. -/
def jetSlot (q:Option (Fin 3)):Jet→L[ℝ]Val:=
  (show Jet→ₗ[ℝ]Val from {
    toFun:=fun z=>WithLp.toLp 2 (fun i:ι=>z (q,i))
    map_add':=fun _ _=>by ext; rfl
    map_smul':=fun _ _=>by ext; rfl }).toContinuousLinearMap

/-- Evaluate the quasilinear principal matrices and source at the value slot; apply the matrices
to the three derivative slots. -/
def spatialTransportRate (A:Fin 3→(ℝ×X)×Val→Val→L[ℝ]Val) (b:(ℝ×X)×Val→Val)
    (p:(ℝ×X)×Jet):Val:=
  (∑j,A j (p.1,jetSlot none p.2) (jetSlot (some j) p.2))+b (p.1,jetSlot none p.2)

private theorem compact_transport_rate
    (A:Fin 3→(ℝ×X)×Val→Val→L[ℝ]Val) (b:(ℝ×X)×Val→Val)
    (sa:∀j,ContDiff ℝ 1 (A j)) (sb:ContDiff ℝ 1 b)
    (a:Fin 3→Val→L[ℝ]Val) (K:Set ((ℝ×X)×Val)) (ck:IsCompact K)
    (outside:∀p∉K,(∀j,A j p=a j) ∧ b p=0) :
    ContDiff ℝ 1 (spatialTransportRate A b) ∧
    ∃(L:Jet→L[ℝ]Val) (Q:Set (ℝ×X)),IsCompact Q ∧
      ∀p∉Q,∀z,spatialTransportRate A b (p,z)=L z := by
  classical
  let π:(ℝ×X)×Jet→(ℝ×X)×Val:=fun p=>(p.1,jetSlot none p.2)
  have sm:ContDiff ℝ 1 π:=contDiff_fst.prodMk ((jetSlot (ι:=ι) none).contDiff.comp (show ContDiff ℝ 1 (Prod.snd:((ℝ×X)×Jet)→Jet) from contDiff_snd))
  let Q:Set (ℝ×X):=Prod.fst '' K
  let L:Jet→L[ℝ]Val:=∑j,(a j).comp (jetSlot (some j))
  refine ⟨?_,L,Q,ck.image continuous_fst,fun p hp z=>?_⟩
  · exact (ContDiff.sum (fun j _=>((sa j).comp sm).clm_apply ((jetSlot (ι:=ι) (some j)).contDiff.comp (show ContDiff ℝ 1 (Prod.snd:((ℝ×X)×Jet)→Jet) from contDiff_snd)))).add (sb.comp sm)
  · have n:(p,jetSlot none z)∉K:=fun h=>hp ⟨_,h,rfl⟩
    have eq:=outside _ n
    simp only [spatialTransportRate,eq.1,eq.2,add_zero,L,_root_.sum_apply,ContinuousLinearMap.comp_apply]

set_option maxHeartbeats 750000 in
/-- Construct the regularized physical transport ODE and its compatible native lifts, with the
uncut rate inside the prescribed state ball. -/
theorem friedrichs_transport_cauchy :
    ∃K:ℝ,0≤K ∧ ∀k:ℕ,2≤k→∀h:ℝ,0<h→∀e:Fin 3→X,
    ∃R:FriedrichsFrame (ι:=ι) e (k+1) (((k+1:ℕ):ℝ)*h*K),
      ∀(A:Fin 3→(ℝ×X)×Val→Val→L[ℝ]Val) (b:(ℝ×X)×Val→Val),
        (∀j,ContDiff ℝ 1 (A j))→ContDiff ℝ 1 b→
        ∀(a:Fin 3→Val→L[ℝ]Val) (Q:Set ((ℝ×X)×Val)),IsCompact Q→
        (∀p∉Q,(∀j,A j p=a j) ∧ b p=0)→∀(r T:ℝ≥0),0<T→∀u₀:Pivot,
        ∃(U G:ℝ→Pivot),U 0=u₀ ∧ ContinuousOn U (Icc (-(T:ℝ)) T) ∧
          ContinuousOn G (Icc (-(T:ℝ)) T) ∧
          (∀t∈Icc (-(T:ℝ)) T,HasDerivWithinAt U (R.state (G t)) (Icc (-(T:ℝ)) T) t) ∧
          (∀t∈Icc (-(T:ℝ)) T,‖U t‖≤r→⇑(G t)=ᵐ[μ] fun x=>spatialTransportRate A b ((t,x),R.jet (U t) x)) ∧
          ∀i (w:Native (k+1)),physical (k+1) w=coordL2 i u₀→
            ∃V:ℝ→Native (k+1),ContDiff ℝ 1 V ∧ V 0=w ∧
              ∀t∈Icc (-(T:ℝ)) T,physical (k+1) (V t)=coordL2 i (U t) ∧
                HasDerivAt V (R.gain (coordinate i (G t))) t := by
  obtain ⟨K,k0,fam⟩:=coupled_friedrichs_jet (ι:=ι)
  refine ⟨K,k0,fun k hk h hh e=>?_⟩
  obtain ⟨⟨S,J,N,con,lift,vals,ders,err,comm⟩,C,bd⟩:=fam k hk h hh e
  refine ⟨⟨S,J,N,con,lift,vals,ders,err,comm⟩,fun A b sa sb a Q cq off R T ht u₀=>?_⟩
  obtain ⟨sf,L,Q',cq',off'⟩:=compact_transport_rate A b sa sb a Q cq off
  obtain ⟨zero,temporal⟩:=localized_jet_bounds (spatialTransportRate A b) sf L Q' cq' off'
  obtain ⟨B,weight,bl,bt⟩:=temporal ((C:ℝ)*R+1)
  have joint (t:ℝ):Continuous (uncurry (fun x z=>spatialTransportRate A b ((t,x),z))) :=
    sf.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  obtain ⟨U,G,iv,cu,cg,du,raw⟩:=regularized_jet_with_source J S C bd R T _ B joint bl zero weight bt u₀
  refine ⟨U,G,iv,cu,cg,du,raw,fun i w hw=>?_⟩
  let P: Native (k+1)→L[ℝ]Lp ℂ 2 μ:=(physical (k+1)).restrictScalars ℝ
  let I:=embed.comp (coordinate i)
  let Z:=N.comp (coordinate i)
  have init:P w=I (U 0):=by rw [iv];exact hw
  have rate (t:ℝ) (ht':t∈Icc (-(T:ℝ)) T):
      HasDerivWithinAt (I ∘ U) (P (Z (G t))) (Icc (-(T:ℝ)) T) t:=by
    have dz:=I.hasFDerivAt.comp_hasDerivWithinAt t (du t ht')
    have rhs:P (Z (G t))=I (S (G t)):=lift (G t) i
    rw [rhs];exact dz
  obtain ⟨V,sv,v0,vrep⟩:=lift_regularized_curve Z P (I ∘ U) G (T:ℝ) (by exact_mod_cast ht) cg w init rate
  exact ⟨V,sv,v0,vrep⟩

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
