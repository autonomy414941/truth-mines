module

public import TruthMines.Results.SubextremalKerrHorizonGluing.GlobalMomentAssembly
public import TruthMines.Results.SubextremalKerrHorizonGluing.LocalWindowAssembly

/-!
# Exact central control on the two charts
-/

@[expose] public section
noncomputable section

open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

/-! ## Exact full torsion forcing when the total potential is constant -/

section FullForceMoment

open Filter Set Topology Finset MeasureTheory
open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

lemma dScalar_sum {ι : Type} (S : Finset ι) (F : ι→Pt2→ℝ) (p : Pt2)
    (h : ∀ i∈S,DifferentiableAt ℝ (F i) p) :
    dScalar (fun q=>∑ i∈S,F i q) p=∑ i∈S,dScalar (F i) p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [dScalar]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [dScalar_add (h i (mem_insert_self _ _))
      (DifferentiableAt.fun_sum (fun j hj=>h j (mem_insert_of_mem hj)))]
    rw [ih (fun j hj=>h j (mem_insert_of_mem hj))]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace WindowPack

variable (pack : WindowPack X s n)

def fullMoment (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) (l r : ℝ) (p : Pt2) : Pt2 :=
  (∫ t in l..r,pack.timeForce a C c x 2 p t,∫ t in l..r,pack.timeForce a C c x 3 p t)

theorem full_moment_exact {a : X→ℝ} {C : Bool→Data X} {lo hi l r : ℝ} (c : Bool) (x : X)
    (hB : (pack.centralBase a C c x).Chart (cylH4 lo hi))
    (hlog : ∀ z∈cylH4 lo hi,(pack.centralBase a C c x).logD 1 z=pack.expense c x z)
    (ht : ∀ z∈cylH4 lo hi,(pack.centralBase a C c x).tr 1 z=1)
    (hl : lo<l) (hr : r<hi) (hlr : l≤r)
    (hlo : ∀ j,l≤(pack.W j).center-1/4) (hhi : ∀ j,(pack.W j).center+1/4≤r)
    {p : Pt2} (hp : normSq2 p<4) (V : Pt2) (M : ℝ)
    (hV : ∑ j : Fin n,pack.nonGradient a C c x j p=V)
    (hM : ∀ q,normSq2 q<4→pack.scalarPotential c x q=M) :
    pack.fullMoment a C c x l r p=V := by
  have hm : pack.fullMoment a C c x l r p=∑ i : Fin n,pack.momentPair a C c x i p := by
    apply Prod.ext
    · simp only [fullMoment,Prod.fst_sum,momentPair]
      exact pack.force_integral c x hB hlog ht hl hr hlr hlo hhi hp 2 (Or.inl rfl)
    · simp only [fullMoment,Prod.snd_sum,momentPair]
      exact pack.force_integral c x hB hlog ht hl hr hlr hlo hhi hp 3 (Or.inr rfl)
  have hd : dScalar (pack.scalarPotential c x) p=0 := by
    have he : pack.scalarPotential c x=ᶠ[𝓝 p] (fun _=>M) := by
      filter_upwards [(Disk.isOpen 4).mem_nhds hp] with q hq using hM q hq
    rw [dScalar_germ he]
    simp [dScalar]
  have hSum : (∑ j : Fin n,dScalar ((pack.W j).potentialAt c x) p)=0 := by
    rw [← dScalar_sum Finset.univ (fun j=>(pack.W j).potentialAt c x) p
      (fun j _=>((pack.W j).potential_C2 c x).differentiable (by norm_num) p)]
    exact hd
  simp only [nonGradient,Finset.sum_sub_distrib,hSum,sub_zero] at hV
  exact hm.trans hV

end WindowPack

end FullForceMoment

/-!
## Smooth Sobolev data for the partitioned target covector

The local inverse acts on the actual chart components multiplied
by the stereographic partition of unity. The extra localizing
cutoff is identically one on the support of that partition.
-/

section PartitionedCovector

open Filter Set Topology
open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℕ} {b : Bool} {U V : Data X}

theorem partitioned_input (hU : CutRep b r U) (hV : CutRep b r V)
    (he : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→U x (halfTurn2 p)= -U x p ∧
      V x (halfTurn2 p)= -V x p) :
    ∃ W : X→Disk.Pair (r+5),ContDiff ℝ ∞ W ∧
      (∀ᶠ x in 𝓝 0,OddInput (by omega) b (W x)) ∧
      ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→
        localCut p*eval (by omega) b p (W x).1=psiStereo2 p*U x p ∧
        localCut p*eval (by omega) b p (W x).2=psiStereo2 p*V x p := by
  obtain ⟨F,hF,hf⟩ := hU.coeff contDiff_psiStereo2
  obtain ⟨G,hG,hg⟩ := hV.coeff contDiff_psiStereo2
  refine ⟨fun x=>(F x,G x),hF.prodMk hG,?_,?_⟩
  · filter_upwards [hf,hg,he] with x hf' hg' he' p hp
    have ht : normSq2 (halfTurn2 p)<4 := by simpa [Disk.norm_turn] using hp
    change eval _ b (halfTurn2 p) (F x)= -eval _ b p (F x) ∧
      eval _ b (halfTurn2 p) (G x)= -eval _ b p (G x)
    rw [hf' _ ht,hf' _ hp,hg' _ ht,hg' _ hp,psiStereo2_halfTurn2,(he' p hp).1,(he' p hp).2]
    constructor <;> ring
  · filter_upwards [hf,hg] with x hf' hg' p hp
    rw [hf' p hp,hg' p hp]
    by_cases h : normSq2 p≤2
    · simp [localCut_one h]
    · simp [psiStereo2_eq_zero_of_ge (le_of_lt (lt_of_not_ge h))]

end PartitionedCovector

/-!
## Exact smooth parametric central optical and torsion control

For arbitrary compatible odd torsion covector data and compatible
even optical budget data, the fourteen compact actual windows
realize the desired integrated torsion force. A single constant
positive lapse offset is the only extra optical cost. The scalar
potential is constant on the sphere. The construction preserves
one extra Sobolev derivative of the shear amplitudes.
-/

open Filter Set Topology Finset MeasureTheory
open Superposition Collar Rotation Correction Pulse Reservoir TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ℕ}

theorem exact_central_control (T : Bool→X→Pt2→Pt2) (D : Bool→Data X)
    (hU : ∀ b,CutRep b r (fun x p=>(T b x p).1))
    (hV : ∀ b,CutRep b r (fun x p=>(T b x p).2))
    (hOdd : ∀ b,∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→
      (T b x (halfTurn2 p)).1= -(T b x p).1 ∧ (T b x (halfTurn2 p)).2= -(T b x p).2)
    (hT : ∀ᶠ x in 𝓝 0,∀ b p,normSq2 p<4→1/4<normSq2 p→
      T b x p=covectorPull p (T (!b) x (stereoTransition2 p)))
    (hD : ∀ b,CutRep b (r+1) (D b))
    (hEven : ∀ b,∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→D b x (halfTurn2 p)=D b x p)
    (hDS : ∀ᶠ x in 𝓝 0,∀ b p,normSq2 p<4→1/4<normSq2 p→
      D (!b) x (stereoTransition2 p)=D b x p) :
    ∃ (L M : ℝ) (P : WindowPack X (r+1) 14),0<L ∧
      (∀ i,(P.W i).EvenAmplitudes) ∧
      (∀ i,-1≤(P.W i).center-1/4 ∧ (P.W i).center+1/4≤14) ∧
      (∀ᶠ x in 𝓝 0,∀ b p,normSq2 p<4→P.opticalBill b x p=L+D b x p ∧ P.scalarPotential b x p=M) ∧
      ∀ (C : Bool→Data X), (∀ b,CutRep b (r+1) (C b))→(∀ b,CutLower b (C b))→
        (∀ᶠ x in 𝓝 0,∀ b p,normSq2 p≠0→C (!b) x (stereoTransition2 p)=C b x p)→
        ∀ᶠ x in 𝓝 0,∀ b p,normSq2 p<4→P.fullMoment (centerStart X) C b x (-1) 14 p=T b x p := by
  have hu (b : Bool) := partitioned_input (hU b) (hV b) (hOdd b)
  choose u hu hOdd' hPart using hu
  have hW (b : Bool) := local_windows b (hu b) (hOdd' b) (localCenter b)
  choose W hW hData using hW
  have hL (b : Bool) (j : Fin 5) : (W b j).center=localCenter b j := (hW b j).2.2.1
  let Q := localPack W hL
  have hQeven (i : Fin 10) : (Q.W i).EvenAmplitudes := by
    refine Fin.addCases (m:=5) (n:=5) ?_ ?_ i
    · intro j; change (localArray W (localIndex false j)).EvenAmplitudes
      rw [localArray_at]; exact (hW false j).2.2.2.2.2
    · intro j; change (localArray W (localIndex true j)).EvenAmplitudes
      rw [localArray_at]; exact (hW true j).2.2.2.2.2
  let E (b : Bool) (x : X) (p : Pt2) := D b x p-Q.opticalBill b x p
  let V (b : Bool) (x : X) (p : Pt2) := (0:ℝ)-Q.scalarPotential b x p
  have hE (b : Bool) : CutRep b (r+1) (E b) := (hD b).sub (Q.opticalBill_cut b)
  have hV' (b : Bool) : CutRep b (r+1) (V b) := (CutRep.const 0).sub (Q.scalarPotential_cut b)
  have hEe (b : Bool) : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→E b x (halfTurn2 p)=E b x p := by
    filter_upwards [hEven b] with x he p hp
    unfold E
    rw [he p hp,Q.opticalBill_even hQeven]
  have hVe (b : Bool) : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→V b x (halfTurn2 p)=V b x p :=
    Eventually.of_forall fun x p _=>by unfold V; rw [Q.scalarPotential_even hQeven]
  let m := (potentialCoefficient 11+potentialCoefficient 12)/2
  have hlt : potentialCoefficient 11<potentialCoefficient 12 := potentialCoefficient_strict (by norm_num)
  have hm₁ (b : Bool) : potentialCoefficient (earlyCenter b)<m := by
    have hh : potentialCoefficient 10<potentialCoefficient 11 := potentialCoefficient_strict (by norm_num)
    cases b <;> simp [earlyCenter,m] <;> linarith
  have hm₂ (b : Bool) : m<potentialCoefficient (lateCenter b) := by
    have hh : potentialCoefficient 12<potentialCoefficient 13 := potentialCoefficient_strict (by norm_num)
    cases b <;> simp [lateCenter,m] <;> linarith
  obtain ⟨L,R,hLp,hR,hRB⟩ := reservoir_windows hm₁ hm₂ hE hV' hEe hVe
  have hRcenter (b : Bool) (j : Fin 2) := (hR b j).2.1
  let P := fullPack W R hL hRcenter
  let M := m/costCoefficient*L
  have hPeven (i : Fin 14) : (P.W i).EvenAmplitudes := by
    refine Fin.addCases (m:=10) (n:=4) ?_ ?_ i
    · intro j
      change (Fin.addCases (m:=10) (n:=4) (motive:=fun _=>SphereWindow X (r+1)) (localArray W)
        (reserveArray R) (Fin.castAdd 4 j)).EvenAmplitudes
      rw [Fin.addCases_left]
      exact hQeven j
    · intro j
      refine Fin.addCases (m:=2) (n:=2) ?_ ?_ j
      · intro k
        change (P.W (reservoirIndex false k)).EvenAmplitudes
        rw [show P.W (reservoirIndex false k)=R false k from fullPack_reservoir W R hL hRcenter false k]
        exact (hR false k).2.2.2.2
      · intro k
        change (P.W (reservoirIndex true k)).EvenAmplitudes
        rw [show P.W (reservoirIndex true k)=R true k from fullPack_reservoir W R hL hRcenter true k]
        exact (hR true k).2.2.2.2
  have hBudget : ∀ᶠ x in 𝓝 0,∀ b p,normSq2 p<4→P.opticalBill b x p=L+D b x p ∧ P.scalarPotential b x p=M := by
    filter_upwards [hRB,hDS] with x hx hd b p hp
    have hES (b : Bool) (p : Pt2) (hp : normSq2 p<4) (hq : 1/4<normSq2 p) :
        E (!b) x (stereoTransition2 p)=E b x p := by
      unfold E
      rw [hd b p hp hq,Q.opticalBill_stereo b x (by linarith : normSq2 p≠0)]
    have hVS (b : Bool) (p : Pt2) (_ : normSq2 p<4) (hq : 1/4<normSq2 p) :
        V (!b) x (stereoTransition2 p)=V b x p := by
      unfold V
      rw [Q.scalarPotential_stereo b x (by linarith : normSq2 p≠0)]
    have hr := reserve_budget_total R (fun b j=>(hR b j).1) x L M hES hVS
      (fun b p hp=>(hx b p hp).2) b hp
    obtain ⟨hc,hv⟩ := full_budget_split W R hL hRcenter b x p
    exact ⟨by rw [hc,hr.1]; unfold E; ring,by rw [hv,hr.2]; unfold V; ring⟩
  refine ⟨L,M,P,hLp,hPeven,fullPack_bounds W R hL hRcenter,hBudget,?_⟩
  intro C hC hp hCS
  have ha : ContDiff ℝ ∞ (centerStart X) := contDiff_const
  have hchart (b : Bool) :=
    P.central_chart (centerPatch b) ha (by norm_num [centerPatch,centerStart]) (hC b) (hp b)
  have hchart' := eventually_all.mpr hchart
  filter_upwards [hchart',hCS,eventually_all.mpr hPart,eventually_all.mpr hOdd',
    eventually_all.mpr hData,hRB,hBudget,hT] with x hchart hCS hpart ho hdata hr hb ht b p hp'
  have hChart (c : Bool) : (P.centralBase (centerStart X) C c x).Chart (cylH4 (-2) 15) :=
    (hchart c).1
  have hLog (c : Bool) (z : Vec4) (hz : z∈cylH4 (-2) 15) :=
    ((hchart c).2 z hz).1
  have hTr (c : Bool) (z : Vec4) (hz : z∈cylH4 (-2) 15) :=
    ((hchart c).2 z hz).2
  have hN := global_nonGradient_sum W R hL hRcenter u x T ht hpart ho
    (fun c j=>⟨(hW c j).1,(hW c j).2.1,(hW c j).2.2.2.1,(hW c j).2.2.2.2.1⟩)
    hdata (fun c j=>⟨(hR c j).1,(hR c j).2.2.1⟩)
    (fun c j p hp=>(hr c p hp).1 j) hCS hChart hLog hTr b hp'
  exact P.full_moment_exact b x (hChart b) (hLog b) (hTr b) (by norm_num) (by norm_num) (by norm_num)
    (fun i=>(fullPack_bounds W R hL hRcenter i).1) (fun i=>(fullPack_bounds W R hL hRcenter i).2)
    hp' (T b x p) M hN (fun q hq=>(hb b q hq).2)

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
