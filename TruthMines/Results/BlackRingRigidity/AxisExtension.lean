/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.ToroidalBandTransport
public import TruthMines.Results.MyersPerryRigidity.PeriodicGerm
import TruthMines.Core.Geometry.Lorentzian.KillingTransport.AnalyticJet
import TruthMines.Core.Analysis.ODE.SmoothFlow
import TruthMines.Core.Analysis.ODE.InvariantFlow
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module

/-! Removal of the ring axis for an actual stationary Killing field.

In this fixed Cartesian chart we use the ordinary first jet, equivalent
to the covariant first jet by the connection coefficients. Differentiating
the actual Killing equation and taking its three cyclic combinations
gives the determined homogeneous linear transport equation. Local
fundamental solutions, rather than a bound on the original field near
the omitted axis, provide the smooth extension. -/

@[expose] public noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology BigOperators
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.BlackRingRigidity

local notation "MP" => TruthMines.Results.MyersPerryRigidity.coords

/-- The genuinely punctured exterior, in the Euclidean model used by the
five-dimensional Killing equation. -/
def axisFreeExterior (ν : ℝ) : Set Vec5 :=
  {x | 1 < rho ν (MP x) ∧ 0 < u2 (MP x)}

private abbrev fullExterior (ν : ℝ) : Set Vec5 := MP ⁻¹' exterior ν

private theorem open_fullExterior {ν : ℝ} (hν : 0 < ν) : IsOpen (fullExterior ν) :=
  (open_exterior hν).preimage (MP).continuous

private theorem open_axisFreeExterior {ν : ℝ} (hν : 0 < ν) : IsOpen (axisFreeExterior ν) := by
  have hu : Continuous (fun x : Vec5 => u2 (MP x)) := by
    unfold u2
    fun_prop
  exact (open_fullExterior hν).inter (isOpen_lt continuous_const hu)

private theorem axisFree_subsetFull (ν : ℝ) : axisFreeExterior ν ⊆ fullExterior ν :=
  fun _ h => h.1

private abbrev KIndex := KillingTransport.JetIndex I
private abbrev KJet := KIndex → ℝ

private def jetProj (a : KIndex) : KJet →ₗ[ℝ] ℝ := LinearMap.proj a

private def ordinaryJet (Z : VecField5) (p : Vec5) : KJet
  | .inl a => Z p a
  | .inr (a,i) => pderiv5 i (fun x => Z x a) p

private theorem field_component_smooth {Z : VecField5} {D : Set Vec5}
    (hZ : ContDiffOn ℝ ∞ Z D) (a : I) :
    ContDiffOn ℝ ∞ (fun p => Z p a) D :=
  (proj5CLM a).contDiff.comp_contDiffOn hZ

private theorem ordinaryJet_smooth {Z : VecField5} {D : Set Vec5} (hD : IsOpen D)
    (hZ : ContDiffOn ℝ ∞ Z D) : ContDiffOn ℝ ∞ (ordinaryJet Z) D := by
  apply contDiffOn_pi.mpr
  rintro (a | ⟨a,i⟩)
  · exact field_component_smooth hZ a
  · exact contDiffOn_pderiv5 hD (field_component_smooth hZ a) i

/-- Terms of the differentiated Killing equation not containing the
second derivatives of the vector field, as a linear map on its first jet. -/
private def forcing (m : Sym2Field5) (p : Vec5) (k i j : I) : KJet →ₗ[ℝ] ℝ :=
  ∑ a : I, ((pderiv5 a (fun x => m x i j) p) • jetProj (.inr (a,k)) +
    (pderiv5 k (pderiv5 a (fun x => m x i j)) p) • jetProj (.inl a) +
    (pderiv5 k (fun x => m x a j) p) • jetProj (.inr (a,i)) +
    (pderiv5 k (fun x => m x i a) p) • jetProj (.inr (a,j)))

private theorem forcing_apply (m : Sym2Field5) (p : Vec5) (k i j : I) (J : KJet) :
    forcing m p k i j J =
      ∑ a : I, ((pderiv5 a (fun x => m x i j) p)*J (.inr (a,k)) +
        (pderiv5 k (pderiv5 a (fun x => m x i j)) p)*J (.inl a) +
        (pderiv5 k (fun x => m x a j) p)*J (.inr (a,i)) +
        (pderiv5 k (fun x => m x i a) p)*J (.inr (a,j))) := by
  simp [forcing,jetProj,smul_eq_mul]

private def loweredSecond (m : Sym2Field5) (p : Vec5) (k i j : I) : KJet →ₗ[ℝ] ℝ :=
  (-(1/2:ℝ)) • (forcing m p k i j+forcing m p i k j-forcing m p j k i)

private def raisedSecond (m : Sym2Field5) (p : Vec5) (k i a : I) : KJet →ₗ[ℝ] ℝ :=
  ∑ j : I, ((m p)⁻¹ a j) • loweredSecond m p k i j

private theorem raisedSecond_apply (m : Sym2Field5) (p : Vec5) (k i a : I) (J : KJet) :
    raisedSecond m p k i a J = ∑ j : I, (m p)⁻¹ a j*loweredSecond m p k i j J := by
  simp [raisedSecond, smul_eq_mul]

private def coordinateJetRate (m : Sym2Field5) (p : Vec5) (k : I) :
    KIndex → KJet →ₗ[ℝ] ℝ
  | .inl a => jetProj (.inr (a,k))
  | .inr (a,i) => raisedSecond m p k i a

private def directionalJetRate (m : Sym2Field5) (p v : Vec5) : KJet →ₗ[ℝ] KJet :=
  LinearMap.pi fun a => ∑ k : I, (v k) • coordinateJetRate m p k a

private theorem directionalJetRate_apply (m : Sym2Field5) (p v : Vec5) (J : KJet) (a : KIndex) :
    directionalJetRate m p v J a = ∑ k : I, v k*coordinateJetRate m p k a J := by
  simp [directionalJetRate,smul_eq_mul]

private theorem partial_sum_products {f g : I → Vec5 → ℝ} {p : Vec5}
    (hf : ∀ a, DifferentiableAt ℝ (f a) p) (hg : ∀ a, DifferentiableAt ℝ (g a) p)
    (k : I) :
    pderiv5 k (fun x => ∑ a : I, f a x*g a x) p =
      ∑ a : I, (pderiv5 k (f a) p*g a p + f a p*pderiv5 k (g a) p) := by
  calc
    pderiv5 k (fun x => ∑ a : I, f a x*g a x) p =
        ∑ a : I, pderiv5 k (fun x => f a x*g a x) p :=
      pderiv5_sum (f:=fun a x => f a x*g a x) Finset.univ (fun a _ => (hf a).mul (hg a)) k
    _ = _ := Finset.sum_congr rfl fun a _ => pderiv5_mul (hf a) (hg a) k

private def weightedSecond (m : Sym2Field5) (Z : VecField5) (p : Vec5) (k i j : I) : ℝ :=
  ∑ a : I, m p a j*pderiv5 k (pderiv5 i (fun x => Z x a)) p

private theorem weightedSecond_comm {m : Sym2Field5} {Z : VecField5} {D : Set Vec5} (hD : IsOpen D)
    (hZ : ContDiffOn ℝ ∞ Z D) {p : Vec5} (hp : p ∈ D) (k i j : I) :
    weightedSecond m Z p k i j = weightedSecond m Z p i k j := by
  unfold weightedSecond
  apply Finset.sum_congr rfl
  intro a _
  rw [show pderiv5 k (pderiv5 i (fun x => Z x a)) p =
      pderiv5 i (pderiv5 k (fun x => Z x a)) p from
    Coordinate.partial_comm basisVec5 hD (field_component_smooth hZ a) hp k i]

private theorem differentiated_killing {m : Sym2Field5} {Z : VecField5} {D : Set Vec5}
    (hD : IsOpen D) (hm : ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) D)
    (hZ : ContDiffOn ℝ ∞ Z D) (hK : IsKillingField5 Z m D)
    {p : Vec5} (hp : p ∈ D) (hsym : (m p).IsSymm) (k i j : I) :
    forcing m p k i j (ordinaryJet Z p)+weightedSecond m Z p k i j+
      weightedSecond m Z p k j i=0 := by
  have hz0 (a : I) : DifferentiableAt ℝ (fun x => Z x a) p :=
    ((field_component_smooth hZ a).contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)
  have hz1 (a l : I) : DifferentiableAt ℝ (pderiv5 l (fun x => Z x a)) p :=
    ((contDiffOn_pderiv5 hD (field_component_smooth hZ a) l).contDiffAt
      (hD.mem_nhds hp)).differentiableAt (by simp)
  have hg0 (a b : I) : DifferentiableAt ℝ (fun x => m x a b) p :=
    ((hm a b).contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)
  have hg1 (l a b : I) : DifferentiableAt ℝ (pderiv5 l (fun x => m x a b)) p :=
    ((contDiffOn_pderiv5 hD (hm a b) l).contDiffAt
      (hD.mem_nhds hp)).differentiableAt (by simp)
  let A := fun x : Vec5 => ∑ a : I, Z x a*pderiv5 a (fun z => m z i j) x
  let B := fun x : Vec5 => ∑ a : I, m x a j*pderiv5 i (fun z => Z z a) x
  let C := fun x : Vec5 => ∑ a : I, m x i a*pderiv5 j (fun z => Z z a) x
  have hA : DifferentiableAt ℝ A p := DifferentiableAt.fun_sum fun a _ => (hz0 a).mul (hg1 a i j)
  have hB : DifferentiableAt ℝ B p := DifferentiableAt.fun_sum fun a _ => (hg0 a j).mul (hz1 a i)
  have hC : DifferentiableAt ℝ C p := DifferentiableAt.fun_sum fun a _ => (hg0 i a).mul (hz1 a j)
  have hAB : DifferentiableAt ℝ (fun x => A x+B x) p := hA.add hB
  have hev : (fun x => lieDerivMetric5 Z m x i j) =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [hD.mem_nhds hp] with x hx
    exact hK x hx i j
  have hder0 := pderiv5_congr_nhds hev k
  rw [pderiv5_const] at hder0
  have hder : pderiv5 k (fun x => A x+B x+C x) p=0 := hder0
  rw [pderiv5_add hAB hC k, pderiv5_add hA hB k] at hder
  have hAeq := partial_sum_products (fun a => hz0 a) (fun a => hg1 a i j) k
  have hBeq := partial_sum_products (fun a => hg0 a j) (fun a => hz1 a i) k
  have hCeq := partial_sum_products (fun a => hg0 i a) (fun a => hz1 a j) k
  change pderiv5 k A p = _ at hAeq
  change pderiv5 k B p = _ at hBeq
  change pderiv5 k C p = _ at hCeq
  rw [hAeq,hBeq,hCeq] at hder
  have hlast : weightedSecond m Z p k j i =
      ∑ a : I, m p i a*pderiv5 k (pderiv5 j (fun z => Z z a)) p := by
    unfold weightedSecond
    exact Finset.sum_congr rfl fun a _ => by rw [hsym.apply i a]
  have hforce : forcing m p k i j (ordinaryJet Z p) =
      (∑ a : I, (pderiv5 k (fun z => Z z a) p*pderiv5 a (fun z => m z i j) p+
        Z p a*pderiv5 k (pderiv5 a (fun z => m z i j)) p))+
      (∑ a : I, pderiv5 k (fun z => m z a j) p*pderiv5 i (fun z => Z z a) p)+
      (∑ a : I, pderiv5 k (fun z => m z i a) p*pderiv5 j (fun z => Z z a) p) := by
    rw [forcing_apply]
    simp only [ordinaryJet, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hforce,hlast,weightedSecond]
  simp only [Finset.sum_add_distrib] at hder ⊢
  linarith only [hder]

private theorem weightedSecond_eq {m : Sym2Field5} {Z : VecField5} {D : Set Vec5}
    (hD : IsOpen D) (hm : ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) D)
    (hZ : ContDiffOn ℝ ∞ Z D) (hK : IsKillingField5 Z m D)
    {p : Vec5} (hp : p ∈ D) (hsym : (m p).IsSymm) (k i j : I) :
    weightedSecond m Z p k i j = loweredSecond m p k i j (ordinaryJet Z p) := by
  have h1 := differentiated_killing hD hm hZ hK hp hsym k i j
  have h2 := differentiated_killing hD hm hZ hK hp hsym i k j
  have h3 := differentiated_killing hD hm hZ hK hp hsym j k i
  rw [weightedSecond_comm hD hZ hp i k j] at h2
  rw [weightedSecond_comm hD hZ hp j k i, weightedSecond_comm hD hZ hp j i k] at h3
  simp only [loweredSecond, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, smul_eq_mul]
  linarith only [h1,h2,h3]

private theorem jet_coordinate_derivative {m : Sym2Field5} {Z : VecField5} {D : Set Vec5}
    (hD : IsOpen D) (hm : ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) D)
    (hZ : ContDiffOn ℝ ∞ Z D) (hK : IsKillingField5 Z m D)
    {p : Vec5} (hp : p ∈ D) (hsym : (m p).IsSymm) (hdet : (m p).det≠0)
    (k : I) (b : KIndex) :
    pderiv5 k (fun x => ordinaryJet Z x b) p=coordinateJetRate m p k b (ordinaryJet Z p) := by
  rcases b with a | ⟨a,i⟩
  · rfl
  · let A : I → ℝ := fun a => pderiv5 k (pderiv5 i (fun x => Z x a)) p
    have hmul (j : I) : (m p).mulVec A j = weightedSecond m Z p k i j := by
      unfold Matrix.mulVec dotProduct weightedSecond
      exact Finset.sum_congr rfl fun b _ => congrArg (fun c => c * A b) (hsym.apply b j)
    have hvec : (m p).mulVec A = fun j => loweredSecond m p k i j (ordinaryJet Z p) := by
      funext j
      rw [hmul,weightedSecond_eq hD hm hZ hK hp hsym]
    have hinv : (m p)⁻¹ * m p = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
    have hA : (m p)⁻¹.mulVec ((m p).mulVec A) = A := by
      rw [Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec]
    rw [hvec] at hA
    change A a=raisedSecond m p k i a (ordinaryJet Z p)
    rw [raisedSecond_apply]
    exact (congrFun hA a).symm

private theorem jet_derivative_along {m : Sym2Field5} {Z : VecField5} {D : Set Vec5}
    (hD : IsOpen D) (hm : ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) D)
    (hZ : ContDiffOn ℝ ∞ Z D) (hK : IsKillingField5 Z m D)
    {γ : ℝ → Vec5} {v : Vec5} {t : ℝ} (ht : γ t ∈ D)
    (hsym : (m (γ t)).IsSymm) (hdet : (m (γ t)).det≠0) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => ordinaryJet Z (γ s))
      (directionalJetRate m (γ t) v (ordinaryJet Z (γ t))) t := by
  apply hasDerivAt_pi.mpr
  intro b
  have hsm : ContDiffOn ℝ ∞ (fun p => ordinaryJet Z p b) D :=
    (contDiffOn_pi.mp (ordinaryJet_smooth hD hZ)) b
  have hd := hasDerivAt_comp_vec5 ((hsm.contDiffAt (hD.mem_nhds ht)).differentiableAt (by simp)) hγ
  rw [directionalJetRate_apply]
  simpa only [jet_coordinate_derivative hD hm hZ hK ht hsym hdet] using hd

-- The fundamental solution runs in a finite product of the same jet
-- spaces. All coefficients are supplied by the actual smooth metric.

private abbrev JetPhase := (Vec5 × Vec5) × KJet
private abbrev Columns := KIndex → KJet
private abbrev FundPhase := (Vec5 × Vec5) × Columns

private def jetDomain (D : Set Vec5) : Set JetPhase := (D ×ˢ univ) ×ˢ univ
private def fundDomain (D : Set Vec5) : Set FundPhase := (D ×ˢ univ) ×ˢ univ

private theorem open_jetDomain {D : Set Vec5} (hD : IsOpen D) : IsOpen (jetDomain D) :=
  (hD.prod isOpen_univ).prod isOpen_univ

private theorem open_fundDomain {D : Set Vec5} (hD : IsOpen D) : IsOpen (fundDomain D) :=
  (hD.prod isOpen_univ).prod isOpen_univ

private theorem directionalRate_smooth {m : Sym2Field5} {D : Set Vec5} (hD : IsOpen D)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun p => m p i j) D) (hdet : ∀ p ∈ D, (m p).det≠0) :
    ContDiffOn ℝ ∞ (fun s : JetPhase => directionalJetRate m s.1.1 s.1.2 s.2) (jetDomain D) := by
  have hpos : ContDiff ℝ ∞ (fun s : JetPhase => s.1.1) := contDiff_fst.comp contDiff_fst
  have hM1 (k i j : I) :
      ContDiffOn ℝ ∞ (fun s : JetPhase => pderiv5 k (fun p => m p i j) s.1.1) (jetDomain D) :=
    (contDiffOn_pderiv5 hD (hm i j) k).comp hpos.contDiffOn (fun _ hs => hs.1.1)
  have hM2 (k l i j : I) :
      ContDiffOn ℝ ∞ (fun s : JetPhase => pderiv5 k (pderiv5 l (fun p => m p i j)) s.1.1)
        (jetDomain D) :=
    (contDiffOn_pderiv5 hD (contDiffOn_pderiv5 hD (hm i j) l) k).comp hpos.contDiffOn
      (fun _ hs => hs.1.1)
  have hI (i j : I) : ContDiffOn ℝ ∞ (fun s : JetPhase => (m s.1.1)⁻¹ i j) (jetDomain D) :=
    (Coordinate.smooth_inv hm hdet i j).comp hpos.contDiffOn (fun _ hs => hs.1.1)
  have hJ (a : KIndex) : ContDiffOn ℝ ∞ (fun s : JetPhase => s.2 a) (jetDomain D) := by
    fun_prop
  have hV (k : I) : ContDiffOn ℝ ∞ (fun s : JetPhase => s.1.2 k) (jetDomain D) := by
    fun_prop
  have hF (k i j : I) : ContDiffOn ℝ ∞ (fun s : JetPhase => forcing m s.1.1 k i j s.2)
      (jetDomain D) := by
    simp only [forcing_apply]
    exact ContDiffOn.sum fun a _ =>
      ((((hM1 a i j).mul (hJ (.inr (a,k)))).add
        ((hM2 k a i j).mul (hJ (.inl a)))).add
        ((hM1 k a j).mul (hJ (.inr (a,i))))).add
        ((hM1 k i a).mul (hJ (.inr (a,j))))
  have hL (k i j : I) : ContDiffOn ℝ ∞ (fun s : JetPhase => loweredSecond m s.1.1 k i j s.2)
      (jetDomain D) := by
    simp only [loweredSecond, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, smul_eq_mul]
    exact contDiffOn_const.mul (((hF k i j).add (hF i k j)).sub (hF j k i))
  have hR (k i a : I) : ContDiffOn ℝ ∞ (fun s : JetPhase => raisedSecond m s.1.1 k i a s.2)
      (jetDomain D) := by
    simp only [raisedSecond_apply]
    exact ContDiffOn.sum fun j _ => (hI a j).mul (hL k i j)
  have hC (k : I) (a : KIndex) : ContDiffOn ℝ ∞
      (fun s : JetPhase => coordinateJetRate m s.1.1 k a s.2) (jetDomain D) := by
    rcases a with a | ⟨a,i⟩
    · exact hJ (.inr (a,k))
    · exact hR k i a
  apply contDiffOn_pi.mpr
  intro a
  simp only [directionalJetRate_apply]
  exact ContDiffOn.sum fun k _ => (hV k).mul (hC k a)

private def jetVF (m : Sym2Field5) (s : JetPhase) : JetPhase :=
  ((s.1.2,0), directionalJetRate m s.1.1 s.1.2 s.2)

private def fundVF (m : Sym2Field5) (s : FundPhase) : FundPhase :=
  ((s.1.2,0), fun b => directionalJetRate m s.1.1 s.1.2 (s.2 b))

private theorem jetVF_smooth {m : Sym2Field5} {D : Set Vec5} (hD : IsOpen D)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun p => m p i j) D) (hdet : ∀ p ∈ D, (m p).det≠0) :
    ContDiffOn ℝ ∞ (jetVF m) (jetDomain D) := by
  have hV : ContDiffOn ℝ ∞ (fun s : JetPhase => (s.1.2,(0:Vec5))) (jetDomain D) := by fun_prop
  exact hV.prodMk (directionalRate_smooth hD hm hdet)

private theorem fundVF_smooth {m : Sym2Field5} {D : Set Vec5} (hD : IsOpen D)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun p => m p i j) D) (hdet : ∀ p ∈ D, (m p).det≠0) :
    ContDiffOn ℝ ∞ (fundVF m) (fundDomain D) := by
  have hV : ContDiffOn ℝ ∞ (fun s : FundPhase => (s.1.2,(0:Vec5))) (fundDomain D) := by fun_prop
  apply hV.prodMk
  apply contDiffOn_pi.mpr
  intro b
  have hF : ContDiff ℝ ∞ (fun s : FundPhase => (s.1,s.2 b)) := by fun_prop
  exact (directionalRate_smooth hD hm hdet).comp hF.contDiffOn (fun _ hs => ⟨hs.1,trivial⟩)

private def identityColumns : Columns := fun b => Pi.single b 1

private def combineMap (J : KJet) (M : Columns) : KJet :=
  ∑ b : KIndex, J b • M b

private theorem combineMap_apply (J : KJet) (M : Columns) :
    combineMap J M=∑ b : KIndex, J b • M b := rfl

private theorem combineMap_smooth (J : KJet) : ContDiff ℝ ∞ (combineMap J) := by
  unfold combineMap
  exact ContDiff.sum fun b _ => (contDiff_apply ℝ (fun _ : KIndex => KJet) b).const_smul (J b)

private theorem combineMap_derivative (J : KJet) {M : ℝ → Columns} {V : Columns} {t : ℝ}
    (h : HasDerivAt M V t) : HasDerivAt (fun s => combineMap J (M s)) (combineMap J V) t := by
  unfold combineMap
  exact HasDerivAt.fun_sum fun b _ => ((hasDerivAt_pi.mp h) b).const_smul (J b)

private theorem combineMap_identity (J : KJet) : combineMap J identityColumns=J := by
  rw [combineMap_apply]
  funext a
  simp [identityColumns,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]

private theorem combineMap_rate (m : Sym2Field5) (p v : Vec5) (J : KJet) (M : Columns) :
    combineMap J (fun b => directionalJetRate m p v (M b)) =
      directionalJetRate m p v (combineMap J M) := by
  simp only [combineMap_apply, map_sum, map_smul]

private def jetVector (J : KJet) : Vec5 := WithLp.toLp 2 (fun a : I => J (.inl a))

private theorem jetVector_smooth : ContDiff ℝ ∞ jetVector := by
  apply (contDiff_piLp 2).mpr
  intro a
  exact contDiff_apply ℝ (fun _ : KIndex => ℝ) (Sum.inl a : KIndex)

private theorem jetVector_ordinary (Z : VecField5) (p : Vec5) : jetVector (ordinaryJet Z p)=Z p := by
  ext a
  rfl

-- Good lines avoid the two-dimensional normal origin. The complement
-- of the single determinant hyperplane is dense.

private def lineDet (q y : Vec5) : ℝ := q 3*y 4-q 4*y 3

private theorem lineDet_add_smul (q y v : Vec5) (t : ℝ) :
    lineDet q (y+t • v)=lineDet q y+t*lineDet q v := by
  simp [lineDet,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

private theorem normal_nonzero {ν : ℝ} {q : Vec5} (hq : q ∈ axisFreeExterior ν) :
    q 3≠0 ∨ q 4≠0 := by
  have h : 0 < q 3^2+q 4^2 := hq.2
  by_contra hn
  push Not at hn
  simp [hn.1,hn.2] at h

private theorem goodLine_dense (q : Vec5) (hq : q 3≠0 ∨ q 4≠0) :
    Dense {y : Vec5 | lineDet q y≠0} := by
  obtain ⟨v,hv⟩ : ∃ v : Vec5, lineDet q v≠0 := by
    rcases hq with h3 | h4
    · refine ⟨basisVec5 4,?_⟩
      simpa [lineDet,basisVec5,PiLp.single_apply] using h3
    · refine ⟨basisVec5 3,?_⟩
      simpa [lineDet,basisVec5,PiLp.single_apply] using h4
  intro y
  by_cases hy : lineDet q y≠0
  · exact subset_closure hy
  · have hy0 : lineDet q y=0 := not_not.mp hy
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let f : ℝ → Vec5 := fun t => y+t • v
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hopen : IsOpen (f ⁻¹' Metric.ball y ε) := Metric.isOpen_ball.preimage hf
    have h0 : (0:ℝ) ∈ f ⁻¹' Metric.ball y ε := by
      change f 0 ∈ Metric.ball y ε
      have hyball : y ∈ Metric.ball y ε := Metric.mem_ball_self hε
      simpa [f] using hyball
    obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hopen 0 h0
    have ht : δ/2 ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
      linarith
    have hb : f (δ/2) ∈ Metric.ball y ε := hsub ht
    refine ⟨f (δ/2),?_,?_⟩
    · change lineDet q (y+(δ/2) • v)≠0
      rw [lineDet_add_smul,hy0,zero_add]
      exact mul_ne_zero (by positivity) hv
    · rw [dist_comm]
      exact hb

private theorem goodLine_offAxis {ν : ℝ} {q y : Vec5} (hy : y ∈ fullExterior ν)
    (hg : lineDet q y≠0) : y ∈ axisFreeExterior ν := by
  refine ⟨hy,?_⟩
  change 0 < y 3^2+y 4^2
  by_contra hn
  push Not at hn
  have h3 : y 3=0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y 4)])
  have h4 : y 4=0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y 3)])
  exact hg (by simp [lineDet,h3,h4])

private theorem fullExterior_closure_axisFree {ν : ℝ} (hν : 0 < ν) :
    fullExterior ν ⊆ closure (axisFreeExterior ν) := by
  let q := basisVec5 3
  have hq : q 3≠0 ∨ q 4≠0 := Or.inl (by simp [q,basisVec5])
  exact (goodLine_dense q hq).open_subset_closure_inter (open_fullExterior hν) |>.trans
    (closure_mono (fun _ h => goodLine_offAxis h.1 h.2))

private theorem goodLine_at_all_times {ν : ℝ} {q y : Vec5} (hq : q ∈ axisFreeExterior ν)
    (hg : lineDet q y≠0) {τ : ℝ} (hτ : 0 < τ) {t : ℝ}
    (ht : q+t • ((1/τ) • (y-q)) ∈ fullExterior ν) :
    q+t • ((1/τ) • (y-q)) ∈ axisFreeExterior ν := by
  by_cases ht0 : t=0
  · simpa [ht0] using hq
  · apply goodLine_offAxis ht
    rw [lineDet_add_smul]
    have hd : lineDet q q=0 := by unfold lineDet; ring
    have he : lineDet q ((1/τ) • (y-q)) = (1/τ)*lineDet q y := by
      simp [lineDet,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
      ring
    rw [hd,he,zero_add]
    exact mul_ne_zero ht0 (mul_ne_zero (one_div_ne_zero hτ.ne') hg)

private def straightPhase (q v : Vec5) (t : ℝ) : Vec5 × Vec5 := (q+t • v,v)

private theorem straightPhase_derivative (q v : Vec5) (t : ℝ) :
    HasDerivAt (straightPhase q v) (v,0) t := by
  have h := (hasDerivAt_id t).smul_const v
  change HasDerivAt (fun s : ℝ => (q+s • v,v)) (v,0) t
  simpa only [one_smul,id_eq] using (h.const_add q).prodMk (hasDerivAt_const t v)

private theorem fundamental_determination {m : Sym2Field5} {D : Set Vec5} (hD : IsOpen D)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun p => m p i j) D)
    (hdet : ∀ p ∈ D, (m p).det≠0)
    {Z : VecField5} {Q : Set Vec5} (hQ : IsOpen Q) (hQD : Q ⊆ D)
    (hZ : ContDiffOn ℝ ∞ Z Q) (hK : IsKillingField5 Z m Q)
    (hsym : ∀ p ∈ D, (m p).IsSymm)
    {q v : Vec5} {δ : ℝ} (hδ : 0 < δ)
    {P : ℝ → FundPhase} (hP0 : P 0=((q,v),identityColumns))
    (hP : ∀ t ∈ Ioo (-δ) δ, P t ∈ fundDomain D ∧ HasDerivAt P (fundVF m (P t)) t)
    (hgood : ∀ t ∈ Ioo (-δ) δ, q+t • v ∈ D → q+t • v ∈ Q) :
    ∀ t ∈ Ioo (-δ) δ, combineMap (ordinaryJet Z q) (P t).2=ordinaryJet Z (q+t • v) := by
  have hposVel : EqOn (fun t => (P t).1) (straightPhase q v) (Ioo (-δ) δ) := by
    let V : Vec5 × Vec5 → Vec5 × Vec5 := fun s => (s.2,0)
    have hs : ContDiffOn ℝ 1 V univ := by unfold V; fun_prop
    have h0 : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
    apply TruthMines.Core.Analysis.ODE.ode_solution_unique_on_Ioo isOpen_univ hs h0
    · intro t ht
      refine ⟨trivial,?_⟩
      exact (ContinuousLinearMap.fst ℝ (Vec5 × Vec5) Columns).hasFDerivAt.comp_hasDerivAt t (hP t ht).2
    · intro t ht
      exact ⟨trivial,straightPhase_derivative q v t⟩
    · rw [hP0]
      simp [straightPhase]
  have hpos (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : (P t).1.1=q+t • v :=
    congrArg Prod.fst (hposVel ht)
  have hvel (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : (P t).1.2=v :=
    congrArg Prod.snd (hposVel ht)
  have hDpath (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : q+t • v ∈ D := by
    rw [← hpos t ht]
    exact (hP t ht).1.1.1
  let Jq := ordinaryJet Z q
  let Y : ℝ → KJet := fun t => combineMap Jq (P t).2
  have hY (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      HasDerivAt Y (directionalJetRate m (q+t • v) v (Y t)) t := by
    have hcol : HasDerivAt (fun s => (P s).2)
        (fun b => directionalJetRate m (P t).1.1 (P t).1.2 ((P t).2 b)) t :=
      (ContinuousLinearMap.snd ℝ (Vec5 × Vec5) Columns).hasFDerivAt.comp_hasDerivAt t (hP t ht).2
    have hcomb : HasDerivAt Y
        (combineMap Jq (fun b => directionalJetRate m (P t).1.1 (P t).1.2 ((P t).2 b))) t :=
      combineMap_derivative Jq hcol
    rw [combineMap_rate,hpos t ht,hvel t ht] at hcomb
    exact hcomb
  let γ : ℝ → Vec5 := fun t => q+t • v
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add q
  have hOrig (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      HasDerivAt (fun s => ordinaryJet Z (γ s))
        (directionalJetRate m (γ t) v (ordinaryJet Z (γ t))) t :=
    jet_derivative_along hQ (fun i j => (hm i j).mono hQD) hZ hK
      (hgood t ht (hDpath t ht)) (hsym _ (hDpath t ht)) (hdet _ (hDpath t ht)) (hγ t)
  have h0 : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  let β₁ : ℝ → JetPhase := fun t => (straightPhase q v t,Y t)
  let β₂ : ℝ → JetPhase := fun t => (straightPhase q v t,ordinaryJet Z (γ t))
  have he : EqOn β₁ β₂ (Ioo (-δ) δ) := by
    apply TruthMines.Core.Analysis.ODE.ode_solution_unique_on_Ioo (open_jetDomain hD)
      ((jetVF_smooth hD hm hdet).of_le (by simp)) h0
    · intro t ht
      refine ⟨⟨⟨hDpath t ht,trivial⟩,trivial⟩,?_⟩
      exact (straightPhase_derivative q v t).prodMk (hY t ht)
    · intro t ht
      refine ⟨⟨⟨hDpath t ht,trivial⟩,trivial⟩,?_⟩
      exact (straightPhase_derivative q v t).prodMk (hOrig t ht)
    · simp [β₁,β₂,Y,Jq,γ,hP0,combineMap_identity]
  intro t ht
  have hh : β₁ t=β₂ t := he ht
  have hh' : Y t=ordinaryJet Z (γ t) := congrArg (fun s : JetPhase => s.2) hh
  exact hh'

-- A small neighborhood has a smooth extension given by the fundamental
-- solution. Its radius is chosen around (p,0,I), independently of the
-- potentially large value of the punctured field at the chosen offset q.

private theorem local_axis_extension {ν : ℝ} (hν : 0 < ν) {m : Sym2Field5}
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) (fullExterior ν))
    (hdet : ∀ p ∈ fullExterior ν, (m p).det≠0)
    (hsym : ∀ p ∈ fullExterior ν, (m p).IsSymm)
    {Z : VecField5} (hZ : ContDiffOn ℝ ∞ Z (axisFreeExterior ν))
    (hK : IsKillingField5 Z m (axisFreeExterior ν)) {p : Vec5} (hp : p ∈ fullExterior ν) :
    ∃ B : Set Vec5, IsOpen B ∧ p ∈ B ∧ B ⊆ fullExterior ν ∧
      ∃ W : VecField5, ContDiffOn ℝ ∞ W B ∧ EqOn W Z (B ∩ axisFreeExterior ν) := by
  let D := fullExterior ν
  let s₀ : FundPhase := ((p,0),identityColumns)
  have hs₀ : s₀ ∈ fundDomain D := ⟨⟨hp,trivial⟩,trivial⟩
  obtain ⟨φ,δ,r,hδ,hr,hball,hmem,hzero,hder,_hfadd,_hsemi,hsmooth⟩ :=
    TruthMines.Core.Analysis.ODE.exists_autonomous_smooth_flow (n:=∞) (by simp) le_rfl
      (open_fundDomain (open_fullExterior hν))
      (fundVF_smooth (open_fullExterior hν) hm hdet) hs₀
  let τ := δ/2
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτmem : τ ∈ Ioo (-δ) δ := by dsimp [τ]; exact ⟨by linarith,by linarith⟩
  let ε := min (r/4) (r*τ/4)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεr : ε ≤ r/4 := min_le_left _ _
  have hετ : ε ≤ r*τ/4 := min_le_right _ _
  let B := Metric.ball p ε
  have hBopen : IsOpen B := Metric.isOpen_ball
  have hpB : p ∈ B := Metric.mem_ball_self hε
  have hBr : B ⊆ Metric.ball p r := by
    intro y hy
    exact (show dist y p < ε from hy).trans_le (by linarith)
  have hBD : B ⊆ D := by
    intro y hy
    have hb : ((y,(0:Vec5)),identityColumns) ∈ Metric.ball s₀ r := by
      change ((y,(0:Vec5)),identityColumns) ∈ Metric.ball ((p,(0:Vec5)),identityColumns) r
      rw [← ball_prod_same,← ball_prod_same]
      exact ⟨⟨hBr hy,Metric.mem_ball_self hr⟩,Metric.mem_ball_self hr⟩
    exact (hball hb).1.1
  obtain ⟨q,hq,hqdist⟩ := Metric.mem_closure_iff.mp (fullExterior_closure_axisFree hν hp) ε hε
  have hqB : q ∈ B := by simpa [B,Metric.mem_ball,dist_comm] using hqdist
  let vel : Vec5 → Vec5 := fun y => (1/τ) • (y-q)
  let init : Vec5 → FundPhase := fun y => ((q,vel y),identityColumns)
  have hinit (y : Vec5) (hy : y ∈ B) : init y ∈ Metric.ball s₀ r := by
    change ((q,vel y),identityColumns) ∈ Metric.ball ((p,(0:Vec5)),identityColumns) r
    rw [← ball_prod_same,← ball_prod_same]
    refine ⟨⟨hBr hqB,?_⟩,Metric.mem_ball_self hr⟩
    have hd : ‖y-q‖ < 2*ε := by
      rw [← dist_eq_norm]
      have h1 : dist y p<ε := hy
      have h2 : dist q p<ε := hqB
      linarith [dist_triangle_right y q p]
    change dist (vel y) 0 < r
    rw [dist_zero_right]
    unfold vel
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hτ),one_div_mul_eq_div]
    apply (div_lt_iff₀ hτ).mpr
    nlinarith
  let W : VecField5 := fun y => jetVector (combineMap (ordinaryJet Z q) (φ τ (init y)).2)
  have hinitSm : ContDiff ℝ ∞ init := by unfold init vel; fun_prop
  have hφSm : ContDiffOn ℝ ∞ (fun y => φ τ (init y)) B :=
    hsmooth.comp ((contDiff_const.prodMk hinitSm).contDiffOn)
      (fun y hy => ⟨hτmem,hinit y hy⟩)
  have hcols : ContDiffOn ℝ ∞ (fun y => (φ τ (init y)).2) B :=
    (show ContDiff ℝ ∞ (fun s : FundPhase => s.2) from contDiff_snd).comp_contDiffOn hφSm
  have hcomb : ContDiffOn ℝ ∞ (fun y => combineMap (ordinaryJet Z q) (φ τ (init y)).2) B :=
    (combineMap_smooth (ordinaryJet Z q)).comp_contDiffOn hcols
  have hW : ContDiffOn ℝ ∞ W B := jetVector_smooth.comp_contDiffOn hcomb
  have hgood (y : Vec5) (hy : y ∈ B) (hg : lineDet q y≠0) : W y=Z y := by
    let P : ℝ → FundPhase := fun t => φ t (init y)
    have hP0 : P 0=((q,vel y),identityColumns) := hzero (hinit y hy)
    have hP (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
        P t ∈ fundDomain D ∧ HasDerivAt P (fundVF m (P t)) t :=
      ⟨hmem ht (hinit y hy),hder ht (hinit y hy)⟩
    have hEq := fundamental_determination (open_fullExterior hν) hm hdet (open_axisFreeExterior hν)
      (axisFree_subsetFull ν) hZ hK hsym hδ hP0 hP
      (fun t _ ht => goodLine_at_all_times hq hg hτ ht) τ hτmem
    have hline : q+τ • vel y=y := by
      unfold vel
      rw [smul_smul,show τ*(1/τ)=1 by field_simp [hτ.ne'],one_smul]
      abel
    change jetVector (combineMap (ordinaryJet Z q) (P τ).2)=Z y
    rw [hEq,hline,jetVector_ordinary]
  let T := B ∩ axisFreeExterior ν
  let S := T ∩ {y : Vec5 | lineDet q y≠0}
  have hTopen : IsOpen T := hBopen.inter (open_axisFreeExterior hν)
  have hS : EqOn W Z S := fun y hy => hgood y hy.1.1 hy.2
  have hclosure : T ⊆ closure S := (goodLine_dense q (normal_nonzero hq)).open_subset_closure_inter hTopen
  refine ⟨B,hBopen,hpB,hBD,W,hW,?_⟩
  exact hS.of_subset_closure (hW.mono inter_subset_left).continuousOn
    (hZ.mono inter_subset_right).continuousOn inter_subset_left hclosure

private theorem continuous_lieMetric {m : Sym2Field5} {D : Set Vec5} (hD : IsOpen D)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun p => m p i j) D)
    {W : VecField5} (hW : ContDiffOn ℝ ∞ W D) (i j : I) :
    ContinuousOn (fun x => lieDerivMetric5 W m x i j) D := by
  unfold lieDerivMetric5
  have h1 : ContDiffOn ℝ ∞
      (fun x => ∑ a : I, W x a*pderiv5 a (fun z => m z i j) x) D :=
    ContDiffOn.sum fun a _ => (field_component_smooth hW a).mul (contDiffOn_pderiv5 hD (hm i j) a)
  have h2 : ContDiffOn ℝ ∞
      (fun x => ∑ a : I, m x a j*pderiv5 i (fun z => W z a) x) D :=
    ContDiffOn.sum fun a _ => (hm a j).mul (contDiffOn_pderiv5 hD (field_component_smooth hW a) i)
  have h3 : ContDiffOn ℝ ∞
      (fun x => ∑ a : I, m x i a*pderiv5 j (fun z => W z a) x) D :=
    ContDiffOn.sum fun a _ => (hm i a).mul (contDiffOn_pderiv5 hD (field_component_smooth hW a) j)
  exact ((h1.add h2).add h3).continuousOn

private theorem extend_axis_field {ν : ℝ} (hν : 0 < ν) {m : Sym2Field5}
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) (fullExterior ν))
    (hdet : ∀ p ∈ fullExterior ν, (m p).det≠0)
    (hsym : ∀ p ∈ fullExterior ν, (m p).IsSymm)
    {Z : VecField5} (hZ : MyersPerryRigidity.StationaryKilling m (axisFreeExterior ν) Z) :
    ∃ W, MyersPerryRigidity.StationaryKilling m (fullExterior ν) W ∧
      EqOn W Z (axisFreeExterior ν) := by
  classical
  let D := fullExterior ν
  let Q := axisFreeExterior ν
  have hD := open_fullExterior hν
  have hQ := open_axisFreeExterior hν
  have hQD : Q ⊆ D := axisFree_subsetFull ν
  have hclosure : D ⊆ closure Q := fullExterior_closure_axisFree hν
  have hloc (p : Vec5) (hp : p ∈ D) :=
    local_axis_extension hν hm hdet hsym hZ.smooth hZ.killing hp
  choose B hBo hpB hBD f hfs hfe using hloc
  let W : VecField5 := fun x => if hx : x ∈ D then f x hx x else Z x
  have hWloc (p : Vec5) (hp : p ∈ D) : EqOn W (f p hp) (B p hp) := by
    intro y hy
    have hyD : y ∈ D := hBD p hp hy
    let T := B p hp ∩ B y hyD
    have hTopen : IsOpen T := (hBo p hp).inter (hBo y hyD)
    have hTclosure : T ⊆ closure (T ∩ Q) := fun z hz =>
      hTopen.inter_closure ⟨hz,hclosure (hBD p hp hz.1)⟩
    have he : EqOn (f p hp) (f y hyD) (T ∩ Q) := by
      intro z hz
      exact (hfe p hp ⟨hz.1.1,hz.2⟩).trans (hfe y hyD ⟨hz.1.2,hz.2⟩).symm
    have he' := he.of_subset_closure ((hfs p hp).mono inter_subset_left).continuousOn
      ((hfs y hyD).mono inter_subset_right).continuousOn inter_subset_left hTclosure
    change (if hyD' : y∈D then f y hyD' y else Z y) = f p hp y
    rw [dite_eq_left hyD]
    exact (he' ⟨hy,hpB y hyD⟩).symm
  have hW : ContDiffOn ℝ ∞ W D := by
    intro p hp
    have he : W =ᶠ[𝓝 p] f p hp := by
      filter_upwards [(hBo p hp).mem_nhds (hpB p hp)] with y hy
      exact hWloc p hp hy
    exact (((hfs p hp).contDiffAt ((hBo p hp).mem_nhds (hpB p hp))).congr_of_eventuallyEq he).contDiffWithinAt
  have hWQ : EqOn W Z Q := by
    intro x hx
    have hxD := hQD hx
    rw [hWloc x hxD (hpB x hxD)]
    exact hfe x hxD ⟨hpB x hxD,hx⟩
  have htrans (t : ℝ) : MapsTo (MyersPerryRigidity.translate t) D D := by
    intro x hx
    change 1 < rho ν (MP (MyersPerryRigidity.translate t x))
    rw [show MP (MyersPerryRigidity.translate t x)=shift t (MP x) from MyersPerryRigidity.coords_translate t x,
      rho_shift]
    exact hx
  have htransQ (t : ℝ) : MapsTo (MyersPerryRigidity.translate t) Q Q := by
    intro x hx
    change 1 < rho ν (MP (MyersPerryRigidity.translate t x)) ∧ 0 < u2 (MP (MyersPerryRigidity.translate t x))
    rw [show MP (MyersPerryRigidity.translate t x)=shift t (MP x) from MyersPerryRigidity.coords_translate t x,
      rho_shift,u2_shift]
    exact hx
  have hstationary : MyersPerryRigidity.stationaryOn W D := by
    intro x hx t
    let Ft : Vec5 → Vec5 := fun y => W (MyersPerryRigidity.translate t y)
    have htSm : ContDiff ℝ ∞ (MyersPerryRigidity.translate t) := by
      unfold MyersPerryRigidity.translate
      fun_prop
    have hFt : ContinuousOn Ft D := (hW.comp htSm.contDiffOn (htrans t)).continuousOn
    have he : EqOn Ft W Q := by
      intro y hy
      change W (MyersPerryRigidity.translate t y)=W y
      rw [hWQ (htransQ t hy),hWQ hy]
      exact hZ.stationary y hy t
    exact he.of_subset_closure hFt hW.continuousOn hQD hclosure hx
  have hkilling : IsKillingField5 W m D := by
    intro x hx i j
    have hL := continuous_lieMetric hD hm hW i j
    have he : EqOn (fun y => lieDerivMetric5 W m y i j) (fun _ => 0) Q := by
      intro y hy
      have hcoord (a : I) : (fun z => W z a) =ᶠ[𝓝 y] (fun z => Z z a) := by
        filter_upwards [hQ.mem_nhds hy] with z hz
        exact congrArg (fun v : Vec5 => v a) (hWQ hz)
      have hd (k a : I) : pderiv5 k (fun z => W z a) y=pderiv5 k (fun z => Z z a) y :=
        pderiv5_congr_nhds (hcoord a) k
      simpa only [lieDerivMetric5, hWQ hy, hd] using hZ.killing y hy i j
    exact he.of_subset_closure hL continuousOn_const hQD hclosure hx
  exact ⟨W,⟨hW,hstationary,hkilling⟩,hWQ⟩

/-- Removal of the actual ring axis by smooth stationary Killing
transport. The original vector field is preserved everywhere off the
axis. No boundedness or regularity across the omitted axis is assumed. -/
theorem stationaryKilling_extend_axis {ν : ℝ} (hν : 0 < ν) (_hν1 : ν < 1)
    {g : MetricField} {U : Set E} (h : StationaryVacuum ν g U)
    {Z : VecField5} (hZ : MyersPerryRigidity.StationaryKilling (g ∘ MP) (axisFreeExterior ν) Z) :
    ∃ W, MyersPerryRigidity.StationaryKilling (g ∘ MP) (MP ⁻¹' exterior ν) W ∧
      EqOn W Z (axisFreeExterior ν) := by
  have hcover : fullExterior ν ⊆ MP ⁻¹' U := fun x hx => h.covers _ (show 1 < rho ν (MP x) from hx).le
  have hm (i j : I) : ContDiffOn ℝ ∞ (fun x : Vec5 => g (MP x) i j) (fullExterior ν) :=
    (h.smooth i j).comp (MP).contDiff.contDiffOn hcover
  have hdet : ∀ p ∈ fullExterior ν, (g (MP p)).det≠0 :=
    fun p hp => (h.determinant _ (hcover hp)).ne
  have hsym : ∀ p ∈ fullExterior ν, (g (MP p)).IsSymm :=
    fun p hp => h.symmetric _ (hcover hp)
  exact extend_axis_field hν hm hdet hsym hZ

end TruthMines.Results.BlackRingRigidity
