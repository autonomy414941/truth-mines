/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonJetInduction5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Vanishing of every ambient coordinate derivative on an arbitrary
closed-section subset of a smooth coordinate domain. -/
def AmbientFlat5 (U H : Set Vec5) (f : Vec5→ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ ∀ x∈H,∀ L : List (Fin 5),iterPderiv5 L f x=0

namespace AmbientFlat5

lemma pderiv {U H : Set Vec5} (hU : IsOpen U) {f : Vec5→ℝ}
    (hf : AmbientFlat5 U H f) (i : Fin 5) : AmbientFlat5 U H (pderiv5 i f) := by
  refine ⟨contDiffOn_pderiv5_of_isOpen hU hf.1 i,fun x hx L=>?_⟩
  rw [←show iterPderiv5 [i] f=pderiv5 i f from rfl,←iterPderiv5_append]
  exact hf.2 x hx _

lemma congr_on {U H : Set Vec5} (hU : IsOpen U) (hH : H⊆U) {f g : Vec5→ℝ}
    (hf : AmbientFlat5 U H f) (he : EqOn f g U) : AmbientFlat5 U H g := by
  refine ⟨hf.1.congr he.symm,fun x hx L=>?_⟩
  have hev : g=ᶠ[nhds x] f := by
    filter_upwards [hU.mem_nhds (hH hx)] with z hz using (he hz).symm
  rw [iterPderiv5_congr_nhds L hev]
  exact hf.2 x hx L

lemma add {U H : Set Vec5} (hU : IsOpen U) (hH : H⊆U) {f g : Vec5→ℝ}
    (hf : AmbientFlat5 U H f) (hg : AmbientFlat5 U H g) :
    AmbientFlat5 U H (fun z=>f z+g z) := by
  refine ⟨hf.1.add hg.1,fun x hx L=>?_⟩
  rw [iterPderiv5_add hU hf.1 hg.1 L (hH hx),hf.2 x hx L,hg.2 x hx L,add_zero]

lemma sub {U H : Set Vec5} (hU : IsOpen U) (hH : H⊆U) {f g : Vec5→ℝ}
    (hf : AmbientFlat5 U H f) (hg : AmbientFlat5 U H g) :
    AmbientFlat5 U H (fun z=>f z-g z) := by
  refine ⟨hf.1.sub hg.1,fun x hx L=>?_⟩
  rw [iterPderiv5_sub hU hf.1 hg.1 L (hH hx),hf.2 x hx L,hg.2 x hx L,sub_self]

lemma sum {ι : Type*} {U H : Set Vec5} (hU : IsOpen U) (hH : H⊆U)
    (s : Finset ι) {f : ι→Vec5→ℝ} (hf : ∀ i∈s,AmbientFlat5 U H (f i)) :
    AmbientFlat5 U H (fun z=>∑ i∈s,f i z) := by
  refine ⟨ContDiffOn.sum fun i hi=>(hf i hi).1,fun x hx L=>?_⟩
  rw [iterPderiv5_sum s hU (fun i hi=>(hf i hi).1) L (hH hx)]
  exact Finset.sum_eq_zero fun i hi=>(hf i hi).2 x hx L

lemma mul_right {U H : Set Vec5} (hU : IsOpen U) (hH : H⊆U)
    {f g : Vec5→ℝ} (hf : AmbientFlat5 U H f) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    AmbientFlat5 U H (fun z=>f z*g z) := by
  refine ⟨hf.1.mul hg,?_⟩
  intro x hx L
  induction L generalizing f g with
  | nil =>
    change f x*g x=0
    rw [show f x=0 from hf.2 x hx [],zero_mul]
  | cons i M ih =>
    rw [iterPderiv5_cons_mul hU i M hf.1 hg (hH hx)]
    rw [ih (hf.pderiv hU i) hg,ih hf (contDiffOn_pderiv5_of_isOpen hU hg i),add_zero]

lemma mul_left {U H : Set Vec5} (hU : IsOpen U) (hH : H⊆U)
    {f g : Vec5→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : AmbientFlat5 U H g) :
    AmbientFlat5 U H (fun z=>f z*g z) :=
  (hg.mul_right hU hH hf).congr_on hU hH fun _ _=>mul_comm _ _

lemma pderiv_comp5 {U V : Set Vec5} (hU : IsOpen U) (hV : IsOpen V)
    {f : Vec5→ℝ} {Φ : Vec5→Vec5} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V)
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U) (hm : MapsTo Φ U V)
    {x : Vec5} (hx : x∈U) (i : Fin 5) :
    pderiv5 i (f ∘ Φ) x=∑ k : Fin 5,jacobianMat5 Φ x k i*pderiv5 k f (Φ x) := by
  have hdf := (hf.contDiffAt (hV.mem_nhds (hm hx))).differentiableAt (by simp)
  have hdΦ := (hΦ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  unfold pderiv5 Coordinate.partialAlong
  rw [(hdf.hasFDerivAt.comp x hdΦ.hasFDerivAt).fderiv]
  change (fderiv ℝ f (Φ x)) ((fderiv ℝ Φ x) (basisVec5 i))=_
  have hvc (k : Fin 5) : ((fderiv ℝ Φ x) (basisVec5 i)) k=jacobianMat5 Φ x k i := by
    unfold jacobianMat5 Coordinate.jacobian Coordinate.partialAlong
    change _=(fderiv ℝ (proj5CLM k ∘ Φ) x) (basisVec5 i)
    rw [((proj5CLM k).hasFDerivAt.comp x hdΦ.hasFDerivAt).fderiv]
    rfl
  rw [vec5_eq_sum_basis ((fderiv ℝ Φ x) (basisVec5 i)),map_sum]
  exact Finset.sum_congr rfl fun k _=>by rw [map_smul,smul_eq_mul,hvc]

/-- Ambient flatness is coordinate-independent, with no analytic
assumption on the change of variables. -/
lemma comp {U V H K : Set Vec5} (hU : IsOpen U) (hV : IsOpen V)
    (hH : H⊆U) (_hK : K⊆V) {f : Vec5→ℝ} {Φ : Vec5→Vec5}
    (hf : AmbientFlat5 V K f) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U)
    (hm : MapsTo Φ U V) (hA : MapsTo Φ H K) :
    AmbientFlat5 U H (f ∘ Φ) := by
  refine ⟨hf.1.comp hΦ hm,?_⟩
  intro x hx L
  have hStrong (n : ℕ) : ∀ {F : Vec5→ℝ},AmbientFlat5 V K F →
      ∀ {a : Vec5→ℝ},ContDiffOn ℝ (⊤ : ℕ∞) a U →
      ∀ N : List (Fin 5),N.length≤n →
        iterPderiv5 N (fun z=>a z*F (Φ z)) x=0 := by
    induction n with
    | zero =>
      intro F hF a ha N hn
      have he : N=[] := List.length_eq_zero_iff.mp (by omega)
      subst N
      change a x*F (Φ x)=0
      rw [show F (Φ x)=0 from hF.2 _ (hA hx) [],mul_zero]
    | succ n ih =>
      intro F hF a ha N hn
      cases N with
      | nil =>
        change a x*F (Φ x)=0
        rw [show F (Φ x)=0 from hF.2 _ (hA hx) [],mul_zero]
      | cons i M =>
        have hM : M.length≤n := by simpa using hn
        change iterPderiv5 (i::M) (fun z=>a z*(F ∘ Φ) z) x=0
        rw [iterPderiv5_cons_mul hU i M ha (hF.1.comp hΦ hm) (hH hx)]
        change iterPderiv5 M (fun z=>pderiv5 i a z*F (Φ z)) x+
          iterPderiv5 M (fun z=>a z*pderiv5 i (F ∘ Φ) z) x=0
        rw [ih hF (contDiffOn_pderiv5_of_isOpen hU ha i) M hM,zero_add]
        have hev : (fun z=>a z*pderiv5 i (F ∘ Φ) z)=ᶠ[nhds x]
            (fun z=>∑ k : Fin 5,(a z*jacobianMat5 Φ z k i)*pderiv5 k F (Φ z)) := by
          filter_upwards [hU.mem_nhds (hH hx)] with z hz
          rw [pderiv_comp5 hU hV hF.1 hΦ hm hz i,Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _=>by ring
        rw [iterPderiv5_congr_nhds M hev]
        change iterPderiv5 M (fun z=>∑ k : Fin 5,(a z*jacobianMat5 Φ z k i)*(pderiv5 k F ∘ Φ) z) x=0
        rw [iterPderiv5_sum univ hU (fun k _=>
          (ha.mul (contDiffOn_jacobianMat5_entry hU hΦ k i)).mul
            ((hF.pderiv hV k).1.comp hΦ hm)) M (hH hx)]
        exact Finset.sum_eq_zero fun k _=>ih (hF.pderiv hV k)
          (ha.mul (contDiffOn_jacobianMat5_entry hU hΦ k i)) M hM
  have he : (f ∘ Φ)=(fun z=> (1:ℝ)*f (Φ z)) := by ext z; simp
  rw [he]
  exact hStrong L.length hf contDiffOn_const L le_rfl

end AmbientFlat5
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
