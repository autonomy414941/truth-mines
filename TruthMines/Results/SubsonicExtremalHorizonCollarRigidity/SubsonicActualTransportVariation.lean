/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTransportPolynomialBounds
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedTransport

/-!
# The actual differentiated radial system

The independent transported fields are the generator derivatives
of the inverse basis and connection and their scaled first
derivatives. Both true radial equations are finite polynomials
in the regular geometric fields and the true curvature. The
bounded polynomial derivative and the constant bracket of the
scaled vector fields close the differentiated system without a
second derivative of either the curvature or connection.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

open TruthMines.Core.Geometry.Lorentzian

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

def variationWeight (Γ:E4→ℝ) (z:E):ℝ := SubsonicVariation.l1 (P.variation Γ z)

lemma variationWeight_nonneg (Γ:E4→ℝ) (z:E):0≤P.variationWeight Γ z :=by
  change 0≤∑ s:SubsonicVariationIndex,|P.variation Γ z s|
  exact Finset.sum_nonneg fun _ _=>abs_nonneg _

lemma variation_abs_le (Γ:E4→ℝ) (z:E) (s:SubsonicVariationIndex):
    |P.variation Γ z s|≤P.variationWeight Γ z :=by
  change |P.variation Γ z s|≤∑ r:SubsonicVariationIndex,|P.variation Γ z r|
  exact Finset.single_le_sum (f:=fun r:SubsonicVariationIndex=>|P.variation Γ z r|)
    (fun _ _=>abs_nonneg _) (Finset.mem_univ s)

abbrev Controlled (Γ:E4→ℝ) (K:Set E) (f:E→ℝ):Prop :=
  GeneratorControlled P.V K (fun a y=>c.chartScaledFrame Γ y a) (P.variationWeight Γ) f

lemma controlled_from_flat {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆P.W)
    {f:E→ℝ} (hf:AllGeneratorFlat P.W f)
    (h0:∀ z∈P.V,|D 0 f z|≤P.variationWeight Γ z)
    (h1:∀ z∈P.V,∀ a:I,|c.regularScaledDerivative Γ a (D 0 f) z|≤P.variationWeight Γ z) :
    P.Controlled Γ K f := by
  have hs:=((allGeneratorFlat_iff P.W_open).mp hf).1
  obtain ⟨A,hAb⟩:=hK.exists_bound_of_continuousOn (hs.continuousOn.mono hKW)
  obtain ⟨B,hB,hBb⟩:=finite_continuous_uniform_bound hK
    (f:=fun a=>c.regularScaledDerivative Γ a f)
    (fun a=>(((allGeneratorFlat_iff P.W_open).mp
      (c.regularScaledDerivative_flat hg P.open_U P.W_sub hf a)).1.continuousOn).mono hKW)
  let M:=1+max A 0+B
  have hM:1≤M:=by unfold M;linarith [le_max_right A 0]
  refine ⟨hs.mono inter_subset_left,M,hM,?_⟩
  intro z hz hv
  refine ⟨?_,?_,?_,?_⟩
  · rw [←Real.norm_eq_abs]
    exact (hAb z hz).trans (by unfold M;linarith [le_max_left A 0])
  · intro a
    rw [←c.regularScaledDerivative_eq P.open_U hf hv.1 hv.2 a]
    exact (hBb a z hz).trans (by unfold M;linarith [le_max_right A 0])
  · exact (h0 z hv).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hM (P.variationWeight_nonneg Γ z))
  · intro a
    rw [←c.regularScaledDerivative_eq P.open_U (hf.D P.W_open 0) hv.1 hv.2 a]
    exact (h1 z hv a).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hM (P.variationWeight_nonneg Γ z))

lemma inverseBasis_controlled {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆P.W) (i j:I):
    P.Controlled Γ K (fun z=>P.invBasis Γ z i j) :=
  P.controlled_from_flat hg hK hKW (P.invBasis_flat hg hΩ i j)
    (fun z _=>P.variation_abs_le Γ z (.invBasis i j))
    (fun z _ a=>P.variation_abs_le Γ z (.invBasisD a i j))

lemma connection_controlled {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆P.W) (i a b:I):
    P.Controlled Γ K (fun z=>P.conn Γ i z a b) :=
  P.controlled_from_flat hg hK hKW (P.conn_flat hg hΩ i a b)
    (fun z _=>P.variation_abs_le Γ z (.conn i a b))
    (fun z _ l=>P.variation_abs_le Γ z (.connD l i a b))

lemma curvature_controlled {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆P.W) (a:I) (j:Fin 3→I):
    P.Controlled Γ K (fun z=>P.curv Γ z a j) :=
  P.controlled_from_flat hg hK hKW (P.curv_flat hg hΩ a j)
    (fun z _=>P.variation_abs_le Γ z (.curv a j))
    (fun z _ l=>P.variation_abs_le Γ z (.curvD l a j))

def inverseTransportRhs (Γ:E4→ℝ) (i a:I) (z:E):ℝ :=
  -(∑ b:I,radialBoostConnection a b*P.invBasis Γ z b i)+
    (∑ b:I,P.conn Γ i z a b*(-e 1:E) b)+
    ∑ l:I,scaledStructure 1 i l*P.invBasis Γ z a l

def connectionTransportRhs (Γ:E4→ℝ) (i a b:I) (z:E):ℝ :=
  (∑ l:I,P.conn Γ i z a l*radialBoostConnection l b)-
    (∑ l:I,radialBoostConnection a l*P.conn Γ i z l b)+
    (∑ l:I,scaledStructure 1 i l*P.conn Γ l z a b)+
    ∑ l:I,∑ m:I,P.invBasis Γ z l 1*P.invBasis Γ z m i*P.curv Γ z a ![b,l,m]

lemma inverseTransportRhs_controlled {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆P.W) (i a:I):
    P.Controlled Γ K (P.inverseTransportRhs Γ i a) := by
  have hw:∀ z∈K,z∈P.V→0≤P.variationWeight Γ z := fun z _ _=>P.variationWeight_nonneg Γ z
  have hc (r:ℝ):P.Controlled Γ K (fun _=>r):=GeneratorControlled.const hw r
  have hL:=P.inverseBasis_controlled hg hΩ hK hKW
  have hA:=P.connection_controlled hg hΩ hK hKW
  have hsum {f:I→E→ℝ} (hf:∀ b,P.Controlled Γ K (f b)):
      P.Controlled Γ K (fun z=>∑ b:I,f b z):=
    GeneratorControlled.sum P.V_open hw Finset.univ fun b _=>hf b
  unfold inverseTransportRhs
  exact (( (hsum fun b=>(hc (radialBoostConnection a b)).mul P.V_open hw (hL b i)).neg P.V_open hw).add
    P.V_open (hsum fun b=>(hA i a b).mul P.V_open hw (hc ((-e 1:E) b)))).add
      P.V_open (hsum fun l=>(hc (scaledStructure 1 i l)).mul P.V_open hw (hL a l))

lemma connectionTransportRhs_controlled {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆P.W) (i a b:I):
    P.Controlled Γ K (P.connectionTransportRhs Γ i a b) := by
  have hw:∀ z∈K,z∈P.V→0≤P.variationWeight Γ z := fun z _ _=>P.variationWeight_nonneg Γ z
  have hc (r:ℝ):P.Controlled Γ K (fun _=>r):=GeneratorControlled.const hw r
  have hL:=P.inverseBasis_controlled hg hΩ hK hKW
  have hA:=P.connection_controlled hg hΩ hK hKW
  have hT:=P.curvature_controlled hg hΩ hK hKW
  have hsum {f:I→E→ℝ} (hf:∀ l,P.Controlled Γ K (f l)):
      P.Controlled Γ K (fun z=>∑ l:I,f l z):=
    GeneratorControlled.sum P.V_open hw Finset.univ fun l _=>hf l
  unfold connectionTransportRhs
  exact (((hsum fun l=>(hA i a l).mul P.V_open hw (hc (radialBoostConnection l b))).sub
    P.V_open hw (hsum fun l=>(hc (radialBoostConnection a l)).mul P.V_open hw (hA i l b))).add
      P.V_open (hsum fun l=>(hc (scaledStructure 1 i l)).mul P.V_open hw (hA l a b))).add
      P.V_open (hsum fun l=>hsum fun m=>((hL l 1).mul P.V_open hw (hL m i)).mul P.V_open hw (hT a ![b,l,m]))

lemma inverseTransportRhs_eq {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {z:E} (hz:z∈P.V) (i a:I):
    cylDirection (fun y=>c.chartScaledFrame Γ y 1) (fun y=>P.invBasis Γ y a i) z=
      P.inverseTransportRhs Γ i a z := by
  have h:=congrFun (P.inverseColumn_transport hg hΩ z hz i) a
  have he:(fun y=>P.inverseColumn Γ i y a)=(fun y=>P.invBasis Γ y a i):=
    funext fun y=>P.inverseColumn_entry Γ i a y
  change cylDirection (fun y=>c.chartScaledFrame Γ y 1) _ z=_ at h
  have h0: (-(radialBoostConnection *ᵥ P.inverseColumn Γ i z)+P.conn Γ i z *ᵥ (-e 1)+
        ∑ l:I,scaledStructure 1 i l • P.inverseColumn Γ l z) a=P.inverseTransportRhs Γ i a z:=by
    simp only [inverseTransportRhs,Pi.add_apply,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Matrix.mulVec,dotProduct,P.inverseColumn_entry]
  rw [he,h0] at h
  exact h

lemma connectionTransportRhs_eq {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {z:E} (hz:z∈P.V) (i a b:I):
    cylDirection (fun y=>c.chartScaledFrame Γ y 1) (fun y=>P.conn Γ i y a b) z=
      P.connectionTransportRhs Γ i a b z := by
  have h:=congrFun (congrFun (P.conn_transport_scaled hg hΩ z hz i) a) b
  change cylDirection (fun y=>c.chartScaledFrame Γ y 1) (fun y=>P.conn Γ i y a b) z=_
    at h
  rw [h]
  unfold connectionTransportRhs
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,P.scaledCurvature_from_curv hg z hz.1]

/-- Differentiating an actual radial equation first in the ordinary
generator and then in any scaled direction preserves the uniform
linear estimate. The only commutator is the known constant
generator bracket. -/
lemma differentiatedTransport_controlled {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {K:Set E} {f rhs:E→ℝ}
    (hf:P.Controlled Γ K f) (hR:P.Controlled Γ K rhs)
    (hEq:∀ z∈P.V,cylDirection (fun y=>c.chartScaledFrame Γ y 1) f z=rhs z) :
    ∃ C≥1,∀ z∈K,z∈P.V→
      |cylDirection (fun y=>c.chartScaledFrame Γ y 1) (D 0 f) z|≤C*P.variationWeight Γ z ∧
      (∀ a:I,|cylDirection (fun y=>c.chartScaledFrame Γ y 1)
        (cylDirection (fun y=>c.chartScaledFrame Γ y a) (D 0 f)) z|≤C*P.variationWeight Γ z) := by
  obtain ⟨hf,F,hF,hFb⟩:=hf
  obtain ⟨hR,G,hG,hGb⟩:=hR
  let X:=fun a y=>c.chartScaledFrame Γ y a
  have hX(a:I)(b:I):ContDiffOn ℝ ∞ (fun y=>X a y b) P.V:=
    c.scaledFrameMatrix_smooth hg P.W_sub P.open_U b a
  have hs:∀ z∈P.V,∀ b:I,D 0 (fun y=>X 1 y b) z=0 :=
    fun z hz b=>c.chartScaledFrame_D0_zero hg P.open_U P.W_sub hz.1 hz.2 1 b
  have hfirst:∀ z∈P.V,cylDirection (X 1) (D 0 f) z=D 0 rhs z := by
    intro z hz
    rw [←cylGenerator_commute P.V_open (hX 1) hs hf hz]
    exact D_congr_nhds (by
      filter_upwards [P.V_open.mem_nhds hz] with y hy;exact hEq y hy) 0
  refine ⟨F+G,by linarith,?_⟩
  intro z hz hv
  have hw:=P.variationWeight_nonneg Γ z
  have hFb:=hFb z hz hv
  have hGb:=hGb z hz hv
  refine ⟨?_,?_⟩
  · rw [hfirst z hv]
    exact hGb.2.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) hw)
  · intro a
    have hc:=cylDirection_commutator P.V_open (hX 1) (hX a) (D_smooth P.V_open hf 0) hv
    have hdir:cylDirection (X a) (cylDirection (X 1) (D 0 f)) z=
        cylDirection (X a) (D 0 rhs) z := by
      have he:cylDirection (X 1) (D 0 f)=ᶠ[𝓝 z]D 0 rhs:=by
        filter_upwards [P.V_open.mem_nhds hv] with y hy;exact hfirst y hy
      change (∑ b:I,X a z b*D b (cylDirection (X 1) (D 0 f)) z)=
        ∑ b:I,X a z b*D b (D 0 rhs) z
      exact Finset.sum_congr rfl fun b _=>by rw [D_congr_nhds he b]
    have hbr:cylBracket (X 1) (X a) z=if a=0 then X 0 z else 0 :=by
      rw [c.chartScaledFrame_bracket hg P.open_U P.W_sub hv.1 hv.2]
      by_cases ha:a=0
      · subst a
        simp [scaledStructure,e,Pi.single_apply]
        rfl
      · simp [scaledStructure,ha]
    rw [hdir] at hc
    by_cases ha:a=0
    · have hb:cylDirection (cylBracket (X 1) (X a)) (D 0 f) z=
          cylDirection (X 0) (D 0 f) z :=by
        unfold cylDirection
        rw [hbr,ite_eq_left ha]
      rw [hb] at hc
      have hval:cylDirection (X 1) (cylDirection (X a) (D 0 f)) z=
        cylDirection (X a) (D 0 rhs) z+cylDirection (X 0) (D 0 f) z := by linarith only [hc]
      rw [hval,add_mul]
      exact (abs_add_le _ _).trans (by
        simpa only [add_comm] using add_le_add (hGb.2.2.2 a) (hFb.2.2.2 0))
    · have hb:cylDirection (cylBracket (X 1) (X a)) (D 0 f) z=0 :=by
        unfold cylDirection
        rw [hbr,ite_eq_right ha]
        simp
      rw [hb] at hc
      have hval:cylDirection (X 1) (cylDirection (X a) (D 0 f)) z=
        cylDirection (X a) (D 0 rhs) z:=sub_eq_zero.mp hc
      rw [hval]
      exact (hGb.2.2.2 a).trans (mul_le_mul_of_nonneg_right (by linarith) hw)

inductive TransportedIndex
  | invBasis (i j:I)
  | conn (a i j:I)
  | invBasisD (a i j:I)
  | connD (a b i j:I)
  deriving DecidableEq, Fintype

def TransportedIndex.toVariation : TransportedIndex→SubsonicVariationIndex
  | .invBasis i j=>.invBasis i j
  | .conn a i j=>.conn a i j
  | .invBasisD a i j=>.invBasisD a i j
  | .connD a b i j=>.connD a b i j

def transported (Γ:E4→ℝ) (s:TransportedIndex) (z:E):ℝ :=
  P.variation Γ z s.toVariation

theorem transported_radial_bound {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆P.W) :
    ∃ C≥1,∀ s:TransportedIndex,∀ z∈K,z∈P.V→
      |cylDirection (fun y=>c.chartScaledFrame Γ y 1) (P.transported Γ s) z|≤
        C*P.variationWeight Γ z := by
  let X:=fun y=>c.chartScaledFrame Γ y 1
  have hL(i j:I):∃ C≥1,∀ z∈K,z∈P.V→
      |cylDirection X (D 0 (fun y=>P.invBasis Γ y i j)) z|≤C*P.variationWeight Γ z ∧
      (∀ a:I,|cylDirection X (cylDirection (fun y=>c.chartScaledFrame Γ y a)
        (D 0 (fun y=>P.invBasis Γ y i j))) z|≤C*P.variationWeight Γ z) :=
    P.differentiatedTransport_controlled hg (P.inverseBasis_controlled hg hΩ hK hKW i j)
      (P.inverseTransportRhs_controlled hg hΩ hK hKW j i)
      (fun z hz=>P.inverseTransportRhs_eq hg hΩ hz j i)
  have hA(i a b:I):∃ C≥1,∀ z∈K,z∈P.V→
      |cylDirection X (D 0 (fun y=>P.conn Γ i y a b)) z|≤C*P.variationWeight Γ z ∧
      (∀ l:I,|cylDirection X (cylDirection (fun y=>c.chartScaledFrame Γ y l)
        (D 0 (fun y=>P.conn Γ i y a b))) z|≤C*P.variationWeight Γ z) :=
    P.differentiatedTransport_controlled hg (P.connection_controlled hg hΩ hK hKW i a b)
      (P.connectionTransportRhs_controlled hg hΩ hK hKW i a b)
      (fun z hz=>P.connectionTransportRhs_eq hg hΩ hz i a b)
  have hreplace {f:E→ℝ} (hf:AllGeneratorFlat P.W f) (a:I) {z:E} (hz:z∈P.V):
      cylDirection X (c.regularScaledDerivative Γ a (D 0 f)) z=
      cylDirection X (cylDirection (fun y=>c.chartScaledFrame Γ y a) (D 0 f)) z :=by
    have he:c.regularScaledDerivative Γ a (D 0 f)=ᶠ[𝓝 z]
      cylDirection (fun y=>c.chartScaledFrame Γ y a) (D 0 f):=by
      filter_upwards [P.V_open.mem_nhds hz] with y hy
      exact c.regularScaledDerivative_eq P.open_U (hf.D P.W_open 0) hy.1 hy.2 a
    change (∑ b:I,X z b*D b (c.regularScaledDerivative Γ a (D 0 f)) z)=
      ∑ b:I,X z b*D b (cylDirection (fun y=>c.chartScaledFrame Γ y a) (D 0 f)) z
    exact Finset.sum_congr rfl fun b _=>by rw [D_congr_nhds he b]
  have h(s:TransportedIndex):∃ C≥0,∀ z∈K∩P.V,
      |cylDirection X (P.transported Γ s) z|≤C*P.variationWeight Γ z :=by
    cases s with
    | invBasis i j=>
      obtain ⟨C,hC,h⟩:=hL i j
      exact ⟨C,by linarith,fun z hz=>(h z hz.1 hz.2).1⟩
    | conn a i j=>
      obtain ⟨C,hC,h⟩:=hA a i j
      exact ⟨C,by linarith,fun z hz=>(h z hz.1 hz.2).1⟩
    | invBasisD a i j=>
      obtain ⟨C,hC,h⟩:=hL i j
      refine ⟨C,by linarith,fun z hz=>?_⟩
      change |cylDirection X (c.regularScaledDerivative Γ a (D 0 (fun y=>P.invBasis Γ y i j))) z|≤_
      rw [hreplace (P.invBasis_flat hg hΩ i j) a hz.2]
      exact (h z hz.1 hz.2).2 a
    | connD a b i j=>
      obtain ⟨C,hC,h⟩:=hA b i j
      refine ⟨C,by linarith,fun z hz=>?_⟩
      change |cylDirection X (c.regularScaledDerivative Γ a (D 0 (fun y=>P.conn Γ b y i j))) z|≤_
      rw [hreplace (P.conn_flat hg hΩ b i j) a hz.2]
      exact (h z hz.1 hz.2).2 a
  obtain ⟨C,hC,h⟩:=finite_family_bound (w:=P.variationWeight Γ)
    (fun z _=>P.variationWeight_nonneg Γ z) h
  exact ⟨C,hC,fun s z hz hv=>h s z ⟨hz,hv⟩⟩

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
