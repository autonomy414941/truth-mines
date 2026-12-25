module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.Analytic
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.MarkedComponents
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.SourceRadius
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure

/-! # Complex Wilson expectations of actual finite-link observables

Insert a local observable into the native occupied-face expansion.
The marked components are exactly the ones touching its link support.
After reserving their closed face neighborhood, the remaining Haar
integral is the original partial partition. The sharper cluster-log
surface bound and rooted count give a bound which is uniform in
volume and rank on a common complex disk, for *every* finite support.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Finset MeasureTheory Metric
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {L : Fin 4→ℕ} [∀ i,NeZero (L i)]

local instance : DecidableRel (faceGraph L).Adj := fun _ _=>Classical.propDecidable _

/-- True face roots for a finite link support, counting each face
once even if several marked links occur on it. -/
def sourceFaces (S : Finset (Link4D L)) : Finset (Plaquette4D L) :=
  Finset.univ.filter (fun p=>∃ i : Fin 4,plaquetteEdge p i∈S)

theorem mem_sourceFaces (S : Finset (Link4D L)) (p : Plaquette4D L) :
    p∈sourceFaces S ↔ ∃ i : Fin 4,plaquetteEdge p i∈S := by simp [sourceFaces]

theorem card_sourceFaces_le (S : Finset (Link4D L)) : (sourceFaces S).card≤6*S.card := by
  classical
  have hsub : sourceFaces S⊆S.biUnion (fun e=>(incidentSlots e).image Prod.fst) := by
    intro p hp
    obtain ⟨i,hi⟩ := (mem_sourceFaces S p).mp hp
    refine Finset.mem_biUnion.mpr ⟨plaquetteEdge p i,hi,Finset.mem_image.mpr ⟨(p,i),?_,rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  calc
    _≤(S.biUnion (fun e=>(incidentSlots e).image Prod.fst)).card := Finset.card_le_card hsub
    _≤∑ e∈S,((incidentSlots e).image Prod.fst).card := Finset.card_biUnion_le
    _≤∑ _e∈S,(6:ℕ) := Finset.sum_le_sum fun e _=>
      Finset.card_image_le.trans (incidentSlots_card_le_six e)
    _=_ := by simp [mul_comm]

private theorem outside_disjoint_support {S : Finset (Link4D L)} {U B C : Finset (Plaquette4D L)}
    (hC : C⊆outsideDomain (faceGraph L) U (sourceFaces S) B) :
    Disjoint S (occupiedLinks C) := by
  apply Finset.disjoint_left.mpr
  intro e he heC
  obtain ⟨p,hp,i,hi⟩ := mem_occupiedLinks.mp heC
  have hR : p∈sourceFaces S := (mem_sourceFaces S p).mpr ⟨i,hi.symm▸he⟩
  exact (Finset.mem_sdiff.mp (hC hp)).2 (Finset.mem_union_left _ hR)

private theorem outside_separated {S : Finset (Link4D L)} {U B C : Finset (Plaquette4D L)}
    (hC : C⊆outsideDomain (faceGraph L) U (sourceFaces S) B) :
    separated (faceGraph L) B C :=
  (separated_iff_disjoint_closedNeighbor (faceGraph L)).mpr
    (Finset.disjoint_left.mpr fun p hp hc=>(Finset.mem_sdiff.mp (hC hc)).2 (Finset.mem_union_right _ hp))

private theorem occupiedSourceActivity_union {N : ℕ} (β : ℂ) {S : Finset (Link4D L)}
    {f : GaugeConfig N L→ℂ} (hf : Continuous f) (hS : DependsOn f (S : Set (Link4D L)))
    {B C : Finset (Plaquette4D L)} (hBC : Disjoint B C)
    (hLinks : Disjoint (S∪occupiedLinks B) (occupiedLinks C)) :
    occupiedSourceActivity N β (B∪C) f=
      occupiedSourceActivity N β B f*occupiedActivity N β C := by
  have hDep : DependsOn (fun U=>f U*occupiedProduct β B U) (S∪occupiedLinks B : Finset (Link4D L)) := by
    intro U V h
    change f U*occupiedProduct β B U=f V*occupiedProduct β B V
    rw [hS (fun e he=>h e (Finset.mem_union_left _ he)),
      occupiedProduct_eq_of_agreement β B (fun e he=>h e (Finset.mem_union_right _ he))]
  have hInt : (∫ U,(f U*occupiedProduct β B U)*occupiedProduct β C U ∂configHaar N L)=
      (∫ U,f U*occupiedProduct β B U ∂configHaar N L)*
      (∫ U,occupiedProduct β C U ∂configHaar N L) :=
    integral_mul_linkLocal_eq hLinks (hf.mul (continuous_occupiedProduct β B))
      (continuous_occupiedProduct (N:=N) β C) hDep (dependsOn_occupiedProduct β C)
  rw [occupiedSourceActivity,occupiedSourceActivity,occupiedActivity,←hInt]
  apply integral_congr_ae
  filter_upwards with ω
  rw [occupiedProduct,Finset.prod_union hBC,occupiedProduct,occupiedProduct,mul_assoc]

/-- Exact marked-component decomposition of the actual source
numerator. The background partition is neither a proxy nor an
independence assumption on the interacting Wilson measure. -/
theorem complexWilsonNumerator_marked {N : ℕ} (β : ℂ) (U : Finset (Plaquette4D L))
    {S : Finset (Link4D L)} {f : GaugeConfig N L→ℂ}
    (hf : Continuous f) (hS : DependsOn f (S : Set (Link4D L))) :
    complexWilsonNumerator N β U f=
      ∑ B∈markedSets (faceGraph L) U (sourceFaces S),
        occupiedSourceActivity N β B f*
          complexWilsonPartition N β (outsideDomain (faceGraph L) U (sourceFaces S) B) := by
  classical
  rw [complexWilsonNumerator_eq_sum β U hf,sum_occupied_marked (faceGraph L) U (sourceFaces S)]
  apply Finset.sum_congr rfl
  intro B _
  rw [complexWilsonPartition_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C hc
  have hC := Finset.mem_powerset.mp hc
  have hSep := outside_separated (S:=S) hC
  have hLinks : Disjoint (S∪occupiedLinks B) (occupiedLinks C) :=
    Finset.disjoint_union_left.mpr ⟨outside_disjoint_support hC,separated_faces_disjoint_links hSep⟩
  exact occupiedSourceActivity_union β hf hS hSep.1 hLinks

/-- The actual complex-coupling Wilson expectation in an arbitrary
partial face domain. Theorems below use the zero-free disk. -/
def complexWilsonExpectationAt (N : ℕ) (β : ℂ) (U : Finset (Plaquette4D L))
    (f : GaugeConfig N L→ℂ) : ℂ :=
  complexWilsonNumerator N β U f/complexWilsonPartition N β U

/-- Exact source insertion into the normalized connected logarithm. -/
theorem complexWilsonExpectationAt_marked {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : ‖β‖≤strongCouplingRadius) (U : Finset (Plaquette4D L))
    {S : Finset (Link4D L)} {f : GaugeConfig N L→ℂ}
    (hf : Continuous f) (hS : DependsOn f (S : Set (Link4D L))) :
    complexWilsonExpectationAt N β U f=
      ∑ B∈markedSets (faceGraph L) U (sourceFaces S),
        occupiedSourceActivity N β B f*
          Complex.exp (wilsonClusterLog N β (outsideDomain (faceGraph L) U (sourceFaces S) B)-
            wilsonClusterLog N β U) := by
  rw [complexWilsonExpectationAt,complexWilsonNumerator_marked β U hf hS,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro B _
  rw [Complex.exp_sub,(wilsonClusterLog_correct hN β hβ _).2.2,
    (wilsonClusterLog_correct hN β hβ U).2.2,mul_div_assoc]

/-- The holomorphy of the actual normalized expectation, not merely
of its unnormalized numerator. -/
theorem differentiableOn_complexWilsonExpectationAt {N : ℕ} (hN : 1≤N)
    (U : Finset (Plaquette4D L)) {f : GaugeConfig N L→ℂ} (hf : Continuous f) :
    DifferentiableOn ℂ (fun β=>complexWilsonExpectationAt N β U f) (ball 0 strongCouplingRadius) :=
  (differentiable_complexWilsonNumerator N U hf).differentiableOn.div
    (differentiable_complexWilsonPartition N U).differentiableOn
    (fun z hz=>(wilsonClusterLog_correct hN z (mem_ball_zero_iff.mp hz).le U).1)

private theorem card_outside_deleted (U R B : Finset (Plaquette4D L)) :
    (U\outsideDomain (faceGraph L) U R B).card≤R.card+21*B.card := by
  classical
  have hs : U\outsideDomain (faceGraph L) U R B ⊆ R∪closedNeighborSet (faceGraph L) B := by
    intro p hp
    obtain ⟨hpU,hNo⟩ := Finset.mem_sdiff.mp hp
    by_contra h
    exact hNo (Finset.mem_sdiff.mpr ⟨hpU,h⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (card_closedNeighborSet (faceGraph L) 20 (fun p=>degree_face_le p) B) R.card))

private theorem norm_source_term_le {N : ℕ} (hN : 1≤N) (β : ℂ) (hβ : ‖β‖≤sourceRadius)
    (U R B : Finset (Plaquette4D L)) (f : GaugeConfig N L→ℂ)
    (M : ℝ) (hM : 0≤M) (hf : ∀ ω,‖f ω‖≤M) :
    ‖occupiedSourceActivity N β B f*
      Complex.exp (wilsonClusterLog N β (outsideDomain (faceGraph L) U R B)-
        wilsonClusterLog N β U)‖≤
      (M*Real.exp ((R.card:ℝ)/21))*(4*‖β‖*Real.exp 1)^B.card := by
  have hR : ‖β‖≤1/2 := hβ.trans
    (sourceRadius_le_strongCouplingRadius.trans strongCouplingRadius_le_half)
  have hAct := norm_occupiedSourceActivity_le hN β hR B f M hM hf
  have hLog := norm_log_sub_log_le_source_deleted hN β hβ
    (A:=outsideDomain (faceGraph L) U R B) (B:=U) Finset.sdiff_subset
  have hCard : ((U\outsideDomain (faceGraph L) U R B).card:ℝ)≤
      (R.card:ℝ)+21*(B.card:ℝ) := by exact_mod_cast card_outside_deleted U R B
  have hExp : ‖Complex.exp (wilsonClusterLog N β (outsideDomain (faceGraph L) U R B)-
        wilsonClusterLog N β U)‖≤Real.exp ((R.card:ℝ)/21+(B.card:ℝ)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    exact (Complex.re_le_norm _).trans (by
      rw [norm_sub_rev]
      linarith)
  rw [norm_mul]
  refine (mul_le_mul hAct hExp (norm_nonneg _) (by positivity)).trans_eq ?_
  have he : Real.exp (B.card:ℝ)=(Real.exp 1)^B.card := by
    simpa only [mul_one] using Real.exp_nat_mul (1:ℝ) B.card
  rw [Real.exp_add,he,mul_pow]
  ring

/-- Uniform boundedness of the actual complex Wilson local
expectation on a common disk. The bound depends only on the
observable's sup norm and the number of its genuine link
coordinates, not on the volume or gauge rank. -/
theorem norm_complexWilsonExpectationAt_le {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : ‖β‖≤sourceRadius) (U : Finset (Plaquette4D L))
    {S : Finset (Link4D L)} {f : GaugeConfig N L→ℂ} (hf : Continuous f)
    (hS : DependsOn f (S : Set (Link4D L))) (M : ℝ) (hM : 0≤M)
    (hSup : ∀ ω,‖f ω‖≤M) :
    ‖complexWilsonExpectationAt N β U f‖≤M*Real.exp (12*(S.card:ℝ)) := by
  classical
  let R := sourceFaces S
  let q := 4*‖β‖*Real.exp 1
  have hq : 0≤q := by positivity
  have hSmall : q≤1/800 := source_weight_small β hβ
  have hGeom : (20:ℝ)^2*q<1 := by norm_num; linarith
  have hG : q/(1-(20:ℝ)^2*q)≤1 :=
    (div_le_iff₀ (by linarith)).mpr (by norm_num; linarith)
  have hCard : (R.card:ℝ)≤6*(S.card:ℝ) := by exact_mod_cast card_sourceFaces_le S
  rw [complexWilsonExpectationAt_marked hN β (hβ.trans sourceRadius_le_strongCouplingRadius) U hf hS]
  calc
    _≤∑ B∈markedSets (faceGraph L) U R,
      ‖occupiedSourceActivity N β B f*
        Complex.exp (wilsonClusterLog N β (outsideDomain (faceGraph L) U R B)-wilsonClusterLog N β U)‖ :=
      norm_sum_le _ _
    _≤(M*Real.exp ((R.card:ℝ)/21))*∑ B∈markedSets (faceGraph L) U R,q^B.card := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun B _=>norm_source_term_le hN β hβ U R B f M hM hSup
    _≤(M*Real.exp ((R.card:ℝ)/21))*Real.exp ((R.card:ℝ)*(q/(1-(20:ℝ)^2*q))) :=
      mul_le_mul_of_nonneg_left (marked_weight_sum_le (faceGraph L) 20 (fun p=>degree_face_le p)
        U R q hq hGeom) (by positivity)
    _=M*Real.exp ((R.card:ℝ)/21+(R.card:ℝ)*(q/(1-(20:ℝ)^2*q))) := by rw [mul_assoc,←Real.exp_add]
    _≤M*Real.exp (12*(S.card:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hM
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg (α:=ℝ) R.card)
      nlinarith

/-- On the real axis this exact complex-coupling observable is the
native real Wilson probability integral. -/
theorem complexWilsonExpectationAt_real_univ (N : ℕ) (β : ℝ) (f : GaugeConfig N L→ℂ) :
    complexWilsonExpectationAt N (β:ℂ) (Finset.univ : Finset (Plaquette4D L)) f=
      ∫ U,f U ∂wilsonMeasure N L β := by
  rw [integral_wilsonMeasure_complex,complexWilsonExpectationAt,complexWilsonPartition_real_univ,
    complexWilsonNumerator,wilsonExpectationC]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  rw [complexWilsonProduct_real_univ,mul_comm]

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
