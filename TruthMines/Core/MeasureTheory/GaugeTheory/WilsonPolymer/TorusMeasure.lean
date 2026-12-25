module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.Analytic
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.SurfaceCount

/-! # Exact Wilson block product and its normalized logarithm

The partition in a commensurate torus with only the open-block
plaquettes retained is a genuine product of native block partitions.
This is proved from disjoint coordinate Haar marginals and the actual
Wilson holonomies. Normalizing the holomorphic logarithm at zero
gives the corresponding exact additive identity, without a logarithm
branch ambiguity.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Finset MeasureTheory Metric
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {K L : Fin 4→ℕ} [∀ i,NeZero (K i)] [∀ i,NeZero (L i)]

private theorem occupiedLinks_mono {A B : Finset (Plaquette4D L)} (h : A⊆B) :
    occupiedLinks A⊆occupiedLinks B := by
  intro e he
  obtain ⟨p,hp,i,hi⟩ := mem_occupiedLinks.mp he
  exact mem_occupiedLinks.mpr ⟨p,h hp,i,hi⟩

/-- Exact product of partial Wilson partitions on disjoint face sets
with disjoint actual link support. This reuses Haar factorization of
occupied activities rather than adding an assumption on Gibbs links. -/
theorem complexWilsonPartition_union_of_disjoint (N : ℕ) (β : ℂ)
    {A B : Finset (Plaquette4D L)} (hAB : Disjoint A B)
    (hLinks : Disjoint (occupiedLinks A) (occupiedLinks B)) :
    complexWilsonPartition N β (A∪B)=complexWilsonPartition N β A*complexWilsonPartition N β B := by
  classical
  rw [complexWilsonPartition_eq_sum,complexWilsonPartition_eq_sum,complexWilsonPartition_eq_sum,
    Finset.sum_mul_sum,←Finset.sum_product']
  have hC (C : Finset (Plaquette4D L)) (h : C⊆A∪B) : (C∩A)∪(C∩B)=C := by
    rw [←Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr h]
  refine Finset.sum_bij (fun C _=>(C∩A,C∩B)) ?_ ?_ ?_ ?_
  · intro C hc
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro C hc D hd he
    rw [←hC C (Finset.mem_powerset.mp hc),←hC D (Finset.mem_powerset.mp hd)]
    exact congrArg (fun p : Finset (Plaquette4D L) × Finset (Plaquette4D L)=>p.1∪p.2) he
  · intro P hp
    obtain ⟨hX,hY⟩ := Finset.mem_product.mp hp
    have hX := Finset.mem_powerset.mp hX
    have hY := Finset.mem_powerset.mp hY
    refine ⟨P.1∪P.2,Finset.mem_powerset.mpr (Finset.union_subset (hX.trans Finset.subset_union_left)
      (hY.trans Finset.subset_union_right)),?_⟩
    apply Prod.ext
    · ext p
      simp only [Finset.mem_inter,Finset.mem_union]
      constructor
      · rintro ⟨h|h,ha⟩
        · exact h
        · exact False.elim (Finset.disjoint_left.mp hAB ha (hY h))
      · exact fun h=>⟨Or.inl h,hX h⟩
    · ext p
      simp only [Finset.mem_inter,Finset.mem_union]
      constructor
      · rintro ⟨h|h,hb⟩
        · exact False.elim (Finset.disjoint_left.mp hAB (hX h) hb)
        · exact h
      · exact fun h=>⟨Or.inr h,hY h⟩
  · intro C hc
    -- Rewrite only the argument of the left activity, using its two
    -- disjoint native support restrictions.
    have hD : Disjoint (C∩A) (C∩B) :=
      hAB.mono Finset.inter_subset_right Finset.inter_subset_right
    have hL : Disjoint (occupiedLinks (C∩A)) (occupiedLinks (C∩B)) :=
      hLinks.mono (occupiedLinks_mono Finset.inter_subset_right)
        (occupiedLinks_mono Finset.inter_subset_right)
    simpa only [hC C (Finset.mem_powerset.mp hc)] using
      (occupiedActivity_union_of_disjoint (N:=N) β (C∩A) (C∩B) hD hL)

private theorem complexWilsonPartition_empty (N : ℕ) (β : ℂ) :
    complexWilsonPartition N β (∅ : Finset (Plaquette4D L))=1 := by
  simp [complexWilsonPartition]

/-- The actual partition in one retained block equals the native
open-domain partition at every complex coupling. -/
theorem complexWilsonPartition_retainedBlock (N : ℕ) (β : ℂ) (t : Site4D K) :
    complexWilsonPartition N β (retainedBlock (L:=L) t)=complexWilsonPartition N β (openFaces L) := by
  let F := fun U : GaugeConfig N L=>∏ p∈openFaces L,Complex.exp (-β*(plaquetteActionDefect U p:ℂ))
  have hF : Continuous F := continuous_finsetProd _ (fun p _=>
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_plaquetteActionDefect p))))
  have hMP := measurePreserving_blockRestriction (L:=L) N t
  have hInt := integral_map_of_stronglyMeasurable (μ:=configHaar N (blockPeriods K L)) hMP.measurable (f:=F) hF.stronglyMeasurable
  rw [hMP.map_eq] at hInt
  rw [complexWilsonPartition,show complexWilsonPartition N β (openFaces L)=
    ∫ U,F U ∂configHaar N L from rfl,hInt]
  apply integral_congr_ae
  filter_upwards with U
  rw [retainedBlock,Finset.prod_map]
  apply Finset.prod_congr rfl
  intro p hp
  change Complex.exp (-β*(plaquetteActionDefect U (blockFace t p):ℂ))=_
  simp only [F,plaquetteActionDefect,blockFace_holonomy t hp]

private theorem occupiedLinks_biUnion (S : Finset (Site4D K)) :
    occupiedLinks ((S.biUnion (retainedBlock (K:=K) (L:=L))))=
      S.biUnion (fun t=>occupiedLinks (retainedBlock (L:=L) t)) := by
  ext e
  constructor
  · intro he
    obtain ⟨p,hp,i,hi⟩ := mem_occupiedLinks.mp he
    obtain ⟨t,ht,hpt⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨t,ht,mem_occupiedLinks.mpr ⟨p,hpt,i,hi⟩⟩
  · intro he
    obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨p,hp,i,hi⟩ := mem_occupiedLinks.mp he
    exact mem_occupiedLinks.mpr ⟨p,Finset.mem_biUnion.mpr ⟨t,ht,hp⟩,i,hi⟩

private theorem complexWilsonPartition_blocks (N : ℕ) (β : ℂ) (S : Finset (Site4D K)) :
    complexWilsonPartition N β (S.biUnion (retainedBlock (K:=K) (L:=L)))=
      (complexWilsonPartition N β (openFaces L))^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [complexWilsonPartition_empty]
  | @insert t S ht ih =>
    rw [Finset.biUnion_insert,Finset.card_insert_of_notMem ht,pow_succ']
    have hD : Disjoint (retainedBlock (L:=L) t) (S.biUnion (retainedBlock (L:=L))) := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      obtain ⟨s,hs,hps⟩ := Finset.mem_biUnion.mp hq
      exact Finset.disjoint_left.mp (disjoint_retainedBlock (show t≠s from fun h=>ht (by simpa [h] using hs))) hp hps
    have hL : Disjoint (occupiedLinks (retainedBlock (L:=L) t))
        (occupiedLinks (S.biUnion (retainedBlock (L:=L)))) := by
      rw [occupiedLinks_biUnion]
      apply Finset.disjoint_left.mpr
      intro e he hf
      obtain ⟨s,hs,hes⟩ := Finset.mem_biUnion.mp hf
      exact Finset.disjoint_left.mp (disjoint_retainedLinks (show t≠s from fun h=>ht (by simpa [h] using hs))) he hes
    rw [complexWilsonPartition_union_of_disjoint N β hD hL,complexWilsonPartition_retainedBlock,ih]

/-- The exact native block product for the true Haar Wilson partition. -/
theorem complexWilsonPartition_retainedFaces (N : ℕ) (β : ℂ) :
    complexWilsonPartition N β (retainedFaces K L)=
      (complexWilsonPartition N β (openFaces L))^siteVolume K := by
  simpa [retainedFaces,siteVolume] using
    complexWilsonPartition_blocks (L:=L) N β (Finset.univ : Finset (Site4D K))

/-- The exact logarithmic block product in the common physical
strong-coupling disk. There is no choice of logarithm branch. -/
theorem wilsonClusterLog_retainedFaces {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : β∈ball 0 strongCouplingRadius) :
    wilsonClusterLog N β (retainedFaces K L)=
      (siteVolume K:ℂ)*wilsonClusterLog N β (openFaces L) := by
  refine normalized_log_eq (differentiableOn_wilsonClusterLog hN _)
    ((differentiableOn_const _).mul (differentiableOn_wilsonClusterLog hN _))
    (by simp [wilsonClusterLog_zero]) (fun z hz=>?_) hβ
  change Complex.exp (wilsonClusterLog N z (retainedFaces K L))=
    Complex.exp ((siteVolume K:ℂ)*wilsonClusterLog N z (openFaces L))
  have hr := (mem_ball_zero_iff.mp hz).le
  rw [(wilsonClusterLog_correct hN z hr (retainedFaces K L)).2.2,
    Complex.exp_nat_mul,(wilsonClusterLog_correct hN z hr (openFaces L)).2.2,
    complexWilsonPartition_retainedFaces]

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
