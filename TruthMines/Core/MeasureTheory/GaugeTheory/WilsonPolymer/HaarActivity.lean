module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.WindingWitness
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Function.DependsOn

/-! # The actual Wilson active-plaquette activities

For the existing product Haar measure on positive SU(N) links, expand
the **actual** bounded Wilson Boltzmann factors. Occupied components
with disjoint link sets factor by independence of the original link
coordinates, not by any claim of independence of plaquettes under the
Wilson Gibbs measure.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {N : ℕ} {L : Fin 4→ℕ} [∀ μ,NeZero (L μ)]

/-- The genuine normalized fundamental Wilson defect at one positive face. -/
def plaquetteActionDefect (U : GaugeConfig N L) (p : Plaquette4D L) : ℝ :=
  1-(plaquetteHolonomy U p).1.trace.re/(N:ℝ)

theorem plaquetteActionDefect_bounds (hN : 1≤N) (U : GaugeConfig N L) (p : Plaquette4D L) :
    plaquetteActionDefect U p∈Icc (0:ℝ) 2 := by
  have h := abs_re_trace_le_dim_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
  have hNr : (0:ℝ)<N := Nat.cast_pos.mpr (by omega)
  have hLow : -(N:ℝ)≤(plaquetteHolonomy U p).1.trace.re := (abs_le.mp h).1
  have hUp : (plaquetteHolonomy U p).1.trace.re≤(N:ℝ) := (abs_le.mp h).2
  refine ⟨plaquetteDefect_nonneg hN U p,?_⟩
  change 1-(plaquetteHolonomy U p).1.trace.re/(N:ℝ)≤2
  have hDiv : (-1:ℝ)≤(plaquetteHolonomy U p).1.trace.re/(N:ℝ) :=
    (le_div_iff₀ hNr).mpr (by simpa using hLow)
  linarith

theorem continuous_plaquetteActionDefect (p : Plaquette4D L) :
    Continuous (fun U : GaugeConfig N L=>plaquetteActionDefect U p) := by
  apply continuous_const.sub
  apply Continuous.div_const
  exact Complex.continuous_re.comp ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)

/-- The true complex Wilson factor at a positive face, minus its free
value. No character or plaquette independence approximation. -/
def activePlaquette (β : ℂ) (U : GaugeConfig N L) (p : Plaquette4D L) : ℂ :=
  Complex.exp (-β*(plaquetteActionDefect U p:ℂ))-1

theorem continuous_activePlaquette (β : ℂ) (p : Plaquette4D L) :
    Continuous (fun U : GaugeConfig N L=>activePlaquette β U p) :=
  (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_plaquetteActionDefect p)))).sub continuous_const

/-- A uniform complex active-weight bound on a disk, using the standard
complex exponential bound at norm at most one. -/
theorem norm_activePlaquette_le (hN : 1≤N) (β : ℂ) (hβ : ‖β‖≤1/2)
    (U : GaugeConfig N L) (p : Plaquette4D L) :
    ‖activePlaquette β U p‖≤4*‖β‖ := by
  obtain ⟨h₀,h₂⟩ := plaquetteActionDefect_bounds hN U p
  have hnorm : ‖-β*(plaquetteActionDefect U p:ℂ)‖≤2*‖β‖ := by
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀,mul_comm]
    exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
  have hOne : ‖-β*(plaquetteActionDefect U p:ℂ)‖≤1 := hnorm.trans (by linarith)
  exact (Complex.norm_exp_sub_one_le hOne).trans (by linarith)

def occupiedProduct (β : ℂ) (A : Finset (Plaquette4D L)) (U : GaugeConfig N L) : ℂ :=
  ∏ p∈A,activePlaquette β U p

theorem continuous_occupiedProduct (β : ℂ) (A : Finset (Plaquette4D L)) :
    Continuous (occupiedProduct (N:=N) β A) :=
  continuous_finset_prod _ (fun p _=>continuous_activePlaquette β p)

/-- Occupied face activity in the genuine product link Haar measure. -/
def occupiedActivity (N : ℕ) (β : ℂ) (A : Finset (Plaquette4D L)) : ℂ :=
  ∫ U,occupiedProduct β A U ∂configHaar N L

theorem norm_occupiedProduct_le (hN : 1≤N) (β : ℂ) (hβ : ‖β‖≤1/2)
    (A : Finset (Plaquette4D L)) (U : GaugeConfig N L) :
    ‖occupiedProduct β A U‖≤(4*‖β‖)^A.card := by
  rw [occupiedProduct,norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun p _=>norm_activePlaquette_le hN β hβ U p)).trans_eq
    (Finset.prod_const _)

theorem norm_occupiedActivity_le (hN : 1≤N) (β : ℂ) (hβ : ‖β‖≤1/2)
    (A : Finset (Plaquette4D L)) :
    ‖occupiedActivity N β A‖≤(4*‖β‖)^A.card := by
  have hB : ∀ᵐ U ∂configHaar N L, ‖occupiedProduct β A U‖≤(4*‖β‖)^A.card :=
    Filter.Eventually.of_forall (norm_occupiedProduct_le hN β hβ A)
  simpa [occupiedActivity,Measure.real] using norm_integral_le_of_norm_le_const hB

@[simp] theorem occupiedActivity_empty (β : ℂ) :
    occupiedActivity N β (∅ : Finset (Plaquette4D L))=1 := by
  simp [occupiedActivity,occupiedProduct]

/-- The actual link support, forgetting repeated edge occurrences on a
thin torus but retaining all touched coordinate labels. -/
def occupiedLinks (A : Finset (Plaquette4D L)) : Finset (Link4D L) :=
  A.biUnion fun p=>Finset.univ.image (plaquetteEdge p)

theorem mem_occupiedLinks {A : Finset (Plaquette4D L)} {e : Link4D L} :
    e∈occupiedLinks A ↔ ∃ p∈A,∃ i : Fin 4,plaquetteEdge p i=e := by
  simp [occupiedLinks,Finset.mem_biUnion]

theorem occupiedLinks_union (A B : Finset (Plaquette4D L)) :
    occupiedLinks (A∪B)=occupiedLinks A∪occupiedLinks B := by
  ext e
  simp only [mem_occupiedLinks,Finset.mem_union]
  constructor
  · rintro ⟨p,hp,i,hi⟩
    rcases hp with ha|hb
    · exact Or.inl ⟨p,ha,i,hi⟩
    · exact Or.inr ⟨p,hb,i,hi⟩
  · rintro (⟨p,hp,i,hi⟩|⟨p,hp,i,hi⟩)
    · exact ⟨p,Or.inl hp,i,hi⟩
    · exact ⟨p,Or.inr hp,i,hi⟩

theorem plaquetteHolonomy_eq_of_edge_agreement {U V : GaugeConfig N L} (p : Plaquette4D L)
    (h : ∀ i : Fin 4,U (plaquetteEdge p i)=V (plaquetteEdge p i)) :
    plaquetteHolonomy U p=plaquetteHolonomy V p := by
  unfold plaquetteHolonomy
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [plaquetteEdge] at h0 h1 h2 h3
  rw [h0,h1,h2,h3]

theorem occupiedProduct_eq_of_agreement (β : ℂ) (A : Finset (Plaquette4D L))
    {U V : GaugeConfig N L} (h : ∀ e∈occupiedLinks A,U e=V e) :
    occupiedProduct β A U=occupiedProduct β A V := by
  apply Finset.prod_congr rfl
  intro p hp
  have he := plaquetteHolonomy_eq_of_edge_agreement p (fun i=>h _ (mem_occupiedLinks.mpr ⟨p,hp,i,rfl⟩))
  simp [activePlaquette,plaquetteActionDefect,he]

private def extendLinks (K : Finset (Link4D L)) (u : K→SUN N) : GaugeConfig N L :=
  fun e=>if he : e∈K then u ⟨e,he⟩ else 1

private theorem continuous_extendLinks (K : Finset (Link4D L)) :
    Continuous (extendLinks (N:=N) K) := by
  apply continuous_pi
  intro e
  by_cases he : e∈K
  · simp only [extendLinks,he,dif_pos]
    exact continuous_apply (⟨e,he⟩ : K)
  · simp only [extendLinks,he,dif_neg]
    exact continuous_const

/-- The product of occupied factors depends on exactly the indicated
link support (possibly a nonminimal support). -/
theorem dependsOn_occupiedProduct (β : ℂ) (A : Finset (Plaquette4D L)) :
    DependsOn (occupiedProduct (N:=N) β A) (occupiedLinks A : Set (Link4D L)) :=
  fun _ _ h=>occupiedProduct_eq_of_agreement β A h

private theorem linkLocal_restrict (f : GaugeConfig N L→ℂ) (S : Finset (Link4D L))
    (hf : DependsOn f (S : Set (Link4D L))) :
    f=(f ∘ extendLinks S) ∘ (fun U (e : S)=>U e) := by
  funext U
  apply hf
  intro e he
  change e∈S at he
  simp [extendLinks,he]

/-- Independent native Haar coordinates factor continuous functions
with disjoint actual link supports. This includes a marked local
observable times its occupied-face factors. -/
theorem integral_mul_linkLocal_eq {S T : Finset (Link4D L)} (hST : Disjoint S T)
    {f g : GaugeConfig N L→ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfS : DependsOn f (S : Set (Link4D L))) (hgT : DependsOn g (T : Set (Link4D L))) :
    (∫ U,f U*g U ∂configHaar N L)=(∫ U,f U ∂configHaar N L)*(∫ U,g U ∂configHaar N L) := by
  have hPi : iIndepFun (fun e (U : GaugeConfig N L)=>U e) (configHaar N L) := by
    unfold configHaar
    exact iIndepFun_pi (X:=fun _=>id) (fun _=>aemeasurable_id)
  have hInd := hPi.indepFun_finset S T hST (fun e=>measurable_pi_apply e)
  have hInd' := hInd.comp (φ:=f ∘ extendLinks S) (ψ:=g ∘ extendLinks T)
    ((hf.comp (continuous_extendLinks S)).measurable)
    ((hg.comp (continuous_extendLinks T)).measurable)
  rw [←linkLocal_restrict f S hfS,←linkLocal_restrict g T hgT] at hInd'
  exact hInd'.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable

/-- Exact Haar factorization across occupied sets with genuinely
disjoint link coordinates. -/
theorem occupiedActivity_union_of_disjoint (β : ℂ) (A B : Finset (Plaquette4D L))
    (hAB : Disjoint A B) (hLinks : Disjoint (occupiedLinks A) (occupiedLinks B)) :
    occupiedActivity N β (A∪B)=occupiedActivity N β A*occupiedActivity N β B := by
  have hInt := integral_mul_linkLocal_eq hLinks
    (continuous_occupiedProduct (N:=N) β A) (continuous_occupiedProduct (N:=N) β B)
    (dependsOn_occupiedProduct β A) (dependsOn_occupiedProduct β B)
  rw [occupiedActivity,occupiedActivity,occupiedActivity,←hInt]
  apply integral_congr_ae
  filter_upwards with U
  exact Finset.prod_union hAB

/-- An actual Haar coefficient with a marked local observable. -/
def occupiedSourceActivity (N : ℕ) (β : ℂ) (A : Finset (Plaquette4D L))
    (f : GaugeConfig N L→ℂ) : ℂ :=
  ∫ U,f U*occupiedProduct β A U ∂configHaar N L

theorem occupiedSourceActivity_one (N : ℕ) (β : ℂ) (A : Finset (Plaquette4D L)) :
    occupiedSourceActivity N β A (fun _=>1)=occupiedActivity N β A := by
  simp [occupiedSourceActivity,occupiedActivity]

theorem norm_occupiedSourceActivity_le (hN : 1≤N) (β : ℂ) (hβ : ‖β‖≤1/2)
    (A : Finset (Plaquette4D L)) (f : GaugeConfig N L→ℂ)
    (M : ℝ) (hM : 0≤M) (hf : ∀ U,‖f U‖≤M) :
    ‖occupiedSourceActivity N β A f‖≤M*(4*‖β‖)^A.card := by
  have hB : ∀ᵐ U ∂configHaar N L,‖f U*occupiedProduct β A U‖≤M*(4*‖β‖)^A.card :=
    Filter.Eventually.of_forall fun U=>by
      rw [norm_mul]
      exact mul_le_mul (hf U) (norm_occupiedProduct_le hN β hβ A U) (norm_nonneg _) hM
  simpa [occupiedSourceActivity,Measure.real] using norm_integral_le_of_norm_le_const hB

/-- The actual unnormalized source expectation at complex coupling in
the partial Wilson model. -/
def complexWilsonNumerator (N : ℕ) (β : ℂ) (A : Finset (Plaquette4D L))
    (f : GaugeConfig N L→ℂ) : ℂ :=
  ∫ U,f U*(∏ p∈A,Complex.exp (-β*(plaquetteActionDefect U p:ℂ))) ∂configHaar N L

theorem complexWilsonNumerator_eq_sum (β : ℂ) (A : Finset (Plaquette4D L))
    {f : GaugeConfig N L→ℂ} (hf : Continuous f) :
    complexWilsonNumerator N β A f=∑ B∈A.powerset,occupiedSourceActivity N β B f := by
  rw [complexWilsonNumerator]
  simp only [occupiedSourceActivity]
  have hI (B : Finset (Plaquette4D L)) (_ : B∈A.powerset) :
      Integrable (fun U=>f U*occupiedProduct β B U) (configHaar N L) :=
    (hf.mul (continuous_occupiedProduct (N:=N) β B)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [←integral_finsetSum A.powerset hI]
  apply integral_congr_ae
  filter_upwards with U
  simp only [occupiedProduct]
  rw [←Finset.mul_sum,←Finset.prod_one_add]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  simp [activePlaquette]

/-- The exact complex Wilson partition with arbitrary occupied interaction
domain and otherwise independent Haar links. At full domain and real
coupling it is the existing real partition function. -/
def complexWilsonPartition (N : ℕ) (β : ℂ) (A : Finset (Plaquette4D L)) : ℂ :=
  ∫ U : GaugeConfig N L,∏ p∈A,Complex.exp (-β*(plaquetteActionDefect U p:ℂ)) ∂configHaar N L

theorem complexWilsonPartition_eq_sum (β : ℂ) (A : Finset (Plaquette4D L)) :
    complexWilsonPartition N β A=∑ B∈A.powerset,occupiedActivity N β B := by
  have h := complexWilsonNumerator_eq_sum (N:=N) β A (f:=fun _=>1) continuous_const
  simpa [complexWilsonNumerator,complexWilsonPartition,occupiedSourceActivity_one] using h

/-- Pointwise equality with the native real Wilson Boltzmann factor. -/
theorem complexWilsonProduct_real_univ (β : ℝ) (U : GaugeConfig N L) :
    (∏ p : Plaquette4D L,Complex.exp (-(β:ℂ)*(plaquetteActionDefect U p:ℂ)))=
      (boltzmannWeight β U:ℂ) := by
  rw [←Complex.exp_sum]
  rw [boltzmannWeight,Complex.ofReal_exp]
  congr 1
  simp [wilsonAction,plaquetteActionDefect,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_sum,
    Finset.sum_neg_distrib,neg_mul,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    nsmul_eq_mul,mul_comm] <;> ring

theorem complexWilsonPartition_real_univ (β : ℝ) :
    complexWilsonPartition N (β:ℂ) (Finset.univ : Finset (Plaquette4D L))=
      (partitionFunction N L β:ℂ) := by
  unfold complexWilsonPartition partitionFunction
  calc
    _=∫ U : GaugeConfig N L,(boltzmannWeight β U:ℂ) ∂configHaar N L := by
      apply integral_congr_ae
      filter_upwards with U
      exact complexWilsonProduct_real_univ β U
    _=_ := integral_ofReal

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
