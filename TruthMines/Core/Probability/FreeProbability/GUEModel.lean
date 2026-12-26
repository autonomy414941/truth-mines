/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.GaussianWick
public import TruthMines.Core.Probability.FreeProbability.GUEPairingGraphs
public import TruthMines.Core.Probability.FreeProbability.Pairings
public import TruthMines.Core.Probability.FreeProbability.CentralLimit
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.Gram
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContractionAlgebra

/-! # Actual Gaussian unitary ensembles and their joint expected trace limit

The model uses Hermitian symmetrization of independent standard complex Gaussian coordinates, with scale 1/sqrt(2N). The exact finite-dimensional permutation trace expansion and all joint normalized trace limits follow from Wick and the pairing graph theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory MvPolynomial
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianWick
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev GUECoordinates (ι : Type*) (N : ℕ) := ι × Fin N × Fin N

def gueScale (N : ℕ) : ℂ := ((Real.sqrt (2*(N:ℝ)))⁻¹:ℝ)

theorem gueScale_sq (N : ℕ) [NeZero N] : gueScale N^2=(2*(N:ℂ))⁻¹ := by
  unfold gueScale
  rw [← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by positivity),Complex.ofReal_inv]
  push_cast
  rfl

def gueLinear (N : ℕ) (c : ι) (i j : Fin N) : GaussianLinear (GUECoordinates ι N) where
  direct q := if q=(c,i,j) then gueScale N else 0
  conjugate q := if q=(c,j,i) then gueScale N else 0

def gueMatrix (N : ℕ) (z : GUECoordinates ι N→ℂ) (c : ι) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j=>gueScale N*(z (c,i,j)+star (z (c,j,i)))

theorem gueMatrix_hermitian (N : ℕ) (z : GUECoordinates ι N→ℂ) (c : ι) :
    (gueMatrix N z c).IsHermitian := by
  ext i j
  simp [gueMatrix,gueScale,Matrix.conjTranspose_apply,star_add,star_mul,add_comm,mul_comm]

theorem gueLinear_realize (N : ℕ) (z : GUECoordinates ι N→ℂ) (c : ι) (i j : Fin N) :
    realize (gueLinear N c i j).polynomial z = gueMatrix N z c i j := by
  classical
  simp only [realize,GaussianLinear.polynomial,gueLinear,map_sum,map_add,map_mul,eval_C,eval_X,
    gaussianValues,Sum.elim_inl,Sum.elim_inr,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
    mem_univ,ite_true,gueMatrix,mul_add]

theorem gueLinear_covariance (N : ℕ) [NeZero N] (c d : ι) (i j k l : Fin N) :
    (gueLinear N c i j).covariance (gueLinear N d k l) =
      if c=d ∧ i=l ∧ j=k then (N:ℂ)⁻¹ else 0 := by
  classical
  unfold GaussianLinear.covariance gueLinear
  simp only [ite_mul,zero_mul,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,
    Prod.mk.injEq]
  by_cases h : c=d ∧ i=l ∧ j=k
  · obtain ⟨rfl,rfl,rfl⟩ := h
    simp only [and_self,ite_true]
    rw [← sq,gueScale_sq]
    have hn : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
    field_simp <;> norm_num
  · have h' : ¬(c=d ∧ j=k ∧ i=l) := by tauto
    have h₁ : ¬(d=c ∧ l=i ∧ k=j) := by simpa only [eq_comm] using h
    have h₂ : ¬(d=c ∧ k=j ∧ l=i) := by simpa only [eq_comm] using h'
    simp [h,h₁,h₂]

end TruthMines.Core.Probability.GaussianWick

namespace TruthMines.Core.Probability.GaussianWick
open Equiv Matrix TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
variable {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι] [DecidableEq ι]

def colorRespect (P : FullPairing α) (c : α→ι) : Prop :=
  ∀ i,c i=c (pairingPerm P i)
instance (P : FullPairing α) (c : α→ι) : Decidable (colorRespect P c) :=
  Classical.propDecidable _

def traceLinear (N : ℕ) (γ : Equiv.Perm α) (c : α→ι) (x : α→Fin N) (i : α) :
    GaussianLinear (GUECoordinates ι N) := gueLinear N (c i) (x i) (x (γ i))

def tracePolynomial (N : ℕ) (γ : Equiv.Perm α) (c : α→ι) : GPoly (GUECoordinates ι N) :=
  ∑ x : α→Fin N,∏ i,(traceLinear N γ c x i).polynomial

theorem tracePolynomial_realize (N : ℕ) (γ : Equiv.Perm α) (c : α→ι) (z : GUECoordinates ι N→ℂ) :
    realize (tracePolynomial N γ c) z=permTrace (fun i=>gueMatrix N z (c i)) γ := by
  simp only [realize,tracePolynomial,map_sum,map_prod,permTrace,traceLinear]
  apply sum_congr rfl
  intro x _
  apply prod_congr rfl
  intro i _
  exact gueLinear_realize N z _ _ _

theorem pairingWeight_trace (N : ℕ) [NeZero N] (P : FullPairing α)
    (γ : Equiv.Perm α) (c : α→ι) (x : α→Fin N) :
    pairingWeight (traceLinear N γ c x) P=
      if colorRespect P c ∧ x∘(γ*pairingPerm P)=x then ((N:ℂ)⁻¹)^P.val.parts.card else 0 := by
  classical
  by_cases h : colorRespect P c ∧ x∘(γ*pairingPerm P)=x
  · rw [if_pos h,← prod_const]
    apply prod_congr rfl
    intro B hB
    obtain ⟨i,hi⟩ := P.val.nonempty_of_mem_parts hB
    rw [← P.val.part_eq_of_mem hB hi,pair_part,← pairingPerm_apply,blockCovariance_pair,traceLinear,traceLinear,gueLinear_covariance]
    have hfix (j : α) : x (γ (pairingPerm P j))=x j := congrFun h.2 j
    exact if_pos ⟨h.1 i,(hfix i).symm,by simpa [pairingPerm_sq] using hfix (pairingPerm P i)⟩
  · rw [if_neg h]
    have hh : ∃ i, ¬(c i=c (pairingPerm P i) ∧ x i=x (γ (pairingPerm P i))) := by
      by_contra! H
      apply h
      exact ⟨fun i=>(H i).1,funext (fun i=>(H i).2.symm)⟩
    obtain ⟨i,hi⟩ := hh
    apply prod_eq_zero (P.val.part_mem.mpr (mem_univ i))
    rw [pair_part,← pairingPerm_apply,blockCovariance_pair,traceLinear,traceLinear,gueLinear_covariance]
    apply if_neg
    tauto

theorem sum_pairingWeight_trace (N : ℕ) [NeZero N] (P : FullPairing α)
    (γ : Equiv.Perm α) (c : α→ι) :
    (∑ x : α→Fin N,pairingWeight (traceLinear N γ c x) P)=
      if colorRespect P c then
        (N:ℂ)^Nat.card (PairCycleVertex P γ)*((N:ℂ)⁻¹)^P.val.parts.card else 0 := by
  classical
  simp_rw [pairingWeight_trace]
  by_cases hc : colorRespect P c
  · simp only [hc,true_and,ite_true]
    letI : Fintype {x : α→Fin N // x∘(γ*pairingPerm P)=x} := Fintype.ofFinite _
    have he : (∑ x : α→Fin N, if x∘(γ*pairingPerm P)=x then
        ((N:ℂ)⁻¹)^P.val.parts.card else 0) =
        (Nat.card {x : α→Fin N // x∘(γ*pairingPerm P)=x}:ℂ)*((N:ℂ)⁻¹)^P.val.parts.card := by
      rw [← Finset.sum_filter,Finset.sum_subtype (p:=fun x : α→Fin N=>x∘(γ*pairingPerm P)=x)
        (univ.filter (fun x : α→Fin N=>x∘(γ*pairingPerm P)=x)) (by intro x; simp only [mem_filter,mem_univ,true_and])]
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Nat.card_eq_fintype_card]
      all_goals exact inferInstance
    rw [he,Nat.card_congr (TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.fixedColorEquiv (N:=N) (γ*pairingPerm P))]
    haveI : Fintype (PairCycleVertex P γ) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
      Nat.card_eq_fintype_card]
  · simp [hc]

theorem expectation_permTrace (N : ℕ) [NeZero N] (γ : Equiv.Perm α) (c : α→ι) :
    (∫ z,permTrace (fun i=>gueMatrix N z (c i)) γ ∂iidComplexGaussian (GUECoordinates ι N)) =
    ∑ P : FullPairing α, if colorRespect P c then
      (N:ℂ)^Nat.card (PairCycleVertex P γ)*((N:ℂ)⁻¹)^P.val.parts.card else 0 := by
  classical
  simp_rw [← tracePolynomial_realize]
  change expectation (tracePolynomial N γ c)=_
  unfold tracePolynomial
  rw [map_sum]
  simp_rw [gaussian_wick]
  rw [sum_comm]
  exact sum_congr rfl (fun P _=>sum_pairingWeight_trace N P γ c)

end TruthMines.Core.Probability.GaussianWick

namespace TruthMines.Core.Probability.GaussianWick
open Equiv Matrix Filter Topology TruthMines.Core.Probability.FreeProbability
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def gueWordTrace {n : ℕ} (N : ℕ) (c : Fin n→ι) (z : GUECoordinates ι N→ℂ) : ℂ :=
  (N:ℂ)⁻¹*(List.ofFn (fun i=>gueMatrix N z (c i))).prod.trace

theorem gueWordTrace_nonempty {n : ℕ} (h : 0<n) (N : ℕ) (c : Fin n→ι)
    (z : GUECoordinates ι N→ℂ) :
    gueWordTrace N c z=(N:ℂ)⁻¹*permTrace (fun i=>gueMatrix N z (c i)) (finRotate n) := by
  cases n with
  | zero => omega
  | succ n => rw [gueWordTrace,permTrace_finRotate]

theorem pow_inverse_normalize (z : ℂ) (hz : z≠0) {a b : ℕ} (h : a≤b) :
    z^a*(z⁻¹)^b=(z⁻¹)^(b-a) := by
  calc
    _ = z^a*(z⁻¹)^(a+(b-a)) := by rw [Nat.add_sub_of_le h]
    _ = _ := by rw [pow_add,← mul_assoc,← mul_pow,mul_inv_cancel₀ hz,one_pow,one_mul]

theorem gueWordTrace_expectation {n : ℕ} (h : 0<n) (N : ℕ) [NeZero N] (c : Fin n→ι) :
    (∫ z,gueWordTrace N c z ∂iidComplexGaussian (GUECoordinates ι N)) =
      ∑ P : FullPairing (Fin n),if colorRespect P c then
        ((N:ℂ)⁻¹)^(P.val.parts.card+1-Nat.card (PairCycleVertex P (finRotate n))) else 0 := by
  classical
  simp_rw [gueWordTrace_nonempty h]
  rw [integral_const_mul,expectation_permTrace,mul_sum]
  apply sum_congr rfl
  intro P _
  by_cases hc : colorRespect P c
  · rw [if_pos hc,if_pos hc]
    have hz : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
    have hbound := cycleVertices_card_bound P (finRotate n) (pairing_rotate_connected P h)
    rw [show (N:ℂ)⁻¹*((N:ℂ)^Nat.card (PairCycleVertex P (finRotate n))*
        ((N:ℂ)⁻¹)^P.val.parts.card) =
        (N:ℂ)^Nat.card (PairCycleVertex P (finRotate n))*((N:ℂ)⁻¹)^(P.val.parts.card+1)
      by rw [pow_succ]; ring]
    exact pow_inverse_normalize _ hz hbound
  · simp [hc]

local instance {α : Type*} [LinearOrder α] {s : Finset α} (P : Finpartition s) : Decidable (IsNoncrossing P) := Classical.propDecidable _

def deltaCovariance (i j : ι) : ℂ := if i=j then 1 else 0

theorem delta_pairWeight {α : Type*} [LinearOrder α] (c : α→ι) {a b : α} (hne : a≠b) :
    pairWeight deltaCovariance c {a,b}=deltaCovariance (c a) (c b) := by
  classical
  by_cases hab : a≤b
  · unfold pairWeight
    rw [Finset.sort_insert (·≤·) (by simpa using hab) (by simpa using hne),Finset.sort_singleton]
  · have hba : b≤a := le_of_not_ge hab
    rw [pair_comm]
    unfold pairWeight
    rw [Finset.sort_insert (·≤·) (by simpa using hba) (by simpa using hne.symm),Finset.sort_singleton]
    simp [deltaCovariance,eq_comm]

private theorem semicircularMoment_pairings {α : Type*} [LinearOrder α] (s : Finset α)
    (c : α→ι) : semicircularMoment deltaCovariance s c=
      ∑ P : NCPairing s,∏ B∈P.val.val.parts,pairWeight deltaCovariance c B := by
  classical
  unfold semicircularMoment
  rw [← Finset.sum_filter,Finset.sum_subtype (p:=fun P : NCPartition s=>∀ B∈P.val.parts,B.card=2) _ (by simp)]

theorem semicircularMoment_eq_colored_pairing_sum {n : ℕ} (c : Fin n→ι) :
    semicircularMoment deltaCovariance univ c=
      ∑ P : FullPairing (Fin n),if IsNoncrossing P.val ∧ colorRespect P c then 1 else 0 := by
  classical
  rw [semicircularMoment_pairings]
  let e : NCPairing (univ : Finset (Fin n)) ≃ {P : FullPairing (Fin n) // IsNoncrossing P.val} :=
    ⟨fun P=>⟨⟨P.val.val,P.property⟩,P.val.property⟩,fun P=>⟨⟨P.val.val,P.property⟩,P.val.property⟩,
      fun _=>rfl,fun _=>rfl⟩
  have hsplit : ∀ P : FullPairing (Fin n),(if IsNoncrossing P.val ∧ colorRespect P c then (1:ℂ) else 0)=
      if IsNoncrossing P.val then (if colorRespect P c then 1 else 0) else 0 := by
    intro P; by_cases h : IsNoncrossing P.val <;> simp [h]
  simp_rw [hsplit]
  conv_rhs => rw [← Finset.sum_filter,Finset.sum_subtype
    (p:=fun P : FullPairing (Fin n)=>IsNoncrossing P.val)
    (univ.filter (fun P : FullPairing (Fin n)=>IsNoncrossing P.val))
    (by intro P; simp only [mem_filter,mem_univ,true_and])]
  -- Compare the weight of each noncrossing pairing with its color indicator.
  have he : (∑ P : NCPairing (univ : Finset (Fin n)),∏ B∈P.val.val.parts,pairWeight deltaCovariance c B) =
      ∑ P : {P : FullPairing (Fin n) // IsNoncrossing P.val}, if colorRespect P.val c then 1 else 0 := by
    apply Fintype.sum_equiv e
    intro P
    change (∏ B∈P.val.val.parts,pairWeight deltaCovariance c B) =
      if colorRespect ⟨P.val.val,P.property⟩ c then 1 else 0
    let Q : FullPairing (Fin n) := ⟨P.val.val,P.property⟩
    change (∏ B∈Q.val.parts,pairWeight deltaCovariance c B) = if colorRespect Q c then 1 else 0
    by_cases h : colorRespect Q c
    · rw [if_pos h]
      apply prod_eq_one
      intro B hB
      obtain ⟨i,hi⟩ := Q.val.nonempty_of_mem_parts hB
      rw [← Q.val.part_eq_of_mem hB hi,pair_part,← pairingPerm_apply,delta_pairWeight c
        (show i≠pairingPerm Q i from (partner_ne Q i).symm),deltaCovariance,if_pos (h i)]
    · rw [if_neg h]
      unfold colorRespect at h
      push Not at h
      obtain ⟨i,hi⟩ := h
      apply prod_eq_zero (Q.val.part_mem.mpr (mem_univ i))
      rw [pair_part,← pairingPerm_apply,delta_pairWeight c
        (show i≠pairingPerm Q i from (partner_ne Q i).symm),deltaCovariance,if_neg hi]
  exact he

theorem gueWordTrace_expected_limit {n : ℕ} (c : Fin n→ι) :
    Tendsto (fun N : ℕ => ∫ z,gueWordTrace (N+1) c z ∂iidComplexGaussian (GUECoordinates ι (N+1)))
      atTop (𝓝 (semicircularMoment deltaCovariance univ c)) := by
  classical
  cases n with
  | zero =>
    have he : ∀ N, (∫ z,gueWordTrace (N+1) c z ∂iidComplexGaussian (GUECoordinates ι (N+1)))=1 := by
      intro N
      have hz : ((N+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero N
      simpa [gueWordTrace,Matrix.trace_one] using (inv_mul_cancel₀ hz)
    simp_rw [he]
    -- Empty pairing contributes exactly one.
    rw [semicircularMoment_eq_colored_pairing_sum]
    have hp (P : FullPairing (Fin 0)) : P.val.parts=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hB
      exact P.val.ne_empty hB (Finset.subset_empty.mp (by simpa using P.val.subset hB))
    let P : FullPairing (Fin 0) := ⟨⊥,by simp⟩
    haveI : Unique (FullPairing (Fin 0)) := ⟨⟨P⟩,fun Q=>Subtype.ext (Finpartition.ext ((hp Q).trans (hp P).symm))⟩
    rw [Fintype.sum_unique]
    have hnc : IsNoncrossing (default : FullPairing (Fin 0)).val := by intro a; exact a.elim0
    have hcr : colorRespect (default : FullPairing (Fin 0)) c := by intro i; exact i.elim0
    rw [if_pos ⟨hnc,hcr⟩]
    exact tendsto_const_nhds
  | succ n =>
    simp_rw [gueWordTrace_expectation (Nat.zero_lt_succ n)]
    rw [semicircularMoment_eq_colored_pairing_sum]
    apply tendsto_finset_sum
    intro P _
    by_cases hc : colorRespect P c
    · simp only [hc,ite_true,and_true]
      by_cases hn : IsNoncrossing P.val
      · rw [if_pos hn, (cycle_card_eq_iff_nc P (Nat.zero_lt_succ n)).mpr hn,Nat.sub_self]
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 1))
      · rw [if_neg hn]
        have hbound := cycleVertices_card_bound P _ (pairing_rotate_connected P (Nat.zero_lt_succ n))
        have hp : 0<P.val.parts.card+1-Nat.card (PairCycleVertex P (finRotate (n+1))) := by
          have hne : Nat.card (PairCycleVertex P (finRotate (n+1)))≠P.val.parts.card+1 :=
            fun h=>hn ((cycle_card_eq_iff_nc P (Nat.zero_lt_succ n)).mp h)
          change Nat.card (PairCycleVertex P (finRotate (n+1)))≤P.val.parts.card+1 at hbound
          omega
        have hC : Tendsto (fun N : ℕ => (((N+1:ℕ):ℂ))⁻¹) atTop (𝓝 0) := by
          have ht : Tendsto (fun N : ℕ => ((N:ℝ)+1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
          simpa [Function.comp_def,Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto 0).comp ht
        have hh := hC.pow (P.val.parts.card+1-Nat.card (PairCycleVertex P (finRotate (n+1))))
        rw [zero_pow hp.ne'] at hh
        exact hh
    · simp [hc,tendsto_const_nhds]

end TruthMines.Core.Probability.GaussianWick
