-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.ActualKernelPoisson4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticAveragedZeroMode4

/-! # Exact arithmetic Poisson transformation of the complete quartic trace -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Classical BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3→ℝ
local notation "Z3" => Fin 3→ℤ

def frequencyCoefficient4 (c : ℤ) (M : ℕ) (n : Z3) : ℂ :=
  ∑ a : Fin 3→Fin M,(quarticReducedCoeffZ (fun i=>(a i:ℤ)) c M:ℂ)*residueFourierPhase4 M a n

theorem frequencyCoefficient4_norm (c : ℤ) (M : ℕ) (hM : 0<M) (n : Z3) :
    ‖frequencyCoefficient4 c M n‖≤(M:ℝ)^20 := by
  unfold frequencyCoefficient4
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin 3→Fin M,(M:ℝ)^17 := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul,residueFourierPhase4_norm,mul_one]
      exact quarticReducedCoeffZ_norm_le_pow (fun i=>(a i:ℤ)) c hM
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring

theorem frequencyCoefficient4_zero (c : ℤ) (M : ℕ) :
    frequencyCoefficient4 c M 0=∑ a : Fin 3→Fin M,(quarticReducedCoeffZ (fun i=>(a i:ℤ)) c M:ℂ) := by
  simp [frequencyCoefficient4,residueFourierPhase4]

def frequencyTerm4 (f : RealGL4→ℂ) (p k : ℕ) (ε : ℤ) (α : ℝ) (m : ℕ) (n : Z3) : ℂ :=
  let M := m+1
  (((M:ℂ)^4)⁻¹)*frequencyCoefficient4 (ε*(p:ℤ)^k) M n*
    smoothedAFEFourier4 f p k M ε α (fun i=>(n i:ℝ)/(M:ℝ))

private theorem summableProduct4 {ι κ : Type*} (u : ι→ℝ) (v : κ→ℝ)
    (hu0 : ∀ i,0≤u i) (hv0 : ∀ j,0≤v j) (hu : Summable u) (hv : Summable v) :
    Summable (fun x : ι×κ=>u x.1*v x.2) := by
  rw [summable_prod_of_nonneg (fun x=>mul_nonneg (hu0 x.1) (hv0 x.2))]
  refine ⟨fun i=>hv.mul_left (u i),?_⟩
  simp_rw [tsum_mul_left]
  exact hu.mul_right _

theorem frequencyTerm4_summable (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (hp : p.Prime) (ε : ℤ) (he : |(ε:ℝ)|=1) (α : ℝ) (hα : 0<α) (hα' : α<1) :
    Summable (fun mn : ℕ×Z3=>frequencyTerm4 f p k ε α mn.1 mn.2) := by
  obtain ⟨C,hC,hData⟩ := exists_actualKernelPoissonData4 f hf p k hp ε he α hα hα' 24
  let U (m : ℕ) := C*(((m+1:ℕ):ℝ)^2)⁻¹
  have hU : Summable U := ((summable_nat_add_iff 1).mpr ((Real.summable_nat_pow_inv (p:=2)).mpr (by decide))).mul_left C
  have hsum : Summable (fun mn : ℕ×Z3=>U mn.1*latticeFourierMajorant4 mn.2) :=
    summableProduct4 U latticeFourierMajorant4 (fun m=>by unfold U; positivity)
      (fun n=>by unfold latticeFourierMajorant4; positivity) hU latticeFourierMajorant4_summable
  refine Summable.of_norm_bounded hsum (fun mn=>?_)
  let M := mn.1+1
  have hM : 0<M := Nat.succ_pos _
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hF := (hData M hM).2.1 (fun i=>(mn.2 i:ℝ)/(M:ℝ))
  have hF' : ‖smoothedAFEFourier4 f p k M ε α (fun i=>(mn.2 i:ℝ)/(M:ℝ))‖≤
        C*(M:ℝ)^(-(24:ℝ))*((M:ℝ)^6*latticeFourierMajorant4 mn.2) :=
    hF.trans (mul_le_mul_of_nonneg_left (scaledFourierMajorant4_le M hM mn.2) (by positivity))
  change ‖(((M:ℂ)^4)⁻¹)*frequencyCoefficient4 (ε*(p:ℤ)^k) M mn.2*
      smoothedAFEFourier4 f p k M ε α (fun i=>(mn.2 i:ℝ)/(M:ℝ))‖≤_
  rw [norm_mul,norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ ((M:ℝ)^4)⁻¹*(M:ℝ)^20*(C*(M:ℝ)^(-(24:ℝ))*((M:ℝ)^6*latticeFourierMajorant4 mn.2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (frequencyCoefficient4_norm _ M hM _) (by positivity)) hF' (norm_nonneg _) (by positivity)
    _ = U mn.1*latticeFourierMajorant4 mn.2 := by
      unfold U
      rw [Real.rpow_neg hM0.le,show (24:ℝ)=(24:ℕ) by norm_num,Real.rpow_natCast]
      change _=C*((M:ℝ)^2)⁻¹*_
      field_simp [hM0.ne'] <;> ring

theorem frequencyTerm4_zero (f : RealGL4→ℂ) (p k : ℕ) (ε : ℤ) (α : ℝ) (m : ℕ) :
    frequencyTerm4 f p k ε α m 0 =
      quarticCoefficientMean4 (ε*(p:ℤ)^k) (m+1)/((m+1:ℕ):ℂ)*
      (∫ x : V3,smoothedAFEKernel4 f p k (m+1) ε α x) := by
  unfold frequencyTerm4 quarticCoefficientMean4
  dsimp only
  rw [frequencyCoefficient4_zero]
  have hM : (((m+1:ℕ):ℂ))≠0 := by exact_mod_cast Nat.succ_ne_zero m
  have hF : smoothedAFEFourier4 f p k (m+1) ε α (fun i=>((0:Z3) i:ℝ)/((m+1:ℕ):ℝ))=
      ∫ x : V3,smoothedAFEKernel4 f p k (m+1) ε α x := by
    unfold smoothedAFEFourier4
    simp
  rw [hF]
  field_simp [hM]

theorem frequencyTerm4_phase_eq (c : ℤ) (M : ℕ) (n : Z3) :
    frequencyCoefficient4 c M n=
      ∑ a : Fin 3→Fin M,(quarticReducedCoeffZ (fun i=>(a i:ℤ)) c M:ℂ)*
        Complex.exp (2*(Real.pi:ℂ)*Complex.I*(((∑ i,((a i:ℕ):ℤ)*n i:ℤ):ℝ):ℂ)/(M:ℂ)) := by
  unfold frequencyCoefficient4 residueFourierPhase4
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  push_cast
  ring

/-- The exact residue-class Poisson formula at each positive coefficient
index, including all arithmetic weights and the M⁻⁴ prefactor. -/
theorem arithmeticPoisson4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (hp : p.Prime) (ε : ℤ) (he : |(ε:ℝ)|=1) (α : ℝ) (hα : 0<α) (hα' : α<1) (m : ℕ) :
    (∑' a : Z3,((quarticReducedCoeffZ a (ε*(p:ℤ)^k) (m+1):ℂ)/((m+1:ℕ):ℂ))*
      smoothedAFEKernel4 f p k (m+1) ε α (fun i=>(a i:ℝ)))=
      ∑' n : Z3,frequencyTerm4 f p k ε α m n := by
  let M := m+1
  have hM : 0<M := Nat.succ_pos _
  have hM0 : (M:ℂ)≠0 := by exact_mod_cast hM.ne'
  let c := ε*(p:ℤ)^k
  let F (a : Z3) := ((quarticReducedCoeffZ a c M:ℂ)/(M:ℂ))*
      smoothedAFEKernel4 f p k M ε α (fun i=>(a i:ℝ))
  let T := arithmeticResidueEquiv4 M hM
  let x (a : Fin 3→Fin M) (n : Z3) := residueAffine4 M a (fun i=>(n i:ℝ))
  let Ψ (n : Z3) := smoothedAFEFourier4 f p k M ε α (fun i=>(n i:ℝ)/(M:ℝ))
  let B (a : Fin 3→Fin M) := (quarticReducedCoeffZ (fun i=>(a i:ℤ)) c M:ℂ)
  let G (a : Fin 3→Fin M) (n : Z3) := residueFourierPhase4 M a n*Ψ n
  have hF : Summable F := (smoothedAFEKernel_lattice_summable4 f hf p k hp ε he α hα hα').prod_factor m
  have hE (a : Fin 3→Fin M) (n : Z3) : F (T (a,n))=B a/(M:ℂ)*smoothedAFEKernel4 f p k M ε α (x a n) := by
    unfold F B
    rw [quarticReducedCoeffZ_congr (T (a,n)) (fun i=>(a i:ℤ)) c M (fun i=>?_)]
    · congr 2
      funext i
      rw [show T (a,n) i=(n i)*(M:ℤ)+(a i:ℕ) from arithmeticResidueEquiv4_apply M hM _ i]
      unfold x residueAffine4
      push_cast
      ring
    · rw [show T (a,n) i=(n i)*(M:ℤ)+(a i:ℕ) from arithmeticResidueEquiv4_apply M hM _ i]
      exact ⟨n i,by ring⟩
  obtain ⟨C,hC,hData⟩ := exists_actualKernelPoissonData4 f hf p k hp ε he α hα hα' 0
  have hGs (a : Fin 3→Fin M) : Summable (G a) := by
    refine Summable.of_norm_bounded (latticeFourierMajorant4_summable.mul_left (C*(M:ℝ)^6)) (fun n=>?_)
    unfold G Ψ
    rw [norm_mul,residueFourierPhase4_norm,one_mul]
    have h := (hData M hM).2.1 (fun i=>(n i:ℝ)/(M:ℝ))
    simp only [Nat.cast_zero,neg_zero,Real.rpow_zero,mul_one] at h
    apply h.trans
    calc
      _ ≤ C*((M:ℝ)^6*latticeFourierMajorant4 n) := mul_le_mul_of_nonneg_left (scaledFourierMajorant4_le M hM n) hC
      _ = _ := by ring
  have hPoisson (a : Fin 3→Fin M) : (∑' n : Z3,smoothedAFEKernel4 f p k M ε α (x a n))=(((M:ℂ)^3)⁻¹)*(∑' n : Z3,G a n) := (hData M hM).2.2 M hM a
  change (∑' a,F a)=_
  rw [←T.tsum_eq]
  change (∑' a : (Fin 3→Fin M)×Z3,(F ∘ T) a)=_
  rw [(hF.comp_injective T.injective).tsum_prod]
  simp only [Function.comp_apply]
  simp_rw [hE,tsum_mul_left,hPoisson]
  rw [tsum_fintype]
  calc
    _ = ∑ a : Fin 3→Fin M,∑' n : Z3,(((M:ℂ)^4)⁻¹)*B a*G a n := by
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [←mul_assoc,←tsum_mul_left]
      apply tsum_congr
      intro n
      unfold G
      field_simp [hM0] <;> ring
    _ = ∑' n : Z3,∑ a : Fin 3→Fin M,(((M:ℂ)^4)⁻¹)*B a*G a n := by
      rw [Summable.tsum_finsetSum (fun a _=>(hGs a).mul_left _)]
    _ = _ := by
      apply tsum_congr
      intro n
      unfold G frequencyTerm4 frequencyCoefficient4 Ψ B
      dsimp only
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring

private theorem splitZeroTsum4 {κ : Type*} [Zero κ] (F : ℕ→κ→ℂ)
    (hS : Summable (fun mn : ℕ×κ=>F mn.1 mn.2)) :
    (∑' m : ℕ,∑' n : κ,F m n)=(∑' m,F m 0)+∑' m : ℕ,∑' n : {n : κ//n≠0},F m n.val := by
  classical
  have hi : Function.Injective (fun m : ℕ=>(m,(0:κ))) := fun a b h=>congrArg Prod.fst h
  have hZ : Summable (fun m=>F m 0) := hS.comp_injective hi
  have hNZ : Summable (fun mn : ℕ×{n : κ//n≠0}=>F mn.1 mn.2.val) :=
    hS.comp_injective (Function.Injective.prodMap Function.injective_id Subtype.val_injective)
  rw [←Summable.tsum_add hZ hNZ.prod]
  apply tsum_congr
  intro m
  have h := (hS.prod_factor m).tsum_subtype_add_tsum_subtype_compl ({0}:Set κ)
  rw [show ({0}:Set κ)ᶜ={n : κ|n≠0} from rfl] at h
  change (∑' (n : κ), F m n)=F m 0+(∑' n : ↑{n : κ|n≠0},F m n.val)
  simpa using h.symm

theorem frequencyTerm4_split (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (hp : p.Prime) (ε : ℤ) (he : |(ε:ℝ)|=1) (α : ℝ) (hα : 0<α) (hα' : α<1) :
    (∑' m : ℕ,∑' n : Z3,frequencyTerm4 f p k ε α m n)=
      (∑' m : ℕ,frequencyTerm4 f p k ε α m 0)+
      ∑' m : ℕ,∑' n : {n : Z3//n≠0},frequencyTerm4 f p k ε α m n.val := by
  exact splitZeroTsum4 (frequencyTerm4 f p k ε α) (frequencyTerm4_summable f hf p k hp ε he α hα hα')

/-- Sum all moduli, retaining the zero term and the complete nonzero dual lattice. -/
theorem completedTracePoisson4 (p k : ℕ) (hp : p.Prime) (f : RealGL4→ℂ)
    (hf : IsAdmissibleArchTest4 f) (α : ℝ) (hα : 0<α) (hα' : α<1) :
    regularEllipticTrace4 p hp k f+boundaryCompletionSum4 f p k α=
      (∑ ε ∈ ({(1:ℤ),(-1:ℤ)}:Finset ℤ),∑' m : ℕ,
        quarticCoefficientMean4 (ε*(p:ℤ)^k) (m+1)/((m+1:ℕ):ℂ)*
          (∫ x : V3,smoothedAFEKernel4 f p k (m+1) ε α x))+
      nonzeroDualPoissonSum4 f p k α := by
  rw [quarticTrace_completedLattice4 p k hp f hf α hα hα',nonzeroDualPoissonSum4,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ε he
  have he' : |(ε:ℝ)|=1 := by simp at he; rcases he with rfl|rfl <;> norm_num
  have hL : (∑' m : ℕ,∑' a : Z3,((quarticReducedCoeffZ a (ε*(p:ℤ)^k) (m+1):ℂ)/((m+1:ℕ):ℂ))*
      smoothedAFEKernel4 f p k (m+1) ε α (fun i=>(a i:ℝ)))=∑' m : ℕ,∑' n : Z3,frequencyTerm4 f p k ε α m n :=
    tsum_congr fun m=>arithmeticPoisson4 f hf p k hp ε he' α hα hα' m
  rw [hL,frequencyTerm4_split f hf p k hp ε he' α hα hα']
  congr 1
  · exact tsum_congr (frequencyTerm4_zero f p k ε α)
  · apply tsum_congr
    intro m
    rw [←tsum_mul_left]
    apply tsum_congr
    intro n
    unfold frequencyTerm4
    dsimp only
    rw [frequencyTerm4_phase_eq,mul_assoc]

end TruthMines.Results.GL4BeyondEndoscopy
