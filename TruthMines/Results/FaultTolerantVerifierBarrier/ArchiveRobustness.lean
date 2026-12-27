module

public import TruthMines.Results.FaultTolerantVerifierBarrier.CoherentFaultTolerance

/-! # Global archive robustness from the per-block correction budget

The physical one-bit decision may be flipped by a final fault, so its global
guarantee is deliberately separate. For the decoded repetition archive the
actual row decoder tolerates (3^s-1)/2 faults per block. Thus a global adversary
must spend at least (3^s+1)/2 faults in each potentially bad archive block.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder
namespace TruthMines.Results.FaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

def IsGoodArchiveOutString {D s k : ℕ} (hqD : ftBlockExp s k≤D) (y : ABNOut (2^D)) : Prop :=
  39*2^(D-ftBlockExp s k)≤40*(Finset.univ.filter fun b : Fin (2^(D-ftBlockExp s k)) =>
      2*hammingWeight (fun a : Fin (3^s) => y (ftRepWire hqD b a))<3^s).card

/-- Partitioning the physical wires partitions the actual Pauli support exactly. -/
theorem sum_block_pauliSupport_card {D q : ℕ} (hq : q≤D)
    (E : Fin (2^D)→SinglePauli) :
    (∑ b : Fin (2^(D-q)), (Finset.univ.filter fun u : Fin (2^q) =>
      E (mkWire hq b u)≠SinglePauli.I).card)=(pauliSupport E).card := by
  calc
    _ = ∑ b : Fin (2^(D-q)), ∑ u : Fin (2^q), if E (mkWire hq b u)≠SinglePauli.I then 1 else 0 := by
      refine Finset.sum_congr rfl fun b _=>?_
      rw [← Finset.sum_filter]
      simp
    _ = ∑ w : Fin (2^D), if E w≠SinglePauli.I then 1 else 0 := by
      symm
      rw [← Equiv.sum_comp (wireBlockEquiv hq),Fintype.sum_prod_type]
      rfl
    _ = _ := by unfold pauliSupport; rw [← Finset.sum_filter]; simp

/-- Coherent global fault subspace has support on strings with at least 39/40
rejecting archive blocks when the total noise pays for exceeding the actual
per-block correction threshold. -/
theorem advSubspace_le_goodArchiveSupport {D s k : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D)
    (hDepth : 2*k+4+7*s≤D) {ε : ℝ}
    (hε : ε*((2^ftBlockExp s k:ℕ):ℝ)≤(((3^s+1)/2:ℕ):ℝ)/40) :
    ABN24AdvSubspace (ftVerifierLayers D s k hk hqD) (2^D) ε ≤
      supportSubmodule (IsGoodArchiveOutString hqD) := by
  unfold ABN24AdvSubspace
  refine Submodule.span_le.mpr ?_
  rintro w ⟨S,E,ξ,hbudget,hsupp,hinit,rfl⟩
  intro y hnotGood
  rw [abnNoisyCircuitApply_ftVerifierLayers_initValid hk hqD E hinit]
  simp only [Pi.smul_apply,smul_eq_mul]
  let R := 2^(D-ftBlockExp s k)
  let t := (3^s+1)/2
  let F := fun b : Fin R => ∑ ℓ : Fin (D+1), (Finset.univ.filter fun u : Fin (2^ftBlockExp s k) =>
    E ℓ (mkWire hqD b u)≠SinglePauli.I).card
  let Bad : Finset (Fin R) := Finset.univ.filter fun b => t≤F b
  have ht : 0<t := by
    dsimp [t]
    have : 0<3^s := by positivity
    omega
  have htot : (∑ b,F b)≤∑ ℓ,(S ℓ).card := by
    calc
      _ = ∑ ℓ : Fin (D+1),(pauliSupport (E ℓ)).card := by
        unfold F
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ℓ _ => sum_block_pauliSupport_card hqD (E ℓ)
      _ ≤ _ := Finset.sum_le_sum fun ℓ _ => Finset.card_le_card (hsupp ℓ)
  have hc : t*Bad.card≤∑ b,F b := by
    calc
      _ = ∑ _b ∈ Bad,t := by simp [Nat.mul_comm]
      _ ≤ ∑ b∈Bad,F b := Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
      _ ≤ ∑ b,F b := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by omega)
  have hbad : 40*Bad.card≤R := by
    have hR : 0≤(R:ℝ) := by positivity
    have hsplit : ((2^D:ℕ):ℝ)=((2^ftBlockExp s k:ℕ):ℝ)*(R:ℝ) := by
      dsimp [R]
      norm_cast
      rw [← Nat.pow_add,Nat.add_sub_of_le hqD]
    have htotal : (t:ℝ)*(Bad.card:ℝ)≤(t:ℝ)/40*(R:ℝ) := by
      calc
        _ ≤ ((∑ b,F b : ℕ):ℝ) := by exact_mod_cast hc
        _ ≤ ∑ ℓ,((S ℓ).card:ℝ) := by exact_mod_cast htot
        _ ≤ ε*((2^D:ℕ):ℝ) := hbudget
        _ = ε*((2^ftBlockExp s k:ℕ):ℝ)*(R:ℝ) := by rw [hsplit]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hε hR
    have htpos : 0<(t:ℝ) := by exact_mod_cast ht
    have hh : (t:ℝ)*(Bad.card:ℝ)≤(t:ℝ)*((R:ℝ)/40) := htotal.trans_eq (by ring)
    have hle : (Bad.card:ℝ)≤(R:ℝ)/40 := by
      by_contra! h
      exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left h htpos)
    have h40 : (40:ℝ)*(Bad.card:ℝ)≤(R:ℝ) := by linarith
    exact_mod_cast h40
  by_cases hgood : ∀ b∉Bad,
      abnNoisyCircuitApply D (fun ℓ => ftBlockLayerNat s k hk ℓ.1)
        (fun ℓ u=>E ℓ (mkWire hqD b u)) (outKet 0)
        (ABN24SuperpolynomialBarrier.blockSlice hqD y b)≠0
  · exfalso
    apply hnotGood
    let Good := (Finset.univ : Finset (Fin R)) \ Bad
    have hcard : R-Bad.card≤Good.card := by
      simpa [Good] using Finset.le_card_sdiff Bad (Finset.univ : Finset (Fin R))
    have hsubset : Good⊆Finset.univ.filter (fun b : Fin R =>
        2*hammingWeight (fun a : Fin (3^s)=>y (ftRepWire hqD b a))<3^s) := by
      intro b hb
      have hnot : b∉Bad := (Finset.mem_sdiff.mp hb).2
      have hb' : F b<t := by
        by_contra! hh
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
      have hbudget_b : F b≤(3^s-1)/2 := by dsimp [t] at hb'; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      exact singleBlock_perBlockAdv_support hk hDepth
        (fun ℓ u=>E ℓ (mkWire hqD b u)) hbudget_b _
        (hgood b hnot)
    have hgood' := Finset.card_le_card hsubset
    change 39*R≤40*(Finset.univ.filter (fun b : Fin R =>
      2*hammingWeight (fun a : Fin (3^s)=>y (ftRepWire hqD b a))<3^s)).card
    omega
  · push Not at hgood
    obtain ⟨b,_,hb⟩ := hgood
    rw [Finset.prod_eq_zero (Finset.mem_univ b) hb,mul_zero]

/-- Every noisy mixed state is strongly rejected by the decoded archive at the
larger rate coming from the actual growing per-block decoder distance. -/
theorem noisyMixed_archive_rejection_of_codeBudget {D s k : ℕ} (hk : 1≤k)
    (hqD : ftBlockExp s k≤D) (hDepth : 2*k+4+7*s≤D) {ε : ℝ}
    (hε : ε*((2^ftBlockExp s k:ℕ):ℝ)≤(((3^s+1)/2:ℕ):ℝ)/40)
    (ρ : DensityMatrix (ABNOut (2^D)))
    (hρ : IsABN24NoisyMixed (ftVerifierLayers D s k hk hqD) (2^D) ε ρ) :
    (9/10:ℝ)<matExpVal (abnOutBlockMajReject (ftRepWire hqD)) ρ := by
  have hspan := advSubspace_le_goodArchiveSupport hk hqD hDepth hε
  obtain ⟨m,w,ψ,hψ,hw_nn,hw_sum,hmem,hmat⟩ := hρ
  let H := abnOutBlockMajReject (ftRepWire hqD)
  let d : ABNOut (2^D)→ℝ := fun y =>
    (1/((2^(D-ftBlockExp s k):ℕ):ℝ))*∑ b : Fin (2^(D-ftBlockExp s k)),
      if 2*hammingWeight (fun a : Fin (3^s)=>y (ftRepWire hqD b a))<3^s then 1 else 0
  have hH : H=Matrix.diagonal (fun y=>((d y:ℝ):ℂ)) := by
    unfold H abnOutBlockMajReject
    congr 1
    funext y
    dsimp [d]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun _ _=>by split_ifs <;> simp
  have hHH : Hᴴ=H := by rw [hH,Matrix.diagonal_conjTranspose]; congr; funext y; simp
  have hmat_exp : matExpVal H ρ=∑ i : Fin m,w i*expVal H (ψ i) := by
    unfold matExpVal
    rw [hmat,Matrix.mul_sum]
    have htr : ∀ F : Finset (Fin m),
        Matrix.trace (∑ r ∈ F, H * ((w r : ℂ) • (DensityMatrix.pureVec (hψ r)).mat)) =
          ∑ r ∈ F, (w r : ℂ) * Matrix.trace (H * (DensityMatrix.pureVec (hψ r)).mat) := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | @insert r fs hr ih =>
          rw [Finset.sum_insert hr, Matrix.trace_add, ih, Finset.sum_insert hr]
          rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    rw [htr,Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    congr 1
    exact matExpVal_pureVec_eq_expVal hHH (hψ r)
  change (9/10:ℝ)<matExpVal H ρ
  rw [hmat_exp]
  have hpure (i : Fin m) : (39/40:ℝ)≤expVal H (ψ i) := by
    rw [hH]
    refine expVal_diagonal_ge_of_support (P:=IsGoodArchiveOutString hqD) ?_ (hψ i) (hspan (hmem i))
    intro y hy
    dsimp [d]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    have h39 : (39:ℝ)*((2^(D-ftBlockExp s k):ℕ):ℝ)≤40*
        (((Finset.univ.filter fun b =>
          2*hammingWeight (fun a : Fin (3^s)=>y (ftRepWire hqD b a))<3^s).card:ℕ):ℝ) := by
      exact_mod_cast hy
    rw [one_div_mul_eq_div,div_le_div_iff₀ (by norm_num : (0:ℝ)<40) (by positivity)]
    linarith
  have hge : (39/40:ℝ)≤∑ i : Fin m,w i*expVal H (ψ i) := by
    calc
      _ = (∑ i : Fin m,w i)*(39/40:ℝ) := by rw [hw_sum,one_mul]
      _ = ∑ i : Fin m,w i*(39/40:ℝ) := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpure i) (hw_nn i)
  linarith

end

end TruthMines.Results.FaultTolerantVerifierBarrier
