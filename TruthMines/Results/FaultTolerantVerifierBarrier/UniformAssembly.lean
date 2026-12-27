module

public import TruthMines.Results.FaultTolerantVerifierBarrier.Statement
public import TruthMines.Results.FaultTolerantVerifierBarrier.UniformScale

/-! # Uniform fault-tolerant verifier soundness barrier -/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder
namespace TruthMines.Results.FaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-- For any positive exponent β, the selected height eventually exceeds each fixed K. -/
theorem ftChooseS_eventually_ge {β : ℝ} (hβ : 0<β) (K : ℕ) :
    ∃ N : ℕ, ∀ D : ℕ, N≤D → K≤ftChooseS β D := by
  obtain ⟨N,hN,h⟩ := ft_exists_nat_rpow_neg_le hβ
    (show 0<((2^K:ℕ):ℝ)⁻¹ by positivity)
  refine ⟨max N (K+1),?_⟩
  intro D hD
  have hpos : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have h1 := mul_le_mul_of_nonneg_right (h D (by omega)) (Real.rpow_nonneg hpos.le β)
  rw [← Real.rpow_add hpos,neg_add_cancel,Real.rpow_zero] at h1
  have hpow : ((2^K:ℕ):ℝ)≤(D:ℝ)^β := by
    have hk : 0<((2^K:ℕ):ℝ) := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hk.le
    rwa [← mul_assoc,mul_inv_cancel₀ hk.ne',one_mul,mul_one] at h2
  exact (ftChooseS_max (by omega : K<D) hpow).2.2

theorem ftBarrier_rowTail {D s : ℕ} {β p : ℝ} (hβ : 0<β) (hp0 : 0≤p)
    (hp : p≤(D:ℝ)^(-β)) (hsmall : 4*(D:ℝ)^(-β)≤(D:ℝ)^(-(β/2))) :
    (2:ℝ)^(3^s)*p^((3^s+1)/2)≤((D:ℝ)^(-(β/2)))^((3^s+1)/2) := by
  let m := (3^s+1)/2
  have hm : 3^s≤2*m := by dsimp [m]; omega
  calc
    _ ≤ (2:ℝ)^(2*m)*p^m := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hm) (pow_nonneg hp0 _)
    _ = (4*p)^m := by rw [pow_mul,mul_pow]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans hsmall) _

/-- The complete stated uniform barrier for actual CSS verifier circuits, with all inputs
initialized to zero and a unique shifted-EPR ground state. -/
theorem uniform_fault_tolerant_verifier_soundness_barrier :
    Claim.abn24_fault_tolerant_verifier_soundness_barrier := by
  intro C κ hC hκ δ hδ
  let β := min ((κ-1/2)/8) (1/16)
  have hβ : 0<β := lt_min (by linarith) (by norm_num)
  have hβ1 : β<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hβκ : 5*β<2*κ-1 := by
    have h := min_le_left ((κ-1/2)/8) (1/16)
    change β≤_ at h
    linarith
  obtain ⟨N₁,hN₁,hscale⟩ := ftChooseS_eventually hβ hβ1
  obtain ⟨N₂,hN₂,hfault⟩ := ftScale_faultBounds hC hκ hβ hβκ δ hδ
  obtain ⟨Nsrc,_hNsrc,_hsrc⟩ := ftScale_sourceNoise_eventually hC (show 4*β<2*κ-1 by linarith) δ hδ
  let N := max N₁ (max N₂ Nsrc)
  let s := ftChooseS β
  let k := fun D => 2*s D
  let B := fun D => (s D-2)/2
  let q := fun D => ftBlockExp (s D) (k D)
  let R := fun D => 2^(D-q D)
  let M := fun D => 2^(q D)
  let m := fun D => 3^(s D)*2^(k D)
  let r := fun D => 3^(s D)
  let dDec := fun D => 2^(s D)-1
  let good := fun D => 1≤k D ∧ q D≤D
  let L := fun D : ℕ => if h : good D then ftVerifierLayers D (s D) (k D) h.1 h.2 else fun _=>[]
  let code := fun D => shorCSSCode (s D) (k D)
  let bWire : ∀ D, Fin (R D)→Fin (M D)→Fin (2^D) := fun D =>
    if h : good D then ftBlockWire h.2 else fun _ _=>0
  let dWire : ∀ D, Fin (R D)→Fin (m D)→Fin (2^D) := fun D =>
    if h : good D then ftDataWire h.2 else fun _ _=>0
  let rWire : ∀ D, Fin (R D)→Fin (r D)→Fin (2^D) := fun D =>
    if h : good D then ftRepWire h.2 else fun _ _=>0
  let aWire : ∀ D, Fin (R D)→Fin (2^D) := fun D =>
    if h : good D then ftAccWire h.2 else fun _=>0
  let ψ : Bool→∀ D, ABNVec (2^D) D := fun cut D =>
    if h : good D then ftPEPS h.1 h.2 (B D) cut (δ D) else 0
  have hDinfo (D : ℕ) (hD : N≤D) :
      1≤D ∧ 8≤s D ∧ ((2^s D:ℕ):ℝ)≤(D:ℝ)^β ∧
      (D:ℝ)^β<2*((2^s D:ℕ):ℝ) ∧ 2*k D+5+7*s D≤D ∧ good D ∧
      3≤B D ∧ 2*B D+2≤(k D+1)/2 := by
    obtain ⟨hs,hu,hl,hd,hq⟩ := hscale D (by dsimp [N] at hD; omega)
    change 8≤s D at hs
    refine ⟨by dsimp [N] at hD; omega,hs,hu,hl,hd,⟨by dsimp [k]; omega,hq⟩,?_,?_⟩
    all_goals dsimp [B,k]; omega
  have hMsmall (D : ℕ) (hD : N≤D) :
      0<δ D ∧ δ D≤1 ∧ 6*(D:ℝ)*(M D:ℝ)*(δ D)^2≤(D:ℝ)^(-β) ∧
      (D:ℝ)^(-β)≤1/40 ∧ 4*(D:ℝ)^(-β)≤(D:ℝ)^(-(β/2)) := by
    exact hfault D (s D) (by dsimp [N] at hD; omega) (hDinfo D hD).2.2.1
  have hMwidth (D : ℕ) : 2^(k D)+1≤M D := by
    have hp : 2^(k D+1)≤M D := by
      apply Nat.pow_le_pow_right (by omega)
      dsimp [M,q,ftBlockExp]
      omega
    rw [pow_succ] at hp
    have hpos : 0<2^(k D) := by positivity
    omega
  have hEnergyScale (D : ℕ) (hD : N≤D) :
      6 * (((k D+2)*2^(k D):ℕ):ℝ) * (δ D)^2 ≤ (D:ℝ)^(-β) := by
    have hd := (hDinfo D hD).2.2.2.2.1
    have hkm : (k D+2)*2^(k D)≤D*M D :=
      Nat.mul_le_mul (by omega) (by have := hMwidth D; omega)
    have hc : (((k D+2)*2^(k D):ℕ):ℝ)≤((D*M D:ℕ):ℝ) := by exact_mod_cast hkm
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (sq_nonneg _)).trans ?_
    rw [Nat.cast_mul]
    simpa only [← mul_assoc] using (hMsmall D hD).2.2.1
  have hRowScale (D : ℕ) (hD : N≤D) :
      3*(D:ℝ)*((2^(k D)+1:ℕ):ℝ)*(δ D)^2≤(D:ℝ)^(-β) := by
    have hc : (((2^(k D)+1:ℕ)):ℝ)≤(M D:ℝ) := by exact_mod_cast hMwidth D
    calc
      _ ≤ 6*(D:ℝ)*(M D:ℝ)*(δ D)^2 := by gcongr <;> norm_num
      _ ≤ _ := (hMsmall D hD).2.2.1
  refine ⟨4*β,β,1/80,1/4,N,R,M,m,r,r,dDec,L,code,bWire,dWire,rWire,aWire,ψ false,ψ true,
    by positivity,hβ,by norm_num,by norm_num,?_,?_⟩
  · intro D hDN
    obtain ⟨hD1,hs,hu,hl,hDepth,hg,hB3,hB⟩ := hDinfo D hDN
    obtain ⟨hdpos,hd1,hp,hqsmall,hq4⟩ := hMsmall D hDN
    have hDp : 0<D := by omega
    have hmem : k D+1<D := by omega
    have hcut : expVal (abnHOutSingleBit (ftAccWire hg.2))
        (ftPEPS hg.1 hg.2 (B D) true (δ D)) < (1/20:ℝ) := by
      have h := ftPEPS_singleBit_bound hg.1 hg.2 hB (show 2*k D+4+7*s D≤D by omega) true (δ D)
      simp only [if_true] at h
      change _≤3*(D:ℝ)*(M D:ℝ)*(δ D)^2 at h
      linarith
    have hf : (1/80:ℝ)*(D:ℝ)^(-(4*β))*(M D:ℝ)≤1/40 :=
      ftScale_noisyDensity hD1 hu
    obtain ⟨hdec,hcode⟩ := ftScale_distance (show 1≤s D by omega) hl
    simp only [L,code,bWire,dWire,rWire,aWire,ψ,dif_pos hg]
    refine ⟨hDp,⟨k D+1,hmem⟩,isUnitVec_ftPEPS hg.1 hg.2 (B D) true (δ D),?_,
      ?_,le_refl _,hcode,hdec,hasTwoSidedCSSDistance_shorCSSCode_double (s D),
      bijective_uncurry_ftBlockWire hg.2,injective_uncurry_ftDataWire hg.2,
      injective_uncurry_ftRepWire hg.2,injective_ftAccWire hg.2,by dsimp; omega,
      by dsimp; omega,isWirePartitionLayer_ftVerifierLayers D (s D) (k D) hg.1 hg.2,
      ftVerifierLayers_mem_slice_U_eq_one hg.1 hg.2 hmem,
      ftVerifierLayers_final_U_eq_one hg.1 hg.2 hDepth,
      abnCircuitRangeApply_ftVerifierLayers_prefix hg.1 hg.2 (by omega),
      abnCircuitRangeApply_ftVerifierLayers_suffix hg.1 hg.2 (by omega),
      isUnitVec_ftPEPS hg.1 hg.2 (B D) false (δ D),
      expVal_ftPEPS_ground_eq_zero hDp hg.1 hg.2 (B D) hdpos,?_,?_,?_,?_,?_,?_,?_,?_,?_,hcut⟩
    · have hpos : 0<R D := by dsimp [R]; positivity
      omega
    · dsimp [r]
      exact (show Odd (3:ℕ) by decide).pow
    · exact expVal_abnHParent_nonneg hDp _ _ (fun i g hg' =>
        (isWirePartitionLayer_ftVerifierLayers D (s D) (k D) hg.1 hg.2 i).1 g hg') _ _
    · intro Φ hΦ
      obtain ⟨a,ha⟩ := ftPEPS_ground_kernel hDp hg.1 hg.2 (B D) hdpos Φ hΦ
      refine ⟨⟨a,ha⟩,?_⟩
      rw [ha,star_smul,smul_dotProduct,dotProduct_ftPEPS hg.1 hg.2 hB (by omega),smul_zero]
    · intro A P
      exact ⟨ftPEPS_region_weight hg.1 hg.2 (B D) true (δ D) A P,
        ftPEPS_region_weight hg.1 hg.2 (B D) false (δ D) A P⟩
    · intro regions τ
      exact (ftPEPS_HLow hg.1 hg.2 (B D) (δ D) regions τ).1
    · have h := ftPEPS_singleBit_bound hg.1 hg.2 hB (show 2*k D+4+7*s D≤D by omega) false (δ D)
      simp only [Bool.false_eq_true,if_false] at h
      change 1-3*(D:ℝ)*(M D:ℝ)*(δ D)^2≤_ at h
      linarith
    · have h := ftPEPS_ground_majority_bound hg.1 hg.2 hB (show 2*k D+4+7*s D≤D by omega) (δ D)
      change 1-3*(D:ℝ)*(M D:ℝ)*(δ D)^2≤_ at h
      linarith
    · intro ρ hρ
      exact ftPEPS_noisy_traceDistance hg.1 hg.2 (by omega) hf hcut ρ hρ
    · intro v hv hsub
      exact expVal_abnOutBlockMajReject_perBlockAdv hg.1 hg.2 (by omega) hv hsub
    · intro v hv hsub
      exact expVal_abnOutSingleBitReject_memoryPerBlockAdv hg.1 hg.2 (by omega) hv hsub
  · intro c₁ c hc₁ hc
    obtain ⟨N₃,K₁,hN₃,hTail₁⟩ := ftTail_lt hβ hc₁ hc 8 (by norm_num)
    obtain ⟨N₄,K₂,hN₄,hTail₂⟩ := ftTail_lt (show 0<β/2 by positivity) hc₁ hc 1 (by norm_num)
    obtain ⟨N₅,hN₅,hLow⟩ := ft_exists_nat_eight_ninths_pow_lt hc₁ hc
    obtain ⟨N₆,hN₆⟩ := ftChooseS_eventually_ge hβ (max (2*K₁+8) (2*K₂+8))
    let N₀ := max N (max N₃ (max N₄ (max N₅ N₆)))
    refine ⟨N₀,by dsimp [N₀]; omega,?_⟩
    intro D hD hDp
    have hDN : N≤D := by dsimp [N₀] at hD; omega
    obtain ⟨hD1,hs,hu,hl,hDepth,hg,hB3,hB⟩ := hDinfo D hDN
    obtain ⟨hdpos,hd1,hp,hqsmall,hq4⟩ := hMsmall D hDN
    have hss := hN₆ D (by dsimp [N₀] at hD; omega)
    change max (2*K₁+8) (2*K₂+8)≤s D at hss
    have hK₁ : K₁≤B D-2 := by dsimp [B]; omega
    have hK₂ : K₂≤(3^s D+1)/2 := by
      have ht : s D+1≤3^s D := (succ_le_two_pow (s D)).trans (Nat.pow_le_pow_left (by omega) _)
      omega
    simp only [L,ψ,rWire,dif_pos hg]
    refine ⟨?_,?_,?_⟩
    · have he := hEnergyScale D hDN
      have hparent := expVal_ftPEPS_parent_div_le (show k D+2≤D by omega) hg.1 hg.2 hdpos hd1 hB3
        (he.trans (hqsmall.trans (by norm_num)))
      refine hparent.trans_lt ?_
      have hle : 8*(6*(((k D+2)*2^(k D):ℕ):ℝ)*(δ D)^2)^(B D-2)≤
          8*((D:ℝ)^(-β))^(B D-2) := by gcongr
      exact hle.trans_lt (hTail₁ D (B D-2) (by dsimp [N₀] at hD; omega) hK₁)
    · have hr := hRowScale D hDN
      refine (ftPEPS_cut_majority_bound hg.1 hg.2 hB (by omega) (δ D)
        (hr.trans (hqsmall.trans (by norm_num)))).trans_lt ?_
      have htail := ftBarrier_rowTail (s:=s D) hβ (by positivity) hr hq4
      have hf := hTail₂ D ((3^s D+1)/2) (by dsimp [N₀] at hD; omega) hK₂
      rw [one_mul] at hf
      exact htail.trans_lt hf
    · intro regions τ hreg hτ
      obtain ⟨hzero,hbound⟩ := (ftPEPS_HLow hg.1 hg.2 (B D) (δ D) regions τ).2 hreg
      refine ⟨hzero,hbound.trans_lt ?_⟩
      have hτ' : D≤τ := by exact_mod_cast hτ
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hτ').trans_lt
        (hLow D (by dsimp [N₀] at hD; omega))

end

end TruthMines.Results.FaultTolerantVerifierBarrier
