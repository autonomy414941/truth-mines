module

public import TruthMines.Results.FaultTolerantVerifierBarrier.UniformAssembly
public import TruthMines.Results.FaultTolerantVerifierBarrier.SingleBlockCut

/-! # Source-alignment and auxiliary unnormalized parent-energy estimates

The all-block cut proves the decision-soundness obstruction. A *different* state
cuts only a single block and witnesses a small unnormalized parent gap; it makes
no assertion of a macroscopic output flip. The explicit ABN24 noisy-state rate
comparison uses the same all-block cut as in the headline.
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

-- The local notational aliases are definitionally the original binary formulas.
example {m : ℕ} (x : Qubits (Fin m)) :
    hammingWeight x=(Finset.univ.filter fun i : Fin m => x i ≠ 0).card := rfl

example {m : ℕ} (x y : Qubits (Fin m)) :
    mod2Dot x y=∑ i : Fin m, x i*y i := rfl

/-- Exact wire containment, gate locality, and intentional reuse of a data leader
as the accumulator in the actual witness construction. -/
theorem ftVerifier_block_geometry {D s k : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D) :
    (∀ b i, ∃ w, ftDataWire hqD b i=ftBlockWire hqD b w) ∧
    (∀ b i, ∃ w, ftRepWire hqD b i=ftBlockWire hqD b w) ∧
    (∀ b₁ i b₂ j, ftDataWire hqD b₁ i≠ftRepWire hqD b₂ j) ∧
    (∀ b, ∃ i, ftAccWire hqD b=ftDataWire hqD b i) ∧
    (∀ i g, g∈ftVerifierLayers D s k hk hqD i →
      ∃ b u v, g.j₁=ftBlockWire hqD b u ∧ g.j₂=ftBlockWire hqD b v) := by
  refine ⟨fun b i => ⟨localDataWire s k i,rfl⟩,fun b i=>⟨localRepWire s k i,rfl⟩,?_,?_,?_⟩
  · intro b₁ i b₂ j h
    apply localDataWire_ne_localRepWire s k i j
    simpa [ftDataWire,ftRepWire] using congrArg (wireLocal (ftBlockExp s k)) h
  · intro b
    refine ⟨finProdFinEquiv (shorRowZero s,shorColZero k),?_⟩
    unfold ftAccWire localAccWire ftDataWire
    rw [localLeaderWire_eq_localDataWire]
  · intro i g hg
    obtain ⟨b,g₀,_,rfl⟩ := (mem_tileBlocks_iff hqD).mp hg
    exact ⟨b,g₀.j₁,g₀.j₂,rfl,rfl⟩

/-- Direct source-rate comparison, on the very same all-block cut family:
eventually even every 400 δ² D-noisy output has rejection >9/10 and distance
>9/10, at the noise rate appearing in ABN24 Theorem 4.3. This theorem does
not identify our archive observable with the encoded-error projector. -/
theorem ftSourceNoise_separation_eventually {C κ β : ℝ} (hC : 0<C) (hκ : 1/2<κ)
    (hβ : 0<β) (hβ1 : β<1) (hβκ : 5*β<2*κ-1)
    (δ : ℕ→ℝ) (hδ : ∀ D : ℕ, 1≤D→0<δ D∧δ D≤C*(D:ℝ)^(-κ)) :
    ∃ N : ℕ, ∀ D : ℕ, N≤D →
      let s := ftChooseS β D
      let k := 2*s
      let B := (s-2)/2
      ∃ (hk : 1≤k) (hqD : ftBlockExp s k≤D),
        ∀ ρ : DensityMatrix (ABNOut (2^D)),
          IsABN24NoisyMixed (ftVerifierLayers D s k hk hqD) (2^D) (400*(δ D)^2*(D:ℝ)) ρ →
          (9/10:ℝ)<matExpVal (abnOutSingleBitReject (ftAccWire hqD)) ρ ∧
          (9/10:ℝ)<matExpVal (abnOutBlockMajReject (ftRepWire hqD)) ρ ∧
          (9/10:ℝ)<traceDistance (abnOutputState (isUnitVec_ftPEPS hk hqD B true (δ D))) ρ := by
  obtain ⟨N₁,hN₁,hscale⟩ := ftChooseS_eventually hβ hβ1
  obtain ⟨N₂,hN₂,hfault⟩ := ftScale_faultBounds hC hκ hβ hβκ δ hδ
  obtain ⟨N₃,hN₃,hsrc⟩ := ftScale_sourceNoise_eventually hC (show 4*β<2*κ-1 by linarith) δ hδ
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro D hD
  obtain ⟨hs,hu,hl,hdepth,hq⟩ := hscale D (by omega)
  let s := ftChooseS β D
  let k := 2*s
  let B := (s-2)/2
  have hk : 1≤k := by dsimp [k,s]; omega
  have hB : 2*B+2≤(k+1)/2 := by dsimp [B,k,s]; omega
  have hd : 2*k+4+7*s≤D := by dsimp [k,s]; omega
  have hqD : ftBlockExp s k≤D := hq
  have hD1 : 1≤D := by omega
  have hscaleε := ftScale_noisyDensity hD1 hu
  have hε : (400*(δ D)^2*(D:ℝ))*((2^ftBlockExp s k:ℕ):ℝ)≤1/40 :=
    (mul_le_mul_of_nonneg_right (hsrc D (by omega)) (by positivity)).trans hscaleε
  obtain ⟨hpos,hd1,hprob,hsmall,h4⟩ := hfault D s (by omega) hu
  have hcut : expVal (abnHOutSingleBit (ftAccWire hqD))
      (ftPEPS hk hqD B true (δ D))<1/20 := by
    have h := ftPEPS_singleBit_bound hk hqD hB hd true (δ D)
    simp only [if_true] at h
    change _≤3*(D:ℝ)*((2^ftBlockExp s k:ℕ):ℝ)*(δ D)^2 at h
    change 6*(D:ℝ)*((2^ftBlockExp s k:ℕ):ℝ)*(δ D)^2≤_ at hprob
    linarith
  exact ⟨hk,hqD,fun ρ hρ => ftPEPS_noisy_traceDistance hk hqD hd hε hcut ρ hρ⟩

/-- For the same circuit family, a separate selected-block cut is a unit vector
orthogonal to every parent ground vector, and its **unnormalized** parent
energy is smaller than every inverse power of the depth. No macroscopic
decision flip is claimed for this single-block state. -/
theorem ftSingleBlock_unnormalized_superpoly {C κ β : ℝ} (hC : 0<C) (hκ : 1/2<κ)
    (hβ : 0<β) (hβ1 : β<1) (hβκ : 5*β<2*κ-1)
    (δ : ℕ→ℝ) (hδ : ∀ D : ℕ, 1≤D→0<δ D∧δ D≤C*(D:ℝ)^(-κ)) :
    ∀ c₁ c : ℝ, 0<c₁→0<c→∃ N : ℕ, ∀ D : ℕ, N≤D →
      let s := ftChooseS β D
      let k := 2*s
      let B := (s-2)/2
      ∃ (hD : 0<D) (hk : 1≤k) (hqD : ftBlockExp s k≤D)
        (b : Fin (2^(D-ftBlockExp s k))),
        IsUnitVec (ftSingleBlockPEPS hk hqD B b (δ D)) ∧
        (∀ Φ : ABNVec (2^D) D,
          expVal (abnHParent hD (2^D) (ftVerifierLayers D s k hk hqD) (δ D)) Φ=0 →
            star Φ ⬝ᵥ ftSingleBlockPEPS hk hqD B b (δ D)=0) ∧
        0≤expVal (abnHParent hD (2^D) (ftVerifierLayers D s k hk hqD) (δ D))
          (ftSingleBlockPEPS hk hqD B b (δ D)) ∧
        expVal (abnHParent hD (2^D) (ftVerifierLayers D s k hk hqD) (δ D))
          (ftSingleBlockPEPS hk hqD B b (δ D))<c₁*(D:ℝ)^(-c) := by
  intro c₁ c hc₁ hc
  obtain ⟨N₁,hN₁,hscale⟩ := ftChooseS_eventually hβ hβ1
  obtain ⟨N₂,hN₂,hfault⟩ := ftScale_faultBounds hC hκ hβ hβκ δ hδ
  obtain ⟨N₃,K,hN₃,htail⟩ := ftTail_lt hβ hc₁ (show 0<c+4*β by positivity) 16 (by norm_num)
  obtain ⟨N₄,hheight⟩ := ftChooseS_eventually_ge hβ (2*K+8)
  refine ⟨max N₁ (max N₂ (max N₃ N₄)),?_⟩
  intro D hD
  obtain ⟨hs,hu,hl,hdepth,hq⟩ := hscale D (by omega)
  let s := ftChooseS β D
  let k := 2*s
  let B := (s-2)/2
  have hk : 1≤k := by dsimp [k,s]; omega
  have hB : 2*B+2≤(k+1)/2 := by dsimp [B,k,s]; omega
  have hB3 : 3≤B := by dsimp [B,s]; omega
  have hd : k+2≤D := by dsimp [k,s]; omega
  have hqD : ftBlockExp s k≤D := hq
  have hDp : 0<D := by omega
  obtain ⟨hpos,hd1,hprob,hsmall,h4⟩ := hfault D s (by omega) hu
  have hlocal : 6*(((k+2)*2^k:ℕ):ℝ)*(δ D)^2≤(D:ℝ)^(-β) := by
    have ht : (k+2)*2^k≤D*2^ftBlockExp s k := Nat.mul_le_mul hd
      (Nat.pow_le_pow_right (by norm_num) (hk_le_ftBlockExp s k))
    have ht' : (((k+2)*2^k:ℕ):ℝ)≤((D*2^ftBlockExp s k:ℕ):ℝ) := by exact_mod_cast ht
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' (by norm_num : 0≤(6:ℝ))) (sq_nonneg (δ D))
    have hh : 6*(((k+2)*2^k:ℕ):ℝ)*(δ D)^2≤6*(D:ℝ)*((2^ftBlockExp s k:ℕ):ℝ)*(δ D)^2 := by
      simpa only [Nat.cast_mul,mul_assoc] using h
    exact hh.trans hprob
  let b : Fin (2^(D-ftBlockExp s k)) := ⟨0,by positivity⟩
  refine ⟨hDp,hk,hqD,b,isUnitVec_ftSingleBlockPEPS hk hqD B b (δ D),?_,?_,?_⟩
  · intro Φ hΦ
    obtain ⟨a,ha⟩ := ftPEPS_ground_kernel hDp hk hqD B hpos Φ hΦ
    rw [ha,star_smul,smul_dotProduct,dotProduct_ftSingleBlockPEPS hk hqD hB hd b,smul_zero]
  · exact expVal_abnHParent_nonneg hDp _ _ (fun i g hg =>
      (isWirePartitionLayer_ftVerifierLayers D s k hk hqD i).1 g hg) _ _
  · have hparent := expVal_ftSingleBlockPEPS_parent_le hk hqD hd b hpos hd1 hB3
      (hlocal.trans (hsmall.trans (by norm_num)))
    have hK : K≤B-2 := by
      have h := hheight D (by omega)
      change 2*K+8≤s at h
      dsimp [B]
      omega
    have htail' := htail D (B-2) (by omega) hK
    have hwidth := ftScale_width hDp hu
    have hDpos : 0<(D:ℝ) := by exact_mod_cast hDp
    refine hparent.trans_lt ?_
    calc
      _ ≤ (2*(D:ℝ)^(4*β))*(8*((D:ℝ)^(-β))^(B-2)) := by gcongr
      _ = (D:ℝ)^(4*β)*(16*((D:ℝ)^(-β))^(B-2)) := by ring
      _ < (D:ℝ)^(4*β)*(c₁*(D:ℝ)^(-(c+4*β))) :=
        mul_lt_mul_of_pos_left htail' (Real.rpow_pos_of_pos hDpos _)
      _ = _ := by
        rw [show (D:ℝ)^(4*β)*(c₁*(D:ℝ)^(-(c+4*β))) =
          c₁*((D:ℝ)^(4*β)*(D:ℝ)^(-(c+4*β))) by ring,← Real.rpow_add hDpos]
        congr 1
        ring

end

end TruthMines.Results.FaultTolerantVerifierBarrier
