module

public import TruthMines.Results.FaultTolerantVerifierBarrier.CutEnergy

/-! # A selected-block cut: unnormalized parent-energy witness

Unlike the all-block cut used for the decision separation, the selected-block cut
changes only one block. Its parent energy is therefore bounded by the number of
memory gates in that block, not by the total number of wires.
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

def ftSingleBlockSign {D s k : ℕ} (hqD : ftBlockExp s k≤D) (B : ℕ)
    (b : Fin (2^(D-ftBlockExp s k))) (x : ABNOut (2^D)) : ℂ :=
  ftLocalCutSign s k B (blockSlice hqD x b)

theorem norm_ftSingleBlockSign {D s k : ℕ} (hqD : ftBlockExp s k≤D) (B : ℕ)
    (b : Fin (2^(D-ftBlockExp s k))) (x : ABNOut (2^D)) :
    ‖ftSingleBlockSign hqD B b x‖=1 := norm_ftLocalCutSign s k B _

def ftSingleBlockPEPS {D s k : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D) (B : ℕ)
    (b : Fin (2^(D-ftBlockExp s k))) (δ : ℝ) :=
  ftSignPEPS hk hqD (ftSingleBlockSign hqD B b) δ

theorem isUnitVec_ftSingleBlockPEPS {D s k : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D) (B : ℕ)
    (b : Fin (2^(D-ftBlockExp s k))) (δ : ℝ) :
    IsUnitVec (ftSingleBlockPEPS hk hqD B b δ) := by
  apply isUnitVec_abnBellFamilyVec
  intro P
  exact isUnitVec_abnCustomPrefix (ftSignMat_unitary hk hqD (norm_ftSingleBlockSign hqD B b))
    P D (le_refl D) (isUnitVec_zeroOutKet _)

private theorem ftLocalPrefix_mem_true_eq {D s k B : ℕ} (hk : 1≤k)
    (P : Fin D × Fin (2^ftBlockExp s k)→ABNBellLabel) (hD : k+2≤D) :
    abnCustomPrefix (ftLocalMat (s:=s) hk B true) P (k+2) hD (outKet 0) =
      Matrix.diagonal (ftLocalCutSign s k B) *ᵥ
        abnCustomPrefix (ftLocalMat (s:=s) hk B false) P (k+2) hD (outKet 0) := by
  have hpre : abnCustomPrefix (ftLocalMat (s:=s) hk B true) P (k+1) (by omega) (outKet 0) =
      abnCustomPrefix (ftLocalMat (s:=s) hk B false) P (k+1) (by omega) (outKet 0) := by
    apply abnCustomPrefix_congr
    intro i hi
    simp [ftLocalMat,show i.1≠k+1 by omega]
  have hid : ftLocalMat (D:=D) (s:=s) hk B false ⟨k+1,hD⟩=1 := by
    apply abnLayerUnitary_eq_one_of_all_U_eq_one
    exact ftBlockLayerNat_mem_slice_U_eq_one s k hk
  change ftLocalMat (s:=s) hk B true ⟨k+1,hD⟩ *ᵥ
      (bellPauliStringOp (fun j=>P (⟨k+1,hD⟩,j)) *ᵥ
        abnCustomPrefix (ftLocalMat (s:=s) hk B true) P (k+1) (by omega) (outKet 0)) =
    Matrix.diagonal (ftLocalCutSign s k B) *ᵥ
      (ftLocalMat (s:=s) hk B false ⟨k+1,hD⟩ *ᵥ
        (bellPauliStringOp (fun j=>P (⟨k+1,hD⟩,j)) *ᵥ
          abnCustomPrefix (ftLocalMat (s:=s) hk B false) P (k+1) (by omega) (outKet 0)))
  rw [hpre,hid,Matrix.one_mulVec]
  simp [ftLocalMat]

theorem dotProduct_ftSingleBlockPEPS {D s k B : ℕ} (hk : 1≤k)
    (hqD : ftBlockExp s k≤D) (hB : 2*B+2≤(k+1)/2) (hD : k+2≤D)
    (b : Fin (2^(D-ftBlockExp s k))) (δ : ℝ) :
    star (ftPEPS hk hqD B false δ) ⬝ᵥ ftSingleBlockPEPS hk hqD B b δ=0 := by
  unfold ftPEPS ftSingleBlockPEPS ftSignPEPS abnCustomPEPSVec
  rw [dotProduct_abnBellFamilyVec]
  refine Finset.sum_eq_zero fun P _ => ?_
  have hsame : ∀ i : Fin D, k+2 ≤ i.1 → i.1 < D →
      ftGlobalMat hk hqD B false i=ftSignMat hk hqD (ftSingleBlockSign hqD B b) i := by
    intro i hi _
    simp [ftSignMat,ftGlobalMat,show i.1≠k+1 by omega]
  rw [dotProduct_abnCustomPrefix_common_suffix (ftGlobalMat_unitary hk hqD B false) P
    (outKet 0) (outKet 0) (k+2) D hD (le_refl D) hsame,
    ftSignPrefix_mem hk hqD _ B P hD,ftGlobalPrefix_prod hk hqD B false P _ hD]
  let f := fun r : Fin (2^(D-ftBlockExp s k)) => fun y : TreeBits (ftBlockExp s k) =>
    if r=b then ftLocalCutSign s k B y else 1
  have hsign : ftSingleBlockSign hqD B b = fun y => ∏ r, f r (blockSlice hqD y r) := by
    funext y
    symm
    rw [Finset.prod_eq_single b]
    · simp [f,ftSingleBlockSign]
    · intro r _ hr; simp [f,hr]
    · intro hb; simp at hb
  rw [hsign,diagonal_prod_blockSlice_mulVec,dotProduct_prod_blockSlice]
  have hb : (∏ r : Fin (2^(D-ftBlockExp s k)),
      star (abnCustomPrefix (ftLocalMat (s:=s) hk B false)
        (fun loc=>P (loc.1,mkWire hqD r loc.2)) (k+2) hD (outKet 0)) ⬝ᵥ
        (Matrix.diagonal (f r) *ᵥ abnCustomPrefix (ftLocalMat (s:=s) hk B false)
          (fun loc=>P (loc.1,mkWire hqD r loc.2)) (k+2) hD (outKet 0)))=0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    have hf : f b=ftLocalCutSign s k B := by funext x; simp [f]
    rw [hf,← ftLocalPrefix_mem_true_eq hk _ hD]
    exact dotProduct_ftLocalPrefix_mem hk hB _ hD
  rw [hb,mul_zero]

/-- This phase agrees with the phase ignoring a memory gate's two coordinates whenever
the affected row has a small Bell weight. For gates in other blocks it agrees regardless
of the pattern. -/
theorem ftSingleBlockSign_zeroOnPair_lowRow {D s k B : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D)
    (hD : k+2≤D) (b₀ b : Fin (2^(D-ftBlockExp s k))) (r : Fin (2^(ftBlockExp s k-k)))
    (u v : Fin (2^k)) (huv : u≠v) (P : Fin D × Fin (2^D)→ABNBellLabel) x
    (hx : abnCustomPrefix (ftGlobalMat hk hqD B false) P (k+2) hD (outKet 0) x≠0)
    (hw : (Finset.univ.filter fun i : Fin (k+2) × Fin (2^k) =>
      P (ftRowEmbedding hqD hD b r i) ≠ .bI).card+3≤B) :
    ftSingleBlockSign hqD B b₀
      (zeroOnPair (mkWire hqD b (mkWire (hk_le_ftBlockExp s k) r u))
        (mkWire hqD b (mkWire (hk_le_ftBlockExp s k) r v)) x)=ftSingleBlockSign hqD B b₀ x := by
  unfold ftSingleBlockSign
  rw [slice_zeroOnPair_lift]
  by_cases hb : b₀=b
  · subst b₀
    simp only [if_true]
    exact ftLocalCutSign_zeroOnPair_of_lowRow hk hqD hD b r u v huv P x hx hw
  · simp [hb]

theorem expVal_ftSingleBlockPEPS_gate_le {D s k B : ℕ} (hk : 1≤k)
    (hqD : ftBlockExp s k≤D) (hD : k+2≤D) (b₀ : Fin (2^(D-ftBlockExp s k)))
    {δ : ℝ} (hδ : 0<δ) (hd1 : δ≤1) (hB : 3≤B)
    (hs : 6 * (((k+2)*2^k : ℕ) : ℝ) * δ^2 ≤ 1)
    (i : Fin D) (g : ABNTwoQubitGate (2^D)) (hg : g ∈ ftVerifierLayers D s k hk hqD i) :
    expVal (abnGatePropTerm i g δ) (ftSingleBlockPEPS hk hqD B b₀ δ) ≤
      8*(6 * (((k+2)*2^k : ℕ) : ℝ) * δ^2)^(B-2) :=
  expVal_ftSignPEPS_gate_le hD hk hqD hδ hd1 hB hs (ftSingleBlockSign hqD B b₀)
    (norm_ftSingleBlockSign hqD B b₀)
    (ftSingleBlockSign_zeroOnPair_lowRow hk hqD hD b₀) i g hg

/-- Every non-memory propagation check annihilates the single-block cut. -/
theorem expVal_ftSingleBlockPEPS_gate_eq_zero_nonmem {D s k B : ℕ} (hk : 1≤k)
    (hqD : ftBlockExp s k≤D) (hD : k+2≤D) (b₀ : Fin (2^(D-ftBlockExp s k)))
    {δ : ℝ} (hδ : 0<δ) (i : Fin D) (hi : i.1≠k+1)
    (g : ABNTwoQubitGate (2^D)) (hg : g ∈ ftVerifierLayers D s k hk hqD i) :
    expVal (abnGatePropTerm i g δ) (ftSingleBlockPEPS hk hqD B b₀ δ)=0 := by
  let f := ftSingleBlockSign hqD B b₀
  have hU := (isWirePartitionLayer_ftVerifierLayers D s k hk hqD i).1 g hg
  have hmat : ftSignMat hk hqD f i=abnLayerUnitary (ftVerifierLayers D s k hk hqD i) := by
    simp [ftSignMat,ftGlobalMat,hi]
  obtain ⟨R,hR,hfac⟩ := isWirePartitionLayer_prod_factor
    (isWirePartitionLayer_ftVerifierLayers D s k hk hqD i) hg
  have hmat' : ftSignMat hk hqD f i=R*abnGateUnitary g := by
    rw [hmat]
    ext x z
    rw [abnLayerUnitary,hfac x z,(actsOutsidePair_mul_abnGateUnitary_entry g hR x z).2,mul_comm]
  have hker := abnGatePropTerm_mulVec_abnCustomPEPSVec_eq_zero (show 0<D by omega)
    (ftSignMat hk hqD f) hδ (outKet 0) i g hU hR hmat'
  unfold expVal ftSingleBlockPEPS ftSignPEPS
  rw [hker,dotProduct_zero,Complex.zero_re]

/-- At memory, checks in every other block are annihilated exactly. -/
theorem expVal_ftSingleBlockPEPS_other_mem_eq_zero {D s k B : ℕ} (hk : 1≤k)
    (hqD : ftBlockExp s k≤D) (hD : k+2≤D) (b₀ b : Fin (2^(D-ftBlockExp s k))) (hb : b≠b₀)
    {δ : ℝ} (hδ : 0<δ)
    (g : ABNTwoQubitGate (2^ftBlockExp s k)) (hg : g∈ftBlockLayerNat s k hk (k+1)) :
    expVal (abnGatePropTerm (⟨k+1,hD⟩:Fin D) (liftBlockGate hqD b g) δ)
      (ftSingleBlockPEPS hk hqD B b₀ δ)=0 := by
  let f := ftSingleBlockSign hqD B b₀
  let g' := liftBlockGate hqD b g
  have hU : g'.U=1 := ftBlockLayerNat_mem_slice_U_eq_one s k hk g hg
  have hunit : g'.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by rw [hU]; exact one_mem _
  have hsame : f = fun x=>f (zeroOnPair g'.j₁ g'.j₂ x) := by
    funext x
    unfold f ftSingleBlockSign
    change ftLocalCutSign s k B (blockSlice hqD x b₀) =
      ftLocalCutSign s k B (blockSlice hqD (zeroOnPair (mkWire hqD b g.j₁) (mkWire hqD b g.j₂) x) b₀)
    rw [slice_zeroOnPair_lift,if_neg (Ne.symm hb)]
  have hR : ActsOutsidePair g'.j₁ g'.j₂ (Matrix.diagonal f) := by
    rw [hsame]
    exact diagonal_zeroOnPair_actsOutside _ _ _
  have hmat : ftSignMat hk hqD f (⟨k+1,hD⟩:Fin D) = Matrix.diagonal f * abnGateUnitary g' := by
    rw [abnGateUnitary_eq_one_of_U_eq_one hU,Matrix.mul_one]
    simp [ftSignMat]
  have hker := abnGatePropTerm_mulVec_abnCustomPEPSVec_eq_zero (show 0<D by omega)
    (ftSignMat hk hqD f) hδ (outKet 0) _ g' hunit hR hmat
  unfold expVal ftSingleBlockPEPS ftSignPEPS
  exact (by rw [hker,dotProduct_zero,Complex.zero_re])

/-- The single-block cut bounds the parent energy **without normalization**.
Only the memory gates in that one block can contribute. -/
theorem expVal_ftSingleBlockPEPS_parent_le {D s k B : ℕ} (hk : 1≤k)
    (hqD : ftBlockExp s k≤D) (hD : k+2≤D) (b₀ : Fin (2^(D-ftBlockExp s k)))
    {δ : ℝ} (hδ : 0<δ) (hd1 : δ≤1) (hB : 3≤B)
    (hs : 6 * (((k+2)*2^k : ℕ) : ℝ) * δ^2 ≤ 1) :
    expVal (abnHParent (show 0<D by omega) (2^D) (ftVerifierLayers D s k hk hqD) δ)
      (ftSingleBlockPEPS hk hqD B b₀ δ) ≤
      ((2^ftBlockExp s k : ℕ):ℝ) * (8*(6 * (((k+2)*2^k : ℕ) : ℝ) * δ^2)^(B-2)) := by
  let ψ := ftSingleBlockPEPS hk hqD B b₀ δ
  let L := ftVerifierLayers D s k hk hqD
  let f := ftSingleBlockSign hqD B b₀
  let t : Fin D := ⟨k+1,hD⟩
  let a : ℝ := 8*(6 * (((k+2)*2^k : ℕ) : ℝ) * δ^2)^(B-2)
  have hInit : expVal (abnHIn (show 0<D by omega) (2^D) δ : ABNMat (2^D) D) ψ=0 := by
    unfold abnHIn
    rw [expVal_sum]
    refine Finset.sum_eq_zero fun j _=>?_
    change expVal (if j.1<2^D then abnSingleInTerm (show 0<D by omega) j δ else 0) ψ=0
    rw [if_pos j.2]
    unfold expVal ψ ftSingleBlockPEPS ftSignPEPS
    rw [abnSingleInTerm_mulVec_abnCustomPEPSVec_eq_zero (show 0<D by omega)
      _ hδ (outKet_zero_initValid _) j.2,dotProduct_zero,Complex.zero_re]
  change expVal (abnHParent _ (2^D) L δ) ψ≤_
  rw [abnHParent,expVal_add,hInit,zero_add,expVal_sum]
  rw [Finset.sum_eq_single t]
  · rw [expVal_list_sum,List.map_map]
    let F := ftBlockLayerNat s k hk (k+1)
    let φ := fun g : ABNTwoQubitGate (2^D) => expVal (abnGatePropTerm t g δ) ψ
    have hL : L t=tileBlocks hqD (fun _=>F) := rfl
    rw [hL]
    change ((tileBlocks hqD (fun _=>F)).map φ).sum≤_
    unfold tileBlocks
    have hflat : ∀ xs : List (Fin (2^(D-ftBlockExp s k))),
        ((xs.flatMap fun b => F.map (liftBlockGate hqD b)).map φ).sum =
          (xs.map fun b => (F.map (φ ∘ liftBlockGate hqD b)).sum).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons b xs ih =>
          simp [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,ih]
    rw [hflat]
    have hfin : ((List.finRange (2^(D-ftBlockExp s k))).map
        (fun b => (F.map (φ ∘ liftBlockGate hqD b)).sum)).sum =
        ∑ b : Fin (2^(D-ftBlockExp s k)), (F.map (φ ∘ liftBlockGate hqD b)).sum := by
      rw [Fin.sum_univ_def]
    rw [hfin,Finset.sum_eq_single b₀]
    · have hlen : F.length≤2^ftBlockExp s k := by
        have h := length_of_isWirePartitionLayer (isWirePartitionLayer_ftBlockLayerNat s k hk (k+1))
        change 2*F.length=2^ftBlockExp s k at h
        omega
      have hlist : ∀ g∈F, φ (liftBlockGate hqD b₀ g)≤a := by
        intro g hg
        have hmem : liftBlockGate hqD b₀ g ∈ L t := by
          rw [hL]
          exact (mem_tileBlocks_iff hqD).mpr ⟨b₀,g,hg,rfl⟩
        exact expVal_ftSingleBlockPEPS_gate_le hk hqD hD b₀ hδ hd1 hB hs t _ hmem
      have hsum : (F.map (φ ∘ liftBlockGate hqD b₀)).sum ≤ F.length*a := by
        generalize hF : F=xs at hlist ⊢
        clear hF
        induction xs with
        | nil => simp
        | cons g xs ih =>
            simp only [List.map_cons,List.sum_cons,Function.comp_apply,List.length_cons,Nat.cast_add,Nat.cast_one]
            have h1 := hlist g List.mem_cons_self
            have h2 := ih (fun g hg=>hlist g (List.mem_cons_of_mem _ hg))
            linarith
      exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity))
    · intro b _ hb
      have hzero : ∀ g∈F, (φ ∘ liftBlockGate hqD b) g=0 := by
        intro g hg
        exact expVal_ftSingleBlockPEPS_other_mem_eq_zero hk hqD hD b₀ b hb hδ g hg
      have hl : ∀ xs : List (ABNTwoQubitGate (2^ftBlockExp s k)),
          (∀ g∈xs,(φ ∘ liftBlockGate hqD b) g=0) → (xs.map (φ ∘ liftBlockGate hqD b)).sum=0 := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons g xs ih =>
            intro hh
            rw [List.map_cons,List.sum_cons,hh g List.mem_cons_self,ih (fun q hq=>hh q (List.mem_cons_of_mem _ hq)),add_zero]
      exact hl F hzero
    · intro hn; simp at hn
  · intro i _ hi
    rw [expVal_list_sum,List.map_map]
    have hi' : i.1≠k+1 := fun h=>hi (Fin.ext h)
    have hz : ∀ g∈L i, expVal (abnGatePropTerm i g δ) ψ=0 := fun g hg =>
      expVal_ftSingleBlockPEPS_gate_eq_zero_nonmem hk hqD hD b₀ hδ i hi' g hg
    change ((L i).map (fun g=>expVal (abnGatePropTerm i g δ) ψ)).sum=0
    generalize hxs : L i=xs at hz ⊢
    clear hxs
    have h := hz
    clear hz
    induction xs with
    | nil => simp
    | cons g gs ih =>
        rw [List.map_cons,List.sum_cons,h g List.mem_cons_self,ih (fun q hq=>h q (List.mem_cons_of_mem _ hq)),add_zero]
  · intro hn; simp at hn

end

end TruthMines.Results.FaultTolerantVerifierBarrier
