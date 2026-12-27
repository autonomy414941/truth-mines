module

public import TruthMines.Results.FaultTolerantVerifierBarrier.GroundAndOrthogonality

/-! # Local parent-check energy via Bell fault tails -/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.FaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-- Restriction of the independent Bell labels along an arbitrary embedding has exactly
the product Bell probability on the restricted set. -/
theorem sum_bellWeight_restrict_embedding {D n T m : ℕ} (δ : ℝ)
    (e : (Fin T × Fin m) ↪ (Fin D × Fin n)) (f : (Fin T × Fin m → ABNBellLabel) → ℝ) :
    (∑ P : Fin D × Fin n → ABNBellLabel, f (P ∘ e) * (blockBellWeight δ P)^2) =
      ∑ Q : Fin T × Fin m → ABNBellLabel, f Q * (blockBellWeight δ Q)^2 := by
  let A : Finset (Fin D × Fin n) := Finset.univ.map e
  let e' : (Fin T × Fin m) ≃ A := Equiv.ofBijective
    (fun i => ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun i j h => e.injective (congrArg Subtype.val h), fun a => by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp a.2
      exact ⟨i, Subtype.ext hi⟩⟩
  let E : (A → ABNBellLabel) ≃ (Fin T × Fin m → ABNBellLabel) :=
    Equiv.arrowCongr e'.symm (Equiv.refl _)
  have h := sum_blockBellWeight_sq_on_region δ A (fun a => f (E a))
  change (∑ P : Fin D × Fin n → ABNBellLabel,
      f (P ∘ e) * (blockBellWeight δ P)^2) = _ at h
  rw [h, ← Equiv.sum_comp E.symm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [E.apply_symm_apply, blockBellWeight_sq_eq_prod_singleBellProb]
  congr 1
  rw [← Equiv.prod_comp e']
  refine Finset.prod_congr rfl fun i _ => ?_
  change singleBellProb δ ((E.symm Q) (e' i)) = singleBellProb δ (Q i)
  congr 1
  change Q (e'.symm (e' i)) = Q i
  rw [e'.symm_apply_apply]

theorem prob_bellWeight_restrict_tail {D n T m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hTm : 1 ≤ T*m) (hs : 6*((T*m : ℝ))*δ^2 ≤ 1)
    (e : (Fin T × Fin m) ↪ (Fin D × Fin n)) (B : ℕ) :
    (∑ P : Fin D × Fin n → ABNBellLabel,
      if B ≤ (Finset.univ.filter fun i : Fin T × Fin m => P (e i) ≠ .bI).card then
        (blockBellWeight δ P)^2 else 0) ≤ 2*(6*((T*m : ℝ))*δ^2)^B := by
  have h := sum_bellWeight_restrict_embedding δ e
    (fun Q => if B ≤ (Finset.univ.filter fun i => Q i ≠ .bI).card then 1 else 0)
  simp only [Function.comp_apply, ite_mul, one_mul, zero_mul] at h
  rw [h]
  exact sum_blockBellWeight_sq_filter_le B δ hδ hTm hs

/-- A row of the memory-cut tensor is selected by two actual wire embeddings. -/
def ftRowEmbedding {D s k : ℕ} (hqD : ftBlockExp s k ≤ D) (hD : k+2 ≤ D)
    (b : Fin (2 ^ (D-ftBlockExp s k))) (r : Fin (2 ^ (ftBlockExp s k-k))) :
    (Fin (k+2) × Fin (2 ^ k)) ↪ (Fin D × Fin (2 ^ D)) :=
  { toFun := fun loc => (⟨loc.1, loc.1.2.trans_le hD⟩,
      mkWire hqD b (mkWire (hk_le_ftBlockExp s k) r loc.2))
    inj' := by
      rintro ⟨i,u⟩ ⟨j,v⟩ h
      have hi := (Prod.mk.inj h).1
      have hw := (Prod.mk.inj h).2
      have huv := congrArg (wireLocal k ∘ wireLocal (ftBlockExp s k)) hw
      simp only [Function.comp_apply, wireLocal_mkWire] at huv
      exact Prod.ext (Fin.ext (congrArg (fun z : Fin D => z.val) hi)) huv }

/-- Exactly the two coordinates of a gate in the selected row change under zeroing. -/
theorem slice_zeroOnPair_lift {q p : ℕ} (hpq : p ≤ q)
    (b r : Fin (2 ^ (q-p))) (u v : Fin (2 ^ p)) (x : ABNOut (2 ^ q)) :
    blockSlice hpq (zeroOnPair (mkWire hpq b u) (mkWire hpq b v) x) r =
      if r = b then zeroOnPair u v (blockSlice hpq x r) else blockSlice hpq x r := by
  have hinj : ∀ (w : Fin (2 ^ p)), mkWire hpq r w = mkWire hpq b u ↔ r = b ∧ w = u := by
    intro w; constructor
    · intro h
      exact ⟨by simpa using congrArg (wireBlock hpq) h, by simpa using congrArg (wireLocal p) h⟩
    · rintro ⟨rfl,rfl⟩; rfl
  have hinj' : ∀ (w : Fin (2 ^ p)), mkWire hpq r w = mkWire hpq b v ↔ r = b ∧ w = v := by
    intro w; constructor
    · intro h
      exact ⟨by simpa using congrArg (wireBlock hpq) h, by simpa using congrArg (wireLocal p) h⟩
    · rintro ⟨rfl,rfl⟩; rfl
  by_cases hr : r = b
  · rw [if_pos hr]
    funext w
    simp only [ABN24SuperpolynomialBarrier.blockSlice, zeroOnPair, hinj, hinj']
    simp [hr]
  · funext w
    simp [hr, ABN24SuperpolynomialBarrier.blockSlice, zeroOnPair, hinj, hinj']

/-- The cut phase is unchanged when zeroing the two wires of a memory gate in a row
with fewer than the barrier number of faults; no assumption on other rows is needed. -/
theorem ftLocalCutSign_zeroOnPair_of_lowRow {D s k B : ℕ} (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D) (hD : k+2 ≤ D)
    (b : Fin (2 ^ (D-ftBlockExp s k))) (r : Fin (2 ^ (ftBlockExp s k-k)))
    (u v : Fin (2 ^ k)) (huv : u ≠ v)
    (P : Fin D × Fin (2 ^ D) → ABNBellLabel) (x : ABNOut (2 ^ D))
    (hx : abnCustomPrefix (ftGlobalMat hk hqD B false) P (k+2) hD (outKet 0) x ≠ 0)
    (hweight : (Finset.univ.filter fun i : Fin (k+2) × Fin (2 ^ k) =>
      P (ftRowEmbedding hqD hD b r i) ≠ .bI).card + 3 ≤ B) :
    ftLocalCutSign s k B
      (zeroOnPair (mkWire (hk_le_ftBlockExp s k) r u) (mkWire (hk_le_ftBlockExp s k) r v)
        (blockSlice hqD x b)) =
      ftLocalCutSign s k B (blockSlice hqD x b) := by
  have hxblock :
      abnCustomPrefix (ftLocalMat (s := s) hk B false)
        (fun loc => P (loc.1, mkWire hqD b loc.2)) (k+2) hD (outKet 0) (blockSlice hqD x b) ≠ 0 := by
    intro h0
    apply hx
    rw [ftGlobalPrefix_prod hk hqD B false P _ hD]
    exact Finset.prod_eq_zero (Finset.mem_univ b) h0
  have hxrow :
      abnCustomPrefix (ftSubRowMat hk B false r)
        (fun loc => P (loc.1, mkWire hqD b (mkWire (hk_le_ftBlockExp s k) r loc.2)))
          (k+2) hD (outKet 0) (blockSlice (hk_le_ftBlockExp s k) (blockSlice hqD x b) r) ≠ 0 := by
    intro h0
    apply hxblock
    rw [ftLocalPrefix_prod hk B false _ _ hD (by omega)]
    exact Finset.prod_eq_zero (Finset.mem_univ r) h0
  unfold ftLocalCutSign
  refine Finset.prod_congr rfl fun r' _ => ?_
  rw [slice_zeroOnPair_lift]
  by_cases hr' : r' = r
  · subst r'
    simp only [if_true]
    by_cases ha : r.1 < 3^s
    · rw [ftSubRowPrefix_mem_false hk B r ha _ hD] at hxrow
      have hdp := dp0_le_bellWeight_add_one_of_blockBellCircuitVec_ne_zero hk
        (show k+1 ≤ k+2 by omega) _ _ hxrow
      have hs : zeroOnPair u v (blockSlice (hk_le_ftBlockExp s k) (blockSlice hqD x b) r) =
          setOnPair u v (blockSlice (hk_le_ftBlockExp s k) (blockSlice hqD x b) r) (0,0) := by
        funext i
        unfold zeroOnPair setOnPair
        split_ifs <;> simp_all
      have hc := treeCutSign_eq_of_twoBitStep_of_dp0_le
        (isTwoBitStep_setOnPair huv (blockSlice (hk_le_ftBlockExp s k) (blockSlice hqD x b) r) (0,0))
        (show dp0 (blockSlice (hk_le_ftBlockExp s k) (blockSlice hqD x b) r)+2 ≤ B by
          change dp0 (blockSlice (hk_le_ftBlockExp s k) (blockSlice hqD x b) r) ≤
            (Finset.univ.filter fun i : Fin (k+2) × Fin (2^k) =>
              P (ftRowEmbedding hqD hD b r i) ≠ .bI).card+1 at hdp
          omega)
      simp [ftSubRowCutSign, ha, hs, hc]
    · simp [ftSubRowCutSign, ha]
  · simp [hr']

/-- The tensor product of row cut phases has the same local constancy. -/
theorem ftGlobalCutSign_zeroOnPair_of_lowRow {D s k B : ℕ} (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D) (hD : k+2 ≤ D)
    (b : Fin (2 ^ (D-ftBlockExp s k))) (r : Fin (2 ^ (ftBlockExp s k-k)))
    (u v : Fin (2 ^ k)) (huv : u ≠ v)
    (P : Fin D × Fin (2 ^ D) → ABNBellLabel) (x : ABNOut (2 ^ D))
    (hx : abnCustomPrefix (ftGlobalMat hk hqD B false) P (k+2) hD (outKet 0) x ≠ 0)
    (hweight : (Finset.univ.filter fun i : Fin (k+2) × Fin (2 ^ k) =>
      P (ftRowEmbedding hqD hD b r i) ≠ .bI).card + 3 ≤ B) :
    ftGlobalCutSign hqD B
        (zeroOnPair (mkWire hqD b (mkWire (hk_le_ftBlockExp s k) r u))
          (mkWire hqD b (mkWire (hk_le_ftBlockExp s k) r v)) x) =
      ftGlobalCutSign hqD B x := by
  unfold ftGlobalCutSign
  refine Finset.prod_congr rfl fun b' _ => ?_
  rw [slice_zeroOnPair_lift]
  by_cases hb' : b' = b
  · subst b'
    simp only [if_true]
    exact ftLocalCutSign_zeroOnPair_of_lowRow hk hqD hD b r u v huv P x hx hweight
  · simp [hb']

theorem diagonal_zeroOnPair_actsOutside {n : ℕ} (u v : Fin n) (f : ABNOut n → ℂ) :
    ActsOutsidePair u v (Matrix.diagonal (fun x => f (zeroOnPair u v x))) := by
  intro x z
  by_cases hxz : x = z
  · subst z
    simp [Matrix.diagonal_apply]
  · have h : x u = z u ∧ x v = z v →
        zeroOnPair u v x ≠ zeroOnPair u v z := by
      intro hab hh
      apply hxz
      funext w
      by_cases hu : w = u
      · subst w; exact hab.1
      · by_cases hv : w = v
        · subst w; exact hab.2
        · simpa [zeroOnPair, hu, hv] using congrFun hh w
    by_cases hp : x u = z u ∧ x v = z v
    · simp [Matrix.diagonal_apply, hxz, hp, h hp]
    · simp [Matrix.diagonal_apply, hxz, hp]

/-- A memory gate is contained in one row of one block. -/
theorem ftMemGate_exists_row {D s k : ℕ} (hk : 1 ≤ k) (hqD : ftBlockExp s k ≤ D)
    (hm : k+1 < D) {g : ABNTwoQubitGate (2 ^ D)}
    (hg : g ∈ ftVerifierLayers D s k hk hqD ⟨k+1,hm⟩) :
    ∃ b : Fin (2 ^ (D-ftBlockExp s k)), ∃ r : Fin (2 ^ (ftBlockExp s k-k)),
      ∃ g₀ : ABNTwoQubitGate (2 ^ k),
      g = liftBlockGate hqD b (liftBlockGate (hk_le_ftBlockExp s k) r g₀) := by
  obtain ⟨b,gb,hgb,rfl⟩ := (mem_tileBlocks_iff hqD).mp hg
  change gb ∈ ftBlockLayerNat s k hk (k+1) at hgb
  rw [ftBlockLayerNat_eq_stage1to3 s k hk (show k+1≤2*k+2 by omega)] at hgb
  obtain ⟨r,g₀,_,rfl⟩ := (mem_tileBlocks_iff (hk_le_ftBlockExp s k)).mp hgb
  exact ⟨b,r,g₀,rfl⟩

/-- A unitary schedule with an arbitrary diagonal phase at its idle memory layer. -/
def ftSignMat {D s k : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D)
    (f : ABNOut (2^D)→ℂ) (i : Fin D) :
    Matrix (ABNOut (2^D)) (ABNOut (2^D)) ℂ :=
  if i.1=k+1 then Matrix.diagonal f else ftGlobalMat hk hqD 0 false i

theorem ftSignMat_unitary {D s k : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D)
    {f : ABNOut (2^D)→ℂ} (hf : ∀ x, ‖f x‖=1) (i : Fin D) :
    ftSignMat hk hqD f i ∈ Matrix.unitaryGroup (ABNOut (2^D)) ℂ := by
  unfold ftSignMat
  split_ifs
  · exact diagonal_unitary_of_norm_one hf
  · exact ftGlobalMat_unitary hk hqD 0 false i

def ftSignPEPS {D s k : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D)
    (f : ABNOut (2^D)→ℂ) (δ : ℝ) :=
  abnCustomPEPSVec (ftSignMat hk hqD f) δ (outKet 0)

theorem ftPEPS_true_eq_sign {D s k : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D)
    (B : ℕ) (δ : ℝ) :
    ftPEPS hk hqD B true δ = ftSignPEPS hk hqD (ftGlobalCutSign hqD B) δ := by
  unfold ftPEPS ftSignPEPS
  congr 1
  funext i
  by_cases h:i.1=k+1 <;> simp [ftSignMat,ftGlobalMat,h]

theorem ftSignPrefix_mem {D s k : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D)
    (f : ABNOut (2^D)→ℂ) (B : ℕ) (P : Fin D × Fin (2^D)→ABNBellLabel) (hD : k+2≤D) :
    abnCustomPrefix (ftSignMat hk hqD f) P (k+2) hD (outKet 0) =
      Matrix.diagonal f *ᵥ abnCustomPrefix (ftGlobalMat hk hqD B false) P (k+2) hD (outKet 0) := by
  have hpre : abnCustomPrefix (ftSignMat hk hqD f) P (k+1) (by omega) (outKet 0) =
      abnCustomPrefix (ftGlobalMat hk hqD B false) P (k+1) (by omega) (outKet 0) := by
    apply abnCustomPrefix_congr
    intro i hi
    simp [ftSignMat,ftGlobalMat,show i.1≠k+1 by omega]
  have hid : ftGlobalMat hk hqD B false (⟨k+1,hD⟩ : Fin D)=1 := by
    apply abnLayerUnitary_eq_one_of_all_U_eq_one
    exact ftVerifierLayers_mem_slice_U_eq_one hk hqD hD
  change ftSignMat hk hqD f ⟨k+1,hD⟩ *ᵥ
      (bellPauliStringOp (fun j => P (⟨k+1,hD⟩,j)) *ᵥ
        abnCustomPrefix (ftSignMat hk hqD f) P (k+1) (by omega) (outKet 0)) =
    Matrix.diagonal f *ᵥ (ftGlobalMat hk hqD B false ⟨k+1,hD⟩ *ᵥ
      (bellPauliStringOp (fun j => P (⟨k+1,hD⟩,j)) *ᵥ
        abnCustomPrefix (ftGlobalMat hk hqD B false) P (k+1) (by omega) (outKet 0)))
  rw [hpre,hid,Matrix.one_mulVec]
  simp [ftSignMat]

theorem ftSignPrefix_eq_of_mem_agree {D s k : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D)
    (f g : ABNOut (2^D)→ℂ) (B : ℕ) (P : Fin D × Fin (2^D)→ABNBellLabel) (hD : k+2≤D)
    (h : ∀ x, abnCustomPrefix (ftGlobalMat hk hqD B false) P (k+2) hD (outKet 0) x≠0 → f x=g x) :
    abnCustomPrefix (ftSignMat hk hqD f) P D (le_refl D) (outKet 0) =
      abnCustomPrefix (ftSignMat hk hqD g) P D (le_refl D) (outKet 0) := by
  have hmem : abnCustomPrefix (ftSignMat hk hqD f) P (k+2) hD (outKet 0) =
      abnCustomPrefix (ftSignMat hk hqD g) P (k+2) hD (outKet 0) := by
    rw [ftSignPrefix_mem hk hqD f B P hD,ftSignPrefix_mem hk hqD g B P hD]
    funext x
    simp only [Matrix.mulVec_diagonal]
    by_cases hx : abnCustomPrefix (ftGlobalMat hk hqD B false) P (k+2) hD (outKet 0) x=0
    · simp [hx]
    · rw [h x hx]
  have hfinal : ∀ t (ht : t≤D), k+2≤t →
      abnCustomPrefix (ftSignMat hk hqD f) P t ht (outKet 0) =
        abnCustomPrefix (ftSignMat hk hqD g) P t ht (outKet 0) := by
    intro t
    induction t with
    | zero => intro _ hh; omega
    | succ t ih =>
        intro ht hh
        by_cases heq : t+1=k+2
        · have ht' : t=k+1 := by omega
          subst t
          exact hmem
        · simp only [abnCustomPrefix,ih (Nat.le_of_succ_le ht) (by omega)]
          simp [ftSignMat,show t≠k+1 by omega]
  exact hfinal D (le_refl _) hD

private theorem norm_sq_sub_le_four {ι : Type} [Fintype ι] {u v : ι → ℂ}
    (hu : IsUnitVec u) (hv : IsUnitVec v) : (∑ i, ‖u i-v i‖^2) ≤ 4 := by
  calc
    _ ≤ ∑ i, (2*‖u i‖^2 + 2*‖v i‖^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := norm_sub_le (u i) (v i)
      have ht := mul_nonneg (sub_nonneg.mpr h) (show 0≤‖u i-v i‖+‖u i‖+‖v i‖ by positivity)
      nlinarith [sq_nonneg (‖u i‖-‖v i‖)]
    _ = _ := by
      unfold IsUnitVec at hu hv
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu,hv]
      norm_num

/-- Every memory gate has low energy bounded by a tail on the one affected GHZ row.
All other propagation checks are annihilated exactly. -/
theorem expVal_ftSignPEPS_gate_le {D s k B : ℕ} (hD : k+2 ≤ D) (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D) {δ : ℝ} (hδ : 0 < δ) (hd1 : δ≤1) (hB : 3≤B)
    (hs : 6 * (((k+2)*2^k : ℕ) : ℝ) * δ^2 ≤ 1)
    (f : ABNOut (2^D)→ℂ) (hf : ∀ x, ‖f x‖=1)
    (hlocal : ∀ (b : Fin (2^(D-ftBlockExp s k))) (r : Fin (2^(ftBlockExp s k-k)))
      (u v : Fin (2^k)), u≠v → ∀ (P : Fin D × Fin (2^D)→ABNBellLabel) x,
        abnCustomPrefix (ftGlobalMat hk hqD B false) P (k+2) hD (outKet 0) x≠0 →
        (Finset.univ.filter fun i : Fin (k+2) × Fin (2^k) =>
          P (ftRowEmbedding hqD hD b r i) ≠ .bI).card+3≤B →
        f (zeroOnPair (mkWire hqD b (mkWire (hk_le_ftBlockExp s k) r u))
          (mkWire hqD b (mkWire (hk_le_ftBlockExp s k) r v)) x)=f x)
    (i : Fin D) (g : ABNTwoQubitGate (2^D)) (hg : g ∈ ftVerifierLayers D s k hk hqD i) :
    expVal (abnGatePropTerm i g δ) (ftSignPEPS hk hqD f δ) ≤
      8*(6 * (((k+2)*2^k : ℕ) : ℝ) * δ^2)^(B-2) := by
  have hU := (isWirePartitionLayer_ftVerifierLayers D s k hk hqD i).1 g hg
  by_cases hm : i.1=k+1
  · have hi : i = ⟨k+1,hD⟩ := Fin.ext hm
    subst i
    have hgU := ftVerifierLayers_mem_slice_U_eq_one hk hqD hD g hg
    obtain ⟨b,r,g₀,rfl⟩ := ftMemGate_exists_row hk hqD hD hg
    let g := liftBlockGate hqD b (liftBlockGate (hk_le_ftBlockExp s k) r g₀)
    let V := ftSignMat hk hqD (fun x => f (zeroOnPair g.j₁ g.j₂ x))
    let W := ftSignMat hk hqD f
    let Ψ₀ := abnCustomPEPSVec V δ (outKet 0)
    have hker : abnGatePropTerm (⟨k+1,hD⟩ : Fin D) g δ *ᵥ Ψ₀ = 0 := by
      apply abnGatePropTerm_mulVec_abnCustomPEPSVec_eq_zero (show 0<D by omega) V hδ _ _ g hU
        (diagonal_zeroOnPair_actsOutside g.j₁ g.j₂ f)
      rw [abnGateUnitary_eq_one_of_U_eq_one hgU, Matrix.mul_one]
      simp [V,ftSignMat]
    refine (expVal_le_norm_sub_sq_of_isKernelNormOneRescaled
      (isKernelNormOneRescaled_self_abnGatePropTerm _ g hU hδ.le hd1)
      (ftSignPEPS hk hqD f δ) hker).trans ?_
    change (∑ x : ABNSystem (2^D) D, ‖(abnCustomPEPSVec W δ (outKet 0) -
      abnCustomPEPSVec V δ (outKet 0)) x‖^2) ≤ _
    rw [abnCustomPEPSVec, abnCustomPEPSVec, norm_sq_sub_abnBellFamilyVec]
    let e := ftRowEmbedding hqD hD b r
    let A := fun P : Fin D × Fin (2^D) → ABNBellLabel =>
      B-2 ≤ (Finset.univ.filter fun i : Fin (k+2) × Fin (2^k) => P (e i) ≠ .bI).card
    have hpoint (P : Fin D × Fin (2^D) → ABNBellLabel) :
        (blockBellWeight δ P)^2 * (∑ y : ABNOut (2^D),
          ‖abnCustomPrefix W P D (le_refl D) (outKet 0) y -
            abnCustomPrefix V P D (le_refl D) (outKet 0) y‖^2) ≤
          4 * (if A P then (blockBellWeight δ P)^2 else 0) := by
      by_cases hA : A P
      · rw [if_pos hA, mul_comm 4]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact norm_sq_sub_le_four
          (isUnitVec_abnCustomPrefix (ftSignMat_unitary hk hqD hf) P D (le_refl D)
            (isUnitVec_zeroOutKet _))
          (isUnitVec_abnCustomPrefix (ftSignMat_unitary hk hqD (fun x => hf (zeroOnPair g.j₁ g.j₂ x))) P D (le_refl D)
            (isUnitVec_zeroOutKet _))
      · rw [if_neg hA]
        have hw : (Finset.univ.filter fun i : Fin (k+2) × Fin (2 ^ k) =>
            P (ftRowEmbedding hqD hD b r i) ≠ .bI).card + 3 ≤ B := by
          unfold A e at hA
          omega
        have he := ftSignPrefix_eq_of_mem_agree hk hqD f
          (fun x => f (zeroOnPair g.j₁ g.j₂ x)) B P hD
          (fun x hx => (hlocal b r g₀.j₁ g₀.j₂ g₀.hne P x hx hw).symm)
        rw [show abnCustomPrefix W P D (le_refl D) (outKet 0) =
            abnCustomPrefix V P D (le_refl D) (outKet 0) from he]
        simp
    calc
      _ ≤ ∑ P, 4*(if A P then (blockBellWeight δ P)^2 else 0) := Finset.sum_le_sum fun P _ => hpoint P
      _ = 4 * (∑ P, if A P then (blockBellWeight δ P)^2 else 0) := by rw [Finset.mul_sum]
      _ ≤ _ := by
        have ht := prob_bellWeight_restrict_tail hδ
          (show 1≤(k+2)*2^k by
            have hpos : 0<(k+2)*2^k := by positivity
            omega) (by exact_mod_cast hs) e (B-2)
        unfold A
        push_cast at ht ⊢
        nlinarith
  · have hmat : ftSignMat hk hqD f i = abnLayerUnitary (ftVerifierLayers D s k hk hqD i) := by
      simp [ftSignMat,ftGlobalMat, hm]
    obtain ⟨R,hR,hfac⟩ := isWirePartitionLayer_prod_factor
      (isWirePartitionLayer_ftVerifierLayers D s k hk hqD i) hg
    have hmat' : ftSignMat hk hqD f i = R * abnGateUnitary g := by
      rw [hmat]
      ext x z
      rw [abnLayerUnitary, hfac x z, (actsOutsidePair_mul_abnGateUnitary_entry g hR x z).2, mul_comm]
    have hker := abnGatePropTerm_mulVec_abnCustomPEPSVec_eq_zero (show 0<D by omega)
      (ftSignMat hk hqD f) hδ (outKet 0) i g hU hR hmat'
    have h0 : expVal (abnGatePropTerm i g δ) (ftSignPEPS hk hqD f δ) = 0 := by
      unfold expVal ftSignPEPS
      rw [hker, dotProduct_zero, Complex.zero_re]
    rw [h0]
    positivity

/-- The all-block cut estimate is the specialization of the phase-schedule estimate. -/
theorem expVal_ftPEPS_gate_le {D s k B : ℕ} (hD : k+2 ≤ D) (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D) {δ : ℝ} (hδ : 0 < δ) (hd1 : δ≤1) (hB : 3≤B)
    (hs : 6 * (((k+2)*2^k : ℕ) : ℝ) * δ^2 ≤ 1)
    (i : Fin D) (g : ABNTwoQubitGate (2^D)) (hg : g ∈ ftVerifierLayers D s k hk hqD i) :
    expVal (abnGatePropTerm i g δ) (ftPEPS hk hqD B true δ) ≤
      8*(6 * (((k+2)*2^k : ℕ) : ℝ) * δ^2)^(B-2) := by
  rw [ftPEPS_true_eq_sign]
  exact expVal_ftSignPEPS_gate_le hD hk hqD hδ hd1 hB hs (ftGlobalCutSign hqD B)
    (norm_ftGlobalCutSign hqD B) (fun b r u v huv P x hx hw =>
      ftGlobalCutSign_zeroOnPair_of_lowRow hk hqD hD b r u v huv P x hx hw) i g hg

/-- Normalized parent energy is bounded by the rare-row-event probability, uniformly in the
number of parallel blocks and the circuit depth. -/
theorem expVal_ftPEPS_parent_div_le {D s k B : ℕ} (hD : k+2≤D) (hk : 1≤k)
    (hqD : ftBlockExp s k≤D) {δ : ℝ} (hδ : 0<δ) (hd1 : δ≤1) (hB : 3≤B)
    (hs : 6 * (((k+2)*2^k : ℕ) : ℝ) * δ^2 ≤ 1) :
    expVal (abnHParent (show 0<D by omega) (2^D) (ftVerifierLayers D s k hk hqD) δ)
        (ftPEPS hk hqD B true δ) /
        (abnTermCount (2^D) (ftVerifierLayers D s k hk hqD) : ℝ) ≤
      8*(6 * (((k+2)*2^k : ℕ) : ℝ) * δ^2)^(B-2) := by
  let L := ftVerifierLayers D s k hk hqD
  let ψ := ftPEPS hk hqD B true δ
  let a : ℝ := 8*(6 * (((k+2)*2^k : ℕ) : ℝ) * δ^2)^(B-2)
  have ha : 0≤a := by positivity
  have hcount : 0 < (abnTermCount (2^D) L : ℝ) := by
    dsimp [L]
    rw [abnTermCount_ftVerifierLayers D s k hk (by omega) hqD]
    positivity
  apply (div_le_iff₀ hcount).mpr
  have hinit : expVal (abnHIn (show 0<D by omega) (2^D) δ : ABNMat (2^D) D) ψ = 0 := by
    have hsum : ∀ j : Fin (2^D), expVal (abnSingleInTerm (show 0<D by omega) j δ) ψ = 0 := by
      intro j
      unfold expVal ψ ftPEPS
      rw [abnSingleInTerm_mulVec_abnCustomPEPSVec_eq_zero (show 0<D by omega)
        _ hδ (outKet_zero_initValid _) j.2, dotProduct_zero, Complex.zero_re]
    unfold abnHIn
    rw [expVal_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    change expVal (if j.1 < 2^D then abnSingleInTerm (show 0<D by omega) j δ else 0) ψ = 0
    rw [if_pos j.2]
    exact hsum j
  change expVal (abnHParent _ (2^D) L δ) ψ ≤ a * _
  rw [abnHParent, expVal_add, hinit, zero_add, expVal_sum]
  have hlist : ∀ i : Fin D, expVal (((L i).map fun g => abnGatePropTerm i g δ).sum) ψ ≤
      (L i).length * a := by
    intro i
    rw [expVal_list_sum,List.map_map]
    have h : ∀ g ∈ L i, expVal (abnGatePropTerm i g δ) ψ ≤ a :=
      fun g hg => expVal_ftPEPS_gate_le hD hk hqD hδ hd1 hB hs i g hg
    generalize hL : L i = xs at h ⊢
    clear hL
    induction xs with
    | nil => simp
    | cons g xs ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      have h1 := h g List.mem_cons_self
      have h2 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      linarith
  calc
    _ ≤ ∑ i, (L i).length*a := Finset.sum_le_sum fun i _ => hlist i
    _ ≤ a * (abnTermCount (2^D) L : ℝ) := by
      unfold abnTermCount
      simp only [min_self, Nat.cast_add, Nat.cast_sum, ← Finset.sum_mul]
      nlinarith [show 0≤((2^D : ℕ):ℝ)*a by positivity]

end

end TruthMines.Results.FaultTolerantVerifierBarrier
