module

public import TruthMines.Results.FaultTolerantVerifierBarrier.DeformedKernelAndEnergy

/-! # Tensor-product Bell prefixes and the mid-circuit cut diagonal -/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.FaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

theorem bellPauliStringOp_mulVec_prod_blockSlice {D k : ℕ} (hkD : k ≤ D)
    (P : Fin (2 ^ D) → ABNBellLabel)
    (φ : Fin (2 ^ (D - k)) → (TreeBits k → ℂ)) :
    bellPauliStringOp P *ᵥ (fun y => ∏ r, φ r (blockSlice hkD y r)) =
      fun x => ∏ r : Fin (2 ^ (D - k)),
        (bellPauliStringOp (fun u => P (mkWire hkD r u)) *ᵥ φ r) (blockSlice hkD x r) := by
  let eW : (Fin (2 ^ (D - k)) × Fin (2 ^ k)) ≃ Fin (2 ^ D) :=
    { toFun := fun p => mkWire hkD p.1 p.2
      invFun := fun w => (wireBlock hkD w, wireLocal k w)
      left_inv := fun ⟨r, u⟩ => Prod.ext (wireBlock_mkWire hkD r u) (wireLocal_mkWire hkD r u)
      right_inv := mkWire_block_local hkD }
  have hentry : ∀ x y : ABNOut (2 ^ D),
      bellPauliStringOp P x y =
        ∏ r : Fin (2 ^ (D - k)),
          bellPauliStringOp (fun u => P (mkWire hkD r u)) (blockSlice hkD x r) (blockSlice hkD y r) := by
    intro x y
    unfold bellPauliStringOp
    rw [Matrix.of_apply, ← Equiv.prod_comp eW, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Matrix.of_apply]
    rfl
  funext x
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (outBlockEquiv hkD).symm]
  have hpt : ∀ fy : Fin (2 ^ (D - k)) → TreeBits k,
      bellPauliStringOp P x ((outBlockEquiv hkD).symm fy) *
        (∏ r : Fin (2 ^ (D - k)), φ r (blockSlice hkD ((outBlockEquiv hkD).symm fy) r)) =
      ∏ r : Fin (2 ^ (D - k)),
        (bellPauliStringOp (fun u => P (mkWire hkD r u)) (blockSlice hkD x r) (fy r) * φ r (fy r)) := by
    intro fy
    rw [hentry, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hy : blockSlice hkD ((outBlockEquiv hkD).symm fy) r = fy r :=
      congrFun ((outBlockEquiv hkD).apply_symm_apply fy) r
    rw [hy]
  rw [Finset.sum_congr rfl fun fy _ => hpt fy,
    ← Fintype.prod_sum (fun r yr =>
      bellPauliStringOp (fun u => P (mkWire hkD r u)) (blockSlice hkD x r) yr * φ r yr)]


/-- A Bell prefix factors under a compatible tensor-layer schedule. -/
theorem abnCustomPrefix_prod_blockSlice {p q D : ℕ} (hpq : p ≤ q)
    (W : Fin D → Matrix (ABNOut (2 ^ q)) (ABNOut (2 ^ q)) ℂ)
    (V : Fin (2 ^ (q - p)) → Fin D →
      Matrix (ABNOut (2 ^ p)) (ABNOut (2 ^ p)) ℂ)
    (P : Fin D × Fin (2 ^ q) → ABNBellLabel)
    (φ : Fin (2 ^ (q - p)) → TreeBits p → ℂ)
    (t : ℕ) (ht : t ≤ D)
    (hW : ∀ (i : Fin D), i.1 < t → ∀ (v : Fin (2 ^ (q - p)) → TreeBits p → ℂ),
      W i *ᵥ (fun x => ∏ r, v r (blockSlice hpq x r)) =
        fun x => ∏ r, (V r i *ᵥ v r) (blockSlice hpq x r)) :
    abnCustomPrefix W P t ht (fun x => ∏ r, φ r (blockSlice hpq x r)) =
      fun x => ∏ r : Fin (2 ^ (q - p)),
        (abnCustomPrefix (V r) (fun loc => P (loc.1, mkWire hpq r loc.2)) t ht
          (φ r)) (blockSlice hpq x r) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [abnCustomPrefix]
      rw [ih (Nat.le_of_succ_le ht) (fun i hi => hW i (by omega)),
        bellPauliStringOp_mulVec_prod_blockSlice hpq]
      exact hW ⟨t, ht⟩ (Nat.lt_succ_self t) _

/-- Diagonal tensor product action on a tensor of vectors. -/
theorem diagonal_prod_blockSlice_mulVec {p q : ℕ} (hpq : p ≤ q)
    (f : Fin (2 ^ (q - p)) → TreeBits p → ℂ)
    (v : Fin (2 ^ (q - p)) → TreeBits p → ℂ) :
    Matrix.diagonal (fun x : ABNOut (2 ^ q) => ∏ r, f r (blockSlice hpq x r)) *ᵥ
      (fun x => ∏ r, v r (blockSlice hpq x r)) =
      fun x => ∏ r, (Matrix.diagonal (f r) *ᵥ v r) (blockSlice hpq x r) := by
  funext x
  simp only [Matrix.mulVec_diagonal, ← Finset.prod_mul_distrib]

/-- Row sign, equal to the antisymmetric coset cut sign on active rows and 1 on idle rows. -/
def ftSubRowCutSign (s k B : ℕ) (sr : Fin (2 ^ (ftBlockExp s k - k)))
    (x : TreeBits k) : ℂ :=
  if sr.1 < 3 ^ s then (treeCutSign B x : ℂ) else 1

def ftLocalCutSign (s k B : ℕ) (x : ABNOut (2 ^ ftBlockExp s k)) : ℂ :=
  ∏ sr : Fin (2 ^ (ftBlockExp s k - k)),
    ftSubRowCutSign s k B sr (blockSlice (hk_le_ftBlockExp s k) x sr)

def ftGlobalCutSign {D s k : ℕ} (hqD : ftBlockExp s k ≤ D) (B : ℕ)
    (x : ABNOut (2 ^ D)) : ℂ :=
  ∏ r : Fin (2 ^ (D - ftBlockExp s k)),
    ftLocalCutSign s k B (blockSlice hqD x r)

theorem norm_ftSubRowCutSign (s k B : ℕ) (sr : Fin (2 ^ (ftBlockExp s k - k)))
    (x : TreeBits k) : ‖ftSubRowCutSign s k B sr x‖ = 1 := by
  unfold ftSubRowCutSign
  split_ifs
  · rcases treeCutSign_eq_one_or_neg_one B x with hx | hx <;> simp [hx]
  · simp

theorem norm_ftLocalCutSign (s k B : ℕ) (x : ABNOut (2 ^ ftBlockExp s k)) :
    ‖ftLocalCutSign s k B x‖ = 1 := by
  unfold ftLocalCutSign
  rw [norm_prod]
  simp [norm_ftSubRowCutSign]

theorem norm_ftGlobalCutSign {D s k : ℕ} (hqD : ftBlockExp s k ≤ D) (B : ℕ)
    (x : ABNOut (2 ^ D)) : ‖ftGlobalCutSign hqD B x‖ = 1 := by
  unfold ftGlobalCutSign
  rw [norm_prod]
  simp [norm_ftLocalCutSign]

theorem diagonal_unitary_of_norm_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : ι → ℂ} (hf : ∀ i, ‖f i‖ = 1) :
    Matrix.diagonal f ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (Matrix.diagonal f)ᴴ * Matrix.diagonal f = 1
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  simp only [Pi.star_apply]
  rw [mul_comm]
  change (f i) * (star (f i)) = 1
  rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hf]
  norm_num

/-- Replace the one idle memory layer by the actual global cut when requested. -/
def ftGlobalMat {D s k : ℕ} (hk : 1 ≤ k) (hqD : ftBlockExp s k ≤ D)
    (B : ℕ) (cut : Bool) (ℓ : Fin D) : Matrix (ABNOut (2 ^ D)) (ABNOut (2 ^ D)) ℂ :=
  if cut = true ∧ ℓ.1 = k + 1 then Matrix.diagonal (ftGlobalCutSign hqD B)
  else abnLayerUnitary (ftVerifierLayers D s k hk hqD ℓ)

def ftLocalMat {D s k : ℕ} (hk : 1 ≤ k) (B : ℕ) (cut : Bool) (ℓ : Fin D) :
    Matrix (ABNOut (2 ^ ftBlockExp s k)) (ABNOut (2 ^ ftBlockExp s k)) ℂ :=
  if cut = true ∧ ℓ.1 = k + 1 then Matrix.diagonal (ftLocalCutSign s k B)
  else abnLayerUnitary (ftBlockLayerNat s k hk ℓ.1)

def ftSubRowMat {D s k : ℕ} (hk : 1 ≤ k) (B : ℕ) (cut : Bool)
    (sr : Fin (2 ^ (ftBlockExp s k - k))) (ℓ : Fin D) :
    Matrix (ABNOut (2 ^ k)) (ABNOut (2 ^ k)) ℂ :=
  if cut = true ∧ ℓ.1 = k + 1 then Matrix.diagonal (ftSubRowCutSign s k B sr)
  else abnLayerUnitary (stage1to3SubRowFamily s k hk ℓ.1 sr)

theorem ftGlobalMat_unitary {D s k : ℕ} (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D) (B : ℕ) (cut : Bool) (ℓ : Fin D) :
    ftGlobalMat hk hqD B cut ℓ ∈ Matrix.unitaryGroup (ABNOut (2 ^ D)) ℂ := by
  unfold ftGlobalMat
  split_ifs
  · exact diagonal_unitary_of_norm_one (norm_ftGlobalCutSign hqD B)
  · exact abnLayerUnitary_mem_unitaryGroup
      (isWirePartitionLayer_ftVerifierLayers D s k hk hqD ℓ)

theorem ftLocalMat_unitary {D s k : ℕ} (hk : 1 ≤ k) (B : ℕ)
    (cut : Bool) (ℓ : Fin D) :
    ftLocalMat (s := s) hk B cut ℓ ∈ Matrix.unitaryGroup (ABNOut (2 ^ ftBlockExp s k)) ℂ := by
  unfold ftLocalMat
  split_ifs
  · exact diagonal_unitary_of_norm_one (norm_ftLocalCutSign s k B)
  · exact abnLayerUnitary_mem_unitaryGroup (isWirePartitionLayer_ftBlockLayerNat s k hk ℓ.1)

theorem ftGlobalMat_mulVec_prod {D s k : ℕ} (hk : 1 ≤ k)
    (hqD : ftBlockExp s k ≤ D) (B : ℕ) (cut : Bool) (ℓ : Fin D)
    (v : Fin (2 ^ (D - ftBlockExp s k)) → TreeBits (ftBlockExp s k) → ℂ) :
    ftGlobalMat hk hqD B cut ℓ *ᵥ (fun x => ∏ r, v r (blockSlice hqD x r)) =
      fun x => ∏ r, (ftLocalMat (s := s) hk B cut ℓ *ᵥ v r) (blockSlice hqD x r) := by
  unfold ftGlobalMat ftLocalMat
  split_ifs
  · exact diagonal_prod_blockSlice_mulVec hqD (fun _ => ftLocalCutSign s k B) v
  · exact abnLayerUnitary_tileBlocks_mulVec_prod hqD _ v

theorem ftLocalMat_mulVec_prod {D s k : ℕ} (hk : 1 ≤ k) (B : ℕ)
    (cut : Bool) (ℓ : Fin D) (hℓ : ℓ.1 ≤ 2 * k + 2)
    (v : Fin (2 ^ (ftBlockExp s k - k)) → TreeBits k → ℂ) :
    ftLocalMat (s := s) hk B cut ℓ *ᵥ
      (fun x => ∏ r, v r (blockSlice (hk_le_ftBlockExp s k) x r)) =
      fun x => ∏ r, (ftSubRowMat (s := s) hk B cut r ℓ *ᵥ v r)
        (blockSlice (hk_le_ftBlockExp s k) x r) := by
  unfold ftLocalMat ftSubRowMat
  split_ifs
  · exact diagonal_prod_blockSlice_mulVec (hk_le_ftBlockExp s k)
      (ftSubRowCutSign s k B) v
  · rw [ftBlockLayerNat_eq_stage1to3 s k hk hℓ]
    exact abnLayerUnitary_tileBlocks_mulVec_prod (hk_le_ftBlockExp s k) _ v

theorem ftGlobalPrefix_prod {D s k : ℕ} (hk : 1 ≤ k) (hqD : ftBlockExp s k ≤ D)
    (B : ℕ) (cut : Bool) (P : Fin D × Fin (2 ^ D) → ABNBellLabel) (t : ℕ) (ht : t ≤ D) :
    abnCustomPrefix (ftGlobalMat hk hqD B cut) P t ht (outKet 0) =
      fun x => ∏ b : Fin (2 ^ (D - ftBlockExp s k)),
        abnCustomPrefix (ftLocalMat (s := s) hk B cut)
          (fun loc => P (loc.1, mkWire hqD b loc.2)) t ht (outKet 0) (blockSlice hqD x b) := by
  rw [outKet_zero_eq_prod_blockSlice hqD]
  exact abnCustomPrefix_prod_blockSlice hqD _ _ P _ t ht (fun i _ => ftGlobalMat_mulVec_prod hk hqD B cut i)

theorem ftLocalPrefix_prod {D s k : ℕ} (hk : 1 ≤ k) (B : ℕ) (cut : Bool)
    (P : Fin D × Fin (2 ^ ftBlockExp s k) → ABNBellLabel)
    (t : ℕ) (ht : t ≤ D) (ht' : t ≤ 2 * k + 3) :
    abnCustomPrefix (ftLocalMat (s := s) hk B cut) P t ht (outKet 0) =
      fun x => ∏ r : Fin (2 ^ (ftBlockExp s k - k)),
        abnCustomPrefix (ftSubRowMat (s := s) hk B cut r)
          (fun loc => P (loc.1, mkWire (hk_le_ftBlockExp s k) r loc.2))
          t ht (outKet 0) (blockSlice (hk_le_ftBlockExp s k) x r) := by
  rw [outKet_zero_eq_prod_blockSlice (hk_le_ftBlockExp s k)]
  exact abnCustomPrefix_prod_blockSlice (hk_le_ftBlockExp s k) _ _ P _ t ht
    (fun i hi => ftLocalMat_mulVec_prod hk B cut i (by omega))

end

end TruthMines.Results.FaultTolerantVerifierBarrier
