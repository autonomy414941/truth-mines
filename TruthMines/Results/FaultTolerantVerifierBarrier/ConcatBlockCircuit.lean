module

public import TruthMines.Results.FaultTolerantVerifierBarrier.ConcatShorCSSCode

/-!
# Macro-Distance Concatenated-Shor + Non-Clifford Magic-Witness Verifier Circuit

Constructs the `2^D`-wire block/witness/branch wire geometry (`L = D / 32`, `M = 2^(6L + 4)`,
`R = 2^(D - (6L + 4))`, `m = 3^L · 9^L`, `r = dCode = 3^L`, `a = R · (M - m)`) and the shared-
skeleton YES/NO `2`-qubit unitary verifier circuit `ftConcatVerifierLayers : Bool → ...`:

1. **Stage 1 (`t = 0` and `1 ≤ t ≤ 6L`, `ℓMem = 6L + 1`)**:
   Layer `0` prepares `|+⟩` on all `3^L` branch root wires (`H ⊗ I` against dedicated branch dummy
   wires), followed by `L` uniform `6`-layer pure `H + CNOT` Clifford `E'_B` encoding levels
   preparing `|+_L(macroShorCode L)⟩` on `dataWire` while leaving all `witWire` untouched;
2. **Stage 2 (`t = ℓMem = 6L + 1`)**:
   Idle memory slice consisting exclusively of `2`-qubit identity gates (`g.U = 1`);
3. **Stage 3 (`t = ℓMem + 1 = 6L + 2`)**:
   Transversal non-Clifford magic-witness reflection `ctrlMagicReflMat = gateCtrl1 magicRefl1Q`
   (`¬ IsTwoQubitClifford ctrlMagicReflMat`) coupling `(dataWire D b idx, witWire D b idx)`;
4. **Stage 4 (`t = ℓMem + 2 = 6L + 3`)**:
   Shared-skeleton instance switch: identity (`U = 1`) on `inst = true` (YES), and a second
   transversal `ctrlMagicReflMat` on `inst = false` (NO, canceling Stage 3 identically across all
   `2^{R · m}` entangled witnesses via `ctrlMagicReflMat * ctrlMagicReflMat = 1`);
5. **Stage 5 (`6L + 4 ≤ t < 22L + 5`)**:
   `L` uniform `16`-layer zero-ancilla `MAJ_3` concatenated decoding levels (`shor9DecodeStepLayer`
   + `H_0`) followed by `1` final Hadamard layer mapping `|+_L⟩ ↦ |0⟩` and `|-_L⟩ ↦ |1⟩` on every
   branch root wire while uncomputing all other `9^L - 1` branch data wires to `|0⟩`;
6. **Stage 6 (`t = 22L + 5`)**:
   Parallel `CNOT` archive copy from the `r = 3^L` decoded branch roots to `repWire`;
7. **Stage 7 (`22L + 6 ≤ t < 29L + 6`)**:
   Zero-ancilla `7L`-layer `MAJ_3^{⊗ L}` tree (`maj3TreeLayer`) reducing the `3^L` branch roots
   onto `accWire` without touching `repWire`; and
8. **Stage 8 (`29L + 6 ≤ t < D`, including `D - 1`)**:
   Trailing identity padding (`g.U = 1`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.FaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-! ## 1. Intra-Block (`M = 2^(6L + 4)`) and Global (`2^D`) Ancilla/Witness Wire Geometry -/

/-- Concatenation depth schedule `L(D) = D / 32`. -/
def ftConcatLevel (D : ℕ) : ℕ :=
  D / 32

/-- Intra-block wire exponent `q(L) = 6 * L + 4` (`M = 2 ^ q = 16 · 64^L` wires per block). -/
def ftConcatBlockExp (L : ℕ) : ℕ :=
  6 * L + 4

/-- Block wire count `M(L) = 2 ^ (6 * L + 4)`. -/
def ftConcatM (L : ℕ) : ℕ :=
  2 ^ ftConcatBlockExp L

/-- Code block length `m(L) = 3^L * 9^L = 27^L`. -/
def ftConcatCodeLen (L : ℕ) : ℕ :=
  3 ^ L * 9 ^ L

/-- Per-block ancilla count `A_blk(L) = M(L) - m(L)`. -/
def ftConcatAncPerBlock (L : ℕ) : ℕ :=
  ftConcatM L - ftConcatCodeLen L

theorem ftConcatCodeLen_pos (L : ℕ) : 0 < ftConcatCodeLen L := by
  unfold ftConcatCodeLen
  positivity

theorem ftConcatCodeLen_lt_sixtyFour_pow (L : ℕ) :
    ftConcatCodeLen L ≤ 64 ^ L := by
  unfold ftConcatCodeLen
  have h27 : 3 ^ L * 9 ^ L = 27 ^ L := by rw [← Nat.mul_pow]
  rw [h27]
  exact Nat.pow_le_pow_left (by decide) L

theorem three_pow_le_sixtyFour_pow (L : ℕ) : 3 ^ L ≤ 64 ^ L :=
  Nat.pow_le_pow_left (by decide) L

theorem ftConcatM_eq_sixteen_mul (L : ℕ) :
    ftConcatM L = 16 * 64 ^ L := by
  unfold ftConcatM ftConcatBlockExp
  rw [Nat.pow_add]
  have h6 : 2 ^ (6 * L) = (2 ^ 6) ^ L := by rw [Nat.pow_mul]
  rw [h6]
  norm_num
  ring

theorem ftConcatCodeLen_lt_ftConcatM (L : ℕ) :
    ftConcatCodeLen L < ftConcatM L := by
  have h1 := ftConcatCodeLen_lt_sixtyFour_pow L
  have hpos : 0 < 64 ^ L := by positivity
  rw [ftConcatM_eq_sixteen_mul]
  omega

theorem four_sixtyFour_le_ftConcatAncPerBlock (L : ℕ) :
    4 * 64 ^ L ≤ ftConcatAncPerBlock L := by
  unfold ftConcatAncPerBlock
  have h1 := ftConcatCodeLen_lt_sixtyFour_pow L
  rw [ftConcatM_eq_sixteen_mul]
  omega

theorem even_ftConcatM (L : ℕ) : Even (ftConcatM L) := by
  rw [ftConcatM_eq_sixteen_mul]
  exact ⟨8 * 64 ^ L, by ring⟩

/-- Intra-block data wire `idx ∈ [0, 3^L * 9^L)` (inside `[0, 64^L)`). -/
def localConcatDataIdx (L : ℕ) (idx : Fin (ftConcatCodeLen L)) : Fin (ftConcatM L) :=
  ⟨idx.1, by
    have h1 := ftConcatCodeLen_lt_sixtyFour_pow L
    have h2 := idx.2
    rw [ftConcatM_eq_sixteen_mul]; omega⟩

/-- Intra-block Hadamard dummy partner wire `64^L + idx ∈ [64^L, 2 · 64^L)`. -/
def localConcatDummyIdx (L : ℕ) (idx : Fin (ftConcatCodeLen L)) : Fin (ftConcatM L) :=
  ⟨64 ^ L + idx.1, by
    have h1 := ftConcatCodeLen_lt_sixtyFour_pow L
    have h2 := idx.2
    rw [ftConcatM_eq_sixteen_mul]; omega⟩

/-- Intra-block repetition archive wire `2 · 64^L + br ∈ [2 · 64^L, 3 · 64^L)`. -/
def localConcatRepIdx (L : ℕ) (br : Fin (3 ^ L)) : Fin (ftConcatM L) :=
  ⟨2 * 64 ^ L + br.1, by
    have h1 := three_pow_le_sixtyFour_pow L
    have h2 := br.2
    rw [ftConcatM_eq_sixteen_mul]; omega⟩

/-- Intra-block witness wire `A_blk + idx ∈ [A_blk, M)`. -/
def localConcatWitIdx (L : ℕ) (idx : Fin (ftConcatCodeLen L)) : Fin (ftConcatM L) :=
  ⟨ftConcatAncPerBlock L + idx.1, by
    unfold ftConcatAncPerBlock
    have hlt := ftConcatCodeLen_lt_ftConcatM L
    have h2 := idx.2
    omega⟩

/-- Intra-block root wire of branch `br : Fin (3^L)` (`sub-index 0` of `9^L`). -/
def localBranchRootIdx (L : ℕ) (br : Fin (3 ^ L)) : Fin (ftConcatM L) :=
  localConcatDataIdx L (finProdFinEquiv (br, ⟨0, Nat.pos_of_ne_zero (pow_ne_zero L (by decide))⟩))

/-- Intra-block dummy partner of branch `br`'s root wire. -/
def localBranchDummyRootIdx (L : ℕ) (br : Fin (3 ^ L)) : Fin (ftConcatM L) :=
  localConcatDummyIdx L (finProdFinEquiv (br, ⟨0, Nat.pos_of_ne_zero (pow_ne_zero L (by decide))⟩))

/-- Intra-block `1`-local decision wire `localBranchRootIdx L ⟨0, _⟩`. -/
def localConcatAccIdx (L : ℕ) : Fin (ftConcatM L) :=
  localBranchRootIdx L (shorRowZero L)

theorem injective_localConcatDataIdx (L : ℕ) : Function.Injective (localConcatDataIdx L) := by
  intro i₁ i₂ h
  have hv : (localConcatDataIdx L i₁).1 = (localConcatDataIdx L i₂).1 := congrArg Fin.val h
  exact Fin.ext hv

theorem injective_localConcatDummyIdx (L : ℕ) : Function.Injective (localConcatDummyIdx L) := by
  intro i₁ i₂ h; have hv := congrArg Fin.val h; dsimp [localConcatDummyIdx] at hv
  exact Fin.ext (by omega)

theorem injective_localConcatRepIdx (L : ℕ) : Function.Injective (localConcatRepIdx L) := by
  intro b₁ b₂ h; have hv := congrArg Fin.val h; dsimp [localConcatRepIdx] at hv
  exact Fin.ext (by omega)

theorem injective_localConcatWitIdx (L : ℕ) : Function.Injective (localConcatWitIdx L) := by
  intro i₁ i₂ h; have hv := congrArg Fin.val h; dsimp [localConcatWitIdx] at hv
  exact Fin.ext (by omega)

theorem injective_localBranchRootIdx (L : ℕ) : Function.Injective (localBranchRootIdx L) := by
  intro b₁ b₂ h
  have hd := injective_localConcatDataIdx L h
  have hp := finProdFinEquiv.injective hd
  exact (Prod.mk.inj hp).1

theorem localConcatDataIdx_lt_anc (L : ℕ) (idx : Fin (ftConcatCodeLen L)) :
    (localConcatDataIdx L idx).1 < ftConcatAncPerBlock L := by
  dsimp [localConcatDataIdx]
  have h1 := ftConcatCodeLen_lt_sixtyFour_pow L
  have h2 := four_sixtyFour_le_ftConcatAncPerBlock L
  have h3 := idx.2
  omega

theorem localConcatDummyIdx_lt_anc (L : ℕ) (idx : Fin (ftConcatCodeLen L)) :
    (localConcatDummyIdx L idx).1 < ftConcatAncPerBlock L := by
  dsimp [localConcatDummyIdx]
  have h1 := ftConcatCodeLen_lt_sixtyFour_pow L
  have h2 := four_sixtyFour_le_ftConcatAncPerBlock L
  have h3 := idx.2
  omega

theorem localConcatRepIdx_lt_anc (L : ℕ) (br : Fin (3 ^ L)) :
    (localConcatRepIdx L br).1 < ftConcatAncPerBlock L := by
  dsimp [localConcatRepIdx]
  have h1 := three_pow_le_sixtyFour_pow L
  have h2 := four_sixtyFour_le_ftConcatAncPerBlock L
  have h3 := br.2
  omega

theorem localConcatAccIdx_lt_anc (L : ℕ) :
    (localConcatAccIdx L).1 < ftConcatAncPerBlock L :=
  localConcatDataIdx_lt_anc L _

theorem anc_le_localConcatWitIdx (L : ℕ) (idx : Fin (ftConcatCodeLen L)) :
    ftConcatAncPerBlock L ≤ (localConcatWitIdx L idx).1 := by
  dsimp [localConcatWitIdx]; omega

theorem localConcatDataIdx_ne_dummy (L : ℕ) (i₁ i₂ : Fin (ftConcatCodeLen L)) :
    localConcatDataIdx L i₁ ≠ localConcatDummyIdx L i₂ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [localConcatDataIdx, localConcatDummyIdx] at hv
  have h1 := ftConcatCodeLen_lt_sixtyFour_pow L
  have h2 := i₁.2
  omega

theorem localConcatDataIdx_ne_rep (L : ℕ) (i : Fin (ftConcatCodeLen L)) (br : Fin (3 ^ L)) :
    localConcatDataIdx L i ≠ localConcatRepIdx L br := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [localConcatDataIdx, localConcatRepIdx] at hv
  have h1 := ftConcatCodeLen_lt_sixtyFour_pow L
  have h2 := i.2
  omega

theorem localConcatDataIdx_ne_wit (L : ℕ) (i₁ i₂ : Fin (ftConcatCodeLen L)) :
    localConcatDataIdx L i₁ ≠ localConcatWitIdx L i₂ := by
  intro h
  have hlt := localConcatDataIdx_lt_anc L i₁
  have hge := anc_le_localConcatWitIdx L i₂
  rw [h] at hlt; omega

/-- Number of parallel macro-blocks `R(D, L) = 2 ^ (D - q(L))`. -/
def ftConcatR (D L : ℕ) : ℕ :=
  2 ^ (D - ftConcatBlockExp L)

/-- Global ancilla count `a(D, L) = R(D, L) * A_blk(L)`. -/
def ftConcatAncCount (D L : ℕ) : ℕ :=
  ftConcatR D L * ftConcatAncPerBlock L

theorem ftConcatR_mul_M {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    ftConcatR D L * ftConcatM L = 2 ^ D := by
  unfold ftConcatR ftConcatM
  rw [← Nat.pow_add, Nat.sub_add_cancel hqD]

theorem ftConcatAncCount_add_wit {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    ftConcatAncCount D L + ftConcatR D L * ftConcatCodeLen L = 2 ^ D := by
  unfold ftConcatAncCount ftConcatAncPerBlock
  have hlt := (ftConcatCodeLen_lt_ftConcatM L).le
  rw [← Nat.mul_add, Nat.sub_add_cancel hlt, ftConcatR_mul_M hqD]

theorem ftConcatAncCount_lt_two_pow {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    ftConcatAncCount D L < 2 ^ D := by
  have hsum := ftConcatAncCount_add_wit hqD
  have hR : 0 < ftConcatR D L := by unfold ftConcatR; positivity
  have hm : 0 < ftConcatCodeLen L := ftConcatCodeLen_pos L
  have hprod : 0 < ftConcatR D L * ftConcatCodeLen L := Nat.mul_pos hR hm
  omega

theorem two_pow_sub_ftConcatAncCount {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    2 ^ D - ftConcatAncCount D L = ftConcatR D L * ftConcatCodeLen L := by
  have hsum := ftConcatAncCount_add_wit hqD
  omega

/-- Global ancilla/witness-separated block wire map `Fin R → Fin M → Fin (2^D)`:
maps ancilla offsets `w < A_blk` into `[0, a)` and witness offsets `w ≥ A_blk` into `[a, 2^D)`. -/
def ftConcatBlockWire {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (w : Fin (ftConcatM L)) : Fin (2 ^ D) :=
  if hw : w.1 < ftConcatAncPerBlock L then
    ⟨b.1 * ftConcatAncPerBlock L + w.1, by
      have hb := b.2
      have h1 : (b.1 + 1) * ftConcatAncPerBlock L ≤ ftConcatR D L * ftConcatAncPerBlock L :=
        Nat.mul_le_mul_right _ hb
      have hlt := ftConcatAncCount_lt_two_pow hqD
      unfold ftConcatAncCount at hlt
      nlinarith⟩
  else
    ⟨ftConcatAncCount D L + b.1 * ftConcatCodeLen L + (w.1 - ftConcatAncPerBlock L), by
      have hb := b.2
      have hw_lt := w.2
      have hcode_lt := (ftConcatCodeLen_lt_ftConcatM L).le
      have hdiff : w.1 - ftConcatAncPerBlock L < ftConcatCodeLen L := by
        have hge : ftConcatAncPerBlock L ≤ w.1 := Nat.le_of_not_lt hw
        unfold ftConcatAncPerBlock at hge ⊢
        omega
      have h1 : (b.1 + 1) * ftConcatCodeLen L ≤ ftConcatR D L * ftConcatCodeLen L :=
        Nat.mul_le_mul_right _ hb
      have hsum := ftConcatAncCount_add_wit hqD
      nlinarith⟩

/-- Explicit inverse of `Function.uncurry (ftConcatBlockWire hqD)`. -/
def ftConcatBlockWireInv {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (j : Fin (2 ^ D)) : Fin (ftConcatR D L) × Fin (ftConcatM L) :=
  have hApos : 0 < ftConcatAncPerBlock L := by
    have := four_sixtyFour_le_ftConcatAncPerBlock L
    have : 0 < 64 ^ L := by positivity
    omega
  have hmpos : 0 < ftConcatCodeLen L := ftConcatCodeLen_pos L
  if hj : j.1 < ftConcatAncCount D L then
    (⟨j.1 / ftConcatAncPerBlock L, by
        unfold ftConcatAncCount at hj
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)⟩,
     ⟨j.1 % ftConcatAncPerBlock L, by
        have hmod := Nat.mod_lt j.1 hApos
        have hle : ftConcatAncPerBlock L ≤ ftConcatM L := Nat.sub_le _ _
        omega⟩)
  else
    let d := j.1 - ftConcatAncCount D L
    (⟨d / ftConcatCodeLen L, by
        have hrem : d < ftConcatR D L * ftConcatCodeLen L := by
          have hsum := ftConcatAncCount_add_wit hqD
          have hj2 := j.2
          dsimp [d]; omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem)⟩,
     ⟨ftConcatAncPerBlock L + d % ftConcatCodeLen L, by
        have hmod := Nat.mod_lt d hmpos
        unfold ftConcatAncPerBlock
        have hlt := ftConcatCodeLen_lt_ftConcatM L
        omega⟩)

/-- Exact equivalence `Fin R × Fin M ≃ Fin (2^D)` separating ancillas (`< a`) and witnesses (`≥ a`). -/
def ftConcatBlockEquiv {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    Fin (ftConcatR D L) × Fin (ftConcatM L) ≃ Fin (2 ^ D) where
  toFun p := ftConcatBlockWire hqD p.1 p.2
  invFun := ftConcatBlockWireInv hqD
  left_inv := by
    rintro ⟨b, w⟩
    have hApos : 0 < ftConcatAncPerBlock L := by
      have := four_sixtyFour_le_ftConcatAncPerBlock L
      have : 0 < 64 ^ L := by positivity
      omega
    have hmpos : 0 < ftConcatCodeLen L := ftConcatCodeLen_pos L
    unfold ftConcatBlockWireInv ftConcatBlockWire
    by_cases hw : w.1 < ftConcatAncPerBlock L
    · have hj : b.1 * ftConcatAncPerBlock L + w.1 < ftConcatAncCount D L := by
        unfold ftConcatAncCount
        have hb := b.2
        have h1 : (b.1 + 1) * ftConcatAncPerBlock L ≤ ftConcatR D L * ftConcatAncPerBlock L :=
          Nat.mul_le_mul_right _ hb
        nlinarith
      simp only [hw, ↓reduceDIte, hj]
      have hdiv : (b.1 * ftConcatAncPerBlock L + w.1) / ftConcatAncPerBlock L = b.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hApos, Nat.div_eq_of_lt hw, Nat.zero_add]
      have hmod : (b.1 * ftConcatAncPerBlock L + w.1) % ftConcatAncPerBlock L = w.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
      exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
    · have hnj : ¬ (ftConcatAncCount D L + b.1 * ftConcatCodeLen L +
          (w.1 - ftConcatAncPerBlock L) < ftConcatAncCount D L) := by omega
      simp only [hw, ↓reduceDIte, hnj]
      have hd : (ftConcatAncCount D L + b.1 * ftConcatCodeLen L +
          (w.1 - ftConcatAncPerBlock L)) - ftConcatAncCount D L =
          b.1 * ftConcatCodeLen L + (w.1 - ftConcatAncPerBlock L) := by omega
      have hrem : w.1 - ftConcatAncPerBlock L < ftConcatCodeLen L := by
        have hw_lt := w.2; unfold ftConcatAncPerBlock; omega
      have hdiv : (b.1 * ftConcatCodeLen L + (w.1 - ftConcatAncPerBlock L)) /
          ftConcatCodeLen L = b.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hmpos, Nat.div_eq_of_lt hrem, Nat.zero_add]
      have hmod : ftConcatAncPerBlock L +
          (b.1 * ftConcatCodeLen L + (w.1 - ftConcatAncPerBlock L)) % ftConcatCodeLen L = w.1 := by
        rw [Nat.add_comm (b.1 * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
        omega
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · dsimp; rw [hd, hdiv]
      · dsimp; rw [hd, hmod]
  right_inv j := by
    have hApos : 0 < ftConcatAncPerBlock L := by
      have := four_sixtyFour_le_ftConcatAncPerBlock L
      have : 0 < 64 ^ L := by positivity
      omega
    have hmpos : 0 < ftConcatCodeLen L := ftConcatCodeLen_pos L
    unfold ftConcatBlockWireInv ftConcatBlockWire
    by_cases hj : j.1 < ftConcatAncCount D L
    · have hmod_lt : j.1 % ftConcatAncPerBlock L < ftConcatAncPerBlock L := Nat.mod_lt _ hApos
      simp only [hj, ↓reduceDIte, hmod_lt]
      exact Fin.ext (by dsimp; have := Nat.div_add_mod j.1 (ftConcatAncPerBlock L); linarith)
    · have hnmod : ¬ (ftConcatAncPerBlock L +
          (j.1 - ftConcatAncCount D L) % ftConcatCodeLen L < ftConcatAncPerBlock L) := by omega
      simp only [hj, ↓reduceDIte, hnmod]
      refine Fin.ext ?_
      dsimp
      have hdm := Nat.div_add_mod (j.1 - ftConcatAncCount D L) (ftConcatCodeLen L)
      rw [Nat.mul_comm] at hdm
      have hge : ftConcatAncCount D L ≤ j.1 := by omega
      have hsub : (ftConcatAncPerBlock L +
          (j.1 - ftConcatAncCount D L) % ftConcatCodeLen L) - ftConcatAncPerBlock L =
          (j.1 - ftConcatAncCount D L) % ftConcatCodeLen L := by omega
      rw [hsub]
      omega

theorem bijective_uncurry_ftConcatBlockWire {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    Function.Bijective (Function.uncurry (ftConcatBlockWire hqD)) :=
  (ftConcatBlockEquiv hqD).bijective

/-- Global `m`-qubit CSS data wire embedding `Fin R → Fin (3^L * 9^L) → Fin (2^D)`. -/
def ftConcatDataWire {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (idx : Fin (ftConcatCodeLen L)) : Fin (2 ^ D) :=
  ftConcatBlockWire hqD b (localConcatDataIdx L idx)

/-- Global `m`-qubit quantum witness wire embedding `Fin R → Fin (3^L * 9^L) → Fin (2^D)`. -/
def ftConcatWitWire {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (idx : Fin (ftConcatCodeLen L)) : Fin (2 ^ D) :=
  ftConcatBlockWire hqD b (localConcatWitIdx L idx)

/-- Global `r = 3^L`-qubit repetition archive wire embedding `Fin R → Fin (3^L) → Fin (2^D)`. -/
def ftConcatRepWire {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (br : Fin (3 ^ L)) : Fin (2 ^ D) :=
  ftConcatBlockWire hqD b (localConcatRepIdx L br)

/-- Global `1`-local classical decision wire embedding `Fin R → Fin (2^D)`. -/
def ftConcatAccWire {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) : Fin (2 ^ D) :=
  ftConcatBlockWire hqD b (localConcatAccIdx L)

theorem injective_uncurry_ftConcatDataWire {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    Function.Injective (Function.uncurry (ftConcatDataWire hqD)) := by
  rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
  have hp : (b₁, localConcatDataIdx L i₁) = (b₂, localConcatDataIdx L i₂) :=
    (ftConcatBlockEquiv hqD).injective h
  exact Prod.ext (Prod.mk.inj hp).1 (injective_localConcatDataIdx L (Prod.mk.inj hp).2)

theorem injective_uncurry_ftConcatWitWire {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    Function.Injective (Function.uncurry (ftConcatWitWire hqD)) := by
  rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
  have hp : (b₁, localConcatWitIdx L i₁) = (b₂, localConcatWitIdx L i₂) :=
    (ftConcatBlockEquiv hqD).injective h
  exact Prod.ext (Prod.mk.inj hp).1 (injective_localConcatWitIdx L (Prod.mk.inj hp).2)

theorem injective_uncurry_ftConcatRepWire {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    Function.Injective (Function.uncurry (ftConcatRepWire hqD)) := by
  rintro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ h
  have hp : (b₁, localConcatRepIdx L a₁) = (b₂, localConcatRepIdx L a₂) :=
    (ftConcatBlockEquiv hqD).injective h
  exact Prod.ext (Prod.mk.inj hp).1 (injective_localConcatRepIdx L (Prod.mk.inj hp).2)

theorem injective_ftConcatAccWire {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D) :
    Function.Injective (ftConcatAccWire hqD) := by
  intro b₁ b₂ h
  have hp : (b₁, localConcatAccIdx L) = (b₂, localConcatAccIdx L) :=
    (ftConcatBlockEquiv hqD).injective h
  exact (Prod.mk.inj hp).1

theorem ftConcatDataWire_lt_anc {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (idx : Fin (ftConcatCodeLen L)) :
    (ftConcatDataWire hqD b idx).1 < ftConcatAncCount D L := by
  unfold ftConcatDataWire ftConcatBlockWire
  have hw := localConcatDataIdx_lt_anc L idx
  simp only [hw, ↓reduceDIte]
  unfold ftConcatAncCount
  have hb := b.2
  have h1 : (b.1 + 1) * ftConcatAncPerBlock L ≤ ftConcatR D L * ftConcatAncPerBlock L :=
    Nat.mul_le_mul_right _ hb
  nlinarith

theorem ftConcatRepWire_lt_anc {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (br : Fin (3 ^ L)) :
    (ftConcatRepWire hqD b br).1 < ftConcatAncCount D L := by
  unfold ftConcatRepWire ftConcatBlockWire
  have hw := localConcatRepIdx_lt_anc L br
  simp only [hw, ↓reduceDIte]
  unfold ftConcatAncCount
  have hb := b.2
  have h1 : (b.1 + 1) * ftConcatAncPerBlock L ≤ ftConcatR D L * ftConcatAncPerBlock L :=
    Nat.mul_le_mul_right _ hb
  nlinarith

theorem ftConcatAccWire_lt_anc {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) :
    (ftConcatAccWire hqD b).1 < ftConcatAncCount D L := by
  unfold ftConcatAccWire ftConcatBlockWire
  have hw := localConcatAccIdx_lt_anc L
  simp only [hw, ↓reduceDIte]
  unfold ftConcatAncCount
  have hb := b.2
  have h1 : (b.1 + 1) * ftConcatAncPerBlock L ≤ ftConcatR D L * ftConcatAncPerBlock L :=
    Nat.mul_le_mul_right _ hb
  nlinarith

theorem anc_le_ftConcatWitWire {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (idx : Fin (ftConcatCodeLen L)) :
    ftConcatAncCount D L ≤ (ftConcatWitWire hqD b idx).1 := by
  unfold ftConcatWitWire ftConcatBlockWire
  have hw : ¬ (localConcatWitIdx L idx).1 < ftConcatAncPerBlock L := by
    have := anc_le_localConcatWitIdx L idx; omega
  simp only [hw, ↓reduceDIte]
  omega

theorem ftConcatDataWire_ne_repWire {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (idx : Fin (ftConcatCodeLen L)) (br : Fin (3 ^ L)) :
    ftConcatDataWire hqD b idx ≠ ftConcatRepWire hqD b br := by
  intro h
  have hp : (b, localConcatDataIdx L idx) = (b, localConcatRepIdx L br) :=
    (ftConcatBlockEquiv hqD).injective h
  exact localConcatDataIdx_ne_rep L idx br (Prod.mk.inj hp).2

/-! ## 2. `mkHadamardGateList`, Concatenated `E'_B` / `Dec16` Schedule, and Global Block Lift -/

/-- Build a list of `2`-qubit `H ⊗ I` gates (`gateHadamardLeft`) across `(target, dummy)` pairs. -/
def mkHadamardGateList {m : ℕ} :
    ∀ (pairs : List (Fin m × Fin m)), (∀ p ∈ pairs, p.1 ≠ p.2) → List (ABNTwoQubitGate m)
  | [], _ => []
  | p :: ps, hne =>
      { j₁ := p.1
        j₂ := p.2
        hne := hne p List.mem_cons_self
        U := gateHadamardLeft } ::
        mkHadamardGateList ps (fun q hq => hne q (List.mem_cons_of_mem p hq))

theorem coveredWires_mkHadamardGateList {m : ℕ} :
    ∀ (pairs : List (Fin m × Fin m)) (hne : ∀ p ∈ pairs, p.1 ≠ p.2),
      coveredWires (mkHadamardGateList pairs hne) = pairs.flatMap fun p => [p.1, p.2]
  | [], _ => rfl
  | p :: ps, hne => by
      unfold mkHadamardGateList coveredWires
      rw [List.flatMap_cons, List.flatMap_cons]
      congr 1
      exact coveredWires_mkHadamardGateList ps _

theorem mkHadamardGateList_unitary {m : ℕ} :
    ∀ (pairs : List (Fin m × Fin m)) (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
      (g : ABNTwoQubitGate m),
      g ∈ mkHadamardGateList pairs hne → g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ
  | [], _, _, hg => by simp [mkHadamardGateList] at hg
  | p :: ps, hne, g, hg => by
      rcases List.mem_cons.1 hg with rfl | hrest
      · exact gateHadamardLeft_mem_unitaryGroup
      · exact mkHadamardGateList_unitary ps _ g hrest

/-- Sub-block data index `(9 * p + k) * 9^r < 9^L` when `p < 9^lv`, `k < 9`, and `lv + 1 + r = L`. -/
def shorStrideSubIdx {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (p : Fin (9 ^ lv)) (k : Fin 9) : Fin (9 ^ L) :=
  ⟨(9 * p.1 + k.1) * 9 ^ r, by
    have hp := p.2; have hk := k.2
    have hpos : 0 < 9 ^ r := by positivity
    have hpow : 9 ^ L = (9 * 9 ^ lv) * 9 ^ r := by
      rw [← hlv, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (9 ^ lv) 9]
    rw [hpow]
    have h1 : 9 * p.1 + k.1 + 1 ≤ 9 * 9 ^ lv := by omega
    calc
      (9 * p.1 + k.1) * 9 ^ r < (9 * p.1 + k.1 + 1) * 9 ^ r := by nlinarith
      _ ≤ (9 * 9 ^ lv) * 9 ^ r := Nat.mul_le_mul_right _ h1⟩

theorem injective_shorStrideSubIdx {L lv r : ℕ} (hlv : lv + 1 + r = L) :
    Function.Injective (Function.uncurry (shorStrideSubIdx hlv)) := by
  rintro ⟨p₁, k₁⟩ ⟨p₂, k₂⟩ h
  have hv := congrArg Fin.val h
  dsimp [Function.uncurry, shorStrideSubIdx] at hv
  have hpos : 0 < 9 ^ r := by positivity
  have hmul := Nat.eq_of_mul_eq_mul_right hpos hv
  have hk1 : k₁.1 < 9 := k₁.2
  have hk2 : k₂.1 < 9 := k₂.2
  have hp_eq : p₁.1 = p₂.1 := by omega
  have hk_eq : k₁.1 = k₂.1 := by omega
  exact Prod.ext (Fin.ext hp_eq) (Fin.ext hk_eq)

/-- Code index `(br, (9 * p + k) * 9^r)` inside `Fin (ftConcatCodeLen L)`. -/
def shorActiveCodeIdx {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (br : Fin (3 ^ L)) (p : Fin (9 ^ lv)) (k : Fin 9) : Fin (ftConcatCodeLen L) :=
  finProdFinEquiv (br, shorStrideSubIdx hlv p k)

theorem injective_shorActiveCodeIdx {L lv r : ℕ} (hlv : lv + 1 + r = L) :
    Function.Injective (fun t : Fin (3 ^ L) × Fin (9 ^ lv) × Fin 9 =>
      shorActiveCodeIdx hlv t.1 t.2.1 t.2.2) := by
  rintro ⟨b₁, p₁, k₁⟩ ⟨b₂, p₂, k₂⟩ h
  have hp := finProdFinEquiv.injective h
  have hb : b₁ = b₂ := (Prod.mk.inj hp).1
  have hpk := injective_shorStrideSubIdx hlv (Prod.mk.inj hp).2
  exact Prod.ext hb (Prod.ext (Prod.mk.inj hpk).1 (Prod.mk.inj hpk).2)

/-- List of all `(br, p)` active `9`-wire frames at level `(lv, r)`. -/
def shorFrameList (L lv : ℕ) : List (Fin (3 ^ L) × Fin (9 ^ lv)) :=
  (List.finRange (3 ^ L)).flatMap fun br =>
    (List.finRange (9 ^ lv)).map fun p => (br, p)

theorem nodup_shorFrameList (L lv : ℕ) : (shorFrameList L lv).Nodup := by
  unfold shorFrameList
  rw [List.nodup_flatMap]
  refine ⟨fun br _ => (List.nodup_finRange _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange _).imp fun {b₁ b₂} hne => ?_
  intro x hx1 hx2
  rw [List.mem_map] at hx1 hx2
  rcases hx1 with ⟨_, _, rfl⟩
  rcases hx2 with ⟨_, _, heq⟩
  exact hne (Prod.mk.inj heq).1.symm

/-- Hadamard `(data, dummy)` pairs on a chosen subset `ks : List (Fin 9)` of each frame. -/
def shorFrameHadamardPairs {L lv r : ℕ} (hlv : lv + 1 + r = L) (ks : List (Fin 9)) :
    List (Fin (ftConcatM L) × Fin (ftConcatM L)) :=
  (shorFrameList L lv).flatMap fun bp =>
    ks.map fun k =>
      let idx := shorActiveCodeIdx hlv bp.1 bp.2 k
      (localConcatDataIdx L idx, localConcatDummyIdx L idx)

theorem shorFrameHadamardPairs_ne {L lv r : ℕ} (hlv : lv + 1 + r = L) (ks : List (Fin 9)) :
    ∀ q ∈ shorFrameHadamardPairs hlv ks, q.1 ≠ q.2 := by
  intro q hq
  unfold shorFrameHadamardPairs at hq
  rw [List.mem_flatMap] at hq
  rcases hq with ⟨bp, _, hk⟩
  rw [List.mem_map] at hk
  rcases hk with ⟨k, _, rfl⟩
  exact localConcatDataIdx_ne_dummy L _ _

theorem shorFrameHadamardPairs_nodup_flat {L lv r : ℕ} (hlv : lv + 1 + r = L)
    {ks : List (Fin 9)} (hks : ks.Nodup) :
    ((shorFrameHadamardPairs hlv ks).flatMap fun q => [q.1, q.2]).Nodup := by
  unfold shorFrameHadamardPairs
  rw [List.flatMap_assoc, List.nodup_flatMap]
  constructor
  · intro bp _
    rw [List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun k _ => by simp [localConcatDataIdx_ne_dummy], ?_⟩
    refine hks.imp fun {k₁ k₂} hne w hw1 hw2 => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
    · have hidx := injective_localConcatDataIdx L h
      have hi : (bp.1, bp.2, k₁) = (bp.1, bp.2, k₂) := injective_shorActiveCodeIdx hlv hidx
      exact hne (Prod.mk.inj (Prod.mk.inj hi).2).2
    · exact localConcatDataIdx_ne_dummy L _ _ h
    · exact localConcatDataIdx_ne_dummy L _ _ h.symm
    · have hidx := injective_localConcatDummyIdx L h
      have hi : (bp.1, bp.2, k₁) = (bp.1, bp.2, k₂) := injective_shorActiveCodeIdx hlv hidx
      exact hne (Prod.mk.inj (Prod.mk.inj hi).2).2
  · refine (nodup_shorFrameList L lv).imp fun {bp₁ bp₂} hne w hw1 hw2 => ?_
    dsimp only at hw1 hw2
    rw [List.flatMap_map, List.mem_flatMap] at hw1 hw2
    rcases hw1 with ⟨k₁, _, h1⟩
    rcases hw2 with ⟨k₂, _, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · have hidx := injective_localConcatDataIdx L h
      have hi : (bp₁.1, bp₁.2, k₁) = (bp₂.1, bp₂.2, k₂) := injective_shorActiveCodeIdx hlv hidx
      exact hne (Prod.ext (Prod.mk.inj hi).1 (Prod.mk.inj (Prod.mk.inj hi).2).1)
    · exact localConcatDataIdx_ne_dummy L _ _ h
    · exact localConcatDataIdx_ne_dummy L _ _ h.symm
    · have hidx := injective_localConcatDummyIdx L h
      have hi : (bp₁.1, bp₁.2, k₁) = (bp₂.1, bp₂.2, k₂) := injective_shorActiveCodeIdx hlv hidx
      exact hne (Prod.ext (Prod.mk.inj hi).1 (Prod.mk.inj (Prod.mk.inj hi).2).1)

/-- CNOT `(data k₁, data k₂)` pairs on a chosen list of disjoint index pairs `kps` per frame. -/
def shorFrameCnotPairs {L lv r : ℕ} (hlv : lv + 1 + r = L) (kps : List (Fin 9 × Fin 9)) :
    List (Fin (ftConcatM L) × Fin (ftConcatM L)) :=
  (shorFrameList L lv).flatMap fun bp =>
    kps.map fun kp =>
      (localConcatDataIdx L (shorActiveCodeIdx hlv bp.1 bp.2 kp.1),
       localConcatDataIdx L (shorActiveCodeIdx hlv bp.1 bp.2 kp.2))

theorem shorFrameCnotPairs_ne {L lv r : ℕ} (hlv : lv + 1 + r = L)
    {kps : List (Fin 9 × Fin 9)} (hkps : ∀ kp ∈ kps, kp.1 ≠ kp.2) :
    ∀ q ∈ shorFrameCnotPairs hlv kps, q.1 ≠ q.2 := by
  intro q hq
  unfold shorFrameCnotPairs at hq
  rw [List.mem_flatMap] at hq
  rcases hq with ⟨bp, _, hk⟩
  rw [List.mem_map] at hk
  rcases hk with ⟨kp, hkp, rfl⟩
  intro heq
  dsimp only at heq
  have hidx := injective_localConcatDataIdx L heq
  have hi : (bp.1, bp.2, kp.1) = (bp.1, bp.2, kp.2) := injective_shorActiveCodeIdx hlv hidx
  exact hkps kp hkp (Prod.mk.inj (Prod.mk.inj hi).2).2

theorem shorFrameCnotPairs_nodup_flat {L lv r : ℕ} (hlv : lv + 1 + r = L)
    {kps : List (Fin 9 × Fin 9)} (hkps_nd : (kps.flatMap fun kp => [kp.1, kp.2]).Nodup) :
    ((shorFrameCnotPairs hlv kps).flatMap fun q => [q.1, q.2]).Nodup := by
  unfold shorFrameCnotPairs
  rw [List.flatMap_assoc, List.nodup_flatMap]
  constructor
  · intro bp _
    have hmap : ∀ l : List (Fin 9 × Fin 9), (l.map fun kp : Fin 9 × Fin 9 =>
        (localConcatDataIdx L (shorActiveCodeIdx hlv bp.1 bp.2 kp.1),
         localConcatDataIdx L (shorActiveCodeIdx hlv bp.1 bp.2 kp.2))).flatMap
        (fun q => [q.1, q.2]) =
      (l.flatMap fun kp => [kp.1, kp.2]).map
        (fun k => localConcatDataIdx L (shorActiveCodeIdx hlv bp.1 bp.2 k)) := by
      intro l
      induction l with
      | nil => rfl
      | cons kp rest ih => simp [List.flatMap_cons, ih]
    rw [hmap kps]
    refine hkps_nd.map fun k₁ k₂ h => ?_
    have hidx := injective_localConcatDataIdx L h
    have hi : (bp.1, bp.2, k₁) = (bp.1, bp.2, k₂) := injective_shorActiveCodeIdx hlv hidx
    exact (Prod.mk.inj (Prod.mk.inj hi).2).2
  · refine (nodup_shorFrameList L lv).imp fun {bp₁ bp₂} hne w hw1 hw2 => ?_
    dsimp only at hw1 hw2
    rw [List.flatMap_map, List.mem_flatMap] at hw1 hw2
    rcases hw1 with ⟨kp₁, _, h1⟩
    rcases hw2 with ⟨kp₂, _, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    all_goals
      have hidx := injective_localConcatDataIdx L h
      have hi : (bp₁.1, bp₁.2, _) = (bp₂.1, bp₂.2, _) := injective_shorActiveCodeIdx hlv hidx
      exact hne (Prod.ext (Prod.mk.inj hi).1 (Prod.mk.inj (Prod.mk.inj hi).2).1)

/-- `MAJ_3` triples `(data k₁, data k₂, data k₃)` on a chosen list `kts` per frame. -/
def shorFrameTriples {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (kts : List (Fin 9 × Fin 9 × Fin 9)) :
    List (Fin (ftConcatM L) × Fin (ftConcatM L) × Fin (ftConcatM L)) :=
  (shorFrameList L lv).flatMap fun bp =>
    kts.map fun kt =>
      (localConcatDataIdx L (shorActiveCodeIdx hlv bp.1 bp.2 kt.1),
       localConcatDataIdx L (shorActiveCodeIdx hlv bp.1 bp.2 kt.2.1),
       localConcatDataIdx L (shorActiveCodeIdx hlv bp.1 bp.2 kt.2.2))

theorem disjointWireTriples_shorFrameTriples {L lv r : ℕ} (hlv : lv + 1 + r = L)
    {kts : List (Fin 9 × Fin 9 × Fin 9)}
    (hkts : (kts.flatMap fun kt => [kt.1, kt.2.1, kt.2.2]).Nodup) :
    DisjointWireTriples (shorFrameTriples hlv kts) := by
  unfold DisjointWireTriples shorFrameTriples
  rw [List.flatMap_assoc, List.nodup_flatMap]
  constructor
  · intro bp _
    have hmap : ∀ l : List (Fin 9 × Fin 9 × Fin 9), (l.map fun kt : Fin 9 × Fin 9 × Fin 9 =>
        (localConcatDataIdx L (shorActiveCodeIdx hlv bp.1 bp.2 kt.1),
         localConcatDataIdx L (shorActiveCodeIdx hlv bp.1 bp.2 kt.2.1),
         localConcatDataIdx L (shorActiveCodeIdx hlv bp.1 bp.2 kt.2.2))).flatMap
        (fun t => [t.1, t.2.1, t.2.2]) =
      (l.flatMap fun kt => [kt.1, kt.2.1, kt.2.2]).map
        (fun k => localConcatDataIdx L (shorActiveCodeIdx hlv bp.1 bp.2 k)) := by
      intro l
      induction l with
      | nil => rfl
      | cons kt rest ih => simp [List.flatMap_cons, ih]
    rw [hmap kts]
    refine hkts.map fun k₁ k₂ h => ?_
    have hidx := injective_localConcatDataIdx L h
    have hi : (bp.1, bp.2, k₁) = (bp.1, bp.2, k₂) := injective_shorActiveCodeIdx hlv hidx
    exact (Prod.mk.inj (Prod.mk.inj hi).2).2
  · refine (nodup_shorFrameList L lv).imp fun {bp₁ bp₂} hne w hw1 hw2 => ?_
    dsimp only at hw1 hw2
    rw [List.flatMap_map, List.mem_flatMap] at hw1 hw2
    rcases hw1 with ⟨kt₁, _, h1⟩
    rcases hw2 with ⟨kt₂, _, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    all_goals
      have hidx := injective_localConcatDataIdx L h
      have hi : (bp₁.1, bp₁.2, _) = (bp₂.1, bp₂.2, _) := injective_shorActiveCodeIdx hlv hidx
      exact hne (Prod.ext (Prod.mk.inj hi).1 (Prod.mk.inj (Prod.mk.inj hi).2).1)

/-- Helper layer wrapping `shorFrameHadamardPairs` with `padDisjointGates`. -/
def shorFrameHadamardLayer {L lv r : ℕ} (hlv : lv + 1 + r = L) (ks : List (Fin 9)) :
    List (ABNTwoQubitGate (ftConcatM L)) :=
  padDisjointGates (ftConcatM L)
    (mkHadamardGateList (shorFrameHadamardPairs hlv ks) (shorFrameHadamardPairs_ne hlv ks))

theorem isWirePartitionLayer_shorFrameHadamardLayer {L lv r : ℕ} (hlv : lv + 1 + r = L)
    {ks : List (Fin 9)} (hks : ks.Nodup) :
    IsWirePartitionLayer (shorFrameHadamardLayer hlv ks) := by
  unfold shorFrameHadamardLayer
  apply isWirePartitionLayer_padDisjointGates (even_ftConcatM L)
  · exact mkHadamardGateList_unitary _ _
  · rw [coveredWires_mkHadamardGateList]
    exact shorFrameHadamardPairs_nodup_flat hlv hks

/-- Helper layer wrapping `shorFrameCnotPairs` with `padDisjointGates`. -/
def shorFrameCnotLayer {L lv r : ℕ} (hlv : lv + 1 + r = L) (kps : List (Fin 9 × Fin 9))
    (hkps : ∀ kp ∈ kps, kp.1 ≠ kp.2) :
    List (ABNTwoQubitGate (ftConcatM L)) :=
  padDisjointGates (ftConcatM L)
    (mkCtrlGateList pauliXMat (shorFrameCnotPairs hlv kps) (shorFrameCnotPairs_ne hlv hkps))

theorem isWirePartitionLayer_shorFrameCnotLayer {L lv r : ℕ} (hlv : lv + 1 + r = L)
    {kps : List (Fin 9 × Fin 9)} (hkps : ∀ kp ∈ kps, kp.1 ≠ kp.2)
    (hkps_nd : (kps.flatMap fun kp => [kp.1, kp.2]).Nodup) :
    IsWirePartitionLayer (shorFrameCnotLayer hlv kps hkps) := by
  unfold shorFrameCnotLayer
  apply isWirePartitionLayer_padDisjointGates (even_ftConcatM L)
  · exact mkCtrlGateList_unitary pauliXMat_mem_unitaryGroup _ _
  · rw [coveredWires_mkCtrlGateList]
    exact shorFrameCnotPairs_nodup_flat hlv hkps_nd

/-- Uniform `6`-layer pure `H + CNOT` Clifford `E'_B` encoder at level `(lv, r)` (`sub : Fin 6`). -/
def shorEncLevelLayer {L lv r : ℕ} (hlv : lv + 1 + r = L) (sub : Fin 6) :
    List (ABNTwoQubitGate (ftConcatM L)) :=
  match sub.1 with
  | 0 => shorFrameHadamardLayer hlv [0]
  | 1 => shorFrameCnotLayer hlv [(0, 3)] (by decide)
  | 2 => shorFrameCnotLayer hlv [(0, 6)] (by decide)
  | 3 => shorFrameHadamardLayer hlv [0, 3, 6]
  | 4 => shorFrameCnotLayer hlv [(0, 1), (3, 4), (6, 7)] (by decide)
  | _ => shorFrameCnotLayer hlv [(0, 2), (3, 5), (6, 8)] (by decide)

theorem isWirePartitionLayer_shorEncLevelLayer {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (sub : Fin 6) :
    IsWirePartitionLayer (shorEncLevelLayer hlv sub) := by
  fin_cases sub <;> unfold shorEncLevelLayer <;> dsimp
  · exact isWirePartitionLayer_shorFrameHadamardLayer hlv (by decide)
  · exact isWirePartitionLayer_shorFrameCnotLayer hlv (by decide) (by decide)
  · exact isWirePartitionLayer_shorFrameCnotLayer hlv (by decide) (by decide)
  · exact isWirePartitionLayer_shorFrameHadamardLayer hlv (by decide)
  · exact isWirePartitionLayer_shorFrameCnotLayer hlv (by decide) (by decide)
  · exact isWirePartitionLayer_shorFrameCnotLayer hlv (by decide) (by decide)

/-- Uniform `16`-layer zero-ancilla `Dec16` decoder (`15`-step `shor9DecodeStepLayer` + `H_0`)
at level `(lv, r)` (`sub : Fin 16`). -/
def shorDecLevelLayer {L lv r : ℕ} (hlv : lv + 1 + r = L) (sub : Fin 16) :
    List (ABNTwoQubitGate (ftConcatM L)) :=
  if h15 : sub.1 < 15 then
    shor9DecodeStepLayer (ftConcatM L)
      (shorFrameTriples hlv [(0, 1, 2), (3, 4, 5), (6, 7, 8)])
      (shorFrameTriples hlv [(0, 3, 6)])
      (disjointWireTriples_shorFrameTriples hlv (by decide))
      (disjointWireTriples_shorFrameTriples hlv (by decide))
      (mkHadamardGateList (shorFrameHadamardPairs hlv [0, 3, 6])
        (shorFrameHadamardPairs_ne hlv [0, 3, 6]))
      ⟨sub.1, h15⟩
  else
    shorFrameHadamardLayer hlv [0]

theorem isWirePartitionLayer_shorDecLevelLayer {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (sub : Fin 16) :
    IsWirePartitionLayer (shorDecLevelLayer hlv sub) := by
  unfold shorDecLevelLayer
  split_ifs with h15
  · refine isWirePartitionLayer_shor9DecodeStepLayer (even_ftConcatM L) _ _ _ _ _
      (mkHadamardGateList_unitary _ _) ?_ ⟨sub.1, h15⟩
    rw [coveredWires_mkHadamardGateList]
    exact shorFrameHadamardPairs_nodup_flat hlv (by decide)
  · exact isWirePartitionLayer_shorFrameHadamardLayer hlv (by decide)

/-- Parallel Hadamard `(localBranchRootIdx br, localBranchDummyRootIdx br)` pairs across `3^L`
branches. -/
def branchRootHadamardPairs (L : ℕ) :
    List (Fin (ftConcatM L) × Fin (ftConcatM L)) :=
  (List.finRange (3 ^ L)).map fun br => (localBranchRootIdx L br, localBranchDummyRootIdx L br)

theorem branchRootHadamardPairs_ne (L : ℕ) :
    ∀ q ∈ branchRootHadamardPairs L, q.1 ≠ q.2 := by
  intro q hq
  unfold branchRootHadamardPairs at hq
  rw [List.mem_map] at hq
  rcases hq with ⟨br, _, rfl⟩
  exact localConcatDataIdx_ne_dummy L _ _

theorem branchRootHadamardPairs_nodup_flat (L : ℕ) :
    ((branchRootHadamardPairs L).flatMap fun q => [q.1, q.2]).Nodup := by
  unfold branchRootHadamardPairs
  rw [List.flatMap_map, List.nodup_flatMap]
  refine ⟨fun br _ => by
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true, localBranchRootIdx, localBranchDummyRootIdx]
      exact localConcatDataIdx_ne_dummy L _ _, ?_⟩
  refine (List.nodup_finRange _).imp fun {b₁ b₂} hne w hw1 hw2 => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
  rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
  · exact hne (injective_localBranchRootIdx L h)
  · exact localConcatDataIdx_ne_dummy L _ _ h
  · exact localConcatDataIdx_ne_dummy L _ _ h.symm
  · have hi := injective_localConcatDummyIdx L h
    exact hne (Prod.mk.inj (finProdFinEquiv.injective hi)).1

/-- Parallel Hadamard layer on all `3^L` branch root wires (`t = 0` and `t = 22L + 4`). -/
def branchRootHadamardLayer (L : ℕ) : List (ABNTwoQubitGate (ftConcatM L)) :=
  padDisjointGates (ftConcatM L)
    (mkHadamardGateList (branchRootHadamardPairs L) (branchRootHadamardPairs_ne L))

theorem isWirePartitionLayer_branchRootHadamardLayer (L : ℕ) :
    IsWirePartitionLayer (branchRootHadamardLayer L) := by
  unfold branchRootHadamardLayer
  apply isWirePartitionLayer_padDisjointGates (even_ftConcatM L)
  · exact mkHadamardGateList_unitary _ _
  · rw [coveredWires_mkHadamardGateList]
    exact branchRootHadamardPairs_nodup_flat L

/-- Transversal `(localConcatDataIdx idx, localConcatWitIdx idx)` pairs (`idx : Fin (3^L * 9^L)`). -/
def magicWitnessPairs (L : ℕ) :
    List (Fin (ftConcatM L) × Fin (ftConcatM L)) :=
  (List.finRange (ftConcatCodeLen L)).map fun idx =>
    (localConcatDataIdx L idx, localConcatWitIdx L idx)

theorem magicWitnessPairs_ne (L : ℕ) :
    ∀ q ∈ magicWitnessPairs L, q.1 ≠ q.2 := by
  intro q hq
  unfold magicWitnessPairs at hq
  rw [List.mem_map] at hq
  rcases hq with ⟨idx, _, rfl⟩
  exact localConcatDataIdx_ne_wit L idx idx

theorem magicWitnessPairs_nodup_flat (L : ℕ) :
    ((magicWitnessPairs L).flatMap fun q => [q.1, q.2]).Nodup := by
  unfold magicWitnessPairs
  rw [List.flatMap_map, List.nodup_flatMap]
  refine ⟨fun idx _ => by simp [localConcatDataIdx_ne_wit], ?_⟩
  refine (List.nodup_finRange _).imp fun {i₁ i₂} hne w hw1 hw2 => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
  rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
  · exact hne (injective_localConcatDataIdx L h)
  · exact localConcatDataIdx_ne_wit L i₁ i₂ h
  · exact localConcatDataIdx_ne_wit L i₂ i₁ h.symm
  · exact hne (injective_localConcatWitIdx L h)

/-- Transversal non-Clifford magic-witness reflection layer (`ctrlMagicReflMat = gateCtrl1 magicRefl1Q`). -/
def magicWitnessCouplingLayer (L : ℕ) : List (ABNTwoQubitGate (ftConcatM L)) :=
  padDisjointGates (ftConcatM L)
    (mkCtrlGateList magicRefl1Q (magicWitnessPairs L) (magicWitnessPairs_ne L))

theorem isWirePartitionLayer_magicWitnessCouplingLayer (L : ℕ) :
    IsWirePartitionLayer (magicWitnessCouplingLayer L) := by
  unfold magicWitnessCouplingLayer
  apply isWirePartitionLayer_padDisjointGates (even_ftConcatM L)
  · exact mkCtrlGateList_unitary magicRefl1Q_mem_unitaryGroup _ _
  · rw [coveredWires_mkCtrlGateList]
    exact magicWitnessPairs_nodup_flat L

theorem mem_magicWitnessCouplingLayer_pair (L : ℕ) (idx : Fin (ftConcatCodeLen L)) :
    ∃ g ∈ magicWitnessCouplingLayer L,
      g.j₁ = localConcatDataIdx L idx ∧ g.j₂ = localConcatWitIdx L idx ∧
      g.U = ctrlMagicReflMat := by
  unfold magicWitnessCouplingLayer padDisjointGates
  have hmem_pair : (localConcatDataIdx L idx, localConcatWitIdx L idx) ∈ magicWitnessPairs L := by
    unfold magicWitnessPairs
    exact List.mem_map.2 ⟨idx, List.mem_finRange idx, rfl⟩
  have h_helper : ∀ (ps : List (Fin (ftConcatM L) × Fin (ftConcatM L)))
      (hne : ∀ q ∈ ps, q.1 ≠ q.2) (p₀ : Fin (ftConcatM L) × Fin (ftConcatM L)),
      p₀ ∈ ps →
      ∃ g ∈ mkCtrlGateList magicRefl1Q ps hne,
        g.j₁ = p₀.1 ∧ g.j₂ = p₀.2 ∧ g.U = ctrlMagicReflMat := by
    intro ps
    induction ps with
    | nil => intro _ _ h; simp at h
    | cons p rest ih =>
        intro hne p₀ hp₀
        rcases List.mem_cons.1 hp₀ with rfl | hrest
        · refine ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
        · rcases ih _ p₀ hrest with ⟨g, hg, h1, h2, h3⟩
          exact ⟨g, List.mem_cons_of_mem _ hg, h1, h2, h3⟩
  rcases h_helper (magicWitnessPairs L) (magicWitnessPairs_ne L) _ hmem_pair with
    ⟨g, hg, h1, h2, h3⟩
  exact ⟨g, List.mem_append_left _ hg, h1, h2, h3⟩

/-- Parallel `CNOT(localBranchRootIdx br → localConcatRepIdx br)` pairs (`br : Fin (3^L)`). -/
def concatRepCopyPairs (L : ℕ) :
    List (Fin (ftConcatM L) × Fin (ftConcatM L)) :=
  (List.finRange (3 ^ L)).map fun br => (localBranchRootIdx L br, localConcatRepIdx L br)

theorem concatRepCopyPairs_ne (L : ℕ) :
    ∀ q ∈ concatRepCopyPairs L, q.1 ≠ q.2 := by
  intro q hq
  unfold concatRepCopyPairs at hq
  rw [List.mem_map] at hq
  rcases hq with ⟨br, _, rfl⟩
  exact localConcatDataIdx_ne_rep L _ br

theorem concatRepCopyPairs_nodup_flat (L : ℕ) :
    ((concatRepCopyPairs L).flatMap fun q => [q.1, q.2]).Nodup := by
  unfold concatRepCopyPairs
  rw [List.flatMap_map, List.nodup_flatMap]
  refine ⟨fun br _ => by
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true, localBranchRootIdx]
      exact localConcatDataIdx_ne_rep L _ br, ?_⟩
  refine (List.nodup_finRange _).imp fun {b₁ b₂} hne w hw1 hw2 => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
  rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
  · exact hne (injective_localBranchRootIdx L h)
  · exact localConcatDataIdx_ne_rep L _ b₂ h
  · exact localConcatDataIdx_ne_rep L _ b₁ h.symm
  · exact hne (injective_localConcatRepIdx L h)

/-- Parallel `CNOT` repetition archive copy layer (`t = 22L + 5`). -/
def concatRepCopyLayer (L : ℕ) : List (ABNTwoQubitGate (ftConcatM L)) :=
  padDisjointGates (ftConcatM L)
    (mkCtrlGateList pauliXMat (concatRepCopyPairs L) (concatRepCopyPairs_ne L))

theorem isWirePartitionLayer_concatRepCopyLayer (L : ℕ) :
    IsWirePartitionLayer (concatRepCopyLayer L) := by
  unfold concatRepCopyLayer
  apply isWirePartitionLayer_padDisjointGates (even_ftConcatM L)
  · exact mkCtrlGateList_unitary pauliXMat_mem_unitaryGroup _ _
  · rw [coveredWires_mkCtrlGateList]
    exact concatRepCopyPairs_nodup_flat L

/-- Parallel `(localConcatDataIdx L idx, localConcatDummyIdx L idx)` pairs (`idx : Fin (3^L * 9^L)`),
ensuring every idle gate check at `ℓMem = 6 * L + 1` touches at most one data wire. -/
def dataDummyIdlePairs (L : ℕ) :
    List (Fin (ftConcatM L) × Fin (ftConcatM L)) :=
  (List.finRange (ftConcatCodeLen L)).map fun idx =>
    (localConcatDataIdx L idx, localConcatDummyIdx L idx)

theorem dataDummyIdlePairs_ne (L : ℕ) :
    ∀ q ∈ dataDummyIdlePairs L, q.1 ≠ q.2 := by
  intro q hq
  unfold dataDummyIdlePairs at hq
  rw [List.mem_map] at hq
  rcases hq with ⟨idx, _, rfl⟩
  exact localConcatDataIdx_ne_dummy L idx idx

theorem dataDummyIdlePairs_nodup_flat (L : ℕ) :
    ((dataDummyIdlePairs L).flatMap fun q => [q.1, q.2]).Nodup := by
  unfold dataDummyIdlePairs
  rw [List.flatMap_map, List.nodup_flatMap]
  refine ⟨fun idx _ => by simp [localConcatDataIdx_ne_dummy], ?_⟩
  refine (List.nodup_finRange _).imp fun {i₁ i₂} hne w hw1 hw2 => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
  rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
  · exact hne (injective_localConcatDataIdx L h)
  · exact localConcatDataIdx_ne_dummy L i₁ i₂ h
  · exact localConcatDataIdx_ne_dummy L i₂ i₁ h.symm
  · exact hne (injective_localConcatDummyIdx L h)

/-- Build a list of `2`-qubit identity gates (`U = 1`) from disjoint wire pairs. -/
def mkIdleGateList {m : ℕ} :
    ∀ (pairs : List (Fin m × Fin m)), (∀ p ∈ pairs, p.1 ≠ p.2) → List (ABNTwoQubitGate m)
  | [], _ => []
  | p :: rest, hne =>
      { j₁ := p.1
        j₂ := p.2
        hne := hne p List.mem_cons_self
        U := 1 } ::
      mkIdleGateList rest (fun q hq => hne q (List.mem_cons_of_mem p hq))

theorem coveredWires_mkIdleGateList {m : ℕ} :
    ∀ (pairs : List (Fin m × Fin m)) (hne : ∀ p ∈ pairs, p.1 ≠ p.2),
      coveredWires (mkIdleGateList pairs hne) = pairs.flatMap fun p => [p.1, p.2]
  | [], _ => rfl
  | p :: rest, hne => by
      simp only [mkIdleGateList, coveredWires, List.flatMap_cons]
      exact congrArg (fun l => p.1 :: p.2 :: l) (coveredWires_mkIdleGateList rest _)

theorem mkIdleGateList_U_eq_one {m : ℕ} :
    ∀ (pairs : List (Fin m × Fin m)) (hne : ∀ p ∈ pairs, p.1 ≠ p.2),
      ∀ g ∈ mkIdleGateList pairs hne, g.U = 1
  | [], _, _, hg => by simp [mkIdleGateList] at hg
  | p :: rest, hne, g, hg => by
      rcases List.mem_cons.1 hg with rfl | hrest
      · rfl
      · exact mkIdleGateList_U_eq_one rest _ g hrest

/-- Idle memory-slice layer (`t = 6 * L + 1`) pairing each data wire `idx` with its dedicated dummy
wire `idx` via `U = 1` and padding remaining non-data wires with `U = 1` pairs. -/
def dataDummyIdleLayer (L : ℕ) : List (ABNTwoQubitGate (ftConcatM L)) :=
  padDisjointGates (ftConcatM L)
    (mkIdleGateList (dataDummyIdlePairs L) (dataDummyIdlePairs_ne L))

theorem isWirePartitionLayer_dataDummyIdleLayer (L : ℕ) :
    IsWirePartitionLayer (dataDummyIdleLayer L) := by
  unfold dataDummyIdleLayer
  apply isWirePartitionLayer_padDisjointGates (even_ftConcatM L)
  · intro g hg
    rw [mkIdleGateList_U_eq_one _ _ g hg]
    exact one_mem _
  · rw [coveredWires_mkIdleGateList]
    exact dataDummyIdlePairs_nodup_flat L

theorem dataDummyIdleLayer_U_eq_one (L : ℕ) :
    ∀ g ∈ dataDummyIdleLayer L, g.U = 1 := by
  intro g hg
  unfold dataDummyIdleLayer padDisjointGates at hg
  rcases List.mem_append.1 hg with h1 | h2
  · exact mkIdleGateList_U_eq_one _ _ g h1
  · exact pairIdleGates_U_eq_one _ _ g h2

/-- Single-block `8`-stage gate schedule `localConcatLayerNat inst L t` on `M = 2^(6L + 4)` wires:
- `t = 0`: `branchRootHadamardLayer L`;
- `1 ≤ t ≤ 6 * L`: `L` uniform `6`-layer `E'_B` encoder levels (`lv = (t - 1) / 6`);
- `t = 6 * L + 1` (`ℓMem`): idle memory slice (`dataDummyIdleLayer L`);
- `t = 6 * L + 2` (`ℓMem + 1`): transversal non-Clifford `magicWitnessCouplingLayer L`;
- `t = 6 * L + 3` (`ℓMem + 2`): `padDisjointGates M []` if `inst = true`, else
  `magicWitnessCouplingLayer L` (`inst = false`, canceling Stage 3 identically);
- `6 * L + 4 ≤ t < 22 * L + 4`: `L` uniform `16`-layer `Dec16` decoder levels
  (`dlv = (t - (6 * L + 4)) / 16`, bottom-up `r = dlv`);
- `t = 22 * L + 4`: `branchRootHadamardLayer L` (`|±⟩ ↦ |0/1⟩`);
- `t = 22 * L + 5`: `concatRepCopyLayer L` (`CNOT` archive copy to `repWire`);
- `22 * L + 6 ≤ t < 29 * L + 6`: `7L`-layer `maj3TreeLayer` reducing `localBranchRootIdx` onto
  `localConcatAccIdx`;
- `t ≥ 29 * L + 6`: trailing identity padding (`padDisjointGates M []`). -/
def localConcatLayerNat (inst : Bool) (L t : ℕ) : List (ABNTwoQubitGate (ftConcatM L)) :=
  if h0 : t = 0 then
    branchRootHadamardLayer L
  else if h_enc : t ≤ 6 * L then
    let lv := (t - 1) / 6
    let sub : Fin 6 := ⟨(t - 1) % 6, Nat.mod_lt _ (by decide)⟩
    let r := L - 1 - lv
    have hlv : lv + 1 + r = L := by
      have hlt : lv < L := Nat.div_lt_of_lt_mul (by omega)
      dsimp [r]; omega
    shorEncLevelLayer hlv sub
  else if h_mem : t = 6 * L + 1 then
    dataDummyIdleLayer L
  else if h_m1 : t = 6 * L + 2 then
    magicWitnessCouplingLayer L
  else if h_m2 : t = 6 * L + 3 then
    if inst then padDisjointGates (ftConcatM L) [] else magicWitnessCouplingLayer L
  else if h_dec : t < 22 * L + 4 then
    let r := (t - (6 * L + 4)) / 16
    let sub : Fin 16 := ⟨(t - (6 * L + 4)) % 16, Nat.mod_lt _ (by decide)⟩
    let lv := L - 1 - r
    have hlv : lv + 1 + r = L := by
      have hlt : r < L := Nat.div_lt_of_lt_mul (by omega)
      dsimp [lv]; omega
    shorDecLevelLayer hlv sub
  else if t = 22 * L + 4 then
    branchRootHadamardLayer L
  else if t = 22 * L + 5 then
    concatRepCopyLayer L
  else if t < 29 * L + 6 then
    maj3TreeLayer (ftConcatM L) L (localBranchRootIdx L) (injective_localBranchRootIdx L)
      (t - (22 * L + 6))
  else
    padDisjointGates (ftConcatM L) []

theorem isWirePartitionLayer_localConcatLayerNat (inst : Bool) (L t : ℕ) :
    IsWirePartitionLayer (localConcatLayerNat inst L t) := by
  unfold localConcatLayerNat
  split_ifs with h0 h_enc h_mem h_m1 h_m2 h_inst h_dec h_bh h_rc h_maj
  · exact isWirePartitionLayer_branchRootHadamardLayer L
  · exact isWirePartitionLayer_shorEncLevelLayer _ _
  · exact isWirePartitionLayer_dataDummyIdleLayer L
  · exact isWirePartitionLayer_magicWitnessCouplingLayer L
  · exact isWirePartitionLayer_padDisjointGates (even_ftConcatM L) (by simp) (by simp [coveredWires])
  · exact isWirePartitionLayer_magicWitnessCouplingLayer L
  · exact isWirePartitionLayer_shorDecLevelLayer _ _
  · exact isWirePartitionLayer_branchRootHadamardLayer L
  · exact isWirePartitionLayer_concatRepCopyLayer L
  · exact isWirePartitionLayer_maj3TreeLayer (even_ftConcatM L) L (injective_localBranchRootIdx L) _
  · exact isWirePartitionLayer_padDisjointGates (even_ftConcatM L) (by simp) (by simp [coveredWires])

/-- Lift an intra-block `2`-qubit gate `g₀` into block `b : Fin R` via `ftConcatBlockWire hqD b`. -/
def liftConcatBlockGate {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (g₀ : ABNTwoQubitGate (ftConcatM L)) :
    ABNTwoQubitGate (2 ^ D) where
  j₁ := ftConcatBlockWire hqD b g₀.j₁
  j₂ := ftConcatBlockWire hqD b g₀.j₂
  hne h := by
    have hp : (b, g₀.j₁) = (b, g₀.j₂) := (ftConcatBlockEquiv hqD).injective h
    exact g₀.hne (Prod.mk.inj hp).2
  U := g₀.U

/-- Tile intra-block gate lists across all `R = 2^(D - q)` blocks via `ftConcatBlockWire hqD`. -/
def tileConcatBlocks {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (F : Fin (ftConcatR D L) → List (ABNTwoQubitGate (ftConcatM L))) :
    List (ABNTwoQubitGate (2 ^ D)) :=
  (List.finRange (ftConcatR D L)).flatMap fun b =>
    (F b).map (liftConcatBlockGate hqD b)

theorem mem_tileConcatBlocks_iff {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    {F : Fin (ftConcatR D L) → List (ABNTwoQubitGate (ftConcatM L))}
    {g : ABNTwoQubitGate (2 ^ D)} :
    g ∈ tileConcatBlocks hqD F ↔
      ∃ (b : Fin (ftConcatR D L)) (g₀ : ABNTwoQubitGate (ftConcatM L)),
        g₀ ∈ F b ∧ g = liftConcatBlockGate hqD b g₀ := by
  unfold tileConcatBlocks
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor <;> (rintro ⟨b, g₀, hg₀, h⟩; exact ⟨b, g₀, hg₀, h.symm⟩)

theorem isWirePartitionLayer_tileConcatBlocks {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    {F : Fin (ftConcatR D L) → List (ABNTwoQubitGate (ftConcatM L))}
    (hF : ∀ b : Fin (ftConcatR D L), IsWirePartitionLayer (F b)) :
    IsWirePartitionLayer (tileConcatBlocks hqD F) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases (mem_tileConcatBlocks_iff hqD).1 hg with ⟨b, g₀, hg₀, rfl⟩
    exact (hF b).1 g₀ hg₀
  · intro w
    unfold tileConcatBlocks
    rw [List.filter_flatMap, List.length_flatMap]
    let p₀ := (ftConcatBlockEquiv hqD).symm w
    let b₀ := p₀.1
    let u₀ := p₀.2
    have hw_eq : w = ftConcatBlockWire hqD b₀ u₀ :=
      ((ftConcatBlockEquiv hqD).apply_symm_apply w).symm
    have hsum_eq : ∀ L_blk : List (Fin (ftConcatR D L)),
        (L_blk.map fun b =>
          (((F b).map (liftConcatBlockGate hqD b)).filter fun g =>
            decide (w = g.j₁ ∨ w = g.j₂)).length).sum =
        (L_blk.filter fun b => decide (b = b₀)).length := by
      intro L_blk
      induction L_blk with
      | nil => rfl
      | cons b bs ih =>
          rw [List.map_cons, List.sum_cons]
          by_cases hb : b = b₀
          · subst hb
            have hhead : (((F b₀).map (liftConcatBlockGate hqD b₀)).filter
                fun g => decide (w = g.j₁ ∨ w = g.j₂)).length = 1 := by
              rw [List.filter_map, List.length_map]
              have hcongr : List.filter
                  ((fun g : ABNTwoQubitGate (2 ^ D) => decide (w = g.j₁ ∨ w = g.j₂)) ∘
                    liftConcatBlockGate hqD b₀) (F b₀) =
                  List.filter (fun g₀ : ABNTwoQubitGate (ftConcatM L) =>
                    decide (u₀ = g₀.j₁ ∨ u₀ = g₀.j₂)) (F b₀) := by
                refine List.filter_congr fun g₀ _ => ?_
                change decide (w = (liftConcatBlockGate hqD b₀ g₀).j₁ ∨
                    w = (liftConcatBlockGate hqD b₀ g₀).j₂) =
                  decide (u₀ = g₀.j₁ ∨ u₀ = g₀.j₂)
                rw [decide_eq_decide]
                dsimp [liftConcatBlockGate]
                rw [hw_eq]
                constructor
                · rintro (h1 | h2)
                  · left; exact (Prod.mk.inj ((ftConcatBlockEquiv hqD).injective h1)).2
                  · right; exact (Prod.mk.inj ((ftConcatBlockEquiv hqD).injective h2)).2
                · rintro (h1 | h2)
                  · left; rw [h1]
                  · right; rw [h2]
              rw [hcongr]
              exact (hF b₀).2 u₀
            rw [hhead, ih, List.filter_cons_of_pos (by simp), List.length_cons]
            omega
          · have hhead : (((F b).map (liftConcatBlockGate hqD b)).filter
                fun g => decide (w = g.j₁ ∨ w = g.j₂)).length = 0 := by
              rw [List.filter_map, List.length_map]
              have hempty : ((F b).filter
                  ((fun g : ABNTwoQubitGate (2 ^ D) => decide (w = g.j₁ ∨ w = g.j₂)) ∘
                    liftConcatBlockGate hqD b)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro g₀ _ hg₀
                change decide (w = (liftConcatBlockGate hqD b g₀).j₁ ∨
                    w = (liftConcatBlockGate hqD b g₀).j₂) = true at hg₀
                rw [decide_eq_true_eq, hw_eq] at hg₀
                dsimp [liftConcatBlockGate] at hg₀
                rcases hg₀ with h1 | h2
                · exact hb (Prod.mk.inj ((ftConcatBlockEquiv hqD).injective h1)).1.symm
                · exact hb (Prod.mk.inj ((ftConcatBlockEquiv hqD).injective h2)).1.symm
              rw [hempty]; rfl
            rw [hhead, zero_add, ih, List.filter_cons_of_neg (by simp [hb])]
    rw [hsum_eq]
    have hfilt : ∀ (n : ℕ) (x : Fin n),
        ((List.finRange n).filter fun y => decide (y = x)).length = 1 := by
      intro n x
      have hcount := List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange x)
      rwa [List.count_eq_length_filter] at hcount
    exact hfilt _ b₀

/-- Level-parameterized shared-skeleton YES/NO fault-tolerant CSS verifier circuit family
`ftConcatVerifierLayersL : Bool → ∀ (D L : ℕ), Fin D → List (ABNTwoQubitGate (2 ^ D))` supporting
arbitrary concatenation schedules `L(D)` (from `L(D) = Θ(log D)` polylog-overhead `1 / poly(D)`
adversarial fault tolerance up to `L(D) = D / 32` polynomial-in-`n` distance). -/
def ftConcatVerifierLayersL (inst : Bool) (D L : ℕ) (ℓ : Fin D) :
    List (ABNTwoQubitGate (2 ^ D)) :=
  if hqD : ftConcatBlockExp L ≤ D then
    tileConcatBlocks hqD fun _ => localConcatLayerNat inst L ℓ.1
  else
    padDisjointGates (2 ^ D) []

/-- Specialization at `L = ftConcatLevel D = D / 32`. -/
def ftConcatVerifierLayers (inst : Bool) (D : ℕ) (ℓ : Fin D) :
    List (ABNTwoQubitGate (2 ^ D)) :=
  ftConcatVerifierLayersL inst D (ftConcatLevel D) ℓ

theorem isWirePartitionLayer_ftConcatVerifierLayersL (inst : Bool) (D L : ℕ) (ℓ : Fin D) :
    IsWirePartitionLayer (ftConcatVerifierLayersL inst D L ℓ) := by
  unfold ftConcatVerifierLayersL
  split_ifs with hqD
  · exact isWirePartitionLayer_tileConcatBlocks hqD fun _ =>
      isWirePartitionLayer_localConcatLayerNat inst _ ℓ.1
  · have heven : Even (2 ^ D) := by
      rcases Nat.eq_zero_or_pos D with rfl | hpos
      · exact absurd ℓ.2 (Nat.not_lt_zero _)
      · rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨d, rfl⟩
        rw [Nat.pow_succ]; exact ⟨2 ^ d, by ring⟩
    exact isWirePartitionLayer_padDisjointGates heven (by simp) (by simp [coveredWires])

theorem intraBlock_ftConcatVerifierLayersL {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (inst : Bool) (ℓ : Fin D) :
    ∀ g ∈ ftConcatVerifierLayersL inst D L ℓ,
      ∃ (b : Fin (ftConcatR D L)) (w₁ w₂ : Fin (ftConcatM L)),
        g.j₁ = ftConcatBlockWire hqD b w₁ ∧ g.j₂ = ftConcatBlockWire hqD b w₂ := by
  intro g hg
  unfold ftConcatVerifierLayersL at hg
  simp only [hqD, ↓reduceDIte] at hg
  rcases (mem_tileConcatBlocks_iff hqD).1 hg with ⟨b, g₀, _, rfl⟩
  exact ⟨b, g₀.j₁, g₀.j₂, rfl, rfl⟩

theorem ftConcatVerifierLayersL_true_eq_false (D L : ℕ) (ℓ : Fin D)
    (hℓ : ℓ.1 ≠ (6 * L + 1) + 2) :
    ftConcatVerifierLayersL true D L ℓ = ftConcatVerifierLayersL false D L ℓ := by
  unfold ftConcatVerifierLayersL
  split_ifs with hqD
  · congr 1; funext _
    unfold localConcatLayerNat
    have hne : ℓ.1 ≠ 6 * L + 3 := by omega
    simp [hne]
  · rfl

theorem ftConcatVerifierLayersL_idle_mem {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hlt : 6 * L + 1 < D) :
    ∀ g ∈ ftConcatVerifierLayersL false D L ⟨6 * L + 1, hlt⟩, g.U = 1 := by
  intro g hg
  unfold ftConcatVerifierLayersL at hg
  simp only [hqD, ↓reduceDIte] at hg
  rcases (mem_tileConcatBlocks_iff hqD).1 hg with ⟨_, g₀, hg₀, rfl⟩
  unfold localConcatLayerNat at hg₀
  have hnot0 : ¬ (6 * L + 1 = 0) := by omega
  have hnot_enc : ¬ (6 * L + 1 ≤ 6 * L) := by omega
  simp only [hnot0, hnot_enc, ↓reduceDIte] at hg₀
  exact dataDummyIdleLayer_U_eq_one L g₀ hg₀

theorem ftConcatVerifierLayersL_idle_last {D L : ℕ} (hD : 0 < D)
    (hSched : 29 * L + 6 < D) (inst : Bool) :
    ∀ g ∈ ftConcatVerifierLayersL inst D L ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩, g.U = 1 := by
  have hqD : ftConcatBlockExp L ≤ D := by unfold ftConcatBlockExp; omega
  intro g hg
  unfold ftConcatVerifierLayersL at hg
  simp only [hqD, ↓reduceDIte] at hg
  rcases (mem_tileConcatBlocks_iff hqD).1 hg with ⟨_, g₀, hg₀, rfl⟩
  unfold localConcatLayerNat at hg₀
  have h1 : ¬ (D - 1 = 0) := by omega
  have h2 : ¬ (D - 1 ≤ 6 * L) := by omega
  have h3 : ¬ (D - 1 = 6 * L + 1) := by omega
  have h4 : ¬ (D - 1 = 6 * L + 2) := by omega
  have h5 : ¬ (D - 1 = 6 * L + 3) := by omega
  have h6 : ¬ (D - 1 < 22 * L + 4) := by omega
  have h7 : ¬ (D - 1 = 22 * L + 4) := by omega
  have h8 : ¬ (D - 1 = 22 * L + 5) := by omega
  have h9 : ¬ (D - 1 < 29 * L + 6) := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte, ↓reduceDIte] at hg₀
  exact padDisjointGates_nil_U_eq_one _ g₀ hg₀

theorem ftConcatVerifierLayersL_nonClifford_witness {D L : ℕ}
    (hqD : ftConcatBlockExp L ≤ D) (hlt : 6 * L + 2 < D)
    (b : Fin (ftConcatR D L)) (idx : Fin (ftConcatCodeLen L)) :
    ∃ g ∈ ftConcatVerifierLayersL false D L ⟨6 * L + 2, hlt⟩,
      ((g.j₁ = ftConcatDataWire hqD b idx ∧ g.j₂ = ftConcatWitWire hqD b idx) ∨
       (g.j₁ = ftConcatWitWire hqD b idx ∧ g.j₂ = ftConcatDataWire hqD b idx)) ∧
      ¬ IsTwoQubitClifford g.U := by
  rcases mem_magicWitnessCouplingLayer_pair L idx with ⟨g₀, hg₀, hj1, hj2, hU⟩
  refine ⟨liftConcatBlockGate hqD b g₀, ?_, ?_, ?_⟩
  · unfold ftConcatVerifierLayersL
    simp only [hqD, ↓reduceDIte]
    rw [mem_tileConcatBlocks_iff]
    refine ⟨b, g₀, ?_, rfl⟩
    unfold localConcatLayerNat
    have h1 : ¬ (6 * L + 2 = 0) := by omega
    have h2 : ¬ (6 * L + 2 ≤ 6 * L) := by omega
    have h3 : ¬ (6 * L + 2 = 6 * L + 1) := by omega
    simp only [h1, h2, h3, ↓reduceDIte]
    exact hg₀
  · left
    dsimp [liftConcatBlockGate, ftConcatDataWire, ftConcatWitWire]
    exact ⟨congrArg (ftConcatBlockWire hqD b) hj1, congrArg (ftConcatBlockWire hqD b) hj2⟩
  · change ¬ IsTwoQubitClifford g₀.U
    rw [hU]
    exact not_isTwoQubitClifford_ctrlMagicReflMat

theorem ftConcatBlockExp_le_of_ge (D : ℕ) (hD : 96 ≤ D) :
    ftConcatBlockExp (ftConcatLevel D) ≤ D := by
  unfold ftConcatBlockExp ftConcatLevel
  omega

theorem isWirePartitionLayer_ftConcatVerifierLayers (inst : Bool) (D : ℕ) (ℓ : Fin D) :
    IsWirePartitionLayer (ftConcatVerifierLayers inst D ℓ) :=
  isWirePartitionLayer_ftConcatVerifierLayersL inst D (ftConcatLevel D) ℓ

theorem intraBlock_ftConcatVerifierLayers {D : ℕ} (hD : 96 ≤ D) (inst : Bool) (ℓ : Fin D) :
    let hqD := ftConcatBlockExp_le_of_ge D hD
    ∀ g ∈ ftConcatVerifierLayers inst D ℓ,
      ∃ (b : Fin (ftConcatR D (ftConcatLevel D)))
        (w₁ w₂ : Fin (ftConcatM (ftConcatLevel D))),
        g.j₁ = ftConcatBlockWire hqD b w₁ ∧ g.j₂ = ftConcatBlockWire hqD b w₂ :=
  intraBlock_ftConcatVerifierLayersL (ftConcatBlockExp_le_of_ge D hD) inst ℓ

theorem ftConcatVerifierLayers_true_eq_false {D : ℕ} (_hD : 96 ≤ D) (ℓ : Fin D)
    (hℓ : ℓ.1 ≠ (6 * ftConcatLevel D + 1) + 2) :
    ftConcatVerifierLayers true D ℓ = ftConcatVerifierLayers false D ℓ :=
  ftConcatVerifierLayersL_true_eq_false D (ftConcatLevel D) ℓ hℓ

theorem ftConcatVerifierLayers_idle_mem {D : ℕ} (hD : 96 ≤ D) :
    let L := ftConcatLevel D
    have hlt : 6 * L + 1 < D := by unfold L ftConcatLevel; omega
    ∀ g ∈ ftConcatVerifierLayers false D ⟨6 * L + 1, hlt⟩, g.U = 1 :=
  ftConcatVerifierLayersL_idle_mem (ftConcatBlockExp_le_of_ge D hD) _

theorem ftConcatVerifierLayers_idle_last {D : ℕ} (hD96 : 96 ≤ D) (inst : Bool) :
    have hD : 0 < D := by omega
    ∀ g ∈ ftConcatVerifierLayers inst D ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩, g.U = 1 :=
  ftConcatVerifierLayersL_idle_last (by omega) (by unfold ftConcatLevel; omega) inst

theorem ftConcatVerifierLayers_nonClifford_witness {D : ℕ} (hD : 96 ≤ D) :
    let L := ftConcatLevel D
    let hqD := ftConcatBlockExp_le_of_ge D hD
    have hlt : 6 * L + 2 < D := by unfold L ftConcatLevel; omega
    ∀ (b : Fin (ftConcatR D L)) (idx : Fin (ftConcatCodeLen L)),
      ∃ g ∈ ftConcatVerifierLayers false D ⟨6 * L + 2, hlt⟩,
        ((g.j₁ = ftConcatDataWire hqD b idx ∧ g.j₂ = ftConcatWitWire hqD b idx) ∨
         (g.j₁ = ftConcatWitWire hqD b idx ∧ g.j₂ = ftConcatDataWire hqD b idx)) ∧
        ¬ IsTwoQubitClifford g.U :=
  ftConcatVerifierLayersL_nonClifford_witness (ftConcatBlockExp_le_of_ge D hD)
    (by unfold ftConcatLevel; omega)

end

end TruthMines.Results.FaultTolerantVerifierBarrier
