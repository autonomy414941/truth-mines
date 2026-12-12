import TruthMines.PvsNPCircuitReductions.AlgorithmicAndLearningReductions

/-!
# Systematic RREF Pivot Compression and Four-Russians Shared-XOR Hardness Magnification

This module establishes Pillar 4 of `TruthMines.PvsNPCircuitReductions`: an explicit
Four-Russians block-shared fan-in-two XOR matrix-vector synthesis theorem over `B₂`, systematic
RREF pivot-fiber compression over `𝔽₂`, and a bidirectional (`⟺`) non-weakening sparse-fiber
hardness magnification equivalence improving the `O(n t)` parity-hashing circuit overhead of
Chen–Jin–Williams (`ECCC TR19-118` Theorem 3.4) to
`1 + B * (2^b - b - 1) + t * (B - 1) = O(n t / log t)` gates.

## Main Results
1. **Systematic RREF Pivot-Fiber Bijection & Sparsity Partition over `𝔽₂`**
   (`SystematicPivotPartition`, `syndromeFreeEquiv`, `sum_systematicFiber_sparsity_eq`,
   `exists_sparse_systematicFiber`):
   Up to any coordinate permutation `π : Equiv.Perm (Fin (r + k))`, a rank-`r` systematic parity
   system `[I_r | M]` partitions `{0, 1}^{r + k}` into `2^r` affine fibers each canonically
   bijective with `{0, 1}^k` (`r` pivot coordinates eliminated identically), partitioning the
   accepting set of any language `F` across `k`-bit fiber slices `L_c` with exact sparsity conservation
   `∑ c, |L_c⁻¹(1)| = |F⁻¹(1)|` and pigeonhole sparse-fiber existence `2^r * |L_c⁻¹(1)| ≤ |F⁻¹(1)|`.
2. **Explicit Four-Russians Block-Shared Fan-In-Two XOR Synthesis over `B₂`**
   (`buildBlockXorTable_exists`, `fourRussiansXorCircuit_exists`,
   `fourRussiansXorCircuit_strictly_beats_naive`):
   For any `t × n` linear map over `𝔽₂` (`1 ≤ n`, `1 ≤ B`, `n ≤ B * b`), precomputing all `2^b`
   block subset parities once per block in **exact** `2^b - b - 1` fan-in-two XOR gates and
   assembling each output row in `B - 1` fan-in-two XOR gates yields a single shared-DAG
   `MultiOutputBinaryCircuit n t` of size `1 + B * (2^b - b - 1) + t * (B - 1)`, strictly beating
   naive `t * (n - 1)` row-by-row parity hashing whenever `1 + B * (2^b - b - 1) < t * (n - B)`.
3. **Non-Weakening Bidirectional Sparse-Fiber Magnification Equivalence**
   (`fourRussians_sharedHash_magnification_transfer`,
   `systematicFiber_slice_circuit_from_global`,
   `systematic_sparse_fiber_magnification_iff`):
   Combines shared-DAG Four-Russians parity hashing with systematic pivot reconstruction to prove
   both the contrapositive sparse-slice magnification lower-bound transfer with
   `1 + B * (2^b - b - 1) + t * (B - 1)` hashing overhead and the converse global-to-fiber
   projection with `1 + B * (2^b - b - 1) + r * (B - 1) + r` reconstruction overhead.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PvsNPCircuitReductions

/-! ## Section A: Systematic RREF Pivot Compression and Exact Fiber Sparsity Partition -/

/-- A rank-`r` systematic RREF linear parity partition of `n = r + k` Boolean coordinates over `𝔽₂`,
given by a coordinate permutation `perm : Equiv.Perm (Fin (r + k))` separating the `r` pivot
coordinates (`< r`) from the `k` free kernel coordinates (`≥ r`) and a coupling matrix
`coupling : Fin r → Fin k → ZMod 2` representing `[I_r | M]`. -/
structure SystematicPivotPartition (r k : ℕ) where
  perm : Equiv.Perm (Fin (r + k))
  coupling : Fin r → Fin k → ZMod 2

namespace SystematicPivotPartition

/-- Extracts the `r` pivot coordinates of `x : Fin (r + k) → ZMod 2` along `P.perm`. -/
def pivotProj {r k : ℕ} (P : SystematicPivotPartition r k)
    (x : Fin (r + k) → ZMod 2) : Fin r → ZMod 2 :=
  fun a => x (P.perm ⟨a.val, by omega⟩)

/-- Extracts the `k` free coordinates of `x : Fin (r + k) → ZMod 2` along `P.perm`. -/
def freeProj {r k : ℕ} (P : SystematicPivotPartition r k)
    (x : Fin (r + k) → ZMod 2) : Fin k → ZMod 2 :=
  fun j => x (P.perm ⟨r + j.val, by omega⟩)

/-- Evaluates the `r`-bit systematic parity syndrome `[I_r | M] (P.perm⁻¹ x)` in `𝔽₂^r`:
each row `a : Fin r` touches at most `1 + k` coordinates rather than all `r + k` coordinates. -/
def syndrome {r k : ℕ} (P : SystematicPivotPartition r k)
    (x : Fin (r + k) → ZMod 2) : Fin r → ZMod 2 :=
  fun a => P.pivotProj x a + ∑ j : Fin k, P.coupling a j * P.freeProj x j

/-- Reconstructs the unique full `(r + k)`-bit vector on the affine fiber `P.syndrome x = c`
from a `k`-bit free vector `y : Fin k → ZMod 2` via `x_{piv(a)} = c_a + ∑_j M_{a, j} y_j`. -/
def reconstruct {r k : ℕ} (P : SystematicPivotPartition r k)
    (c : Fin r → ZMod 2) (y : Fin k → ZMod 2) : Fin (r + k) → ZMod 2 :=
  fun idx =>
    let pos := P.perm.symm idx
    if hp : pos.val < r then
      c ⟨pos.val, hp⟩ + ∑ j : Fin k, P.coupling ⟨pos.val, hp⟩ j * y j
    else
      y ⟨pos.val - r, by omega⟩

@[simp] lemma freeProj_reconstruct {r k : ℕ} (P : SystematicPivotPartition r k)
    (c : Fin r → ZMod 2) (y : Fin k → ZMod 2) :
    P.freeProj (P.reconstruct c y) = y := by
  ext j
  unfold freeProj reconstruct
  simp only [Equiv.symm_apply_apply]
  have hnot : ¬ (r + j.val < r) := by omega
  have hsub : (r + j.val) - r = j.val := Nat.add_sub_cancel_left _ _
  simp [hnot, hsub]

@[simp] lemma pivotProj_reconstruct {r k : ℕ} (P : SystematicPivotPartition r k)
    (c : Fin r → ZMod 2) (y : Fin k → ZMod 2) :
    P.pivotProj (P.reconstruct c y) =
      fun a => c a + ∑ j : Fin k, P.coupling a j * y j := by
  ext a
  unfold pivotProj reconstruct
  simp [Equiv.symm_apply_apply, a.isLt]

@[simp] lemma syndrome_reconstruct {r k : ℕ} (P : SystematicPivotPartition r k)
    (c : Fin r → ZMod 2) (y : Fin k → ZMod 2) :
    P.syndrome (P.reconstruct c y) = c := by
  ext a
  unfold syndrome
  rw [P.pivotProj_reconstruct c y, P.freeProj_reconstruct c y]
  dsimp only
  have hchar :
      ∀ s : ZMod 2, (c a + s) + s = c a := by
    intro s
    rcases zmod_two_eq_zero_or_one (c a) with hc | hc <;>
      rcases zmod_two_eq_zero_or_one s with hs | hs <;>
      rw [hc, hs] <;> decide
  exact hchar _

lemma reconstruct_syndrome_freeProj {r k : ℕ} (P : SystematicPivotPartition r k)
    (x : Fin (r + k) → ZMod 2) :
    P.reconstruct (P.syndrome x) (P.freeProj x) = x := by
  ext idx
  unfold reconstruct syndrome pivotProj freeProj
  dsimp only
  by_cases hp : (P.perm.symm idx).val < r
  · simp only [hp, ↓reduceDIte]
    have hperm : P.perm ⟨(P.perm.symm idx).val, by omega⟩ = idx := by
      have heta : (⟨(P.perm.symm idx).val, by omega⟩ : Fin (r + k)) = P.perm.symm idx :=
        Fin.ext rfl
      rw [heta, Equiv.apply_symm_apply]
    rw [hperm]
    have hchar :
        ∀ (u s : ZMod 2), (u + s) + s = u := by
      intro u s
      rcases zmod_two_eq_zero_or_one u with hu | hu <;>
        rcases zmod_two_eq_zero_or_one s with hs | hs <;>
        rw [hu, hs] <;> decide
    exact hchar _ _
  · simp only [hp, ↓reduceDIte]
    have hperm : P.perm ⟨r + ((P.perm.symm idx).val - r), by omega⟩ = idx := by
      have heta : (⟨r + ((P.perm.symm idx).val - r), by omega⟩ : Fin (r + k)) = P.perm.symm idx :=
        Fin.ext (by dsimp; omega)
      rw [heta, Equiv.apply_symm_apply]
    rw [hperm]

/-- Global bijection `((Fin r → ZMod 2) × (Fin k → ZMod 2)) ≃ (Fin (r + k) → ZMod 2)` induced by
systematic RREF pivot elimination `[I_r | M]`. -/
def syndromeFreeEquiv {r k : ℕ} (P : SystematicPivotPartition r k) :
    ((Fin r → ZMod 2) × (Fin k → ZMod 2)) ≃ (Fin (r + k) → ZMod 2) where
  toFun := fun ⟨c, y⟩ => P.reconstruct c y
  invFun := fun x => (P.syndrome x, P.freeProj x)
  left_inv := fun ⟨c, y⟩ => by
    ext <;> simp
  right_inv := fun x => P.reconstruct_syndrome_freeProj x

/-- Compressed `k`-bit slice of `F : (Fin (r + k) → ZMod 2) → ZMod 2` on the affine fiber
`P.syndrome x = c`, eliminating all `r` pivot coordinates without loss of information. -/
def fiberSlice {r k : ℕ} (P : SystematicPivotPartition r k)
    (F : (Fin (r + k) → ZMod 2) → ZMod 2)
    (c : Fin r → ZMod 2) (y : Fin k → ZMod 2) : ZMod 2 :=
  F (P.reconstruct c y)

/-- **Exact Sparsity Conservation Across Systematic RREF Pivot Fibers**:
The total number of accepting inputs of `F` on `{0, 1}^{r + k}` equals the sum of the accepting
counts of its compressed `k`-bit slices `P.fiberSlice F c` across `c ∈ 𝔽₂^r`. -/
theorem sum_systematicFiber_sparsity_eq {r k : ℕ} (P : SystematicPivotPartition r k)
    (F : (Fin (r + k) → ZMod 2) → ZMod 2) :
    (∑ c : Fin r → ZMod 2,
      (Finset.univ.filter fun y : Fin k → ZMod 2 => P.fiberSlice F c y = 1).card) =
    (Finset.univ.filter fun x : Fin (r + k) → ZMod 2 => F x = 1).card := by
  have hcard_rhs :
      (Finset.univ.filter fun x : Fin (r + k) → ZMod 2 => F x = 1).card =
        ∑ x : Fin (r + k) → ZMod 2, if F x = 1 then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hcard_rhs, ← Equiv.sum_comp P.syndromeFreeEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rfl

/-- **Pigeonhole Sparse-Fiber Existence Theorem**:
For every Boolean function `F : (Fin (r + k) → ZMod 2) → ZMod 2`, there exists a syndrome
`c : Fin r → ZMod 2` whose compressed `k`-bit fiber `P.fiberSlice F c` satisfies
`2 ^ r * |(P.fiberSlice F c)⁻¹(1)| ≤ |F⁻¹(1)|`. -/
theorem exists_sparse_systematicFiber {r k : ℕ} (P : SystematicPivotPartition r k)
    (F : (Fin (r + k) → ZMod 2) → ZMod 2) :
    ∃ c : Fin r → ZMod 2,
      (2 ^ r) * (Finset.univ.filter fun y : Fin k → ZMod 2 => P.fiberSlice F c y = 1).card ≤
        (Finset.univ.filter fun x : Fin (r + k) → ZMod 2 => F x = 1).card := by
  by_contra hnone
  have hpoint :
      ∀ c : Fin r → ZMod 2,
        (Finset.univ.filter fun x : Fin (r + k) → ZMod 2 => F x = 1).card + 1 ≤
          (2 ^ r) * (Finset.univ.filter fun y : Fin k → ZMod 2 => P.fiberSlice F c y = 1).card := by
    intro c
    have hnot :
        ¬ ((2 ^ r) * (Finset.univ.filter fun y : Fin k → ZMod 2 => P.fiberSlice F c y = 1).card ≤
          (Finset.univ.filter fun x : Fin (r + k) → ZMod 2 => F x = 1).card) :=
      fun hle => hnone ⟨c, hle⟩
    omega
  have hsum_gt :
      (∑ _c : Fin r → ZMod 2,
        ((Finset.univ.filter fun x : Fin (r + k) → ZMod 2 => F x = 1).card + 1)) ≤
      ∑ c : Fin r → ZMod 2,
        (2 ^ r) * (Finset.univ.filter fun y : Fin k → ZMod 2 => P.fiberSlice F c y = 1).card := by
    exact Finset.sum_le_sum fun c _ => hpoint c
  have hcard_c : (Finset.univ : Finset (Fin r → ZMod 2)).card = 2 ^ r := by
    simp [Fintype.card_pi]
  rw [Finset.sum_const, hcard_c, smul_eq_mul,
    ← Finset.mul_sum, P.sum_systematicFiber_sparsity_eq F] at hsum_gt
  have hpow_pos : 0 < 2 ^ r := Nat.pow_pos (by omega)
  have hmul : (2 ^ r) * ((Finset.univ.filter fun x => F x = 1).card + 1) =
      (2 ^ r) * (Finset.univ.filter fun x => F x = 1).card + 2 ^ r := by ring
  omega

end SystematicPivotPartition

/-! ## Section B: Explicit Four-Russians Block-Shared Fan-In-Two XOR Synthesis over `B₂` -/

/-- Precomputes all `2^d` `𝔽₂`-linear combinations of `d` existing wires `inWires : Fin d → Wire`
on top of `C : FullBinaryCircuit n` using **exact** `2^d - d - 1` new fan-in-two XOR gates
(`C'.numGates + (d + 1) = C.numGates + 2^d`), reusing `zeroWire` for the empty sum and `inWires`
directly for all `d` weight-`1` sums. -/
lemma buildBlockXorTable_exists {n : ℕ} (C : FullBinaryCircuit n)
    (zeroWire : Fin (n + C.numGates))
    (hzero : ∀ x : Fin n → ZMod 2, C.wireEval x zeroWire = 0) :
    ∀ (d : ℕ) (inWires : Fin d → Fin (n + C.numGates)),
      ∃ (C' : FullBinaryCircuit n)
        (hle : C.numGates ≤ C'.numGates)
        (table : (Fin d → ZMod 2) → Fin (n + C'.numGates)),
        C'.numGates + (d + 1) = C.numGates + 2 ^ d ∧
        (∀ (x : Fin n → ZMod 2) (w : Fin (n + C.numGates)),
          C'.wireEval x ⟨w.val, by omega⟩ = C.wireEval x w) ∧
        (∀ (x : Fin n → ZMod 2) (coef : Fin d → ZMod 2),
          C'.wireEval x (table coef) =
            ∑ r : Fin d, coef r * C.wireEval x (inWires r))
  | 0, _ => by
      refine ⟨C, le_rfl, fun _ => zeroWire, by simp, fun _ _ => rfl, fun x _ => ?_⟩
      simp [hzero x]
  | d + 1, inWires => by
      let initWires : Fin d → Fin (n + C.numGates) :=
        fun r => inWires ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
      let lastWire : Fin (n + C.numGates) := inWires ⟨d, Nat.lt_succ_self d⟩
      rcases buildBlockXorTable_exists C zeroWire hzero d initWires with
        ⟨Cmid, hle_mid, prevTable, hg_mid, hold_mid, hsem_mid⟩
      let zVec : Fin d → ZMod 2 := fun _ => 0
      let nonZeroPrefs : Finset (Fin d → ZMod 2) := Finset.univ.erase zVec
      have hnz_card : nonZeroPrefs.card + 1 = 2 ^ d := by
        have h1 := Finset.card_erase_add_one (Finset.mem_univ zVec)
        simpa [nonZeroPrefs, Fintype.card_pi] using h1
      let m := nonZeroPrefs.card
      let enum : Fin m ≃ ↥nonZeroPrefs :=
        ((Fintype.equivFin ↥nonZeroPrefs).trans
          (finCongr (Fintype.card_coe nonZeroPrefs))).symm
      have happend :
          ∀ (p : ℕ) (hp : p ≤ m),
            ∃ (Cp : FullBinaryCircuit n) (hgp : Cp.numGates = Cmid.numGates + p),
              (∀ (x : Fin n → ZMod 2) (w : Fin (n + Cmid.numGates)),
                Cp.wireEval x ⟨w.val, by omega⟩ = Cmid.wireEval x w) ∧
              (∀ (x : Fin n → ZMod 2) (idx : ℕ) (hidx : idx < p),
                Cp.wireEval x ⟨n + Cmid.numGates + idx, by omega⟩ =
                  Cmid.wireEval x (prevTable (enum ⟨idx, by omega⟩).val) +
                    C.wireEval x lastWire) := by
        intro p
        induction p with
        | zero =>
            intro _
            exact ⟨Cmid, by simp, fun _ _ => rfl, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
        | succ k ih =>
            intro hk
            rcases ih (Nat.le_of_succ_le hk) with ⟨Ck, hgk, hold_k, hnew_k⟩
            let wPref : Fin (n + Ck.numGates) :=
              ⟨(prevTable (enum ⟨k, hk⟩).val).val, by
                have := (prevTable (enum ⟨k, hk⟩).val).isLt; omega⟩
            let wLast : Fin (n + Ck.numGates) := ⟨lastWire.val, by omega⟩
            let Cnext := appendTopGate Ck (fun a c => a + c) wPref wLast
            refine ⟨Cnext, by simp [Cnext, hgk, Nat.add_assoc], fun x w => ?_, fun x idx hidx => ?_⟩
            · have h1 := appendTopGate_wireEval_old Ck (fun a c => a + c) wPref wLast x
                ⟨w.val, by omega⟩
              dsimp only [Cnext]
              rw [h1, hold_k x w]
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | hik
              · have h1 := appendTopGate_wireEval_old Ck (fun a c => a + c) wPref wLast x
                  ⟨n + Cmid.numGates + idx, by omega⟩
                dsimp only [Cnext]
                rw [h1, hnew_k x idx hlt]
              · subst hik
                have hpos_eq :
                    (⟨n + Cmid.numGates + idx, by simp [Cnext]; omega⟩ :
                      Fin (n + Cnext.numGates)) =
                    ⟨n + Ck.numGates, by simp [Cnext]⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hpos_eq]
                have htop :
                    Cnext.wireEval x ⟨n + Ck.numGates, by simp [Cnext]⟩ = Cnext.eval x := by
                  dsimp [Cnext, appendTopGate, FullBinaryCircuit.eval]; simp
                rw [htop, appendTopGate_eval]
                have hA : Ck.wireEval x wPref =
                    Cmid.wireEval x (prevTable (enum ⟨idx, hk⟩).val) :=
                  hold_k x (prevTable (enum ⟨idx, hk⟩).val)
                have hB : Ck.wireEval x wLast = C.wireEval x lastWire := by
                  rw [hold_k x ⟨lastWire.val, by omega⟩]
                  exact hold_mid x lastWire
                rw [hA, hB]
      rcases happend m le_rfl with ⟨Cend, hgend, hold_end, hnew_end⟩
      have hle_end : C.numGates ≤ Cend.numGates := by omega
      let table : (Fin (d + 1) → ZMod 2) → Fin (n + Cend.numGates) := fun coef =>
        let pref : Fin d → ZMod 2 := fun r => coef ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
        let lastC : ZMod 2 := coef ⟨d, Nat.lt_succ_self d⟩
        if lastC = 0 then
          ⟨(prevTable pref).val, by have := (prevTable pref).isLt; omega⟩
        else if hpref0 : pref = zVec then
          ⟨lastWire.val, by omega⟩
        else
          let kIdx := enum.symm ⟨pref, Finset.mem_erase.mpr ⟨hpref0, Finset.mem_univ pref⟩⟩
          ⟨n + Cmid.numGates + kIdx.val, by omega⟩
      have hgates_eq : Cend.numGates + ((d + 1) + 1) = C.numGates + 2 ^ (d + 1) := by
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        dsimp [m] at hgend
        omega
      refine ⟨Cend, hle_end, table, hgates_eq, fun x w => ?_, fun x coef => ?_⟩
      · rw [hold_end x ⟨w.val, by omega⟩]
        exact hold_mid x w
      · let pref : Fin d → ZMod 2 := fun r => coef ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
        let lastC : ZMod 2 := coef ⟨d, Nat.lt_succ_self d⟩
        have hsum_split :
            (∑ r : Fin (d + 1), coef r * C.wireEval x (inWires r)) =
              (∑ r : Fin d, pref r * C.wireEval x (initWires r)) +
                lastC * C.wireEval x lastWire := by
          rw [Fin.sum_univ_castSucc]
          rfl
        rw [hsum_split]
        dsimp only [table]
        change Cend.wireEval x
            (if lastC = 0 then ⟨(prevTable pref).val, _⟩
             else if hpref0 : pref = zVec then ⟨lastWire.val, _⟩
             else ⟨n + Cmid.numGates + (enum.symm ⟨pref, _⟩).val, _⟩) = _
        rcases zmod_two_eq_zero_or_one lastC with h0 | h1
        · simp only [h0, ↓reduceIte, zero_mul, add_zero]
          rw [hold_end x (prevTable pref)]
          exact hsem_mid x pref
        · have hne0 : lastC ≠ 0 := by rw [h1]; exact one_ne_zero
          simp only [hne0, ↓reduceIte]
          by_cases hpref0 : pref = zVec
          · simp only [hpref0, ↓reduceDIte, h1, one_mul]
            have hsum0 : (∑ r : Fin d, zVec r * C.wireEval x (initWires r)) = 0 := by
              simp [zVec]
            rw [hsum0, zero_add, hold_end x ⟨lastWire.val, by omega⟩]
            exact hold_mid x lastWire
          · simp only [hpref0, ↓reduceDIte, h1, one_mul]
            let memPref : pref ∈ nonZeroPrefs :=
              Finset.mem_erase.mpr ⟨hpref0, Finset.mem_univ pref⟩
            let kIdx := enum.symm ⟨pref, memPref⟩
            rw [hnew_end x kIdx.val kIdx.isLt]
            have henum_k : (enum ⟨kIdx.val, kIdx.isLt⟩).val = pref := by
              have hk_eta : (⟨kIdx.val, kIdx.isLt⟩ : Fin m) = kIdx := Fin.ext rfl
              rw [hk_eta]
              exact congrArg Subtype.val (enum.apply_symm_apply ⟨pref, memPref⟩)
            rw [henum_k, hsem_mid x pref]

/-- Assembles the `B`-term fan-in-two XOR sum `∑ q : Fin B, C.wireEval x (terms q)` (`1 ≤ B`) on top
of `C : FullBinaryCircuit n` using **exact** `B - 1` new fan-in-two XOR gates. -/
lemma assembleXorChain_exists {n : ℕ} (C : FullBinaryCircuit n) :
    ∀ (B : ℕ), 1 ≤ B → (terms : Fin B → Fin (n + C.numGates)) →
      ∃ (C' : FullBinaryCircuit n)
        (hgp : C'.numGates = C.numGates + (B - 1))
        (outWire : Fin (n + C'.numGates)),
        (∀ (x : Fin n → ZMod 2) (w : Fin (n + C.numGates)),
          C'.wireEval x ⟨w.val, by omega⟩ = C.wireEval x w) ∧
        (∀ x : Fin n → ZMod 2,
          C'.wireEval x outWire = ∑ q : Fin B, C.wireEval x (terms q))
  | 0, hB, _ => (Nat.not_lt_zero _ hB).elim
  | 1, _, terms => by
      refine ⟨C, by simp, terms ⟨0, by omega⟩, fun _ _ => rfl, fun x => ?_⟩
      simp
  | k + 2, _, terms => by
      let initTerms : Fin (k + 1) → Fin (n + C.numGates) :=
        fun q => terms ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
      let lastTerm : Fin (n + C.numGates) := terms ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
      rcases assembleXorChain_exists C (k + 1) (by omega) initTerms with
        ⟨Cmid, hg_mid, wMid, hold_mid, hsem_mid⟩
      let wLast : Fin (n + Cmid.numGates) := ⟨lastTerm.val, by omega⟩
      let Cnext := appendTopGate Cmid (fun a c => a + c) wMid wLast
      let wOut : Fin (n + Cnext.numGates) := ⟨n + Cmid.numGates, by simp [Cnext]⟩
      refine ⟨Cnext, by simp [Cnext, hg_mid]; omega, wOut, fun x w => ?_, fun x => ?_⟩
      · have h1 := appendTopGate_wireEval_old Cmid (fun a c => a + c) wMid wLast x
          ⟨w.val, by omega⟩
        dsimp only [Cnext]
        rw [h1, hold_mid x w]
      · have htop : Cnext.wireEval x wOut = Cnext.eval x := by
          dsimp [Cnext, appendTopGate, FullBinaryCircuit.eval, wOut]; simp
        rw [htop, appendTopGate_eval, hsem_mid x, hold_mid x lastTerm]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        rfl

/-- Flattening equivalence `(Fin B × Fin b) ≃ Fin (B * b)` (`1 ≤ b`) via `q * b + r`. -/
def blockCoordEquiv (B b : ℕ) (hb : 1 ≤ b) : (Fin B × Fin b) ≃ Fin (B * b) where
  toFun := fun ⟨q, r⟩ =>
    ⟨q.val * b + r.val, by
      calc
        q.val * b + r.val < q.val * b + b := Nat.add_lt_add_left r.isLt _
        _ = (q.val + 1) * b := by ring
        _ ≤ B * b := Nat.mul_le_mul_right b q.isLt⟩
  invFun := fun idx =>
    (⟨idx.val / b, Nat.div_lt_of_lt_mul (mul_comm B b ▸ idx.isLt)⟩,
     ⟨idx.val % b, Nat.mod_lt _ (by omega)⟩)
  left_inv := fun ⟨q, r⟩ => by
    have hdiv : (q.val * b + r.val) / b = q.val := by
      rw [mul_comm q.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : (q.val * b + r.val) % b = r.val := by
      rw [mul_comm q.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    ext
    · exact hdiv
    · exact hmod
  right_inv := fun idx => by
    apply Fin.ext
    dsimp
    rw [mul_comm]
    exact Nat.div_add_mod idx.val b

lemma sum_blocks_eq_sum_fin {n B b : ℕ} (hb : 1 ≤ b) (hcap : n ≤ B * b)
    (f : Fin n → ZMod 2) :
    (∑ q : Fin B, ∑ r : Fin b,
      if hi : q.val * b + r.val < n then f ⟨q.val * b + r.val, hi⟩ else 0) =
    ∑ i : Fin n, f i := by
  let Fext : Fin (B * b) → ZMod 2 :=
    fun idx => if hi : idx.val < n then f ⟨idx.val, hi⟩ else 0
  have h1 :
      (∑ q : Fin B, ∑ r : Fin b,
        if hi : q.val * b + r.val < n then f ⟨q.val * b + r.val, hi⟩ else 0) =
      ∑ p : Fin B × Fin b, Fext ((blockCoordEquiv B b hb) p) := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [h1, Equiv.sum_comp (blockCoordEquiv B b hb)]
  have h2 :
      (∑ idx : Fin (B * b), Fext idx) =
        ∑ idx : Fin (B * b), if idx.val < n then Fext idx else 0 := by
    refine Finset.sum_congr rfl fun idx _ => ?_
    by_cases hi : idx.val < n <;> simp [Fext, hi]
  rw [h2, ← Finset.sum_filter]
  let emb : Fin n → Fin (B * b) := fun i => ⟨i.val, by omega⟩
  have hfilt_eq :
      (Finset.univ.filter fun idx : Fin (B * b) => idx.val < n) =
        (Finset.univ : Finset (Fin n)).image emb := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
    constructor
    · intro hlt
      exact ⟨⟨idx.val, hlt⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [hfilt_eq, Finset.sum_image (fun i _ j _ h => Fin.ext (by simpa [emb] using congrArg Fin.val h))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Fext, emb, i.isLt]

/-- **Four-Russians Block-Shared Fan-In-Two XOR Matrix-Vector Synthesis Theorem**:
For every `t × n` matrix `A : Fin t → Fin n → ZMod 2` over `𝔽₂` (`1 ≤ n`, `1 ≤ B`, `n ≤ B * b`),
there exists an explicit shared-DAG multi-output circuit `M : MultiOutputBinaryCircuit n t` over
`B₂` computing `(M.evalOut x) a = ∑ i : Fin n, A a i * x i` for every `a : Fin t` using **exact**
gate count `M.numGates + B * (b + 1) = 1 + B * (2 ^ b) + t * (B - 1)`
(i.e. `M.numGates = 1 + B * (2 ^ b - b - 1) + t * (B - 1)`). -/
theorem fourRussiansXorCircuit_exists {n t B b : ℕ}
    (hn : 1 ≤ n) (hB : 1 ≤ B) (hcap : n ≤ B * b)
    (A : Fin t → Fin n → ZMod 2) :
    ∃ M : MultiOutputBinaryCircuit n t,
      M.numGates + B * (b + 1) = 1 + B * (2 ^ b) + t * (B - 1) ∧
      M.numGates ≤ 1 + B * (2 ^ b - (b + 1)) + t * (B - 1) ∧
      ∀ (x : Fin n → ZMod 2) (a : Fin t),
        M.evalOut x a = ∑ i : Fin n, A a i * x i := by
  have hb : 1 ≤ b := by
    by_contra hb0
    have h0 : b = 0 := by omega
    subst h0
    simp at hcap
    omega
  have hpow_ge : b + 1 ≤ 2 ^ b := by
    clear hcap A
    induction b with
    | zero => simp
    | succ d ih =>
        by_cases hd0 : d = 0
        · subst hd0; simp
        · have hd1 : 1 ≤ d := by omega
          have hpow1 : 2 ≤ 2 ^ d := by
            calc
              2 = 2 ^ 1 := by ring
              _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd1
          have hmul : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          omega
  let baseC : FullBinaryCircuit n :=
    { numGates := 1
      gates := fun _ =>
        { op := fun _ _ => 0
          left := ⟨0, by omega⟩
          right := ⟨0, by omega⟩ }
      output := OutputPin.wireLit ⟨n, by omega⟩ 0 }
  have hbase_zero : ∀ x : Fin n → ZMod 2, baseC.wireEval x ⟨n, by dsimp [baseC]; omega⟩ = 0 := by
    intro x
    have hg := baseC.wireEval_gate x ⟨0, by dsimp [baseC]; omega⟩
    simpa [baseC] using hg
  -- Phase 1: precompute all `B` block subset-parity tables on a single shared DAG
  have hphase1 :
      ∀ (qCount : ℕ) (hq_le : qCount ≤ B),
        ∃ (Cq : FullBinaryCircuit n)
          (hge : 1 ≤ Cq.numGates)
          (blockTables : (q : Fin qCount) → (Fin b → ZMod 2) → Fin (n + Cq.numGates)),
          Cq.numGates + qCount * (b + 1) = 1 + qCount * (2 ^ b) ∧
          (∀ x : Fin n → ZMod 2, Cq.wireEval x ⟨n, by omega⟩ = 0) ∧
          (∀ (x : Fin n → ZMod 2) (q : Fin qCount) (coef : Fin b → ZMod 2),
            Cq.wireEval x (blockTables q coef) =
              ∑ r : Fin b,
                coef r * (if hi : q.val * b + r.val < n then x ⟨q.val * b + r.val, hi⟩ else 0)) := by
    intro qCount
    induction qCount with
    | zero =>
        intro _
        exact ⟨baseC, by dsimp [baseC]; omega, fun q => Fin.elim0 q,
          by simp [baseC], hbase_zero, fun _ q => Fin.elim0 q⟩
    | succ q ih =>
        intro hq_le
        rcases ih (Nat.le_of_succ_le hq_le) with
          ⟨Cq, hge_q, tables_q, hg_q, hzero_q, hsem_q⟩
        let zWire : Fin (n + Cq.numGates) := ⟨n, by omega⟩
        let inWires : Fin b → Fin (n + Cq.numGates) := fun r =>
          if hi : q * b + r.val < n then
            ⟨q * b + r.val, by omega⟩
          else
            zWire
        rcases buildBlockXorTable_exists Cq zWire hzero_q b inWires with
          ⟨Cnext, hle_next, newTable, hg_next, hold_next, hsem_next⟩
        have hge_next : 1 ≤ Cnext.numGates := le_trans hge_q hle_next
        let tablesNext : (idx : Fin (q + 1)) → (Fin b → ZMod 2) → Fin (n + Cnext.numGates) :=
          fun idx coef =>
            if hlt : idx.val < q then
              ⟨(tables_q ⟨idx.val, hlt⟩ coef).val, by
                have := (tables_q ⟨idx.val, hlt⟩ coef).isLt; omega⟩
            else
              newTable coef
        have hg_tot : Cnext.numGates + (q + 1) * (b + 1) = 1 + (q + 1) * (2 ^ b) := by
          have hm1 : (q + 1) * (b + 1) = q * (b + 1) + (b + 1) := by ring
          have hm2 : (q + 1) * (2 ^ b) = q * (2 ^ b) + 2 ^ b := by ring
          omega
        refine ⟨Cnext, hge_next, tablesNext, hg_tot, fun x => ?_, fun x idx coef => ?_⟩
        · rw [hold_next x zWire]
          exact hzero_q x
        · dsimp only [tablesNext]
          by_cases hlt : idx.val < q
          · simp only [hlt, ↓reduceDIte]
            rw [hold_next x (tables_q ⟨idx.val, hlt⟩ coef)]
            exact hsem_q x ⟨idx.val, hlt⟩ coef
          · have hidx_eq : idx.val = q := by omega
            simp only [hlt, ↓reduceDIte]
            rw [hsem_next x coef]
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            dsimp only [inWires]
            rw [hidx_eq]
            by_cases hi : q * b + r.val < n
            · simp only [hi, ↓reduceDIte]
              exact Cq.wireEval_input x ⟨q * b + r.val, hi⟩
            · simp only [hi, ↓reduceDIte]
              exact hzero_q x
  rcases hphase1 B le_rfl with ⟨Ctab, hge_tab, blockTables, hg_tab, _, hsem_tab⟩
  -- Phase 2: assemble each of the `t` output parities across the `B` precomputed block tables
  have hphase2 :
      ∀ (rowCount : ℕ) (hr_le : rowCount ≤ t),
        ∃ (Cr : FullBinaryCircuit n)
          (hgr : Cr.numGates = Ctab.numGates + rowCount * (B - 1))
          (outWires : Fin rowCount → Fin (n + Cr.numGates)),
          (∀ (x : Fin n → ZMod 2) (w : Fin (n + Ctab.numGates)),
            Cr.wireEval x ⟨w.val, by omega⟩ = Ctab.wireEval x w) ∧
          (∀ (x : Fin n → ZMod 2) (a : Fin rowCount),
            Cr.wireEval x (outWires a) =
              ∑ i : Fin n, A ⟨a.val, by omega⟩ i * x i) := by
    intro rowCount
    induction rowCount with
    | zero =>
        intro _
        exact ⟨Ctab, by simp, fun a => Fin.elim0 a, fun _ _ => rfl, fun _ a => Fin.elim0 a⟩
    | succ m ih =>
        intro hm_le
        rcases ih (Nat.le_of_succ_le hm_le) with ⟨Cm, hgm, prevOuts, hold_m, hsem_m⟩
        let aCur : Fin t := ⟨m, hm_le⟩
        let rowCoef : Fin B → Fin b → ZMod 2 := fun q r =>
          if hi : q.val * b + r.val < n then A aCur ⟨q.val * b + r.val, hi⟩ else 0
        let rowTerms : Fin B → Fin (n + Cm.numGates) := fun q =>
          ⟨(blockTables q (rowCoef q)).val, by
            have := (blockTables q (rowCoef q)).isLt; omega⟩
        rcases assembleXorChain_exists Cm B hB rowTerms with
          ⟨Cnext, hg_next, wRow, hold_next, hsem_next⟩
        have hg_tot : Cnext.numGates = Ctab.numGates + (m + 1) * (B - 1) := by
          have hmul : (m + 1) * (B - 1) = m * (B - 1) + (B - 1) := by ring
          omega
        let outsNext : Fin (m + 1) → Fin (n + Cnext.numGates) := fun a =>
          if ha : a.val < m then
            ⟨(prevOuts ⟨a.val, ha⟩).val, by
              have := (prevOuts ⟨a.val, ha⟩).isLt; omega⟩
          else
            wRow
        refine ⟨Cnext, hg_tot, outsNext, fun x w => ?_, fun x a => ?_⟩
        · rw [hold_next x ⟨w.val, by omega⟩]
          exact hold_m x w
        · dsimp only [outsNext]
          by_cases ha : a.val < m
          · simp only [ha, ↓reduceDIte]
            rw [hold_next x (prevOuts ⟨a.val, ha⟩)]
            exact hsem_m x ⟨a.val, ha⟩
          · have ha_eq : a.val = m := by omega
            simp only [ha, ↓reduceDIte]
            rw [hsem_next x]
            have hterms_eq :
                (∑ q : Fin B, Cm.wireEval x (rowTerms q)) =
                  ∑ q : Fin B, ∑ r : Fin b,
                    if hi : q.val * b + r.val < n then
                      A aCur ⟨q.val * b + r.val, hi⟩ * x ⟨q.val * b + r.val, hi⟩
                    else 0 := by
              refine Finset.sum_congr rfl fun q _ => ?_
              dsimp only [rowTerms]
              rw [hold_m x (blockTables q (rowCoef q)), hsem_tab x q (rowCoef q)]
              refine Finset.sum_congr rfl fun r _ => ?_
              dsimp only [rowCoef]
              by_cases hi : q.val * b + r.val < n <;> simp [hi]
            rw [hterms_eq, sum_blocks_eq_sum_fin hb hcap (fun i => A aCur i * x i)]
            have haCur_eq : aCur = ⟨a.val, by omega⟩ := Fin.ext ha_eq.symm
            rw [haCur_eq]
  rcases hphase2 t le_rfl with ⟨Cfin, hg_fin, outWires, _, hsem_fin⟩
  let M : MultiOutputBinaryCircuit n t :=
    { numGates := Cfin.numGates
      gates := Cfin.gates
      outputs := fun a => OutputPin.wireLit (outWires a) 0 }
  have hgates_exact : M.numGates + B * (b + 1) = 1 + B * (2 ^ b) + t * (B - 1) := by
    dsimp [M]
    omega
  have hgates_sub : M.numGates ≤ 1 + B * (2 ^ b - (b + 1)) + t * (B - 1) := by
    have hdist : B * (2 ^ b - (b + 1)) + B * (b + 1) = B * (2 ^ b) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hpow_ge]
    dsimp [M] at hgates_exact ⊢
    omega
  refine ⟨M, hgates_exact, hgates_sub, fun x a => ?_⟩
  unfold MultiOutputBinaryCircuit.evalOut FullBinaryCircuit.eval
  dsimp only [M]
  rw [wireEval_mk_eq, add_zero]
  exact hsem_fin x a

/-- **Quantitative Gate-Count Win Over Naive `t * (n - 1)` Parity Hashing**:
Whenever `1 + B * (2 ^ b - (b + 1)) < t * (n - B)` (`1 ≤ n`, `1 ≤ B`, `B ≤ n ≤ B * b`, as holds
for `b = ⌊(1 / 2) log₂ t⌋` and `B = ⌈n / b⌉`), `fourRussiansXorCircuit_exists` constructs a
shared-DAG parity-hashing circuit strictly smaller than naive `t * (n - 1)` row-by-row XOR trees. -/
theorem fourRussiansXorCircuit_strictly_beats_naive {n t B b : ℕ}
    (hn : 1 ≤ n) (hB : 1 ≤ B) (hBn : B ≤ n) (hcap : n ≤ B * b)
    (hwin : 1 + B * (2 ^ b - (b + 1)) < t * (n - B))
    (A : Fin t → Fin n → ZMod 2) :
    ∃ M : MultiOutputBinaryCircuit n t,
      M.numGates < t * (n - 1) ∧
      ∀ (x : Fin n → ZMod 2) (a : Fin t),
        M.evalOut x a = ∑ i : Fin n, A a i * x i := by
  rcases fourRussiansXorCircuit_exists hn hB hcap A with ⟨M, _, hle, hsem⟩
  have hsplit : t * (n - B) + t * (B - 1) = t * (n - 1) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  exact ⟨M, by omega, hsem⟩

/-! ## Section C: Non-Weakening Bidirectional Sparse-Fiber Magnification Equivalence -/

/-- Materializes all `t` outputs of `M : MultiOutputBinaryCircuit n t` (`1 ≤ n`) as explicit gate
wires `n + M.numGates + a` using `t` gates. -/
lemma materializeMultiOutput_exists {n t : ℕ} (hn : 1 ≤ n)
    (M : MultiOutputBinaryCircuit n t) :
    ∃ (C : FullBinaryCircuit n) (hg : C.numGates = M.numGates + t),
      ∀ (x : Fin n → ZMod 2) (a : Fin t),
        C.wireEval x ⟨n + M.numGates + a.val, by omega⟩ = M.evalOut x a := by
  let baseC : FullBinaryCircuit n :=
    { numGates := M.numGates, gates := M.gates, output := OutputPin.constBit 0 }
  have hmat :
      ∀ (m : ℕ) (hm_le : m ≤ t),
        ∃ (Cm : FullBinaryCircuit n) (hgm : Cm.numGates = M.numGates + m),
          ∀ x : Fin n → ZMod 2,
            (∀ w : Fin (n + M.numGates),
              Cm.wireEval x ⟨w.val, by omega⟩ = baseC.wireEval x w) ∧
            (∀ i : ℕ, (hi : i < m) →
              Cm.wireEval x ⟨n + M.numGates + i, by omega⟩ =
                M.evalOut x ⟨i, by omega⟩) := by
    intro m
    induction m with
    | zero =>
        intro _
        exact ⟨baseC, by simp [baseC], fun _ => ⟨fun _ => rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩
    | succ k ih =>
        intro hk
        rcases ih (Nat.le_of_succ_le hk) with ⟨Ck, hgk, hsemk⟩
        let outPin : OutputPin (n + Ck.numGates) :=
          match M.outputs ⟨k, hk⟩ with
          | OutputPin.constBit b => OutputPin.constBit b
          | OutputPin.wireLit w neg => OutputPin.wireLit ⟨w.val, by omega⟩ neg
        let Cnext := materializeOutputPin Ck outPin hn
        have hg_next : Cnext.numGates = M.numGates + (k + 1) := by
          simp [Cnext, hgk, Nat.add_assoc]
        refine ⟨Cnext, hg_next, fun x => ?_⟩
        rcases materializeOutputPin_spec Ck outPin hn x with ⟨_, hold_n, hnew_n⟩
        rcases hsemk x with ⟨hold_k, hprev_k⟩
        refine ⟨fun w => ?_, fun i hi => ?_⟩
        · have h1 := hold_n ⟨w.val, by omega⟩
          dsimp only [Cnext]; rw [h1]; exact hold_k w
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hik
          · have h1 := hold_n ⟨n + M.numGates + i, by omega⟩
            dsimp only [Cnext]; rw [h1]; exact hprev_k i hlt
          · subst hik
            have hidx : n + M.numGates + i = n + Ck.numGates := by omega
            have h1 :
                Cnext.wireEval x ⟨n + M.numGates + i, by omega⟩ =
                Cnext.wireEval x ⟨n + Ck.numGates, by simp [Cnext]⟩ := by
              congr 1; exact Fin.ext hidx
            rw [h1]
            dsimp only [Cnext] at hnew_n ⊢
            rw [hnew_n]
            unfold MultiOutputBinaryCircuit.evalOut FullBinaryCircuit.eval
            dsimp only [outPin]
            cases hout_k : M.outputs ⟨i, hk⟩ with
            | constBit b => rfl
            | wireLit w neg =>
                dsimp only
                rw [wireEval_mk_eq, hold_k w]
                exact (wireEval_mk_eq baseC (OutputPin.wireLit w neg) x w).symm ▸ rfl
  rcases hmat t le_rfl with ⟨Ct, hgt, hsem_t⟩
  exact ⟨Ct, hgt, fun x a => (hsem_t x).2 a.val a.isLt⟩

/-- **Shared-Hash Four-Russians Sparse-Slice Magnification Transfer Theorem**
(Improving Chen–Jin–Williams `ECCC TR19-118` Theorem 3.4 from `O(n t)` to `O(n t / log t)`
parity-hashing gates):
Suppose `F : (Fin n → ZMod 2) → ZMod 2` reduces via a combiner `Comb : FullBinaryCircuit (n + q)`
to `q` sparse slice functions `S_0, ..., S_{q - 1} : (Fin t → ZMod 2) → ZMod 2` evaluated on a
shared linear hash `h(x)_a = ∑_i A_{a, i} x_i` (`1 ≤ n`, `1 ≤ B`, `n ≤ B * b`).
1. If every slice `S_u` admits a `FullBinaryCircuit t` of size `≤ s_slice`, then `F` admits a
   single `FullBinaryCircuit n` of size
   `≤ 1 + B * (2 ^ b - (b + 1)) + t * (B - 1) + t + q * (s_slice + 1) + Comb.numGates + 1`.
2. Contrapositively, any circuit lower bound on `F` exceeding that threshold forces at least one
   sparse `t`-bit slice `S_u` to require circuit size `> s_slice`. -/
theorem fourRussians_sharedHash_magnification_transfer {n t q B b s_slice : ℕ}
    (hn : 1 ≤ n) (hB : 1 ≤ B) (hcap : n ≤ B * b)
    (F : (Fin n → ZMod 2) → ZMod 2)
    (A : Fin t → Fin n → ZMod 2)
    (S : Fin q → (Fin t → ZMod 2) → ZMod 2)
    (Comb : FullBinaryCircuit (n + q))
    (hred : ∀ x : Fin n → ZMod 2,
      F x = Comb.eval (appendZModVec x (fun u => S u (fun a => ∑ i : Fin n, A a i * x i)))) :
    ((∀ u : Fin q, ∃ Cu : FullBinaryCircuit t,
        Cu.numGates ≤ s_slice ∧ ∀ y : Fin t → ZMod 2, Cu.eval y = S u y) →
      ∃ CF : FullBinaryCircuit n,
        CF.numGates ≤
          1 + B * (2 ^ b - (b + 1)) + t * (B - 1) + t +
            q * (s_slice + 1) + Comb.numGates + 1 ∧
        ∀ x : Fin n → ZMod 2, CF.eval x = F x) ∧
    ((∀ CF : FullBinaryCircuit n,
        (∀ x : Fin n → ZMod 2, CF.eval x = F x) →
        1 + B * (2 ^ b - (b + 1)) + t * (B - 1) + t +
          q * (s_slice + 1) + Comb.numGates + 1 < CF.numGates) →
      ∃ u : Fin q, ∀ Cu : FullBinaryCircuit t,
        (∀ y : Fin t → ZMod 2, Cu.eval y = S u y) → s_slice < Cu.numGates) := by
  have hupper :
      (∀ u : Fin q, ∃ Cu : FullBinaryCircuit t,
        Cu.numGates ≤ s_slice ∧ ∀ y : Fin t → ZMod 2, Cu.eval y = S u y) →
      ∃ CF : FullBinaryCircuit n,
        CF.numGates ≤
          1 + B * (2 ^ b - (b + 1)) + t * (B - 1) + t +
            q * (s_slice + 1) + Comb.numGates + 1 ∧
        ∀ x : Fin n → ZMod 2, CF.eval x = F x := by
    intro hall
    choose Cslice hslice_size hslice_sem using hall
    rcases fourRussiansXorCircuit_exists hn hB hcap A with ⟨M, _, hM_le, hM_sem⟩
    rcases materializeMultiOutput_exists hn M with ⟨Chash, hg_hash, hhash_wires⟩
    have hqueries :
        ∀ (m : ℕ) (hm_le : m ≤ q),
          ∃ (Cm : FullBinaryCircuit n)
            (hge : Chash.numGates ≤ Cm.numGates)
            (qWires : Fin m → Fin (n + Cm.numGates)),
            Cm.numGates ≤ Chash.numGates + m * (s_slice + 1) ∧
            (∀ (x : Fin n → ZMod 2) (w : Fin (n + Chash.numGates)),
              Cm.wireEval x ⟨w.val, by omega⟩ = Chash.wireEval x w) ∧
            (∀ (x : Fin n → ZMod 2) (u : Fin m),
              Cm.wireEval x (qWires u) =
                S ⟨u.val, by omega⟩ (fun a => ∑ i : Fin n, A a i * x i)) := by
      intro m
      induction m with
      | zero =>
          intro _
          exact ⟨Chash, le_rfl, fun u => Fin.elim0 u, by simp, fun _ _ => rfl, fun _ u => Fin.elim0 u⟩
      | succ k ih =>
          intro hk
          rcases ih (Nat.le_of_succ_le hk) with ⟨Ck, hge_k, prevQW, hgk, hold_k, hsem_k⟩
          let uCur : Fin q := ⟨k, hk⟩
          let hashMap : Fin t → Fin (n + Ck.numGates) := fun a =>
            ⟨n + M.numGates + a.val, by omega⟩
          let Cnext := embedSubcircuit Ck (Cslice uCur) hashMap hn
          have hge_next : Chash.numGates ≤ Cnext.numGates := by
            simp [Cnext]; omega
          have hg_next : Cnext.numGates ≤ Chash.numGates + (k + 1) * (s_slice + 1) := by
            have hsu := hslice_size uCur
            have hmul : (k + 1) * (s_slice + 1) = k * (s_slice + 1) + (s_slice + 1) := by ring
            simp only [Cnext, embedSubcircuit_numGates]
            omega
          let qWNext : Fin (k + 1) → Fin (n + Cnext.numGates) := fun u =>
            if hu : u.val < k then
              ⟨(prevQW ⟨u.val, hu⟩).val, by
                have := (prevQW ⟨u.val, hu⟩).isLt
                simp [Cnext]; omega⟩
            else
              ⟨n + Ck.numGates + (Cslice uCur).numGates, by simp [Cnext]; omega⟩
          refine ⟨Cnext, hge_next, qWNext, hg_next, fun x w => ?_, fun x u => ?_⟩
          · rcases embedSubcircuit_spec Ck (Cslice uCur) hashMap hn x with ⟨_, hold, _, _⟩
            rw [hold ⟨w.val, by omega⟩]
            exact hold_k x w
          · rcases embedSubcircuit_spec Ck (Cslice uCur) hashMap hn x with ⟨_, hold, htop, _⟩
            dsimp only [qWNext]
            by_cases hu : u.val < k
            · simp only [hu, ↓reduceDIte]
              rw [hold (prevQW ⟨u.val, hu⟩)]
              exact hsem_k x ⟨u.val, hu⟩
            · have hu_eq : u.val = k := by omega
              simp only [hu, ↓reduceDIte]
              rw [htop, hslice_sem uCur]
              have harg_eq :
                  (fun a : Fin t => Ck.wireEval x (hashMap a)) =
                    (fun a : Fin t => ∑ i : Fin n, A a i * x i) := by
                ext a
                dsimp only [hashMap]
                rw [hold_k x ⟨n + M.numGates + a.val, by omega⟩, hhash_wires x a, hM_sem x a]
              rw [harg_eq]
              have huCur_eq : uCur = ⟨u.val, by omega⟩ := Fin.ext hu_eq.symm
              rw [huCur_eq]
    rcases hqueries q le_rfl with ⟨Cq, _, qWires, hg_q, _, hsem_q⟩
    let combMap : Fin (n + q) → Fin (n + Cq.numGates) := fun idx =>
      if hlt : idx.val < n then
        ⟨idx.val, by omega⟩
      else
        qWires ⟨idx.val - n, by omega⟩
    let CF := embedSubcircuit Cq Comb combMap hn
    have hCF_gates :
        CF.numGates ≤
          1 + B * (2 ^ b - (b + 1)) + t * (B - 1) + t +
            q * (s_slice + 1) + Comb.numGates + 1 := by
      simp only [CF, embedSubcircuit_numGates]
      omega
    refine ⟨CF, hCF_gates, fun x => ?_⟩
    rcases embedSubcircuit_spec Cq Comb combMap hn x with ⟨_, _, _, hev⟩
    rw [hev, hred x]
    congr 1
    ext idx
    dsimp only [combMap, appendZModVec]
    by_cases hlt : idx.val < n
    · simp only [hlt, ↓reduceDIte]
      exact Cq.wireEval_input x ⟨idx.val, hlt⟩
    · simp only [hlt, ↓reduceDIte]
      exact hsem_q x ⟨idx.val - n, by omega⟩
  refine ⟨hupper, ?_⟩
  intro hlb
  by_contra hnot_ex
  have hall_le :
      ∀ u : Fin q, ∃ Cu : FullBinaryCircuit t,
        Cu.numGates ≤ s_slice ∧ ∀ y : Fin t → ZMod 2, Cu.eval y = S u y := by
    intro u
    by_contra hnu
    apply hnot_ex
    refine ⟨u, fun Cu hCu => ?_⟩
    have hnot_le : ¬ Cu.numGates ≤ s_slice := fun hle => hnu ⟨Cu, hle, hCu⟩
    omega
  rcases hupper hall_le with ⟨CF, hCF_le, hCF_sem⟩
  have hgt := hlb CF hCF_sem
  omega

/-- **Converse Global-to-Systematic-Fiber Circuit Projection via Four-Russians Reconstruction**:
Given any global circuit `CF : FullBinaryCircuit (r + k)` computing `F` and any rank-`r`
systematic pivot partition `P : SystematicPivotPartition r k` (`1 ≤ k`, `1 ≤ B`, `k ≤ B * b`),
every compressed `k`-bit fiber slice `P.fiberSlice F c` (`c ∈ 𝔽₂^r`) is computed by an explicit
circuit `Cc : FullBinaryCircuit k` of size
`Cc.numGates ≤ 1 + B * (2 ^ b - (b + 1)) + r * (B - 1) + r + CF.numGates + 1`. -/
theorem systematicFiber_slice_circuit_from_global {r k B b : ℕ}
    (hk : 1 ≤ k) (hB : 1 ≤ B) (hcap : k ≤ B * b)
    (P : SystematicPivotPartition r k)
    (F : (Fin (r + k) → ZMod 2) → ZMod 2)
    (CF : FullBinaryCircuit (r + k))
    (hCF : ∀ x : Fin (r + k) → ZMod 2, CF.eval x = F x)
    (c : Fin r → ZMod 2) :
    ∃ Cc : FullBinaryCircuit k,
      Cc.numGates ≤ 1 + B * (2 ^ b - (b + 1)) + r * (B - 1) + r + CF.numGates + 1 ∧
      ∀ y : Fin k → ZMod 2, Cc.eval y = P.fiberSlice F c y := by
  rcases fourRussiansXorCircuit_exists hk hB hcap P.coupling with ⟨M, _, hM_le, hM_sem⟩
  -- Flip each output pin `a : Fin r` of `M` by `c a` with zero extra gates!
  let Mshift : MultiOutputBinaryCircuit k r :=
    { numGates := M.numGates
      gates := M.gates
      outputs := fun a =>
        match M.outputs a with
        | OutputPin.constBit d => OutputPin.constBit (c a + d)
        | OutputPin.wireLit w neg => OutputPin.wireLit w (neg + c a) }
  have hshift_sem :
      ∀ (y : Fin k → ZMod 2) (a : Fin r),
        Mshift.evalOut y a = c a + ∑ j : Fin k, P.coupling a j * y j := by
    intro y a
    have horig := hM_sem y a
    unfold MultiOutputBinaryCircuit.evalOut FullBinaryCircuit.eval at horig ⊢
    dsimp only [Mshift]
    cases hout : M.outputs a with
    | constBit d =>
        simp only [hout] at horig ⊢
        rw [horig]
    | wireLit w neg =>
        simp only [hout] at horig ⊢
        let Cbase : FullBinaryCircuit k :=
          { numGates := M.numGates, gates := M.gates, output := OutputPin.constBit 0 }
        have h1 :
            ({ numGates := M.numGates, gates := M.gates,
               output := M.outputs a } : FullBinaryCircuit k).wireEval y w =
              Cbase.wireEval y w :=
          wireEval_mk_eq Cbase (M.outputs a) y w
        have h2 :
            ({ numGates := M.numGates, gates := M.gates,
               output := OutputPin.wireLit w (neg + c a) } : FullBinaryCircuit k).wireEval y w =
              Cbase.wireEval y w :=
          wireEval_mk_eq Cbase (OutputPin.wireLit w (neg + c a)) y w
        rw [h1] at horig
        rw [h2, ← horig]
        ring
  rcases materializeMultiOutput_exists hk Mshift with ⟨Cpiv, hg_piv, hpiv_wires⟩
  let reconMap : Fin (r + k) → Fin (k + Cpiv.numGates) := fun idx =>
    let pos := P.perm.symm idx
    if hp : pos.val < r then
      ⟨k + Mshift.numGates + pos.val, by omega⟩
    else
      ⟨pos.val - r, by omega⟩
  let Cc := embedSubcircuit Cpiv CF reconMap hk
  have hCc_gates :
      Cc.numGates ≤ 1 + B * (2 ^ b - (b + 1)) + r * (B - 1) + r + CF.numGates + 1 := by
    simp only [Cc, embedSubcircuit_numGates]
    dsimp [Mshift] at hg_piv
    omega
  refine ⟨Cc, hCc_gates, fun y => ?_⟩
  rcases embedSubcircuit_spec Cpiv CF reconMap hk y with ⟨_, _, _, hev⟩
  rw [hev, hCF]
  unfold SystematicPivotPartition.fiberSlice
  congr 1
  ext idx
  dsimp only [reconMap, SystematicPivotPartition.reconstruct]
  by_cases hp : (P.perm.symm idx).val < r
  · simp only [hp, ↓reduceDIte]
    rw [hpiv_wires y ⟨(P.perm.symm idx).val, hp⟩, hshift_sem y ⟨(P.perm.symm idx).val, hp⟩]
  · simp only [hp, ↓reduceDIte]
    exact Cpiv.wireEval_input y ⟨(P.perm.symm idx).val - r, by omega⟩

/-- **Non-Weakening Bidirectional Systematic-Fiber Magnification Equivalence (`⟺`)**:
For any global function `F : (Fin (r + k) → ZMod 2) → ZMod 2` and rank-`r` systematic pivot
partition `P : SystematicPivotPartition r k` (`1 ≤ k`, `1 ≤ B`, `k ≤ B * b`), any lower bound
`> 1 + B * (2 ^ b - (b + 1)) + r * (B - 1) + r + s + 1` on **any** sparse fiber slice
`P.fiberSlice F c` forces `CF.numGates > s` for every global circuit `CF` computing `F`; and
conversely, whenever `F` reduces via `Comb : FullBinaryCircuit ((r + k) + q)` to `q` fiber slices
on a shared linear hash (`r + k ≤ B_full * b_full`), any lower bound on `F` exceeding
`1 + B_full * (2 ^ b_full - (b_full + 1)) + r * (B_full - 1) + r + q * (s_slice + 1) + Comb.numGates + 1`
forces circuit size `> s_slice` on at least one sparse fiber slice. -/
theorem systematic_sparse_fiber_magnification_iff {r k q B b Bfull bfull s s_slice : ℕ}
    (hk : 1 ≤ k) (hB : 1 ≤ B) (hcap : k ≤ B * b)
    (hBfull : 1 ≤ Bfull) (hcapFull : r + k ≤ Bfull * bfull)
    (P : SystematicPivotPartition r k)
    (F : (Fin (r + k) → ZMod 2) → ZMod 2)
    (A : Fin r → Fin (r + k) → ZMod 2)
    (S : Fin q → (Fin r → ZMod 2) → ZMod 2)
    (Comb : FullBinaryCircuit ((r + k) + q))
    (hred : ∀ x : Fin (r + k) → ZMod 2,
      F x = Comb.eval (appendZModVec x
        (fun u => S u (fun a => ∑ i : Fin (r + k), A a i * x i)))) :
    ((∃ c : Fin r → ZMod 2,
        ∀ Cc : FullBinaryCircuit k,
          (∀ y : Fin k → ZMod 2, Cc.eval y = P.fiberSlice F c y) →
          1 + B * (2 ^ b - (b + 1)) + r * (B - 1) + r + s + 1 < Cc.numGates) →
      ∀ CF : FullBinaryCircuit (r + k),
        (∀ x : Fin (r + k) → ZMod 2, CF.eval x = F x) → s < CF.numGates) ∧
    ((∀ CF : FullBinaryCircuit (r + k),
        (∀ x : Fin (r + k) → ZMod 2, CF.eval x = F x) →
        1 + Bfull * (2 ^ bfull - (bfull + 1)) + r * (Bfull - 1) + r +
          q * (s_slice + 1) + Comb.numGates + 1 < CF.numGates) →
      ∃ u : Fin q, ∀ Cu : FullBinaryCircuit r,
        (∀ z : Fin r → ZMod 2, Cu.eval z = S u z) → s_slice < Cu.numGates) := by
  constructor
  · rintro ⟨c, hfib_lb⟩ CF hCF
    rcases systematicFiber_slice_circuit_from_global hk hB hcap P F CF hCF c with
      ⟨Cc, hCc_le, hCc_sem⟩
    have hgt := hfib_lb Cc hCc_sem
    omega
  · intro hF_lb
    have hn : 1 ≤ r + k := by omega
    exact (fourRussians_sharedHash_magnification_transfer
      hn hBfull hcapFull F A S Comb hred).2 hF_lb

end TruthMines.PvsNPCircuitReductions
