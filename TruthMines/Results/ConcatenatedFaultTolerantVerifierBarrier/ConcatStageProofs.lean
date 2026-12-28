module

public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.ConcatNoiselessEvolution

/-!
# Multi-Level Concatenated `E'_B` / `Dec16` Stage Proofs and Global `2^D`-Wire Lifting

Establishes:
1. Stride-`9^r` computational-basis bit maps `mkStrideDataWitBits` and active `9`-frame bit maps
   `mkFrame9Bits`, together with exact action lemmas for `shorFrameHadamardLayer`,
   `shorFrameCnotLayer`, and `7`-step `shorFrameTriples` `MAJ_3`;
2. Exact `6`-layer `shorEncLevelLayer` forward encoding and `16`-layer `shorDecLevelLayer` coherent
   decoding between `localStridePhaseState` levels `(lv, r + 1)` and `(lv + 1, r)`;
3. Full single-block prefix `0 .. 6L + 1`, magic-witness coupling `6L + 2 .. 6L + 3`, and suffix
   `6L + 4 .. D` noiseless evolution theorems; and
4. Global `tileConcatBlocks` product-state lifting establishing the Clause-1 prefix and suffix
   specifications of `Statement.lean`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-! ## 1. Stride-`9^r` and `9`-Frame Bit Maps (`mkStrideDataWitBits`, `mkFrame9Bits`) -/

/-- Assemble `9^lv` bottom `9`-qubit words `f : Fin (9^lv) → Qubits (Fin 9)` into
`Qubits (Fin (9^(lv + 1)))` so that `bottomShorSlice (assembleBottom f) p = f p`. -/
def assembleBottom {lv : ℕ} (f : Fin (9 ^ lv) → Qubits (Fin 9)) :
    Qubits (Fin (9 ^ (lv + 1))) :=
  fun q =>
    f ⟨q.1 / 9, by
        have hq : q.1 < 9 ^ lv * 9 := by
          calc q.1 < 9 ^ (lv + 1) := q.2
          _ = 9 ^ lv * 9 := Nat.pow_succ 9 lv
        exact Nat.div_lt_of_lt_mul (by linarith)⟩
      ⟨q.1 % 9, Nat.mod_lt _ (by decide)⟩

@[simp] theorem bottomShorSlice_assembleBottom {lv : ℕ} (f : Fin (9 ^ lv) → Qubits (Fin 9))
    (p : Fin (9 ^ lv)) :
    bottomShorSlice (assembleBottom f) p = f p := by
  funext k
  rw [bottomShorSlice_apply]
  unfold assembleBottom
  dsimp only
  have hk := k.2
  have hdiv : (9 * p.1 + k.1) / 9 = p.1 := by omega
  have hmod : (9 * p.1 + k.1) % 9 = k.1 := by omega
  congr 1 <;> exact Fin.ext (by assumption)

@[simp] theorem assembleBottom_bottomShorSlice {lv : ℕ} (u : Qubits (Fin (9 ^ (lv + 1)))) :
    assembleBottom (bottomShorSlice u) = u := by
  funext q
  unfold assembleBottom
  rw [bottomShorSlice_apply]
  congr 1
  ext
  dsimp only
  exact Nat.div_add_mod q.1 9

/-- Equivalence `(Fin (9 ^ lv) → Qubits (Fin 9)) ≃ Qubits (Fin (9 ^ (lv + 1)))`. -/
def assembleBottomEquiv (lv : ℕ) :
    (Fin (9 ^ lv) → Qubits (Fin 9)) ≃ Qubits (Fin (9 ^ (lv + 1))) where
  toFun := assembleBottom
  invFun := bottomShorSlice
  left_inv f := funext (bottomShorSlice_assembleBottom f)
  right_inv := assembleBottom_bottomShorSlice

/-- Intra-block `M`-bit string placing `α br p` on stride-`9^r` data wires `(br, p * 9^r)`,
`w idx` on witness wires `localConcatWitIdx L idx`, and `0` on all remaining intra-block wires. -/
def mkStrideDataWitBits {L lv r : ℕ} (h : lv + r = L)
    (α : Fin (3 ^ L) → Qubits (Fin (9 ^ lv)))
    (w : Qubits (Fin (ftConcatCodeLen L))) : ABNOut (ftConcatM L) :=
  fun u =>
    if hu_d : u.1 < 3 ^ L * 9 ^ L then
      if (u.1 % 9 ^ L) % 9 ^ r = 0 then
        α ⟨u.1 / 9 ^ L, Nat.div_lt_of_lt_mul (by linarith)⟩
          ⟨(u.1 % 9 ^ L) / 9 ^ r, by
            have hmod : u.1 % 9 ^ L < 9 ^ r * 9 ^ lv := by
              calc u.1 % 9 ^ L < 9 ^ L := Nat.mod_lt _ (by positivity)
              _ = 9 ^ lv * 9 ^ r := by rw [← h, Nat.pow_add]
              _ = 9 ^ r * 9 ^ lv := Nat.mul_comm _ _
            exact Nat.div_lt_of_lt_mul hmod⟩
      else 0
    else if hu_w : ftConcatAncPerBlock L ≤ u.1 then
      w ⟨u.1 - ftConcatAncPerBlock L, by
        have hu := u.2; unfold ftConcatAncPerBlock at hu_w ⊢; omega⟩
    else 0

/-- Intra-block `M`-bit string placing `B (br, p) k` on active `9`-frame data wires
`localConcatDataIdx L (shorActiveCodeIdx hlv br p k)`, `w idx` on witness wires, and `0` elsewhere. -/
def mkFrame9Bits {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (B : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 9))
    (w : Qubits (Fin (ftConcatCodeLen L))) : ABNOut (ftConcatM L) :=
  mkStrideDataWitBits hlv (fun br => assembleBottom fun p => B (br, p)) w

theorem mkFrame9Bits_eq_mkStrideDataWitBits {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (B : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 9))
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    mkFrame9Bits hlv B w =
      mkStrideDataWitBits hlv (fun br => assembleBottom fun p => B (br, p)) w := rfl

theorem mkStrideDataWitBits_prev_eq_mkFrame9Bits {L lv r : ℕ}
    (hprev : lv + (r + 1) = L) (hlv : lv + 1 + r = L)
    (α : Fin (3 ^ L) → Qubits (Fin (9 ^ lv)))
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    mkStrideDataWitBits hprev α w =
      mkFrame9Bits hlv (fun bp k => if k = 0 then α bp.1 bp.2 else 0) w := by
  funext u
  unfold mkFrame9Bits mkStrideDataWitBits
  by_cases hu_d : u.1 < 3 ^ L * 9 ^ L
  · have hpos_r : 0 < 9 ^ r := by positivity
    have hpos_r1 : 0 < 9 ^ (r + 1) := by positivity
    have hpow_succ : 9 ^ (r + 1) = 9 * 9 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    set s := u.1 % 9 ^ L
    by_cases hmod_r : s % 9 ^ r = 0
    · set q := s / 9 ^ r
      have hs_eq : s = q * 9 ^ r := by
        have hdm := Nat.div_add_mod s (9 ^ r)
        dsimp only [q]
        rw [hmod_r, Nat.add_zero, Nat.mul_comm] at hdm
        exact hdm.symm
      by_cases hq9 : q % 9 = 0
      · set q₁ := q / 9
        have hq_eq : q = q₁ * 9 := by
          have hdm := Nat.div_add_mod q 9
          dsimp only [q₁]
          rw [hq9, Nat.add_zero, Nat.mul_comm] at hdm
          exact hdm.symm
        have hmul : (q₁ * 9) * 9 ^ r = q₁ * (9 * 9 ^ r) := by ring
        have hmod_r1 : s % 9 ^ (r + 1) = 0 := by
          rw [hs_eq, hpow_succ, hq_eq, hmul, Nat.mul_mod_left]
        have hdiv_r1 : s / 9 ^ (r + 1) = q / 9 := by
          have h9r : 0 < 9 * 9 ^ r := Nat.mul_pos (by decide) hpos_r
          calc s / 9 ^ (r + 1)
              = q₁ * (9 * 9 ^ r) / (9 * 9 ^ r) := by rw [hs_eq, hpow_succ, hq_eq, hmul]
            _ = q₁ := Nat.mul_div_cancel q₁ h9r
        simp only [hu_d, ↓reduceDIte, s, hmod_r1, hmod_r, ↓reduceIte]
        unfold assembleBottom
        dsimp only [q] at hq9 hdiv_r1 ⊢
        have hk0 : (⟨(u.1 % 9 ^ L / 9 ^ r) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = 0 :=
          Fin.ext hq9
        rw [hk0]
        simp only [↓reduceIte]
        exact congrArg (α _) (Fin.ext hdiv_r1)
      · have hmod_r1 : s % 9 ^ (r + 1) ≠ 0 := by
          intro h0
          apply hq9
          rw [hs_eq, hpow_succ, Nat.mul_mod_mul_right] at h0
          rcases mul_eq_zero.1 h0 with hq0 | hr0
          · exact hq0
          · exact absurd hr0 hpos_r.ne'
        simp only [hu_d, ↓reduceDIte, s, hmod_r1, hmod_r, ↓reduceIte]
        unfold assembleBottom
        dsimp only [q] at hq9 ⊢
        have hkne : (⟨(u.1 % 9 ^ L / 9 ^ r) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) ≠ 0 :=
          fun h => hq9 (congrArg Fin.val h)
        simp only [hkne, ↓reduceIte]
    · have hmod_r1 : s % 9 ^ (r + 1) ≠ 0 := by
        intro h0
        apply hmod_r
        have hdvd : 9 ^ (r + 1) ∣ s := Nat.dvd_of_mod_eq_zero h0
        have hdvd_r : 9 ^ r ∣ 9 ^ (r + 1) := ⟨9, by rw [Nat.pow_succ]⟩
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd_r hdvd)
      simp only [hu_d, ↓reduceDIte, s, hmod_r1, hmod_r, ↓reduceIte]
  · simp only [hu_d, ↓reduceDIte]

private theorem finProdFinEquiv_div_mod {m n : ℕ} (hn : 0 < n) (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).1 < m * n ∧
    (finProdFinEquiv (a, b)).1 / n = a.1 ∧
    (finProdFinEquiv (a, b)).1 % n = b.1 := by
  refine ⟨(finProdFinEquiv (a, b)).2, ?_, ?_⟩
  · dsimp [finProdFinEquiv]
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt b.2, Nat.zero_add]
  · dsimp [finProdFinEquiv]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]

@[simp] theorem mkFrame9Bits_active {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (B : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 9))
    (w : Qubits (Fin (ftConcatCodeLen L)))
    (br : Fin (3 ^ L)) (p : Fin (9 ^ lv)) (k : Fin 9) :
    mkFrame9Bits hlv B w (localConcatDataIdx L (shorActiveCodeIdx hlv br p k)) =
      B (br, p) k := by
  unfold mkFrame9Bits mkStrideDataWitBits localConcatDataIdx
  dsimp only
  rcases finProdFinEquiv_div_mod (by positivity : 0 < 9 ^ L) br (shorStrideSubIdx hlv p k) with
    ⟨hlt, hdivL, hmodL⟩
  have hpos : 0 < 9 ^ r := by positivity
  have hmod_r : ((shorActiveCodeIdx hlv br p k).1 % 9 ^ L) % 9 ^ r = 0 := by
    unfold shorActiveCodeIdx; rw [hmodL]; dsimp [shorStrideSubIdx]; exact Nat.mul_mod_left _ _
  have hdiv_r : ((shorActiveCodeIdx hlv br p k).1 % 9 ^ L) / 9 ^ r = 9 * p.1 + k.1 := by
    unfold shorActiveCodeIdx; rw [hmodL]; dsimp [shorStrideSubIdx]; exact Nat.mul_div_cancel _ hpos
  have hlt' : (shorActiveCodeIdx hlv br p k).1 < 3 ^ L * 9 ^ L := hlt
  have hdivL' : (shorActiveCodeIdx hlv br p k).1 / 9 ^ L = br.1 := hdivL
  simp only [hlt', ↓reduceDIte, hmod_r, ↓reduceIte]
  unfold assembleBottom
  dsimp only
  have hk := k.2
  refine congrArg₂ B (Prod.ext (Fin.ext hdivL') (Fin.ext ?_)) (Fin.ext ?_)
  · dsimp only; rw [hdiv_r]; omega
  · dsimp only; rw [hdiv_r]; omega

theorem mkFrame9Bits_outside {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (B₁ B₂ : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 9))
    (w : Qubits (Fin (ftConcatCodeLen L)))
    {u : Fin (ftConcatM L)}
    (hu : ∀ (br : Fin (3 ^ L)) (p : Fin (9 ^ lv)) (k : Fin 9),
      u ≠ localConcatDataIdx L (shorActiveCodeIdx hlv br p k)) :
    mkFrame9Bits hlv B₁ w u = mkFrame9Bits hlv B₂ w u := by
  unfold mkFrame9Bits mkStrideDataWitBits
  by_cases hu_d : u.1 < 3 ^ L * 9 ^ L
  · by_cases hmod : (u.1 % 9 ^ L) % 9 ^ r = 0
    · exfalso
      let br : Fin (3 ^ L) := ⟨u.1 / 9 ^ L, Nat.div_lt_of_lt_mul (by linarith)⟩
      let q := (u.1 % 9 ^ L) / 9 ^ r
      have hq : q < 9 * 9 ^ lv := by
        have hbs : u.1 % 9 ^ L < 9 ^ r * (9 * 9 ^ lv) := by
          calc u.1 % 9 ^ L < 9 ^ L := Nat.mod_lt _ (by positivity)
          _ = (9 ^ lv * 9) * 9 ^ r := by rw [← hlv, Nat.pow_add, Nat.pow_succ]
          _ = 9 ^ r * (9 * 9 ^ lv) := by ring
        exact Nat.div_lt_of_lt_mul hbs
      let p : Fin (9 ^ lv) := ⟨q / 9, Nat.div_lt_of_lt_mul hq⟩
      let k : Fin 9 := ⟨q % 9, Nat.mod_lt _ (by decide)⟩
      apply hu br p k
      ext
      dsimp [localConcatDataIdx, shorActiveCodeIdx, finProdFinEquiv, shorStrideSubIdx, br, p, k]
      have h1 := Nat.div_add_mod q 9
      have h2 := Nat.div_add_mod (u.1 % 9 ^ L) (9 ^ r)
      have h3 := Nat.div_add_mod u.1 (9 ^ L)
      rw [Nat.mul_comm] at h2
      rw [h1]
      dsimp [q] at h1 ⊢
      omega
    · split_ifs; rfl
  · split_ifs; all_goals rfl

theorem mkFrame9Bits_eq_zero_of_outside_data_wit {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (B : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 9))
    (w : Qubits (Fin (ftConcatCodeLen L)))
    {u : Fin (ftConcatM L)}
    (hu_act : ∀ (br : Fin (3 ^ L)) (p : Fin (9 ^ lv)) (k : Fin 9),
      u ≠ localConcatDataIdx L (shorActiveCodeIdx hlv br p k))
    (hu_wit : u.1 < ftConcatAncPerBlock L) :
    mkFrame9Bits hlv B w u = 0 := by
  have h0 := mkFrame9Bits_outside hlv B (fun _ _ => 0) w hu_act
  rw [h0]
  unfold mkFrame9Bits mkStrideDataWitBits
  have hnw : ¬ ftConcatAncPerBlock L ≤ u.1 := by omega
  split_ifs <;> rfl

/-! ## 2. Frame-Parallel `shorFrameHadamardLayer`, `shorFrameCnotLayer`, and `7`-Step `MAJ_3` -/

theorem mem_shorFrameList (L lv : ℕ) (bp : Fin (3 ^ L) × Fin (9 ^ lv)) :
    bp ∈ shorFrameList L lv := by
  unfold shorFrameList
  exact List.mem_flatMap.2 ⟨bp.1, List.mem_finRange bp.1,
    List.mem_map.2 ⟨bp.2, List.mem_finRange bp.2, Prod.mk.eta⟩⟩

/-- Build an `M`-qubit product vector assigning `F bp k` on each active frame wire `(bp, k)` and
`qubitKet (mkFrame9Bits hlv (fun _ _ => 0) w u)` on all non-active wires. -/
def mkFrame9ProdVec {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (F : (Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 9 → (Fin 2 → ℂ))
    (w : Qubits (Fin (ftConcatCodeLen L))) : Fin (ftConcatM L) → (Fin 2 → ℂ) :=
  fun u =>
    if hu_d : u.1 < 3 ^ L * 9 ^ L then
      if (u.1 % 9 ^ L) % 9 ^ r = 0 then
        let q := (u.1 % 9 ^ L) / 9 ^ r
        have hq : q < 9 * 9 ^ lv := by
          have hbs : u.1 % 9 ^ L < 9 ^ r * (9 * 9 ^ lv) := by
            calc u.1 % 9 ^ L < 9 ^ L := Nat.mod_lt _ (by positivity)
            _ = (9 ^ lv * 9) * 9 ^ r := by rw [← hlv, Nat.pow_add, Nat.pow_succ]
            _ = 9 ^ r * (9 * 9 ^ lv) := by ring
          exact Nat.div_lt_of_lt_mul hbs
        F (⟨u.1 / 9 ^ L, Nat.div_lt_of_lt_mul (by linarith)⟩,
           ⟨q / 9, Nat.div_lt_of_lt_mul hq⟩)
          ⟨q % 9, Nat.mod_lt _ (by decide)⟩
      else qubitKet 0
    else if hu_w : ftConcatAncPerBlock L ≤ u.1 then
      qubitKet (w ⟨u.1 - ftConcatAncPerBlock L, by
        have hu := u.2; unfold ftConcatAncPerBlock at hu_w ⊢; omega⟩)
    else qubitKet 0

@[simp] theorem mkFrame9ProdVec_active {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (F : (Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 9 → (Fin 2 → ℂ))
    (w : Qubits (Fin (ftConcatCodeLen L)))
    (br : Fin (3 ^ L)) (p : Fin (9 ^ lv)) (k : Fin 9) :
    mkFrame9ProdVec hlv F w (localConcatDataIdx L (shorActiveCodeIdx hlv br p k)) =
      F (br, p) k := by
  unfold mkFrame9ProdVec localConcatDataIdx
  dsimp only
  rcases finProdFinEquiv_div_mod (by positivity : 0 < 9 ^ L) br (shorStrideSubIdx hlv p k) with
    ⟨hlt, hdivL, hmodL⟩
  have hpos : 0 < 9 ^ r := by positivity
  have hmod_r : ((shorActiveCodeIdx hlv br p k).1 % 9 ^ L) % 9 ^ r = 0 := by
    unfold shorActiveCodeIdx; rw [hmodL]; dsimp [shorStrideSubIdx]; exact Nat.mul_mod_left _ _
  have hdiv_r : ((shorActiveCodeIdx hlv br p k).1 % 9 ^ L) / 9 ^ r = 9 * p.1 + k.1 := by
    unfold shorActiveCodeIdx; rw [hmodL]; dsimp [shorStrideSubIdx]; exact Nat.mul_div_cancel _ hpos
  have hlt' : (shorActiveCodeIdx hlv br p k).1 < 3 ^ L * 9 ^ L := hlt
  have hdivL' : (shorActiveCodeIdx hlv br p k).1 / 9 ^ L = br.1 := hdivL
  simp only [hlt', ↓reduceDIte, hmod_r, ↓reduceIte]
  have hk := k.2
  refine congrArg₂ F (Prod.ext (Fin.ext hdivL') (Fin.ext ?_)) (Fin.ext ?_)
  · dsimp only; rw [hdiv_r]; omega
  · dsimp only; rw [hdiv_r]; omega

theorem mkFrame9ProdVec_outside {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (F₁ F₂ : (Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 9 → (Fin 2 → ℂ))
    (w : Qubits (Fin (ftConcatCodeLen L)))
    {u : Fin (ftConcatM L)}
    (hu : ∀ (br : Fin (3 ^ L)) (p : Fin (9 ^ lv)) (k : Fin 9),
      u ≠ localConcatDataIdx L (shorActiveCodeIdx hlv br p k)) :
    mkFrame9ProdVec hlv F₁ w u = mkFrame9ProdVec hlv F₂ w u := by
  unfold mkFrame9ProdVec
  by_cases hu_d : u.1 < 3 ^ L * 9 ^ L
  · by_cases hmod : (u.1 % 9 ^ L) % 9 ^ r = 0
    · exfalso
      let br : Fin (3 ^ L) := ⟨u.1 / 9 ^ L, Nat.div_lt_of_lt_mul (by linarith)⟩
      let q := (u.1 % 9 ^ L) / 9 ^ r
      have hq : q < 9 * 9 ^ lv := by
        have hbs : u.1 % 9 ^ L < 9 ^ r * (9 * 9 ^ lv) := by
          calc u.1 % 9 ^ L < 9 ^ L := Nat.mod_lt _ (by positivity)
          _ = (9 ^ lv * 9) * 9 ^ r := by rw [← hlv, Nat.pow_add, Nat.pow_succ]
          _ = 9 ^ r * (9 * 9 ^ lv) := by ring
        exact Nat.div_lt_of_lt_mul hbs
      let p : Fin (9 ^ lv) := ⟨q / 9, Nat.div_lt_of_lt_mul hq⟩
      let k : Fin 9 := ⟨q % 9, Nat.mod_lt _ (by decide)⟩
      apply hu br p k
      ext; dsimp [localConcatDataIdx, shorActiveCodeIdx, finProdFinEquiv, shorStrideSubIdx, br, p, k]
      have h1 := Nat.div_add_mod q 9
      have h2 := Nat.div_add_mod (u.1 % 9 ^ L) (9 ^ r)
      have h3 := Nat.div_add_mod u.1 (9 ^ L)
      rw [Nat.mul_comm] at h2
      rw [h1]; dsimp [q] at h1 ⊢; omega
    · split_ifs; rfl
  · split_ifs; all_goals rfl

theorem prodQubitVec_mkFrame9ProdVec_qubitKet {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (B : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 9))
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    prodQubitVec (mkFrame9ProdVec hlv (fun bp k => qubitKet (B bp k)) w) =
      abnBasisKet (mkFrame9Bits hlv B w) := by
  rw [← prodQubitVec_qubitKet (mkFrame9Bits hlv B w)]
  congr 1
  funext u
  by_cases hact : ∃ (br : Fin (3 ^ L)) (p : Fin (9 ^ lv)) (k : Fin 9),
      u = localConcatDataIdx L (shorActiveCodeIdx hlv br p k)
  · rcases hact with ⟨br, p, k, rfl⟩
    simp
  · push Not at hact
    have h1 := mkFrame9ProdVec_outside hlv (fun bp k => qubitKet (B bp k)) (fun _ _ => qubitKet 0) w hact
    have h2 := mkFrame9Bits_outside hlv B (fun _ _ => 0) w hact
    rw [h1, h2]
    unfold mkFrame9ProdVec mkFrame9Bits mkStrideDataWitBits
    split_ifs <;> rfl

/-- Exact action of `shorFrameHadamardLayer hlv ks` on `prodQubitVec (mkFrame9ProdVec hlv F w)`. -/
theorem abnLayerUnitary_shorFrameHadamardLayer_mulVec {L lv r : ℕ} (hlv : lv + 1 + r = L)
    {ks : List (Fin 9)} (hks : ks.Nodup)
    (F : (Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 9 → (Fin 2 → ℂ))
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    abnLayerUnitary (shorFrameHadamardLayer hlv ks) *ᵥ
        prodQubitVec (mkFrame9ProdVec hlv F w) =
      prodQubitVec (mkFrame9ProdVec hlv
        (fun bp k => if k ∈ ks then hadamard1Q *ᵥ F bp k else F bp k) w) := by
  unfold shorFrameHadamardLayer
  rw [abnLayerUnitary_padDisjointGates, abnLayerUnitary_mkHadamardGateList_mulVec_prodQubitVec]
  congr 1
  funext u
  have hnd_fst := nodup_map_fst_of_nodup_flat (shorFrameHadamardPairs_nodup_flat hlv hks)
  by_cases hact : ∃ (br : Fin (3 ^ L)) (p : Fin (9 ^ lv)) (k : Fin 9),
      u = localConcatDataIdx L (shorActiveCodeIdx hlv br p k)
  · rcases hact with ⟨br, p, k, rfl⟩
    by_cases hk : k ∈ ks
    · have hpair : (localConcatDataIdx L (shorActiveCodeIdx hlv br p k),
          localConcatDummyIdx L (shorActiveCodeIdx hlv br p k)) ∈
          shorFrameHadamardPairs hlv ks := by
        unfold shorFrameHadamardPairs
        exact List.mem_flatMap.2 ⟨(br, p), mem_shorFrameList L lv (br, p),
          List.mem_map.2 ⟨k, hk, rfl⟩⟩
      rw [applyHadamardUpdates_fst_of_nodup _ _ hnd_fst _ hpair,
        mkFrame9ProdVec_active, mkFrame9ProdVec_active]
      simp [hk]
    · rw [applyHadamardUpdates_of_not_fst, mkFrame9ProdVec_active, mkFrame9ProdVec_active]
      · simp [hk]
      · intro q hq heq
        unfold shorFrameHadamardPairs at hq
        rw [List.mem_flatMap] at hq
        rcases hq with ⟨bp', _, hm⟩
        rw [List.mem_map] at hm
        rcases hm with ⟨k', hk', rfl⟩
        have hidx := injective_localConcatDataIdx L heq
        have hi : (br, p, k) = (bp'.1, bp'.2, k') := injective_shorActiveCodeIdx hlv hidx
        have hkeq : k = k' := (Prod.mk.inj (Prod.mk.inj hi).2).2
        exact hk (hkeq ▸ hk')
  · push Not at hact
    rw [applyHadamardUpdates_of_not_fst, mkFrame9ProdVec_outside hlv F _ w hact]
    intro q hq heq
    unfold shorFrameHadamardPairs at hq
    rw [List.mem_flatMap] at hq
    rcases hq with ⟨bp', _, hm⟩
    rw [List.mem_map] at hm
    rcases hm with ⟨k', _, rfl⟩
    exact hact bp'.1 bp'.2 k' heq

/-- Exact action of `shorFrameCnotLayer hlv kps` on `abnBasisKet (mkFrame9Bits hlv B w)`. -/
theorem abnLayerUnitary_shorFrameCnotLayer_mulVec {L lv r : ℕ} (hlv : lv + 1 + r = L)
    {kps : List (Fin 9 × Fin 9)} (hkps : ∀ kp ∈ kps, kp.1 ≠ kp.2)
    (hkps_nd : (kps.flatMap fun kp => [kp.1, kp.2]).Nodup)
    (B : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 9))
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    abnLayerUnitary (shorFrameCnotLayer hlv kps hkps) *ᵥ
        abnBasisKet (mkFrame9Bits hlv B w) =
      abnBasisKet (mkFrame9Bits hlv
        (fun bp k =>
          match kps.find? (fun kp => decide (k = kp.2)) with
          | some kp => B bp kp.1 + B bp k
          | none => B bp k) w) := by
  unfold shorFrameCnotLayer
  have hnd_flat := shorFrameCnotPairs_nodup_flat hlv hkps_nd
  have hnd_snd := nodup_map_snd_of_nodup_flat hnd_flat
  let x₀ := mkFrame9Bits hlv B w
  rw [abnLayerUnitary_padDisjointGates, ← prodQubitVec_qubitKet x₀,
    abnLayerUnitary_mkCtrlGateList_mulVec_prodQubitVec pauliXMat x₀
      (shorFrameCnotPairs hlv kps) (shorFrameCnotPairs_ne hlv hkps) hnd_flat
      (fun u => qubitKet (x₀ u)) (fun _ _ => rfl),
    ← prodQubitVec_mkFrame9ProdVec_qubitKet]
  congr 1
  funext u
  by_cases hact : ∃ (br : Fin (3 ^ L)) (p : Fin (9 ^ lv)) (k : Fin 9),
      u = localConcatDataIdx L (shorActiveCodeIdx hlv br p k)
  · rcases hact with ⟨br, p, k, rfl⟩
    rw [mkFrame9ProdVec_active]
    cases hfind : kps.find? (fun kp => decide (k = kp.2)) with
    | none =>
        rw [applyCtrlUpdates_of_not_targ]
        · dsimp [x₀]; rw [mkFrame9Bits_active]
        · intro q hq heq
          unfold shorFrameCnotPairs at hq
          rw [List.mem_flatMap] at hq
          rcases hq with ⟨bp', _, hm⟩
          rw [List.mem_map] at hm
          rcases hm with ⟨kp', hkp', rfl⟩
          dsimp only at heq
          have hidx := injective_localConcatDataIdx L heq
          have hi : (br, p, k) = (bp'.1, bp'.2, kp'.2) := injective_shorActiveCodeIdx hlv hidx
          have hkeq : k = kp'.2 := (Prod.mk.inj (Prod.mk.inj hi).2).2
          have hnone := List.find?_eq_none.1 hfind kp' hkp'
          simp [hkeq] at hnone
    | some kp₀ =>
        have hmem_kp : kp₀ ∈ kps := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some (p := fun kp : Fin 9 × Fin 9 => decide (k = kp.2)) hfind
        have hk_eq : k = kp₀.2 := of_decide_eq_true hpred
        have hpair :
            (localConcatDataIdx L (shorActiveCodeIdx hlv br p kp₀.1),
             localConcatDataIdx L (shorActiveCodeIdx hlv br p kp₀.2)) ∈
            shorFrameCnotPairs hlv kps := by
          unfold shorFrameCnotPairs
          exact List.mem_flatMap.2 ⟨(br, p), mem_shorFrameList L lv (br, p),
            List.mem_map.2 ⟨kp₀, hmem_kp, rfl⟩⟩
        rw [hk_eq]
        have hup := applyCtrlUpdates_targ_of_nodup pauliXMat x₀ (shorFrameCnotPairs hlv kps)
          (fun v => qubitKet (x₀ v)) hnd_snd _ hpair
        dsimp only at hup
        rw [hup, condMat_pauliXMat_mulVec_qubitKet]
        dsimp [x₀]
        rw [mkFrame9Bits_active, mkFrame9Bits_active]
  · push Not at hact
    rw [applyCtrlUpdates_of_not_targ]
    · have h1 := mkFrame9ProdVec_outside hlv
        (fun bp k => qubitKet (match kps.find? (fun kp => decide (k = kp.2)) with
          | some kp => B bp kp.1 + B bp k | none => B bp k))
        (fun _ _ => qubitKet 0) w hact
      have h2 := mkFrame9Bits_outside hlv B (fun _ _ => 0) w hact
      dsimp [x₀]
      rw [h1, h2]
      unfold mkFrame9ProdVec mkFrame9Bits mkStrideDataWitBits
      split_ifs <;> rfl
    · intro q hq heq
      unfold shorFrameCnotPairs at hq
      rw [List.mem_flatMap] at hq
      rcases hq with ⟨bp', _, hm⟩
      rw [List.mem_map] at hm
      rcases hm with ⟨kp', _, rfl⟩
      exact hact bp'.1 bp'.2 kp'.2 heq

/-! ## 3. Frame Product Expansion, `MAJ_3` Frame Reduction, and `6`/`16`-Step Level Transitions -/

/-- Expand `prodQubitVec (mkFrame9ProdVec hlv F w)` into a computational-basis sum over active
`9`-frame bit assignments `B : (Fin (3^L) × Fin (9^lv)) → Qubits (Fin 9)`. -/
theorem prodQubitVec_mkFrame9ProdVec_eq_sum {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (F : (Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 9 → (Fin 2 → ℂ))
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    prodQubitVec (mkFrame9ProdVec hlv F w) =
      ∑ B : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 9),
        (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv), ∏ k : Fin 9, F bp k (B bp k)) •
          abnBasisKet (mkFrame9Bits hlv B w) := by
  funext x
  rw [Finset.sum_apply]
  by_cases hout : ∀ u : Fin (ftConcatM L),
      (∀ (br : Fin (3 ^ L)) (p : Fin (9 ^ lv)) (k : Fin 9),
        u ≠ localConcatDataIdx L (shorActiveCodeIdx hlv br p k)) →
      x u = mkFrame9Bits hlv (fun _ _ => 0) w u
  · let B₀ : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 9) := fun bp k =>
      x (localConcatDataIdx L (shorActiveCodeIdx hlv bp.1 bp.2 k))
    have hx_eq : mkFrame9Bits hlv B₀ w = x := by
      funext u
      by_cases hact : ∃ (br : Fin (3 ^ L)) (p : Fin (9 ^ lv)) (k : Fin 9),
          u = localConcatDataIdx L (shorActiveCodeIdx hlv br p k)
      · rcases hact with ⟨br, p, k, rfl⟩
        rw [mkFrame9Bits_active]
      · push Not at hact
        rw [mkFrame9Bits_outside hlv B₀ (fun _ _ => 0) w hact, hout u hact]
    rw [Finset.sum_eq_single B₀]
    · simp only [Pi.smul_apply, smul_eq_mul, abnBasisKet, hx_eq, ↓reduceIte, mul_one]
      unfold prodQubitVec
      let actFn : ((Fin (3 ^ L) × Fin (9 ^ lv)) × Fin 9) → Fin (ftConcatM L) :=
        fun q => localConcatDataIdx L (shorActiveCodeIdx hlv q.1.1 q.1.2 q.2)
      have hact_inj : ∀ q₁ ∈ (Finset.univ : Finset ((Fin (3 ^ L) × Fin (9 ^ lv)) × Fin 9)),
          ∀ q₂ ∈ (Finset.univ : Finset ((Fin (3 ^ L) × Fin (9 ^ lv)) × Fin 9)),
          actFn q₁ = actFn q₂ → q₁ = q₂ := by
        intro q₁ _ q₂ _ h
        have hidx := injective_localConcatDataIdx L h
        have hi := @injective_shorActiveCodeIdx L lv r hlv
          (q₁.1.1, q₁.1.2, q₁.2) (q₂.1.1, q₂.1.2, q₂.2) hidx
        rcases q₁ with ⟨⟨b₁, p₁⟩, k₁⟩
        rcases q₂ with ⟨⟨b₂, p₂⟩, k₂⟩
        dsimp only at hi
        exact Prod.ext (Prod.ext (Prod.mk.inj hi).1 (Prod.mk.inj (Prod.mk.inj hi).2).1)
          (Prod.mk.inj (Prod.mk.inj hi).2).2
      have hsub : (Finset.univ.image actFn) ⊆ (Finset.univ : Finset (Fin (ftConcatM L))) :=
        Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_image hact_inj, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun bp _ => Finset.prod_congr rfl fun k _ => ?_
        dsimp [actFn, B₀]
        rw [mkFrame9ProdVec_active]
      · intro u _ hnot
        have hact : ∀ (br : Fin (3 ^ L)) (p : Fin (9 ^ lv)) (k : Fin 9),
            u ≠ localConcatDataIdx L (shorActiveCodeIdx hlv br p k) := by
          intro br p k heq
          apply hnot
          exact Finset.mem_image.2 ⟨((br, p), k), Finset.mem_univ _, heq.symm⟩
        rw [hout u hact, mkFrame9ProdVec_outside hlv F (fun _ _ => qubitKet 0) w hact]
        have hq : mkFrame9ProdVec hlv (fun _ _ => qubitKet 0) w u =
            qubitKet (mkFrame9Bits hlv (fun _ _ => 0) w u) := by
          unfold mkFrame9ProdVec mkFrame9Bits mkStrideDataWitBits
          split_ifs <;> rfl
        rw [hq]
        simp [qubitKet]
    · intro B _ hne
      have hx_ne : x ≠ mkFrame9Bits hlv B w := by
        intro heq
        apply hne
        funext bp k
        have h1 := congrFun heq (localConcatDataIdx L (shorActiveCodeIdx hlv bp.1 bp.2 k))
        rw [mkFrame9Bits_active] at h1
        exact h1.symm
      simp [Pi.smul_apply, abnBasisKet, hx_ne]
    · intro h; exact absurd (Finset.mem_univ B₀) h
  · push Not at hout
    rcases hout with ⟨u₀, hu₀_not, hu₀_ne⟩
    have hlhs : prodQubitVec (mkFrame9ProdVec hlv F w) x = 0 := by
      unfold prodQubitVec
      refine Finset.prod_eq_zero (Finset.mem_univ u₀) ?_
      rw [mkFrame9ProdVec_outside hlv F (fun _ _ => qubitKet 0) w hu₀_not]
      have hq : mkFrame9ProdVec hlv (fun _ _ => qubitKet 0) w u₀ =
          qubitKet (mkFrame9Bits hlv (fun _ _ => 0) w u₀) := by
        unfold mkFrame9ProdVec mkFrame9Bits mkStrideDataWitBits
        split_ifs <;> rfl
      rw [hq]
      simp [qubitKet, hu₀_ne]
    rw [hlhs]
    symm
    refine Finset.sum_eq_zero fun B _ => ?_
    have hx_ne : x ≠ mkFrame9Bits hlv B w := by
      intro heq
      apply hu₀_ne
      rw [heq, mkFrame9Bits_outside hlv B (fun _ _ => 0) w hu₀_not]
    simp [Pi.smul_apply, abnBasisKet, hx_ne]

/-- Specialization of `prodQubitVec_mkFrame9ProdVec_eq_sum` when only wire `0` of each frame is in
superposition and wires `1..8` are in `qubitKet 0`. -/
theorem prodQubitVec_mkFrame9ProdVec_wire0_eq_sum {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (G : (Fin (3 ^ L) × Fin (9 ^ lv)) → (Fin 2 → ℂ))
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    prodQubitVec (mkFrame9ProdVec hlv
        (fun bp k => if k = 0 then G bp else qubitKet 0) w) =
      ∑ γ : (Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 2,
        (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv), G bp (γ bp)) •
          abnBasisKet (mkFrame9Bits hlv (fun bp k => if k = 0 then γ bp else 0) w) := by
  rw [prodQubitVec_mkFrame9ProdVec_eq_sum]
  let emb : ((Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 2) →
      ((Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 9)) :=
    fun γ bp k => if k = 0 then γ bp else 0
  have hinj : ∀ γ₁ ∈ (Finset.univ : Finset ((Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 2)),
      ∀ γ₂ ∈ (Finset.univ : Finset ((Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 2)),
      emb γ₁ = emb γ₂ → γ₁ = γ₂ := by
    intro γ₁ _ γ₂ _ h
    funext bp
    have h0 := congrFun (congrFun h bp) 0
    simpa [emb] using h0
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun γ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun bp _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin 9))]
    dsimp [emb]
    have hrest : ∏ x ∈ Finset.univ.erase (0 : Fin 9),
        (if x = 0 then G bp else qubitKet 0) (if x = 0 then γ bp else 0) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hne : x ≠ 0 := Finset.ne_of_mem_erase hx
      simp [hne, qubitKet]
    rw [hrest, mul_one]
  · intro B _ hnot
    have hex : ∃ (bp : Fin (3 ^ L) × Fin (9 ^ lv)) (k : Fin 9), k ≠ 0 ∧ B bp k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hnot
      refine Finset.mem_image.2 ⟨fun bp => B bp 0, Finset.mem_univ _, ?_⟩
      funext bp k
      dsimp [emb]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk, hall bp k hk]
    rcases hex with ⟨bp₀, k₀, hk₀, hBne⟩
    have hzero : (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv), ∏ k : Fin 9,
        (if k = 0 then G bp else qubitKet 0) (B bp k)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ bp₀) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      simp [hk₀, qubitKet, hBne]
    rw [hzero, zero_smul]

/-- Specialization of `prodQubitVec_mkFrame9ProdVec_eq_sum` when wires `0, 3, 6` of each frame are
in superposition and the remaining `6` frame wires are in `qubitKet 0`. -/
theorem prodQubitVec_mkFrame9ProdVec_wires036_eq_sum {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (H : (Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 3 → (Fin 2 → ℂ))
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    prodQubitVec (mkFrame9ProdVec hlv
        (fun bp k =>
          if k = 0 then H bp 0
          else if k = 3 then H bp 1
          else if k = 6 then H bp 2
          else qubitKet 0) w) =
      ∑ S : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 3),
        (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv),
          H bp 0 (S bp 0) * H bp 1 (S bp 1) * H bp 2 (S bp 2)) •
          abnBasisKet (mkFrame9Bits hlv
            (fun bp k =>
              if k = 0 then S bp 0
              else if k = 3 then S bp 1
              else if k = 6 then S bp 2
              else 0) w) := by
  rw [prodQubitVec_mkFrame9ProdVec_eq_sum]
  let emb : ((Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 3)) →
      ((Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 9)) :=
    fun S bp k =>
      if k = 0 then S bp 0 else if k = 3 then S bp 1 else if k = 6 then S bp 2 else 0
  have hinj : ∀ S₁ ∈ (Finset.univ : Finset ((Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 3))),
      ∀ S₂ ∈ (Finset.univ : Finset ((Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 3))),
      emb S₁ = emb S₂ → S₁ = S₂ := by
    intro S₁ _ S₂ _ h
    funext bp a
    rcases a with ⟨av, ha⟩
    interval_cases av
    · simpa [emb] using congrFun (congrFun h bp) 0
    · simpa [emb] using congrFun (congrFun h bp) 3
    · simpa [emb] using congrFun (congrFun h bp) 6
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun bp _ => ?_
    dsimp [emb]
    have hprod9 : ∀ (f : Fin 9 → ℂ),
        (∏ k : Fin 9, f k) =
          f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 := by
      intro f
      simp [Fin.prod_univ_succ]
      ring
    rw [hprod9]
    have hq0 : qubitKet 0 0 = 1 := rfl
    have ne10 : (1 : Fin 9) ≠ 0 := by decide
    have ne20 : (2 : Fin 9) ≠ 0 := by decide
    have ne30 : (3 : Fin 9) ≠ 0 := by decide
    have ne40 : (4 : Fin 9) ≠ 0 := by decide
    have ne50 : (5 : Fin 9) ≠ 0 := by decide
    have ne60 : (6 : Fin 9) ≠ 0 := by decide
    have ne70 : (7 : Fin 9) ≠ 0 := by decide
    have ne80 : (8 : Fin 9) ≠ 0 := by decide
    have ne13 : (1 : Fin 9) ≠ 3 := by decide
    have ne23 : (2 : Fin 9) ≠ 3 := by decide
    have ne43 : (4 : Fin 9) ≠ 3 := by decide
    have ne53 : (5 : Fin 9) ≠ 3 := by decide
    have ne63 : (6 : Fin 9) ≠ 3 := by decide
    have ne73 : (7 : Fin 9) ≠ 3 := by decide
    have ne83 : (8 : Fin 9) ≠ 3 := by decide
    have ne16 : (1 : Fin 9) ≠ 6 := by decide
    have ne26 : (2 : Fin 9) ≠ 6 := by decide
    have ne46 : (4 : Fin 9) ≠ 6 := by decide
    have ne56 : (5 : Fin 9) ≠ 6 := by decide
    have ne76 : (7 : Fin 9) ≠ 6 := by decide
    have ne86 : (8 : Fin 9) ≠ 6 := by decide
    simp only [↓reduceIte, ne10, ne20, ne30, ne40, ne50, ne60, ne70, ne80,
      ne13, ne23, ne43, ne53, ne63, ne73, ne83, ne16, ne26, ne46, ne56, ne76, ne86, hq0]
    ring
  · intro B _ hnot
    have hex : ∃ (bp : Fin (3 ^ L) × Fin (9 ^ lv)) (k : Fin 9),
        k ≠ 0 ∧ k ≠ 3 ∧ k ≠ 6 ∧ B bp k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hnot
      refine Finset.mem_image.2 ⟨fun bp a =>
        if a = 0 then B bp 0 else if a = 1 then B bp 3 else B bp 6, Finset.mem_univ _, ?_⟩
      funext bp k
      dsimp [emb]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk3 : k = 3
        · subst hk3; simp
        · by_cases hk6 : k = 6
          · subst hk6; simp
          · simp [hk0, hk3, hk6, hall bp k hk0 hk3 hk6]
    rcases hex with ⟨bp₀, k₀, hk0, hk3, hk6, hBne⟩
    have hzero : (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv), ∏ k : Fin 9,
        (if k = 0 then H bp 0 else if k = 3 then H bp 1 else if k = 6 then H bp 2 else qubitKet 0)
          (B bp k)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ bp₀) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      simp [hk0, hk3, hk6, qubitKet, hBne]
    rw [hzero, zero_smul]

/-- Frame-parallel `applyMaj3Triples` reduction from `shorFrameTriples hlv raw` on `ftConcatM L`
to `applyMaj3Triples raw` on `Fin 9`. -/
theorem applyMaj3Triples_shorFrameTriples {L lv r : ℕ} (hlv : lv + 1 + r = L)
    {raw : List (Fin 9 × Fin 9 × Fin 9)} (hraw : DisjointWireTriples raw)
    (B : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 9))
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    applyMaj3Triples (shorFrameTriples hlv raw) (mkFrame9Bits hlv B w) =
      mkFrame9Bits hlv (fun bp => applyMaj3Triples raw (B bp)) w := by
  have hdisj := disjointWireTriples_shorFrameTriples hlv hraw
  funext u
  by_cases hact : ∃ (br : Fin (3 ^ L)) (p : Fin (9 ^ lv)) (k : Fin 9),
      u = localConcatDataIdx L (shorActiveCodeIdx hlv br p k)
  · rcases hact with ⟨br, p, k, rfl⟩
    rw [mkFrame9Bits_active]
    by_cases hmem : ∃ t ∈ raw, k = t.1 ∨ k = t.2.1 ∨ k = t.2.2
    · rcases hmem with ⟨t, ht, hk_cases⟩
      let liftT : Fin (ftConcatM L) × Fin (ftConcatM L) × Fin (ftConcatM L) :=
        (localConcatDataIdx L (shorActiveCodeIdx hlv br p t.1),
         localConcatDataIdx L (shorActiveCodeIdx hlv br p t.2.1),
         localConcatDataIdx L (shorActiveCodeIdx hlv br p t.2.2))
      have hlift_mem : liftT ∈ shorFrameTriples hlv raw := by
        unfold shorFrameTriples
        exact List.mem_flatMap.2 ⟨(br, p), mem_shorFrameList L lv (br, p),
          List.mem_map.2 ⟨t, ht, rfl⟩⟩
      rcases applyMaj3Triples_mem _ hdisj (mkFrame9Bits hlv B w) liftT hlift_mem with
        ⟨hm0, hm1, hm2⟩
      rcases applyMaj3Triples_mem raw hraw (B (br, p)) t ht with ⟨hr0, hr1, hr2⟩
      dsimp [liftT] at hm0 hm1 hm2
      rw [mkFrame9Bits_active, mkFrame9Bits_active, mkFrame9Bits_active] at hm0
      rw [mkFrame9Bits_active, mkFrame9Bits_active] at hm1 hm2
      rcases hk_cases with rfl | rfl | rfl
      · exact hm0.trans hr0.symm
      · exact hm1.trans hr1.symm
      · exact hm2.trans hr2.symm
    · push Not at hmem
      rw [applyMaj3Triples_outside, applyMaj3Triples_outside, mkFrame9Bits_active]
      · exact hmem
      · intro qt hqt
        unfold shorFrameTriples at hqt
        rw [List.mem_flatMap] at hqt
        rcases hqt with ⟨bp', _, hm⟩
        rw [List.mem_map] at hm
        rcases hm with ⟨t', ht', rfl⟩
        dsimp only
        refine ⟨?_, ?_, ?_⟩ <;> intro heq <;>
          have hidx := injective_localConcatDataIdx L heq
        · have hi := @injective_shorActiveCodeIdx L lv r hlv (br, p, k) (bp'.1, bp'.2, t'.1) hidx
          exact (hmem t' ht').1 (Prod.mk.inj (Prod.mk.inj hi).2).2
        · have hi := @injective_shorActiveCodeIdx L lv r hlv (br, p, k) (bp'.1, bp'.2, t'.2.1) hidx
          exact (hmem t' ht').2.1 (Prod.mk.inj (Prod.mk.inj hi).2).2
        · have hi := @injective_shorActiveCodeIdx L lv r hlv (br, p, k) (bp'.1, bp'.2, t'.2.2) hidx
          exact (hmem t' ht').2.2 (Prod.mk.inj (Prod.mk.inj hi).2).2
  · push Not at hact
    rw [applyMaj3Triples_outside, mkFrame9Bits_outside hlv B _ w hact]
    intro qt hqt
    unfold shorFrameTriples at hqt
    rw [List.mem_flatMap] at hqt
    rcases hqt with ⟨bp', _, hm⟩
    rw [List.mem_map] at hm
    rcases hm with ⟨t', _, rfl⟩
    exact ⟨hact bp'.1 bp'.2 t'.1, hact bp'.1 bp'.2 t'.2.1, hact bp'.1 bp'.2 t'.2.2⟩

/-- Orthogonality/involution of `pmQubit`: `∑ x, pmQubit γ x * pmQubit x y = δ_{y, γ}`. -/
theorem sum_pmQubit_mul_pmQubit (γ y : Fin 2) :
    (∑ x : Fin 2, pmQubit γ x * pmQubit x y) = if y = γ then 1 else 0 := by
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * 2 = 1 := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = (1 : ℝ) := by
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hne]; linarith
    simpa using congrArg (fun r : ℝ => (r : ℂ)) hr
  rw [Fin.sum_univ_two, pmQubit_apply, pmQubit_apply, pmQubit_apply, pmQubit_apply]
  rcases fin2_eq_zero_or_one γ with rfl | rfl <;>
    rcases fin2_eq_zero_or_one y with rfl | rfl <;>
    simp
  · linear_combination hsq
  · linear_combination hsq

theorem pmQubit_symm (a b : Fin 2) : pmQubit a b = pmQubit b a := by
  rw [pmQubit_apply, pmQubit_apply]
  rcases fin2_eq_zero_or_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_one b with rfl | rfl <;> simp

theorem bitSign_mul_pmQubit (z s c : Fin 2) :
    (if z * s = 0 then (1 : ℂ) else -1) * pmQubit s c = pmQubit s (c + z) := by
  rw [pmQubit_apply, pmQubit_apply]
  rcases fin2_eq_zero_or_one z with rfl | rfl <;>
    rcases fin2_eq_zero_or_one s with rfl | rfl <;>
    rcases fin2_eq_zero_or_one c with rfl | rfl <;>
    simp

/-- Exact dual `3`-bit Hadamard Fourier identity (covering both noiseless `z = 0` and any `Z`-error
pattern `z : Qubits (Fin 3)`):
`∑_{s₀+s₁+s₂ = b} (1/2) (-1)^{z·s} ∏_{a=0}^2 ⟨c_a | H | s_a⟩ = ∑_γ pmQubit b γ · 1_{[c = z + (γ,γ,γ)]}`. -/
theorem dual_pmQubit_three_sum (b : Fin 2) (z c : Qubits (Fin 3)) :
    (∑ s : Qubits (Fin 3),
      (if s 0 + s 1 + s 2 = b then (2 : ℂ)⁻¹ else 0) *
        ((if mod2Dot z s = 0 then (1 : ℂ) else -1) *
          (pmQubit (s 0) (c 0) * pmQubit (s 1) (c 1) * pmQubit (s 2) (c 2)))) =
    ∑ γ : Fin 2, pmQubit b γ * (if ∀ a : Fin 3, c a + z a = γ then 1 else 0) := by
  have hdot : ∀ s : Qubits (Fin 3),
      (if mod2Dot z s = 0 then (1 : ℂ) else -1) *
        (pmQubit (s 0) (c 0) * pmQubit (s 1) (c 1) * pmQubit (s 2) (c 2)) =
      pmQubit (s 0) (c 0 + z 0) * pmQubit (s 1) (c 1 + z 1) * pmQubit (s 2) (c 2 + z 2) := by
    intro s
    unfold mod2Dot
    have hbs := bitSign_sum_fin2 (fun a : Fin 3 => z a * s a)
    rw [← hbs, Fin.prod_univ_three]
    calc
      ((if z 0 * s 0 = 0 then (1 : ℂ) else -1) *
        (if z 1 * s 1 = 0 then 1 else -1) *
        (if z 2 * s 2 = 0 then 1 else -1)) *
        (pmQubit (s 0) (c 0) * pmQubit (s 1) (c 1) * pmQubit (s 2) (c 2))
        = ((if z 0 * s 0 = 0 then (1 : ℂ) else -1) * pmQubit (s 0) (c 0)) *
          ((if z 1 * s 1 = 0 then 1 else -1) * pmQubit (s 1) (c 1)) *
          ((if z 2 * s 2 = 0 then 1 else -1) * pmQubit (s 2) (c 2)) := by ring
      _ = _ := by rw [bitSign_mul_pmQubit, bitSign_mul_pmQubit, bitSign_mul_pmQubit]
  simp_rw [hdot, ← pmQubit_three_sum b]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hpb : ∀ x : Qubits (Fin 3),
      (((Real.sqrt 2 : ℂ))⁻¹ * (if b = 0 then 1 else if γ = 0 then 1 else -1)) *
        (pmQubit γ (x 0) * pmQubit γ (x 1) * pmQubit γ (x 2)) *
        (pmQubit (x 0) (c 0 + z 0) * pmQubit (x 1) (c 1 + z 1) * pmQubit (x 2) (c 2 + z 2)) =
      pmQubit b γ *
        ((pmQubit γ (x 0) * pmQubit γ (x 1) * pmQubit γ (x 2)) *
          (pmQubit (x 0) (c 0 + z 0) * pmQubit (x 1) (c 1 + z 1) * pmQubit (x 2) (c 2 + z 2))) := by
    intro x
    rw [← pmQubit_apply b γ, mul_assoc]
  simp_rw [hpb, ← Finset.mul_sum]
  congr 1
  let g : Fin 3 → Fin 2 → ℂ := fun a x => pmQubit γ x * pmQubit x (c a + z a)
  have hg : ∀ s : Qubits (Fin 3),
      (pmQubit γ (s 0) * pmQubit γ (s 1) * pmQubit γ (s 2)) *
        (pmQubit (s 0) (c 0 + z 0) * pmQubit (s 1) (c 1 + z 1) * pmQubit (s 2) (c 2 + z 2)) =
      ∏ a : Fin 3, g a (s a) := by
    intro s
    rw [Fin.prod_univ_three]
    dsimp [g]
    ring
  simp_rw [hg, ← Fintype.prod_sum g, Fin.prod_univ_three]
  dsimp [g]
  rw [sum_pmQubit_mul_pmQubit, sum_pmQubit_mul_pmQubit, sum_pmQubit_mul_pmQubit]
  by_cases h : ∀ a : Fin 3, c a + z a = γ
  · have h0 : c 0 + z 0 = γ := h 0
    have h1 : c 1 + z 1 = γ := h 1
    have h2 : c 2 + z 2 = γ := h 2
    split_ifs; simp_all
  · simp only [h, ↓reduceIte]
    have hex : ¬ (c 0 + z 0 = γ ∧ c 1 + z 1 = γ ∧ c 2 + z 2 = γ) := by
      rintro ⟨h0, h1, h2⟩
      apply h
      intro a; rcases a with ⟨av, ha⟩; interval_cases av
      · exact h0
      · exact h1
      · exact h2
    by_cases h0 : c 0 + z 0 = γ <;> by_cases h1 : c 1 + z 1 = γ <;>
      by_cases h2 : c 2 + z 2 = γ
    · exact absurd ⟨h0, h1, h2⟩ hex
    all_goals simp [h0, h1, h2]

/-! ## 4. `localStridePhaseState`, `6`-Step `shorEncLevel`, and `16`-Step `shorDecLevel` -/

/-- Intra-block state at level `(lv, r)` (`lv + r = L`) with logical sign `z : Fin 2` across all
`3^L` branches on stride-`9^r` data wires, witness basis bits `w` on `localConcatWitIdx L`, and
`|0⟩` on all remaining intra-block wires. -/
def localStridePhaseState {L lv r : ℕ} (h : lv + r = L) (z : Fin 2)
    (w : Qubits (Fin (ftConcatCodeLen L))) : ABNOut (ftConcatM L) → ℂ :=
  ∑ α : Fin (3 ^ L) → Qubits (Fin (9 ^ lv)),
    (∏ br : Fin (3 ^ L), cssLogicalPhase (concatShorCode lv) z (α br)) •
      abnBasisKet (mkStrideDataWitBits h α w)

/-- Frame-parallel `[[9, 1, 3]]` Shor encoded superposition on active `9`-wire frames for fixed
frame logical bits `α : Fin (3^L) → Qubits (Fin (9^lv))` and witness bits `w`. -/
def localFrameEncodedVec {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (α : Fin (3 ^ L) → Qubits (Fin (9 ^ lv)))
    (w : Qubits (Fin (ftConcatCodeLen L))) : ABNOut (ftConcatM L) → ℂ :=
  ∑ S : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 3),
    (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv),
      if S bp 0 + S bp 1 + S bp 2 = α bp.1 bp.2 then (2 : ℂ)⁻¹ else 0) •
      abnBasisKet (mkFrame9Bits hlv (fun bp => shor9InnerRep (S bp)) w)

/-- Exact bottom-up decomposition of `localStridePhaseState hlv z w` into `localFrameEncodedVec`. -/
theorem localStridePhaseState_succ_eq_sum_frames {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (z : Fin 2) (w : Qubits (Fin (ftConcatCodeLen L))) :
    localStridePhaseState hlv z w =
      ∑ α : Fin (3 ^ L) → Qubits (Fin (9 ^ lv)),
        (∏ br : Fin (3 ^ L), cssLogicalPhase (concatShorCode lv) z (α br)) •
          localFrameEncodedVec hlv α w := by
  unfold localStridePhaseState localFrameEncodedVec
  let eFrame : ((Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 9)) ≃
      (Fin (3 ^ L) → Qubits (Fin (9 ^ (lv + 1)))) :=
    { toFun := fun B br => assembleBottom fun p => B (br, p)
      invFun := fun β bp => bottomShorSlice (β bp.1) bp.2
      left_inv := fun B => by funext bp; simp
      right_inv := fun β => by funext br; simp }
  rw [← Equiv.sum_comp eFrame]
  have hterm : ∀ B : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 9),
      (∏ br : Fin (3 ^ L), cssLogicalPhase (concatShorCode (lv + 1)) z (eFrame B br)) =
        ∑ α : Fin (3 ^ L) → Qubits (Fin (9 ^ lv)),
          (∏ br : Fin (3 ^ L), cssLogicalPhase (concatShorCode lv) z (α br)) *
            ∏ bp : Fin (3 ^ L) × Fin (9 ^ lv), shor9CodeKet (α bp.1 bp.2) (B bp) := by
    intro B
    have hpt : ∀ br : Fin (3 ^ L),
        cssLogicalPhase (concatShorCode (lv + 1)) z (eFrame B br) =
          ∑ α_br : Qubits (Fin (9 ^ lv)),
            cssLogicalPhase (concatShorCode lv) z α_br *
              ∏ p : Fin (9 ^ lv), shor9CodeKet (α_br p) (B (br, p)) := by
      intro br
      dsimp [eFrame]
      rw [cssLogicalPhase_concatShorCode_succ_bottom]
      refine Finset.sum_congr rfl fun α_br _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [bottomShorSlice_assembleBottom]
    simp_rw [hpt]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.prod_mul_distrib, Fintype.prod_prod_type]
  simp_rw [hterm, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp_rw [mul_smul, ← Finset.smul_sum]
  congr 1
  have hshor_prod : ∀ B : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 9),
      (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv), shor9CodeKet (α bp.1 bp.2) (B bp)) =
        ∑ S : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 3),
          (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv),
            if S bp 0 + S bp 1 + S bp 2 = α bp.1 bp.2 then (2 : ℂ)⁻¹ else 0) *
            (if B = fun bp => shor9InnerRep (S bp) then 1 else 0) := by
    intro B
    simp_rw [shor9CodeKet_eq_sum_innerRep]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases heq : B = fun bp => shor9InnerRep (S bp)
    · subst heq
      simp [abnBasisKet]
    · simp only [heq, ↓reduceIte]
      have hex : ∃ bp₀, B bp₀ ≠ shor9InnerRep (S bp₀) := by
        by_contra hall; push Not at hall; exact heq (funext hall)
      rcases hex with ⟨bp₀, hne⟩
      exact Finset.prod_eq_zero (Finset.mem_univ bp₀) (by simp [abnBasisKet, hne])
  simp_rw [hshor_prod, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_eq_single (fun bp => shor9InnerRep (S bp))]
  · simp [eFrame, mkFrame9Bits]
  · intro B _ hne
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem enc_cnot_step1 (γ : Fin 2) (k : Fin 9) :
    (match ([(0, 3)] : List (Fin 9 × Fin 9)).find? (fun kp => decide (k = kp.2)) with
     | some kp => (if kp.1 = 0 then γ else 0) + (if k = 0 then γ else 0)
     | none => if k = 0 then γ else 0) =
    (if k = 0 ∨ k = 3 then γ else 0) := by
  fin_cases γ <;> fin_cases k <;> decide

private theorem enc_cnot_step2 (γ : Fin 2) (k : Fin 9) :
    (match ([(0, 6)] : List (Fin 9 × Fin 9)).find? (fun kp => decide (k = kp.2)) with
     | some kp => (if kp.1 = 0 ∨ kp.1 = 3 then γ else 0) + (if k = 0 ∨ k = 3 then γ else 0)
     | none => if k = 0 ∨ k = 3 then γ else 0) =
    (if k = 0 ∨ k = 3 ∨ k = 6 then γ else 0) := by
  fin_cases γ <;> fin_cases k <;> decide

private theorem enc_cnot_step4 (s : Qubits (Fin 3)) (k : Fin 9) :
    (match ([(0, 1), (3, 4), (6, 7)] : List (Fin 9 × Fin 9)).find?
        (fun kp => decide (k = kp.2)) with
     | some kp =>
         (if kp.1 = 0 then s 0 else if kp.1 = 3 then s 1 else if kp.1 = 6 then s 2 else 0) +
         (if k = 0 then s 0 else if k = 3 then s 1 else if k = 6 then s 2 else 0)
     | none =>
         if k = 0 then s 0 else if k = 3 then s 1 else if k = 6 then s 2 else 0) =
    (if k = 0 ∨ k = 1 then s 0
     else if k = 3 ∨ k = 4 then s 1
     else if k = 6 ∨ k = 7 then s 2
     else 0) := by
  rcases fin2_eq_zero_or_one (s 0) with h0 | h0 <;>
    rcases fin2_eq_zero_or_one (s 1) with h1 | h1 <;>
    rcases fin2_eq_zero_or_one (s 2) with h2 | h2 <;>
    fin_cases k <;> simp [h0, h1, h2]

private theorem enc_cnot_step5 (s : Qubits (Fin 3)) (k : Fin 9) :
    (match ([(0, 2), (3, 5), (6, 8)] : List (Fin 9 × Fin 9)).find?
        (fun kp => decide (k = kp.2)) with
     | some kp =>
         (if kp.1 = 0 ∨ kp.1 = 1 then s 0
          else if kp.1 = 3 ∨ kp.1 = 4 then s 1
          else if kp.1 = 6 ∨ kp.1 = 7 then s 2 else 0) +
         (if k = 0 ∨ k = 1 then s 0
          else if k = 3 ∨ k = 4 then s 1
          else if k = 6 ∨ k = 7 then s 2 else 0)
     | none =>
         if k = 0 ∨ k = 1 then s 0
         else if k = 3 ∨ k = 4 then s 1
         else if k = 6 ∨ k = 7 then s 2 else 0) =
    shor9InnerRep s k := by
  rcases fin2_eq_zero_or_one (s 0) with h0 | h0 <;>
    rcases fin2_eq_zero_or_one (s 1) with h1 | h1 <;>
    rcases fin2_eq_zero_or_one (s 2) with h2 | h2 <;>
    fin_cases k <;> simp [shor9InnerRep, h0, h1, h2]

private theorem dec_maj3_inner_noiseless (s : Qubits (Fin 3)) :
    applyMaj3Triples ([(0, 1, 2), (3, 4, 5), (6, 7, 8)] : List (Fin 9 × Fin 9 × Fin 9))
      (shor9InnerRep s) =
    (fun k : Fin 9 => if k = 0 then s 0 else if k = 3 then s 1 else if k = 6 then s 2 else 0) := by
  funext k
  rcases fin2_eq_zero_or_one (s 0) with h0 | h0 <;>
    rcases fin2_eq_zero_or_one (s 1) with h1 | h1 <;>
    rcases fin2_eq_zero_or_one (s 2) with h2 | h2 <;>
    fin_cases k <;> simp [applyMaj3Triples, shor9InnerRep, maj3, h0, h1, h2]

private theorem dec_maj3_outer_noiseless (γ : Fin 2) :
    applyMaj3Triples ([(0, 3, 6)] : List (Fin 9 × Fin 9 × Fin 9))
      (fun k : Fin 9 => if k = 0 then γ else if k = 3 then γ else if k = 6 then γ else 0) =
    (fun k : Fin 9 => if k = 0 then γ else 0) := by
  funext k
  fin_cases γ <;> fin_cases k <;> simp [applyMaj3Triples, maj3]

private theorem mulVec_smul_vec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (c : ℂ) (v : ι → ℂ) :
    M *ᵥ (c • v) = c • (M *ᵥ v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_left_comm (M i _),
    ← Finset.mul_sum]

private theorem mulVec_finset_sum {ι α : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (s : Finset α) (f : α → (ι → ℂ)) :
    M *ᵥ (∑ a ∈ s, f a) = ∑ a ∈ s, M *ᵥ f a := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private theorem enc_step0_frame {L lv r : ℕ}
    (hprev : lv + (r + 1) = L) (hlv : lv + 1 + r = L)
    (α : Fin (3 ^ L) → Qubits (Fin (9 ^ lv)))
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    abnLayerUnitary (shorEncLevelLayer hlv 0) *ᵥ abnBasisKet (mkStrideDataWitBits hprev α w) =
      ∑ γ : (Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 2,
        (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv), pmQubit (α bp.1 bp.2) (γ bp)) •
          abnBasisKet (mkFrame9Bits hlv (fun bp k => if k = 0 then γ bp else 0) w) := by
  rw [mkStrideDataWitBits_prev_eq_mkFrame9Bits hprev hlv, ← prodQubitVec_mkFrame9ProdVec_qubitKet]
  change abnLayerUnitary (shorFrameHadamardLayer hlv [0]) *ᵥ _ = _
  rw [abnLayerUnitary_shorFrameHadamardLayer_mulVec hlv (by decide)]
  have hfun : (fun (bp : Fin (3 ^ L) × Fin (9 ^ lv)) (k : Fin 9) =>
      if k ∈ ([0] : List (Fin 9)) then
        hadamard1Q *ᵥ qubitKet (if k = 0 then α bp.1 bp.2 else 0)
      else qubitKet (if k = 0 then α bp.1 bp.2 else 0)) =
    (fun bp k => if k = 0 then pmQubit (α bp.1 bp.2) else qubitKet 0) := by
    funext bp k
    by_cases hk : k = 0
    · subst hk; simp [hadamard1Q_mulVec_qubitKet]
    · simp [hk]
  rw [hfun, prodQubitVec_mkFrame9ProdVec_wire0_eq_sum]

private theorem enc_steps1to5_frame {L lv r : ℕ} (hlv : lv + 1 + r = L)
    (γ : (Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 2)
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    abnLayerUnitary (shorEncLevelLayer hlv 5) *ᵥ
      (abnLayerUnitary (shorEncLevelLayer hlv 4) *ᵥ
        (abnLayerUnitary (shorEncLevelLayer hlv 3) *ᵥ
          (abnLayerUnitary (shorEncLevelLayer hlv 2) *ᵥ
            (abnLayerUnitary (shorEncLevelLayer hlv 1) *ᵥ
              abnBasisKet (mkFrame9Bits hlv (fun bp k => if k = 0 then γ bp else 0) w))))) =
    ∑ S : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 3),
      (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv),
        pmQubit (γ bp) (S bp 0) * pmQubit (γ bp) (S bp 1) * pmQubit (γ bp) (S bp 2)) •
        abnBasisKet (mkFrame9Bits hlv (fun bp => shor9InnerRep (S bp)) w) := by
  have h1 : abnLayerUnitary (shorEncLevelLayer hlv 1) *ᵥ
      abnBasisKet (mkFrame9Bits hlv (fun bp k => if k = 0 then γ bp else 0) w) =
      abnBasisKet (mkFrame9Bits hlv (fun bp k => if k = 0 ∨ k = 3 then γ bp else 0) w) := by
    change abnLayerUnitary (shorFrameCnotLayer hlv [(0, 3)] (by decide)) *ᵥ _ = _
    rw [abnLayerUnitary_shorFrameCnotLayer_mulVec hlv (by decide) (by decide)]
    congr 2; funext bp k; exact enc_cnot_step1 (γ bp) k
  have h2 : abnLayerUnitary (shorEncLevelLayer hlv 2) *ᵥ
      abnBasisKet (mkFrame9Bits hlv (fun bp k => if k = 0 ∨ k = 3 then γ bp else 0) w) =
      abnBasisKet (mkFrame9Bits hlv (fun bp k => if k = 0 ∨ k = 3 ∨ k = 6 then γ bp else 0) w) := by
    change abnLayerUnitary (shorFrameCnotLayer hlv [(0, 6)] (by decide)) *ᵥ _ = _
    rw [abnLayerUnitary_shorFrameCnotLayer_mulVec hlv (by decide) (by decide)]
    congr 2; funext bp k; exact enc_cnot_step2 (γ bp) k
  have h3 : abnLayerUnitary (shorEncLevelLayer hlv 3) *ᵥ
      abnBasisKet (mkFrame9Bits hlv (fun bp k => if k = 0 ∨ k = 3 ∨ k = 6 then γ bp else 0) w) =
      ∑ S : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 3),
        (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv),
          pmQubit (γ bp) (S bp 0) * pmQubit (γ bp) (S bp 1) * pmQubit (γ bp) (S bp 2)) •
          abnBasisKet (mkFrame9Bits hlv
            (fun bp k =>
              if k = 0 then S bp 0 else if k = 3 then S bp 1 else if k = 6 then S bp 2 else 0)
            w) := by
    rw [← prodQubitVec_mkFrame9ProdVec_qubitKet]
    change abnLayerUnitary (shorFrameHadamardLayer hlv [0, 3, 6]) *ᵥ _ = _
    rw [abnLayerUnitary_shorFrameHadamardLayer_mulVec hlv (by decide)]
    have hf3 : (fun (bp : Fin (3 ^ L) × Fin (9 ^ lv)) (k : Fin 9) =>
        if k ∈ ([0, 3, 6] : List (Fin 9)) then
          hadamard1Q *ᵥ qubitKet (if k = 0 ∨ k = 3 ∨ k = 6 then γ bp else 0)
        else qubitKet (if k = 0 ∨ k = 3 ∨ k = 6 then γ bp else 0)) =
      (fun bp k =>
        if k = 0 then pmQubit (γ bp)
        else if k = 3 then pmQubit (γ bp)
        else if k = 6 then pmQubit (γ bp)
        else qubitKet 0) := by
      funext bp k
      by_cases h0 : k = 0
      · subst h0; simp [hadamard1Q_mulVec_qubitKet]
      · by_cases h3 : k = 3
        · subst h3; simp [hadamard1Q_mulVec_qubitKet]
        · by_cases h6 : k = 6
          · subst h6; simp [hadamard1Q_mulVec_qubitKet]
          · have hnot : k ∉ ([0, 3, 6] : List (Fin 9)) := by simp [h0, h3, h6]
            simp [h0, h3, h6, hnot]
    rw [hf3]
    exact prodQubitVec_mkFrame9ProdVec_wires036_eq_sum hlv (fun bp _ => pmQubit (γ bp)) w
  rw [h1, h2, h3]
  simp only [mulVec_finset_sum, mulVec_smul_vec]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  have h4 : abnLayerUnitary (shorEncLevelLayer hlv 4) *ᵥ abnBasisKet (mkFrame9Bits hlv
        (fun bp k =>
          if k = 0 then S bp 0 else if k = 3 then S bp 1 else if k = 6 then S bp 2 else 0) w) =
      abnBasisKet (mkFrame9Bits hlv
        (fun bp k =>
          if k = 0 ∨ k = 1 then S bp 0
          else if k = 3 ∨ k = 4 then S bp 1
          else if k = 6 ∨ k = 7 then S bp 2 else 0) w) := by
    change abnLayerUnitary (shorFrameCnotLayer hlv [(0, 1), (3, 4), (6, 7)] (by decide)) *ᵥ _ = _
    rw [abnLayerUnitary_shorFrameCnotLayer_mulVec hlv (by decide) (by decide)]
    congr 2; funext bp k; exact enc_cnot_step4 (S bp) k
  rw [h4]
  change abnLayerUnitary (shorFrameCnotLayer hlv [(0, 2), (3, 5), (6, 8)] (by decide)) *ᵥ _ = _
  rw [abnLayerUnitary_shorFrameCnotLayer_mulVec hlv (by decide) (by decide)]
  congr 2; funext bp k; exact enc_cnot_step5 (S bp) k

/-- `6`-step `shorEncLevelLayer hlv` forward encoding on a single frame basis ket
`abnBasisKet (mkStrideDataWitBits hprev α w)`. -/
theorem shorEncLevel_mulVec_frame {L lv r : ℕ}
    (hprev : lv + (r + 1) = L) (hlv : lv + 1 + r = L)
    (α : Fin (3 ^ L) → Qubits (Fin (9 ^ lv)))
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    abnLayerUnitary (shorEncLevelLayer hlv 5) *ᵥ
      (abnLayerUnitary (shorEncLevelLayer hlv 4) *ᵥ
        (abnLayerUnitary (shorEncLevelLayer hlv 3) *ᵥ
          (abnLayerUnitary (shorEncLevelLayer hlv 2) *ᵥ
            (abnLayerUnitary (shorEncLevelLayer hlv 1) *ᵥ
              (abnLayerUnitary (shorEncLevelLayer hlv 0) *ᵥ
                abnBasisKet (mkStrideDataWitBits hprev α w)))))) =
    localFrameEncodedVec hlv α w := by
  rw [enc_step0_frame hprev hlv α w]
  simp only [mulVec_finset_sum, mulVec_smul_vec]
  simp_rw [enc_steps1to5_frame hlv _ w, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  unfold localFrameEncodedVec
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (bp : Fin (3 ^ L) × Fin (9 ^ lv)) (g : Fin 2) =>
    pmQubit (α bp.1 bp.2) g * (pmQubit g (S bp 0) * pmQubit g (S bp 1) * pmQubit g (S bp 2)))]
  refine Finset.prod_congr rfl fun bp _ => ?_
  have hpt : ∀ g : Fin 2,
      pmQubit (α bp.1 bp.2) g *
        (pmQubit g (S bp 0) * pmQubit g (S bp 1) * pmQubit g (S bp 2)) =
      (((Real.sqrt 2 : ℂ))⁻¹ * (if α bp.1 bp.2 = 0 then 1 else if g = 0 then 1 else -1)) *
        (pmQubit g (S bp 0) * pmQubit g (S bp 1) * pmQubit g (S bp 2)) := by
    intro g; rw [← pmQubit_apply]
  simp_rw [hpt]
  exact pmQubit_three_sum (α bp.1 bp.2) (S bp)

/-- Full `6`-layer `shorEncLevelLayer hlv` transition on `localStridePhaseState`. -/
theorem shorEncLevel_mulVec_localStridePhaseState {L lv r : ℕ}
    (hprev : lv + (r + 1) = L) (hlv : lv + 1 + r = L)
    (z : Fin 2) (w : Qubits (Fin (ftConcatCodeLen L))) :
    abnLayerUnitary (shorEncLevelLayer hlv 5) *ᵥ
      (abnLayerUnitary (shorEncLevelLayer hlv 4) *ᵥ
        (abnLayerUnitary (shorEncLevelLayer hlv 3) *ᵥ
          (abnLayerUnitary (shorEncLevelLayer hlv 2) *ᵥ
            (abnLayerUnitary (shorEncLevelLayer hlv 1) *ᵥ
              (abnLayerUnitary (shorEncLevelLayer hlv 0) *ᵥ
                localStridePhaseState hprev z w))))) =
    localStridePhaseState hlv z w := by
  rw [localStridePhaseState_succ_eq_sum_frames hlv z w]
  unfold localStridePhaseState
  simp only [mulVec_finset_sum, mulVec_smul_vec]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  exact shorEncLevel_mulVec_frame hprev hlv α w

/-- `16`-step `shorDecLevelLayer hlv` coherent decoding on `localFrameEncodedVec hlv α w`. -/
theorem shorDecLevel_mulVec_frame {L lv r : ℕ}
    (hprev : lv + (r + 1) = L) (hlv : lv + 1 + r = L)
    (α : Fin (3 ^ L) → Qubits (Fin (9 ^ lv)))
    (w : Qubits (Fin (ftConcatCodeLen L))) :
    abnLayerUnitary (shorDecLevelLayer hlv 15) *ᵥ
      (abnLayerUnitary (shorDecLevelLayer hlv 14) *ᵥ
        (abnLayerUnitary (shorDecLevelLayer hlv 13) *ᵥ
          (abnLayerUnitary (shorDecLevelLayer hlv 12) *ᵥ
            (abnLayerUnitary (shorDecLevelLayer hlv 11) *ᵥ
              (abnLayerUnitary (shorDecLevelLayer hlv 10) *ᵥ
                (abnLayerUnitary (shorDecLevelLayer hlv 9) *ᵥ
                  (abnLayerUnitary (shorDecLevelLayer hlv 8) *ᵥ
                    (abnLayerUnitary (shorDecLevelLayer hlv 7) *ᵥ
                      (abnLayerUnitary (shorDecLevelLayer hlv 6) *ᵥ
                        (abnLayerUnitary (shorDecLevelLayer hlv 5) *ᵥ
                          (abnLayerUnitary (shorDecLevelLayer hlv 4) *ᵥ
                            (abnLayerUnitary (shorDecLevelLayer hlv 3) *ᵥ
                              (abnLayerUnitary (shorDecLevelLayer hlv 2) *ᵥ
                                (abnLayerUnitary (shorDecLevelLayer hlv 1) *ᵥ
                                  (abnLayerUnitary (shorDecLevelLayer hlv 0) *ᵥ
                                    localFrameEncodedVec hlv α w))))))))))))))) =
    abnBasisKet (mkStrideDataWitBits hprev α w) := by
  let T_in := shorFrameTriples hlv ([(0, 1, 2), (3, 4, 5), (6, 7, 8)] : List (Fin 9 × Fin 9 × Fin 9))
  let T_out := shorFrameTriples hlv ([(0, 3, 6)] : List (Fin 9 × Fin 9 × Fin 9))
  have hT_in : DisjointWireTriples T_in := disjointWireTriples_shorFrameTriples hlv (by decide)
  have hT_out : DisjointWireTriples T_out := disjointWireTriples_shorFrameTriples hlv (by decide)
  have h06_ket : ∀ S : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 3),
      abnLayerUnitary (shorDecLevelLayer hlv 6) *ᵥ
        (abnLayerUnitary (shorDecLevelLayer hlv 5) *ᵥ
          (abnLayerUnitary (shorDecLevelLayer hlv 4) *ᵥ
            (abnLayerUnitary (shorDecLevelLayer hlv 3) *ᵥ
              (abnLayerUnitary (shorDecLevelLayer hlv 2) *ᵥ
                (abnLayerUnitary (shorDecLevelLayer hlv 1) *ᵥ
                  (abnLayerUnitary (shorDecLevelLayer hlv 0) *ᵥ
                    abnBasisKet (mkFrame9Bits hlv (fun bp => shor9InnerRep (S bp)) w))))))) =
      abnBasisKet (mkFrame9Bits hlv
        (fun bp k =>
          if k = 0 then S bp 0 else if k = 3 then S bp 1 else if k = 6 then S bp 2 else 0) w) := by
    intro S
    have h0 : shorDecLevelLayer hlv 0 = maj3StepLayer (ftConcatM L) 0 T_in hT_in := rfl
    have h1 : shorDecLevelLayer hlv 1 = maj3StepLayer (ftConcatM L) 1 T_in hT_in := rfl
    have h2 : shorDecLevelLayer hlv 2 = maj3StepLayer (ftConcatM L) 2 T_in hT_in := rfl
    have h3 : shorDecLevelLayer hlv 3 = maj3StepLayer (ftConcatM L) 3 T_in hT_in := rfl
    have h4 : shorDecLevelLayer hlv 4 = maj3StepLayer (ftConcatM L) 4 T_in hT_in := rfl
    have h5 : shorDecLevelLayer hlv 5 = maj3StepLayer (ftConcatM L) 5 T_in hT_in := rfl
    have h6 : shorDecLevelLayer hlv 6 = maj3StepLayer (ftConcatM L) 6 T_in hT_in := rfl
    rw [h0, h1, h2, h3, h4, h5, h6, seven_step_maj3_mulVec_abnBasisKet T_in hT_in,
      applyMaj3Triples_shorFrameTriples hlv (by unfold DisjointWireTriples; decide)]
    simp_rw [dec_maj3_inner_noiseless]
  have h07_frame :
      abnLayerUnitary (shorDecLevelLayer hlv 7) *ᵥ
        (abnLayerUnitary (shorDecLevelLayer hlv 6) *ᵥ
          (abnLayerUnitary (shorDecLevelLayer hlv 5) *ᵥ
            (abnLayerUnitary (shorDecLevelLayer hlv 4) *ᵥ
              (abnLayerUnitary (shorDecLevelLayer hlv 3) *ᵥ
                (abnLayerUnitary (shorDecLevelLayer hlv 2) *ᵥ
                  (abnLayerUnitary (shorDecLevelLayer hlv 1) *ᵥ
                    (abnLayerUnitary (shorDecLevelLayer hlv 0) *ᵥ
                      localFrameEncodedVec hlv α w))))))) =
      ∑ γ : (Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 2,
        (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv), pmQubit (α bp.1 bp.2) (γ bp)) •
          abnBasisKet (mkFrame9Bits hlv
            (fun bp k => if k = 0 then γ bp else if k = 3 then γ bp else if k = 6 then γ bp else 0)
            w) := by
    unfold localFrameEncodedVec
    simp only [mulVec_finset_sum, mulVec_smul_vec]
    simp_rw [h06_ket]
    have h7_ket : ∀ S : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 3),
        abnLayerUnitary (shorDecLevelLayer hlv 7) *ᵥ abnBasisKet (mkFrame9Bits hlv
          (fun bp k =>
            if k = 0 then S bp 0 else if k = 3 then S bp 1 else if k = 6 then S bp 2 else 0) w) =
        ∑ C : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 3),
          (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv),
            pmQubit (S bp 0) (C bp 0) * pmQubit (S bp 1) (C bp 1) * pmQubit (S bp 2) (C bp 2)) •
            abnBasisKet (mkFrame9Bits hlv
              (fun bp k =>
                if k = 0 then C bp 0 else if k = 3 then C bp 1 else if k = 6 then C bp 2 else 0)
              w) := by
      intro S
      have h7 : shorDecLevelLayer hlv 7 = shorFrameHadamardLayer hlv [0, 3, 6] := rfl
      rw [h7, ← prodQubitVec_mkFrame9ProdVec_qubitKet,
        abnLayerUnitary_shorFrameHadamardLayer_mulVec hlv (by decide)]
      have hf : (fun (bp : Fin (3 ^ L) × Fin (9 ^ lv)) (k : Fin 9) =>
          if k ∈ ([0, 3, 6] : List (Fin 9)) then
            hadamard1Q *ᵥ qubitKet
              (if k = 0 then S bp 0 else if k = 3 then S bp 1 else if k = 6 then S bp 2 else 0)
          else qubitKet
              (if k = 0 then S bp 0 else if k = 3 then S bp 1 else if k = 6 then S bp 2 else 0)) =
        (fun bp k =>
          if k = 0 then pmQubit (S bp 0)
          else if k = 3 then pmQubit (S bp 1)
          else if k = 6 then pmQubit (S bp 2)
          else qubitKet 0) := by
        funext bp k
        by_cases h0 : k = 0
        · subst h0; simp [hadamard1Q_mulVec_qubitKet]
        · by_cases h3 : k = 3
          · subst h3; simp [hadamard1Q_mulVec_qubitKet]
          · by_cases h6 : k = 6
            · subst h6; simp [hadamard1Q_mulVec_qubitKet]
            · have hnot : k ∉ ([0, 3, 6] : List (Fin 9)) := by simp [h0, h3, h6]
              simp [h0, h3, h6, hnot]
      rw [hf]
      have hH := prodQubitVec_mkFrame9ProdVec_wires036_eq_sum hlv
        (fun bp a =>
          if a = 0 then pmQubit (S bp 0) else if a = 1 then pmQubit (S bp 1) else pmQubit (S bp 2))
        w
      have h01 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [↓reduceIte, h01, h20, h21] at hH
      exact hH
    simp_rw [h7_ket, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hC_eval : ∀ C : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 3),
        (∑ S : (Fin (3 ^ L) × Fin (9 ^ lv)) → Qubits (Fin 3),
          (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv),
            if S bp 0 + S bp 1 + S bp 2 = α bp.1 bp.2 then (2 : ℂ)⁻¹ else 0) *
          (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv),
            pmQubit (S bp 0) (C bp 0) * pmQubit (S bp 1) (C bp 1) * pmQubit (S bp 2) (C bp 2))) =
        ∑ γ : (Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 2,
          (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv), pmQubit (α bp.1 bp.2) (γ bp)) *
            (if C = fun bp _ => γ bp then 1 else 0) := by
      intro C
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (bp : Fin (3 ^ L) × Fin (9 ^ lv)) (s : Qubits (Fin 3)) =>
        (if s 0 + s 1 + s 2 = α bp.1 bp.2 then (2 : ℂ)⁻¹ else 0) *
          (pmQubit (s 0) (C bp 0) * pmQubit (s 1) (C bp 1) * pmQubit (s 2) (C bp 2)))]
      have hdual : ∀ bp : Fin (3 ^ L) × Fin (9 ^ lv),
          (∑ s : Qubits (Fin 3),
            (if s 0 + s 1 + s 2 = α bp.1 bp.2 then (2 : ℂ)⁻¹ else 0) *
              (pmQubit (s 0) (C bp 0) * pmQubit (s 1) (C bp 1) * pmQubit (s 2) (C bp 2))) =
          ∑ γ_bp : Fin 2,
            pmQubit (α bp.1 bp.2) γ_bp * (if ∀ a : Fin 3, C bp a = γ_bp then 1 else 0) := by
        intro bp
        have hd := dual_pmQubit_three_sum (α bp.1 bp.2) 0 (C bp)
        simpa [mod2Dot] using hd
      simp_rw [hdual]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      by_cases heq : C = fun bp _ => γ bp
      · subst heq; simp
      · simp only [heq, ↓reduceIte]
        have hex : ∃ (bp₀ : Fin (3 ^ L) × Fin (9 ^ lv)) (a₀ : Fin 3), C bp₀ a₀ ≠ γ bp₀ := by
          by_contra hall; push Not at hall
          exact heq (funext fun bp => funext fun a => hall bp a)
        rcases hex with ⟨bp₀, a₀, hne⟩
        refine Finset.prod_eq_zero (Finset.mem_univ bp₀) ?_
        have hnot : ¬ (∀ a : Fin 3, C bp₀ a = γ bp₀) := fun hall => hne (hall a₀)
        simp [hnot]
    simp_rw [← Finset.sum_smul, hC_eval, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_eq_single (fun bp (_ : Fin 3) => γ bp)]
    · simp
    · intro C _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h07_frame]
  have h8_14 : ∀ γ : (Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 2,
      abnLayerUnitary (shorDecLevelLayer hlv 14) *ᵥ
        (abnLayerUnitary (shorDecLevelLayer hlv 13) *ᵥ
          (abnLayerUnitary (shorDecLevelLayer hlv 12) *ᵥ
            (abnLayerUnitary (shorDecLevelLayer hlv 11) *ᵥ
              (abnLayerUnitary (shorDecLevelLayer hlv 10) *ᵥ
                (abnLayerUnitary (shorDecLevelLayer hlv 9) *ᵥ
                  (abnLayerUnitary (shorDecLevelLayer hlv 8) *ᵥ
                    abnBasisKet (mkFrame9Bits hlv
                      (fun bp k =>
                        if k = 0 then γ bp else if k = 3 then γ bp else if k = 6 then γ bp else 0)
                      w))))))) =
      abnBasisKet (mkFrame9Bits hlv (fun bp k => if k = 0 then γ bp else 0) w) := by
    intro γ
    have h8 : shorDecLevelLayer hlv 8 = maj3StepLayer (ftConcatM L) 0 T_out hT_out := rfl
    have h9 : shorDecLevelLayer hlv 9 = maj3StepLayer (ftConcatM L) 1 T_out hT_out := rfl
    have h10 : shorDecLevelLayer hlv 10 = maj3StepLayer (ftConcatM L) 2 T_out hT_out := rfl
    have h11 : shorDecLevelLayer hlv 11 = maj3StepLayer (ftConcatM L) 3 T_out hT_out := rfl
    have h12 : shorDecLevelLayer hlv 12 = maj3StepLayer (ftConcatM L) 4 T_out hT_out := rfl
    have h13 : shorDecLevelLayer hlv 13 = maj3StepLayer (ftConcatM L) 5 T_out hT_out := rfl
    have h14 : shorDecLevelLayer hlv 14 = maj3StepLayer (ftConcatM L) 6 T_out hT_out := rfl
    rw [h8, h9, h10, h11, h12, h13, h14, seven_step_maj3_mulVec_abnBasisKet T_out hT_out,
      applyMaj3Triples_shorFrameTriples hlv (by unfold DisjointWireTriples; decide)]
    simp_rw [dec_maj3_outer_noiseless]
  have hpush14 :
      abnLayerUnitary (shorDecLevelLayer hlv 14) *ᵥ
        (abnLayerUnitary (shorDecLevelLayer hlv 13) *ᵥ
          (abnLayerUnitary (shorDecLevelLayer hlv 12) *ᵥ
            (abnLayerUnitary (shorDecLevelLayer hlv 11) *ᵥ
              (abnLayerUnitary (shorDecLevelLayer hlv 10) *ᵥ
                (abnLayerUnitary (shorDecLevelLayer hlv 9) *ᵥ
                  (abnLayerUnitary (shorDecLevelLayer hlv 8) *ᵥ
                    (∑ γ : (Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 2,
                      (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv), pmQubit (α bp.1 bp.2) (γ bp)) •
                        abnBasisKet (mkFrame9Bits hlv
                          (fun bp k =>
                            if k = 0 then γ bp else if k = 3 then γ bp else if k = 6 then γ bp else 0)
                          w)))))))) =
      ∑ γ : (Fin (3 ^ L) × Fin (9 ^ lv)) → Fin 2,
        (∏ bp : Fin (3 ^ L) × Fin (9 ^ lv), pmQubit (α bp.1 bp.2) (γ bp)) •
          abnBasisKet (mkFrame9Bits hlv (fun bp k => if k = 0 then γ bp else 0) w) := by
    simp only [mulVec_finset_sum, mulVec_smul_vec]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [h8_14 γ]
  have h15 : shorDecLevelLayer hlv 15 = shorFrameHadamardLayer hlv [0] := rfl
  rw [hpush14, ← prodQubitVec_mkFrame9ProdVec_wire0_eq_sum, h15,
    abnLayerUnitary_shorFrameHadamardLayer_mulVec hlv (by decide)]
  have hf15 : (fun (bp : Fin (3 ^ L) × Fin (9 ^ lv)) (k : Fin 9) =>
      if k ∈ ([0] : List (Fin 9)) then
        hadamard1Q *ᵥ (if k = 0 then pmQubit (α bp.1 bp.2) else qubitKet 0)
      else (if k = 0 then pmQubit (α bp.1 bp.2) else qubitKet 0)) =
    (fun bp k => qubitKet (if k = 0 then α bp.1 bp.2 else 0)) := by
    funext bp k
    by_cases hk : k = 0
    · subst hk; simp [hadamard1Q_mulVec_pmQubit]
    · simp [hk]
  rw [hf15, prodQubitVec_mkFrame9ProdVec_qubitKet, ← mkStrideDataWitBits_prev_eq_mkFrame9Bits hprev]

/-- Full `16`-layer `shorDecLevelLayer hlv` coherent decoding transition on `localStridePhaseState`. -/
theorem shorDecLevel_mulVec_localStridePhaseState {L lv r : ℕ}
    (hprev : lv + (r + 1) = L) (hlv : lv + 1 + r = L)
    (z : Fin 2) (w : Qubits (Fin (ftConcatCodeLen L))) :
    abnLayerUnitary (shorDecLevelLayer hlv 15) *ᵥ
      (abnLayerUnitary (shorDecLevelLayer hlv 14) *ᵥ
        (abnLayerUnitary (shorDecLevelLayer hlv 13) *ᵥ
          (abnLayerUnitary (shorDecLevelLayer hlv 12) *ᵥ
            (abnLayerUnitary (shorDecLevelLayer hlv 11) *ᵥ
              (abnLayerUnitary (shorDecLevelLayer hlv 10) *ᵥ
                (abnLayerUnitary (shorDecLevelLayer hlv 9) *ᵥ
                  (abnLayerUnitary (shorDecLevelLayer hlv 8) *ᵥ
                    (abnLayerUnitary (shorDecLevelLayer hlv 7) *ᵥ
                      (abnLayerUnitary (shorDecLevelLayer hlv 6) *ᵥ
                        (abnLayerUnitary (shorDecLevelLayer hlv 5) *ᵥ
                          (abnLayerUnitary (shorDecLevelLayer hlv 4) *ᵥ
                            (abnLayerUnitary (shorDecLevelLayer hlv 3) *ᵥ
                              (abnLayerUnitary (shorDecLevelLayer hlv 2) *ᵥ
                                (abnLayerUnitary (shorDecLevelLayer hlv 1) *ᵥ
                                  (abnLayerUnitary (shorDecLevelLayer hlv 0) *ᵥ
                                    localStridePhaseState hlv z w))))))))))))))) =
    localStridePhaseState hprev z w := by
  rw [localStridePhaseState_succ_eq_sum_frames hlv z w]
  unfold localStridePhaseState
  simp only [mulVec_finset_sum, mulVec_smul_vec]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  exact shorDecLevel_mulVec_frame hprev hlv α w

end

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
