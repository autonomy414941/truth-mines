module

public import TruthMines.Results.FaultTolerantVerifierBarrier.ConcatNoiselessEvolution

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

namespace TruthMines.Results.FaultTolerantVerifierBarrier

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

end

end TruthMines.Results.FaultTolerantVerifierBarrier
