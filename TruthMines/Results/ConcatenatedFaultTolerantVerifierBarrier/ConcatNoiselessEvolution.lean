module

public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.ConcatBlockCircuit

/-!
# Exact Noiseless Forward Encoding, Magic-Witness Coupling, and Coherent `MAJ_3` Decoding

Proves the exact noiseless unitary evolution of `ftConcatVerifierLayersL` across all `8` stages:
1. Disjoint Hadamard-gate action on `prodQubitVec`, `pmQubit` calculus, and the `3`-bit Fourier
   factorization of `shor9CSSCode` logical states (`shor9CodeKet`);
2. Bottom-up concatenation factorization of `concatShorCode (lv + 1)` logical states
   (`cssLogicalPhase_concatShorCode_succ_bottom`);
3. Exact involution cancellation `abnLayerUnitary (magicWitnessCouplingLayer L) ^ 2 = 1` on `NO`
   across arbitrary entangled states, and non-Clifford magic eigenstate discrimination
   (`magicEigenVec 0` vs `magicEigenVec 1`) on `YES`;
4. Single-block `6`-layer `shorEncLevelLayer` encoding and `16`-layer `shorDecLevelLayer` coherent
   decoding across `L` concatenation levels, plus `concatRepCopyLayer` and `maj3TreeLayer`; and
5. Global `2^D`-wire `tileConcatBlocks` tensor-product lifting establishing the Clause-1 prefix
   preparation and suffix decoding specifications of `Statement.lean`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-! ## 1. `pmQubit`, Disjoint Hadamard Layer Action, and `shor9CSSCode` Amplitude Identity -/

/-- Dual-basis single-qubit ket `|+⟩` (`b = 0`) and `|-⟩` (`b = 1`). -/
def pmQubit (b : Fin 2) : Fin 2 → ℂ :=
  hadamard1Q *ᵥ qubitKet b

theorem pmQubit_apply (b x : Fin 2) :
    pmQubit b x =
      ((Real.sqrt 2 : ℂ))⁻¹ * (if b = 0 then 1 else if x = 0 then 1 else -1) := by
  unfold pmQubit
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases b <;> fin_cases x <;> simp [hadamard1Q, qubitKet]

theorem hadamard1Q_mul_self : hadamard1Q * hadamard1Q = 1 := by
  have h2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * 2 = 1 := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = (1 : ℝ) := by
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hne]; linarith
    simpa using congrArg (fun r : ℝ => (r : ℂ)) hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard1Q, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h2
  · linear_combination h2

@[simp] theorem hadamard1Q_mulVec_qubitKet (b : Fin 2) :
    hadamard1Q *ᵥ qubitKet b = pmQubit b := rfl

@[simp] theorem hadamard1Q_mulVec_pmQubit (b : Fin 2) :
    hadamard1Q *ᵥ pmQubit b = qubitKet b := by
  unfold pmQubit
  rw [Matrix.mulVec_mulVec, hadamard1Q_mul_self, Matrix.one_mulVec]

/-- Exact action of a `gateHadamardLeft` (`H ⊗ I`) two-qubit gate on any product state
`prodQubitVec v`. -/
theorem abnGateUnitary_gateHadamardLeft_mulVec_prodQubitVec {m : ℕ}
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) (v : Fin m → (Fin 2 → ℂ)) :
    abnGateUnitary ({ j₁ := j₁, j₂ := j₂, hne := hne, U := gateHadamardLeft }) *ᵥ
        prodQubitVec v =
      prodQubitVec (Function.update v j₁ (hadamard1Q *ᵥ v j₁)) := by
  funext x
  rw [Matrix.mulVec, dotProduct]
  let pairSet : Finset (ABNOut m) :=
    Finset.univ.image (fun ab : Fin 2 × Fin 2 => setOnPair j₁ j₂ x ab)
  have hsub :
      (∑ y : ABNOut m,
        abnGateUnitary ({ j₁ := j₁, j₂ := j₂, hne := hne, U := gateHadamardLeft }) x y *
          prodQubitVec v y) =
      ∑ y ∈ pairSet,
        abnGateUnitary ({ j₁ := j₁, j₂ := j₂, hne := hne, U := gateHadamardLeft }) x y *
          prodQubitVec v y := by
    symm
    refine Finset.sum_subset (Finset.subset_univ pairSet) fun y _ hy => ?_
    have hnot : ¬ (∀ w : Fin m, w ≠ j₁ → w ≠ j₂ → x w = y w) := by
      intro hall
      apply hy
      simp only [pairSet, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨(y j₁, y j₂), ?_⟩
      funext w
      unfold setOnPair
      by_cases h1 : w = j₁
      · subst h1; simp
      · by_cases h2 : w = j₂
        · subst h2; simp [h1]
        · simp [h1, h2, hall w h1 h2]
    unfold abnGateUnitary
    simp [hnot]
  have hinj : Function.Injective (fun ab : Fin 2 × Fin 2 => setOnPair j₁ j₂ x ab) := by
    intro ⟨a₁, a₂⟩ ⟨c₁, c₂⟩ heq
    have h1 := congrFun heq j₁
    have h2 := congrFun heq j₂
    simp only [setOnPair, ↓reduceIte, hne.symm] at h1 h2
    exact Prod.ext h1 h2
  rw [hsub, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  let restSet : Finset (Fin m) := (Finset.univ.erase j₁).erase j₂
  have hprod_split : ∀ u : Fin m → (Fin 2 → ℂ), ∀ z : ABNOut m,
      (∏ w : Fin m, u w (z w)) =
        u j₁ (z j₁) * (u j₂ (z j₂) * ∏ w ∈ restSet, u w (z w)) := by
    intro u z
    have h1 := (Finset.mul_prod_erase Finset.univ (fun w => u w (z w))
      (Finset.mem_univ j₁)).symm
    have hj2_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ j₂⟩
    have h2 := (Finset.mul_prod_erase (Finset.univ.erase j₁) (fun w => u w (z w)) hj2_mem).symm
    rw [h1, h2]
  have hterm : ∀ ab : Fin 2 × Fin 2,
      abnGateUnitary ({ j₁ := j₁, j₂ := j₂, hne := hne, U := gateHadamardLeft }) x
          (setOnPair j₁ j₂ x ab) *
        prodQubitVec v (setOnPair j₁ j₂ x ab) =
      (gateHadamardLeft (x j₁, x j₂) ab * (v j₁ ab.1 * v j₂ ab.2)) *
        (∏ w ∈ restSet, v w (x w)) := by
    intro ⟨c₁, c₂⟩
    have hout : ∀ w : Fin m, w ≠ j₁ → w ≠ j₂ → x w = setOnPair j₁ j₂ x (c₁, c₂) w := by
      intro w h1 h2; simp [setOnPair, h1, h2]
    have hj1 : setOnPair j₁ j₂ x (c₁, c₂) j₁ = c₁ := by simp [setOnPair]
    have hj2 : setOnPair j₁ j₂ x (c₁, c₂) j₂ = c₂ := by simp [setOnPair, hne.symm]
    have hrest : (∏ w ∈ restSet, v w (setOnPair j₁ j₂ x (c₁, c₂) w)) =
        ∏ w ∈ restSet, v w (x w) := by
      refine Finset.prod_congr rfl fun w hw => ?_
      have hw2 : w ≠ j₂ := (Finset.mem_erase.1 hw).1
      have hw1 : w ≠ j₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hw).2).1
      rw [← hout w hw1 hw2]
    have hgate_entry :
        abnGateUnitary ({ j₁ := j₁, j₂ := j₂, hne := hne, U := gateHadamardLeft }) x
          (setOnPair j₁ j₂ x (c₁, c₂)) = gateHadamardLeft (x j₁, x j₂) (c₁, c₂) := by
      unfold abnGateUnitary
      rw [Matrix.of_apply]
      split_ifs with h
      · rw [hj1, hj2]
      · exact (h hout).elim
    rw [hgate_entry]
    unfold prodQubitVec
    rw [hprod_split v (setOnPair j₁ j₂ x (c₁, c₂)), hj1, hj2, hrest]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  unfold prodQubitVec
  rw [hprod_split (Function.update v j₁ (hadamard1Q *ᵥ v j₁)) x]
  have hupd_j1 : Function.update v j₁ (hadamard1Q *ᵥ v j₁) j₁ (x j₁) =
      (hadamard1Q *ᵥ v j₁) (x j₁) := by rw [Function.update_self]
  have hupd_j2 : Function.update v j₁ (hadamard1Q *ᵥ v j₁) j₂ (x j₂) = v j₂ (x j₂) := by
    rw [Function.update_of_ne hne.symm]
  have hupd_rest :
      (∏ w ∈ restSet, Function.update v j₁ (hadamard1Q *ᵥ v j₁) w (x w)) =
        ∏ w ∈ restSet, v w (x w) := by
    refine Finset.prod_congr rfl fun w hw => ?_
    have hw1 : w ≠ j₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hw).2).1
    rw [Function.update_of_ne hw1]
  rw [hupd_j1, hupd_j2, hupd_rest, ← mul_assoc]
  congr 1
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one (x j₂) with hxj2 | hxj2 <;>
    simp [gateHadamardLeft, hxj2] <;> ring

/-- Sequential Hadamard update on `p.1` across a list of `(target, dummy)` pairs. -/
def applyHadamardUpdates {m : ℕ} :
    List (Fin m × Fin m) → (Fin m → (Fin 2 → ℂ)) → (Fin m → (Fin 2 → ℂ))
  | [], v => v
  | p :: rest, v =>
      let v' := applyHadamardUpdates rest v
      Function.update v' p.1 (hadamard1Q *ᵥ v' p.1)

theorem applyHadamardUpdates_of_not_fst {m : ℕ} :
    ∀ (pairs : List (Fin m × Fin m)) (v : Fin m → (Fin 2 → ℂ)) (w : Fin m),
      (∀ p ∈ pairs, w ≠ p.1) → applyHadamardUpdates pairs v w = v w
  | [], v, _, _ => rfl
  | p :: rest, v, w, hnot => by
      unfold applyHadamardUpdates
      dsimp only
      rw [Function.update_of_ne (hnot p List.mem_cons_self)]
      exact applyHadamardUpdates_of_not_fst rest v w
        (fun q hq => hnot q (List.mem_cons_of_mem _ hq))

theorem applyHadamardUpdates_fst_of_nodup {m : ℕ} :
    ∀ (pairs : List (Fin m × Fin m)) (v : Fin m → (Fin 2 → ℂ)),
      (pairs.map Prod.fst).Nodup →
      ∀ p ∈ pairs, applyHadamardUpdates pairs v p.1 = hadamard1Q *ᵥ v p.1
  | [], _, _, _, hp => by simp at hp
  | hd :: tl, v, hnd, p, hp => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases hnd with ⟨hnot_tl, hnd_tl⟩
      rcases List.mem_cons.1 hp with rfl | hmem
      · unfold applyHadamardUpdates
        dsimp only
        rw [Function.update_self, applyHadamardUpdates_of_not_fst tl v p.1]
        intro q hq heq
        exact hnot_tl ⟨q, hq, heq.symm⟩
      · unfold applyHadamardUpdates
        dsimp only
        have hne : p.1 ≠ hd.1 := fun heq => hnot_tl ⟨p, hmem, heq⟩
        rw [Function.update_of_ne hne]
        exact applyHadamardUpdates_fst_of_nodup tl v hnd_tl p hmem

theorem nodup_map_fst_of_nodup_flat {α : Type*} :
    ∀ {pairs : List (α × α)}, (pairs.flatMap fun p => [p.1, p.2]).Nodup →
      (pairs.map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | p :: rest, hnd => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_fst_of_nodup_flat hnd.2.2⟩
      intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨q, hq, heq⟩
      apply hnd.1
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.2 ⟨q, hq, by simp [heq]⟩

theorem nodup_map_snd_of_nodup_flat {α : Type*} :
    ∀ {pairs : List (α × α)}, (pairs.flatMap fun p => [p.1, p.2]).Nodup →
      (pairs.map Prod.snd).Nodup
  | [], _ => List.nodup_nil
  | p :: rest, hnd => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_snd_of_nodup_flat hnd.2.2⟩
      intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨q, hq, heq⟩
      apply hnd.2.1
      exact List.mem_flatMap.2 ⟨q, hq, by simp [heq]⟩

theorem abnLayerUnitary_mkHadamardGateList_mulVec_prodQubitVec {m : ℕ} :
    ∀ (pairs : List (Fin m × Fin m)) (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
      (v : Fin m → (Fin 2 → ℂ)),
      abnLayerUnitary (mkHadamardGateList pairs hne) *ᵥ prodQubitVec v =
        prodQubitVec (applyHadamardUpdates pairs v)
  | [], _, v => by simp [mkHadamardGateList, abnLayerUnitary, applyHadamardUpdates]
  | p :: rest, hne, v => by
      unfold mkHadamardGateList abnLayerUnitary
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      have ih := abnLayerUnitary_mkHadamardGateList_mulVec_prodQubitVec rest
        (fun q hq => hne q (List.mem_cons_of_mem p hq)) v
      change abnGateUnitary _ *ᵥ (abnLayerUnitary (mkHadamardGateList rest _) *ᵥ prodQubitVec v) = _
      rw [ih, abnGateUnitary_gateHadamardLeft_mulVec_prodQubitVec]
      rfl

/-- Logical computational basis states `|0_L⟩` (`b = 0`) and `|1_L⟩` (`b = 1`) of `shor9CSSCode`. -/
def shor9CodeKet (b : Fin 2) : Qubits (Fin 9) → ℂ :=
  if b = 0 then cssLogicalZero shor9CSSCode else cssLogicalOne shor9CSSCode

/-- `9`-bit inner-repetition word `(s₀, s₀, s₀, s₁, s₁, s₁, s₂, s₂, s₂)` for `s : Qubits (Fin 3)`. -/
def shor9InnerRep (s : Qubits (Fin 3)) : Qubits (Fin 9) :=
  fun k => s ⟨k.1 / 3, by omega⟩

theorem injective_shor9InnerRep : Function.Injective shor9InnerRep := by
  intro s₁ s₂ h
  funext a
  have hk : (3 * a.1) < 9 := by have := a.2; omega
  have hv := congrFun h ⟨3 * a.1, hk⟩
  dsimp [shor9InnerRep] at hv
  have hdiv : (3 * a.1) / 3 = a.1 := by omega
  simpa [hdiv] using hv

theorem card_cxperp_shor9CSSCode : shor9CSSCode.CXperp.card = 4 := by
  have hre : shor9CSSCode.CXperp.card = (concatCSS outerPhase3 innerGHZ3).CXperp.card := by
    unfold shor9CSSCode reindexCSSCode
    refine Finset.card_bij (fun u _ => pullQubits fin9Equiv.symm u) ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact hu
    · intro u₁ _ u₂ _ h
      have := congrArg (pullQubits fin9Equiv) h
      simpa using this
    · intro w hw
      refine ⟨pullQubits fin9Equiv w, ?_, by simp⟩
      simp [hw]
  rw [hre, card_cxperp_concatCSS]
  have h1 : outerPhase3.CXperp.card = 4 := by decide
  have h2 : innerGHZ3.CXperp.card = 1 := by decide
  rw [h1, h2]; norm_num

theorem mem_shor9CSSCode_cxperp_iff (u : Qubits (Fin 9)) :
    (u ∈ shor9CSSCode.CXperp ↔
      ∃ s : Qubits (Fin 3), s 0 + s 1 + s 2 = 0 ∧ u = shor9InnerRep s) ∧
    (u + shor9CSSCode.xBar ∈ shor9CSSCode.CXperp ↔
      ∃ s : Qubits (Fin 3), s 0 + s 1 + s 2 = 1 ∧ u = shor9InnerRep s) := by
  have hinner0 : ∀ w : Qubits (Fin 3), w ∈ innerGHZ3.CXperp ↔ w = 0 := by
    intro w; simp [innerGHZ3]
  have hinner1 : ∀ w : Qubits (Fin 3), w + innerGHZ3.xBar ∈ innerGHZ3.CXperp ↔
      w = (fun _ => 1) := by
    intro w
    simp only [innerGHZ3, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; funext i
      have hi := congrFun h i
      change w i + 1 = 0 at hi
      rcases fin2_eq_zero_or_one (w i) with h0 | h1
      · rw [h0] at hi; cases hi
      · exact h1
    · rintro rfl; funext i; rfl
  have houter0 : ∀ s : Qubits (Fin 3), s ∈ outerPhase3.CXperp ↔ s 0 + s 1 + s 2 = 0 := by
    intro s
    simp only [outerPhase3, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three]
  have hxBar_shor : shor9CSSCode.xBar = (fun _ => 1) := rfl
  have h_helper : ∀ (v : Qubits (Fin 9)),
      v ∈ shor9CSSCode.CXperp ↔
        ∃ s : Qubits (Fin 3), s 0 + s 1 + s 2 = 0 ∧ v = shor9InnerRep s := by
    intro v
    simp only [shor9CSSCode, reindexCSSCode, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_concatCSS_cxperp_iff]
    constructor
    · rintro ⟨s, hs, hblk⟩
      refine ⟨s, (houter0 s).1 hs, ?_⟩
      funext k
      let a : Fin 3 := ⟨k.1 / 3, by omega⟩
      let c : Fin 3 := ⟨k.1 % 3, Nat.mod_lt _ (by decide)⟩
      have hk_eq : k = fin9Equiv.symm (finProdFinEquiv (a, c)) := by
        ext; simp [fin9Equiv, finProdFinEquiv, a, c]; omega
      have ha := hblk a
      rcases fin2_eq_zero_or_one (s a) with h0 | h1
      · simp only [h0, ↓reduceIte, hinner0] at ha
        have hc := congrFun ha c
        dsimp [cssBlockSlice, pullQubits] at hc
        rw [← hk_eq] at hc
        simpa [shor9InnerRep, a, h0] using hc
      · simp only [h1, one_ne_zero, ↓reduceIte, hinner1] at ha
        have hc := congrFun ha c
        dsimp [cssBlockSlice, pullQubits] at hc
        rw [← hk_eq] at hc
        simpa [shor9InnerRep, a, h1] using hc
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s, (houter0 s).2 hs, fun a => ?_⟩
      have hsl : cssBlockSlice (pullQubits fin9Equiv.symm (shor9InnerRep s)) a =
          fun _ : Fin 3 => s a := by
        funext c
        dsimp [cssBlockSlice, pullQubits, shor9InnerRep, fin9Equiv, finProdFinEquiv]
        congr 1; ext; dsimp; omega
      rw [hsl]
      rcases fin2_eq_zero_or_one (s a) with h0 | h1
      · simp only [h0, ↓reduceIte]
        exact innerGHZ3.hZeroX
      · simp [h1, (hinner1 (fun _ => 1)).2 rfl]
  refine ⟨h_helper u, ?_⟩
  rw [h_helper (u + shor9CSSCode.xBar), hxBar_shor]
  constructor
  · rintro ⟨s, hs, heq⟩
    refine ⟨s + fun _ => 1, ?_, ?_⟩
    · change (s 0 + 1) + (s 1 + 1) + (s 2 + 1) = 1
      rcases fin2_eq_zero_or_one (s 0) with h0 | h0 <;>
        rcases fin2_eq_zero_or_one (s 1) with h1 | h1 <;>
        rcases fin2_eq_zero_or_one (s 2) with h2 | h2 <;>
        rw [h0, h1, h2] at hs ⊢ <;> revert hs <;> decide
    · funext k
      have hk := congrFun heq k
      dsimp [shor9InnerRep] at hk ⊢
      have := congrArg (· + 1) hk
      simpa [add_assoc] using this
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s + fun _ => 1, ?_, ?_⟩
    · change (s 0 + 1) + (s 1 + 1) + (s 2 + 1) = 0
      rcases fin2_eq_zero_or_one (s 0) with h0 | h0 <;>
        rcases fin2_eq_zero_or_one (s 1) with h1 | h1 <;>
        rcases fin2_eq_zero_or_one (s 2) with h2 | h2 <;>
        rw [h0, h1, h2] at hs ⊢ <;> revert hs <;> decide
    · funext k; rfl

/-- Explicit `4`-term sum expansion of `shor9CodeKet b` over `s : Qubits (Fin 3)` with
`s 0 + s 1 + s 2 = b`. -/
theorem shor9CodeKet_eq_sum_innerRep (b : Fin 2) (u : Qubits (Fin 9)) :
    shor9CodeKet b u =
      ∑ s : Qubits (Fin 3),
        (if s 0 + s 1 + s 2 = b then ((2 : ℂ)⁻¹) else 0) *
          abnBasisKet (shor9InnerRep s) u := by
  have hsqrt4 : (((Real.sqrt (shor9CSSCode.CXperp.card : ℝ))⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [card_cxperp_shor9CSSCode]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [h4]
  rcases mem_shor9CSSCode_cxperp_iff u with ⟨h0iff, h1iff⟩
  unfold shor9CodeKet cssLogicalZero cssLogicalOne
  rcases fin2_eq_zero_or_one b with rfl | rfl
  · simp only [↓reduceIte, hsqrt4]
    by_cases hex : ∃ s : Qubits (Fin 3), u = shor9InnerRep s
    · rcases hex with ⟨s₀, rfl⟩
      rw [Finset.sum_eq_single s₀]
      · simp only [abnBasisKet, ↓reduceIte, mul_one]
        by_cases hs : s₀ 0 + s₀ 1 + s₀ 2 = 0
        · have hm : shor9InnerRep s₀ ∈ shor9CSSCode.CXperp := h0iff.2 ⟨s₀, hs, rfl⟩
          simp [hs, hm]
        · have hnm : shor9InnerRep s₀ ∉ shor9CSSCode.CXperp := by
            rw [h0iff]; rintro ⟨s', hs', heq⟩
            exact hs ((injective_shor9InnerRep heq) ▸ hs')
          simp [hs, hnm]
      · intro s _ hne
        have hne_rep : shor9InnerRep s₀ ≠ shor9InnerRep s := fun h => hne (injective_shor9InnerRep h).symm
        simp [abnBasisKet, hne_rep]
      · intro h; exact absurd (Finset.mem_univ s₀) h
    · have hnm : u ∉ shor9CSSCode.CXperp := by
        rw [h0iff]; rintro ⟨s, _, heq⟩; exact hex ⟨s, heq⟩
      simp only [hnm, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun s _ => ?_
      have hne : u ≠ shor9InnerRep s := fun h => hex ⟨s, h⟩
      simp [abnBasisKet, hne]
  · simp only [one_ne_zero, ↓reduceIte, hsqrt4]
    by_cases hex : ∃ s : Qubits (Fin 3), u = shor9InnerRep s
    · rcases hex with ⟨s₀, rfl⟩
      rw [Finset.sum_eq_single s₀]
      · simp only [abnBasisKet, ↓reduceIte, mul_one]
        by_cases hs : s₀ 0 + s₀ 1 + s₀ 2 = 1
        · have hm : shor9InnerRep s₀ + shor9CSSCode.xBar ∈ shor9CSSCode.CXperp :=
            h1iff.2 ⟨s₀, hs, rfl⟩
          simp [hs, hm]
        · have hnm : shor9InnerRep s₀ + shor9CSSCode.xBar ∉ shor9CSSCode.CXperp := by
            rw [h1iff]; rintro ⟨s', hs', heq⟩
            exact hs ((injective_shor9InnerRep heq) ▸ hs')
          simp [hs, hnm]
      · intro s _ hne
        have hne_rep : shor9InnerRep s₀ ≠ shor9InnerRep s := fun h => hne (injective_shor9InnerRep h).symm
        simp [abnBasisKet, hne_rep]
      · intro h; exact absurd (Finset.mem_univ s₀) h
    · have hnm : u + shor9CSSCode.xBar ∉ shor9CSSCode.CXperp := by
        rw [h1iff]; rintro ⟨s, _, heq⟩; exact hex ⟨s, heq⟩
      simp only [hnm, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun s _ => ?_
      have hne : u ≠ shor9InnerRep s := fun h => hex ⟨s, h⟩
      simp [abnBasisKet, hne]

/-- Exact `3`-bit Hadamard Fourier identity:
`2^{-1/2} (|+⟩|+⟩|+⟩ + (-1)^b |-⟩|-⟩|-⟩)(s₀, s₁, s₂) = (1/2) · 1_{[s₀ + s₁ + s₂ = b]}`. -/
theorem pmQubit_three_sum (b : Fin 2) (s : Qubits (Fin 3)) :
    (∑ γ : Fin 2,
      (((Real.sqrt 2 : ℂ))⁻¹ * (if b = 0 then 1 else if γ = 0 then 1 else -1)) *
        (pmQubit γ (s 0) * pmQubit γ (s 1) * pmQubit γ (s 2))) =
    if s 0 + s 1 + s 2 = b then (2 : ℂ)⁻¹ else 0 := by
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hne]; linarith
    simpa using congrArg (fun r : ℝ => (r : ℂ)) hr
  have h4 : ((Real.sqrt 2 : ℂ))⁻¹ * (((Real.sqrt 2 : ℂ))⁻¹ *
      (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹)) = (4 : ℂ)⁻¹ := by
    calc
      ((Real.sqrt 2 : ℂ))⁻¹ * (((Real.sqrt 2 : ℂ))⁻¹ *
          (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹))
        = (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) *
          (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) := by ring
      _ = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by rw [hsq]
      _ = (4 : ℂ)⁻¹ := by norm_num
  rw [Fin.sum_univ_two, pmQubit_apply, pmQubit_apply, pmQubit_apply,
    pmQubit_apply, pmQubit_apply, pmQubit_apply]
  rcases fin2_eq_zero_or_one b with hb | hb <;>
    rcases fin2_eq_zero_or_one (s 0) with hs0 | hs0 <;>
    rcases fin2_eq_zero_or_one (s 1) with hs1 | hs1 <;>
    rcases fin2_eq_zero_or_one (s 2) with hs2 | hs2 <;>
    rw [hb, hs0, hs1, hs2] <;>
    (have hpar : ((0 : Fin 2) + 0 + 0 = 0) ∧ ((1 : Fin 2) + 1 + 1 = 1) := ⟨rfl, rfl⟩;
     simp only [↓reduceIte, one_ne_zero, mul_one, mul_neg];
     try (change _ = (2 : ℂ)⁻¹; linear_combination 2 * h4);
     try (change _ = (0 : ℂ); ring))

/-! ## 2. Bottom-Up Concatenation Factorization of `concatShorCode (lv + 1)` -/

/-- Canonical bottom-up equivalence `Fin (9 ^ (lv + 1)) ≃ Fin (9 ^ lv * 9)`. -/
def finNinePowBottomEquiv (lv : ℕ) : Fin (9 ^ (lv + 1)) ≃ Fin (9 ^ lv * 9) :=
  finCongr (Nat.pow_succ 9 lv)

/-- Bottom `9`-qubit frame slice `p : Fin (9 ^ lv)` of `u : Qubits (Fin (9 ^ (lv + 1)))`. -/
def bottomShorSlice {lv : ℕ} (u : Qubits (Fin (9 ^ (lv + 1)))) (p : Fin (9 ^ lv)) :
    Qubits (Fin 9) :=
  cssBlockSlice (pullQubits (finNinePowBottomEquiv lv).symm u) p

theorem bottomShorSlice_apply {lv : ℕ} (u : Qubits (Fin (9 ^ (lv + 1))))
    (p : Fin (9 ^ lv)) (k : Fin 9) :
    bottomShorSlice u p k = u ⟨9 * p.1 + k.1, by
      have hp := p.2; have hk := k.2
      rw [Nat.pow_succ]; nlinarith⟩ := by
  unfold bottomShorSlice cssBlockSlice pullQubits finNinePowBottomEquiv
  congr 1; ext; simp [finProdFinEquiv]; ring

theorem concatShorCode_xBar_eq_ones :
    ∀ lv : ℕ, (concatShorCode lv).xBar = fun _ => 1
  | 0 => rfl
  | r + 1 => by
      funext i
      unfold concatShorCode reindexCSSCode pullQubits concatCSS cssLiftOuter cssOfBlocks
      dsimp only
      have h1 : shor9CSSCode.xBar ((finProdFinEquiv.symm (finNinePowSuccEquiv r i)).1) = 1 := rfl
      simp only [h1, ↓reduceIte]
      rw [concatShorCode_xBar_eq_ones r]

theorem isConcatShorCZ_succ_bottom_iff :
    ∀ (lv : ℕ) (u : Qubits (Fin (9 ^ (lv + 1)))),
      (IsConcatShorCZ (lv + 1) u ↔
        (∀ p : Fin (9 ^ lv), ∀ v ∈ shor9CSSCode.CZperp, mod2Dot (bottomShorSlice u p) v = 0) ∧
        IsConcatShorCZ lv (fun p => mod2Dot (bottomShorSlice u p) shor9CSSCode.zBar)) ∧
      ((∀ p : Fin (9 ^ lv), ∀ v ∈ shor9CSSCode.CZperp, mod2Dot (bottomShorSlice u p) v = 0) →
        concatShorSign (lv + 1) u =
          concatShorSign lv (fun p => mod2Dot (bottomShorSlice u p) shor9CSSCode.zBar))
  | 0, u => by
      have hslice0 : bottomShorSlice u ⟨0, Nat.one_pos⟩ = fun k : Fin 9 => u ⟨k.1, k.2⟩ := by
        funext k; rw [bottomShorSlice_apply]; simp
      have hcz1 : IsConcatShorCZ 1 u ↔
          ∀ v ∈ shor9CSSCode.CZperp, mod2Dot (bottomShorSlice u ⟨0, Nat.one_pos⟩) v = 0 := by
        rw [ortho_shor9CSSCode_czperp_iff]
        unfold IsConcatShorCZ
        constructor
        · rintro ⟨_, hrep⟩ a b
          have h := hrep a b
          unfold concatShorSign concatSubBlock at h
          rw [hslice0]
          dsimp only
          have hidx1 : (⟨(fin9Equiv.symm (finProdFinEquiv (a, b))).1,
              (fin9Equiv.symm (finProdFinEquiv (a, b))).2⟩ : Fin (9 ^ 1)) =
              ⟨(3 * a.1 + b.1) * 9 ^ 0 + 0, by have := a.2; have := b.2; omega⟩ := by
            ext; simp [fin9Equiv, finProdFinEquiv]; omega
          have hidx0 : (⟨(fin9Equiv.symm (finProdFinEquiv (a, (0 : Fin 3)))).1,
              (fin9Equiv.symm (finProdFinEquiv (a, (0 : Fin 3)))).2⟩ : Fin (9 ^ 1)) =
              ⟨(3 * a.1 + (0 : Fin 3).1) * 9 ^ 0 + 0, by have := a.2; omega⟩ := by
            ext; simp [fin9Equiv, finProdFinEquiv]
          rw [hidx1, hidx0]
          exact h
        · intro hrep
          refine ⟨fun _ _ => trivial, fun a b => ?_⟩
          have h := hrep a b
          rw [hslice0] at h
          dsimp only at h
          unfold concatShorSign concatSubBlock
          dsimp only
          have hidx1 : (⟨(3 * a.1 + b.1) * 9 ^ 0 + 0, by have := a.2; have := b.2; omega⟩ :
              Fin (9 ^ 1)) =
              ⟨(fin9Equiv.symm (finProdFinEquiv (a, b))).1,
               (fin9Equiv.symm (finProdFinEquiv (a, b))).2⟩ := by
            ext; simp [fin9Equiv, finProdFinEquiv]; omega
          have hidx0 : (⟨(3 * a.1 + (0 : Fin 3).1) * 9 ^ 0 + 0, by have := a.2; omega⟩ : Fin (9 ^ 1)) =
              ⟨(fin9Equiv.symm (finProdFinEquiv (a, (0 : Fin 3)))).1,
               (fin9Equiv.symm (finProdFinEquiv (a, (0 : Fin 3)))).2⟩ := by
            ext; simp [fin9Equiv, finProdFinEquiv]
          rw [hidx1, hidx0]
          exact h
      refine ⟨?_, ?_⟩
      · have hgoal : IsConcatShorCZ 1 u ↔
            (∀ p : Fin (9 ^ 0), ∀ v ∈ shor9CSSCode.CZperp, mod2Dot (bottomShorSlice u p) v = 0) := by
          rw [hcz1]
          exact ⟨fun h p => by fin_cases p; exact h, fun h => h ⟨0, Nat.one_pos⟩⟩
        exact ⟨fun h => ⟨hgoal.1 h, trivial⟩, fun h => hgoal.2 h.1⟩
      · intro hblk
        have hrep := (ortho_shor9CSSCode_czperp_iff _).1 (hblk ⟨0, Nat.one_pos⟩)
        change concatShorSign 1 u = mod2Dot (bottomShorSlice u ⟨0, Nat.one_pos⟩) shor9CSSCode.zBar
        rw [mod2Dot_shor9CSSCode_zBar]
        unfold concatShorSign
        refine Finset.sum_congr rfl fun a _ => ?_
        have h0 : concatShorSign 0 (concatSubBlock u a 0) =
            bottomShorSlice u ⟨0, Nat.one_pos⟩ (fin9Equiv.symm (finProdFinEquiv (a, 0))) := by
          unfold concatShorSign concatSubBlock; rw [hslice0]
          simp [fin9Equiv, finProdFinEquiv]
        have h1 : concatShorSign 0 (concatSubBlock u a 1) =
            bottomShorSlice u ⟨0, Nat.one_pos⟩ (fin9Equiv.symm (finProdFinEquiv (a, 1))) := by
          unfold concatShorSign concatSubBlock; rw [hslice0]; dsimp only
          congr 1; ext; simp [fin9Equiv, finProdFinEquiv]; omega
        have h2 : concatShorSign 0 (concatSubBlock u a 2) =
            bottomShorSlice u ⟨0, Nat.one_pos⟩ (fin9Equiv.symm (finProdFinEquiv (a, 2))) := by
          unfold concatShorSign concatSubBlock; rw [hslice0]; dsimp only
          congr 1; ext; simp [fin9Equiv, finProdFinEquiv]; omega
        rw [h0, h1, h2, hrep a 1, hrep a 2, maj3_const]
  | m + 1, u => by
      have hsub_slice : ∀ (a b : Fin 3) (q : Fin (9 ^ m)),
          bottomShorSlice (concatSubBlock u a b) q =
            bottomShorSlice u ⟨(3 * a.1 + b.1) * 9 ^ m + q.1, by
              have := a.2; have := b.2; have := q.2
              have : 0 < 9 ^ m := by positivity
              rw [Nat.pow_succ]; nlinarith⟩ := by
        intro a b q
        funext k
        rw [bottomShorSlice_apply, bottomShorSlice_apply]
        unfold concatSubBlock
        congr 1; ext; dsimp; rw [Nat.pow_succ]; ring
      let α : Qubits (Fin (9 ^ (m + 1))) :=
        fun p => mod2Dot (bottomShorSlice u p) shor9CSSCode.zBar
      have hsub_α : ∀ (a b : Fin 3),
          (fun q : Fin (9 ^ m) => mod2Dot (bottomShorSlice (concatSubBlock u a b) q) shor9CSSCode.zBar) =
            concatSubBlock α a b := by
        intro a b; funext q; rw [hsub_slice]; rfl
      refine ⟨?_, ?_⟩
      · constructor
        · rintro ⟨hsub_cz, hsub_rep⟩
          have hih := fun a b => (isConcatShorCZ_succ_bottom_iff m (concatSubBlock u a b)).1.1 (hsub_cz a b)
          have hblk : ∀ p : Fin (9 ^ (m + 1)), ∀ v ∈ shor9CSSCode.CZperp,
              mod2Dot (bottomShorSlice u p) v = 0 := by
            intro p
            let a : Fin 3 := ⟨(p.1 / 9 ^ m) / 3, by
              have hp' : p.1 < 9 ^ m * 9 := by
                calc p.1 < 9 ^ (m + 1) := p.2
                _ = 9 ^ m * 9 := Nat.pow_succ 9 m
              have : p.1 / 9 ^ m < 9 := Nat.div_lt_of_lt_mul (by linarith)
              omega⟩
            let b : Fin 3 := ⟨(p.1 / 9 ^ m) % 3, Nat.mod_lt _ (by decide)⟩
            let q : Fin (9 ^ m) := ⟨p.1 % 9 ^ m, Nat.mod_lt _ (by positivity)⟩
            have hp_eq : p = ⟨(3 * a.1 + b.1) * 9 ^ m + q.1, by
                have := a.2; have := b.2; have := q.2
                have : 0 < 9 ^ m := by positivity
                rw [Nat.pow_succ]; nlinarith⟩ := by
              ext; dsimp [a, b, q]
              have h1 := Nat.div_add_mod p.1 (9 ^ m)
              rw [Nat.mul_comm] at h1
              have h2 := Nat.div_add_mod (p.1 / 9 ^ m) 3
              calc
                p.1 = (p.1 / 9 ^ m) * 9 ^ m + p.1 % 9 ^ m := h1.symm
                _ = (3 * (p.1 / 9 ^ m / 3) + p.1 / 9 ^ m % 3) * 9 ^ m + p.1 % 9 ^ m := by
                    rw [h2]
            rw [hp_eq, ← hsub_slice a b q]
            exact (hih a b).1 q
          refine ⟨hblk, ?_⟩
          refine ⟨fun a b => ?_, fun a b => ?_⟩
          · rw [← hsub_α a b]; exact (hih a b).2
          · have hs1 := (isConcatShorCZ_succ_bottom_iff m (concatSubBlock u a b)).2 (hih a b).1
            have hs0 := (isConcatShorCZ_succ_bottom_iff m (concatSubBlock u a 0)).2 (hih a 0).1
            rw [hsub_α] at hs1 hs0
            rw [← hs1, ← hs0]
            exact hsub_rep a b
        · rintro ⟨hblk, hα_sub, hα_rep⟩
          have hblk_sub : ∀ (a b : Fin 3) (q : Fin (9 ^ m)),
              ∀ v ∈ shor9CSSCode.CZperp, mod2Dot (bottomShorSlice (concatSubBlock u a b) q) v = 0 := by
            intro a b q; rw [hsub_slice]; exact hblk _
          refine ⟨fun a b => (isConcatShorCZ_succ_bottom_iff m (concatSubBlock u a b)).1.2
              ⟨hblk_sub a b, by rw [hsub_α]; exact hα_sub a b⟩,
            fun a b => ?_⟩
          rw [(isConcatShorCZ_succ_bottom_iff m (concatSubBlock u a b)).2 (hblk_sub a b),
              (isConcatShorCZ_succ_bottom_iff m (concatSubBlock u a 0)).2 (hblk_sub a 0),
              hsub_α, hsub_α]
          exact hα_rep a b
      · intro hblk
        have hblk_sub : ∀ (a b : Fin 3) (q : Fin (9 ^ m)),
            ∀ v ∈ shor9CSSCode.CZperp, mod2Dot (bottomShorSlice (concatSubBlock u a b) q) v = 0 := by
          intro a b q; rw [hsub_slice]; exact hblk _
        change (∑ a : Fin 3,
          maj3 (concatShorSign (m + 1) (concatSubBlock u a 0))
               (concatShorSign (m + 1) (concatSubBlock u a 1))
               (concatShorSign (m + 1) (concatSubBlock u a 2))) = concatShorSign (m + 1) α
        have hpt : ∀ a b : Fin 3,
            concatShorSign (m + 1) (concatSubBlock u a b) =
              concatShorSign m (concatSubBlock α a b) := by
          intro a b
          rw [(isConcatShorCZ_succ_bottom_iff m (concatSubBlock u a b)).2 (hblk_sub a b), hsub_α]
        simp_rw [hpt]
        rfl

theorem concatShorCode_succ_cxperp_eq_bottom (lv : ℕ) :
    (concatShorCode (lv + 1)).CXperp =
      (reindexCSSCode (finNinePowBottomEquiv lv)
        (concatCSS (concatShorCode lv) shor9CSSCode)).CXperp ∧
    (concatShorCode (lv + 1)).xBar =
      (reindexCSSCode (finNinePowBottomEquiv lv)
        (concatCSS (concatShorCode lv) shor9CSSCode)).xBar := by
  refine ⟨?_, ?_⟩
  · ext u
    rw [(mem_concatShorCode_cxperp_iff (lv + 1) u).1]
    simp only [reindexCSSCode, concatCSS, Finset.mem_filter, Finset.mem_univ, true_and]
    change (IsConcatShorCZ (lv + 1) u ∧ concatShorSign (lv + 1) u = 0) ↔
      ((∀ p : Fin (9 ^ lv), ∀ v ∈ shor9CSSCode.CZperp, mod2Dot (bottomShorSlice u p) v = 0) ∧
       (fun p => mod2Dot (bottomShorSlice u p) shor9CSSCode.zBar) ∈ (concatShorCode lv).CXperp)
    rw [(mem_concatShorCode_cxperp_iff lv _).1]
    rcases isConcatShorCZ_succ_bottom_iff lv u with ⟨hcz_iff, hsign_eq⟩
    rw [hcz_iff]
    constructor
    · rintro ⟨⟨hblk, hcz⟩, hs⟩
      exact ⟨hblk, hcz, (hsign_eq hblk).symm.trans hs⟩
    · rintro ⟨hblk, hcz, hs⟩
      exact ⟨⟨hblk, hcz⟩, (hsign_eq hblk).trans hs⟩
  · rw [concatShorCode_xBar_eq_ones (lv + 1)]
    funext i
    unfold reindexCSSCode pullQubits concatCSS cssLiftOuter cssOfBlocks
    dsimp only
    rw [concatShorCode_xBar_eq_ones lv]
    simp; rfl

/-- **Bottom-Up Concatenation Factorization of `cssLogicalPhase (concatShorCode (lv + 1))`:**
expands `|±_L(concatShorCode (lv + 1))⟩` over `α : Qubits (Fin (9^lv))` weighted by
`cssLogicalPhase (concatShorCode lv)` times the product of `9^lv` bottom `shor9CodeKet (α p)`
frames. -/
theorem cssLogicalPhase_concatShorCode_succ_bottom (lv : ℕ) (z : Fin 2)
    (u : Qubits (Fin (9 ^ (lv + 1)))) :
    cssLogicalPhase (concatShorCode (lv + 1)) z u =
      ∑ α : Qubits (Fin (9 ^ lv)),
        cssLogicalPhase (concatShorCode lv) z α *
          ∏ p : Fin (9 ^ lv), shor9CodeKet (α p) (bottomShorSlice u p) := by
  rcases concatShorCode_succ_cxperp_eq_bottom lv with ⟨hcx, hxbar⟩
  have h0 : cssLogicalZero (concatShorCode (lv + 1)) u =
      cssLogicalZero
        (reindexCSSCode (finNinePowBottomEquiv lv) (concatCSS (concatShorCode lv) shor9CSSCode)) u := by
    unfold cssLogicalZero; rw [hcx]
  have h1 : cssLogicalOne (concatShorCode (lv + 1)) u =
      cssLogicalOne
        (reindexCSSCode (finNinePowBottomEquiv lv) (concatCSS (concatShorCode lv) shor9CSSCode)) u := by
    unfold cssLogicalOne; rw [hcx, hxbar]
  have hph : cssLogicalPhase (concatShorCode (lv + 1)) z u =
      cssLogicalPhase
        (reindexCSSCode (finNinePowBottomEquiv lv) (concatCSS (concatShorCode lv) shor9CSSCode)) z u := by
    unfold cssLogicalPhase; rw [h0, h1]
  rw [hph, cssLogicalPhase_reindexCSSCode, cssLogicalPhase_concatCSS]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold shor9CodeKet bottomShorSlice
  rcases fin2_eq_zero_or_one (α p) with h | h <;> simp [h]

theorem cssLogicalPhase_concatShorCode_zero (z : Fin 2) (u : Qubits (Fin (9 ^ 0))) :
    cssLogicalPhase (concatShorCode 0) z u = pmQubit z (u ⟨0, Nat.one_pos⟩) := by
  have hcard : (concatShorCode 0).CXperp.card = 1 := by decide
  have h0fin : (⟨0, Nat.one_pos⟩ : Fin (9 ^ 0)) = 0 := rfl
  have hm0 : u ∈ (concatShorCode 0).CXperp ↔ u 0 = 0 := by
    simp only [concatShorCode, trivialCSSCode, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  have hm1 : u + (concatShorCode 0).xBar ∈ (concatShorCode 0).CXperp ↔ u 0 = 1 := by
    simp only [concatShorCode, trivialCSSCode, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h0 := congrFun h 0
      change u 0 + 1 = 0 at h0
      rcases fin2_eq_zero_or_one (u 0) with hz | ho
      · rw [hz] at h0; cases h0
      · exact ho
    · intro h; funext i; fin_cases i; change u 0 + 1 = 0; rw [h]; rfl
  rw [h0fin]
  unfold cssLogicalPhase cssLogicalZero cssLogicalOne
  rw [hcard, pmQubit_apply]
  simp only [Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one]
  rcases fin2_eq_zero_or_one z with rfl | rfl <;>
    rcases fin2_eq_zero_or_one (u 0) with hu0 | hu1
  · have h0 : u ∈ (concatShorCode 0).CXperp := hm0.2 hu0
    have h1 : u + (concatShorCode 0).xBar ∉ (concatShorCode 0).CXperp := by rw [hm1, hu0]; decide
    simp [h0, h1]
  · have h0 : u ∉ (concatShorCode 0).CXperp := by rw [hm0, hu1]; decide
    have h1 : u + (concatShorCode 0).xBar ∈ (concatShorCode 0).CXperp := hm1.2 hu1
    simp [h0, h1]
  · have h0 : u ∈ (concatShorCode 0).CXperp := hm0.2 hu0
    have h1 : u + (concatShorCode 0).xBar ∉ (concatShorCode 0).CXperp := by rw [hm1, hu0]; decide
    simp [hu0, h0, h1]
  · have h0 : u ∉ (concatShorCode 0).CXperp := by rw [hm0, hu1]; decide
    have h1 : u + (concatShorCode 0).xBar ∈ (concatShorCode 0).CXperp := hm1.2 hu1
    simp [hu1, h0, h1]

/-! ## 3. NO Magic-Coupling Involution Cancellation and YES Magic-Witness Eigenstates -/

theorem abnGateUnitary_mul_self_of_U_sq {m : ℕ} (g : ABNTwoQubitGate m)
    (hU : g.U * g.U = 1) :
    abnGateUnitary g * abnGateUnitary g = 1 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hout : ∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → x w = z w
  · let pairSet : Finset (ABNOut m) :=
      Finset.univ.image (fun ab : Fin 2 × Fin 2 => setOnPair g.j₁ g.j₂ x ab)
    have hsub : (∑ y : ABNOut m, abnGateUnitary g x y * abnGateUnitary g y z) =
        ∑ y ∈ pairSet, abnGateUnitary g x y * abnGateUnitary g y z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ pairSet) fun y _ hy => ?_
      have hnot : ¬ (∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → x w = y w) := by
        intro hall; apply hy
        simp only [pairSet, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨(y g.j₁, y g.j₂), funext fun w => ?_⟩
        unfold setOnPair
        by_cases h1 : w = g.j₁
        · subst h1; simp
        · by_cases h2 : w = g.j₂
          · subst h2; simp [h1]
          · simp [h1, h2, hall w h1 h2]
      unfold abnGateUnitary; simp [hnot]
    have hinj : Function.Injective (fun ab : Fin 2 × Fin 2 => setOnPair g.j₁ g.j₂ x ab) := by
      intro ⟨a₁, a₂⟩ ⟨c₁, c₂⟩ heq
      have h1 := congrFun heq g.j₁; have h2 := congrFun heq g.j₂
      simp only [setOnPair, ↓reduceIte, g.hne.symm] at h1 h2
      exact Prod.ext h1 h2
    rw [hsub, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hterm : ∀ ab : Fin 2 × Fin 2,
        abnGateUnitary g x (setOnPair g.j₁ g.j₂ x ab) *
          abnGateUnitary g (setOnPair g.j₁ g.j₂ x ab) z =
        g.U (x g.j₁, x g.j₂) ab * g.U ab (z g.j₁, z g.j₂) := by
      intro ⟨c₁, c₂⟩
      have hxy : ∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → x w = setOnPair g.j₁ g.j₂ x (c₁, c₂) w :=
        fun w h1 h2 => by simp [setOnPair, h1, h2]
      have hyz : ∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → setOnPair g.j₁ g.j₂ x (c₁, c₂) w = z w :=
        fun w h1 h2 => (hxy w h1 h2).symm.trans (hout w h1 h2)
      have hj1 : setOnPair g.j₁ g.j₂ x (c₁, c₂) g.j₁ = c₁ := by simp [setOnPair]
      have hj2 : setOnPair g.j₁ g.j₂ x (c₁, c₂) g.j₂ = c₂ := by simp [setOnPair, g.hne.symm]
      unfold abnGateUnitary
      rw [Matrix.of_apply, Matrix.of_apply]
      split_ifs
      rw [hj1, hj2]
    simp_rw [hterm]
    have hmul := congrFun (congrFun hU (x g.j₁, x g.j₂)) (z g.j₁, z g.j₂)
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [hmul]
    by_cases hxz : x = z
    · subst hxz; simp
    · have hne_pair : (x g.j₁, x g.j₂) ≠ (z g.j₁, z g.j₂) := by
        intro hp
        apply hxz; funext w
        by_cases h1 : w = g.j₁
        · subst h1; exact (Prod.mk.inj hp).1
        · by_cases h2 : w = g.j₂
          · subst h2; exact (Prod.mk.inj hp).2
          · exact hout w h1 h2
      simp [hxz, hne_pair]
  · have hxz : x ≠ z := fun h => hout (fun w _ _ => h ▸ rfl)
    simp only [hxz, ↓reduceIte]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hxy : ∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → x w = y w
    · have hnyz : ¬ (∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → y w = z w) :=
        fun hyz => hout (fun w h1 h2 => (hxy w h1 h2).trans (hyz w h1 h2))
      unfold abnGateUnitary; simp [hnyz]
    · unfold abnGateUnitary; simp [hxy]

theorem abnGateUnitary_comm_of_disjoint {m : ℕ} (g₁ g₂ : ABNTwoQubitGate m)
    (h11 : g₁.j₁ ≠ g₂.j₁) (h12 : g₁.j₁ ≠ g₂.j₂)
    (h21 : g₁.j₂ ≠ g₂.j₁) (h22 : g₁.j₂ ≠ g₂.j₂) :
    abnGateUnitary g₁ * abnGateUnitary g₂ = abnGateUnitary g₂ * abnGateUnitary g₁ := by
  ext x z
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hout : ∀ w : Fin m,
      w ≠ g₁.j₁ → w ≠ g₁.j₂ → w ≠ g₂.j₁ → w ≠ g₂.j₂ → x w = z w
  · let yL : ABNOut m := fun w => if w = g₁.j₁ ∨ w = g₁.j₂ then z w else x w
    let yR : ABNOut m := fun w => if w = g₂.j₁ ∨ w = g₂.j₂ then z w else x w
    have hL : (∑ y : ABNOut m, abnGateUnitary g₁ x y * abnGateUnitary g₂ y z) =
        g₁.U (x g₁.j₁, x g₁.j₂) (z g₁.j₁, z g₁.j₂) *
          g₂.U (x g₂.j₁, x g₂.j₂) (z g₂.j₁, z g₂.j₂) := by
      rw [Finset.sum_eq_single yL]
      · have hxy : ∀ w : Fin m, w ≠ g₁.j₁ → w ≠ g₁.j₂ → x w = yL w := by
          intro w h1 h2; dsimp [yL]; simp [h1, h2]
        have hyz : ∀ w : Fin m, w ≠ g₂.j₁ → w ≠ g₂.j₂ → yL w = z w := by
          intro w h3 h4
          dsimp [yL]
          split_ifs with h
          · rfl
          · push Not at h; exact hout w h.1 h.2 h3 h4
        have hyL_11 : yL g₁.j₁ = z g₁.j₁ := by dsimp [yL]; simp
        have hyL_12 : yL g₁.j₂ = z g₁.j₂ := by dsimp [yL]; simp
        have hyL_21 : yL g₂.j₁ = x g₂.j₁ := by dsimp [yL]; simp [h11.symm, h21.symm]
        have hyL_22 : yL g₂.j₂ = x g₂.j₂ := by dsimp [yL]; simp [h12.symm, h22.symm]
        unfold abnGateUnitary
        rw [Matrix.of_apply, Matrix.of_apply]
        split_ifs
        rw [hyL_11, hyL_12, hyL_21, hyL_22]
      · intro y _ hne
        by_cases hxy : ∀ w : Fin m, w ≠ g₁.j₁ → w ≠ g₁.j₂ → x w = y w
        · have hnyz : ¬ (∀ w : Fin m, w ≠ g₂.j₁ → w ≠ g₂.j₂ → y w = z w) := by
            intro hyz; apply hne; funext w
            dsimp [yL]
            by_cases h : w = g₁.j₁ ∨ w = g₁.j₂
            · simp only [h, ↓reduceIte]
              rcases h with rfl | rfl
              · exact hyz _ h11 h12
              · exact hyz _ h21 h22
            · simp only [h, ↓reduceIte]
              push Not at h
              exact (hxy w h.1 h.2).symm
          unfold abnGateUnitary; simp [hnyz]
        · unfold abnGateUnitary; simp [hxy]
      · intro h; exact absurd (Finset.mem_univ yL) h
    have hR : (∑ y : ABNOut m, abnGateUnitary g₂ x y * abnGateUnitary g₁ y z) =
        g₂.U (x g₂.j₁, x g₂.j₂) (z g₂.j₁, z g₂.j₂) *
          g₁.U (x g₁.j₁, x g₁.j₂) (z g₁.j₁, z g₁.j₂) := by
      rw [Finset.sum_eq_single yR]
      · have hxy : ∀ w : Fin m, w ≠ g₂.j₁ → w ≠ g₂.j₂ → x w = yR w := by
          intro w h1 h2; dsimp [yR]; simp [h1, h2]
        have hyz : ∀ w : Fin m, w ≠ g₁.j₁ → w ≠ g₁.j₂ → yR w = z w := by
          intro w h1 h2
          dsimp [yR]
          split_ifs with h
          · rfl
          · push Not at h; exact hout w h1 h2 h.1 h.2
        have hyR_21 : yR g₂.j₁ = z g₂.j₁ := by dsimp [yR]; simp
        have hyR_22 : yR g₂.j₂ = z g₂.j₂ := by dsimp [yR]; simp
        have hyR_11 : yR g₁.j₁ = x g₁.j₁ := by dsimp [yR]; simp [h11, h12]
        have hyR_12 : yR g₁.j₂ = x g₁.j₂ := by dsimp [yR]; simp [h21, h22]
        unfold abnGateUnitary
        rw [Matrix.of_apply, Matrix.of_apply]
        split_ifs
        rw [hyR_21, hyR_22, hyR_11, hyR_12]
      · intro y _ hne
        by_cases hxy : ∀ w : Fin m, w ≠ g₂.j₁ → w ≠ g₂.j₂ → x w = y w
        · have hnyz : ¬ (∀ w : Fin m, w ≠ g₁.j₁ → w ≠ g₁.j₂ → y w = z w) := by
            intro hyz; apply hne; funext w
            dsimp [yR]
            by_cases h : w = g₂.j₁ ∨ w = g₂.j₂
            · simp only [h, ↓reduceIte]
              rcases h with rfl | rfl
              · exact hyz _ h11.symm h21.symm
              · exact hyz _ h12.symm h22.symm
            · simp only [h, ↓reduceIte]
              push Not at h
              exact (hxy w h.1 h.2).symm
          unfold abnGateUnitary; simp [hnyz]
        · unfold abnGateUnitary; simp [hxy]
      · intro h; exact absurd (Finset.mem_univ yR) h
    rw [hL, hR, mul_comm]
  · have hL0 : (∑ y : ABNOut m, abnGateUnitary g₁ x y * abnGateUnitary g₂ y z) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hxy : ∀ w : Fin m, w ≠ g₁.j₁ → w ≠ g₁.j₂ → x w = y w
      · have hnyz : ¬ (∀ w : Fin m, w ≠ g₂.j₁ → w ≠ g₂.j₂ → y w = z w) :=
          fun hyz => hout (fun w a1 a2 b1 b2 => (hxy w a1 a2).trans (hyz w b1 b2))
        unfold abnGateUnitary; simp [hnyz]
      · unfold abnGateUnitary; simp [hxy]
    have hR0 : (∑ y : ABNOut m, abnGateUnitary g₂ x y * abnGateUnitary g₁ y z) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hxy : ∀ w : Fin m, w ≠ g₂.j₁ → w ≠ g₂.j₂ → x w = y w
      · have hnyz : ¬ (∀ w : Fin m, w ≠ g₁.j₁ → w ≠ g₁.j₂ → y w = z w) :=
          fun hyz => hout (fun w a1 a2 b1 b2 => (hxy w b1 b2).trans (hyz w a1 a2))
        unfold abnGateUnitary; simp [hnyz]
      · unfold abnGateUnitary; simp [hxy]
    rw [hL0, hR0]

theorem abnLayerUnitary_mul_self_of_disjoint_involutions {m : ℕ} :
    ∀ (G : List (ABNTwoQubitGate m)),
      (coveredWires G).Nodup →
      (∀ g ∈ G, g.U * g.U = 1) →
      abnLayerUnitary G * abnLayerUnitary G = 1
  | [], _, _ => by simp [abnLayerUnitary]
  | g :: gs, hnd, hsq => by
      unfold coveredWires at hnd
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
      rcases hnd with ⟨hj1_not, hj2_not, hnd_gs⟩
      have hcomm_prod : ∀ H : List (ABNTwoQubitGate m),
          (∀ h ∈ H, g.j₁ ≠ h.j₁ ∧ g.j₁ ≠ h.j₂ ∧ g.j₂ ≠ h.j₁ ∧ g.j₂ ≠ h.j₂) →
          abnGateUnitary g * (H.map abnGateUnitary).prod =
            (H.map abnGateUnitary).prod * abnGateUnitary g := by
        intro H
        induction H with
        | nil => intro _; simp
        | cons h hs ih =>
            intro hdisj
            rcases hdisj h List.mem_cons_self with ⟨d11, d12, d21, d22⟩
            rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc,
              abnGateUnitary_comm_of_disjoint g h d11 d12 d21 d22,
              Matrix.mul_assoc,
              ih (fun k hk => hdisj k (List.mem_cons_of_mem h hk)),
              ← Matrix.mul_assoc]
      have hdisj_gs : ∀ h ∈ gs, g.j₁ ≠ h.j₁ ∧ g.j₁ ≠ h.j₂ ∧ g.j₂ ≠ h.j₁ ∧ g.j₂ ≠ h.j₂ := by
        intro h hh
        have hm1 : h.j₁ ∈ gs.flatMap (fun k => [k.j₁, k.j₂]) :=
          List.mem_flatMap.2 ⟨h, hh, by simp⟩
        have hm2 : h.j₂ ∈ gs.flatMap (fun k => [k.j₁, k.j₂]) :=
          List.mem_flatMap.2 ⟨h, hh, by simp⟩
        exact ⟨fun e => hj1_not (List.mem_cons_of_mem _ (e ▸ hm1)),
               fun e => hj1_not (List.mem_cons_of_mem _ (e ▸ hm2)),
               fun e => hj2_not (e ▸ hm1),
               fun e => hj2_not (e ▸ hm2)⟩
      unfold abnLayerUnitary
      rw [List.map_cons, List.prod_cons]
      calc
        (abnGateUnitary g * (gs.map abnGateUnitary).prod) *
            (abnGateUnitary g * (gs.map abnGateUnitary).prod)
          = ((gs.map abnGateUnitary).prod * abnGateUnitary g) *
              (abnGateUnitary g * (gs.map abnGateUnitary).prod) := by
                rw [hcomm_prod gs hdisj_gs]
        _ = (gs.map abnGateUnitary).prod *
              ((abnGateUnitary g * abnGateUnitary g) * (gs.map abnGateUnitary).prod) := by
                simp [Matrix.mul_assoc]
        _ = (gs.map abnGateUnitary).prod * (gs.map abnGateUnitary).prod := by
              rw [abnGateUnitary_mul_self_of_U_sq g (hsq g List.mem_cons_self), one_mul]
        _ = 1 := abnLayerUnitary_mul_self_of_disjoint_involutions gs hnd_gs
              (fun h hh => hsq h (List.mem_cons_of_mem g hh))

/-- On `inst = false` (NO), the two consecutive `magicWitnessCouplingLayer L` steps (`6L + 2` and
`6L + 3`) multiply to the exact `2^M × 2^M` identity matrix across ALL entangled witnesses. -/
theorem abnLayerUnitary_magicWitnessCouplingLayer_sq (L : ℕ) :
    abnLayerUnitary (magicWitnessCouplingLayer L) *
      abnLayerUnitary (magicWitnessCouplingLayer L) = 1 := by
  unfold magicWitnessCouplingLayer
  rw [abnLayerUnitary_padDisjointGates]
  refine abnLayerUnitary_mul_self_of_disjoint_involutions _ ?_ ?_
  · rw [coveredWires_mkCtrlGateList]
    exact magicWitnessPairs_nodup_flat L
  · intro g hg
    have hhelper : ∀ (ps : List (Fin (ftConcatM L) × Fin (ftConcatM L)))
        (hne : ∀ q ∈ ps, q.1 ≠ q.2),
        ∀ g ∈ mkCtrlGateList magicRefl1Q ps hne, g.U = ctrlMagicReflMat := by
      intro ps
      induction ps with
      | nil => intro _ g hg; simp [mkCtrlGateList] at hg
      | cons p rest ih =>
          intro hne g hg
          rcases List.mem_cons.1 hg with rfl | hrest
          · rfl
          · exact ih _ g hrest
    rw [hhelper _ _ g hg]
    exact ctrlMagicReflMat_mul_self

/-- Single-qubit non-Clifford magic eigenstates `|μ_+⟩` (`s = 0`, eigenvalue `+1` of `magicRefl1Q`)
and `|μ_-⟩` (`s = 1`, eigenvalue `-1` of `magicRefl1Q`). -/
def magicEigenVec (s : Fin 2) : Fin 2 → ℂ :=
  fun x =>
    if x = 0 then ((Real.sqrt 2 : ℂ))⁻¹
    else (if s = 0 then (1 : ℂ) else -1) * ((1 + Complex.I) / 2)

theorem isUnitVec_magicEigenVec (s : Fin 2) : IsUnitVec (magicEigenVec s) := by
  unfold IsUnitVec
  rw [Fin.sum_univ_two]
  have h0 : ‖((Real.sqrt 2 : ℂ))⁻¹‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 : ‖(1 + Complex.I) / (2 : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm, Complex.normSq_apply]
    simp; norm_num
  rcases fin2_eq_zero_or_one s with rfl | rfl
  · have hm0 : magicEigenVec 0 0 = ((Real.sqrt 2 : ℂ))⁻¹ := rfl
    have hm1 : magicEigenVec 0 1 = (1 + Complex.I) / 2 := by
      unfold magicEigenVec; simp
    rw [hm0, hm1, h0, h1]; norm_num
  · have hm0 : magicEigenVec 1 0 = ((Real.sqrt 2 : ℂ))⁻¹ := rfl
    have hm1 : magicEigenVec 1 1 = -((1 + Complex.I) / 2) := by
      unfold magicEigenVec; simp
    rw [hm0, hm1, norm_neg, h0, h1]; norm_num

theorem condMat_magicRefl1Q_mulVec_magicEigenVec (c s : Fin 2) :
    condMat magicRefl1Q c *ᵥ magicEigenVec s =
      (if c = 1 ∧ s = 1 then (-1 : ℂ) else 1) • magicEigenVec s := by
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * 2 = 1 := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = (1 : ℝ) := by
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hne]; linarith
    simpa using congrArg (fun r : ℝ => (r : ℂ)) hr
  have hI : (1 - Complex.I) * (1 + Complex.I) = (2 : ℂ) := by
    calc (1 - Complex.I) * (1 + Complex.I) = 1 - Complex.I ^ 2 := by ring
    _ = 2 := by rw [Complex.I_sq]; ring
  funext x
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases c <;> fin_cases s <;> fin_cases x <;>
    simp [condMat, magicRefl1Q, magicEigenVec, Matrix.one_apply]
  · calc
      ((Real.sqrt 2 : ℂ))⁻¹ * (1 - Complex.I) * ((1 + Complex.I) / 2)
        = ((Real.sqrt 2 : ℂ))⁻¹ * (((1 - Complex.I) * (1 + Complex.I)) / 2) := by ring
      _ = ((Real.sqrt 2 : ℂ))⁻¹ := by rw [hI]; ring
  · calc
      ((Real.sqrt 2 : ℂ))⁻¹ * (1 + Complex.I) * ((Real.sqrt 2 : ℂ))⁻¹
        = (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * 2) * ((1 + Complex.I) / 2) := by ring
      _ = (1 + Complex.I) / 2 := by rw [hsq]; ring
  · calc
      ((Real.sqrt 2 : ℂ))⁻¹ * (1 - Complex.I) * ((1 + Complex.I) / 2)
        = ((Real.sqrt 2 : ℂ))⁻¹ * (((1 - Complex.I) * (1 + Complex.I)) / 2) := by ring
      _ = ((Real.sqrt 2 : ℂ))⁻¹ := by rw [hI]; ring
  · calc
      ((Real.sqrt 2 : ℂ))⁻¹ * (1 + Complex.I) * ((Real.sqrt 2 : ℂ))⁻¹
        = (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ * 2) * ((1 + Complex.I) / 2) := by ring
      _ = (1 + Complex.I) / 2 := by rw [hsq]; ring

end

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
