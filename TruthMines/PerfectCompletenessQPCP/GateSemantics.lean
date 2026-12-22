module

public import TruthMines.PerfectCompletenessQPCP.JordanAmplification

/-!
# Binary Index Bijections, Path-Probability Conservation, and Elementary Gate Unitarity

Establishes the foundational algebraic and unitary properties connecting `Defs.lean` and
`JordanAmplification.lean` to the explicit circuit compiler:

1. **Little-Endian Binary Bijection (`bitVecToNat_natToBitVec`, `natToBitVec_bitVecToNat`)**:
   `bitVecToNat` and `natToBitVec L` form mutual inverses between `QubitBasis L` and `{m // m < 2^L}`.
2. **Duplicate-Free Adaptive Probability Conservation (`sum_adaptivePrefixOp_conjTranspose_mul`,
   `acceptProb_add_rejectProb_eq_one`, `sum_dummyPathProb_eq_one`)**:
   Under `ValidDistinctQueries V`, the path operators `adaptivePrefixOp V q _ wires` satisfy the
   completeness relation `∑ wires, P_wiresᴴ * P_wires = 1`, ensuring `V.acceptProb ξ + V.rejectProb ξ = 1`
   on every density matrix `ξ` and `∑ wires, dummyPathProb V wires = 1`.
3. **Zero-Rejection Kernel Characterization (`adaptiveOutcomeOp_false_mulVec_eq_zero`)**:
   Whenever `ValidDistinctQueries V`, `IsDensityMatrix ξ`, and `V.acceptProb ξ = 1`, every
   positive-eigenvalue eigenvector of `ξ` lies in `ker(adaptiveOutcomeOp V wires false)` for every
   distinct path `wires : Fin q ↪ Fin M`.
4. **Unitarity of `TemplateStep` and `UnivGate` Circuits**:
   Every `TemplateCircuit` and every `UnivGate` circuit evaluates to a unitary matrix, equipping
   `GateAdaptiveVerifier` and `GateNonAdaptiveVerifier` with canonical `.toVerifier` semantics.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## 1. Little-Endian Binary Bijection (`bitVecToNat` / `natToBitVec`) -/

theorem bitVecToNat_natToBitVec {L m : ℕ} (hm : m < 2 ^ L) :
    bitVecToNat (natToBitVec L m) = m := by
  induction L generalizing m with
  | zero =>
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      simp [bitVecToNat]
  | succ n ih =>
      unfold bitVecToNat
      rw [Fin.sum_univ_succ]
      have h0 : (if (natToBitVec (n + 1) m) 0 then 2 ^ (0 : Fin (n + 1)).val else 0) = m % 2 := by
        change (if m.testBit 0 then 1 else 0) = m % 2
        rw [Nat.testBit_zero]
        by_cases hmod : m % 2 = 1
        · simp [hmod]
        · have hmod0 : m % 2 = 0 := by omega
          simp [hmod0]
      have htail : (∑ i : Fin n, if (natToBitVec (n + 1) m) i.succ then 2 ^ (i.succ : ℕ) else 0) =
          2 * bitVecToNat (natToBitVec n (m / 2)) := by
        unfold bitVecToNat
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have htb : (natToBitVec (n + 1) m) i.succ = (natToBitVec n (m / 2)) i :=
          Nat.testBit_succ m i.val
        have hval : (i.succ : ℕ) = i.val + 1 := rfl
        rw [htb, hval]
        cases hbi : (natToBitVec n (m / 2)) i <;> simp [Nat.pow_succ, Nat.mul_comm]
      have hdiv : m / 2 < 2 ^ n := by
        rw [Nat.pow_succ] at hm
        omega
      rw [h0, htail, ih hdiv]
      omega

theorem natToBitVec_bitVecToNat {L : ℕ} (b : QubitBasis L) :
    natToBitVec L (bitVecToNat b) = b := by
  induction L with
  | zero =>
      funext k
      exact Fin.elim0 k
  | succ n ih =>
      have hsplit : bitVecToNat b =
          (if b 0 then 1 else 0) + 2 * bitVecToNat (fun i : Fin n => b i.succ) := by
        unfold bitVecToNat
        rw [Fin.sum_univ_succ]
        have h0 : (if b 0 then 2 ^ (0 : Fin (n + 1)).val else 0) = if b 0 then 1 else 0 := rfl
        rw [h0]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hval : (i.succ : ℕ) = i.val + 1 := rfl
        rw [hval]
        cases hbi : b i.succ <;> simp [hbi, Nat.pow_succ, Nat.mul_comm]
      funext k
      refine Fin.cases ?_ ?_ k
      · change (bitVecToNat b).testBit 0 = b 0
        rw [hsplit, Nat.testBit_zero]
        cases hb0 : b 0 <;> simp
      · intro i
        change (bitVecToNat b).testBit (i.val + 1) = b i.succ
        rw [Nat.testBit_succ]
        have hdiv : bitVecToNat b / 2 = bitVecToNat (fun j : Fin n => b j.succ) := by
          rw [hsplit]
          cases hb0 : b 0
          · simp
          · simp; omega
        rw [hdiv]
        exact congrFun (ih (fun j : Fin n => b j.succ)) i

theorem bitVecToNat_injective {L : ℕ} :
    Function.Injective (@bitVecToNat L) := by
  intro a b hab
  have h := congrArg (natToBitVec L) hab
  rwa [natToBitVec_bitVecToNat, natToBitVec_bitVecToNat] at h

/-! ## 2. Completeness Relation for `adaptivePrefixOp` Under `ValidDistinctQueries` -/

/-- Extend an injective `t`-tuple `prev : Fin t ↪ Fin M` by a fresh final element `last : Fin M`. -/
def snocWires {t M : ℕ} (prev : Fin t ↪ Fin M) (last : Fin M)
    (hfresh : ∀ s : Fin t, prev s ≠ last) : Fin (t + 1) ↪ Fin M where
  toFun i :=
    if h : i.val < t then prev ⟨i.val, h⟩ else last
  inj' a b hab := by
    dsimp at hab
    by_cases ha : a.val < t <;> by_cases hb : b.val < t
    · simp only [ha, hb, ↓reduceDIte] at hab
      have h' := prev.injective hab
      exact Fin.ext (Fin.mk.inj h')
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact False.elim (hfresh ⟨a.val, ha⟩ hab)
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact False.elim (hfresh ⟨b.val, hb⟩ hab.symm)
    · have ha_eq : a.val = t := by omega
      have hb_eq : b.val = t := by omega
      exact Fin.ext (ha_eq.trans hb_eq.symm)

lemma snocWires_apply_lt {t M : ℕ} (prev : Fin t ↪ Fin M) (last : Fin M)
    (hfresh : ∀ s : Fin t, prev s ≠ last) (i : Fin (t + 1)) (hi : i.val < t) :
    snocWires prev last hfresh i = prev ⟨i.val, hi⟩ := by
  change (if h : i.val < t then prev ⟨i.val, h⟩ else last) = prev ⟨i.val, hi⟩
  simp [hi]

@[simp]
lemma prefixWires_snocWires {t M : ℕ} (prev : Fin t ↪ Fin M) (last : Fin M)
    (hfresh : ∀ s : Fin t, prev s ≠ last) :
    prefixWires (Nat.le_succ t) (snocWires prev last hfresh) = prev := by
  refine Function.Embedding.ext fun s => ?_
  exact snocWires_apply_lt prev last hfresh ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩ s.isLt

@[simp]
lemma snocWires_last {t M : ℕ} (prev : Fin t ↪ Fin M) (last : Fin M)
    (hfresh : ∀ s : Fin t, prev s ≠ last) :
    snocWires prev last hfresh ⟨t, Nat.lt_succ_self t⟩ = last := by
  change (if h : t < t then prev ⟨t, h⟩ else last) = last
  simp

theorem sum_adaptivePrefixOp_conjTranspose_mul {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V) :
    ∀ (t : ℕ) (ht : t ≤ q),
      (∑ wires : Fin t ↪ Fin M,
        (adaptivePrefixOp V t ht wires)ᴴ * (adaptivePrefixOp V t ht wires)) = 1
  | 0, h0 => by
      let e0 : Fin 0 ↪ Fin M := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
      have hcard : ∀ wires : Fin 0 ↪ Fin M, wires = e0 := by
        intro wires; ext a; exact Fin.elim0 a
      have huniv : (Finset.univ : Finset (Fin 0 ↪ Fin M)) = {e0} := by
        ext wires
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact hcard wires
      rw [huniv, Finset.sum_singleton]
      ext x y
      rw [Matrix.mul_apply]
      have hterm : ∀ p : AdaptiveWorkspace L w × QubitBasis M,
          (adaptivePrefixOp V 0 h0 e0)ᴴ x p * adaptivePrefixOp V 0 h0 e0 p y =
          if p = (initAdaptiveWorkspace L w, x) then
            (if x = y then 1 else 0)
          else 0 := by
        rintro ⟨ws, z⟩
        change star (if ws = initAdaptiveWorkspace L w ∧ z = x then (1 : ℂ) else 0) *
            (if ws = initAdaptiveWorkspace L w ∧ z = y then 1 else 0) = _
        by_cases hws : ws = initAdaptiveWorkspace L w <;> by_cases hzx : z = x
        · subst hws; subst hzx
          by_cases hzy : z = y <;> simp [hzy]
        · simp [hws, hzx]
        · simp [hws, hzx]
        · simp [hws, hzx]
      simp_rw [hterm, Finset.sum_ite_eq' Finset.univ (initAdaptiveWorkspace L w, x)]
      simp [Matrix.one_apply]
  | t + 1, ht => by
      have hlt : t < q := Nat.lt_of_succ_le ht
      have ih := sum_adaptivePrefixOp_conjTranspose_mul V hvalid t (Nat.le_of_lt hlt)
      -- Partition `wires : Fin (t + 1) ↪ Fin M` by `prev = prefixWires (Nat.le_succ t) wires` and `b = natToBitVec L (wires last)`.
      have hidx_complete :
          (∑ b : QubitBasis L,
            ((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ))ᴴ *
            ((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ))) = 1 := by
        ext ⟨ws₁, x₁⟩ ⟨ws₂, x₂⟩
        rw [Matrix.sum_apply]
        have hdiag_b : ∀ b : QubitBasis L,
            (((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ))ᴴ *
             ((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)))
               (ws₁, x₁) (ws₂, x₂) =
            if (ws₁, x₁) = (ws₂, x₂) ∧ ws₁.1 = b then 1 else 0 := by
          intro b
          have hd : ((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) =
              Matrix.diagonal (fun p : AdaptiveWorkspace L w × QubitBasis M =>
                if p.1.1 = b then (1 : ℂ) else 0) := by
            ext ⟨wsa, xa⟩ ⟨wsb, xb⟩
            dsimp [Matrix.kroneckerMap, adaptiveIdxProj]
            by_cases hw : wsa = wsb <;> by_cases hx : xa = xb
            · subst hw; subst hx; simp
            · simp [hw, hx]
            · simp [Matrix.one_apply, hw, hx]
            · simp [hw, hx]
          rw [hd, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
          by_cases heq : (ws₁, x₁) = (ws₂, x₂)
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            by_cases hb : ws₁.1 = b <;> simp [hb]
          · simp [heq]
        simp_rw [hdiag_b]
        by_cases heq : (ws₁, x₁) = (ws₂, x₂)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          simp
        · simp [heq]
      have hstep_prev : ∀ prev : Fin t ↪ Fin M,
          (∑ b : QubitBasis L,
            let A := ((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
              embedLocalOp prev (V.stage ⟨t, Nat.lt_succ_of_lt hlt⟩) *
              adaptivePrefixOp V t (Nat.le_of_lt hlt) prev
            Aᴴ * A) =
          (adaptivePrefixOp V t (Nat.le_of_lt hlt) prev)ᴴ *
            (adaptivePrefixOp V t (Nat.le_of_lt hlt) prev) := by
        intro prev
        set Pt := adaptivePrefixOp V t (Nat.le_of_lt hlt) prev
        set Ut := embedLocalOp prev (V.stage ⟨t, Nat.lt_succ_of_lt hlt⟩)
        have hUt : Utᴴ * Ut = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff'.mp (embedLocalOp_mem_unitaryGroup prev (V.stage_unitary _))
        have hterm : ∀ b : QubitBasis L,
            ((((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) * Ut * Pt)ᴴ *
             (((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) * Ut * Pt)) =
            (Ut * Pt)ᴴ *
              (((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ))ᴴ *
               ((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ))) *
              (Ut * Pt) := by
          intro b
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        dsimp only
        simp_rw [hterm]
        have hsum_rect :
            ∀ (S : Finset (QubitBasis L)),
            (∑ x ∈ S,
              (Ut * Pt)ᴴ *
                (((adaptiveIdxProj L w x) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ))ᴴ *
                 ((adaptiveIdxProj L w x) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ))) *
              (Ut * Pt)) =
            (Ut * Pt)ᴴ *
              (∑ x ∈ S,
                ((adaptiveIdxProj L w x) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ))ᴴ *
                ((adaptiveIdxProj L w x) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ))) *
              (Ut * Pt) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert b s hb ihs =>
              rw [Finset.sum_insert hb, Finset.sum_insert hb, ihs,
                Matrix.mul_add, Matrix.add_mul]
        rw [hsum_rect Finset.univ, hidx_complete, Matrix.mul_one]
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Utᴴ Ut Pt,
          hUt, Matrix.one_mul]
      -- Match the nonzero terms of `∑ prev, ∑ b` bijectively with `wires : Fin (t + 1) ↪ Fin M`.
      rw [← ih, ← Finset.sum_congr rfl (fun prev _ => hstep_prev prev)]
      symm
      -- Fiberwise decomposition over `prev = prefixWires (Nat.le_succ t) wires`.
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun wires : Fin (t + 1) ↪ Fin M => prefixWires (Nat.le_succ t) wires)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun prev _ => ?_
      let validB : Finset (QubitBasis L) :=
        Finset.univ.filter fun b : QubitBasis L =>
          bitVecToNat b < M ∧ ∀ s : Fin t, (prev s).val ≠ bitVecToNat b
      have hdrop_invalid :
          (∑ b : QubitBasis L,
            ((((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
              embedLocalOp prev (V.stage ⟨t, Nat.lt_succ_of_lt hlt⟩) *
              adaptivePrefixOp V t (Nat.le_of_lt hlt) prev)ᴴ *
             (((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
              embedLocalOp prev (V.stage ⟨t, Nat.lt_succ_of_lt hlt⟩) *
              adaptivePrefixOp V t (Nat.le_of_lt hlt) prev))) =
          ∑ b ∈ validB,
            ((((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
              embedLocalOp prev (V.stage ⟨t, Nat.lt_succ_of_lt hlt⟩) *
              adaptivePrefixOp V t (Nat.le_of_lt hlt) prev)ᴴ *
             (((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
              embedLocalOp prev (V.stage ⟨t, Nat.lt_succ_of_lt hlt⟩) *
              adaptivePrefixOp V t (Nat.le_of_lt hlt) prev)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hbnot => ?_
        have hbad : M ≤ bitVecToNat b ∨ ∃ s : Fin t, (prev s).val = bitVecToNat b := by
          simp only [validB, Finset.mem_filter, Finset.mem_univ, true_and] at hbnot
          by_cases hltM : bitVecToNat b < M
          · right
            by_contra hno
            apply hbnot
            exact ⟨hltM, fun s hs => hno ⟨s, hs⟩⟩
          · exact Or.inl (Nat.le_of_not_lt hltM)
        have hzero := hvalid.2 t hlt prev b hbad
        rw [hzero, Matrix.mul_zero]
      rw [hdrop_invalid]
      refine Finset.sum_bij
        (fun (b : QubitBasis L) (hb : b ∈ validB) =>
          have hb' := (Finset.mem_filter.mp hb).2
          snocWires prev ⟨bitVecToNat b, hb'.1⟩ (fun s hs => hb'.2 s (congrArg Fin.val hs)))
        ?_ ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact prefixWires_snocWires _ _ _
      · intro b₁ hb₁ b₂ hb₂ heq
        have hlast := congrArg (fun f : Fin (t + 1) ↪ Fin M => (f ⟨t, Nat.lt_succ_self t⟩).val) heq
        simp only [snocWires_last] at hlast
        exact bitVecToNat_injective hlast
      · intro wires hwires
        have hprev_eq : prefixWires (Nat.le_succ t) wires = prev :=
          (Finset.mem_filter.mp hwires).2
        let lastIdx := wires ⟨t, Nat.lt_succ_self t⟩
        let b := natToBitVec L lastIdx.val
        have hbnat : bitVecToNat b = lastIdx.val :=
          bitVecToNat_natToBitVec (Nat.lt_of_lt_of_le lastIdx.isLt V.hML)
        have hb_mem : b ∈ validB := by
          simp only [validB, Finset.mem_filter, Finset.mem_univ, true_and, hbnat]
          refine ⟨lastIdx.isLt, fun s hs => ?_⟩
          rw [← hprev_eq] at hs
          dsimp [prefixWires, lastIdx] at hs
          have hinj := wires.injective (Fin.ext hs)
          have hval := congrArg Fin.val hinj
          exact Nat.ne_of_lt s.isLt hval
        refine ⟨b, hb_mem, ?_⟩
        refine Function.Embedding.ext fun i => ?_
        by_cases hi : i.val < t
        · rw [snocWires_apply_lt _ _ _ i hi, ← hprev_eq]
          rfl
        · have hilt : i.val < t + 1 := i.isLt
          have hi_eq : i = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext (by dsimp; omega)
          subst hi_eq
          rw [snocWires_last]
          exact Fin.ext hbnat
      · intro b hb
        have hb' := (Finset.mem_filter.mp hb).2
        have hpw := prefixWires_snocWires prev ⟨bitVecToNat b, hb'.1⟩
          (fun s hs => hb'.2 s (congrArg Fin.val hs))
        have hlast := snocWires_last prev ⟨bitVecToNat b, hb'.1⟩
          (fun s hs => hb'.2 s (congrArg Fin.val hs))
        have hb_eq : natToBitVec L
            ((snocWires prev ⟨bitVecToNat b, hb'.1⟩
              (fun s hs => hb'.2 s (congrArg Fin.val hs)) ⟨t, Nat.lt_succ_self t⟩).val) = b := by
          rw [hlast]
          exact natToBitVec_bitVecToNat b
        dsimp only [adaptivePrefixOp]
        rw [hpw, hb_eq]

/-- For every adaptive verifier satisfying `ValidDistinctQueries`, every `wires : Fin q ↪ Fin M`,
and every matrix `ξ`, `pathOutcomeProb ξ wires true + pathOutcomeProb ξ wires false = pathProb ξ wires`. -/
theorem pathOutcomeProb_true_add_false {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L)
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) (wires : Fin q ↪ Fin M) :
    V.pathOutcomeProb ξ wires true + V.pathOutcomeProb ξ wires false = V.pathProb ξ wires := by
  set P := adaptivePrefixOp V q (le_refl q) wires
  set Uq := embedLocalOp wires (V.stage ⟨q, Nat.lt_succ_self q⟩)
  set Pf : Matrix (AdaptiveWorkspace L w × QubitBasis M)
      (AdaptiveWorkspace L w × QubitBasis M) ℂ :=
    (adaptiveOutProj L w false) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)
  set Pt : Matrix (AdaptiveWorkspace L w × QubitBasis M)
      (AdaptiveWorkspace L w × QubitBasis M) ℂ :=
    (adaptiveOutProj L w true) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)
  have hUq_unit : Uqᴴ * Uq = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (embedLocalOp_mem_unitaryGroup wires (V.stage_unitary _))
  have hPf_diag : Pf = Matrix.diagonal (fun p : AdaptiveWorkspace L w × QubitBasis M =>
      if p.1.2.1 = false then (1 : ℂ) else 0) := by
    ext ⟨ws₁, x₁⟩ ⟨ws₂, x₂⟩
    dsimp [Pf, Matrix.kroneckerMap, adaptiveOutProj]
    by_cases hw : ws₁ = ws₂ <;> by_cases hx : x₁ = x₂
    · subst hw; subst hx; simp
    · simp [hw, hx]
    · simp [Matrix.one_apply, hw, hx]
    · simp [hw, hx]
  have hPt_diag : Pt = Matrix.diagonal (fun p : AdaptiveWorkspace L w × QubitBasis M =>
      if p.1.2.1 = true then (1 : ℂ) else 0) := by
    ext ⟨ws₁, x₁⟩ ⟨ws₂, x₂⟩
    dsimp [Pt, Matrix.kroneckerMap, adaptiveOutProj]
    by_cases hw : ws₁ = ws₂ <;> by_cases hx : x₁ = x₂
    · subst hw; subst hx; simp
    · simp [hw, hx]
    · simp [Matrix.one_apply, hw, hx]
    · simp [hw, hx]
  have hP_sum : Ptᴴ * Pt + Pfᴴ * Pf = 1 := by
    rw [hPt_diag, hPf_diag, Matrix.diagonal_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext p r
    by_cases hpr : p = r
    · subst hpr
      rcases p with ⟨⟨_, out, _⟩, _⟩
      cases out <;> simp
    · simp [hpr]
  set Af := adaptiveOutcomeOp V wires false
  set At := adaptiveOutcomeOp V wires true
  have hsum_op : Atᴴ * At + Afᴴ * Af = Pᴴ * P := by
    have hAf : Af = Pf * (Uq * P) := by dsimp [Af, adaptiveOutcomeOp, Pf, Uq, P]; rw [Matrix.mul_assoc]
    have hAt : At = Pt * (Uq * P) := by dsimp [At, adaptiveOutcomeOp, Pt, Uq, P]; rw [Matrix.mul_assoc]
    calc
      Atᴴ * At + Afᴴ * Af
          = (Uq * P)ᴴ * (Ptᴴ * Pt + Pfᴴ * Pf) * (Uq * P) := by
            rw [hAt, hAf, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_add,
              Matrix.add_mul]
            simp [Matrix.mul_assoc]
      _ = Pᴴ * (Uqᴴ * Uq) * P := by
            rw [hP_sum, Matrix.mul_one, Matrix.conjTranspose_mul]
            simp [Matrix.mul_assoc]
      _ = Pᴴ * P := by rw [hUq_unit, Matrix.mul_one]
  dsimp [AdaptiveQPCPVerifier.pathOutcomeProb, AdaptiveQPCPVerifier.pathProb]
  change (Atᴴ * At * ξ).trace.re + (Afᴴ * Af * ξ).trace.re = (Pᴴ * P * ξ).trace.re
  rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, hsum_op]

theorem sum_pathProb_eq_one {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V)
    {ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hξ : IsDensityMatrix ξ) :
    (∑ wires : Fin q ↪ Fin M, V.pathProb ξ wires) = 1 := by
  dsimp [AdaptiveQPCPVerifier.pathProb]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
    sum_adaptivePrefixOp_conjTranspose_mul V hvalid q (le_refl q), Matrix.one_mul, hξ.2]
  simp

theorem acceptProb_add_rejectProb_eq_one {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V)
    {ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hξ : IsDensityMatrix ξ) :
    V.acceptProb ξ + V.rejectProb ξ = 1 := by
  dsimp [AdaptiveQPCPVerifier.acceptProb, AdaptiveQPCPVerifier.rejectProb]
  rw [← Finset.sum_add_distrib]
  simp_rw [pathOutcomeProb_true_add_false]
  exact sum_pathProb_eq_one V hvalid hξ

theorem maximallyMixedState_isDensityMatrix (M : ℕ) :
    IsDensityMatrix (maximallyMixedState M) := by
  refine ⟨?_, ?_⟩
  · dsimp [maximallyMixedState]
    have hpos : (0 : ℝ) ≤ (1 : ℝ) / (2 ^ M : ℝ) := by positivity
    exact Matrix.PosSemidef.one.smul hpos
  · dsimp [maximallyMixedState]
    rw [Matrix.trace_smul, Matrix.trace_one]
    simp only [QubitBasis, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Complex.real_smul]
    push_cast
    have h2M : ((2 : ℂ) ^ M) ≠ 0 := by positivity
    field_simp [h2M]

theorem sum_dummyPathProb_eq_one {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V) :
    (∑ wires : Fin q ↪ Fin M, dummyPathProb V wires) = 1 :=
  sum_pathProb_eq_one V hvalid (maximallyMixedState_isDensityMatrix M)

theorem dummyPathProb_nonneg {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (wires : Fin q ↪ Fin M) :
    0 ≤ dummyPathProb V wires := by
  set P := adaptivePrefixOp V q (le_refl q) wires
  change 0 ≤ (Pᴴ * P * ((((1 : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ) • 1)).trace.re
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_nonneg (by positivity) ?_
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun p _ => ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul']
  norm_cast
  exact sq_nonneg _

theorem dummyPathProb_le_one {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V)
    (wires : Fin q ↪ Fin M) :
    dummyPathProb V wires ≤ 1 := by
  rw [← sum_dummyPathProb_eq_one V hvalid]
  exact Finset.single_le_sum (fun w' _ => dummyPathProb_nonneg V w') (Finset.mem_univ wires)

/-! ## 3. Zero-Rejection Kernel Characterization on `c = 1` Honest States -/

theorem pathOutcomeProb_nonneg {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L)
    {ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hξ : IsDensityMatrix ξ)
    (wires : Fin q ↪ Fin M) (accept : Bool) :
    0 ≤ V.pathOutcomeProb ξ wires accept := by
  dsimp [AdaptiveQPCPVerifier.pathOutcomeProb]
  set A := adaptiveOutcomeOp V wires accept
  let U : Matrix (QubitBasis M) (QubitBasis M) ℂ :=
    (hξ.1.isHermitian.eigenvectorUnitary : Matrix (QubitBasis M) (QubitBasis M) ℂ)
  let d : QubitBasis M → ℂ := fun m => ((hξ.1.isHermitian.eigenvalues m : ℝ) : ℂ)
  have hspec : ξ = U * Matrix.diagonal d * Uᴴ := hξ.1.isHermitian.spectral_theorem
  have hU_col : ∀ i m : QubitBasis M, U i m = (hξ.1.isHermitian.eigenvectorBasis m).ofLp i :=
    fun _ _ => rfl
  have hcyc : (Aᴴ * A * ξ).trace = (Matrix.diagonal d * (Uᴴ * (Aᴴ * A) * U)).trace := by
    rw [hspec]
    calc
      (Aᴴ * A * (U * Matrix.diagonal d * Uᴴ)).trace
          = ((Aᴴ * A * U) * (Matrix.diagonal d * Uᴴ)).trace := by simp [Matrix.mul_assoc]
      _ = ((Matrix.diagonal d * Uᴴ) * (Aᴴ * A * U)).trace := Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal d * (Uᴴ * (Aᴴ * A) * U)).trace := by simp [Matrix.mul_assoc]
  rw [hcyc, Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun m _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul]
  have hev : 0 ≤ hξ.1.isHermitian.eigenvalues m := hξ.1.eigenvalues_nonneg m
  let vm := (hξ.1.isHermitian.eigenvectorBasis m).ofLp
  have hentry : (Uᴴ * (Aᴴ * A) * U) m m = star (A *ᵥ vm) ⬝ᵥ (A *ᵥ vm) := by
    have h1 : (Uᴴ * (Aᴴ * A) * U) m m = ((A * U)ᴴ * (A * U)) m m := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply]
    simp only [dotProduct, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.mulVec,
      Pi.star_apply, hU_col, vm]
  rw [hentry]
  have hnorm_re : (star (A *ᵥ vm) ⬝ᵥ (A *ᵥ vm)).re =
      ∑ p : AdaptiveWorkspace L w × QubitBasis M, ‖(A *ᵥ vm) p‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.conj_mul']
    norm_cast
  have hmul : (d m * (star (A *ᵥ vm) ⬝ᵥ (A *ᵥ vm))).re =
      hξ.1.isHermitian.eigenvalues m * (star (A *ᵥ vm) ⬝ᵥ (A *ᵥ vm)).re := by
    dsimp [d]; simp [Complex.mul_re]
  rw [hmul, hnorm_re]
  exact mul_nonneg hev (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- If `V.acceptProb ξ = 1` on a density matrix `ξ` under `ValidDistinctQueries V`, then for every
path `wires : Fin q ↪ Fin M` and every positive-eigenvalue eigenvector `e_m` of `ξ`,
`adaptiveOutcomeOp V wires false *ᵥ e_m = 0`. -/
theorem adaptiveOutcomeOp_false_mulVec_eq_zero {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V)
    {ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hξ : IsDensityMatrix ξ)
    (hacc : V.acceptProb ξ = 1) (wires : Fin q ↪ Fin M)
    (m : QubitBasis M) (hm : hξ.1.isHermitian.eigenvalues m ≠ 0) :
    adaptiveOutcomeOp V wires false *ᵥ (hξ.1.isHermitian.eigenvectorBasis m).ofLp = 0 := by
  have hrej0 : V.rejectProb ξ = 0 := by
    have hsum := acceptProb_add_rejectProb_eq_one V hvalid hξ
    linarith
  have hpath0 : V.pathOutcomeProb ξ wires false = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w' _ => pathOutcomeProb_nonneg V hξ w' false)).mp hrej0
    exact hall wires (Finset.mem_univ wires)
  dsimp [AdaptiveQPCPVerifier.pathOutcomeProb] at hpath0
  set A := adaptiveOutcomeOp V wires false
  let U : Matrix (QubitBasis M) (QubitBasis M) ℂ :=
    (hξ.1.isHermitian.eigenvectorUnitary : Matrix (QubitBasis M) (QubitBasis M) ℂ)
  let d : QubitBasis M → ℂ := fun k => ((hξ.1.isHermitian.eigenvalues k : ℝ) : ℂ)
  have hspec : ξ = U * Matrix.diagonal d * Uᴴ := hξ.1.isHermitian.spectral_theorem
  have hU_col : ∀ i k : QubitBasis M, U i k = (hξ.1.isHermitian.eigenvectorBasis k).ofLp i :=
    fun _ _ => rfl
  have hcyc : (Aᴴ * A * ξ).trace = (Matrix.diagonal d * ((A * U)ᴴ * (A * U))).trace := by
    rw [hspec]
    calc
      (Aᴴ * A * (U * Matrix.diagonal d * Uᴴ)).trace
          = ((Aᴴ * A * U) * (Matrix.diagonal d * Uᴴ)).trace := by simp [Matrix.mul_assoc]
      _ = ((Matrix.diagonal d * Uᴴ) * (Aᴴ * A * U)).trace := Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal d * ((A * U)ᴴ * (A * U))).trace := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hsum_eq :
      (Aᴴ * A * ξ).trace.re =
        ∑ k : QubitBasis M,
          hξ.1.isHermitian.eigenvalues k *
            (∑ p : AdaptiveWorkspace L w × QubitBasis M,
              ‖(A *ᵥ (hξ.1.isHermitian.eigenvectorBasis k).ofLp) p‖ ^ 2) := by
    rw [hcyc, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul]
    have hmul : (d k * ((A * U)ᴴ * (A * U)) k k).re =
        hξ.1.isHermitian.eigenvalues k * (((A * U)ᴴ * (A * U)) k k).re := by
      dsimp [d]; simp [Complex.mul_re]
    rw [hmul]
    congr 1
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hcolp : (A * U) p k = (A *ᵥ (hξ.1.isHermitian.eigenvectorBasis k).ofLp) p := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hU_col]
    rw [Matrix.conjTranspose_apply, hcolp, RCLike.star_def, Complex.conj_mul']
    norm_cast
  rw [hsum_eq] at hpath0
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg (hξ.1.eigenvalues_nonneg k) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
      hpath0 m (Finset.mem_univ m)
  have hsq_sum0 : (∑ p : AdaptiveWorkspace L w × QubitBasis M,
      ‖(A *ᵥ (hξ.1.isHermitian.eigenvectorBasis m).ofLp) p‖ ^ 2) = 0 :=
    (mul_eq_zero.mp hterm0).resolve_left hm
  ext p
  have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq_sum0 p
    (Finset.mem_univ p)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp0)

/-! ## 4. Unitarity of Elementary Universal Gates (`UnivGate`) and Circuit Templates (`TemplateStep`) -/

private lemma involMatrix_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    (σ : α → α) (hσ : ∀ x : α, σ (σ x) = x) :
    (Matrix.of fun x y : α => if x = σ y then (1 : ℂ) else 0) ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x z
  rw [Matrix.mul_apply]
  have hterm : ∀ y : α,
      (Matrix.of fun a b : α => if a = σ b then (1 : ℂ) else 0)ᴴ x y *
        (Matrix.of fun a b : α => if a = σ b then (1 : ℂ) else 0) y z =
      if y = σ x then (if σ x = σ z then 1 else 0) else 0 := by
    intro y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hy : y = σ x
    · subst hy; simp
    · simp [hy]
  simp_rw [hterm, Finset.sum_ite_eq' Finset.univ (σ x)]
  simp only [Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
  by_cases hxz : x = z
  · subst hxz; simp
  · have hne : σ x ≠ σ z := fun h => hxz (by rw [← hσ x, h, hσ z])
    simp [hxz, hne]

private lemma diagUnit_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℂ) (hd : ∀ x : α, star (d x) * d x = 1) :
    (Matrix.of fun x y : α => if x = y then d y else 0) ∈ Matrix.unitaryGroup α ℂ := by
  have heq : (Matrix.of fun x y : α => if x = y then d y else 0) = Matrix.diagonal d := by
    ext x y
    by_cases h : x = y <;> simp [h]
  rw [heq, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext x
  exact hd x

private lemma hadamardWire_mem_unitaryGroup {N : ℕ} (a : Fin N) :
    (Matrix.of fun x y : QubitBasis N =>
      if ∀ i : Fin N, i ≠ a → x i = y i then
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x a && y a then -1 else 1)
      else 0) ∈ Matrix.unitaryGroup (QubitBasis N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  set H : Matrix (QubitBasis N) (QubitBasis N) ℂ :=
    Matrix.of fun x y =>
      if ∀ i : Fin N, i ≠ a → x i = y i then
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x a && y a then -1 else 1)
      else 0
  have hH_entry : ∀ u v : QubitBasis N,
      H u v =
        if ∀ i : Fin N, i ≠ a → u i = v i then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if u a && v a then -1 else 1)
        else 0 := fun _ _ => rfl
  ext x z
  rw [Matrix.mul_apply]
  have hsub :
      (∑ y : QubitBasis N, Hᴴ x y * H y z) =
        Hᴴ x (updateWire x a false) * H (updateWire x a false) z +
        Hᴴ x (updateWire x a true) * H (updateWire x a true) z := by
    let pair : Finset (QubitBasis N) := {updateWire x a false, updateWire x a true}
    have hne_pair : updateWire x a false ≠ updateWire x a true := by
      intro h
      have ha := congrFun h a
      simp [updateWire] at ha
    rw [← Finset.sum_subset (Finset.subset_univ pair)]
    · exact Finset.sum_pair hne_pair
    · intro y _ hynot
      have hdiff : ¬ (∀ i : Fin N, i ≠ a → y i = x i) := by
        intro hall
        apply hynot
        cases hya : y a
        · have hy_eq : y = updateWire x a false := by
            funext i
            by_cases hia : i = a
            · subst hia; simp [updateWire, hya]
            · simp [updateWire, hia, hall i hia]
          exact Finset.mem_insert_self _ _ |> fun h => hy_eq ▸ h
        · have hy_eq : y = updateWire x a true := by
            funext i
            by_cases hia : i = a
            · subst hia; simp [updateWire, hya]
            · simp [updateWire, hia, hall i hia]
          have hmem : updateWire x a true ∈ pair := by simp [pair]
          exact hy_eq ▸ hmem
      have h0 : Hᴴ x y = 0 := by
        rw [Matrix.conjTranspose_apply, hH_entry,
          ite_eq_right_iff.mpr fun h => False.elim (hdiff h), star_zero]
      rw [h0, zero_mul]
  rw [hsub]
  have hsq2 : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  simp only [Matrix.conjTranspose_apply, hH_entry]
  by_cases hall_xz : ∀ i : Fin N, i ≠ a → x i = z i
  · have hf_x : ∀ i : Fin N, i ≠ a → updateWire x a false i = x i := fun i hi => by
      simp [updateWire, hi]
    have ht_x : ∀ i : Fin N, i ≠ a → updateWire x a true i = x i := fun i hi => by
      simp [updateWire, hi]
    have hf_z : ∀ i : Fin N, i ≠ a → updateWire x a false i = z i := fun i hi => by
      simp [updateWire, hi, hall_xz i hi]
    have ht_z : ∀ i : Fin N, i ≠ a → updateWire x a true i = z i := fun i hi => by
      simp [updateWire, hi, hall_xz i hi]
    rw [ite_eq_left_iff.mpr fun h => False.elim (h hf_x),
        ite_eq_left_iff.mpr fun h => False.elim (h hf_z),
        ite_eq_left_iff.mpr fun h => False.elim (h ht_x),
        ite_eq_left_iff.mpr fun h => False.elim (h ht_z)]
    have huf : updateWire x a false a = false := by simp [updateWire]
    have hut : updateWire x a true a = true := by simp [updateWire]
    rw [huf, hut]
    by_cases hxa_eq : x a = z a
    · have hxz : x = z := by
        funext i
        by_cases hia : i = a
        · subst hia; exact hxa_eq
        · exact hall_xz i hia
      subst hxz
      rw [Matrix.one_apply_eq]
      cases hxa : x a
      · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, mul_one,
          RCLike.star_def, Complex.conj_ofReal]
        linear_combination 2 * hsq2
      · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          mul_one, mul_neg, star_neg, RCLike.star_def, Complex.conj_ofReal]
        linear_combination 2 * hsq2
    · have hxz : x ≠ z := fun h => hxa_eq (congrFun h a)
      rw [Matrix.one_apply_ne hxz]
      cases hxa : x a <;> cases hza : z a
      · exact False.elim (hxa_eq (hxa.trans hza.symm))
      · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          mul_one, mul_neg, RCLike.star_def, Complex.conj_ofReal]
        ring
      · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          mul_one, mul_neg, star_neg, RCLike.star_def, Complex.conj_ofReal]
        ring
      · exact False.elim (hxa_eq (hxa.trans hza.symm))
  · have hxz : x ≠ z := fun h => hall_xz fun i _ => congrFun h i
    rw [Matrix.one_apply_ne hxz]
    have hnf : ¬ (∀ i : Fin N, i ≠ a → updateWire x a false i = z i) := by
      intro hf; apply hall_xz; intro i hi; simpa [updateWire, hi] using hf i hi
    have hnt : ¬ (∀ i : Fin N, i ≠ a → updateWire x a true i = z i) := by
      intro ht; apply hall_xz; intro i hi; simpa [updateWire, hi] using ht i hi
    rw [ite_eq_right_iff.mpr fun h => False.elim (hnf h),
        ite_eq_right_iff.mpr fun h => False.elim (hnt h), mul_zero, mul_zero, add_zero]

private lemma updateWire_invol_not {N : ℕ} (a : Fin N) (y : QubitBasis N) :
    updateWire (updateWire y a (!y a)) a (!(updateWire y a (!y a) a)) = y := by
  funext i
  by_cases h : i = a
  · subst h; simp [updateWire]
  · simp [updateWire, h]

private lemma updateWire_invol_cnot {N : ℕ} {ctrl targ : Fin N} (hne : ctrl ≠ targ)
    (y : QubitBasis N) :
    let y' := updateWire y targ (xor (y ctrl) (y targ))
    updateWire y' targ (xor (y' ctrl) (y' targ)) = y := by
  intro y'
  funext i
  by_cases h : i = targ
  · subst h
    have hc : y' ctrl = y ctrl := by simp [y', updateWire, hne]
    have ht : y' i = xor (y ctrl) (y i) := by simp [y', updateWire]
    simp [updateWire, hc, ht]
  · simp [y', updateWire, h]

private lemma updateWire_invol_toffoli {N : ℕ} {c₁ c₂ targ : Fin N}
    (h₁t : c₁ ≠ targ) (h₂t : c₂ ≠ targ) (y : QubitBasis N) :
    let y' := updateWire y targ (xor (y c₁ && y c₂) (y targ))
    updateWire y' targ (xor (y' c₁ && y' c₂) (y' targ)) = y := by
  intro y'
  funext i
  by_cases h : i = targ
  · subst h
    have hc₁ : y' c₁ = y c₁ := by simp [y', updateWire, h₁t]
    have hc₂ : y' c₂ = y c₂ := by simp [y', updateWire, h₂t]
    have ht : y' i = xor (y c₁ && y c₂) (y i) := by simp [y', updateWire]
    simp [updateWire, hc₁, hc₂, ht]
  · simp [y', updateWire, h]

theorem evalUnivGate_mem_unitaryGroup {N : ℕ} (g : UnivGate N) :
    evalUnivGate g ∈ Matrix.unitaryGroup (QubitBasis N) ℂ := by
  cases g with
  | hadamard a => exact hadamardWire_mem_unitaryGroup a
  | phaseS a =>
      refine diagUnit_mem_unitaryGroup _ fun x => ?_
      cases x a <;> simp [Complex.I_mul_I]
  | phaseSdg a =>
      refine diagUnit_mem_unitaryGroup _ fun x => ?_
      cases x a <;> simp [Complex.I_mul_I]
  | phaseT a =>
      refine diagUnit_mem_unitaryGroup _ fun x => ?_
      cases x a
      · simp
      · simp only [ ↓reduceIte, star_mul', star_add, star_one, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_I]
        have hsq2 : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
          push_cast; rfl
        have hI : ((1 : ℂ) - Complex.I) * (1 + Complex.I) = 2 := by
          calc
            ((1 : ℂ) - Complex.I) * (1 + Complex.I) = 1 - Complex.I * Complex.I := by ring
            _ = 2 := by rw [Complex.I_mul_I]; norm_num
        calc
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I)) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I))
              = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                  (((1 : ℂ) - Complex.I) * (1 + Complex.I)) := by ring
          _ = (1 / 2 : ℂ) * 2 := by rw [hsq2, hI]
          _ = 1 := by norm_num
  | phaseTdg a =>
      refine diagUnit_mem_unitaryGroup _ fun x => ?_
      cases x a
      · simp
      · simp only [↓reduceIte, star_mul', star_sub, star_one, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_I, sub_neg_eq_add]
        have hsq2 : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
          push_cast; rfl
        have hI : ((1 : ℂ) + Complex.I) * (1 - Complex.I) = 2 := by
          calc
            ((1 : ℂ) + Complex.I) * (1 - Complex.I) = 1 - Complex.I * Complex.I := by ring
            _ = 2 := by rw [Complex.I_mul_I]; norm_num
        calc
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I)) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I))
              = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                  (((1 : ℂ) + Complex.I) * (1 - Complex.I)) := by ring
          _ = (1 / 2 : ℂ) * 2 := by rw [hsq2, hI]
          _ = 1 := by norm_num
  | pauliX a => exact involMatrix_mem_unitaryGroup _ (updateWire_invol_not a)
  | pauliZ a =>
      refine diagUnit_mem_unitaryGroup _ fun x => ?_
      cases x a <;> simp
  | cnot ctrl targ hne => exact involMatrix_mem_unitaryGroup _ (updateWire_invol_cnot hne)
  | toffoli c₁ c₂ targ _ h₁t h₂t =>
      exact involMatrix_mem_unitaryGroup _ (updateWire_invol_toffoli h₁t h₂t)

theorem evalUnivCircuit_mem_unitaryGroup {N : ℕ} (C : List (UnivGate N)) :
    evalUnivCircuit C ∈ Matrix.unitaryGroup (QubitBasis N) ℂ := by
  unfold evalUnivCircuit
  suffices h : ∀ (acc : Matrix (QubitBasis N) (QubitBasis N) ℂ),
      acc ∈ Matrix.unitaryGroup (QubitBasis N) ℂ →
      C.foldl (fun a g => evalUnivGate g * a) acc ∈ Matrix.unitaryGroup (QubitBasis N) ℂ from
    h 1 (one_mem _)
  induction C with
  | nil => intro acc hacc; exact hacc
  | cons g rest ih =>
      intro acc hacc
      exact ih (evalUnivGate g * acc) (mul_mem (evalUnivGate_mem_unitaryGroup g) hacc)

/-- Canonical bit-flattening equivalence `QubitBasis (L + 1 + w + t) ≃ AdaptiveWorkspace L w × QubitBasis t`. -/
def decodeAdaptiveWiresEquiv (L w t : ℕ) :
    QubitBasis (L + 1 + w + t) ≃ (AdaptiveWorkspace L w × QubitBasis t) where
  toFun := decodeAdaptiveWires L w t
  invFun p k :=
    if h1 : k.val < L then p.1.1 ⟨k.val, h1⟩
    else if _ : k.val = L then p.1.2.1
    else if h3 : k.val < L + 1 + w then p.1.2.2 ⟨k.val - (L + 1), by omega⟩
    else p.2 ⟨k.val - (L + 1 + w), by omega⟩
  left_inv bits := by
    funext k
    dsimp [decodeAdaptiveWires]
    by_cases h1 : k.val < L
    · simp [h1]
    · by_cases h2 : k.val = L
      · have hk : (⟨L, by omega⟩ : Fin (L + 1 + w + t)) = k := Fin.ext (by dsimp; omega)
        simp [h2, hk]
      · by_cases h3 : k.val < L + 1 + w
        · have hk : (⟨L + 1 + (k.val - (L + 1)), by omega⟩ : Fin (L + 1 + w + t)) = k :=
            Fin.ext (by dsimp; omega)
          simp [h1, h2, h3, hk]
        · have hk : (⟨L + 1 + w + (k.val - (L + 1 + w)), by omega⟩ : Fin (L + 1 + w + t)) = k :=
            Fin.ext (by dsimp; omega)
          simp [h1, h2, h3, hk]
  right_inv := fun ⟨(idx, out, anc), pf⟩ => by
    dsimp [decodeAdaptiveWires]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · funext i; simp [i.isLt]
    · simp
    · funext j
      have h1 : ¬ (L + 1 + j.val < L) := by omega
      have h2 : ¬ (L + 1 + j.val = L) := by omega
      have h3 : L + 1 + j.val < L + 1 + w := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      exact congrArg anc (Fin.ext (by dsimp; omega))
    · funext r
      have h1 : ¬ (L + 1 + w + r.val < L) := by omega
      have h2 : ¬ (L + 1 + w + r.val = L) := by omega
      have h3 : ¬ (L + 1 + w + r.val < L + 1 + w) := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      exact congrArg pf (Fin.ext (by dsimp; omega))

/-- Canonical bit-flattening equivalence `QubitBasis (q' * L' + 1 + w') ≃ NAWorkspace q' L' w'`. -/
def decodeNAWorkspaceWiresEquiv (q' L' w' : ℕ) :
    QubitBasis (q' * L' + 1 + w') ≃ NAWorkspace q' L' w' where
  toFun := decodeNAWorkspaceWires q' L' w'
  invFun ws k :=
    if h1 : k.val < q' * L' then
      have hL_pos : 0 < L' := by
        by_contra h0
        have hL0 : L' = 0 := by omega
        have hmul0 : q' * L' = 0 := by rw [hL0, Nat.mul_zero]
        omega
      ws.1 ⟨k.val / L', (Nat.div_lt_iff_lt_mul hL_pos).mpr h1⟩ ⟨k.val % L', Nat.mod_lt _ hL_pos⟩
    else if _ : k.val = q' * L' then ws.2.1
    else ws.2.2 ⟨k.val - (q' * L' + 1), by omega⟩
  left_inv bits := by
    funext k
    dsimp [decodeNAWorkspaceWires]
    by_cases h1 : k.val < q' * L'
    · have hdm : k.val / L' * L' + k.val % L' = k.val := Nat.div_add_mod' k.val L'
      have hk : (⟨k.val / L' * L' + k.val % L', by omega⟩ : Fin (q' * L' + 1 + w')) = k :=
        Fin.ext (by dsimp; exact hdm)
      simp [h1, hk]
    · by_cases h2 : k.val = q' * L'
      · have hk : (⟨q' * L', by omega⟩ : Fin (q' * L' + 1 + w')) = k :=
          Fin.ext (by dsimp; omega)
        simp [h2, hk]
      · have hk : (⟨q' * L' + 1 + (k.val - (q' * L' + 1)), by omega⟩ : Fin (q' * L' + 1 + w')) = k :=
          Fin.ext (by dsimp; omega)
        simp [h1, h2, hk]
  right_inv ws := by
    rcases ws with ⟨idx, out, anc⟩
    dsimp [decodeNAWorkspaceWires]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext a i
      have hlt : a.val * L' + i.val < q' * L' := by
        have ha : a.val + 1 ≤ q' := a.isLt
        have hmul : a.val * L' + L' ≤ q' * L' := by
          simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right L' ha
        omega
      have hL_pos : 0 < L' := Nat.zero_lt_of_lt i.isLt
      have hdiv : (a.val * L' + i.val) / L' = a.val := by
        rw [Nat.mul_comm a.val L', Nat.mul_add_div hL_pos, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
      have hmod : (a.val * L' + i.val) % L' = i.val := by
        rw [Nat.mul_comm a.val L', Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      simp [hlt, hdiv, hmod]
    · simp
    · funext j
      have h1 : ¬ (q' * L' + 1 + j.val < q' * L') := by omega
      have h2 : ¬ (q' * L' + 1 + j.val = q' * L') := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg anc (Fin.ext (by dsimp; omega))

/-- Canonical bit-flattening equivalence `QubitBasis (q' * L' + 1 + w' + q') ≃ NAWorkspace q' L' w' × QubitBasis q'`. -/
def decodeNAVerifyWiresEquiv (q' L' w' : ℕ) :
    QubitBasis (q' * L' + 1 + w' + q') ≃ (NAWorkspace q' L' w' × QubitBasis q') where
  toFun := decodeNAVerifyWires q' L' w'
  invFun p k :=
    if h : k.val < q' * L' + 1 + w' then
      (decodeNAWorkspaceWiresEquiv q' L' w').symm p.1 ⟨k.val, h⟩
    else
      p.2 ⟨k.val - (q' * L' + 1 + w'), by omega⟩
  left_inv bits := by
    funext k
    by_cases h : k.val < q' * L' + 1 + w'
    · simp only [h, ↓reduceDIte]
      let sub : QubitBasis (q' * L' + 1 + w') := fun idx => bits ⟨idx.val, by omega⟩
      have heq : (decodeNAWorkspaceWiresEquiv q' L' w').symm
          (decodeNAWorkspaceWires q' L' w' sub) = sub :=
        (decodeNAWorkspaceWiresEquiv q' L' w').left_inv sub
      exact congrFun heq ⟨k.val, h⟩
    · simp only [h, ↓reduceDIte, decodeNAVerifyWires]
      exact congrArg bits (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨ws, pf⟩
    refine Prod.ext ?_ ?_
    · change decodeNAWorkspaceWires q' L' w' (fun idx : Fin (q' * L' + 1 + w') =>
        if h : idx.val < q' * L' + 1 + w' then
          (decodeNAWorkspaceWiresEquiv q' L' w').symm ws ⟨idx.val, h⟩
        else pf ⟨idx.val - (q' * L' + 1 + w'), by omega⟩) = ws
      have hfn : (fun idx : Fin (q' * L' + 1 + w') =>
          if h : idx.val < q' * L' + 1 + w' then
            (decodeNAWorkspaceWiresEquiv q' L' w').symm ws ⟨idx.val, h⟩
          else pf ⟨idx.val - (q' * L' + 1 + w'), by omega⟩) =
          (decodeNAWorkspaceWiresEquiv q' L' w').symm ws := by
        funext idx; simp [idx.isLt]
      rw [hfn]
      exact (decodeNAWorkspaceWiresEquiv q' L' w').right_inv ws
    · funext r
      change (if h : q' * L' + 1 + w' + r.val < q' * L' + 1 + w' then
          (decodeNAWorkspaceWiresEquiv q' L' w').symm ws ⟨q' * L' + 1 + w' + r.val, h⟩
        else pf ⟨q' * L' + 1 + w' + r.val - (q' * L' + 1 + w'), by omega⟩) = pf r
      have h : ¬ (q' * L' + 1 + w' + r.val < q' * L' + 1 + w') := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg pf (Fin.ext (by dsimp; omega))

theorem evalTemplateStep_mem_unitaryGroup {M q w L N : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (step : TemplateStep q L w N) :
    evalTemplateStep V step ∈ Matrix.unitaryGroup (QubitBasis N) ℂ := by
  cases step with
  | hadamard a => exact hadamardWire_mem_unitaryGroup a
  | pauliX a => exact involMatrix_mem_unitaryGroup _ (updateWire_invol_not a)
  | pauliZ a =>
      refine diagUnit_mem_unitaryGroup _ fun x => ?_
      cases x a <;> simp
  | cnot ctrl targ hne => exact involMatrix_mem_unitaryGroup _ (updateWire_invol_cnot hne)
  | toffoli c₁ c₂ targ _ h₁t h₂t =>
      exact involMatrix_mem_unitaryGroup _ (updateWire_invol_toffoli h₁t h₂t)
  | ctrlStage t invert ctrl wires hdisj =>
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      set Uraw := if invert then (V.stage t)ᴴ else V.stage t
      have hUraw : Urawᴴ * Uraw = 1 := by
        have hVt := V.stage_unitary t
        by_cases hinv : invert
        · simp only [Uraw, hinv, ↓reduceIte, Matrix.conjTranspose_conjTranspose]
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hVt
        · simp only [Uraw, hinv, Bool.false_eq_true, ↓reduceIte]
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hVt
      let ctrlC : ComplWires wires := ⟨ctrl, hdisj⟩
      -- Evaluate `evalTemplateStep` cleanly on `mergeWires wires u v`.
      have happly : ∀ (u₁ u₂ : QubitBasis (L + 1 + w + t.val))
          (v₁ v₂ : ComplWires wires → Bool),
          evalTemplateStep V (.ctrlStage t invert ctrl wires hdisj)
              (mergeWires wires u₁ v₁) (mergeWires wires u₂ v₂) =
            if v₁ = v₂ then
              if v₂ ctrlC then
                Uraw (decodeAdaptiveWires L w t.val u₁) (decodeAdaptiveWires L w t.val u₂)
              else
                if u₁ = u₂ then 1 else 0
            else 0 := by
        intro u₁ u₂ v₁ v₂
        dsimp [evalTemplateStep]
        have hctrl1 : mergeWires wires u₁ v₁ ctrl = v₁ ctrlC := mergeWires_compl wires u₁ v₁ ctrlC
        have hctrl2 : mergeWires wires u₂ v₂ ctrl = v₂ ctrlC := mergeWires_compl wires u₂ v₂ ctrlC
        have hu1 : (fun i => mergeWires wires u₁ v₁ (wires i)) = u₁ := by
          funext i; exact mergeWires_wires wires u₁ v₁ i
        have hu2 : (fun i => mergeWires wires u₂ v₂ (wires i)) = u₂ := by
          funext i; exact mergeWires_wires wires u₂ v₂ i
        have hcond :
            (∀ j : Fin N, (∀ i, wires i ≠ j) →
              mergeWires wires u₁ v₁ j = mergeWires wires u₂ v₂ j) ↔ v₁ = v₂ := by
          constructor
          · intro h; funext j; simpa only [mergeWires_compl] using h j.1 j.2
          · rintro rfl j hj
            exact (mergeWires_compl wires u₁ v₁ ⟨j, hj⟩).trans
              (mergeWires_compl wires u₂ v₁ ⟨j, hj⟩).symm
        rw [hctrl1, hctrl2, hu1, hu2]
        by_cases hv : v₁ = v₂
        · subst hv
          simp only [↓reduceIte, mergeWires_inj, and_true]
          by_cases hvc : v₁ ctrlC
          · rw [ite_eq_left_iff.mpr fun h => False.elim (h hvc),
              ite_eq_left_iff.mpr fun h => False.elim (h hvc),
              ite_eq_left_iff.mpr fun h => False.elim (h (hcond.mpr rfl))]
          · simp [hvc]
        · by_cases hvcEq : v₁ ctrlC = v₂ ctrlC
          · rw [ite_eq_left_iff.mpr fun h => False.elim (h hvcEq),
              ite_eq_right_iff.mpr fun h => False.elim (hv h)]
            by_cases hvc2 : v₂ ctrlC
            · rw [ite_eq_left_iff.mpr fun h => False.elim (h hvc2),
                ite_eq_right_iff.mpr fun h => False.elim (hv (hcond.mp h))]
            · simp [hvc2, mergeWires_inj, hv]
          · simp [hvcEq, hv]
      ext x z
      obtain ⟨⟨u₁, v₁⟩, rfl⟩ := (splitWiresEquiv wires).surjective x
      obtain ⟨⟨u₂, v₂⟩, rfl⟩ := (splitWiresEquiv wires).surjective z
      change ((evalTemplateStep V (.ctrlStage t invert ctrl wires hdisj))ᴴ *
        evalTemplateStep V (.ctrlStage t invert ctrl wires hdisj))
          (mergeWires wires u₁ v₁) (mergeWires wires u₂ v₂) =
        (1 : Matrix (QubitBasis N) (QubitBasis N) ℂ)
          (mergeWires wires u₁ v₁) (mergeWires wires u₂ v₂)
      rw [Matrix.mul_apply, ← Equiv.sum_comp (splitWiresEquiv wires)]
      change (∑ uv : QubitBasis (L + 1 + w + t.val) × (ComplWires wires → Bool),
        star (evalTemplateStep V (.ctrlStage t invert ctrl wires hdisj)
          (mergeWires wires uv.1 uv.2) (mergeWires wires u₁ v₁)) *
        evalTemplateStep V (.ctrlStage t invert ctrl wires hdisj)
          (mergeWires wires uv.1 uv.2) (mergeWires wires u₂ v₂)) = _
      simp_rw [happly]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      by_cases hv : v₁ = v₂
      · subst hv
        have hv_term : ∀ v : ComplWires wires → Bool,
            (∑ u : QubitBasis (L + 1 + w + t.val),
              star (if v = v₁ then if v₁ ctrlC then
                  Uraw (decodeAdaptiveWires L w t.val u) (decodeAdaptiveWires L w t.val u₁)
                else if u = u₁ then 1 else 0 else 0) *
              (if v = v₁ then if v₁ ctrlC then
                  Uraw (decodeAdaptiveWires L w t.val u) (decodeAdaptiveWires L w t.val u₂)
                else if u = u₂ then 1 else 0 else 0)) =
            if v = v₁ then
              ∑ u : QubitBasis (L + 1 + w + t.val),
                star (if v₁ ctrlC then
                    Uraw (decodeAdaptiveWires L w t.val u) (decodeAdaptiveWires L w t.val u₁)
                  else if u = u₁ then 1 else 0) *
                (if v₁ ctrlC then
                    Uraw (decodeAdaptiveWires L w t.val u) (decodeAdaptiveWires L w t.val u₂)
                  else if u = u₂ then 1 else 0)
            else 0 := by
          intro v
          by_cases hvv : v = v₁
          · subst hvv; simp
          · simp [hvv]
        simp_rw [hv_term, Finset.sum_ite_eq' Finset.univ v₁]
        simp only [Finset.mem_univ, ↓reduceIte, Matrix.one_apply, mergeWires_inj, and_true]
        by_cases hvc : v₁ ctrlC
        · simp only [hvc, ↓reduceIte]
          rw [← Equiv.sum_comp (decodeAdaptiveWiresEquiv L w t.val).symm]
          have hcan : ∀ p, decodeAdaptiveWires L w t.val
              ((decodeAdaptiveWiresEquiv L w t.val).symm p) = p :=
            (decodeAdaptiveWiresEquiv L w t.val).right_inv
          simp_rw [hcan]
          have hentry := congr_fun (congr_fun hUraw
            (decodeAdaptiveWires L w t.val u₁)) (decodeAdaptiveWires L w t.val u₂)
          have hinj_dec : (decodeAdaptiveWires L w t.val u₁ = decodeAdaptiveWires L w t.val u₂) ↔
              u₁ = u₂ := (decodeAdaptiveWiresEquiv L w t.val).injective.eq_iff
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hinj_dec]
            using hentry
        · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
          have huterm : ∀ u : QubitBasis (L + 1 + w + t.val),
              star (if u = u₁ then (1 : ℂ) else 0) * (if u = u₂ then 1 else 0) =
                if u = u₁ then (if u₁ = u₂ then 1 else 0) else 0 := by
            intro u
            by_cases hu : u = u₁
            · subst hu; simp
            · simp [hu]
          simp_rw [huterm, Finset.sum_ite_eq' Finset.univ u₁]
          simp
      · simp only [Matrix.one_apply, mergeWires_inj, hv, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ => ?_
        by_cases hv1 : v = v₁
        · subst hv1; simp [hv]
        · simp [hv1]

theorem evalTemplateCircuit_mem_unitaryGroup {M q w L N : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (C : TemplateCircuit q L w N) :
    evalTemplateCircuit V C ∈ Matrix.unitaryGroup (QubitBasis N) ℂ := by
  unfold evalTemplateCircuit
  suffices h : ∀ (acc : Matrix (QubitBasis N) (QubitBasis N) ℂ),
      acc ∈ Matrix.unitaryGroup (QubitBasis N) ℂ →
      C.foldl (fun a g => evalTemplateStep V g * a) acc ∈ Matrix.unitaryGroup (QubitBasis N) ℂ from
    h 1 (one_mem _)
  induction C with
  | nil => intro acc hacc; exact hacc
  | cons g rest ih =>
      intro acc hacc
      exact ih (evalTemplateStep V g * acc) (mul_mem (evalTemplateStep_mem_unitaryGroup V g) hacc)

/-! ## 5. Semantic Realizations `.toVerifier` for Concrete `UnivGate` Verifiers -/

/-- Semantic `AdaptiveQPCPVerifier` evaluated by a concrete gate-level `GateAdaptiveVerifier q`. -/
noncomputable def GateAdaptiveVerifier.toVerifier {q : ℕ}
    (D : GateAdaptiveVerifier q) : AdaptiveQPCPVerifier D.M q D.w D.L where
  hML := D.hML
  stage t :=
    let e := decodeAdaptiveWiresEquiv D.L D.w t.val
    Matrix.reindex e e (evalUnivCircuit (D.stageGates t))
  stage_unitary t := by
    let e := decodeAdaptiveWiresEquiv D.L D.w t.val
    have hU := evalUnivCircuit_mem_unitaryGroup (D.stageGates t)
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext p₁ p₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp e]
    have hU' : (evalUnivCircuit (D.stageGates t))ᴴ * evalUnivCircuit (D.stageGates t) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hentry := congr_fun (congr_fun hU' (e.symm p₁)) (e.symm p₂)
    simpa [e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.one_apply, (decodeAdaptiveWiresEquiv D.L D.w t.val).symm.injective.eq_iff,
      (decodeAdaptiveWiresEquiv D.L D.w t.val).symm_apply_apply] using hentry

/-- Semantic `NonAdaptiveQPCPVerifier` evaluated by a concrete gate-level `GateNonAdaptiveVerifier`. -/
noncomputable def GateNonAdaptiveVerifier.toVerifier
    (D : GateNonAdaptiveVerifier) : NonAdaptiveQPCPVerifier D.M D.q' D.w' D.L' where
  hML := D.hML
  selectUnitary :=
    let e := decodeNAWorkspaceWiresEquiv D.q' D.L' D.w'
    Matrix.reindex e e (evalUnivCircuit D.selectGates)
  select_unitary := by
    let e := decodeNAWorkspaceWiresEquiv D.q' D.L' D.w'
    have hU := evalUnivCircuit_mem_unitaryGroup D.selectGates
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext p₁ p₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp e]
    have hU' : (evalUnivCircuit D.selectGates)ᴴ * evalUnivCircuit D.selectGates = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hentry := congr_fun (congr_fun hU' (e.symm p₁)) (e.symm p₂)
    simpa [e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.one_apply, (decodeNAWorkspaceWiresEquiv D.q' D.L' D.w').symm.injective.eq_iff,
      (decodeNAWorkspaceWiresEquiv D.q' D.L' D.w').symm_apply_apply] using hentry
  verifyUnitary :=
    let e := decodeNAVerifyWiresEquiv D.q' D.L' D.w'
    Matrix.reindex e e (evalUnivCircuit D.verifyGates)
  verify_unitary := by
    let e := decodeNAVerifyWiresEquiv D.q' D.L' D.w'
    have hU := evalUnivCircuit_mem_unitaryGroup D.verifyGates
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext p₁ p₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp e]
    have hU' : (evalUnivCircuit D.verifyGates)ᴴ * evalUnivCircuit D.verifyGates = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hentry := congr_fun (congr_fun hU' (e.symm p₁)) (e.symm p₂)
    simpa [e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.one_apply, (decodeNAVerifyWiresEquiv D.q' D.L' D.w').symm.injective.eq_iff,
      (decodeNAVerifyWiresEquiv D.q' D.L' D.w').symm_apply_apply] using hentry

end TruthMines.PerfectCompletenessQPCP
end
