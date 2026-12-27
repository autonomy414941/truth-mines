module

public import TruthMines.Results.PerfectCompletenessQPCP.CircuitSemantics

/-!
# Query-Selection Circuit Semantics and Non-Adaptive Query Validity

Proves the complete matrix semantics of `selectTemplate M q w L R T` and general multi-block
Bell-pair dummy trials (`evalTemplateCircuit_multiDummyTrials`), together with
`validDistinctQueriesNA_compileNonAdaptive` and general probability conservation
`acceptProbNA_add_rejectProbNA_eq_one` for duplicate-free non-adaptive verifiers.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## 1. Classical Matrix Multiplication Helpers -/

lemma runClassicalCircuit_eq_iff_reverse {q L w N : ℕ}
    (C : TemplateCircuit q L w N) (x y : QubitBasis N) :
    x = runClassicalCircuit C y ↔ runClassicalCircuit C.reverse x = y := by
  constructor
  · rintro rfl
    exact runClassicalCircuit_reverse C y
  · rintro rfl
    have h := runClassicalCircuit_reverse C.reverse x
    rw [List.reverse_reverse] at h
    exact h.symm

lemma evalTemplateCircuit_mul_classical_left {M q w L N : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) {C : TemplateCircuit q L w N}
    (hC : IsClassicalCircuit C)
    (A : Matrix (QubitBasis N) (QubitBasis N) ℂ) (x y : QubitBasis N) :
    (evalTemplateCircuit V C * A) x y = A (runClassicalCircuit C.reverse x) y := by
  rw [evalTemplateCircuit_of_isClassical V hC, Matrix.mul_apply]
  have hpt : ∀ z : QubitBasis N,
      (Matrix.of (fun a b : QubitBasis N => if a = runClassicalCircuit C b then (1 : ℂ) else 0)) x z *
        A z y =
      if z = runClassicalCircuit C.reverse x then A z y else 0 := by
    intro z
    rw [Matrix.of_apply]
    by_cases h : x = runClassicalCircuit C z
    · have hz : z = runClassicalCircuit C.reverse x :=
        ((runClassicalCircuit_eq_iff_reverse C x z).mp h).symm
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h),
        ite_eq_left_iff.mpr fun hn => False.elim (hn hz), one_mul]
    · have hz : z ≠ runClassicalCircuit C.reverse x := fun heq =>
        h ((runClassicalCircuit_eq_iff_reverse C x z).mpr heq.symm)
      rw [ite_eq_right_iff.mpr fun hn => False.elim (h hn),
        ite_eq_right_iff.mpr fun hn => False.elim (hz hn), zero_mul]
  simp_rw [hpt]
  rw [Finset.sum_ite_eq' Finset.univ]
  exact ite_eq_left_iff.mpr fun hn => False.elim (hn (Finset.mem_univ _))

lemma evalTemplateCircuit_mul_classical_right {M q w L N : ℕ}
    (V : AdaptiveQPCPVerifier M q w L)
    (A : Matrix (QubitBasis N) (QubitBasis N) ℂ) {C : TemplateCircuit q L w N}
    (hC : IsClassicalCircuit C) (x y : QubitBasis N) :
    (A * evalTemplateCircuit V C) x y = A x (runClassicalCircuit C y) := by
  rw [evalTemplateCircuit_of_isClassical V hC, Matrix.mul_apply]
  have hpt : ∀ z : QubitBasis N,
      A x z *
        (Matrix.of (fun a b : QubitBasis N => if a = runClassicalCircuit C b then (1 : ℂ) else 0)) z y =
      if z = runClassicalCircuit C y then A x z else 0 := by
    intro z
    rw [Matrix.of_apply]
    by_cases h : z = runClassicalCircuit C y
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h),
        ite_eq_left_iff.mpr fun hn => False.elim (hn h), mul_one]
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (h hn),
        ite_eq_right_iff.mpr fun hn => False.elim (h hn), mul_zero]
  simp_rw [hpt]
  rw [Finset.sum_ite_eq' Finset.univ]
  exact ite_eq_left_iff.mpr fun hn => False.elim (hn (Finset.mem_univ _))

/-! ## 2. Single Dummy-Trial Amplitude Distribution (`dummyTrialAmp`) -/

/-- Output amplitude on `d : QubitBasis (dummyTrialWidth q w L)` produced by running
`localDummyTrialCircuit q w L` from `(true, zeroQubits)`. -/
def dummyTrialAmp {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (d : QubitBasis (dummyTrialWidth q w L)) : ℂ :=
  evalTemplateCircuit V (localDummyTrialCircuit q w L)
    (consWireEquiv (dummyTrialWidth q w L) (true, d))
    (consWireEquiv (dummyTrialWidth q w L) (true, zeroQubits (dummyTrialWidth q w L)))

lemma evalTemplateCircuit_localDummyTrialCircuit_cons {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (c : Bool) (d : QubitBasis (dummyTrialWidth q w L)) :
    evalTemplateCircuit V (localDummyTrialCircuit q w L)
        (consWireEquiv (dummyTrialWidth q w L) (c, d))
        (consWireEquiv (dummyTrialWidth q w L) (true, zeroQubits (dummyTrialWidth q w L))) =
      if c = true then dummyTrialAmp V d else 0 := by
  by_cases hc : c = true
  · subst hc; simp [dummyTrialAmp]
  · have hcf : c = false := Bool.eq_false_iff.mpr hc
    subst hcf
    rcases (dummyWiresEquiv q w L).surjective d with ⟨⟨P, ws, us, ue⟩, rfl⟩
    have hm : consWireEquiv (dummyTrialWidth q w L)
        (false, dummyWiresEquiv q w L (P, ws, us, ue)) = mkDummyLocState false P ws us ue := rfl
    rw [hm, evalTemplateCircuit_localDummyTrialCircuit]
    simp

lemma dummyTrialAmp_eq_rawLocalPrefixOp {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (d : QubitBasis (dummyTrialWidth q w L)) :
    let p := decodeDummyWires d
    dummyTrialAmp V d =
      (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q) *
        rawLocalPrefixOp V q (le_refl q) p.1 (p.2.1, p.2.2.1) p.2.2.2 := by
  intro p
  have hd : d = encodeDummyWires p :=
    ((dummyWiresEquiv q w L).right_inv d).symm
  have hmk : consWireEquiv (dummyTrialWidth q w L) (true, d) =
      mkDummyLocState true p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    unfold mkDummyLocState
    rw [← hd]
  unfold dummyTrialAmp
  rw [hmk, evalTemplateCircuit_localDummyTrialCircuit]
  simp

theorem sum_norm_sq_dummyTrialAmp_eq_one {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) :
    (∑ d : QubitBasis (dummyTrialWidth q w L), ‖dummyTrialAmp V d‖ ^ 2) = 1 := by
  set U := evalTemplateCircuit V (localDummyTrialCircuit q w L)
  have hU : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp
      (evalTemplateCircuit_mem_unitaryGroup V (localDummyTrialCircuit q w L))
  let y₀ := consWireEquiv (dummyTrialWidth q w L) (true, zeroQubits (dummyTrialWidth q w L))
  have hdiag : (Uᴴ * U) y₀ y₀ = 1 := by rw [hU]; simp
  rw [Matrix.mul_apply, ← Equiv.sum_comp (consWireEquiv (dummyTrialWidth q w L)),
    Fintype.sum_prod_type, Fintype.sum_bool] at hdiag
  have hfalse : (∑ d : QubitBasis (dummyTrialWidth q w L),
      (Uᴴ y₀ (consWireEquiv (dummyTrialWidth q w L) (false, d))) *
        U (consWireEquiv (dummyTrialWidth q w L) (false, d)) y₀) = 0 := by
    refine Finset.sum_eq_zero fun d _ => ?_
    have hz : U (consWireEquiv (dummyTrialWidth q w L) (false, d)) y₀ = 0 := by
      simpa [U, y₀] using evalTemplateCircuit_localDummyTrialCircuit_cons V false d
    rw [Matrix.conjTranspose_apply, hz, mul_zero]
  rw [hfalse, add_zero] at hdiag
  have hre := congrArg Complex.re hdiag
  simp only [Complex.one_re, Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.conjTranspose_apply]
  have hval : U (consWireEquiv (dummyTrialWidth q w L) (true, d)) y₀ = dummyTrialAmp V d := rfl
  rw [hval]
  have hmul : star (dummyTrialAmp V d) * dummyTrialAmp V d =
      ((‖dummyTrialAmp V d‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul, Complex.ofReal_re]

/-- Predicate asserting that `d : QubitBasis (dummyTrialWidth q w L)` records `q` pairwise-distinct
query indices in `0, …, M - 1`. -/
def ValidDummyOutcome (M : ℕ) {q w L : ℕ} (d : QubitBasis (dummyTrialWidth q w L)) : Prop :=
  (∀ s : Fin q, bitVecToNat ((decodeDummyWires d).1 s) < M) ∧
  Function.Injective (fun s : Fin q => bitVecToNat ((decodeDummyWires d).1 s))

/-- Injective `q`-query path extracted from a `ValidDummyOutcome M d`. -/
def pathOfValidDummy {M q w L : ℕ} (d : QubitBasis (dummyTrialWidth q w L))
    (hd : ValidDummyOutcome M d) : Fin q ↪ Fin M where
  toFun s := ⟨bitVecToNat ((decodeDummyWires d).1 s), hd.1 s⟩
  inj' _ _ h := hd.2 (congrArg Fin.val h)

lemma encodePathBits_pathOfValidDummy {M q w L : ℕ}
    (d : QubitBasis (dummyTrialWidth q w L)) (hd : ValidDummyOutcome M d) :
    encodePathBits L (pathOfValidDummy d hd) = (decodeDummyWires d).1 := by
  funext s
  dsimp [encodePathBits, pathOfValidDummy]
  exact natToBitVec_bitVecToNat ((decodeDummyWires d).1 s)

theorem dummyTrialAmp_eq_zero_of_not_valid {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V)
    (d : QubitBasis (dummyTrialWidth q w L)) (hnot : ¬ ValidDummyOutcome M d) :
    dummyTrialAmp V d = 0 := by
  have hbad : (∃ s : Fin q, M ≤ bitVecToNat ((decodeDummyWires d).1 s)) ∨
      ¬ Function.Injective (fun s : Fin q => bitVecToNat ((decodeDummyWires d).1 s)) := by
    by_cases h1 : ∀ s : Fin q, bitVecToNat ((decodeDummyWires d).1 s) < M
    · exact Or.inr fun h2 => hnot ⟨h1, h2⟩
    · push Not at h1; exact Or.inl h1
  rw [dummyTrialAmp_eq_rawLocalPrefixOp,
    rawLocalPrefixOp_eq_zero_of_invalid V hvalid q (le_refl q) _ hbad]
  simp

theorem sum_norm_sq_dummyTrialAmp_path {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M) :
    (∑ d : QubitBasis (dummyTrialWidth q w L),
      if (decodeDummyWires d).1 = encodePathBits L S then ‖dummyTrialAmp V d‖ ^ 2 else 0) =
      dummyPathProb V S := by
  rw [← Equiv.sum_comp (dummyWiresEquiv q w L), Fintype.sum_prod_type]
  have hP : ∀ P : Fin q → QubitBasis L,
      (∑ rest : AdaptiveWorkspace L w × QubitBasis q × QubitBasis q,
        if (decodeDummyWires (dummyWiresEquiv q w L (P, rest))).1 = encodePathBits L S then
          ‖dummyTrialAmp V (dummyWiresEquiv q w L (P, rest))‖ ^ 2
        else 0) =
      if P = encodePathBits L S then
        ∑ rest : AdaptiveWorkspace L w × QubitBasis q × QubitBasis q,
          ‖dummyTrialAmp V (dummyWiresEquiv q w L (encodePathBits L S, rest))‖ ^ 2
      else 0 := by
    intro P
    have hdec : ∀ rest, (decodeDummyWires (dummyWiresEquiv q w L (P, rest))).1 = P :=
      fun rest => congrArg Prod.fst ((dummyWiresEquiv q w L).left_inv (P, rest))
    simp_rw [hdec]
    by_cases h : P = encodePathBits L S <;> simp [h]
  simp_rw [hP]
  rw [Finset.sum_ite_eq' Finset.univ (encodePathBits L S)]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [← rawLocalPrefixOp_dummyPathProb V S]
  have hfactor : ‖(((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q)‖ ^ 2 = (1 : ℝ) / (2 : ℝ) ^ q := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul,
      mul_comm q 2, pow_mul]
    have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq, one_div_pow]
  let eRest : (AdaptiveWorkspace L w × QubitBasis q × QubitBasis q) ≃
      ((AdaptiveWorkspace L w × QubitBasis q) × QubitBasis q) :=
    { toFun := fun ⟨ws, us, ue⟩ => ((ws, us), ue)
      invFun := fun ⟨⟨ws, us⟩, ue⟩ => (ws, us, ue)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [← Equiv.sum_comp eRest.symm, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨ws, us⟩ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ue _ => ?_
  dsimp [eRest]
  rw [dummyTrialAmp_eq_rawLocalPrefixOp]
  have hleft := (dummyWiresEquiv q w L).left_inv (encodePathBits L S, (ws, (us, ue)))
  have hp1 : (decodeDummyWires (dummyWiresEquiv q w L (encodePathBits L S, (ws, (us, ue))))).1 =
      encodePathBits L S := congrArg Prod.fst hleft
  have hp2 : (decodeDummyWires (dummyWiresEquiv q w L (encodePathBits L S, (ws, (us, ue))))).2 =
      (ws, (us, ue)) := congrArg Prod.snd hleft
  rw [hp1, hp2, norm_mul, mul_pow, hfactor]

lemma sum_dummyTrialAmp_pi_eq_one {M q w L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : AdaptiveQPCPVerifier M q w L) :
    (∑ f : ι → QubitBasis (dummyTrialWidth q w L), ∏ i : ι, ‖dummyTrialAmp V (f i)‖ ^ 2) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : ι) (d : QubitBasis (dummyTrialWidth q w L)) =>
    ‖dummyTrialAmp V d‖ ^ 2)]
  simp [sum_norm_sq_dummyTrialAmp_eq_one]

theorem sum_dummyTrialAmp_binomial_filter {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (T : ℕ) (S : Fin q ↪ Fin M) (f : ℕ → ℝ) :
    (∑ e : Fin T → QubitBasis (dummyTrialWidth q w L),
      (∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) *
        f ((Finset.univ.filter fun j : Fin T =>
          (decodeDummyWires (e j)).1 = encodePathBits L S).card)) =
    ∑ b : Fin T → Bool,
      (∏ j : Fin T, if b j then dummyPathProb V S else (1 - dummyPathProb V S)) *
        f ((Finset.univ.filter fun j : Fin T => b j).card) := by
  let hit (d : QubitBasis (dummyTrialWidth q w L)) : Bool :=
    decide ((decodeDummyWires d).1 = encodePathBits L S)
  have hhit_true :
      (∑ d : QubitBasis (dummyTrialWidth q w L),
        if hit d = true then ‖dummyTrialAmp V d‖ ^ 2 else 0) = dummyPathProb V S := by
    refine (Finset.sum_congr rfl fun d _ => ?_).trans (sum_norm_sq_dummyTrialAmp_path V S)
    dsimp [hit]
    by_cases h : (decodeDummyWires d).1 = encodePathBits L S
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (decide_eq_true h)),
        ite_eq_left_iff.mpr fun hn => False.elim (hn h)]
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (h (of_decide_eq_true hn)),
        ite_eq_right_iff.mpr fun hn => False.elim (h hn)]
  have hhit_false :
      (∑ d : QubitBasis (dummyTrialWidth q w L),
        if hit d = false then ‖dummyTrialAmp V d‖ ^ 2 else 0) = 1 - dummyPathProb V S := by
    have htot := sum_norm_sq_dummyTrialAmp_eq_one V
    have hsplit : ∀ d : QubitBasis (dummyTrialWidth q w L),
        ‖dummyTrialAmp V d‖ ^ 2 =
          (if hit d = true then ‖dummyTrialAmp V d‖ ^ 2 else 0) +
          (if hit d = false then ‖dummyTrialAmp V d‖ ^ 2 else 0) := by
      intro d; cases hb : hit d <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero, zero_add]
    rw [Finset.sum_congr rfl fun d _ => hsplit d] at htot
    rw [Finset.sum_add_distrib, hhit_true] at htot
    linarith
  have hpart : ∀ e : Fin T → QubitBasis (dummyTrialWidth q w L),
      (∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) *
        f ((Finset.univ.filter fun j : Fin T =>
          (decodeDummyWires (e j)).1 = encodePathBits L S).card) =
      ∑ b : Fin T → Bool,
        if (fun j => hit (e j)) = b then
          (∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) *
            f ((Finset.univ.filter fun j : Fin T => b j).card)
        else 0 := by
    intro e
    rw [Finset.sum_ite_eq Finset.univ (fun j => hit (e j)),
      ite_eq_left_iff.mpr fun hn => False.elim (hn (Finset.mem_univ _))]
    have hflt :
        (Finset.univ.filter fun j : Fin T => (decodeDummyWires (e j)).1 = encodePathBits L S) =
          (Finset.univ.filter fun j : Fin T => hit (e j) = true) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact decide_eq_true_iff.symm
    rw [hflt]
  simp_rw [hpart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hfactor_b :
      (∑ e : Fin T → QubitBasis (dummyTrialWidth q w L),
        if (fun j => hit (e j)) = b then
          (∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2) *
            f ((Finset.univ.filter fun j : Fin T => b j).card)
        else 0) =
      (∑ e : Fin T → QubitBasis (dummyTrialWidth q w L),
        ∏ j : Fin T, if hit (e j) = b j then ‖dummyTrialAmp V (e j)‖ ^ 2 else 0) *
      f ((Finset.univ.filter fun j : Fin T => b j).card) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases heb : (fun j => hit (e j)) = b
    · have hall : ∀ j : Fin T, hit (e j) = b j := fun j => congrFun heb j
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn heb)]
      simp [hall]
    · have hex : ∃ j : Fin T, hit (e j) ≠ b j := by
        by_contra h
        push Not at h
        exact heb (funext h)
      rcases hex with ⟨j₀, hj₀⟩
      rw [ite_eq_right_iff.mpr fun h => False.elim (heb h)]
      have hp0 : (∏ j : Fin T, if hit (e j) = b j then ‖dummyTrialAmp V (e j)‖ ^ 2 else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      rw [hp0, zero_mul]
  rw [hfactor_b]
  congr 1
  rw [← Fintype.prod_sum (fun (j : Fin T) (d : QubitBasis (dummyTrialWidth q w L)) =>
    if hit d = b j then ‖dummyTrialAmp V d‖ ^ 2 else 0)]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hb : b j
  · simp [hhit_false]
  · simp [hhit_true]

/-! ## 3. Multi-Block Disjoint Dummy-Trial Evaluation (`evalTemplateCircuit_multiDummyTrials`) -/

theorem evalTemplateCircuit_multiDummyTrials {M q w L N K : ℕ}
    (V : AdaptiveQPCPVerifier M q w L)
    (oneW : Fin N)
    (blk : Fin K → (Fin (dummyTrialWidth q w L) ↪ Fin N))
    (hone : ∀ (k : Fin K) (u : Fin (dummyTrialWidth q w L)), blk k u ≠ oneW)
    (hdisj : ∀ (k₁ k₂ : Fin K) (u₁ u₂ : Fin (dummyTrialWidth q w L)),
      blk k₁ u₁ = blk k₂ u₂ → k₁ = k₂)
    (y₀ : QubitBasis N) (hy₀_one : y₀ oneW = true)
    (hy₀_blk : ∀ (k : Fin K) (u : Fin (dummyTrialWidth q w L)), y₀ (blk k u) = false)
    (x : QubitBasis N) :
    evalTemplateCircuit V
        ((List.finRange K).flatMap fun k => dummyTrialCircuit oneW (blk k) (hone k)) x y₀ =
      if x oneW = true ∧
          (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) → x z = y₀ z) then
        ∏ k : Fin K, dummyTrialAmp V (fun u => x (blk k u))
      else 0 := by
  let trialFn (k : Fin K) : TemplateCircuit q L w N :=
    dummyTrialCircuit oneW (blk k) (hone k)
  rw [show (List.finRange K).flatMap trialFn = finPrefixFlatMap trialFn K (le_refl K) from
    finRange_flatMap_eq_finPrefixFlatMap trialFn]
  suffices hind : ∀ (t : ℕ) (ht : t ≤ K) (x₀ : QubitBasis N),
      evalTemplateCircuit V (finPrefixFlatMap trialFn t ht) x₀ y₀ =
        if x₀ oneW = true ∧
            (∀ (k : Fin K), t ≤ k.val → ∀ u, x₀ (blk k u) = false) ∧
            (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) → x₀ z = y₀ z) then
          ∏ s : Fin t, dummyTrialAmp V (fun u => x₀ (blk ⟨s.val, Nat.lt_of_lt_of_le s.isLt ht⟩ u))
        else 0 by
    rw [hind K (le_refl K) x]
    have hvac : ∀ (k : Fin K), K ≤ k.val → ∀ u, x (blk k u) = false :=
      fun k hk => False.elim (Nat.not_le_of_gt k.isLt hk)
    by_cases h1 : x oneW = true ∧
        (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) → x z = y₀ z)
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨h1.1, hvac, h1.2⟩),
        ite_eq_left_iff.mpr fun hn => False.elim (hn h1)]
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (h1 ⟨hn.1, hn.2.2⟩),
        ite_eq_right_iff.mpr fun hn => False.elim (h1 hn)]
  intro t
  induction t with
  | zero =>
      intro ht x₀
      simp only [finPrefixFlatMap, evalTemplateCircuit_nil, Matrix.one_apply, Finset.univ_eq_empty,
        Finset.prod_empty]
      have heq_iff :
          (x₀ = y₀) ↔
            (x₀ oneW = true ∧
             (∀ (k : Fin K), 0 ≤ k.val → ∀ u, x₀ (blk k u) = false) ∧
             (∀ z : Fin N, z ≠ oneW → (∀ (k : Fin K) u, z ≠ blk k u) → x₀ z = y₀ z)) := by
        constructor
        · rintro rfl
          exact ⟨hy₀_one, fun k _ u => hy₀_blk k u, fun _ _ _ => rfl⟩
        · rintro ⟨hone_x, hblk_x, hother_x⟩
          funext z
          by_cases hz1 : z = oneW
          · subst hz1; exact hone_x.trans hy₀_one.symm
          · by_cases hzb : ∃ (k : Fin K) (u : Fin (dummyTrialWidth q w L)), z = blk k u
            · rcases hzb with ⟨k, u, rfl⟩
              exact (hblk_x k (Nat.zero_le _) u).trans (hy₀_blk k u).symm
            · push Not at hzb
              exact hother_x z hz1 hzb
      by_cases hxy : x₀ = y₀
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hxy),
          ite_eq_left_iff.mpr fun hn => False.elim (hn (heq_iff.mp hxy))]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hxy hn),
          ite_eq_right_iff.mpr fun hn => False.elim (hxy (heq_iff.mpr hn))]
  | succ m ih =>
      intro ht x₀
      let km : Fin K := ⟨m, ht⟩
      let emb := embDummyBlock oneW (blk km) (hone km)
      have hstep : finPrefixFlatMap trialFn (m + 1) ht =
          finPrefixFlatMap trialFn m (Nat.le_of_lt ht) ++
            mapTemplateCircuit emb (localDummyTrialCircuit q w L) := by
        simp only [finPrefixFlatMap, trialFn, dummyTrialCircuit_eq_mapTemplateCircuit]
        rfl
      rw [hstep, evalTemplateCircuit_append]
      rcases (splitWiresEquiv emb).surjective x₀ with ⟨⟨ux, vx⟩, hx_eq⟩
      dsimp [splitWiresEquiv] at hx_eq
      let uz₀ : QubitBasis (dummyTrialWidth q w L + 1) :=
        consWireEquiv (dummyTrialWidth q w L) (true, zeroQubits (dummyTrialWidth q w L))
      let z₀ : QubitBasis N := mergeWires emb uz₀ vx
      have hsum_single :
          (evalTemplateCircuit V (mapTemplateCircuit emb (localDummyTrialCircuit q w L)) *
            evalTemplateCircuit V (finPrefixFlatMap trialFn m (Nat.le_of_lt ht))) x₀ y₀ =
          evalTemplateCircuit V (mapTemplateCircuit emb (localDummyTrialCircuit q w L)) x₀ z₀ *
            evalTemplateCircuit V (finPrefixFlatMap trialFn m (Nat.le_of_lt ht)) z₀ y₀ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_single z₀ (fun z _ hzne => ?_)
          (fun h => False.elim (h (Finset.mem_univ z₀)))
        rcases (splitWiresEquiv emb).surjective z with ⟨⟨uz, vz⟩, rfl⟩
        dsimp [splitWiresEquiv]
        rw [← hx_eq, evalTemplateCircuit_mapTemplateCircuit]
        by_cases hv : vx = vz
        · subst hv
          rw [ih (Nat.le_of_lt ht)]
          by_cases hpre : (mergeWires emb uz vx) oneW = true ∧
              (∀ (k : Fin K), m ≤ k.val → ∀ u, (mergeWires emb uz vx) (blk k u) = false) ∧
              (∀ zw : Fin N, zw ≠ oneW → (∀ (k : Fin K) u, zw ≠ blk k u) →
                (mergeWires emb uz vx) zw = y₀ zw)
          · exfalso
            apply hzne
            change mergeWires emb uz vx = mergeWires emb uz₀ vx
            congr 1
            rcases (consWireEquiv (dummyTrialWidth q w L)).surjective uz with ⟨⟨cz, dz⟩, rfl⟩
            dsimp [uz₀]
            congr 1
            apply Prod.ext
            · have h0 : mergeWires emb (consWireEquiv (dummyTrialWidth q w L) (cz, dz)) vx
                  (emb ⟨0, by omega⟩) = cz := by
                rw [mergeWires_wires]; rfl
              rw [embDummyBlock_zero] at h0
              exact h0.symm.trans hpre.1
            · funext u
              have hu : mergeWires emb (consWireEquiv (dummyTrialWidth q w L) (cz, dz)) vx
                  (emb ⟨u.val + 1, by omega⟩) = dz u := by
                rw [mergeWires_wires]; rfl
              rw [embDummyBlock_succ] at hu
              exact hu.symm.trans (hpre.2.1 km (le_refl m) u)
          · simp [hpre]
        · simp [hv]
      rw [hsum_single]
      have hlhs_loc :
          evalTemplateCircuit V (mapTemplateCircuit emb (localDummyTrialCircuit q w L)) x₀ z₀ =
            if x₀ oneW = true then dummyTrialAmp V (fun u => x₀ (blk km u)) else 0 := by
        rcases (consWireEquiv (dummyTrialWidth q w L)).surjective ux with ⟨⟨cx, dx⟩, rfl⟩
        have hcx : cx = x₀ oneW := by
          rw [← hx_eq, ← embDummyBlock_zero oneW (blk km) (hone km), mergeWires_wires]; rfl
        have hdx : dx = (fun u => x₀ (blk km u)) := by
          funext u
          rw [← hx_eq, ← embDummyBlock_succ oneW (blk km) (hone km) u, mergeWires_wires]; rfl
        dsimp [z₀]
        conv_lhs => rw [← hx_eq]
        rw [evalTemplateCircuit_mapTemplateCircuit,
          ite_eq_left_iff.mpr fun hn => False.elim (hn rfl),
          evalTemplateCircuit_localDummyTrialCircuit_cons, hcx, hdx]
      rw [hlhs_loc, ih (Nat.le_of_lt ht) z₀]
      have hz₀_one : z₀ oneW = true := by
        dsimp [z₀, uz₀]
        rw [← embDummyBlock_zero oneW (blk km) (hone km), mergeWires_wires]; rfl
      have hz₀_km : ∀ u, z₀ (blk km u) = false := by
        intro u
        dsimp [z₀, uz₀]
        rw [← embDummyBlock_succ oneW (blk km) (hone km) u, mergeWires_wires]; rfl
      have hz₀_other : ∀ zw : Fin N, zw ≠ oneW → (∀ u, zw ≠ blk km u) → z₀ zw = x₀ zw := by
        intro zw hw1 hwkm
        have hnot : ∀ a : Fin (dummyTrialWidth q w L + 1), emb a ≠ zw := by
          intro a ha
          by_cases ha0 : a.val = 0
          · have haeq : a = ⟨0, by omega⟩ := Fin.ext ha0
            rw [haeq, embDummyBlock_zero] at ha; exact hw1 ha.symm
          · let u : Fin (dummyTrialWidth q w L) := ⟨a.val - 1, by omega⟩
            have haeq : a = ⟨u.val + 1, by omega⟩ := Fin.ext (by dsimp [u]; omega)
            rw [haeq, embDummyBlock_succ] at ha; exact hwkm u ha.symm
        let wc : ComplWires emb := ⟨zw, hnot⟩
        dsimp [z₀]
        rw [← hx_eq]
        change mergeWires emb uz₀ vx wc.1 = mergeWires emb ux vx wc.1
        rw [mergeWires_compl, mergeWires_compl]
      have hlt_blk : ∀ (s : Fin m) u,
          z₀ (blk ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩ u) =
            x₀ (blk ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩ u) := by
        intro s u
        refine hz₀_other _ (hone _ u) fun u₂ heq => ?_
        have hk := hdisj _ km u u₂ heq
        have hv := congrArg Fin.val hk
        dsimp [km] at hv
        exact Nat.ne_of_lt s.isLt hv
      by_cases hx_one : x₀ oneW = true
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hx_one)]
        have hcond_eq :
            (z₀ oneW = true ∧
              (∀ (k : Fin K), m ≤ k.val → ∀ u, z₀ (blk k u) = false) ∧
              (∀ zw : Fin N, zw ≠ oneW → (∀ (k : Fin K) u, zw ≠ blk k u) → z₀ zw = y₀ zw)) ↔
            (x₀ oneW = true ∧
              (∀ (k : Fin K), m + 1 ≤ k.val → ∀ u, x₀ (blk k u) = false) ∧
              (∀ zw : Fin N, zw ≠ oneW → (∀ (k : Fin K) u, zw ≠ blk k u) → x₀ zw = y₀ zw)) := by
          constructor
          · rintro ⟨_, hblk_z, hoth_z⟩
            refine ⟨hx_one, fun k hk u => ?_, fun zw hw1 hwb => ?_⟩
            · have hne_km : ∀ u₂, blk k u ≠ blk km u₂ := fun u₂ heq => by
                have hkeq := congrArg Fin.val (hdisj k km u u₂ heq)
                dsimp [km] at hkeq; omega
              rw [← hz₀_other (blk k u) (hone k u) hne_km]
              exact hblk_z k (by omega) u
            · rw [← hz₀_other zw hw1 (fun u => hwb km u)]
              exact hoth_z zw hw1 hwb
          · rintro ⟨_, hblk_x, hoth_x⟩
            refine ⟨hz₀_one, fun k hk u => ?_, fun zw hw1 hwb => ?_⟩
            · by_cases hkm : k = km
              · subst hkm; exact hz₀_km u
              · have hne_v : k.val ≠ m := fun hv => hkm (Fin.ext hv)
                have hne_km : ∀ u₂, blk k u ≠ blk km u₂ := fun u₂ heq =>
                  hkm (hdisj k km u u₂ heq)
                rw [hz₀_other (blk k u) (hone k u) hne_km]
                exact hblk_x k (by omega) u
            · rw [hz₀_other zw hw1 (fun u => hwb km u)]
              exact hoth_x zw hw1 hwb
        by_cases hg : x₀ oneW = true ∧
            (∀ (k : Fin K), m + 1 ≤ k.val → ∀ u, x₀ (blk k u) = false) ∧
            (∀ zw : Fin N, zw ≠ oneW → (∀ (k : Fin K) u, zw ≠ blk k u) → x₀ zw = y₀ zw)
        · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (hcond_eq.mpr hg)),
            ite_eq_left_iff.mpr fun hn => False.elim (hn hg),
            Fin.prod_univ_castSucc]
          dsimp only [Fin.val_castSucc, Fin.val_last]
          have hprod_eq :
              (∏ s : Fin m, dummyTrialAmp V
                (fun u => z₀ (blk ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩ u))) =
              (∏ s : Fin m, dummyTrialAmp V
                (fun u => x₀ (blk ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩ u))) := by
            refine Finset.prod_congr rfl fun s _ => ?_
            congr 1; funext u; exact hlt_blk s u
          rw [hprod_eq, mul_comm]
        · rw [ite_eq_right_iff.mpr fun hn => False.elim (hg (hcond_eq.mp hn)),
            ite_eq_right_iff.mpr fun hn => False.elim (hg hn), mul_zero]
      · simp [hx_one]

/-! ## 4. `selectTemplate` Output Characterization & `ValidDistinctQueriesNA` -/

/-- State on `selTotalWires M q w L R T` right after `R` selection dummy trials (with `selOneWire`
set to `true`, `selDummyBlockWire r u = d r u`, and all other wires `false`). -/
def selPreDedupBits (M q w L R T : ℕ)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L)) :
    QubitBasis (selTotalWires M q w L R T) :=
  fun z =>
    if z = selOneWire M q w L R T then true
    else if hz : offSelDummy M q L R ≤ z.val ∧ z.val < offDedup M q w L R then
      have hdw : 0 < dummyTrialWidth q w L := by unfold dummyTrialWidth; omega
      have hlt : z.val - offSelDummy M q L R < R * dummyTrialWidth q w L := by
        unfold offDedup at hz; omega
      d ⟨(z.val - offSelDummy M q L R) / dummyTrialWidth q w L,
          (Nat.div_lt_iff_lt_mul hdw).mpr hlt⟩
        ⟨(z.val - offSelDummy M q L R) % dummyTrialWidth q w L, Nat.mod_lt _ hdw⟩
    else false

lemma selPreDedupBits_one (M q w L R T : ℕ)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L)) :
    selPreDedupBits M q w L R T d (selOneWire M q w L R T) = true := by
  unfold selPreDedupBits; simp

lemma selPreDedupBits_dummy (M q w L R T : ℕ)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (r : Fin R) (u : Fin (dummyTrialWidth q w L)) :
    selPreDedupBits M q w L R T d (selDummyBlockWire M q w L R T r u) = d r u := by
  unfold selPreDedupBits
  have hne : selDummyBlockWire M q w L R T r u ≠ selOneWire M q w L R T :=
    mkBlockWire_ne_of_ge (by unfold offSelDummy; omega)
  have hval : (selDummyBlockWire M q w L R T r u).val =
      offSelDummy M q L R + (r.val * dummyTrialWidth q w L + u.val) := rfl
  have hlt : r.val * dummyTrialWidth q w L + u.val < R * dummyTrialWidth q w L :=
    pairIdx_lt r.isLt u.isLt
  have hz : offSelDummy M q L R ≤ (selDummyBlockWire M q w L R T r u).val ∧
      (selDummyBlockWire M q w L R T r u).val < offDedup M q w L R := by
    rw [hval]; unfold offDedup; omega
  have hdw : 0 < dummyTrialWidth q w L := Nat.zero_lt_of_lt u.isLt
  simp only [hne, ↓reduceIte, hz, and_self, ↓reduceDIte]
  have hdiv : (r.val * dummyTrialWidth q w L + u.val) / dummyTrialWidth q w L = r.val := by
    rw [Nat.mul_comm r.val, Nat.mul_add_div hdw, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
  have hmod : (r.val * dummyTrialWidth q w L + u.val) % dummyTrialWidth q w L = u.val := by
    rw [Nat.mul_comm r.val, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
  congr 1
  · apply Fin.ext
    change ((offSelDummy M q L R + _) - offSelDummy M q L R) / _ = r.val
    rw [Nat.add_sub_cancel_left, hdiv]
  · apply Fin.ext
    change ((offSelDummy M q L R + _) - offSelDummy M q L R) % _ = u.val
    rw [Nat.add_sub_cancel_left, hmod]

lemma selPreDedupBits_other (M q w L R T : ℕ)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (z : Fin (selTotalWires M q w L R T))
    (hz1 : z ≠ selOneWire M q w L R T)
    (hzb : ∀ (r : Fin R) (u : Fin (dummyTrialWidth q w L)),
      z ≠ selDummyBlockWire M q w L R T r u) :
    selPreDedupBits M q w L R T d z = false := by
  unfold selPreDedupBits
  simp only [hz1, ↓reduceIte]
  by_cases hz : offSelDummy M q L R ≤ z.val ∧ z.val < offDedup M q w L R
  · exfalso
    have hdw : 0 < dummyTrialWidth q w L := by unfold dummyTrialWidth; omega
    have hlt : z.val - offSelDummy M q L R < R * dummyTrialWidth q w L := by
      unfold offDedup at hz; omega
    let r : Fin R :=
      ⟨(z.val - offSelDummy M q L R) / dummyTrialWidth q w L,
        (Nat.div_lt_iff_lt_mul hdw).mpr hlt⟩
    let u : Fin (dummyTrialWidth q w L) :=
      ⟨(z.val - offSelDummy M q L R) % dummyTrialWidth q w L, Nat.mod_lt _ hdw⟩
    apply hzb r u
    apply Fin.ext
    change z.val = offSelDummy M q L R + (r.val * dummyTrialWidth q w L + u.val)
    have hdm := Nat.div_add_mod (z.val - offSelDummy M q L R) (dummyTrialWidth q w L)
    dsimp [r, u]
    rw [Nat.mul_comm _ (dummyTrialWidth q w L)]
    omega
  · simp [hz]

/-- Final wire configuration on `selTotalWires M q w L R T` produced by `selectTemplate` on valid
dummy-trial outcomes `d`. -/
def selFinalBits (M q w L R T : ℕ)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L)) :
    QubitBasis (selTotalWires M q w L R T) :=
  updateWire
    (runClassicalCircuit (dedupPadCircuit M q w L R T) (selPreDedupBits M q w L R T d))
    (selOneWire M q w L R T) false

lemma selFinalBits_props {M q w L R T : ℕ} (T_val : ℕ) (hT_eq : T_val = T) (hML : M ≤ 2 ^ L)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r : Fin R, ValidDummyOutcome M (d r)) :
    let x := selFinalBits M q w L R T d
    (∀ (r : Fin R) (u : Fin (dummyTrialWidth q w L)),
      x (selDummyBlockWire M q w L R T r u) = d r u) ∧
    (∀ a : Fin (compiledQueryCount M q R),
      bitVecToNat (fun bit : Fin L => x (selNAQueryWire M q w L R T a bit)) < M) ∧
    Function.Injective (fun a : Fin (compiledQueryCount M q R) =>
      bitVecToNat (fun bit : Fin L => x (selNAQueryWire M q w L R T a bit))) ∧
    (∀ (r : Fin R) (s : Fin q),
      ∃ a : Fin (compiledQueryCount M q R),
        ∀ bit : Fin L, x (selNAQueryWire M q w L R T a bit) =
          (decodeDummyWires (d r)).1 s bit) ∧
    x (selNAOutWire M q w L R T) = false ∧
    x (selOneWire M q w L R T) = false ∧
    x (selCtrlScratchWire M q w L R T) = false ∧
    (∀ z : Fin (selTotalWires M q w L R T), offDedup M q w L R ≤ z.val → x z = false) := by
  let _ := hT_eq
  let y := selPreDedupBits M q w L R T d
  have hna0 : ∀ (a : Fin (compiledQueryCount M q R)) (bit : Fin L),
      y (selNAQueryWire M q w L R T a bit) = false := by
    intro a bit
    refine selPreDedupBits_other M q w L R T d _
      (mkBlockWire_ne_of_le (by unfold offCtrlConsts offNAOut; omega)) fun r u =>
      mkBlockWire_ne_of_le (by unfold offSelDummy offCtrlConsts offNAOut; omega)
  have hscr0 : ∀ z : Fin (selTotalWires M q w L R T),
      offDedup M q w L R ≤ z.val → z.val < offEstDummy M q w L R → y z = false := by
    intro z h1 _
    refine selPreDedupBits_other M q w L R T d z ?_ fun r u => ?_
    · intro heq; rw [heq] at h1
      change offDedup M q w L R ≤ offCtrlConsts M q L R + 0 at h1
      unfold offDedup offSelDummy at h1; omega
    · intro heq; rw [heq] at h1
      have hlt := pairIdx_lt r.isLt u.isLt
      change offDedup M q w L R ≤ offSelDummy M q L R + (r.val * dummyTrialWidth q w L + u.val) at h1
      unfold offDedup at h1; omega
  have hpath_eq : ∀ (r : Fin R) (s : Fin q) (bit : Fin L),
      y (selPathWire M q w L R T r s bit) = (decodeDummyWires (d r)).1 s bit := by
    intro r s bit
    dsimp [y, selPathWire]
    rw [selPreDedupBits_dummy]
    rfl
  have hval_sel : ∀ (r : Fin R) (s : Fin q),
      bitVecToNat (fun bit : Fin L => y (selPathWire M q w L R T r s bit)) < M := by
    intro r s
    have hp : (fun bit : Fin L => y (selPathWire M q w L R T r s bit)) =
        (decodeDummyWires (d r)).1 s := funext (hpath_eq r s)
    rw [hp]
    exact (hd r).1 s
  have hded := runClassicalCircuit_dedupPadCircuit M q w L R T hML y hna0 hscr0 hval_sel
  dsimp only at hded
  have hna_ne_one : ∀ (a : Fin (compiledQueryCount M q R)) (bit : Fin L),
      selNAQueryWire M q w L R T a bit ≠ selOneWire M q w L R T :=
    fun a bit => mkBlockWire_ne_of_le (by unfold offCtrlConsts offNAOut; omega)
  have hnot_na : ∀ z : Fin (selTotalWires M q w L R T),
      offNAOut M q L R ≤ z.val → ¬ isSelNAQueryWire M q w L R T z := by
    intro z hz hna
    unfold isSelNAQueryWire at hna
    unfold offNAOut at hz
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r u
    have hne1 : selDummyBlockWire M q w L R T r u ≠ selOneWire M q w L R T :=
      mkBlockWire_ne_of_ge (by unfold offSelDummy; omega)
    have hge : offNAOut M q L R ≤ (selDummyBlockWire M q w L R T r u).val := by
      change offNAOut M q L R ≤ offSelDummy M q L R + _
      unfold offSelDummy offCtrlConsts; omega
    dsimp [selFinalBits]
    rw [updateWire, ite_eq_right_iff.mpr fun hn => False.elim (hne1 hn),
      show runClassicalCircuit (dedupPadCircuit M q w L R T) (selPreDedupBits M q w L R T d)
          (selDummyBlockWire M q w L R T r u) =
        y (selDummyBlockWire M q w L R T r u) from hded.1 _ (hnot_na _ hge)]
    exact selPreDedupBits_dummy M q w L R T d r u
  · intro a
    have hq_eq : (fun bit : Fin L => selFinalBits M q w L R T d (selNAQueryWire M q w L R T a bit)) =
        (fun bit : Fin L =>
          runClassicalCircuit (dedupPadCircuit M q w L R T) y (selNAQueryWire M q w L R T a bit)) := by
      funext bit; dsimp [selFinalBits, y]; simp [updateWire, hna_ne_one a bit]
    rw [hq_eq]; exact hded.2.1 a
  · have hq_eq : (fun a : Fin (compiledQueryCount M q R) =>
        bitVecToNat (fun bit : Fin L =>
          selFinalBits M q w L R T d (selNAQueryWire M q w L R T a bit))) =
        (fun a : Fin (compiledQueryCount M q R) =>
          bitVecToNat (fun bit : Fin L =>
            runClassicalCircuit (dedupPadCircuit M q w L R T) y (selNAQueryWire M q w L R T a bit))) := by
      funext a; congr 1; funext bit; dsimp [selFinalBits, y]; simp [updateWire, hna_ne_one a bit]
    rw [hq_eq]; exact hded.2.2.1
  · intro r s
    rcases hded.2.2.2 r s with ⟨a, ha⟩
    refine ⟨a, fun bit => ?_⟩
    dsimp [selFinalBits]
    rw [updateWire, ite_eq_right_iff.mpr fun hn => False.elim (hna_ne_one a bit hn)]
    exact (ha bit).trans (hpath_eq r s bit)
  · have hne1 : selNAOutWire M q w L R T ≠ selOneWire M q w L R T :=
      mkBlockWire_ne_of_le (by unfold offCtrlConsts; omega)
    dsimp [selFinalBits]
    rw [updateWire, ite_eq_right_iff.mpr fun hn => False.elim (hne1 hn)]
    refine (hded.1 _ (hnot_na _ (by change offNAOut M q L R ≤ offNAOut M q L R + 0; omega))).trans ?_
    exact selPreDedupBits_other M q w L R T d _ hne1 fun r u =>
      mkBlockWire_ne_of_le (by unfold offSelDummy offCtrlConsts; omega)
  · dsimp [selFinalBits]; simp [updateWire]
  · have hne1 : selCtrlScratchWire M q w L R T ≠ selOneWire M q w L R T := by
      intro heq; have hv := congrArg Fin.val heq
      change offCtrlConsts M q L R + 1 = offCtrlConsts M q L R + 0 at hv; omega
    have hge : offNAOut M q L R ≤ (selCtrlScratchWire M q w L R T).val := by
      change offNAOut M q L R ≤ offCtrlConsts M q L R + 1
      unfold offCtrlConsts; omega
    dsimp [selFinalBits]
    rw [updateWire, ite_eq_right_iff.mpr fun hn => False.elim (hne1 hn)]
    refine (hded.1 _ (hnot_na _ hge)).trans ?_
    exact selPreDedupBits_other M q w L R T d _ hne1 fun r u =>
      mkBlockWire_ne_of_le (by unfold offSelDummy; omega)
  · intro z hz
    have hne1 : z ≠ selOneWire M q w L R T := by
      intro heq; rw [heq] at hz
      change offDedup M q w L R ≤ offCtrlConsts M q L R + 0 at hz
      unfold offDedup offSelDummy at hz; omega
    have hge : offNAOut M q L R ≤ z.val := by
      unfold offDedup offSelDummy offCtrlConsts at hz; omega
    dsimp [selFinalBits]
    rw [updateWire, ite_eq_right_iff.mpr fun hn => False.elim (hne1 hn)]
    refine (hded.1 _ (hnot_na _ hge)).trans ?_
    refine selPreDedupBits_other M q w L R T d z hne1 fun r u heq => ?_
    rw [heq] at hz
    have hlt := pairIdx_lt r.isLt u.isLt
    change offDedup M q w L R ≤ offSelDummy M q L R + (r.val * dummyTrialWidth q w L + u.val) at hz
    unfold offDedup at hz; omega

open Classical in
/-- Complete column evaluation of `selectTemplate M q w L R T` starting from `zeroQubits`. -/
theorem evalTemplateCircuit_selectTemplate {M q w L R T : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V)
    (x : QubitBasis (selTotalWires M q w L R T)) :
    let d_x : Fin R → QubitBasis (dummyTrialWidth q w L) :=
      fun r u => x (selDummyBlockWire M q w L R T r u)
    evalTemplateCircuit V (selectTemplate M q w L R T)
        x (zeroQubits (selTotalWires M q w L R T)) =
      if (∀ r : Fin R, ValidDummyOutcome M (d_x r)) ∧ x = selFinalBits M q w L R T d_x then
        ∏ r : Fin R, dummyTrialAmp V (d_x r)
      else 0 := by
  intro d_x
  let oneW := selOneWire M q w L R T
  let xC : TemplateCircuit q L w (selTotalWires M q w L R T) := [.pauliX oneW]
  have hxC : IsClassicalCircuit xC :=
    fun g hg => by simp only [xC, List.mem_singleton] at hg; subst hg; rfl
  have hdedC : IsClassicalCircuit (dedupPadCircuit M q w L R T) :=
    isClassicalCircuit_dedupPadCircuit M q w L R T
  let runSelDummies : TemplateCircuit q L w (selTotalWires M q w L R T) :=
    (List.finRange R).flatMap fun r =>
      dummyTrialCircuit oneW (selDummyBlockEmb M q w L R T r)
        (fun _ => by
          dsimp only [selDummyBlockEmb, Function.Embedding.coeFn_mk]
          exact mkBlockWire_ne_of_ge (by unfold offSelDummy; omega))
  have hsel_eq : selectTemplate M q w L R T =
      ((xC ++ runSelDummies) ++ dedupPadCircuit M q w L R T) ++ xC := by
    unfold selectTemplate; simp [xC, runSelDummies, oneW, List.append_assoc]
  rw [hsel_eq, evalTemplateCircuit_append, evalTemplateCircuit_mul_classical_left V hxC]
  have hx_rev : runClassicalCircuit xC.reverse x = updateWire x oneW (!x oneW) := rfl
  rw [hx_rev, evalTemplateCircuit_append, evalTemplateCircuit_mul_classical_left V hdedC,
    evalTemplateCircuit_append, evalTemplateCircuit_mul_classical_right V _ hxC]
  let y₀ := runClassicalCircuit xC (zeroQubits (selTotalWires M q w L R T))
  have hy₀_one : y₀ oneW = true := by
    change updateWire (zeroQubits _) oneW true oneW = true
    simp [updateWire]
  have hy₀_blk : ∀ (r : Fin R) (u : Fin (dummyTrialWidth q w L)),
      y₀ (selDummyBlockEmb M q w L R T r u) = false := by
    intro r u
    have hne : selDummyBlockWire M q w L R T r u ≠ oneW :=
      mkBlockWire_ne_of_ge (by unfold offSelDummy; omega)
    change updateWire (zeroQubits _) oneW true (selDummyBlockWire M q w L R T r u) = false
    simp [updateWire, hne, zeroQubits]
  have hdisj_sel : ∀ (r₁ r₂ : Fin R) (u₁ u₂ : Fin (dummyTrialWidth q w L)),
      selDummyBlockEmb M q w L R T r₁ u₁ = selDummyBlockEmb M q w L R T r₂ u₂ → r₁ = r₂ := by
    intro r₁ r₂ u₁ u₂ heq
    have hv := congrArg Fin.val heq
    change offSelDummy M q L R + (r₁.val * dummyTrialWidth q w L + u₁.val) =
      offSelDummy M q L R + (r₂.val * dummyTrialWidth q w L + u₂.val) at hv
    exact Fin.ext (pairIdx_inj u₁.isLt u₂.isLt (Nat.add_left_cancel hv)).1
  set z := runClassicalCircuit (dedupPadCircuit M q w L R T).reverse (updateWire x oneW (!x oneW))
  rw [evalTemplateCircuit_multiDummyTrials V oneW (selDummyBlockEmb M q w L R T) _ hdisj_sel
    y₀ hy₀_one hy₀_blk z]
  by_cases hz_cond : z oneW = true ∧
      (∀ zw : Fin (selTotalWires M q w L R T), zw ≠ oneW →
        (∀ (r : Fin R) u, zw ≠ selDummyBlockEmb M q w L R T r u) → z zw = y₀ zw)
  · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hz_cond)]
    let d_z : Fin R → QubitBasis (dummyTrialWidth q w L) :=
      fun r u => z (selDummyBlockWire M q w L R T r u)
    have hz_eq_pre : z = selPreDedupBits M q w L R T d_z := by
      funext zw
      by_cases hw1 : zw = oneW
      · subst hw1; exact hz_cond.1.trans (selPreDedupBits_one M q w L R T d_z).symm
      · by_cases hwb : ∃ (r : Fin R) (u : Fin (dummyTrialWidth q w L)),
            zw = selDummyBlockWire M q w L R T r u
        · rcases hwb with ⟨r, u, rfl⟩
          exact (selPreDedupBits_dummy M q w L R T d_z r u).symm
        · push Not at hwb
          have hyw : y₀ zw = false := by
            change updateWire (zeroQubits _) oneW true zw = false
            simp [updateWire, hw1, zeroQubits]
          exact (hz_cond.2 zw hw1 hwb).trans
            (hyw.trans (selPreDedupBits_other M q w L R T d_z zw hw1 hwb).symm)
    by_cases hdz_val : ∀ r : Fin R, ValidDummyOutcome M (d_z r)
    · have hded_z : updateWire x oneW (!x oneW) =
          runClassicalCircuit (dedupPadCircuit M q w L R T) (selPreDedupBits M q w L R T d_z) := by
        rw [← hz_eq_pre]
        exact (runClassicalCircuit_eq_iff_reverse (dedupPadCircuit M q w L R T) _ z).mpr rfl
      have hprops := selFinalBits_props T rfl V.hML d_z hdz_val
      have hone_after :
          runClassicalCircuit (dedupPadCircuit M q w L R T) (selPreDedupBits M q w L R T d_z) oneW =
            true := by
        have hded := runClassicalCircuit_dedupPadCircuit M q w L R T V.hML
          (selPreDedupBits M q w L R T d_z)
          (fun a bit => selPreDedupBits_other M q w L R T d_z _
            (mkBlockWire_ne_of_le (by unfold offCtrlConsts offNAOut; omega)) fun r u =>
            mkBlockWire_ne_of_le (by unfold offSelDummy offCtrlConsts offNAOut; omega))
          (fun zw h1 _ => selPreDedupBits_other M q w L R T d_z zw
            (fun heq => by
              rw [heq] at h1
              change offDedup M q w L R ≤ offCtrlConsts M q L R + 0 at h1
              unfold offDedup offSelDummy at h1; omega)
            (fun r u heq => by
              rw [heq] at h1; have := pairIdx_lt r.isLt u.isLt
              change offDedup M q w L R ≤ offSelDummy M q L R + _ at h1
              unfold offDedup at h1; omega))
          (fun r s => by
            have hp : (fun bit : Fin L =>
                selPreDedupBits M q w L R T d_z (selPathWire M q w L R T r s bit)) =
                (decodeDummyWires (d_z r)).1 s :=
              funext fun bit => selPreDedupBits_dummy M q w L R T d_z r _
            rw [hp]; exact (hdz_val r).1 s)
        have hnot_na : ¬ isSelNAQueryWire M q w L R T oneW := by
          unfold isSelNAQueryWire
          change ¬ (offCtrlConsts M q L R + 0 < compiledQueryCount M q R * L)
          unfold offCtrlConsts offNAOut; omega
        exact (hded.1 oneW hnot_na).trans (selPreDedupBits_one M q w L R T d_z)
      have hx_one_false : x oneW = false := by
        have hc := congrFun hded_z oneW
        rw [hone_after] at hc
        simpa [updateWire] using hc
      have hx_eq_final : x = selFinalBits M q w L R T d_z := by
        funext zw
        by_cases hw1 : zw = oneW
        · subst hw1; exact hx_one_false.trans hprops.2.2.2.2.2.1.symm
        · have hc := congrFun hded_z zw
          rw [updateWire, ite_eq_right_iff.mpr fun hn => False.elim (hw1 hn)] at hc
          dsimp [selFinalBits]
          rw [updateWire, ite_eq_right_iff.mpr fun hn => False.elim (hw1 hn)]
          exact hc
      have hdx_eq_dz : d_x = d_z := by
        funext r u
        dsimp [d_x]
        rw [hx_eq_final]
        exact hprops.1 r u
      rw [← hdx_eq_dz] at hdz_val hx_eq_final
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨hdz_val, hx_eq_final⟩)]
      refine Finset.prod_congr rfl fun r _ => ?_
      congr 1; funext u
      exact (congrFun (congrFun hdx_eq_dz r) u).symm
    · push Not at hdz_val
      rcases hdz_val with ⟨r₀, hr₀⟩
      have hp0 : (∏ r : Fin R, dummyTrialAmp V (d_z r)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₀) (dummyTrialAmp_eq_zero_of_not_valid V hvalid _ hr₀)
      have hrhs0 : (if (∀ r : Fin R, ValidDummyOutcome M (d_x r)) ∧
          x = selFinalBits M q w L R T d_x then ∏ r : Fin R, dummyTrialAmp V (d_x r) else 0) = 0 := by
        by_cases hcond : (∀ r : Fin R, ValidDummyOutcome M (d_x r)) ∧
            x = selFinalBits M q w L R T d_x
        · exfalso
          have hprops := selFinalBits_props T rfl V.hML d_x hcond.1
          have hx_one : x oneW = false := by rw [hcond.2]; exact hprops.2.2.2.2.2.1
          have hupd : updateWire x oneW (!x oneW) =
              runClassicalCircuit (dedupPadCircuit M q w L R T) (selPreDedupBits M q w L R T d_x) := by
            funext zw
            by_cases hw1 : zw = oneW
            · subst hw1
              rw [hx_one]; simp only [updateWire, ↓reduceIte, Bool.not_false]
              have hded := runClassicalCircuit_dedupPadCircuit M q w L R T V.hML
                (selPreDedupBits M q w L R T d_x)
                (fun a bit => selPreDedupBits_other M q w L R T d_x _
                  (mkBlockWire_ne_of_le (by unfold offCtrlConsts offNAOut; omega)) fun r u =>
                  mkBlockWire_ne_of_le (by unfold offSelDummy offCtrlConsts offNAOut; omega))
                (fun zw' h1 _ => selPreDedupBits_other M q w L R T d_x zw'
                  (fun heq => by
                    rw [heq] at h1
                    change offDedup M q w L R ≤ offCtrlConsts M q L R + 0 at h1
                    unfold offDedup offSelDummy at h1; omega)
                  (fun r u heq => by
                    rw [heq] at h1; have := pairIdx_lt r.isLt u.isLt
                    change offDedup M q w L R ≤ offSelDummy M q L R + _ at h1
                    unfold offDedup at h1; omega))
                (fun r s => by
                  have hp : (fun bit : Fin L =>
                      selPreDedupBits M q w L R T d_x (selPathWire M q w L R T r s bit)) =
                      (decodeDummyWires (d_x r)).1 s :=
                    funext fun bit => selPreDedupBits_dummy M q w L R T d_x r _
                  rw [hp]; exact (hcond.1 r).1 s)
              have hnot_na : ¬ isSelNAQueryWire M q w L R T oneW := by
                unfold isSelNAQueryWire
                change ¬ (offCtrlConsts M q L R + 0 < compiledQueryCount M q R * L)
                unfold offCtrlConsts offNAOut; omega
              exact ((hded.1 oneW hnot_na).trans (selPreDedupBits_one M q w L R T d_x)).symm
            · have hc := congrFun hcond.2 zw
              dsimp [selFinalBits] at hc
              rw [updateWire, ite_eq_right_iff.mpr fun hn => False.elim (hw1 hn)] at hc
              rw [updateWire, ite_eq_right_iff.mpr fun hn => False.elim (hw1 hn)]
              exact hc
          have hzeq : z = selPreDedupBits M q w L R T d_x := by
            dsimp [z]; rw [hupd, runClassicalCircuit_reverse]
          have hdzeq : d_z r₀ = d_x r₀ := by
            funext u; dsimp [d_z]; rw [hzeq, selPreDedupBits_dummy]
          exact hr₀ (hdzeq ▸ hcond.1 r₀)
        · exact ite_eq_right_iff.mpr fun hn => False.elim (hcond hn)
      exact hp0.trans hrhs0.symm
  · rw [ite_eq_right_iff.mpr fun hn => False.elim (hz_cond hn)]
    refine (ite_eq_right_iff.mpr fun hcond => ?_).symm
    exfalso
    apply hz_cond
    have hprops := selFinalBits_props T rfl V.hML d_x hcond.1
    have hx_one : x oneW = false := by rw [hcond.2]; exact hprops.2.2.2.2.2.1
    have hupd : updateWire x oneW (!x oneW) =
        runClassicalCircuit (dedupPadCircuit M q w L R T) (selPreDedupBits M q w L R T d_x) := by
      funext zw
      by_cases hw1 : zw = oneW
      · subst hw1
        rw [hx_one]; simp only [updateWire, ↓reduceIte, Bool.not_false]
        have hded := runClassicalCircuit_dedupPadCircuit M q w L R T V.hML
          (selPreDedupBits M q w L R T d_x)
          (fun a bit => selPreDedupBits_other M q w L R T d_x _
            (mkBlockWire_ne_of_le (by unfold offCtrlConsts offNAOut; omega)) fun r u =>
            mkBlockWire_ne_of_le (by unfold offSelDummy offCtrlConsts offNAOut; omega))
          (fun zw' h1 _ => selPreDedupBits_other M q w L R T d_x zw'
            (fun heq => by
              rw [heq] at h1
              change offDedup M q w L R ≤ offCtrlConsts M q L R + 0 at h1
              unfold offDedup offSelDummy at h1; omega)
            (fun r u heq => by
              rw [heq] at h1; have := pairIdx_lt r.isLt u.isLt
              change offDedup M q w L R ≤ offSelDummy M q L R + _ at h1
              unfold offDedup at h1; omega))
          (fun r s => by
            have hp : (fun bit : Fin L =>
                selPreDedupBits M q w L R T d_x (selPathWire M q w L R T r s bit)) =
                (decodeDummyWires (d_x r)).1 s :=
              funext fun bit => selPreDedupBits_dummy M q w L R T d_x r _
            rw [hp]; exact (hcond.1 r).1 s)
        have hnot_na : ¬ isSelNAQueryWire M q w L R T oneW := by
          unfold isSelNAQueryWire
          change ¬ (offCtrlConsts M q L R + 0 < compiledQueryCount M q R * L)
          unfold offCtrlConsts offNAOut; omega
        exact ((hded.1 oneW hnot_na).trans (selPreDedupBits_one M q w L R T d_x)).symm
      · have hc := congrFun hcond.2 zw
        dsimp [selFinalBits] at hc
        rw [updateWire, ite_eq_right_iff.mpr fun hn => False.elim (hw1 hn)] at hc
        rw [updateWire, ite_eq_right_iff.mpr fun hn => False.elim (hw1 hn)]
        exact hc
    have hzeq : z = selPreDedupBits M q w L R T d_x := by
      dsimp [z]; rw [hupd, runClassicalCircuit_reverse]
    rw [hzeq]
    refine ⟨selPreDedupBits_one M q w L R T d_x, fun zw hw1 hwb => ?_⟩
    rw [selPreDedupBits_other M q w L R T d_x zw hw1 hwb]
    change false = updateWire (zeroQubits _) oneW true zw
    simp [updateWire, hw1, zeroQubits]

/-- Duplicate-free non-adaptive query tuple `J : Fin (compiledQueryCount M q R) ↪ Fin M` extracted
from `selFinalBits M q w L R T d` on valid dummy outcomes `d`. -/
def selQueryTupleOf {M q w L R : ℕ} (T : ℕ) (hML : M ≤ 2 ^ L)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r : Fin R, ValidDummyOutcome M (d r)) :
    Fin (compiledQueryCount M q R) ↪ Fin M where
  toFun a :=
    ⟨bitVecToNat (fun bit : Fin L => selFinalBits M q w L R T d (selNAQueryWire M q w L R T a bit)),
     (selFinalBits_props T rfl hML d hd).2.1 a⟩
  inj' _ _ h := (selFinalBits_props T rfl hML d hd).2.2.1 (congrArg Fin.val h)

lemma selFinalBits_naQuery_eq {M q w L R : ℕ} (T : ℕ) (hML : M ≤ 2 ^ L)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r : Fin R, ValidDummyOutcome M (d r)) :
    (decodeNAWorkspaceWires (compiledQueryCount M q R) L (compiledWorkspaceWidth M q w L R T)
      (selFinalBits M q w L R T d)).1 =
      fun a => natToBitVec L ((selQueryTupleOf T hML d hd) a).val := by
  funext a
  have hw_eq :
      (decodeNAWorkspaceWires (compiledQueryCount M q R) L (compiledWorkspaceWidth M q w L R T)
        (selFinalBits M q w L R T d)).1 a =
      (fun bit : Fin L => selFinalBits M q w L R T d (selNAQueryWire M q w L R T a bit)) := by
    funext bit
    dsimp [decodeNAWorkspaceWires]
    congr 1
    apply Fin.ext
    change a.val * L + bit.val = 0 + (a.val * L + bit.val)
    omega
  rw [hw_eq]
  have hval : ((selQueryTupleOf T hML d hd) a).val =
      bitVecToNat (fun bit : Fin L => selFinalBits M q w L R T d (selNAQueryWire M q w L R T a bit)) := rfl
  rw [hval, natToBitVec_bitVecToNat]

/-- Unique slot embedding `Fin q ↪ Fin (compiledQueryCount M q R)` locating round `r`'s path
`pathOfValidDummy (d r) (hd r)` inside `selQueryTupleOf T hML d hd`. -/
def selRoundSlotOf {M q w L R : ℕ} (T : ℕ) (hML : M ≤ 2 ^ L)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r : Fin R, ValidDummyOutcome M (d r)) (r : Fin R) :
    Fin q ↪ Fin (compiledQueryCount M q R) where
  toFun s := Classical.choose ((selFinalBits_props T rfl hML d hd).2.2.2.1 r s)
  inj' s₁ s₂ h := by
    dsimp at h
    have h₁ := Classical.choose_spec ((selFinalBits_props T rfl hML d hd).2.2.2.1 r s₁)
    have h₂ := Classical.choose_spec ((selFinalBits_props T rfl hML d hd).2.2.2.1 r s₂)
    have hbits : (decodeDummyWires (d r)).1 s₁ = (decodeDummyWires (d r)).1 s₂ := by
      funext bit; rw [← h₁ bit, h, h₂ bit]
    exact (hd r).2 (congrArg bitVecToNat hbits)

lemma selQueryTupleOf_comp_roundSlot {M q w L R : ℕ} (T : ℕ) (hML : M ≤ 2 ^ L)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r : Fin R, ValidDummyOutcome M (d r)) (r : Fin R) (s : Fin q) :
    selQueryTupleOf T hML d hd (selRoundSlotOf T hML d hd r s) =
      pathOfValidDummy (d r) (hd r) s := by
  apply Fin.ext
  have ha := Classical.choose_spec ((selFinalBits_props T rfl hML d hd).2.2.2.1 r s)
  change bitVecToNat (fun bit : Fin L =>
      selFinalBits M q w L R T d
        (selNAQueryWire M q w L R T (Classical.choose ((selFinalBits_props T rfl hML d hd).2.2.2.1 r s)) bit)) =
    bitVecToNat ((decodeDummyWires (d r)).1 s)
  congr 1
  funext bit
  exact ha bit

lemma selRoundSlotOf_match_iff {M q w L R : ℕ} (T : ℕ) (hML : M ≤ 2 ^ L)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r : Fin R, ValidDummyOutcome M (d r)) (r : Fin R)
    (s : Fin q) (a : Fin (compiledQueryCount M q R)) :
    (∀ bit : Fin L,
      selFinalBits M q w L R T d (selPathWire M q w L R T r s bit) =
        selFinalBits M q w L R T d (selNAQueryWire M q w L R T a bit)) ↔
      a = selRoundSlotOf T hML d hd r s := by
  have hp_props := selFinalBits_props T rfl hML d hd
  dsimp only at hp_props
  have hpath_val : ∀ bit : Fin L,
      selFinalBits M q w L R T d (selPathWire M q w L R T r s bit) =
        (decodeDummyWires (d r)).1 s bit :=
    fun bit => hp_props.1 r _
  have hslot := Classical.choose_spec (hp_props.2.2.2.1 r s)
  constructor
  · intro h
    apply hp_props.2.2.1
    change bitVecToNat _ = bitVecToNat _
    congr 1; funext bit
    rw [← h bit, hpath_val bit]
    exact (hslot bit).symm
  · rintro rfl bit
    rw [hpath_val bit]
    exact (hslot bit).symm

/-- **`ValidDistinctQueriesNA` for `compileNonAdaptive R T V`**. -/
theorem validDistinctQueriesNA_compileNonAdaptive {M q w L : ℕ} (R T : ℕ)
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V) :
    ValidDistinctQueriesNA (compileNonAdaptive R T V) := by
  classical
  refine ⟨Nat.min_le_right (R * q) M, fun raw hbad s => ?_⟩
  let q' := compiledQueryCount M q R
  let w' := compiledWorkspaceWidth M q w L R T
  let e := decodeNAWorkspaceWiresEquiv q' L w'
  rw [naRawTupleProj, Matrix.diagonal_mul]
  by_cases hs : s.1 = raw
  · simp only [hs, ↓reduceIte, one_mul]
    change (Matrix.reindex e e (evalTemplateCircuit V (selectTemplate M q w L R T)))
        s (initNAWorkspace q' L w') = 0
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hinit : e.symm (initNAWorkspace q' L w') = zeroQubits (selTotalWires M q w L R T) := by
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    rw [hinit, evalTemplateCircuit_selectTemplate V hvalid]
    set x := e.symm s
    let d_x : Fin R → QubitBasis (dummyTrialWidth q w L) :=
      fun r u => x (selDummyBlockWire M q w L R T r u)
    by_cases hcond : (∀ r : Fin R, ValidDummyOutcome M (d_x r)) ∧ x = selFinalBits M q w L R T d_x
    · exfalso
      rcases hcond with ⟨hdx_val, hx_eq⟩
      have hs_eq : s = decodeNAWorkspaceWires q' L w' x := (e.apply_symm_apply s).symm
      have hraw : raw = fun a => natToBitVec L ((selQueryTupleOf T V.hML d_x hdx_val) a).val := by
        rw [← hs, hs_eq, hx_eq]
        exact selFinalBits_naQuery_eq T V.hML d_x hdx_val
      have hdecode_raw : ∀ a : Fin q',
          bitVecToNat (raw a) = ((selQueryTupleOf T V.hML d_x hdx_val) a).val := by
        intro a
        rw [hraw]
        exact bitVecToNat_natToBitVec
          (Nat.lt_of_lt_of_le ((selQueryTupleOf T V.hML d_x hdx_val) a).isLt V.hML)
      rcases hbad with ⟨a, ha⟩ | hninj
      · rw [hdecode_raw a] at ha
        exact Nat.not_le_of_gt ((selQueryTupleOf T V.hML d_x hdx_val) a).isLt ha
      · apply hninj
        intro a₁ a₂ heq
        dsimp at heq
        rw [hdecode_raw a₁, hdecode_raw a₂] at heq
        exact (selQueryTupleOf T V.hML d_x hdx_val).injective (Fin.ext heq)
    · exact ite_eq_right_iff.mpr fun hn => False.elim (hcond hn)
  · simp [hs]

/-! ## 5. General Probability Conservation for `ValidDistinctQueriesNA` Verifiers -/

theorem sum_naOutcomeOp_conjTranspose_mul {M q' w' L' : ℕ}
    (V_NA : NonAdaptiveQPCPVerifier M q' w' L') (hvalid : ValidDistinctQueriesNA V_NA) :
    (∑ J : Fin q' ↪ Fin M,
      ((naOutcomeOp V_NA J true)ᴴ * (naOutcomeOp V_NA J true) +
       (naOutcomeOp V_NA J false)ᴴ * (naOutcomeOp V_NA J false))) = 1 := by
  have hdiag_proj : ∀ b : Bool,
      ((naOutProj q' L' w' b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) =
        Matrix.diagonal (fun wp : NAWorkspace q' L' w' × QubitBasis M =>
          if wp.1.2.1 = b then (1 : ℂ) else 0) := by
    intro b
    ext ⟨ws₁, p₁⟩ ⟨ws₂, p₂⟩
    by_cases hw : ws₁ = ws₂ <;> by_cases hp : p₁ = p₂
    · subst hw; subst hp; simp [naOutProj, Matrix.kroneckerMap_apply]
    · simp [naOutProj, Matrix.kroneckerMap_apply, hw, hp]
    · simp [naOutProj, Matrix.kroneckerMap_apply, hw, hp]
    · simp [naOutProj, Matrix.kroneckerMap_apply, hw, hp]
  have hout_sum :
      ((naOutProj q' L' w' true) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ))ᴴ *
        ((naOutProj q' L' w' true) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) +
      ((naOutProj q' L' w' false) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ))ᴴ *
        ((naOutProj q' L' w' false) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) = 1 := by
    rw [hdiag_proj true, hdiag_proj false, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
    ext wp₁ wp₂
    by_cases h : wp₁ = wp₂
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; cases hb : wp₁.1.2.1 <;> simp [hb]
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hterm : ∀ J : Fin q' ↪ Fin M,
      (naOutcomeOp V_NA J true)ᴴ * (naOutcomeOp V_NA J true) +
        (naOutcomeOp V_NA J false)ᴴ * (naOutcomeOp V_NA J false) =
      let S_J := ((naTupleProj q' L' w' J * V_NA.selectUnitary) ⊗ₖ
        (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
        workspaceInitEmbed (initNAWorkspace q' L' w') M
      S_Jᴴ * S_J := by
    intro J
    set S_J := ((naTupleProj q' L' w' J * V_NA.selectUnitary) ⊗ₖ
      (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
      workspaceInitEmbed (initNAWorkspace q' L' w') M
    set U_J := embedLocalOp J V_NA.verifyUnitary
    have hUJ : U_Jᴴ * U_J = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (embedLocalOp_mem_unitaryGroup J V_NA.verify_unitary)
    let P_t := (naOutProj q' L' w' true) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)
    let P_f := (naOutProj q' L' w' false) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)
    have h1 : naOutcomeOp V_NA J true = P_t * U_J * S_J := rfl
    have h2 : naOutcomeOp V_NA J false = P_f * U_J * S_J := rfl
    rw [h1, h2]
    calc
      (P_t * U_J * S_J)ᴴ * (P_t * U_J * S_J) + (P_f * U_J * S_J)ᴴ * (P_f * U_J * S_J)
          = S_Jᴴ * U_Jᴴ * (P_tᴴ * P_t + P_fᴴ * P_f) * U_J * S_J := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = S_Jᴴ * (U_Jᴴ * U_J) * S_J := by rw [hout_sum]; simp [Matrix.mul_assoc]
      _ = S_Jᴴ * S_J := by rw [hUJ, Matrix.mul_one]
  simp_rw [hterm]
  ext p₁ p₂
  rw [Matrix.sum_apply, Matrix.one_apply]
  have hentry : ∀ J : Fin q' ↪ Fin M,
      ((((naTupleProj q' L' w' J * V_NA.selectUnitary) ⊗ₖ
          (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
        workspaceInitEmbed (initNAWorkspace q' L' w') M)ᴴ *
       (((naTupleProj q' L' w' J * V_NA.selectUnitary) ⊗ₖ
          (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
        workspaceInitEmbed (initNAWorkspace q' L' w') M)) p₁ p₂ =
      if p₁ = p₂ then
        ∑ ws : NAWorkspace q' L' w',
          if ws.1 = (fun a => natToBitVec L' (J a).val) then
            star (V_NA.selectUnitary ws (initNAWorkspace q' L' w')) *
              V_NA.selectUnitary ws (initNAWorkspace q' L' w')
          else 0
      else 0 := by
    intro J
    have hSJ : ∀ (ws : NAWorkspace q' L' w') (q_out q_in : QubitBasis M),
        ((((naTupleProj q' L' w' J * V_NA.selectUnitary) ⊗ₖ
            (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
          workspaceInitEmbed (initNAWorkspace q' L' w') M)) (ws, q_out) q_in =
        if q_out = q_in ∧ ws.1 = (fun a => natToBitVec L' (J a).val) then
          V_NA.selectUnitary ws (initNAWorkspace q' L' w')
        else 0 := by
      intro ws q_out q_in
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (initNAWorkspace q' L' w')
        (fun w₀ _ hw₀ => Finset.sum_eq_zero fun q₀ _ => by
          simp [workspaceInitEmbed, hw₀])
        (by simp)]
      rw [Finset.sum_eq_single q_in
        (fun q₀ _ hq₀ => by simp [workspaceInitEmbed, hq₀])
        (by simp)]
      simp only [workspaceInitEmbed, Matrix.of_apply, true_and, ↓reduceIte, mul_one,
        Matrix.kroneckerMap_apply, Matrix.one_apply, naTupleProj, naRawTupleProj,
        Matrix.diagonal_mul]
      by_cases h1 : q_out = q_in <;> by_cases h2 : ws.1 = (fun a => natToBitVec L' (J a).val) <;>
        simp [h1, h2]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hp : p₁ = p₂
    · subst hp
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn rfl)]
      refine Finset.sum_congr rfl fun ws _ => ?_
      rw [Finset.sum_eq_single p₁
        (fun qm _ hqm => by
          rw [Matrix.conjTranspose_apply, hSJ ws qm p₁]
          simp [hqm])
        (by simp)]
      rw [Matrix.conjTranspose_apply, hSJ ws p₁ p₁]
      by_cases h2 : ws.1 = (fun a => natToBitVec L' (J a).val) <;> simp [h2]
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (hp hn)]
      refine Finset.sum_eq_zero fun ws _ => Finset.sum_eq_zero fun qm _ => ?_
      rw [Matrix.conjTranspose_apply, hSJ ws qm p₁, hSJ ws qm p₂]
      by_cases h1 : qm = p₁
      · subst h1; simp [hp]
      · simp [h1]
  simp_rw [hentry]
  by_cases hp : p₁ = p₂
  · subst hp
    simp only [↓reduceIte]
    rw [Finset.sum_comm]
    have hU1 : (V_NA.selectUnitary)ᴴ * V_NA.selectUnitary = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp V_NA.select_unitary
    have hdiag : ((V_NA.selectUnitary)ᴴ * V_NA.selectUnitary)
        (initNAWorkspace q' L' w') (initNAWorkspace q' L' w') = 1 := by
      rw [hU1]; simp
    rw [Matrix.mul_apply] at hdiag
    rw [← hdiag]
    refine Finset.sum_congr rfl fun ws _ => ?_
    rw [Matrix.conjTranspose_apply]
    by_cases hgood : (∀ a : Fin q', bitVecToNat (ws.1 a) < M) ∧
        Function.Injective (fun a : Fin q' => bitVecToNat (ws.1 a))
    · let J₀ : Fin q' ↪ Fin M :=
        ⟨fun a => ⟨bitVecToNat (ws.1 a), hgood.1 a⟩,
         fun _ _ h => hgood.2 (congrArg Fin.val h)⟩
      have hws_J₀ : ws.1 = (fun a => natToBitVec L' (J₀ a).val) := by
        funext a; dsimp [J₀]; exact (natToBitVec_bitVecToNat (ws.1 a)).symm
      rw [Finset.sum_eq_single J₀
        (fun J _ hJ => by
          have hne : ws.1 ≠ (fun a => natToBitVec L' (J a).val) := by
            intro heq
            apply hJ
            ext a
            have ha := congrArg bitVecToNat (congrFun heq a)
            rw [bitVecToNat_natToBitVec (Nat.lt_of_lt_of_le (J a).isLt V_NA.hML)] at ha
            exact ha.symm
          simp [hne])
        (by simp)]
      simp [hws_J₀]
    · have hbad : (∃ a : Fin q', M ≤ bitVecToNat (ws.1 a)) ∨
          ¬ Function.Injective (fun a : Fin q' => bitVecToNat (ws.1 a)) := by
        by_cases h1 : ∀ a : Fin q', bitVecToNat (ws.1 a) < M
        · exact Or.inr fun h2 => hgood ⟨h1, h2⟩
        · push Not at h1; exact Or.inl h1
      have hzero := hvalid.2 ws.1 hbad ws
      rw [naRawTupleProj, Matrix.diagonal_mul] at hzero
      simp only [↓reduceIte, one_mul] at hzero
      rw [hzero, mul_zero]
      exact Finset.sum_eq_zero fun J _ => by simp
  · simp [hp]

theorem acceptProbNA_add_rejectProbNA_eq_one {M q' w' L' : ℕ}
    (V_NA : NonAdaptiveQPCPVerifier M q' w' L') (hvalid : ValidDistinctQueriesNA V_NA)
    {ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hξ : IsDensityMatrix ξ) :
    V_NA.acceptProbNA ξ + V_NA.rejectProbNA ξ = 1 := by
  unfold NonAdaptiveQPCPVerifier.acceptProbNA NonAdaptiveQPCPVerifier.rejectProbNA
  rw [← Finset.sum_add_distrib]
  have hsum :
      (∑ J : Fin q' ↪ Fin M,
        (((naOutcomeOp V_NA J true)ᴴ * (naOutcomeOp V_NA J true) * ξ).trace.re +
         ((naOutcomeOp V_NA J false)ᴴ * (naOutcomeOp V_NA J false) * ξ).trace.re)) =
      (((∑ J : Fin q' ↪ Fin M,
          ((naOutcomeOp V_NA J true)ᴴ * (naOutcomeOp V_NA J true) +
           (naOutcomeOp V_NA J false)ᴴ * (naOutcomeOp V_NA J false))) * ξ).trace).re := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  rw [hsum, sum_naOutcomeOp_conjTranspose_mul V_NA hvalid, Matrix.one_mul, hξ.2, Complex.one_re]

end TruthMines.Results.PerfectCompletenessQPCP
end
