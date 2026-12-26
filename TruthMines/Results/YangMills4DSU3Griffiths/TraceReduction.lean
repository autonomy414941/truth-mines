module

public import TruthMines.Results.YangMills4DSU3Griffiths.MinimalSurface

/-!
# Multi-Trace Sewing Soundness and Exact 56-th Order Moment Evaluation in 4D `SU(3)` Lattice Gauge Theory

Connects the 119-step syntactic reduction certificate in `TraceReductionCert`, the elementary `SU(3)`
Haar integration identities in `HaarSU3`, and global periodic-torus `ℤ₃` minimal-surface uniqueness
in `MinimalSurface` (`M ≥ 63`), proving:

1. `integral_multiTrace_sigmaSurface`: for all `M ≥ 8`,
   `∫ U, multiTrace U (embedTraceWords M initialSigmaTraceWords) ∂(configHaar3 M) = -((1 / 3 : ℂ) ^ 57)`.
2. `integral_wilsonLoopReal_mul_pow_eq_zero_of_lt`: for all `M ≥ 63` and `n < 56`,
   `∫ U, wilsonLoopReal (witnessLoop M) U * (totalPlaquetteRealTrace U) ^ n ∂(configHaar3 M) = 0`.
3. `integral_wilsonLoopReal_mul_pow_fifty_six`: for all `M ≥ 63`,
   `∫ U, wilsonLoopReal (witnessLoop M) U * (totalPlaquetteRealTrace U) ^ 56 ∂(configHaar3 M) =
     -((Nat.factorial 56 : ℝ) / (9 * (18 : ℝ) ^ 56))`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.YangMills4DSU3Griffiths

open MeasureTheory Finset
open scoped BigOperators

/-! ## Section 1: Soundness of the 119-Step Multi-Trace Reduction Certificate -/

/-- Kernel-checked (`:= rfl`) link-validity of every step in `initialSigmaTraceWords`. -/
theorem cert_initialSigmaTraceWords_valid :
    (initialSigmaTraceWords.all fun w => w.all fun st => isValidLinkAddr st.1) = true :=
  rfl

/-- Embeds a list of box words into `List (List (OrientedLink4D M))`. -/
def embedTraceWords (M : ℕ) (words : List (List BoxStep)) :
    List (List (OrientedLink4D M)) :=
  words.map fun w => w.map (embedBoxStep M)

/-- Invariant asserting that every box step in `words` lies on a valid box link. -/
def AllValidBoxWords (words : List (List BoxStep)) : Prop :=
  ∀ w ∈ words, ∀ st ∈ w, isValidLinkAddr st.1 = true

theorem allValidBoxWords_initial : AllValidBoxWords initialSigmaTraceWords := by
  have hc := cert_initialSigmaTraceWords_valid
  simp only [List.all_eq_true] at hc
  exact hc

private theorem trace_loopHolonomy_rotateList {M : ℕ} (U : GaugeConfig3 M)
    (w : List (OrientedLink4D M)) (r : ℕ) :
    (loopHolonomy U (rotateList w r)).1.trace = (loopHolonomy U w).1.trace := by
  have hsplit : w.take r ++ w.drop r = w := List.take_append_drop r w
  conv_rhs => rw [← hsplit]
  unfold rotateList
  rw [loopHolonomy_append, loopHolonomy_append]
  exact Matrix.trace_mul_comm (loopHolonomy U (w.drop r)).1 (loopHolonomy U (w.take r)).1

private theorem rotateList_map {α β : Type} (f : α → β) (w : List α) (r : ℕ) :
    rotateList (w.map f) r = (rotateList w r).map f := by
  simp [rotateList, List.map_append, List.map_drop, List.map_take]

private theorem mem_of_mem_rotateList {α : Type} {x : α} {w : List α} {r : ℕ}
    (h : x ∈ rotateList w r) : x ∈ w := by
  unfold rotateList at h
  rcases List.mem_append.mp h with hd | ht
  · exact List.mem_of_mem_drop hd
  · exact List.mem_of_mem_take ht

private theorem multiTrace_perm {M : ℕ} (U : GaugeConfig3 M)
    {l₁ l₂ : List (List (OrientedLink4D M))} (hp : l₁.Perm l₂) :
    multiTrace U l₁ = multiTrace U l₂ := by
  unfold multiTrace
  exact (hp.map _).prod_eq

private theorem getElem?_removeIdx_and_replaceIdx {α : Type} :
    ∀ (xs : List α) (i : ℕ) {w : α}, xs[i]? = some w →
      xs.Perm (w :: removeIdx xs i) ∧
      ∀ (v : α), (replaceIdx xs i v).Perm (v :: removeIdx xs i)
  | [], _, _, h => by simp at h
  | x :: xs, 0, w, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨List.Perm.refl _, fun _ => List.Perm.refl _⟩
  | x :: xs, i + 1, w, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨hp1, hp2⟩ := getElem?_removeIdx_and_replaceIdx xs i h
    refine ⟨?_, fun v => ?_⟩
    · dsimp [removeIdx]
      exact (hp1.cons x).trans (List.Perm.swap w x _)
    · dsimp [removeIdx, replaceIdx]
      exact ((hp2 v).cons x).trans (List.Perm.swap v x _)

private theorem mem_removeIdx_sub {α : Type} :
    ∀ (xs : List α) (i : ℕ) {y : α}, y ∈ removeIdx xs i → y ∈ xs
  | [], _, _, h => h
  | _ :: xs, 0, _, h => List.mem_cons_of_mem _ h
  | x :: xs, i + 1, _, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_removeIdx_sub xs i htl)

private theorem getElem?_removeIdx_of_lt {α : Type} :
    ∀ (xs : List α) {i j : ℕ}, i < j → (removeIdx xs j)[i]? = xs[i]?
  | [], _, _, _ => rfl
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: xs, i + 1, j + 1, hlt => by
    dsimp [removeIdx]
    exact getElem?_removeIdx_of_lt xs (by omega)

private theorem perm_removeTwoIdx {α : Type} (xs : List α) {i j : ℕ} (hne : i ≠ j)
    {w₁ w₂ : α} (h1 : xs[i]? = some w₁) (h2 : xs[j]? = some w₂) :
    xs.Perm (w₁ :: w₂ :: removeTwoIdx xs i j) := by
  unfold removeTwoIdx
  by_cases hij : Nat.ble i j = true
  · have hlt : i < j := by have := Nat.ble_eq.mp hij; omega
    simp only [hij, ↓reduceIte]
    have hp_j := (getElem?_removeIdx_and_replaceIdx xs j h2).1
    have h1' : (removeIdx xs j)[i]? = some w₁ := by
      rw [getElem?_removeIdx_of_lt xs hlt]; exact h1
    have hp_i := (getElem?_removeIdx_and_replaceIdx (removeIdx xs j) i h1').1
    exact (hp_j.trans (hp_i.cons w₂)).trans (List.Perm.swap w₁ w₂ _)
  · have hbf : Nat.ble i j = false := Bool.eq_false_iff.mpr hij
    have hlt : j < i := by
      have hnot : ¬(i ≤ j) := fun hle => hij (Nat.ble_eq.mpr hle)
      omega
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    have hp_i := (getElem?_removeIdx_and_replaceIdx xs i h1).1
    have h2' : (removeIdx xs i)[j]? = some w₂ := by
      rw [getElem?_removeIdx_of_lt xs hlt]; exact h2
    have hp_j := (getElem?_removeIdx_and_replaceIdx (removeIdx xs i) j h2').1
    exact hp_i.trans (hp_j.cons w₁)

private theorem wordEqB_iff_eq : ∀ (w₁ w₂ : List BoxStep), wordEqB w₁ w₂ = true ↔ w₁ = w₂
  | [], [] => by simp [wordEqB]
  | [], _ :: _ => by simp [wordEqB]
  | _ :: _, [] => by simp [wordEqB]
  | (e1, b1) :: r1, (e2, b2) :: r2 => by
    simp only [wordEqB, Bool.and_eq_true, BoxAddr.beq_iff_eq, wordEqB_iff_eq r1 r2,
      List.cons.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨he, hb⟩, hr⟩
      have hb' : b1 = b2 := by cases b1 <;> cases b2 <;> first | rfl | exact absurd hb (by decide)
      exact ⟨⟨he, hb'⟩, hr⟩
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩
      cases b1 <;> exact ⟨⟨rfl, rfl⟩, rfl⟩

private theorem not_mem_embed_of_wordNotContainsLink {M : ℕ} (hM : 8 ≤ M)
    {ea : BoxAddr} (hea : isValidLinkAddr ea = true)
    {w : List BoxStep} (hw_val : ∀ st ∈ w, isValidLinkAddr st.1 = true)
    (hnot : wordNotContainsLink ea w = true) :
    embedBoxLink M ea ∉ (w.map (embedBoxStep M)).map Prod.fst := by
  unfold wordNotContainsLink at hnot
  simp only [Bool.not_eq_true', List.any_eq_false, BoxAddr.beq_iff_eq] at hnot
  rw [List.map_map]
  intro hmem
  rcases List.mem_map.mp hmem with ⟨st, hst, heq⟩
  dsimp [Function.comp, embedBoxStep] at heq
  exact hnot st hst (embedBoxLink_inj hM (hw_val st hst) hea heq)

private theorem applyTraceStep_sound {M : ℕ} [NeZero M] (hM : 8 ≤ M)
    {words words' : List (List BoxStep)} {k k' : ℕ} {step : TraceStep}
    (hval : AllValidBoxWords words)
    (hstep : applyTraceStep (words, k) step = some (words', k')) :
    AllValidBoxWords words' ∧
    ((1 / 3 : ℂ) ^ k *
        ∫ U : GaugeConfig3 M, multiTrace U (embedTraceWords M words) ∂(configHaar3 M) =
      (1 / 3 : ℂ) ^ k' *
        ∫ U : GaugeConfig3 M, multiTrace U (embedTraceWords M words') ∂(configHaar3 M)) := by
  cases step with
  | cancel wIdx rot =>
    dsimp only [applyTraceStep] at hstep
    cases hw : words[wIdx]? with
    | none => rw [hw] at hstep; simp at hstep
    | some w =>
      rw [hw] at hstep
      dsimp at hstep
      split_ifs at hstep with hlen
      cases hrw : rotateList w rot with
      | nil => rw [hrw] at hstep; simp at hstep
      | cons st1 rest1 =>
        cases rest1 with
        | nil =>
          rcases st1 with ⟨e1, b1⟩
          rw [hrw] at hstep; simp at hstep
        | cons st2 tail =>
          rcases st1 with ⟨e1, b1⟩
          rcases st2 with ⟨e2, b2⟩
          rw [hrw] at hstep
          dsimp at hstep
          split_ifs at hstep with hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, BoxAddr.beq_iff_eq, Bool.not_eq_true'] at hcond
          rcases hcond with ⟨he_eq, hb_neq⟩
          subst he_eq
          have hw_mem : w ∈ words := List.mem_of_getElem? hw
          obtain ⟨hp_orig, hp_rep⟩ := getElem?_removeIdx_and_replaceIdx words wIdx hw
          refine ⟨?_, ?_⟩
          · intro w' hw' st hst
            rcases List.mem_cons.mp ((hp_rep tail).subset hw') with rfl | hrem
            · have hrot_mem : st ∈ rotateList w rot := by
                rw [hrw]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hst)
              exact hval w hw_mem st (mem_of_mem_rotateList hrot_mem)
            · exact hval w' (mem_removeIdx_sub words wIdx hrem) st hst
          · congr 1
            refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
            dsimp only [embedTraceWords]
            rw [multiTrace_perm U (hp_orig.map _), multiTrace_perm U ((hp_rep tail).map _)]
            simp only [List.map_cons, multiTrace_cons]
            congr 1
            rw [← trace_loopHolonomy_rotateList U (w.map (embedBoxStep M)) rot,
              rotateList_map, hrw]
            simp only [List.map_cons, loopHolonomy, List.prod_cons]
            have hcancel : stepHolonomy U (embedBoxStep M (e1, b1)) *
                stepHolonomy U (embedBoxStep M (e1, b2)) = 1 := by
              cases b1 <;> cases b2
              · exact absurd hb_neq (by decide)
              · simp [stepHolonomy, embedBoxStep]
              · simp [stepHolonomy, embedBoxStep]
              · exact absurd hb_neq (by decide)
            rw [← mul_assoc, hcancel, one_mul]
  | merge ea idx1 rot1 idx2 rot2 =>
    dsimp only [applyTraceStep] at hstep
    split_ifs at hstep with hidx_eq
    cases hw1 : words[idx1]? with
    | none => rw [hw1] at hstep; simp at hstep
    | some w1 =>
      cases hw2 : words[idx2]? with
      | none => rw [hw1, hw2] at hstep; simp at hstep
      | some w2 =>
        rw [hw1, hw2] at hstep
        dsimp at hstep
        split_ifs at hstep with hrot_bad
        set rw1 := rotateList w1 rot1
        set rw2 := rotateList w2 rot2
        cases hdrop1 : rw1.drop (rw1.length - 1) with
        | nil => rw [hdrop1] at hstep; simp at hstep
        | cons last1 more1 =>
          rcases last1 with ⟨e1, b1⟩
          cases b1 with
          | false => rw [hdrop1] at hstep; simp at hstep
          | true =>
            cases more1 with
            | cons _ _ => rw [hdrop1] at hstep; simp at hstep
            | nil =>
              cases hrw2 : rw2 with
              | nil => rw [hdrop1, hrw2] at hstep; simp at hstep
              | cons head2 B =>
                rcases head2 with ⟨e2, b2⟩
                cases b2 with
                | true => rw [hdrop1, hrw2] at hstep; simp at hstep
                | false =>
                  rw [hdrop1, hrw2] at hstep
                  dsimp at hstep
                  split_ifs at hstep with hchk
                  simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, BoxAddr.beq_iff_eq, List.all_eq_true] at hchk
                  rcases hchk with ⟨⟨⟨⟨he1, he2⟩, hnotA⟩, hnotB⟩, hnotRest⟩
                  cases he1.symm; cases he2.symm
                  have hidx_ne : idx1 ≠ idx2 := fun h => hidx_eq (Nat.beq_eq.mpr h)
                  have hperm := perm_removeTwoIdx words hidx_ne hw1 hw2
                  have hw1_mem : w1 ∈ words := List.mem_of_getElem? hw1
                  have hw2_mem : w2 ∈ words := List.mem_of_getElem? hw2
                  set A := rw1.take (rw1.length - 1)
                  set rest := removeTwoIdx words idx1 idx2
                  have hrw1_eq : A ++ [(ea, true)] = rw1 := by
                    have htd := List.take_append_drop (rw1.length - 1) rw1
                    rwa [hdrop1] at htd
                  have hval_A : ∀ st ∈ A, isValidLinkAddr st.1 = true := fun st hst =>
                    hval w1 hw1_mem st (mem_of_mem_rotateList (List.mem_of_mem_take hst))
                  have hval_B : ∀ st ∈ B, isValidLinkAddr st.1 = true := fun st hst => by
                    have hm : st ∈ rw2 := by rw [hrw2]; exact List.mem_cons_of_mem _ hst
                    exact hval w2 hw2_mem st (mem_of_mem_rotateList hm)
                  have hval_e1 : isValidLinkAddr ea = true := by
                    have hm : (ea, true) ∈ rw1 := by
                      rw [← hrw1_eq]; exact List.mem_append_right _ List.mem_cons_self
                    exact hval w1 hw1_mem (ea, true) (mem_of_mem_rotateList hm)
                  have hval_rest : AllValidBoxWords rest := fun w' hw' st hst =>
                    hval w' (hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw')))
                      st hst
                  refine ⟨?_, ?_⟩
                  · intro w' hw' st hst
                    rcases List.mem_cons.mp hw' with rfl | hrm
                    · rcases List.mem_append.mp hst with hA | hB
                      · exact hval_A st hA
                      · exact hval_B st hB
                    · exact hval_rest w' hrm st hst
                  · have hint_eq :
                        (∫ U : GaugeConfig3 M,
                          multiTrace U (embedTraceWords M words) ∂(configHaar3 M)) =
                        ∫ U : GaugeConfig3 M,
                          multiTrace U
                            (((A.map (embedBoxStep M)) ++ [(embedBoxLink M ea, true)]) ::
                             ((embedBoxLink M ea, false) :: (B.map (embedBoxStep M))) ::
                             embedTraceWords M rest) ∂(configHaar3 M) := by
                      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
                      dsimp only [embedTraceWords]
                      rw [multiTrace_perm U (hperm.map _)]
                      simp only [List.map_cons, multiTrace_cons]
                      have ht1 : (loopHolonomy U (w1.map (embedBoxStep M))).1.trace =
                          (loopHolonomy U
                            ((A.map (embedBoxStep M)) ++ [(embedBoxLink M ea, true)])).1.trace := by
                        rw [← trace_loopHolonomy_rotateList U (w1.map (embedBoxStep M)) rot1,
                          rotateList_map]
                        change (loopHolonomy U (rw1.map (embedBoxStep M))).1.trace = _
                        rw [← hrw1_eq, List.map_append]
                        rfl
                      have ht2 : (loopHolonomy U (w2.map (embedBoxStep M))).1.trace =
                          (loopHolonomy U
                            ((embedBoxLink M ea, false) :: (B.map (embedBoxStep M)))).1.trace := by
                        rw [← trace_loopHolonomy_rotateList U (w2.map (embedBoxStep M)) rot2,
                          rotateList_map]
                        change (loopHolonomy U (rw2.map (embedBoxStep M))).1.trace = _
                        rw [hrw2]
                        rfl
                      rw [ht1, ht2]
                    rw [hint_eq,
                      integral_multiTrace_merge (embedBoxLink M ea)
                        (A.map (embedBoxStep M)) (B.map (embedBoxStep M))
                        (embedTraceWords M rest)
                        (not_mem_embed_of_wordNotContainsLink hM hval_e1 hval_A hnotA)
                        (not_mem_embed_of_wordNotContainsLink hM hval_e1 hval_B hnotB)
                        (fun wEmb hwEmb => by
                          rcases List.mem_map.mp hwEmb with ⟨wb, hwb, rfl⟩
                          exact not_mem_embed_of_wordNotContainsLink hM hval_e1
                            (hval_rest wb hwb) (hnotRest wb hwb))]
                    have happ : (A.map (embedBoxStep M) ++ B.map (embedBoxStep M)) ::
                        embedTraceWords M rest = embedTraceWords M ((A ++ B) :: rest) := by
                      simp [embedTraceWords, List.map_append]
                    rw [happ, pow_succ]
                    ring
  | split ea wIdx rot posTrue =>
    dsimp only [applyTraceStep] at hstep
    cases hw : words[wIdx]? with
    | none => rw [hw] at hstep; simp at hstep
    | some w =>
      rw [hw] at hstep
      dsimp at hstep
      split_ifs at hstep with hrot_bad hpos_bad
      set rw := rotateList w rot
      cases hmid : rw.drop posTrue with
      | nil => rw [hmid] at hstep; simp at hstep
      | cons midStep afterTrue =>
        rcases midStep with ⟨e1, b1⟩
        cases b1 with
        | false => rw [hmid] at hstep; simp at hstep
        | true =>
          cases hend : afterTrue.drop (afterTrue.length - 1) with
          | nil => rw [hmid] at hstep; dsimp at hstep; rw [hend] at hstep; simp at hstep
          | cons endStep moreEnd =>
            rcases endStep with ⟨e2, b2⟩
            cases b2 with
            | true =>
              rw [hmid] at hstep; dsimp at hstep; rw [hend] at hstep; simp at hstep
            | false =>
              cases moreEnd with
              | cons _ _ =>
                rw [hmid] at hstep; dsimp at hstep; rw [hend] at hstep; simp at hstep
              | nil =>
                rw [hmid] at hstep
                dsimp at hstep
                rw [hend] at hstep
                dsimp at hstep
                split_ifs at hstep with hchk
                simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                rcases hstep with ⟨rfl, rfl⟩
                simp only [Bool.and_eq_true, BoxAddr.beq_iff_eq, List.all_eq_true] at hchk
                rcases hchk with ⟨⟨⟨⟨he1, he2⟩, hnotA⟩, hnotB⟩, hnotRest⟩
                cases he1.symm; cases he2.symm
                obtain ⟨hp_orig, _⟩ := getElem?_removeIdx_and_replaceIdx words wIdx hw
                have hw_mem : w ∈ words := List.mem_of_getElem? hw
                set A := rw.take posTrue
                set B := afterTrue.take (afterTrue.length - 1)
                set rest := removeIdx words wIdx
                have hafter_eq : B ++ [(ea, false)] = afterTrue := by
                  have htd := List.take_append_drop (afterTrue.length - 1) afterTrue
                  rwa [hend] at htd
                have hrw_eq : A ++ [(ea, true)] ++ B ++ [(ea, false)] = rw := by
                  have htd := List.take_append_drop posTrue rw
                  rw [hmid, ← hafter_eq] at htd
                  simpa [List.append_assoc] using htd
                have hval_rw : ∀ st ∈ rw, isValidLinkAddr st.1 = true := fun st hst =>
                  hval w hw_mem st (mem_of_mem_rotateList hst)
                have hval_A : ∀ st ∈ A, isValidLinkAddr st.1 = true := fun st hst =>
                  hval_rw st (by rw [← hrw_eq]; simp [hst])
                have hval_B : ∀ st ∈ B, isValidLinkAddr st.1 = true := fun st hst =>
                  hval_rw st (by rw [← hrw_eq]; simp [hst])
                have hval_e1 : isValidLinkAddr ea = true :=
                  hval_rw (ea, true) (by rw [← hrw_eq]; simp)
                have hval_rest : AllValidBoxWords rest := fun w' hw' st hst =>
                  hval w' (mem_removeIdx_sub words wIdx hw') st hst
                refine ⟨?_, ?_⟩
                · intro w' hw' st hst
                  rcases List.mem_cons.mp hw' with rfl | hw''
                  · exact hval_A st hst
                  · rcases List.mem_cons.mp hw'' with rfl | hrm
                    · exact hval_B st hst
                    · exact hval_rest w' hrm st hst
                · have hint_eq :
                      (∫ U : GaugeConfig3 M,
                        multiTrace U (embedTraceWords M words) ∂(configHaar3 M)) =
                      ∫ U : GaugeConfig3 M,
                        multiTrace U
                          (((A.map (embedBoxStep M)) ++ [(embedBoxLink M ea, true)] ++
                            (B.map (embedBoxStep M)) ++ [(embedBoxLink M ea, false)]) ::
                           embedTraceWords M rest) ∂(configHaar3 M) := by
                    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
                    dsimp only [embedTraceWords]
                    rw [multiTrace_perm U (hp_orig.map _)]
                    simp only [List.map_cons, multiTrace_cons]
                    congr 1
                    rw [← trace_loopHolonomy_rotateList U (w.map (embedBoxStep M)) rot,
                      rotateList_map]
                    change (loopHolonomy U (rw.map (embedBoxStep M))).1.trace = _
                    rw [← hrw_eq]
                    simp [List.map_append, embedBoxStep, List.append_assoc]
                  rw [hint_eq,
                    integral_multiTrace_split (embedBoxLink M ea)
                      (A.map (embedBoxStep M)) (B.map (embedBoxStep M))
                      (embedTraceWords M rest)
                      (not_mem_embed_of_wordNotContainsLink hM hval_e1 hval_A hnotA)
                      (not_mem_embed_of_wordNotContainsLink hM hval_e1 hval_B hnotB)
                      (fun wEmb hwEmb => by
                        rcases List.mem_map.mp hwEmb with ⟨wb, hwb, rfl⟩
                        exact not_mem_embed_of_wordNotContainsLink hM hval_e1
                          (hval_rest wb hwb) (hnotRest wb hwb))]
                  have hcons : A.map (embedBoxStep M) :: B.map (embedBoxStep M) ::
                      embedTraceWords M rest = embedTraceWords M (A :: B :: rest) := rfl
                  rw [hcons, pow_succ]
                  ring

private theorem runTraceSteps_sound {M : ℕ} [NeZero M] (hM : 8 ≤ M) :
    ∀ (steps : List TraceStep) (words : List (List BoxStep)) (k : ℕ),
      AllValidBoxWords words →
      ∀ {wordsFinal : List (List BoxStep)} {kFinal : ℕ},
        runTraceSteps (some (words, k)) steps = some (wordsFinal, kFinal) →
        AllValidBoxWords wordsFinal ∧
        ((1 / 3 : ℂ) ^ k *
            ∫ U : GaugeConfig3 M, multiTrace U (embedTraceWords M words) ∂(configHaar3 M) =
          (1 / 3 : ℂ) ^ kFinal *
            ∫ U : GaugeConfig3 M, multiTrace U (embedTraceWords M wordsFinal) ∂(configHaar3 M))
  | [], words, k, hval, _, _, hrun => by
    simp only [runTraceSteps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨hval, rfl⟩
  | step :: restSteps, words, k, hval, wordsFinal, kFinal, hrun => by
    dsimp [runTraceSteps] at hrun
    cases h1 : applyTraceStep (words, k) step with
    | none => rw [h1] at hrun; cases restSteps <;> simp [runTraceSteps] at hrun
    | some st1 =>
      rw [h1] at hrun
      rcases st1 with ⟨words1, k1⟩
      obtain ⟨hval1, heq1⟩ := applyTraceStep_sound hM hval h1
      obtain ⟨hvalF, heqF⟩ := runTraceSteps_sound hM restSteps words1 k1 hval1 hrun
      exact ⟨hvalF, heq1.trans heqF⟩

/-- **Exact Multi-Trace Haar Integral of `(C_4^(3), Σ_4^(3))`**:
For all `M ≥ 8`, integrating `Tr(U_γ) ∏_{p ∈ Σ_4^(3)} Tr(U_p^{±1})` over `configHaar3 M` evaluates
to `-((1 / 3 : ℂ) ^ 57)`. -/
theorem integral_multiTrace_sigmaSurface {M : ℕ} [NeZero M] (hM : 8 ≤ M) :
    (∫ U : GaugeConfig3 M,
        multiTrace U (embedTraceWords M initialSigmaTraceWords) ∂(configHaar3 M)) =
      -((1 / 3 : ℂ) ^ 57) := by
  have hcert := cert_sigma_multiTrace_reduction
  cases hout : runTraceSteps (some (initialSigmaTraceWords, 0)) traceStepsCert with
  | none => rw [hout] at hcert; simp [checkFinalTraceState] at hcert
  | some finalSt =>
    rw [hout] at hcert
    rcases finalSt with ⟨wordsF, kF⟩
    cases wordsF with
    | nil => simp [checkFinalTraceState] at hcert
    | cons wLong tailF =>
      cases tailF with
      | nil => simp [checkFinalTraceState] at hcert
      | cons wShort moreF =>
        cases moreF with
        | cons _ _ => simp [checkFinalTraceState] at hcert
        | nil =>
          cases hwShort : wShort with
          | nil => rw [hwShort] at hcert; simp [checkFinalTraceState] at hcert
          | cons headSt tailShort =>
            rcases headSt with ⟨e0, b0⟩
            rw [hwShort] at hcert
            simp only [checkFinalTraceState, Bool.and_eq_true, Nat.beq_eq,
              wordEqB_iff_eq] at hcert
            rcases hcert with ⟨hk57, hnot_tail, hwLong_eq⟩
            subst hk57 hwLong_eq hwShort
            obtain ⟨hvalF, heqF⟩ := runTraceSteps_sound hM traceStepsCert
              initialSigmaTraceWords 0 allValidBoxWords_initial hout
            simp only [pow_zero, one_mul] at heqF
            rw [heqF]
            have hwShort_val : ∀ st ∈ (e0, b0) :: tailShort, isValidLinkAddr st.1 = true :=
              hvalF _ (List.mem_cons_of_mem _ List.mem_cons_self)
            have he0_val : isValidLinkAddr e0 = true := hwShort_val (e0, b0) List.mem_cons_self
            have htail_val : ∀ st ∈ tailShort, isValidLinkAddr st.1 = true := fun st hst =>
              hwShort_val st (List.mem_cons_of_mem _ hst)
            have hperm_two :
                (embedTraceWords M
                  [(((e0, b0) :: tailShort) ++ ((e0, b0) :: tailShort)),
                   ((e0, b0) :: tailShort)]).Perm
                [(((e0, b0) :: tailShort).map (embedBoxStep M)),
                 ((((e0, b0) :: tailShort).map (embedBoxStep M)) ++
                  (((e0, b0) :: tailShort).map (embedBoxStep M)))] := by
              simp only [embedTraceWords, List.map_cons, List.map_nil, List.map_append]
              exact List.Perm.swap _ _ []
            have hint_seam :
                (∫ U : GaugeConfig3 M,
                  multiTrace U
                    (embedTraceWords M
                      [(((e0, b0) :: tailShort) ++ ((e0, b0) :: tailShort)),
                       ((e0, b0) :: tailShort)]) ∂(configHaar3 M)) = (-1 : ℂ) := by
              have hswap :
                  (∫ U : GaugeConfig3 M,
                    multiTrace U
                      (embedTraceWords M
                        [(((e0, b0) :: tailShort) ++ ((e0, b0) :: tailShort)),
                         ((e0, b0) :: tailShort)]) ∂(configHaar3 M)) =
                  ∫ U : GaugeConfig3 M,
                    multiTrace U
                      [(((e0, b0) :: tailShort).map (embedBoxStep M)),
                       ((((e0, b0) :: tailShort).map (embedBoxStep M)) ++
                        (((e0, b0) :: tailShort).map (embedBoxStep M)))] ∂(configHaar3 M) :=
                integral_congr_ae (Filter.Eventually.of_forall fun U =>
                  multiTrace_perm U hperm_two)
              rw [hswap]
              exact integral_multiTrace_seam_sq (embedBoxLink M e0) b0
                (tailShort.map (embedBoxStep M))
                (not_mem_embed_of_wordNotContainsLink hM he0_val htail_val hnot_tail)
            rw [hint_seam]
            ring

/-! ## Section 2: Multinomial Moment Expansion, Lower-Order Vanishing (`n < 56`), and Exact `n = 56` Moment -/

theorem cert_sigmaBoxEntries_length : sigmaBoxEntries.length = 56 := rfl

theorem cert_sigmaBoxEntries_grid_match :
    (sigmaBoxEntries.all fun e => F3.beq (Grid5.get sigmaGrid e.1) e.2.2) = true :=
  rfl

private theorem su3_inv_val_eq_conjTranspose (g : SU3) :
    (g⁻¹).1 = g.1.conjTranspose := by
  have hmem := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have hmul : g.1 * g.1.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hmem
  have hinv : (g⁻¹).1 * g.1 = 1 := by
    change (g⁻¹ * g).1 = 1
    rw [inv_mul_cancel]; rfl
  calc
    (g⁻¹).1 = (g⁻¹).1 * (g.1 * g.1.conjTranspose) := by rw [hmul, Matrix.mul_one]
    _ = ((g⁻¹).1 * g.1) * g.1.conjTranspose := by rw [Matrix.mul_assoc]
    _ = g.1.conjTranspose := by rw [hinv, Matrix.one_mul]

private theorem plaquetteRealTrace_coe_complex {M : ℕ} (U : GaugeConfig3 M) (p : Plaquette4D M) :
    ((plaquetteRealTrace U p : ℝ) : ℂ) =
      (1 / 6 : ℂ) *
        ((loopHolonomy U (plaquetteWord p true)).1.trace +
         (loopHolonomy U (plaquetteWord p false)).1.trace) := by
  rw [loopHolonomy_plaquetteWord_true, loopHolonomy_plaquetteWord_false,
    su3_inv_val_eq_conjTranspose, Matrix.trace_conjTranspose]
  unfold plaquetteRealTrace
  set z : ℂ := (plaquetteHolonomy U p).1.trace
  apply Complex.ext
  · simp; ring
  · simp

private theorem totalPlaquetteRealTrace_coe_complex {M : ℕ} [NeZero M] (U : GaugeConfig3 M) :
    ((totalPlaquetteRealTrace U : ℝ) : ℂ) =
      (1 / 6 : ℂ) *
        ∑ pb : Plaquette4D M × Bool, (loopHolonomy U (plaquetteWord pb.1 pb.2)).1.trace := by
  unfold totalPlaquetteRealTrace
  push_cast
  simp_rw [plaquetteRealTrace_coe_complex, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_bool]

private theorem fintype_sum_pow {α : Type} [Fintype α] (f : α → ℂ) :
    ∀ (n : ℕ), (∑ x : α, f x) ^ n = ∑ t : (Fin n → α), ∏ i : Fin n, f (t i)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', fintype_sum_pow f n, Finset.sum_mul_sum]
    have hprod : (∑ p : α × (Fin n → α), f p.1 * ∏ i : Fin n, f (p.2 i)) =
        ∑ i : α, ∑ j : Fin n → α, f i * ∏ k : Fin n, f (j k) :=
      Fintype.sum_prod_type _
    rw [← hprod]
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => α))
      (fun p : α × (Fin n → α) => f p.1 * ∏ i : Fin n, f (p.2 i))
      (fun t : Fin (n + 1) → α => ∏ i : Fin (n + 1), f (t i))
      (fun p => by rw [Fin.prod_univ_succ]; rfl)

/-- Multi-trace word list associated with an `n`-tuple of oriented plaquettes `t` and `witnessLoop M`. -/
def tupleWords {M n : ℕ} (t : Fin n → Plaquette4D M × Bool) :
    List (List (OrientedLink4D M)) :=
  witnessLoop M :: List.ofFn (fun i : Fin n => plaquetteWord (t i).1 (t i).2)

/-- Induced `ZMod 3` 2-chain of an `n`-tuple of oriented plaquettes `t`. -/
def chainOfTuple {M n : ℕ} (t : Fin n → Plaquette4D M × Bool) (p : Plaquette4D M) : ZMod 3 :=
  ∑ i : Fin n, if (t i).1 = p then (if (t i).2 then (1 : ZMod 3) else -1) else 0

private theorem totalLinkFlux_tupleWords {M n : ℕ} [NeZero M]
    (t : Fin n → Plaquette4D M × Bool) (e : Link4D M) :
    totalLinkFlux e (tupleWords t) =
      wordLinkFlux e (witnessLoop M) + torusBdryZ (chainOfTuple t) e := by
  unfold totalLinkFlux tupleWords torusBdryZ chainOfTuple
  simp only [List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn]
  congr 1
  simp_rw [Function.comp_apply, wordLinkFlux_plaquetteWord, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

private theorem card_supp_chainOfTuple_le {M n : ℕ} [NeZero M]
    (t : Fin n → Plaquette4D M × Bool) :
    (Finset.univ.filter fun p => chainOfTuple t p ≠ 0).card ≤ n := by
  have hsub : (Finset.univ.filter fun p => chainOfTuple t p ≠ 0) ⊆
      Finset.univ.image (fun i : Fin n => (t i).1) := by
    intro p hp
    have hnz : chainOfTuple t p ≠ 0 := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_image]
    by_contra hnone
    simp only [Finset.mem_univ, true_and, not_exists] at hnone
    apply hnz
    unfold chainOfTuple
    exact Finset.sum_eq_zero fun i _ => by simp [hnone i]
  calc
    (Finset.univ.filter fun p => chainOfTuple t p ≠ 0).card
        ≤ (Finset.univ.image (fun i : Fin n => (t i).1)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

private theorem integral_wilsonLoopReal_mul_pow_eq_re_sum {M : ℕ} [NeZero M] (n : ℕ) :
    (∫ U : GaugeConfig3 M,
        wilsonLoopReal (witnessLoop M) U * (totalPlaquetteRealTrace U) ^ n ∂(configHaar3 M)) =
      (((1 / 6 : ℂ) ^ n *
        ∑ t : (Fin n → Plaquette4D M × Bool),
          ∫ U : GaugeConfig3 M, multiTrace U (tupleWords t) ∂(configHaar3 M)).re) / 3 := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  have hpt : ∀ U : GaugeConfig3 M,
      wilsonLoopReal (witnessLoop M) U * (totalPlaquetteRealTrace U) ^ n =
        (((loopHolonomy U (witnessLoop M)).1.trace *
          (((totalPlaquetteRealTrace U : ℝ) : ℂ) ^ n)).re) / 3 := by
    intro U
    unfold wilsonLoopReal
    have hpow : (((totalPlaquetteRealTrace U : ℝ) : ℂ) ^ n) =
        (((totalPlaquetteRealTrace U ^ n : ℝ) : ℂ)) := by norm_cast
    rw [hpow, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  simp_rw [hpt]
  rw [integral_div]
  congr 1
  have hcont_c : Continuous (fun U : GaugeConfig3 M =>
      (loopHolonomy U (witnessLoop M)).1.trace *
        (((totalPlaquetteRealTrace U : ℝ) : ℂ) ^ n)) :=
    ((continuous_loopHolonomy (witnessLoop M)).subtype_val.matrix_trace).mul
      ((Complex.continuous_ofReal.comp continuous_totalPlaquetteRealTrace).pow n)
  have hint_c : Integrable (fun U : GaugeConfig3 M =>
      (loopHolonomy U (witnessLoop M)).1.trace *
        (((totalPlaquetteRealTrace U : ℝ) : ℂ) ^ n)) (configHaar3 M) :=
    hcont_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : (∫ U : GaugeConfig3 M,
      (((loopHolonomy U (witnessLoop M)).1.trace *
        (((totalPlaquetteRealTrace U : ℝ) : ℂ) ^ n)).re) ∂(configHaar3 M)) =
      (∫ U : GaugeConfig3 M,
        (loopHolonomy U (witnessLoop M)).1.trace *
          (((totalPlaquetteRealTrace U : ℝ) : ℂ) ^ n) ∂(configHaar3 M)).re :=
    Complex.reCLM.integral_comp_comm hint_c
  rw [hre]
  congr 1
  have hexp : ∀ U : GaugeConfig3 M,
      (loopHolonomy U (witnessLoop M)).1.trace *
        (((totalPlaquetteRealTrace U : ℝ) : ℂ) ^ n) =
      (1 / 6 : ℂ) ^ n *
        ∑ t : (Fin n → Plaquette4D M × Bool), multiTrace U (tupleWords t) := by
    intro U
    rw [totalPlaquetteRealTrace_coe_complex, mul_pow, fintype_sum_pow, ← mul_assoc,
      mul_comm ((loopHolonomy U (witnessLoop M)).1.trace) ((1 / 6 : ℂ) ^ n),
      mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold tupleWords
    rw [multiTrace_cons]
    congr 1
    unfold multiTrace
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  simp_rw [hexp]
  rw [integral_const_mul, integral_finsetSum]
  intro t _
  exact (continuous_multiTrace (tupleWords t)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **Exact Lower-Order Moment Vanishing (`n < 56`)**:
For all `M ≥ 63` and every `n < 56`,
`∫ U, wilsonLoopReal (witnessLoop M) U * (totalPlaquetteRealTrace U) ^ n ∂(configHaar3 M) = 0`. -/
theorem integral_wilsonLoopReal_mul_pow_eq_zero_of_lt {M : ℕ} [NeZero M] (hM : 63 ≤ M)
    {n : ℕ} (hn : n < 56) :
    (∫ U : GaugeConfig3 M,
        wilsonLoopReal (witnessLoop M) U * (totalPlaquetteRealTrace U) ^ n ∂(configHaar3 M)) =
      0 := by
  rw [integral_wilsonLoopReal_mul_pow_eq_re_sum n]
  have hsum0 : (∑ t : (Fin n → Plaquette4D M × Bool),
      ∫ U : GaugeConfig3 M, multiTrace U (tupleWords t) ∂(configHaar3 M)) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    have hex_flux : ∃ e : Link4D M, totalLinkFlux e (tupleWords t) ≠ 0 := by
      by_contra hall0
      simp only [not_exists, Classical.not_not] at hall0
      have hbdry : ∀ e : Link4D M,
          wordLinkFlux e (witnessLoop M) + torusBdryZ (chainOfTuple t) e = 0 := by
        intro e; rw [← totalLinkFlux_tupleWords]; exact hall0 e
      have hge56 := torus_minimal_z3_lower_bound hM (chainOfTuple t) hbdry
      have hle_n := card_supp_chainOfTuple_le t
      omega
    rcases hex_flux with ⟨e₀, he₀⟩
    exact integral_multiTrace_eq_zero_of_flux_ne_zero e₀ (tupleWords t) he₀
  rw [hsum0]
  simp

/-- Indexed 56-plaquette entry `Fin 56 → BoxAddr × Bool × F3` of `sigmaBoxEntries`. -/
def sigmaEntryFin (j : Fin 56) : BoxAddr × Bool × F3 :=
  sigmaBoxEntries[j.val]'(by rw [cert_sigmaBoxEntries_length]; exact j.isLt)

/-- Canonical 56-tuple `Fin 56 → Plaquette4D M × Bool` representing `Σ_4^(3)`. -/
def sigmaTuple56 (M : ℕ) (j : Fin 56) : Plaquette4D M × Bool :=
  (embedBoxPlaq M (sigmaEntryFin j).1, (sigmaEntryFin j).2.1)

private theorem sigmaEntryFin_mem (j : Fin 56) : sigmaEntryFin j ∈ sigmaBoxEntries :=
  List.getElem_mem _

private theorem sigmaEntryFin_valid (j : Fin 56) :
    isValidPlaqAddr (sigmaEntryFin j).1 = true ∧
      sigmaBoxZ (sigmaEntryFin j).1 = (if (sigmaEntryFin j).2.1 then (1 : ZMod 3) else -1) := by
  have hpart := cert_tight_partition_and_sigma
  simp only [Bool.and_eq_true, List.all_eq_true] at hpart
  have hmem := sigmaEntryFin_mem j
  have hv := (hpart.1.1.2 _ hmem).1.1
  have hgm := cert_sigmaBoxEntries_grid_match
  rw [List.all_eq_true] at hgm
  have hge : Grid5.get sigmaGrid (sigmaEntryFin j).1 = (sigmaEntryFin j).2.2 :=
    (F3.beq_iff_eq _ _).mp (hgm _ hmem)
  have hom := cert_sigmaBoxEntries_orient_match
  rw [List.all_eq_true] at hom
  have hoe : (sigmaEntryFin j).2.2 = (if (sigmaEntryFin j).2.1 then .z1 else .z2) :=
    (F3.beq_iff_eq _ _).mp (hom _ hmem)
  refine ⟨hv, ?_⟩
  unfold sigmaBoxZ
  rw [hge, hoe]
  cases (sigmaEntryFin j).2.1 <;> decide

private theorem sigmaTuple56_fst_inj {M : ℕ} (hM : 8 ≤ M) :
    Function.Injective (fun j : Fin 56 => (sigmaTuple56 M j).1) := by
  have hpart := cert_tight_partition_and_sigma
  simp only [Bool.and_eq_true] at hpart
  have hnd : (sigmaBoxEntries.map Prod.fst).Nodup := (listNodupB_iff_nodup _).mp hpart.1.2
  intro j₁ j₂ heq
  dsimp [sigmaTuple56] at heq
  rcases isValidPlaqAddr_bounds (sigmaEntryFin_valid j₁).1 with ⟨a0, a1, a2, a3, as, _, _⟩
  rcases isValidPlaqAddr_bounds (sigmaEntryFin_valid j₂).1 with ⟨b0, b1, b2, b3, bs, _, _⟩
  have hbox_eq : (sigmaEntryFin j₁).1 = (sigmaEntryFin j₂).1 :=
    embedBoxPlaq_inj hM ⟨by omega, by omega, by omega, by omega, as⟩
      ⟨by omega, by omega, by omega, by omega, bs⟩ heq
  have hlen : (sigmaBoxEntries.map Prod.fst).length = 56 := by
    rw [List.length_map, cert_sigmaBoxEntries_length]
  have hget : (sigmaBoxEntries.map Prod.fst)[j₁.val]'(by omega) =
      (sigmaBoxEntries.map Prod.fst)[j₂.val]'(by omega) := by
    simp only [List.getElem_map]; exact hbox_eq
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hget)

private theorem image_sigmaTuple56_fst_eq_supp_sigmaTorus {M : ℕ} [NeZero M] (hM : 8 ≤ M) :
    Finset.univ.image (fun j : Fin 56 => (sigmaTuple56 M j).1) =
      Finset.univ.filter (fun p => sigmaTorus M p ≠ 0) := by
  have hsub1 : Finset.univ.image (fun j : Fin 56 => (sigmaTuple56 M j).1) ⊆
      Finset.univ.filter (fun p => sigmaTorus M p ≠ 0) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨hv, hsz⟩ := sigmaEntryFin_valid j
    dsimp [sigmaTuple56]
    rw [sigmaTorus_embedBoxPlaq hM hv, hsz]
    cases (sigmaEntryFin j).2.1 <;> decide
  have hcard1 : (Finset.univ.image (fun j : Fin 56 => (sigmaTuple56 M j).1)).card = 56 := by
    rw [Finset.card_image_of_injective _ (sigmaTuple56_fst_inj hM)]
    simp
  have hsub2 : Finset.univ.filter (fun p => sigmaTorus M p ≠ 0) ⊆
      (validPlaqFinset.filter (fun pa => sigmaBoxZ pa ≠ 0)).image (embedBoxPlaq M) := by
    intro p hp
    have hnz : sigmaTorus M p ≠ 0 := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_image]
    by_contra hnone
    simp only [Finset.mem_filter, not_exists, not_and] at hnone
    apply hnz
    unfold sigmaTorus
    refine Finset.sum_eq_zero fun pa hpa => ?_
    by_cases hsz : sigmaBoxZ pa = 0
    · simp [hsz]
    · simp [hnone pa ⟨hpa, hsz⟩]
  have hcard2 : (Finset.univ.filter (fun p => sigmaTorus M p ≠ 0)).card ≤ 56 := by
    calc
      (Finset.univ.filter (fun p => sigmaTorus M p ≠ 0)).card
          ≤ ((validPlaqFinset.filter (fun pa => sigmaBoxZ pa ≠ 0)).image (embedBoxPlaq M)).card :=
            Finset.card_le_card hsub2
      _ ≤ (validPlaqFinset.filter (fun pa => sigmaBoxZ pa ≠ 0)).card := Finset.card_image_le
      _ = 56 := card_filter_sigmaBoxZ_ne_zero
  exact Finset.eq_of_subset_of_card_le hsub1 (by omega)

private theorem perm_tupleWords_sigmaTuple56 (M : ℕ) (π : Equiv.Perm (Fin 56)) :
    (tupleWords (sigmaTuple56 M ∘ π)).Perm (embedTraceWords M initialSigmaTraceWords) := by
  unfold tupleWords embedTraceWords initialSigmaTraceWords
  simp only [List.map_cons]
  apply List.Perm.cons
  -- Step 1: `List.ofFn (g ∘ π)` is a permutation of `List.ofFn g`
  let g : Fin 56 → List (OrientedLink4D M) :=
    fun j => plaquetteWord (sigmaTuple56 M j).1 (sigmaTuple56 M j).2
  have hperm_fin : ((List.finRange 56).map π).Perm (List.finRange 56) := by
    rw [List.perm_ext_iff_of_nodup
      ((List.nodup_finRange 56).map π.injective) (List.nodup_finRange 56)]
    intro x
    simp only [List.mem_finRange, iff_true, List.mem_map]
    exact ⟨π.symm x, trivial, π.apply_symm_apply x⟩
  have hofFn_comp : List.ofFn (fun i : Fin 56 =>
      plaquetteWord ((sigmaTuple56 M ∘ π) i).1 ((sigmaTuple56 M ∘ π) i).2) =
      ((List.finRange 56).map π).map g := by
    rw [List.ofFn_eq_map, List.map_map]; rfl
  have hofFn_id : List.ofFn g =
      (sigmaBoxEntries.map fun e => boxPlaqWord e.1 e.2.1).map (List.map (embedBoxStep M)) := by
    apply List.ext_getElem
    · simp [cert_sigmaBoxEntries_length]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_map, g, sigmaTuple56, sigmaEntryFin]
      exact (embedBoxPlaq_word M _ _).symm
  rw [hofFn_comp, ← List.ofFn_eq_map] at *
  exact (hperm_fin.map g).trans (by rw [List.ofFn_eq_map] at hofFn_id; rw [hofFn_id])

/-- **Exact 56-th Order Moment Theorem (`n = 56`, `M ≥ 63`)**:
For all `M ≥ 63`,
`∫ U, wilsonLoopReal (witnessLoop M) U * (totalPlaquetteRealTrace U) ^ 56 ∂(configHaar3 M) =
  -((Nat.factorial 56 : ℝ) / (9 * (18 : ℝ) ^ 56))`. -/
theorem integral_wilsonLoopReal_mul_pow_fifty_six {M : ℕ} [NeZero M] (hM : 63 ≤ M) :
    (∫ U : GaugeConfig3 M,
        wilsonLoopReal (witnessLoop M) U * (totalPlaquetteRealTrace U) ^ 56 ∂(configHaar3 M)) =
      -((Nat.factorial 56 : ℝ) / (9 * (18 : ℝ) ^ 56)) := by
  classical
  have hM8 : 8 ≤ M := by omega
  rw [integral_wilsonLoopReal_mul_pow_eq_re_sum 56]
  let Φ : Equiv.Perm (Fin 56) → (Fin 56 → Plaquette4D M × Bool) :=
    fun π => sigmaTuple56 M ∘ π
  have hΦ_inj : Function.Injective Φ := fun _ _ hfeq =>
    Equiv.ext fun i => sigmaTuple56_fst_inj hM8 (congrArg Prod.fst (congrFun hfeq i))
  -- Every tuple outside `Finset.univ.image Φ` has nonzero `ℤ₃` link flux, hence integral `0`
  have hzero_outside : ∀ t : (Fin 56 → Plaquette4D M × Bool),
      t ∉ Finset.univ.image Φ →
      (∫ U : GaugeConfig3 M, multiTrace U (tupleWords t) ∂(configHaar3 M)) = 0 := by
    intro t ht_not
    by_cases hflux : ∃ e : Link4D M, totalLinkFlux e (tupleWords t) ≠ 0
    · rcases hflux with ⟨e₀, he₀⟩
      exact integral_multiTrace_eq_zero_of_flux_ne_zero e₀ (tupleWords t) he₀
    · exfalso
      apply ht_not
      simp only [not_exists, Classical.not_not] at hflux
      have hbdry : ∀ e : Link4D M,
          wordLinkFlux e (witnessLoop M) + torusBdryZ (chainOfTuple t) e = 0 := by
        intro e; rw [← totalLinkFlux_tupleWords]; exact hflux e
      have hchain_eq : ∀ p : Plaquette4D M, chainOfTuple t p = sigmaTorus M p :=
        (minimal_z3_surface_unique hM (chainOfTuple t) hbdry).2 (card_supp_chainOfTuple_le t)
      have hsupp_eq : Finset.univ.filter (fun p => chainOfTuple t p ≠ 0) =
          Finset.univ.image (fun j : Fin 56 => (sigmaTuple56 M j).1) := by
        rw [image_sigmaTuple56_fst_eq_supp_sigmaTorus hM8]
        ext p; simp [hchain_eq]
      have hsub_img : Finset.univ.image (fun j : Fin 56 => (sigmaTuple56 M j).1) ⊆
          Finset.univ.image (fun i : Fin 56 => (t i).1) := by
        rw [← hsupp_eq]
        intro p hp
        have hnz : chainOfTuple t p ≠ 0 := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_image]
        by_contra hnone
        simp only [Finset.mem_univ, true_and, not_exists] at hnone
        apply hnz
        unfold chainOfTuple
        exact Finset.sum_eq_zero fun i _ => by simp [hnone i]
      have hcard_sig : (Finset.univ.image (fun j : Fin 56 => (sigmaTuple56 M j).1)).card = 56 := by
        rw [Finset.card_image_of_injective _ (sigmaTuple56_fst_inj hM8)]; simp
      have hcard_t_le : (Finset.univ.image (fun i : Fin 56 => (t i).1)).card ≤ 56 :=
        Finset.card_image_le.trans (by simp)
      have himg_eq : Finset.univ.image (fun j : Fin 56 => (sigmaTuple56 M j).1) =
          Finset.univ.image (fun i : Fin 56 => (t i).1) :=
        Finset.eq_of_subset_of_card_le hsub_img (by omega)
      have hcard_t : (Finset.univ.image (fun i : Fin 56 => (t i).1)).card =
          (Finset.univ : Finset (Fin 56)).card := by
        rw [← himg_eq, hcard_sig]; simp
      have ht_inj_on : Set.InjOn (fun i : Fin 56 => (t i).1)
          (↑(Finset.univ : Finset (Fin 56)) : Set (Fin 56)) :=
        Finset.injOn_of_card_image_eq hcard_t
      have ht_inj : Function.Injective (fun i : Fin 56 => (t i).1) := fun a b hab =>
        ht_inj_on (Finset.mem_coe.mpr (Finset.mem_univ a))
          (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
      have hex_j : ∀ i : Fin 56, ∃ j : Fin 56, (sigmaTuple56 M j).1 = (t i).1 := by
        intro i
        have hi : (t i).1 ∈ Finset.univ.image (fun k : Fin 56 => (t k).1) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [← himg_eq, Finset.mem_image] at hi
        rcases hi with ⟨j, _, hj⟩
        exact ⟨j, hj⟩
      let π_fn : Fin 56 → Fin 56 := fun i => Classical.choose (hex_j i)
      have hπ_fst : ∀ i : Fin 56, (sigmaTuple56 M (π_fn i)).1 = (t i).1 := fun i =>
        Classical.choose_spec (hex_j i)
      have hπ_inj : Function.Injective π_fn := fun a b hab =>
        ht_inj ((hπ_fst a).symm.trans ((congrArg (fun j => (sigmaTuple56 M j).1) hab).trans (hπ_fst b)))
      let π : Equiv.Perm (Fin 56) :=
        Equiv.ofBijective π_fn (Finite.injective_iff_bijective.mp hπ_inj)
      rw [Finset.mem_image]
      refine ⟨π, Finset.mem_univ π, ?_⟩
      funext i
      have hfst_i : (sigmaTuple56 M (π i)).1 = (t i).1 := hπ_fst i
      apply Prod.ext hfst_i
      -- Match orientation flag `(sigmaTuple56 M (π i)).2 = (t i).2` via `chainOfTuple t (t i).1`
      have hval_t : chainOfTuple t (t i).1 = (if (t i).2 then (1 : ZMod 3) else -1) := by
        unfold chainOfTuple
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          have hne : (t k).1 ≠ (t i).1 := fun h => hki (ht_inj h)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      obtain ⟨hv_π, hsz_π⟩ := sigmaEntryFin_valid (π i)
      have hval_sig : sigmaTorus M (t i).1 =
          (if (sigmaTuple56 M (π i)).2 then (1 : ZMod 3) else -1) := by
        rw [← hfst_i]
        change sigmaTorus M (embedBoxPlaq M (sigmaEntryFin (π i)).1) =
          if (sigmaEntryFin (π i)).2.1 then (1 : ZMod 3) else -1
        rw [sigmaTorus_embedBoxPlaq hM8 hv_π, hsz_π]
      have hsign_eq : (if (t i).2 then (1 : ZMod 3) else -1) =
          (if (sigmaTuple56 M (π i)).2 then (1 : ZMod 3) else -1) := by
        rw [← hval_t, hchain_eq (t i).1, hval_sig]
      cases hb1 : (t i).2 <;> cases hb2 : (sigmaTuple56 M (π i)).2
      · rfl
      · rw [hb1, hb2] at hsign_eq; revert hsign_eq; decide
      · rw [hb1, hb2] at hsign_eq; revert hsign_eq; decide
      · rfl
  -- Evaluate the integral on every `Φ π`
  have heval_Φ : ∀ π : Equiv.Perm (Fin 56),
      (∫ U : GaugeConfig3 M, multiTrace U (tupleWords (Φ π)) ∂(configHaar3 M)) =
        -((1 / 3 : ℂ) ^ 57) := by
    intro π
    have hperm := perm_tupleWords_sigmaTuple56 M π
    have hcongr :
        (∫ U : GaugeConfig3 M, multiTrace U (tupleWords (Φ π)) ∂(configHaar3 M)) =
        ∫ U : GaugeConfig3 M,
          multiTrace U (embedTraceWords M initialSigmaTraceWords) ∂(configHaar3 M) :=
      integral_congr_ae (Filter.Eventually.of_forall fun U => multiTrace_perm U hperm)
    rw [hcongr, integral_multiTrace_sigmaSurface hM8]
  have hsum_collapse :
      (∑ t : (Fin 56 → Plaquette4D M × Bool),
        ∫ U : GaugeConfig3 M, multiTrace U (tupleWords t) ∂(configHaar3 M)) =
      ∑ t ∈ Finset.univ.image Φ,
        ∫ U : GaugeConfig3 M, multiTrace U (tupleWords t) ∂(configHaar3 M) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot => hzero_outside t hnot
  rw [hsum_collapse, Finset.sum_image (fun a _ b _ hab => hΦ_inj hab)]
  simp_rw [heval_Φ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  -- Pure rational arithmetic in `ℂ` and `.re`
  have hcast_re : (((1 / 6 : ℂ) ^ 56 *
      ((Nat.factorial 56 : ℂ) * -((1 / 3 : ℂ) ^ 57))).re) / 3 =
      -((Nat.factorial 56 : ℝ) / (9 * (18 : ℝ) ^ 56)) := by
    have hc_eq : (1 / 6 : ℂ) ^ 56 * ((Nat.factorial 56 : ℂ) * -((1 / 3 : ℂ) ^ 57)) =
        (((-((Nat.factorial 56 : ℝ) / (3 * (18 : ℝ) ^ 56)) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hc_eq, Complex.ofReal_re]
    ring
  exact hcast_re

end TruthMines.Results.YangMills4DSU3Griffiths
