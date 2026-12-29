module

public import TruthMines.Results.PerfectCompletenessQPCP.ReversiblePrimitives

/-!
# Verifier-Independent Circuit Templates (`selectTemplate`, `verifyTemplate`) and Wire Layout

Defines the fixed, computable circuit templates `selectTemplate M q w L R T` and
`verifyTemplate M q w L R T` over `TemplateStep q L w N` parameterized solely by the register
dimensions `(M, q, w, L)` and repetition/estimation parameters `(R, T)` — syntactically fixed
before any adaptive verifier `V` is supplied — together with:

1. **Exact Circuit Inversion (`invertTemplateStep`, `invertTemplateCircuit`,
   `evalTemplateCircuit_invert`)**: Reversing instruction order and flipping `invert` on
   `ctrlStage` yields the exact Hermitian adjoint `(evalTemplateCircuit V C)ᴴ`.
2. **Explicit Contiguous Ancilla Layout (`compiledWorkspaceWidth`)**: Partitioning `w'` into
   disjoint intervals for `R` retained selection-path histories `selPath`, reversible deduplication
   scratch, `R * T` dummy estimation trials, `R` per-round simulation workspaces, and shared
   clean scratch wires (plus one dedicated `ctrlScratch` wire reserved for zero-error `UnivGate`
   controlled-gate expansion).
3. **Reversible Deduplication-and-Padding Subcircuit (`dedupPadCircuit`)**: Circuit template
   which, under `M ≤ 2 ^ L` and starting from zero-initialized `selNAQueryWire` outputs and
   zero-initialized deduplication scratch `[offDedup, offEstDummy)` when all `R * q` sampled query
   indices lie in `{0, …, M - 1}`, XOR-writes `q' = min (R * q) M` pairwise-distinct indices `< M`
   covering every sampled query across all `R` rounds and uncomputes its scratch block back to
   `|0⟩` (proved in `ClassicalSubcircuits.lean`, `runClassicalCircuit_dedupPadCircuit`).
4. **Black-Box Template Instantiation (`compileNonAdaptive`)**: Instantiating the fixed templates
   with `V`'s stage unitaries produces a valid `NonAdaptiveQPCPVerifier` with explicit polynomial
   workspace width and circuit size.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## 1. Exact Syntactic Adjoint of `TemplateCircuit` -/

/-- Syntactic adjoint of a single `TemplateStep`: elementary `{H, X, Z, CNOT, Toffoli}` gates are
Hermitian (self-adjoint), while `ctrlStage` toggles its `invert` flag. -/
def invertTemplateStep {q L w N : ℕ} (g : TemplateStep q L w N) : TemplateStep q L w N :=
  match g with
  | .hadamard a => .hadamard a
  | .pauliX a => .pauliX a
  | .pauliZ a => .pauliZ a
  | .cnot c t hne => .cnot c t hne
  | .toffoli c₁ c₂ t h₁₂ h₁t h₂t => .toffoli c₁ c₂ t h₁₂ h₁t h₂t
  | .ctrlStage t inv ctrl wires hdisj => .ctrlStage t (!inv) ctrl wires hdisj

/-- Syntactic adjoint of a `TemplateCircuit`: reverses instruction order and inverts each step. -/
def invertTemplateCircuit {q L w N : ℕ} (C : TemplateCircuit q L w N) : TemplateCircuit q L w N :=
  C.reverse.map invertTemplateStep

@[simp]
theorem invertTemplateCircuit_length {q L w N : ℕ} (C : TemplateCircuit q L w N) :
    (invertTemplateCircuit C).length = C.length := by
  simp [invertTemplateCircuit]

theorem evalTemplateStep_invert {M q w L N : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (g : TemplateStep q L w N) :
    evalTemplateStep V (invertTemplateStep g) = (evalTemplateStep V g)ᴴ := by
  cases g with
  | hadamard a =>
      ext x y
      dsimp [invertTemplateStep, evalTemplateStep]
      have hcond : (∀ i : Fin N, i ≠ a → x i = y i) ↔ (∀ i : Fin N, i ≠ a → y i = x i) :=
        ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
      by_cases hc : ∀ i : Fin N, i ≠ a → x i = y i
      · have hc' := hcond.mp hc
        rw [ite_eq_left_iff.mpr fun h => False.elim (h hc),
            ite_eq_left_iff.mpr fun h => False.elim (h hc')]
        rw [Bool.and_comm (y a) (x a)]
        cases x a <;> cases y a <;>
          simp [Complex.conj_ofReal]
      · have hc' : ¬ (∀ i : Fin N, i ≠ a → y i = x i) := fun h => hc (hcond.mpr h)
        rw [ite_eq_right_iff.mpr fun h => False.elim (hc h),
            ite_eq_right_iff.mpr fun h => False.elim (hc' h)]; simp
  | pauliX a =>
      ext x y
      dsimp [invertTemplateStep, evalTemplateStep]
      have hiff : (x = updateWire y a (!y a)) ↔ (y = updateWire x a (!x a)) := by
        constructor <;> (rintro rfl; symm; exact runClassicalStep_invol (.pauliX a : TemplateStep q L w N) _)
      by_cases h : x = updateWire y a (!y a)
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp h))]; simp
      · have h' : ¬ (y = updateWire x a (!x a)) := fun hy => h (hiff.mpr hy)
        rw [ite_eq_right_iff.mpr fun hn => False.elim (h hn),
            ite_eq_right_iff.mpr fun hn => False.elim (h' hn)]; simp
  | pauliZ a =>
      ext x y
      dsimp [invertTemplateStep, evalTemplateStep]
      by_cases h : x = y
      · subst h; cases x a <;> simp
      · have h' : y ≠ x := Ne.symm h
        simp [h, h']
  | cnot c t hne =>
      ext x y
      dsimp [invertTemplateStep, evalTemplateStep]
      have hiff : (x = updateWire y t (xor (y c) (y t))) ↔
          (y = updateWire x t (xor (x c) (x t))) := by
        constructor <;> (rintro rfl; symm; exact runClassicalStep_invol (.cnot c t hne : TemplateStep q L w N) _)
      by_cases h : x = updateWire y t (xor (y c) (y t))
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp h))]; simp
      · have h' : ¬ (y = updateWire x t (xor (x c) (x t))) := fun hy => h (hiff.mpr hy)
        rw [ite_eq_right_iff.mpr fun hn => False.elim (h hn),
            ite_eq_right_iff.mpr fun hn => False.elim (h' hn)]; simp
  | toffoli c₁ c₂ t h₁₂ h₁t h₂t =>
      ext x y
      dsimp [invertTemplateStep, evalTemplateStep]
      have hiff : (x = updateWire y t (xor (y c₁ && y c₂) (y t))) ↔
          (y = updateWire x t (xor (x c₁ && x c₂) (x t))) := by
        constructor <;>
          (rintro rfl; symm; exact runClassicalStep_invol (.toffoli c₁ c₂ t h₁₂ h₁t h₂t : TemplateStep q L w N) _)
      by_cases h : x = updateWire y t (xor (y c₁ && y c₂) (y t))
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp h))]; simp
      · have h' : ¬ (y = updateWire x t (xor (x c₁ && x c₂) (x t))) := fun hy => h (hiff.mpr hy)
        rw [ite_eq_right_iff.mpr fun hn => False.elim (h hn),
            ite_eq_right_iff.mpr fun hn => False.elim (h' hn)]; simp
  | ctrlStage t inv ctrl wires hdisj =>
      ext x y
      dsimp [invertTemplateStep, evalTemplateStep]
      by_cases hxyc : x ctrl = y ctrl
      · have hyxc : y ctrl = x ctrl := hxyc.symm
        rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hxyc),
            ite_eq_left_iff.mpr fun hn => False.elim (hn hyxc)]
        rw [← hxyc]
        by_cases hxc : x ctrl
        · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hxc),
              ite_eq_left_iff.mpr fun hn => False.elim (hn hxc)]
          have hcond : (∀ j : Fin N, (∀ i, wires i ≠ j) → x j = y j) ↔
              (∀ j : Fin N, (∀ i, wires i ≠ j) → y j = x j) :=
            ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
          by_cases hall : ∀ j : Fin N, (∀ i, wires i ≠ j) → x j = y j
          · have hall' := hcond.mp hall
            rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hall),
                ite_eq_left_iff.mpr fun hn => False.elim (hn hall')]
            cases inv <;> simp [Matrix.conjTranspose_apply]
          · have hall' : ¬ (∀ j : Fin N, (∀ i, wires i ≠ j) → y j = x j) :=
              fun h => hall (hcond.mpr h)
            rw [ite_eq_right_iff.mpr fun hn => False.elim (hall hn),
                ite_eq_right_iff.mpr fun hn => False.elim (hall' hn)]; simp
        · simp only [hxc, Bool.false_eq_true, ↓reduceIte]
          by_cases hxy : x = y
          · subst hxy; simp
          · have hyx : y ≠ x := Ne.symm hxy
            simp [hxy, hyx]
      · have hyxc : y ctrl ≠ x ctrl := Ne.symm hxyc
        simp [hxyc, hyxc]

theorem evalTemplateCircuit_invert {M q w L N : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (C : TemplateCircuit q L w N) :
    evalTemplateCircuit V (invertTemplateCircuit C) = (evalTemplateCircuit V C)ᴴ := by
  induction C with
  | nil =>
      simp [invertTemplateCircuit, Matrix.conjTranspose_one]
  | cons g rest ih =>
      have hsplit : g :: rest = [g] ++ rest := rfl
      have hinv : invertTemplateCircuit (g :: rest) =
          invertTemplateCircuit rest ++ [invertTemplateStep g] := by
        simp [invertTemplateCircuit]
      rw [hinv, evalTemplateCircuit_append, evalTemplateCircuit_singleton, ih,
        evalTemplateStep_invert, hsplit, evalTemplateCircuit_append,
        evalTemplateCircuit_singleton, Matrix.conjTranspose_mul]

/-! ## 2. Explicit Register Sizes and Disjoint Wire Layout -/

/-- Deduplicated non-adaptive query count `q' = min (R * q) M`. -/
abbrev compiledQueryCount (M q R : ℕ) : ℕ := min (R * q) M

/-- Candidate list length `C = R * q + M` for deduplication and `< M` padding. -/
abbrev dedupCandCount (M q R : ℕ) : ℕ := R * q + M

/-- Wire count of one Bell-pair dummy adaptive path trial: `q * L` recorded path bits,
`L + 1 + w` dummy adaptive workspace bits, and `2 * q` Bell-pair bits (`q` system + `q` env). -/
abbrev dummyTrialWidth (q w L : ℕ) : ℕ := q * L + (L + 1 + w) + 2 * q

/-- Wire count of one real-proof verification round's dedicated state: `L + 1 + w` adaptive
workspace bits, `q * L` recorded path-history bits, `q` routed active proof slots, and `1`
round-rejection flag bit. -/
abbrev roundSimWidth (q w L : ℕ) : ℕ := (L + 1 + w) + q * L + q + 1

/-- Clean scratch block width for `dedupPadCircuit` (all uncomputed back to `|0⟩`). -/
abbrev dedupScratchWidth (M q L R : ℕ) : ℕ :=
  let q' := compiledQueryCount M q R
  let C := dedupCandCount M q R
  C * L + C * C + C + (C + 1) * (C + 1) + C * q' + (2 * L + 1) + (C + 1)

/-- Clean scratch block width for `verifyTemplate` (all uncomputed back to `|0⟩`). -/
abbrev verifyScratchWidth (q w L R T : ℕ) : ℕ :=
  T + (T + 1) * (T + 1) + T + (2 * (q * L) + 1) + 1 + ((L + 1 + w + q * L) + 1) + 1 + (R + 1)

/-- Total internal workspace ancilla width `w'` of the compiled non-adaptive verifier. -/
def compiledWorkspaceWidth (M q w L R T : ℕ) : ℕ :=
  2 + R * dummyTrialWidth q w L + dedupScratchWidth M q L R +
    (R * T) * dummyTrialWidth q w L + R * roundSimWidth q w L +
    verifyScratchWidth q w L R T

/-- Total wire count `q' * L + 1 + w'` of `selectTemplate M q w L R T`. -/
abbrev selTotalWires (M q w L R T : ℕ) : ℕ :=
  compiledQueryCount M q R * L + 1 + compiledWorkspaceWidth M q w L R T

/-- Total wire count `q' * L + 1 + w' + q'` of `verifyTemplate M q w L R T`. -/
abbrev verTotalWires (M q w L R T : ℕ) : ℕ :=
  selTotalWires M q w L R T + compiledQueryCount M q R

/-- Lift a wire index from `selTotalWires` into `verTotalWires`. -/
def liftSelWire {M q w L R T : ℕ} (i : Fin (selTotalWires M q w L R T)) :
    Fin (verTotalWires M q w L R T) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩

@[simp]
theorem liftSelWire_val {M q w L R T : ℕ} (i : Fin (selTotalWires M q w L R T)) :
    (liftSelWire i).val = i.val := rfl

theorem liftSelWire_injective {M q w L R T : ℕ} :
    Function.Injective (@liftSelWire M q w L R T) := fun _ _ h =>
  Fin.ext (Fin.mk.inj h)

/-! ## 3. Generic Interval-Block Wire Indexing Helpers -/

lemma pairIdx_lt {a A b K : ℕ} (ha : a < A) (hb : b < K) : a * K + b < A * K := by
  have h1 : (a + 1) * K ≤ A * K := Nat.mul_le_mul_right K ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

lemma pairIdx_inj {a₁ a₂ b₁ b₂ K : ℕ} (hb₁ : b₁ < K) (hb₂ : b₂ < K)
    (h : a₁ * K + b₁ = a₂ * K + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hK : 0 < K := Nat.zero_lt_of_lt hb₁
  have hdiv : (a₁ * K + b₁) / K = (a₂ * K + b₂) / K := congrArg (· / K) h
  rw [Nat.mul_comm a₁ K, Nat.mul_add_div hK, Nat.div_eq_of_lt hb₁, Nat.add_zero,
      Nat.mul_comm a₂ K, Nat.mul_add_div hK, Nat.div_eq_of_lt hb₂, Nat.add_zero] at hdiv
  subst hdiv
  exact ⟨rfl, Nat.add_left_cancel h⟩

/-- Construct a wire in `Fin N` from an interval `[off, off + len)` inside `0 .. N - 1`. -/
def mkBlockWire {N : ℕ} (off len : ℕ) (hbound : off + len ≤ N) (idx : ℕ) (hlt : idx < len) :
    Fin N :=
  ⟨off + idx, by omega⟩

@[simp]
lemma mkBlockWire_val {N : ℕ} (off len : ℕ) (hbound : off + len ≤ N) (idx : ℕ) (hlt : idx < len) :
    (mkBlockWire off len hbound idx hlt).val = off + idx := rfl

lemma mkBlockWire_inj {N : ℕ} {off len : ℕ} {hbound : off + len ≤ N}
    {i₁ i₂ : ℕ} {h₁ : i₁ < len} {h₂ : i₂ < len}
    (heq : mkBlockWire off len hbound i₁ h₁ = mkBlockWire off len hbound i₂ h₂) :
    i₁ = i₂ := by
  have hv := congrArg Fin.val heq
  dsimp [mkBlockWire] at hv
  omega

lemma mkBlockWire_ne_of_le {N : ℕ} {off₁ len₁ off₂ len₂ : ℕ}
    {hb₁ : off₁ + len₁ ≤ N} {hb₂ : off₂ + len₂ ≤ N}
    (hsep : off₁ + len₁ ≤ off₂)
    {i₁ i₂ : ℕ} {h₁ : i₁ < len₁} {h₂ : i₂ < len₂} :
    mkBlockWire off₁ len₁ hb₁ i₁ h₁ ≠ mkBlockWire off₂ len₂ hb₂ i₂ h₂ := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp [mkBlockWire] at hv
  omega

lemma mkBlockWire_ne_of_ge {N : ℕ} {off₁ len₁ off₂ len₂ : ℕ}
    {hb₁ : off₁ + len₁ ≤ N} {hb₂ : off₂ + len₂ ≤ N}
    (hsep : off₂ + len₂ ≤ off₁)
    {i₁ i₂ : ℕ} {h₁ : i₁ < len₁} {h₂ : i₂ < len₂} :
    mkBlockWire off₁ len₁ hb₁ i₁ h₁ ≠ mkBlockWire off₂ len₂ hb₂ i₂ h₂ :=
  (mkBlockWire_ne_of_le hsep).symm

lemma fin_ne_of_lt {N : ℕ} {a b : Fin N} (h : a.val < b.val) : a ≠ b :=
  fun heq => Nat.ne_of_lt h (congrArg Fin.val heq)

lemma fin_ne_of_gt {N : ℕ} {a b : Fin N} (h : b.val < a.val) : a ≠ b :=
  fun heq => Nat.ne_of_lt h (congrArg Fin.val heq).symm

section WireMap

variable (M q w L R T : ℕ)

abbrev offNAOut : ℕ := compiledQueryCount M q R * L
abbrev offCtrlConsts : ℕ := offNAOut M q L R + 1
abbrev offSelDummy : ℕ := offCtrlConsts M q L R + 2
abbrev offDedup : ℕ := offSelDummy M q L R + R * dummyTrialWidth q w L

abbrev offCand : ℕ := offDedup M q w L R
abbrev offDupPair : ℕ := offCand M q w L R + dedupCandCount M q R * L
abbrev offIsUnique : ℕ := offDupPair M q w L R + dedupCandCount M q R * dedupCandCount M q R
abbrev offDedupDP : ℕ := offIsUnique M q w L R + dedupCandCount M q R
abbrev offWriteMatch : ℕ :=
  offDedupDP M q w L R + (dedupCandCount M q R + 1) * (dedupCandCount M q R + 1)
abbrev offEqScrL : ℕ :=
  offWriteMatch M q w L R + dedupCandCount M q R * compiledQueryCount M q R
abbrev offPrefScrC : ℕ := offEqScrL M q w L R + (2 * L + 1)

abbrev offEstDummy : ℕ := offDedup M q w L R + dedupScratchWidth M q L R
abbrev offRoundSim : ℕ := offEstDummy M q w L R + (R * T) * dummyTrialWidth q w L
abbrev offVerifyScr : ℕ := offRoundSim M q w L R T + R * roundSimWidth q w L

abbrev offEstHit : ℕ := offVerifyScr M q w L R T
abbrev offEstDP : ℕ := offEstHit M q w L R T + T
abbrev offRunStep : ℕ := offEstDP M q w L R T + (T + 1) * (T + 1)
abbrev offEqScrQL : ℕ := offRunStep M q w L R T + T
abbrev offRejRes : ℕ := offEqScrQL M q w L R T + (2 * (q * L) + 1)
abbrev offInMatchAcc : ℕ := offRejRes M q w L R T + 1
abbrev offRouteMatch : ℕ := offInMatchAcc M q w L R T + ((L + 1 + w + q * L) + 1)
abbrev offOutMatchAcc : ℕ := offRouteMatch M q w L R T + 1

lemma offPrefScrC_end :
    offPrefScrC M q w L R + (dedupCandCount M q R + 1) = offEstDummy M q w L R := by
  unfold offPrefScrC offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair offCand
    offEstDummy dedupScratchWidth
  dsimp only
  omega

lemma offOutMatchAcc_end :
    offOutMatchAcc M q w L R T + (R + 1) = selTotalWires M q w L R T := by
  unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP
    offEstHit offVerifyScr offRoundSim offEstDummy offDedup offSelDummy offCtrlConsts offNAOut
    selTotalWires compiledWorkspaceWidth verifyScratchWidth
  omega

/-- Non-adaptive query output wire `(a, bit)` in `Fin (selTotalWires M q w L R T)`. -/
abbrev selNAQueryWire (a : Fin (compiledQueryCount M q R)) (bit : Fin L) :
    Fin (selTotalWires M q w L R T) :=
  mkBlockWire 0 (compiledQueryCount M q R * L)
    (by have := offOutMatchAcc_end M q w L R T; unfold offOutMatchAcc offRouteMatch offInMatchAcc
          offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr offRoundSim offEstDummy
          offDedup offSelDummy offCtrlConsts offNAOut at this; omega)
    (a.val * L + bit.val) (pairIdx_lt a.isLt bit.isLt)

/-- Non-adaptive binary output wire in `Fin (selTotalWires M q w L R T)`. -/
abbrev selNAOutWire : Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offNAOut M q L R) 1
    (by have := offOutMatchAcc_end M q w L R T; unfold offOutMatchAcc offRouteMatch offInMatchAcc
          offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr offRoundSim offEstDummy
          offDedup offSelDummy offCtrlConsts at this; omega)
    0 Nat.zero_lt_one

/-- Dedicated `|1⟩`-toggle control wire in `Fin (selTotalWires M q w L R T)`. -/
abbrev selOneWire : Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offCtrlConsts M q L R) 2
    (by have := offOutMatchAcc_end M q w L R T; unfold offOutMatchAcc offRouteMatch offInMatchAcc
          offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr offRoundSim offEstDummy
          offDedup offSelDummy at this; omega)
    0 (by omega)

/-- Dedicated clean `|0⟩` scratch wire reserved exclusively for `UnivGate` controlled-gate
synthesis (`UniformGateCompiler.lean`); untouched by `selectTemplate` and `verifyTemplate`. -/
abbrev selCtrlScratchWire : Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offCtrlConsts M q L R) 2
    (by have := offOutMatchAcc_end M q w L R T; unfold offOutMatchAcc offRouteMatch offInMatchAcc
          offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr offRoundSim offEstDummy
          offDedup offSelDummy at this; omega)
    1 (by omega)

/-- Sub-wire `u < dummyTrialWidth q w L` of the `r`-th selection dummy trial (`r < R`). -/
abbrev selDummyBlockWire (r : Fin R) (u : Fin (dummyTrialWidth q w L)) :
    Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offSelDummy M q L R) (R * dummyTrialWidth q w L)
    (by have := offOutMatchAcc_end M q w L R T; unfold offOutMatchAcc offRouteMatch offInMatchAcc
          offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr offRoundSim offEstDummy
          offDedup at this; omega)
    (r.val * dummyTrialWidth q w L + u.val) (pairIdx_lt r.isLt u.isLt)

/-- Recorded path bit `(s, bit)` of selection dummy trial `r : Fin R`. -/
abbrev selPathWire (r : Fin R) (s : Fin q) (bit : Fin L) :
    Fin (selTotalWires M q w L R T) :=
  selDummyBlockWire M q w L R T r ⟨s.val * L + bit.val, by
    have := pairIdx_lt s.isLt bit.isLt; unfold dummyTrialWidth; omega⟩

/-- Candidate wire `(i, bit)` in `dedupPadCircuit`. -/
abbrev selCandWire (i : Fin (dedupCandCount M q R)) (bit : Fin L) :
    Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offCand M q w L R) (dedupCandCount M q R * L)
    (by have h1 := offPrefScrC_end M q w L R; have h2 := offOutMatchAcc_end M q w L R T
        unfold offPrefScrC offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair at h1
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
          offEstDP offEstHit offVerifyScr offRoundSim at h2; omega)
    (i.val * L + bit.val) (pairIdx_lt i.isLt bit.isLt)

/-- Pairwise duplicate indicator wire `(i, j)` in `dedupPadCircuit`. -/
abbrev selDupPairWire (i j : Fin (dedupCandCount M q R)) :
    Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offDupPair M q w L R) (dedupCandCount M q R * dedupCandCount M q R)
    (by have h1 := offPrefScrC_end M q w L R; have h2 := offOutMatchAcc_end M q w L R T
        unfold offPrefScrC offEqScrL offWriteMatch offDedupDP offIsUnique at h1
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
          offEstDP offEstHit offVerifyScr offRoundSim at h2; omega)
    (i.val * dedupCandCount M q R + j.val) (pairIdx_lt i.isLt j.isLt)

/-- First-occurrence indicator wire `i` in `dedupPadCircuit`. -/
abbrev selIsUniqueWire (i : Fin (dedupCandCount M q R)) :
    Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offIsUnique M q w L R) (dedupCandCount M q R)
    (by have h1 := offPrefScrC_end M q w L R; have h2 := offOutMatchAcc_end M q w L R T
        unfold offPrefScrC offEqScrL offWriteMatch offDedupDP at h1
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
          offEstDP offEstHit offVerifyScr offRoundSim at h2; omega)
    i.val i.isLt

/-- One-hot popcount DP wire `(j, m)` in `dedupPadCircuit`. -/
abbrev selDedupDPWire (p : Fin (dedupCandCount M q R + 1) × Fin (dedupCandCount M q R + 1)) :
    Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offDedupDP M q w L R)
    ((dedupCandCount M q R + 1) * (dedupCandCount M q R + 1))
    (by have h1 := offPrefScrC_end M q w L R; have h2 := offOutMatchAcc_end M q w L R T
        unfold offPrefScrC offEqScrL offWriteMatch at h1
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
          offEstDP offEstHit offVerifyScr offRoundSim at h2; omega)
    (p.1.val * (dedupCandCount M q R + 1) + p.2.val) (pairIdx_lt p.1.isLt p.2.isLt)

/-- Slot-assignment match wire `(i, a)` in `dedupPadCircuit`. -/
abbrev selWriteMatchWire (i : Fin (dedupCandCount M q R)) (a : Fin (compiledQueryCount M q R)) :
    Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offWriteMatch M q w L R)
    (dedupCandCount M q R * compiledQueryCount M q R)
    (by have h1 := offPrefScrC_end M q w L R; have h2 := offOutMatchAcc_end M q w L R T
        unfold offPrefScrC offEqScrL at h1
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
          offEstDP offEstHit offVerifyScr offRoundSim at h2; omega)
    (i.val * compiledQueryCount M q R + a.val) (pairIdx_lt i.isLt a.isLt)

/-- `L`-bit equality comparator scratch wire `s : Fin (2 * L + 1)`. -/
abbrev selEqScrLWire (s : Fin (2 * L + 1)) : Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offEqScrL M q w L R) (2 * L + 1)
    (by have h1 := offPrefScrC_end M q w L R; have h2 := offOutMatchAcc_end M q w L R T
        unfold offPrefScrC at h1
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
          offEstDP offEstHit offVerifyScr offRoundSim at h2; omega)
    s.val s.isLt

/-- Prefix-match scratch wire `s : Fin (dedupCandCount M q R + 1)`. -/
abbrev selPrefScrCWire (s : Fin (dedupCandCount M q R + 1)) : Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offPrefScrC M q w L R) (dedupCandCount M q R + 1)
    (by have h1 := offPrefScrC_end M q w L R; have h2 := offOutMatchAcc_end M q w L R T
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
          offEstDP offEstHit offVerifyScr offRoundSim at h2; omega)
    s.val s.isLt

/-- Sub-wire `u < dummyTrialWidth q w L` of estimation dummy trial `(r, j)` (`r < R, j < T`). -/
abbrev selEstDummyBlockWire (r : Fin R) (j : Fin T) (u : Fin (dummyTrialWidth q w L)) :
    Fin (selTotalWires M q w L R T) :=
  let rj : Fin (R * T) := ⟨r.val * T + j.val, pairIdx_lt r.isLt j.isLt⟩
  mkBlockWire (offEstDummy M q w L R) ((R * T) * dummyTrialWidth q w L)
    (by have h2 := offOutMatchAcc_end M q w L R T
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
          offEstDP offEstHit offVerifyScr offRoundSim at h2; omega)
    (rj.val * dummyTrialWidth q w L + u.val) (pairIdx_lt rj.isLt u.isLt)

/-- Recorded path bit `(s, bit)` of estimation dummy trial `(r, j)`. -/
abbrev selEstPathWire (r : Fin R) (j : Fin T) (s : Fin q) (bit : Fin L) :
    Fin (selTotalWires M q w L R T) :=
  selEstDummyBlockWire M q w L R T r j ⟨s.val * L + bit.val, by
    have := pairIdx_lt s.isLt bit.isLt; unfold dummyTrialWidth; omega⟩

/-- Sub-wire `u < roundSimWidth q w L` of round `r : Fin R`'s dedicated verification block. -/
abbrev selRoundSimBlockWire (r : Fin R) (u : Fin (roundSimWidth q w L)) :
    Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offRoundSim M q w L R T) (R * roundSimWidth q w L)
    (by have h2 := offOutMatchAcc_end M q w L R T
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
          offEstDP offEstHit offVerifyScr at h2; omega)
    (r.val * roundSimWidth q w L + u.val) (pairIdx_lt r.isLt u.isLt)

/-- Round `r`'s adaptive workspace wire `k : Fin (L + 1 + w)`. -/
abbrev selSimWSWire (r : Fin R) (k : Fin (L + 1 + w)) : Fin (selTotalWires M q w L R T) :=
  selRoundSimBlockWire M q w L R T r ⟨k.val, by unfold roundSimWidth; omega⟩

/-- Round `r`'s recorded path-history wire `(s, bit)`. -/
abbrev selSimHistWire (r : Fin R) (s : Fin q) (bit : Fin L) : Fin (selTotalWires M q w L R T) :=
  selRoundSimBlockWire M q w L R T r ⟨(L + 1 + w) + (s.val * L + bit.val), by
    have := pairIdx_lt s.isLt bit.isLt; unfold roundSimWidth; omega⟩

/-- Round `r`'s routed active proof slot `s : Fin q`. -/
abbrev selActivePfWire (r : Fin R) (s : Fin q) : Fin (selTotalWires M q w L R T) :=
  selRoundSimBlockWire M q w L R T r ⟨(L + 1 + w) + q * L + s.val, by
    unfold roundSimWidth; omega⟩

/-- Round `r`'s sticky rejection indicator flag (`true` iff round `r` rejected). -/
abbrev selRoundFlagWire (r : Fin R) : Fin (selTotalWires M q w L R T) :=
  selRoundSimBlockWire M q w L R T r ⟨(L + 1 + w) + q * L + q, by
    unfold roundSimWidth; omega⟩

/-- Estimation trial hit wire `j : Fin T`. -/
abbrev selEstHitWire (j : Fin T) : Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offEstHit M q w L R T) T
    (by have h2 := offOutMatchAcc_end M q w L R T
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
          offEstDP at h2; omega)
    j.val j.isLt

/-- Estimation popcount DP wire `p : Fin (T + 1) × Fin (T + 1)`. -/
abbrev selEstDPWire (p : Fin (T + 1) × Fin (T + 1)) : Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offEstDP M q w L R T) ((T + 1) * (T + 1))
    (by have h2 := offOutMatchAcc_end M q w L R T
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep at h2
        omega)
    (p.1.val * (T + 1) + p.2.val) (pairIdx_lt p.1.isLt p.2.isLt)

/-- Grover step-enable wire `k : Fin T` (`decide (k < integerGroverSteps q T N_r)`). -/
abbrev selRunStepWire (k : Fin T) : Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offRunStep M q w L R T) T
    (by have h2 := offOutMatchAcc_end M q w L R T
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL at h2; omega)
    k.val k.isLt

/-- `(q * L)`-bit equality scratch wire `s : Fin (2 * (q * L) + 1)`. -/
abbrev selEqScrQLWire (s : Fin (2 * (q * L) + 1)) : Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offEqScrQL M q w L R T) (2 * (q * L) + 1)
    (by have h2 := offOutMatchAcc_end M q w L R T
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes at h2; omega)
    s.val s.isLt

/-- Scratch result wire holding `hist == selPath && out == false` during controlled reflection. -/
abbrev selRejResWire : Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offRejRes M q w L R T) 1
    (by have h2 := offOutMatchAcc_end M q w L R T
        unfold offOutMatchAcc offRouteMatch offInMatchAcc at h2; omega)
    0 Nat.zero_lt_one

/-- Accumulator wire `s : Fin ((L + 1 + w + q * L) + 1)` for initial-subspace reflection. -/
abbrev selInMatchAccWire (s : Fin ((L + 1 + w + q * L) + 1)) : Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offInMatchAcc M q w L R T) ((L + 1 + w + q * L) + 1)
    (by have h2 := offOutMatchAcc_end M q w L R T
        unfold offOutMatchAcc offRouteMatch at h2; omega)
    s.val s.isLt

/-- Scratch match wire for `routeSwapCircuit`. -/
abbrev selRouteMatchWire : Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offRouteMatch M q w L R T) 1
    (by have h2 := offOutMatchAcc_end M q w L R T
        unfold offOutMatchAcc at h2; omega)
    0 Nat.zero_lt_one

/-- Accumulator wire `s : Fin (R + 1)` for the final `∀ r < R, roundFlag r == false` AND gate. -/
abbrev selOutMatchAccWire (s : Fin (R + 1)) : Fin (selTotalWires M q w L R T) :=
  mkBlockWire (offOutMatchAcc M q w L R T) (R + 1)
    (by have h2 := offOutMatchAcc_end M q w L R T; omega)
    s.val s.isLt

/-- Queried real-proof wire `a : Fin (compiledQueryCount M q R)` in `verTotalWires`. -/
abbrev verProofWire (a : Fin (compiledQueryCount M q R)) : Fin (verTotalWires M q w L R T) :=
  ⟨selTotalWires M q w L R T + a.val, by unfold verTotalWires; omega⟩

end WireMap

/-! ## 4. Embedding & Disjointness Lemmas for Wire Blocks -/

section WireEmbeddings

variable (M q w L R T : ℕ)

lemma selDummyBlockEmb_inj (r : Fin R) :
    Function.Injective (selDummyBlockWire M q w L R T r) := by
  intro u₁ u₂ h
  have hv := mkBlockWire_inj h
  exact Fin.ext (Nat.add_left_cancel hv)

abbrev selDummyBlockEmb (r : Fin R) :
    Fin (dummyTrialWidth q w L) ↪ Fin (selTotalWires M q w L R T) :=
  ⟨selDummyBlockWire M q w L R T r, selDummyBlockEmb_inj M q w L R T r⟩

abbrev verEstDummyBlockEmb (r : Fin R) (j : Fin T) :
    Fin (dummyTrialWidth q w L) ↪ Fin (verTotalWires M q w L R T) :=
  ⟨fun u => liftSelWire (selEstDummyBlockWire M q w L R T r j u), fun u₁ u₂ h => by
    have hv := congrArg Fin.val h
    simp only [liftSelWire_val, selEstDummyBlockWire, mkBlockWire_val] at hv
    exact Fin.ext (by omega)⟩

abbrev selEqScrLEmb : Fin (2 * L + 1) ↪ Fin (selTotalWires M q w L R T) :=
  ⟨selEqScrLWire M q w L R T, fun _ _ h => Fin.ext (mkBlockWire_inj h)⟩

abbrev verEqScrLEmb : Fin (2 * L + 1) ↪ Fin (verTotalWires M q w L R T) :=
  ⟨fun s => liftSelWire (selEqScrLWire M q w L R T s),
   fun _ _ h => Fin.ext (mkBlockWire_inj (liftSelWire_injective h))⟩

abbrev selPrefScrCEmb : Fin (dedupCandCount M q R + 1) ↪ Fin (selTotalWires M q w L R T) :=
  ⟨selPrefScrCWire M q w L R T, fun _ _ h => Fin.ext (mkBlockWire_inj h)⟩

abbrev selDedupDPEmb :
    (Fin (dedupCandCount M q R + 1) × Fin (dedupCandCount M q R + 1)) ↪
      Fin (selTotalWires M q w L R T) :=
  ⟨selDedupDPWire M q w L R T, fun p₁ p₂ h => by
    obtain ⟨h1, h2⟩ := pairIdx_inj p₁.2.isLt p₂.2.isLt (mkBlockWire_inj h)
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)⟩

abbrev verEstDPEmb :
    (Fin (T + 1) × Fin (T + 1)) ↪ Fin (verTotalWires M q w L R T) :=
  ⟨fun p => liftSelWire (selEstDPWire M q w L R T p), fun p₁ p₂ h => by
    obtain ⟨h1, h2⟩ := pairIdx_inj p₁.2.isLt p₂.2.isLt (mkBlockWire_inj (liftSelWire_injective h))
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)⟩

abbrev verEqScrQLEmb : Fin (2 * (q * L) + 1) ↪ Fin (verTotalWires M q w L R T) :=
  ⟨fun s => liftSelWire (selEqScrQLWire M q w L R T s),
   fun _ _ h => Fin.ext (mkBlockWire_inj (liftSelWire_injective h))⟩

abbrev verInMatchAccEmb :
    Fin ((L + 1 + w + q * L) + 1) ↪ Fin (verTotalWires M q w L R T) :=
  ⟨fun s => liftSelWire (selInMatchAccWire M q w L R T s),
   fun _ _ h => Fin.ext (mkBlockWire_inj (liftSelWire_injective h))⟩

abbrev verOutMatchAccEmb : Fin (R + 1) ↪ Fin (verTotalWires M q w L R T) :=
  ⟨fun s => liftSelWire (selOutMatchAccWire M q w L R T s),
   fun _ _ h => Fin.ext (mkBlockWire_inj (liftSelWire_injective h))⟩

end WireEmbeddings

/-! ## 5. Reusable Bell-Pair Dummy Trial Template (`dummyTrialCircuit`) -/

/-- Generic Bell-pair dummy adaptive trial circuit on `N` wires:
1. prepares `q` maximally entangled Bell pairs `(bellSys s, bellEnv s)` (`0 ≤ s < q`);
2. for `t = 0, …, q - 1`, invokes `ctrlStage t false oneW` on `[dummyWS, bellSys 0 .. t - 1]`
   and copies the `L`-qubit query-index subregister of `dummyWS` into `path (t, 0 .. L - 1)`. -/
def dummyTrialCircuit {q L w N : ℕ} (oneW : Fin N)
    (blk : Fin (dummyTrialWidth q w L) ↪ Fin N)
    (hone : ∀ u, blk u ≠ oneW) : TemplateCircuit q L w N :=
  let bellPrep : TemplateCircuit q L w N :=
    (List.finRange q).flatMap fun s =>
      let sysIdx : Fin (dummyTrialWidth q w L) :=
        ⟨q * L + (L + 1 + w) + s.val, by unfold dummyTrialWidth; omega⟩
      let envIdx : Fin (dummyTrialWidth q w L) :=
        ⟨q * L + (L + 1 + w) + q + s.val, by unfold dummyTrialWidth; omega⟩
      [.hadamard (blk sysIdx),
       .cnot (blk sysIdx) (blk envIdx) (fun h => by
         have hv := congrArg Fin.val (blk.injective h)
         change q * L + (L + 1 + w) + s.val = q * L + (L + 1 + w) + q + s.val at hv
         omega)]
  let stages : TemplateCircuit q L w N :=
    (List.finRange q).flatMap fun s =>
      let tStage : Fin (q + 1) := ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩
      let wireIdx (idx : Fin (L + 1 + w + s.val)) : Fin (dummyTrialWidth q w L) :=
        if hk : idx.val < L + 1 + w then
          ⟨q * L + idx.val, by unfold dummyTrialWidth; omega⟩
        else
          ⟨q * L + (L + 1 + w) + (idx.val - (L + 1 + w)), by unfold dummyTrialWidth; omega⟩
      let stageWires : Fin (L + 1 + w + tStage.val) ↪ Fin N :=
        ⟨fun idx => blk (wireIdx idx),
         fun i₁ i₂ h => by
          have hv := congrArg Fin.val (blk.injective h)
          dsimp only [wireIdx] at hv
          by_cases h1 : i₁.val < L + 1 + w <;> by_cases h2 : i₂.val < L + 1 + w <;>
            simp only [h1, h2, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)⟩
      have hdisj : ∀ idx, stageWires idx ≠ oneW := fun idx => hone (wireIdx idx)
      [.ctrlStage tStage false oneW stageWires hdisj] ++
        ((List.finRange L).map fun bit =>
          let wsBitIdx : Fin (dummyTrialWidth q w L) := ⟨q * L + bit.val, by unfold dummyTrialWidth; omega⟩
          let pathBitIdx : Fin (dummyTrialWidth q w L) :=
            ⟨s.val * L + bit.val, by have := pairIdx_lt s.isLt bit.isLt; unfold dummyTrialWidth; omega⟩
          .cnot (blk wsBitIdx) (blk pathBitIdx) (fun h => by
            have hv := congrArg Fin.val (blk.injective h)
            have hlt := pairIdx_lt s.isLt bit.isLt
            change q * L + bit.val = s.val * L + bit.val at hv
            omega))
  bellPrep ++ stages

/-! ## 6. Reversible Query Deduplication and Padding Circuit (`dedupPadCircuit`) -/

section DedupPad

variable (M q w L R T : ℕ)

/-- Step 1 of `dedupComputeCircuit`: copy `R * q` sampled `L`-bit query blocks from `selPathWire`
and initialize the `M` fallback blocks `0, …, M - 1` into `selCandWire`. -/
def dedupCandPrepCircuit : TemplateCircuit q L w (selTotalWires M q w L R T) :=
  let copySampled : TemplateCircuit q L w (selTotalWires M q w L R T) :=
    (List.finRange R).flatMap fun r =>
      (List.finRange q).flatMap fun s =>
        let candIdx : Fin (dedupCandCount M q R) :=
          ⟨r.val * q + s.val, by
            have := pairIdx_lt r.isLt s.isLt; unfold dedupCandCount; omega⟩
        (List.finRange L).map fun bit =>
          .cnot (selPathWire M q w L R T r s bit) (selCandWire M q w L R T candIdx bit)
            (mkBlockWire_ne_of_le (by unfold offCand offDedup; omega))
  let initPad : TemplateCircuit q L w (selTotalWires M q w L R T) :=
    (List.finRange M).flatMap fun m =>
      let candIdx : Fin (dedupCandCount M q R) :=
        ⟨R * q + m.val, by unfold dedupCandCount; omega⟩
      (List.finRange L).flatMap fun bit =>
        if (natToBitVec L m.val) bit then
          [.pauliX (selCandWire M q w L R T candIdx bit)]
        else []
  copySampled ++ initPad

/-- Step 2 of `dedupComputeCircuit`: for every `j < i < C`, compute
`selDupPairWire i j := (selCandWire i == selCandWire j)`. -/
def dedupDupPairCircuit : TemplateCircuit q L w (selTotalWires M q w L R T) :=
  let C := dedupCandCount M q R
  (List.finRange C).flatMap fun i =>
    (List.finRange C).flatMap fun j =>
      if _ : j.val < i.val then
        eqBitBlockCircuit
          (fun bit : Fin L => selCandWire M q w L R T i bit)
          (fun bit : Fin L => selCandWire M q w L R T j bit)
          (selEqScrLEmb M q w L R T)
          (selDupPairWire M q w L R T i j)
          (fun _ s => show _ ≠ selEqScrLWire M q w L R T s from
            mkBlockWire_ne_of_le (by
              unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair; omega))
          (fun _ s => show _ ≠ selEqScrLWire M q w L R T s from
            mkBlockWire_ne_of_le (by
              unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair; omega))
          (fun _ => mkBlockWire_ne_of_le (by unfold offDupPair; omega))
          (fun _ => mkBlockWire_ne_of_le (by unfold offDupPair; omega))
          (fun s => show selEqScrLWire M q w L R T s ≠ _ from
            mkBlockWire_ne_of_ge (by
              unfold offEqScrL offWriteMatch offDedupDP offIsUnique; omega))
      else []

/-- Step 3 of `dedupComputeCircuit`: for every `i < C`, set `selIsUniqueWire i := true` iff
`∀ j < C, selDupPairWire i j == false`. -/
def dedupIsUniqueCircuit : TemplateCircuit q L w (selTotalWires M q w L R T) :=
  let C := dedupCandCount M q R
  (List.finRange C).flatMap fun i =>
    let pm : TemplateCircuit q L w (selTotalWires M q w L R T) :=
      prefixMatchCircuit
        (fun j : Fin C => selDupPairWire M q w L R T i j)
        (fun _ => false)
        (selPrefScrCEmb M q w L R T)
        (fun _ s => show _ ≠ selPrefScrCWire M q w L R T s from
          mkBlockWire_ne_of_le (by
            unfold offPrefScrC offEqScrL offWriteMatch offDedupDP offIsUnique; omega))
    pm ++
      [.cnot (selPrefScrCEmb M q w L R T (Fin.last C))
         (selIsUniqueWire M q w L R T i)
         (show selPrefScrCWire M q w L R T (Fin.last C) ≠ _ from
           mkBlockWire_ne_of_ge (by
             unfold offPrefScrC offEqScrL offWriteMatch offDedupDP; omega))] ++
      pm.reverse

/-- Step 4 of `dedupComputeCircuit`: one-hot cumulative popcount DP over `selIsUniqueWire`. -/
def dedupPopcountCircuit : TemplateCircuit q L w (selTotalWires M q w L R T) :=
  oneHotCountCircuit
    (fun i : Fin (dedupCandCount M q R) => selIsUniqueWire M q w L R T i)
    (selDedupDPEmb M q w L R T)
    (fun _ p => show _ ≠ selDedupDPWire M q w L R T p from
      mkBlockWire_ne_of_le (by unfold offDedupDP; omega))

/-- Step 5 of `dedupComputeCircuit`: compute `selWriteMatchWire i a := isUnique i && dp(i, a)`. -/
def dedupWriteMatchCircuit : TemplateCircuit q L w (selTotalWires M q w L R T) :=
  let C := dedupCandCount M q R
  let q' := compiledQueryCount M q R
  (List.finRange C).flatMap fun i =>
    (List.finRange q').map fun (a : Fin q') =>
      have haC : a.val < C + 1 := by
        have h1 : q' ≤ M := Nat.min_le_right _ _
        unfold C dedupCandCount; omega
      .toffoli
        (selIsUniqueWire M q w L R T i)
        (selDedupDPWire M q w L R T (i.castSucc, ⟨a.val, haC⟩))
        (selWriteMatchWire M q w L R T i a)
        (mkBlockWire_ne_of_le (by unfold offDedupDP; omega))
        (mkBlockWire_ne_of_le (by unfold offWriteMatch offDedupDP; omega))
        (mkBlockWire_ne_of_le (by unfold offWriteMatch; omega))

/-- Combined forward scratch computation of `dedupPadCircuit`. -/
def dedupComputeCircuit : TemplateCircuit q L w (selTotalWires M q w L R T) :=
  dedupCandPrepCircuit M q w L R T ++
    dedupDupPairCircuit M q w L R T ++
    dedupIsUniqueCircuit M q w L R T ++
    dedupPopcountCircuit M q w L R T ++
    dedupWriteMatchCircuit M q w L R T

/-- Copy each matched unique candidate `i` into its assigned query slot `a < q'`. -/
def dedupCopyCircuit : TemplateCircuit q L w (selTotalWires M q w L R T) :=
  let C := dedupCandCount M q R
  let q' := compiledQueryCount M q R
  (List.finRange C).flatMap fun i =>
    (List.finRange q').flatMap fun a =>
      (List.finRange L).map fun bit =>
        .toffoli
          (selWriteMatchWire M q w L R T i a)
          (selCandWire M q w L R T i bit)
          (selNAQueryWire M q w L R T a bit)
          (mkBlockWire_ne_of_ge (by
            unfold offWriteMatch offDedupDP offIsUnique offDupPair; omega))
          (mkBlockWire_ne_of_ge (by
            unfold offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup
              offSelDummy offCtrlConsts offNAOut; omega))
          (mkBlockWire_ne_of_ge (by
            unfold offCand offDedup offSelDummy offCtrlConsts offNAOut; omega))

/-- Complete reversible deduplication-and-padding subcircuit: computes the first `q'` unique
candidates into `selNAQueryWire` and uncomputes all deduplication scratch wires back to `|0⟩`. -/
def dedupPadCircuit : TemplateCircuit q L w (selTotalWires M q w L R T) :=
  dedupComputeCircuit M q w L R T ++
    dedupCopyCircuit M q w L R T ++
    (dedupComputeCircuit M q w L R T).reverse

end DedupPad

/-! ## 7. Fixed Computable Circuit Templates (`selectTemplate` and `verifyTemplate`) -/

/-- Fixed computable query-selection circuit template `W₁` parameterized solely by
`(M, q, w, L, R, T)`:
1. runs `R` independent Bell-pair dummy adaptive trials, retaining the `R` sampled paths in
   `selPathWire 0 .. R - 1`;
2. deduplicates and `< M`-pads the union of those `R * q` indices into the `q' = min (R * q) M`
   non-adaptive query registers while restoring all scratch wires (and `selOneWire`) to `|0⟩`. -/
def selectTemplate (M q w L R T : ℕ) :
    TemplateCircuit q L w (selTotalWires M q w L R T) :=
  let runSelDummies : TemplateCircuit q L w (selTotalWires M q w L R T) :=
    (List.finRange R).flatMap fun r =>
      dummyTrialCircuit
        (selOneWire M q w L R T)
        (selDummyBlockEmb M q w L R T r)
        (fun _ => by
          dsimp only [selDummyBlockEmb, Function.Embedding.coeFn_mk]
          exact mkBlockWire_ne_of_ge (by unfold offSelDummy; omega))
  [.pauliX (selOneWire M q w L R T)] ++
    runSelDummies ++
    dedupPadCircuit M q w L R T ++
    [.pauliX (selOneWire M q w L R T)]

section VerifySubcircuits

variable (M q w L R T : ℕ)

/-- Helper lifting `selTotalWires` wire accessor to `verTotalWires`. -/
abbrev vWire (i : Fin (selTotalWires M q w L R T)) : Fin (verTotalWires M q w L R T) :=
  liftSelWire i

lemma vWire_ne {a b : Fin (selTotalWires M q w L R T)} (h : a ≠ b) :
    vWire M q w L R T a ≠ vWire M q w L R T b :=
  fun heq => h (liftSelWire_injective heq)

lemma vWire_ne_verProof (a : Fin (selTotalWires M q w L R T))
    (p : Fin (compiledQueryCount M q R)) :
    vWire M q w L R T a ≠ verProofWire M q w L R T p := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp [vWire, liftSelWire, verProofWire] at hv
  have ha := a.isLt
  omega

/-- Round `r` estimation-count and threshold-schedule circuit: computes `estHit`, `estDP`, and
`runStep[k] = decide (k < integerGroverSteps q T N_r)` for `k : Fin T`. -/
def estScheduleComputeCircuit (r : Fin R) :
    TemplateCircuit q L w (verTotalWires M q w L R T) :=
  let hitComp : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    (List.finRange T).flatMap fun j =>
      let aFn (idx : Fin (q * L)) : Fin (verTotalWires M q w L R T) :=
        have hL : 0 < L := by have hqL : 0 < q * L := Nat.zero_lt_of_lt idx.isLt; exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hqL
        vWire M q w L R T
          (selEstPathWire M q w L R T r j ⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩
            ⟨idx.val % L, Nat.mod_lt _ hL⟩)
      let bFn (idx : Fin (q * L)) : Fin (verTotalWires M q w L R T) :=
        have hL : 0 < L := by have hqL : 0 < q * L := Nat.zero_lt_of_lt idx.isLt; exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hqL
        vWire M q w L R T
          (selPathWire M q w L R T r ⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩
            ⟨idx.val % L, Nat.mod_lt _ hL⟩)
      eqBitBlockCircuit aFn bFn (verEqScrQLEmb M q w L R T)
        (vWire M q w L R T (selEstHitWire M q w L R T j))
        (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
          unfold offEqScrQL offRunStep offEstDP offEstHit offVerifyScr offRoundSim; omega)))
        (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
          unfold offEqScrQL offRunStep offEstDP offEstHit offVerifyScr offRoundSim offEstDummy
            offDedup; omega)))
        (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
          unfold offEstHit offVerifyScr offRoundSim; omega)))
        (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
          unfold offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega)))
        (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
          unfold offEqScrQL offRunStep offEstDP; omega)).symm)
  let popDP : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    oneHotCountCircuit
      (fun j : Fin T => vWire M q w L R T (selEstHitWire M q w L R T j))
      (verEstDPEmb M q w L R T)
      (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by unfold offEstDP; omega)))
  let thresh : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    (List.finRange (T + 1)).flatMap fun n =>
      (List.finRange T).flatMap fun k =>
        if k.val < integerGroverSteps q T n.val then
          [.cnot (vWire M q w L R T (selEstDPWire M q w L R T (Fin.last T, n)))
             (vWire M q w L R T (selRunStepWire M q w L R T k))
             (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by unfold offRunStep; omega)))]
        else []
  hitComp ++ popDP ++ thresh

/-- Round `r` proof-wire routing multiplexer: swaps `verProofWire a` with `selActivePfWire r s`
whenever `selPathWire r s == selNAQueryWire a`. -/
def routeSwapCircuit (r : Fin R) :
    TemplateCircuit q L w (verTotalWires M q w L R T) :=
  let q' := compiledQueryCount M q R
  (List.finRange q).flatMap fun s =>
    (List.finRange q').flatMap fun a =>
      let cmp : TemplateCircuit q L w (verTotalWires M q w L R T) :=
        eqBitBlockCircuit
          (fun bit : Fin L => vWire M q w L R T (selPathWire M q w L R T r s bit))
          (fun bit : Fin L => vWire M q w L R T (selNAQueryWire M q w L R T a bit))
          (verEqScrLEmb M q w L R T)
          (vWire M q w L R T (selRouteMatchWire M q w L R T))
          (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup
            omega)))
          (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair offCand offDedup
              offSelDummy offCtrlConsts offNAOut; omega)))
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
              offVerifyScr offRoundSim offEstDummy offDedup; omega)))
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
              offVerifyScr offRoundSim offEstDummy offDedup offSelDummy offCtrlConsts offNAOut
            omega)))
          (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            have h1 := offPrefScrC_end M q w L R
            unfold offPrefScrC at h1
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
              offVerifyScr offRoundSim
            omega)))
      cmp ++
        cswapCircuit
          (vWire M q w L R T (selRouteMatchWire M q w L R T))
          (vWire M q w L R T (selActivePfWire M q w L R T r s))
          (verProofWire M q w L R T a)
          (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
              offVerifyScr; omega)).symm)
          (vWire_ne_verProof M q w L R T _ a)
          (vWire_ne_verProof M q w L R T _ a) ++
        cmp.reverse

/-- `1`-controlled Stinespring path-simulation unitary `U` for round `r` controlled on `ctrl`:
runs stages `t = 0, …, q - 1` (recording each `L`-qubit query output into `selSimHistWire r t`
via Toffoli controlled on `ctrl`), followed by final stage `q`. -/
def ctrlPathSimCircuit (r : Fin R) (ctrl : Fin (verTotalWires M q w L R T))
    (hctrl : ∀ u : Fin (roundSimWidth q w L),
      vWire M q w L R T (selRoundSimBlockWire M q w L R T r u) ≠ ctrl) :
    TemplateCircuit q L w (verTotalWires M q w L R T) :=
  let subIdx (tStage : Fin (q + 1)) (idx : Fin (L + 1 + w + tStage.val)) :
      Fin (roundSimWidth q w L) :=
    if hk : idx.val < L + 1 + w then
      ⟨idx.val, by unfold roundSimWidth; omega⟩
    else
      ⟨(L + 1 + w) + q * L + (idx.val - (L + 1 + w)), by unfold roundSimWidth; omega⟩
  let mkStageWires (tStage : Fin (q + 1)) :
      Fin (L + 1 + w + tStage.val) ↪ Fin (verTotalWires M q w L R T) :=
    ⟨fun idx => vWire M q w L R T (selRoundSimBlockWire M q w L R T r (subIdx tStage idx)),
     fun i₁ i₂ h => by
      have hv := congrArg Fin.val h
      simp only [vWire, liftSelWire_val, selRoundSimBlockWire, mkBlockWire_val] at hv
      have hv' : (subIdx tStage i₁).val = (subIdx tStage i₂).val := by omega
      dsimp only [subIdx] at hv'
      by_cases h1 : i₁.val < L + 1 + w <;> by_cases h2 : i₂.val < L + 1 + w <;>
        simp only [h1, h2, ↓reduceDIte] at hv' <;> exact Fin.ext (by omega)⟩
  have hStageDisj : ∀ (tStage : Fin (q + 1)) idx, mkStageWires tStage idx ≠ ctrl :=
    fun tStage idx => hctrl (subIdx tStage idx)
  let preStages : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    (List.finRange q).flatMap fun s =>
      let tStage : Fin (q + 1) := ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩
      [.ctrlStage tStage false ctrl (mkStageWires tStage) (hStageDisj tStage)] ++
        ((List.finRange L).map fun bit =>
          .toffoli ctrl
            (vWire M q w L R T (selSimWSWire M q w L R T r ⟨bit.val, by omega⟩))
            (vWire M q w L R T (selSimHistWire M q w L R T r s bit))
            (hctrl _).symm
            (hctrl _).symm
            (vWire_ne M q w L R T fun h => by
              have hv : (selSimWSWire M q w L R T r ⟨bit.val, by omega⟩).val =
                  (selSimHistWire M q w L R T r s bit).val := congrArg Fin.val h
              simp only [selSimWSWire, selSimHistWire, selRoundSimBlockWire, mkBlockWire_val] at hv
              omega))
  let finalStage : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    let tLast : Fin (q + 1) := ⟨q, Nat.lt_succ_self q⟩
    [.ctrlStage tLast false ctrl (mkStageWires tLast) (hStageDisj tLast)]
  preStages ++ finalStage

/-- Classical subcircuit computing `(simHist[r] == selPath[r]) && (simWS_out[r] == false)` into
`selRejResWire` (with `eqScrQL` scratch uncomputed). -/
def rejPredicateComputeCircuit (r : Fin R) :
    TemplateCircuit q L w (verTotalWires M q w L R T) :=
  let aFn (idx : Fin (q * L)) : Fin (verTotalWires M q w L R T) :=
    have hL : 0 < L := by have hqL : 0 < q * L := Nat.zero_lt_of_lt idx.isLt; exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hqL
    vWire M q w L R T
      (selSimHistWire M q w L R T r ⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩
        ⟨idx.val % L, Nat.mod_lt _ hL⟩)
  let bFn (idx : Fin (q * L)) : Fin (verTotalWires M q w L R T) :=
    have hL : 0 < L := by have hqL : 0 < q * L := Nat.zero_lt_of_lt idx.isLt; exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hqL
    vWire M q w L R T
      (selPathWire M q w L R T r ⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr idx.isLt⟩
        ⟨idx.val % L, Nat.mod_lt _ hL⟩)
  -- Reuse `selRouteMatchWire` (clean `|0⟩` outside `routeSwapCircuit`) as intermediate equality bit!
  let eqBit := vWire M q w L R T (selRouteMatchWire M q w L R T)
  let outW := vWire M q w L R T (selSimWSWire M q w L R T r ⟨L, by omega⟩)
  let resW := vWire M q w L R T (selRejResWire M q w L R T)
  let eqCirc : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    eqBitBlockCircuit aFn bFn (verEqScrQLEmb M q w L R T) eqBit
      (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offEqScrQL offRunStep offEstDP offEstHit offVerifyScr; omega)))
      (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offEqScrQL offRunStep offEstDP offEstHit offVerifyScr offRoundSim offEstDummy
          offDedup; omega)))
      (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
          offVerifyScr; omega)))
      (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
          offVerifyScr offRoundSim offEstDummy offDedup; omega)))
      (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offRouteMatch offInMatchAcc offRejRes; omega)))
  eqCirc ++
    [.pauliX outW,
     .toffoli eqBit outW resW
       (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
         unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
           offVerifyScr; omega)).symm)
       (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
         unfold offRouteMatch offInMatchAcc; omega)).symm)
       (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
         unfold offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr; omega))),
     .pauliX outW] ++
    eqCirc.reverse

/-- `1`-controlled rejection-subspace reflection `1 - 2 P_rej(S_r)` controlled on `runStep k`. -/
def ctrlReflRejCircuit (r : Fin R) (k : Fin T) :
    TemplateCircuit q L w (verTotalWires M q w L R T) :=
  let C := rejPredicateComputeCircuit M q w L R T r
  C ++
    czWireCircuit
      (vWire M q w L R T (selRunStepWire M q w L R T k))
      (vWire M q w L R T (selRejResWire M q w L R T))
      (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by unfold offRejRes offEqScrQL; omega))) ++
    C.reverse

/-- `1`-controlled initial-subspace reflection `+(2 P_in - 1)` controlled on `runStep k`:
conjugates `czWireCircuit (runStep k) (inMatchAcc last)` by `prefixMatchCircuit _ false` (giving
`1 - 2 P_in` when `runStep k = true`) and applies `.pauliZ (runStep k)` to negate the `runStep k`
branch to `-(1 - 2 P_in) = 2 P_in - 1`. -/
def ctrlReflInCircuit (r : Fin R) (k : Fin T) :
    TemplateCircuit q L w (verTotalWires M q w L R T) :=
  let K_in := L + 1 + w + q * L
  let inpFn (idx : Fin K_in) : Fin (verTotalWires M q w L R T) :=
    vWire M q w L R T (selRoundSimBlockWire M q w L R T r ⟨idx.val, by unfold roundSimWidth; omega⟩)
  let pm : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    prefixMatchCircuit inpFn (fun _ => false) (verInMatchAccEmb M q w L R T)
      (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr
        omega)))
  let ctrlW := vWire M q w L R T (selRunStepWire M q w L R T k)
  pm ++
    czWireCircuit ctrlW (verInMatchAccEmb M q w L R T (Fin.last K_in))
      (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offInMatchAcc offRejRes offEqScrQL; omega))) ++
    pm.reverse ++
    [.pauliZ ctrlW]

/-- `1`-controlled Jordan reflection iterate `W = (2 P_in - 1) Uᴴ (1 - 2 P_rej) U` for round `r`
controlled on `runStep k`. -/
def ctrlJordanStepCircuit (r : Fin R) (k : Fin T) :
    TemplateCircuit q L w (verTotalWires M q w L R T) :=
  let ctrlW := vWire M q w L R T (selRunStepWire M q w L R T k)
  have hctrl : ∀ u : Fin (roundSimWidth q w L),
      vWire M q w L R T (selRoundSimBlockWire M q w L R T r u) ≠ ctrlW :=
    fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
      unfold offRunStep offEstDP offEstHit offVerifyScr; omega))
  let cU := ctrlPathSimCircuit M q w L R T r ctrlW hctrl
  cU ++
    ctrlReflRejCircuit M q w L R T r k ++
    invertTemplateCircuit cU ++
    ctrlReflInCircuit M q w L R T r k

/-- Copy the round-`r` rejection predicate into `selRoundFlagWire r` and uncompute `selRejResWire`. -/
def recordRoundFlagCircuit (r : Fin R) :
    TemplateCircuit q L w (verTotalWires M q w L R T) :=
  let C := rejPredicateComputeCircuit M q w L R T r
  C ++
    [.cnot (vWire M q w L R T (selRejResWire M q w L R T))
       (vWire M q w L R T (selRoundFlagWire M q w L R T r))
       (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
         unfold offRejRes offEqScrQL offRunStep offEstDP offEstHit offVerifyScr; omega)).symm)] ++
    C.reverse

/-- Complete round-`r` verification subcircuit:
1. computes `runStep[0 .. T - 1]` from the `T` round-`r` estimation trials;
2. routes the `q` proof wires selected by `selPath[r]` into `activePf[r]`;
3. executes `T` controlled Jordan reflection steps (`k < integerGroverSteps q T N_r`);
4. applies `U`, records rejection into `roundFlag[r]`, and applies `Uᴴ` (restoring honest states!);
5. unroutes `activePf[r]` back to `verProofWire` and uncomputes `runStep`, `estDP`, `estHit`. -/
def roundSimCircuit (r : Fin R) :
    TemplateCircuit q L w (verTotalWires M q w L R T) :=
  let sched := estScheduleComputeCircuit M q w L R T r
  let route := routeSwapCircuit M q w L R T r
  let oneW := vWire M q w L R T (selOneWire M q w L R T)
  have hone : ∀ u : Fin (roundSimWidth q w L),
      vWire M q w L R T (selRoundSimBlockWire M q w L R T r u) ≠ oneW :=
    fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
      unfold offRoundSim offEstDummy offDedup offSelDummy; omega)).symm
  let cU_one := ctrlPathSimCircuit M q w L R T r oneW hone
  sched ++
    route ++
    ((List.finRange T).flatMap fun k => ctrlJordanStepCircuit M q w L R T r k) ++
    cU_one ++
    recordRoundFlagCircuit M q w L R T r ++
    invertTemplateCircuit cU_one ++
    route.reverse ++
    sched.reverse

/-- Final output AND subcircuit: sets `naOutWire := decide (∀ r : Fin R, roundFlag r == false)`
and uncomputes `outMatchAcc`. -/
def finalOutCircuit :
    TemplateCircuit q L w (verTotalWires M q w L R T) :=
  let pm : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    prefixMatchCircuit
      (fun r : Fin R => vWire M q w L R T (selRoundFlagWire M q w L R T r))
      (fun _ => false)
      (verOutMatchAccEmb M q w L R T)
      (fun _ _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
          offEstDP offEstHit offVerifyScr; omega)))
  pm ++
    [.cnot (verOutMatchAccEmb M q w L R T (Fin.last R))
       (vWire M q w L R T (selNAOutWire M q w L R T))
       (vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
         unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
           offEstDP offEstHit offVerifyScr offRoundSim offEstDummy offDedup offSelDummy
           offCtrlConsts; omega)).symm)] ++
    pm.reverse

end VerifySubcircuits

/-- Fixed computable verification circuit template `W₂` parameterized solely by
`(M, q, w, L, R, T)`:
1. runs `R * T` independent Bell-pair dummy estimation trials;
2. executes `R` rounds of threshold-scheduled Jordan reflection amplification + witness-restoring
   uncomputation against the `R` retained path histories `selPath[0 .. R - 1]`;
3. sets `naOutWire = true` iff all `R` rounds had `roundFlag[r] = false`. -/
def verifyTemplate (M q w L R T : ℕ) :
    TemplateCircuit q L w (verTotalWires M q w L R T) :=
  let oneW := vWire M q w L R T (selOneWire M q w L R T)
  let runEstDummies : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    (List.finRange R).flatMap fun r =>
      (List.finRange T).flatMap fun j =>
        dummyTrialCircuit oneW (verEstDummyBlockEmb M q w L R T r j)
          (fun _ => by
            dsimp only [verEstDummyBlockEmb, Function.Embedding.coeFn_mk]
            exact vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
              unfold offEstDummy offDedup offSelDummy; omega)))
  [.pauliX oneW] ++
    runEstDummies ++
    ((List.finRange R).flatMap fun r => roundSimCircuit M q w L R T r) ++
    finalOutCircuit M q w L R T ++
    [.pauliX oneW]

/-! ## 8. Instantiating `selectTemplate` and `verifyTemplate` on an Adaptive Verifier `V` -/

/-- Non-adaptive quantum PCP verifier obtained by evaluating the fixed verifier-independent circuit
templates `(selectTemplate M q w L R T, verifyTemplate M q w L R T)` against `V`. -/
noncomputable def compileNonAdaptive (R T : ℕ) {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) :
    NonAdaptiveQPCPVerifier M (compiledQueryCount M q R)
      (compiledWorkspaceWidth M q w L R T) L where
  hML := V.hML
  selectUnitary :=
    let e := decodeNAWorkspaceWiresEquiv (compiledQueryCount M q R) L
      (compiledWorkspaceWidth M q w L R T)
    Matrix.reindex e e (evalTemplateCircuit V (selectTemplate M q w L R T))
  select_unitary := by
    let e := decodeNAWorkspaceWiresEquiv (compiledQueryCount M q R) L
      (compiledWorkspaceWidth M q w L R T)
    have hU := evalTemplateCircuit_mem_unitaryGroup V (selectTemplate M q w L R T)
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext p₁ p₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp e]
    have hU' : (evalTemplateCircuit V (selectTemplate M q w L R T))ᴴ *
        evalTemplateCircuit V (selectTemplate M q w L R T) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hentry := congr_fun (congr_fun hU' (e.symm p₁)) (e.symm p₂)
    simpa [e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff, e.symm_apply_apply] using hentry
  verifyUnitary :=
    let e := decodeNAVerifyWiresEquiv (compiledQueryCount M q R) L
      (compiledWorkspaceWidth M q w L R T)
    Matrix.reindex e e (evalTemplateCircuit V (verifyTemplate M q w L R T))
  verify_unitary := by
    let e := decodeNAVerifyWiresEquiv (compiledQueryCount M q R) L
      (compiledWorkspaceWidth M q w L R T)
    have hU := evalTemplateCircuit_mem_unitaryGroup V (verifyTemplate M q w L R T)
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext p₁ p₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp e]
    have hU' : (evalTemplateCircuit V (verifyTemplate M q w L R T))ᴴ *
        evalTemplateCircuit V (verifyTemplate M q w L R T) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hentry := congr_fun (congr_fun hU' (e.symm p₁)) (e.symm p₂)
    simpa [e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff, e.symm_apply_apply] using hentry

end TruthMines.Results.PerfectCompletenessQPCP
end
